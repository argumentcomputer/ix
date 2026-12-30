import IxCC.Src.KernelFront.Accept
import IxCC.Src.Syntax
import IxCC.Src.Pinned
import IxCC.Ixon.V4.Convert
import IxCK.Ixon.ModeRead

/-! # IxCC's program against the kernel's reading

The kernel front end keeps IxCC's own reading of the bytes into a
`Src.Program` (`Src.Ingress.readConsts` of the records its seeds reach,
`Src.Ingress.reach`: a subset of the records the kernel accepted, numbered
over what is read), and checks it against the reading the
kernel accepted (`Accepted.decls`, the declarations the verified fold ran
over), so that every relevance question is asked about the kernel's own terms
at the positions IxCC's terms occupy. This module holds the correspondence:

* **keys**: every Src constant's kernel key is the key the kernel's reader
  gives its identity (`Ix.Kernel.Reader.Ctx.memberKey` of the block member or
  constructor, under the accepted role table: a role key where the table binds
  it, the address otherwise), and the address the reader keys it by is the
  address IxCC keys it by (`Reading.build` refuses otherwise);
* **declarations**: every Src constant's kind, universe parameter count and
  counts (a constructor's parameters and fields, a recursor's arity and
  rules) are those of the kernel's declaration under its key (`headerCheck`);
* **terms**: after K3, kernel terms carry no resource modes (`BinderMeta =
  { pw, display }`, `LetMeta = { nonDep, display }`). `corrRec` checks a Src
  term node for node against both the kernel term (shape, constants under the
  key map, literals, `let` `nonDep`, corresponding universes) and the accepted
  v5 record's binder-data section and `let` headers (`Constant.blockNodes?` /
  `binderModeAt?`), refusing any Src mode mismatch against the bytes' reading.
  The universes of a large eliminator's own terms are renamed (the kernel's
  reader gives such a recursor the parameters `n :: [0, …, n-1]`,
  `Ix.Kernel.Reader.recLps`); every other constant's are the same.

The translation the other way (`toKernel`) gives the mode-blind kernel term of
a Src term built by IxCC's table check rather than read (an equation's body),
writing `BinderMeta.leanNever` and `{ nonDep }`. -/

namespace IxCC.Src.KernelFront

open IxCC.Src
open Ix.Kernel (ConstRef)

/-- Kernel terms, keys and levels, at the anonymous Ixon mode. -/
abbrev KTerm := Ix.Kernel.Expr .anon
abbrev KKey := Ix.Kernel.Key .anon
abbrev KLevel := Ix.Kernel.Level
abbrev KVal := Ix.Kernel.ConstantVal .anon

/-- The kernel's reference of a Src identity. -/
def kref : CRef → ConstRef KAddr
  | .member b i => .member (kaddr b) i
  | .ctor b i c => .ctor (kaddr b) i c

/-- A constant of the kernel's reading, by what IxCC needs of it. -/
inductive RInfo where
  /-- a definition, theorem or opaque, with its reading's value -/
  | defn (cv : KVal) (value : KTerm) (kind : Ixon.DefKind)
  | axio (cv : KVal)
  | quot (kind : Ix.Kernel.QuotKind) (cv : KVal)
  /-- an inductive type of a block with `numParams` parameters -/
  | induct (cv : KVal) (numParams : Nat)
  | ctor (cv : KVal) (numParams numFields : Nat)
  | recr (cv : KVal) (majorIdx rulePrefix : Nat) (rules : List (Ix.Kernel.RecRule .anon))
  /-- a constant of the typing tier: a `partial` or `unsafe` definition (with
  its reading's value), an unsafe opaque or an unsafe axiom; typed, opaque, and
  absent from the logical environment -/
  | tier (cv : KVal)
  /-- anything else a block holds (a projection table) -/
  | other (cv : KVal)
  deriving Inhabited

def RInfo.cv : RInfo → KVal
  | .defn cv .. | .axio cv | .quot _ cv | .induct cv _ | .ctor cv .. | .recr cv .. | .tier cv
  | .other cv => cv

def RInfo.ofInfo (numParams : Nat) : Ix.Kernel.ConstantInfo .anon → RInfo
  | .indInfo cv _ => .induct cv numParams
  | .ctorInfo cv np nf => .ctor cv np nf
  | .recInfo cv mI rP rules => .recr cv mI rP rules
  | ci => .other ci.toConstantVal

/-- The kernel's declarations by key. -/
def indexDecls (decls : Array (Ix.Kernel.Declaration .anon)) : Std.HashMap KKey RInfo := Id.run do
  let mut m : Std.HashMap KKey RInfo := Std.HashMap.emptyWithCapacity (decls.size * 2)
  for d in decls do
    match d with
    | .axiomDecl cv => m := m.insert cv.name (.axio cv)
    | .defnDecl cv v _ => m := m.insert cv.name (.defn cv v .defn)
    | .thmDecl cv v => m := m.insert cv.name (.defn cv v .thm)
    | .opaqueDecl cv v => m := m.insert cv.name (.defn cv v .opaq)
    | .quotDecl k cv => m := m.insert cv.name (.quot k cv)
    | .indDecl block nP =>
      for ci in block do m := m.insert ci.name (RInfo.ofInfo nP ci)
    | .basisDecl k =>
      for ci in k.decls (md := .anon) do m := m.insert ci.name (RInfo.ofInfo 0 ci)
  return m

/-- The tier reader's declarations, added to an index. -/
def indexTier (m : Std.HashMap KKey RInfo) (tds : Array (Nat × Ix.Kernel.Tier.TierDecl .anon)) :
    Std.HashMap KKey RInfo := Id.run do
  let mut m := m
  for (_, td) in tds do
    for cv in td.headers do m := m.insert cv.name (.tier cv)
  return m

/-- The v5 record and starting binder-root offset of a Src constant, read from
`Accepted.ctx.store` so `corrRec` and `Annotate` can validate modes and stored
zero-ness data directly against the accepted bytes' binder-data section. -/
structure RecSource where
  constant : KConstant
  binderful : Array Bool
  rootIdx : UInt64
  deriving Inhabited

/-- One root expression of a v5 record together with its binder-data section. -/
structure RecRoot where
  constant : KConstant
  binderful : Array Bool
  rootIdx : UInt64
  expr : _root_.Ixon.Expr
  deriving Inhabited

/-- Active binder-data block cursor while walking a v5 record expression. -/
structure RecBlock where
  shared : Bool
  index : UInt64
  variant : UInt64
  nodes : Array _root_.Ixon.BinderNode
  deriving Inhabited

/-- Sum the number of binder-root expressions contributed by members `[0..idx)`
of a mutual block `ms`, matching `_root_.Ixon.ConstantInfo.binderRoots` and
`Src.Ingress.Layout.add`. -/
def mutMemberRootStart (ms : Array _root_.Ixon.MutConst) (idx : Nat) : Option UInt64 := Id.run do
  if idx ≥ ms.size then return none
  let mut off : UInt64 := 0
  for i in [0:idx] do
    match ms[i]? with
    | some (.defn _) => off := off + 2
    | some (.recr r) => off := off + 1 + r.rules.size.toUInt64
    | some (.indc ind) => off := off + 1 + ind.ctors.size.toUInt64
    | none => return none
  return some off

/-- Resolve a Src `CRef` to its starting root index in
`constant.info.binderRoots`. -/
def rootStartOf (c : KConstant) : CRef → Option UInt64
  | .member _ i =>
    match c.info with
    | .defn _ | .recr _ | .axio _ | .quot _ => if i == 0 then some 0 else none
    | .muts ms => mutMemberRootStart ms i
    | _ => none
  | .ctor _ i j =>
    match c.info with
    | .muts ms => do
      let base ← mutMemberRootStart ms i
      match ms[i]? with
      | some (.indc ind) => if j < ind.ctors.size then some (base + 1 + j.toUInt64) else none
      | _ => none
    | _ => none

/-- IxCC's program and the kernel's reading, keyed together. -/
structure Reading where
  /-- The kernel key of each Src constant, by `CId`. -/
  keys : Array KKey
  /-- The kernel's declarations by key. -/
  index : Std.HashMap KKey RInfo
  /-- The v5 record and starting binder-root offset of each Src constant, by `CId`. -/
  sources : Array RecSource := #[]
  deriving Inhabited

def Reading.key? (rd : Reading) (c : CId) : Option KKey := rd.keys[c]?

def Reading.info? (rd : Reading) (c : CId) : Option RInfo := do
  rd.index[← rd.key? c]?

def Reading.recSource? (rd : Reading) (c : CId) : Option RecSource := rd.sources[c]?

def RecSource.rootAt? (s : RecSource) (delta : UInt64) : Option RecRoot :=
  let idx := s.rootIdx + delta
  s.constant.info.binderRoots[idx.toNat]?.map fun expr =>
    { constant := s.constant, binderful := s.binderful, rootIdx := idx, expr }

def Reading.typeRoot? (rd : Reading) (c : CId) : Option RecRoot :=
  (rd.recSource? c).bind (·.rootAt? 0)

def Reading.valueRoot? (rd : Reading) (c : CId) : Option RecRoot :=
  (rd.recSource? c).bind (·.rootAt? 1)

def Reading.ruleRoot? (rd : Reading) (r : CId) (j : Nat) : Option RecRoot :=
  (rd.recSource? r).bind (·.rootAt? (1 + j.toUInt64))

/-! ## Universes and terms -/

/-- A Src universe and a kernel level correspond: the same form, a Src
variable `i` at the kernel's parameter `lps[i]` (`i` itself past the list). -/
def levelCorr (lps : List Nat) : Ixon.Univ → KLevel → Bool
  | .zero, .zero => true
  | .succ u, .succ l => levelCorr lps u l
  | .max a b, .max c d => levelCorr lps a c && levelCorr lps b d
  | .imax a b, .imax c d => levelCorr lps a c && levelCorr lps b d
  | .var i, .param p => lps.getD i.toNat i.toNat == p
  | _, _ => false

/-- A Src universe as a kernel level, the variable `i` at `lps[i]`. -/
def levelOf (lps : List Nat) : Ixon.Univ → KLevel
  | .zero => .zero
  | .succ u => .succ (levelOf lps u)
  | .max a b => .max (levelOf lps a) (levelOf lps b)
  | .imax a b => .imax (levelOf lps a) (levelOf lps b)
  | .var i => .param (lps.getD i.toNat i.toNat)

/-- The Src index of a kernel level parameter of a constant whose kernel
parameters are `lps`: its position in `lps` (the inverse of `levelOf`'s
renaming), the parameter itself past it. -/
def backOf (lps : List Nat) (p : Nat) : Nat :=
  match lps.idxOf? p with
  | some i => i
  | none => p

/-- The nodes `corr` and `toKernel` visit per term, and their depth: the
annotator's budgets (`Src.maxTermDepth` bounds a term's depth at ingress). -/
def nodeBudget : Nat := 1 <<< 20
def depthBudget : Nat := 1 <<< 14

/-- A short description of a term's head, for diagnostics. -/
def srcHead : Term → String
  | .var _ => "var" | .sort _ => "sort" | .const .. => "const" | .app .. => "app"
  | .lam .. => "lam" | .pi .. => "pi" | .letE .. => "let" | .proj .. => "proj"
  | .natLit _ => "nat" | .strLit _ => "str"

def kHead : KTerm → String
  | .bvar _ => "bvar" | .fvar .. => "fvar" | .sort _ => "sort" | .const .. => "const"
  | .app .. => "app" | .lam .. => "lam" | .forallE .. => "forall" | .letE .. => "let"
  | .lit _ => "lit" | .proj .. => "proj"

/-- Compare a Src binder's input mode against a v5 `AllMode` using unified R3
mode accessors (`usage`, `isUnique`, `isBorrowed`). -/
def binderInputMatches (b : Binder) (m : _root_.Ixon.AllMode) : Bool :=
  b.usage == m.usage &&
  b.isUnique == m.isUnique &&
  b.isBorrowed == m.isBorrowed

/-- Compare a Src λ binder's mode against a v5 record's `AllMode`. -/
def lamBinderMatches (b : Binder) (m : _root_.Ixon.AllMode) : Bool :=
  binderInputMatches b m &&
  b.resultMode.isUnique == m.result.isUnique &&
  b.resultMode.isBorrowed == m.result.isBorrowed

/-- Compare a Src Π binder's input and result modes against a v5 record's `AllMode`. -/
def piBinderMatches (b : Binder) (m : _root_.Ixon.AllMode) : Bool :=
  lamBinderMatches b m

/-- Compare a Src `let`'s `nonDep` flag and mode against a v5 record's `.letE`
header using unified R3 mode accessors (`isBorrow`, `binderMode`). -/
def letContractMatches (nonDep1 : Bool) (m1 : Ixon.V3.LetMode)
    (nonDep2 : Bool) (m2 : _root_.Ixon.LetMode) : Bool :=
  nonDep1 == nonDep2 &&
  m1.isBorrow == m2.isBorrow &&
  m1.binderMode == m2.binderMode

/-- **A Src term corresponds to a kernel term** (closed, or with the same
loose bound variables): the same shape node for node, constants under the key
map, the same literals and `let` `nonDep` flags, and corresponding universes
(`levelCorr lps`). After K3, kernel terms carry no resource modes; `corrRec`
below checks λ/Π binder modes and `let` modes against the accepted v5 record's
binder-data section and `let` headers. Walks the two as trees, within `fuel`
levels and a node budget; returns the budget left. Evaluation modes and
relevance classes are Src's own annotations and are not compared. -/
def corr (keys : Array KKey) (lps : List Nat) : Nat → Term → KTerm → Nat → Except String Nat
  | 0, _, _, _ => throw "the term is deeper than the comparison's depth budget"
  | fuel + 1, t, k, budget => do
    if budget == 0 then throw "the term exceeds the comparison's node budget"
    let budget := budget - 1
    let mismatch : Except String Nat :=
      throw s!"a Src {srcHead t} node meets a kernel {kHead k} node"
    match t, k with
    | .var i, .bvar j => if i == j then pure budget else mismatch
    | .sort u, .sort l => if levelCorr lps u l then pure budget else mismatch
    | .const c us, .const n ls =>
      if keys[c]? == some n && us.length == ls.length &&
          (us.zip ls).all (fun (u, l) => levelCorr lps u l) then pure budget
      else throw s!"constant {c} or its universes differ from the kernel's {n}"
    | .app f a _ _, .app f' a' => do
      let b ← corr keys lps fuel f f' budget
      corr keys lps fuel a a' b
    | .lam _ d body, .lam d' body' _ => do
      let n ← corr keys lps fuel d d' budget
      corr keys lps fuel body body' n
    | .pi _ d c, .forallE d' c' _ => do
      let n ← corr keys lps fuel d d' budget
      corr keys lps fuel c c' n
    | .letE nonDep _ _ ty v body, .letE ty' v' body' lm => do
      unless nonDep == lm.nonDep do throw "a let's contract differs"
      let n ← corr keys lps fuel ty ty' budget
      let n ← corr keys lps fuel v v' n
      corr keys lps fuel body body' n
    | .proj s i e, .proj n j e' =>
      if keys[s]? == some n && i == j then corr keys lps fuel e e' budget
      else throw s!"projection {s}.{i} differs from the kernel's {n}.{j}"
    | .natLit n, .lit (.natVal m) => if n == m then pure budget else mismatch
    | .strLit s, .lit (.strVal s') => if s == s' then pure budget else mismatch
    | _, _ => mismatch

/-- Pointer-short-circuiting structural equality for `Term`: checks `withPtrEq`
at every recursive child so shared DAG subterms compare in O(1), with a
kernel-checked reflexivity proof on every branch. -/
private def termEqDec (a b : Term) : { r : Bool // a = b → r = true } :=
  match a with
  | .var i => match b with
    | .var j => ⟨decide (i = j), fun h => by cases h; simp⟩
    | .sort _ | .const .. | .app .. | .lam .. | .pi .. | .letE .. | .proj .. | .natLit _ | .strLit _ =>
      ⟨false, fun h => by cases h⟩
  | .sort u => match b with
    | .sort v => ⟨decide (u = v), fun h => by cases h; simp⟩
    | .var _ | .const .. | .app .. | .lam .. | .pi .. | .letE .. | .proj .. | .natLit _ | .strLit _ =>
      ⟨false, fun h => by cases h⟩
  | .const c us => match b with
    | .const d vs => ⟨decide (c = d) && decide (us = vs), fun h => by cases h; simp⟩
    | .var _ | .sort _ | .app .. | .lam .. | .pi .. | .letE .. | .proj .. | .natLit _ | .strLit _ =>
      ⟨false, fun h => by cases h⟩
  | .app f a m r => match b with
    | .app f' a' m' r' =>
      if hm : m = m' then
        if hr : r = r' then
          let rf := withPtrEq f f' (fun _ => (termEqDec f f').1) (fun h => (termEqDec f f').2 h)
          if hrf : rf then
            ⟨withPtrEq a a' (fun _ => (termEqDec a a').1) (fun h => (termEqDec a a').2 h),
              fun h => by cases h; exact (termEqDec a a).2 rfl⟩
          else ⟨false, fun h => by cases h; exact absurd ((termEqDec f f).2 rfl) hrf⟩
        else ⟨false, fun h => absurd (by cases h; rfl) hr⟩
      else ⟨false, fun h => absurd (by cases h; rfl) hm⟩
    | .var _ | .sort _ | .const .. | .lam .. | .pi .. | .letE .. | .proj .. | .natLit _ | .strLit _ =>
      ⟨false, fun h => by cases h⟩
  | .lam bi d body => match b with
    | .lam bi' d' body' =>
      if hb : bi = bi' then
        let rd := withPtrEq d d' (fun _ => (termEqDec d d').1) (fun h => (termEqDec d d').2 h)
        if hrd : rd then
          ⟨withPtrEq body body' (fun _ => (termEqDec body body').1) (fun h => (termEqDec body body').2 h),
            fun h => by cases h; exact (termEqDec body body).2 rfl⟩
        else ⟨false, fun h => by cases h; exact absurd ((termEqDec d d).2 rfl) hrd⟩
      else ⟨false, fun h => absurd (by cases h; rfl) hb⟩
    | .var _ | .sort _ | .const .. | .app .. | .pi .. | .letE .. | .proj .. | .natLit _ | .strLit _ =>
      ⟨false, fun h => by cases h⟩
  | .pi bi d c => match b with
    | .pi bi' d' c' =>
      if hb : bi = bi' then
        let rd := withPtrEq d d' (fun _ => (termEqDec d d').1) (fun h => (termEqDec d d').2 h)
        if hrd : rd then
          ⟨withPtrEq c c' (fun _ => (termEqDec c c').1) (fun h => (termEqDec c c').2 h),
            fun h => by cases h; exact (termEqDec c c).2 rfl⟩
        else ⟨false, fun h => by cases h; exact absurd ((termEqDec d d).2 rfl) hrd⟩
      else ⟨false, fun h => absurd (by cases h; rfl) hb⟩
    | .var _ | .sort _ | .const .. | .app .. | .lam .. | .letE .. | .proj .. | .natLit _ | .strLit _ =>
      ⟨false, fun h => by cases h⟩
  | .letE nd lm r ty v body => match b with
    | .letE nd' lm' r' ty' v' body' =>
      if hnd : nd = nd' then
        if hlm : lm = lm' then
          if hr : r = r' then
            let rty := withPtrEq ty ty' (fun _ => (termEqDec ty ty').1) (fun h => (termEqDec ty ty').2 h)
            if hrty : rty then
              let rv := withPtrEq v v' (fun _ => (termEqDec v v').1) (fun h => (termEqDec v v').2 h)
              if hrv : rv then
                ⟨withPtrEq body body' (fun _ => (termEqDec body body').1) (fun h => (termEqDec body body').2 h),
                  fun h => by cases h; exact (termEqDec body body).2 rfl⟩
              else ⟨false, fun h => by cases h; exact absurd ((termEqDec v v).2 rfl) hrv⟩
            else ⟨false, fun h => by cases h; exact absurd ((termEqDec ty ty).2 rfl) hrty⟩
          else ⟨false, fun h => absurd (by cases h; rfl) hr⟩
        else ⟨false, fun h => absurd (by cases h; rfl) hlm⟩
      else ⟨false, fun h => absurd (by cases h; rfl) hnd⟩
    | .var _ | .sort _ | .const .. | .app .. | .lam .. | .pi .. | .proj .. | .natLit _ | .strLit _ =>
      ⟨false, fun h => by cases h⟩
  | .proj s i e => match b with
    | .proj s' i' e' =>
      if hs : s = s' then
        if hi : i = i' then
          ⟨withPtrEq e e' (fun _ => (termEqDec e e').1) (fun h => (termEqDec e e').2 h),
            fun h => by cases h; exact (termEqDec e e).2 rfl⟩
        else ⟨false, fun h => absurd (by cases h; rfl) hi⟩
      else ⟨false, fun h => absurd (by cases h; rfl) hs⟩
    | .var _ | .sort _ | .const .. | .app .. | .lam .. | .pi .. | .letE .. | .natLit _ | .strLit _ =>
      ⟨false, fun h => by cases h⟩
  | .natLit n => match b with
    | .natLit m => ⟨decide (n = m), fun h => by cases h; simp⟩
    | .var _ | .sort _ | .const .. | .app .. | .lam .. | .pi .. | .letE .. | .proj .. | .strLit _ =>
      ⟨false, fun h => by cases h⟩
  | .strLit s => match b with
    | .strLit s' => ⟨decide (s = s'), fun h => by cases h; simp⟩
    | .var _ | .sort _ | .const .. | .app .. | .lam .. | .pi .. | .letE .. | .proj .. | .natLit _ =>
      ⟨false, fun h => by cases h⟩

private def termPtrEq (a b : Term) : Bool :=
  withPtrEq a b (fun _ => (termEqDec a b).1) (fun h => (termEqDec a b).2 h)

/-- O(1) pointer-identity and `(data, hashW)` fast-path equality for `KTerm`,
delegating only distinct-pointer header/hash ties to memoized
`Ix.Kernel.Expr.beqMemo` rather than un-short-circuited structural `BEq`. -/
private def ktermPtrEq (a b : KTerm) : Bool :=
  withPtrEq a b
    (fun _ => a.data == b.data && a.hashW == b.hashW && Ix.Kernel.Expr.beqMemo a b)
    (fun h => by subst h; simp [Ix.Kernel.Expr.beqMemo_eq])

/-- Per-root share memo for `corrRecLoop`, keyed by `(shareIndex, variant)` and
storing the verified `(t, k, height)` triple so DAG-shared subterms are checked
once in O(1) on subsequent pointer-identical visits. -/
private abbrev CorrMemo := Std.HashMap (UInt64 × UInt64) (Term × KTerm × Nat)

private def corrRecLoop (keys : Array KKey) (lps : List Nat) (rec : RecRoot) :
    Nat → RecBlock → Nat → _root_.Ixon.Expr → Term → KTerm → Nat →
      StateT CorrMemo (Except String) (Nat × Nat × Nat)
  | 0, _, _, _, _, _, _ => throw "the term is deeper than the comparison's depth budget"
  | fuel + 1, blk, ord, e, t, k, budget => do
    match e with
    | .share i =>
      let isBinderful := rec.binderful[i.toNat]?.getD false
      let (variant, nextOrd) ← if isBinderful then do
          let some node := blk.nodes[ord]?
            | throw s!"missing binder share node at ({blk.shared}, {blk.index}, {blk.variant}, {ord})"
          let .share v := node
            | throw s!"expected share node at ({blk.shared}, {blk.index}, {blk.variant}, {ord})"
          pure (v, ord + 1)
        else
          pure (0, ord)
      let key : UInt64 × UInt64 := (i, variant)
      let memo ← get
      let hit? : Option Nat :=
        match memo.get? key with
        | some (t₀, k₀, subH) => if ktermPtrEq k k₀ && termPtrEq t t₀ then some subH else none
        | none => none
      if let some subH := hit? then do
        if subH > fuel then
          throw "the term is deeper than the comparison's depth budget"
        if budget == 0 then
          throw "the term exceeds the comparison's node budget"
        pure (budget - 1, nextOrd, subH + 1)
      else do
        let some expansion := rec.constant.sharing[i.toNat]?
          | throw s!"share index {i} out of range"
        let subNodes ← if isBinderful then
            match rec.constant.blockNodes? true i variant with
            | some ns => pure ns
            | none => throw s!"missing binder block for share ({i}, {variant})"
          else
            pure #[]
        let (budget', subEnd, subH) ← corrRecLoop keys lps rec fuel
          { shared := true, index := i, variant, nodes := subNodes } 0 expansion t k budget
        if isBinderful then
          unless subEnd == subNodes.size do
            throw s!"share block ({i}, {variant}) consumed {subEnd} of {subNodes.size} nodes"
        modify (·.insert key (t, k, subH))
        pure (budget', nextOrd, subH + 1)
    | _ =>
      if budget == 0 then throw "the term exceeds the comparison's node budget"
      let budget := budget - 1
      let mismatch : StateT CorrMemo (Except String) (Nat × Nat × Nat) :=
        throw s!"a Src {srcHead t} node meets a kernel {kHead k} node"
      match t, k, e with
      | .var i, .bvar j, .var vi =>
        if i == j && vi.toNat == i then pure (budget, ord, 1) else mismatch
      | .sort u, .sort l, .sort _ =>
        if levelCorr lps u l then pure (budget, ord, 1) else mismatch
      | .const c us, .const n ls, .ref _ _ | .const c us, .const n ls, .recur _ _ =>
        if keys[c]? == some n && us.length == ls.length &&
            (us.zip ls).all (fun (u, l) => levelCorr lps u l) then pure (budget, ord, 1)
        else throw s!"constant {c} or its universes differ from the kernel's {n}"
      | .app f a _ _, .app f' a', .app ef ea => do
        let (b, ord1, hf) ← corrRecLoop keys lps rec fuel blk ord ef f f' budget
        let (b2, ord2, ha) ← corrRecLoop keys lps rec fuel blk ord1 ea a a' b
        pure (b2, ord2, max hf ha + 1)
      | .lam b d body, .lam d' body' _, .lam ed eb => do
        -- O(1) lookup of `rec.constant.binderModeAt? ⟨blk.shared, blk.index, blk.variant, ord⟩`
        let some mode := (blk.nodes[ord]?).bind (·.mode?)
          | throw s!"missing λ binder mode at ({blk.shared}, {blk.index}, {blk.variant}, {ord})"
        unless lamBinderMatches b mode do throw "a λ binder's contract differs"
        let (n, ord1, hd) ← corrRecLoop keys lps rec fuel blk (ord + 1) ed d d' budget
        let (n2, ord2, hb) ← corrRecLoop keys lps rec fuel blk ord1 eb body body' n
        pure (n2, ord2, max hd hb + 1)
      | .pi b d c, .forallE d' c' _, .all ed ec => do
        -- O(1) lookup of `rec.constant.binderModeAt? ⟨blk.shared, blk.index, blk.variant, ord⟩`
        let some mode := (blk.nodes[ord]?).bind (·.mode?)
          | throw s!"missing Π binder mode at ({blk.shared}, {blk.index}, {blk.variant}, {ord})"
        unless piBinderMatches b mode do throw "a Π binder's contracts differ"
        let (n, ord1, hd) ← corrRecLoop keys lps rec fuel blk (ord + 1) ed d d' budget
        let (n2, ord2, hc) ← corrRecLoop keys lps rec fuel blk ord1 ec c c' n
        pure (n2, ord2, max hd hc + 1)
      | .letE nonDep1 lm1 _ ty v body, .letE ty' v' body' lm, .letE nonDep2 lm2 ety ev eb => do
        unless nonDep1 == lm.nonDep && letContractMatches nonDep1 lm1 nonDep2 lm2 do
          throw "a let's contract differs"
        let (n, ord1, hty) ← corrRecLoop keys lps rec fuel blk ord ety ty ty' budget
        let (n, ord2, hv) ← corrRecLoop keys lps rec fuel blk ord1 ev v v' n
        let (n, ord3, hb) ← corrRecLoop keys lps rec fuel blk ord2 eb body body' n
        pure (n, ord3, max hty (max hv hb) + 1)
      | .proj s i e1, .proj n j e', .prj _ field ev =>
        if keys[s]? == some n && i == j && field.toNat == i then do
          let (b, ord1, he) ← corrRecLoop keys lps rec fuel blk ord ev e1 e' budget
          pure (b, ord1, he + 1)
        else throw s!"projection {s}.{i} differs from the kernel's {n}.{j}"
      | .natLit n, .lit (.natVal m), .nat _ =>
        if n == m then pure (budget, ord, 1) else mismatch
      | .strLit s, .lit (.strVal s'), .str _ =>
        if s == s' then pure (budget, ord, 1) else mismatch
      | _, _, _ => mismatch

/-- **A Src term corresponds to both the kernel term and the accepted v5 record**
(post-K3): verifies node-for-node shape, constants, levels, literals, `let`
`nonDep` against `k`, AND λ/Π binder modes and `let` modes against `rec`'s
v5 binder-data section and `.letE` headers. -/
def corrRec (keys : Array KKey) (lps : List Nat) (rec : RecRoot)
    (fuel : Nat) (t : Term) (k : KTerm) (budget : Nat) : Except String Nat := do
  let nodes := (rec.constant.blockNodes? false rec.rootIdx 0).getD #[]
  let ((budget', endOrd, _), _) ← (corrRecLoop keys lps rec fuel
    { shared := false, index := rec.rootIdx, variant := 0, nodes } 0 rec.expr t k budget).run {}
  unless endOrd == nodes.size do
    throw s!"binder block {rec.rootIdx} consumed {endOrd} of {nodes.size} nodes"
  pure budget'

/-- **The kernel term of a Src term** (closed, or with the same loose bound
variables), constants under the key map and universes at `levelOf lps`.
Post-K3, kernel terms carry no modes: binders write `BinderMeta.leanNever` and
lets write `{ nonDep }`. Within `fuel` levels and a node budget
(each node once per occurrence). -/
def toKernel (keys : Array KKey) (lps : List Nat) : Nat → Term → StateT Nat (Except String) KTerm
  | 0, _ => throw "the term is deeper than the translation's depth budget"
  | fuel + 1, t => do
    let n ← get
    if n == 0 then throw "the term exceeds the translation's node budget"
    set (n - 1)
    let key (c : CId) : StateT Nat (Except String) KKey :=
      match keys[c]? with
      | some k => pure k
      | none => throw s!"constant {c} has no kernel key"
    match t with
    | .var i => pure (Ix.Kernel.Expr.mkBvar i)
    | .sort u => pure (.sort (levelOf lps u))
    | .const c us => return .const (← key c) (us.map (levelOf lps))
    | .app f a _ _ => return .app (← toKernel keys lps fuel f) (← toKernel keys lps fuel a)
    | .lam _ d body =>
      return .lam (← toKernel keys lps fuel d) (← toKernel keys lps fuel body)
        Ix.Kernel.BinderMeta.leanNever
    | .pi _ d c =>
      return .forallE (← toKernel keys lps fuel d) (← toKernel keys lps fuel c)
        Ix.Kernel.BinderMeta.leanNever
    | .letE nonDep _ _ ty v body =>
      return .letE (← toKernel keys lps fuel ty) (← toKernel keys lps fuel v)
        (← toKernel keys lps fuel body) { nonDep }
    | .proj s i e => return .proj (← key s) i (← toKernel keys lps fuel e)
    | .natLit n => pure (.lit (.natVal n))
    | .strLit s => pure (.lit (.strVal s))

/-! ## Declarations -/

/-- The kernel level parameters of a Src constant's declaration under the
reading (its universes' renaming). -/
def Reading.lps (rd : Reading) (c : CId) : List Nat :=
  ((rd.info? c).map (·.cv.levelParams)).getD []

/-- **A Src declaration's header corresponds to the kernel's**: the same kind,
universe parameter count, and counts. Terms are compared separately
(`corr`). -/
def headerCheck (rd : Reading) (d : Decl) (info : RInfo) : Except String Unit := do
  let n := info.cv.levelParams.length
  unless d.lvls == n do throw s!"{d.lvls} universe parameters; the kernel's declaration has {n}"
  match d, info with
  | .defn k _ _ _ _, .defn _ _ k' =>
    unless k == k' do throw s!"a {d.kindName}, the kernel reads another kind of definition"
  | .thm .., .defn _ _ k' =>
    unless k' == .thm do throw "a theorem, the kernel reads another kind of definition"
  | .induct _ _ params _ _ _, .induct _ nP =>
    unless params == nP do throw s!"{params} parameters; the kernel's block has {nP}"
  | .ctor _ _ _ _ params fields _, .ctor _ nP nF =>
    unless params == nP && fields == nF do
      throw s!"{params} parameters and {fields} fields; the kernel's constructor has {nP} and {nF}"
  | .recr _ _ _ params motives minors indices _ rules _, .recr _ mI rP krules =>
    unless params + motives + minors + indices == mI && params + motives + minors == rP do
      throw "the recursor's counts differ from the kernel's"
    unless rules.length == krules.length do
      throw s!"{rules.length} recursor rules; the kernel's recursor has {krules.length}"
    for (r, kr) in rules.zip krules do
      unless rd.keys[r.ctor]? == some kr.ctor && r.fields == kr.nfields do
        throw "a recursor rule's constructor or field count differs from the kernel's"
  | .quot k _ _, .quot k' _ =>
    let same := match k, k' with
      | .type, .type | .ctor, .ctor | .lift, .lift | .ind, .ind => true
      | _, _ => false
    unless same do throw "the quotient constant's kind differs from the kernel's"
  | .axio .., .axio _ => pure ()
  -- a `partial` or `unsafe` definition, an unsafe opaque or an unsafe axiom: the typing tier
  | .defn _ s _ _ _, .tier _ =>
    unless s != .safe do throw "a safe definition; the kernel reads a constant of the typing tier"
  | .thm s .., .tier _ =>
    unless s != .safe do throw "a safe theorem; the kernel reads a constant of the typing tier"
  | .axio safe .., .tier _ =>
    unless !safe do throw "a safe axiom; the kernel reads a constant of the typing tier"
  -- `Quot.sound` is an axiom record; the prelude installs it in the quotient block
  | .axio .., .quot .sound _ => pure ()
  | _, _ => throw s!"a {d.kindName}; the kernel reads another kind of constant"

/-- **Read IxCC's program against the kernel's accepted reading**, optionally reusing a
precomputed `index = indexTier (indexDecls a.decls) a.tierDecls` from an earlier reading of the
same accepted closure `a`. -/
def Reading.buildWithIndex (a : Accepted) (index? : Option (Std.HashMap KKey RInfo)) (p : Program) :
    Except String Reading := do
  -- Overlap declaration indexing with reader-context construction and key resolution when not reused.
  let indexTask? : Option (Task (Std.HashMap KKey RInfo)) :=
    match index? with
    | some _ => none
    | none => some (Task.spawn fun _ => indexTier (indexDecls a.decls) a.tierDecls)
  -- Build the reader's store, role bindings, and key tables without running
  -- `buildIndex` (recursor symbolic shape analysis) or building `blobMap`:
  -- `Reading.build` reads only `cx.memberKey`, `cx.addressOf`, and `cx.store`.
  let records := a.constants.toArray
  let fallback := a.pre.records ++ a.pre.evidence
  let m := Ix.Kernel.Reader.recordMap records
  let fm := Ix.Kernel.Reader.recordMap fallback
  let store : Ix.Kernel.Reader.Store := fun addr => m[addr]? <|> (fm[addr]? <|> none)
  let known : Std.HashSet KAddr :=
    records.foldl (fun s (addr, _) => s.insert addr) (Std.HashSet.emptyWithCapacity records.size)
  let all := records ++ fallback.filter (fun (addr, _) => !known.contains addr)
  let cx : Ix.Kernel.Reader.Ctx .anon :=
    Ix.Kernel.Reader.contextWith (md := .anon) store (fun _ => none) a.table all
      (fun _ => none) (Ix.Kernel.Admission.projectionAddress hash store) #[]
  let mut keys : Array KKey := Array.mkEmpty p.size
  let mut rawSources : Array (KAddr × KConstant × UInt64) := Array.mkEmpty p.size
  let mut seenBlocks : Std.HashSet KAddr := Std.HashSet.emptyWithCapacity p.size
  let mut uniqueBlocks : Array (KAddr × KConstant) := Array.mkEmpty p.size
  for c in [0:p.size] do
    let cref := p.cref c
    let ref := kref cref
    let key ← match cx.memberKey ref with
      | .ok k => pure k
      | .error e => throw s!"constant {c} ({p.addr c}): the kernel's reader keys no constant there: {e}"
    let addr ← match cx.addressOf ref with
      | .ok x => pure x
      | .error e => throw s!"constant {c} ({p.addr c}): {e}"
    unless addr == kaddr (p.addr c) do
      throw s!"constant {c}: IxCC keys it by {p.addr c}, the kernel's reader by {addr}"
    let blockAddr := ref.block
    let some kc := cx.store blockAddr
      | throw s!"constant {c} ({p.addr c}): no v5 record for block {blockAddr}"
    let some rootIdx := rootStartOf kc cref
      | throw s!"constant {c} ({p.addr c}): invalid binder root for {repr cref}"
    if !seenBlocks.contains blockAddr then
      seenBlocks := seenBlocks.insert blockAddr
      uniqueBlocks := uniqueBlocks.push (blockAddr, kc)
    keys := keys.push key
    rawSources := rawSources.push (blockAddr, kc, rootIdx)
  let binderfulPairs :=
    parMap 32 (fun (b, kc) => (b, _root_.Ixon.binderfulEntries kc.sharing)) uniqueBlocks
  let binderfulCache : Std.HashMap KAddr (Array Bool) :=
    binderfulPairs.foldl (fun acc (b, bf) => acc.insert b bf)
      (Std.HashMap.emptyWithCapacity uniqueBlocks.size)
  let sources : Array RecSource := rawSources.map fun (blockAddr, kc, rootIdx) =>
    { constant := kc, binderful := binderfulCache.getD blockAddr #[], rootIdx }
  let index := match index?, indexTask? with
    | some idx, _ => idx
    | none, some t => t.get
    | none, none => indexTier (indexDecls a.decls) a.tierDecls
  let rd : Reading := { keys, index, sources }
  let checkHeader (c : Nat) : Except String Unit := do
    let some d := p.decl? c | throw s!"constant {c} is missing"
    let some k := keys[c]? | throw s!"constant {c} has no key"
    let some info := index[k]? | throw s!"constant {c} ({p.addr c}): no kernel declaration under {k}"
    (headerCheck rd d info).mapError fun e => s!"constant {c} ({p.addr c}): {e}"
  let headerRes := parMap 32 checkHeader (Array.range p.size)
  for r in headerRes do r
  return rd

/-- **Read IxCC's program against the kernel's accepted reading**: every Src
constant has the key the kernel's reader gives its identity, keyed by the
address IxCC keys it by, a backing v5 record in the kernel's store (`RecSource`),
and a kernel declaration under that key whose header corresponds (`headerCheck`). -/
def Reading.build (a : Accepted) (p : Program) : Except String Reading :=
  Reading.buildWithIndex a none p

/-- The kernel's type and v5 record of a Src constant correspond to IxCC's. -/
def Reading.typeCheck (rd : Reading) (p : Program) (c : CId) : Except String Unit := do
  let some d := p.decl? c | throw s!"constant {c} is missing"
  let some info := rd.info? c | throw s!"constant {c} has no kernel declaration"
  let some rec := rd.typeRoot? c
    | throw s!"constant {c} ({p.addr c}): missing v5 record for its type"
  let _ ← (corrRec rd.keys info.cv.levelParams rec depthBudget d.type info.cv.type nodeBudget).mapError
    fun e => s!"constant {c} ({p.addr c}), its type: {e}"

/-- Node budget for large definition bodies (`Table.maxBodyNodes`, 5M). -/
def bodyNodeBudget : Nat := 5000000

/-- The kernel's value and v5 record of a Src definition correspond to IxCC's
(`corrRec`). Used to verify `.case` and `.eqn` subjects whose bodies are
inspected by table checks rather than by the runtime annotator. -/
def Reading.valueCheck (rd : Reading) (p : Program) (c : CId) (budget : Nat := nodeBudget) :
    Except String Unit := do
  let some (.defn _ _ _ _ v) := p.decl? c
    | throw s!"constant {c} is not a definition"
  let some (.defn cv kv _) := rd.info? c
    | throw s!"constant {c} has no kernel definition declaration"
  let some rec := rd.valueRoot? c
    | throw s!"constant {c} ({p.addr c}): missing v5 record for its value"
  let _ ← (corrRec rd.keys cv.levelParams rec depthBudget v kv budget).mapError
    fun e => s!"constant {c} ({p.addr c}), its value: {e}"

/-- A theorem justifying an unfolding-table entry (`.eqn`, `.csimp`, or `.word`)
is a safe theorem in `p` whose proof was read (not `byStatement`), stands in
the kernel's logical environment (`.defn _ _ .thm`, never the typing tier), and
has its statement verified against both the kernel and accepted v5 record via
`Reading.typeCheck` (`corrRec`). -/
def Reading.thmCheck (rd : Reading) (p : Program) (thm : CId) : Except String Unit := do
  let some (.thm .safe _ _ _) := p.decl? thm
    | throw s!"table theorem {thm} is not a safe theorem"
  if p.byStatement.contains thm then
    throw s!"table theorem {thm} ({p.addr thm}) was read by its statement"
  let some (.defn _ _ .thm) := rd.info? thm
    | throw s!"table theorem {thm} ({p.addr thm}) is not a logical theorem in the kernel's reading"
  rd.typeCheck p thm

/-- Extract the decoded Ixon v5 `DefAsserts` (`@[no_rc]`, `@[no_alloc]`,
`@[bounded_stack]`) for a constant reference `cref` from its accepted v5
record `c` (`EM-0`). Non-definitions assert nothing. -/
def defAssertsOf (c : KConstant) : CRef → _root_.Ixon.DefAsserts
  | .member _ i =>
    match c.info with
    | .defn d => if i == 0 then d.asserts else {}
    | .muts ms =>
      match ms[i]? with
      | some (.defn d) => d.asserts
      | _ => {}
    | _ => {}
  | .ctor .. => {}

/-- The decoded Ixon v5 `DefAsserts` of Src constant `c` under the accepted
kernel reading `rd` (`EM-0`). -/
def Reading.defAsserts (rd : Reading) (p : Program) (c : CId) : _root_.Ixon.DefAsserts :=
  match rd.recSource? c with
  | some s => defAssertsOf s.constant (p.cref c)
  | none => {}

/-- Map from `CId` to non-default `DefAsserts` across all constants of `p`
(kernel-evaluable `NatMap` for `Recheck.DefAsserts`). -/
def Reading.assertsMap (rd : Reading) (p : Program) : NatMap _root_.Ixon.DefAsserts :=
  (List.range p.size).foldl (fun acc c =>
    let a := rd.defAsserts p c
    if a == ({} : _root_.Ixon.DefAsserts) then acc else acc.insert c a) .leaf

/-! ## Pins from the admitted role table -/

/-- An address as a 256-bit number, its bytes read big-endian
(`Src.Pinned.addrNat`). -/
def addrNatK (a : KAddr) : Nat := a.hash.data.toList.foldl (fun n b => n * 256 + b.toNat) 0

/-- The pins the kernel's admitted role table gives: the mapping of
`Src.Pinned` (`knownRoles`, `primRoles`, `stdAxiomRoles`, and `Nat.le` for the
words' bridges) over the kernel's own decoding of the binding section; the D12
allowlist and the fixed-width words' constants, which no role names, at their
fixed addresses. -/
def pinsOfTable (t : Ix.Kernel.RoleTable) : Pins :=
  let pin := fun (r : Ix.Kernel.Role) => (t.addressOf? r).map addrNatK
  let isV437B2M16 := pin .decidableIsTrue == Pins.v437B2M16.decIsTrue ||
    pin .decidableIsFalse == Pins.v437B2M16.decIsFalse ||
    (pin .nat).any (· > (1 <<< 256))
  let isV437 := pin .decidableIsTrue == Pins.v437.decIsTrue ||
    pin .decidableIsFalse == Pins.v437.decIsFalse
  let aux := if isV437B2M16 then Pins.v437B2M16 else if isV437 then Pins.v437 else Pins.fixed
  { nat := pin .nat, natZero := pin .natZero, natSucc := pin .natSucc, natRec := pin .natRec
    bool := pin .bool, boolTrue := pin .boolTrue, boolFalse := pin .boolFalse, eq := pin .eq
    decIsFalse := pin .decidableIsFalse, decIsTrue := pin .decidableIsTrue
    prims := Pinned.primRoles.filterMap fun (op, r) => (pin r).map (op, ·)
    stdAxioms := Pinned.stdAxiomRoles.filterMap fun (_, r) => pin r
    opaqueByValue := aux.opaqueByValue
    natLe := pin .natLe
    wordTypes := aux.wordTypes, wordCtors := aux.wordCtors
    bitVecOfFin := aux.bitVecOfFin, finMk := aux.finMk
    wordOps := aux.wordOps
    arrayMk := aux.arrayMk, listNil := aux.listNil
    listCons := aux.listCons, prodMk := aux.prodMk
    stringOfByteArray := aux.stringOfByteArray, byteArrayMk := aux.byteArrayMk }

/-! ## Strict & structurally verified auxiliary pins (`S1-12`)

`pinsOfTableStrict` drops the hardcoded D12/DR4 `opaqueByValue` allowlist while
retaining role-table pins and auxiliary candidates. `verifyAuxPinsInEnv` and
`discoverAuxPinsFromEnv` structurally validate every non-`RoleTable` auxiliary
pin against the admitted kernel environment `acc.env` (checking inductive/constructor
arity, parameter counts, and universe-parameter counts, and preferring role-table
bindings for `List.nil`/`List.cons` when present) so certified builds do not rely
blindly on hardcoded Lean 4.34.1 content hashes. -/

/-- Convert a 256-bit pin number back to a kernel address (`kaddr ∘ Pinned.addrOfNat`). -/
def kaddrOfNat (n : Nat) : KAddr := kaddr (Pinned.addrOfNat n)

/-- Look up an auxiliary pin `n` in the accepted kernel environment `env`: first
under its content-address key `.id (kaddrOfNat n)`, and if `role?` is given and
the constant was bound to a kernel role (such as `List.nil` or `List.cons`),
under `.role r`. -/
def envFindAux? (env : Ix.Kernel.Env .anon) (role? : Option Ix.Kernel.Role) (n : Nat) :
    Option (Ix.Kernel.ConstantInfo .anon) :=
  match env.find? (.id (kaddrOfNat n)) with
  | some ci => some ci
  | none => role?.bind fun r => env.find? (.role r)

/-- Structural signature check for a fixed-width word type (`UInt8/16/32/64`):
a level-monomorphic, 0-parameter, 1-constructor, 1-field inductive type. -/
def wordTypeInfoOk : Ix.Kernel.ConstantInfo .anon → Bool
  | .indInfo cv caps =>
    cv.levelParams.isEmpty &&
    cv.type.piSortTeleLen? == some 0 &&
    caps.etaCtor.isSome &&
    caps.etaParams == 0 &&
    caps.etaFields == 1
  | _ => false

/-- Structural signature check for a constructor constant in `env` with expected
parameter count `nP`, field count `nF`, and universe parameter count `nLvls`. -/
def ctorInfoOk (nP nF nLvls : Nat) : Ix.Kernel.ConstantInfo .anon → Bool
  | .ctorInfo cv np nf => np == nP && nf == nF && cv.levelParams.length == nLvls
  | _ => false

/-- Structural signature check for a fixed-width word operation definition in `env`:
a level-monomorphic definition. -/
def wordOpInfoOk : Ix.Kernel.ConstantInfo .anon → Bool
  | .defnInfo cv _ _ => cv.levelParams.isEmpty
  | _ => false

/-- Check an auxiliary pin `n` against `pred` whenever it is present in `env`
(pins absent from `env` pass, since a closure need not include every prelude auxiliary). -/
def auxPinIfPresentOk (env : Ix.Kernel.Env .anon) (role? : Option Ix.Kernel.Role)
    (pred : Ix.Kernel.ConstantInfo .anon → Bool) (n : Nat) : Bool :=
  match envFindAux? env role? n with
  | none => true
  | some ci => pred ci

/-- Check an optional auxiliary pin against `pred` whenever it is present in `env`. -/
def optAuxPinOk (env : Ix.Kernel.Env .anon) (role? : Option Ix.Kernel.Role)
    (pred : Ix.Kernel.ConstantInfo .anon → Bool) : Option Nat → Bool
  | none => true
  | some n => auxPinIfPresentOk env role? pred n

/-- Require an auxiliary pin `n` to be present in `env` AND satisfy `pred`. -/
def auxPinPresentAndOk (env : Ix.Kernel.Env .anon) (role? : Option Ix.Kernel.Role)
    (pred : Ix.Kernel.ConstantInfo .anon → Bool) (n : Nat) : Bool :=
  match envFindAux? env role? n with
  | none => false
  | some ci => pred ci

/-- Filter an optional auxiliary pin against `env`, preferring a role-table binding
when `role?` is bound in `t` and checking its structural signature in `env`. -/
def filterOptAuxPin (env : Ix.Kernel.Env .anon) (t : Ix.Kernel.RoleTable)
    (role? : Option Ix.Kernel.Role) (pred : Ix.Kernel.ConstantInfo .anon → Bool)
    (fallback : Option Nat) : Option Nat :=
  let cand : Option Nat :=
    match role?.bind t.addressOf? with
    | some a => some (addrNatK a)
    | none => fallback
  cand.filter (auxPinPresentAndOk env role? pred)

/-- Strict pins from the admitted role table (`S1-12`): identical to `pinsOfTable`
except `opaqueByValue := []` (no hardcoded D12/DR4 `opaqueByValue` pins). -/
def pinsOfTableStrict (t : Ix.Kernel.RoleTable) : Pins :=
  { pinsOfTable t with opaqueByValue := [] }

theorem pinsOfTableStrict_opaque_empty (t : Ix.Kernel.RoleTable) :
    (pinsOfTableStrict t).opaqueByValue = [] := rfl

/-- Structurally verify every non-`RoleTable` auxiliary pin in `pins` that is
present in the admitted kernel environment `env`, and require `opaqueByValue`
to be empty (`S1-12`):
- `opaqueByValue` is empty;
- every present `wordTypes` pin (`UInt8/16/32/64`) is a 0-level, 0-param, 1-ctor, 1-field inductive;
- every present `wordCtors` pin (`UIntN.ofBitVec`) is a 0-level, 0-param, 1-field constructor;
- `bitVecOfFin` (if present) is a 0-level, 1-param, 1-field constructor;
- `finMk` (if present) is a 0-level, 1-param, 2-field constructor;
- every present `wordOps` pin is a 0-level definition;
- `arrayMk` (if present) is a 1-level, 1-param, 1-field constructor;
- `listNil` (if present) is a 1-level, 1-param, 0-field constructor;
- `listCons` (if present) is a 1-level, 1-param, 2-field constructor;
- `prodMk` (if present) is a 2-level, 2-param, 2-field constructor;
- `stringOfByteArray` (if present) is a 0-level, 0-param, 2-field constructor;
- `byteArrayMk` (if present) is a 0-level, 0-param, 1-field constructor. -/
def verifyAuxPinsInEnv (env : Ix.Kernel.Env .anon) (pins : Pins) : Bool :=
  pins.opaqueByValue.isEmpty &&
  pins.wordTypes.all (fun (_, n) => auxPinIfPresentOk env none wordTypeInfoOk n) &&
  pins.wordCtors.all (fun (_, n) => auxPinIfPresentOk env none (ctorInfoOk 0 1 0) n) &&
  optAuxPinOk env none (ctorInfoOk 1 1 0) pins.bitVecOfFin &&
  optAuxPinOk env none (ctorInfoOk 1 2 0) pins.finMk &&
  pins.wordOps.all (fun (_, n) => auxPinIfPresentOk env none wordOpInfoOk n) &&
  optAuxPinOk env none (ctorInfoOk 1 1 1) pins.arrayMk &&
  optAuxPinOk env (some .listNil) (ctorInfoOk 1 0 1) pins.listNil &&
  optAuxPinOk env (some .listCons) (ctorInfoOk 1 2 1) pins.listCons &&
  optAuxPinOk env none (ctorInfoOk 2 2 2) pins.prodMk &&
  optAuxPinOk env none (ctorInfoOk 0 2 0) pins.stringOfByteArray &&
  optAuxPinOk env none (ctorInfoOk 0 1 0) pins.byteArrayMk

/-- Discover and structurally filter non-`RoleTable` auxiliary pins from the
admitted kernel environment `env` and role table `t` (`S1-12`): starts from
`pinsOfTableStrict t` (`opaqueByValue := []`), prefers role-table bindings for
`List.nil`/`List.cons` when present, and retains each auxiliary pin only if it
is present in `env` and satisfies its structural signature check. -/
def discoverAuxPinsFromEnv (env : Ix.Kernel.Env .anon) (t : Ix.Kernel.RoleTable) : Pins :=
  let base := pinsOfTableStrict t
  { base with
    opaqueByValue := []
    wordTypes := base.wordTypes.filter (fun (_, n) => auxPinPresentAndOk env none wordTypeInfoOk n)
    wordCtors := base.wordCtors.filter (fun (_, n) => auxPinPresentAndOk env none (ctorInfoOk 0 1 0) n)
    bitVecOfFin := filterOptAuxPin env t none (ctorInfoOk 1 1 0) base.bitVecOfFin
    finMk := filterOptAuxPin env t none (ctorInfoOk 1 2 0) base.finMk
    wordOps := base.wordOps.filter (fun (_, n) => auxPinPresentAndOk env none wordOpInfoOk n)
    arrayMk := filterOptAuxPin env t none (ctorInfoOk 1 1 1) base.arrayMk
    listNil := filterOptAuxPin env t (some .listNil) (ctorInfoOk 1 0 1) base.listNil
    listCons := filterOptAuxPin env t (some .listCons) (ctorInfoOk 1 2 1) base.listCons
    prodMk := filterOptAuxPin env t none (ctorInfoOk 2 2 2) base.prodMk
    stringOfByteArray := filterOptAuxPin env t none (ctorInfoOk 0 2 0) base.stringOfByteArray
    byteArrayMk := filterOptAuxPin env t none (ctorInfoOk 0 1 0) base.byteArrayMk }

private theorem auxPinIfPresentOk_of_presentAndOk {env : Ix.Kernel.Env .anon}
    {role? : Option Ix.Kernel.Role} {pred : Ix.Kernel.ConstantInfo .anon → Bool} {n : Nat}
    (h : auxPinPresentAndOk env role? pred n = true) :
    auxPinIfPresentOk env role? pred n = true := by
  unfold auxPinPresentAndOk at h
  unfold auxPinIfPresentOk
  cases hf : envFindAux? env role? n with
  | none => simp [hf] at h
  | some ci => simp [hf] at h ⊢; exact h

private theorem list_all_ifPresent_of_filter {α : Type} {env : Ix.Kernel.Env .anon}
    {role? : Option Ix.Kernel.Role} {pred : Ix.Kernel.ConstantInfo .anon → Bool}
    (xs : List (α × Nat)) :
    (xs.filter (fun (_, n) => auxPinPresentAndOk env role? pred n)).all
      (fun (_, n) => auxPinIfPresentOk env role? pred n) = true := by
  rw [List.all_eq_true]
  intro x hx
  have hmem := (List.mem_filter.mp hx).2
  exact auxPinIfPresentOk_of_presentAndOk hmem

private theorem optAuxPinOk_filterOptAuxPin (env : Ix.Kernel.Env .anon) (t : Ix.Kernel.RoleTable)
    (role? : Option Ix.Kernel.Role) (pred : Ix.Kernel.ConstantInfo .anon → Bool)
    (fallback : Option Nat) :
    optAuxPinOk env role? pred (filterOptAuxPin env t role? pred fallback) = true := by
  unfold filterOptAuxPin
  cases hcand : (match role?.bind t.addressOf? with | some a => some (addrNatK a) | none => fallback) with
  | none => rfl
  | some n =>
    simp only [Option.filter]
    cases hp : auxPinPresentAndOk env role? pred n with
    | false => rfl
    | true =>
      simpa [optAuxPinOk] using auxPinIfPresentOk_of_presentAndOk hp

theorem discoverAuxPinsFromEnv_opaque_empty (env : Ix.Kernel.Env .anon) (t : Ix.Kernel.RoleTable) :
    (discoverAuxPinsFromEnv env t).opaqueByValue = [] := rfl

/-- Every pin set produced by `discoverAuxPinsFromEnv` passes `verifyAuxPinsInEnv`. -/
theorem discoverAuxPinsFromEnv_verified (env : Ix.Kernel.Env .anon) (t : Ix.Kernel.RoleTable) :
    verifyAuxPinsInEnv env (discoverAuxPinsFromEnv env t) = true := by
  unfold verifyAuxPinsInEnv discoverAuxPinsFromEnv
  simp only [List.isEmpty_nil,
    list_all_ifPresent_of_filter, optAuxPinOk_filterOptAuxPin, Bool.and_self]

/-- `verifyAuxPinsInEnv` guarantees `opaqueByValue` is empty. -/
theorem verifyAuxPinsInEnv_opaque_empty {env : Ix.Kernel.Env .anon} {pins : Pins}
    (h : verifyAuxPinsInEnv env pins = true) : pins.opaqueByValue = [] := by
  unfold verifyAuxPinsInEnv at h
  simp only [Bool.and_eq_true] at h
  exact List.isEmpty_iff.mp h.1.1.1.1.1.1.1.1.1.1.1

/-- Every `wordTypes` pin retained by `discoverAuxPinsFromEnv` is present in `env`
as a 0-level, 0-param, 1-ctor, 1-field inductive. -/
theorem discoverAuxPinsFromEnv_wordTypes_present {env : Ix.Kernel.Env .anon}
    {t : Ix.Kernel.RoleTable} {w : Width} {n : Nat}
    (h : (w, n) ∈ (discoverAuxPinsFromEnv env t).wordTypes) :
    ∃ ci, envFindAux? env none n = some ci ∧ wordTypeInfoOk ci = true := by
  unfold discoverAuxPinsFromEnv at h
  have hp : auxPinPresentAndOk env none wordTypeInfoOk n = true := (List.mem_filter.mp h).2
  unfold auxPinPresentAndOk at hp
  cases hf : envFindAux? env none n with
  | none => simp [hf] at hp
  | some ci => rw [hf] at hp; exact ⟨ci, rfl, hp⟩

/-- Every `wordCtors` pin retained by `discoverAuxPinsFromEnv` is present in `env`
as a 0-level, 0-param, 1-field constructor. -/
theorem discoverAuxPinsFromEnv_wordCtors_present {env : Ix.Kernel.Env .anon}
    {t : Ix.Kernel.RoleTable} {w : Width} {n : Nat}
    (h : (w, n) ∈ (discoverAuxPinsFromEnv env t).wordCtors) :
    ∃ ci, envFindAux? env none n = some ci ∧ ctorInfoOk 0 1 0 ci = true := by
  unfold discoverAuxPinsFromEnv at h
  have hp : auxPinPresentAndOk env none (ctorInfoOk 0 1 0) n = true := (List.mem_filter.mp h).2
  unfold auxPinPresentAndOk at hp
  cases hf : envFindAux? env none n with
  | none => simp [hf] at hp
  | some ci => rw [hf] at hp; exact ⟨ci, rfl, hp⟩

private theorem filterOptAuxPin_present {env : Ix.Kernel.Env .anon} {t : Ix.Kernel.RoleTable}
    {role? : Option Ix.Kernel.Role} {pred : Ix.Kernel.ConstantInfo .anon → Bool}
    {fallback : Option Nat} {n : Nat}
    (h : filterOptAuxPin env t role? pred fallback = some n) :
    ∃ ci, envFindAux? env role? n = some ci ∧ pred ci = true := by
  unfold filterOptAuxPin at h
  cases hcand : (match role?.bind t.addressOf? with | some a => some (addrNatK a) | none => fallback) with
  | none => simp [hcand] at h
  | some m =>
    rw [hcand] at h
    simp only [Option.filter] at h
    cases hp : auxPinPresentAndOk env role? pred m with
    | false => simp [hp] at h
    | true =>
      simp only [hp, ↓reduceIte, Option.some.injEq] at h
      subst h
      unfold auxPinPresentAndOk at hp
      cases hf : envFindAux? env role? m with
      | none => simp [hf] at hp
      | some ci => rw [hf] at hp; exact ⟨ci, rfl, hp⟩

/-- If `discoverAuxPinsFromEnv` retains `listNil = some n`, it is present in `env`
as a 1-level, 1-param, 0-field constructor. -/
theorem discoverAuxPinsFromEnv_listNil_present {env : Ix.Kernel.Env .anon}
    {t : Ix.Kernel.RoleTable} {n : Nat}
    (h : (discoverAuxPinsFromEnv env t).listNil = some n) :
    ∃ ci, envFindAux? env (some .listNil) n = some ci ∧ ctorInfoOk 1 0 1 ci = true := by
  dsimp only [discoverAuxPinsFromEnv] at h
  exact filterOptAuxPin_present h

/-- If `discoverAuxPinsFromEnv` retains `listCons = some n`, it is present in `env`
as a 1-level, 1-param, 2-field constructor. -/
theorem discoverAuxPinsFromEnv_listCons_present {env : Ix.Kernel.Env .anon}
    {t : Ix.Kernel.RoleTable} {n : Nat}
    (h : (discoverAuxPinsFromEnv env t).listCons = some n) :
    ∃ ci, envFindAux? env (some .listCons) n = some ci ∧ ctorInfoOk 1 2 1 ci = true := by
  dsimp only [discoverAuxPinsFromEnv] at h
  exact filterOptAuxPin_present h

/-- If `discoverAuxPinsFromEnv` retains `prodMk = some n`, it is present in `env`
as a 2-level, 2-param, 2-field constructor. -/
theorem discoverAuxPinsFromEnv_prodMk_present {env : Ix.Kernel.Env .anon}
    {t : Ix.Kernel.RoleTable} {n : Nat}
    (h : (discoverAuxPinsFromEnv env t).prodMk = some n) :
    ∃ ci, envFindAux? env none n = some ci ∧ ctorInfoOk 2 2 2 ci = true := by
  dsimp only [discoverAuxPinsFromEnv] at h
  exact filterOptAuxPin_present h

/-- If `discoverAuxPinsFromEnv` retains `arrayMk = some n`, it is present in `env`
as a 1-level, 1-param, 1-field constructor. -/
theorem discoverAuxPinsFromEnv_arrayMk_present {env : Ix.Kernel.Env .anon}
    {t : Ix.Kernel.RoleTable} {n : Nat}
    (h : (discoverAuxPinsFromEnv env t).arrayMk = some n) :
    ∃ ci, envFindAux? env none n = some ci ∧ ctorInfoOk 1 1 1 ci = true := by
  dsimp only [discoverAuxPinsFromEnv] at h
  exact filterOptAuxPin_present h

end IxCC.Src.KernelFront

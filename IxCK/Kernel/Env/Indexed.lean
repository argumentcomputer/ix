module

public import IxCK.Kernel.Env.KeyTrie
public import IxCK.Kernel.Checker.EqFast
public import IxCK.Kernel.CoreDefs
public import IxCK.Kernel.StdAxioms
public import IxCK.Kernel.Roles
public import IxCK.Kernel.Checker

@[expose] public section

/-!
# Persistent `KeyTrie`-backed immutable `FinalTrie` environment (3.2)

Replaces O(N) `Env.find?` linear association-list scans with a single immutable
`FinalTrie md := KeyTrie md (Nat × ConstantInfo md)` where every installed
constant carries a 1-based installation counter `c ≥ 1`, paired with a monotonic
visibility ceiling `limit : Nat` (`c ≤ limit`).

Key properties:
* **Single immutable pointer**: checking declarations advances only `limit`
  (`slotAdvance?`), keeping the `FinalTrie` pointer constant across declarations
  to maximize Formal Aiur global trace memoization.
* **Temporary overlays**: rare intermediate environments inside inductive
  checking use `FinalTrie.overlay` (counter `0`), which satisfies `0 ≤ limit`
  for every `limit` without mutating any 1-based slot.
* **Zero `Std.HashMap`/`Std.HashSet`/`UInt64` hashing, zero `DecidableEq`, zero
  wildcard join-point closures**: every helper below is pure first-order
  single-scrutinee recursion over `(final, limit)` and `KeyTrie`.

Correctness and agreement with `Env.find?` are proved in
`IxCK/Kernel/Verify/IndexedEnv.lean`.
-/

namespace Ix.Kernel

/-- Single immutable trie mapping each constant key to `(installCounter, ConstantInfo)`.
Installed constants carry 1-based counters `1, 2, ...`; temporary overlays use
counter `0` (visible at every `limit`). -/
abbrev FinalTrie (md : Mode) := KeyTrie md (Nat × ConstantInfo md)

/-- Lookup in `final` restricted to constants installed at or below `limit`. -/
@[inline] def indexedFind? (final : FinalTrie md) (limit : Nat) (k : Key md) :
    Option (ConstantInfo md) :=
  match final.find? k with
  | some (c, ci) => if c ≤ limit then some ci else none
  | none => none

/-- Lookup a structure projection table entry via `indexedFind?`. -/
@[inline] def indexedFindProj? (final : FinalTrie md) (limit : Nat)
    (structName : Key md) (idx : Nat) : Option (ProjEntry md) :=
  match indexedFind? final limit (projTableName structName) with
  | none => none
  | some ci =>
    match ci with
    | .projInfo tbl => if idx < tbl.numFields then some (tbl.entry idx) else none
    | .axiomInfo _ => none | .defnInfo _ _ _ => none | .thmInfo _ _ => none
    | .indInfo _ _ => none | .ctorInfo _ _ _ => none | .recInfo _ _ _ _ => none

/-- Overlay one temporary constant at counter `0` (visible at every `limit`). -/
@[inline] def FinalTrie.overlay (final : FinalTrie md) (ci : ConstantInfo md) :
    FinalTrie md :=
  final.insert ci.name (0, ci)

/-- Overlay a head-first list of temporary constants (head wins, matching `Env.consts`). -/
def FinalTrie.overlayList (final : FinalTrie md) : List (ConstantInfo md) → FinalTrie md
  | [] => final
  | ci :: rest => (final.overlayList rest).overlay ci

/-- Build a persistent `FinalTrie` agreeing with `env₀` at `limit = 0`
unconditionally (head entries of `env₀.consts` win, matching `Env.find?`). -/
def mkTrieOfEnv (env₀ : Env md) : FinalTrie md :=
  FinalTrie.overlayList KeyTrie.empty env₀.consts

/-- Insert constants in order starting at 1-based counter `next`, preserving the
first occurrence of any key so existing prefix entries are never overwritten. -/
def mkFinalTrieGo (t : FinalTrie md) (next : Nat) :
    List (ConstantInfo md) → FinalTrie md
  | [] => t
  | ci :: rest =>
    let t' := if (t.find? ci.name).isNone then t.insert ci.name (next, ci) else t
    mkFinalTrieGo t' (next + 1) rest

/-- Build a single immutable `FinalTrie` whose first `env₀.consts.length` slots
match `env₀.find?` unconditionally and whose remaining slots hold `plannedNew`
at counters `env₀.consts.length + 1, ...` in installation order. -/
def mkFinalTrieFrom (env₀ : Env md) (plannedNew : List (ConstantInfo md)) :
    FinalTrie md :=
  mkFinalTrieGo (mkFinalTrieGo KeyTrie.empty 1 env₀.consts)
    (env₀.consts.length + 1) plannedNew

/-- Build a single immutable `FinalTrie` from chronological installed constants
(counters `1, 2, ...`, empty at `limit = 0`). -/
def mkFinalTrie (planned : List (ConstantInfo md)) : FinalTrie md :=
  mkFinalTrieGo KeyTrie.empty 1 planned

/-- Verify that installing `ci` matches the next pre-allocated slot `limit + 1`
in `final`, advancing `limit` without mutating `final` (zero `ConstantInfo.decEq`). -/
@[inline] def slotAdvance? (final : FinalTrie md) (limit : Nat)
    (ci : ConstantInfo md) : Option Nat :=
  match final.find? ci.name with
  | none => none
  | some p =>
    if Nat.beq p.1 (limit + 1) && constantInfoEqFO p.2 ci then some (limit + 1) else none

/-- Advance `limit` across a chronological list of newly installed constants. -/
def slotAdvanceList? (final : FinalTrie md) (limit : Nat) :
    List (ConstantInfo md) → Option Nat
  | [] => some limit
  | ci :: rest =>
    match slotAdvance? final limit ci with
    | some limit' => slotAdvanceList? final limit' rest
    | none => none

/-- Advance `limit` across a head-first prefix of newly prepended constants
(oldest first, matching `Env.consts` prepend order). -/
def slotAdvanceRev? (final : FinalTrie md) (limit : Nat) (addedHeadFirst : List (ConstantInfo md)) :
    Option Nat :=
  slotAdvanceList? final limit addedHeadFirst.reverse

/-! ## First-order `(final, limit)` environment helpers -/

/-- Maximum installation slot required by `.lit (.natVal _)` in `final`
(1-argument function of `final` only, memoized once per shard). -/
def maxNatLitSlotFinal (final : FinalTrie md) : Option Nat :=
  match final.find? natName with
  | none => none
  | some p0 =>
    match final.find? natZeroName with
    | none => none
    | some p1 =>
      let m1 := if Nat.ble p0.1 p1.1 then p1.1 else p0.1
      match final.find? natSuccName with
      | none => none
      | some p2 => some (if Nat.ble m1 p2.1 then p2.1 else m1)

/-- Maximum installation slot required by `.lit (.strVal _)` in `final`
(1-argument function of `final` only, memoized once per shard). -/
def maxStrLitSlotFinal (final : FinalTrie md) : Option Nat :=
  match maxNatLitSlotFinal final with
  | none => none
  | some m0 =>
    match final.find? stringName with
    | none => none
    | some p1 =>
      let m1 := if Nat.ble m0 p1.1 then p1.1 else m0
      match final.find? stringOfListName with
      | none => none
      | some p2 =>
        let m2 := if Nat.ble m1 p2.1 then p2.1 else m1
        match final.find? listName with
        | none => none
        | some p3 =>
          let m3 := if Nat.ble m2 p3.1 then p3.1 else m2
          match final.find? listNilName with
          | none => none
          | some p4 =>
            let m4 := if Nat.ble m3 p4.1 then p4.1 else m3
            match final.find? listConsName with
            | none => none
            | some p5 =>
              let m5 := if Nat.ble m4 p5.1 then p5.1 else m4
              match final.find? charName with
              | none => none
              | some p6 =>
                let m6 := if Nat.ble m5 p6.1 then p6.1 else m5
                match final.find? charOfNatName with
                | none => none
                | some p7 => some (if Nat.ble m6 p7.1 then p7.1 else m6)

/-- Limit-free maximum constant installation slot in `e` under `final`
(pure structural recursion, explicit 10 constructors). Because `limit` is absent
from the recursive signature, subexpressions memoize across all declarations in
a shard under the single immutable `FinalTrie` pointer. -/
def maxConstSlotFinal (final : FinalTrie md) : Expr md → Option Nat
  | .bvar _ => some 0
  | .sort _ => some 0
  | .lit l =>
    match l with
    | .natVal _ => maxNatLitSlotFinal final
    | .strVal _ => maxStrLitSlotFinal final
  | .const n _ =>
    match final.find? n with
    | none => none
    | some p => some p.1
  | .fvar _ ty => maxConstSlotFinal final ty
  | .app f a =>
    match maxConstSlotFinal final f with
    | none => none
    | some mf =>
      match maxConstSlotFinal final a with
      | none => none
      | some ma => some (if Nat.ble mf ma then ma else mf)
  | .lam ty body _ =>
    match maxConstSlotFinal final ty with
    | none => none
    | some mt =>
      match maxConstSlotFinal final body with
      | none => none
      | some mb => some (if Nat.ble mt mb then mb else mt)
  | .forallE ty body _ =>
    match maxConstSlotFinal final ty with
    | none => none
    | some mt =>
      match maxConstSlotFinal final body with
      | none => none
      | some mb => some (if Nat.ble mt mb then mb else mt)
  | .letE ty val body _ =>
    match maxConstSlotFinal final ty with
    | none => none
    | some mt =>
      match maxConstSlotFinal final val with
      | none => none
      | some mv =>
        let m1 := if Nat.ble mt mv then mv else mt
        match maxConstSlotFinal final body with
        | none => none
        | some mb => some (if Nat.ble m1 mb then mb else m1)
  | .proj s _ e =>
    match final.find? s with
    | none => none
    | some ps =>
      match maxConstSlotFinal final e with
      | none => none
      | some me => some (if Nat.ble ps.1 me then me else ps.1)

/-- 1-word encoded optional slot lookup (`0` = missing, `slot + 1` = present). -/
@[inline] def findSlot1 (final : FinalTrie md) (k : Key md) : Nat :=
  match final.find? k with
  | none => 0
  | some p => p.1 + 1

/-- Combine two 1-word encoded optional slots (`0` = missing, `m + 1` = slot `m`). -/
def slotMax1 (a b : Nat) : Nat :=
  if Nat.beq a 0 then 0
  else if Nat.beq b 0 then 0
  else if Nat.ble a b then b else a

/-- 1-word encoded maximum installation slot required by `.lit (.natVal _)` in `final`
(`0` = missing, `m + 1` = slot `m`, memoized once per shard). -/
def maxNatLitSlotFinalNat (final : FinalTrie md) : Nat :=
  slotMax1 (slotMax1 (findSlot1 final natName) (findSlot1 final natZeroName))
    (findSlot1 final natSuccName)

/-- 1-word encoded maximum installation slot required by `.lit (.strVal _)` in `final`
(`0` = missing, `m + 1` = slot `m`, memoized once per shard). -/
def maxStrLitSlotFinalNat (final : FinalTrie md) : Nat :=
  slotMax1
    (slotMax1
      (slotMax1
        (slotMax1
          (slotMax1
            (slotMax1
              (slotMax1 (maxNatLitSlotFinalNat final) (findSlot1 final stringName))
              (findSlot1 final stringOfListName))
            (findSlot1 final listName))
          (findSlot1 final listNilName))
        (findSlot1 final listConsName))
      (findSlot1 final charName))
    (findSlot1 final charOfNatName)

/-- Limit-free 1-word maximum constant installation slot in `e` under `final`
(`0` = missing constant, `m + 1` = all constants resolve with max slot `m`).
Uses outlined `slotMax1` on hot `.app`/`.lam`/`.forallE` arms so
`@[circuit_split_fastpath]` outlines cold `.letE`/`.proj` arms. -/
def maxConstSlotFinalNat (final : FinalTrie md) : Expr md → Nat
  | .bvar _ => 1
  | .sort _ => 1
  | .lit l =>
    match l with
    | .natVal _ => maxNatLitSlotFinalNat final
    | .strVal _ => maxStrLitSlotFinalNat final
  | .const n _ => findSlot1 final n
  | .fvar _ ty => maxConstSlotFinalNat final ty
  | .app f a =>
    slotMax1 (maxConstSlotFinalNat final f) (maxConstSlotFinalNat final a)
  | .lam ty body _ =>
    slotMax1 (maxConstSlotFinalNat final ty) (maxConstSlotFinalNat final body)
  | .forallE ty body _ =>
    slotMax1 (maxConstSlotFinalNat final ty) (maxConstSlotFinalNat final body)
  | .letE ty val body _ =>
    slotMax1 (slotMax1 (maxConstSlotFinalNat final ty) (maxConstSlotFinalNat final val))
      (maxConstSlotFinalNat final body)
  | .proj s _ e =>
    slotMax1 (findSlot1 final s) (maxConstSlotFinalNat final e)

/-- Indexed twin of `Expr.constsResolve`, backed by limit-free 1-word
`maxConstSlotFinalNat` checked once against `limit`. -/
def constsResolveIdx (final : FinalTrie md) (limit : Nat) (e : Expr md) : Bool :=
  let r := maxConstSlotFinalNat final e
  if Nat.beq r 0 then false else Nat.ble (r - 1) limit

/-- Indexed twin of `natLitSupported` (zero `Expr.decEq` / `Key.decEq`). -/
def natLitSupportedIdx (final : FinalTrie md) (limit : Nat) : Bool :=
  natIndOkFO (indexedFind? final limit natName) &&
    natZeroOkFO (indexedFind? final limit natZeroName) &&
    natSuccOkFO (indexedFind? final limit natSuccName)

/-- Indexed twin of `strLitSupported` (zero `Expr.decEq` / `Key.decEq` / `Level.decEq`). -/
def strLitSupportedIdx (final : FinalTrie md) (limit : Nat) : Bool :=
  natLitSupportedIdx final limit &&
    simpleTypeOneOkFO (indexedFind? final limit stringName) &&
    stringOfListTyOkFO (indexedFind? final limit stringOfListName) &&
    listTyOkFO (indexedFind? final limit listName) &&
    listNilTyOkFO (indexedFind? final limit listNilName) &&
    listConsTyOkFO (indexedFind? final limit listConsName) &&
    simpleTypeOneOkFO (indexedFind? final limit charName) &&
    charOfNatTyOkFO (indexedFind? final limit charOfNatName)

/-- Indexed twin of `litToCtorIfNat` (explicit 10 constructors). -/
def litToCtorIfNatIdx (final : FinalTrie md) (limit : Nat) : Expr md → Expr md
  | .lit l =>
    match l with
    | .natVal n =>
      if natLitSupportedIdx final limit then natLitToConstructor n else .lit (.natVal n)
    | .strVal s => .lit (.strVal s)
  | .bvar i => .bvar i
  | .fvar i ty => .fvar i ty
  | .sort u => .sort u
  | .const n us => .const n us
  | .app f a => .app f a
  | .lam t b m => .lam t b m
  | .forallE t b m => .forallE t b m
  | .letE t v b l => .letE t v b l
  | .proj s i e => .proj s i e

/-- Indexed twin of `isCtorApp`. -/
def isCtorAppIdx (final : FinalTrie md) (limit : Nat) (e : Expr md) : Bool :=
  match e.getAppFn with
  | .const c _ =>
    match indexedFind? final limit c with
    | none => false
    | some ci =>
      match ci with
      | .ctorInfo _ _ _ => true
      | .axiomInfo _ => false | .defnInfo _ _ _ => false | .thmInfo _ _ => false
      | .indInfo _ _ => false | .recInfo _ _ _ _ => false | .projInfo _ => false
  | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .app _ _ => false
  | .lam _ _ _ => false | .forallE _ _ _ => false | .letE _ _ _ _ => false
  | .lit _ => false | .proj _ _ _ => false

/-- Indexed twin of `isUnitLikeTy` (zero `Key.decEq`, explicit single-level matches). -/
def isUnitLikeTyIdx (final : FinalTrie md) (limit : Nat) : Expr md → Bool
  | .const c _ =>
    keyEqFO c punitName &&
    (match indexedFind? final limit punitName with
      | none => false
      | some ci =>
        match ci with
        | .indInfo _ _ => true
        | .axiomInfo _ => false | .defnInfo _ _ _ => false | .thmInfo _ _ => false
        | .ctorInfo _ _ _ => false | .recInfo _ _ _ _ => false | .projInfo _ => false) &&
    (match indexedFind? final limit punitRecName with
      | none => false
      | some ci =>
        match ci with
        | .recInfo _ mI rP rules =>
          match rules with
          | [] => false
          | r :: rest =>
            match rest with
            | [] => Nat.beq mI rP && Nat.beq r.nfields 0
            | _ :: _ => false
        | .axiomInfo _ => false | .defnInfo _ _ _ => false | .thmInfo _ _ => false
        | .indInfo _ _ => false | .ctorInfo _ _ _ => false | .projInfo _ => false)
  | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .app _ _ => false
  | .lam _ _ _ => false | .forallE _ _ _ => false | .letE _ _ _ _ => false
  | .lit _ => false | .proj _ _ _ => false

/-- Indexed twin of `unfoldDefinition`, using O(k) `Expr.getAppArgsFast` and `exprInstLevelParamsFO`. -/
def unfoldDefinitionIdx (final : FinalTrie md) (limit : Nat) (e : Expr md) :
    Option (Expr md) :=
  match e.getAppFn with
  | .const n us =>
    match indexedFind? final limit n with
    | none => none
    | some ci =>
      match ci with
      | .defnInfo cv value _ =>
        if Nat.beq us.length cv.levelParams.length then
          some (Expr.mkAppN (exprInstLevelParamsFO cv.levelParams us value)
            e.getAppArgsFast)
        else none
      | .axiomInfo _ => none | .thmInfo _ _ => none | .indInfo _ _ => none
      | .ctorInfo _ _ _ => none | .recInfo _ _ _ _ => none | .projInfo _ => none
  | .bvar _ => none | .fvar _ _ => none | .sort _ => none | .app _ _ => none
  | .lam _ _ _ => none | .forallE _ _ _ => none | .letE _ _ _ _ => none
  | .lit _ => none | .proj _ _ _ => none

/-- Indexed twin of `unfoldableHead`. -/
def unfoldableHeadIdx (final : FinalTrie md) (limit : Nat) (e : Expr md) : Bool :=
  match e.getAppFn with
  | .const n us =>
    match indexedFind? final limit n with
    | none => false
    | some ci =>
      match ci with
      | .defnInfo cv _ _ => Nat.beq us.length cv.levelParams.length
      | .axiomInfo _ => false | .thmInfo _ _ => false | .indInfo _ _ => false
      | .ctorInfo _ _ _ => false | .recInfo _ _ _ _ => false | .projInfo _ => false
  | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .app _ _ => false
  | .lam _ _ _ => false | .forallE _ _ _ => false | .letE _ _ _ _ => false
  | .lit _ => false | .proj _ _ _ => false

/-- Indexed twin of `headHint`. -/
def headHintIdx (final : FinalTrie md) (limit : Nat) (e : Expr md) : ReducibilityHint :=
  match e.getAppFn with
  | .const n _ =>
    match indexedFind? final limit n with
    | none => .opaque
    | some ci =>
      match ci with
      | .defnInfo _ _ hint => hint
      | .axiomInfo _ => .opaque | .thmInfo _ _ => .opaque | .indInfo _ _ => .opaque
      | .ctorInfo _ _ _ => .opaque | .recInfo _ _ _ _ => .opaque | .projInfo _ => .opaque
  | .bvar _ => .opaque | .fvar _ _ => .opaque | .sort _ => .opaque | .app _ _ => .opaque
  | .lam _ _ _ => .opaque | .forallE _ _ _ => .opaque | .letE _ _ _ _ => .opaque
  | .lit _ => .opaque | .proj _ _ _ => .opaque

/-- Merged single-lookup delta header for `defeqCoreFast`: captures the
reducibility hint and unfolding payload in ONE `indexedFind?` walk, deferring
level substitution and spine re-application until a side is actually unfolded. -/
structure UnfoldInfo (md : Mode) where
  hint : ReducibilityHint
  levelParams : List LevelParam
  us : List Level
  value : Expr md

/-- Single-lookup delta head check replacing separate `unfoldableHeadIdx`,
`headHintIdx`, and `unfoldDefinitionIdx` lookups. -/
def unfoldInfoIdx (final : FinalTrie md) (limit : Nat) (e : Expr md) :
    Option (UnfoldInfo md) :=
  match e.getAppFn with
  | .const n us =>
    match indexedFind? final limit n with
    | none => none
    | some ci =>
      match ci with
      | .defnInfo cv value hint =>
        if Nat.beq us.length cv.levelParams.length then
          some ⟨hint, cv.levelParams, us, value⟩
        else none
      | .axiomInfo _ => none | .thmInfo _ _ => none | .indInfo _ _ => none
      | .ctorInfo _ _ _ => none | .recInfo _ _ _ _ => none | .projInfo _ => none
  | .bvar _ => none | .fvar _ _ => none | .sort _ => none | .app _ _ => none
  | .lam _ _ _ => none | .forallE _ _ _ => none | .letE _ _ _ _ => none
  | .lit _ => none | .proj _ _ _ => none

/-- Materialize a validated `UnfoldInfo` delta reduct on `e`. -/
@[inline] def applyUnfoldInfo (info : UnfoldInfo md) (e : Expr md) : Expr md :=
  Expr.mkAppN (exprInstLevelParamsFO info.levelParams info.us info.value) e.getAppArgsFast

/-- Indexed twin of `natOpCod` (zero `Key.decEq` / `Expr.decEq`). -/
def natOpCodIdx (final : FinalTrie md) (limit : Nat) (c : Key md) (e : Expr md) : Bool :=
  if keyEqFO c natBeqName || keyEqFO c natBleName then
    isConstNilFO boolName e &&
    (match indexedFind? final limit boolName with
     | some ci => ci.toConstantVal.levelParams.isEmpty &&
         isSortOneFO ci.toConstantVal.type
     | none => false)
  else isConstNilFO natName e

/-- Indexed twin of `natOpTyPinned` (zero `Key.decEq` / `Expr.decEq`). -/
def natOpTyPinnedIdx (final : FinalTrie md) (limit : Nat) (c : Key md) (ty : Expr md) : Bool :=
  if keyEqFO c natPredName then
    match ty with
    | .forallE dom body _ =>
      isConstNilFO natName dom && natOpCodIdx final limit c body
    | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .const _ _ => false
    | .app _ _ => false | .lam _ _ _ => false | .letE _ _ _ _ => false
    | .lit _ => false | .proj _ _ _ => false
  else
    match ty with
    | .forallE dom inner _ =>
      isConstNilFO natName dom &&
      match inner with
      | .forallE dom2 body _ =>
        isConstNilFO natName dom2 && natOpCodIdx final limit c body
      | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .const _ _ => false
      | .app _ _ => false | .lam _ _ _ => false | .letE _ _ _ _ => false
      | .lit _ => false | .proj _ _ _ => false
    | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .const _ _ => false
    | .app _ _ => false | .lam _ _ _ => false | .letE _ _ _ _ => false
    | .lit _ => false | .proj _ _ _ => false

/-- Indexed twin of `natOpStoredOk`. -/
def natOpStoredOkIdx (final : FinalTrie md) (limit : Nat) (n : Key md) : Bool :=
  match indexedFind? final limit n with
  | none => false
  | some ci =>
    match ci with
    | .defnInfo cv _ _ => cv.levelParams.isEmpty && natOpTyPinnedIdx final limit n cv.type
    | .axiomInfo _ => false | .thmInfo _ _ => false | .indInfo _ _ => false
    | .ctorInfo _ _ _ => false | .recInfo _ _ _ _ => false | .projInfo _ => false

/-- First-order twin of `Rules.natAddTyOk` (zero `Expr.decEq`, zero wildcards). -/
def natAddTyOkFO : Option (ConstantInfo md) → Bool
  | none => false
  | some ci =>
    match ci with
    | .defnInfo cv _ _ =>
      cv.levelParams.isEmpty &&
      (match cv.type with
       | .forallE d₁ body₁ mb =>
         isConstNilFO natName d₁ && mb.pw.isNever &&
         (match body₁ with
          | .forallE d₂ c _ => isConstNilFO natName d₂ && isConstNilFO natName c
          | .bvar _ => false | .fvar _ _ => false | .sort _ => false
          | .const _ _ => false | .app _ _ => false | .lam _ _ _ => false
          | .letE _ _ _ _ => false | .lit _ => false | .proj _ _ _ => false)
       | .bvar _ => false | .fvar _ _ => false | .sort _ => false
       | .const _ _ => false | .app _ _ => false | .lam _ _ _ => false
       | .letE _ _ _ _ => false | .lit _ => false | .proj _ _ _ => false)
    | .axiomInfo _ => false | .thmInfo _ _ => false | .indInfo _ _ => false
    | .ctorInfo _ _ _ => false | .recInfo _ _ _ _ => false | .projInfo _ => false

/-- Indexed check of `Rules.natAddTyOk (env.find? natAddName)`. -/
def natAddTyOkIdx (final : FinalTrie md) (limit : Nat) : Bool :=
  natAddTyOkFO (indexedFind? final limit natAddName)

/-- First-order check that every expression in `es` resolves in `(final, limit)`. -/
def allExprsResolveIdx (final : FinalTrie md) (limit : Nat) : List (Expr md) → Bool
  | [] => true
  | e :: rest => constsResolveIdx final limit e && allExprsResolveIdx final limit rest

/-- First-order check that every key in `ks` is stored as a 0-level-param definition. -/
def allNatOpDefsEmptyIdx (final : FinalTrie md) (limit : Nat) : List (Key md) → Bool
  | [] => true
  | n :: rest =>
    (match indexedFind? final limit n with
      | none => false
      | some ci =>
        match ci with
        | .defnInfo cv _ _ => cv.levelParams.isEmpty
        | .axiomInfo _ => false | .thmInfo _ _ => false | .indInfo _ _ => false
        | .ctorInfo _ _ _ => false | .recInfo _ _ _ _ => false | .projInfo _ => false) &&
    allNatOpDefsEmptyIdx final limit rest

/-- First-order check that every key in `ks` passes `natOpStoredOkIdx`. -/
def allNatOpStoredOkIdx (final : FinalTrie md) (limit : Nat) : List (Key md) → Bool
  | [] => true
  | n :: rest => natOpStoredOkIdx final limit n && allNatOpStoredOkIdx final limit rest

/-- Indexed twin of `natOpGuard` (first-order, zero closures, zero `Key.decEq`). -/
def natOpGuardIdx (final : FinalTrie md) (limit : Nat) (c : Key md) : Bool :=
  natLitSupportedIdx final limit &&
  allNatOpDefsEmptyIdx final limit (natOpDepsFO c) &&
  (if keyEqFO c natBeqName || keyEqFO c natBleName || keyListContainsFO natDivModNames c then
    (match indexedFind? final limit boolTrueName with
      | some ci => ci.toConstantVal.levelParams.isEmpty
      | none => false) &&
    (match indexedFind? final limit boolFalseName with
      | some ci => ci.toConstantVal.levelParams.isEmpty
      | none => false)
   else true)

/-- Indexed twin of `natOpStored`. -/
def natOpStoredIdx (final : FinalTrie md) (limit : Nat) (c : Key md) : Bool :=
  match indexedFind? final limit c with
  | none => false
  | some ci =>
    match ci with
    | .defnInfo _ _ _ => true
    | .axiomInfo _ => false | .thmInfo _ _ => false | .indInfo _ _ => false
    | .ctorInfo _ _ _ => false | .recInfo _ _ _ _ => false | .projInfo _ => false

/-- Indexed twin of `towerSlotsAll` (first-order, zero closures). -/
def towerSlotsAllIdx (final : FinalTrie md) (limit : Nat) (T : Key md) : Nat → Bool
  | 0 => true
  | n + 1 => towerSlotsAllIdx final limit T n && (indexedFindProj? final limit T n).isSome

/-- Indexed twin of `recSlotsAll` (first-order, zero closures). -/
def recSlotsAllIdx (final : FinalTrie md) (limit : Nat) (T : Key md) : Nat → Bool
  | 0 => true
  | n + 1 =>
    recSlotsAllIdx final limit T n &&
    (match indexedFind? final limit (projFnName T n) with
      | none => false
      | some ci =>
        match ci with
        | .recInfo _ _ _ _ => true
        | .axiomInfo _ => false | .defnInfo _ _ _ => false | .thmInfo _ _ => false
        | .indInfo _ _ => false | .ctorInfo _ _ _ => false | .projInfo _ => false)

/-- First-order accumulator for tower projections `[.proj T 0 b, ..., .proj T (n-1) b] ++ acc`. -/
def etaProjsTowerAcc (T : Key md) (b : Expr md) : Nat → List (Expr md) → List (Expr md)
  | 0, acc => acc
  | n + 1, acc => etaProjsTowerAcc T b n (Expr.proj T n b :: acc)

/-- First-order accumulator for recursor projections `[projFnName T j us (targs ++ [b]), ...] ++ acc`. -/
def etaProjsRecAcc (T : Key md) (us : List Level) (targs : List (Expr md)) (b : Expr md) :
    Nat → List (Expr md) → List (Expr md)
  | 0, acc => acc
  | n + 1, acc =>
    etaProjsRecAcc T us targs b n
      (Expr.mkAppN (.const (projFnName T n) us) (targs ++ [b]) :: acc)

/-- Indexed twin of `etaProjs` (first-order, zero closures). -/
def etaProjsIdx (final : FinalTrie md) (limit : Nat) (T : Key md) (us : List Level)
    (targs : List (Expr md)) (b : Expr md) (nF : Nat) : List (Expr md) :=
  if towerSlotsAllIdx final limit T nF then
    etaProjsTowerAcc T b nF []
  else
    etaProjsRecAcc T us targs b nF []

/-- Indexed twin of `etaCtorShape`, using O(k) `Expr.getAppArgsFast`. -/
def etaCtorShapeIdx (final : FinalTrie md) (limit : Nat) (a : Expr md) : Bool :=
  match a.getAppFn with
  | .const c _ =>
    match indexedFind? final limit c with
    | none => false
    | some ci =>
      match ci with
      | .ctorInfo _ cnP cnF => Nat.beq a.getAppArgsFast.length (cnP + cnF)
      | .axiomInfo _ => false | .defnInfo _ _ _ => false | .thmInfo _ _ => false
      | .indInfo _ _ => false | .recInfo _ _ _ _ => false | .projInfo _ => false
  | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .app _ _ => false
  | .lam _ _ _ => false | .forallE _ _ _ => false | .letE _ _ _ _ => false
  | .lit _ => false | .proj _ _ _ => false

/-- Indexed twin of `etaFabArgsE`. -/
def etaFabArgsEIdx (final : FinalTrie md) (limit : Nat) (T : Key md) (ust : List Level)
    (targs : List (Expr md)) (major : Expr md) (nF : Nat) : List (Expr md) :=
  targs ++ etaProjsIdx final limit T ust targs major nF

/-- First-order check that `exprSubstConst0FO c annVal h` resolves in `(final, limit)` for all `h ∈ hyps`. -/
def allHypsSubstResolveIdx (final : FinalTrie md) (limit : Nat) (c : Key md) (annVal : Expr md) :
    List (Expr md) → Bool
  | [] => true
  | h :: rest =>
    constsResolveIdx final limit (exprSubstConst0FO c annVal h) &&
    allHypsSubstResolveIdx final limit c annVal rest

/-- Indexed twin of `divModCertGuard` (first-order, zero closures, zero `DecidableEq`). -/
def divModCertGuardIdx (final : FinalTrie md) (limit : Nat) (c : Key md)
    (annVal : Expr md) (hyps : List (Expr md)) (eqE proof : Expr md) : Bool :=
  let sp := exprSubstConstAllFO c annVal proof
  looseBVarsBoundedFO 0 sp &&
  !hasFvarFO sp &&
  exprAllLevelParamsDefinedFO [] sp &&
  constsResolveIdx final limit sp &&
  allHypsSubstResolveIdx final limit c annVal hyps &&
  constsResolveIdx final limit (exprSubstConst0FO c annVal eqE)

/-- Indexed twin of `divModEnvGuard` (first-order, zero closures, zero `DecidableEq`). -/
def divModEnvGuardIdx (final : FinalTrie md) (limit : Nat) (c : Key md) : Bool :=
  natOpGuardIdx final limit c && allNatOpStoredOkIdx final limit (natOpDepsFO c) &&
  optIsEqAFO (indexedFind? final limit eqName) &&
  (match indexedFind? final limit boolTrueName with
    | some ci => isConstNilFO boolName ci.toConstantVal.type
    | none => false) &&
  (match indexedFind? final limit boolFalseName with
    | some ci => isConstNilFO boolName ci.toConstantVal.type
    | none => false)

/-- First-order zip check for `divModCertsGuardIdx` (nested single-scrutinee `match`). -/
def allDivModCertsGuardIdx (final : FinalTrie md) (limit : Nat) (c : Key md) (annVal : Expr md) :
    List (List (Expr md) × Expr md) → List (Expr md) → Bool
  | [], _ => true
  | stmt :: srest, proofs =>
    match proofs with
    | [] => true
    | proof :: prest =>
      divModCertGuardIdx final limit c annVal stmt.1 stmt.2 proof &&
      allDivModCertsGuardIdx final limit c annVal srest prest

/-- Indexed twin of `divModCertsGuard` (first-order, zero closures). -/
def divModCertsGuardIdx (proofs : List (Expr md)) (final : FinalTrie md) (limit : Nat)
    (c : Key md) (annVal : Expr md) : Bool :=
  allDivModCertsGuardIdx final limit c annVal (divModCertStmtsFO c) proofs

/-- Indexed twin of `stdAxiomOk` (zero `ConstantInfo.decEq` / `ConstantVal.matchesPin`). -/
def stdAxiomOkIdx (final : FinalTrie md) (limit : Nat) (cvA : ConstantVal md) : Bool :=
  if keyEqFO cvA.name propextName then
    optIsEqAFO (indexedFind? final limit eqName) &&
    (match indexedFind? final limit iffName with
     | none => false
     | some ci =>
       match ci with
       | .indInfo cvI _ => constantValMatchesPinFO cvI iffA.toConstantVal
       | .axiomInfo _ => false | .defnInfo _ _ _ => false | .thmInfo _ _ => false
       | .ctorInfo _ _ _ => false | .recInfo _ _ _ _ => false | .projInfo _ => false) &&
    (match indexedFind? final limit iffIntroName with
     | none => false
     | some ci =>
       match ci with
       | .ctorInfo cvIi nP nF =>
         Nat.beq nP 2 && Nat.beq nF 2 && constantValMatchesPinFO cvIi iffIntroA.toConstantVal
       | .axiomInfo _ => false | .defnInfo _ _ _ => false | .thmInfo _ _ => false
       | .indInfo _ _ => false | .recInfo _ _ _ _ => false | .projInfo _ => false) &&
    (match indexedFind? final limit iffRecName with
     | none => false
     | some ci =>
       match ci with
       | .recInfo cvIr mI rP _ =>
         Nat.beq mI 4 && Nat.beq rP 4 && constantValMatchesPinFO cvIr iffRecA.toConstantVal
       | .axiomInfo _ => false | .defnInfo _ _ _ => false | .thmInfo _ _ => false
       | .indInfo _ _ => false | .ctorInfo _ _ _ => false | .projInfo _ => false) &&
    constantValMatchesPinFO cvA propextA
  else if keyEqFO cvA.name choiceName then
    (match indexedFind? final limit nonemptyName with
     | none => false
     | some ci =>
       match ci with
       | .indInfo cvN _ => constantValMatchesPinFO cvN nonemptyA.toConstantVal
       | .axiomInfo _ => false | .defnInfo _ _ _ => false | .thmInfo _ _ => false
       | .ctorInfo _ _ _ => false | .recInfo _ _ _ _ => false | .projInfo _ => false) &&
    (match indexedFind? final limit nonemptyIntroName with
     | none => false
     | some ci =>
       match ci with
       | .ctorInfo cvNi nP nF =>
         Nat.beq nP 1 && Nat.beq nF 1 && constantValMatchesPinFO cvNi nonemptyIntroA.toConstantVal
       | .axiomInfo _ => false | .defnInfo _ _ _ => false | .thmInfo _ _ => false
       | .indInfo _ _ => false | .recInfo _ _ _ _ => false | .projInfo _ => false) &&
    (match indexedFind? final limit nonemptyRecName with
     | none => false
     | some ci =>
       match ci with
       | .recInfo cvNr mI rP _ =>
         Nat.beq mI 3 && Nat.beq rP 3 && constantValMatchesPinFO cvNr nonemptyRecA.toConstantVal
       | .axiomInfo _ => false | .defnInfo _ _ _ => false | .thmInfo _ _ => false
       | .indInfo _ _ => false | .ctorInfo _ _ _ => false | .projInfo _ => false) &&
    constantValMatchesPinFO cvA choiceA
  else false

/-! ## First-order indexed `PropRead` (zero wildcard join-point closures, zero `DecidableEq`) -/

/-- First-order indexed twin of `headTypePW` (explicit 10 constructors, uses `substPWFO`). -/
def headTypePWIdx (final : FinalTrie md) (limit : Nat) : Expr md → Nat → Option PropWhen
  | .const I us, n =>
    match indexedFind? final limit I with
    | some ci =>
      if ci.isTowerEntry then none
      else
        let cv := ci.toConstantVal
        if Nat.beq us.length cv.levelParams.length then
          match residualPW (cv.type.peelNeverPis n) with
          | some pw => some (substPWFO cv.levelParams us pw)
          | none => none
        else none
    | none => none
  | .fvar _ ty, n => residualPW (ty.peelNeverPis n)
  | .bvar _, _ => none | .sort _, _ => none | .app _ _, _ => none
  | .lam _ _ _, _ => none | .forallE _ _ _, _ => none | .letE _ _ _ _, _ => none
  | .lit _, _ => none | .proj _ _ _, _ => none

/-- First-order indexed twin of `typeSortPW` (explicit 10 constructors, zero wildcard join point). -/
def typeSortPWIdx (final : FinalTrie md) (limit : Nat) : Expr md → Option PropWhen
  | .forallE _ _ m => some m.pw
  | .sort _ => some .never
  | .const I us => headTypePWIdx final limit (.const I us) 0
  | .fvar i ty => headTypePWIdx final limit (.fvar i ty) 0
  | .app f _ => headTypePWIdx final limit f.getAppFn (f.numArgs + 1)
  | .bvar _ => none
  | .lam _ _ _ => none
  | .letE _ _ _ _ => none
  | .lit _ => none
  | .proj _ _ _ => none

/-- First-order indexed twin of `headProofPW` (explicit 10 constructors, uses `substPWFO`). -/
def headProofPWIdx (final : FinalTrie md) (limit : Nat) : Expr md → Option PropWhen
  | .const c us =>
    match indexedFind? final limit c with
    | some ci =>
      if ci.isTowerEntry then none
      else
        let cv := ci.toConstantVal
        if Nat.beq us.length cv.levelParams.length then
          match typeSortPWIdx final limit cv.type with
          | some pw => some (substPWFO cv.levelParams us pw)
          | none => none
        else none
    | none => none
  | .fvar _ ty => typeSortPWIdx final limit ty
  | .sort _ => some .never
  | .forallE _ _ _ => some .never
  | .lit _ => some .never
  | .bvar _ => none
  | .app _ _ => none
  | .lam _ _ _ => none
  | .letE _ _ _ _ => none
  | .proj _ _ _ => none

/-- First-order indexed twin of `proofPW` (explicit 10 constructors, zero wildcard join point). -/
def proofPWIdx (final : FinalTrie md) (limit : Nat) : Expr md → Option PropWhen
  | .lam _ _ m => some m.pw
  | .const c us => headProofPWIdx final limit (.const c us)
  | .fvar i ty => headProofPWIdx final limit (.fvar i ty)
  | .sort _ => some .never
  | .forallE _ _ _ => some .never
  | .lit _ => some .never
  | .app f _ => headProofPWIdx final limit f.getAppFn
  | .bvar _ => none
  | .letE _ _ _ _ => none
  | .proj _ _ _ => none

/-- First-order indexed twin of `notProofFast` (uses `pwIsPropFO`). -/
def notProofIdx (final : FinalTrie md) (limit : Nat) (a : Expr md) : Bool :=
  match proofPWIdx final limit a with
  | some pw => !pwIsPropFO pw
  | none => false

/-- First-order indexed twin of `isProofFast` (uses `pwIsPropFO`). -/
def isProofIdx (final : FinalTrie md) (limit : Nat) (a : Expr md) : Bool :=
  match proofPWIdx final limit a with
  | some pw => pwIsPropFO pw
  | none => false

/-- 1-pass result of `proofPWIdx` on a pair `(a, b)`, replacing 4 separate
`notProofIdx`/`isProofIdx` lookups with 1–2 `proofPWIdx` lookups. -/
inductive ProofFastResult where
  | yes
  | no
  | slow

/-- 1-pass fused proof-classification check on `(a, b)` over `(final, limit)`. -/
def proofFastPairIdx (final : FinalTrie md) (limit : Nat) (a b : Expr md) : ProofFastResult :=
  match proofPWIdx final limit a with
  | some pwa =>
    if pwIsPropFO pwa then
      match proofPWIdx final limit b with
      | some pwb => if pwIsPropFO pwb then .yes else .no
      | none => .slow
    else .no
  | none =>
    match proofPWIdx final limit b with
    | some pwb => if pwIsPropFO pwb then .slow else .no
    | none => .slow

/-- Cached constructor-shortcut metadata for a single constructor of a
`!eta && !unitlike && ≠ Nat` inductive family. -/
structure CtorShortcutInfo (md : Mode) where
  arity : Nat
  ctorLevelParamsLen : Nat
  indLevelParams : List LevelParam
  caps : IndCaps md

/-- Memoizable lookup for constructor-shortcut eligibility of constant `c`. -/
def ctorShortcutHeadIdx (final : FinalTrie md) (limit : Nat) (c : Key md) :
    Option (CtorShortcutInfo md) :=
  match indexedFind? final limit c with
  | none => none
  | some ci =>
    match ci with
    | .ctorInfo cvc nP nF =>
      match (cvc.type.piResult).getAppFn with
      | .const T _ =>
        if keyEqFO T natName then none
        else
          match indexedFind? final limit T with
          | none => none
          | some ciT =>
            match ciT with
            | .indInfo cvT caps =>
              if !caps.eta && !caps.unitlike then
                some ⟨nP + nF, cvc.levelParams.length, cvT.levelParams, caps⟩
              else none
            | .axiomInfo _ => none | .defnInfo _ _ _ => none | .thmInfo _ _ => none
            | .ctorInfo _ _ _ => none | .recInfo _ _ _ _ => none | .projInfo _ => none
      | .bvar _ => none | .fvar _ _ => none | .sort _ => none | .app _ _ => none
      | .lam _ _ _ => none | .forallE _ _ _ => none | .letE _ _ _ _ => none
      | .lit _ => none | .proj _ _ _ => none
    | .axiomInfo _ => none | .defnInfo _ _ _ => none | .thmInfo _ _ => none
    | .indInfo _ _ => none | .recInfo _ _ _ _ => none | .projInfo _ => none

/-! ## First-order indexed `indShapeOk` (zero `indexedFind?` / `List.all` / `List.contains` closures) -/

/-- First-order twin of `indFormerNames`. -/
def indFormerNamesFO : List (ConstantInfo md) → List (Key md)
  | [] => []
  | ci :: rest =>
    match ci with
    | .indInfo cv _ => cv.name :: indFormerNamesFO rest
    | .axiomInfo _ => indFormerNamesFO rest
    | .defnInfo _ _ _ => indFormerNamesFO rest
    | .thmInfo _ _ => indFormerNamesFO rest
    | .ctorInfo _ _ _ => indFormerNamesFO rest
    | .recInfo _ _ _ _ => indFormerNamesFO rest
    | .projInfo _ => indFormerNamesFO rest

/-- First-order twin of `indCtorNames`. -/
def indCtorNamesFO : List (ConstantInfo md) → List (Key md)
  | [] => []
  | ci :: rest =>
    match ci with
    | .ctorInfo cv _ _ => cv.name :: indCtorNamesFO rest
    | .axiomInfo _ => indCtorNamesFO rest
    | .defnInfo _ _ _ => indCtorNamesFO rest
    | .thmInfo _ _ => indCtorNamesFO rest
    | .indInfo _ _ => indCtorNamesFO rest
    | .recInfo _ _ _ _ => indCtorNamesFO rest
    | .projInfo _ => indCtorNamesFO rest

/-- First-order list-nodup test on `Key md` (zero `List.contains` / `Key.decEq`). -/
def keysNodupFO : List (Key md) → Bool
  | [] => true
  | k :: ks => !keyListContainsFO ks k && keysNodupFO ks

/-- First-order indexed twin of `indShapeHas`. -/
@[inline] def indShapeHasIdx (final : FinalTrie md) (limit : Nat)
    (formers : List (Key md)) (n : Key md) : Bool :=
  (indexedFind? final limit n).isSome || keyListContainsFO formers n

/-- First-order indexed twin of `Expr.constsResolveBy (indShapeHas ...)`. -/
def constsResolveShapeIdx (final : FinalTrie md) (limit : Nat)
    (formers : List (Key md)) : Expr md → Bool
  | .bvar _ => true
  | .sort _ => true
  | .lit l =>
    match l with
    | .natVal _ =>
      indShapeHasIdx final limit formers natName &&
      indShapeHasIdx final limit formers natZeroName &&
      indShapeHasIdx final limit formers natSuccName
    | .strVal _ =>
      indShapeHasIdx final limit formers natName &&
      indShapeHasIdx final limit formers natZeroName &&
      indShapeHasIdx final limit formers natSuccName &&
      indShapeHasIdx final limit formers stringName &&
      indShapeHasIdx final limit formers stringOfListName &&
      indShapeHasIdx final limit formers listName &&
      indShapeHasIdx final limit formers listNilName &&
      indShapeHasIdx final limit formers listConsName &&
      indShapeHasIdx final limit formers charName &&
      indShapeHasIdx final limit formers charOfNatName
  | .const n _ => indShapeHasIdx final limit formers n
  | .fvar _ ty => constsResolveShapeIdx final limit formers ty
  | .app f a =>
    constsResolveShapeIdx final limit formers f &&
    constsResolveShapeIdx final limit formers a
  | .lam ty body _ =>
    constsResolveShapeIdx final limit formers ty &&
    constsResolveShapeIdx final limit formers body
  | .forallE ty body _ =>
    constsResolveShapeIdx final limit formers ty &&
    constsResolveShapeIdx final limit formers body
  | .letE ty val body _ =>
    constsResolveShapeIdx final limit formers ty &&
    constsResolveShapeIdx final limit formers val &&
    constsResolveShapeIdx final limit formers body
  | .proj s _ e =>
    indShapeHasIdx final limit formers s &&
    constsResolveShapeIdx final limit formers e

/-- First-order block-type resolution loop for `indShapeOkIdx`. -/
def indShapeBlockResolveIdx (final : FinalTrie md) (limit : Nat)
    (formers : List (Key md)) : List (ConstantInfo md) → Bool
  | [] => true
  | ci :: rest =>
    match ci with
    | .indInfo cv _ =>
      constsResolveShapeIdx final limit formers cv.type &&
      indShapeBlockResolveIdx final limit formers rest
    | .ctorInfo cv _ _ =>
      constsResolveShapeIdx final limit formers cv.type &&
      indShapeBlockResolveIdx final limit formers rest
    | .axiomInfo _ => indShapeBlockResolveIdx final limit formers rest
    | .defnInfo _ _ _ => indShapeBlockResolveIdx final limit formers rest
    | .thmInfo _ _ => indShapeBlockResolveIdx final limit formers rest
    | .recInfo _ _ _ _ => indShapeBlockResolveIdx final limit formers rest
    | .projInfo _ => indShapeBlockResolveIdx final limit formers rest

/-- First-order constructor freshness loop for `indShapeOkIdx`. -/
def indShapeCtorsFreshIdx (final : FinalTrie md) (limit : Nat)
    (formers : List (Key md)) : List (Key md) → Bool
  | [] => true
  | c :: rest =>
    (indexedFind? final limit c).isNone && !keyListContainsFO formers c &&
    indShapeCtorsFreshIdx final limit formers rest

/-- First-order indexed twin of `indShapeOk (indexedFind? final limit) block`. -/
def indShapeOkIdx (final : FinalTrie md) (limit : Nat) (block : List (ConstantInfo md)) : Bool :=
  let formers := indFormerNamesFO block
  let ctors := indCtorNamesFO block
  indShapeBlockResolveIdx final limit formers block &&
  indShapeCtorsFreshIdx final limit formers ctors &&
  keysNodupFO ctors

/-- First-order `ConstantInfo.toConstantVal` (single-scrutinee `match`, zero closures). -/
def constantInfoToConstantValFO : ConstantInfo md → ConstantVal md
  | .axiomInfo v => v
  | .defnInfo v _ _ => v
  | .thmInfo v _ => v
  | .indInfo v _ => v
  | .ctorInfo v _ _ => v
  | .recInfo v _ _ _ => v
  | .projInfo tbl => ⟨projTableName tbl.structName, tbl.levelParams, .sort (.succ .zero)⟩

/-- First-order per-member anchor & never-installed role check for an inductive block:
rejects compiler-trust roles (`103..107`), `sorryAx` (`58`), and any `installAnchors`
pin mismatch (`Bool.rec`, `And`, `And.intro`, `And.rec`, `sorryAx`, `103..107`). -/
def indBlockAnchorsOkFO : List (ConstantInfo md) → Bool
  | [] => true
  | ci :: rest =>
    let cv := constantInfoToConstantValFO ci
    if keyIsCompilerTrustFO cv.name || keyEqFO cv.name sorryAxName then false
    else
      match anchorMismatch?FO cv with
      | none => indBlockAnchorsOkFO rest
      | some _ => false

/-- First-order declaration-level anchor & never-installed role gate for the fast
checkers (`FinalCheck`, `Indexed`, `TrieCheck`). Strictly strengthens
`Declaration.anchorMismatch?.isNone` across all declaration constructors by:
1. rejecting compiler-trust roles (`103..107`) and `sorryAx` (`58`) on `.defnDecl`,
   `.thmDecl`, `.indDecl`, `.quotDecl` (and `sorryAx` + compiler-trust axioms on
   `.opaqueDecl`, compiler-trust opaques on `.axiomDecl`);
2. validating `anchorMismatch?FO` on `sorryAx`, `Bool.rec`, `And`, `And.intro`,
   `And.rec`, and `103..107`. -/
def declAnchorOkFO : Declaration md → Bool
  | .axiomDecl cv =>
    if keyIsCompilerTrustOpaqueFO cv.name then false
    else
      match anchorMismatch?FO cv with
      | none => true
      | some _ => false
  | .opaqueDecl cv _ =>
    if keyIsCompilerTrustAxiomFO cv.name || keyEqFO cv.name sorryAxName then false
    else
      match anchorMismatch?FO cv with
      | none => true
      | some _ => false
  | .defnDecl cv _ _ =>
    if keyIsCompilerTrustFO cv.name || keyEqFO cv.name sorryAxName then false
    else
      match anchorMismatch?FO cv with
      | none => true
      | some _ => false
  | .thmDecl cv _ =>
    if keyIsCompilerTrustFO cv.name || keyEqFO cv.name sorryAxName then false
    else
      match anchorMismatch?FO cv with
      | none => true
      | some _ => false
  | .indDecl block _ => indBlockAnchorsOkFO block
  | .quotDecl _ cv =>
    if keyIsCompilerTrustFO cv.name || keyEqFO cv.name sorryAxName then false
    else
      match anchorMismatch?FO cv with
      | none => true
      | some _ => false
  | .basisDecl _ => true

end Ix.Kernel

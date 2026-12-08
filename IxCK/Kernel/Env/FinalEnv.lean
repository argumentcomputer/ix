module

public import IxCK.Kernel.Env.Indexed
public import IxCK.Kernel.Checker.PrimOps

@[expose] public section

/-!
# Shard-immutable `FinalEnv` for zero-`limit` cross-declaration memoization

Wraps a single shard-wide immutable `FinalTrie md` together with three
monotone capability booleans (`hasNat`, `hasStr`, `hasPUnit`) into a single
record `FinalEnv md`.

Inside the reduction, type-inference, definitional-equality, and annotation
engine (`Checker.CoreFinal`), lookups read `finalFind? ctx.trie k` directly
without threading a per-declaration visibility ceiling `limit : Nat`, and
capability guards (`natLitSupported`, `strLitSupported`, `isUnitLikeTy`) read
the O(1) booleans off `ctx`. Declaration-boundary checks (`Checker.FinalCheck`)
enforce `constsResolveIdx ctx.trie limit` and `addedNoBackAuxIdx` before
entering `CoreFinal`, so every lookup inside `CoreFinal` agrees with the
current prefix environment `env` while keeping the `FinalEnv` pointer
bit-identical across declarations for full cross-declaration trace memoization.
-/

namespace Ix.Kernel

/-- Specification of whether `PUnit` and its zero-field recursor are installed
in `env` (the environment condition of `isUnitLikeTy`). -/
def punitReady (env : Env md) : Bool :=
  (match env.find? punitName with
    | some (.indInfo _ _) => true
    | _ => false) &&
  (match env.find? punitRecName with
    | some (.recInfo _ mI rP [r]) => mI == rP && r.nfields == 0
    | _ => false)

/-- First-order indexed check of `punitReady` at `(final, limit)`. -/
def punitReadyIdx (final : FinalTrie md) (limit : Nat) : Bool :=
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

/-- Cold environment capability bundle, stored behind a 1-word `&D_EnvCaps`
ROM pointer (`2`-constructor sum of width `> 3` ⇒ pointer-boxed by `TypedRep`).
Keeps `FinalEnv` at 4 words (`trie` [2] + `hasNat` [1] + `caps` [1]). -/
inductive EnvCaps where
  | basic (hasStr hasPUnit : Bool) (natOps : Bool := true)
  | withPrim (hasStr hasPUnit : Bool) (prim : PrimEnable)
      (hasIntCtors hasBoolCtors hasStrToBA hasStrDecEq : Bool)
      (natOps : Bool := true)
  deriving DecidableEq, Repr

/-- Shard-immutable environment bundle passed to `CoreFinal` (single boxed
pointer, zero `limit` column, 4-word ROM payload: `trie` + `hasNat` + `&EnvCaps`). -/
structure FinalEnv (md : Mode) where
  trie : FinalTrie md
  hasNat : Bool
  caps : EnvCaps := .basic false false

/-- Cold `String`-literal support capability flag on `ctx`. -/
@[inline] def FinalEnv.hasStr (ctx : FinalEnv md) : Bool :=
  match ctx.caps with
  | .basic h _ _ => h
  | .withPrim h _ _ _ _ _ _ _ => h

/-- Cold `PUnit` readiness capability flag on `ctx`. -/
@[inline] def FinalEnv.hasPUnit (ctx : FinalEnv md) : Bool :=
  match ctx.caps with
  | .basic _ h _ => h
  | .withPrim _ h _ _ _ _ _ _ => h

/-- Active non-`Nat` primitive family enable flags on `ctx`. -/
@[inline] def FinalEnv.prim (ctx : FinalEnv md) : PrimEnable :=
  match ctx.caps with
  | .basic _ _ _ => PrimEnable.none
  | .withPrim _ _ p _ _ _ _ _ => p

/-- Cold `Int` constructor support capability flag on `ctx`. -/
@[inline] def FinalEnv.hasIntCtors (ctx : FinalEnv md) : Bool :=
  match ctx.caps with
  | .basic _ _ _ => false
  | .withPrim _ _ _ h _ _ _ _ => h

/-- Cold `Bool` constructor support capability flag on `ctx`. -/
@[inline] def FinalEnv.hasBoolCtors (ctx : FinalEnv md) : Bool :=
  match ctx.caps with
  | .basic _ _ _ => false
  | .withPrim _ _ _ _ h _ _ _ => h

/-- Cold `String.toByteArray` output support capability flag on `ctx`. -/
@[inline] def FinalEnv.hasStrToBA (ctx : FinalEnv md) : Bool :=
  match ctx.caps with
  | .basic _ _ _ => false
  | .withPrim _ _ _ _ _ h _ _ => h

/-- Cold `String.decEq` output support capability flag on `ctx`. -/
@[inline] def FinalEnv.hasStrDecEq (ctx : FinalEnv md) : Bool :=
  match ctx.caps with
  | .basic _ _ _ => false
  | .withPrim _ _ _ _ _ _ h _ => h

/-- Whether native `Nat`-op reductions (`41..55`: `reduceNatFinal`, `a + 0 = a`,
`natAddSuccStepFinal`, `matchNatOffsetPairFO` with `Nat.add`) are enabled on `ctx`.
Starts `true` (certified owned `Nat` ops); cleared to `false` by `advanceAssumedListFinal`
whenever an uncertified `Nat` op role (`41..55`) is assumed without `ctx.prim.natAssumed`
(Finding 55). -/
@[inline] def FinalEnv.natOps (ctx : FinalEnv md) : Bool :=
  match ctx.caps with
  | .basic _ _ h => h
  | .withPrim _ _ _ _ _ _ _ h => h

/-- Effective `PrimEnable` configuration passed to `CoreFast` in `CoreFinalSim`:
agrees with `ctx.prim` on all non-`Nat` families and tracks `ctx.natOps` for native
`Nat` operations. -/
@[inline] def FinalEnv.effectivePrim (ctx : FinalEnv md) : PrimEnable :=
  { ctx.prim with natOps := ctx.natOps }

/-- Monotonically disable native `Nat`-op reductions on `ctx` while preserving
`ctx.trie`, `ctx.prim`, and all other capability flags (pointer-identical once
already disabled). -/
@[inline] def disableNatOpsFinalEnv (ctx : FinalEnv md) : FinalEnv md :=
  match ctx.caps with
  | .basic _ _ false => ctx
  | .basic hStr hPU true => ⟨ctx.trie, ctx.hasNat, .basic hStr hPU false⟩
  | .withPrim _ _ _ _ _ _ _ false => ctx
  | .withPrim hStr hPU prim hInt hBool hToBA hDecEq true =>
    ⟨ctx.trie, ctx.hasNat, .withPrim hStr hPU prim hInt hBool hToBA hDecEq false⟩

/-- Construct a `FinalEnv` from `(final, limit)` with non-`Nat` primitive
reduction disabled (`PrimEnable.none`) and explicit `natOps` gate. -/
@[inline] def mkFinalEnvWith (natOps : Bool) (final : FinalTrie md) (limit : Nat) : FinalEnv md :=
  ⟨final,
    natLitSupportedIdx final limit,
    .basic (strLitSupportedIdx final limit) (punitReadyIdx final limit) natOps⟩

/-- Construct a `FinalEnv` from `(final, limit)` with non-`Nat` primitive
reduction disabled (`PrimEnable.none`). -/
def mkFinalEnv (final : FinalTrie md) (limit : Nat) : FinalEnv md :=
  mkFinalEnvWith true final limit

/-- Construct a `FinalEnv` from `(prim, final, limit)` reading all enabled
monotone capability flags once. -/
def mkFinalEnvWithPrim (prim : PrimEnable) (final : FinalTrie md) (limit : Nat) : FinalEnv md :=
  ⟨final,
    natLitSupportedIdx final limit,
    .withPrim
      (strLitSupportedIdx final limit)
      (punitReadyIdx final limit)
      prim
      (if prim.int then intCtorsSupportedIdx final limit else false)
      (if prim.bitVec then boolCtorsSupportedIdx final limit else false)
      (if prim.str then strToBASupportedIdx final limit else false)
      (if prim.str then strDecEqSupportedIdx final limit else false)
      prim.natOps⟩

/-- Construct a `FinalEnv` from a counter-`0` trie (`mkTrieOfEnv` / overlays)
with explicit `natOps` gate. -/
@[inline] def mkFinalEnvAt0With (natOps : Bool) (trie : FinalTrie md) : FinalEnv md :=
  mkFinalEnvWith natOps trie 0

/-- Construct a `FinalEnv` from a counter-`0` trie (`mkTrieOfEnv` / overlays). -/
@[inline] def mkFinalEnvAt0 (trie : FinalTrie md) : FinalEnv md :=
  mkFinalEnv trie 0

/-- Refresh all monotone capability booleans after advancing to `limit`.
Short-circuits with zero trie lookups and zero allocation once all enabled flags
are `true` (and preserves pointer identity whenever no flag transitions).
Preserves `natOps` monotonically (never re-enables disabled `Nat` ops). -/
@[inline] def refreshFinalEnvCaps (ctx : FinalEnv md) (limit : Nat) : FinalEnv md :=
  match ctx.caps with
  | .basic hStr0 hPUnit0 hNatOps =>
    if ctx.hasNat && hStr0 && hPUnit0 then ctx
    else
      let hNat := ctx.hasNat || natLitSupportedIdx ctx.trie limit
      let hStr := hStr0 || strLitSupportedIdx ctx.trie limit
      let hPUnit := hPUnit0 || punitReadyIdx ctx.trie limit
      if boolEqFO hNat ctx.hasNat && boolEqFO hStr hStr0 && boolEqFO hPUnit hPUnit0 then
        ctx
      else
        ⟨ctx.trie, hNat, .basic hStr hPUnit hNatOps⟩
  | .withPrim hStr0 hPUnit0 prim hInt0 hBool0 hToBA0 hDecEq0 hNatOps =>
    if ctx.hasNat && hStr0 && hPUnit0 &&
        (!prim.int || hInt0) &&
        (!prim.bitVec || hBool0) &&
        (!prim.str || (hToBA0 && hDecEq0)) then ctx
    else
      let hNat := ctx.hasNat || natLitSupportedIdx ctx.trie limit
      let hStr := hStr0 || strLitSupportedIdx ctx.trie limit
      let hPUnit := hPUnit0 || punitReadyIdx ctx.trie limit
      let hInt := if prim.int then hInt0 || intCtorsSupportedIdx ctx.trie limit else false
      let hBool := if prim.bitVec then hBool0 || boolCtorsSupportedIdx ctx.trie limit else false
      let hToBA := if prim.str then hToBA0 || strToBASupportedIdx ctx.trie limit else false
      let hDecEq := if prim.str then hDecEq0 || strDecEqSupportedIdx ctx.trie limit else false
      if boolEqFO hNat ctx.hasNat && boolEqFO hStr hStr0 && boolEqFO hPUnit hPUnit0 &&
          boolEqFO hInt hInt0 && boolEqFO hBool hBool0 &&
          boolEqFO hToBA hToBA0 && boolEqFO hDecEq hDecEq0 then
        ctx
      else
        ⟨ctx.trie, hNat, .withPrim hStr hPUnit prim hInt hBool hToBA hDecEq hNatOps⟩

/-- Limit-free lookup in `final : FinalTrie md`. -/
@[inline] def finalFind? (final : FinalTrie md) (k : Key md) : Option (ConstantInfo md) :=
  match final.find? k with
  | some p => some p.2
  | none => none

/-- Limit-free structure projection-table entry lookup in `final : FinalTrie md`. -/
@[inline] def finalFindProj? (final : FinalTrie md)
    (structName : Key md) (idx : Nat) : Option (ProjEntry md) :=
  match finalFind? final (projTableName structName) with
  | none => none
  | some ci =>
    match ci with
    | .projInfo tbl => if idx < tbl.numFields then some (tbl.entry idx) else none
    | .axiomInfo _ => none | .defnInfo _ _ _ => none | .thmInfo _ _ => none
    | .indInfo _ _ => none | .ctorInfo _ _ _ => none | .recInfo _ _ _ _ => none

/-! ## Limit-free first-order helpers over `FinalEnv` -/

/-- Limit-free twin of `litToCtorIfNatIdx` using `ctx.hasNat`. -/
def litToCtorIfNatFinal (ctx : FinalEnv md) : Expr md → Expr md
  | .lit l =>
    match l with
    | .natVal n =>
      if ctx.hasNat then natLitToConstructor n else .lit (.natVal n)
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

/-- Limit-free twin of `isCtorAppIdx`. -/
def isCtorAppFinal (ctx : FinalEnv md) (e : Expr md) : Bool :=
  match e.getAppFn with
  | .const c _ =>
    match finalFind? ctx.trie c with
    | none => false
    | some ci =>
      match ci with
      | .ctorInfo _ _ _ => true
      | .axiomInfo _ => false | .defnInfo _ _ _ => false | .thmInfo _ _ => false
      | .indInfo _ _ => false | .recInfo _ _ _ _ => false | .projInfo _ => false
  | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .app _ _ => false
  | .lam _ _ _ => false | .forallE _ _ _ => false | .letE _ _ _ _ => false
  | .lit _ => false | .proj _ _ _ => false

/-- O(1) limit-free twin of `isUnitLikeTyIdx` backed by `ctx.hasPUnit` (zero trie lookups). -/
@[inline] def isUnitLikeTyFinal (ctx : FinalEnv md) : Expr md → Bool
  | .const c _ => keyEqFO c punitName && ctx.hasPUnit
  | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .app _ _ => false
  | .lam _ _ _ => false | .forallE _ _ _ => false | .letE _ _ _ _ => false
  | .lit _ => false | .proj _ _ _ => false

/-- Limit-free twin of `unfoldDefinitionIdx`. -/
def unfoldDefinitionFinal (ctx : FinalEnv md) (e : Expr md) : Option (Expr md) :=
  match e.getAppFn with
  | .const n us =>
    match finalFind? ctx.trie n with
    | none => none
    | some ci =>
      match ci with
      | .defnInfo cv value _ =>
        if Nat.beq us.length cv.levelParams.length then
          some (Expr.mkAppN (exprInstLevelParamsFO cv.levelParams us value) e.getAppArgsFast)
        else none
      | .axiomInfo _ => none | .thmInfo _ _ => none | .indInfo _ _ => none
      | .ctorInfo _ _ _ => none | .recInfo _ _ _ _ => none | .projInfo _ => none
  | .bvar _ => none | .fvar _ _ => none | .sort _ => none | .app _ _ => none
  | .lam _ _ _ => none | .forallE _ _ _ => none | .letE _ _ _ _ => none
  | .lit _ => none | .proj _ _ _ => none

/-- Limit-free twin of `unfoldInfoIdx`. -/
def unfoldInfoFinal (ctx : FinalEnv md) (e : Expr md) : Option (UnfoldInfo md) :=
  match e.getAppFn with
  | .const n us =>
    match finalFind? ctx.trie n with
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

/-- Limit-free twin of `natOpStoredIdx`, gated by `ctx.natOps` (Finding 55). -/
def natOpStoredFinal (ctx : FinalEnv md) (c : Key md) : Bool :=
  if ctx.natOps then
    match finalFind? ctx.trie c with
    | none => false
    | some ci =>
      match ci with
      | .defnInfo _ _ _ => true
      | .axiomInfo _ => false | .thmInfo _ _ => false | .indInfo _ _ => false
      | .ctorInfo _ _ _ => false | .recInfo _ _ _ _ => false | .projInfo _ => false
  else false

/-- Limit-free 1-argument twin of `natAddTyOkIdx`, gated by `ctx.natOps` (Finding 55). -/
def natAddTyOkFinal (ctx : FinalEnv md) : Bool :=
  ctx.natOps && natAddTyOkFO (finalFind? ctx.trie natAddName)

/-- Limit-free twin of `towerSlotsAllIdx`. -/
def towerSlotsAllFinal (ctx : FinalEnv md) (T : Key md) : Nat → Bool
  | 0 => true
  | n + 1 => towerSlotsAllFinal ctx T n && (finalFindProj? ctx.trie T n).isSome

/-- Limit-free twin of `recSlotsAllIdx`. -/
def recSlotsAllFinal (ctx : FinalEnv md) (T : Key md) : Nat → Bool
  | 0 => true
  | n + 1 =>
    recSlotsAllFinal ctx T n &&
    (match finalFind? ctx.trie (projFnName T n) with
      | none => false
      | some ci =>
        match ci with
        | .recInfo _ _ _ _ => true
        | .axiomInfo _ => false | .defnInfo _ _ _ => false | .thmInfo _ _ => false
        | .indInfo _ _ => false | .ctorInfo _ _ _ => false | .projInfo _ => false)

/-- Limit-free twin of `etaProjsIdx`. -/
def etaProjsFinal (ctx : FinalEnv md) (T : Key md) (us : List Level)
    (targs : List (Expr md)) (b : Expr md) (nF : Nat) : List (Expr md) :=
  if towerSlotsAllFinal ctx T nF then
    etaProjsTowerAcc T b nF []
  else
    etaProjsRecAcc T us targs b nF []

/-- Limit-free twin of `etaCtorShapeIdx`. -/
def etaCtorShapeFinal (ctx : FinalEnv md) (a : Expr md) : Bool :=
  match a.getAppFn with
  | .const c _ =>
    match finalFind? ctx.trie c with
    | none => false
    | some ci =>
      match ci with
      | .ctorInfo _ cnP cnF => Nat.beq a.getAppArgsFast.length (cnP + cnF)
      | .axiomInfo _ => false | .defnInfo _ _ _ => false | .thmInfo _ _ => false
      | .indInfo _ _ => false | .recInfo _ _ _ _ => false | .projInfo _ => false
  | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .app _ _ => false
  | .lam _ _ _ => false | .forallE _ _ _ => false | .letE _ _ _ _ => false
  | .lit _ => false | .proj _ _ _ => false

/-- Limit-free twin of `etaFabArgsEIdx`. -/
def etaFabArgsEFinal (ctx : FinalEnv md) (T : Key md) (ust : List Level)
    (targs : List (Expr md)) (major : Expr md) (nF : Nat) : List (Expr md) :=
  targs ++ etaProjsFinal ctx T ust targs major nF

/-- Limit-free twin of `headTypePWIdx`. -/
def headTypePWFinal (ctx : FinalEnv md) : Expr md → Nat → Option PropWhen
  | .const I us, n =>
    match finalFind? ctx.trie I with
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

/-- Limit-free twin of `typeSortPWIdx`. -/
def typeSortPWFinal (ctx : FinalEnv md) : Expr md → Option PropWhen
  | .forallE _ _ m => some m.pw
  | .sort _ => some .never
  | .const I us => headTypePWFinal ctx (.const I us) 0
  | .fvar i ty => headTypePWFinal ctx (.fvar i ty) 0
  | .app f _ => headTypePWFinal ctx f.getAppFn (f.numArgs + 1)
  | .bvar _ => none
  | .lam _ _ _ => none
  | .letE _ _ _ _ => none
  | .lit _ => none
  | .proj _ _ _ => none

/-- Limit-free twin of `headProofPWIdx`. -/
def headProofPWFinal (ctx : FinalEnv md) : Expr md → Option PropWhen
  | .const c us =>
    match finalFind? ctx.trie c with
    | some ci =>
      if ci.isTowerEntry then none
      else
        let cv := ci.toConstantVal
        if Nat.beq us.length cv.levelParams.length then
          match typeSortPWFinal ctx cv.type with
          | some pw => some (substPWFO cv.levelParams us pw)
          | none => none
        else none
    | none => none
  | .fvar _ ty => typeSortPWFinal ctx ty
  | .sort _ => some .never
  | .forallE _ _ _ => some .never
  | .lit _ => some .never
  | .bvar _ => none
  | .app _ _ => none
  | .lam _ _ _ => none
  | .letE _ _ _ _ => none
  | .proj _ _ _ => none

/-- Limit-free twin of `proofPWIdx`. -/
def proofPWFinal (ctx : FinalEnv md) : Expr md → Option PropWhen
  | .lam _ _ m => some m.pw
  | .const c us => headProofPWFinal ctx (.const c us)
  | .fvar i ty => headProofPWFinal ctx (.fvar i ty)
  | .sort _ => some .never
  | .forallE _ _ _ => some .never
  | .lit _ => some .never
  | .app f _ => headProofPWFinal ctx f.getAppFn
  | .bvar _ => none
  | .letE _ _ _ _ => none
  | .proj _ _ _ => none

/-- Limit-free twin of `notProofIdx`. -/
def notProofFinal (ctx : FinalEnv md) (a : Expr md) : Bool :=
  match proofPWFinal ctx a with
  | some pw => !pwIsPropFO pw
  | none => false

/-- Limit-free twin of `isProofIdx`. -/
def isProofFinal (ctx : FinalEnv md) (a : Expr md) : Bool :=
  match proofPWFinal ctx a with
  | some pw => pwIsPropFO pw
  | none => false

/-- Limit-free 1-pass fused proof-classification check on `(a, b)`. -/
def proofFastPairFinal (ctx : FinalEnv md) (a b : Expr md) : ProofFastResult :=
  match proofPWFinal ctx a with
  | some pwa =>
    if pwIsPropFO pwa then
      match proofPWFinal ctx b with
      | some pwb => if pwIsPropFO pwb then .yes else .no
      | none => .slow
    else .no
  | none =>
    match proofPWFinal ctx b with
    | some pwb => if pwIsPropFO pwb then .slow else .no
    | none => .slow

/-- Limit-free 2-arg shard-memoized twin of `ctorShortcutHeadIdx`. -/
def ctorShortcutHeadFinal (ctx : FinalEnv md) (c : Key md) :
    Option (CtorShortcutInfo md) :=
  match finalFind? ctx.trie c with
  | none => none
  | some ci =>
    match ci with
    | .ctorInfo cvc nP nF =>
      match (cvc.type.piResult).getAppFn with
      | .const T _ =>
        if keyEqFO T natName then none
        else
          match finalFind? ctx.trie T with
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

/-! ## Declaration-boundary guards for `FinalCheck` -/

/-- Check that a single newly installed constant `ci` does not attach a
`.projInfo` table or `projFnName` `.recInfo` to a structure already present
at or below `limit`. -/
@[inline] def addedNoBackAuxOneIdx (final : FinalTrie md) (limit : Nat)
    (ci : ConstantInfo md) : Bool :=
  match ci with
  | .projInfo tbl => (indexedFind? final limit tbl.structName).isNone
  | .recInfo cv _ _ _ =>
    match cv.name with
    | .aux T d =>
      match d with
      | .projFn _ => (indexedFind? final limit T).isNone
      | .model => true | .impl => true | .tag => true | .auxFamily => true
      | .member _ => true | .ctor _ => true | .recursor => true | .iota _ => true
      | .eta => true | .unitlike => true | .projModel _ => true | .projIota => true
      | .projTable => true | .pack _ => true | .unpack _ => true
      | .unpackPack _ => true | .packUnpack _ => true | .congrPack _ => true
      | .unpackAll => true | .packUnpackAll => true | .implRec => true
    | .id _ => true | .role _ => true
  | .axiomInfo _ => true | .defnInfo _ _ _ => true | .thmInfo _ _ => true
  | .indInfo _ _ => true | .ctorInfo _ _ _ => true

/-- Check that no newly installed `.projInfo tbl` targets a structure already
present at or below `limit`, and no newly installed `.recInfo` has a
`projFnName T _` name whose owner `T` is already present at or below `limit`. -/
def addedNoBackAuxIdx (final : FinalTrie md) (limit : Nat) : List (ConstantInfo md) → Bool
  | [] => true
  | ci :: rest => addedNoBackAuxOneIdx final limit ci && addedNoBackAuxIdx final limit rest

/-- Check that every recursor rule's constructor key resolves at or below `limit`. -/
def allRecRulesCtorsResolveIdx (final : FinalTrie md) (limit : Nat) : List (RecRule md) → Bool
  | [] => true
  | rl :: rest =>
    (indexedFind? final limit rl.ctor).isSome && allRecRulesCtorsResolveIdx final limit rest

/-- Check that every `.recInfo` in `cis` has all of its rule constructors present
at or below `limit`. -/
def addedRecCtorsOkIdx (final : FinalTrie md) (limit : Nat) : List (ConstantInfo md) → Bool
  | [] => true
  | ci :: rest =>
    let ok :=
      match ci with
      | .recInfo _ _ _ rules => allRecRulesCtorsResolveIdx final limit rules
      | .axiomInfo _ => true | .defnInfo _ _ _ => true | .thmInfo _ _ => true
      | .indInfo _ _ => true | .ctorInfo _ _ _ => true | .projInfo _ => true
    ok && addedRecCtorsOkIdx final limit rest

/-- Check that both sides of every `Nat` recurrence equation resolve at or below `limit`. -/
def allNatOpEqsResolveIdx (final : FinalTrie md) (limit : Nat) :
    List (Expr md × Expr md) → Bool
  | [] => true
  | eq :: rest =>
    constsResolveIdx final limit eq.1 &&
    constsResolveIdx final limit eq.2 &&
    allNatOpEqsResolveIdx final limit rest

end Ix.Kernel

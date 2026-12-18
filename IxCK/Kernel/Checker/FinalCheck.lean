module

public import IxCK.Kernel.Checker.CoreFinal
public import IxCK.Kernel.Checker.NativeFast
public import IxCK.Kernel.Checker.EvidencePure
public import IxCK.Kernel.Cached.Policy
public import IxCK.Kernel.Inductives.Gate.Pins
public import IxCK.Kernel.Checker.BlockFast
public import IxCK.Kernel.Checker.BlockFastParts

@[expose] public section

/-!
# Shard-immutable `FinalEnv` declaration checker

Checks declarations in `SilentM md` (`Unit`-error, `Msg`/`String`-free) against
ONE shard-wide immutable `FinalTrie md` bundled with three monotone capability
booleans (`ctx : FinalEnv md`) plus a declaration-boundary slot counter
`limit : Nat`:
* Inside `CoreFinal` (`whnfFinal`, `inferFinal`, `inferIOFinal`,
  `isDefEqFinal`, `ensureSortFinal`, `annotateFinal`), NO `limit` parameter is
  threaded and NO trie mutation occurs. Once `Nat`, `String`, and `PUnit` are
  installed, `refreshFinalEnvCaps` returns the exact same `ctx` pointer across
  all subsequent declarations, maximizing cross-declaration trace memoization.
* At declaration boundaries, `constsResolveIdx ctx.trie limit` is enforced
  before entering `CoreFinal`, `addedNoBackAuxIdx` and `addedRecCtorsOkIdx`
  guard inductive/assumed block boundaries, and `slotAdvance?`/`slotAdvanceRev?`
  advance `limit` monotonically.
* `advanceAssumedListFinal` provides the matching assumed-constant installation
  step for interleaved assumed/owned shard verification loops.

Soundness into `Rules.DeclRunJ`, `Model.EnvModelT`, `Cached.StrongModel`,
`Ix.Kernel.Model`, `no_proof_of_False`, and `no_proof_of_Empty` is proved in
`IxCK/Kernel/Verify/FinalCheck.lean`, `IxCK/Kernel/Verify/Cached/FinalRef.lean`,
and `IxCK/Kernel/Audit/FinalAudit.lean`.
-/

namespace Ix.Kernel

/-! ## Assumed-constant block advancement (for interleaved shard loops) -/

/-- Idempotently advance `(limit, env)` across a chronological list `cis` of
already-authenticated constants in `final`, skipping constants already visible
at `≤ limit`, enforcing `addedNoBackAuxOneIdx final limit0` on each newly
exposed constant against the block's starting `limit0`, and checking
`slotAdvance?` on each newly exposed constant. -/
def advanceAssumedIdempLoop (final : FinalTrie md) (limit0 : Nat) :
    Nat → Env md → List (ConstantInfo md) → Option (Nat × Env md)
  | limit, env, [] => some (limit, env)
  | limit, env, ci :: rest =>
    match indexedFind? final limit ci.name with
    | some _ => advanceAssumedIdempLoop final limit0 limit env rest
    | none =>
      if addedNoBackAuxOneIdx final limit0 ci then
        match slotAdvance? final limit ci with
        | none => none
        | some limit' => advanceAssumedIdempLoop final limit0 limit' ⟨ci :: env.consts⟩ rest
      else none

/-- First-order membership check on a short canonical basis `List (ConstantInfo md)`
using exact structural equality `constantInfoEqFO`. -/
def constantInfoListContainsEqFO (ci : ConstantInfo md) : List (ConstantInfo md) → Bool
  | [] => false
  | x :: rest => if constantInfoEqFO ci x then true else constantInfoListContainsEqFO ci rest

/-- First-order kernel invariant for assumed constants (`advanceAssumedListFinal`):
whenever `ci.name` is one of the 19 `reservedBasisNames` (roles `0..3, 8..17, 32..36`),
`ci` MUST be structurally identical (`constantInfoEqFO`) to its canonical pinned
`BasisKind.*.declsA` entry. Non-basis keys pass in O(1) without scanning any list. -/
def assumedReservedBasisOkFO (ci : ConstantInfo md) : Bool :=
  match ci.name with
  | .id _ => true
  | .aux _ _ => true
  | .role r =>
    let idx := r.toIdx
    if Nat.ble idx 3 then constantInfoListContainsEqFO ci BasisKind.natK.declsA
    else if Nat.ble 8 idx && Nat.ble idx 10 then constantInfoListContainsEqFO ci BasisKind.eqK.declsA
    else if Nat.ble 11 idx && Nat.ble idx 13 then constantInfoListContainsEqFO ci BasisKind.punitK.declsA
    else if Nat.ble 14 idx && Nat.ble idx 15 then constantInfoListContainsEqFO ci BasisKind.emptyK.declsA
    else if Nat.ble 16 idx && Nat.ble idx 17 then constantInfoListContainsEqFO ci BasisKind.falseK.declsA
    else if Nat.ble 32 idx && Nat.ble idx 36 then constantInfoListContainsEqFO ci BasisKind.quotK.declsA
    else true

/-- First-order list lift of `assumedReservedBasisOkFO`. -/
def assumedReservedBasisListOkFO : List (ConstantInfo md) → Bool
  | [] => true
  | ci :: rest => assumedReservedBasisOkFO ci && assumedReservedBasisListOkFO rest

/-- First-order test for any of the 15 kernel-accelerated `Nat` operation roles
(`Role.natPred` = 41 through `Role.natShiftRight` = 55: `natOpNames ++ natDivModNames`). -/
def isNatOpRoleKeyFO (k : Key md) : Bool :=
  match k with
  | .role r =>
    let idx := r.toIdx
    Nat.ble 41 idx && Nat.ble idx 55
  | .id _ => false
  | .aux _ _ => false

/-- First-order test for whether a batch of assumed constants installs any
kernel-accelerated `Nat` operation role (`41..55`). -/
def listHasNatOpRoleFO : List (ConstantInfo md) → Bool
  | [] => false
  | ci :: rest => isNatOpRoleKeyFO ci.name || listHasNatOpRoleFO rest

/-- Advance `(ctx, limit, env)` across a chronological list `cis` of
already-authenticated constants: advances slots idempotently (checking
`addedNoBackAuxOneIdx` at the starting `limit` for every newly exposed constant),
checks `addedRecCtorsOkIdx` at the ending `limit'` and `assumedReservedBasisListOkFO`
(requiring every `reservedBasisNames` entry to match its canonical pinned `BasisKind.*.declsA`
structurally), refreshes `ctx`'s monotone capability flags, and disables native `Nat`-op
reduction (`disableNatOpsFinalEnv`) whenever an uncertified `Nat` op role (`41..55`) is
assumed without `ctx.prim.natAssumed = true` (Finding 55). -/
def advanceAssumedListFinal (st : FinalEnv md × Nat × Env md)
    (cis : List (ConstantInfo md)) : Option (FinalEnv md × Nat × Env md) :=
  let (ctx, limit, env) := st
  match advanceAssumedIdempLoop ctx.trie limit limit env cis with
  | none => none
  | some (limit', env') =>
    if addedRecCtorsOkIdx ctx.trie limit' cis && assumedReservedBasisListOkFO cis then
      let ctx1 := refreshFinalEnvCaps ctx limit'
      let ctx' :=
        if !ctx.prim.natAssumed && listHasNatOpRoleFO cis then
          disableNatOpsFinalEnv ctx1
        else ctx1
      some (ctx', limit', env')
    else none

/-! ## Pinned basis installation against `FinalEnv` -/

/-- Install one pinned basis constant against `final` at slot `limit + 1`. -/
def installBasisDeclFinal (final : FinalTrie md) (st : Nat × Env md)
    (ci : ConstantInfo md) : SilentM md (Nat × Env md) :=
  let (limit, env) := st
  if (indexedFind? final limit ci.name).isNone then
    match slotAdvance? final limit ci with
    | some limit' => .ok (limit', ⟨ci :: env.consts⟩)
    | none => .error ()
  else .error ()

/-- Install a chronological list of pinned basis constants against `final`. -/
def installBasisListFinal (final : FinalTrie md) :
    Nat × Env md → List (ConstantInfo md) → SilentM md (Nat × Env md)
  | st, [] => .ok st
  | st, ci :: rest =>
    match installBasisDeclFinal final st ci with
    | .error _ => .error ()
    | .ok st' => installBasisListFinal final st' rest

/-- Check and install a pinned basis block against `(ctx, limit, env)`,
refreshing `ctx`'s monotone capability flags once at the block boundary. -/
def checkBasisDeclFinal (st : FinalEnv md × Nat × Env md)
    (kind : BasisKind) : SilentM md (FinalEnv md × Nat × Env md) :=
  let (ctx, limit, env) := st
  let res : SilentM md (Nat × Env md) :=
    if basisKindIsQuotFO kind then
      if optIsEqAFO (indexedFind? ctx.trie limit eqName) then
        installBasisListFinal ctx.trie (limit, env) kind.declsA
      else .error ()
    else
      installBasisListFinal ctx.trie (limit, env) kind.declsA
  match res with
  | .error _ => .error ()
  | .ok (limit', env') => .ok (refreshFinalEnvCaps ctx limit', limit', env')

/-! ## Declaration-value checkers over `CoreFinal` (zero `limit` inside `CoreFinal`) -/

/-- Check a `ConstantVal` header against `(ctx, limit)`: enforces
`constsResolveIdx ctx.trie limit cv.type` before calling `annotateFinal`, then
checks the annotated type via `inferFinal` and `ensureSortFinal`. -/
def checkConstantValFinal (fuel : Nat) (preAnnotated : Bool)
    (ctx : FinalEnv md) (limit : Nat) (cv : ConstantVal md) :
    SilentM md (ConstantVal md) :=
  if (indexedFind? ctx.trie limit cv.name).isSome then .error ()
  else if keyListContainsFO reservedBasisNames cv.name then .error ()
  else if keyIsProjFnShapeFO cv.name then .error ()
  else if !natListNodupFO cv.levelParams then .error ()
  else if !looseBVarsBoundedFO 0 cv.type then .error ()
  else if hasFvarFO cv.type then .error ()
  else if !constsResolveIdx ctx.trie limit cv.type then .error ()
  else
    match annotateFinal fuel ctx preAnnotated 0 cv.type with
    | .error _ => .error ()
    | .ok type' =>
      if !(exprAllLevelParamsDefinedFO cv.levelParams type' &&
          Bool.casesOn (motive := fun _ => Bool) preAnnotated
            (exprAllLevelParamsDefinedFO cv.levelParams cv.type) true) then .error ()
      else
        match inferFinal fuel ctx 0 type' with
        | .error _ => .error ()
        | .ok stype =>
          match ensureSortFinal fuel ctx 0 stype with
          | .error _ => .error ()
          | .ok _ => .ok { cv with type := type' }

/-- Check a definition body against `(ctx, limit)`, advance slot `limit + 1`,
and refresh `ctx` capability flags. -/
def checkDefnValFinal (fuel : Nat) (preAnnotated : Bool)
    (ctx : FinalEnv md) (limit : Nat) (env : Env md)
    (cv : ConstantVal md) (value : Expr md) (hint : ReducibilityHint) :
    SilentM md (FinalEnv md × Nat × Env md × Expr md) :=
  if !looseBVarsBoundedFO 0 value then .error ()
  else if hasFvarFO value then .error ()
  else if !constsResolveIdx ctx.trie limit value then .error ()
  else
    match annotateFinal fuel ctx preAnnotated 0 value with
    | .error _ => .error ()
    | .ok jv =>
      if !(exprAllLevelParamsDefinedFO cv.levelParams jv &&
          Bool.casesOn (motive := fun _ => Bool) preAnnotated
            (exprAllLevelParamsDefinedFO cv.levelParams value) true) then .error ()
      else
        match inferFinal fuel ctx 0 jv with
        | .error _ => .error ()
        | .ok vtype =>
          match isDefEqFinal fuel ctx 0 vtype cv.type with
          | .error _ => .error ()
          | .ok ok =>
            match ok with
            | false => .error ()
            | true =>
              let ci : ConstantInfo md := .defnInfo cv jv hint
              match slotAdvance? ctx.trie limit ci with
              | some limit' =>
                .ok (refreshFinalEnvCaps ctx limit', limit', ⟨ci :: env.consts⟩, jv)
              | none => .error ()

/-- Check a theorem body against `(ctx, limit)`, verify `Prop` type via
zero-fuel `Level.isAlwaysZero`, advance slot `limit + 1`, and refresh capability flags. -/
def checkThmValFinal (fuel : Nat) (preAnnotated : Bool)
    (ctx : FinalEnv md) (limit : Nat) (env : Env md)
    (cv : ConstantVal md) (value : Expr md) :
    SilentM md (FinalEnv md × Nat × Env md) :=
  match inferFinal fuel ctx 0 cv.type with
  | .error _ => .error ()
  | .ok stype =>
    match ensureSortFinal fuel ctx 0 stype with
    | .error _ => .error ()
    | .ok u =>
      if !Level.isAlwaysZero u then .error ()
      else if !looseBVarsBoundedFO 0 value then .error ()
      else if hasFvarFO value then .error ()
      else if !constsResolveIdx ctx.trie limit value then .error ()
      else
        match annotateFinal fuel ctx preAnnotated 0 value with
        | .error _ => .error ()
        | .ok jv =>
          if !(exprAllLevelParamsDefinedFO cv.levelParams jv &&
              Bool.casesOn (motive := fun _ => Bool) preAnnotated
                (exprAllLevelParamsDefinedFO cv.levelParams value) true) then .error ()
          else
            match inferFinal fuel ctx 0 jv with
            | .error _ => .error ()
            | .ok vtype =>
              match isDefEqFinal fuel ctx 0 vtype cv.type with
              | .error _ => .error ()
              | .ok ok =>
                match ok with
                | false => .error ()
                | true =>
                  let ci : ConstantInfo md := .thmInfo cv jv
                  match slotAdvance? ctx.trie limit ci with
                  | some limit' =>
                    .ok (refreshFinalEnvCaps ctx limit', limit', ⟨ci :: env.consts⟩)
                  | none => .error ()

/-- Check an opaque body against `(ctx, limit)`, install `.axiomInfo cv`,
advance slot `limit + 1`, and refresh capability flags. -/
def checkOpaqueValFinal (fuel : Nat) (preAnnotated : Bool)
    (ctx : FinalEnv md) (limit : Nat) (env : Env md)
    (cv : ConstantVal md) (value : Expr md) :
    SilentM md (FinalEnv md × Nat × Env md) :=
  if !looseBVarsBoundedFO 0 value then .error ()
  else if hasFvarFO value then .error ()
  else if !constsResolveIdx ctx.trie limit value then .error ()
  else
    match annotateFinal fuel ctx preAnnotated 0 value with
    | .error _ => .error ()
    | .ok jv =>
      if !(exprAllLevelParamsDefinedFO cv.levelParams jv &&
          Bool.casesOn (motive := fun _ => Bool) preAnnotated
            (exprAllLevelParamsDefinedFO cv.levelParams value) true) then .error ()
      else
        match inferFinal fuel ctx 0 jv with
        | .error _ => .error ()
        | .ok vtype =>
          match isDefEqFinal fuel ctx 0 vtype cv.type with
          | .error _ => .error ()
          | .ok ok =>
            match ok with
            | false => .error ()
            | true =>
              let ci : ConstantInfo md := .axiomInfo cv
              match slotAdvance? ctx.trie limit ci with
              | some limit' =>
                .ok (refreshFinalEnvCaps ctx limit', limit', ⟨ci :: env.consts⟩)
              | none => .error ()

/-! ## `Nat` recurrence and `Nat.div`/`Nat.mod` certification over `CoreFinal` -/

/-- Limit-free `Nat` recurrence certification using `isDefEqFinal`. -/
def certifyNatEqsFinal (fuel : Nat) (ctx : FinalEnv md) :
    List (Expr md × Expr md) → SilentM md Bool
  | [] => .ok true
  | eq :: rest =>
    match isDefEqFinal fuel ctx 2 eq.1 eq.2 with
    | .error _ => .error ()
    | .ok ok =>
      match ok with
      | true => certifyNatEqsFinal fuel ctx rest
      | false => .ok false

/-- Single-cert annotation + inference + definitional-equality check for one
substituted `Nat` div/mod proof certificate (`applied : rhs`). -/
def checkDivModAppliedFinal (fuel : Nat) (pre : Bool) (ctx : FinalEnv md)
    (applied rhs : Expr md) : SilentM md Bool :=
  match annotateFinal fuel ctx pre 4 applied with
  | .error _ => .error ()
  | .ok appliedA =>
    match inferFinal fuel ctx 4 appliedA with
    | .error _ => .error ()
    | .ok tp => isDefEqFinal fuel ctx 4 tp rhs

/-- Single-pass `Nat.div`/`Nat.mod` certificate checker over `CoreFinal`.
Computes `sp`, `hyps'`, and `rhs` once per certificate, validates the
syntactic/resolution guards once (zero duplicate `exprSubstConstAllFO` or
`constsResolveIdx` passes), and retries only the failing certificate's
`annotateFinal`/`inferFinal`/`isDefEqFinal` when `preAnnotated = true` fails. -/
def checkDivModCertsFinal (fuel : Nat) (preAnnotated : Bool)
    (ctx : FinalEnv md) (limit : Nat) (c : Key md) (annVal : Expr md)
    (stmts : List (List (Expr md) × Expr md)) (proofs : List (Expr md)) : SilentM md Bool :=
  match stmts with
  | [] =>
    match proofs with
    | [] => .ok true
    | _ :: _ => .ok false
  | s :: srest =>
    match proofs with
    | [] => .ok false
    | proof :: prest =>
      let sp := exprSubstConstAllFO c annVal proof
      let hyps' := substConst0List c annVal s.1
      let rhs := exprSubstConst0FO c annVal s.2
      if looseBVarsBoundedFO 0 sp && !hasFvarFO sp &&
          exprAllLevelParamsDefinedFO [] sp &&
          constsResolveIdx ctx.trie limit sp &&
          allExprsResolveIdx ctx.trie limit hyps' &&
          constsResolveIdx ctx.trie limit rhs then
        let applied := divModCertApplied sp hyps'
        let stepOk : SilentM md Bool :=
          match checkDivModAppliedFinal fuel preAnnotated ctx applied rhs with
          | .error _ =>
            if preAnnotated then checkDivModAppliedFinal fuel false ctx applied rhs
            else .error ()
          | .ok ok =>
            match ok with
            | true => .ok true
            | false =>
              if preAnnotated then checkDivModAppliedFinal fuel false ctx applied rhs
              else .ok false
        match stepOk with
        | .error _ => .error ()
        | .ok ok =>
          match ok with
          | true => checkDivModCertsFinal fuel preAnnotated ctx limit c annVal srest prest
          | false => .ok false
      else .ok false

/-- Fallback retry for `checkDivModEvidenceFinal` when `preAnnotated = true` fails. -/
@[inline] def checkDivModRetryFinal (fuel : Nat) (preAnnotated : Bool)
    (ctx : FinalEnv md) (limit : Nat) (c : Key md) (value' : Expr md)
    (stmts : List (List (Expr md) × Expr md)) (proofs : List (Expr md)) : SilentM md Unit :=
  if preAnnotated then
    match checkDivModCertsFinal fuel false ctx limit c value' stmts proofs with
    | .error _ => .error ()
    | .ok ok =>
      match ok with
      | true => .ok ()
      | false => .error ()
  else .error ()

/-- Check `Nat.div`/`Nat.mod` evidence against pre-install `(ctx, limit)` and
post-install `limit2` in a single pass via `checkDivModCertsFinal`.
Omits the closure-only refusal filter `evidenceLocalIdx` (unused by the model
and incompatible with erased assumed theorem proof bodies on sharded claims). -/
def checkDivModEvidenceFinal (fuel : Nat) (preAnnotated : Bool) (ev : Evidences md)
    (ctx : FinalEnv md) (limit limit2 : Nat) (c : Key md) (value' : Expr md) :
    SilentM md Unit :=
  if ctx.hasNat && divModEnvGuardIdx ctx.trie limit2 c then
    match evidenceProofsFO ev c with
    | some proofs =>
      match checkDivModCertsFinal fuel preAnnotated ctx limit c value'
          (divModCertStmtsFO c) proofs with
      | .error _ => .error ()
      | .ok okc =>
        match okc with
        | true => .ok ()
        | false => .error ()
    | none => .error ()
  else .error ()

/-! ## Single-declaration and fold entrypoints over shard-immutable `FinalEnv` -/

/-- Check one declaration against shard-immutable `(ctx, limit, env)` using
limit-free `CoreFinal` and advancing `limit` via `slotAdvance?`/`slotAdvanceRev?`.
Enforces `declAnchorOkFO` (`Declaration.anchorMismatch?` + never-installed role
guards for `sorryAx` and compiler-trust roles `103..107`) before dispatch.
The block's stored record fields `recs?` come beside the declaration, as in
`checkDeclU`. An inductive block that is not a pinned basis block goes to the uniform
installer `checkBlockFO`, which reads `recs?` (gate G1). -/
def checkDeclTrieFinal (fuel : Nat) (preAnnotated : Bool) (ev : Evidences md)
    (st : FinalEnv md × Nat × Env md) (d : Declaration md)
    (recs? : Option (BlockRecords md)) :
    SilentM md (FinalEnv md × Nat × Env md) :=
  if !declAnchorOkFO d then .error ()
  else
  let (ctx, limit, env) := st
  match d with
  | .defnDecl cv value hint =>
    if keyIsCompilerTrustFO cv.name || (ctx.prim.any && keyIsEnabledPrimOpFO ctx.prim cv.name) then .error ()
    else
      match checkConstantValFinal fuel preAnnotated ctx limit cv with
      | .error _ => .error ()
      | .ok cv' =>
        match checkDefnValFinal fuel preAnnotated ctx limit env cv' value hint with
        | .error _ => .error ()
        | .ok (ctx2, limit2, env2, value') =>
          let natOk : SilentM md Unit :=
            if keyListContainsFO natOpNames cv'.name then
              if !evidenceDefeqOkFO ev cv'.name then .error ()
              else if !(natOpGuardIdx ctx.trie limit2 cv'.name &&
                  allNatOpStoredOkIdx ctx.trie limit2 (natOpDepsFO cv'.name)) then .error ()
              else
                let eqs := substNatOpEqs cv'.name value' (natOpEquationsFO 0 cv'.name)
                if !allNatOpEqsResolveIdx ctx.trie limit eqs then .error ()
                else
                  match certifyNatEqsFinal fuel ctx eqs with
                  | .error _ => .error ()
                  | .ok okB =>
                    match okB with
                    | true => .ok ()
                    | false => .error ()
            else .ok ()
          match natOk with
          | .error _ => .error ()
          | .ok _ =>
            if keyListContainsFO natDivModNames cv'.name then
              match checkDivModEvidenceFinal fuel preAnnotated ev ctx limit limit2
                  cv'.name value' with
              | .ok _ => .ok (ctx2, limit2, env2)
              | .error _ => .error ()
            else .ok (ctx2, limit2, env2)
  | .thmDecl cv value =>
    if keyIsCompilerTrustFO cv.name || (ctx.prim.any && keyIsEnabledPrimOpFO ctx.prim cv.name) then .error ()
    else
      match checkConstantValFinal fuel preAnnotated ctx limit cv with
      | .error _ => .error ()
      | .ok cv' => checkThmValFinal fuel preAnnotated ctx limit env cv' value
  | .opaqueDecl cv value =>
    if keyIsCompilerTrustOpaqueFO cv.name then
      if (anchorMismatch?FO cv).isNone then
        if (indexedFind? ctx.trie limit cv.name).isSome then .error ()
        else if !looseBVarsBoundedFO 0 value then .error ()
        else if hasFvarFO value then .error ()
        else if !exprAllLevelParamsDefinedFO cv.levelParams value then .error ()
        else
          match checkConstantValFinal fuel preAnnotated ctx limit cv with
          | .ok _ => .ok (ctx, limit, env)
          | .error _ => .error ()
      else .error ()
    else if keyIsCompilerTrustAxiomFO cv.name ||
        (ctx.prim.any && keyIsEnabledPrimOpFO ctx.prim cv.name) then .error ()
    else
      match checkConstantValFinal fuel preAnnotated ctx limit cv with
      | .error _ => .error ()
      | .ok cv' => checkOpaqueValFinal fuel preAnnotated ctx limit env cv' value
  | .axiomDecl cv =>
    if keyEqFO cv.name quotSoundName then
      if quotSoundAxiomCanonEqFO cv then
        .ok (ctx, limit, env)
      else .error ()
    else if keyIsCompilerTrustAxiomFO cv.name then
      if (anchorMismatch?FO cv).isNone then
        if (indexedFind? ctx.trie limit cv.name).isSome then .error ()
        else if keyIsTrustCompilerFO cv.name then
          match checkConstantValFinal fuel preAnnotated ctx limit cv with
          | .ok _ => .ok (ctx, limit, env)
          | .error _ => .error ()
        else if !natListNodupFO cv.levelParams then .error ()
        else if !looseBVarsBoundedFO 0 cv.type then .error ()
        else if hasFvarFO cv.type then .error ()
        else if !exprAllLevelParamsDefinedFO cv.levelParams cv.type then .error ()
        else .ok (ctx, limit, env)
      else .error ()
    else if keyIsCompilerTrustOpaqueFO cv.name then .error ()
    else
      match checkConstantValFinal fuel preAnnotated ctx limit cv with
      | .error _ => .error ()
      | .ok cvA =>
        if stdAxiomOkIdx ctx.trie limit cvA then
          let ci : ConstantInfo md := .axiomInfo cvA
          match slotAdvance? ctx.trie limit ci with
          | some limit' =>
            .ok (refreshFinalEnvCaps ctx limit', limit', ⟨ci :: env.consts⟩)
          | none => .error ()
        else if keyEqFO cvA.name propextName || keyEqFO cvA.name choiceName then .error ()
        else if keyEqFO cvA.name sorryAxName then .ok (ctx, limit, env)
        else .error ()
  | .basisDecl kind => checkBasisDeclFinal st kind
  | .indDecl block nP =>
    if !indShapeOkIdx ctx.trie limit block then .error ()
    else
      match basisPinHitFO block with
      | some kind => checkBasisDeclFinal st kind
      | none =>
        if indParamsOkFO nP block then
          let res : SilentM md (Env md) :=
            match blockParts?FO nP block with
            | some p₀ => checkBlockFO recs? ctx.natOps env block p₀
            | none => .error ()
          match res with
          | .error _ => .error ()
          | .ok env' =>
            let k := env'.consts.length - env.consts.length
            let added := env'.consts.take k
            if constantInfoListEqFO (env'.consts.drop k) env.consts then
              if !addedNoBackAuxIdx ctx.trie limit added ||
                  (ctx.prim.any && constListTouchesPrimOpFO ctx.prim added) then .error ()
              else
                match slotAdvanceRev? ctx.trie limit added with
                | some limit' =>
                  if addedRecCtorsOkIdx ctx.trie limit' added then
                    .ok (refreshFinalEnvCaps ctx limit', limit', env')
                  else .error ()
                | none => .error ()
            else .error ()
        else .error ()
  | .quotDecl k cv =>
    if quotPinHitFO k cv then
      match k with
      | .type => checkBasisDeclFinal st .quotK
      | .ctor => .ok (ctx, limit, env)
      | .lift => .ok (ctx, limit, env)
      | .ind => .ok (ctx, limit, env)
      | .sound => .ok (ctx, limit, env)
    else .error ()

/-- Policy-parameterized shard-immutable declaration checker (explicit 7-ctor
`Declaration` dispatch, zero wildcard join points). -/
def checkDeclTrieFinalUnder (policy : Cached.AxiomPolicy) (fuel : Nat)
    (preAnnotated : Bool) (ev : Evidences md)
    (st : FinalEnv md × Nat × Env md) (d : Declaration md)
    (recs? : Option (BlockRecords md)) :
    SilentM md (FinalEnv md × Nat × Env md) :=
  match d with
  | .axiomDecl cv =>
    if policy.admits cv.name then
      let (ctx, limit, env) := st
      match checkConstantValFinal fuel preAnnotated ctx limit cv with
      | .error _ => .error ()
      | .ok cvA =>
        let ci : ConstantInfo md := .axiomInfo cvA
        match slotAdvance? ctx.trie limit ci with
        | some limit' =>
          .ok (refreshFinalEnvCaps ctx limit', limit', ⟨ci :: env.consts⟩)
        | none => .error ()
    else checkDeclTrieFinal fuel preAnnotated ev st d recs?
  | .defnDecl _ _ _ => checkDeclTrieFinal fuel preAnnotated ev st d recs?
  | .thmDecl _ _ => checkDeclTrieFinal fuel preAnnotated ev st d recs?
  | .opaqueDecl _ _ => checkDeclTrieFinal fuel preAnnotated ev st d recs?
  | .basisDecl _ => checkDeclTrieFinal fuel preAnnotated ev st d recs?
  | .indDecl _ _ => checkDeclTrieFinal fuel preAnnotated ev st d recs?
  | .quotDecl _ _ => checkDeclTrieFinal fuel preAnnotated ev st d recs?

/-- Fold `checkDeclTrieFinal` over `ds` against shard-immutable `(ctx, limit, env)`. -/
def checkDeclsTrieFinalLoop (fuel : Nat) (preAnnotated : Bool) (ev : Evidences md) :
    FinalEnv md × Nat × Env md → List (Declaration md × Option (BlockRecords md)) →
    SilentM md (FinalEnv md × Nat × Env md)
  | st, [] => .ok st
  | st, (d, recs?) :: ds =>
    match checkDeclTrieFinal fuel preAnnotated ev st d recs? with
    | .error _ => .error ()
    | .ok st' => checkDeclsTrieFinalLoop fuel preAnnotated ev st' ds

/-- Fold `checkDeclTrieFinalUnder` over `ds` against shard-immutable `(ctx, limit, env)`. -/
def checkDeclsTrieFinalUnderLoop (policy : Cached.AxiomPolicy) (fuel : Nat)
    (preAnnotated : Bool) (ev : Evidences md) :
    FinalEnv md × Nat × Env md → List (Declaration md × Option (BlockRecords md)) →
    SilentM md (FinalEnv md × Nat × Env md)
  | st, [] => .ok st
  | st, (d, recs?) :: ds =>
    match checkDeclTrieFinalUnder policy fuel preAnnotated ev st d recs? with
    | .error _ => .error ()
    | .ok st' => checkDeclsTrieFinalUnderLoop policy fuel preAnnotated ev st' ds

/-- Zero-rebuild compositional shard-immutable checker starting from an
already-constructed `(ctx, limit, env₀)`. -/
def checkDeclsTrieFinalFromFinal (fuel : Nat) (preAnnotated : Bool) (ev : Evidences md)
    (ctx : FinalEnv md) (limit : Nat) (env₀ : Env md)
    (ds : List (Declaration md × Option (BlockRecords md))) :
    SilentM md (FinalEnv md × Nat × Env md) :=
  checkDeclsTrieFinalLoop fuel preAnnotated ev (ctx, limit, env₀) ds

/-- Compositional assumption-frontier shard-immutable checker returning
`(ctx', env')`: builds ONE immutable `FinalTrie` from `(env₀, plannedNew)`,
checks `ds`, verifies the final slot ceiling equals `env₀.consts.length + plannedNew.length`
(discharging `NoLateAux`), and returns `(ctx', env')` for subsequent limit-free
`CoreFinal` queries (`Eval`/`Binding`). -/
def checkDeclsTrieFinalFromWithFinal (fuel : Nat) (preAnnotated : Bool) (ev : Evidences md)
    (env₀ : Env md) (plannedNew : List (ConstantInfo md))
    (ds : List (Declaration md × Option (BlockRecords md))) :
    SilentM md (FinalEnv md × Env md) :=
  let final := mkFinalTrieFrom env₀ plannedNew
  let lim0 := env₀.consts.length
  if !addedRecCtorsOkIdx final lim0 env₀.consts then .error ()
  else
    let ctx0 := mkFinalEnvWith (!listHasNatOpRoleFO env₀.consts) final lim0
    match checkDeclsTrieFinalLoop fuel preAnnotated ev (ctx0, lim0, env₀) ds with
    | .error _ => .error ()
    | .ok (ctx', limit', env') =>
      if Nat.beq limit' (lim0 + plannedNew.length) then .ok (ctx', env')
      else .error ()

/-- Compositional assumption-frontier shard-immutable checker returning `env'`. -/
def checkDeclsTrieFinalFrom (fuel : Nat) (preAnnotated : Bool) (ev : Evidences md)
    (env₀ : Env md) (plannedNew : List (ConstantInfo md))
    (ds : List (Declaration md × Option (BlockRecords md))) :
    SilentM md (Env md) :=
  match checkDeclsTrieFinalFromWithFinal fuel preAnnotated ev env₀ plannedNew ds with
  | .ok (_, env') => .ok env'
  | .error _ => .error ()

/-- Full-proof shard-immutable checker from `Env.empty`, returning `(ctx', env')`. -/
def checkDeclsTrieFinalWithFinal (fuel : Nat) (preAnnotated : Bool) (ev : Evidences md)
    (planned : List (ConstantInfo md))
    (ds : List (Declaration md × Option (BlockRecords md))) :
    SilentM md (FinalEnv md × Env md) :=
  checkDeclsTrieFinalFromWithFinal fuel preAnnotated ev Env.empty planned ds

/-- Full-proof shard-immutable checker from `Env.empty`, returning `env'`. -/
def checkDeclsTrieFinal (fuel : Nat) (preAnnotated : Bool) (ev : Evidences md)
    (planned : List (ConstantInfo md))
    (ds : List (Declaration md × Option (BlockRecords md))) :
    SilentM md (Env md) :=
  match checkDeclsTrieFinalWithFinal fuel preAnnotated ev planned ds with
  | .ok (_, env') => .ok env'
  | .error _ => .error ()

/-- Policy-parameterized shard-immutable checker from `env₀`, returning `(ctx', env')`. -/
def checkDeclsTrieFinalUnderFromWithFinal (policy : Cached.AxiomPolicy) (fuel : Nat)
    (preAnnotated : Bool) (ev : Evidences md) (env₀ : Env md)
    (plannedNew : List (ConstantInfo md))
    (ds : List (Declaration md × Option (BlockRecords md))) :
    SilentM md (FinalEnv md × Env md) :=
  let final := mkFinalTrieFrom env₀ plannedNew
  let lim0 := env₀.consts.length
  if !addedRecCtorsOkIdx final lim0 env₀.consts then .error ()
  else
    let ctx0 := mkFinalEnvWith (!listHasNatOpRoleFO env₀.consts) final lim0
    match checkDeclsTrieFinalUnderLoop policy fuel preAnnotated ev (ctx0, lim0, env₀) ds with
    | .error _ => .error ()
    | .ok (ctx', limit', env') =>
      if Nat.beq limit' (lim0 + plannedNew.length) then .ok (ctx', env')
      else .error ()

/-- Policy-parameterized shard-immutable checker from `env₀`, returning `env'`. -/
def checkDeclsTrieFinalUnderFrom (policy : Cached.AxiomPolicy) (fuel : Nat)
    (preAnnotated : Bool) (ev : Evidences md) (env₀ : Env md)
    (plannedNew : List (ConstantInfo md))
    (ds : List (Declaration md × Option (BlockRecords md))) :
    SilentM md (Env md) :=
  match checkDeclsTrieFinalUnderFromWithFinal policy fuel preAnnotated ev env₀ plannedNew ds with
  | .ok (_, env') => .ok env'
  | .error _ => .error ()

end Ix.Kernel

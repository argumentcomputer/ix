module

public import IxCK.Kernel.Checker.CoreFast
public import IxCK.Kernel.Checker.NativeFast
public import IxCK.Kernel.Checker.EvidencePure
public import IxCK.Kernel.Cached.Policy

@[expose] public section

/-!
# Indexed single-`FinalTrie` declaration checker & compositional frontier (`3.2`, `3.6`)

Checks declarations in `SilentM md` (`Unit`-error, `Msg`/`String`-free) against
ONE immutable `FinalTrie md` with monotonic visibility ceiling `limit : Nat`:
* All non-inductive declarations (`.defnDecl`, `.thmDecl`, `.opaqueDecl`,
  `.axiomDecl`, `.basisDecl`, `.quotDecl`, and pinned basis `.indDecl`s) run
  100% on `(final, limit)` via `CoreFast` + `LevelFast` + `evidenceLocalIdx`
  and advance only `limit` via `slotAdvance?` (zero trie mutation, zero O(N)
  `Env.find?` scan, maximum cross-declaration Formal Aiur global trace
  memoization!).
* Every declaration helper threads `fuel : Nat` verbatim (`.pass` wrappers for
  Certified Fuel Erasure) with zero `DecidableEq`/`List.beq`/`List.contains`,
  zero tuple matches, and zero multi-constructor wildcard join points.
* **Compositional assumption-frontier (`3.6`)**:
  - `checkDeclsIndexedFrom` installs an authenticated assumption frontier `env₀`
    into slots `1 .. env₀.consts.length` via `mkFinalTrieFrom` WITHOUT
    re-checking assumed bodies, then checks only `ds`;
  - `checkDeclsIndexedFromFinal` starts from an already-built `final` trie at
    `(limit, env₀)` with zero rebuild;
  - `checkDeclsIndexed` checks from `Env.empty` at `limit = 0`;
  - `checkDeclsIndexedUnder` / `checkDeclsFrom` / `checkDeclsFromUnder`
    compose with `Cached.AxiomPolicy` and `Cached.AcceptsRefUnder`.

Soundness into `Rules.DeclRunJ`, `Model.EnvModelT`, `Model.EnvModelOk`,
`Cached.StrongModel`, `Cached.AcceptsRefUnder`, `no_proof_of_False`, and
`no_proof_of_Empty` is proved in `IxCK/Kernel/Verify/Indexed.lean`,
`IxCK/Kernel/Verify/Cached/IndexedRef.lean`, and
`IxCK/Kernel/Audit/IndexedAudit.lean`.
-/

namespace Ix.Kernel

/-! ## Indexed declaration helpers (`.pass` wrappers over `CoreFast` & `LevelFast`) -/

/-- Install one pinned basis declaration against `final` at slot `limit + 1`. -/
def installBasisDeclIndexed (final : FinalTrie md) (st : Nat × Env md)
    (ci : ConstantInfo md) : SilentM md (Nat × Env md) :=
  let (limit, env) := st
  if (indexedFind? final limit ci.name).isNone then
    match slotAdvance? final limit ci with
    | some limit' => .ok (limit', ⟨ci :: env.consts⟩)
    | none => .error ()
  else .error ()

/-- Install a list of pinned basis declarations against `final`. -/
def installBasisListIndexed (final : FinalTrie md) :
    Nat × Env md → List (ConstantInfo md) → SilentM md (Nat × Env md)
  | st, [] => .ok st
  | st, ci :: rest =>
    match installBasisDeclIndexed final st ci with
    | .error _ => .error ()
    | .ok st' => installBasisListIndexed final st' rest

/-- Check and install a pinned basis block against `(final, limit)`. -/
def checkBasisDeclIndexed (final : FinalTrie md) (st : Nat × Env md)
    (kind : BasisKind) : SilentM md (Nat × Env md) :=
  let (limit, _) := st
  if basisKindIsQuotFO kind then
    if optIsEqAFO (indexedFind? final limit eqName) then
      installBasisListIndexed final st kind.declsA
    else .error ()
  else
    installBasisListIndexed final st kind.declsA

/-- Indexed `checkConstantVal` using `CoreFast` (`annotateFast`, `inferFast`, `ensureSortFast`). -/
def checkConstantValIndexed (fuel : Nat) (preAnnotated : Bool)
    (final : FinalTrie md) (limit : Nat) (cv : ConstantVal md) :
    SilentM md (ConstantVal md) :=
  if (indexedFind? final limit cv.name).isSome then .error ()
  else if keyListContainsFO reservedBasisNames cv.name then .error ()
  else if keyIsProjFnShapeFO cv.name then .error ()
  else if !natListNodupFO cv.levelParams then .error ()
  else if !looseBVarsBoundedFO 0 cv.type then .error ()
  else if hasFvarFO cv.type then .error ()
  else
    match annotateFast fuel final limit preAnnotated 0 cv.type with
    | .error _ => .error ()
    | .ok type' =>
      if !(exprAllLevelParamsDefinedFO cv.levelParams cv.type &&
          exprAllLevelParamsDefinedFO cv.levelParams type') then .error ()
      else if !constsResolveIdx final limit type' then .error ()
      else
        match inferFast fuel final limit 0 type' with
        | .error _ => .error ()
        | .ok stype =>
          match ensureSortFast fuel final limit 0 stype with
          | .error _ => .error ()
          | .ok _ => .ok { cv with type := type' }

/-- Indexed `checkDefnVal`: annotates and checks `value`, then verifies slot `limit + 1`. -/
def checkDefnValIndexed (fuel : Nat) (preAnnotated : Bool)
    (final : FinalTrie md) (limit : Nat) (env : Env md)
    (cv : ConstantVal md) (value : Expr md) (hint : ReducibilityHint) :
    SilentM md (Nat × Env md × Expr md) :=
  if !looseBVarsBoundedFO 0 value then .error ()
  else if hasFvarFO value then .error ()
  else
    match annotateFast fuel final limit preAnnotated 0 value with
    | .error _ => .error ()
    | .ok jv =>
      if !(exprAllLevelParamsDefinedFO cv.levelParams value &&
          exprAllLevelParamsDefinedFO cv.levelParams jv) then .error ()
      else if !constsResolveIdx final limit jv then .error ()
      else
        match inferFast fuel final limit 0 jv with
        | .error _ => .error ()
        | .ok vtype =>
          match isDefEqFast fuel final limit 0 vtype cv.type with
          | .error _ => .error ()
          | .ok ok =>
            match ok with
            | false => .error ()
            | true =>
              let ci : ConstantInfo md := .defnInfo cv jv hint
              match slotAdvance? final limit ci with
              | some limit' => .ok (limit', ⟨ci :: env.consts⟩, jv)
              | none => .error ()

/-- Indexed `checkThmVal`: checks `Prop` type via `Level.isEquivPure`, checks
value via `CoreFast`, stores annotated `jv` (matching `Model.rulesJ`), and
verifies slot `limit + 1`. -/
def checkThmValIndexed (fuel : Nat) (preAnnotated : Bool)
    (final : FinalTrie md) (limit : Nat) (env : Env md)
    (cv : ConstantVal md) (value : Expr md) :
    SilentM md (Nat × Env md) :=
  match inferFast fuel final limit 0 cv.type with
  | .error _ => .error ()
  | .ok stype =>
    match ensureSortFast fuel final limit 0 stype with
    | .error _ => .error ()
    | .ok u =>
      match Level.isEquivPure fuel u .zero with
      | none => .error ()
      | some b0 =>
        match b0 with
        | false => .error ()
        | true =>
          if !looseBVarsBoundedFO 0 value then .error ()
          else if hasFvarFO value then .error ()
          else
            match annotateFast fuel final limit preAnnotated 0 value with
            | .error _ => .error ()
            | .ok jv =>
              if !(exprAllLevelParamsDefinedFO cv.levelParams value &&
                  exprAllLevelParamsDefinedFO cv.levelParams jv) then .error ()
              else if !constsResolveIdx final limit jv then .error ()
              else
                match inferFast fuel final limit 0 jv with
                | .error _ => .error ()
                | .ok vtype =>
                  match isDefEqFast fuel final limit 0 vtype cv.type with
                  | .error _ => .error ()
                  | .ok ok =>
                    match ok with
                    | false => .error ()
                    | true =>
                      let ci : ConstantInfo md := .thmInfo cv jv
                      match slotAdvance? final limit ci with
                      | some limit' => .ok (limit', ⟨ci :: env.consts⟩)
                      | none => .error ()

/-- Indexed `checkOpaqueVal`: checks value via `CoreFast`, installs `.axiomInfo cv`,
and verifies slot `limit + 1`. -/
def checkOpaqueValIndexed (fuel : Nat) (preAnnotated : Bool)
    (final : FinalTrie md) (limit : Nat) (env : Env md)
    (cv : ConstantVal md) (value : Expr md) :
    SilentM md (Nat × Env md) :=
  if !looseBVarsBoundedFO 0 value then .error ()
  else if hasFvarFO value then .error ()
  else
    match annotateFast fuel final limit preAnnotated 0 value with
    | .error _ => .error ()
    | .ok jv =>
      if !(exprAllLevelParamsDefinedFO cv.levelParams value &&
          exprAllLevelParamsDefinedFO cv.levelParams jv) then .error ()
      else if !constsResolveIdx final limit jv then .error ()
      else
        match inferFast fuel final limit 0 jv with
        | .error _ => .error ()
        | .ok vtype =>
          match isDefEqFast fuel final limit 0 vtype cv.type with
          | .error _ => .error ()
          | .ok ok =>
            match ok with
            | false => .error ()
            | true =>
              let ci : ConstantInfo md := .axiomInfo cv
              match slotAdvance? final limit ci with
              | some limit' => .ok (limit', ⟨ci :: env.consts⟩)
              | none => .error ()

/-- Indexed `certifyNatEqs` using `isDefEqFast`. -/
def certifyNatEqsIndexed (fuel : Nat) (final : FinalTrie md) (limit : Nat) :
    List (Expr md × Expr md) → SilentM md Bool
  | [] => .ok true
  | eq :: rest =>
    match isDefEqFast fuel final limit 2 eq.1 eq.2 with
    | .error _ => .error ()
    | .ok ok =>
      match ok with
      | true => certifyNatEqsIndexed fuel final limit rest
      | false => .ok false

/-- First-order indexed twin of `refClosureTrie (indexedFind? final limit)`. -/
def refClosureIdx (final : FinalTrie md) (limit : Nat) :
    Nat → List (Key md) → KeyTrie md Unit → Nat → Option (KeyTrie md Unit)
  | 0, _, _, _ => none
  | fuel + 1, todo, cl, goBudget =>
    match todo with
    | [] => some cl
    | k :: todo =>
      if cl.contains k then
        refClosureIdx final limit fuel todo cl goBudget
      else
        let cl' := cl.insert k ()
        match indexedFind? final limit k with
        | none => refClosureIdx final limit fuel todo cl' goBudget
        | some ci =>
          let refExprs := constantInfoRefExprsFO ci
          let refKeys := constantInfoRefKeysFO ci
          let (_, exprKeys, nodes, cap) :=
            collectExprKeysList refExprs cl' [] 0 0
          let stepCost := refKeys.length + cap
          if nodes ≤ walkFuel && stepCost ≤ goBudget then
            refClosureIdx final limit fuel (refKeys ++ exprKeys ++ todo) cl' (goBudget - stepCost)
          else none

/-- First-order indexed twin of `evidenceLocalTrie (indexedFind? final limit)`. -/
def evidenceLocalIdx (final : FinalTrie md) (limit : Nat) (c : Key md) (annVal : Expr md)
    (proofs : List (Expr md)) : Bool :=
  let (_, annKeys, annNodes, annCap) := collectExprKeys annVal .empty [] 0 0
  let deps := evidenceDepKeysFO c
  let initCost := annCap + deps.length
  if annNodes ≤ walkFuel && initCost ≤ walkFuel then
    match refClosureIdx final limit walkFuel (annKeys ++ deps) .empty (walkFuel - initCost) with
    | none => false
    | some cl => allProofsIn cl c annVal proofs
  else false

/-- Indexed `checkDivModCerts` using `CoreFast` (`annotateFast`, `inferFast`, `isDefEqFast`). -/
def checkDivModCertsIndexed (fuel : Nat) (preAnnotated : Bool)
    (final : FinalTrie md) (limit : Nat) (c : Key md) (annVal : Expr md)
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
      if divModCertGuardIdx final limit c annVal s.1 s.2 proof then
        match annotateFast fuel final limit preAnnotated 4
            (divModCertApplied (exprSubstConstAllFO c annVal proof)
              (substConst0List c annVal s.1)) with
        | .error _ => .error ()
        | .ok appliedA =>
          match inferFast fuel final limit 4 appliedA with
          | .error _ => .error ()
          | .ok tp =>
            match isDefEqFast fuel final limit 4 tp (exprSubstConst0FO c annVal s.2) with
            | .error _ => .error ()
            | .ok ok =>
              match ok with
              | true => checkDivModCertsIndexed fuel preAnnotated final limit c annVal srest prest
              | false => .ok false
      else .ok false

/-- Fallback retry for `checkDivModEvidenceIndexed` / `checkDivModEvidenceTrie` when
`preAnnotated = true` fails (avoids wildcard join-point closure). -/
@[inline] def checkDivModRetryIndexed (fuel : Nat) (preAnnotated : Bool)
    (final : FinalTrie md) (limit : Nat) (c : Key md) (value' : Expr md)
    (stmts : List (List (Expr md) × Expr md)) (proofs : List (Expr md)) : SilentM md Unit :=
  if preAnnotated then
    match checkDivModCertsIndexed fuel false final limit c value' stmts proofs with
    | .error _ => .error ()
    | .ok ok =>
      match ok with
      | true => .ok ()
      | false => .error ()
  else .error ()

/-- Indexed `checkDivModEvidence`: replaces `Roles.evidenceLocal` with `evidenceLocalIdx`
and uses `(final, limit)` / `(final, limit2)` for all guards and certificates. Tries
`preAnnotated` first (skipping `annotPwPi`/`annotPwLam` when Ixon v5 `BinderBlock`s are
attached to evidence proofs) and falls back cleanly to `preAnnotated := false` if unannotated. -/
def checkDivModEvidenceIndexed (fuel : Nat) (preAnnotated : Bool) (ev : Evidences md)
    (final : FinalTrie md) (limit limit2 : Nat) (c : Key md) (value' : Expr md) :
    SilentM md Unit :=
  if divModEnvGuardIdx final limit2 c then
    match evidenceProofsFO ev c with
    | some proofs =>
      if divModCertsGuardIdx proofs final limit c value' &&
          evidenceLocalIdx final limit c value' proofs then
        let stmts := divModCertStmtsFO c
        match checkDivModCertsIndexed fuel preAnnotated final limit c value' stmts proofs with
        | .error _ => checkDivModRetryIndexed fuel preAnnotated final limit c value' stmts proofs
        | .ok okc =>
          match okc with
          | true => .ok ()
          | false => checkDivModRetryIndexed fuel preAnnotated final limit c value' stmts proofs
      else .error ()
    | none => .error ()
  else .error ()

/-! ## First-order `CoreFast` inductive `CheckerOps` (zero `coreKnotSilent` dependency) -/

/-- First-order `CoreFast` + `LevelFast` `CheckerOps` over `SilentM md` with
explicit `natOps` gate (for `natOps = true`, definitionally equal to `fastOpsSilent`). -/
def fastOpsSilentNat (natOps : Bool) (fuel : Nat) (preAnnotated : Bool) :
    CheckerOps md (SilentM md) where
  annotate env d e := annotateFastP { natOps } fuel (mkTrieOfEnv env) 0 preAnnotated d e
  inferType env d e := inferFastP { natOps } fuel (mkTrieOfEnv env) 0 d e
  isDefEq env d a b := isDefEqFastP { natOps } fuel (mkTrieOfEnv env) 0 d a b
  ensureSort env d e := ensureSortFastP { natOps } fuel (mkTrieOfEnv env) 0 d e
  whnf env d e := whnfFastP { natOps } fuel (mkTrieOfEnv env) 0 d e
  leqLevel l r := liftOptSilent (Level.leqPure fuel l r)
  orElse act k :=
    match act with
    | .ok true => .ok ()
    | .ok false => k none
    | .error () => k none

/-- First-order `CoreFast` + `LevelFast` `CheckerOps` over `SilentM md`.
Backs inductive declaration checking (`checkNative` / `checkModeledFast`) without
pulling the higher-order `coreKnotSilent` / `fueledOpsSilent` kernel into compiled
circuits. -/
def fastOpsSilent (fuel : Nat) (preAnnotated : Bool) : CheckerOps md (SilentM md) where
  annotate env d e := annotateFast fuel (mkTrieOfEnv env) 0 preAnnotated d e
  inferType env d e := inferFast fuel (mkTrieOfEnv env) 0 d e
  isDefEq env d a b := isDefEqFast fuel (mkTrieOfEnv env) 0 d a b
  ensureSort env d e := ensureSortFast fuel (mkTrieOfEnv env) 0 d e
  whnf env d e := whnfFast fuel (mkTrieOfEnv env) 0 d e
  leqLevel l r := liftOptSilent (Level.leqPure fuel l r)
  orElse act k :=
    match act with
    | .ok true => .ok ()
    | .ok false => k none
    | .error () => k none

/-- Constant-fuel (`2^40 ≥ 2^39`) first-order `CoreFast` + `LevelFast` `CheckerOps`
over `SilentM md`. Embeds literal `1099511627776` (`fastCheckFuel`) directly in each
operation instead of capturing a dynamic `fuel` parameter inside closure fields, so
Certified Fuel Erasure (`exact2Pow39 = true`) erases `fuel` cleanly across
`TrieCheck`/`Indexed`/`CoreFast`/`LevelFast`. -/
def fastOpsSilentConst (preAnnotated : Bool) : CheckerOps md (SilentM md) where
  annotate env d e := annotateFast 1099511627776 (mkTrieOfEnv env) 0 preAnnotated d e
  inferType env d e := inferFast 1099511627776 (mkTrieOfEnv env) 0 d e
  isDefEq env d a b := isDefEqFast 1099511627776 (mkTrieOfEnv env) 0 d a b
  ensureSort env d e := ensureSortFast 1099511627776 (mkTrieOfEnv env) 0 d e
  whnf env d e := whnfFast 1099511627776 (mkTrieOfEnv env) 0 d e
  leqLevel l r := liftOptSilent (Level.leqPure 1099511627776 l r)
  orElse act k :=
    match act with
    | .ok true => .ok ()
    | .ok false => k none
    | .error () => k none

/-- Generic modeled-inductive block checker matching `Semantics.DeclIndRunJ` 1-to-1
(single-type structures and inductives are handled by `checkNative`; omitting the
legacy single-ctor `_model.proj_i` arm keeps `checkProjIota` out of compiled circuits). -/
def checkModeledFast {m : Type → Type} [Monad m] [MonadExcept (CheckError md) m]
    (ops : CheckerOps md m) (env : Env md) (block : List (ConstantInfo md)) : m (Env md) := do
  let recs := block.filter (fun ci => match ci with
    | .recInfo _ _ _ _ => true | _ => false)
  let nonrecs := block.filter (fun ci => match ci with
    | .recInfo _ _ _ _ => false | _ => true)
  unless recsFormSuffix block do
    throw (.notImplemented "recursor before other block members")
  let blockNames := block.map (·.name)
  let env₂ ← nonrecs.foldlM (checkIndMember ops blockNames {}) env
  checkIndRecs .verified ops blockNames env₂ recs

/-! ## Single-declaration and fold entrypoints over ONE immutable `FinalTrie` -/

/-- Check one declaration against the immutable `final` trie at `(limit, env)`,
advancing only `limit` via `slotAdvance?`. Enforces `declAnchorOkFO`
(`Declaration.anchorMismatch?` + never-installed role guards) before dispatch. -/
def checkDeclIndexed (fuel : Nat) (preAnnotated : Bool) (ev : Evidences md)
    (final : FinalTrie md) (st : Nat × Env md) (d : Declaration md) :
    SilentM md (Nat × Env md) :=
  if !declAnchorOkFO d then .error ()
  else
  let (limit, env) := st
  match d with
  | .defnDecl cv value hint =>
    if keyIsCompilerTrustFO cv.name then .error ()
    else
      match checkConstantValIndexed fuel preAnnotated final limit cv with
      | .error _ => .error ()
      | .ok cv' =>
        match checkDefnValIndexed fuel preAnnotated final limit env cv' value hint with
        | .error _ => .error ()
        | .ok (limit2, env2, value') =>
          let natOk : SilentM md Unit :=
            if keyListContainsFO natOpNames cv'.name then
              if !evidenceDefeqOkFO ev cv'.name then .error ()
              else if !(natOpGuardIdx final limit2 cv'.name &&
                  allNatOpStoredOkIdx final limit2 (natOpDepsFO cv'.name)) then .error ()
              else
                match certifyNatEqsIndexed fuel final limit
                    (substNatOpEqs cv'.name value' (natOpEquationsFO 0 cv'.name)) with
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
              match checkDivModEvidenceIndexed fuel preAnnotated ev final limit limit2
                  cv'.name value' with
              | .ok _ => .ok (limit2, env2)
              | .error _ => .error ()
            else .ok (limit2, env2)
  | .thmDecl cv value =>
    if keyIsCompilerTrustFO cv.name then .error ()
    else
      match checkConstantValIndexed fuel preAnnotated final limit cv with
      | .error _ => .error ()
      | .ok cv' => checkThmValIndexed fuel preAnnotated final limit env cv' value
  | .opaqueDecl cv value =>
    if keyIsCompilerTrustOpaqueFO cv.name then
      if (anchorMismatch?FO cv).isNone then
        if (indexedFind? final limit cv.name).isSome then .error ()
        else if !looseBVarsBoundedFO 0 value then .error ()
        else if hasFvarFO value then .error ()
        else if !exprAllLevelParamsDefinedFO cv.levelParams value then .error ()
        else
          match checkConstantValIndexed fuel preAnnotated final limit cv with
          | .ok _ => .ok (limit, env)
          | .error _ => .error ()
      else .error ()
    else if keyIsCompilerTrustAxiomFO cv.name then .error ()
    else
      match checkConstantValIndexed fuel preAnnotated final limit cv with
      | .error _ => .error ()
      | .ok cv' => checkOpaqueValIndexed fuel preAnnotated final limit env cv' value
  | .axiomDecl cv =>
    if keyEqFO cv.name quotSoundName then
      if quotSoundAxiomCanonEqFO cv then
        .ok (limit, env)
      else .error ()
    else if keyIsCompilerTrustAxiomFO cv.name then
      if (anchorMismatch?FO cv).isNone then
        if (indexedFind? final limit cv.name).isSome then .error ()
        else if keyIsTrustCompilerFO cv.name then
          match checkConstantValIndexed fuel preAnnotated final limit cv with
          | .ok _ => .ok (limit, env)
          | .error _ => .error ()
        else if !natListNodupFO cv.levelParams then .error ()
        else if !looseBVarsBoundedFO 0 cv.type then .error ()
        else if hasFvarFO cv.type then .error ()
        else if !exprAllLevelParamsDefinedFO cv.levelParams cv.type then .error ()
        else .ok (limit, env)
      else .error ()
    else if keyIsCompilerTrustOpaqueFO cv.name then .error ()
    else
      match checkConstantValIndexed fuel preAnnotated final limit cv with
      | .error _ => .error ()
      | .ok cvA =>
        if stdAxiomOkIdx final limit cvA then
          let ci : ConstantInfo md := .axiomInfo cvA
          match slotAdvance? final limit ci with
          | some limit' => .ok (limit', ⟨ci :: env.consts⟩)
          | none => .error ()
        else if keyEqFO cvA.name propextName || keyEqFO cvA.name choiceName then .error ()
        else if keyEqFO cvA.name sorryAxName then .ok (limit, env)
        else .error ()
  | .basisDecl kind => checkBasisDeclIndexed final st kind
  | .indDecl block nP =>
    if !indShapeOkIdx final limit block then .error ()
    else
      match basisPinHitFO block with
      | some kind => checkBasisDeclIndexed final st kind
      | none =>
        if indParamsOkFO nP block then
          let res : SilentM md (Env md) :=
            match nativeParts?FO nP block with
            | some p =>
              if (indexedFind? final limit (auxKey p.cvT.name .model)).isSome then
                checkModeledFO env block
              else
                checkNativeFast env p
            | none => checkModeledFO env block
          match res with
          | .error _ => .error ()
          | .ok env' =>
            let k := env'.consts.length - env.consts.length
            let added := env'.consts.take k
            if constantInfoListEqFO (env'.consts.drop k) env.consts then
              match slotAdvanceRev? final limit added with
              | some limit' => .ok (limit', env')
              | none => .error ()
            else .error ()
        else .error ()
  | .quotDecl k cv =>
    if quotPinHitFO k cv then
      match k with
      | .type => checkBasisDeclIndexed final st .quotK
      | .ctor => .ok (limit, env)
      | .lift => .ok (limit, env)
      | .ind => .ok (limit, env)
      | .sound => .ok (limit, env)
    else .error ()

/-- Policy-parameterized indexed declaration checker (admits user axioms when
`policy.admits cv.name` is true, matching `Cached.AxiomPolicy`; explicit 7-ctor
`Declaration` dispatch eliminates wildcard join point). -/
def checkDeclIndexedUnder (policy : Cached.AxiomPolicy) (fuel : Nat)
    (preAnnotated : Bool) (ev : Evidences md)
    (final : FinalTrie md) (st : Nat × Env md) (d : Declaration md) :
    SilentM md (Nat × Env md) :=
  match d with
  | .axiomDecl cv =>
    if policy.admits cv.name then
      let (limit, env) := st
      match checkConstantValIndexed fuel preAnnotated final limit cv with
      | .error _ => .error ()
      | .ok cvA =>
        let ci : ConstantInfo md := .axiomInfo cvA
        match slotAdvance? final limit ci with
        | some limit' => .ok (limit', ⟨ci :: env.consts⟩)
        | none => .error ()
    else checkDeclIndexed fuel preAnnotated ev final st d
  | .defnDecl _ _ _ => checkDeclIndexed fuel preAnnotated ev final st d
  | .thmDecl _ _ => checkDeclIndexed fuel preAnnotated ev final st d
  | .opaqueDecl _ _ => checkDeclIndexed fuel preAnnotated ev final st d
  | .basisDecl _ => checkDeclIndexed fuel preAnnotated ev final st d
  | .indDecl _ _ => checkDeclIndexed fuel preAnnotated ev final st d
  | .quotDecl _ _ => checkDeclIndexed fuel preAnnotated ev final st d

/-- Fold `checkDeclIndexed` over `ds` against ONE immutable `final` trie. -/
def checkDeclsIndexedLoop (fuel : Nat) (preAnnotated : Bool) (ev : Evidences md)
    (final : FinalTrie md) : Nat × Env md → List (Declaration md) → SilentM md (Nat × Env md)
  | st, [] => .ok st
  | st, d :: ds =>
    match checkDeclIndexed fuel preAnnotated ev final st d with
    | .error _ => .error ()
    | .ok st' => checkDeclsIndexedLoop fuel preAnnotated ev final st' ds

/-- Fold `checkDeclIndexedUnder` over `ds` against ONE immutable `final` trie. -/
def checkDeclsIndexedUnderLoop (policy : Cached.AxiomPolicy) (fuel : Nat)
    (preAnnotated : Bool) (ev : Evidences md) (final : FinalTrie md) :
    Nat × Env md → List (Declaration md) → SilentM md (Nat × Env md)
  | st, [] => .ok st
  | st, d :: ds =>
    match checkDeclIndexedUnder policy fuel preAnnotated ev final st d with
    | .error _ => .error ()
    | .ok st' => checkDeclsIndexedUnderLoop policy fuel preAnnotated ev final st' ds

/-- **Zero-rebuild compositional indexed checker (`3.2` + `3.6`)**: checks `ds`
starting from an already-populated immutable `final` trie at `(limit, env₀)`. -/
def checkDeclsIndexedFromFinal (fuel : Nat) (preAnnotated : Bool) (ev : Evidences md)
    (final : FinalTrie md) (limit : Nat) (env₀ : Env md)
    (ds : List (Declaration md)) : SilentM md (Nat × Env md) :=
  checkDeclsIndexedLoop fuel preAnnotated ev final (limit, env₀) ds

/-- **Compositional assumption-frontier indexed checker (`3.2` + `3.6`)**:
installs an authenticated assumption frontier `env₀` into slots
`1 .. env₀.consts.length` of ONE immutable `FinalTrie` without re-checking
assumed bodies, then checks only `ds` against `plannedNew`. -/
def checkDeclsIndexedFrom (fuel : Nat) (preAnnotated : Bool) (ev : Evidences md)
    (env₀ : Env md) (plannedNew : List (ConstantInfo md))
    (ds : List (Declaration md)) : SilentM md (Env md) :=
  let final := mkFinalTrieFrom env₀ plannedNew
  match checkDeclsIndexedLoop fuel preAnnotated ev final (env₀.consts.length, env₀) ds with
  | .ok (_, env') => .ok env'
  | .error _ => .error ()

/-- **Full-proof indexed checker (`3.2` + `3.3` + `3.4` + `3.5`)**:
builds ONE immutable `FinalTrie` from `planned` and checks `ds` from `Env.empty`. -/
def checkDeclsIndexed (fuel : Nat) (preAnnotated : Bool) (ev : Evidences md)
    (planned : List (ConstantInfo md)) (ds : List (Declaration md)) :
    SilentM md (Env md) :=
  checkDeclsIndexedFrom fuel preAnnotated ev Env.empty planned ds

/-- Policy-parameterized indexed checker from an assumption frontier `env₀`. -/
def checkDeclsIndexedUnderFrom (policy : Cached.AxiomPolicy) (fuel : Nat)
    (preAnnotated : Bool) (ev : Evidences md) (env₀ : Env md)
    (plannedNew : List (ConstantInfo md)) (ds : List (Declaration md)) :
    SilentM md (Env md) :=
  let final := mkFinalTrieFrom env₀ plannedNew
  match checkDeclsIndexedUnderLoop policy fuel preAnnotated ev final
      (env₀.consts.length, env₀) ds with
  | .ok (_, env') => .ok env'
  | .error _ => .error ()

/-- **Pure compositional assumption-frontier checker (`3.6`)**: folds `checkDecl`
from any authenticated frontier environment `env₀` without re-checking `env₀`. -/
def checkDeclsFrom (mode : CheckMode) (F : Nat) (ev : Evidences md)
    (env₀ : Env md) (ds : List (Declaration md)) : CheckM md (Env md) :=
  ds.foldlM (checkDecl mode (fueledOps mode F) ev) env₀

end Ix.Kernel

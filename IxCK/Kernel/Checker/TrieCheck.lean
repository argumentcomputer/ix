module

public import IxCK.Kernel.Checker.Indexed

@[expose] public section

/-!
# Growing-trie pure declaration checker (`3.2` + `3.3` + `3.4` + `3.5` + `3.6`)

Zero-oracle twin of `IxCK/Kernel/Checker/Indexed.lean`: instead of requiring a
pre-computed `planned : List (ConstantInfo md)` oracle, maintains a persistent
`FinalTrie md` at constant `limit = 0`, updating via `trie.overlay ci`
(`trie.insert ci.name (0, ci)`) after each accepted declaration (and
`trie.overlayList added` after non-basis inductives / structure `.projInfo`
tables).

Reuses 100% of:
* `KeyTrie` O(log N) lookup (`Env.Indexed`)
* FuelErase-ready `.peel`/`.pass` `LevelFast` & `CoreFast` with closed-subterm
  `depth := 0` rebasing (`!e.hasFvar`)
* `preAnnotated : Bool` (`3.4`) binder-pass skipping
* `SilentM` (`Except Unit`) error erasure & `evidenceLocalIdx` (`3.1`, `3.5`)
* Compositional assumption-frontier checking from any `env₀` (`3.6`)
* First-order single-scrutinee equalities and dispatches (`Checker.EqFast`) with
  zero `DecidableEq`/`List.beq`/`List.contains` and zero wildcard join points.

Returns `(trie, env)` via `checkDeclsTrieWithFinal` / `checkDeclsTrieFromWithFinal`
so callers (such as `ClaimVerify.lean` `Eval` and `Binding` role `.eqns`) can
invoke `whnfFast`/`inferFast`/`annotateFast`/`ensureSortFast`/`isDefEqFast`
directly on `(trie, 0)` without rebuilding the trie.
-/

namespace Ix.Kernel

/-- Install one basis constant into `(trie, env)` at counter `0`. -/
def installBasisDeclTrie (st : FinalTrie md × Env md) (ci : ConstantInfo md) :
    SilentM md (FinalTrie md × Env md) :=
  let (trie, env) := st
  if (indexedFind? trie 0 ci.name).isNone then
    .ok (trie.overlay ci, ⟨ci :: env.consts⟩)
  else .error ()

/-- Install a chronological list of basis constants into `(trie, env)`. -/
def installBasisListTrie (st : FinalTrie md × Env md) :
    List (ConstantInfo md) → SilentM md (FinalTrie md × Env md)
  | [] => .ok st
  | ci :: rest =>
    match installBasisDeclTrie st ci with
    | .error _ => .error ()
    | .ok st' => installBasisListTrie st' rest

/-- Check and install a pinned basis declaration into `(trie, env)`. -/
def checkBasisDeclTrie (st : FinalTrie md × Env md) (kind : BasisKind) :
    SilentM md (FinalTrie md × Env md) :=
  let (trie, _) := st
  if basisKindIsQuotFO kind then
    if optIsEqAFO (indexedFind? trie 0 eqName) then
      installBasisListTrie st kind.declsA
    else .error ()
  else installBasisListTrie st kind.declsA

/-- Check a definition body against `(trie, 0)` and install into `(trie, env)`. -/
def checkDefnValTrie (fuel : Nat) (preAnnotated : Bool)
    (trie : FinalTrie md) (env : Env md)
    (cv : ConstantVal md) (value : Expr md) (hint : ReducibilityHint) :
    SilentM md (FinalTrie md × Env md × Expr md) :=
  if !looseBVarsBoundedFO 0 value then .error ()
  else if hasFvarFO value then .error ()
  else
    match annotateFast fuel trie 0 preAnnotated 0 value with
    | .error _ => .error ()
    | .ok jv =>
      if !(exprAllLevelParamsDefinedFO cv.levelParams value &&
          exprAllLevelParamsDefinedFO cv.levelParams jv) then .error ()
      else if !constsResolveIdx trie 0 jv then .error ()
      else
        match inferFast fuel trie 0 0 jv with
        | .error _ => .error ()
        | .ok vtype =>
          match isDefEqFast fuel trie 0 0 vtype cv.type with
          | .error _ => .error ()
          | .ok ok =>
            match ok with
            | false => .error ()
            | true =>
              let ci : ConstantInfo md := .defnInfo cv jv hint
              .ok (trie.overlay ci, ⟨ci :: env.consts⟩, jv)

/-- Check a theorem body against `(trie, 0)` and install into `(trie, env)`. -/
def checkThmValTrie (fuel : Nat) (preAnnotated : Bool)
    (trie : FinalTrie md) (env : Env md)
    (cv : ConstantVal md) (value : Expr md) :
    SilentM md (FinalTrie md × Env md) :=
  match inferFast fuel trie 0 0 cv.type with
  | .error _ => .error ()
  | .ok stype =>
    match ensureSortFast fuel trie 0 0 stype with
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
            match annotateFast fuel trie 0 preAnnotated 0 value with
            | .error _ => .error ()
            | .ok jv =>
              if !(exprAllLevelParamsDefinedFO cv.levelParams value &&
                  exprAllLevelParamsDefinedFO cv.levelParams jv) then .error ()
              else if !constsResolveIdx trie 0 jv then .error ()
              else
                match inferFast fuel trie 0 0 jv with
                | .error _ => .error ()
                | .ok vtype =>
                  match isDefEqFast fuel trie 0 0 vtype cv.type with
                  | .error _ => .error ()
                  | .ok ok =>
                    match ok with
                    | false => .error ()
                    | true =>
                      let ci : ConstantInfo md := .thmInfo cv jv
                      .ok (trie.overlay ci, ⟨ci :: env.consts⟩)

/-- Check an opaque body against `(trie, 0)` and install as an opaque entry into `(trie, env)`. -/
def checkOpaqueValTrie (fuel : Nat) (preAnnotated : Bool)
    (trie : FinalTrie md) (env : Env md)
    (cv : ConstantVal md) (value : Expr md) :
    SilentM md (FinalTrie md × Env md) :=
  if !looseBVarsBoundedFO 0 value then .error ()
  else if hasFvarFO value then .error ()
  else
    match annotateFast fuel trie 0 preAnnotated 0 value with
    | .error _ => .error ()
    | .ok jv =>
      if !(exprAllLevelParamsDefinedFO cv.levelParams value &&
          exprAllLevelParamsDefinedFO cv.levelParams jv) then .error ()
      else if !constsResolveIdx trie 0 jv then .error ()
      else
        match inferFast fuel trie 0 0 jv with
        | .error _ => .error ()
        | .ok vtype =>
          match isDefEqFast fuel trie 0 0 vtype cv.type with
          | .error _ => .error ()
          | .ok ok =>
            match ok with
            | false => .error ()
            | true =>
              let ci : ConstantInfo md := .axiomInfo cv
              .ok (trie.overlay ci, ⟨ci :: env.consts⟩)

/-- Check `Nat.div`/`Nat.mod` evidence against pre-install `trie` and post-install `trie2`
using `evidenceLocalIdx` (zero `Std.HashSet`). Tries `preAnnotated` first (skipping
`annotPwPi`/`annotPwLam` when Ixon v5 `BinderBlock`s are attached to evidence proofs)
and falls back cleanly to `preAnnotated := false` if unannotated. -/
def checkDivModEvidenceTrie (fuel : Nat) (preAnnotated : Bool) (ev : Evidences md)
    (trie trie2 : FinalTrie md) (c : Key md) (annVal : Expr md) : SilentM md Unit :=
  if !divModEnvGuardIdx trie2 0 c then .error ()
  else
    match evidenceProofsFO ev c with
    | none => .error ()
    | some proofs =>
      if !(divModCertsGuardIdx proofs trie 0 c annVal &&
          evidenceLocalIdx trie 0 c annVal proofs) then .error ()
      else
        let stmts := divModCertStmtsFO c
        match checkDivModCertsIndexed fuel preAnnotated trie 0 c annVal stmts proofs with
        | .error _ => checkDivModRetryIndexed fuel preAnnotated trie 0 c annVal stmts proofs
        | .ok okc =>
          match okc with
          | true => .ok ()
          | false => checkDivModRetryIndexed fuel preAnnotated trie 0 c annVal stmts proofs

/-- **Growing-trie single-declaration checker (`3.2` + `3.3` + `3.4` + `3.5`)**:
zero `planned` oracle, persistent `KeyTrie` updates at constant `limit = 0`.
Enforces `declAnchorOkFO` (`Declaration.anchorMismatch?` + never-installed role
guards) before dispatch. -/
def checkDeclTrie (fuel : Nat) (preAnnotated : Bool) (ev : Evidences md)
    (st : FinalTrie md × Env md) (d : Declaration md) :
    SilentM md (FinalTrie md × Env md) :=
  if !declAnchorOkFO d then .error ()
  else
  let (trie, env) := st
  match d with
  | .defnDecl cv value hint =>
    if keyIsCompilerTrustFO cv.name then .error ()
    else
      match checkConstantValIndexed fuel preAnnotated trie 0 cv with
      | .error _ => .error ()
      | .ok cv' =>
        match checkDefnValTrie fuel preAnnotated trie env cv' value hint with
        | .error _ => .error ()
        | .ok (trie2, env2, value') =>
          let natOk : SilentM md Unit :=
            if keyListContainsFO natOpNames cv'.name then
              if !evidenceDefeqOkFO ev cv'.name then .error ()
              else if !(natOpGuardIdx trie2 0 cv'.name &&
                  allNatOpStoredOkIdx trie2 0 (natOpDepsFO cv'.name)) then .error ()
              else
                match certifyNatEqsIndexed fuel trie 0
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
              match checkDivModEvidenceTrie fuel preAnnotated ev trie trie2
                  cv'.name value' with
              | .ok _ => .ok (trie2, env2)
              | .error _ => .error ()
            else .ok (trie2, env2)
  | .thmDecl cv value =>
    if keyIsCompilerTrustFO cv.name then .error ()
    else
      match checkConstantValIndexed fuel preAnnotated trie 0 cv with
      | .error _ => .error ()
      | .ok cv' => checkThmValTrie fuel preAnnotated trie env cv' value
  | .opaqueDecl cv value =>
    if keyIsCompilerTrustOpaqueFO cv.name then
      if (anchorMismatch?FO cv).isNone then
        if (indexedFind? trie 0 cv.name).isSome then .error ()
        else if !looseBVarsBoundedFO 0 value then .error ()
        else if hasFvarFO value then .error ()
        else if !exprAllLevelParamsDefinedFO cv.levelParams value then .error ()
        else
          match checkConstantValIndexed fuel preAnnotated trie 0 cv with
          | .ok _ => .ok (trie, env)
          | .error _ => .error ()
      else .error ()
    else if keyIsCompilerTrustAxiomFO cv.name then .error ()
    else
      match checkConstantValIndexed fuel preAnnotated trie 0 cv with
      | .error _ => .error ()
      | .ok cv' => checkOpaqueValTrie fuel preAnnotated trie env cv' value
  | .axiomDecl cv =>
    if keyEqFO cv.name quotSoundName then
      if quotSoundAxiomCanonEqFO cv then
        .ok (trie, env)
      else .error ()
    else if keyIsCompilerTrustAxiomFO cv.name then
      if (anchorMismatch?FO cv).isNone then
        if (indexedFind? trie 0 cv.name).isSome then .error ()
        else if keyIsTrustCompilerFO cv.name then
          match checkConstantValIndexed fuel preAnnotated trie 0 cv with
          | .ok _ => .ok (trie, env)
          | .error _ => .error ()
        else if !natListNodupFO cv.levelParams then .error ()
        else if !looseBVarsBoundedFO 0 cv.type then .error ()
        else if hasFvarFO cv.type then .error ()
        else if !exprAllLevelParamsDefinedFO cv.levelParams cv.type then .error ()
        else .ok (trie, env)
      else .error ()
    else if keyIsCompilerTrustOpaqueFO cv.name then .error ()
    else
      match checkConstantValIndexed fuel preAnnotated trie 0 cv with
      | .error _ => .error ()
      | .ok cvA =>
        if stdAxiomOkIdx trie 0 cvA then
          let ci : ConstantInfo md := .axiomInfo cvA
          .ok (trie.overlay ci, ⟨ci :: env.consts⟩)
        else if keyEqFO cvA.name propextName || keyEqFO cvA.name choiceName then .error ()
        else if keyEqFO cvA.name sorryAxName then .ok (trie, env)
        else .error ()
  | .basisDecl kind => checkBasisDeclTrie st kind
  | .indDecl block nP =>
    if !indShapeOkIdx trie 0 block then .error ()
    else
      match basisPinHitFO block with
      | some kind => checkBasisDeclTrie st kind
      | none =>
        if indParamsOkFO nP block then
          let res : SilentM md (Env md) :=
            match nativeParts?FO nP block with
            | some p =>
              if (indexedFind? trie 0 (auxKey p.cvT.name .model)).isSome then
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
              .ok (trie.overlayList added, env')
            else .error ()
        else .error ()
  | .quotDecl k cv =>
    if quotPinHitFO k cv then
      match k with
      | .type => checkBasisDeclTrie st .quotK
      | .ctor => .ok (trie, env)
      | .lift => .ok (trie, env)
      | .ind => .ok (trie, env)
      | .sound => .ok (trie, env)
    else .error ()

/-- Policy-parameterized growing-trie declaration checker (admits eligible
user-declared constants when `policy.admits cv.name` is true; explicit 7-ctor
`Declaration` dispatch eliminates wildcard join point). -/
def checkDeclTrieUnder (policy : Cached.AxiomPolicy) (fuel : Nat)
    (preAnnotated : Bool) (ev : Evidences md)
    (st : FinalTrie md × Env md) (d : Declaration md) :
    SilentM md (FinalTrie md × Env md) :=
  match d with
  | .axiomDecl cv =>
    if policy.admits cv.name then
      let (trie, env) := st
      match checkConstantValIndexed fuel preAnnotated trie 0 cv with
      | .error _ => .error ()
      | .ok cvA =>
        let ci : ConstantInfo md := .axiomInfo cvA
        .ok (trie.overlay ci, ⟨ci :: env.consts⟩)
    else checkDeclTrie fuel preAnnotated ev st d
  | .defnDecl _ _ _ => checkDeclTrie fuel preAnnotated ev st d
  | .thmDecl _ _ => checkDeclTrie fuel preAnnotated ev st d
  | .opaqueDecl _ _ => checkDeclTrie fuel preAnnotated ev st d
  | .basisDecl _ => checkDeclTrie fuel preAnnotated ev st d
  | .indDecl _ _ => checkDeclTrie fuel preAnnotated ev st d
  | .quotDecl _ _ => checkDeclTrie fuel preAnnotated ev st d

/-- Fold `checkDeclTrie` over `ds`, threading persistent `(trie, env)`. -/
def checkDeclsTrieLoop (fuel : Nat) (preAnnotated : Bool) (ev : Evidences md) :
    FinalTrie md × Env md → List (Declaration md) → SilentM md (FinalTrie md × Env md)
  | st, [] => .ok st
  | st, d :: ds =>
    match checkDeclTrie fuel preAnnotated ev st d with
    | .error _ => .error ()
    | .ok st' => checkDeclsTrieLoop fuel preAnnotated ev st' ds

/-- Fold `checkDeclTrieUnder` over `ds`, threading persistent `(trie, env)`. -/
def checkDeclsTrieUnderLoop (policy : Cached.AxiomPolicy) (fuel : Nat)
    (preAnnotated : Bool) (ev : Evidences md) :
    FinalTrie md × Env md → List (Declaration md) → SilentM md (FinalTrie md × Env md)
  | st, [] => .ok st
  | st, d :: ds =>
    match checkDeclTrieUnder policy fuel preAnnotated ev st d with
    | .error _ => .error ()
    | .ok st' => checkDeclsTrieUnderLoop policy fuel preAnnotated ev st' ds

/-- **Compositional growing-trie checker returning `(trie, env)` (`3.2` + `3.6`)**:
checks `ds` from an already-indexed `(trie₀, env₀)` without rebuilding `trie₀`. -/
def checkDeclsTrieFromTrie (fuel : Nat) (preAnnotated : Bool) (ev : Evidences md)
    (trie₀ : FinalTrie md) (env₀ : Env md) (ds : List (Declaration md)) :
    SilentM md (FinalTrie md × Env md) :=
  checkDeclsTrieLoop fuel preAnnotated ev (trie₀, env₀) ds

/-- **Compositional assumption-frontier growing-trie checker returning `(trie, env)`**:
indexes `env₀` at counter `0` without re-checking assumed bodies, then checks `ds`. -/
def checkDeclsTrieFromWithFinal (fuel : Nat) (preAnnotated : Bool) (ev : Evidences md)
    (env₀ : Env md) (ds : List (Declaration md)) :
    SilentM md (FinalTrie md × Env md) :=
  checkDeclsTrieLoop fuel preAnnotated ev (mkTrieOfEnv env₀, env₀) ds

/-- **Compositional assumption-frontier growing-trie checker (`3.2` + `3.6`)**:
checks `ds` from an authenticated frontier `env₀` with zero `planned` oracle. -/
def checkDeclsTrieFrom (fuel : Nat) (preAnnotated : Bool) (ev : Evidences md)
    (env₀ : Env md) (ds : List (Declaration md)) : SilentM md (Env md) :=
  match checkDeclsTrieFromWithFinal fuel preAnnotated ev env₀ ds with
  | .ok (_, env') => .ok env'
  | .error _ => .error ()

/-- **Zero-oracle full-proof growing-trie checker returning `(trie, env)`**:
ideal for `ClaimVerify.lean` (`Eval`/`Binding`) so subsequent `whnfFast`/
`isDefEqFast`/`inferFast`/`annotateFast`/`ensureSortFast` calls reuse `trie` at `limit = 0`. -/
def checkDeclsTrieWithFinal (fuel : Nat) (preAnnotated : Bool) (ev : Evidences md)
    (ds : List (Declaration md)) : SilentM md (FinalTrie md × Env md) :=
  checkDeclsTrieLoop fuel preAnnotated ev (KeyTrie.empty, Env.empty) ds

/-- **Zero-oracle full-proof growing-trie checker (`3.2` + `3.3` + `3.4` + `3.5`)**:
checks `ds` from `Env.empty` using a persistent growing `KeyTrie` and FuelErase-ready
`CoreFast`/`LevelFast` with zero `planned` oracle. -/
def checkDeclsTrie (fuel : Nat) (preAnnotated : Bool) (ev : Evidences md)
    (ds : List (Declaration md)) : SilentM md (Env md) :=
  match checkDeclsTrieWithFinal fuel preAnnotated ev ds with
  | .ok (_, env') => .ok env'
  | .error _ => .error ()

/-- Policy-parameterized growing-trie checker from `env₀` returning `(trie, env)`. -/
def checkDeclsTrieUnderFromWithFinal (policy : Cached.AxiomPolicy) (fuel : Nat)
    (preAnnotated : Bool) (ev : Evidences md) (env₀ : Env md)
    (ds : List (Declaration md)) : SilentM md (FinalTrie md × Env md) :=
  checkDeclsTrieUnderLoop policy fuel preAnnotated ev (mkTrieOfEnv env₀, env₀) ds

/-- Policy-parameterized growing-trie checker from `env₀`. -/
def checkDeclsTrieUnderFrom (policy : Cached.AxiomPolicy) (fuel : Nat)
    (preAnnotated : Bool) (ev : Evidences md) (env₀ : Env md)
    (ds : List (Declaration md)) : SilentM md (Env md) :=
  match checkDeclsTrieUnderFromWithFinal policy fuel preAnnotated ev env₀ ds with
  | .ok (_, env') => .ok env'
  | .error _ => .error ()

end Ix.Kernel

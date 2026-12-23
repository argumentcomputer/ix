import IxCC.Recheck.BinaryCert

/-!
# Verify-Only Target Closure Admission Gate (`wasm32` / `wasm64`)

Enforces the verify-only secret-isolation policy for WebAssembly targets
(`wasm32`, `wasm64`): any transitive call closure admitted for a verify-only
target must contain zero declarations that:

1. carry the `@[constant_time]` attribute (`isConstantTime = true`),
2. accept or construct `Secret` / `SecretBuf` (`usesSecretType` or referencing
   a secret type name),
3. are marked as a secret-key entry point (`isSecretKeyEntry = true`), or
4. reference an unresolved declaration missing from the closure environment.

Any violation fails closed with error code `"wasm.verify_only_violation"`.
Pure verifier closures (such as `CertiFRI`, `BlackQuartz` verify, and `Ixon`)
pass admission and receive a `ClosureCert`.

`admitClosure_sound` proves that every transitively reachable declaration from
an admitted root set exists in the environment and satisfies all verify-only
policy invariants; `admitClosure_rejects_violation` proves that any reachable
violation or unresolved callee forces a `"wasm.verify_only_violation"` error.
-/

set_option autoImplicit false

namespace IxCC.Target.VerifyOnly

/-- Canonical error code for verify-only secret-policy rejections. -/
def violationErrorCode : String := "wasm.verify_only_violation"

/-- Verify-only WebAssembly compilation targets. -/
inductive VerifyOnlyTarget where
  | wasm32
  | wasm64
  deriving DecidableEq, Repr, Inhabited

def VerifyOnlyTarget.toString : VerifyOnlyTarget → String
  | .wasm32 => "wasm32"
  | .wasm64 => "wasm64"

def VerifyOnlyTarget.targetClass : VerifyOnlyTarget → IxCC.Recheck.BinaryCert.TargetClass
  | .wasm32 => .verifyOnly
  | .wasm64 => .verifyOnly

/-- Category of verify-only policy violation. -/
inductive ViolationKind where
  | constantTimeAttr
  | secretType
  | secretKeyEntry
  | unresolvedDecl
  | duplicateDeclId
  | closureFuelExhausted
  deriving DecidableEq, Repr, Inhabited

def ViolationKind.toString : ViolationKind → String
  | .constantTimeAttr => "constant_time_attribute"
  | .secretType => "secret_type"
  | .secretKeyEntry => "secret_key_entry"
  | .unresolvedDecl => "unresolved_declaration"
  | .duplicateDeclId => "duplicate_declaration_id"
  | .closureFuelExhausted => "closure_fuel_exhausted"

/-- Fail-closed diagnostic returned when `admitClosure` rejects a closure. -/
structure VerifyOnlyError where
  code : String := violationErrorCode
  target : VerifyOnlyTarget
  offendingDecl : String
  kind : ViolationKind
  message : String
  deriving DecidableEq, Repr, Inhabited

private def isTypeIdentChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '.' || c == '\''

private def splitTypeTokensAux (cur : List Char) : List Char → List String
  | [] => if cur.isEmpty then [] else [String.ofList cur.reverse]
  | c :: rest =>
      if isTypeIdentChar c then
        splitTypeTokensAux (c :: cur) rest
      else if cur.isEmpty then
        splitTypeTokensAux [] rest
      else
        String.ofList cur.reverse :: splitTypeTokensAux [] rest

/-- Split a type expression into identifier/qualified-name tokens across whitespace, parentheses,
brackets, commas, and punctuation. -/
def typeNameTokens (tyName : String) : List String :=
  splitTypeTokensAux [] tyName.toList

private def isSecretAtom (tok : String) : Bool :=
  tok == "Secret" || tok == "SecretBuf" ||
  tok.endsWith ".Secret" || tok.endsWith ".SecretBuf"

/-- Recognizes bare, module-qualified, or applied `Secret` / `SecretBuf` type expressions
(such as `"Secret"`, `"IxCC.SecretBuf"`, `"Secret UInt64"`, `"Array (Secret UInt8)"`, and
`"IxCC.SecretBuf 32"`). -/
def isSecretTypeName (tyName : String) : Bool :=
  (typeNameTokens tyName).any isSecretAtom

/-- Declaration metadata inspected during verify-only closure admission. -/
structure DeclMeta where
  id : Nat
  name : String
  /-- Marked with `@[constant_time]`. -/
  isConstantTime : Bool := false
  /-- Type names appearing in parameters, return type, or constructors. -/
  referencedTypes : List String := []
  /-- Explicit flag indicating acceptance or construction of `Secret` / `SecretBuf`. -/
  usesSecretType : Bool := false
  /-- Marked as a secret-key entry point (e.g., signing or key generation). -/
  isSecretKeyEntry : Bool := false
  /-- Direct callee declaration IDs. -/
  callees : List Nat := []
  deriving DecidableEq, Repr, Inhabited

/-- True iff `d` accepts, constructs, or references `Secret` or `SecretBuf`. -/
def DeclMeta.touchesSecretType (d : DeclMeta) : Bool :=
  d.usesSecretType || d.referencedTypes.any isSecretTypeName

/-- Inspect one declaration against the verify-only secret policy. -/
def DeclMeta.violation? (d : DeclMeta) : Option ViolationKind :=
  if d.isConstantTime then some .constantTimeAttr
  else if d.touchesSecretType then some .secretType
  else if d.isSecretKeyEntry then some .secretKeyEntry
  else none

/-- Environment of declarations participating in closure analysis. -/
structure ClosureEnv where
  decls : List DeclMeta
  deriving DecidableEq, Repr, Inhabited

def ClosureEnv.lookup (env : ClosureEnv) (id : Nat) : Option DeclMeta :=
  env.decls.find? (fun d => d.id == id)

/-- Admission certificate returned when a closure passes verify-only checks. -/
structure ClosureCert where
  target : VerifyOnlyTarget
  roots : List Nat
  admittedIds : List Nat
  deriving DecidableEq, Repr, Inhabited

/-! ## Fail-closed transitive closure admission -/

/-- Validate a single declaration ID, failing closed with `wasm.verify_only_violation`. -/
def checkDecl (target : VerifyOnlyTarget) (env : ClosureEnv) (id : Nat) :
    Except VerifyOnlyError DeclMeta :=
  match env.lookup id with
  | none =>
    .error {
      code := violationErrorCode
      target
      offendingDecl := s!"#{id}"
      kind := .unresolvedDecl
      message := s!"unresolved declaration #{id} in verify-only closure for {target.toString}"
    }
  | some dm =>
    match dm.violation? with
    | some k =>
      .error {
        code := violationErrorCode
        target
        offendingDecl := dm.name
        kind := k
        message := s!"declaration '{dm.name}' violates verify-only policy ({k.toString}) on {target.toString}"
      }
    | none => .ok dm

/-- Expand one frontier layer, adding newly validated declarations to `visited`
and collecting their callees into `nextFrontier`. -/
def expandFrontier (target : VerifyOnlyTarget) (env : ClosureEnv)
    (visited : List Nat) (nextFrontier : List Nat) :
    List Nat → Except VerifyOnlyError (List Nat × List Nat)
  | [] => .ok (visited, nextFrontier)
  | u :: rest =>
    if visited.contains u then
      expandFrontier target env visited nextFrontier rest
    else
      match checkDecl target env u with
      | .error e => .error e
      | .ok dm =>
        expandFrontier target env (u :: visited) (dm.callees ++ nextFrontier) rest

/-- Fuel-bounded BFS closure validator; fails closed if fuel is exhausted while
unvisited frontier nodes remain. -/
def admitLoop (target : VerifyOnlyTarget) (env : ClosureEnv) :
    Nat → List Nat → List Nat → Except VerifyOnlyError (List Nat)
  | 0, visited, frontier =>
    if frontier.all (fun id => visited.contains id) then
      .ok visited
    else
      .error {
        code := violationErrorCode
        target
        offendingDecl := "<closure>"
        kind := .closureFuelExhausted
        message := s!"verify-only closure traversal exhausted fuel on {target.toString}"
      }
  | k + 1, visited, frontier =>
    match expandFrontier target env visited [] frontier with
    | .error e => .error e
    | .ok (visited', nextFrontier) =>
      match nextFrontier with
      | [] => .ok visited'
      | _ :: _ => admitLoop target env k visited' nextFrontier

/-- Scan `decls` for any duplicate `d.id`, returning the first colliding declaration. -/
def findDuplicateDeclId? (seen : List Nat) : List DeclMeta → Option DeclMeta
  | [] => none
  | d :: rest =>
      if seen.contains d.id then some d
      else findDuplicateDeclId? (d.id :: seen) rest

/-- Fail-closed admission gate for `VerifyOnlyTarget` (`wasm32` / `wasm64`). -/
def admitClosure (target : VerifyOnlyTarget) (env : ClosureEnv) (roots : List Nat) :
    Except VerifyOnlyError ClosureCert := do
  match findDuplicateDeclId? [] env.decls with
  | some dup =>
    .error {
      code := violationErrorCode
      target
      offendingDecl := dup.name
      kind := .duplicateDeclId
      message := s!"duplicate declaration id #{dup.id} ('{dup.name}') in verify-only environment for {target.toString}"
    }
  | none =>
    let admittedIds ← admitLoop target env (env.decls.length + 1) [] roots
    .ok { target, roots, admittedIds }

/-! ## Transitive reachability & soundness proofs -/

/-- Inductive transitive call-graph reachability from `roots` in `env`. -/
inductive Reachable (env : ClosureEnv) (roots : List Nat) : Nat → Prop where
  | root {r : Nat} : r ∈ roots → Reachable env roots r
  | step {u v : Nat} {dm : DeclMeta} :
      Reachable env roots u →
      env.lookup u = some dm →
      v ∈ dm.callees →
      Reachable env roots v

/-- A declaration satisfies the verify-only secret policy iff it is present in `env`
and has no `@[constant_time]` attribute, no `Secret`/`SecretBuf` usage, and is not
a secret-key entry point. -/
def DeclPolicyOk (env : ClosureEnv) (id : Nat) : Prop :=
  ∃ dm : DeclMeta,
    env.lookup id = some dm ∧
    dm.isConstantTime = false ∧
    dm.touchesSecretType = false ∧
    dm.isSecretKeyEntry = false

private theorem violation_none_iff (dm : DeclMeta) :
    dm.violation? = none ↔
      dm.isConstantTime = false ∧
      dm.touchesSecretType = false ∧
      dm.isSecretKeyEntry = false := by
  unfold DeclMeta.violation?
  cases hct : dm.isConstantTime <;>
    cases hsec : dm.touchesSecretType <;>
    cases hkey : dm.isSecretKeyEntry <;>
    simp

private theorem checkDecl_ok {target : VerifyOnlyTarget} {env : ClosureEnv} {id : Nat}
    {dm : DeclMeta} (h : checkDecl target env id = .ok dm) :
    env.lookup id = some dm ∧ dm.violation? = none := by
  unfold checkDecl at h
  cases hlook : env.lookup id with
  | none => simp [hlook] at h
  | some d =>
    simp [hlook] at h
    cases hv : d.violation? with
    | some k => simp [hv] at h
    | none =>
      simp [hv] at h
      subst h
      exact ⟨rfl, hv⟩

private theorem checkDecl_error_code {target : VerifyOnlyTarget} {env : ClosureEnv}
    {id : Nat} {e : VerifyOnlyError} (h : checkDecl target env id = .error e) :
    e.code = violationErrorCode := by
  unfold checkDecl at h
  cases hlook : env.lookup id with
  | none =>
    simp [hlook] at h
    cases h
    rfl
  | some d =>
    simp [hlook] at h
    cases hv : d.violation? with
    | some k =>
      simp [hv] at h
      cases h
      rfl
    | none => simp [hv] at h

private theorem expandFrontier_error_code {target : VerifyOnlyTarget} {env : ClosureEnv}
    {visited nextFrontier frontier : List Nat} {e : VerifyOnlyError}
    (h : expandFrontier target env visited nextFrontier frontier = .error e) :
    e.code = violationErrorCode := by
  induction frontier generalizing visited nextFrontier with
  | nil => simp [expandFrontier] at h
  | cons u rest ih =>
    unfold expandFrontier at h
    split at h
    · exact ih h
    · cases hchk : checkDecl target env u with
      | error e' =>
        simp [hchk] at h
        subst h
        exact checkDecl_error_code hchk
      | ok dm =>
        simp [hchk] at h
        exact ih h

private theorem admitLoop_error_code {target : VerifyOnlyTarget} {env : ClosureEnv}
    {fuel : Nat} {visited frontier : List Nat} {e : VerifyOnlyError}
    (h : admitLoop target env fuel visited frontier = .error e) :
    e.code = violationErrorCode := by
  induction fuel generalizing visited frontier with
  | zero =>
    unfold admitLoop at h
    split at h
    · simp at h
    · cases h
      rfl
  | succ k ih =>
    unfold admitLoop at h
    cases hexp : expandFrontier target env visited [] frontier with
    | error e' =>
      simp [hexp] at h
      subst h
      exact expandFrontier_error_code hexp
    | ok res =>
      rcases res with ⟨visited', nextFrontier⟩
      simp [hexp] at h
      cases nextFrontier with
      | nil => simp at h
      | cons nh nt => exact ih h

/-- Every error returned by `admitClosure` carries the canonical code
`"wasm.verify_only_violation"`. -/
theorem admitClosure_error_code {target : VerifyOnlyTarget} {env : ClosureEnv}
    {roots : List Nat} {e : VerifyOnlyError}
    (h : admitClosure target env roots = .error e) :
    e.code = violationErrorCode := by
  unfold admitClosure at h
  cases hdup : findDuplicateDeclId? [] env.decls with
  | some dup =>
    simp [hdup] at h
    subst h
    rfl
  | none =>
    simp only [hdup, bind, Except.bind] at h
    cases hloop : admitLoop target env (env.decls.length + 1) [] roots with
    | error e' =>
      simp [hloop] at h
      subst h
      exact admitLoop_error_code hloop
    | ok ids =>
      simp [hloop] at h

/-- Closed-frontier invariant maintained across `expandFrontier`. -/
private def FrontierInv (env : ClosureEnv) (visited nextFrontier frontier : List Nat) : Prop :=
  ∀ u ∈ visited, ∃ dm : DeclMeta,
    env.lookup u = some dm ∧
    dm.violation? = none ∧
    ∀ v ∈ dm.callees, v ∈ visited ∨ v ∈ nextFrontier ∨ v ∈ frontier

private theorem expandFrontier_inv {target : VerifyOnlyTarget} {env : ClosureEnv}
    {visited nextFrontier frontier visited' nextFrontier' : List Nat}
    (hinv : FrontierInv env visited nextFrontier frontier)
    (hexp : expandFrontier target env visited nextFrontier frontier =
      .ok (visited', nextFrontier')) :
    (∀ x ∈ visited, x ∈ visited') ∧
    (∀ x ∈ frontier, x ∈ visited') ∧
    (∀ x ∈ nextFrontier, x ∈ nextFrontier') ∧
    (∀ u ∈ visited', ∃ dm : DeclMeta,
      env.lookup u = some dm ∧
      dm.violation? = none ∧
      ∀ v ∈ dm.callees, v ∈ visited' ∨ v ∈ nextFrontier') := by
  induction frontier generalizing visited nextFrontier with
  | nil =>
    simp only [expandFrontier, Except.ok.injEq, Prod.mk.injEq] at hexp
    rcases hexp with ⟨rfl, rfl⟩
    refine ⟨fun _ hx => hx, fun _ hx => (by cases hx), fun _ hx => hx, fun u hu => ?_⟩
    obtain ⟨dm, hlook, hv, hcal⟩ := hinv u hu
    refine ⟨dm, hlook, hv, fun v hvc => ?_⟩
    rcases hcal v hvc with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr h2
    · cases h3
  | cons w rest ih =>
    unfold expandFrontier at hexp
    by_cases hmem : visited.contains w
    · simp only [hmem, ↓reduceIte] at hexp
      have hwVis : w ∈ visited := List.contains_iff_mem.mp hmem
      have hinv' : FrontierInv env visited nextFrontier rest := by
        intro u hu
        obtain ⟨dm, hlook, hv, hcal⟩ := hinv u hu
        refine ⟨dm, hlook, hv, fun v hvc => ?_⟩
        rcases hcal v hvc with h1 | h2 | h3
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · rcases List.mem_cons.mp h3 with rfl | hr
          · exact Or.inl hwVis
          · exact Or.inr (Or.inr hr)
      obtain ⟨hsubV, hsubR, hsubN, hclosed⟩ := ih hinv' hexp
      refine ⟨hsubV, fun x hx => ?_, hsubN, hclosed⟩
      rcases List.mem_cons.mp hx with rfl | hr
      · exact hsubV x hwVis
      · exact hsubR x hr
    · simp only [hmem, Bool.false_eq_true, ↓reduceIte] at hexp
      cases hchk : checkDecl target env w with
      | error e => simp [hchk] at hexp
      | ok dmw =>
        simp only [hchk] at hexp
        obtain ⟨hlookW, hvW⟩ := checkDecl_ok hchk
        have hinv' : FrontierInv env (w :: visited) (dmw.callees ++ nextFrontier) rest := by
          intro u hu
          rcases List.mem_cons.mp hu with rfl | huVis
          · refine ⟨dmw, hlookW, hvW, fun v hvc => ?_⟩
            exact Or.inr (Or.inl (List.mem_append_left nextFrontier hvc))
          · obtain ⟨dm, hlook, hv, hcal⟩ := hinv u huVis
            refine ⟨dm, hlook, hv, fun v hvc => ?_⟩
            rcases hcal v hvc with h1 | h2 | h3
            · exact Or.inl (List.mem_cons_of_mem w h1)
            · exact Or.inr (Or.inl (List.mem_append_right dmw.callees h2))
            · rcases List.mem_cons.mp h3 with rfl | hr
              · exact Or.inl (List.mem_cons_self)
              · exact Or.inr (Or.inr hr)
        obtain ⟨hsubV, hsubR, hsubN, hclosed⟩ := ih hinv' hexp
        refine ⟨fun x hx => hsubV x (List.mem_cons_of_mem w hx), fun x hx => ?_,
          fun x hx => hsubN x (List.mem_append_right dmw.callees hx), hclosed⟩
        rcases List.mem_cons.mp hx with rfl | hr
        · exact hsubV x List.mem_cons_self
        · exact hsubR x hr

private theorem admitLoop_sound {target : VerifyOnlyTarget} {env : ClosureEnv}
    {fuel : Nat} {visited frontier finalVisited : List Nat}
    (hinv : ∀ u ∈ visited, ∃ dm : DeclMeta,
      env.lookup u = some dm ∧
      dm.violation? = none ∧
      ∀ v ∈ dm.callees, v ∈ visited ∨ v ∈ frontier)
    (hloop : admitLoop target env fuel visited frontier = .ok finalVisited) :
    (∀ x ∈ visited, x ∈ finalVisited) ∧
    (∀ x ∈ frontier, x ∈ finalVisited) ∧
    (∀ u ∈ finalVisited, ∃ dm : DeclMeta,
      env.lookup u = some dm ∧
      dm.violation? = none ∧
      ∀ v ∈ dm.callees, v ∈ finalVisited) := by
  induction fuel generalizing visited frontier with
  | zero =>
    unfold admitLoop at hloop
    by_cases hall : frontier.all (fun id => visited.contains id)
    · simp only [hall, ↓reduceIte, Except.ok.injEq] at hloop
      subst hloop
      have hfrSub : ∀ x ∈ frontier, x ∈ visited := fun x hx =>
        List.contains_iff_mem.mp (List.all_eq_true.mp hall x hx)
      refine ⟨fun _ hx => hx, hfrSub, fun u hu => ?_⟩
      obtain ⟨dm, hlook, hv, hcal⟩ := hinv u hu
      refine ⟨dm, hlook, hv, fun v hvc => ?_⟩
      rcases hcal v hvc with h1 | h2
      · exact h1
      · exact hfrSub v h2
    · simp only [hall] at hloop
      cases hloop
  | succ k ih =>
    unfold admitLoop at hloop
    cases hexp : expandFrontier target env visited [] frontier with
    | error e => simp [hexp] at hloop
    | ok res =>
      rcases res with ⟨visited', nextFrontier⟩
      simp only [hexp] at hloop
      have hfinv : FrontierInv env visited [] frontier := by
        intro u hu
        obtain ⟨dm, hlook, hv, hcal⟩ := hinv u hu
        refine ⟨dm, hlook, hv, fun v hvc => ?_⟩
        rcases hcal v hvc with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inr h2)
      obtain ⟨hsubV, hsubF, _, hclosed'⟩ := expandFrontier_inv hfinv hexp
      cases nextFrontier with
      | nil =>
        simp only [Except.ok.injEq] at hloop
        subst hloop
        refine ⟨hsubV, hsubF, fun u hu => ?_⟩
        obtain ⟨dm, hlook, hv, hcal⟩ := hclosed' u hu
        refine ⟨dm, hlook, hv, fun v hvc => ?_⟩
        rcases hcal v hvc with h1 | h2
        · exact h1
        · cases h2
      | cons nh nt =>
        obtain ⟨hsubV', _, hclosed''⟩ := ih hclosed' hloop
        exact ⟨fun x hx => hsubV' x (hsubV x hx),
               fun x hx => hsubV' x (hsubF x hx),
               hclosed''⟩

private theorem findDuplicateDeclId_none_nodup :
    ∀ {seen : List Nat} {decls : List DeclMeta},
      findDuplicateDeclId? seen decls = none →
      (∀ d ∈ decls, d.id ∉ seen) ∧ (decls.map (·.id)).Nodup
  | _, [], _ => ⟨fun _ h => (by cases h), List.nodup_nil⟩
  | seen, d :: rest, h => by
    unfold findDuplicateDeclId? at h
    by_cases hmem : seen.contains d.id
    · simp only [hmem, ↓reduceIte] at h
      cases h
    · simp only [hmem, Bool.false_eq_true, ↓reduceIte] at h
      have hdNotSeen : d.id ∉ seen := fun hm => hmem (List.contains_iff_mem.mpr hm)
      obtain ⟨hrestSeen, hrestNodup⟩ := findDuplicateDeclId_none_nodup h
      refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨?_, hrestNodup⟩⟩
      · rcases List.mem_cons.mp hx with rfl | hxr
        · exact hdNotSeen
        · exact fun hs => hrestSeen x hxr (List.mem_cons_of_mem d.id hs)
      · intro hdup
        rcases List.mem_map.mp hdup with ⟨x, hxr, hxeq⟩
        exact hrestSeen x hxr (hxeq ▸ List.mem_cons_self)

/-- **Unique declaration IDs**: any environment accepted by `admitClosure` has pairwise distinct
declaration IDs (preventing clean-entry shadowing of secret declarations). -/
theorem admitClosure_nodup_ids {target : VerifyOnlyTarget} {env : ClosureEnv}
    {roots : List Nat} {cert : ClosureCert}
    (hok : admitClosure target env roots = .ok cert) :
    (env.decls.map (·.id)).Nodup := by
  unfold admitClosure at hok
  cases hdup : findDuplicateDeclId? [] env.decls with
  | some dup => simp [hdup] at hok
  | none => exact (findDuplicateDeclId_none_nodup hdup).2

/-- **Verify-only closure soundness**: if `admitClosure` accepts a root set on a
verify-only target (`wasm32` / `wasm64`), then every transitively reachable
declaration exists in `env` and has zero verify-only policy violations
(`@[constant_time]`, `Secret` / `SecretBuf`, or secret-key entry). -/
theorem admitClosure_sound {target : VerifyOnlyTarget} {env : ClosureEnv}
    {roots : List Nat} {cert : ClosureCert}
    (hok : admitClosure target env roots = .ok cert) :
    ∀ d : Nat, Reachable env roots d → DeclPolicyOk env d := by
  unfold admitClosure at hok
  cases hdup : findDuplicateDeclId? [] env.decls with
  | some dup => simp [hdup] at hok
  | none =>
    simp only [hdup, bind, Except.bind] at hok
    cases hloop : admitLoop target env (env.decls.length + 1) [] roots with
    | error e => simp [hloop] at hok
    | ok ids =>
      simp only [hloop, Except.ok.injEq] at hok
      subst hok
      have hinv0 : ∀ u ∈ ([] : List Nat), ∃ dm : DeclMeta,
          env.lookup u = some dm ∧
          dm.violation? = none ∧
          ∀ v ∈ dm.callees, v ∈ ([] : List Nat) ∨ v ∈ roots :=
        fun _ hu => by cases hu
      obtain ⟨_, hroots, hclosed⟩ := admitLoop_sound hinv0 hloop
      have hmem : ∀ d : Nat, Reachable env roots d → d ∈ ids := by
        intro d hr
        induction hr with
        | root hr => exact hroots _ hr
        | @step u v dm _ hlook hcallee ih =>
          obtain ⟨dm', hlook', _, hcal'⟩ := hclosed u ih
          rw [hlook] at hlook'
          cases hlook'
          exact hcal' v hcallee
      intro d hr
      obtain ⟨dm, hlook, hv, _⟩ := hclosed d (hmem d hr)
      obtain ⟨hct, hsec, hkey⟩ := (violation_none_iff dm).mp hv
      exact ⟨dm, hlook, hct, hsec, hkey⟩

/-- **Fail-closed duplicate-ID rejection**: if `env.decls` contains duplicate declaration IDs,
`admitClosure` rejects the closure with error code `"wasm.verify_only_violation"`. -/
theorem admitClosure_rejects_duplicate_id {target : VerifyOnlyTarget} {env : ClosureEnv}
    {roots : List Nat} (hdup : ¬ (env.decls.map (·.id)).Nodup) :
    ∃ e : VerifyOnlyError,
      admitClosure target env roots = .error e ∧
      e.code = violationErrorCode := by
  cases hres : admitClosure target env roots with
  | ok cert => exact False.elim (hdup (admitClosure_nodup_ids hres))
  | error e => exact ⟨e, rfl, admitClosure_error_code hres⟩

/-- **Fail-closed rejection**: if any transitively reachable declaration is
unresolved or violates the verify-only secret policy, `admitClosure` rejects
the closure with error code `"wasm.verify_only_violation"`. -/
theorem admitClosure_rejects_violation {target : VerifyOnlyTarget} {env : ClosureEnv}
    {roots : List Nat} {d : Nat}
    (hreach : Reachable env roots d)
    (hbad : ¬ DeclPolicyOk env d) :
    ∃ e : VerifyOnlyError,
      admitClosure target env roots = .error e ∧
      e.code = violationErrorCode := by
  cases hres : admitClosure target env roots with
  | ok cert =>
    exact False.elim (hbad (admitClosure_sound hres d hreach))
  | error e =>
    exact ⟨e, rfl, admitClosure_error_code hres⟩

/-! ## Unified `E9 09` `[0x00, 0x06]` `B2M16` `Recheck` + `X86.Ct` + `VerifyOnly` Gate -/

/-- Validate an encoded unified `E9 09` `[0x00, 0x06]` `B2M16` `PayloadKind.recheckCert`
stream end-to-end:
1. Decodes & verifies the 77-byte `E9 09 [0x00, 0x06] [0x01] [len] [B2M16]` header,
   body digest, `FpContract`, and rejects non-`0x01` discriminators (`decodeUnifiedV1`).
2. Decodes & verifies the inner `Recheck` `BinaryCert` body, metadata consistency,
   and `X86.Ct.checkInvariants` for every `ctVerified = true` function record
   (`decodeRecheckBodyCheckedV1`), rejecting any envelope/body `ctVerified` mismatch.
3. Whenever `bc.targetClass = .verifyOnly` OR `verifyOnly? = some (target, env, roots)`:
   - requires closure metadata `verifyOnly? = some (target, env, roots)` (fail-closed),
   - rejects any `ctVerified = true` header or function record with `wasm.verify_only_violation`,
   - runs `admitClosure target env roots`, rejecting secret-bearing, `@[constant_time]`,
     secret-key-entry, unresolved, or duplicate-ID closures with `wasm.verify_only_violation`. -/
def admitBinaryCert (bytes : ByteArray)
    (ctArtifacts : List IxCC.Recheck.BinaryCert.CtArtifact := [])
    (verifyOnly? : Option (VerifyOnlyTarget × ClosureEnv × List Nat) := none) :
    Except String (IxCC.Recheck.BinaryCert.BinaryCert × Option ClosureCert) := do
  let (_, bc) ← IxCC.Recheck.BinaryCert.decodeUnifiedRecheckCheckedV1 bytes ctArtifacts
  match bc.targetClass, verifyOnly? with
  | .verifyOnly, none =>
    .error s!"{violationErrorCode}: verify-only certificate requires closure metadata for admission"
  | .native, none =>
    .ok (bc, none)
  | _, some (target, env, roots) =>
    if bc.ctVerified || bc.functions.any (·.ctVerified) then
      .error s!"{violationErrorCode}: verify-only target {target.toString} cannot carry constant-time attested secret functions"
    else
      match admitClosure target env roots with
      | .error e => .error s!"{e.code}: {e.message}"
      | .ok cert => .ok (bc, some cert)

/-- **Soundness of `admitBinaryCert` on verify-only targets**: acceptance guarantees
valid unified `E9 09` `[0x00, 0x06]` `0x01` decoding, matching inner `Recheck` body
decoding, zero `ctVerified` flags, an admitted `ClosureCert`, and `DeclPolicyOk` for
every transitively reachable declaration from `roots`. -/
theorem admitBinaryCert_verifyOnly_sound {bytes : ByteArray}
    {arts : List IxCC.Recheck.BinaryCert.CtArtifact}
    {target : VerifyOnlyTarget} {env : ClosureEnv} {roots : List Nat}
    {bc : IxCC.Recheck.BinaryCert.BinaryCert} {cert? : Option ClosureCert}
    (hok : admitBinaryCert bytes arts (some (target, env, roots)) = .ok (bc, cert?)) :
    (∃ u, IxCC.Recheck.BinaryCert.decodeUnifiedV1 bytes = .ok u ∧
      u.kind = .recheckCert ∧
      u.payload.ctVerified = bc.ctVerified ∧
      IxCC.Recheck.BinaryCert.decodeRecheckBodyV1 u.payload.innerPayload = .ok bc) ∧
    bc.ctVerified = false ∧
    (∀ r ∈ bc.functions, r.ctVerified = false) ∧
    (∃ cert, cert? = some cert ∧ admitClosure target env roots = .ok cert) ∧
    (∀ d, Reachable env roots d → DeclPolicyOk env d) := by
  unfold admitBinaryCert IxCC.Recheck.BinaryCert.decodeUnifiedRecheckCheckedV1
    IxCC.Recheck.BinaryCert.decodeRecheckBodyCheckedV1 at hok
  simp only [bind, Except.bind] at hok
  cases hdec : IxCC.Recheck.BinaryCert.decodeUnifiedV1 bytes with
  | error e => simp [hdec] at hok
  | ok u =>
    simp only [hdec] at hok
    by_cases hkind : (u.kind != .recheckCert) = true
    · simp [hkind] at hok
    · simp only [hkind, Bool.false_eq_true, ↓reduceIte] at hok
      have hkindEq : u.kind = .recheckCert := by
        cases hk : u.kind with
        | recheckCert => rfl
        | transparentPqArg => rw [hk] at hkind; exact absurd rfl hkind
        | zkPqArg => rw [hk] at hkind; exact absurd rfl hkind
      cases hbody : IxCC.Recheck.BinaryCert.decodeRecheckBodyV1 u.payload.innerPayload with
      | error e => simp [hbody] at hok
      | ok bc' =>
        simp only [hbody] at hok
        cases hct : IxCC.Recheck.BinaryCert.validateBinaryCertCt bc' arts with
        | error e => simp [hct] at hok
        | ok _ =>
          simp only [hct] at hok
          by_cases hctEq : (u.payload.ctVerified != bc'.ctVerified) = true
          · simp [hctEq] at hok
          · simp only [hctEq, Bool.false_eq_true, ↓reduceIte] at hok
            have hctMatch : u.payload.ctVerified = bc'.ctVerified := by
              cases ha : u.payload.ctVerified <;> cases hb : bc'.ctVerified <;>
                first | rfl | (rw [ha, hb] at hctEq; exact absurd rfl hctEq)
            have hgate : (bc'.ctVerified || bc'.functions.any (·.ctVerified)) = false ∧
                ∃ cert, cert? = some cert ∧ bc' = bc ∧ admitClosure target env roots = .ok cert := by
              have hstep : (if (bc'.ctVerified || bc'.functions.any (·.ctVerified)) = true then
                    Except.error s!"{violationErrorCode}: verify-only target {target.toString} cannot carry constant-time attested secret functions"
                  else
                    match admitClosure target env roots with
                    | .error e => .error s!"{e.code}: {e.message}"
                    | .ok cert => .ok (bc', some cert)) = .ok (bc, cert?) := by
                cases bc'.targetClass <;> exact hok
              by_cases hflag : (bc'.ctVerified || bc'.functions.any (·.ctVerified)) = true
              · simp [hflag] at hstep
              · simp only [hflag, Bool.false_eq_true, ↓reduceIte] at hstep
                cases hadm : admitClosure target env roots with
                | error e => simp [hadm] at hstep
                | ok cert =>
                  simp only [hadm, Except.ok.injEq, Prod.mk.injEq] at hstep
                  exact ⟨by simpa using hflag, cert, hstep.2.symm, hstep.1, rfl⟩
            rcases hgate with ⟨hflag, cert, hcertEq, hbcEq, hadm⟩
            subst hbcEq
            simp only [Bool.or_eq_false_iff, List.any_eq_false] at hflag
            refine ⟨⟨u, rfl, hkindEq, hctMatch, hbody⟩, hflag.1, ?_, ⟨cert, hcertEq, hadm⟩,
              admitClosure_sound hadm⟩
            intro r hr
            have := hflag.2 r hr
            cases hrc : r.ctVerified <;> simp [hrc] at this ⊢

/-- **Fail-closed rejection of secret-bearing closures via `admitBinaryCert`.** -/
theorem admitBinaryCert_rejects_secret_closure {bytes : ByteArray}
    {arts : List IxCC.Recheck.BinaryCert.CtArtifact}
    {target : VerifyOnlyTarget} {env : ClosureEnv} {roots : List Nat} {d : Nat}
    (hreach : Reachable env roots d) (hbad : ¬ DeclPolicyOk env d) :
    ∃ msg : String, admitBinaryCert bytes arts (some (target, env, roots)) = .error msg := by
  cases hres : admitBinaryCert bytes arts (some (target, env, roots)) with
  | error msg => exact ⟨msg, rfl⟩
  | ok pair =>
    exact False.elim (hbad ((admitBinaryCert_verifyOnly_sound hres).2.2.2.2 d hreach))

/-- **Fail-closed rejection when a `verifyOnly` certificate lacks closure metadata.** -/
theorem admitBinaryCert_verifyOnly_requires_closure {bytes : ByteArray}
    {arts : List IxCC.Recheck.BinaryCert.CtArtifact}
    {u : IxCC.Recheck.BinaryCert.UnifiedBinaryCertV1}
    {bc : IxCC.Recheck.BinaryCert.BinaryCert}
    (hdec : IxCC.Recheck.BinaryCert.decodeUnifiedV1 bytes = .ok u)
    (hbody : IxCC.Recheck.BinaryCert.decodeRecheckBodyV1 u.payload.innerPayload = .ok bc)
    (htc : bc.targetClass = .verifyOnly) :
    ∃ msg : String, admitBinaryCert bytes arts none = .error msg := by
  unfold admitBinaryCert IxCC.Recheck.BinaryCert.decodeUnifiedRecheckCheckedV1
    IxCC.Recheck.BinaryCert.decodeRecheckBodyCheckedV1
  simp only [bind, Except.bind, hdec]
  by_cases hkind : (u.kind != .recheckCert) = true
  · simp [hkind]
  · simp only [hkind, Bool.false_eq_true, ↓reduceIte, hbody]
    cases hct : IxCC.Recheck.BinaryCert.validateBinaryCertCt bc arts with
    | error e => exact ⟨e, rfl⟩
    | ok _ =>
      by_cases hctEq : (u.payload.ctVerified != bc.ctVerified) = true
      · simp [hctEq]
      · simp only [hctEq, Bool.false_eq_true, ↓reduceIte, htc]
        exact ⟨_, rfl⟩

/-- **Soundness of `admitBinaryCert` on native targets**: acceptance guarantees
`bc.targetClass = .native`, valid unified `E9 09` `[0x00, 0x06]` `0x01` decoding,
matching `ctVerified` flag and inner `Recheck` body decoding, and
`X86.Ct.checkInvariants = true` for every `ctVerified = true` function record. -/
theorem admitBinaryCert_native_ct_sound {bytes : ByteArray}
    {arts : List IxCC.Recheck.BinaryCert.CtArtifact}
    {bc : IxCC.Recheck.BinaryCert.BinaryCert} {cert? : Option ClosureCert}
    (hok : admitBinaryCert bytes arts none = .ok (bc, cert?)) :
    (∃ u, IxCC.Recheck.BinaryCert.decodeUnifiedV1 bytes = .ok u ∧
      u.kind = .recheckCert ∧
      u.payload.ctVerified = bc.ctVerified ∧
      IxCC.Recheck.BinaryCert.decodeRecheckBodyV1 u.payload.innerPayload = .ok bc) ∧
    bc.targetClass = .native ∧
    cert? = none ∧
    (∀ r ∈ bc.functions, r.ctVerified = true →
      ∃ art ∈ arts, art.funId = r.funId ∧
        IxCC.X86.Ct.checkInvariants art.text art.textBase art.entryOff art.policy art.invariants = true) := by
  unfold admitBinaryCert IxCC.Recheck.BinaryCert.decodeUnifiedRecheckCheckedV1
    IxCC.Recheck.BinaryCert.decodeRecheckBodyCheckedV1 at hok
  simp only [bind, Except.bind] at hok
  cases hdec : IxCC.Recheck.BinaryCert.decodeUnifiedV1 bytes with
  | error e => simp [hdec] at hok
  | ok u =>
    simp only [hdec] at hok
    by_cases hkind : (u.kind != .recheckCert) = true
    · simp [hkind] at hok
    · simp only [hkind, Bool.false_eq_true, ↓reduceIte] at hok
      have hkindEq : u.kind = .recheckCert := by
        cases hk : u.kind with
        | recheckCert => rfl
        | transparentPqArg => rw [hk] at hkind; exact absurd rfl hkind
        | zkPqArg => rw [hk] at hkind; exact absurd rfl hkind
      cases hbody : IxCC.Recheck.BinaryCert.decodeRecheckBodyV1 u.payload.innerPayload with
      | error e => simp [hbody] at hok
      | ok bc' =>
        simp only [hbody] at hok
        cases hct : IxCC.Recheck.BinaryCert.validateBinaryCertCt bc' arts with
        | error e => simp [hct] at hok
        | ok _ =>
          simp only [hct] at hok
          by_cases hctEq : (u.payload.ctVerified != bc'.ctVerified) = true
          · simp [hctEq] at hok
          · simp only [hctEq, Bool.false_eq_true, ↓reduceIte] at hok
            have hctMatch : u.payload.ctVerified = bc'.ctVerified := by
              cases ha : u.payload.ctVerified <;> cases hb : bc'.ctVerified <;>
                first | rfl | (rw [ha, hb] at hctEq; exact absurd rfl hctEq)
            cases htc : bc'.targetClass with
            | verifyOnly => simp [htc] at hok
            | native =>
              simp only [htc, Except.ok.injEq, Prod.mk.injEq] at hok
              rcases hok with ⟨rfl, rfl⟩
              exact ⟨⟨u, rfl, hkindEq, hctMatch, hbody⟩, htc, rfl,
                IxCC.Recheck.BinaryCert.validateBinaryCertCt_ok_implies_ct hct⟩

end IxCC.Target.VerifyOnly

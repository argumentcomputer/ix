/-
  Ix.Frontend.Parser.NotationTable: Pure, deterministic, rollback-safe scoped
  Notation / Operator / Macro Precedence Registry + Standard Lean 4 & Mathlib
  Unicode Operator Table.

  100% pure, total, zero `IO`, zero `partial`/`unsafe`/`sorry`/`native_decide`,
  zero `Lit.str` (all symbols compiled to `Sym`/`ByteList` via `s%`), and
  Pollack-Defense-2 compliant (deterministic extensions over `defaultParserEnv`).
-/
module

public import Ix.Frontend.Parser.Types

@[expose] public section

namespace Ix.Frontend.Parser

/-! ## 1. Pure Rollback-Safe Scoped Notation Registry Operations -/

/-- Pure `FName` append (`a ++ b`) for namespace tracking in `IxParserEnv`. -/
def fnameAppend (a : FName) : FName → FName
  | .anon => a
  | .str p s => .str (fnameAppend a p) s
  | .num p n => .num (fnameAppend a p) n

/-- Insert a token into `Trie Sym` if non-empty. -/
def insertNonEmptyToken (t : Trie Sym) (sym : Sym) : Trie Sym :=
  match sym with
  | .nil => t
  | _ => t.insert sym sym

/-- Insert a list of tokens into `Trie Sym`. -/
def insertTokenList (t : Trie Sym) : List Sym → Trie Sym
  | [] => t
  | s :: rest => insertTokenList (insertNonEmptyToken t s) rest

/-- Find a `ScopedNotationBucket` for namespace `ns`. -/
def findScopedBucket? (ns : FName) : List ScopedNotationBucket → Option ScopedNotationBucket
  | [] => none
  | b :: rest => if FName.beq b.ns ns then some b else findScopedBucket? ns rest

/-- Update or insert an operator into the `ScopedNotationBucket` for namespace `ns`. -/
def upsertScopedBucketOp (ns : FName) (op : OperatorSpec) :
    List ScopedNotationBucket → List ScopedNotationBucket
  | [] => [{ ns, operators := [op], notations := [], tokens := [op.symbol] }]
  | b :: rest =>
    if FName.beq b.ns ns then
      { b with operators := op :: b.operators, tokens := op.symbol :: b.tokens } :: rest
    else
      b :: upsertScopedBucketOp ns op rest

/-- Update or insert a notation rule into the `ScopedNotationBucket` for namespace `ns`. -/
def upsertScopedBucketNotation (ns : FName) (rule : NotationRule) (toks : List Sym) :
    List ScopedNotationBucket → List ScopedNotationBucket
  | [] => [{ ns, operators := [], notations := [rule], tokens := toks }]
  | b :: rest =>
    if FName.beq b.ns ns then
      { b with notations := rule :: b.notations, tokens := toks ++ b.tokens } :: rest
    else
      b :: upsertScopedBucketNotation ns rule toks rest

/-- Propagate a global operator addition into all saved rollback frames so `end` preserves it. -/
def propagateGlobalOpFrames (op : OperatorSpec) :
    List NotationScopeFrame → List NotationScopeFrame
  | [] => []
  | f :: rest =>
    { f with
      savedTokens := insertNonEmptyToken f.savedTokens op.symbol
      savedOperators := op :: f.savedOperators } :: propagateGlobalOpFrames op rest

/-- Propagate a global notation rule into all saved rollback frames so `end` preserves it. -/
def propagateGlobalNotationFrames (rule : NotationRule) (toks : List Sym) :
    List NotationScopeFrame → List NotationScopeFrame
  | [] => []
  | f :: rest =>
    { f with
      savedTokens := insertTokenList f.savedTokens toks
      savedNotations := rule :: f.savedNotations } :: propagateGlobalNotationFrames rule toks rest

/-- Activate a `ScopedNotationBucket` into the active `IxParserEnv` (not propagated to outer frames). -/
def activateScopedBucket (env : IxParserEnv) (b : ScopedNotationBucket) : IxParserEnv :=
  { env with
    tokens := insertTokenList env.tokens b.tokens
    operators := b.operators ++ env.operators
    notations := b.notations ++ env.notations }

/-- Open a scoped namespace (e.g., `open scoped Pointwise`): activates any notations/operators
    registered in `scopedBuckets` matching `ns` (exact or qualified under `env.currNs`). -/
def openScopedNamespace (env : IxParserEnv) (ns : FName) : IxParserEnv :=
  let env1 := match findScopedBucket? ns env.scopedBuckets with
    | some b => activateScopedBucket env b
    | none => env
  if FName.isAnonymous env.currNs then env1
  else
    let qualNs := fnameAppend env.currNs ns
    match findScopedBucket? qualNs env1.scopedBuckets with
    | some b => activateScopedBucket env1 b
    | none => env1

/-- Push a pure rollback-safe scope frame on `section` or `namespace`. -/
def pushNotationScope (env : IxParserEnv) (isNamespace : Bool) (scopeName : FName) : IxParserEnv :=
  let frame : NotationScopeFrame := {
    scopeName
    isNamespace
    savedTokens := env.tokens
    savedOperators := env.operators
    savedNotations := env.notations
    savedCurrNs := env.currNs
  }
  let nextNs := if isNamespace then fnameAppend env.currNs scopeName else env.currNs
  let env1 : IxParserEnv := { env with scopeStack := frame :: env.scopeStack, currNs := nextNs }
  if isNamespace then openScopedNamespace env1 scopeName else env1

/-- Pop the innermost rollback frame on `end`, discarding `local` / `scoped` activations
    while keeping `global` additions and preserving `scopedBuckets` for later `open scoped`. -/
def popNotationScope (env : IxParserEnv) : IxParserEnv :=
  match env.scopeStack with
  | [] => env
  | frame :: rest =>
    { env with
      tokens := frame.savedTokens
      operators := frame.savedOperators
      notations := frame.savedNotations
      scopeStack := rest
      currNs := frame.savedCurrNs }

/-- Register an operator with explicit `NotationVisibility` (`global`, `local`, or `scoped[Ns]`). -/
def registerScopedOperator (env : IxParserEnv) (vis : NotationVisibility) (op : OperatorSpec) :
    IxParserEnv :=
  let addActive (e : IxParserEnv) : IxParserEnv :=
    { e with
      tokens := insertNonEmptyToken e.tokens op.symbol
      operators := op :: e.operators }
  match vis with
  | .globalVis =>
    let e1 := addActive env
    { e1 with scopeStack := propagateGlobalOpFrames op e1.scopeStack }
  | .localVis =>
    addActive env
  | .scopedVis ns? =>
    let targetNs := match ns? with
      | some n => n
      | none => env.currNs
    let buckets' := upsertScopedBucketOp targetNs op env.scopedBuckets
    let e1 := { env with scopedBuckets := buckets' }
    if ns?.isNone || FName.beq targetNs env.currNs then addActive e1 else e1

/-- Register a `NotationRule` with explicit `NotationVisibility` (`global`, `local`, or `scoped[Ns]`). -/
def registerScopedNotation (env : IxParserEnv) (vis : NotationVisibility)
    (rule : NotationRule) (nonIdentToks : List Sym) : IxParserEnv :=
  let addActive (e : IxParserEnv) : IxParserEnv :=
    { e with
      tokens := insertTokenList e.tokens nonIdentToks
      notations := rule :: e.notations }
  match vis with
  | .globalVis =>
    let e1 := addActive env
    { e1 with scopeStack := propagateGlobalNotationFrames rule nonIdentToks e1.scopeStack }
  | .localVis =>
    addActive env
  | .scopedVis ns? =>
    let targetNs := match ns? with
      | some n => n
      | none => env.currNs
    let buckets' := upsertScopedBucketNotation targetNs rule nonIdentToks env.scopedBuckets
    let e1 := { env with scopedBuckets := buckets' }
    if ns?.isNone || FName.beq targetNs env.currNs then addActive e1 else e1

/-! ## 2. Standard Lean 4 + Mathlib Unicode Maximal-Munch Token Scanner -/

/-- Helper: check if `rem` starts with exact byte prefix `pre`, returning remaining tail and byte len. -/
@[inline] def matchSymPrefix (pre : Sym) (rem : Sym) : Option Sym :=
  Sym.dropPrefix pre rem

/-- True if `rem` does NOT start with an ASCII alphanumeric / underscore / prime ident continuation. -/
@[inline] def notFollowedByIdChar : Sym → Bool
  | .nil => true
  | .cons b _ =>
    !((Nat.ble 97 b && Nat.ble b 122) || (Nat.ble 65 b && Nat.ble b 90) ||
      (Nat.ble 48 b && Nat.ble b 57) || Nat.beq b 95 || Nat.beq b 39)

/-- True if `rem` starts with `'['` (byte 91) — guards ASCII-letter parameterized ops like `→L[𝕜]`. -/
@[inline] def followedByLBracket : Sym → Bool
  | .cons 91 _ => true
  | _ => false

/-- Maximal-munch compounds starting with `→` (`[226, 134, 146]`). -/
def matchArrowCompounds (pos : Nat) (rest2 : Sym) : Sym × Nat × Sym :=
  match matchSymPrefix (s% "+*₀") rest2 with
  | some r => (s% "→+*₀", Nat.add pos 8, r)
  | none =>
  match matchSymPrefix (s% "+*") rest2 with
  | some r => (s% "→+*", Nat.add pos 5, r)
  | none =>
  match matchSymPrefix (s% "ₛₗ.") rest2 with
  | some r => (s% "→ₛₗ.", Nat.add pos 10, r)
  | none =>
  match matchSymPrefix (s% "ₗ.") rest2 with
  | some r => (s% "→ₗ.", Nat.add pos 7, r)
  | none =>
  match matchSymPrefix (s% "ₗ⋆") rest2 with
  | some r => (s% "→ₗ⋆", Nat.add pos 9, r)
  | none =>
  match matchSymPrefix (s% "ₗᵢ") rest2 with
  | some r => (s% "→ₗᵢ", Nat.add pos 9, r)
  | none =>
  match matchSymPrefix (s% "ₛₗ") rest2 with
  | some r => (s% "→ₛₗ", Nat.add pos 9, r)
  | none =>
  match matchSymPrefix (s% "SL") rest2 with
  | some r => if followedByLBracket r then (s% "→SL", Nat.add pos 5, r) else (s% "→", Nat.add pos 3, rest2)
  | none =>
  match matchSymPrefix (s% "ₙ+") rest2 with
  | some r => (s% "→ₙ+", Nat.add pos 7, r)
  | none =>
  match matchSymPrefix (s% "ₙ*") rest2 with
  | some r => (s% "→ₙ*", Nat.add pos 7, r)
  | none =>
  match matchSymPrefix (s% "*₀") rest2 with
  | some r => (s% "→*₀", Nat.add pos 7, r)
  | none =>
  match matchSymPrefix (s% "+₀") rest2 with
  | some r => (s% "→+₀", Nat.add pos 7, r)
  | none =>
  match matchSymPrefix (s% "ₗ") rest2 with
  | some r => (s% "→ₗ", Nat.add pos 6, r)
  | none =>
  match matchSymPrefix (s% "ₐ") rest2 with
  | some r => (s% "→ₐ", Nat.add pos 6, r)
  | none =>
  match matchSymPrefix (s% "ₚ") rest2 with
  | some r => (s% "→ₚ", Nat.add pos 6, r)
  | none =>
  match matchSymPrefix (s% "ₘ") rest2 with
  | some r => (s% "→ₘ", Nat.add pos 6, r)
  | none =>
  match matchSymPrefix (s% "ₜ") rest2 with
  | some r => (s% "→ₜ", Nat.add pos 6, r)
  | none =>
  match matchSymPrefix (s% "ₛ") rest2 with
  | some r => (s% "→ₛ", Nat.add pos 6, r)
  | none =>
  match matchSymPrefix (s% "ᵇ") rest2 with
  | some r => (s% "→ᵇ", Nat.add pos 6, r)
  | none =>
  match matchSymPrefix (s% "ᶜ") rest2 with
  | some r => (s% "→ᶜ", Nat.add pos 6, r)
  | none =>
  match matchSymPrefix (s% "ᵘ") rest2 with
  | some r => (s% "→ᵘ", Nat.add pos 6, r)
  | none =>
  match matchSymPrefix (s% "ᵖ") rest2 with
  | some r => (s% "→ᵖ", Nat.add pos 6, r)
  | none =>
  match matchSymPrefix (s% "₀") rest2 with
  | some r => (s% "→₀", Nat.add pos 6, r)
  | none =>
  match rest2 with
  | .cons b3 r3 =>
    if Nat.beq b3 43 then (s% "→+", Nat.add pos 4, r3)
    else if Nat.beq b3 42 then (s% "→*", Nat.add pos 4, r3)
    else if Nat.beq b3 76 && followedByLBracket r3 then (s% "→L", Nat.add pos 4, r3)
    else if Nat.beq b3 65 && followedByLBracket r3 then (s% "→A", Nat.add pos 4, r3)
    else if Nat.beq b3 111 && notFollowedByIdChar r3 then (s% "→o", Nat.add pos 4, r3)
    else if Nat.beq b3 109 && notFollowedByIdChar r3 then (s% "→m", Nat.add pos 4, r3)
    else if Nat.beq b3 103 && notFollowedByIdChar r3 then (s% "→g", Nat.add pos 4, r3)
    else (s% "→", Nat.add pos 3, rest2)
  | .nil => (s% "→", Nat.add pos 3, .nil)

/-- Maximal-munch compounds starting with `≃` (`[226, 137, 131]`). -/
def matchEquivCompounds (pos : Nat) (rest2 : Sym) : Sym × Nat × Sym :=
  match matchSymPrefix (s% "+*") rest2 with
  | some r => (s% "≃+*", Nat.add pos 5, r)
  | none =>
  match matchSymPrefix (s% "ₗ⋆") rest2 with
  | some r => (s% "≃ₗ⋆", Nat.add pos 9, r)
  | none =>
  match matchSymPrefix (s% "ₗᵢ") rest2 with
  | some r => (s% "≃ₗᵢ", Nat.add pos 9, r)
  | none =>
  match matchSymPrefix (s% "ₛₗ") rest2 with
  | some r => (s% "≃ₛₗ", Nat.add pos 9, r)
  | none =>
  match matchSymPrefix (s% "SL") rest2 with
  | some r => if followedByLBracket r then (s% "≃SL", Nat.add pos 5, r) else (s% "≃", Nat.add pos 3, rest2)
  | none =>
  match matchSymPrefix (s% "ₗ") rest2 with
  | some r => (s% "≃ₗ", Nat.add pos 6, r)
  | none =>
  match matchSymPrefix (s% "ₐ") rest2 with
  | some r => (s% "≃ₐ", Nat.add pos 6, r)
  | none =>
  match matchSymPrefix (s% "ₚ") rest2 with
  | some r => (s% "≃ₚ", Nat.add pos 6, r)
  | none =>
  match matchSymPrefix (s% "ₘ") rest2 with
  | some r => (s% "≃ₘ", Nat.add pos 6, r)
  | none =>
  match matchSymPrefix (s% "ₜ") rest2 with
  | some r => (s% "≃ₜ", Nat.add pos 6, r)
  | none =>
  match matchSymPrefix (s% "ᵢ") rest2 with
  | some r => (s% "≃ᵢ", Nat.add pos 6, r)
  | none =>
  match matchSymPrefix (s% "ᵤ") rest2 with
  | some r => (s% "≃ᵤ", Nat.add pos 6, r)
  | none =>
  match matchSymPrefix (s% "₀") rest2 with
  | some r => (s% "≃₀", Nat.add pos 6, r)
  | none =>
  match matchSymPrefix (s% "ᵐ") rest2 with
  | some r => (s% "≃ᵐ", Nat.add pos 6, r)
  | none =>
  match rest2 with
  | .cons b3 r3 =>
    if Nat.beq b3 42 then (s% "≃*", Nat.add pos 4, r3)
    else if Nat.beq b3 43 then (s% "≃+", Nat.add pos 4, r3)
    else if Nat.beq b3 76 && followedByLBracket r3 then (s% "≃L", Nat.add pos 4, r3)
    else if Nat.beq b3 111 && notFollowedByIdChar r3 then (s% "≃o", Nat.add pos 4, r3)
    else if Nat.beq b3 103 && notFollowedByIdChar r3 then (s% "≃g", Nat.add pos 4, r3)
    else (s% "≃", Nat.add pos 3, rest2)
  | .nil => (s% "≃", Nat.add pos 3, .nil)

/-- Maximal-munch compounds starting with `↪` (`[226, 134, 170]`). -/
def matchHookArrowCompounds (pos : Nat) (rest2 : Sym) : Sym × Nat × Sym :=
  match matchSymPrefix (s% "ₜ") rest2 with
  | some r => (s% "↪ₜ", Nat.add pos 6, r)
  | none =>
  match matchSymPrefix (s% "ᵢ") rest2 with
  | some r => (s% "↪ᵢ", Nat.add pos 6, r)
  | none =>
  match matchSymPrefix (s% "ₗ") rest2 with
  | some r => (s% "↪ₗ", Nat.add pos 6, r)
  | none =>
  match matchSymPrefix (s% "ₐ") rest2 with
  | some r => (s% "↪ₐ", Nat.add pos 6, r)
  | none =>
  match rest2 with
  | .cons b3 r3 =>
    if Nat.beq b3 111 && notFollowedByIdChar r3 then (s% "↪o", Nat.add pos 4, r3)
    else if Nat.beq b3 43 then (s% "↪+", Nat.add pos 4, r3)
    else if Nat.beq b3 42 then (s% "↪*", Nat.add pos 4, r3)
    else if Nat.beq b3 76 && followedByLBracket r3 then (s% "↪L", Nat.add pos 4, r3)
    else (s% "↪", Nat.add pos 3, rest2)
  | .nil => (s% "↪", Nat.add pos 3, .nil)

/-- Cold helper: 3-byte UTF-8 tokens starting with `b0 = 226`, `b1 ∈ [128..139]`. -/
def matchMathlibUtf8E2Lo (pos : Nat) (b1 b2 : Nat) (rest2 : Sym) : Option (Sym × Nat × Sym) :=
  if Nat.beq b1 134 then -- Arrows
    if Nat.beq b2 146 then some (matchArrowCompounds pos rest2)
    else if Nat.beq b2 144 then some (s% "←", Nat.add pos 3, rest2)
    else if Nat.beq b2 145 then some (s% "↑", Nat.add pos 3, rest2)
    else if Nat.beq b2 147 then some (s% "↓", Nat.add pos 3, rest2)
    else if Nat.beq b2 148 then some (s% "↔", Nat.add pos 3, rest2)
    else if Nat.beq b2 165 then some (s% "↥", Nat.add pos 3, rest2)
    else if Nat.beq b2 166 then some (s% "↦", Nat.add pos 3, rest2)
    else if Nat.beq b2 170 then some (matchHookArrowCompounds pos rest2)
    else if Nat.beq b2 190 then some (s% "↾", Nat.add pos 3, rest2)
    else if Nat.beq b2 191 then some (s% "↿", Nat.add pos 3, rest2)
    else none
  else if Nat.beq b1 136 then -- Math operators I
    if Nat.beq b2 128 then -- ∀, ∀ᶠ, ∀ᵐ
      match matchSymPrefix (s% "ᶠ") rest2 with
      | some r => some (s% "∀ᶠ", Nat.add pos 6, r)
      | none =>
        match matchSymPrefix (s% "ᵐ") rest2 with
        | some r => some (s% "∀ᵐ", Nat.add pos 6, r)
        | none => some (s% "∀", Nat.add pos 3, rest2)
    else if Nat.beq b2 131 then -- ∃, ∃!, ∃ᶠ, ∃ᵐ, ∃ᵉ
      match matchSymPrefix (s% "ᶠ") rest2 with
      | some r => some (s% "∃ᶠ", Nat.add pos 6, r)
      | none =>
        match matchSymPrefix (s% "ᵐ") rest2 with
        | some r => some (s% "∃ᵐ", Nat.add pos 6, r)
        | none =>
          match matchSymPrefix (s% "ᵉ") rest2 with
          | some r => some (s% "∃ᵉ", Nat.add pos 6, r)
          | none =>
            match rest2 with
            | .cons 33 r3 => some (s% "∃!", Nat.add pos 4, r3)
            | _ => some (s% "∃", Nat.add pos 3, rest2)
    else if Nat.beq b2 136 then some (s% "∈", Nat.add pos 3, rest2)
    else if Nat.beq b2 137 then some (s% "∉", Nat.add pos 3, rest2)
    else if Nat.beq b2 139 then some (s% "∋", Nat.add pos 3, rest2)
    else if Nat.beq b2 167 then some (s% "∧", Nat.add pos 3, rest2)
    else if Nat.beq b2 168 then some (s% "∨", Nat.add pos 3, rest2)
    else if Nat.beq b2 169 then some (s% "∩", Nat.add pos 3, rest2)
    else if Nat.beq b2 170 then some (s% "∪", Nat.add pos 3, rest2)
    else if Nat.beq b2 152 then -- ∘, ∘ₗ, ∘ₐ, ∘L, ∘SL, ∘ₘ
      match matchSymPrefix (s% "SL") rest2 with
      | some r => if notFollowedByIdChar r then some (s% "∘SL", Nat.add pos 5, r) else some (s% "∘", Nat.add pos 3, rest2)
      | none =>
      match matchSymPrefix (s% "ₗ") rest2 with
      | some r => some (s% "∘ₗ", Nat.add pos 6, r)
      | none =>
      match matchSymPrefix (s% "ₐ") rest2 with
      | some r => some (s% "∘ₐ", Nat.add pos 6, r)
      | none =>
      match matchSymPrefix (s% "ₘ") rest2 with
      | some r => some (s% "∘ₘ", Nat.add pos 6, r)
      | none =>
        match rest2 with
        | .cons 76 r3 => if notFollowedByIdChar r3 then some (s% "∘L", Nat.add pos 4, r3) else some (s% "∘", Nat.add pos 3, rest2)
        | _ => some (s% "∘", Nat.add pos 3, rest2)
    else if Nat.beq b2 143 then -- ∏ᶜ (category product prefix), ∏
      match matchSymPrefix (s% "ᶜ") rest2 with
      | some r => some (s% "∏ᶜ", Nat.add pos 6, r)
      | none => some (s% "∏", Nat.add pos 3, rest2)
    else if Nat.beq b2 144 then -- ∐ᶜ, ∐
      match matchSymPrefix (s% "ᶜ") rest2 with
      | some r => some (s% "∐ᶜ", Nat.add pos 6, r)
      | none => some (s% "∐", Nat.add pos 3, rest2)
    else if Nat.beq b2 145 then some (s% "∑", Nat.add pos 3, rest2)
    else if Nat.beq b2 130 then some (s% "∂", Nat.add pos 3, rest2)
    else if Nat.beq b2 133 then some (s% "∅", Nat.add pos 3, rest2)
    else if Nat.beq b2 134 then some (s% "∆", Nat.add pos 3, rest2)
    else if Nat.beq b2 147 then some (s% "∓", Nat.add pos 3, rest2)
    else if Nat.beq b2 150 then some (s% "∖", Nat.add pos 3, rest2)
    else if Nat.beq b2 151 then some (s% "∗", Nat.add pos 3, rest2)
    else if Nat.beq b2 153 then some (s% "∙", Nat.add pos 3, rest2)
    else if Nat.beq b2 154 then some (s% "√", Nat.add pos 3, rest2)
    else if Nat.beq b2 158 then some (s% "∞", Nat.add pos 3, rest2)
    else if Nat.beq b2 163 then some (s% "∣", Nat.add pos 3, rest2)
    else if Nat.beq b2 164 then some (s% "∤", Nat.add pos 3, rest2)
    else if Nat.beq b2 165 then some (s% "∥", Nat.add pos 3, rest2)
    else if Nat.beq b2 166 then some (s% "∦", Nat.add pos 3, rest2)
    else if Nat.beq b2 171 then -- ∫, ∫⁻
      match matchSymPrefix (s% "⁻") rest2 with
      | some r => some (s% "∫⁻", Nat.add pos 6, r)
      | none => some (s% "∫", Nat.add pos 3, rest2)
    else if Nat.beq b2 174 then some (s% "∮", Nat.add pos 3, rest2)
    else if Nat.beq b2 188 then some (s% "∼", Nat.add pos 3, rest2)
    else none
  else if Nat.beq b1 137 then -- Relations
    if Nat.beq b2 160 then some (s% "≠", Nat.add pos 3, rest2)
    else if Nat.beq b2 164 then -- ≤, ≤ᶠ, ≤ᵐ
      match matchSymPrefix (s% "ᶠ") rest2 with
      | some r => some (s% "≤ᶠ", Nat.add pos 6, r)
      | none =>
        match matchSymPrefix (s% "ᵐ") rest2 with
        | some r => some (s% "≤ᵐ", Nat.add pos 6, r)
        | none => some (s% "≤", Nat.add pos 3, rest2)
    else if Nat.beq b2 165 then -- ≥, ≥ᶠ, ≥ᵐ
      match matchSymPrefix (s% "ᶠ") rest2 with
      | some r => some (s% "≥ᶠ", Nat.add pos 6, r)
      | none =>
        match matchSymPrefix (s% "ᵐ") rest2 with
        | some r => some (s% "≥ᵐ", Nat.add pos 6, r)
        | none => some (s% "≥", Nat.add pos 3, rest2)
    else if Nat.beq b2 131 then some (matchEquivCompounds pos rest2)
    else if Nat.beq b2 133 then some (s% "≅", Nat.add pos 3, rest2)
    else if Nat.beq b2 136 then some (s% "≈", Nat.add pos 3, rest2)
    else if Nat.beq b2 141 then some (s% "≍", Nat.add pos 3, rest2)
    else if Nat.beq b2 161 then some (s% "≡", Nat.add pos 3, rest2)
    else if Nat.beq b2 162 then some (s% "≢", Nat.add pos 3, rest2)
    else if Nat.beq b2 170 then -- ≪≫ₗ, ≪≫ₐ, ≪≫L, ≪≫*, ≪≫+, ≪≫, ≪
      match matchSymPrefix (s% "≫ₗ") rest2 with
      | some r => some (s% "≪≫ₗ", Nat.add pos 9, r)
      | none =>
      match matchSymPrefix (s% "≫ₐ") rest2 with
      | some r => some (s% "≪≫ₐ", Nat.add pos 9, r)
      | none =>
      match matchSymPrefix (s% "≫*") rest2 with
      | some r => some (s% "≪≫*", Nat.add pos 7, r)
      | none =>
      match matchSymPrefix (s% "≫+") rest2 with
      | some r => some (s% "≪≫+", Nat.add pos 7, r)
      | none =>
      match matchSymPrefix (s% "≫L") rest2 with
      | some r => if notFollowedByIdChar r then some (s% "≪≫L", Nat.add pos 7, r) else some (s% "≪≫", Nat.add pos 6, rest2)
      | none =>
      match matchSymPrefix (s% "≫") rest2 with
      | some r => some (s% "≪≫", Nat.add pos 6, r)
      | none => some (s% "≪", Nat.add pos 3, rest2)
    else if Nat.beq b2 171 then some (s% "≫", Nat.add pos 3, rest2)
    else if Nat.beq b2 178 then some (s% "≲", Nat.add pos 3, rest2)
    else if Nat.beq b2 179 then some (s% "≳", Nat.add pos 3, rest2)
    else if Nat.beq b2 186 then some (s% "≺", Nat.add pos 3, rest2)
    else if Nat.beq b2 187 then some (s% "≻", Nat.add pos 3, rest2)
    else if Nat.beq b2 188 then some (s% "≼", Nat.add pos 3, rest2)
    else if Nat.beq b2 189 then some (s% "≽", Nat.add pos 3, rest2)
    else if Nat.beq b2 128 then some (s% "≀", Nat.add pos 3, rest2)
    else none
  else if Nat.beq b1 138 then -- Sets / Lattices / Algebra
    if Nat.beq b2 130 then some (s% "⊂", Nat.add pos 3, rest2)
    else if Nat.beq b2 131 then some (s% "⊃", Nat.add pos 3, rest2)
    else if Nat.beq b2 134 then some (s% "⊆", Nat.add pos 3, rest2)
    else if Nat.beq b2 135 then some (s% "⊇", Nat.add pos 3, rest2)
    else if Nat.beq b2 138 then some (s% "⊊", Nat.add pos 3, rest2)
    else if Nat.beq b2 139 then some (s% "⊋", Nat.add pos 3, rest2)
    else if Nat.beq b2 142 then some (s% "⊎", Nat.add pos 3, rest2)
    else if Nat.beq b2 143 then some (s% "⊏", Nat.add pos 3, rest2)
    else if Nat.beq b2 144 then some (s% "⊐", Nat.add pos 3, rest2)
    else if Nat.beq b2 145 then some (s% "⊑", Nat.add pos 3, rest2)
    else if Nat.beq b2 146 then some (s% "⊒", Nat.add pos 3, rest2)
    else if Nat.beq b2 147 then some (s% "⊓", Nat.add pos 3, rest2)
    else if Nat.beq b2 148 then some (s% "⊔", Nat.add pos 3, rest2)
    else if Nat.beq b2 149 then -- ⊕, ⊕', ⊕ₗ
      match matchSymPrefix (s% "ₗ") rest2 with
      | some r => some (s% "⊕ₗ", Nat.add pos 6, r)
      | none =>
        match rest2 with
        | .cons 39 r3 => some (s% "⊕'", Nat.add pos 4, r3)
        | _ => some (s% "⊕", Nat.add pos 3, rest2)
    else if Nat.beq b2 150 then some (s% "⊖", Nat.add pos 3, rest2)
    else if Nat.beq b2 151 then -- ⊗, ⊗ₗ, ⊗ₐ
      match matchSymPrefix (s% "ₗ") rest2 with
      | some r => some (s% "⊗ₗ", Nat.add pos 6, r)
      | none =>
        match matchSymPrefix (s% "ₐ") rest2 with
        | some r => some (s% "⊗ₐ", Nat.add pos 6, r)
        | none => some (s% "⊗", Nat.add pos 3, rest2)
    else if Nat.beq b2 152 then some (s% "⊘", Nat.add pos 3, rest2)
    else if Nat.beq b2 153 then some (s% "⊙", Nat.add pos 3, rest2)
    else if Nat.beq b2 162 then some (s% "⊢", Nat.add pos 3, rest2)
    else if Nat.beq b2 163 then some (s% "⊣", Nat.add pos 3, rest2)
    else if Nat.beq b2 164 then some (s% "⊤", Nat.add pos 3, rest2)
    else if Nat.beq b2 165 then some (s% "⊥", Nat.add pos 3, rest2)
    else if Nat.beq b2 168 then some (s% "⊨", Nat.add pos 3, rest2)
    else if Nat.beq b2 169 then some (s% "⊩", Nat.add pos 3, rest2)
    else none
  else if Nat.beq b1 139 then
    if Nat.beq b2 130 then some (s% "⋂", Nat.add pos 3, rest2)
    else if Nat.beq b2 131 then some (s% "⋃", Nat.add pos 3, rest2)
    else if Nat.beq b2 132 then some (s% "⋄", Nat.add pos 3, rest2)
    else if Nat.beq b2 133 then some (s% "⋅", Nat.add pos 3, rest2)
    else if Nat.beq b2 134 then some (s% "⋆", Nat.add pos 3, rest2)
    else if Nat.beq b2 135 then some (s% "⋇", Nat.add pos 3, rest2)
    else if Nat.beq b2 136 then some (s% "⋈", Nat.add pos 3, rest2)
    else if Nat.beq b2 152 then some (s% "⋘", Nat.add pos 3, rest2)
    else if Nat.beq b2 153 then some (s% "⋙", Nat.add pos 3, rest2)
    else if Nat.beq b2 174 then some (s% "⋮", Nat.add pos 3, rest2)
    else if Nat.beq b2 175 then some (s% "⋯", Nat.add pos 3, rest2)
    else none
  else if Nat.beq b1 128 then
    if Nat.beq b2 150 then some (s% "‖", Nat.add pos 3, rest2)
    else if Nat.beq b2 162 then -- •, •ℕ, •ℤ
      match matchSymPrefix (s% "ℕ") rest2 with
      | some r => some (s% "•ℕ", Nat.add pos 6, r)
      | none =>
        match matchSymPrefix (s% "ℤ") rest2 with
        | some r => some (s% "•ℤ", Nat.add pos 6, r)
        | none => some (s% "•", Nat.add pos 3, rest2)
    else if Nat.beq b2 160 then some (s% "†", Nat.add pos 3, rest2)
    else if Nat.beq b2 185 then some (s% "‹", Nat.add pos 3, rest2)
    else if Nat.beq b2 186 then some (s% "›", Nat.add pos 3, rest2)
    else if Nat.beq b2 178 then some (s% "′", Nat.add pos 3, rest2)
    else if Nat.beq b2 179 then some (s% "″", Nat.add pos 3, rest2)
    else if Nat.beq b2 166 then some (s% "…", Nat.add pos 3, rest2)
    else none
  else if Nat.beq b1 129 then
    if Nat.beq b2 133 then some (s% "⁅", Nat.add pos 3, rest2)
    else if Nat.beq b2 134 then some (s% "⁆", Nat.add pos 3, rest2)
    else if Nat.beq b2 187 then -- ⁻, ⁻¹', ⁻¹
      match matchSymPrefix (s% "¹'") rest2 with
      | some r => some (s% "⁻¹'", Nat.add pos 6, r)
      | none =>
        match matchSymPrefix (s% "¹") rest2 with
        | some r => some (s% "⁻¹", Nat.add pos 5, r)
        | none => some (s% "⁻", Nat.add pos 3, rest2)
    else if Nat.beq b2 186 then some (s% "⁺", Nat.add pos 3, rest2)
    else none
  else if Nat.beq b1 130 then
    if Nat.beq b2 138 then some (s% "₊", Nat.add pos 3, rest2)
    else if Nat.beq b2 139 then some (s% "₋", Nat.add pos 3, rest2)
    else none
  else if Nat.beq b1 133 then
    if Nat.beq b2 159 then some (s% "⅟", Nat.add pos 3, rest2) else none
  else if Nat.beq b1 135 then
    if Nat.beq b2 145 then some (s% "⇑", Nat.add pos 3, rest2)
    else if Nat.beq b2 146 then some (s% "⇒", Nat.add pos 3, rest2)
    else if Nat.beq b2 148 then some (s% "⇔", Nat.add pos 3, rest2)
    else none
  else
    none

/-- Cold helper: 3-byte UTF-8 tokens starting with `b0 = 226`, `b1 ≥ 140`. -/
def matchMathlibUtf8E2Hi (pos : Nat) (b1 b2 : Nat) (rest2 : Sym) : Option (Sym × Nat × Sym) :=
  if Nat.beq b1 159 then
    if Nat.beq b2 168 then some (s% "⟨", Nat.add pos 3, rest2)
    else if Nat.beq b2 169 then some (s% "⟩", Nat.add pos 3, rest2)
    else if Nat.beq b2 170 then some (s% "⟪", Nat.add pos 3, rest2)
    else if Nat.beq b2 171 then some (s% "⟫", Nat.add pos 3, rest2)
    else if Nat.beq b2 166 then some (s% "⟦", Nat.add pos 3, rest2)
    else if Nat.beq b2 167 then some (s% "⟧", Nat.add pos 3, rest2)
    else if Nat.beq b2 182 then some (s% "⟶", Nat.add pos 3, rest2)
    else if Nat.beq b2 181 then some (s% "⟵", Nat.add pos 3, rest2)
    else if Nat.beq b2 183 then some (s% "⟷", Nat.add pos 3, rest2)
    else if Nat.beq b2 185 then some (s% "⟹", Nat.add pos 3, rest2)
    else if Nat.beq b2 186 then some (s% "⟺", Nat.add pos 3, rest2)
    else if Nat.beq b2 188 then some (s% "⟼", Nat.add pos 3, rest2)
    else if Nat.beq b2 130 then some (s% "⟂", Nat.add pos 3, rest2)
    else none
  else if Nat.beq b1 166 then
    if Nat.beq b2 131 then some (s% "⦃", Nat.add pos 3, rest2)
    else if Nat.beq b2 132 then some (s% "⦄", Nat.add pos 3, rest2)
    else if Nat.beq b2 135 then some (s% "⦇", Nat.add pos 3, rest2)
    else if Nat.beq b2 136 then some (s% "⦈", Nat.add pos 3, rest2)
    else if Nat.beq b2 137 then some (s% "⦉", Nat.add pos 3, rest2)
    else if Nat.beq b2 138 then some (s% "⦊", Nat.add pos 3, rest2)
    else none
  else if Nat.beq b1 168 then
    if Nat.beq b2 129 then some (s% "⨁", Nat.add pos 3, rest2)
    else if Nat.beq b2 130 then some (s% "⨂", Nat.add pos 3, rest2)
    else if Nat.beq b2 132 then some (s% "⨄", Nat.add pos 3, rest2)
    else if Nat.beq b2 133 then some (s% "⨅", Nat.add pos 3, rest2)
    else if Nat.beq b2 134 then some (s% "⨆", Nat.add pos 3, rest2)
    else if Nat.beq b2 135 then some (s% "⨇", Nat.add pos 3, rest2)
    else if Nat.beq b2 136 then some (s% "⨈", Nat.add pos 3, rest2)
    else if Nat.beq b2 137 then some (s% "⨉", Nat.add pos 3, rest2)
    else if Nat.beq b2 141 then some (s% "⨍", Nat.add pos 3, rest2)
    else if Nat.beq b2 143 then some (s% "⨏", Nat.add pos 3, rest2)
    else if Nat.beq b2 149 then some (s% "⨕", Nat.add pos 3, rest2)
    else if Nat.beq b2 156 then some (s% "⨜", Nat.add pos 3, rest2)
    else if Nat.beq b2 159 then some (s% "⨟", Nat.add pos 3, rest2)
    else if Nat.beq b2 160 then some (s% "⨠", Nat.add pos 3, rest2)
    else if Nat.beq b2 191 then some (s% "⨿", Nat.add pos 3, rest2)
    else none
  else if Nat.beq b1 150 then
    if Nat.beq b2 184 then some (s% "▸", Nat.add pos 3, rest2)
    else if Nat.beq b2 185 then some (s% "▹", Nat.add pos 3, rest2)
    else if Nat.beq b2 183 then some (s% "▷", Nat.add pos 3, rest2)
    else none
  else if Nat.beq b1 151 then
    if Nat.beq b2 129 then some (s% "◁", Nat.add pos 3, rest2) else none
  else if Nat.beq b1 140 then
    if Nat.beq b2 136 then some (s% "⌈", Nat.add pos 3, rest2)
    else if Nat.beq b2 137 then some (s% "⌉", Nat.add pos 3, rest2)
    else if Nat.beq b2 138 then some (s% "⌊", Nat.add pos 3, rest2)
    else if Nat.beq b2 139 then some (s% "⌋", Nat.add pos 3, rest2)
    else none
  else if Nat.beq b1 153 then
    if Nat.beq b2 175 then some (s% "♯", Nat.add pos 3, rest2)
    else if Nat.beq b2 173 then some (s% "♭", Nat.add pos 3, rest2)
    else none
  else if Nat.beq b1 165 then
    if Nat.beq b2 164 then some (s% "⥤", Nat.add pos 3, rest2)
    else if Nat.beq b2 165 then some (s% "⥥", Nat.add pos 3, rest2)
    else if Nat.beq b2 189 then some (s% "⥽", Nat.add pos 3, rest2)
    else none
  else if Nat.beq b1 167 then
    if Nat.beq b2 184 then some (s% "⧸", Nat.add pos 3, rest2)
    else if Nat.beq b2 185 then some (s% "⧹", Nat.add pos 3, rest2)
    else if Nat.beq b2 186 then some (s% "⧺", Nat.add pos 3, rest2)
    else if Nat.beq b2 187 then some (s% "⧻", Nat.add pos 3, rest2)
    else if Nat.beq b2 188 then some (s% "⧼", Nat.add pos 3, rest2)
    else if Nat.beq b2 189 then some (s% "⧽", Nat.add pos 3, rest2)
    else none
  else if Nat.beq b1 169 then
    if Nat.beq b2 189 then some (s% "⩽", Nat.add pos 3, rest2)
    else if Nat.beq b2 190 then some (s% "⩾", Nat.add pos 3, rest2)
    else none
  else
    none

/-- Maximal-munch matcher for standard Lean 4 + Mathlib multi-byte UTF-8 tokens. -/
def matchMathlibUtf8TokenBytes (pos : Nat) (b0 : Nat) (rest0 : Sym) : Option (Sym × Nat × Sym) :=
  match rest0 with
  | .cons b1 rest1 =>
    if Nat.beq b0 194 then
      if Nat.beq b1 172 then some (s% "¬", Nat.add pos 2, rest1)
      else if Nat.beq b1 183 then some (s% "·", Nat.add pos 2, rest1)
      else if Nat.beq b1 177 then some (s% "±", Nat.add pos 2, rest1)
      else if Nat.beq b1 185 then some (s% "¹", Nat.add pos 2, rest1)
      else if Nat.beq b1 178 then some (s% "²", Nat.add pos 2, rest1)
      else if Nat.beq b1 179 then some (s% "³", Nat.add pos 2, rest1)
      else none
    else if Nat.beq b0 195 then
      if Nat.beq b1 151 then -- ×, ×', ×ˢ, ×ᶠ, ×ₘ, ×ₗ, ×ₐ
        match matchSymPrefix (s% "ˢ") rest1 with
        | some r => some (s% "×ˢ", Nat.add pos 4, r)
        | none =>
        match matchSymPrefix (s% "ᶠ") rest1 with
        | some r => some (s% "×ᶠ", Nat.add pos 5, r)
        | none =>
        match matchSymPrefix (s% "ₘ") rest1 with
        | some r => some (s% "×ₘ", Nat.add pos 5, r)
        | none =>
        match matchSymPrefix (s% "ₗ") rest1 with
        | some r => some (s% "×ₗ", Nat.add pos 5, r)
        | none =>
        match matchSymPrefix (s% "ₐ") rest1 with
        | some r => some (s% "×ₐ", Nat.add pos 5, r)
        | none =>
          match rest1 with
          | .cons 39 r2 => some (s% "×'", Nat.add pos 3, r2)
          | _ => some (s% "×", Nat.add pos 2, rest1)
      else if Nat.beq b1 183 then some (s% "÷", Nat.add pos 2, rest1)
      else none
    else if Nat.beq b0 203 then
      if Nat.beq b1 163 then some (s% "ˣ", Nat.add pos 2, rest1)
      else if Nat.beq b1 162 then some (s% "ˢ", Nat.add pos 2, rest1)
      else none
    else if Nat.beq b0 206 then
      if Nat.beq b1 187 then
        match rest1 with
        | .cons 95 r2 => if notFollowedByIdChar r2 then some (s% "λ_", Nat.add pos 3, r2) else some (s% "λ", Nat.add pos 2, rest1)
        | _ => some (s% "λ", Nat.add pos 2, rest1)
      else if Nat.beq b1 160 then some (s% "Π", Nat.add pos 2, rest1)
      else if Nat.beq b1 163 then
        match rest1 with
        | .cons 39 r2 => some (s% "Σ'", Nat.add pos 3, r2)
        | _ => some (s% "Σ", Nat.add pos 2, rest1)
      else none
    else if Nat.beq b0 225 then
      match rest1 with
      | .cons b2 rest2 =>
        if Nat.beq b1 151 && Nat.beq b2 174 then some (s% "ᗮ", Nat.add pos 3, rest2)
        else if Nat.beq b1 181 then
          if Nat.beq b2 144 then -- ᵐᵒᵖ, ᵐ
            match matchSymPrefix (s% "ᵒᵖ") rest2 with
            | some r => some (s% "ᵐᵒᵖ", Nat.add pos 9, r)
            | none => some (s% "ᵐ", Nat.add pos 3, rest2)
          else if Nat.beq b2 146 then -- ᵒᵖ, ᵒ
            match matchSymPrefix (s% "ᵖ") rest2 with
            | some r => some (s% "ᵒᵖ", Nat.add pos 6, r)
            | none => some (s% "ᵒ", Nat.add pos 3, rest2)
          else if Nat.beq b2 131 then -- ᵃᵒᵖ, ᵃ
            match matchSymPrefix (s% "ᵒᵖ") rest2 with
            | some r => some (s% "ᵃᵒᵖ", Nat.add pos 9, r)
            | none => some (s% "ᵃ", Nat.add pos 3, rest2)
          else if Nat.beq b2 150 then some (s% "ᵖ", Nat.add pos 3, rest2)
          else if Nat.beq b2 136 then some (s% "ᵈ", Nat.add pos 3, rest2)
          else if Nat.beq b2 135 then some (s% "ᵇ", Nat.add pos 3, rest2)
          else if Nat.beq b2 165 then -- ᵥ•
            match matchSymPrefix (s% "•") rest2 with
            | some r => some (s% "ᵥ•", Nat.add pos 6, r)
            | none => none
          else none
        else if Nat.beq b1 182 then
          if Nat.beq b2 156 then some (s% "ᶜ", Nat.add pos 3, rest2)
          else if Nat.beq b2 160 then some (s% "ᶠ", Nat.add pos 3, rest2)
          else none
        else none
      | .nil => none
    else if Nat.beq b0 226 then
      match rest1 with
      | .cons b2 rest2 =>
        if Nat.ble b1 139 then matchMathlibUtf8E2Lo pos b1 b2 rest2
        else matchMathlibUtf8E2Hi pos b1 b2 rest2
      | .nil => none
    else none
  | .nil => none

/-! ## 3. Seeded Lean 4 + Mathlib Infix / Prefix / Postfix / Parameterized Operator Tables -/

/-- Helper to build an `appTerm`-lowering `OperatorSpec` cleanly. -/
@[inline] def mkAppOp (symbol : Sym) (fixity : FixityKind) (prec : Nat) (fn : FName) : OperatorSpec :=
  { symbol, kind := SyntaxKindF.appTerm, fixity, prec, targetFn := some fn }

/-- O(1) first-byte-dispatched lookup for seeded Lean 4 + Mathlib Unicode & ASCII infix operators
    beyond the 28 core builtin operators in `FastTables.lookupDefaultInfixOpCore`. -/
def lookupMathlibInfixOp? (sym : Sym) (minPrec : Nat) : Option OperatorSpec :=
  let hit? : Option OperatorSpec :=
    match sym with
    | .cons b0 rest =>
      if Nat.beq b0 226 then -- 3-byte UTF-8 Mathlib operators
        match rest with
        | .cons b1 (.cons b2 tail) =>
          if Nat.beq b1 136 then
            if Nat.beq b2 136 && Sym.isEmpty tail then some (mkAppOp sym .infixn 50 (fn% "Membership.mem")) -- ∈
            else if Nat.beq b2 137 && Sym.isEmpty tail then some (mkAppOp sym .infixn 50 (fn% "NotMem")) -- ∉
            else if Nat.beq b2 139 && Sym.isEmpty tail then some (mkAppOp sym .infixn 50 (fn% "Membership.mem")) -- ∋
            else if Nat.beq b2 169 && Sym.isEmpty tail then some (mkAppOp sym .infixl 70 (fn% "Inter.inter")) -- ∩
            else if Nat.beq b2 170 && Sym.isEmpty tail then some (mkAppOp sym .infixl 65 (fn% "Union.union")) -- ∪
            else if Nat.beq b2 152 then -- ∘, ∘ₗ, ∘ₐ, ∘L, ∘SL, ∘ₘ
              if Sym.isEmpty tail then
                some { symbol := s% "∘", kind := SyntaxKindF.binOpTerm, fixity := .infixr, prec := 90, targetFn := some (fn% "Function.comp") }
              else some (mkAppOp sym .infixr 90 (fn% "Function.comp"))
            else if Nat.beq b2 163 && Sym.isEmpty tail then some (mkAppOp sym .infixn 50 (fn% "Dvd.dvd")) -- ∣
            else if Nat.beq b2 164 && Sym.isEmpty tail then some (mkAppOp sym .infixn 50 (fn% "NotDvd")) -- ∤
            else if Nat.beq b2 165 && Sym.isEmpty tail then some (mkAppOp sym .infixn 50 (fn% "Parallel")) -- ∥
            else if Nat.beq b2 166 && Sym.isEmpty tail then some (mkAppOp sym .infixn 50 (fn% "NotParallel")) -- ∦
            else if Nat.beq b2 150 && Sym.isEmpty tail then some (mkAppOp sym .infixl 70 (fn% "SDiff.sdiff")) -- ∖
            else if Nat.beq b2 151 && Sym.isEmpty tail then some (mkAppOp sym .infixl 70 (fn% "HMul.hMul")) -- ∗
            else if Nat.beq b2 153 && Sym.isEmpty tail then some (mkAppOp sym .infixl 70 (fn% "HMul.hMul")) -- ∙
            else if Nat.beq b2 134 && Sym.isEmpty tail then some (mkAppOp sym .infixl 100 (fn% "symmDiff")) -- ∆
            else if Nat.beq b2 147 && Sym.isEmpty tail then some (mkAppOp sym .infixl 65 (fn% "HSub.hSub")) -- ∓
            else if Nat.beq b2 188 && Sym.isEmpty tail then some (mkAppOp sym .infixn 50 (fn% "HasEquiv.Equiv")) -- ∼
            else none
          else if Nat.beq b1 138 then
            if Nat.beq b2 134 && Sym.isEmpty tail then some (mkAppOp sym .infixn 50 (fn% "HasSubset.Subset")) -- ⊆
            else if Nat.beq b2 130 && Sym.isEmpty tail then some (mkAppOp sym .infixn 50 (fn% "HasSSubset.SSubset")) -- ⊂
            else if Nat.beq b2 135 && Sym.isEmpty tail then some (mkAppOp sym .infixn 50 (fn% "HasSubset.Subset")) -- ⊇
            else if Nat.beq b2 131 && Sym.isEmpty tail then some (mkAppOp sym .infixn 50 (fn% "HasSSubset.SSubset")) -- ⊃
            else if Nat.beq b2 138 && Sym.isEmpty tail then some (mkAppOp sym .infixn 50 (fn% "HasSSubset.SSubset")) -- ⊊
            else if Nat.beq b2 139 && Sym.isEmpty tail then some (mkAppOp sym .infixn 50 (fn% "HasSSubset.SSubset")) -- ⊋
            else if Nat.beq b2 142 && Sym.isEmpty tail then some (mkAppOp sym .infixl 65 (fn% "Sum")) -- ⊎
            else if Nat.beq b2 143 && Sym.isEmpty tail then some (mkAppOp sym .infixn 50 (fn% "LT.lt")) -- ⊏
            else if Nat.beq b2 144 && Sym.isEmpty tail then some (mkAppOp sym .infixn 50 (fn% "GT.gt")) -- ⊐
            else if Nat.beq b2 145 && Sym.isEmpty tail then some (mkAppOp sym .infixn 50 (fn% "LE.le")) -- ⊑
            else if Nat.beq b2 146 && Sym.isEmpty tail then some (mkAppOp sym .infixn 50 (fn% "GE.ge")) -- ⊒
            else if Nat.beq b2 147 && Sym.isEmpty tail then some (mkAppOp sym .infixl 69 (fn% "Min.min")) -- ⊓
            else if Nat.beq b2 148 && Sym.isEmpty tail then some (mkAppOp sym .infixl 68 (fn% "Max.max")) -- ⊔
            else if Nat.beq b2 149 then some (mkAppOp sym .infixr 30 (fn% "Sum")) -- ⊕, ⊕ₗ
            else if Nat.beq b2 150 && Sym.isEmpty tail then some (mkAppOp sym .infixl 65 (fn% "HSub.hSub")) -- ⊖
            else if Nat.beq b2 151 then some (mkAppOp sym .infixl 70 (fn% "TensorProduct")) -- ⊗, ⊗ₗ, ⊗ₐ
            else if Nat.beq b2 152 && Sym.isEmpty tail then some (mkAppOp sym .infixl 70 (fn% "HDiv.hDiv")) -- ⊘
            else if Nat.beq b2 153 && Sym.isEmpty tail then some (mkAppOp sym .infixl 70 (fn% "HMul.hMul")) -- ⊙
            else if Nat.beq b2 162 && Sym.isEmpty tail then some (mkAppOp sym .infixn 50 (fn% "Entails")) -- ⊢
            else if Nat.beq b2 163 && Sym.isEmpty tail then some (mkAppOp sym .infixn 50 (fn% "Adjunction")) -- ⊣
            else if Nat.beq b2 168 && Sym.isEmpty tail then some (mkAppOp sym .infixn 50 (fn% "Models")) -- ⊨
            else none
          else if Nat.beq b1 134 then
            if Nat.beq b2 146 && !Sym.isEmpty tail then -- →+, →*, →ₗ, →ₐ, →o, →m, →ₜ, →ᵇ, ...
              some (mkAppOp sym .infixr 25 (fn% "FunLike"))
            else if Nat.beq b2 170 then -- ↪, ↪o, ↪ₜ, ...
              some (mkAppOp sym .infixr 25 (fn% "Function.Embedding"))
            else none
          else if Nat.beq b1 137 then
            if Nat.beq b2 131 then some (mkAppOp sym .infixr 25 (fn% "Equiv")) -- ≃, ≃*, ≃+, ≃ₗ, ...
            else if Nat.beq b2 133 && Sym.isEmpty tail then some (mkAppOp sym .infixn 25 (fn% "CategoryTheory.Iso")) -- ≅
            else if Nat.beq b2 136 && Sym.isEmpty tail then some (mkAppOp sym .infixn 50 (fn% "HasEquiv.Equiv")) -- ≈
            else if Nat.beq b2 141 && Sym.isEmpty tail then some (mkAppOp sym .infixn 50 (fn% "HEq")) -- ≍
            else if Nat.beq b2 161 && Sym.isEmpty tail then some (mkAppOp sym .infixn 50 (fn% "Eq")) -- ≡
            else if Nat.beq b2 162 && Sym.isEmpty tail then some (mkAppOp sym .infixn 50 (fn% "Ne")) -- ≢
            else if Nat.beq b2 164 && !Sym.isEmpty tail then some (mkAppOp sym .infixn 50 (fn% "Filter.EventuallyLE")) -- ≤ᶠ, ≤ᵐ
            else if Nat.beq b2 165 && !Sym.isEmpty tail then some (mkAppOp sym .infixn 50 (fn% "Filter.EventuallyLE")) -- ≥ᶠ, ≥ᵐ
            else if Nat.beq b2 170 then -- ≪≫, ≪
              if Sym.isEmpty tail then some (mkAppOp sym .infixn 50 (fn% "MeasureTheory.Measure.AbsolutelyContinuous"))
              else some (mkAppOp sym .infixr 80 (fn% "CategoryTheory.Iso.trans"))
            else if Nat.beq b2 171 && Sym.isEmpty tail then some (mkAppOp sym .infixr 80 (fn% "CategoryTheory.CategoryStruct.comp")) -- ≫
            else if Nat.beq b2 178 && Sym.isEmpty tail then some (mkAppOp sym .infixn 50 (fn% "LE.le")) -- ≲
            else if Nat.beq b2 179 && Sym.isEmpty tail then some (mkAppOp sym .infixn 50 (fn% "GE.ge")) -- ≳
            else if Nat.beq b2 186 && Sym.isEmpty tail then some (mkAppOp sym .infixn 50 (fn% "LT.lt")) -- ≺
            else if Nat.beq b2 187 && Sym.isEmpty tail then some (mkAppOp sym .infixn 50 (fn% "GT.gt")) -- ≻
            else if Nat.beq b2 188 && Sym.isEmpty tail then some (mkAppOp sym .infixn 50 (fn% "LE.le")) -- ≼
            else if Nat.beq b2 189 && Sym.isEmpty tail then some (mkAppOp sym .infixn 50 (fn% "GE.ge")) -- ≽
            else if Nat.beq b2 128 && Sym.isEmpty tail then some (mkAppOp sym .infixr 70 (fn% "Wreath")) -- ≀
            else none
          else if Nat.beq b1 128 then
            if Nat.beq b2 162 then some (mkAppOp sym .infixr 73 (fn% "HSMul.hSMul")) -- •, •ℕ, •ℤ
            else none
          else if Nat.beq b1 129 then
            if Nat.beq b2 187 && Sym.beq tail (s% "¹'") then some (mkAppOp sym .infixr 80 (fn% "Set.preimage")) -- ⁻¹'
            else none
          else if Nat.beq b1 135 then
            if Nat.beq b2 146 && Sym.isEmpty tail then some (mkAppOp sym .infixr 25 (fn% "Imp")) -- ⇒
            else if Nat.beq b2 148 && Sym.isEmpty tail then some (mkAppOp sym .infixr 20 (fn% "Iff")) -- ⇔
            else none
          else if Nat.beq b1 139 then
            if Nat.beq b2 153 && Sym.isEmpty tail then some (mkAppOp sym .infixr 80 (fn% "CategoryTheory.Functor.comp")) -- ⋙
            else if Nat.beq b2 152 && Sym.isEmpty tail then some (mkAppOp sym .infixl 80 (fn% "CategoryTheory.Functor.comp")) -- ⋘
            else if Nat.beq b2 132 && Sym.isEmpty tail then some (mkAppOp sym .infixl 70 (fn% "Diamond")) -- ⋄
            else if Nat.beq b2 133 && Sym.isEmpty tail then some (mkAppOp sym .infixl 70 (fn% "HMul.hMul")) -- ⋅
            else if Nat.beq b2 134 && Sym.isEmpty tail then some (mkAppOp sym .infixl 70 (fn% "Star")) -- ⋆
            else if Nat.beq b2 136 && Sym.isEmpty tail then some (mkAppOp sym .infixl 70 (fn% "Join")) -- ⋈
            else none
          else if Nat.beq b1 150 then
            if Nat.beq b2 184 && Sym.isEmpty tail then some (mkAppOp sym .infixr 75 (fn% "Eq.ndrec")) -- ▸
            else if Nat.beq b2 185 && Sym.isEmpty tail then some (mkAppOp sym .infixl 70 (fn% "TriangleR")) -- ▹
            else if Nat.beq b2 183 && Sym.isEmpty tail then some (mkAppOp sym .infixl 70 (fn% "TriangleR")) -- ▷
            else none
          else if Nat.beq b1 151 then
            if Nat.beq b2 129 && Sym.isEmpty tail then some (mkAppOp sym .infixl 70 (fn% "TriangleL")) -- ◁
            else none
          else if Nat.beq b1 159 then
            if Nat.beq b2 182 && Sym.isEmpty tail then some (mkAppOp sym .infixr 10 (fn% "Quiver.Hom")) -- ⟶
            else if Nat.beq b2 181 && Sym.isEmpty tail then some (mkAppOp sym .infixr 10 (fn% "Quiver.Hom")) -- ⟵
            else if Nat.beq b2 183 && Sym.isEmpty tail then some (mkAppOp sym .infixr 10 (fn% "Iff")) -- ⟷
            else if Nat.beq b2 185 && Sym.isEmpty tail then some (mkAppOp sym .infixr 25 (fn% "Imp")) -- ⟹
            else if Nat.beq b2 186 && Sym.isEmpty tail then some (mkAppOp sym .infixr 20 (fn% "Iff")) -- ⟺
            else if Nat.beq b2 188 && Sym.isEmpty tail then some (mkAppOp sym .infixr 25 (fn% "MapsTo")) -- ⟼
            else if Nat.beq b2 130 && Sym.isEmpty tail then some (mkAppOp sym .infixn 50 (fn% "Orthogonal")) -- ⟂
            else none
          else if Nat.beq b1 165 then
            if Nat.beq b2 164 && Sym.isEmpty tail then some (mkAppOp sym .infixr 26 (fn% "CategoryTheory.Functor")) -- ⥤
            else none
          else if Nat.beq b1 167 then
            if Nat.beq b2 184 && Sym.isEmpty tail then some (mkAppOp sym .infixl 35 (fn% "HasQuotient.Quotient")) -- ⧸
            else if Nat.beq b2 186 && Sym.isEmpty tail then some (mkAppOp sym .infixl 65 (fn% "HAppend.hAppend")) -- ⧺
            else none
          else if Nat.beq b1 168 then
            if Nat.beq b2 159 && Sym.isEmpty tail then some (mkAppOp sym .infixr 80 (fn% "CategoryTheory.CategoryStruct.comp")) -- ⨟
            else if Nat.beq b2 191 && Sym.isEmpty tail then some (mkAppOp sym .infixl 65 (fn% "CategoryTheory.Limits.coprod")) -- ⨿
            else none
          else if Nat.beq b1 169 then
            if Nat.beq b2 189 && Sym.isEmpty tail then some (mkAppOp sym .infixn 50 (fn% "LE.le")) -- ⩽
            else if Nat.beq b2 190 && Sym.isEmpty tail then some (mkAppOp sym .infixn 50 (fn% "GE.ge")) -- ⩾
            else none
          else none
        | _ => none
      else if Nat.beq b0 195 then -- ×, ×ˢ, ×ᶠ, ×ₘ, ×ₗ, ×ₐ, ÷
        match rest with
        | .cons 151 tail =>
          if Sym.isEmpty tail then
            some { symbol := s% "×", kind := SyntaxKindF.binOpTerm, fixity := .infixr, prec := 35, targetFn := some (fn% "Prod") }
          else
            some (mkAppOp sym .infixr 72 (fn% "Set.prod"))
        | .cons 183 .nil => some (mkAppOp sym .infixl 70 (fn% "HDiv.hDiv")) -- ÷
        | _ => none
      else if Nat.beq b0 194 then
        if Sym.beq rest (.cons 177 .nil) then some (mkAppOp sym .infixl 65 (fn% "PlusMinus")) -- ±
        else none
      else if Nat.beq b0 225 then
        if Sym.beq sym (s% "ᵥ•") then some (mkAppOp sym .infixr 73 (fn% "HSMul.hSMul"))
        else none
      else if Nat.beq b0 60 then -- <|, <|>, <$>, <*>, <*, <$, <<<, <<, <=>, <==
        if Sym.beq rest (s% "|>") then
          some { symbol := s% "<|>", kind := SyntaxKindF.binOpTerm, fixity := .infixr, prec := 2, targetFn := some (fn% "HOrElse.hOrElse") }
        else if Sym.beq rest (s% "$>") then
          some { symbol := s% "<$>", kind := SyntaxKindF.binOpTerm, fixity := .infixr, prec := 100, targetFn := some (fn% "Functor.map") }
        else if Sym.beq rest (s% "*>") then
          some { symbol := s% "<*>", kind := SyntaxKindF.binOpTerm, fixity := .infixl, prec := 60, targetFn := some (fn% "Seq.seq") }
        else if Sym.beq rest (s% "*") then some (mkAppOp sym .infixl 60 (fn% "SeqLeft.seqLeft"))
        else if Sym.beq rest (s% "$") then some (mkAppOp sym .infixr 100 (fn% "Functor.mapConst"))
        else if Sym.beq rest (s% "<<") then some (mkAppOp sym .infixl 75 (fn% "HShiftLeft.hShiftLeft"))
        else if Sym.beq rest (s% "<") then some (mkAppOp sym .infixn 50 (fn% "LT.lt"))
        else if Sym.beq rest (s% "=>") then some (mkAppOp sym .infixr 20 (fn% "Iff"))
        else if Sym.beq rest (s% "==") then some (mkAppOp sym .infixr 25 (fn% "Imp"))
        else if Sym.beq rest (s% "=<") then some (mkAppOp sym .infixr 55 (fn% "Bind.kleisliLeft"))
        else if Sym.beq rest (s% "+") then some (mkAppOp sym .infixn 50 (fn% "List.Sublist"))
        else if Sym.beq rest (s% "+~") then some (mkAppOp sym .infixn 50 (fn% "List.Subperm"))
        else if Sym.beq rest (s% "+:") then some (mkAppOp sym .infixn 50 (fn% "List.IsPrefix"))
        else if Sym.beq rest (s% ":+") then some (mkAppOp sym .infixn 50 (fn% "List.IsSuffix"))
        else if Sym.beq rest (s% ":+:") then some (mkAppOp sym .infixn 50 (fn% "List.IsInfix"))
        else if Sym.beq rest (s% "•") then some (mkAppOp sym .infixr 73 (fn% "HSMul.hSMul"))
        else if Sym.beq rest (s% "ᶠ") then some (mkAppOp sym .infixn 50 (fn% "Filter.EventuallyLT"))
        else none
      else if Nat.beq b0 36 then -- $>
        if Sym.beq rest (s% ">") then some (mkAppOp sym .infixl 100 (fn% "Functor.mapConst")) else none
      else if Nat.beq b0 62 then -- >>, >>=, >>>, >=>, >ᶠ
        if Sym.beq rest (s% ">") then
          some { symbol := s% ">>", kind := SyntaxKindF.binOpTerm, fixity := .infixl, prec := 60, targetFn := some (fn% "HAndThen.hAndThen") }
        else if Sym.beq rest (s% ">=") then
          some { symbol := s% ">>=", kind := SyntaxKindF.binOpTerm, fixity := .infixl, prec := 55, targetFn := some (fn% "Bind.bind") }
        else if Sym.beq rest (s% "=>") then
          some (mkAppOp sym .infixr 55 (fn% "Bind.kleisliRight"))
        else if Sym.beq rest (s% ">>") then some (mkAppOp sym .infixl 75 (fn% "HShiftRight.hShiftRight"))
        else if Sym.beq rest (s% "ᶠ") then some (mkAppOp sym .infixn 50 (fn% "Filter.EventuallyLT"))
        else none
      else if Nat.beq b0 42 then -- *>, **
        if Sym.beq rest (s% ">") then some (mkAppOp sym .infixl 60 (fn% "SeqRight.seqRight"))
        else if Sym.beq rest (s% "*") then some (mkAppOp sym .infixr 80 (fn% "HPow.hPow"))
        else none
      else if Nat.beq b0 61 then -- =<<, ==>, =ᶠ, =ᵐ
        if Sym.beq rest (s% "<<") then some (mkAppOp sym .infixr 55 (fn% "Bind.bind"))
        else if Sym.beq rest (s% "=>") then some (mkAppOp sym .infixr 25 (fn% "Imp"))
        else if Sym.beq rest (s% "ᶠ") then some (mkAppOp sym .infixn 50 (fn% "Filter.EventuallyEq"))
        else if Sym.beq rest (s% "ᵐ") then some (mkAppOp sym .infixn 50 (fn% "MeasureTheory.AEEqFun"))
        else none
      else if Nat.beq b0 38 then -- &&&
        if Sym.beq rest (s% "&&") then some (mkAppOp sym .infixl 60 (fn% "HAnd.hAnd")) else none
      else if Nat.beq b0 124 then -- |||
        if Sym.beq rest (s% "||") then some (mkAppOp sym .infixl 50 (fn% "HOr.hOr")) else none
      else if Nat.beq b0 94 then -- ^^^
        if Sym.beq rest (s% "^^") then some (mkAppOp sym .infixl 55 (fn% "HXor.hXor")) else none
      else if Nat.beq b0 92 then -- \ (Set.diff)
        if Sym.isEmpty rest then some (mkAppOp sym .infixl 70 (fn% "SDiff.sdiff")) else none
      else if Nat.beq b0 39 then -- '' (Set.image)
        if Sym.beq rest (s% "'") then some (mkAppOp sym .infixr 80 (fn% "Set.image")) else none
      else if Nat.beq b0 43 then -- +ᵥ
        if Sym.beq rest (s% "ᵥ") then some (mkAppOp sym .infixr 65 (fn% "HVAdd.hVAdd")) else none
      else if Nat.beq b0 45 then -- -ᵥ
        if Sym.beq rest (s% "ᵥ") then some (mkAppOp sym .infixl 65 (fn% "HVSub.hVSub")) else none
      else if Nat.beq b0 126 then -- ~>
        if Sym.beq rest (s% ">") then some (mkAppOp sym .infixr 25 (fn% "Hom")) else none
      else none
    | .nil => none
  match hit? with
  | some op => if Nat.ble minPrec op.prec then some op else none
  | none => none

/-- O(1) lookup for seeded Lean 4 + Mathlib prefix operators (`↑`, `⇑`, `↥`, `↿`, `↾`, `↓`, `⅟`, `√`, `∂`, `#`, `~~~`, `~`, `⋆`, `±`). -/
def lookupMathlibPrefixOp? (sym : Sym) : Option OperatorSpec :=
  match sym with
  | .cons b0 rest =>
    if Nat.beq b0 226 then
      match rest with
      | .cons 134 (.cons b2 .nil) =>
        if Nat.beq b2 145 then some (mkAppOp sym .prefixOp 1024 (fn% "Coe.coe")) -- ↑
        else if Nat.beq b2 147 then some (mkAppOp sym .prefixOp 1024 (fn% "PLift.down")) -- ↓
        else if Nat.beq b2 165 then some (mkAppOp sym .prefixOp 1024 (fn% "CoeSort.coe")) -- ↥
        else if Nat.beq b2 190 then some (mkAppOp sym .prefixOp 1024 (fn% "Set.restrict")) -- ↾
        else if Nat.beq b2 191 then some (mkAppOp sym .prefixOp 1024 (fn% "Function.uncurry")) -- ↿
        else none
      | .cons 135 (.cons 145 .nil) => some (mkAppOp sym .prefixOp 1024 (fn% "DFunLike.coe")) -- ⇑
      | .cons 133 (.cons 159 .nil) => some (mkAppOp sym .prefixOp 1024 (fn% "invOf")) -- ⅟
      | .cons 136 (.cons b2 tail) =>
        if Nat.beq b2 154 && Sym.isEmpty tail then some (mkAppOp sym .prefixOp 1024 (fn% "Real.sqrt")) -- √
        else if Nat.beq b2 130 && Sym.isEmpty tail then some (mkAppOp sym .prefixOp 1024 (fn% "deriv")) -- ∂
        else if (Nat.beq b2 143 || Nat.beq b2 144) && Sym.beq tail (s% "ᶜ") then
          some (mkAppOp sym .prefixOp 1024 (fn% "CategoryTheory.Limits.piObj")) -- ∏ᶜ, ∐ᶜ
        else none
      | .cons 139 (.cons 134 .nil) => some (mkAppOp sym .prefixOp 1024 (fn% "star")) -- ⋆
      | _ => none
    else if Nat.beq b0 35 && Sym.isEmpty rest then -- # (Cardinal.mk)
      some (mkAppOp sym .prefixOp 1024 (fn% "Cardinal.mk"))
    else if Nat.beq b0 126 then -- ~, ~~~
      if Sym.isEmpty rest || Sym.beq rest (s% "~~") then
        some (mkAppOp sym .prefixOp 1024 (fn% "Complement.complement"))
      else none
    else if Nat.beq b0 194 && Sym.beq rest (.cons 177 .nil) then -- ±
      some (mkAppOp sym .prefixOp 1024 (fn% "PlusMinus"))
    else none
  | .nil => none

/-- O(1) lookup for seeded Lean 4 + Mathlib postfix operators (`⁻¹`, `ᶜ`, `ˣ`, `ᵒᵖ`, `ᵐᵒᵖ`, `ᵃᵒᵖ`, `⁺`, `⁻`, `†`, `♯`, `♭`, `₊`, `₋`, `′`, `″`, `¹`, `²`, `³`, `ᵐ`, `ᵈ`, `ᵒ`, `ᵖ`, `ᵃ`, `ᶠ`, `ˢ`). -/
def lookupMathlibPostfixOp? (sym : Sym) (minPrec : Nat) : Option OperatorSpec :=
  if !Nat.ble minPrec 1024 then none
  else
    match sym with
    | .cons b0 rest =>
      if Nat.beq b0 226 then
        match rest with
        | .cons 129 (.cons 187 tail) =>
          if Sym.beq tail (s% "¹") then some (mkAppOp sym .postfixOp 1024 (fn% "Inv.inv")) -- ⁻¹
          else if Sym.isEmpty tail then some (mkAppOp sym .postfixOp 1024 (fn% "NegPart.negPart")) -- ⁻
          else none
        | .cons 129 (.cons 186 .nil) => some (mkAppOp sym .postfixOp 1024 (fn% "PosPart.posPart")) -- ⁺
        | .cons 128 (.cons b2 .nil) =>
          if Nat.beq b2 160 then some (mkAppOp sym .postfixOp 1024 (fn% "star")) -- †
          else if Nat.beq b2 178 || Nat.beq b2 179 then some (mkAppOp sym .postfixOp 1024 (fn% "deriv")) -- ′, ″
          else none
        | .cons 130 (.cons b2 .nil) =>
          if Nat.beq b2 138 || Nat.beq b2 139 then some (mkAppOp sym .postfixOp 1024 (fn% "Part")) -- ₊, ₋
          else none
        | .cons 153 (.cons b2 .nil) =>
          if Nat.beq b2 175 || Nat.beq b2 173 then some (mkAppOp sym .postfixOp 1024 (fn% "Equiv.sharp")) -- ♯, ♭
          else none
        | _ => none
      else if Nat.beq b0 225 then -- ᶜ, ᵒᵖ, ᵐᵒᵖ, ᵃᵒᵖ, ᵐ, ᵈ, ᵒ, ᵖ, ᵃ, ᶠ, ᗮ
        some (mkAppOp sym .postfixOp 1024 (fn% "PostfixOp"))
      else if Nat.beq b0 203 then -- ˣ, ˢ
        if Sym.beq rest (.cons 163 .nil) then some (mkAppOp sym .postfixOp 1024 (fn% "Units"))
        else if Sym.beq rest (.cons 162 .nil) then some (mkAppOp sym .postfixOp 1024 (fn% "Set"))
        else none
      else if Nat.beq b0 194 then -- ¹, ², ³
        match rest with
        | .cons b1 .nil =>
          if Nat.beq b1 185 || Nat.beq b1 178 || Nat.beq b1 179 then
            some (mkAppOp sym .postfixOp 1024 (fn% "HPow.hPow"))
          else none
        | _ => none
      else if Nat.beq b0 33 && Sym.isEmpty rest then -- `!` factorial postfix (`n !`)
        some (mkAppOp sym .postfixOp 1024 (fn% "Nat.factorial"))
      else none
    | .nil => none

/-- True if `sym` is a parameterized Mathlib binary operator that accepts an optional `[param]`
    or `⁅param⁆` bracket right after the operator symbol (e.g. `→ₗ[R]`, `→ₗ⁅R⁆`, `→ₚ[R]`, `→ₐ[R]`, `→L[𝕜]`, `→SL[σ]`, `≃ₗ[R]`, `≃ₗ⁅R⁆`, `⊗[R]`, `⊗ₗ[R]`). -/
def isParameterizedMathlibOp (sym : Sym) : Bool :=
  Sym.beq sym (s% "→ₗ") || Sym.beq sym (s% "→ₗ.") || Sym.beq sym (s% "→ₗ⋆") || Sym.beq sym (s% "→ₐ") ||
  Sym.beq sym (s% "→ₚ") || Sym.beq sym (s% "→ₗᵢ") ||
  Sym.beq sym (s% "→L") || Sym.beq sym (s% "→SL") || Sym.beq sym (s% "→ₛₗ") || Sym.beq sym (s% "→ₛₗ.") ||
  Sym.beq sym (s% "→A") || Sym.beq sym (s% "→*") || Sym.beq sym (s% "→+") ||
  Sym.beq sym (s% "→") || Sym.beq sym (s% "≃ₗ") || Sym.beq sym (s% "≃ₗ⋆") ||
  Sym.beq sym (s% "≃ₐ") || Sym.beq sym (s% "≃ₚ") ||
  Sym.beq sym (s% "≃ₗᵢ") || Sym.beq sym (s% "≃L") || Sym.beq sym (s% "≃SL") ||
  Sym.beq sym (s% "≃ₛₗ") || Sym.beq sym (s% "≃") || Sym.beq sym (s% "⊗") ||
  Sym.beq sym (s% "⊗ₗ") || Sym.beq sym (s% "⊗ₐ") || Sym.beq sym (s% "⊕ₗ") ||
  Sym.beq sym (s% "↪ₗ") || Sym.beq sym (s% "↪ₐ") || Sym.beq sym (s% "↪L")

/-- True if `sym` is a Mathlib big-operator quantifier (`∑`, `∏`, `⋃`, `⋂`, `⨆`, `⨅`, `∫`, `∫⁻`, `∮`,
    `⨁`, `⨂`, `⨄`, `∐`, `⨍`, `⨏`, `∀ᶠ`, `∀ᵐ`, `∃ᶠ`, `∃ᵐ`, `∃!`, `∃ᵉ`, `Σ`, `Σ'`). -/
def isMathlibBigOp (sym : Sym) : Bool :=
  Sym.beq sym (s% "∑") || Sym.beq sym (s% "∏") || Sym.beq sym (s% "⋃") ||
  Sym.beq sym (s% "⋂") || Sym.beq sym (s% "⨆") || Sym.beq sym (s% "⨅") ||
  Sym.beq sym (s% "∫") || Sym.beq sym (s% "∫⁻") || Sym.beq sym (s% "∮") ||
  Sym.beq sym (s% "⨁") ||
  Sym.beq sym (s% "⨂") || Sym.beq sym (s% "⨄") || Sym.beq sym (s% "∐") ||
  Sym.beq sym (s% "⨍") || Sym.beq sym (s% "⨏") || Sym.beq sym (s% "∀ᶠ") ||
  Sym.beq sym (s% "∀ᵐ") || Sym.beq sym (s% "∃ᶠ") || Sym.beq sym (s% "∃ᵐ") ||
  Sym.beq sym (s% "∃!") || Sym.beq sym (s% "∃ᵉ") ||
  Sym.beq sym (s% "Σ") || Sym.beq sym (s% "Σ'")

/-- True if `sym` is a nullary Mathlib constant atom (`⊥`, `⊤`, `∅`, `∞`, `λ_`). -/
def isMathlibNullaryAtom (sym : Sym) : Bool :=
  Sym.beq sym (s% "⊥") || Sym.beq sym (s% "⊤") ||
  Sym.beq sym (s% "∅") || Sym.beq sym (s% "∞") || Sym.beq sym (s% "λ_")

/-- Map nullary Mathlib atom to its canonical constant name. -/
def mathlibNullaryTarget (sym : Sym) : FName :=
  if Sym.beq sym (s% "⊥") then fn% "Bot.bot"
  else if Sym.beq sym (s% "⊤") then fn% "Top.top"
  else if Sym.beq sym (s% "∅") then fn% "EmptyCollection.emptyCollection"
  else fn% "Top.top"

/-- True if `sym` is a Mathlib/Lean 4 non-ASCII token that can start a juxtaposition argument. -/
def isMathlibArgStartAtom (sym : Sym) : Bool :=
  isMathlibNullaryAtom sym ||
  isMathlibBigOp sym ||
  (lookupMathlibPrefixOp? sym).isSome ||
  Sym.beq sym (s% "‖") || Sym.beq sym (s% "⁅") || Sym.beq sym (s% "⟪") ||
  Sym.beq sym (s% "⟦") || Sym.beq sym (s% "‹") || Sym.beq sym (s% "⌈") ||
  Sym.beq sym (s% "⌊") || Sym.beq sym (s% "⦇") || Sym.beq sym (s% "⦉") ||
  Sym.beq sym (s% "#[") || Sym.beq sym (s% "..") || Sym.beq sym (s% "?") ||
  Sym.beq sym (s% "@&")

end Ix.Frontend.Parser

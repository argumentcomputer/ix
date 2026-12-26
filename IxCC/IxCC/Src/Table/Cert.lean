import IxCC.Src.Table.Validate

/-! # The unfolding table as certificate data

The table part of the compiler's certificate (`Cert.table`): the entries `Table.build` accepted, in
the form of the proposals they came from, without anything a check re-derives.
An `eqn` entry names its theorem but not its body, a `csimp` entry its
target and theorem but not the target's levels, a `case` entry nothing but
its key, and a recursor kind only the recursor.

`Table.ofCert` rebuilds the table from such a certificate on the recheck path
(style V): every entry is produced by the entry check that justifies it
(`checkPrim`, `checkWord`, `checkCsimp`, `checkEqn`, `checkCase`, `deriveRecKind`,
`checkLazy`, `checkInline`, the opaque-by-value allowlist), and the global
conditions of `Table.validate` are checked on the result (pinned identities,
`csimp` targets admissible and redirects acyclic, no sparse casesOn's `lazy`
row beside a `resolve` entry: `lazyResolveOk`). So it accepts exactly the
tables `Table.validate` accepts, up to the entries a check derives, and
never evaluates a check twice. A missing entry only degrades to the kernel
body; a wrong one is rejected with the constant it concerns.

Kernel style (D17): lists, `NatMap`s and structural recursion. -/

namespace IxCC.Src.Table

/-- A `resolve` entry as the certificate states it. -/
inductive Entry where
  | prim (op : PrimOp)
  | csimp (g thm : CId)
  | word (w : Width) (op : WordOp) (thm : CId)
  | array (op : ArrayOp) (thm : CId)
  | limb (op : LimbOp) (thm : CId)
  | eqn (thm : CId)
  | case
  deriving BEq, DecidableEq, Repr, Inhabited

/-- The table as certificate data, column by column. -/
structure TableCert where
  resolve : List (CId × Entry) := []
  /-- Recursors whose kind is derived. -/
  recKind : List CId := []
  lazy : List (CId × Nat) := []
  inline : List CId := []
  opaqueByValue : List CId := []
  /-- Phase 2.2 Tier-2 guess-and-verify entries (`guess f c θ [θc]`). -/
  guess : List (CId × GuessEntry) := []
  deriving BEq, DecidableEq, Repr, Inhabited

/-- The certificate form of a `resolve` entry. -/
def Entry.ofResolve : Resolve → Entry
  | .prim op => .prim op
  | .word w op thm => .word w op thm
  | .array op thm => .array op thm
  | .limb op thm => .limb op thm
  | .csimp g _ thm => .csimp g thm
  | .eqn thm _ => .eqn thm
  | .case _ => .case

/-- The certificate of a table (the producer's side). -/
def TableCert.ofTable (t : Table) : TableCert :=
  { resolve := t.resolve.toList.map fun (c, r) => (c, Entry.ofResolve r)
    recKind := t.recKind.toList.map (·.1)
    lazy := t.lazy.toList
    inline := t.inline.toList.map (·.1)
    opaqueByValue := t.opaqueByValue.toList.map (·.1)
    guess := t.guess.toList }

/-- Constants of a program of `size` constants, none named twice (`seen`
holds those passed). A loop. -/
def idsDistinct (size : Nat) : List CId → NatSet → Bool
  | [], _ => true
  | c :: rest, seen => decide (c < size) && !seen.contains c && idsDistinct size rest (seen.insert c)

/-- Each column names constants of the program, each at most once (as a
table built from maps does): so no column is longer than the program and no
entry's check runs twice. -/
def TableCert.keysOk (size : Nat) (t : TableCert) : Bool :=
  idsDistinct size (t.resolve.map (·.1)) .leaf && idsDistinct size t.recKind .leaf &&
    idsDistinct size (t.lazy.map (·.1)) .leaf && idsDistinct size t.inline .leaf &&
    idsDistinct size t.opaqueByValue .leaf && idsDistinct size (t.guess.map (·.1)) .leaf

/-- The entry a certificate line names, produced by its check. -/
def entryOf (cfg : Config) (p : Program) (f : CId) : Entry → Except String Resolve
  | .prim op => do checkPrim p f op cfg.prims; pure (.prim op)
  | .word w op thm => do checkWord cfg p f w op thm; pure (.word w op thm)
  | .array op thm => do checkArrayEntry (ArrayPins.forProgram p) p f op thm; pure (.array op thm)
  | .limb op thm => do checkLimb cfg p cfg.limbPins f op thm; pure (.limb op thm)
  | .csimp g thm => checkCsimp p f g thm
  | .eqn thm => checkEqn p f thm
  | .case => checkCase p f

/-- Cached `entryOf` threading a per-program `RefsCache` into `.eqn` and `.csimp` checks. -/
def entryOfC (cfg : Config) (p : Program) (cache : RefsCache) (f : CId) :
    Entry → Except String Resolve × RefsCache
  | .csimp g thm => checkCsimpC p cache f g thm
  | .eqn thm => checkEqnC p cache f thm
  | e => (entryOf cfg p f e, cache)

theorem entryOfC_eq (cfg : Config) (p : Program) (cache : RefsCache) (f : CId) (e : Entry)
    (hcache : RefsCacheOk p cache) :
    (entryOfC cfg p cache f e).1 = entryOf cfg p f e ∧
      RefsCacheOk p (entryOfC cfg p cache f e).2 := by
  cases e with
  | csimp g thm => exact checkCsimpC_eq p cache f g thm hcache
  | eqn thm => exact checkEqnC_eq p cache f thm hcache
  | prim _ | word _ _ _ | array _ _ | limb _ _ | case => exact ⟨rfl, hcache⟩

/-- Reference (uncached) `resolve` column walk (structural on the certificate's list). -/
def resolveOfCertSpec (cfg : Config) (p : Program) :
    List (CId × Entry) → NatMap Resolve → Except String (NatMap Resolve)
  | [], m => pure m
  | (f, e) :: rest, m =>
    match entryOf cfg p f e with
    | .ok r => resolveOfCertSpec cfg p rest (m.insert f r)
    | .error msg => .error s!"table entry of constant {f}: {msg}"

/-- Cached `resolve` column walk threading a per-program `RefsCache` (structural on the list). -/
def resolveOfCertC (cfg : Config) (p : Program) :
    RefsCache → List (CId × Entry) → NatMap Resolve → Except String (NatMap Resolve)
  | _, [], m => pure m
  | cache, (f, e) :: rest, m =>
    let (res, cache') := entryOfC cfg p cache f e
    match res with
    | .ok r => resolveOfCertC cfg p cache' rest (m.insert f r)
    | .error msg => .error s!"table entry of constant {f}: {msg}"

theorem resolveOfCertC_eq (cfg : Config) (p : Program) :
    ∀ (cache : RefsCache) (xs : List (CId × Entry)) (m : NatMap Resolve),
      RefsCacheOk p cache →
      resolveOfCertC cfg p cache xs m = resolveOfCertSpec cfg p xs m
  | _, [], _, _ => rfl
  | cache, (f, e) :: rest, m, hcache => by
    unfold resolveOfCertC resolveOfCertSpec
    have he := entryOfC_eq cfg p cache f e hcache
    generalize hpair : entryOfC cfg p cache f e = pair at he ⊢
    obtain ⟨res, cache'⟩ := pair
    dsimp only at he ⊢
    rw [he.1]
    cases entryOf cfg p f e with
    | error _ => rfl
    | ok r => exact resolveOfCertC_eq cfg p cache' rest (m.insert f r) he.2

/-- The `resolve` column (structural on the certificate's list, with a per-program `RefsCache`). -/
def resolveOfCert (cfg : Config) (p : Program) (xs : List (CId × Entry))
    (m : NatMap Resolve) : Except String (NatMap Resolve) :=
  resolveOfCertC cfg p (RefsCache.empty p) xs m

theorem resolveOfCert_eq_spec (cfg : Config) (p : Program) (xs : List (CId × Entry))
    (m : NatMap Resolve) :
    resolveOfCert cfg p xs m = resolveOfCertSpec cfg p xs m :=
  resolveOfCertC_eq cfg p (RefsCache.empty p) xs m (RefsCacheOk.empty p)

/-- The `recKind` column: each listed recursor's derived kind. -/
def recKindOfCert (p : Program) : List CId → NatMap RecKind → Except String (NatMap RecKind)
  | [], m => pure m
  | r :: rest, m =>
    match deriveRecKind p r with
    | some k => recKindOfCert p rest (m.insert r k)
    | none => .error s!"table entry of constant {r}: recKind: not a recursor"

/-- Check each listed constant and insert it (structural on the list). -/
def columnOfCert {α β : Type} (check : CId → α → Except String Unit) (val : α → β) :
    List (CId × α) → NatMap β → Except String (NatMap β)
  | [], m => pure m
  | (c, x) :: rest, m =>
    match check c x with
    | .ok () => columnOfCert check val rest (m.insert c (val x))
    | .error msg => .error s!"table entry of constant {c}: {msg}"

/-- Every `csimp` target of the rebuilt column is admissible and its
redirect chain acyclic (as `Table.validate` asks). -/
def csimpTargetsOk (p : Program) (resolve : NatMap Resolve) :
    List (CId × Resolve) → Except String Unit
  | [] => pure ()
  | (f, .csimp g _ _) :: rest =>
    if !((safeDefn? p g).isSome || (resolve.get? g).isSome) then
      .error s!"table entry of constant {f}: csimp: target not admissible"
    else if !csimpAcyclic resolve p.size f then
      .error s!"table entry of constant {f}: csimp: redirect cycle"
    else csimpTargetsOk p resolve rest
  | _ :: rest => csimpTargetsOk p resolve rest

/-- Rebuild the checked table of `p` from its certificate (the recheck
path, style V). Enforces `FE-3` (acyclic unconditional `.eqn` unfolding) and
`FE-6` (mandatory deterministic `Pinned.lazyPins` lazification). -/
def ofCert (cfg : Config) (p : Program) (c : TableCert) : Except String Table := do
  unless Pinned.knownOk p do throw "known: a pinned constant is misidentified"
  unless c.keysOk p.size do throw "a column names a constant outside the program, or one twice"
  let resolve ← resolveOfCert cfg p c.resolve .leaf
  csimpTargetsOk p resolve resolve.toList
  eqnTargetsAcyclic p resolve resolve.toList
  let recKind ← recKindOfCert p c.recKind .leaf
  let lazy ← columnOfCert (checkLazy p) id c.lazy .leaf
  lazyResolveOk p resolve c.lazy
  pinnedLazyRequired p lazy
  let inline ← columnOfCert (fun f (_ : Unit) => checkInline p f cfg.inlineCap) id
    (c.inline.map (·, ())) .leaf
  let opaqueByValue ← columnOfCert (validateOpaque p) id (c.opaqueByValue.map (·, ())) .leaf
  let guess ← columnOfCert (Guess.validateGuess p) id c.guess .leaf
  pure { resolve, recKind, lazy, inline, opaqueByValue, guess }

/-! ## Soundness of `ofCert` -/

private theorem natMap_get?_parts {α : Type} (m : NatMap α) (k : Nat) :
    m.get? k = if k == 0 then m.parts.1 else if k % 2 == 0 then m.parts.2.1.get? (k / 2)
      else m.parts.2.2.get? (k / 2) := by
  cases m with
  | leaf => simp [NatMap.get?, NatMap.parts]
  | node v z o => exact NatMap.get?_node_eq v z o k

private theorem natMap_get?_setF {α : Type} :
    ∀ (fuel : Nat) (m : NatMap α) (k : Nat) (x : Option α) (k' : Nat),
      k < fuel → (NatMap.setF fuel m k x).get? k' = if k' = k then x else m.get? k'
  | 0, _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, m, k, x, k', h => by
    rw [natMap_get?_parts m k', NatMap.setF_succ_eq]
    obtain ⟨v, z, o⟩ := m.parts
    dsimp only
    by_cases hk : k = 0
    · subst hk
      simp only [BEq.rfl, ↓reduceIte, NatMap.get?_node_eq]
      by_cases hk' : k' = 0 <;> simp [hk']
    · have hk0 : (k == 0) = false := by simpa using hk
      by_cases he : k % 2 = 0
      · have he' : (k % 2 == 0) = true := by simpa using he
        simp only [hk0, he', Bool.false_eq_true, ↓reduceIte, NatMap.get?_node_eq]
        rw [natMap_get?_setF fuel z (k / 2) x (k' / 2) (by omega)]
        by_cases hk' : k' = 0
        · simp [hk', Ne.symm hk]
        · by_cases he2 : k' % 2 = 0
          · have : (k' / 2 = k / 2) ↔ k' = k := by omega
            simp [hk', he2, this]
          · have : k' ≠ k := by omega
            simp [hk', he2, this]
      · have he' : (k % 2 == 0) = false := by simpa using he
        simp only [hk0, he', Bool.false_eq_true, ↓reduceIte, NatMap.get?_node_eq]
        rw [natMap_get?_setF fuel o (k / 2) x (k' / 2) (by omega)]
        by_cases hk' : k' = 0
        · simp [hk', Ne.symm hk]
        · by_cases he2 : k' % 2 = 0
          · have : k' ≠ k := by omega
            simp [hk', he2, this]
          · have : (k' / 2 = k / 2) ↔ k' = k := by omega
            simp [hk', he2, this]

private theorem natMap_get?_insert {α : Type} (m : NatMap α) (k : Nat) (x : α) (k' : Nat) :
    (m.insert k x).get? k' = if k' = k then some x else m.get? k' :=
  natMap_get?_setF (k + 1) m k (some x) k' (Nat.lt_succ_self k)

private theorem natMap_get?_insert_self {α : Type} (m : NatMap α) (k : Nat) (x : α) :
    (m.insert k x).get? k = some x := by
  simp [natMap_get?_insert]

private theorem resolveOfCertSpec_mem_ok {cfg : Config} {p : Program} :
    ∀ (entries : List (CId × Entry)) (m res : NatMap Resolve),
      resolveOfCertSpec cfg p entries m = .ok res →
      ∀ f e, (f, e) ∈ entries → ∃ r, entryOf cfg p f e = .ok r
  | [], _, _, _, _, _, hmem => by cases hmem
  | (f₀, e₀) :: rest, m, res, h, f, e, hmem => by
    unfold resolveOfCertSpec at h
    cases he : entryOf cfg p f₀ e₀ with
    | error _ => rw [he] at h; cases h
    | ok r₀ =>
      rw [he] at h
      dsimp only at h
      rcases List.mem_cons.1 hmem with hhead | htail
      · cases hhead
        exact ⟨r₀, he⟩
      · exact resolveOfCertSpec_mem_ok rest (m.insert f₀ r₀) res h f e htail

theorem resolveOfCert_mem_ok {cfg : Config} {p : Program}
    (entries : List (CId × Entry)) (m res : NatMap Resolve)
    (h : resolveOfCert cfg p entries m = .ok res) :
    ∀ f e, (f, e) ∈ entries → ∃ r, entryOf cfg p f e = .ok r := by
  rw [resolveOfCert_eq_spec] at h
  exact resolveOfCertSpec_mem_ok entries m res h

private theorem resolveOfCertSpec_get?_ok {cfg : Config} {p : Program} :
    ∀ (entries : List (CId × Entry)) (m res : NatMap Resolve),
      resolveOfCertSpec cfg p entries m = .ok res →
      ∀ c r, res.get? c = some r →
        m.get? c = some r ∨ ∃ e, (c, e) ∈ entries ∧ entryOf cfg p c e = .ok r
  | [], m, res, h, c, r, hget => by
    unfold resolveOfCertSpec at h
    cases h
    exact Or.inl hget
  | (f₀, e₀) :: rest, m, res, h, c, r, hget => by
    unfold resolveOfCertSpec at h
    cases he : entryOf cfg p f₀ e₀ with
    | error _ => rw [he] at h; cases h
    | ok r₀ =>
      rw [he] at h
      dsimp only at h
      rcases resolveOfCertSpec_get?_ok rest (m.insert f₀ r₀) res h c r hget with hm | ⟨e, hmem, he'⟩
      · rw [natMap_get?_insert] at hm
        by_cases hc : c = f₀
        · subst hc
          simp only [↓reduceIte, Option.some.injEq] at hm
          subst hm
          exact Or.inr ⟨e₀, List.mem_cons_self, he⟩
        · simp only [hc, ↓reduceIte] at hm
          exact Or.inl hm
      · exact Or.inr ⟨e, List.mem_cons_of_mem _ hmem, he'⟩

theorem resolveOfCert_get?_ok {cfg : Config} {p : Program}
    (entries : List (CId × Entry)) (m res : NatMap Resolve)
    (h : resolveOfCert cfg p entries m = .ok res) :
    ∀ c r, res.get? c = some r →
      m.get? c = some r ∨ ∃ e, (c, e) ∈ entries ∧ entryOf cfg p c e = .ok r := by
  rw [resolveOfCert_eq_spec] at h
  exact resolveOfCertSpec_get?_ok entries m res h

theorem recKindOfCert_preserves {p : Program} :
    ∀ (rs : List CId) (m res : NatMap RecKind) (c : CId) (rk : RecKind),
      recKindOfCert p rs m = .ok res →
      deriveRecKind p c = some rk →
      m.get? c = some rk →
      res.get? c = some rk
  | [], m, res, c, rk, h, _, hm => by
    unfold recKindOfCert at h
    cases h
    exact hm
  | r :: rest, m, res, c, rk, h, hder, hm => by
    unfold recKindOfCert at h
    cases hdr : deriveRecKind p r with
    | none => rw [hdr] at h; cases h
    | some k =>
      rw [hdr] at h
      dsimp only at h
      refine recKindOfCert_preserves rest (m.insert r k) res c rk h hder ?_
      rw [natMap_get?_insert]
      by_cases hc : c = r
      · subst hc
        rw [hder] at hdr
        cases hdr
        simp
      · simp [hc, hm]

theorem recKindOfCert_mem_ok {p : Program} :
    ∀ (rs : List CId) (m res : NatMap RecKind),
      recKindOfCert p rs m = .ok res →
      ∀ c ∈ rs, ∃ rk, deriveRecKind p c = some rk ∧ res.get? c = some rk
  | [], _, _, _, _, hmem => by cases hmem
  | r :: rest, m, res, h, c, hmem => by
    unfold recKindOfCert at h
    cases hdr : deriveRecKind p r with
    | none => rw [hdr] at h; cases h
    | some k =>
      rw [hdr] at h
      dsimp only at h
      rcases List.mem_cons.1 hmem with rfl | htail
      · refine ⟨k, hdr, recKindOfCert_preserves rest (m.insert c k) res c k h hdr ?_⟩
        exact natMap_get?_insert_self m c k
      · exact recKindOfCert_mem_ok rest (m.insert r k) res h c htail

theorem recKindOfCert_get?_ok {p : Program} :
    ∀ (rs : List CId) (m res : NatMap RecKind),
      recKindOfCert p rs m = .ok res →
      ∀ c rk, res.get? c = some rk →
        m.get? c = some rk ∨ (c ∈ rs ∧ deriveRecKind p c = some rk)
  | [], m, res, h, c, rk, hget => by
    unfold recKindOfCert at h
    cases h
    exact Or.inl hget
  | r :: rest, m, res, h, c, rk, hget => by
    unfold recKindOfCert at h
    cases hdr : deriveRecKind p r with
    | none => rw [hdr] at h; cases h
    | some k =>
      rw [hdr] at h
      dsimp only at h
      rcases recKindOfCert_get?_ok rest (m.insert r k) res h c rk hget with hm | ⟨hmem, hder⟩
      · rw [natMap_get?_insert] at hm
        by_cases hc : c = r
        · subst hc
          simp only [↓reduceIte, Option.some.injEq] at hm
          subst hm
          exact Or.inr ⟨List.mem_cons_self, hdr⟩
        · simp only [hc, ↓reduceIte] at hm
          exact Or.inl hm
      · exact Or.inr ⟨List.mem_cons_of_mem _ hmem, hder⟩

theorem columnOfCert_mem_ok {α β : Type} {check : CId → α → Except String Unit} {val : α → β} :
    ∀ (xs : List (CId × α)) (m res : NatMap β),
      columnOfCert check val xs m = .ok res →
      ∀ c x, (c, x) ∈ xs → check c x = .ok ()
  | [], _, _, _, _, _, hmem => by cases hmem
  | (c₀, x₀) :: rest, m, res, h, c, x, hmem => by
    unfold columnOfCert at h
    cases hc : check c₀ x₀ with
    | error _ => rw [hc] at h; cases h
    | ok u =>
      cases u
      rw [hc] at h
      dsimp only at h
      rcases List.mem_cons.1 hmem with hhead | htail
      · cases hhead
        exact hc
      · exact columnOfCert_mem_ok rest (m.insert c₀ (val x₀)) res h c x htail

theorem columnOfCert_get?_ok {α β : Type} {check : CId → α → Except String Unit} {val : α → β} :
    ∀ (xs : List (CId × α)) (m res : NatMap β),
      columnOfCert check val xs m = .ok res →
      ∀ c y, res.get? c = some y →
        m.get? c = some y ∨ ∃ x, (c, x) ∈ xs ∧ check c x = .ok () ∧ val x = y
  | [], m, res, h, c, y, hget => by
    unfold columnOfCert at h
    cases h
    exact Or.inl hget
  | (c₀, x₀) :: rest, m, res, h, c, y, hget => by
    unfold columnOfCert at h
    cases hc : check c₀ x₀ with
    | error _ => rw [hc] at h; cases h
    | ok u =>
      cases u
      rw [hc] at h
      dsimp only at h
      rcases columnOfCert_get?_ok rest (m.insert c₀ (val x₀)) res h c y hget with hm | ⟨x, hmem, hchk, hval⟩
      · rw [natMap_get?_insert] at hm
        by_cases hceq : c = c₀
        · subst hceq
          simp only [↓reduceIte, Option.some.injEq] at hm
          exact Or.inr ⟨x₀, List.mem_cons_self, hc, hm⟩
        · simp only [hceq, ↓reduceIte] at hm
          exact Or.inl hm
      · exact Or.inr ⟨x, List.mem_cons_of_mem _ hmem, hchk, hval⟩

theorem columnOfCert_unit_preserves {check : CId → Unit → Except String Unit} :
    ∀ (xs : List (CId × Unit)) (m res : NatMap Unit) (c : CId),
      columnOfCert check id xs m = .ok res →
      m.get? c = some () →
      res.get? c = some ()
  | [], m, res, c, h, hm => by
    unfold columnOfCert at h
    cases h
    exact hm
  | (c₀, x₀) :: rest, m, res, c, h, hm => by
    cases x₀
    unfold columnOfCert at h
    cases hc : check c₀ () with
    | error _ => rw [hc] at h; cases h
    | ok u =>
      cases u
      rw [hc] at h
      dsimp only at h
      refine columnOfCert_unit_preserves rest (m.insert c₀ ()) res c h ?_
      rw [natMap_get?_insert]
      by_cases hceq : c = c₀
      · simp [hceq]
      · simp [hceq, hm]

theorem columnOfCert_unit_mem_ok {check : CId → Unit → Except String Unit} :
    ∀ (xs : List (CId × Unit)) (m res : NatMap Unit),
      columnOfCert check id xs m = .ok res →
      ∀ c, (c, ()) ∈ xs → check c () = .ok () ∧ res.get? c = some ()
  | [], _, _, _, _, hmem => by cases hmem
  | (c₀, x₀) :: rest, m, res, h, c, hmem => by
    cases x₀
    unfold columnOfCert at h
    cases hc : check c₀ () with
    | error _ => rw [hc] at h; cases h
    | ok u =>
      cases u
      rw [hc] at h
      dsimp only at h
      rcases List.mem_cons.1 hmem with hhead | htail
      · injection hhead with hce _
        subst hce
        refine ⟨hc, columnOfCert_unit_preserves rest (m.insert c ()) res c h ?_⟩
        exact natMap_get?_insert_self m c ()
      · exact columnOfCert_unit_mem_ok rest (m.insert c₀ ()) res h c htail

theorem ofCert_ok_props {cfg : Config} {p : Program} {cert : TableCert} {t : Table}
    (h : ofCert cfg p cert = .ok t) :
    Pinned.knownOk p = true ∧
    (∀ f e, (f, e) ∈ cert.resolve → ∃ r, entryOf cfg p f e = .ok r) ∧
    (∀ c r, t.resolveOf c = some r → ∃ e, (c, e) ∈ cert.resolve ∧ entryOf cfg p c e = .ok r) ∧
    (∀ c ∈ cert.recKind, ∃ rk, deriveRecKind p c = some rk ∧ t.recKindOf c = some rk) ∧
    (∀ c rk, t.recKindOf c = some rk → c ∈ cert.recKind ∧ deriveRecKind p c = some rk) ∧
    (∀ p_lazy ∈ cert.lazy, checkLazy p p_lazy.1 p_lazy.2 = .ok ()) ∧
    (∀ c a, t.lazyOf c = some a → (c, a) ∈ cert.lazy ∧ checkLazy p c a = .ok ()) ∧
    (∀ c ∈ cert.inline, checkInline p c cfg.inlineCap = .ok () ∧ t.isInline c = true) ∧
    (∀ c, t.isInline c = true → c ∈ cert.inline ∧ checkInline p c cfg.inlineCap = .ok ()) ∧
    (∀ c ∈ cert.opaqueByValue, validateOpaque p c () = .ok () ∧ t.isOpaqueByValue c = true) ∧
    (∀ c, t.isOpaqueByValue c = true → c ∈ cert.opaqueByValue ∧ validateOpaque p c () = .ok ()) ∧
    (∀ p_guess ∈ cert.guess, Guess.validateGuess p p_guess.1 p_guess.2 = .ok ()) ∧
    (∀ c g, t.guessOf c = some g → (c, g) ∈ cert.guess ∧ Guess.validateGuess p c g = .ok ()) := by
  unfold ofCert at h
  cases hkn : Pinned.knownOk p with
  | false =>
    rw [hkn] at h
    cases h
  | true =>
    simp only [hkn, ↓reduceIte, pure, Except.pure, bind, Except.bind] at h
    have hkeys : cert.keysOk p.size = true := by
      cases hk : cert.keysOk p.size with
      | false => simp [hk] at h
      | true => rfl
    simp only [hkeys, ↓reduceIte] at h
    cases hres : resolveOfCert cfg p cert.resolve .leaf with
    | error _ => rw [hres] at h; cases h
    | ok resolve =>
      rw [hres] at h
      dsimp only at h
      cases hcs : csimpTargetsOk p resolve resolve.toList with
      | error _ => rw [hcs] at h; cases h
      | ok u =>
        cases u
        rw [hcs] at h
        dsimp only at h
        cases heqn : eqnTargetsAcyclic p resolve resolve.toList with
        | error _ => rw [heqn] at h; cases h
        | ok u =>
          cases u
          rw [heqn] at h
          dsimp only at h
          cases hrk : recKindOfCert p cert.recKind .leaf with
          | error _ => rw [hrk] at h; cases h
          | ok recKind =>
            rw [hrk] at h
            dsimp only at h
            cases hlz : columnOfCert (checkLazy p) id cert.lazy .leaf with
            | error _ => rw [hlz] at h; cases h
            | ok lazy =>
              rw [hlz] at h
              dsimp only at h
              cases hlr : lazyResolveOk p resolve cert.lazy with
              | error _ => rw [hlr] at h; cases h
              | ok u =>
                cases u
                rw [hlr] at h
                dsimp only at h
                cases hpl : pinnedLazyRequired p lazy with
                | error _ => rw [hpl] at h; cases h
                | ok u =>
                  cases u
                  rw [hpl] at h
                  dsimp only at h
                  cases hinl : columnOfCert (fun f (_ : Unit) => checkInline p f cfg.inlineCap) id
                      (cert.inline.map (·, ())) .leaf with
                  | error _ => rw [hinl] at h; cases h
                  | ok inline =>
                    rw [hinl] at h
                    dsimp only at h
                    cases hopq : columnOfCert (validateOpaque p) id (cert.opaqueByValue.map (·, ())) .leaf with
                    | error _ => rw [hopq] at h; cases h
                    | ok opaqueByValue =>
                      rw [hopq] at h
                      dsimp only at h
                      cases hguess : columnOfCert (Guess.validateGuess p) id cert.guess .leaf with
                      | error _ => rw [hguess] at h; cases h
                      | ok guess =>
                        rw [hguess] at h
                        dsimp only at h
                        injection h with ht
                        subst ht
                        refine ⟨rfl,
                          resolveOfCert_mem_ok cert.resolve .leaf resolve hres,
                          fun c r hget => ?_,
                          recKindOfCert_mem_ok cert.recKind .leaf recKind hrk,
                          fun c rk hget => ?_,
                          fun pl hpl => columnOfCert_mem_ok cert.lazy .leaf lazy hlz pl.1 pl.2 hpl,
                          fun c a hget => ?_,
                          fun c hc => ?_,
                          fun c hget => ?_,
                          fun c hc => ?_,
                          fun c hget => ?_,
                          fun pg hpg => columnOfCert_mem_ok cert.guess .leaf guess hguess pg.1 pg.2 hpg,
                          fun c g hget => ?_⟩
                        · rcases resolveOfCert_get?_ok cert.resolve .leaf resolve hres c r hget with hm | hex
                          · simp [NatMap.get?] at hm
                          · exact hex
                        · rcases recKindOfCert_get?_ok cert.recKind .leaf recKind hrk c rk hget with hm | hex
                          · simp [NatMap.get?] at hm
                          · exact hex
                        · rcases columnOfCert_get?_ok cert.lazy .leaf lazy hlz c a hget with hm | ⟨x, hmem, hchk, rfl⟩
                          · simp [NatMap.get?] at hm
                          · exact ⟨hmem, hchk⟩
                        · have hmem : (c, ()) ∈ cert.inline.map (·, ()) := List.mem_map.2 ⟨c, hc, rfl⟩
                          obtain ⟨h1, h2⟩ := columnOfCert_unit_mem_ok _ .leaf inline hinl c hmem
                          exact ⟨h1, by simp [Table.isInline, NatMap.contains, h2]⟩
                        · simp only [Table.isInline, NatMap.contains, Option.isSome_iff_exists] at hget
                          obtain ⟨u, hu⟩ := hget
                          cases u
                          rcases columnOfCert_get?_ok _ .leaf inline hinl c () hu with hm | ⟨_, hmem, hchk, _⟩
                          · simp [NatMap.get?] at hm
                          · obtain ⟨c', hc', heq⟩ := List.mem_map.1 hmem
                            cases heq
                            exact ⟨hc', hchk⟩
                        · have hmem : (c, ()) ∈ cert.opaqueByValue.map (·, ()) := List.mem_map.2 ⟨c, hc, rfl⟩
                          obtain ⟨h1, h2⟩ := columnOfCert_unit_mem_ok _ .leaf opaqueByValue hopq c hmem
                          exact ⟨h1, by simp [Table.isOpaqueByValue, NatMap.contains, h2]⟩
                        · simp only [Table.isOpaqueByValue, NatMap.contains, Option.isSome_iff_exists] at hget
                          obtain ⟨u, hu⟩ := hget
                          cases u
                          rcases columnOfCert_get?_ok _ .leaf opaqueByValue hopq c () hu with hm | ⟨_, hmem, hchk, _⟩
                          · simp [NatMap.get?] at hm
                          · obtain ⟨c', hc', heq⟩ := List.mem_map.1 hmem
                            cases heq
                            exact ⟨hc', hchk⟩
                        · rcases columnOfCert_get?_ok cert.guess .leaf guess hguess c g hget with hm | ⟨x, hmem, hchk, rfl⟩
                          · simp [NatMap.get?] at hm
                          · exact ⟨hmem, hchk⟩

/-- `ofCert` enforces `FE-3` (acyclic unconditional `.eqn` unfolding),
`FE-6` (mandatory deterministic `Pinned.lazyPins` lazification), and
Phase 2.2 Tier-2 `Guess.validateGuess` on every rebuilt `guess` entry. -/
theorem ofCert_hardened {cfg : Config} {p : Program} {cert : TableCert} {t : Table}
    (h : ofCert cfg p cert = .ok t) :
    eqnTargetsAcyclic p t.resolve t.resolve.toList = .ok () ∧
    pinnedLazyRequired p t.lazy = .ok () ∧
    (∀ c g, t.guessOf c = some g → Guess.validateGuess p c g = .ok ()) := by
  unfold ofCert at h
  cases hkn : Pinned.knownOk p with
  | false => rw [hkn] at h; cases h
  | true =>
    simp only [hkn, ↓reduceIte, pure, Except.pure, bind, Except.bind] at h
    cases hk : cert.keysOk p.size with
    | false => simp [hk] at h
    | true =>
      simp only [hk, ↓reduceIte] at h
      cases hres : resolveOfCert cfg p cert.resolve .leaf with
      | error _ => rw [hres] at h; cases h
      | ok resolve =>
        rw [hres] at h; dsimp only at h
        cases hcs : csimpTargetsOk p resolve resolve.toList with
        | error _ => rw [hcs] at h; cases h
        | ok u =>
          cases u; rw [hcs] at h; dsimp only at h
          cases heqn : eqnTargetsAcyclic p resolve resolve.toList with
          | error _ => rw [heqn] at h; cases h
          | ok u =>
            cases u; rw [heqn] at h; dsimp only at h
            cases hrk : recKindOfCert p cert.recKind .leaf with
            | error _ => rw [hrk] at h; cases h
            | ok recKind =>
              rw [hrk] at h; dsimp only at h
              cases hlz : columnOfCert (checkLazy p) id cert.lazy .leaf with
              | error _ => rw [hlz] at h; cases h
              | ok lazy =>
                rw [hlz] at h; dsimp only at h
                cases hlr : lazyResolveOk p resolve cert.lazy with
                | error _ => rw [hlr] at h; cases h
                | ok u =>
                  cases u; rw [hlr] at h; dsimp only at h
                  cases hpl : pinnedLazyRequired p lazy with
                  | error _ => rw [hpl] at h; cases h
                  | ok u =>
                    cases u; rw [hpl] at h; dsimp only at h
                    cases hinl : columnOfCert (fun f (_ : Unit) => checkInline p f cfg.inlineCap) id
                        (cert.inline.map (·, ())) .leaf with
                    | error _ => rw [hinl] at h; cases h
                    | ok inline =>
                      rw [hinl] at h; dsimp only at h
                      cases hopq : columnOfCert (validateOpaque p) id (cert.opaqueByValue.map (·, ())) .leaf with
                      | error _ => rw [hopq] at h; cases h
                      | ok opaqueByValue =>
                        rw [hopq] at h; dsimp only at h
                        cases hguess : columnOfCert (Guess.validateGuess p) id cert.guess .leaf with
                        | error _ => rw [hguess] at h; cases h
                        | ok guess =>
                          rw [hguess] at h; dsimp only at h
                          injection h with ht; subst ht
                          refine ⟨heqn, hpl, fun c g hget => ?_⟩
                          rcases columnOfCert_get?_ok cert.guess .leaf guess hguess c g hget with hm | ⟨_, _, hchk, rfl⟩
                          · simp [NatMap.get?] at hm
                          · exact hchk

theorem buildResolve_sound {cfg : Config} {p : Program} {cert : TableCert} {t : Table}
    (h : ofCert cfg p cert = .ok t) :
    (∀ f e, (f, e) ∈ cert.resolve → ∃ r, entryOf cfg p f e = .ok r) ∧
    (∀ c r, t.resolveOf c = some r → ∃ e, (c, e) ∈ cert.resolve ∧ entryOf cfg p c e = .ok r) := by
  obtain ⟨_, h1, h2, _⟩ := ofCert_ok_props h
  exact ⟨h1, h2⟩

end IxCC.Src.Table

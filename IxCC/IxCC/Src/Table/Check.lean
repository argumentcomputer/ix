import IxCC.Src.Table.Shape
import IxCC.Src.Proof.Shared
import IxCC.Src.Proof.NatMapPure

/-! # Unfolding-table checks

Each check decides one untrusted proposal on the resolved declarations.
Equality is `Term.eqv`: syntactic, ignoring
contracts, modes and annotations. A check returns the entry it justifies or
a reason; `Table.Build` drops refused proposals with a `hint` diagnostic. -/

namespace IxCC.Src.Table

open IxCC.Ixon

structure Config where
  /-- The primitive operations with native lowering; others resolve
  through their `eqn` entry or kernel body. -/
  prims : List PrimOp := PrimOp.all
  /-- Whether the fixed-width word operations are primitives (stage W1, `Table.Word`): a pinned
  word operation the sidecar proposes with its stored equation becomes a `word` entry. On by
  default; a closure whose sidecar names no word theorem (compiled with `--no-equations` or
  `--no-word-equations`, or frozen before `ix compile` added them by default) has no word entry. -/
  words : Bool := true
  /-- Whether `Table.build` automatically accepts pinned `Array` primitive operations
  (`emptyWithCapacity`, `size`, `getInternal`, `getD`, `set`, `setIfInBounds`, `push`, `pop`, and
  `Array.mk`, whose entry is added as `nativeArrays` says) without requiring sidecar array
  equation theorems (`Table.Array.checkArrayPrim`: trusted, not proved). Off by default;
  the RC front end (`RcReplay.produceFir`) turns it on, so `--rc on` and both outcomes
  of `--rc auto` (its zero-RC certificate included) may carry theorem-free array entries, and
  only the immortal producer (`--rc off`) writes none. It gates the producer only: the
  certificate reader (`Table.ofCert`) and the validator (`Table.validate`) accept a theorem-free array entry whatever it says. The certified levels refuse a root that
  reaches one (shape and grounding checks). It also gates the sidecar's `array` proposals
  (see `arrayHints`). -/
  autoArrays : Bool := false
  /-- Whether the route lowers `Array` natively (the plain-RC producers other than `--stdin`,
  whose `ByteArray` input is laid out as an unboxed `List` tower). Under `autoArrays`,
  `Array.mk`'s entry is then added whenever its pin checks, so every `Array` value is a native
  array and an `Array` result is observed as `.arr`; otherwise it is added only when another
  array primitive was accepted, so an array-free program keeps `Array` as an unboxed structure on
  the routes whose lowering has no array operations (zero-RC and immortal, `--rc auto`'s shared
  front). It gates the producer only. -/
  nativeArrays : Bool := false
  /-- Whether `Table.build` accepts the sidecar's `array` proposals (pinned `Array` operations with
  their stored equations) when `autoArrays` is off. Off by default: an `array` entry makes erasure
  lower `Array` natively, which needs `Array.mk`'s entry (added only under `autoArrays`) and the
  array-admitting Fir lowering (`Fir.lowerArr`), so the routes that build with the default
  configuration (the immortal route and the `Rt.lowerRep` array route) need an array-free table,
  whatever array equations `ix compile` wrote into the sidecar. -/
  arrayHints : Bool := false
  /-- Node cap for `inline` entries. -/
  inlineCap : Nat := 256
  /-- Optional project-local pins for `IxCC.Nat.LimbOps` (F6l). -/
  limbPins : Pinned.LimbPins := {}
  deriving Inhabited

/-- Maximum expanded tree nodes inspected in table check types and small bodies
(guards against exponential `share` DAG blowup). -/
def maxTermNodes : Nat := 100000

/-- Maximum expanded tree nodes for definition/proof bodies in `checkEqn` and
`checkAxiomWalk` (`sum-loop`'s unshared tree has 1.68M nodes). -/
def maxBodyNodes : Nat := 5000000

/-- A standard Lean axiom (`propext`, `Quot.sound`, `Classical.choice`): a safe
axiom at one of the program's standard-axiom pins (`Pins.stdAxioms`, 256-bit
big-endian addresses, `Pinned.addrNat`). -/
def isStandardAxiom (p : Program) (c : CId) : Bool :=
  match p.decl? c with
  | some (.axio true _ _) => p.known.pins.stdAxioms.contains (Pinned.addrNat (p.addr c))
  | _ => false

def declTerms : Decl → List Term
  | .defn _ _ _ t v => [t, v]
  | .induct _ _ _ _ t _ => [t]
  | .ctor _ _ _ _ _ _ t => [t]
  | .recr _ _ _ _ _ _ _ _ rules t => t :: rules.map (·.rhs)
  | .quot _ _ t => [t]
  | .axio _ _ t => [t]
  | .thm _ _ t s => [t, s.expand]

def declExtraConsts : Decl → List CId
  | .induct _ _ _ _ _ ctors => ctors
  | .ctor _ _ ind _ _ _ _ => [ind]
  | .recr _ _ _ _ _ _ _ ind rules _ => ind :: rules.map (·.ctor)
  | _ => []

def collectTermsConsts : List Term → Nat → List CId → Option (Nat × List CId)
  | [], b, acc => some (b, acc)
  | t :: ts, b, acc => do
    let (b1, acc1) ← t.constsBudget b acc
    collectTermsConsts ts b1 acc1

/-- A constant the axiom-closure walk may pass: in range, not read only by its
statement (`Program.byStatement`), and a standard axiom if an axiom. A theorem
ingress read by its statement (`Program.byStatement`) is refused: its proof is
not in the program, so its closure cannot be walked. -/
def declAxiomOk (p : Program) (c : CId) (d : Decl) : Bool :=
  decide (c < p.size) && !p.byStatement.contains c && match d with
    | .axio .. => isStandardAxiom p c
    | _ => true

/-- The references the closure walks follow from `d`: the constants its terms
mention, extending `declExtraConsts d`. A theorem's proof is enumerated from its
shared form (`Shared.consts`, each stored node once, whatever its expansion), and
is refused unless its table is well scoped (`Shared.wellScoped`); every other
term is walked as a tree within `maxBodyNodes`. -/
def declRefs (d : Decl) : Option (List CId) :=
  match d with
  | .thm _ _ t s =>
    if s.wellScoped then (collectTermsConsts [t] maxBodyNodes s.consts).map (·.2) else none
  | _ => (collectTermsConsts (declTerms d) maxBodyNodes (declExtraConsts d)).map (·.2)

/-- Why `declRefs d` is `none`. -/
def declRefsRefusal : Decl → String
  | .thm _ _ _ s =>
    if s.wellScoped then "a theorem whose statement exceeds the node budget"
    else "a theorem whose proof's shared table refers to an entry at or above its own"
  | _ => "a declaration whose terms exceed the node budget"

/-- Why `declAxiomOk p c d` fails. -/
def declAxiomRefusal (p : Program) (c : CId) : String :=
  if p.size ≤ c then "out of the program's range"
  else if p.byStatement.contains c then "a theorem read by its statement, whose proof is not read"
  else "an axiom other than propext, Quot.sound and Classical.choice"

/-- The axiom-closure walk: visits `todo` depth first, skipping `seen`, and
refuses the first constant that is not a constant of `p`, fails `declAxiomOk`, or
whose references `declRefs` refuses, or the head of `todo` when `fuel` runs out,
naming the constant and the reason. -/
def axiomWalk (p : Program) : Nat → List CId → List CId → Except (CId × String) Unit
  | 0, c :: _, _ => .error (c, "beyond the walk's step budget")
  | _, [], _ => .ok ()
  | fuel + 1, c :: todo, seen =>
    if seen.contains c then
      axiomWalk p fuel todo seen
    else
      match p.decl? c with
      | none => .error (c, "not a constant of the program")
      | some d =>
        if !declAxiomOk p c d then .error (c, declAxiomRefusal p c)
        else
          match declRefs d with
          | none => .error (c, declRefsRefusal d)
          | some refs =>
            let newRefs := refs.filter (fun r => !seen.contains r && !todo.contains r)
            axiomWalk p fuel (newRefs ++ todo) (c :: seen)

/-- Whether `axiomWalk` accepts. -/
def checkAxiomWalk (p : Program) (fuel : Nat) (todo seen : List CId) : Bool :=
  (axiomWalk p fuel todo seen).isOk

/-- One occurrence of each element of `xs` added to the counts `T`. -/
def addCounts (T : NatMap Nat) : List CId → NatMap Nat
  | [] => T
  | x :: xs => addCounts (T.insert x (T.getD x 0 + 1)) xs

theorem getD_insert_nat (T : NatMap Nat) (k v x : Nat) :
    (T.insert k v).getD x 0 = if x = k then v else T.getD x 0 := by
  unfold NatMap.getD
  rw [NatMap.get?_insert_pure]
  split <;> rfl

theorem addCounts_getD : ∀ (T : NatMap Nat) (xs : List CId) (x : Nat),
    (addCounts T xs).getD x 0 = T.getD x 0 + xs.count x
  | _, [], _ => by rw [addCounts, List.count_nil]; rfl
  | T, y :: ys, x => by
    rw [addCounts, addCounts_getD, getD_insert_nat, List.count_cons]
    by_cases h : x = y
    · subst h
      rw [ite_eq_left rfl, ite_eq_left (beq_iff_eq.2 rfl)]
      omega
    · rw [ite_eq_right h, ite_eq_right (fun hb => h (beq_iff_eq.1 hb).symm)]
      rfl

theorem contains_insert_set (S : NatSet) (k x : Nat) :
    (S.insert k).contains x = (x == k || S.contains x) := by
  unfold NatSet.insert NatMap.contains
  rw [NatMap.get?_insert_pure]
  cases hb : (x == k)
  · have h : ¬x = k := fun e => by rw [beq_iff_eq.2 e] at hb; cases hb
    rw [ite_eq_right h]
    rfl
  · rw [ite_eq_left (beq_iff_eq.1 hb)]
    rfl

/-- `axiomWalk` with its membership tests on lookup tables: `S` holds the
constants visited and `T` counts each constant's occurrences in `todo`, so a
test is a trie lookup rather than a scan of `seen` or `todo`. It visits,
refuses and spends fuel as `axiomWalk` does (`axiomWalkS_eq`). -/
def axiomWalkS (p : Program) : Nat → List CId → NatMap Nat → NatSet → Except (CId × String) Unit
  | 0, c :: _, _, _ => .error (c, "beyond the walk's step budget")
  | _, [], _, _ => .ok ()
  | fuel + 1, c :: todo, T, S =>
    let T := T.insert c (T.getD c 0 - 1)
    if S.contains c then
      axiomWalkS p fuel todo T S
    else
      match p.decl? c with
      | none => .error (c, "not a constant of the program")
      | some d =>
        if !declAxiomOk p c d then .error (c, declAxiomRefusal p c)
        else
          match declRefs d with
          | none => .error (c, declRefsRefusal d)
          | some refs =>
            let newRefs := refs.filter (fun r => !S.contains r && T.getD r 0 == 0)
            axiomWalkS p fuel (newRefs ++ todo) (addCounts T newRefs) (S.insert c)

theorem axiomWalkS_eq (p : Program) :
    ∀ (fuel : Nat) (todo seen : List CId) (T : NatMap Nat) (S : NatSet),
      (∀ x, S.contains x = seen.contains x) → (∀ x, T.getD x 0 = todo.count x) →
      axiomWalkS p fuel todo T S = axiomWalk p fuel todo seen
  | 0, [], _, _, _, _, _ => rfl
  | 0, _ :: _, _, _, _, _, _ => rfl
  | _ + 1, [], _, _, _, _, _ => rfl
  | fuel + 1, c :: todo, seen, T, S, hS, hT => by
    have hT' : ∀ x, (T.insert c (T.getD c 0 - 1)).getD x 0 = todo.count x := by
      intro x
      rw [getD_insert_nat]
      by_cases hx : x = c
      · subst hx
        rw [ite_eq_left rfl, hT, List.count_cons, ite_eq_left (beq_iff_eq.2 rfl)]
        omega
      · rw [ite_eq_right hx, hT, List.count_cons, ite_eq_right (fun hb => hx (beq_iff_eq.1 hb).symm)]
        rfl
    have hf : ∀ refs : List CId,
        refs.filter (fun r => !S.contains r && (T.insert c (T.getD c 0 - 1)).getD r 0 == 0) =
          refs.filter (fun r => !seen.contains r && !todo.contains r) := by
      intro refs
      apply List.filter_congr
      intro r _
      rw [hS r, hT' r]
      congr 1
      cases hc : todo.contains r
      · have hm : r ∉ todo := fun hm => by rw [List.contains_iff_mem.2 hm] at hc; cases hc
        rw [List.count_eq_zero_of_not_mem hm]
        rfl
      · have hp := List.count_pos_iff.2 (List.contains_iff_mem.1 hc)
        cases hz : (List.count r todo == 0)
        · rfl
        · have := beq_iff_eq.1 hz
          omega
    simp only [axiomWalk, axiomWalkS, hS c]
    split
    · exact axiomWalkS_eq p fuel todo seen _ S hS hT'
    · split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · rw [hf]
            apply axiomWalkS_eq p fuel
            · intro x
              rw [contains_insert_set, hS x, List.contains_cons]
            · intro x
              rw [addCounts_getD, hT' x, List.count_append]
              omega

/-- The message of a refused axiom-closure walk. -/
def axiomClosureMessage (p : Program) (e : CId × String) : String :=
  s!"theorem depends on a non-standard axiom or an unwalkable constant: \
    constant {e.1} (address {String.ofList (Nat.toDigits 16 (Pinned.addrNat (p.addr e.1)))}) \
    is {e.2}"

/-- Verify that the transitive constant closure of `thm` in `p` contains no
`Decl.axio` outside the standard Lean axioms (`propext`, `Quot.sound`,
`Classical.choice`) and no constant read only by its statement
(`Program.byStatement`). The closure is the one `AxiomReach` defines;
`checkAxiomClosure_sound` proves the property for it. A refusal names the first
constant the walk refuses and why.

A theorem ingress read by its statement (`Program.byStatement`) is refused, at
`thm` itself and at every transitively reached constant: its proof is not in
`p`, so `p`'s closure of it says nothing about the axioms its proof uses. -/
def checkAxiomClosure (p : Program) (thm : CId) : Except String Unit :=
  (axiomWalkS p (p.size * 2 + 16) [thm] (addCounts .leaf [thm]) .leaf).mapError
    (axiomClosureMessage p)

/-- `checkAxiomClosure` is the list-based walk `axiomWalk` from `thm`. -/
theorem checkAxiomClosure_eq_walk (p : Program) (thm : CId) :
    checkAxiomClosure p thm =
      (axiomWalk p (p.size * 2 + 16) [thm] []).mapError (axiomClosureMessage p) := by
  unfold checkAxiomClosure
  rw [axiomWalkS_eq p _ [thm] [] _ _ (fun _ => rfl)
    (fun x => by rw [addCounts_getD]; exact Nat.zero_add _)]

/-- Per-program cache of `declRefs` results indexed by `CId`: `none` means not yet computed,
`some r` records `declRefs d = r` for `p.decl? c = some d`. -/
abbrev RefsCache := Array (Option (Option (List CId)))

namespace RefsCache

/-- Empty `declRefs` cache sized to `p.size`. -/
def empty (p : Program) : RefsCache :=
  Array.replicate p.size none

/-- Record `r` at slot `c` of `cache` when `c < cache.size`. -/
def put (cache : RefsCache) (c : CId) (r : Option (List CId)) : RefsCache :=
  if h : c < cache.size then cache.set c (some r) h else cache

/-- Look up `declRefs d` for constant `c` in `cache`, computing and storing it on a miss. -/
def getOrCompute (cache : RefsCache) (c : CId) (d : Decl) :
    Option (List CId) × RefsCache :=
  match cache[c]? with
  | some (some r) => (r, cache)
  | _ =>
    let r := declRefs d
    (r, cache.put c r)

end RefsCache

/-- Invariant of a `RefsCache` for `p`: every populated slot `c` equals `declRefs` of
`p.decl? c`. -/
def RefsCacheOk (p : Program) (cache : RefsCache) : Prop :=
  ∀ c r, cache[c]? = some (some r) → ∃ d, p.decl? c = some d ∧ declRefs d = r

theorem RefsCacheOk.empty (p : Program) : RefsCacheOk p (RefsCache.empty p) := by
  intro c r h
  unfold RefsCache.empty at h
  by_cases hc : c < p.size <;> simp [hc] at h

theorem RefsCacheOk.put {p : Program} {cache : RefsCache} (hok : RefsCacheOk p cache)
    {c : CId} {d : Decl} (hd : p.decl? c = some d) :
    RefsCacheOk p (cache.put c (declRefs d)) := by
  intro k r hk
  unfold RefsCache.put at hk
  split at hk
  · next hlt =>
    by_cases hck : c = k
    · subst hck
      rw [Array.getElem?_set_self hlt] at hk
      cases hk
      exact ⟨d, hd, rfl⟩
    · rw [Array.getElem?_set_ne hlt hck] at hk
      exact hok k r hk
  · exact hok k r hk

theorem RefsCache.getOrCompute_spec {p : Program} {cache : RefsCache}
    (hok : RefsCacheOk p cache) {c : CId} {d : Decl} (hd : p.decl? c = some d) :
    (cache.getOrCompute c d).1 = declRefs d ∧
      RefsCacheOk p (cache.getOrCompute c d).2 := by
  unfold RefsCache.getOrCompute
  cases hget : cache[c]? with
  | none => exact ⟨rfl, RefsCacheOk.put hok hd⟩
  | some slot =>
    cases slot with
    | none => exact ⟨rfl, RefsCacheOk.put hok hd⟩
    | some r =>
      obtain ⟨d', hd', hr⟩ := hok c r hget
      rw [hd] at hd'
      cases hd'
      exact ⟨hr.symm, hok⟩

/-- `axiomWalkS` threading a per-program `RefsCache` so `declRefs` is computed at most once per
constant across multiple axiom-closure checks on `p`. Produces the exact result of `axiomWalkS`
(`axiomWalkC_eq`). -/
def axiomWalkC (p : Program) :
    RefsCache → Nat → List CId → NatMap Nat → NatSet → Except (CId × String) Unit × RefsCache
  | cache, 0, c :: _, _, _ => (.error (c, "beyond the walk's step budget"), cache)
  | cache, _, [], _, _ => (.ok (), cache)
  | cache, fuel + 1, c :: todo, T, S =>
    let T := T.insert c (T.getD c 0 - 1)
    if S.contains c then
      axiomWalkC p cache fuel todo T S
    else
      match p.decl? c with
      | none => (.error (c, "not a constant of the program"), cache)
      | some d =>
        if !declAxiomOk p c d then (.error (c, declAxiomRefusal p c), cache)
        else
          let (refs?, cache) := cache.getOrCompute c d
          match refs? with
          | none => (.error (c, declRefsRefusal d), cache)
          | some refs =>
            let newRefs := refs.filter (fun r => !S.contains r && T.getD r 0 == 0)
            axiomWalkC p cache fuel (newRefs ++ todo) (addCounts T newRefs) (S.insert c)

theorem axiomWalkC_eq (p : Program) :
    ∀ (cache : RefsCache) (fuel : Nat) (todo : List CId) (T : NatMap Nat) (S : NatSet),
      RefsCacheOk p cache →
      (axiomWalkC p cache fuel todo T S).1 = axiomWalkS p fuel todo T S ∧
        RefsCacheOk p (axiomWalkC p cache fuel todo T S).2
  | cache, 0, [], _, _, hcache => ⟨rfl, hcache⟩
  | cache, 0, _ :: _, _, _, hcache => ⟨rfl, hcache⟩
  | cache, _ + 1, [], _, _, hcache => ⟨rfl, hcache⟩
  | cache, fuel + 1, c :: todo, T, S, hcache => by
    unfold axiomWalkC axiomWalkS
    dsimp only
    split
    · exact axiomWalkC_eq p cache fuel todo _ S hcache
    · cases hd : p.decl? c with
      | none => exact ⟨rfl, hcache⟩
      | some d =>
        dsimp only
        split
        · exact ⟨rfl, hcache⟩
        · have hspec := RefsCache.getOrCompute_spec hcache hd
          generalize hgc : cache.getOrCompute c d = pair at hspec ⊢
          obtain ⟨refs?, cache'⟩ := pair
          dsimp only at hspec ⊢
          rw [hspec.1]
          cases declRefs d with
          | none => exact ⟨rfl, hspec.2⟩
          | some refs =>
            exact axiomWalkC_eq p cache' fuel _ _ _ hspec.2

/-- Cached `checkAxiomClosure` threading a per-program `RefsCache`. -/
def checkAxiomClosureC (p : Program) (cache : RefsCache) (thm : CId) :
    Except String Unit × RefsCache :=
  let (res, cache') := axiomWalkC p cache (p.size * 2 + 16) [thm] (addCounts .leaf [thm]) .leaf
  (res.mapError (axiomClosureMessage p), cache')

theorem checkAxiomClosureC_eq (p : Program) (cache : RefsCache) (thm : CId)
    (hcache : RefsCacheOk p cache) :
    (checkAxiomClosureC p cache thm).1 = checkAxiomClosure p thm ∧
      RefsCacheOk p (checkAxiomClosureC p cache thm).2 := by
  unfold checkAxiomClosureC checkAxiomClosure
  have h := axiomWalkC_eq p cache (p.size * 2 + 16) [thm] (addCounts .leaf [thm]) .leaf hcache
  exact ⟨congrArg (Except.mapError (axiomClosureMessage p)) h.1, h.2⟩

/-- A constant in `p` is within bounds, was not read only by its statement
(`Program.byStatement`), and, if an axiom, is a standard Lean axiom. -/
def AxiomDeclOk (p : Program) (c : CId) : Prop :=
  c < p.size ∧ p.byStatement.contains c = false ∧
    (match p.decl? c with | some (.axio ..) => isStandardAxiom p c = true | _ => True)

theorem checkAxiomWalk_iff {p : Program} {fuel : Nat} {todo seen : List CId} :
    checkAxiomWalk p fuel todo seen = true ↔ axiomWalk p fuel todo seen = .ok () := by
  unfold checkAxiomWalk
  cases axiomWalk p fuel todo seen with
  | error e => simp [Except.isOk, Except.toBool]
  | ok u => cases u; simp [Except.isOk, Except.toBool]

theorem axiomWalk_todo_sound {p : Program} :
    ∀ (fuel : Nat) (todo seen : List CId),
      axiomWalk p fuel todo seen = .ok () →
      (∀ s ∈ seen, AxiomDeclOk p s) →
      ∀ c ∈ todo, AxiomDeclOk p c
  | 0, [], _, _, _, _, hmem => by cases hmem
  | 0, _ :: _, _, h, _, _, _ => by simp [axiomWalk] at h
  | fuel + 1, [], _, _, _, _, hmem => by cases hmem
  | fuel + 1, x :: rest, seen, h, hseen, c, hmem => by
    simp only [axiomWalk] at h
    by_cases hxs : seen.contains x = true
    · simp only [hxs, ↓reduceIte] at h
      rcases List.mem_cons.1 hmem with rfl | hrest
      · exact hseen c (List.contains_iff_mem.1 hxs)
      · exact axiomWalk_todo_sound fuel rest seen h hseen c hrest
    · simp only [hxs, Bool.false_eq_true, ↓reduceIte] at h
      cases hd : p.decl? x with
      | none => rw [hd] at h; cases h
      | some d =>
        rw [hd] at h
        dsimp only at h
        cases hok : declAxiomOk p x d with
        | false =>
          rw [hok] at h
          cases h
        | true =>
          rw [hok] at h
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          cases hcol : declRefs d with
          | none => rw [hcol] at h; cases h
          | some refs =>
            rw [hcol] at h
            dsimp only at h
            unfold declAxiomOk at hok
            obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.1 hok
            obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h12
            have h2' : p.byStatement.contains x = false := by
              cases hbs : p.byStatement.contains x <;> simp [hbs] at h2 ⊢
            have hxok : AxiomDeclOk p x := by
              refine ⟨of_decide_eq_true h1, h2', ?_⟩
              rw [hd]
              cases d <;> simp_all
            have hseen' : ∀ s ∈ x :: seen, AxiomDeclOk p s := by
              intro s hs
              rcases List.mem_cons.1 hs with rfl | hs
              · exact hxok
              · exact hseen s hs
            rcases List.mem_cons.1 hmem with rfl | hrest
            · exact hxok
            · exact axiomWalk_todo_sound fuel _ (x :: seen) h hseen' c
                (List.mem_append_right _ hrest)

theorem checkAxiomWalk_todo_sound {p : Program} :
    ∀ (fuel : Nat) (todo seen : List CId),
      checkAxiomWalk p fuel todo seen = true →
      (∀ s ∈ seen, AxiomDeclOk p s) →
      ∀ c ∈ todo, AxiomDeclOk p c :=
  fun fuel todo seen h => axiomWalk_todo_sound fuel todo seen (checkAxiomWalk_iff.1 h)

theorem checkAxiomWalk_head_sound {p : Program} {fuel : Nat} {c : CId} {rest : List CId}
    (h : checkAxiomWalk p fuel (c :: rest) [] = true) :
    c < p.size ∧ (match p.decl? c with | some (.axio ..) => isStandardAxiom p c = true | _ => True) :=
  let hok := checkAxiomWalk_todo_sound fuel (c :: rest) [] h (fun _ hs => by cases hs) c List.mem_cons_self
  ⟨hok.1, hok.2.2⟩

/-! ### The closure `checkAxiomWalk` follows -/

/-- Every constant `t` mentions (`Term.mentions`: a `.const` head or a `.proj`
structure) is in the list `constsBudget` returns, which extends `acc`. -/
theorem _root_.IxCC.Src.Term.constsBudget_sound :
    ∀ (t : Term) (b : Nat) (acc : List CId) (b' : Nat) (acc' : List CId),
      t.constsBudget b acc = some (b', acc') →
      (∀ x ∈ acc, x ∈ acc') ∧ ∀ c, t.mentions c = true → c ∈ acc'
  | t, 0, _, _, _, h => by cases t <;> simp [Term.constsBudget] at h
  | .const d us, b + 1, acc, b', acc', h => by
    simp only [Term.constsBudget, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    refine ⟨fun x hx => ?_, fun c hc => ?_⟩
    · split
      · exact hx
      · exact List.mem_cons_of_mem _ hx
    · have hcd : c = d := by simpa [Term.mentions] using hc
      subst hcd
      split
      · next hin => exact List.contains_iff_mem.1 hin
      · exact List.mem_cons_self
  | .app f a m r, b + 1, acc, b', acc', h => by
    simp only [Term.constsBudget, Option.bind_eq_bind] at h
    cases h1 : f.constsBudget b acc with
    | none => simp [h1] at h
    | some p1 =>
      obtain ⟨b1, acc1⟩ := p1
      simp only [h1, Option.bind_some] at h
      obtain ⟨hf1, hf2⟩ := Term.constsBudget_sound f b acc b1 acc1 h1
      obtain ⟨ha1, ha2⟩ := Term.constsBudget_sound a b1 acc1 b' acc' h
      refine ⟨fun x hx => ha1 x (hf1 x hx), fun c hc => ?_⟩
      simp only [Term.mentions, Bool.or_eq_true] at hc
      rcases hc with hc | hc
      · exact ha1 c (hf2 c hc)
      · exact ha2 c hc
  | .lam bd d t, b + 1, acc, b', acc', h => by
    simp only [Term.constsBudget, Option.bind_eq_bind] at h
    cases h1 : d.constsBudget b acc with
    | none => simp [h1] at h
    | some p1 =>
      obtain ⟨b1, acc1⟩ := p1
      simp only [h1, Option.bind_some] at h
      obtain ⟨hd1, hd2⟩ := Term.constsBudget_sound d b acc b1 acc1 h1
      obtain ⟨ht1, ht2⟩ := Term.constsBudget_sound t b1 acc1 b' acc' h
      refine ⟨fun x hx => ht1 x (hd1 x hx), fun c hc => ?_⟩
      simp only [Term.mentions, Bool.or_eq_true] at hc
      rcases hc with hc | hc
      · exact ht1 c (hd2 c hc)
      · exact ht2 c hc
  | .pi bd d t, b + 1, acc, b', acc', h => by
    simp only [Term.constsBudget, Option.bind_eq_bind] at h
    cases h1 : d.constsBudget b acc with
    | none => simp [h1] at h
    | some p1 =>
      obtain ⟨b1, acc1⟩ := p1
      simp only [h1, Option.bind_some] at h
      obtain ⟨hd1, hd2⟩ := Term.constsBudget_sound d b acc b1 acc1 h1
      obtain ⟨ht1, ht2⟩ := Term.constsBudget_sound t b1 acc1 b' acc' h
      refine ⟨fun x hx => ht1 x (hd1 x hx), fun c hc => ?_⟩
      simp only [Term.mentions, Bool.or_eq_true] at hc
      rcases hc with hc | hc
      · exact ht1 c (hd2 c hc)
      · exact ht2 c hc
  | .letE nonDep m r ty v body, b + 1, acc, b', acc', h => by
    simp only [Term.constsBudget, Option.bind_eq_bind] at h
    cases h1 : ty.constsBudget b acc with
    | none => simp [h1] at h
    | some p1 =>
      obtain ⟨b1, acc1⟩ := p1
      simp only [h1, Option.bind_some] at h
      cases h2 : v.constsBudget b1 acc1 with
      | none => simp [h2] at h
      | some p2 =>
        obtain ⟨b2, acc2⟩ := p2
        simp only [h2, Option.bind_some] at h
        obtain ⟨hy1, hy2⟩ := Term.constsBudget_sound ty b acc b1 acc1 h1
        obtain ⟨hv1, hv2⟩ := Term.constsBudget_sound v b1 acc1 b2 acc2 h2
        obtain ⟨hb1, hb2⟩ := Term.constsBudget_sound body b2 acc2 b' acc' h
        refine ⟨fun x hx => hb1 x (hv1 x (hy1 x hx)), fun c hc => ?_⟩
        simp only [Term.mentions, Bool.or_eq_true] at hc
        rcases hc with (hc | hc) | hc
        · exact hb1 c (hv1 c (hy2 c hc))
        · exact hb1 c (hv2 c hc)
        · exact hb2 c hc
  | .proj s i e, b + 1, acc, b', acc', h => by
    simp only [Term.constsBudget] at h
    obtain ⟨he1, he2⟩ := Term.constsBudget_sound e b _ b' acc' h
    have hs : s ∈ acc' := by
      apply he1
      split
      · next hin => exact List.contains_iff_mem.1 hin
      · exact List.mem_cons_self
    refine ⟨fun x hx => he1 x ?_, fun c hc => ?_⟩
    · split
      · exact hx
      · exact List.mem_cons_of_mem _ hx
    · simp only [Term.mentions, Bool.or_eq_true, beq_iff_eq] at hc
      rcases hc with rfl | hc
      · exact hs
      · exact he2 c hc
  | .var i, b + 1, acc, b', acc', h => by
    simp only [Term.constsBudget, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨fun x hx => hx, fun c hc => by simp [Term.mentions] at hc⟩
  | .sort u, b + 1, acc, b', acc', h => by
    simp only [Term.constsBudget, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨fun x hx => hx, fun c hc => by simp [Term.mentions] at hc⟩
  | .natLit n, b + 1, acc, b', acc', h => by
    simp only [Term.constsBudget, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨fun x hx => hx, fun c hc => by simp [Term.mentions] at hc⟩
  | .strLit s, b + 1, acc, b', acc', h => by
    simp only [Term.constsBudget, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨fun x hx => hx, fun c hc => by simp [Term.mentions] at hc⟩

/-- `collectTermsConsts` lists every constant its terms mention, extending `acc`. -/
theorem collectTermsConsts_sound :
    ∀ (ts : List Term) (b : Nat) (acc : List CId) (b' : Nat) (acc' : List CId),
      collectTermsConsts ts b acc = some (b', acc') →
      (∀ x ∈ acc, x ∈ acc') ∧ ∀ t ∈ ts, ∀ c, t.mentions c = true → c ∈ acc'
  | [], b, acc, b', acc', h => by
    simp only [collectTermsConsts, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨fun x hx => hx, fun t ht => by cases ht⟩
  | t :: ts, b, acc, b', acc', h => by
    simp only [collectTermsConsts, Option.bind_eq_bind] at h
    cases h1 : t.constsBudget b acc with
    | none => simp [h1] at h
    | some p1 =>
      obtain ⟨b1, acc1⟩ := p1
      simp only [h1, Option.bind_some] at h
      obtain ⟨ht1, ht2⟩ := Term.constsBudget_sound t b acc b1 acc1 h1
      obtain ⟨hs1, hs2⟩ := collectTermsConsts_sound ts b1 acc1 b' acc' h
      refine ⟨fun x hx => hs1 x (ht1 x hx), fun u hu c hc => ?_⟩
      rcases List.mem_cons.1 hu with rfl | hu
      · exact hs1 c (ht2 c hc)
      · exact hs2 u hu c hc

/-- One edge of the dependency graph `checkAxiomWalk` explores: `c` is a direct
dependency of the declaration `d` when

- `c` occurs in one of `declTerms d` (a definition's or theorem's type and
  value; the type of an inductive, constructor, quotient or axiom; a
  recursor's type and every rule's right-hand side) as a `.const c _` head or
  as the structure of a `.proj c _ _` (`Term.mentions`); or
- `c` is in `declExtraConsts d` (an inductive's constructors, a constructor's
  inductive, a recursor's major inductive and its rules' constructors).

These are exactly the references `collectTermsConsts (declTerms d) _
(declExtraConsts d)` collects. -/
def AxiomEdge (d : Decl) (c : CId) : Prop :=
  (∃ t ∈ declTerms d, t.mentions c = true) ∨ c ∈ declExtraConsts d

/-- `declRefs` lists every `AxiomEdge` dependency: a theorem's proof through
`Shared.consts_expand`, every other term through `collectTermsConsts_sound`. -/
theorem declRefs_sound {d : Decl} {refs : List CId} (h : declRefs d = some refs) {c : CId}
    (hc : AxiomEdge d c) : c ∈ refs := by
  have generic : ∀ (e : List Term) (x : List CId),
      (collectTermsConsts e maxBodyNodes x).map (·.2) = some refs →
      ((∃ t ∈ e, t.mentions c = true) ∨ c ∈ x) → c ∈ refs := by
    intro e x hm hcx
    cases hcol : collectTermsConsts e maxBodyNodes x with
    | none => rw [hcol] at hm; cases hm
    | some pair =>
      obtain ⟨b, acc⟩ := pair
      rw [hcol] at hm
      simp only [Option.map, Option.some.injEq] at hm
      subst hm
      obtain ⟨h1, h2⟩ := collectTermsConsts_sound e _ x b acc hcol
      rcases hcx with ⟨t, ht, hm⟩ | hm
      · exact h2 t ht c hm
      · exact h1 c hm
  cases d with
  | thm sf l t s =>
    simp only [declRefs] at h
    split at h
    · refine generic [t] s.consts h ?_
      rcases hc with ⟨u, hu, hm⟩ | hm
      · simp only [declTerms, List.mem_cons, List.mem_nil_iff, or_false] at hu
        rcases hu with rfl | rfl
        · exact Or.inl ⟨u, List.mem_singleton_self u, hm⟩
        · exact Or.inr (Shared.consts_expand hm)
      · simp [declExtraConsts] at hm
    · cases h
  | _ => exact generic (declTerms _) (declExtraConsts _) h hc

/-- `AxiomReach p root c`: `c` is reachable from `root` in `p` along
`AxiomEdge`, leaving only constants `p` declares (`p.decl? a = some d`).

This is the reference graph of the ingested `Src.Program`, as ingress keeps
each Ixon constant (shares expanded). It does not follow the unfolding table
(`p.table`), the pinned identities (`p.known`) or the types of literals, and it
says nothing about how the kernel checked these declarations. -/
inductive AxiomReach (p : Program) (root : CId) : CId → Prop
  | refl : AxiomReach p root root
  | step {a c : CId} {d : Decl} :
      AxiomReach p root a → p.decl? a = some d → AxiomEdge d c → AxiomReach p root c

/-- The invariant of `checkAxiomWalk p fuel todo seen`: every constant in
`seen` is `AxiomDeclOk`, and each of its `AxiomEdge` dependencies is in `seen`
or still in `todo`. -/
def AxiomWalkClosed (p : Program) (todo seen : List CId) : Prop :=
  ∀ s ∈ seen, AxiomDeclOk p s ∧
    ∀ d c, p.decl? s = some d → AxiomEdge d c → c ∈ seen ∨ c ∈ todo

/-- An accepting `axiomWalk` ends with a visited set that contains its `todo`
and `seen`, is closed under `AxiomEdge`, and holds only `AxiomDeclOk` constants. -/
theorem axiomWalk_closed {p : Program} :
    ∀ (fuel : Nat) (todo seen : List CId),
      axiomWalk p fuel todo seen = .ok () → AxiomWalkClosed p todo seen →
      ∃ S : List CId, (∀ c ∈ todo, c ∈ S) ∧ (∀ c ∈ seen, c ∈ S) ∧ AxiomWalkClosed p [] S
  | 0, [], seen, _, hinv => ⟨seen, fun _ h => (by simp at h), fun _ h => h, hinv⟩
  | 0, _ :: _, _, h, _ => by simp [axiomWalk] at h
  | fuel + 1, [], seen, _, hinv => ⟨seen, fun _ h => (by simp at h), fun _ h => h, hinv⟩
  | fuel + 1, x :: rest, seen, h, hinv => by
    simp only [axiomWalk] at h
    by_cases hxs : seen.contains x = true
    · simp only [hxs, ↓reduceIte] at h
      have hxs' : x ∈ seen := List.contains_iff_mem.1 hxs
      have hinv' : AxiomWalkClosed p rest seen := by
        intro s hs
        refine ⟨(hinv s hs).1, fun d c hd hr => ?_⟩
        rcases (hinv s hs).2 d c hd hr with h1 | h1
        · exact Or.inl h1
        · rcases List.mem_cons.1 h1 with rfl | h1
          · exact Or.inl hxs'
          · exact Or.inr h1
      obtain ⟨S, hS1, hS2, hS3⟩ := axiomWalk_closed fuel rest seen h hinv'
      refine ⟨S, fun c hc => ?_, hS2, hS3⟩
      rcases List.mem_cons.1 hc with rfl | hc
      · exact hS2 _ hxs'
      · exact hS1 c hc
    · simp only [hxs, Bool.false_eq_true, ↓reduceIte] at h
      cases hd : p.decl? x with
      | none => rw [hd] at h; cases h
      | some d =>
        rw [hd] at h
        dsimp only at h
        cases hok : declAxiomOk p x d with
        | false =>
          rw [hok] at h
          cases h
        | true =>
          rw [hok] at h
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          cases hcol : declRefs d with
          | none => rw [hcol] at h; cases h
          | some refs =>
            rw [hcol] at h
            dsimp only at h
            unfold declAxiomOk at hok
            obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.1 hok
            obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h12
            have h2' : p.byStatement.contains x = false := by
              cases hbs : p.byStatement.contains x <;> simp [hbs] at h2 ⊢
            have hxok : AxiomDeclOk p x := by
              refine ⟨of_decide_eq_true h1, h2', ?_⟩
              rw [hd]
              cases d <;> simp_all
            let newRefs := refs.filter (fun r => !seen.contains r && !rest.contains r)
            have hinv' : AxiomWalkClosed p (newRefs ++ rest) (x :: seen) := by
              intro s hs
              rcases List.mem_cons.1 hs with rfl | hs
              · refine ⟨hxok, fun d' c hd' hr => ?_⟩
                rw [hd] at hd'
                cases hd'
                have hc : c ∈ refs := declRefs_sound hcol hr
                by_cases hcs : c ∈ seen
                · exact Or.inl (List.mem_cons_of_mem _ hcs)
                · by_cases hcr : c ∈ rest
                  · exact Or.inr (List.mem_append_right _ hcr)
                  · refine Or.inr (List.mem_append_left _ ?_)
                    refine List.mem_filter.2 ⟨hc, ?_⟩
                    simp [hcs, hcr]
              · refine ⟨(hinv s hs).1, fun d' c hd' hr => ?_⟩
                rcases (hinv s hs).2 d' c hd' hr with h1 | h1
                · exact Or.inl (List.mem_cons_of_mem _ h1)
                · rcases List.mem_cons.1 h1 with rfl | h1
                  · exact Or.inl List.mem_cons_self
                  · exact Or.inr (List.mem_append_right _ h1)
            obtain ⟨S, hS1, hS2, hS3⟩ := axiomWalk_closed fuel _ (x :: seen) h hinv'
            refine ⟨S, fun c hc => ?_, fun c hc => hS2 c (List.mem_cons_of_mem _ hc), hS3⟩
            rcases List.mem_cons.1 hc with rfl | hc
            · exact hS2 _ List.mem_cons_self
            · exact hS1 c (List.mem_append_right _ hc)

/-- An accepting walk ends with a visited set that contains its `todo` and
`seen`, is closed under `AxiomEdge`, and holds only `AxiomDeclOk` constants. -/
theorem checkAxiomWalk_closed {p : Program} :
    ∀ (fuel : Nat) (todo seen : List CId),
      checkAxiomWalk p fuel todo seen = true → AxiomWalkClosed p todo seen →
      ∃ S : List CId, (∀ c ∈ todo, c ∈ S) ∧ (∀ c ∈ seen, c ∈ S) ∧ AxiomWalkClosed p [] S :=
  fun fuel todo seen h => axiomWalk_closed fuel todo seen (checkAxiomWalk_iff.1 h)

theorem axiomReach_mem_of_closed {p : Program} {root : CId} {S : List CId}
    (hS : AxiomWalkClosed p [] S) (hroot : root ∈ S) :
    ∀ {c : CId}, AxiomReach p root c → c ∈ S
  | _, .refl => hroot
  | _, .step hr hd href => by
    have ha := axiomReach_mem_of_closed hS hroot hr
    rcases (hS _ ha).2 _ _ hd href with h | h
    · exact h
    · cases h

/-- **Soundness of `checkAxiomClosure`.** If `checkAxiomClosure p thm` accepts,
then `thm` is a constant of `p`, and every constant of `p` reachable from `thm`
(`AxiomReach`: through the types, values and rule right-hand sides of the
declarations on the way, and an inductive's constructors, a constructor's
inductive and a recursor's inductive and rule constructors) was not read only
by its statement (`p.byStatement.contains c = false`) and is not an axiom other
than `propext`, `Quot.sound` and `Classical.choice` (`AxiomDeclOk`).

A `CId` at or above `p.size` names no constant of `p` (`Program`: `consts`
holds exactly the keys below `size`, which ingress guarantees and the type does
not), so the conclusion is stated for the reachable `c < p.size`. The walk
fails closed on `byStatement`, an unknown constant, an ill-scoped proof table,
a term over `maxBodyNodes` and exhausted fuel. -/
theorem checkAxiomClosure_sound {p : Program} {thm : CId}
    (h : checkAxiomClosure p thm = .ok ()) :
    thm < p.size ∧ ∀ c, AxiomReach p thm c → c < p.size → AxiomDeclOk p c := by
  rw [checkAxiomClosure_eq_walk] at h
  cases hwalk : axiomWalk p (p.size * 2 + 16) [thm] [] with
  | error e =>
    rw [hwalk] at h
    cases h
  | ok u =>
    cases u
    have hinit : AxiomWalkClosed p [thm] [] := fun _ hs => by cases hs
    obtain ⟨S, hS1, _, hS3⟩ := axiomWalk_closed _ [thm] [] hwalk hinit
    have hthm := hS1 thm List.mem_cons_self
    refine ⟨(hS3 thm hthm).1.1, fun c hr _ => ?_⟩
    exact (hS3 c (axiomReach_mem_of_closed hS3 hthm hr)).1

/-- No constant reachable from an accepted theorem was read only by its
statement (`Program.byStatement`). -/
theorem checkAxiomClosure_not_byStatement {p : Program} {thm : CId}
    (h : checkAxiomClosure p thm = .ok ()) {c : CId}
    (hr : AxiomReach p thm c) (hc : c < p.size) :
    p.byStatement.contains c = false :=
  ((checkAxiomClosure_sound h).2 c hr hc).2.1

/-- `checkAxiomClosure` on every root (not called on the recheck path); a root
that is a theorem read by its statement is refused, as `checkAxiomClosure`
refuses one. -/
def checkAxiomClosureRoots (p : Program) : Bool :=
  p.roots.all fun (_, c) => (checkAxiomClosure p c).isOk

theorem checkAxiomClosure_roots {p : Program} (h : checkAxiomClosureRoots p = true)
    {a : Ixon.Address} {c : CId} (hroot : (a, c) ∈ p.roots) :
    c < p.size ∧ ∀ c', AxiomReach p c c' → c' < p.size → AxiomDeclOk p c' := by
  have hc := List.all_eq_true.1 h (a, c) hroot
  dsimp only [Except.isOk, Except.toBool] at hc
  cases hcl : checkAxiomClosure p c with
  | error _ => rw [hcl] at hc; cases hc
  | ok u =>
    cases u
    exact checkAxiomClosure_sound hcl

/-- The walk does not read the unfolding table. -/
theorem axiomWalk_withTable (p : Program) (t0 : Table) :
    ∀ (fuel : Nat) (todo seen : List CId),
      axiomWalk { p with table := t0 } fuel todo seen = axiomWalk p fuel todo seen
  | 0, [], _ => rfl
  | 0, _ :: _, _ => rfl
  | _ + 1, [], _ => rfl
  | fuel + 1, c :: todo, seen => by
    unfold axiomWalk
    by_cases hs : seen.contains c
    · simp only [hs, ↓reduceIte]
      exact axiomWalk_withTable p t0 fuel todo seen
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]
      change (match p.decl? c with
        | none => Except.error (c, "not a constant of the program")
        | some d =>
          if !declAxiomOk { p with table := t0 } c d then
            Except.error (c, declAxiomRefusal { p with table := t0 } c)
          else
            match declRefs d with
            | none => Except.error (c, declRefsRefusal d)
            | some refs =>
              let newRefs := refs.filter (fun r => !seen.contains r && !todo.contains r)
              axiomWalk { p with table := t0 } fuel (newRefs ++ todo) (c :: seen)) = _
      cases p.decl? c with
      | none => rfl
      | some d =>
        have hok : declAxiomOk { p with table := t0 } c d = declAxiomOk p c d := by
          cases d <;> rfl
        have hwhy : declAxiomRefusal { p with table := t0 } c = declAxiomRefusal p c := rfl
        simp only [hok, hwhy]
        cases declRefs d with
        | none => rfl
        | some refs => simp only [axiomWalk_withTable p t0 fuel]

/-- The axiom-closure check does not read the unfolding table. -/
theorem checkAxiomClosure_withTable (p : Program) (t0 : Table) (thm : CId) :
    checkAxiomClosure { p with table := t0 } thm = checkAxiomClosure p thm := by
  have h1 := checkAxiomClosure_eq_walk { p with table := t0 } thm
  have h2 := checkAxiomClosure_eq_walk p thm
  rw [h1, h2, axiomWalk_withTable]
  rfl

/-! ## `eqn` -/

/-- Peel exactly the equation header; remaining lambdas are internal syntax. -/
def peelLams : Nat → Term → Option (List (Binder × Term) × Term)
  | 0, t => some ([], t)
  | k + 1, .lam b d t => do
    let (bs, body) ← peelLams k t
    return ((b, d) :: bs, body)
  | _ + 1, _ => none

/-- The current lowering observes the final result contract. Intermediate
curried-result promises need a separate transport design. -/
def supportedHeaderResults : Term → Bool
  | .pi b _ body =>
    match body with
    | .pi .. => b.resultMode.isDefault && supportedHeaderResults body
    | _ => body.leanFragment
  | body => body.leanFragment

/-- Compare two header binders' written modes via unified R3 mode accessors. -/
def sameHeaderBinderMode (a b : Binder) : Bool :=
  a.usage == b.usage &&
  a.isUnique == b.isUnique &&
  a.isBorrowed == b.isBorrowed &&
  a.resultMode.isUnique == b.resultMode.isUnique &&
  a.resultMode.isBorrowed == b.resultMode.isBorrowed

/-- Transport only matching written header modes from the subject's type
(`fBinders`) and value (`vf`) onto the equation RHS `rhs`. Under Ixon v5,
an `f.eq_def` run-table theorem's own Π binders carry default modes, so header
modes are checked between the subject's type and body (`fBinders` vs
`bodyBinders`) and are not compared against the theorem's binders (`R8`).
Refuse every body or domain annotation whose location cannot be preserved in
the selected RHS. -/
def equationBody (p : Program) (tf vf rhs : Term)
    (fBinders binders : List (Binder × Term)) : Except String Term := do
  if vf.leanFragment && tf.leanFragment then
    return binders.foldr (fun (_, d) acc => .lam {} d acc) rhs
  unless fBinders.length == tf.pis.1.length && supportedHeaderResults tf do
    throw "eqn-drops-contracts: partial or curried-result header is unsupported"
  let some (bodyBinders, rest) := peelLams binders.length vf
    | throw "eqn-drops-contracts: subject body has too few header lambdas"
  unless rest.leanFragment && rhs.leanFragment do
    throw "eqn-drops-contracts: body-internal contracts cannot be transported"
  unless (fBinders.zip (bodyBinders.zip binders)).all (fun ((b, d), ((vb, vd), (_, td))) =>
      sameHeaderBinderMode b vb &&
      d.leanFragment && vd.leanFragment && td.leanFragment &&
      domainEqv p d vd && domainEqv p d td) do
    throw "eqn-drops-contracts: header contracts or domains disagree"
  return fBinders.foldr (fun (b, d) acc =>
    .lam { b with rel := .rel, propWhen := .never } d acc) rhs

/-! ### Unconditional call analysis & non-cyclic `.eqn` guard (`FE-3`)

A dishonest producer may supply a valid reflexivity or self-loop equation
theorem (`f x = f x`, `f x = Nat.add (f x) 0`, `f x = if b then f x else f x`,
`f x = cast rfl (f x)`, or a mutual cycle `f x = g x`, `g x = f x`) to turn an
honest definition into a guaranteed infinite loop / stack bomb.

`uncondCalls` conservatively computes a list of constants unconditionally
invoked on every strict CBV execution path of a term `t`:
* lambdas, sorts, literals, variables, and Π types perform no calls;
* `let` evaluates its non-erased value and body; `proj` evaluates its receiver;
* β-redexes evaluate their strict arguments and body;
* branching combinators (`ite`, `dite`, `Decidable.byCases`, `cond`,
  `Bool.dcond`, recursors, `casesOn`) evaluate their scrutinee/major and
  **intersect** unconditional calls across all branches (peeling branch
  binders), so any honest recursive function with a base case has empty
  intersection;
* short-circuiting lazy combinators (`Bool.and`, `Bool.or`, `Option.getD`,
  `Option.or`, `Option.orElse`, `Ordering.then`) evaluate only their first
  (non-lazy) argument;
* `cast` / `Eq.mp` / `Eq.mpr` evaluate their transported value argument;
* ordinary applications evaluate all non-type, non-Prop, non-erased arguments.

`checkEqn` rejects any equation whose RHS equals its LHS or unconditionally
calls the subject `f`; `eqnTargetsAcyclic` further rejects mutual unconditional
cycles across `.eqn` and `.csimp` entries. -/

/-- Deduplicated union of two `CId` lists (kernel-evaluable). -/
def cidUnion (xs ys : List CId) : List CId :=
  ys.foldl (fun acc y => if acc.contains y then acc else y :: acc) xs

/-- Intersection of two `CId` lists. -/
def cidInter (xs ys : List CId) : List CId :=
  xs.filter ys.contains

/-- Intersection across a non-empty list of branch call lists; `[]` on empty. -/
def cidInterAll : List (List CId) → List CId
  | [] => []
  | [xs] => xs
  | xs :: rest => cidInter xs (cidInterAll rest)

/-- Peel up to `k` leading lambdas from `t`. -/
def peelUpToLams : Nat → Term → Term
  | 0, t => t
  | k + 1, .lam _ _ body => peelUpToLams k body
  | _ + 1, t => t

/-- Whether `c` is a `Prop`-valued inductive or definition (its type's codomain
is `Sort 0`). -/
def isPropHead (p : Program) (c : CId) : Bool :=
  match p.decl? c with
  | some (.induct _ _ _ _ ty _) => ty.pis.2 == .sort .zero
  | some (.defn _ _ _ ty _) => ty.pis.2 == .sort .zero
  | some (.thm _ _ ty _) => ty.pis.2 == .sort .zero
  | some (.axio _ _ ty) => ty.pis.2 == .sort .zero
  | _ => false

/-- Whether `dom` is an irrelevant domain (a `Sort`, a `Prop`-headed type, or
an application of a previously bound `Prop`-valued binder at de Bruijn indices
tracked in `propDepths`, given current binder depth `depth`). -/
def isIrrelDom (p : Program) (depth : Nat) (propDepths : List Nat) (dom : Term) : Bool :=
  let (_, cod) := dom.pis
  match cod with
  | .sort _ => true
  | _ =>
    match cod.spine.1 with
    | .const c _ => isPropHead p c
    | .var idx =>
      let extra := dom.pis.1.length
      if idx < extra then false
      else
        let outerIdx := idx - extra
        if outerIdx < depth then propDepths.contains (depth - 1 - outerIdx)
        else false
    | _ => false

/-- Whether `t` is a `Prop`-valued constant's result type (e.g. a proof constructor). -/
def isPropReturning (p : Program) (c : CId) : Bool :=
  match p.decl? c with
  | some (.ctor _ _ ind _ _ _ _) => isPropHead p ind
  | some d => isIrrelDom p 0 [] d.type.pis.2
  | none => false

/-- For each Π-binder of `ty`, whether the corresponding argument is relevant
(not erased, not a `Sort`, and not a `Prop`). -/
def relevantArgMaskGo (p : Program) (depth : Nat) (propDepths : List Nat) :
    Term → List Bool
  | .pi b dom cod =>
    let irrel := b.isErased || isIrrelDom p depth propDepths dom
    let isPropBinder := dom.pis.2 == .sort .zero
    let propDepths' := if isPropBinder then depth :: propDepths else propDepths
    (!irrel) :: relevantArgMaskGo p (depth + 1) propDepths' cod
  | _ => []

def relevantArgMask (p : Program) (c : CId) : List Bool :=
  match p.decl? c with
  | some d => relevantArgMaskGo p 0 [] d.type
  | none => []

/-- Quick check for whether `c` is a `T.casesOn` definition returning
`(np, ni, rules)` of its single-motive recursor (without full `checkCase`). -/
def casesOnShape (p : Program) (c : CId) : Option (Nat × Nat × List Rule) := do
  let (_, ty, value) ← safeDefn? p c
  unless ty.nodesLe maxTermNodes && value.nodesLe maxTermNodes do none
  let (binders, body) := value.lams
  let (head, args) := body.spine
  let .const r _ := head | none
  let .recr _ _ _ np nmot nmin ni _ rules _ ← p.decl? r | none
  unless nmot == 1 && rules.length == nmin do none
  let total := np + 1 + ni + 1 + nmin
  unless binders.length == total && args.length == total do none
  return (np, ni, rules)

/-- Quick check for whether `c` is a sparse `casesOn` definition, returning
`(majorIdx, arity)`. -/
def sparseCasesShape (p : Program) (c : CId) : Option (Nat × Nat) := do
  let (_, ty, value) ← safeDefn? p c
  unless ty.nodesLe maxTermNodes && value.nodesLe maxTermNodes do none
  let (binders, body) := value.lams
  let (head, args) := body.spine
  let .const r _ := head | none
  let .recr _ _ _ np nmot nmin ni _ rules _ ← p.decl? r | none
  unless nmot == 1 && rules.length == nmin do none
  let B := binders.length
  let arms := np + 1 + ni + 1
  unless arms < B && args.length == np + 1 + nmin + ni + 1 do none
  return (np + 1 + ni, B)

/-- Classification of pinned lazy constants for unconditional-call analysis:
`(arity, strictArgIndices, branchArgIndicesWithLamCount)`. -/
def lazyCallSpec (addr : Nat) : Option (Nat × List Nat × List (Nat × Nat)) :=
  if addr == 0x1c4df88ba829b7b808219c037f304dde11b0c9d8ca752713c15ed5493c5fd1cf ||
     addr == 0x62d3763d6be4318800f97360e1a400f65c588b383d8ea8853409a2be851e59a0 ||
     addr == 0x0a3a8bafdcf4b63bba16a27888ea3386f27eeb8585b86c5962e4f3a45fa398fe4f94b2649d95dfa02ae6586b6b1209f94d981a2333c6621bd38fd407050b2c31 then
    some (5, [2], [(3, 0), (4, 0)]) -- ite (v4.34.1 / v4.37.1 / v4.37.1 B2M16)
  else if addr == 0x1d157fb39979a14262b7c96f561a83d326dd2dd707b81691b9428116021fc695 ||
          addr == 0xe373d2dbaf8e2acc4dafe88c97f6fc70d0d7aece54c17fdbfaa20135f7c5293d ||
          addr == 0x004440d865b616059eed8830dbcb839b1aa56a2fc7718c4bef1a6aaff958fa5743ddbc2720daf5e09b0e8921c7ee845d835229b0b7b9a9eb8e3a64d9f02a578b then
    some (5, [2], [(3, 1), (4, 1)]) -- dite (v4.34.1 / v4.37.1 / v4.37.1 B2M16)
  else if addr == 0xc1e85af689a23980e3e15aa8a0783d66bf6098e69c6647c2de7f10b212bf6480 ||
          addr == 0x0ddd4bdcb234266204bb7a489dbf34c52d21eba3b3b7c2b5e389bdeb40fe8e86 ||
          addr == 0xc3ffb92aec9e4e4b3e5539afc6f12a84efdda72a2216cf0fe93b6aad04ab23ab972b5fa1dff89cc3399fd2336a2731345ae6a9e43c4423cd878b2fe0d608f225 then
    some (5, [2], [(3, 1), (4, 1)]) -- Decidable.byCases (v4.34.1 / v4.37.1 / v4.37.1 B2M16)
  else if addr == 0x559de6cf0d74533ecbc4626b11c44afca490bb8093f6d73fec4ce53e4e4834e0 ||
          addr == 0xb38ec1e545ad3d9f2fd077fc9163888f1f0a79899202c6b427c3b9dd0502727492fdc6e844fe0d1d93c714894e251ba70788baf9eb31c39bda58a3bc2bcc5ad9 then
    some (4, [1], [(2, 0), (3, 0)]) -- cond
  else if addr == 0xbdb78fb5445cba0cd32c073163e2639f73a799fb400a18e15d1c5d4b8a96afdd ||
          addr == 0x02e7f57b79a1c617d5aeb8d50ba8b422afda5df0b6c325301ec9a60f6501db22f38d66ea5babb7ff04b44a943bcf4b8ad46596cdbef7964081611a856f71c628 then
    some (4, [1], [(2, 1), (3, 1)]) -- Bool.dcond
  else if addr == 0xce948c1b65e29bed8a29906edf2c590ba1437fdeb0f05c56a440f04bdf6b7389 ||
          addr == 0x207828ca439dbd1ba681a6a52ef9ab12fe87433b00f5ffd2b7bc6c257fe91bfe ||
          addr == 0xa5fdd2b9dda72494da8456a3f5238df464d4c31b508f7d9f63d19b9f660a64f9 ||
          addr == 0xeda55fc8e9ad7ffde288ff95c372dae8d3aaa70428fbe251ac59341db4406472 ||
          addr == 0xd11d833e8aa2f04019eab97498e7836be293495c96adddee2530fdc5bce5c1ba ||
          addr == 0x61161f5793634266810f8e861297d15ccabbe8079c2e07e55f53a6bcd78f79d7 ||
          addr == 0x3926add4904c86b01c9f9f6dc63831f277bdf76b8675db706bf292fe49a1a6f77825437910964a73c4913f494ed0d5372473bfacd182e49d76f550cde07338fb ||
          addr == 0xc2a968efbc5916eb78edf721e923620779b2d24992013672f3cacf4cb6519195930fc886970c3ac261265a26916b961602c6ece86a352913b259407c894ce1be ||
          addr == 0xf3bd08ed1cadfd685320d8316bf51254ecfeb04ed48c3696f3ccb5cc048bfb1bdf47fca32a5f0453fa6d7b3c2cf8e57dd8c2b261ccb9faf3d71cda0d24ee54b4 ||
          addr == 0x600b1d6ac7596587ed395491a9295221e688c6878dafbedd096b80746d80962128c88fb6670dbffe14879a442c505b32b449cc814bedadc7639bb4e5cd43f8d5 ||
          addr == 0x486d61863a2b6bb5f5c97df6485018d33c9a0e9e35d9191009f996b4b138ba2bbeba004fdfedb72421c410c2e3d3959d63927e1f560f9adfcaaa786b2c66f04f then
    some (2, [0], []) -- Bool.and, Bool.Internal.and, Bool.or, Bool.Internal.or, Ordering.then
  else if addr == 0x3acceb9f17335493d53a4d0ca61358bc00fce8814b294913dfc4b16f6e2ad5f7 ||
          addr == 0x79144189ad3fa5b35b92ce28f38cbabb61f76d730bd9efcfce139c31ecc071a2 ||
          addr == 0xecb79859410b47e92d29163c23e4ab7f2d5ceccc2191da4d43802934c9199974 ||
          addr == 0x192090cf1dd19887ca7a50fb2a35c63d96549c2642b9585ee777712fa7f69b2c7d53000419297bfee75651517005b6b954011c4910626d9e0abd224b4ab10d8d ||
          addr == 0x70cf09c6562876ad1700066ee21fc7d46fdcf4eb1cb3552c773126930dd0b793593464939c7049606db8abde247012da3856027fd2122f19c0c7db3adcdde279 ||
          addr == 0x329f1f35f44c7a1d8ec31147bfbedc1df9d74d2be959caffbc7bb0414dfa5e10cbf23574845ada4a265aa87e4c788c00d61b3224fc9759664d47646827dd54ca then
    some (3, [1], []) -- Option.getD, Option.or, Option.orElse
  else if addr == 0x448d444158d5fd51384fe60e8678b0c2f7393fba59262815b50cf958bc697a1c ||
          addr == 0x5ff0d608be0093bb13e0ba60b412ea753a1ccfacc7d679223d71ceb1861bb0c2 ||
          addr == 0x6cf62aad82a62e546b6376835c12b7d7eb8e1de63ccc01585af8c8739db941f09580bac1b05d88ce1bc97c3a43cc35ad026280c570aa459b6410e0e22591edb7 ||
          addr == 0xa89c752019aa7463544a353439478f146017475603d0817f81817312c9a5a168d688796a250e1aafe2dc6b440f57240283132fb2c1159404d5103bf458b0b7f3 then
    some (4, [3], []) -- cast, Eq.mp, Eq.mpr
  else
    match Pinned.allLazyPins.find? (·.1 == addr) with
    | some (_, arity) => some (arity, [], [])
    | none => none

/-- Extract the `i`-th argument term from a spine `args`, if present. -/
def spineArg? (args : List (Term × Mode × Rel)) (i : Nat) : Option Term :=
  (args[i]?).map (·.1)

/-- IH count of a recursor rule: its `rhs` is `λ ps motives minors fields.
app* #minor (fields ++ ihs)`. -/
def ruleIhs (np nmot nmin j : Nat) (rule : Rule) : Option Nat :=
  let (binders, body) := rule.rhs.lams
  let total := np + nmot + nmin + rule.fields
  if binders.length != total then none else
  let (head, args) := body.spine
  -- The minor for rule `j` is binder `np + nmot + j`.
  match head with
  | .var i =>
    if i == total - 1 - (np + nmot + j) && args.length ≥ rule.fields then
      some (args.length - rule.fields)
    else none
  | _ => none

/-- Peel up to `k` leading λs, returning `(peeledCount, inner)`. -/
def peelUpToLamsD : Nat → Term → Nat × Term
  | 0, t => (0, t)
  | k + 1, .lam _ _ body =>
    let (d, inner) := peelUpToLamsD k body
    (d + 1, inner)
  | _ + 1, t => (0, t)

/-- Whether `a` is a bare LHS parameter variable (at local binder depth `depth`
under `nParams` LHS universal binders) or a type-level term carrying no
computational reduction. -/
def isTrivialEqnArg (depth nParams : Nat) : Term → Bool
  | .var i => decide (depth ≤ i && i < depth + nParams)
  | .sort _ | .pi .. => true
  | _ => false

/-- Whether every relevant strict argument of `c` in `args` is a bare LHS
parameter variable (or type-level), i.e., a non-reducing call (`f x = f x`,
`f x y = f y x`, `f x = g x`, etc.), while permitting genuine changing-argument
recursion such as `partial_fixpoint` (`spin n = spin (n + 1)`). -/
def isTrivialCall (p : Program) (depth nParams : Nat) (c : CId)
    (args : List (Term × Mode × Rel)) : Bool :=
  let mask := relevantArgMask p c
  args.zipIdx.all fun ((a, m, r), i) =>
    let rel := (mask[i]?).getD true
    !rel || m == .byName || r.alwaysIrr || isTrivialEqnArg depth nParams a

/-- Constants unconditionally invoked on every strict CBV path of `t` with
non-reducing (bare LHS parameter) arguments (`FE-3`). Structural on `fuel` for
kernel-evaluable (`D17`) reduction. -/
def uncondCalls (p : Program) (nParams : Nat) : Nat → Nat → Term → List CId
  | 0, _, _ => []
  | fuel + 1, depth, t =>
    match t with
    | .var _ | .sort _ | .natLit _ | .strLit _ | .pi .. | .lam .. => []
    | .const c _ => [c]
    | .proj _ _ e => uncondCalls p nParams fuel depth e
    | .letE _ lm r _ val body =>
      let bodyCalls := uncondCalls p nParams fuel (depth + 1) body
      if lm.binderMode.isErased || r.alwaysIrr then bodyCalls
      else cidUnion (uncondCalls p nParams fuel depth val) bodyCalls
    | .app .. =>
      let (head, args) := t.spine
      match head with
      | .lam .. =>
        -- β-redex `(λ x₁ … xₖ. inner) a₁ … aₘ`
        let (lams, inner) := head.lams
        let nApplied := Nat.min lams.length args.length
        let appliedCalls := (lams.take nApplied).zip (args.take nApplied) |>.foldl
          (fun acc ((b, _), (a, m, r)) =>
            if b.isErased || m == .byName || r.alwaysIrr then acc
            else cidUnion acc (uncondCalls p nParams fuel depth a)) []
        let extraCalls := (args.drop nApplied).foldl
          (fun acc (a, m, r) =>
            if m == .byName || r.alwaysIrr then acc
            else cidUnion acc (uncondCalls p nParams fuel depth a)) []
        let bodyCalls :=
          if args.length ≥ lams.length then uncondCalls p nParams fuel (depth + lams.length) inner
          else []
        cidUnion (cidUnion appliedCalls bodyCalls) extraCalls
      | .const c _ =>
        if isPropReturning p c then []
        else
          let headCall := if isTrivialCall p depth nParams c args then [c] else []
          let extraFrom := fun (k : Nat) =>
            (args.drop k).foldl (fun acc (a, m, r) =>
              if m == .byName || r.alwaysIrr then acc
              else cidUnion acc (uncondCalls p nParams fuel depth a)) []
          match lazyCallSpec (Pinned.addrNat (p.addr c)) with
          | some (arity, strictIdxs, branches) =>
            let strictCalls := strictIdxs.foldl (fun acc i =>
              match spineArg? args i with
              | some a => cidUnion acc (uncondCalls p nParams fuel depth a)
              | none => acc) headCall
            let branchCalls :=
              if args.length ≥ arity && !branches.isEmpty then
                cidInterAll (branches.map fun (i, lams) =>
                  match spineArg? args i with
                  | some a =>
                    let (d, inner) := peelUpToLamsD lams a
                    uncondCalls p nParams fuel (depth + d) inner
                  | none => [])
              else []
            cidUnion (cidUnion strictCalls branchCalls) (extraFrom arity)
          | none =>
            match p.decl? c with
            | some (.recr _ _ _ np nmot nmin ni _ rules _) =>
              let arity := np + nmot + nmin + ni + 1
              if nmot == 1 && rules.length == nmin && args.length ≥ arity then
                let majorCalls := match spineArg? args (np + 1 + nmin + ni) with
                  | some m => uncondCalls p nParams fuel depth m
                  | none => []
                let branchCalls :=
                  if nmin == 0 then []
                  else
                    cidInterAll (rules.zipIdx.map fun (rule, j) =>
                      match spineArg? args (np + 1 + j) with
                      | some m =>
                        let ihs := (ruleIhs np 1 nmin j rule).getD 0
                        let (d, inner) := peelUpToLamsD (rule.fields + ihs) m
                        uncondCalls p nParams fuel (depth + d) inner
                      | none => [])
                cidUnion (cidUnion (cidUnion headCall majorCalls) branchCalls) (extraFrom arity)
              else headCall
            | _ =>
              match casesOnShape p c with
              | some (np, ni, rules) =>
                let m := rules.length
                let arity := np + 1 + ni + 1 + m
                if args.length ≥ arity then
                  let majorCalls := match spineArg? args (np + 1 + ni) with
                    | some maj => uncondCalls p nParams fuel depth maj
                    | none => []
                  let branchCalls :=
                    if m == 0 then []
                    else
                      cidInterAll (rules.zipIdx.map fun (rule, j) =>
                        match spineArg? args (np + 1 + ni + 1 + j) with
                        | some arm =>
                          let (d, inner) := peelUpToLamsD rule.fields arm
                          uncondCalls p nParams fuel (depth + d) inner
                        | none => [])
                  cidUnion (cidUnion (cidUnion headCall majorCalls) branchCalls) (extraFrom arity)
                else headCall
              | none =>
                match sparseCasesShape p c with
                | some (majorIdx, arity) =>
                  if args.length ≥ arity then
                    let majorCalls := match spineArg? args majorIdx with
                      | some maj => uncondCalls p nParams fuel depth maj
                      | none => []
                    cidUnion (cidUnion headCall majorCalls) (extraFrom arity)
                  else headCall
                | none =>
                  let mask := relevantArgMask p c
                  let argCalls := args.zipIdx.foldl (fun acc ((a, m, r), i) =>
                    let rel := (mask[i]?).getD true
                    if !rel || m == .byName || r.alwaysIrr then acc
                    else cidUnion acc (uncondCalls p nParams fuel depth a)) headCall
                  argCalls
      | _ =>
        let headCalls := uncondCalls p nParams fuel depth head
        args.foldl (fun acc (a, m, r) =>
          if m == .byName || r.alwaysIrr then acc
          else cidUnion acc (uncondCalls p nParams fuel depth a)) headCalls

/-- Unconditional non-reducing `.eqn`/`.csimp` callees of constant `cur` under `resolve`. -/
def eqnSuccs (p : Program) (resolve : NatMap Resolve) (cur : CId) : List CId :=
  match resolve.get? cur with
  | some (.csimp g _ _) => [g]
  | some (.eqn thm body) =>
    match p.decl? thm with
    | some (.thm .safe _ tθ _) =>
      let k := tθ.pis.1.length
      match peelLams k body with
      | some (_, rhs) =>
        (uncondCalls p k maxTermNodes 0 rhs).filter fun g =>
          match resolve.get? g with
          | some (.eqn ..) | some (.csimp ..) => true
          | _ => false
      | none => []
    | _ => []
  | _ => []

/-- DFS acyclicity check from `start` through unconditional `.eqn`/`.csimp`
call edges in `resolve` (`false` if `start` is reachable from itself or fuel
runs out). -/
def eqnAcyclicDfs (p : Program) (resolve : NatMap Resolve) (start : CId) :
    Nat → List CId → NatSet → Bool
  | 0, _, _ => false
  | _, [], _ => true
  | fuel + 1, cur :: rest, seen =>
    if seen.contains cur then
      eqnAcyclicDfs p resolve start fuel rest seen
    else
      let succs := eqnSuccs p resolve cur
      if succs.contains start then false
      else
        let next := succs.filter fun g => !seen.contains g && !rest.contains g
        eqnAcyclicDfs p resolve start fuel (next ++ rest) (seen.insert cur)

/-- True iff `start` has no unconditional `.eqn`/`.csimp` call cycle back to
itself (`FE-3`). -/
def eqnAcyclic (p : Program) (resolve : NatMap Resolve) (start : CId) : Bool :=
  eqnAcyclicDfs p resolve start (p.size * 2 + 16) [start] .leaf

/-- Check `eqn f thm` and build the entry body `λ xs. rhs` (checks 1–5 plus
the `FE-3` non-cyclic unfolding guard). -/
def checkEqn (p : Program) (f thm : CId) : Except String Resolve := do
  let some (n, tf, vf) := safeDefn? p f
    | throw "eqn: the subject is not a safe definition"
  let some (.thm .safe n' tθ _vθ) := p.decl? thm
    | throw "eqn: the equation is not a safe theorem"
  if p.byStatement.contains thm then
    throw "eqn: the equation was read by its statement; its proof is not in the program"
  unless tf.nodesLe maxTermNodes && vf.nodesLe maxBodyNodes &&
      tθ.nodesLe maxTermNodes do
    throw "eqn: term exceeds node budget"
  checkAxiomClosure p thm
  unless n == n' do throw "eqn: universe parameter counts differ"
  let (binders, body) := tθ.pis
  let some (b, lhs, rhs) := eqApp? p body
    | throw "eqn: the theorem is not a Π-telescope over Eq"
  let k := binders.length
  let expectedLhs := Term.mkApps (.const f (paramUnivs n))
    ((boundVars k).map (·, Mode.strict, Rel.rel))
  unless lhs.eqv expectedLhs do
    throw "eqn: the left-hand side is not f applied to the bound variables in order"
  if rhs.eqv expectedLhs then
    throw "eqn: trivial self-cyclic equation (right-hand side equals left-hand side)"
  if rhs.mentions f && (uncondCalls p k maxTermNodes 0 rhs).contains f then
    throw "eqn: non-reducing self-cyclic equation (right-hand side unconditionally calls subject)"
  let some (fBinders, fBody) := peelPis k tf
    | throw "eqn: the subject's type has fewer binders than the equation"
  unless (fBinders.zip binders).all (fun ((_, a), (_, a')) => domainEqv p a a') do
    throw "eqn: binder domains differ from the subject's type"
  unless domainEqv p fBody b do throw "eqn: the equation's type differs from the subject's result"
  let body ← equationBody p tf vf rhs fBinders binders
  return .eqn thm body

/-- Cached `checkEqn` threading a per-program `RefsCache` into `checkAxiomClosureC`. -/
def checkEqnC (p : Program) (cache : RefsCache) (f thm : CId) :
    Except String Resolve × RefsCache :=
  match safeDefn? p f with
  | none => (.error "eqn: the subject is not a safe definition", cache)
  | some (n, tf, vf) =>
    match p.decl? thm with
    | some (.thm .safe n' tθ _vθ) =>
      if p.byStatement.contains thm then
        (.error "eqn: the equation was read by its statement; its proof is not in the program", cache)
      else if !(tf.nodesLe maxTermNodes && vf.nodesLe maxBodyNodes && tθ.nodesLe maxTermNodes) then
        (.error "eqn: term exceeds node budget", cache)
      else
        let (axRes, cache') := checkAxiomClosureC p cache thm
        let res : Except String Resolve := do
          axRes
          unless n == n' do throw "eqn: universe parameter counts differ"
          let (binders, body) := tθ.pis
          let some (b, lhs, rhs) := eqApp? p body
            | throw "eqn: the theorem is not a Π-telescope over Eq"
          let k := binders.length
          let expectedLhs := Term.mkApps (.const f (paramUnivs n))
            ((boundVars k).map (·, Mode.strict, Rel.rel))
          unless lhs.eqv expectedLhs do
            throw "eqn: the left-hand side is not f applied to the bound variables in order"
          if rhs.eqv expectedLhs then
            throw "eqn: trivial self-cyclic equation (right-hand side equals left-hand side)"
          if rhs.mentions f && (uncondCalls p k maxTermNodes 0 rhs).contains f then
            throw "eqn: non-reducing self-cyclic equation (right-hand side unconditionally calls subject)"
          let some (fBinders, fBody) := peelPis k tf
            | throw "eqn: the subject's type has fewer binders than the equation"
          unless (fBinders.zip binders).all (fun ((_, a), (_, a')) => domainEqv p a a') do
            throw "eqn: binder domains differ from the subject's type"
          unless domainEqv p fBody b do
            throw "eqn: the equation's type differs from the subject's result"
          let body ← equationBody p tf vf rhs fBinders binders
          return .eqn thm body
        (res, cache')
    | _ => (.error "eqn: the equation is not a safe theorem", cache)

theorem checkEqnC_eq (p : Program) (cache : RefsCache) (f thm : CId)
    (hcache : RefsCacheOk p cache) :
    (checkEqnC p cache f thm).1 = checkEqn p f thm ∧
      RefsCacheOk p (checkEqnC p cache f thm).2 := by
  unfold checkEqnC checkEqn
  cases safeDefn? p f with
  | none => exact ⟨rfl, hcache⟩
  | some s =>
    obtain ⟨n, tf, vf⟩ := s
    cases p.decl? thm with
    | none => exact ⟨rfl, hcache⟩
    | some d =>
      cases d with
      | thm sf n' tθ vθ =>
        cases sf with
        | safe =>
          dsimp only
          by_cases hbs : p.byStatement.contains thm = true
          · simp [hbs, hcache, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
          · simp only [hbs, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, bind, Except.bind]
            by_cases hnd : (tf.nodesLe maxTermNodes && vf.nodesLe maxBodyNodes &&
                tθ.nodesLe maxTermNodes) = true
            · simp only [hnd, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              have hax := checkAxiomClosureC_eq p cache thm hcache
              generalize hpair : checkAxiomClosureC p cache thm = pair at hax ⊢
              obtain ⟨axRes, cache'⟩ := pair
              dsimp only at hax ⊢
              rw [hax.1]
              exact ⟨rfl, hax.2⟩
            · simp [hnd, hcache, throw, throwThe, MonadExceptOf.throw]
        | unsaf | part => exact ⟨rfl, hcache⟩
      | _ => exact ⟨rfl, hcache⟩

/-! ## `csimp` -/

/-- Check `csimp f g thm`: `thm : @f = @g` exactly. The target's own
admissibility and acyclicity are checked by `Table.Build`. -/
def checkCsimp (p : Program) (f g thm : CId) : Except String Resolve := do
  let some (n, tf, _vf) := safeDefn? p f
    | throw "csimp: the subject is not a safe definition"
  let some (.thm .safe n' tθ _vθ) := p.decl? thm
    | throw "csimp: the theorem is not a safe theorem"
  if p.byStatement.contains thm then
    throw "csimp: the theorem was read by its statement; its proof is not in the program"
  unless tf.nodesLe maxTermNodes && tθ.nodesLe maxTermNodes do
    throw "csimp: term exceeds node budget"
  checkAxiomClosure p thm
  unless n == n' do throw "csimp: universe parameter counts differ"
  unless g != f do throw "csimp: the target is the subject"
  let some (ty, lhs, rhs) := eqApp? p tθ
    | throw "csimp: the theorem is not an equation between constants"
  unless ty.eqv tf do throw "csimp: the equation's type is not the subject's type"
  unless lhs.eqv (.const f (paramUnivs n)) do throw "csimp: the left side is not @f"
  match rhs with
  | .const g' vs =>
    if g' == g then return .csimp g vs thm
    else throw "csimp: the right side is not @g"
  | _ => throw "csimp: the right side is not a constant"

/-- Cached `checkCsimp` threading a per-program `RefsCache` into `checkAxiomClosureC`. -/
def checkCsimpC (p : Program) (cache : RefsCache) (f g thm : CId) :
    Except String Resolve × RefsCache :=
  match safeDefn? p f with
  | none => (.error "csimp: the subject is not a safe definition", cache)
  | some (n, tf, _vf) =>
    match p.decl? thm with
    | some (.thm .safe n' tθ _vθ) =>
      if p.byStatement.contains thm then
        (.error "csimp: the theorem was read by its statement; its proof is not in the program", cache)
      else if !(tf.nodesLe maxTermNodes && tθ.nodesLe maxTermNodes) then
        (.error "csimp: term exceeds node budget", cache)
      else
        let (axRes, cache') := checkAxiomClosureC p cache thm
        let res : Except String Resolve := do
          axRes
          unless n == n' do throw "csimp: universe parameter counts differ"
          unless g != f do throw "csimp: the target is the subject"
          let some (ty, lhs, rhs) := eqApp? p tθ
            | throw "csimp: the theorem is not an equation between constants"
          unless ty.eqv tf do throw "csimp: the equation's type is not the subject's type"
          unless lhs.eqv (.const f (paramUnivs n)) do throw "csimp: the left side is not @f"
          match rhs with
          | .const g' vs =>
            if g' == g then return .csimp g vs thm
            else throw "csimp: the right side is not @g"
          | _ => throw "csimp: the right side is not a constant"
        (res, cache')
    | _ => (.error "csimp: the theorem is not a safe theorem", cache)

theorem checkCsimpC_eq (p : Program) (cache : RefsCache) (f g thm : CId)
    (hcache : RefsCacheOk p cache) :
    (checkCsimpC p cache f g thm).1 = checkCsimp p f g thm ∧
      RefsCacheOk p (checkCsimpC p cache f g thm).2 := by
  unfold checkCsimpC checkCsimp
  cases safeDefn? p f with
  | none => exact ⟨rfl, hcache⟩
  | some s =>
    obtain ⟨n, tf, vf⟩ := s
    cases p.decl? thm with
    | none => exact ⟨rfl, hcache⟩
    | some d =>
      cases d with
      | thm sf n' tθ vθ =>
        cases sf with
        | safe =>
          dsimp only
          by_cases hbs : p.byStatement.contains thm = true
          · simp [hbs, hcache, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
          · simp only [hbs, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, bind, Except.bind]
            by_cases hnd : (tf.nodesLe maxTermNodes && tθ.nodesLe maxTermNodes) = true
            · simp only [hnd, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              have hax := checkAxiomClosureC_eq p cache thm hcache
              generalize hpair : checkAxiomClosureC p cache thm = pair at hax ⊢
              obtain ⟨axRes, cache'⟩ := pair
              dsimp only at hax ⊢
              rw [hax.1]
              exact ⟨rfl, hax.2⟩
            · simp [hnd, hcache, throw, throwThe, MonadExceptOf.throw]
        | unsaf | part => exact ⟨rfl, hcache⟩
      | _ => exact ⟨rfl, hcache⟩

/-- Follow `csimp` redirects from `cur` for at most `fuel` steps; `false` if
the chain revisits `start` or runs out (structural on the fuel). -/
def csimpChainF (resolve : NatMap Resolve) (start : CId) : Nat → CId → Bool
  | 0, _ => false
  | fuel + 1, cur =>
    match resolve.get? cur with
    | some (.csimp g _ _) => if g == start then false else csimpChainF resolve start fuel g
    | _ => true

/-- Follow `csimp` redirects; `false` if a chain revisits a constant (`n`:
the program size, a bound on any acyclic chain). -/
def csimpAcyclic (resolve : NatMap Resolve) (n : Nat) (start : CId) : Bool :=
  csimpChainF resolve start (n + 1) start

/-! ## `case` -/

/-- The first position in `is` whose check fails. -/
def firstFailing (is : List Nat) (ok : Nat → Bool) : Option Nat := is.find? (!ok ·)

/-- One minor wrapper of `case` (rule `j`): `λ fields ihs. #minor fields`. -/
def checkCaseMinor (np ni m total : Nat) (argAt : Nat → Term) (j : Nat) (rule : Rule) :
    Except String Unit := do
  let some ihs := ruleIhs np 1 m j rule | throw s!"case: rule {j} has no minor-application shape"
  let f := rule.fields
  let (wBinders, wBody) := (argAt (np + 1 + j)).lams
  unless wBinders.length == f + ihs do throw s!"case: minor wrapper {j} has the wrong arity"
  let minorIdx := (total - 1 - (np + 1 + ni + 1 + j)) + f + ihs
  let expected := Term.mkApps (.var minorIdx)
    ((List.range f).map fun i => (Term.var (f + ihs - 1 - i), Mode.strict, Rel.rel))
  unless wBody.eqv expected do throw s!"case: minor wrapper {j} is not the minor on its fields"

/-- The minor wrappers of rules `j, j+1, …` in order (structural on the rules). -/
def checkCaseMinors (np ni m total : Nat) (argAt : Nat → Term) :
    Nat → List Rule → Except String Unit
  | _, [] => pure ()
  | j, rule :: rules => do
    checkCaseMinor np ni m total argAt j rule
    checkCaseMinors np ni m total argAt (j + 1) rules

/-- Check `case T` with key `T.casesOn`. Returns the recursor. -/
def checkCase (p : Program) (key : CId) : Except String Resolve := do
  let some (n, ty, value) := safeDefn? p key
    | throw "case: the key is not a safe definition"
  unless ty.nodesLe maxTermNodes && value.nodesLe maxTermNodes do
    throw "case: term exceeds node budget"
  let (binders, body) := value.lams
  let (head, args) := body.spine
  let .const r us := head | throw "case: the body is not a recursor spine"
  let some (.recr _ _ rl np nmot nmin ni _ rules rty) := p.decl? r
    | throw "case: the head is not a recursor"
  unless rty.nodesLe maxTermNodes && rules.all (fun rule => rule.rhs.nodesLe maxTermNodes) do
    throw "case: recursor exceeds node budget"
  unless nmot == 1 do throw "case: mutual casesOn stays on δ"
  unless rl == n && us == paramUnivs n do throw "case: recursor levels are not the key's"
  unless rules.length == nmin do throw "case: rules and minors differ"
  let m := nmin
  let total := np + 1 + ni + 1 + m
  unless binders.length == total do throw "case: wrong binder count"
  unless args.length == total do throw "case: wrong argument count"
  let bvar := fun (q : Nat) => Term.var (total - 1 - q)
  let argAt := fun (i : Nat) => (args[i]?.map (·.1)).getD (.natLit 0)
  if let some i := firstFailing (List.range np) fun i => (argAt i).eqv (bvar i) then
    throw s!"case: parameter {i} out of place"
  unless (argAt np).eqv (bvar np) do throw "case: motive out of place"
  if let some i := firstFailing (List.range ni) fun i =>
      (argAt (np + 1 + m + i)).eqv (bvar (np + 1 + i)) then
    throw s!"case: index {i} out of place"
  unless (argAt (np + 1 + m + ni)).eqv (bvar (np + 1 + ni)) do
    throw "case: major out of place"
  checkCaseMinors np ni m total argAt 0 rules
  return .case r

/-! ## Sparse `casesOn`

Lean elaborates a `match` that names some constructors and ends in a catch-all
through a definition it generates per program, `T…._sparseCasesOn_N`
(`Lean.Meta.mkSparseCasesOn`): one argument per named constructor (an *arm*),
then the catch-all's continuation. Lean's code generator compiles it as a
`cases`, so an arm runs only when its constructor is chosen; read as an
ordinary definition, its arms are arguments SrcEval evaluates first. A `lazy`
row passes them by name. The closure is anonymous, so the definition is
recognised by its shape, as a `case` entry is. -/

/-- The occurrences of the variable `i` in the value positions of `t`: all but
a binder's domain, a Π and a `let`'s type, which are types and never evaluated
(structural). -/
def valueUses : Term → Nat → Nat
  | .var j, i => if j == i then 1 else 0
  | .app f a _ _, i => valueUses f i + valueUses a i
  | .lam _ _ t, i => valueUses t (i + 1)
  | .letE _ _ _ _ v b, i => valueUses v i + valueUses b (i + 1)
  | .proj _ _ e, i => valueUses e i
  | _, _ => 0

/-- Every variable of `t` is bound inside it, `d` binders in (structural). -/
def closedUnder : Term → Nat → Bool
  | .var j, d => j < d
  | .app f a _ _, d => closedUnder f d && closedUnder a d
  | .lam _ dom t, d | .pi _ dom t, d => closedUnder dom d && closedUnder t (d + 1)
  | .letE _ _ _ ty v b, d => closedUnder ty d && closedUnder v d && closedUnder b (d + 1)
  | .proj _ _ e, d => closedUnder e d
  | _, _ => true

/-- One minor of a sparse casesOn, for a constructor of `f` fields and `ihs`
IHs, under the definition's `B` binders, the arms being those from `arms` on:
`some (some q)` for `λ fields ihs else. arm fields` (the arm binder `q` applied
to the fields in order), `some none` for `λ fields ihs else. else h` with `h`
closed (the catch-all applied to Lean's proof that the constructor is not a
named one), `none` for anything else. -/
def sparseMinor (B arms f ihs : Nat) (minor : Term) : Option (Option Nat) :=
  let (ws, body) := minor.lams
  let m := f + ihs + 1
  if ws.length != m then none else
  match body.spine with
  | (.var 0, [(h, _, _)]) => if closedUnder h 0 then some none else none
  | (.var v, args) =>
    if m ≤ v && v - m < B - arms && args.length == f &&
        args.zipIdx.all (fun ((a, _, _), i) => a.eqv (.var (f + ihs - i))) then
      some (some (B - 1 - (v - m)))
    else none
  | _ => none

/-- The minors of rules `j, j+1, …` (structural on the rules): the arm binder
each named constructor's minor applies, in rule order. -/
def sparseMinors (np nmin B arms : Nat) (argAt : Nat → Term) :
    Nat → List Rule → Except String (List Nat)
  | _, [] => pure []
  | j, rule :: rules => do
    let some ihs := ruleIhs np 1 nmin j rule
      | throw s!"sparse: rule {j} has no minor-application shape"
    let here ← match sparseMinor B arms rule.fields ihs (argAt (np + 1 + j)) with
      | some q => pure q
      | none => throw s!"sparse: minor {j} is neither an arm on its fields nor the catch-all on a proof"
    let rest ← sparseMinors np nmin B arms argAt (j + 1) rules
    pure (match here with | some q => q :: rest | none => rest)

/-- Check that `f` is a sparse casesOn as `Lean.Meta.mkSparseCasesOn` writes
it, and return its binder count, the arity of its `lazy` row:

    λ params motive indices major arm₁ … armₖ.            (k ≥ 1)
      T.rec params motive' minor₀ … minorₙ₋₁ indices major

`T.rec` a single-motive recursor at the definition's levels; the parameters,
indices and major the definition's own binders, in place; every minor of one of
`sparseMinor`'s two forms, the named constructors' minors applying each arm
binder once. And every binder but the motive occurs at most once in a value
position of the body (`valueUses`; in this shape, exactly once), so a by-name
argument is evaluated at most once, and an arm whose constructor is not chosen
not at all. Recomputed from the definition wherever a `lazy` row is checked. -/
def checkSparseCases (p : Program) (f : CId) : Except String Nat := do
  let some (n, ty, value) := safeDefn? p f | throw "sparse: not a safe definition"
  unless ty.nodesLe maxTermNodes && value.nodesLe maxTermNodes do
    throw "sparse: term exceeds node budget"
  let (binders, body) := value.lams
  let (head, args) := body.spine
  let .const r us := head | throw "sparse: the body is not a recursor spine"
  let some (.recr _ _ rl np nmot nmin ni _ rules rty) := p.decl? r
    | throw "sparse: the head is not a recursor"
  unless rty.nodesLe maxTermNodes && rules.all (fun rule => rule.rhs.nodesLe maxTermNodes) do
    throw "sparse: recursor exceeds node budget"
  unless nmot == 1 do throw "sparse: not a single-motive recursor"
  unless rl == n && us == paramUnivs n do throw "sparse: recursor levels are not the definition's"
  unless rules.length == nmin do throw "sparse: rules and minors differ"
  let B := binders.length
  let arms := np + 1 + ni + 1
  unless arms < B do throw "sparse: no arm binder after the major"
  unless args.length == np + 1 + nmin + ni + 1 do throw "sparse: wrong argument count"
  let bvar := fun (q : Nat) => Term.var (B - 1 - q)
  let argAt := fun (i : Nat) => (args[i]?.map (·.1)).getD (.natLit 0)
  if let some i := firstFailing (List.range np) fun i => (argAt i).eqv (bvar i) then
    throw s!"sparse: parameter {i} out of place"
  if let some i := firstFailing (List.range ni) fun i =>
      (argAt (np + 1 + nmin + i)).eqv (bvar (np + 1 + i)) then
    throw s!"sparse: index {i} out of place"
  unless (argAt (np + 1 + nmin + ni)).eqv (bvar (np + 1 + ni)) do
    throw "sparse: major out of place"
  let used ← sparseMinors np nmin B arms argAt 0 rules
  unless used.length == B - arms &&
      (List.range (B - arms)).all (fun i => used.contains (arms + i)) do
    throw "sparse: the named constructors' minors do not apply each arm once"
  if let some q := firstFailing (List.range B) fun q =>
      q == np || decide (valueUses body (B - 1 - q) ≤ 1) then
    throw s!"sparse: binder {q} is used more than once"
  return B

/-! ## `lazy`, `inline`, `prim` -/

/-- A pinned `lazy` row (`Pinned.allLazyPins`): the constant's address with this
arity. Addresses are content hashes, checked when the closure is read. -/
def pinnedLazy (p : Program) (f : CId) (arity : Nat) : Bool :=
  Pinned.allLazyPins.contains (Pinned.addrNat (p.addr f), arity)

/-- A `lazy` entry: a safe definition with at least `arity` leading λs that is
a pinned row (`pinnedLazy`) or a sparse casesOn of `arity` binders
(`checkSparseCases`), and nothing else. `Table.build`, `Table.validate` and
`Table.ofCert` all check a `lazy` row with this function, so no proposal or
certificate passes another definition's arguments by name. -/
def checkLazy (p : Program) (f : CId) (arity : Nat) : Except String Unit := do
  let some (_, ty, value) := safeDefn? p f | throw "lazy: not a safe definition"
  unless ty.nodesLe maxTermNodes && value.nodesLe maxTermNodes do
    throw "lazy: term exceeds node budget"
  unless arity ≥ 1 && value.lamCount ≥ arity do throw "lazy: too few leading λs"
  unless pinnedLazy p f arity do
    match checkSparseCases p f with
    | .ok b =>
      unless b == arity do
        throw s!"lazy: not a pinned row, and a sparse casesOn of {b} binders, not {arity}"
    | .error msg => throw s!"lazy: not a pinned row, and not a sparse casesOn ({msg})"

def checkInline (p : Program) (f : CId) (cap : Nat) : Except String Unit := do
  let some (_, ty, value) := safeDefn? p f | throw "inline: not a safe definition"
  unless ty.nodesLe maxTermNodes do throw "inline: type exceeds node budget"
  unless cap ≤ maxTermNodes && value.nodesLe cap do throw "inline: over the size cap"
  if value.mentions f then throw "inline: self-referential"

/-- `Nat → Nat → Nat`, `Nat → Nat → Bool` or `Nat → Nat` over the pinned
types, by the operation's arity and result. -/
def checkPrim (p : Program) (f : CId) (op : PrimOp) (enabled : List PrimOp) :
    Except String Unit := do
  unless enabled.contains op do throw s!"prim: {op.name} is not in the configured set"
  unless some (Pinned.addrNat (p.addr f)) == p.known.pins.prim? op do
    throw "prim: the address is not the pinned one"
  let some natId := p.known.nat | throw "prim: Nat is absent"
  let nat := Term.const natId []
  let result ← if op.isPredicate then
      match p.known.bool with
      | some b => pure (Term.const b [])
      | none => throw "prim: Bool is absent"
    else pure nat
  let expected := if op.arity == 1 then Term.pi {} nat result
    else Term.pi {} nat (Term.pi {} nat result)
  let some d := p.decl? f | throw "prim: missing declaration"
  unless d.type.nodesLe maxTermNodes do throw "prim: type exceeds node budget"
  unless d.type.eqv expected do throw s!"prim: {op.name} does not have the primitive type"

/-! ## Derived `RecKind` -/

/-- Derive a recursor's kind (per profile as D18 asks): `empty` with no
rules; for a single-rule recursor of a family whose type ends in `sort u`,
`subsingleton when` with `when` the zero condition of `u` over the
recursor's own universe parameters (read through the major's universe
arguments), each field read from the constructor index that is exactly that
field, or a proof; `ordinary` otherwise (and where `when` fails). Lean's
large-elimination criterion makes the non-index fields propositions whenever
the recursor can eliminate into a relevant motive. -/
def deriveRecKind (p : Program) (r : CId) : Option RecKind := do
  let .recr _ _ _ _ _ _ _ ind rules recTy ← p.decl? r | none
  unless recTy.nodesLe maxTermNodes && rules.all (fun rule => rule.rhs.nodesLe maxTermNodes) do none
  if rules.isEmpty then return .empty
  let .induct _ _ _ _ indTy _ ← p.decl? ind | none
  unless indTy.nodesLe maxTermNodes do none
  let .sort u := indTy.pis.2 | return .ordinary
  let some us := p.majorUnivs r | return .ordinary
  let when := ((zeroCond u).inst us).dedup
  if when == .never || rules.length != 1 then return .ordinary
  let rule ← rules.head?
  let .ctor _ _ _ _ np nf ctorTy ← p.decl? rule.ctor | none
  unless ctorTy.nodesLe maxTermNodes do none
  let (_, result) := ctorTy.pis
  let indices := (result.spine.2.map (·.1)).drop np
  let fields := (List.range nf).map fun j =>
    match indices.findIdx? (·.eqv (.var (nf - 1 - j))) with
    | some i => FieldSrc.index i
    | none => FieldSrc.proof
  return .subsingleton when fields

end IxCC.Src.Table

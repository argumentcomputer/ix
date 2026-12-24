/-
  The compiled tiered construction.

  `@[csimp]` replaces a call only in code compiled after the replacement
  theorem, so the fast parts proved equal in the modules this one imports
  (`Exact.TierFast` for `firstTier`, `Exact.PinnedFast` for `pinnedOrder`,
  `Exact.KnapsackFast` for `uniformKnapsack`) do not reach `allocate`,
  `tieredAtWidth`, `canonicalTieredCore`, `canonicalTieredExpanded` and
  `optimizeUniformExpanded`, which `Exact.Tiered` and `Exact.Uniform`
  compiled earlier. This module compiles each of them again and attaches the
  copy with `@[csimp]`, so every caller compiled after it (`Ix.Sharing.Exact`
  and everything that imports it, including the compiler) runs the fast
  parts. The copies also compute the width-independent tables (`Prep.ofDag`,
  `graphFacts`, the DAG checks and the candidate count) once per constant
  instead of once per width and phase; each copy is the specification's
  body with those tables passed in, and each equality is proved by unfolding.
  The copies run the component loop of the uniform stages as
  `searchComponentsArea` (`Exact.AreaSearch`, the search on each component's
  area), which is the specification's loop once the DAG checks have passed
  (`uniformChoose_eq_G`, from `AreaProof.searchComponentsArea_eq`).
  For a DAG of at least `tieredParMin` terms the three candidates run as
  parallel tasks and are combined in width order, which is the same value
  (`tieredCandidates_eq`); only the latency of a large constant changes.
-/
module

public import Ix.Sharing.Exact.TierFast
public import Ix.Sharing.Exact.PinnedFast
public import Ix.Sharing.Exact.KnapsackFast
public import Ix.Sharing.Exact.AreaSearch
import all Ix.Sharing.Exact.Tiered
import all Ix.Sharing.Exact.Uniform
import all Ix.Sharing.Exact.UniformSearch
import all Ix.Sharing.Exact.Dictionary
import all Ix.Sharing.Exact.Dag
import all Ix.Sharing.Exact.Basic
import all Ix.Sharing.Exact.Reexpand
import all Ix.Sharing.Exact.Search
import all Ix.Sharing.Exact.EvalUpFast
import Ix.Sharing.Exact.AreaSearchEq
import Std.Data.HashMap.Lemmas

public section

namespace Ix.Sharing.Exact

/-- Increment reference counts in `refs` directly for every `Share(i)` in `e`,
without allocating an intermediate `shareIndices` array. -/
def countShares : Ixon.Expr → Array Nat → Array Nat
  | .share i, refs =>
    let idx := i.toNat
    if idx < refs.size then refs.modify idx (· + 1) else refs
  | .prj _ _ v, refs => countShares v refs
  | .app f a, refs => countShares a (countShares f refs)
  | .lam t b, refs => countShares b (countShares t refs)
  | .all t b, refs => countShares b (countShares t refs)
  | .letE _ _ t v b, refs => countShares b (countShares v (countShares t refs))
  | _, refs => refs

private theorem shareIndices_foldl (e : Ixon.Expr) (acc refs : Array Nat) :
    (shareIndices e acc).foldl
        (fun refs i => if i < refs.size then refs.modify i (· + 1) else refs) refs =
      countShares e (acc.foldl
        (fun refs i => if i < refs.size then refs.modify i (· + 1) else refs) refs) := by
  induction e generalizing acc refs with
  | share i =>
    unfold shareIndices countShares
    rw [← Array.foldl_toList, Array.toList_push, List.foldl_append, List.foldl_cons,
      List.foldl_nil, Array.foldl_toList]
  | prj _ _ v ih =>
    unfold shareIndices countShares
    exact ih acc refs
  | app f a ihf iha =>
    unfold shareIndices countShares
    rw [iha, ihf]
  | lam t b iht ihb =>
    unfold shareIndices countShares
    rw [ihb, iht]
  | all t b iht ihb =>
    unfold shareIndices countShares
    rw [ihb, iht]
  | letE _ _ t v b iht ihv ihb =>
    unfold shareIndices countShares
    rw [ihb, ihv, iht]
  | _ => rfl

/-- `tierWeights` folding `countShares` directly over `entries1` and `roots1`
without allocating `entries1 ++ roots1` or per-expression `shareIndices` arrays. -/
def tierWeightsFast (order1 : Array Nat) (entries1 roots1 : Array Ixon.Expr) :
    Std.HashMap Nat Nat :=
  if order1.isEmpty then {}
  else
    let init := Array.replicate order1.size 0
    let refs := entries1.foldl (fun refs e => countShares e refs) init
    let refs := roots1.foldl (fun refs e => countShares e refs) refs
    (List.range order1.size).foldl (fun m i => m.insert order1[i]! refs[i]!) {}

private theorem array_foldl_append {α β : Type} (f : β → α → β) (init : β) (a b : Array α) :
    (a ++ b).foldl f init = b.foldl f (a.foldl f init) := by
  rw [← Array.foldl_toList, Array.toList_append, List.foldl_append,
    Array.foldl_toList, Array.foldl_toList]

theorem tierWeightsFast_eq (order1 : Array Nat) (entries1 roots1 : Array Ixon.Expr) :
    tierWeightsFast order1 entries1 roots1 = tierWeights order1 entries1 roots1 := by
  unfold tierWeightsFast tierWeights shareCounts
  split
  · rename_i hEmpty
    rw [Array.isEmpty_iff] at hEmpty
    subst hEmpty
    rfl
  · have hstep : (fun (refs : Array Nat) (e : Ixon.Expr) =>
        (shareIndices e #[]).foldl
          (fun refs i => if i < refs.size then refs.modify i (· + 1) else refs) refs) =
        (fun refs e => countShares e refs) := by
      funext refs e
      exact shareIndices_foldl e #[] refs
    rw [hstep, array_foldl_append]

/-- `checkInternal` with a lazy message thunk so the error string is not
formatted when `ok` is `true`. -/
@[inline] def checkInternalLazy (ok : Bool) (msg : Unit → String) : Except SharingError Unit :=
  if ok then .ok () else .error (.internal (msg ()))


/-! ## Fast Kahn order (O(L+D) stamp-array dedup) and respectsDeps -/

/-- Deduplicate `(xs.filterMap rank.get?)` in first-occurrence order using a
reusable stamp array `stamp` whose entries are all `< mark` (`0 < mark`). -/
def kahnDedupGo (mark : Nat) (rank : Std.HashMap Nat Nat) :
    List Nat → Array Nat → Array Nat → Array Nat × Array Nat
  | [], stamp, out => (stamp, out)
  | x :: xs, stamp, out =>
    match rank.get? x with
    | none => kahnDedupGo mark rank xs stamp out
    | some d =>
      if d < stamp.size then
        if stamp[d]! == mark then kahnDedupGo mark rank xs stamp out
        else kahnDedupGo mark rank xs (stamp.set! d mark) (out.push d)
      else kahnDedupGo mark rank xs stamp out

private theorem kahnDedupGo_spec (mark : Nat) (rank : Std.HashMap Nat Nat) (m : Nat) :
    ∀ (xs : List Nat) (stamp out : Array Nat),
      stamp.size = m →
      (∀ d, d < m → (stamp[d]! = mark ↔ d ∈ out.toList)) →
      (∀ x d, x ∈ xs → rank.get? x = some d → d < m) →
      let r := kahnDedupGo mark rank xs stamp out
      r.1.size = m ∧
        (∀ d, d < m → r.1[d]! = stamp[d]! ∨ r.1[d]! = mark) ∧
        r.2.toList = List.eraseDupsBy.loop (· == ·) (xs.filterMap rank.get?) out.toList.reverse
  | [], stamp, out, hsz, _, _ => by
    simp [kahnDedupGo, List.eraseDupsBy.loop, hsz]
  | x :: xs, stamp, out, hsz, hrel, hlt => by
    unfold kahnDedupGo
    simp only [List.filterMap_cons]
    cases hx : rank.get? x with
    | none =>
      exact kahnDedupGo_spec mark rank m xs stamp out hsz hrel
        (fun y d hy hr => hlt y d (List.mem_cons_of_mem _ hy) hr)
    | some d =>
      have hdm : d < m := hlt x d List.mem_cons_self hx
      have hdsz : d < stamp.size := hsz ▸ hdm
      simp only [hdsz, ↓reduceIte, List.eraseDupsBy.loop]
      have hany : out.toList.reverse.any (fun x2 => d == x2) = (stamp[d]! == mark) := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true, List.mem_reverse, beq_iff_eq]
        constructor
        · rintro ⟨b, hb, hdb⟩
          subst hdb
          exact (hrel d hdm).mpr hb
        · intro hm
          exact ⟨d, (hrel d hdm).mp hm, rfl⟩
      rw [hany]
      by_cases hst : (stamp[d]! == mark) = true
      · simp only [hst, ↓reduceIte]
        exact kahnDedupGo_spec mark rank m xs stamp out hsz hrel
          (fun y d' hy hr => hlt y d' (List.mem_cons_of_mem _ hy) hr)
      · simp only [hst, Bool.false_eq_true, ↓reduceIte]
        have hsz' : (stamp.set! d mark).size = m := by simp [Array.set!_eq_setIfInBounds, hsz]
        have hrel' : ∀ v, v < m → ((stamp.set! d mark)[v]! = mark ↔ v ∈ (out.push d).toList) := by
          intro v hv
          rw [getElem!_setBang, Array.toList_push, List.mem_append, List.mem_singleton]
          by_cases hvd : v = d
          · subst hvd; simp [hdsz]
          · simp [hvd, hrel v hv]
        have hrec := kahnDedupGo_spec mark rank m xs (stamp.set! d mark) (out.push d) hsz' hrel'
          (fun y d' hy hr => hlt y d' (List.mem_cons_of_mem _ hy) hr)
        have hrev : (out.push d).toList.reverse = d :: out.toList.reverse := by
          simp [Array.toList_push]
        rw [hrev] at hrec
        refine ⟨hrec.1, fun v hv => ?_, hrec.2.2⟩
        rcases hrec.2.1 v hv with h1 | h1
        · rw [h1, getElem!_setBang]
          by_cases hvd : v = d
          · subst hvd; right; simp [hdsz]
          · left; simp [hvd]
        · exact Or.inr h1

private theorem rankMap_get?_eq :
    ∀ (l : List (Nat × Nat)) (m1 m2 : Std.HashMap Nat Nat),
      (∀ k, m1.get? k = m2.get? k) →
      ∀ k, (l.foldl (fun r x => r.insert x.fst x.snd) m1).get? k =
        (l.foldl (fun r x => r.insert x.fst x.snd) m2).get? k
  | [], _, _, h, k => h k
  | x :: l, m1, m2, h, k => by
    simp only [List.foldl_cons]
    apply rankMap_get?_eq l _ _ _ k
    intro y
    simp only [Std.HashMap.get?_insert, h y]

private theorem rankMap_lt :
    ∀ (l : List (Nat × Nat)) (mp : Std.HashMap Nat Nat) (m : Nat),
      (∀ k v, mp.get? k = some v → v < m) →
      (∀ x ∈ l, x.snd < m) →
      ∀ k v, (l.foldl (fun r x => r.insert x.fst x.snd) mp).get? k = some v → v < m
  | [], _, _, hmp, _, k, v, hv => hmp k v hv
  | x :: l, mp, m, hmp, hl, k, v, hv => by
    simp only [List.foldl_cons] at hv
    apply rankMap_lt l (mp.insert x.fst x.snd) m _ (fun y hy => hl y (List.mem_cons_of_mem _ hy)) k v hv
    intro y w hyw
    rw [Std.HashMap.get?_insert] at hyw
    split at hyw
    · cases hyw; exact hl x List.mem_cons_self
    · exact hmp y w hyw

private def kahnBuildFast (sorted : Array Nat) (rank : Std.HashMap Nat Nat)
    (deps : Nat → List Nat) (m : Nat) :
    Nat → Nat → Array Nat → Array (Array Nat) → Array Nat → Array Nat × Array (Array Nat)
  | 0, _, pend, users, _ => (pend, users)
  | fuel + 1, i, pend, users, stamp =>
    match kahnDedupGo (i + 1) rank (deps sorted[i]!) stamp #[] with
    | (stamp, ds) =>
      let pend := pend.set! i ds.size
      let users := ds.foldl (fun us d => us.modify d (·.push i)) users
      kahnBuildFast sorted rank deps m fuel (i + 1) pend users stamp

private theorem kahnBuildFast_eq (sorted : Array Nat) (rank rankSpec : Std.HashMap Nat Nat)
    (deps : Nat → List Nat) (hget : ∀ k, rank.get? k = rankSpec.get? k)
    (hlt : ∀ k d, rank.get? k = some d → d < sorted.size) :
    ∀ (fuel i : Nat) (pend : Array Nat) (users : Array (Array Nat)) (stamp : Array Nat),
      stamp.size = sorted.size → (∀ v, v < sorted.size → stamp[v]! ≤ i) →
      kahnBuildFast sorted rank deps sorted.size fuel i pend users stamp =
        (List.range' i fuel).foldl (fun (b : Array Nat × Array (Array Nat)) j =>
          let ds := ((deps sorted[j]!).filterMap rankSpec.get?).eraseDups
          (b.fst.set! j ds.length,
            ds.foldl (fun us d => us.modify d (·.push j)) b.snd)) (pend, users)
  | 0, _, _, _, _, _, _ => rfl
  | fuel + 1, i, pend, users, stamp, hsz, hle => by
    unfold kahnBuildFast
    rw [List.range'_succ, List.foldl_cons]
    have hrel : ∀ d, d < sorted.size → (stamp[d]! = i + 1 ↔ d ∈ (#[] : Array Nat).toList) := by
      intro d hd
      have := hle d hd
      simp; omega
    have hded := kahnDedupGo_spec (i + 1) rank sorted.size (deps sorted[i]!) stamp #[] hsz hrel
      (fun x d _ hr => hlt x d hr)
    cases hgo : kahnDedupGo (i + 1) rank (deps sorted[i]!) stamp #[] with
    | mk stamp' ds =>
      rw [hgo] at hded
      obtain ⟨hsz', hstep', hlist⟩ := hded
      have hrankFn : rank.get? = rankSpec.get? := funext hget
      have hds : ds.toList = ((deps sorted[i]!).filterMap rankSpec.get?).eraseDups := by
        rw [hlist, hrankFn]
        rfl
      have hlen : ds.size = (((deps sorted[i]!).filterMap rankSpec.get?).eraseDups).length := by
        rw [← Array.length_toList, hds]
      have hfold : ds.foldl (fun us d => us.modify d (·.push i)) users =
          (((deps sorted[i]!).filterMap rankSpec.get?).eraseDups).foldl
            (fun us d => us.modify d (·.push i)) users := by
        rw [← Array.foldl_toList, hds]
      dsimp only
      rw [hfold, hlen]
      exact kahnBuildFast_eq sorted rank rankSpec deps hget hlt fuel (i + 1) _ _ stamp' hsz'
        (fun v hv => by
          rcases hstep' v hv with h1 | h1
          · rw [h1]; have := hle v hv; omega
          · rw [h1]; exact Nat.le_refl _)

/-- `kahnOrder` with O(L + D) stamp-array deduplication and pre-sized `rank` map. -/
def kahnOrderFast (weight : Nat → Nat) (deps : Nat → List Nat) (rest : Array Nat) : Array Nat :=
  Id.run do
  let sorted := (rest.toList.mergeSort (tierOrder weight)).toArray
  let m := sorted.size
  let rank : Std.HashMap Nat Nat :=
    sorted.zipIdx.foldl (fun r (t, i) => r.insert t i) (Std.HashMap.emptyWithCapacity m)
  let (pend0, users) :=
    kahnBuildFast sorted rank deps m m 0 (Array.replicate m 0) (Array.replicate m #[])
      (Array.replicate m 0)
  let mut pend := pend0
  let mut ready : Std.TreeSet Nat :=
    Std.TreeSet.ofList ((List.range m).filter (pend[·]! == 0))
  let mut placed : Array Bool := Array.replicate m false
  let mut out : Array Nat := Array.mkEmpty m
  for _ in [0:m] do
    match ready.min? with
    | none => break
    | some r =>
      ready := ready.erase r
      placed := placed.set! r true
      out := out.push sorted[r]!
      for u in users[r]! do
        pend := pend.modify u (· - 1)
        if pend[u]! == 0 then ready := ready.insert u
  for h : i in [0:m] do
    if !placed[i]! then out := out.push sorted[i]
  return out

private theorem kahnForIn'_eq_foldl (sorted : Array Nat) (rank : Std.HashMap Nat Nat)
    (deps : Nat → List Nat) :
    ∀ (l : List { x // x ∈ List.range' 0 sorted.size }) (acc : Array Nat × Array (Array Nat)),
      l.foldl (fun (b : Array Nat × Array (Array Nat)) x =>
        let ds := ((deps sorted[x.val]!).filterMap rank.get?).eraseDups
        (b.fst.set! x.val ds.length,
          ds.foldl (fun us d => us.modify d (·.push x.val)) b.snd)) acc =
      (l.map Subtype.val).foldl (fun (b : Array Nat × Array (Array Nat)) j =>
        let ds := ((deps sorted[j]!).filterMap rank.get?).eraseDups
        (b.fst.set! j ds.length,
          ds.foldl (fun us d => us.modify d (·.push j)) b.snd)) acc
  | [], _ => rfl
  | _ :: l, _ => kahnForIn'_eq_foldl sorted rank deps l _

theorem kahnOrderFast_eq (weight : Nat → Nat) (deps : Nat → List Nat) (rest : Array Nat) :
    kahnOrderFast weight deps rest = kahnOrder weight deps rest := by
  unfold kahnOrderFast kahnOrder
  let sorted := (rest.toList.mergeSort (tierOrder weight)).toArray
  change (Id.run do
    let rank : Std.HashMap Nat Nat :=
      sorted.zipIdx.foldl (fun r (t, i) => r.insert t i) (Std.HashMap.emptyWithCapacity sorted.size)
    let (pend0, users) :=
      kahnBuildFast sorted rank deps sorted.size sorted.size 0 (Array.replicate sorted.size 0)
        (Array.replicate sorted.size #[]) (Array.replicate sorted.size 0)
    let mut pend := pend0
    let mut ready : Std.TreeSet Nat :=
      Std.TreeSet.ofList ((List.range sorted.size).filter (pend[·]! == 0))
    let mut placed : Array Bool := Array.replicate sorted.size false
    let mut out : Array Nat := Array.mkEmpty sorted.size
    for _ in [0:sorted.size] do
      match ready.min? with
      | none => break
      | some r =>
        ready := ready.erase r
        placed := placed.set! r true
        out := out.push sorted[r]!
        for u in users[r]! do
          pend := pend.modify u (· - 1)
          if pend[u]! == 0 then ready := ready.insert u
    for h : i in [0:sorted.size] do
      if !placed[i]! then out := out.push sorted[i]
    return out) = (Id.run do
    let rank : Std.HashMap Nat Nat :=
      sorted.zipIdx.foldl (fun r (t, i) => r.insert t i) {}
    let mut pend : Array Nat := Array.replicate sorted.size 0
    let mut users : Array (Array Nat) := Array.replicate sorted.size #[]
    for h : i in [0:sorted.size] do
      let ds := ((deps sorted[i]).filterMap rank.get?).eraseDups
      pend := pend.set! i ds.length
      for d in ds do
        users := users.modify d (·.push i)
    let mut ready : Std.TreeSet Nat :=
      Std.TreeSet.ofList ((List.range sorted.size).filter (pend[·]! == 0))
    let mut placed : Array Bool := Array.replicate sorted.size false
    let mut out : Array Nat := #[]
    for _ in [0:sorted.size] do
      match ready.min? with
      | none => break
      | some r =>
        ready := ready.erase r
        placed := placed.set! r true
        out := out.push sorted[r]!
        for u in users[r]! do
          pend := pend.modify u (· - 1)
          if pend[u]! == 0 then ready := ready.insert u
    for h : i in [0:sorted.size] do
      if !placed[i]! then out := out.push sorted[i]
    return out)
  dsimp only [Id.run]
  let rankFast := sorted.zipIdx.foldl (fun r (t, i) => r.insert t i)
    (Std.HashMap.emptyWithCapacity sorted.size)
  let rankSpec := sorted.zipIdx.foldl (fun r (t, i) => r.insert t i) ({} : Std.HashMap Nat Nat)
  have hget : ∀ k, rankFast.get? k = rankSpec.get? k := by
    intro k
    dsimp only [rankFast, rankSpec]
    rw [← Array.foldl_toList, ← Array.foldl_toList]
    exact rankMap_get?_eq _ _ _ (fun y => by simp) k
  have hlt : ∀ k d, rankFast.get? k = some d → d < sorted.size := by
    intro k d hk
    dsimp only [rankFast] at hk
    rw [← Array.foldl_toList] at hk
    refine rankMap_lt _ _ sorted.size (fun _ _ h => by simp at h) (fun x hx => ?_) k d hk
    have hmem : x ∈ sorted.zipIdx := Array.mem_toList_iff.mp hx
    obtain ⟨h1, _⟩ := Array.getElem?_eq_some_iff.mp (Array.mem_zipIdx_iff_getElem?.mp hmem)
    exact h1
  have hbuild :
      kahnBuildFast sorted rankFast deps sorted.size sorted.size 0
        (Array.replicate sorted.size 0) (Array.replicate sorted.size #[])
        (Array.replicate sorted.size 0) =
      List.foldl (fun (b : Array Nat × Array (Array Nat)) (x : { x // x ∈ List.range' 0 sorted.size }) =>
        let ds := ((deps (sorted[x.val]'(by
          have hx := x.property; simp only [List.mem_range'] at hx; omega))).filterMap rankSpec.get?).eraseDups
        (b.fst.set! x.val ds.length, ds.foldl (fun us d => us.modify d (·.push x.val)) b.snd))
        (Array.replicate sorted.size 0, Array.replicate sorted.size #[])
        (List.range' 0 sorted.size).attach := by
    rw [kahnBuildFast_eq sorted rankFast rankSpec deps hget hlt sorted.size 0 _ _ _ (by simp)
      (fun v hv => by rw [getElem!_pos _ v (by simpa using hv)]; simp)]
    have hstep :
        (fun (b : Array Nat × Array (Array Nat)) (x : { x // x ∈ List.range' 0 sorted.size }) =>
          let ds := ((deps (sorted[x.val]'(by
            have hx := x.property; simp only [List.mem_range'] at hx; omega))).filterMap rankSpec.get?).eraseDups
          (b.fst.set! x.val ds.length, ds.foldl (fun us d => us.modify d (·.push x.val)) b.snd)) =
        (fun (b : Array Nat × Array (Array Nat)) (x : { x // x ∈ List.range' 0 sorted.size }) =>
          let ds := ((deps sorted[x.val]!).filterMap rankSpec.get?).eraseDups
          (b.fst.set! x.val ds.length, ds.foldl (fun us d => us.modify d (·.push x.val)) b.snd)) := by
      funext b x
      have hx := x.property
      simp only [List.mem_range'] at hx
      have hpos : (sorted[x.val]'(by omega)) = sorted[x.val]! := (getElem!_pos sorted x.val (by omega)).symm
      rw [hpos]
    rw [hstep, kahnForIn'_eq_foldl]
    simp
  have hmk : (Array.mkEmpty sorted.size : Array Nat) = #[] := rfl
  simp only [Std.Legacy.Range.forIn'_eq_forIn'_range', List.forIn'_pure_yield_eq_foldl,
    List.forIn_pure_yield_eq_foldl, pure_bind, Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one]
  rw [hbuild, hmk]

/-- `respectsDeps` with a pre-sized `HashMap`. -/
def respectsDepsFast (order : Array Nat) (deps : Nat → List Nat) : Bool :=
  let pos : Std.HashMap Nat Nat :=
    order.zipIdx.foldl (fun m (t, i) => m.insert t i) (Std.HashMap.emptyWithCapacity order.size)
  order.zipIdx.all fun (t, i) => (deps t).all fun d => (pos.get? d).any (· < i)

theorem respectsDepsFast_eq (order : Array Nat) (deps : Nat → List Nat) :
    respectsDepsFast order deps = respectsDeps order deps := by
  unfold respectsDepsFast respectsDeps
  have hget : ∀ d,
      (order.zipIdx.foldl (fun m (t, i) => m.insert t i) (Std.HashMap.emptyWithCapacity order.size)).get? d =
      (order.zipIdx.foldl (fun m (t, i) => m.insert t i) ({} : Std.HashMap Nat Nat)).get? d := by
    intro d
    rw [← Array.foldl_toList, ← Array.foldl_toList]
    exact rankMap_get?_eq _ _ _ (fun y => by simp) d
  simp only [hget]

/-! ## RC=1 in-place twins for Prep, eval, uniformBounds -/

/-- `spineStep` with `st` destructured before `.set!` so both arrays update in place. -/
def spineStepFast (dag : Dag) (family : Array Family) (st : Array Nat × Array Nat) (t : Nat) :
    Array Nat × Array Nat :=
  match st with
  | (lens, tails) =>
    let fam := family[t]!
    if fam != .none then
      let nxt := (dag.node t).spineNext
      if family[nxt]! == fam then (lens.set! t (lens[nxt]! + 1), tails.set! t tails[nxt]!)
      else (lens.set! t 1, tails.set! t nxt)
    else (lens, tails)

theorem spineStepFast_eq (dag : Dag) (family : Array Family) :
    spineStepFast dag family = spineStep dag family := by
  funext st t; cases st; rfl

/-- `spineTables` using `spineStepFast`. -/
def spineTablesFast (dag : Dag) (family : Array Family) : Array Nat × Array Nat :=
  foldRange (spineStepFast dag family) 0 dag.size
    (Array.replicate dag.size 0, Array.replicate dag.size 0)

theorem spineTablesFast_eq (dag : Dag) (family : Array Family) :
    spineTablesFast dag family = spineTables dag family := by
  unfold spineTablesFast spineTables
  rw [spineStepFast_eq]

/-- `evalStep` with `st` destructured via `evalNode` so `cost`, `sides`, `below` update in place. -/
@[inline] def evalStepFast (dag : Dag) (family : Array Family) (spineLen tail : Array Nat)
    (width : Array (Option Nat)) (affected : Array Bool) (st : DictEval) (t : Nat) : DictEval :=
  if affected[t]! then evalNode dag family spineLen tail width st t else st

theorem evalStepFast_eq (dag : Dag) (family : Array Family) (spineLen tail : Array Nat)
    (width : Array (Option Nat)) (affected : Array Bool) :
    evalStepFast dag family spineLen tail width affected =
      evalStep dag family spineLen tail width affected := by
  funext st t
  exact (evalStep_eq_evalNode dag family spineLen tail width affected st t).symm

/-- `evalFrom` using `evalStepFast` (RC=1 in-place updates). -/
def evalFromFast (dag : Dag) (family : Array Family) (spineLen tail : Array Nat)
    (init : DictEval) (width : Array (Option Nat)) (affected : Array Bool) : DictEval :=
  foldRange (evalStepFast dag family spineLen tail width affected) 0 dag.size
    { init with work := 0 }

theorem evalFromFast_eq (dag : Dag) (family : Array Family) (spineLen tail : Array Nat)
    (init : DictEval) (width : Array (Option Nat)) (affected : Array Bool) :
    evalFromFast dag family spineLen tail init width affected =
      evalFrom dag family spineLen tail init width affected := by
  unfold evalFromFast evalFrom
  rw [evalStepFast_eq]

/-- `evalAll` using `evalNode` directly (no `affected` array allocation, RC=1 in-place updates). -/
def evalAllNodes (dag : Dag) (family : Array Family) (spineLen tail : Array Nat)
    (init : DictEval) (width : Array (Option Nat)) : DictEval :=
  foldRange (evalNode dag family spineLen tail width) 0 dag.size { init with work := 0 }

private theorem foldRange_congr_step {σ : Type} (f g : σ → Nat → σ) :
    ∀ (k s : Nat) (st : σ), (∀ j, s ≤ j → j < s + k → ∀ x, f x j = g x j) →
      foldRange f s k st = foldRange g s k st
  | 0, _, _, _ => rfl
  | k + 1, s, st, h => by
    unfold foldRange
    rw [h s (Nat.le_refl _) (by omega) st]
    exact foldRange_congr_step f g k (s + 1) _ (fun j h1 h2 x => h j (by omega) (by omega) x)

theorem evalAllNodes_eq (dag : Dag) (family : Array Family) (spineLen tail : Array Nat)
    (init : DictEval) (width : Array (Option Nat)) :
    evalAllNodes dag family spineLen tail init width =
      evalFrom dag family spineLen tail init width (Array.replicate dag.size true) := by
  unfold evalAllNodes evalFrom
  apply foldRange_congr_step
  intro j _ hj x
  rw [evalStep_eq_evalNode]
  have htr : (Array.replicate dag.size true)[j]! = true := by
    rw [getElem!_pos _ j (by simpa using hj)]; simp
  simp [htr]

/-- `Prep.ofDag` using RC=1 `spineTablesFast` and `evalAllFast`. -/
def Prep.ofDagFast (dag : Dag) : Prep :=
  let family := dag.nodes.map (·.head.family)
  let (spineLen, tail) := spineTablesFast dag family
  let n := dag.size
  let zero : DictEval :=
    { cost := Array.replicate n 0, sides := Array.replicate n 0,
      below := Array.replicate n none }
  let empty := evalAllNodes dag family spineLen tail zero (Array.replicate n none)
  { dag, family, spineLen, tail, empty := { empty with work := 0 } }

theorem Prep.ofDagFast_eq (dag : Dag) : Prep.ofDagFast dag = Prep.ofDag dag := by
  unfold Prep.ofDagFast Prep.ofDag
  simp only [spineTablesFast_eq, evalAllNodes_eq]

/-- `Prep.eval` using RC=1 `evalFromFast`. -/
def Prep.evalFast (p : Prep) (width : Array (Option Nat)) (affected : Array Bool) : DictEval :=
  evalFromFast p.dag p.family p.spineLen p.tail p.empty width affected

theorem Prep.evalFast_eq (p : Prep) (width : Array (Option Nat)) (affected : Array Bool) :
    p.evalFast width affected = p.eval width affected :=
  evalFromFast_eq p.dag p.family p.spineLen p.tail p.empty width affected

/-- `Prep.evalAll` using RC=1 `evalAllFast`. -/
def Prep.evalAllFast (p : Prep) (width : Array (Option Nat)) : DictEval :=
  evalAllNodes p.dag p.family p.spineLen p.tail p.empty width

theorem Prep.evalAllFast_eq (p : Prep) (width : Array (Option Nat)) :
    p.evalAllFast width = p.evalAll width :=
  evalAllNodes_eq p.dag p.family p.spineLen p.tail p.empty width

/-- `boundsStep` with `b` destructured before `.set!` so all 4 arrays update in place. -/
def boundsStepFast (p : Prep) (w : Nat) (maybeStored : Array Bool) (b : UBounds) (t : Nat) :
    UBounds :=
  match b with
  | ⟨inlineLB, mergedLB, headLB, contLB⟩ =>
    let node := p.dag.node t
    let fam := p.family[t]!
    let (i, m) :=
      if fam == .none then
        let i := node.children.foldl (fun acc c => acc + headLB[c]!) node.head.ownBytes
        (i, i)
      else
        let nxt := node.spineNext
        let rest := if p.family[nxt]! == fam then contLB[nxt]! else headLB[nxt]!
        let m := node.sideExtra + headLB[node.sideChild]! + rest
        (1 + m, m)
    let ms := maybeStored[t]!
    ⟨inlineLB.set! t i, mergedLB.set! t m,
      headLB.set! t (if ms then min w i else i),
      contLB.set! t (if ms then min w m else m)⟩

theorem boundsStepFast_eq (p : Prep) (w : Nat) (maybeStored : Array Bool) :
    boundsStepFast p w maybeStored = boundsStep p w maybeStored := by
  funext b t; cases b; rfl

/-- `uniformBounds` using RC=1 `boundsStepFast`. -/
def uniformBoundsFast (p : Prep) (w : Nat) (maybeStored : Array Bool) : UBounds :=
  let n := p.dag.size
  foldRange (boundsStepFast p w maybeStored) 0 n
    { inlineLB := Array.replicate n 0, mergedLB := Array.replicate n 0,
      headLB := Array.replicate n 0, contLB := Array.replicate n 0 }

theorem uniformBoundsFast_eq (p : Prep) (w : Nat) (maybeStored : Array Bool) :
    uniformBoundsFast p w maybeStored = uniformBounds p w maybeStored := by
  unfold uniformBoundsFast uniformBounds
  rw [boundsStepFast_eq]


/-! ## RC=1 + stamp-dedup + path-compressed uncertainComponents -/

private theorem foldRange_eq_range_foldl {σ : Type} (f : σ → Nat → σ) :
    ∀ (k s : Nat) (st : σ), foldRange f s k st = (List.range' s k).foldl f st
  | 0, _, _ => rfl
  | k + 1, s, st => by
    unfold foldRange
    rw [List.range'_succ, List.foldl_cons]
    exact foldRange_eq_range_foldl f k (s + 1) (f st s)

private def ufCompress (root : Nat) : Nat → Array Nat → Nat → Array Nat
  | 0, uf, _ => uf
  | fuel + 1, uf, x =>
    let q := uf[x]!
    if q == x || q == root then uf
    else ufCompress root fuel (uf.set! x root) q

private def ufValid (n : Nat) (uf : Array Nat) : Prop :=
  uf.size = n ∧ ∀ v, v < n → uf[v]! ≤ v

private theorem ufChase_le {n : Nat} {uf : Array Nat} (hv : ufValid n uf) :
    ∀ (fuel x : Nat), x < n → ufChase uf fuel x ≤ x
  | 0, _, _ => Nat.le_refl _
  | fuel + 1, x, hx => by
    unfold ufChase
    dsimp only
    split
    · exact Nat.le_refl _
    · have h1 := hv.2 x hx
      have h2 := ufChase_le hv fuel uf[x]! (by omega)
      omega

private theorem ufChase_root {n : Nat} {uf : Array Nat} (hv : ufValid n uf) :
    ∀ (fuel x : Nat), x < n → x < fuel → uf[ufChase uf fuel x]! = ufChase uf fuel x
  | 0, _, _, hlt => by omega
  | fuel + 1, x, hx, hlt => by
    unfold ufChase
    by_cases hq : (uf[x]! == x) = true
    · simp only [hq, ↓reduceIte]
      exact beq_iff_eq.mp hq
    · simp only [hq, Bool.false_eq_true, ↓reduceIte]
      have h1 := hv.2 x hx
      have hne : uf[x]! ≠ x := by simpa using hq
      exact ufChase_root hv fuel uf[x]! (by omega) (by omega)

private theorem ufChase_idem {uf : Array Nat} :
    ∀ (fuel x : Nat), uf[x]! = x → ufChase uf fuel x = x
  | 0, _, _ => rfl
  | fuel + 1, x, hx => by
    unfold ufChase
    simp [hx]

private theorem ufChase_ge {n : Nat} {uf : Array Nat} (hv : ufValid n uf) :
    ∀ (f1 f2 x : Nat), x < n → x < f1 → x < f2 → ufChase uf f1 x = ufChase uf f2 x
  | 0, _, _, _, h1, _ => by omega
  | _, 0, _, _, _, h2 => by omega
  | f1 + 1, f2 + 1, x, hx, h1, h2 => by
    unfold ufChase
    by_cases hq : (uf[x]! == x) = true
    · simp [hq]
    · simp only [hq, Bool.false_eq_true, ↓reduceIte]
      have hle := hv.2 x hx
      have hne : uf[x]! ≠ x := by simpa using hq
      exact ufChase_ge hv f1 f2 uf[x]! (by omega) (by omega) (by omega)

private theorem ufFind_eq_step {n : Nat} {uf : Array Nat} (hv : ufValid n uf) {x : Nat} (hx : x < n) :
    ufFind uf x = ufFind uf uf[x]! := by
  unfold ufFind
  rw [hv.1]
  cases hq : (uf[x]! == x)
  · have hle := hv.2 x hx
    have hne : uf[x]! ≠ x := by simpa using hq
    have h1 : ufChase uf (n + 1) x = ufChase uf n uf[x]! := by
      simp [ufChase, hq]
    rw [h1]
    exact ufChase_ge hv n (n + 1) uf[x]! (by omega) (by omega) (by omega)
  · rw [beq_iff_eq.mp hq]

private theorem ufFind_root {n : Nat} {uf : Array Nat} (hv : ufValid n uf) {x : Nat} (hx : x < n) :
    uf[ufFind uf x]! = ufFind uf x := by
  unfold ufFind
  rw [hv.1]
  exact ufChase_root hv (n + 1) x hx (by omega)

private theorem ufFind_le {n : Nat} {uf : Array Nat} (hv : ufValid n uf) {x : Nat} (hx : x < n) :
    ufFind uf x ≤ x := by
  unfold ufFind
  exact ufChase_le hv (uf.size + 1) x hx

private theorem ufFind_set_shortcut {n : Nat} {uf : Array Nat} (hv : ufValid n uf)
    {x r : Nat} (hx : x < n) (hr : ufFind uf x = r) :
    ufValid n (uf.set! x r) ∧ ∀ u, u < n → ufFind (uf.set! x r) u = ufFind uf u := by
  have hrx : r ≤ x := hr ▸ ufFind_le hv hx
  have hv' : ufValid n (uf.set! x r) := by
    refine ⟨by simp [hv.1], fun v hv_lt => ?_⟩
    rw [getElem!_setBang]
    by_cases hvx : v = x
    · subst hvx; simp [hv.1, hx, hrx]
    · simp [hvx, hv.2 v hv_lt]
  refine ⟨hv', fun u hu => ?_⟩
  induction u using Nat.strongRecOn with
  | ind u ih =>
    by_cases hux : u = x
    · subst hux
      rw [ufFind_eq_step hv' hu]
      have hset : (uf.set! u r)[u]! = r := by rw [getElem!_setBang]; simp [hv.1, hu]
      rw [hset, hr]
      have hrroot : uf[r]! = r := hr ▸ ufFind_root hv hu
      have hrroot' : (uf.set! u r)[r]! = r := by
        rw [getElem!_setBang]
        by_cases hru : r = u
        · subst hru; simp [hv.1, hu]
        · simp [hru, hrroot]
      unfold ufFind
      exact ufChase_idem _ r hrroot'
    · have hget : (uf.set! x r)[u]! = uf[u]! := by rw [getElem!_setBang]; simp [hux]
      by_cases hself : uf[u]! = u
      · have hself' : (uf.set! x r)[u]! = u := hget.trans hself
        unfold ufFind
        rw [ufChase_idem _ u hself', ufChase_idem _ u hself]
      · have hlt : uf[u]! < u := by have := hv.2 u hu; omega
        rw [ufFind_eq_step hv' hu, hget, ih uf[u]! hlt (by omega), ← ufFind_eq_step hv hu]

private theorem ufCompress_spec {n : Nat} (root : Nat) :
    ∀ (fuel : Nat) (uf : Array Nat) (x : Nat),
      ufValid n uf → x < n → ufFind uf x = root →
      ufValid n (ufCompress root fuel uf x) ∧
        ∀ u, u < n → ufFind (ufCompress root fuel uf x) u = ufFind uf u
  | 0, uf, _, hv, _, _ => ⟨hv, fun _ _ => rfl⟩
  | fuel + 1, uf, x, hv, hx, hr => by
    have hunf : ufCompress root (fuel + 1) uf x =
        if uf[x]! == x || uf[x]! == root then uf
        else ufCompress root fuel (uf.set! x root) uf[x]! := rfl
    rw [hunf]
    by_cases hq : (uf[x]! == x || uf[x]! == root) = true
    · simp [hq, hv]
    · simp only [hq, Bool.false_eq_true, ↓reduceIte]
      have hle := hv.2 x hx
      have hqne : uf[x]! ≠ x := by
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hq
        exact hq.1
      have hqr : ufFind uf uf[x]! = root := by rw [← ufFind_eq_step hv hx, hr]
      obtain ⟨hv1, heq1⟩ := ufFind_set_shortcut hv hx hr
      have hqr1 : ufFind (uf.set! x root) uf[x]! = root := (heq1 uf[x]! (by omega)).trans hqr
      obtain ⟨hv2, heq2⟩ := ufCompress_spec root fuel (uf.set! x root) uf[x]! hv1 (by omega) hqr1
      exact ⟨hv2, fun u hu => (heq2 u hu).trans (heq1 u hu)⟩

private def ufUnionFast (uf : Array Nat) (x y : Nat) : Array Nat :=
  let a := ufFind uf x
  let b := ufFind uf y
  let uf := ufCompress a (uf.size + 1) uf x
  let uf := ufCompress b (uf.size + 1) uf y
  if a != b then (if a < b then uf.set! b a else uf.set! a b) else uf

private theorem ufUnion_rel {n : Nat} {uf1 uf2 : Array Nat}
    (hv1 : ufValid n uf1) (hv2 : ufValid n uf2) (heq : ∀ u, u < n → ufFind uf1 u = ufFind uf2 u)
    {x y : Nat} (hx : x < n) (hy : y < n) :
    ufValid n (ufUnionFast uf1 x y) ∧ ufValid n (ufUnion uf2 x y) ∧
      ∀ u, u < n → ufFind (ufUnionFast uf1 x y) u = ufFind (ufUnion uf2 x y) u := by
  unfold ufUnionFast ufUnion
  have ha : ufFind uf1 x = ufFind uf2 x := heq x hx
  have hb : ufFind uf1 y = ufFind uf2 y := heq y hy
  dsimp only
  let a := ufFind uf1 x
  let b := ufFind uf1 y
  have ha_lt : a < n := Nat.lt_of_le_of_lt (ufFind_le hv1 hx) hx
  have hb_lt : b < n := Nat.lt_of_le_of_lt (ufFind_le hv1 hy) hy
  obtain ⟨hvc1, hce1⟩ := ufCompress_spec a (uf1.size + 1) uf1 x hv1 hx rfl
  have hby : ufFind (ufCompress a (uf1.size + 1) uf1 x) y = b := hce1 y hy
  obtain ⟨hvc2, hce2⟩ := ufCompress_spec b ((ufCompress a (uf1.size + 1) uf1 x).size + 1)
    (ufCompress a (uf1.size + 1) uf1 x) y hvc1 hy hby
  have hce : ∀ u, u < n →
      ufFind (ufCompress b ((ufCompress a (uf1.size + 1) uf1 x).size + 1)
        (ufCompress a (uf1.size + 1) uf1 x) y) u = ufFind uf2 u := by
    intro u hu
    exact ((hce2 u hu).trans (hce1 u hu)).trans (heq u hu)
  let uf1' := ufCompress b ((ufCompress a (uf1.size + 1) uf1 x).size + 1)
    (ufCompress a (uf1.size + 1) uf1 x) y
  change ufValid n (if a != b then (if a < b then uf1'.set! b a else uf1'.set! a b) else uf1') ∧
    ufValid n (if ufFind uf2 x != ufFind uf2 y then (if ufFind uf2 x < ufFind uf2 y then uf2.set! (ufFind uf2 y) (ufFind uf2 x) else uf2.set! (ufFind uf2 x) (ufFind uf2 y)) else uf2) ∧
    ∀ u, u < n → ufFind (if a != b then (if a < b then uf1'.set! b a else uf1'.set! a b) else uf1') u =
      ufFind (if ufFind uf2 x != ufFind uf2 y then (if ufFind uf2 x < ufFind uf2 y then uf2.set! (ufFind uf2 y) (ufFind uf2 x) else uf2.set! (ufFind uf2 x) (ufFind uf2 y)) else uf2) u
  rw [← ha, ← hb]
  change ufValid n (if a != b then (if a < b then uf1'.set! b a else uf1'.set! a b) else uf1') ∧
    ufValid n (if a != b then (if a < b then uf2.set! b a else uf2.set! a b) else uf2) ∧
    ∀ u, u < n → ufFind (if a != b then (if a < b then uf1'.set! b a else uf1'.set! a b) else uf1') u =
      ufFind (if a != b then (if a < b then uf2.set! b a else uf2.set! a b) else uf2) u
  by_cases hab : (a != b) = true
  · simp only [hab, ↓reduceIte]
    have step : ∀ (lo hi : Nat), lo < hi → hi < n →
        ufFind uf1' lo = lo → ufFind uf1' hi = hi →
        ufFind uf2 lo = lo → ufFind uf2 hi = hi →
        ufValid n (uf1'.set! hi lo) ∧ ufValid n (uf2.set! hi lo) ∧
          ∀ u, u < n → ufFind (uf1'.set! hi lo) u = ufFind (uf2.set! hi lo) u := by
      intro lo hi hlohi hhi h1lo h1hi h2lo h2hi
      have hsz1 : uf1'.size = n := hvc2.1
      have hv1' : ufValid n (uf1'.set! hi lo) := by
        refine ⟨by simp [hsz1], fun v hv => ?_⟩
        rw [getElem!_setBang]
        by_cases hvh : v = hi
        · subst hvh; simp [hsz1, hhi]; omega
        · simp only [hvh, false_and, ↓reduceIte]; exact hvc2.2 v hv
      have hv2' : ufValid n (uf2.set! hi lo) := by
        refine ⟨by simp [hv2.1], fun v hv => ?_⟩
        rw [getElem!_setBang]
        by_cases hvh : v = hi
        · subst hvh; simp [hv2.1, hhi]; omega
        · simp [hvh, hv2.2 v hv]
      have hfind : ∀ (uf : Array Nat) (hv : ufValid n uf) (hv' : ufValid n (uf.set! hi lo)),
          ufFind uf lo = lo → ufFind uf hi = hi →
          ∀ u, u < n → ufFind (uf.set! hi lo) u = if ufFind uf u = hi then lo else ufFind uf u := by
        intro uf hv hv' hlo hhi_r u hu
        induction u using Nat.strongRecOn with
        | ind u ih =>
          by_cases huh : u = hi
          · subst huh
            rw [ufFind_eq_step hv' hu]
            have hs : (uf.set! u lo)[u]! = lo := by rw [getElem!_setBang]; simp [hv.1, hu]
            rw [hs, hhi_r, ite_eq_left rfl]
            have hlor : uf[lo]! = lo := hlo ▸ ufFind_root hv (by omega)
            have hlor' : (uf.set! u lo)[lo]! = lo := by
              rw [getElem!_setBang]; simp [Nat.ne_of_lt hlohi, hlor]
            unfold ufFind
            exact ufChase_idem _ lo hlor'
          · have hget : (uf.set! hi lo)[u]! = uf[u]! := by rw [getElem!_setBang]; simp [huh]
            by_cases hself : uf[u]! = u
            · have hself' : (uf.set! hi lo)[u]! = u := hget.trans hself
              have hfu : ufFind uf u = u := by unfold ufFind; exact ufChase_idem _ u hself
              have hfu' : ufFind (uf.set! hi lo) u = u := by unfold ufFind; exact ufChase_idem _ u hself'
              rw [hfu', hfu, ite_eq_right huh]
            · have hlt : uf[u]! < u := by have := hv.2 u hu; omega
              rw [ufFind_eq_step hv' hu, hget, ih uf[u]! hlt (by omega), ← ufFind_eq_step hv hu]
      refine ⟨hv1', hv2', fun u hu => ?_⟩
      rw [hfind uf1' hvc2 hv1' h1lo h1hi u hu, hfind uf2 hv2 hv2' h2lo h2hi u hu, hce u hu]
    have h2a : ufFind uf2 a = a := by
      dsimp only [a]; rw [ha]; unfold ufFind; exact ufChase_idem _ _ (ufFind_root hv2 hx)
    have h2b : ufFind uf2 b = b := by
      dsimp only [b]; rw [hb]; unfold ufFind; exact ufChase_idem _ _ (ufFind_root hv2 hy)
    have h1a : ufFind uf1' a = a := (hce a ha_lt).trans h2a
    have h1b : ufFind uf1' b = b := (hce b hb_lt).trans h2b
    by_cases hlt : a < b
    · simp only [hlt, ↓reduceIte]
      exact step a b hlt hb_lt h1a h1b h2a h2b
    · simp only [hlt, ↓reduceIte]
      have hne : a ≠ b := by simpa using hab
      exact step b a (by omega) ha_lt h1b h1a h2b h2a
  · simp only [hab, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hvc2, hv2, hce⟩

private def childRootsStampStep (uf : Array Nat) (mark : Nat)
    (acc : Array Nat × Array Nat) (r : Nat) : Array Nat × Array Nat :=
  match acc with
  | (rs, stamp) =>
    let fr := ufFind uf r
    if fr < stamp.size then
      if stamp[fr]! == mark then (rs, stamp)
      else (rs.push fr, stamp.set! fr mark)
    else if rs.contains fr then (rs, stamp)
    else (rs.push fr, stamp)

private def childRootsFast (uf : Array Nat) (reps : Array (Array Nat)) (children : Array Nat)
    (mark : Nat) (stamp : Array Nat) : Array Nat × Array Nat :=
  children.foldl (fun acc c => reps[c]!.foldl (childRootsStampStep uf mark) acc) (#[], stamp)

private theorem childRootsStampStep_fold (uf1 uf2 : Array Nat) (n mark : Nat)
    (heq : ∀ u, u < n → ufFind uf1 u = ufFind uf2 u)
    (hlt : ∀ u, u < n → ufFind uf1 u < n) :
    ∀ (l : List Nat) (rs stamp : Array Nat),
      stamp.size = n →
      (∀ v, v < n → (stamp[v]! = mark ↔ v ∈ rs.toList)) →
      (∀ r ∈ l, r < n) →
      let out := l.foldl (childRootsStampStep uf1 mark) (rs, stamp)
      out.1 = l.foldl (fun rs r => let fr := ufFind uf2 r; if rs.contains fr then rs else rs.push fr) rs ∧
        out.2.size = n ∧
        (∀ v, v < n → (out.2[v]! = mark ↔ v ∈ out.1.toList)) ∧
        (∀ v, v < n → out.2[v]! = stamp[v]! ∨ out.2[v]! = mark)
  | [], rs, stamp, hsz, hrel, _ => ⟨rfl, hsz, hrel, fun _ _ => Or.inl rfl⟩
  | r :: l, rs, stamp, hsz, hrel, hlr => by
    simp only [List.foldl_cons]
    have hrn : r < n := hlr r List.mem_cons_self
    have hfr_eq : ufFind uf1 r = ufFind uf2 r := heq r hrn
    have hfr_lt : ufFind uf1 r < n := hlt r hrn
    have hfr_sz : ufFind uf1 r < stamp.size := hsz ▸ hfr_lt
    have hstep : childRootsStampStep uf1 mark (rs, stamp) r =
        if ufFind uf1 r < stamp.size then
          if stamp[ufFind uf1 r]! == mark then (rs, stamp)
          else (rs.push (ufFind uf1 r), stamp.set! (ufFind uf1 r) mark)
        else if rs.contains (ufFind uf1 r) then (rs, stamp)
        else (rs.push (ufFind uf1 r), stamp) := rfl
    rw [hstep]
    simp only [hfr_sz, ↓reduceIte]
    have hcont : rs.contains (ufFind uf2 r) = (stamp[ufFind uf1 r]! == mark) := by
      rw [← hfr_eq]
      apply Bool.eq_iff_iff.mpr
      simp only [Array.contains_iff_mem, ← Array.mem_toList_iff, beq_iff_eq]
      exact (hrel (ufFind uf1 r) hfr_lt).symm
    rw [hcont]
    by_cases hst : (stamp[ufFind uf1 r]! == mark) = true
    · simp only [hst, ↓reduceIte]
      exact childRootsStampStep_fold uf1 uf2 n mark heq hlt l rs stamp hsz hrel
        (fun x hx => hlr x (List.mem_cons_of_mem _ hx))
    · simp only [hst, Bool.false_eq_true, ↓reduceIte]
      simp only [hfr_eq]
      have hsz' : (stamp.set! (ufFind uf2 r) mark).size = n := by
        simp [Array.set!_eq_setIfInBounds, hsz]
      have hrel' : ∀ v, v < n →
          ((stamp.set! (ufFind uf2 r) mark)[v]! = mark ↔ v ∈ (rs.push (ufFind uf2 r)).toList) := by
        intro v hv
        rw [getElem!_setBang, Array.toList_push, List.mem_append, List.mem_singleton]
        by_cases hvf : v = ufFind uf2 r
        · subst hvf; simp [hsz, hfr_eq ▸ hfr_lt]
        · simp [hvf, hrel v hv]
      have hrec := childRootsStampStep_fold uf1 uf2 n mark heq hlt l (rs.push (ufFind uf2 r))
        (stamp.set! (ufFind uf2 r) mark) hsz' hrel'
        (fun x hx => hlr x (List.mem_cons_of_mem _ hx))
      refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, fun v hv => ?_⟩
      rcases hrec.2.2.2 v hv with h1 | h1
      · rw [h1, getElem!_setBang]
        by_cases hvf : v = ufFind uf2 r
        · subst hvf; right; simp [hsz, hfr_eq ▸ hfr_lt]
        · left; simp [hvf]
      · exact Or.inr h1

private theorem childRootsFast_spec (uf1 uf2 : Array Nat) (reps : Array (Array Nat))
    (n mark : Nat) (heq : ∀ u, u < n → ufFind uf1 u = ufFind uf2 u)
    (hlt : ∀ u, u < n → ufFind uf1 u < n)
    (hreps : ∀ (c : Nat) r, r ∈ (reps[c]! : Array Nat).toList → r < n)
    (children : Array Nat) (stamp : Array Nat)
    (hsz : stamp.size = n) (hclean : ∀ v, v < n → stamp[v]! < mark) :
    let out := childRootsFast uf1 reps children mark stamp
    out.1 = childRoots uf2 reps children ∧
      out.2.size = n ∧
      ∀ v, v < n → out.2[v]! ≤ mark := by
  have hfold : ∀ (cs : List Nat) (rs stamp : Array Nat),
      stamp.size = n →
      (∀ v, v < n → (stamp[v]! = mark ↔ v ∈ rs.toList)) →
      (∀ v, v < n → stamp[v]! ≤ mark) →
      let out := cs.foldl (fun acc c => reps[c]!.foldl (childRootsStampStep uf1 mark) acc) (rs, stamp)
      out.1 = cs.foldl (fun rs c => reps[c]!.foldl (fun rs r =>
          let fr := ufFind uf2 r; if rs.contains fr then rs else rs.push fr) rs) rs ∧
        out.2.size = n ∧ (∀ v, v < n → out.2[v]! ≤ mark) := by
    intro cs
    induction cs with
    | nil => intro rs stamp hsz _ hle; exact ⟨rfl, hsz, hle⟩
    | cons c cs ih =>
      intro rs stamp hsz hrel hle
      simp only [List.foldl_cons]
      have h1 := childRootsStampStep_fold uf1 uf2 n mark heq hlt (reps[c]! : Array Nat).toList rs stamp hsz hrel
        (fun r hr => hreps c r hr)
      rw [Array.foldl_toList, Array.foldl_toList] at h1
      cases hpair : reps[c]!.foldl (childRootsStampStep uf1 mark) (rs, stamp) with
      | mk rs' stamp' =>
        rw [hpair] at h1
        obtain ⟨e1, e2, e3, e4⟩ := h1
        dsimp only at e1 e2 e3 e4
        have hle' : ∀ v, v < n → stamp'[v]! ≤ mark := by
          intro v hv
          rcases e4 v hv with h | h
          · rw [h]; exact hle v hv
          · rw [h]; exact Nat.le_refl _
        have hrec := ih rs' stamp' e2 e3 hle'
        dsimp only at hrec ⊢
        rw [← e1]
        exact hrec
  unfold childRootsFast childRoots
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  exact hfold children.toList #[] stamp hsz
    (fun v hv => by have := hclean v hv; simp; omega)
    (fun v hv => Nat.le_of_lt (hclean v hv))

private def componentStepFast (dag : Dag) (cls : Array UClass)
    (acc : Array Nat × Array (Array Nat) × Array Nat) (t : Nat) :
    Array Nat × Array (Array Nat) × Array Nat :=
  match acc with
  | (uf, reps, stamp) =>
    if cls[t]! == .certainStored then (uf, reps, stamp)
    else
      match childRootsFast uf reps (dag.node t).children (t + 1) stamp with
      | (rs, stamp) =>
        if cls[t]! == .uncertain then
          let uf := rs.foldl (fun uf r => ufUnionFast uf t r) uf
          (uf, reps.set! t #[t], stamp)
        else (uf, reps.set! t rs, stamp)

private def groupStepFast (cls : Array UClass) (root : Nat → Nat)
    (acc : Array (Option Nat) × Array (Array Nat)) (t : Nat) :
    Array (Option Nat) × Array (Array Nat) :=
  match acc with
  | (idx, groups) =>
    if cls[t]! == .uncertain then
      let r := root t
      match idx[r]! with
      | some i => (idx, groups.modify i (·.push t))
      | none => (idx.set! r (some groups.size), groups.push #[t])
    else (idx, groups)

private theorem groupStepFast_eq (cls : Array UClass) (root : Nat → Nat) :
    groupStepFast cls root = groupStep cls root := by
  funext acc t; cases acc; rfl

/-- `uncertainComponents` with RC=1 updates, path compression, and O(1) stamp dedup. -/
def uncertainComponentsFast (dag : Dag) (cls : Array UClass) : Array (Array Nat) :=
  let n := dag.size
  let uf := (foldRange (componentStepFast dag cls) 0 n
    (Array.range n, Array.replicate n #[], Array.replicate n 0)).1
  (foldRange (groupStepFast cls (ufFind uf)) 0 n (Array.replicate n none, #[])).2

theorem uncertainComponentsFast_eq (dag : Dag) (cls : Array UClass) :
    uncertainComponentsFast dag cls = uncertainComponents dag cls := by
  let n := dag.size
  have huf0 : ufValid n (Array.range n) := by
    refine ⟨by simp, fun v hv => ?_⟩
    rw [getElem!_pos _ v (by simpa using hv)]
    simp
  have hreps0 : ∀ (c : Nat) r, r ∈ ((Array.replicate n (#[] : Array Nat))[c]! : Array Nat).toList → r < n := by
    intro c r hr
    by_cases hc : c < n
    · rw [getElem!_pos _ c (by simpa using hc)] at hr; simp at hr
    · rw [getElem!_neg _ c (by simpa using hc)] at hr; change r ∈ (#[] : Array Nat).toList at hr; simp at hr
  have hstep : ∀ (k s : Nat) (uf1 uf2 : Array Nat) (reps : Array (Array Nat)) (stamp : Array Nat),
      s + k ≤ n →
      ufValid n uf1 → ufValid n uf2 →
      (∀ u, u < n → ufFind uf1 u = ufFind uf2 u) →
      reps.size = n →
      (∀ (c : Nat) r, r ∈ (reps[c]! : Array Nat).toList → r < n) →
      stamp.size = n →
      (∀ v, v < n → stamp[v]! ≤ s) →
      let r1 := (List.range' s k).foldl (componentStepFast dag cls) (uf1, reps, stamp)
      let r2 := (List.range' s k).foldl (componentStep dag cls) (uf2, reps)
      ufValid n r1.1 ∧ ufValid n r2.1 ∧
        (∀ u, u < n → ufFind r1.1 u = ufFind r2.1 u) := by
    intro k
    induction k with
    | zero =>
      intro s uf1 uf2 reps stamp _ hv1 hv2 heq _ _ _ _
      exact ⟨hv1, hv2, heq⟩
    | succ k ih =>
      intro s uf1 uf2 reps stamp hle hv1 hv2 heq hrSz hreps hsSz hsLe
      simp only [List.range'_succ, List.foldl_cons]
      have hsn : s < n := by omega
      unfold componentStepFast componentStep
      dsimp only
      by_cases hcs : (cls[s]! == UClass.certainStored) = true
      · simp only [hcs, ↓reduceIte]
        exact ih (s + 1) uf1 uf2 reps stamp (by omega) hv1 hv2 heq hrSz hreps hsSz
          (fun v hv => Nat.le_trans (hsLe v hv) (Nat.le_succ _))
      · simp only [hcs, Bool.false_eq_true, ↓reduceIte]
        have hlt1 : ∀ u, u < n → ufFind uf1 u < n := fun u hu =>
          Nat.lt_of_le_of_lt (ufFind_le hv1 hu) hu
        have hcr := childRootsFast_spec uf1 uf2 reps n (s + 1) heq hlt1 hreps (dag.node s).children
          stamp hsSz (fun v hv => by have := hsLe v hv; omega)
        cases hcf : childRootsFast uf1 reps (dag.node s).children (s + 1) stamp with
        | mk rs stamp' =>
          rw [hcf] at hcr
          obtain ⟨hrs_eq, hsSz', hsLe'⟩ := hcr
          dsimp only at hrs_eq hsSz' hsLe' ⊢
          have hrs_lt : ∀ r ∈ rs.toList, r < n := by
            intro r hr
            rw [hrs_eq] at hr
            have hcr_lt : ∀ (cs : List Nat) (acc : Array Nat), (∀ x ∈ acc.toList, x < n) →
                ∀ x ∈ (cs.foldl (fun rs c => reps[c]!.foldl (fun rs r =>
                  let fr := ufFind uf2 r; if rs.contains fr then rs else rs.push fr) rs) acc).toList, x < n := by
              intro cs
              induction cs with
              | nil => intro acc hacc; exact hacc
              | cons c cs ihc =>
                intro acc hacc
                simp only [List.foldl_cons]
                apply ihc
                have hinner : ∀ (l : List Nat) (a : Array Nat), (∀ x ∈ a.toList, x < n) →
                    (∀ r ∈ l, r < n) →
                    ∀ x ∈ (l.foldl (fun rs r => let fr := ufFind uf2 r; if rs.contains fr then rs else rs.push fr) a).toList, x < n := by
                  intro l
                  induction l with
                  | nil => intro a ha _; exact ha
                  | cons y l ihl =>
                    intro a ha hl
                    simp only [List.foldl_cons]
                    apply ihl _ _ (fun z hz => hl z (List.mem_cons_of_mem _ hz))
                    intro z hz
                    split at hz
                    · exact ha z hz
                    · rw [Array.toList_push, List.mem_append, List.mem_singleton] at hz
                      rcases hz with hz | rfl
                      · exact ha z hz
                      · have hy := hl y List.mem_cons_self
                        exact Nat.lt_of_le_of_lt (ufFind_le hv2 hy) hy
                rw [← Array.foldl_toList]
                exact hinner (reps[c]! : Array Nat).toList acc hacc (fun y hy => hreps c y hy)
            unfold childRoots at hr
            rw [← Array.foldl_toList] at hr
            exact hcr_lt (dag.node s).children.toList #[] (by simp) r hr
          rw [← hrs_eq]
          by_cases hunc : (cls[s]! == UClass.uncertain) = true
          · simp only [hunc, ↓reduceIte]
            have hufFold : ∀ (l : List Nat) (u1 u2 : Array Nat),
                ufValid n u1 → ufValid n u2 → (∀ u, u < n → ufFind u1 u = ufFind u2 u) →
                (∀ r ∈ l, r < n) →
                let u1' := l.foldl (fun uf r => ufUnionFast uf s r) u1
                let u2' := l.foldl (fun uf r => ufUnion uf s r) u2
                ufValid n u1' ∧ ufValid n u2' ∧ (∀ u, u < n → ufFind u1' u = ufFind u2' u) := by
              intro l
              induction l with
              | nil => intro u1 u2 h1 h2 h3 _; exact ⟨h1, h2, h3⟩
              | cons r l ihl =>
                intro u1 u2 h1 h2 h3 hl
                simp only [List.foldl_cons]
                obtain ⟨h1', h2', h3'⟩ := ufUnion_rel h1 h2 h3 hsn (hl r List.mem_cons_self)
                exact ihl _ _ h1' h2' h3' (fun x hx => hl x (List.mem_cons_of_mem _ hx))
            obtain ⟨hv1', hv2', heq'⟩ := by
              have := hufFold rs.toList uf1 uf2 hv1 hv2 heq hrs_lt
              rw [Array.foldl_toList, Array.foldl_toList] at this
              exact this
            have hreps' : ∀ (c : Nat) r, r ∈ ((reps.set! s #[s])[c]! : Array Nat).toList → r < n := by
              intro c r hr
              rw [getElem!_setBang] at hr
              split at hr
              · simp at hr; omega
              · exact hreps c r hr
            exact ih (s + 1) _ _ (reps.set! s #[s]) stamp' (by omega) hv1' hv2' heq'
              (by simp [hrSz]) hreps' hsSz' hsLe'
          · simp only [hunc, Bool.false_eq_true, ↓reduceIte]
            have hreps' : ∀ (c : Nat) r, r ∈ ((reps.set! s rs)[c]! : Array Nat).toList → r < n := by
              intro c r hr
              rw [getElem!_setBang] at hr
              split at hr
              · exact hrs_lt r hr
              · exact hreps c r hr
            exact ih (s + 1) uf1 uf2 (reps.set! s rs) stamp' (by omega) hv1 hv2 heq
              (by simp [hrSz]) hreps' hsSz' hsLe'
  unfold uncertainComponentsFast uncertainComponents groupByRoot
  dsimp only
  rw [foldRange_eq_range_foldl, foldRange_eq_range_foldl, List.range_eq_range']
  obtain ⟨_, _, hufEq⟩ := hstep n 0 (Array.range n) (Array.range n) (Array.replicate n #[])
    (Array.replicate n 0) (by omega) huf0 huf0 (fun _ _ => rfl) (by simp) hreps0 (by simp)
    (fun v hv => by rw [getElem!_pos _ v (by simpa using hv)]; simp)
  rw [groupStepFast_eq]
  have hg : ∀ (l : List Nat) (acc : Array (Option Nat) × Array (Array Nat)),
      (∀ t ∈ l, t < n) →
      l.foldl (groupStep cls (ufFind ((List.range' 0 n).foldl (componentStepFast dag cls)
        (Array.range n, Array.replicate n #[], Array.replicate n 0)).1)) acc =
      l.foldl (groupStep cls (ufFind ((List.range' 0 n).foldl (componentStep dag cls)
        (Array.range n, Array.replicate n #[])).1)) acc := by
    intro l
    induction l with
    | nil => intro acc _; rfl
    | cons t l ihl =>
      intro acc hl
      simp only [List.foldl_cons]
      have htn : t < n := hl t List.mem_cons_self
      have hst : groupStep cls (ufFind ((List.range' 0 n).foldl (componentStepFast dag cls)
          (Array.range n, Array.replicate n #[], Array.replicate n 0)).1) acc t =
        groupStep cls (ufFind ((List.range' 0 n).foldl (componentStep dag cls)
          (Array.range n, Array.replicate n #[])).1) acc t := by
        unfold groupStep
        rw [hufEq t htn]
      rw [hst]
      exact ihl _ (fun x hx => hl x (List.mem_cons_of_mem _ hx))
  rw [hg (List.range' 0 n) _ (fun t ht => by simp at ht; omega)]

/-- `allocate`, compiled with the fast first tier and direct share counting. -/
def allocateC (layout : ShareLayout) (limits : Limits) (dag : Dag) (deg : Array Nat)
    (order1 : Array Nat) (entries1 roots1 : Array Ixon.Expr) :
    Except SharingError Allocation := do
  let wm := tierWeightsFast order1 entries1 roots1
  let dm := tierDeps order1 entries1
  let weight := fun t => wm.getD t 0
  let deps := fun t => dm.getD t []
  let stored := (order1.toList.mergeSort (· ≤ ·)).toArray
  let (tier, slotStates) ← firstTier order1 weight deps (min 8 order1.size) limits
  let rest := stored.filter (!tier.contains ·)
  let order2 := pinnedOrder dag deg tier ++ kahnOrderFast weight deps rest
  checkInternalLazy ((order2.toList.mergeSort (· ≤ ·)).toArray == stored)
    (fun _ => "the allocated order is not a permutation of the phase-1 table")
  let kept : Bool := refCost layout weight order2 > refCost layout weight order1
  let order := if kept then order1 else order2
  checkInternalLazy (respectsDepsFast order deps)
    (fun _ => "the allocated order places a body reference after its user")
  return { tier, slotStates, order, kept, refCost1 := refCost layout weight order1,
           refCostFinal := refCost layout weight order }

@[csimp] theorem allocate_eq_C : @allocate = @allocateC := by
  funext layout limits dag deg order1 entries1 roots1
  unfold allocate allocateC checkInternal checkInternalLazy
  simp only [tierWeightsFast_eq, kahnOrderFast_eq, respectsDepsFast_eq]
  rfl

/-! ## Width-independent tables, computed once per constant

The three candidates of `canonicalTieredCore` run phases 1-3 on the same
DAG. `Prep.ofDag`, `graphFacts`, the DAG checks of `optimizeUniformExpanded`
and the candidate count of `tieredResult` do not depend on the width; the
copies below take them as arguments, and `canonicalTieredCoreC` computes
them once. Each copy is the specification's body with the table passed in
(the equalities are definitional, plus the order of the checks). -/

/-- The DAG checks of `optimizeUniformExpanded` that come before
`Prep.ofDag`. -/
def uniformDagChecks (ex : Expanded) : Except SharingError Unit := do
  unless childrenPrecede ex.dag.nodes do
    throw (.internal "DAG children do not precede their parents")
  unless ex.dag.nodes.all (fun node => node.children.size == node.head.arity) do
    throw (.internal "DAG node arity")
  unless ex.roots.all (· < ex.dag.size) do
    throw (.internal "root ID out of range")
  unless (reachMarks ex.dag.nodes ex.roots).all id do
    throw (.internal "DAG term unreachable from the roots")

/-- The telescope-spine check of `optimizeUniformExpanded`. -/
def uniformSpineCheck (ex : Expanded) (p : Prep) : Except SharingError Unit := do
  unless (List.range ex.dag.size).all (fun t => p.spineLen[t]! < teleSubaddEnd) do
    throw (.formatBound "telescope spine length" teleSubaddEnd)

/-- `uniformStage` with the graph facts `f` passed in. -/
def uniformStageF (w : Nat) (ex : Expanded) (p : Prep) (f : GraphFacts) : UStage :=
  let n := ex.dag.size
  let cand := searchCandidates p f w
  let b0 := uniformBounds p w cand
  let vis0 := visibleCounts ex.dag ex.roots cand
  let nCand := (cand.filter id).size
  let thetaMax : _root_.Int := tag0StepBound nCand + 1
  let clsMax := classifyWith p f w b0 vis0 thetaMax
  let nCsMax := (clsMax.filter (· == .certainStored)).size
  let theta : _root_.Int := if tag0Size nCand == tag0Size nCsMax then 1 else thetaMax
  let cls := if theta == 1 then classifyWith p f w b0 vis0 1 else clsMax
  let pick (c : UClass) := (Array.range n).filter (cls[·]! == c)
  let cs := pick .certainStored
  let unc := pick .uncertain
  let opaq := cs.foldl (fun acc t => acc.set! t true) (Array.replicate n false)
  let widthCs : Array (Option Nat) :=
    cs.foldl (fun acc t => acc.set! t (some w)) (Array.replicate n none)
  let allTrue := Array.replicate n true
  { f, cand, b0, vis0, theta, cls, cs, ce := pick .certainExcluded, unc,
    low := pick .lowDegree, opaq, up := UPrep.mk' p w opaq, widthCs, allTrue,
    baseEv := p.eval widthCs allTrue, comps := uncertainComponents ex.dag cls,
    slack := tag0Size (cs.size + unc.size) - tag0Size cs.size,
    rootCount := ex.roots.foldl (fun acc r => acc.modify r (· + 1)) (Array.replicate n 0) }

theorem uniformStage_eq_F (w : Nat) (ex : Expanded) (p : Prep) :
    uniformStage w ex p = uniformStageF w ex p (graphFacts ex.dag ex.roots) := by
  unfold uniformStage uniformStageF
  rfl

/-- `uniformChoose` with the graph facts `f` passed in. -/
def uniformChooseF (w : Nat) (limits : Limits) (ex : Expanded) (p : Prep) (f : GraphFacts) :
    Except SharingError UniformChoice := do
  let sg := uniformStageF w ex p f
  unless componentsChecked ex.dag sg.cls sg.opaq sg.comps (componentLabels ex.dag.size sg.comps) do
    throw (.internal "uncertain components are not a separated partition")
  let (results, states, costEvals) ← searchComponents limits ex sg
  let (chosenDelta, chosenX, lowerBracket) ← uniformKnapsack limits sg.cs.size results
  let modelInt : _root_.Int := (csBase ex p sg : Nat) + chosenDelta +
    (tag0Size (sg.cs.size + chosenX.size) : _root_.Int)
  if modelInt < 0 then throw (.internal "negative model length")
  let model := modelInt.toNat
  if model > limits.maxOutputBytes then
    throw (.resourceExhausted .outputBytes limits.maxOutputBytes)
  return { facts := sg.f, certainStored := sg.cs, certainExcluded := sg.ce, uncertain := sg.unc,
           lowDegree := sg.low, components := sg.comps, stored := mergeSorted sg.cs chosenX, model,
           states, costEvals, lowerBracket }

theorem uniformChoose_eq_F (w : Nat) (limits : Limits) (ex : Expanded) (p : Prep) :
    uniformChoose w limits ex p = uniformChooseF w limits ex p (graphFacts ex.dag ex.roots) := by
  unfold uniformChoose uniformChooseF
  rw [uniformStage_eq_F]

/-! ## The component loop on the areas

`uniformChooseG` runs the component loop as `searchComponentsArea` (the
search on each component's area with the truncated evaluation), which is
`searchComponentsWith` when the stage's tables are those of `uniformStageF`
on `Prep.ofDag` of a DAG that passed `uniformDagChecks`
(`AreaProof.searchComponentsArea_eq`). -/

/-- `uniformChooseF` with the component loop on the areas. -/
def uniformChooseG (w : Nat) (limits : Limits) (ex : Expanded) (p : Prep) (f : GraphFacts) :
    Except SharingError UniformChoice := do
  let sg := uniformStageF w ex p f
  unless componentsChecked ex.dag sg.cls sg.opaq sg.comps (componentLabels ex.dag.size sg.comps) do
    throw (.internal "uncertain components are not a separated partition")
  let (results, states, costEvals) ← searchComponentsArea limits ex sg.f sg.up sg.cand sg.b0
    sg.vis0 sg.rootCount sg.slack sg.theta sg.baseEv sg.widthCs sg.allTrue sg.unc sg.opaq sg.comps
  let (chosenDelta, chosenX, lowerBracket) ← uniformKnapsack limits sg.cs.size results
  let modelInt : _root_.Int := (csBase ex p sg : Nat) + chosenDelta +
    (tag0Size (sg.cs.size + chosenX.size) : _root_.Int)
  if modelInt < 0 then throw (.internal "negative model length")
  let model := modelInt.toNat
  if model > limits.maxOutputBytes then
    throw (.resourceExhausted .outputBytes limits.maxOutputBytes)
  return { facts := sg.f, certainStored := sg.cs, certainExcluded := sg.ce, uncertain := sg.unc,
           lowDegree := sg.low, components := sg.comps, stored := mergeSorted sg.cs chosenX, model,
           states, costEvals, lowerBracket }

theorem upPrep_fields (p : Prep) (w : Nat) (opaq : Array Bool) :
    (UPrep.mk' p w opaq).prep = p ∧ (UPrep.mk' p w opaq).w = w ∧
      (UPrep.mk' p w opaq).opaq = opaq := by
  unfold UPrep.mk'
  exact ⟨rfl, rfl, rfl⟩

/-- The widths of the certain-stored terms are `w` exactly where they are
marked opaque. -/
theorem widths_fold (w n : Nat) (cs : Array Nat) (u : Nat) :
    widthOf (cs.foldl (fun acc t => acc.set! t (some w)) (Array.replicate n none)) u =
      if (cs.foldl (fun acc t => acc.set! t true) (Array.replicate n false))[u]! then some w
      else none := by
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  have key : ∀ (l : List Nat) (W : Array (Option Nat)) (O : Array Bool), W.size = O.size →
      (∀ u, widthOf W u = if O[u]! then some w else none) →
      ∀ u, widthOf (l.foldl (fun acc t => acc.set! t (some w)) W) u =
        if (l.foldl (fun acc t => acc.set! t true) O)[u]! then some w else none := by
    intro l
    induction l with
    | nil => intro W O _ h; exact h
    | cons t l ih =>
      intro W O hs h
      simp only [List.foldl_cons]
      apply ih _ _ (by simp [hs])
      intro v
      rw [getElem!_setBang]
      by_cases hv : v = t ∧ t < O.size
      · rw [ite_eq_left hv]
        obtain ⟨rfl, ht⟩ := hv
        unfold widthOf
        simp [hs, ht]
      · rw [ite_eq_right hv, ← h v]
        unfold widthOf
        by_cases hvt : v = t
        · subst hvt
          have : ¬ v < W.size := by rw [hs]; exact fun h' => hv ⟨rfl, h'⟩
          simp [this]
        · simp [Ne.symm hvt]
  apply key _ _ _ (by simp)
  intro v
  unfold widthOf
  by_cases hv : v < n
  · rw [getElem!_pos _ v (by simpa using hv)]; simp [hv]
  · rw [getElem!_neg _ v (by simpa using hv)]; simp [hv]

/-- The facts of the stage that the area search relies on. -/
private theorem stageOK_F (w : Nat) (ex : Expanded) (f : GraphFacts) (hdag : AreaProof.DagOK ex.dag) :
    AreaProof.StageOK ex (uniformStageF w ex (Prep.ofDag ex.dag) f).up
      (uniformStageF w ex (Prep.ofDag ex.dag) f).baseEv
      (uniformStageF w ex (Prep.ofDag ex.dag) f).widthCs
      (uniformStageF w ex (Prep.ofDag ex.dag) f).allTrue := by
  have hf := upPrep_fields (Prep.ofDag ex.dag) w (uniformStageF w ex (Prep.ofDag ex.dag) f).opaq
  have hup : (uniformStageF w ex (Prep.ofDag ex.dag) f).up =
      UPrep.mk' (Prep.ofDag ex.dag) w (uniformStageF w ex (Prep.ofDag ex.dag) f).opaq := rfl
  rw [← hup] at hf
  obtain ⟨h1, h2, h3⟩ := hf
  refine ⟨hdag, h1, fun u => ?_, rfl, by rw [h1]; rfl⟩
  rw [h3, h2]
  exact widths_fold w ex.dag.size _ u

private theorem uniformChoose_eq_G (w : Nat) (limits : Limits) (ex : Expanded) (f : GraphFacts)
    (hdag : AreaProof.DagOK ex.dag) :
    uniformChooseG w limits ex (Prep.ofDag ex.dag) f =
      uniformChooseF w limits ex (Prep.ofDag ex.dag) f := by
  unfold uniformChooseG uniformChooseF
  simp only [AreaProof.searchComponentsArea_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (stageOK_F w ex f hdag), searchComponents_eq_via, searchComponentsVia]

/-- The DAG checks give the facts of the DAG the area search relies on. -/
private theorem dagOK_of_checks {ex : Expanded} (h : uniformDagChecks ex = .ok ()) :
    AreaProof.DagOK ex.dag := by
  unfold uniformDagChecks at h
  by_cases h1 : childrenPrecede ex.dag.nodes = true
  · by_cases h2 : (ex.dag.nodes.all fun node => node.children.size == node.head.arity) = true
    · refine ⟨h1, fun t ht => ?_⟩
      have ht' : t < ex.dag.nodes.size := by simpa [Dag.size] using ht
      have := Array.all_eq_true.mp h2 t ht'
      have hn : ex.dag.node t = ex.dag.nodes[t] := by
        unfold Dag.node; simp [ht']
      rw [hn]
      simpa using this
    · simp [h1, h2] at h
      cases h
  · simp [h1] at h
    cases h

/-- `inClassCheck` with the in-degrees `deg` passed in. -/
def inClassCheckD (deg : Array Nat) (stored : Array Nat) : Bool :=
  (List.range stored.size).all (fun i => decide (i + 1 < stored.size → stored[i]! < stored[i + 1]!)) &&
    stored.all (fun t => decide (2 ≤ deg[t]!))

/-- `uniformFinish` with the in-degrees `deg` passed in. -/
def uniformFinishF (w : Nat) (limits : Limits) (ex : Expanded) (p : Prep) (deg : Array Nat)
    (c : UniformChoice) : Except SharingError UniformSharingResult := do
  let n := ex.dag.size
  let stored := c.stored
  let model := c.model
  unless stored.all (· < n) do
    throw (.internal "stored term out of range")
  unless inClassCheckD deg stored do
    throw (.internal "stored terms are not increasing terms of in-degree at least 2")
  let order := pinnedOrder ex.dag c.facts.deg stored
  let width := stored.foldl (fun acc t => acc.set! t (some w)) (Array.replicate n none)
  let (entries, roots, predicted, work) ← p.materializeDependent order ex.roots width limits
  unless predicted == model do
    throw (.internal s!"uniform model length {model} differs from the full evaluation {predicted}")
  let (entryIds, rootIds, _) ← reexpand limits ex.dag entries roots
  unless entryIds == order do
    throw (.internal "materialized entries do not expand to the stored terms")
  unless rootIds == ex.roots do
    throw (.internal "materialized roots do not expand to the input roots")
  let measured := tag0Size entries.size + exprsSize entries + exprsSize roots
  let unshared := tag0Size 0 + rootsCost p.base ex.roots
  let stats : Stats :=
    { exprVisits := ex.visits, internedNodes := ex.internedNodes, distinctSubterms := n,
      candidates := c.certainStored.size + c.uncertain.size, statesExpanded := c.states,
      costEvals := c.costEvals, materializedNodes := work, outputBytes := measured }
  return {
    result := { roots, sharing := entries, tableTerms := order, variableBytes := measured,
                modelBytes := model, unsharedBytes := unshared, stats }
    stored, certainStored := c.certainStored, certainExcluded := c.certainExcluded,
    uncertain := c.uncertain, lowDegree := c.lowDegree, components := c.components,
    statesVisited := c.states, lowerBracket := c.lowerBracket }

theorem uniformFinish_eq_F (w : Nat) (limits : Limits) (ex : Expanded) (p : Prep)
    (c : UniformChoice) :
    uniformFinish w limits ex p c =
      uniformFinishF w limits ex p (graphFacts ex.dag ex.roots).deg c := by
  unfold uniformFinish uniformFinishF inClassCheck inClassCheckD
  rfl

/-- `uniformFinishF` with `ReIndex.ofDag` passed in. -/
def uniformFinishIx (w : Nat) (limits : Limits) (ex : Expanded) (p : Prep) (deg : Array Nat)
    (reIx : ReIndex) (c : UniformChoice) : Except SharingError UniformSharingResult := do
  let n := ex.dag.size
  let stored := c.stored
  let model := c.model
  unless stored.all (· < n) do
    throw (.internal "stored term out of range")
  unless inClassCheckD deg stored do
    throw (.internal "stored terms are not increasing terms of in-degree at least 2")
  let order := pinnedOrder ex.dag c.facts.deg stored
  let width := stored.foldl (fun acc t => acc.set! t (some w)) (Array.replicate n none)
  let (entries, roots, predicted, work) ← p.materializeDependent order ex.roots width limits
  unless predicted == model do
    throw (.internal s!"uniform model length {model} differs from the full evaluation {predicted}")
  let (entryIds, rootIds, _) ← reexpandWithIndex limits ex.dag reIx entries roots
  unless entryIds == order do
    throw (.internal "materialized entries do not expand to the stored terms")
  unless rootIds == ex.roots do
    throw (.internal "materialized roots do not expand to the input roots")
  let measured := tag0Size entries.size + exprsSize entries + exprsSize roots
  let unshared := tag0Size 0 + rootsCost p.base ex.roots
  let stats : Stats :=
    { exprVisits := ex.visits, internedNodes := ex.internedNodes, distinctSubterms := n,
      candidates := c.certainStored.size + c.uncertain.size, statesExpanded := c.states,
      costEvals := c.costEvals, materializedNodes := work, outputBytes := measured }
  return {
    result := { roots, sharing := entries, tableTerms := order, variableBytes := measured,
                modelBytes := model, unsharedBytes := unshared, stats }
    stored, certainStored := c.certainStored, certainExcluded := c.certainExcluded,
    uncertain := c.uncertain, lowDegree := c.lowDegree, components := c.components,
    statesVisited := c.states, lowerBracket := c.lowerBracket }

theorem uniformFinishIx_eq_F (w : Nat) (limits : Limits) (ex : Expanded) (p : Prep)
    (deg : Array Nat) (c : UniformChoice) :
    uniformFinishIx w limits ex p deg (ReIndex.ofDag ex.dag) c =
      uniformFinishF w limits ex p deg c := by
  unfold uniformFinishIx uniformFinishF
  simp only [← reexpand_eq_withIndex]

theorem layoutBytes_eq_measured (layout : ShareLayout) (entries roots : Array Ixon.Expr) :
    layoutBytes layout entries roots =
      tag0Size entries.size + exprsSize entries + exprsSize roots := by
  cases layout
  rfl

theorem uniformFinishF_layoutBytes (layout : ShareLayout) (w : Nat) (limits : Limits)
    (ex : Expanded) (p : Prep) (deg : Array Nat) (c : UniformChoice)
    {u : UniformSharingResult} (hu : uniformFinishF w limits ex p deg c = .ok u) :
    u.result.variableBytes = layoutBytes layout u.result.sharing u.result.roots := by
  unfold uniformFinishF at hu
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hu
  split at hu <;> try cases hu
  split at hu <;> try cases hu
  split at hu <;> try cases hu
  split at hu <;> try cases hu
  split at hu <;> try cases hu
  split at hu <;> try cases hu
  split at hu <;> try cases hu
  exact (layoutBytes_eq_measured layout _ _).symm

/-- `optimizeUniformExpanded` after its DAG checks, with the DAG tables `p`,
the graph facts `f` and the outcome of the spine check passed in. -/
def optimizeUniformF (w : Nat) (limits : Limits) (ex : Expanded) (p : Prep) (f : GraphFacts)
    (spine : Except SharingError Unit) : Except SharingError UniformSharingResult := do
  spine
  let c ← uniformChooseF w limits ex p f
  uniformFinishF w limits ex p f.deg c

/-- `optimizeUniformF` with the component loop on the areas. -/
def optimizeUniformG (w : Nat) (limits : Limits) (ex : Expanded) (p : Prep) (f : GraphFacts)
    (spine : Except SharingError Unit) : Except SharingError UniformSharingResult := do
  spine
  let c ← uniformChooseG w limits ex p f
  uniformFinishF w limits ex p f.deg c

/-- `optimizeUniformG` with `ReIndex.ofDag` passed in. -/
def optimizeUniformIx (w : Nat) (limits : Limits) (ex : Expanded) (p : Prep) (f : GraphFacts)
    (reIx : ReIndex) (spine : Except SharingError Unit) :
    Except SharingError UniformSharingResult := do
  spine
  let c ← uniformChooseG w limits ex p f
  uniformFinishIx w limits ex p f.deg reIx c

theorem optimizeUniformIx_eq_G (w : Nat) (limits : Limits) (ex : Expanded) (p : Prep)
    (f : GraphFacts) (spine : Except SharingError Unit) :
    optimizeUniformIx w limits ex p f (ReIndex.ofDag ex.dag) spine =
      optimizeUniformG w limits ex p f spine := by
  unfold optimizeUniformIx optimizeUniformG
  simp only [uniformFinishIx_eq_F]

theorem optimizeUniformG_layoutBytes (layout : ShareLayout) (w : Nat) (limits : Limits)
    (ex : Expanded) (p : Prep) (f : GraphFacts) (spine : Except SharingError Unit)
    {u : UniformSharingResult} (hu : optimizeUniformG w limits ex p f spine = .ok u) :
    u.result.variableBytes = layoutBytes layout u.result.sharing u.result.roots := by
  unfold optimizeUniformG at hu
  dsimp only [Bind.bind, Except.bind] at hu
  split at hu <;> try cases hu
  split at hu <;> try cases hu
  exact uniformFinishF_layoutBytes layout w limits ex p f.deg _ hu

private theorem optimizeUniform_eq_G (w : Nat) (limits : Limits) (ex : Expanded) (p : Prep)
    (f : GraphFacts) (spine : Except SharingError Unit) (hp : p = Prep.ofDag ex.dag)
    (hdag : AreaProof.DagOK ex.dag) :
    optimizeUniformG w limits ex p f spine = optimizeUniformF w limits ex p f spine := by
  subst hp
  unfold optimizeUniformG optimizeUniformF
  rw [uniformChoose_eq_G w limits ex f hdag]

theorem optimizeUniformExpanded_eq_F (w : Nat) (limits : Limits) (ex : Expanded) :
    optimizeUniformExpanded w limits ex =
      if w == 0 then throw (.formatBound "uniform Share width" 0)
      else (uniformDagChecks ex).bind fun _ =>
        optimizeUniformF w limits ex (Prep.ofDag ex.dag) (graphFacts ex.dag ex.roots)
          (uniformSpineCheck ex (Prep.ofDag ex.dag)) := by
  unfold optimizeUniformExpanded optimizeUniformF uniformDagChecks uniformSpineCheck
  simp only [uniformChoose_eq_F, uniformFinish_eq_F]
  cases (w == 0) <;>
  cases childrenPrecede ex.dag.nodes <;>
  cases ex.dag.nodes.all (fun node => node.children.size == node.head.arity) <;>
  cases ex.roots.all (· < ex.dag.size) <;>
  cases (reachMarks ex.dag.nodes ex.roots).all id <;>
  cases (List.range ex.dag.size).all (fun t => (Prep.ofDag ex.dag).spineLen[t]! < teleSubaddEnd) <;>
  rfl

/-- `tieredResult` with the candidate count `k` and the phase-1 layout length
passed in. -/
def tieredResultF (layout : ShareLayout) (w : Nat) (u : UniformSharingResult) (a : Allocation)
    (m : Rematerialized) (k phase1Layout : Nat) : TieredSharingResult :=
  let stats : TieredStats :=
    { layout := layout, candidateCount := k, w := w,
      candidateLengths := #[(w, m.bytes)], phase1ModelBytes := u.result.modelBytes,
      phase1LayoutBytes := phase1Layout, slotStates := a.slotStates, firstTier := a.tier,
      keptPhase1Order := a.kept, phase1RefCost := a.refCost1, finalRefCost := a.refCostFinal,
      phase3LayoutBytes := m.bytes, savings := phase1Layout - m.bytes }
  let rstats : Stats :=
    { u.result.stats with materializedNodes := m.work, outputBytes := m.measured }
  let res : ExactSharingResult :=
    { u.result with
      roots := m.roots, sharing := m.entries, tableTerms := a.order,
      variableBytes := m.measured, modelBytes := m.bytes, stats := rstats }
  { result := res, phase1 := u, stats := stats }

/-- The candidate count of `tieredResult`: terms with in-degree at least 2
and unshared length at least 2. -/
def tieredCandidateCount (n : Nat) (p : Prep) (f : GraphFacts) : Nat :=
  ((Array.range n).filter fun t => f.deg[t]! ≥ 2 && p.base[t]! ≥ 2).size

theorem tieredResult_eq_F (layout : ShareLayout) (ex : Expanded) (w : Nat)
    (u : UniformSharingResult) (a : Allocation) (m : Rematerialized) :
    tieredResult layout ex w u a m =
      tieredResultF layout w u a m
        (tieredCandidateCount ex.dag.size (Prep.ofDag ex.dag) (graphFacts ex.dag ex.roots))
        (layoutBytes layout u.result.sharing u.result.roots) := by
  unfold tieredResult tieredResultF tieredCandidateCount
  rfl

/-- `rematerialize` with the DAG tables `p` passed in. -/
def rematerializeP (p : Prep) (layout : ShareLayout) (limits : Limits) (ex : Expanded)
    (order : Array Nat) (phase1Layout : Nat) : Except SharingError Rematerialized := do
  let (entries, roots, predicted, work) ←
    materializeTableOnePass p order ex.roots limits layout.widthAt
  let priced := layoutBytes layout entries roots
  checkInternalLazy (priced == predicted)
    (fun _ => s!"layout length {priced} differs from the evaluation {predicted}")
  checkInternalLazy (predicted ≤ phase1Layout)
    (fun _ => s!"re-materialization {predicted} is longer than phase 1 {phase1Layout}")
  let (entryIds, rootIds, _) ← reexpand limits ex.dag entries roots
  checkInternalLazy (entryIds == order)
    (fun _ => "re-materialized entries do not expand to the stored terms")
  checkInternalLazy (rootIds == ex.roots)
    (fun _ => "re-materialized roots do not expand to the input roots")
  checkInternalLazy ((entries ++ roots).all fun e => (wireCounts e).isSome)
    (fun _ => "a re-materialized expression has a count outside the wire domain")
  return { entries, roots, bytes := predicted, work, measured := priced }

theorem rematerialize_eq_P (layout : ShareLayout) (limits : Limits) (ex : Expanded)
    (order : Array Nat) (phase1Layout : Nat) :
    rematerialize layout limits ex order phase1Layout =
      rematerializeP (Prep.ofDag ex.dag) layout limits ex order phase1Layout := by
  unfold rematerialize rematerializeP checkInternal checkInternalLazy
  rfl

private theorem array_all_append {α : Type} (a b : Array α) (p : α → Bool) :
    (a ++ b).all p = (a.all p && b.all p) := by
  rw [← Array.all_toList, Array.toList_append, List.all_append, Array.all_toList, Array.all_toList]


/-! ## Batch-32 UInt32 Four-Russians exact `ancestorWork` for `materializeTableOnePass` -/

private theorem perm_sum_eq {l1 l2 : List Nat} (h : l1.Perm l2) : l1.sum = l2.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem sum_map_one : ∀ (l : List Nat), (l.map (fun _ => 1)).sum = l.length
  | [] => rfl
  | _ :: l => by simp [sum_map_one l]; omega

private theorem list_range'_succ_append (s : Nat) :
    ∀ k, List.range' s (k + 1) = List.range' s k ++ [s + k]
  | 0 => by simp [List.range']
  | k + 1 => by
    rw [List.range'_succ, list_range'_succ_append (s + 1) k, List.range'_succ]
    simp [Nat.add_assoc, Nat.add_comm 1 k]

private def ancWorkSum (dag : Dag) (sc : Array Nat) (t : Nat) : Nat :=
  let marks := ancestorMarks dag t
  foldRange (fun acc u => if marks[u]! then acc + (1 + sc[u]!) else acc) 0 dag.size 0

private theorem ancWorkSum_modify (dag : Dag) (sc : Array Nat) (hsz : sc.size = dag.size)
    (t x : Nat) :
    ancWorkSum dag (sc.modify x (· + 1)) t =
      ancWorkSum dag sc t + if (x < dag.size && (ancestorMarks dag t)[x]!) then 1 else 0 := by
  unfold ancWorkSum
  let marks := ancestorMarks dag t
  have hfold_add : ∀ (k' s' a d : Nat),
      foldRange (fun acc u => if marks[u]! then acc + (1 + sc[u]!) else acc) s' k' (a + d) =
      foldRange (fun acc u => if marks[u]! then acc + (1 + sc[u]!) else acc) s' k' a + d := by
    intro k'
    induction k' with
    | zero => intro s' a d; rfl
    | succ k' ih' =>
      intro s' a d
      unfold foldRange
      by_cases hm : marks[s']! = true
      · simp only [hm, ↓reduceIte]
        have : a + d + (1 + sc[s']!) = a + (1 + sc[s']!) + d := by omega
        rw [this, ih']
      · simp only [hm, Bool.false_eq_true, ↓reduceIte, ih']
  suffices h : ∀ (k s acc : Nat), s + k ≤ dag.size →
      foldRange (fun acc u => if marks[u]! then acc + (1 + (sc.modify x (· + 1))[u]!) else acc) s k acc =
      foldRange (fun acc u => if marks[u]! then acc + (1 + sc[u]!) else acc) s k acc +
        if (decide (s ≤ x) && decide (x < s + k) && marks[x]!) then 1 else 0 by
    have h0 := h dag.size 0 0 (by omega)
    rw [Nat.zero_add] at h0
    have hcond : (decide (0 ≤ x) && decide (x < dag.size) && marks[x]!) = (decide (x < dag.size) && marks[x]!) := by
      simp
    simpa only [hcond] using h0
  intro k
  induction k with
  | zero =>
    intro s acc _
    have hfalse : (decide (s ≤ x) && decide (x < s + 0) && marks[x]!) = false := by
      by_cases h1 : s ≤ x
      · have h2 : decide (x < s + 0) = false := decide_eq_false (by omega)
        rw [h2]; simp
      · have h2 : decide (s ≤ x) = false := decide_eq_false h1
        rw [h2]; rfl
    rw [hfalse]; simp [foldRange]
  | succ k ih =>
    intro s acc hle
    unfold foldRange
    rw [ih (s + 1) _ (by omega)]
    by_cases hxs : x = s
    · subst hxs
      have hsc_x : (sc.modify x (· + 1))[x]! = sc[x]! + 1 := by
        rw [getElem!_pos _ x (by simp [hsz]; omega), getElem!_pos _ x (by omega), Array.getElem_modify]
        simp
      rw [hsc_x]
      have h1 : (decide (x + 1 ≤ x) && decide (x < x + 1 + k) && marks[x]!) = false := by
        have : decide (x + 1 ≤ x) = false := decide_eq_false (by omega)
        simp [this]
      have h2 : (decide (x ≤ x) && decide (x < x + (k + 1)) && marks[x]!) = marks[x]! := by
        simp
      rw [h1, h2]
      cases hm : marks[x]!
      · simp
      · simp only [↓reduceIte]
        have hstep : acc + (1 + (sc[x]! + 1)) = (acc + (1 + sc[x]!)) + 1 := by omega
        rw [hstep, hfold_add]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    · have hsc_s : (sc.modify x (· + 1))[s]! = sc[s]! := by
        have hs1 : s < (sc.modify x (· + 1)).size := by rw [Array.size_modify, hsz]; omega
        have hs2 : s < sc.size := by rw [hsz]; omega
        rw [getElem!_pos (sc.modify x (· + 1)) s hs1, getElem!_pos sc s hs2, Array.getElem_modify]
        simp [hxs]
      rw [hsc_s]
      have hcond : (decide (s + 1 ≤ x) && decide (x < s + 1 + k) && marks[x]!) =
          (decide (s ≤ x) && decide (x < s + (k + 1)) && marks[x]!) := by
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        constructor <;> rintro ⟨⟨ha, hb⟩, hc⟩ <;> exact ⟨⟨by omega, by omega⟩, hc⟩
      rw [hcond]

private theorem head_arity_le_three (h : Head) : h.arity ≤ 3 := by
  cases h <;> simp [Head.arity]

private theorem list_modify_push_sum (u : Nat) :
    ∀ (xs : List (Array Nat)) (i : Nat), i < xs.length →
      ((xs.modify i (·.push u)).map Array.size).sum = (xs.map Array.size).sum + 1
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | y :: ys, 0, _ => by simp [List.modify]; omega
  | y :: ys, i + 1, hi => by
    have hmod : (y :: ys).modify (i + 1) (·.push u) = y :: ys.modify i (·.push u) := rfl
    rw [hmod]
    simp only [List.map_cons, List.sum_cons]
    rw [list_modify_push_sum u ys i (by simpa using hi)]
    omega

private theorem list_sum_map_modify_push (u : Nat) :
    ∀ (l : List Nat) (ps : Array (Array Nat)),
      ((l.foldl (fun ps c => ps.modify c (·.push u)) ps).toList.map Array.size).sum ≤
        (ps.toList.map Array.size).sum + l.length
  | [], ps => by simp
  | c :: l, ps => by
    simp only [List.foldl_cons, List.length_cons]
    have hrec := list_sum_map_modify_push u l (ps.modify c (·.push u))
    have hmod : ((ps.modify c (·.push u)).toList.map Array.size).sum ≤
        (ps.toList.map Array.size).sum + 1 := by
      by_cases hc : c < ps.size
      · have hto : (ps.modify c (·.push u)).toList = ps.toList.modify c (·.push u) := by
          apply List.ext_getElem
          · simp
          · intro j hj1 hj2
            simp [List.getElem_modify]
        rw [hto, list_modify_push_sum u ps.toList c (by simpa using hc)]
        exact Nat.le_refl _
      · have hnoop : ps.modify c (·.push u) = ps := by
          apply Array.ext
          · simp
          · intro j hj1 hj2
            rw [Array.getElem_modify]
            have hne : c ≠ j := by omega
            simp [hne]
        rw [hnoop]; omega
    omega

private theorem parentEdgeLists_total_edges {dag : Dag}
    (har : dag.nodes.all (fun node => node.children.size == node.head.arity) = true) :
    ((parentEdgeLists dag).toList.map Array.size).sum ≤ 3 * dag.size := by
  unfold parentEdgeLists
  have hzero : ((Array.replicate dag.size (#[] : Array Nat)).toList.map Array.size).sum = 0 := by
    have : ∀ m, ((Array.replicate m (#[] : Array Nat)).toList.map Array.size).sum = 0 := by
      intro m
      induction m with
      | zero => simp
      | succ m _ => simp [List.replicate_succ]
    exact this dag.size
  have hinv := foldRange_induction
    (fun (ps : Array (Array Nat)) u =>
      (dag.node u).children.foldl (fun ps c => ps.modify c (·.push u)) ps)
    (fun j ps => (ps.toList.map Array.size).sum ≤ 3 * j) dag.size 0
    (Array.replicate dag.size #[]) (by simp)
    (fun j ps _ hj hle => by
      rw [← Array.foldl_toList]
      have h1 := list_sum_map_modify_push j (dag.node j).children.toList ps
      have h2 : (dag.node j).children.size ≤ 3 := by
        have hlt : j < dag.nodes.size := by simpa [Dag.size] using hj
        rw [Array.all_eq_true] at har
        have hnode := har j hlt
        have heq : (dag.node j).children.size = (dag.node j).head.arity := by
          rw [dag_node_of_lt (by simpa [Dag.size] using hlt)]
          exact beq_iff_eq.mp hnode
        rw [heq]
        exact head_arity_le_three _
      simp only [Array.length_toList] at h1
      omega)
  simpa using hinv

private theorem sum_sublist_nodup_le {n : Nat} (f : Nat → Nat) :
    ∀ (l : List Nat), l.Nodup → (∀ u ∈ l, u < n) →
      (l.map f).sum ≤ ((List.range n).map f).sum := by
  intro l hnd hlt
  have hperm : ∃ r, (l ++ r).Perm (List.range n) := by
    refine ⟨(List.range n).filter (fun x => !l.contains x), ?_⟩
    rw [List.perm_ext_iff_of_nodup]
    · intro x
      simp only [List.mem_append, List.mem_filter, List.mem_range, Bool.not_eq_true',
        List.contains_eq_mem, decide_eq_false_iff_not]
      constructor
      · rintro (hx | ⟨hx, _⟩)
        · exact hlt x hx
        · exact hx
      · intro hx
        by_cases hxl : x ∈ l
        · exact Or.inl hxl
        · exact Or.inr ⟨hx, hxl⟩
    · rw [List.nodup_append]
      refine ⟨hnd, List.nodup_range.sublist List.filter_sublist, fun a ha b hb hab => ?_⟩
      subst hab
      simp only [List.mem_filter, List.mem_range, Bool.not_eq_true',
        List.contains_eq_mem, decide_eq_false_iff_not] at hb
      exact hb.2 ha
    · exact List.nodup_range
  obtain ⟨r, hperm⟩ := hperm
  have hsum := perm_sum_eq (hperm.map f)
  rw [List.map_append, List.sum_append] at hsum
  omega

private theorem range_map_array_size (ps : Array (Array Nat)) :
    ((List.range ps.size).map (fun u => (ps[u]?.getD #[]).size)).sum =
      (ps.toList.map Array.size).sum := by
  have h1 : (List.range ps.size).map (fun u => (ps[u]?.getD #[]).size) = ps.toList.map Array.size := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, Array.getElem_toList]
    have hi : i < ps.size := by simpa using h1
    rw [Array.getElem?_eq_getElem hi, Option.getD_some]
  rw [h1]

private structure AwInv (dag : Dag) (parents : Array (Array Nat)) (sc : Array Nat)
    (epoch t k j : Nat) (mark queue : Array Nat) (sum : Nat) : Prop where
  markSz : mark.size = dag.size
  markLe : ∀ u, u < dag.size → mark[u]! ≤ epoch
  marked : ∀ u, u < dag.size → (mark[u]! = epoch ↔ u ∈ queue.toList)
  nodup : queue.toList.Nodup
  anc : ∀ u ∈ queue.toList, u < dag.size ∧ AncOf dag t u
  start : t ∈ queue.toList
  kle : k ≤ queue.size
  closed : ∀ p (hp : p < k), ∀ q ∈ (parents[queue[p]'(Nat.lt_of_lt_of_le hp kle)]?.getD #[]).toList,
    q ∈ queue.toList
  jle : ∀ (hk : k < queue.size), j ≤ (parents[queue[k]]?.getD #[]).size
  jclosed : ∀ (hk : k < queue.size) (j' : Nat) (hj' : j' < j),
    (parents[queue[k]]?.getD #[])[j']'(Nat.lt_of_lt_of_le hj' (jle hk)) ∈ queue.toList
  sumEq : sum = (queue.toList.map (fun u => 1 + sc[u]!)).sum

private def visitedEdges (parents : Array (Array Nat)) (queue : Array Nat) (k j : Nat) : Nat :=
  ((queue.toList.take k).map (fun u => (parents[u]?.getD #[]).size)).sum + j

private theorem visitedEdges_lt_bound {dag : Dag} {parents : Array (Array Nat)}
    (hpsz : parents.size = dag.size)
    {sc : Array Nat} {epoch t k j : Nat} {mark queue : Array Nat} {sum : Nat}
    (inv : AwInv dag parents sc epoch t k j mark queue sum) (hk : k < queue.size) :
    visitedEdges parents queue k j ≤ (parents.toList.map Array.size).sum ∧
    (j < (parents[queue[k]]?.getD #[]).size → visitedEdges parents queue k j < (parents.toList.map Array.size).sum) := by
  unfold visitedEdges
  have hjle := inv.jle hk
  have htake : queue.toList.take (k + 1) = queue.toList.take k ++ [queue[k]] := by
    rw [List.take_succ_eq_append_getElem (by simpa using hk)]
    simp
  have hnd : (queue.toList.take (k + 1)).Nodup := inv.nodup.sublist (List.take_sublist _ _)
  have hlt : ∀ u ∈ queue.toList.take (k + 1), u < parents.size := fun u hu => by
    rw [hpsz]; exact (inv.anc u (List.mem_of_mem_take hu)).1
  have hle := sum_sublist_nodup_le (fun u => (parents[u]?.getD #[]).size) _ hnd hlt
  rw [range_map_array_size, htake, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at hle
  exact ⟨by omega, fun hj => by omega⟩

private theorem queue_size_le {dag : Dag} {parents : Array (Array Nat)}
    {sc : Array Nat} {epoch t k j : Nat} {mark queue : Array Nat} {sum : Nat}
    (inv : AwInv dag parents sc epoch t k j mark queue sum) :
    queue.size ≤ dag.size := by
  have h := sum_sublist_nodup_le (n := dag.size) (fun _ => 1) queue.toList inv.nodup
    (fun u hu => (inv.anc u hu).1)
  rw [sum_map_one, sum_map_one, Array.length_toList, List.length_range] at h
  exact h

private theorem awGo_spec_total {dag : Dag} (hcp : childrenPrecede dag.nodes = true)
    (sc : Array Nat) (epoch t : Nat) :
    let parents := parentEdgeLists dag
    let E := (parents.toList.map Array.size).sum
    ∀ (fuel k j : Nat) (mark queue : Array Nat) (sum : Nat),
      AwInv dag parents sc epoch t k j mark queue sum →
      (k = queue.size → j = 0) →
      (dag.size + 1 - k) + (E - visitedEdges parents queue k j) ≤ fuel →
      ∃ sum' mark' queue',
        awGo parents sc epoch fuel k j mark queue sum = some (sum', mark', queue') ∧
        mark'.size = dag.size ∧
        (∀ u, u < dag.size → mark'[u]! ≤ epoch) ∧
        sum' = ancWorkSum dag sc t := by
  intro parents E fuel
  have hpar : ParentsOK dag parents := parentEdgeLists_ok dag
  have hpsz : parents.size = dag.size := by
    unfold parents parentEdgeLists
    exact (foldRange_induction _ (fun _ (ps : Array (Array Nat)) => ps.size = dag.size) dag.size 0
      (Array.replicate dag.size #[]) (by simp)
      (fun j ps _ _ hsz => by
        rw [← Array.foldl_toList]
        exact (modify_push_fold j (dag.node j).children.toList ps).1.trans hsz))
  induction fuel with
  | zero =>
    intro k j mark queue sum inv _ hfuel
    have hqle := queue_size_le inv
    have hkle := inv.kle
    omega
  | succ fuel ih =>
    intro k j mark queue sum inv hj0 hfuel
    unfold awGo
    by_cases hk : k < queue.size
    · simp only [hk, ↓reduceDIte]
      have hqle := queue_size_le inv
      have hkle := inv.kle
      have ⟨hve_le, hve_lt⟩ := visitedEdges_lt_bound hpsz inv hk
      by_cases hj : j < (parents[queue[k]]?.getD #[]).size
      · simp only [hj, ↓reduceDIte]
        have hvlt := hve_lt hj
        let u := (parents[queue[k]]?.getD #[])[j]
        have hu_mem : u ∈ (parents[queue[k]]?.getD #[]) := Array.getElem_mem hj
        have hqk := inv.anc queue[k] (Array.mem_toList_iff.mpr (Array.getElem_mem hk))
        have hu_ok := (hpar queue[k] hqk.1 u).mp hu_mem
        have hu_anc : AncOf dag t u := .step hqk.2 hu_ok.2
        have hu_lt : u < dag.size := hu_ok.1
        by_cases hmk : (mark[u]! == epoch) = true
        · simp only [u] at hmk
          simp only [hmk, ↓reduceIte]
          have hum : u ∈ queue.toList := (inv.marked u hu_lt).mp (beq_iff_eq.mp hmk)
          have inv' : AwInv dag parents sc epoch t k (j + 1) mark queue sum :=
            { inv with
              jle := fun _ => by omega
              jclosed := fun hk' j' hj' => by
                by_cases hjj : j' < j
                · exact inv.jclosed hk' j' hjj
                · have hjeq : j' = j := by omega
                  subst hjeq; exact hum }
          have hve' : visitedEdges parents queue k (j + 1) = visitedEdges parents queue k j + 1 := by
            unfold visitedEdges; omega
          exact ih k (j + 1) mark queue sum inv' (fun h => by omega) (by omega)
        · simp only [u] at hmk
          simp only [hmk, Bool.false_eq_true, ↓reduceIte]
          have hunm : u ∉ queue.toList := fun hm => hmk (beq_iff_eq.mpr ((inv.marked u hu_lt).mpr hm))
          have hsz' : (mark.set! u epoch).size = dag.size := by simp [inv.markSz]
          have hqpush : (queue.push u).size = queue.size + 1 := Array.size_push u
          have hgetq : ∀ p (hp : p < queue.size), (queue.push u)[p]'(by omega) = queue[p] := by
            intro p hp; exact Array.getElem_push_lt hp
          have htake' : (queue.push u).toList.take k = queue.toList.take k := by
            rw [Array.toList_push, List.take_append_of_le_length (by simpa using Nat.le_of_lt hk)]
          have hve' : visitedEdges parents (queue.push u) k (j + 1) = visitedEdges parents queue k j + 1 := by
            unfold visitedEdges; rw [htake']; omega
          have inv' : AwInv dag parents sc epoch t k (j + 1) (mark.set! u epoch) (queue.push u)
              (sum + 1 + sc[u]!) :=
            { markSz := hsz'
              markLe := fun v hv => by
                rw [getElem!_setBang]
                by_cases hvu : v = u
                · subst hvu; simp [inv.markSz, hu_lt]
                · simp [hvu, inv.markLe v hv]
              marked := fun v hv => by
                rw [getElem!_setBang, Array.toList_push, List.mem_append, List.mem_singleton]
                by_cases hvu : v = u
                · subst hvu; simp [inv.markSz, hu_lt]
                · simp [hvu, inv.marked v hv]
              nodup := by
                rw [Array.toList_push, List.nodup_append]
                exact ⟨inv.nodup, by simp, fun a ha b hb hab => by
                  simp at hb; subst hb; subst hab; exact hunm ha⟩
              anc := fun v hv => by
                rw [Array.toList_push, List.mem_append, List.mem_singleton] at hv
                rcases hv with hv | rfl
                · exact inv.anc v hv
                · exact ⟨hu_lt, hu_anc⟩
              start := by
                rw [Array.toList_push, List.mem_append]; exact Or.inl inv.start
              kle := by omega
              closed := fun p hp q hq => by
                rw [hgetq p (by omega)] at hq
                rw [Array.toList_push, List.mem_append]
                exact Or.inl (inv.closed p hp q hq)
              jle := fun _ => by rw [hgetq k hk]; omega
              jclosed := fun _ j' hj' => by
                have hqeq : (queue.push u)[k]'(by omega) = queue[k] := hgetq k hk
                have hj1 : j' < (parents[(queue.push u)[k]'(by omega)]?.getD #[]).size := by rw [hqeq]; omega
                have hj2 : j' < (parents[queue[k]]?.getD #[]).size := by omega
                have hge : (parents[(queue.push u)[k]'(by omega)]?.getD #[])[j']'hj1 =
                    (parents[queue[k]]?.getD #[])[j']'hj2 := by
                  rw [← getElem!_pos _ j' hj1, hqeq, getElem!_pos _ j' hj2]
                rw [hge, Array.toList_push, List.mem_append, List.mem_singleton]
                by_cases hjj : j' < j
                · exact Or.inl (inv.jclosed hk j' hjj)
                · have hjeq : j' = j := by omega
                  subst hjeq; exact Or.inr rfl
              sumEq := by
                rw [Array.toList_push, List.map_append, List.sum_append, List.map_singleton,
                  List.sum_singleton, inv.sumEq]
                omega }
          exact ih k (j + 1) (mark.set! u epoch) (queue.push u) (sum + 1 + sc[u]!) inv'
            (fun h => by omega) (by omega)
      · simp only [hj, ↓reduceDIte]
        have hjeq : j = (parents[queue[k]]?.getD #[]).size := by have := inv.jle hk; omega
        have hve' : visitedEdges parents queue (k + 1) 0 = visitedEdges parents queue k j := by
          unfold visitedEdges
          have htake : queue.toList.take (k + 1) = queue.toList.take k ++ [queue[k]] := by
            rw [List.take_succ_eq_append_getElem (by simpa using hk)]; simp
          rw [htake, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, hjeq]
          omega
        have inv' : AwInv dag parents sc epoch t (k + 1) 0 mark queue sum :=
          { inv with
            kle := by omega
            closed := fun p hp q hq => by
              by_cases hpk : p < k
              · exact inv.closed p hpk q hq
              · have hpeq : p = k := by omega
                subst hpeq
                obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem hq
                have hj'' : j' < j := by rw [hjeq]; simpa using hj'
                simpa using inv.jclosed hk j' hj''
            jle := fun _ => Nat.zero_le _
            jclosed := fun _ j' hj' => absurd hj' (Nat.not_lt_zero _) }
        exact ih (k + 1) 0 mark queue sum inv' (fun _ => rfl) (by omega)
    · simp only [hk, ↓reduceDIte]
      have hkeq : k = queue.size := by have := inv.kle; omega
      refine ⟨sum, mark, queue, rfl, inv.markSz, inv.markLe, ?_⟩
      have hall : ∀ u, u < dag.size → AncOf dag t u → u ∈ queue.toList := by
        intro u hu hanc
        induction hanc with
        | refl => exact inv.start
        | step hc hch ihc =>
          rename_i c v
          have hc_lt : c < dag.size := Nat.lt_trans (child_lt_of_childrenPrecede hcp hu hch) hu
          have hc_mem := ihc hc_lt
          obtain ⟨p, hp, hqp⟩ := List.getElem_of_mem hc_mem
          have hpk : p < k := by rw [hkeq]; simpa using hp
          have hv_par : v ∈ (parents[queue[p]'(Nat.lt_of_lt_of_le hpk inv.kle)]?.getD #[]).toList := by
            rw [Array.mem_toList_iff]
            have hqeq : queue[p]'(Nat.lt_of_lt_of_le hpk inv.kle) = c := by simpa using hqp
            rw [hqeq]
            exact (hpar c hc_lt v).mpr ⟨hu, hch⟩
          exact inv.closed p hpk v hv_par
      have ht_lt : t < dag.size := (inv.anc t inv.start).1
      obtain ⟨_, hmarks⟩ := ancestorMarks_spec hcp ht_lt
      have hperm : queue.toList.Perm ((List.range dag.size).filter (fun u => (ancestorMarks dag t)[u]!)) := by
        rw [List.perm_ext_iff_of_nodup inv.nodup (List.nodup_range.sublist List.filter_sublist)]
        intro u
        simp only [List.mem_filter, List.mem_range, hmarks u]
        exact ⟨fun hu => ⟨(inv.anc u hu).1, inv.anc u hu⟩, fun ⟨hu, _, hanc⟩ => hall u hu hanc⟩
      rw [inv.sumEq, perm_sum_eq (hperm.map (fun u => 1 + sc[u]!))]
      unfold ancWorkSum
      rw [foldRange_eq_range_foldl, ← List.range_eq_range']
      clear hperm hall inv
      suffices hfs : ∀ (l : List Nat) (acc : Nat),
          l.foldl (fun acc u => if (ancestorMarks dag t)[u]! then acc + (1 + sc[u]!) else acc) acc =
          acc + ((l.filter (fun u => (ancestorMarks dag t)[u]!)).map (fun u => 1 + sc[u]!)).sum by
        simpa using (hfs (List.range dag.size) 0).symm
      intro l
      induction l with
      | nil => intro acc; simp
      | cons a l ihl =>
        intro acc
        simp only [List.foldl_cons, List.filter_cons]
        by_cases hm : (ancestorMarks dag t)[a]! = true
        · simp only [hm, ↓reduceIte, List.map_cons, List.sum_cons, ihl]; omega
        · simp only [hm, Bool.false_eq_true, ↓reduceIte, ihl]

private theorem ancestorWork_eq_ancWorkSum {dag : Dag} (hcp : childrenPrecede dag.nodes = true)
    (har : dag.nodes.all (fun node => node.children.size == node.head.arity) = true)
    (sc : Array Nat) {epoch t : Nat} (ht : t < dag.size)
    (mark queue : Array Nat) (hsz : mark.size = dag.size)
    (hlt : ∀ u, u < dag.size → mark[u]! < epoch) :
    ∃ mark' queue',
      ancestorWork (parentEdgeLists dag) sc epoch t (4 * dag.size + 2) mark queue =
        some (ancWorkSum dag sc t, mark', queue') ∧
      mark'.size = dag.size ∧
      ∀ u, u < dag.size → mark'[u]! ≤ epoch := by
  unfold ancestorWork
  have hq : (queue.shrink 0).push t = #[t] := by
    apply Array.ext
    · simp
    · intro i hi1 hi2
      have hi0 : i = 0 := by simp at hi2; exact hi2
      subst hi0
      simp
  rw [hq]
  have hE := parentEdgeLists_total_edges har
  have inv0 : AwInv dag (parentEdgeLists dag) sc epoch t 0 0 (mark.set! t epoch) #[t] (1 + sc[t]!) :=
    { markSz := by simp [hsz]
      markLe := fun u hu => by
        rw [getElem!_setBang]
        by_cases hut : u = t
        · subst hut; simp [hsz, ht]
        · simp [hut, Nat.le_of_lt (hlt u hu)]
      marked := fun u hu => by
        rw [getElem!_setBang]
        by_cases hut : u = t
        · subst hut; simp [hsz, ht]
        · have := hlt u hu
          simp [hut]; omega
      nodup := by simp
      anc := fun u hu => by simp at hu; subst hu; exact ⟨ht, .refl⟩
      start := by simp
      kle := by simp
      closed := fun p hp => absurd hp (Nat.not_lt_zero _)
      jle := fun _ => Nat.zero_le _
      jclosed := fun _ j' hj' => absurd hj' (Nat.not_lt_zero _)
      sumEq := by simp }
  obtain ⟨sum', mark', queue', hgo, hsz', hle', hsum'⟩ :=
    awGo_spec_total hcp sc epoch t (4 * dag.size + 2) 0 0 (mark.set! t epoch) #[t] (1 + sc[t]!)
      inv0 (fun h => by simp at h) (by unfold visitedEdges; simp; omega)
  rw [hsum'] at hgo
  exact ⟨mark', queue', hgo, hsz', hle'⟩

/-! ### 32-bit UInt32 forward bitset + 4x256 byte-bucket summation -/

private def batch32Step (dag : Dag) (sc : Array Nat)
    (acc : Array UInt32 × Array Nat) (u : Nat) : Array UInt32 × Array Nat :=
  match acc with
  | (reach, buckets) =>
    let m := (dag.node u).children.foldl (fun a c => a ||| reach[c]!) reach[u]!
    if m == 0 then (reach, buckets)
    else
      let reach := reach.set! u m
      let w := 1 + sc[u]!
      let b0 := (m &&& 0xFF).toNat
      let buckets := if b0 == 0 then buckets else buckets.modify b0 (· + w)
      let b1 := ((m >>> 8) &&& 0xFF).toNat
      let buckets := if b1 == 0 then buckets else buckets.modify (256 + b1) (· + w)
      let b2 := ((m >>> 16) &&& 0xFF).toNat
      let buckets := if b2 == 0 then buckets else buckets.modify (512 + b2) (· + w)
      let b3 := (m >>> 24).toNat
      let buckets := if b3 == 0 then buckets else buckets.modify (768 + b3) (· + w)
      (reach, buckets)

private def bucketSumForBit (buckets : Array Nat) (r : Nat) : Nat :=
  let base := (r / 8) * 256
  let bit := 1 <<< (r % 8)
  foldRange (fun acc v => if (v &&& bit) != 0 then acc + buckets[base + v]! else acc) 1 255 0

private def batch32Seed (table : Array Nat) (b : Nat) :
    Nat → Nat → Array UInt32 → Nat → Array UInt32 × Nat
  | 0, _, reach, minT => (reach, minT)
  | k + 1, r, reach, minT =>
    let t := table[b + r]!
    let reach := reach.set! t (reach[t]! ||| ((1 : UInt32) <<< r.toUInt32))
    batch32Seed table b k (r + 1) reach (min minT t)

private def batch32ReachAndSums (dag : Dag) (sc table : Array Nat) (b len : Nat) :
    Array UInt32 × Array Nat :=
  let n := dag.size
  let (reach0, minT) := batch32Seed table b len 0 (Array.replicate n 0) n
  let (reach, buckets) := foldRange (batch32Step dag sc) minT (n - minT)
    (reach0, Array.replicate 1024 0)
  let sums := foldRange (fun (s : Array Nat) r => s.push (bucketSumForBit buckets r))
    0 len (Array.mkEmpty len)
  (reach, sums)

private def spineAddDeltaGo (sp : Array (Array Nat)) (reach : Array UInt32) (j len : Nat) :
    Nat → List Nat → Array Nat → Array Nat → Option (Array Nat × Array Nat)
  | _, [], sc, sums => some (sc, sums)
  | 0, _ :: _, _, _ => none
  | fuel + 1, x :: stack, sc, sums =>
    let m := reach[x]!
    let sums := if m == 0 then sums else
      foldRange (fun (s : Array Nat) r =>
        if ((m >>> r.toUInt32) &&& 1) != 0 then s.modify r (· + 1) else s) j (len - j) sums
    spineAddDeltaGo sp reach j len fuel ((sp[x]?.getD #[]).toList ++ stack) (sc.modify x (· + 1)) sums

private def onePassChunkInner (p : Prep) (table : Array Nat) (limits : Limits) (ev : DictEval)
    (index width : Array (Option Nat)) (allTrue : Array Bool) (sp : Array (Array Nat))
    (reach : Array UInt32) (b len : Nat) :
    Nat → Nat → Array Ixon.Expr → Nat → Nat → Nat → Array Nat → Array Nat →
      Option (Except SharingError (Array Ixon.Expr × Nat × Nat × Nat × Array Nat))
  | 0, _, entries, work, evWork, predicted, sc, _ =>
    some (.ok (entries, work, evWork, predicted, sc))
  | rem + 1, r, entries, work, evWork, predicted, sc, sums =>
    let t := table[b + r]!
    let c := evalHidden p.dag p.family p.spineLen p.tail width allTrue ev t
    if c > limits.maxMaterialize then
      some (.error (.resourceExhausted .materialize limits.maxMaterialize))
    else match p.buildTop ev index width c (p.dag.size + 1) t with
    | .error e => some (.error e)
    | .ok e =>
      let work := work + evWork + c
      if work > limits.maxMaterializeWork then
        some (.error (.resourceExhausted .materializeWork limits.maxMaterializeWork))
      else match spineAddDeltaGo sp reach r len (sc.size + 1) (sp[t]?.getD #[]).toList sc sums with
      | none => none
      | some (sc, sums) =>
        onePassChunkInner p table limits ev index width allTrue sp reach b len rem (r + 1)
          (entries.push e) work sums[r]! (predicted + c) sc sums

private def onePassLoopBatch (p : Prep) (table : Array Nat) (limits : Limits) (ev : DictEval)
    (index width : Array (Option Nat)) (allTrue : Array Bool) (sp : Array (Array Nat)) :
    Nat → Nat → Nat → Array Ixon.Expr → Nat → Nat → Nat → Array Nat →
      Option (Except SharingError (Array Ixon.Expr × Nat × Nat × Nat))
  | 0, _, _, entries, work, evWork, predicted, _ => some (.ok (entries, work, evWork, predicted))
  | fuel + 1, k, i, entries, work, evWork, predicted, sc =>
    if k == 0 then some (.ok (entries, work, evWork, predicted))
    else
      let len := min 32 k
      let (reach, sums) := batch32ReachAndSums p.dag sc table i len
      match onePassChunkInner p table limits ev index width allTrue sp reach i len len 0
          entries work evWork predicted sc sums with
      | none => none
      | some (.error e) => some (.error e)
      | some (.ok (entries, work, evWork, predicted, sc)) =>
        onePassLoopBatch p table limits ev index width allTrue sp fuel (k - len) (i + len)
          entries work evWork predicted sc

/-! ### Bit-level lemmas for 32-bit Four-Russians bitset -/

private theorem uint32_testBit_or (a b : UInt32) (r : Nat) :
    (a ||| b).toNat.testBit r = (a.toNat.testBit r || b.toNat.testBit r) := by
  rw [UInt32.toNat_or, Nat.testBit_or]

private theorem nat_and_two_pow_bne_zero (x bit : Nat) :
    ((x &&& (1 <<< bit)) != 0) = x.testBit bit := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne, ne_eq]
  constructor
  · intro hne
    cases htb : x.testBit bit
    · exfalso
      apply hne
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hbj : bit = j
      · subst hbj; simp [htb]
      · simp [hbj]
    · rfl
  · intro htb hz
    have := congrArg (fun v => v.testBit bit) hz
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit, htb] at this
    simp at this

private theorem uint32_testBit_one_shl (r j : Nat) (hr : r < 32) :
    ((1 : UInt32) <<< r.toUInt32).toNat.testBit j = decide (j = r) := by
  have h1 : ((1 : UInt32) <<< r.toUInt32).toNat = 2 ^ r := by
    rw [UInt32.toNat_shiftLeft]
    have hr32 : r.toUInt32.toNat % 32 = r := by
      have hmod : r % 2 ^ 32 = r := Nat.mod_eq_of_lt (by omega)
      change (r % 2 ^ 32) % 32 = r
      rw [hmod, Nat.mod_eq_of_lt hr]
    rw [hr32, UInt32.toNat_one, Nat.shiftLeft_eq, Nat.one_mul]
    have hpow : 2 ^ r < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) hr
    exact Nat.mod_eq_of_lt hpow
  rw [h1, Nat.testBit_two_pow]
  by_cases h : r = j
  · subst h; simp
  · simp [h, Ne.symm h]

private theorem uint32_shr_and_one (m : UInt32) (r : Nat) (hr : r < 32) :
    (((m >>> r.toUInt32) &&& 1) != 0) = m.toNat.testBit r := by
  have hr32 : r.toUInt32.toNat % 32 = r := by
    have hmod : r % 2 ^ 32 = r := Nat.mod_eq_of_lt (by omega)
    change (r % 2 ^ 32) % 32 = r
    rw [hmod, Nat.mod_eq_of_lt hr]
  have hval : ((m >>> r.toUInt32) &&& 1).toNat = (m.toNat >>> r) % 2 := by
    rw [UInt32.toNat_and, UInt32.toNat_shiftRight, hr32, UInt32.toNat_one, Nat.and_one_is_mod]
  apply Bool.eq_iff_iff.mpr
  rw [bne_iff_ne, ne_eq, ← UInt32.toNat_inj, hval, UInt32.toNat_zero,
    Nat.testBit, Nat.and_comm 1, Nat.and_one_is_mod, bne_iff_ne, ne_eq]

private theorem byte_of_uint32_testBit (m : UInt32) (g bit : Nat) (hg : g < 4) (hbit : bit < 8) :
    let byteVal :=
      if g = 0 then (m &&& 0xFF).toNat
      else if g = 1 then ((m >>> 8) &&& 0xFF).toNat
      else if g = 2 then ((m >>> 16) &&& 0xFF).toNat
      else (m >>> 24).toNat
    byteVal < 256 ∧ (((byteVal &&& (1 <<< bit)) != 0) = m.toNat.testBit (g * 8 + bit)) := by
  have hm : m.toNat < 2 ^ 32 := m.toBitVec.isLt
  have hbv : (if g = 0 then (m &&& 0xFF).toNat
      else if g = 1 then ((m >>> 8) &&& 0xFF).toNat
      else if g = 2 then ((m >>> 16) &&& 0xFF).toNat
      else (m >>> 24).toNat) = (m.toNat / 2 ^ (g * 8)) % 256 := by
    have : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · simp [UInt32.toNat_and, Nat.and_two_pow_sub_one_eq_mod (n := 8)]
    · simp [UInt32.toNat_and, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
        Nat.and_two_pow_sub_one_eq_mod (n := 8)]
    · simp [UInt32.toNat_and, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
        Nat.and_two_pow_sub_one_eq_mod (n := 8)]
    · simp only [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
      have hdiv : m.toNat / 2 ^ 24 < 256 := by omega
      simp [Nat.mod_eq_of_lt hdiv]
  dsimp only
  rw [hbv]
  refine ⟨Nat.mod_lt _ (by decide), ?_⟩
  rw [nat_and_two_pow_bne_zero, show (256 : Nat) = 2 ^ 8 by decide, Nat.testBit_mod_two_pow,
    decide_eq_true hbit, Bool.true_and, Nat.testBit_div_two_pow, Nat.add_comm]

private theorem bucketSumForBit_modify_other (buckets : Array Nat) (hsz : buckets.size = 1024)
    (r idx w : Nat) (hr : r < 32) (hother : idx < (r / 8) * 256 ∨ (r / 8) * 256 + 256 ≤ idx) :
    bucketSumForBit (buckets.modify idx (· + w)) r = bucketSumForBit buckets r := by
  unfold bucketSumForBit
  apply foldRange_congr_step
  intro v hv1 hv2 acc
  have hne : idx ≠ (r / 8) * 256 + v := by omega
  have hget : (buckets.modify idx (· + w))[(r / 8) * 256 + v]! = buckets[(r / 8) * 256 + v]! := by
    rw [getElem!_pos _ _ (by simp [hsz]; omega), getElem!_pos _ _ (by omega), Array.getElem_modify]
    simp [hne]
  rw [hget]

private theorem bucketSumForBit_modify_same (buckets : Array Nat) (hsz : buckets.size = 1024)
    (r bval w : Nat) (hr : r < 32) (hb1 : 1 ≤ bval) (hb2 : bval < 256) :
    bucketSumForBit (buckets.modify ((r / 8) * 256 + bval) (· + w)) r =
      bucketSumForBit buckets r + if (bval &&& (1 <<< (r % 8))) != 0 then w else 0 := by
  unfold bucketSumForBit
  let base := (r / 8) * 256
  let bit := 1 <<< (r % 8)
  have hfold_add : ∀ (k' s' a d : Nat),
      foldRange (fun acc v => if (v &&& bit) != 0 then acc + buckets[base + v]! else acc) s' k' (a + d) =
      foldRange (fun acc v => if (v &&& bit) != 0 then acc + buckets[base + v]! else acc) s' k' a + d := by
    intro k'
    induction k' with
    | zero => intro s' a d; rfl
    | succ k' ih' =>
      intro s' a d; unfold foldRange
      by_cases hm : ((s' &&& bit) != 0) = true
      · simp only [hm, ↓reduceIte]
        have : a + d + buckets[base + s']! = a + buckets[base + s']! + d := by omega
        rw [this, ih']
      · simp only [hm, Bool.false_eq_true, ↓reduceIte, ih']
  suffices h : ∀ (k s acc : Nat), s + k ≤ 256 →
      foldRange (fun acc v => if (v &&& bit) != 0 then acc + (buckets.modify (base + bval) (· + w))[base + v]! else acc) s k acc =
      foldRange (fun acc v => if (v &&& bit) != 0 then acc + buckets[base + v]! else acc) s k acc +
        if (decide (s ≤ bval) && decide (bval < s + k) && ((bval &&& bit) != 0)) then w else 0 by
    have h0 := h 255 1 0 (by omega)
    have hcond : (decide (1 ≤ bval) && decide (bval < 1 + 255) && ((bval &&& bit) != 0)) =
        ((bval &&& bit) != 0) := by
      have ha : decide (1 ≤ bval) = true := decide_eq_true hb1
      have hb : decide (bval < 1 + 255) = true := decide_eq_true (by omega)
      simp [ha, hb]
    simpa only [hcond] using h0
  intro k
  induction k with
  | zero =>
    intro s acc _
    have hfalse : (decide (s ≤ bval) && decide (bval < s + 0) && ((bval &&& bit) != 0)) = false := by
      by_cases h1 : s ≤ bval
      · have h2 : decide (bval < s + 0) = false := decide_eq_false (by omega)
        rw [h2]; simp
      · have h2 : decide (s ≤ bval) = false := decide_eq_false h1
        rw [h2]; rfl
    rw [hfalse]; simp [foldRange]
  | succ k ih =>
    intro s acc hle
    unfold foldRange
    rw [ih (s + 1) _ (by omega)]
    by_cases hsb : bval = s
    · subst hsb
      have hget : (buckets.modify (base + bval) (· + w))[base + bval]! = buckets[base + bval]! + w := by
        rw [getElem!_pos _ _ (by simp [hsz]; omega), getElem!_pos _ _ (by omega), Array.getElem_modify]
        simp
      rw [hget]
      have h1 : (decide (bval + 1 ≤ bval) && decide (bval < bval + 1 + k) && ((bval &&& bit) != 0)) = false := by
        have : decide (bval + 1 ≤ bval) = false := decide_eq_false (by omega)
        simp [this]
      have h2 : (decide (bval ≤ bval) && decide (bval < bval + (k + 1)) && ((bval &&& bit) != 0)) =
          ((bval &&& bit) != 0) := by
        simp
      rw [h1, h2]
      cases hm : ((bval &&& bit) != 0)
      · simp
      · simp only [↓reduceIte]
        have hstep : acc + (buckets[base + bval]! + w) = (acc + buckets[base + bval]!) + w := by omega
        rw [hstep, hfold_add]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    · have hget : (buckets.modify (base + bval) (· + w))[base + s]! = buckets[base + s]! := by
        have hb1' : base + s < (buckets.modify (base + bval) (· + w)).size := by rw [Array.size_modify, hsz]; omega
        have hb2' : base + s < buckets.size := by rw [hsz]; omega
        rw [getElem!_pos (buckets.modify (base + bval) (· + w)) (base + s) hb1',
            getElem!_pos buckets (base + s) hb2', Array.getElem_modify]
        simp [hsb]
      rw [hget]
      have hcond : (decide (s + 1 ≤ bval) && decide (bval < s + 1 + k) && ((bval &&& bit) != 0)) =
          (decide (s ≤ bval) && decide (bval < s + (k + 1)) && ((bval &&& bit) != 0)) := by
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        constructor <;> rintro ⟨⟨ha, hb⟩, hc⟩ <;> exact ⟨⟨by omega, by omega⟩, hc⟩
      rw [hcond]

private theorem batch32Seed_spec (table : Array Nat) (b n : Nat) :
    ∀ (k r : Nat) (reach : Array UInt32) (minT : Nat),
      r + k ≤ 32 → reach.size = n → minT ≤ n →
      (∀ j, j < r → table[b + j]! < n ∧ minT ≤ table[b + j]!) →
      (∀ u, u < n → ∀ j, j < 32 →
        (reach[u]!.toNat.testBit j = true ↔ j < r ∧ table[b + j]! = u)) →
      (∀ j, r ≤ j → j < r + k → table[b + j]! < n) →
      let out := batch32Seed table b k r reach minT
      out.1.size = n ∧ out.2 ≤ n ∧
        (∀ j, j < r + k → out.2 ≤ table[b + j]!) ∧
        (∀ u, u < n → ∀ j, j < 32 →
          (out.1[u]!.toNat.testBit j = true ↔ j < r + k ∧ table[b + j]! = u))
  | 0, r, reach, minT, _, hsz, hmin, hprev, hbit, _ =>
    ⟨hsz, hmin, fun j hj => (hprev j hj).2, hbit⟩
  | k + 1, r, reach, minT, h32, hsz, hmin, hprev, hbit, htab => by
    unfold batch32Seed
    have htr : table[b + r]! < n := htab r (Nat.le_refl _) (by omega)
    have hsz' : (reach.set! table[b + r]! (reach[table[b + r]!]! ||| ((1 : UInt32) <<< r.toUInt32))).size = n := by
      simp [hsz]
    have hrec := batch32Seed_spec table b n k (r + 1)
      (reach.set! table[b + r]! (reach[table[b + r]!]! ||| ((1 : UInt32) <<< r.toUInt32)))
      (min minT table[b + r]!) (by omega) hsz' (by omega)
      (fun j hj => by
        by_cases hjr : j < r
        · exact ⟨(hprev j hjr).1, Nat.le_trans (Nat.min_le_left _ _) (hprev j hjr).2⟩
        · have hjeq : j = r := by omega
          subst hjeq; exact ⟨htr, Nat.min_le_right _ _⟩)
      (fun u hu j hj => by
        rw [getElem!_setBang]
        by_cases hut : u = table[b + r]!
        · subst hut
          simp only [hsz, htr, and_self, ↓reduceIte, uint32_testBit_or,
            uint32_testBit_one_shl r j (by omega), Bool.or_eq_true, decide_eq_true_eq,
            hbit table[b + r]! htr j hj]
          constructor
          · rintro (⟨h1, h2⟩ | rfl)
            · exact ⟨by omega, h2⟩
            · exact ⟨by omega, rfl⟩
          · rintro ⟨h1, h2⟩
            by_cases hjeq : j = r
            · exact Or.inr hjeq
            · exact Or.inl ⟨by omega, h2⟩
        · simp only [hut, false_and, ↓reduceIte, hbit u hu j hj]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
          · rintro ⟨h1, h2⟩
            by_cases hjeq : j = r
            · subst hjeq; exact absurd h2.symm hut
            · exact ⟨by omega, h2⟩)
      (fun j h1 h2 => htab j (by omega) (by omega))
    simpa [Nat.add_assoc, Nat.add_comm 1 k] using hrec

private theorem batch32ReachAndSums_spec {dag : Dag} (hcp : childrenPrecede dag.nodes = true)
    (sc table : Array Nat) {b len : Nat} (hlen : len ≤ 32)
    (htab : ∀ r, r < len → table[b + r]! < dag.size) :
    let out := batch32ReachAndSums dag sc table b len
    out.1.size = dag.size ∧
      (∀ u, u < dag.size → ∀ r, r < len →
        (out.1[u]!.toNat.testBit r = true ↔ AncOf dag table[b + r]! u)) ∧
      out.2.size = len ∧
      (∀ r, r < len → out.2[r]! = ancWorkSum dag sc table[b + r]!) := by
  unfold batch32ReachAndSums
  have hseed := batch32Seed_spec table b dag.size len 0 (Array.replicate dag.size 0) dag.size
    (by omega) (by simp) (Nat.le_refl _) (fun j hj => absurd hj (Nat.not_lt_zero _))
    (fun u hu j _ => by rw [getElem!_pos _ u (by simpa using hu)]; simp)
    (fun j _ hj => htab j (by omega))
  cases hs : batch32Seed table b len 0 (Array.replicate dag.size 0) dag.size with
  | mk reach0 minT =>
    rw [hs] at hseed
    obtain ⟨hr0sz, hminLe, hminT, hr0bit⟩ := hseed
    dsimp only at hr0sz hminLe hminT hr0bit ⊢
    let P : Nat → Array UInt32 × Array Nat → Prop := fun j acc =>
      acc.1.size = dag.size ∧ acc.2.size = 1024 ∧
      (∀ u, u < j → ∀ r, r < len → (acc.1[u]!.toNat.testBit r = true ↔ AncOf dag table[b + r]! u)) ∧
      (∀ u, j ≤ u → u < dag.size → ∀ r, r < len →
        (acc.1[u]!.toNat.testBit r = true ↔ table[b + r]! = u)) ∧
      (∀ r, r < len → bucketSumForBit acc.2 r =
        foldRange (fun a u => if (ancestorMarks dag table[b + r]!)[u]! then a + (1 + sc[u]!) else a) 0 j 0)
    have hP0 : P minT (reach0, Array.replicate 1024 0) := by
      refine ⟨hr0sz, by simp, fun u hu r hr => ?_, fun u _ hu r hr => ?_, fun r hr => ?_⟩
      · have hnot : ¬ AncOf dag table[b + r]! u := fun ha => by
          have := ha.le hcp (by omega); have := hminT r (by omega); omega
        have hbit := hr0bit u (by omega) r (by omega)
        have hne : table[b + r]! ≠ u := by have := hminT r (by omega); omega
        simp [hbit, hne, hnot]
      · have hbit := hr0bit u hu r (by omega)
        rw [hbit, Nat.zero_add]
        simp [hr]
      · have hb0 : bucketSumForBit (Array.replicate 1024 0) r = 0 := by
          unfold bucketSumForBit
          exact foldRange_induction
            (fun acc v => if (v &&& (1 <<< (r % 8))) != 0 then acc + (Array.replicate 1024 0)[(r / 8) * 256 + v]! else acc)
            (fun _ acc => acc = 0) 255 1 0 rfl
            (fun v acc hv1 hv2 hacc => by
              subst hacc
              have hlt : (r / 8) * 256 + v < 1024 := by omega
              rw [getElem!_pos _ _ (by simpa using hlt)]
              simp)
        rw [hb0]
        obtain ⟨_, hm⟩ := ancestorMarks_spec hcp (htab r hr)
        have hz := foldRange_induction
          (fun a u => if (ancestorMarks dag table[b + r]!)[u]! then a + (1 + sc[u]!) else a)
          (fun _ a => a = 0) minT 0 0 rfl
          (fun u a _ hu ha => by
            subst ha
            have hmf : (ancestorMarks dag table[b + r]!)[u]! = false := by
              cases h : (ancestorMarks dag table[b + r]!)[u]!
              · rfl
              · exfalso
                have ⟨_, hanc⟩ := (hm u).mp h
                have := hanc.le hcp (by omega)
                have := hminT r (by omega)
                omega
            simp [hmf])
        exact hz.symm
    have hStep : ∀ u acc, minT ≤ u → u < dag.size → P u acc → P (u + 1) (batch32Step dag sc acc u) := by
      intro u ⟨reach, buckets⟩ hminu hu ⟨hrsz, hbsz, hlt_u, hge_u, hbk⟩
      unfold batch32Step
      dsimp only
      let m := (dag.node u).children.foldl (fun a c => a ||| reach[c]!) reach[u]!
      have hm_bit : ∀ r, r < len → (m.toNat.testBit r = true ↔ AncOf dag table[b + r]! u) := by
        intro r hr
        have hfold : ∀ (cs : List Nat) (init : UInt32),
            (∀ c ∈ cs, c < u) →
            ((cs.foldl (fun a c => a ||| reach[c]!) init).toNat.testBit r = true ↔
              init.toNat.testBit r = true ∨ ∃ c ∈ cs, AncOf dag table[b + r]! c) := by
          intro cs
          induction cs with
          | nil => intro init _; simp
          | cons c cs ihc =>
            intro init hcs
            simp only [List.foldl_cons]
            rw [ihc _ (fun x hx => hcs x (List.mem_cons_of_mem _ hx)), uint32_testBit_or,
              Bool.or_eq_true, hlt_u c (hcs c List.mem_cons_self) r hr]
            constructor
            · rintro ((h1 | h2) | ⟨x, hx, hax⟩)
              · exact Or.inl h1
              · exact Or.inr ⟨c, List.mem_cons_self, h2⟩
              · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, hax⟩
            · rintro (h1 | ⟨x, hx, hax⟩)
              · exact Or.inl (Or.inl h1)
              · rcases List.mem_cons.mp hx with rfl | hx
                · exact Or.inl (Or.inr hax)
                · exact Or.inr ⟨x, hx, hax⟩
        dsimp only [m]
        rw [← Array.foldl_toList, hfold _ _ (fun c hc =>
          child_lt_of_childrenPrecede hcp hu (Array.mem_toList_iff.mp hc)),
          hge_u u (Nat.le_refl _) hu r hr, AncOf.iff]
        constructor
        · rintro (heq | ⟨c, hc, ha⟩)
          · exact Or.inl heq.symm
          · exact Or.inr ⟨c, Array.mem_toList_iff.mp hc, ha⟩
        · rintro (heq | ⟨c, hc, ha⟩)
          · exact Or.inl heq.symm
          · exact Or.inr ⟨c, Array.mem_toList_iff.mpr hc, ha⟩
      have hfold_succ : ∀ (r : Nat), r < len →
          foldRange (fun a v => if (ancestorMarks dag table[b + r]!)[v]! then a + (1 + sc[v]!) else a) 0 (u + 1) 0 =
          foldRange (fun a v => if (ancestorMarks dag table[b + r]!)[v]! then a + (1 + sc[v]!) else a) 0 u 0 +
            if m.toNat.testBit r = true then 1 + sc[u]! else 0 := by
        intro r hr
        rw [foldRange_eq_range_foldl, foldRange_eq_range_foldl, list_range'_succ_append,
          List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.zero_add]
        obtain ⟨_, hm⟩ := ancestorMarks_spec hcp (htab r hr)
        by_cases hanc : AncOf dag table[b + r]! u
        · have h1 : (ancestorMarks dag table[b + r]!)[u]! = true := (hm u).mpr ⟨hu, hanc⟩
          have h2 : m.toNat.testBit r = true := (hm_bit r hr).mpr hanc
          simp [h1, h2]
        · have h1 : (ancestorMarks dag table[b + r]!)[u]! = false := by
            cases h : (ancestorMarks dag table[b + r]!)[u]!
            · rfl
            · exact absurd ((hm u).mp h).2 hanc
          have h2 : m.toNat.testBit r = false := by
            cases h : m.toNat.testBit r
            · rfl
            · exact absurd ((hm_bit r hr).mp h) hanc
          simp [h1, h2]
      by_cases hm0 : (m == 0) = true
      · simp only [m] at hm0
        simp only [hm0, ↓reduceIte]
        have hmz : m = 0 := beq_iff_eq.mp hm0
        refine ⟨hrsz, hbsz, fun v hv r hr => ?_, fun v hv1 hv2 r hr => hge_u v (by omega) hv2 r hr, fun r hr => ?_⟩
        · by_cases hvu : v = u
          · subst hvu
            have hbit0 : m.toNat.testBit r = false := by rw [hmz]; simp
            have hna : ¬ AncOf dag table[b + r]! v := fun ha => by
              have := (hm_bit r hr).mpr ha; rw [hbit0] at this; cases this
            have hru : reach[v]!.toNat.testBit r = false := by
              cases h : reach[v]!.toNat.testBit r
              · rfl
              · exfalso
                have heq := (hge_u v (Nat.le_refl _) hu r hr).mp h
                exact hna (heq ▸ .refl)
            simp [hru, hna]
          · exact hlt_u v (by omega) r hr
        · rw [hbk r hr, hfold_succ r hr, hmz]; simp
      · simp only [m] at hm0
        simp only [hm0, Bool.false_eq_true, ↓reduceIte]
        let w := 1 + sc[u]!
        let b0 := (m &&& 0xFF).toNat
        let bk0 := if b0 == 0 then buckets else buckets.modify b0 (· + w)
        let b1 := ((m >>> 8) &&& 0xFF).toNat
        let bk1 := if b1 == 0 then bk0 else bk0.modify (256 + b1) (· + w)
        let b2 := ((m >>> 16) &&& 0xFF).toNat
        let bk2 := if b2 == 0 then bk1 else bk1.modify (512 + b2) (· + w)
        let b3 := (m >>> 24).toNat
        let bk3 := if b3 == 0 then bk2 else bk2.modify (768 + b3) (· + w)
        have hsz0 : bk0.size = 1024 := by dsimp only [bk0]; split <;> simp [hbsz]
        have hsz1 : bk1.size = 1024 := by dsimp only [bk1]; split <;> simp [hsz0]
        have hsz2 : bk2.size = 1024 := by dsimp only [bk2]; split <;> simp [hsz1]
        have hsz3 : bk3.size = 1024 := by dsimp only [bk3]; split <;> simp [hsz2]
        refine ⟨by simp [hrsz], hsz3, fun v hv r hr => ?_, fun v hv1 hv2 r hr => ?_, fun r hr => ?_⟩
        · rw [getElem!_setBang]
          by_cases hvu : v = u
          · subst hvu
            have hvlt : v < reach.size := by rw [hrsz]; exact hu
            simp only [hvlt]
            exact hm_bit r hr
          · simp [hvu, hlt_u v (by omega) r hr]
        · rw [getElem!_setBang]
          have hne : v ≠ u := by omega
          simp [hne, hge_u v (by omega) hv2 r hr]
        · rw [hfold_succ r hr, ← hbk r hr]
          have hupd : ∀ (g : Nat) (bk : Array Nat) (bv : Nat),
              g < 4 → bk.size = 1024 → bv < 256 →
              bucketSumForBit (if bv == 0 then bk else bk.modify (g * 256 + bv) (· + w)) r =
              bucketSumForBit bk r + if g = r / 8 ∧ ((bv &&& (1 <<< (r % 8))) != 0) = true then w else 0 := by
            intro g bk bv hg hbkz hbv
            by_cases hbv0 : (bv == 0) = true
            · simp only [hbv0, ↓reduceIte]
              have hbz : bv = 0 := beq_iff_eq.mp hbv0
              subst hbz; simp
            · simp only [hbv0, Bool.false_eq_true, ↓reduceIte]
              have hbv1 : 1 ≤ bv := by
                have hne : bv ≠ 0 := fun h => hbv0 (by simp [h])
                omega
              by_cases hgr : g = r / 8
              · subst hgr
                rw [bucketSumForBit_modify_same bk hbkz r bv w (by omega) hbv1 hbv]
                simp
              · rw [bucketSumForBit_modify_other bk hbkz r (g * 256 + bv) w (by omega) (by omega)]
                simp [hgr]
          have hb0_p := byte_of_uint32_testBit m 0 (r % 8) (by decide) (Nat.mod_lt _ (by decide))
          have hb1_p := byte_of_uint32_testBit m 1 (r % 8) (by decide) (Nat.mod_lt _ (by decide))
          have hb2_p := byte_of_uint32_testBit m 2 (r % 8) (by decide) (Nat.mod_lt _ (by decide))
          have hb3_p := byte_of_uint32_testBit m 3 (r % 8) (by decide) (Nat.mod_lt _ (by decide))
          simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide,
            show (2 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide,
            show (3 : Nat) ≠ 2 by decide] at hb0_p hb1_p hb2_p hb3_p
          have h3 : bucketSumForBit bk3 r = bucketSumForBit bk2 r + if 3 = r / 8 ∧ ((b3 &&& (1 <<< (r % 8))) != 0) = true then w else 0 :=
            hupd 3 bk2 b3 (by decide) hsz2 hb3_p.1
          have h2 : bucketSumForBit bk2 r = bucketSumForBit bk1 r + if 2 = r / 8 ∧ ((b2 &&& (1 <<< (r % 8))) != 0) = true then w else 0 :=
            hupd 2 bk1 b2 (by decide) hsz1 hb2_p.1
          have h1 : bucketSumForBit bk1 r = bucketSumForBit bk0 r + if 1 = r / 8 ∧ ((b1 &&& (1 <<< (r % 8))) != 0) = true then w else 0 := by
            simpa only [Nat.one_mul] using hupd 1 bk0 b1 (by decide) hsz0 hb1_p.1
          have h0 : bucketSumForBit bk0 r = bucketSumForBit buckets r + if 0 = r / 8 ∧ ((b0 &&& (1 <<< (r % 8))) != 0) = true then w else 0 := by
            simpa only [Nat.zero_mul, Nat.zero_add] using hupd 0 buckets b0 (by decide) hbsz hb0_p.1
          change bucketSumForBit bk3 r = bucketSumForBit buckets r + _
          rw [h3, h2, h1, h0]
          have hrg : r / 8 = 0 ∨ r / 8 = 1 ∨ r / 8 = 2 ∨ r / 8 = 3 := by omega
          rcases hrg with hq | hq | hq | hq
          · simp only [hq, true_and, false_and, ↓reduceIte, Nat.add_zero,
              show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 0 by decide]
            change bucketSumForBit buckets r + (if ((b0 &&& (1 <<< (r % 8))) != 0) = true then w else 0) = _
            rw [hb0_p.2, show 0 * 8 + r % 8 = r by omega]
          · simp only [hq, true_and, false_and, ↓reduceIte, Nat.add_zero,
              show (0 : Nat) ≠ 1 by decide, show (2 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 1 by decide]
            change bucketSumForBit buckets r + (if ((b1 &&& (1 <<< (r % 8))) != 0) = true then w else 0) = _
            rw [hb1_p.2, show 1 * 8 + r % 8 = r by omega]
          · simp only [hq, true_and, false_and, ↓reduceIte, Nat.add_zero,
              show (0 : Nat) ≠ 2 by decide, show (1 : Nat) ≠ 2 by decide, show (3 : Nat) ≠ 2 by decide]
            change bucketSumForBit buckets r + (if ((b2 &&& (1 <<< (r % 8))) != 0) = true then w else 0) = _
            rw [hb2_p.2, show 2 * 8 + r % 8 = r by omega]
          · simp only [hq, true_and, false_and, ↓reduceIte, Nat.add_zero,
              show (0 : Nat) ≠ 3 by decide, show (1 : Nat) ≠ 3 by decide, show (2 : Nat) ≠ 3 by decide]
            change bucketSumForBit buckets r + (if ((b3 &&& (1 <<< (r % 8))) != 0) = true then w else 0) = _
            rw [hb3_p.2, show 3 * 8 + r % 8 = r by omega]
    have hfin := foldRange_induction (batch32Step dag sc) P (dag.size - minT) minT
      (reach0, Array.replicate 1024 0) hP0
      (fun u acc h1 h2 hp => hStep u acc h1 (by omega) hp)
    have hadd : minT + (dag.size - minT) = dag.size := by omega
    rw [hadd] at hfin
    cases hf : foldRange (batch32Step dag sc) minT (dag.size - minT) (reach0, Array.replicate 1024 0) with
    | mk reach buckets =>
      rw [hf] at hfin
      obtain ⟨hrsz, _, hbitFin, _, hbkFin⟩ := hfin
      dsimp only at hrsz hbitFin hbkFin ⊢
      have hsums : ∀ (k st : Nat) (acc : Array Nat),
          acc.size = st → st + k ≤ len →
          (∀ j, j < st → acc[j]! = ancWorkSum dag sc table[b + j]!) →
          (foldRange (fun (a : Array Nat) r => a.push (bucketSumForBit buckets r)) st k acc).size = st + k ∧
          (∀ j, j < st + k → (foldRange (fun (a : Array Nat) r => a.push (bucketSumForBit buckets r)) st k acc)[j]! =
            ancWorkSum dag sc table[b + j]!) := by
        intro k
        induction k with
        | zero => intro st acc hsz _ hprev; exact ⟨hsz, hprev⟩
        | succ k ihk =>
          intro st acc hsz hle hprev
          unfold foldRange
          have hrec := ihk (st + 1) (acc.push (bucketSumForBit buckets st)) (by simp [hsz]) (by omega)
            (fun j hj => by
              by_cases hjs : j < st
              · rw [getElem!_pos _ j (by simp [hsz]; omega), Array.getElem_push_lt (by omega),
                  ← getElem!_pos acc j (by omega)]
                exact hprev j hjs
              · have hjeq : j = st := by omega
                subst j
                have hlt : st < (acc.push (bucketSumForBit buckets st)).size := by simp [hsz]
                rw [getElem!_pos _ st hlt, Array.getElem_push]
                simp only [hsz, Nat.lt_irrefl, ↓reduceDIte]
                exact hbkFin st (by omega))
          simpa [Nat.add_assoc, Nat.add_comm 1 k] using hrec
      obtain ⟨hssz, hsget⟩ := hsums len 0 (Array.mkEmpty len) (by simp) (by omega)
        (fun j hj => absurd hj (Nat.not_lt_zero _))
      rw [hs]
      dsimp only
      rw [hf]
      dsimp only
      exact ⟨hrsz, hbitFin, by simpa using hssz, by simpa using hsget⟩

private theorem spineAddDeltaGo_spec {dag : Dag} (hcp : childrenPrecede dag.nodes = true)
    (sp : Array (Array Nat)) (reach : Array UInt32) (table : Array Nat) (b j len : Nat)
    (hlen : len ≤ 32) (htab : ∀ r, r < len → table[b + r]! < dag.size)
    (hreachSz : reach.size = dag.size)
    (hreach : ∀ u, u < dag.size → ∀ r, r < len →
      (reach[u]!.toNat.testBit r = true ↔ AncOf dag table[b + r]! u)) :
    ∀ (fuel : Nat) (stack : List Nat) (sc sums : Array Nat),
      sc.size = dag.size → sums.size = len →
      (∀ r, j ≤ r → r < len → sums[r]! = ancWorkSum dag sc table[b + r]!) →
      match spineAddGo sp fuel stack sc, spineAddDeltaGo sp reach j len fuel stack sc sums with
      | none, none => True
      | some sc1, some (sc2, sums2) =>
        sc1 = sc2 ∧ sc2.size = dag.size ∧ sums2.size = len ∧
          ∀ r, j ≤ r → r < len → sums2[r]! = ancWorkSum dag sc2 table[b + r]!
      | _, _ => False
  | _, [], sc, sums, hsc, hss, hsum => by
    simp only [spineAddGo, spineAddDeltaGo]
    exact ⟨trivial, hsc, hss, hsum⟩
  | 0, _ :: _, _, _, _, _, _ => by
    simp [spineAddGo, spineAddDeltaGo]
  | fuel + 1, x :: stack, sc, sums, hsc, hss, hsum => by
    simp only [spineAddGo, spineAddDeltaGo]
    let m := reach[x]!
    let sums' := if m == 0 then sums else
      foldRange (fun (s : Array Nat) r =>
        if ((m >>> r.toUInt32) &&& 1) != 0 then s.modify r (· + 1) else s) j (len - j) sums
    have hsums' : sums'.size = len ∧
        ∀ r, j ≤ r → r < len → sums'[r]! = ancWorkSum dag (sc.modify x (· + 1)) table[b + r]! := by
      have hm_eq : ∀ r, r < len → m.toNat.testBit r = (decide (x < dag.size) && (ancestorMarks dag table[b + r]!)[x]!) := by
        intro r hr
        obtain ⟨_, hms⟩ := ancestorMarks_spec hcp (htab r hr)
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true, decide_eq_true_eq, hms x]
        by_cases hx : x < dag.size
        · simp [m, hx, hreach x hx r hr]
        · have hz : m = 0 := by dsimp only [m]; rw [getElem!_neg _ x (by omega)]; rfl
          simp [hx, hz]
      dsimp only [sums']
      by_cases hm0 : (m == 0) = true
      · simp only [hm0, ↓reduceIte]
        have hmz : m = 0 := beq_iff_eq.mp hm0
        refine ⟨hss, fun r hr1 hr2 => ?_⟩
        rw [ancWorkSum_modify dag sc hsc table[b + r]! x, hsum r hr1 hr2, ← hm_eq r hr2, hmz]
        simp
      · simp only [hm0, Bool.false_eq_true, ↓reduceIte]
        have hloop : ∀ (k st : Nat) (arr : Array Nat),
            j ≤ st → st + k ≤ len → arr.size = len →
            (∀ r, j ≤ r → r < st → arr[r]! = sums[r]! + if (decide (x < dag.size) && (ancestorMarks dag table[b + r]!)[x]!) then 1 else 0) →
            (∀ r, st ≤ r → r < len → arr[r]! = sums[r]!) →
            let res := foldRange (fun (a : Array Nat) r =>
              if ((m >>> r.toUInt32) &&& 1) != 0 then a.modify r (· + 1) else a) st k arr
            res.size = len ∧
              ∀ r, j ≤ r → r < st + k → res[r]! = sums[r]! + if (decide (x < dag.size) && (ancestorMarks dag table[b + r]!)[x]!) then 1 else 0 := by
          intro k
          induction k with
          | zero => intro st arr _ _ hsz hpre _; exact ⟨hsz, hpre⟩
          | succ k ihk =>
            intro st arr hjs hsk hsz hpre hpost
            unfold foldRange
            have hbit : (((m >>> st.toUInt32) &&& 1) != 0) =
                (decide (x < dag.size) && (ancestorMarks dag table[b + st]!)[x]!) := by
              rw [uint32_shr_and_one m st (by omega), hm_eq st (by omega)]
            have hsz' : (if ((m >>> st.toUInt32) &&& 1) != 0 then arr.modify st (· + 1) else arr).size = len := by
              split <;> simp [hsz]
            have hrec := ihk (st + 1) (if ((m >>> st.toUInt32) &&& 1) != 0 then arr.modify st (· + 1) else arr)
              (by omega) (by omega) hsz'
              (fun r hr1 hr2 => by
                by_cases hrs : r = st
                · subst hrs
                  rw [hbit]
                  cases hanc : (decide (x < dag.size) && (ancestorMarks dag table[b + r]!)[x]!)
                  · simp [hpost r (Nat.le_refl _) (by omega)]
                  · simp only [↓reduceIte]
                    rw [getElem!_pos _ r (by simp [hsz]; omega), Array.getElem_modify]
                    simp [← getElem!_pos arr r (by omega), hpost r (Nat.le_refl _) (by omega)]
                · have hget : (if ((m >>> st.toUInt32) &&& 1) != 0 then arr.modify st (· + 1) else arr)[r]! = arr[r]! := by
                    split
                    · rw [getElem!_pos _ r (by simp [hsz]; omega), getElem!_pos _ r (by omega), Array.getElem_modify]
                      simp [Ne.symm hrs]
                    · rfl
                  rw [hget]
                  exact hpre r hr1 (by omega))
              (fun r hr1 hr2 => by
                have hrs : r ≠ st := by omega
                have hget : (if ((m >>> st.toUInt32) &&& 1) != 0 then arr.modify st (· + 1) else arr)[r]! = arr[r]! := by
                  split
                  · rw [getElem!_pos _ r (by simp [hsz]; omega), getElem!_pos _ r (by omega), Array.getElem_modify]
                    simp [Ne.symm hrs]
                  · rfl
                rw [hget]
                exact hpost r (by omega) hr2)
            simpa [Nat.add_assoc, Nat.add_comm 1 k] using hrec
        by_cases hjlen : j ≤ len
        · have hl := hloop (len - j) j sums (Nat.le_refl _) (by omega) hss
            (fun r hr1 hr2 => by omega) (fun r _ _ => rfl)
          refine ⟨hl.1, fun r hr1 hr2 => ?_⟩
          rw [ancWorkSum_modify dag sc hsc table[b + r]! x, ← hsum r hr1 hr2]
          exact hl.2 r hr1 (by omega)
        · have h0 : len - j = 0 := by omega
          rw [h0]; simp only [foldRange]
          exact ⟨hss, fun r hr1 hr2 => by omega⟩
    exact spineAddDeltaGo_spec hcp sp reach table b j len hlen htab hreachSz hreach
      fuel ((sp[x]?.getD #[]).toList ++ stack) (sc.modify x (· + 1)) sums'
      (by simp [hsc]) hsums'.1 hsums'.2

private theorem onePassChunkInner_eq (p : Prep) (table : Array Nat) (limits : Limits) (ev : DictEval)
    (index width : Array (Option Nat)) (allTrue : Array Bool) (sp : Array (Array Nat))
    (hcp : childrenPrecede p.dag.nodes = true)
    (har : p.dag.nodes.all (fun node => node.children.size == node.head.arity) = true)
    (reach : Array UInt32) (b len : Nat) (hlen : len ≤ 32)
    (htab : ∀ r, r < len → table[b + r]! < p.dag.size)
    (hreachSz : reach.size = p.dag.size)
    (hreach : ∀ u, u < p.dag.size → ∀ r, r < len →
      (reach[u]!.toNat.testBit r = true ↔ AncOf p.dag table[b + r]! u)) :
    ∀ (rem r : Nat) (kRest : Nat) (entries : Array Ixon.Expr) (work evWork predicted : Nat)
      (sc sums mark queue : Array Nat),
      r + rem = len →
      sc.size = p.dag.size → sums.size = len →
      (∀ j, r ≤ j → j < len → sums[j]! = ancWorkSum p.dag sc table[b + j]!) →
      mark.size = p.dag.size → (∀ u, u < p.dag.size → mark[u]! ≤ b + r) →
      match onePassChunkInner p table limits ev index width allTrue sp reach b len rem r
          entries work evWork predicted sc sums with
      | none =>
        onePassLoop p table limits ev index width allTrue (parentEdgeLists p.dag) sp
          (rem + kRest) (b + r) entries work evWork predicted sc mark queue = none
      | some (.error e) =>
        onePassLoop p table limits ev index width allTrue (parentEdgeLists p.dag) sp
          (rem + kRest) (b + r) entries work evWork predicted sc mark queue = some (.error e)
      | some (.ok (entries', work', evWork', predicted', sc')) =>
        sc'.size = p.dag.size ∧
        ∃ mark' queue',
          mark'.size = p.dag.size ∧ (∀ u, u < p.dag.size → mark'[u]! ≤ b + len) ∧
          onePassLoop p table limits ev index width allTrue (parentEdgeLists p.dag) sp
            (rem + kRest) (b + r) entries work evWork predicted sc mark queue =
          onePassLoop p table limits ev index width allTrue (parentEdgeLists p.dag) sp
            kRest (b + len) entries' work' evWork' predicted' sc' mark' queue'
  | 0, r, kRest, entries, work, evWork, predicted, sc, sums, mark, queue, hrl, hsc, _, _, hmsz, hmle => by
    have hrlen : r = len := by omega
    subst hrlen
    simp only [onePassChunkInner, Nat.zero_add]
    exact ⟨hsc, mark, queue, hmsz, hmle, rfl⟩
  | rem + 1, r, kRest, entries, work, evWork, predicted, sc, sums, mark, queue, hrl, hsc, hss, hsum, hmsz, hmle => by
    have hadd : rem + 1 + kRest = (rem + kRest) + 1 := by omega
    rw [hadd]
    have hinner : onePassChunkInner p table limits ev index width allTrue sp reach b len (rem + 1) r
        entries work evWork predicted sc sums =
      let t := table[b + r]!
      let c := evalHidden p.dag p.family p.spineLen p.tail width allTrue ev t
      if c > limits.maxMaterialize then
        some (.error (.resourceExhausted .materialize limits.maxMaterialize))
      else match p.buildTop ev index width c (p.dag.size + 1) t with
      | .error e => some (.error e)
      | .ok e =>
        let work := work + evWork + c
        if work > limits.maxMaterializeWork then
          some (.error (.resourceExhausted .materializeWork limits.maxMaterializeWork))
        else match spineAddDeltaGo sp reach r len (sc.size + 1) (sp[t]?.getD #[]).toList sc sums with
        | none => none
        | some (sc, sums) =>
          onePassChunkInner p table limits ev index width allTrue sp reach b len rem (r + 1)
            (entries.push e) work sums[r]! (predicted + c) sc sums := rfl
    have hloop : onePassLoop p table limits ev index width allTrue (parentEdgeLists p.dag) sp
        ((rem + kRest) + 1) (b + r) entries work evWork predicted sc mark queue =
      let t := table[b + r]!
      let c := evalHidden p.dag p.family p.spineLen p.tail width allTrue ev t
      if c > limits.maxMaterialize then
        some (.error (.resourceExhausted .materialize limits.maxMaterialize))
      else match p.buildTop ev index width c (p.dag.size + 1) t with
      | .error e => some (.error e)
      | .ok e =>
        let work := work + evWork + c
        if work > limits.maxMaterializeWork then
          some (.error (.resourceExhausted .materializeWork limits.maxMaterializeWork))
        else match spineAdd sp sc t with
        | none => none
        | some sc =>
          match ancestorWork (parentEdgeLists p.dag) sc (b + r + 1) t (4 * p.dag.size + 2) mark queue with
          | none => none
          | some (w, mark, queue) =>
            onePassLoop p table limits ev index width allTrue (parentEdgeLists p.dag) sp
              (rem + kRest) (b + r + 1) (entries.push e) work w (predicted + c) sc mark queue := rfl
    rw [hinner]
    dsimp only
    by_cases hc : evalHidden p.dag p.family p.spineLen p.tail width allTrue ev table[b + r]! > limits.maxMaterialize
    · simp only [hc, ↓reduceIte]; rw [hloop]; simp [hc]
    · simp only [hc, ↓reduceIte]
      cases hb : p.buildTop ev index width (evalHidden p.dag p.family p.spineLen p.tail width allTrue ev table[b + r]!)
          (p.dag.size + 1) table[b + r]! with
      | error e => rw [hloop]; simp [hc, hb]
      | ok e =>
        dsimp only
        by_cases hw : work + evWork + evalHidden p.dag p.family p.spineLen p.tail width allTrue ev table[b + r]! > limits.maxMaterializeWork
        · simp only [hw, ↓reduceIte]; rw [hloop]; simp [hc, hb, hw]
        · simp only [hw, ↓reduceIte]
          have hsp := spineAddDeltaGo_spec hcp sp reach table b r len hlen htab hreachSz hreach
            (sc.size + 1) (sp[table[b + r]!]?.getD #[]).toList sc sums hsc hss hsum
          cases h1 : spineAddGo sp (sc.size + 1) (sp[table[b + r]!]?.getD #[]).toList sc with
          | none =>
            cases h2 : spineAddDeltaGo sp reach r len (sc.size + 1) (sp[table[b + r]!]?.getD #[]).toList sc sums with
            | none => rw [hloop]; unfold spineAdd; simp [hc, hb, hw, h1]
            | some _ => rw [h1, h2] at hsp; cases hsp
          | some sc1 =>
            cases h2 : spineAddDeltaGo sp reach r len (sc.size + 1) (sp[table[b + r]!]?.getD #[]).toList sc sums with
            | none => rw [h1, h2] at hsp; cases hsp
            | some p2 =>
              obtain ⟨sc2, sums2⟩ := p2
              rw [h1, h2] at hsp
              obtain ⟨rfl, hsc2, hss2, hsum2⟩ := hsp
              obtain ⟨mark1, queue1, haw, hmsz1, hmle1⟩ :=
                ancestorWork_eq_ancWorkSum (epoch := b + r + 1) hcp har sc1 (htab r (by omega)) mark queue hmsz
                  (fun u hu => by have := hmle u hu; omega)
              have hsr : sums2[r]! = ancWorkSum p.dag sc1 table[b + r]! := hsum2 r (Nat.le_refl _) (by omega)
              have hstep_loop :
                  onePassLoop p table limits ev index width allTrue (parentEdgeLists p.dag) sp
                    ((rem + kRest) + 1) (b + r) entries work evWork predicted sc mark queue =
                  onePassLoop p table limits ev index width allTrue (parentEdgeLists p.dag) sp
                    (rem + kRest) (b + (r + 1)) (entries.push e)
                    (work + evWork + evalHidden p.dag p.family p.spineLen p.tail width allTrue ev table[b + r]!)
                    (ancWorkSum p.dag sc1 table[b + r]!)
                    (predicted + evalHidden p.dag p.family p.spineLen p.tail width allTrue ev table[b + r]!)
                    sc1 mark1 queue1 := by
                rw [hloop]; unfold spineAdd
                simp only [hc, hb, hw, h1, haw, ↓reduceIte]
                rw [Nat.add_assoc b r 1]
              have hrec := onePassChunkInner_eq p table limits ev index width allTrue sp hcp har
                reach b len hlen htab hreachSz hreach rem (r + 1) kRest
                (entries.push e) (work + evWork + evalHidden p.dag p.family p.spineLen p.tail width allTrue ev table[b + r]!)
                (ancWorkSum p.dag sc1 table[b + r]!)
                (predicted + evalHidden p.dag p.family p.spineLen p.tail width allTrue ev table[b + r]!)
                sc1 sums2 mark1 queue1 (by omega) hsc2 hss2
                (fun j hj1 hj2 => hsum2 j (by omega) hj2) hmsz1
                (fun u hu => by have := hmle1 u hu; omega)
              dsimp only
              rw [hsr]
              cases hci : onePassChunkInner p table limits ev index width allTrue sp reach b len rem (r + 1)
                  (entries.push e) (work + evWork + evalHidden p.dag p.family p.spineLen p.tail width allTrue ev table[b + r]!)
                  (ancWorkSum p.dag sc1 table[b + r]!)
                  (predicted + evalHidden p.dag p.family p.spineLen p.tail width allTrue ev table[b + r]!)
                  sc1 sums2 with
              | none => rw [hci] at hrec; rw [hstep_loop]; exact hrec
              | some res =>
                cases res with
                | error err => rw [hci] at hrec; rw [hstep_loop]; exact hrec
                | ok st =>
                  obtain ⟨entries', work', evWork', predicted', sc'⟩ := st
                  rw [hci] at hrec
                  obtain ⟨hsc', mark', queue', hmsz', hmle', hle_eq⟩ := hrec
                  exact ⟨hsc', mark', queue', hmsz', hmle', hstep_loop.trans hle_eq⟩

private theorem onePassLoopBatch_eq (p : Prep) (table : Array Nat) (limits : Limits) (ev : DictEval)
    (index width : Array (Option Nat)) (allTrue : Array Bool) (sp : Array (Array Nat))
    (hcp : childrenPrecede p.dag.nodes = true)
    (har : p.dag.nodes.all (fun node => node.children.size == node.head.arity) = true)
    (htab : ∀ j, j < table.size → table[j]! < p.dag.size) :
    ∀ (fuel k i : Nat) (entries : Array Ixon.Expr) (work evWork predicted : Nat)
      (sc mark queue : Array Nat),
      k ≤ fuel → i + k ≤ table.size →
      sc.size = p.dag.size → mark.size = p.dag.size → (∀ u, u < p.dag.size → mark[u]! ≤ i) →
      onePassLoopBatch p table limits ev index width allTrue sp fuel k i entries work evWork predicted sc =
        onePassLoop p table limits ev index width allTrue (parentEdgeLists p.dag) sp
          k i entries work evWork predicted sc mark queue
  | 0, k, i, entries, work, evWork, predicted, sc, mark, queue, hkf, _, _, _, _ => by
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | fuel + 1, k, i, entries, work, evWork, predicted, sc, mark, queue, hkf, hik, hsc, hmsz, hmle => by
    unfold onePassLoopBatch
    by_cases hk0 : (k == 0) = true
    · have hkz : k = 0 := beq_iff_eq.mp hk0
      subst hkz; simp [onePassLoop]
    · simp only [hk0, Bool.false_eq_true, ↓reduceIte]
      have hkpos : 0 < k := by
        have hne : k ≠ 0 := fun h => hk0 (by simp [h])
        omega
      let len := min 32 k
      have hlen_le32 : len ≤ 32 := Nat.min_le_left _ _
      have hlen_le : len ≤ k := Nat.min_le_right _ _
      have hlen_pos : 0 < len := by dsimp only [len]; omega
      have htab_b : ∀ r, r < len → table[i + r]! < p.dag.size := fun r hr => htab (i + r) (by omega)
      have hbatch := batch32ReachAndSums_spec hcp sc table hlen_le32 htab_b
      cases hb : batch32ReachAndSums p.dag sc table i len with
      | mk reach sums =>
        rw [hb] at hbatch
        obtain ⟨hreachSz, hreach, hssz, hsget⟩ := hbatch
        dsimp only at hreachSz hreach hssz hsget ⊢
        have hch := onePassChunkInner_eq p table limits ev index width allTrue sp hcp har
          reach i len hlen_le32 htab_b hreachSz hreach len 0 (k - len)
          entries work evWork predicted sc sums mark queue (by omega) hsc hssz
          (fun j _ hj => hsget j hj) hmsz (by simpa using hmle)
        have hsum_k : len + (k - len) = k := by omega
        rw [hsum_k, Nat.add_zero] at hch
        cases hci : onePassChunkInner p table limits ev index width allTrue sp reach i len len 0
            entries work evWork predicted sc sums with
        | none => rw [hci] at hch; exact hch.symm
        | some res =>
          cases res with
          | error e => rw [hci] at hch; exact hch.symm
          | ok st =>
            obtain ⟨entries', work', evWork', predicted', sc'⟩ := st
            rw [hci] at hch
            obtain ⟨hsc', mark', queue', hmsz', hmle', hloopEq⟩ := hch
            rw [hloopEq]
            exact onePassLoopBatch_eq p table limits ev index width allTrue sp hcp har htab
              fuel (k - len) (i + len) entries' work' evWork' predicted' sc' mark' queue'
              (by omega) (by omega) hsc' hmsz' hmle'

/-- `materializeTableOnePassWithSpines` using RC=1 `evalAllFast` and batch-32
Four-Russians `UInt32` ancestor work (`materializeTableOnePassFast_eq`). -/
def materializeTableOnePassFast (p : Prep) (parents sp : Array (Array Nat))
    (table roots : Array Nat) (limits : Limits) (widthAt : Nat → Nat := shareWidth) :
    Except SharingError (Array Ixon.Expr × Array Ixon.Expr × Nat × Nat) :=
  if table.size ≥ wordBound then throw (.formatBound "share index" table.size) else
  if !table.all (· < p.dag.size) then throw (.internal "table term out of range") else
  let n := p.dag.size
  let index := indexOfPrefix n table table.size
  if !onePassOrder p.dag table roots index then materializeTable p table roots limits widthAt else
  let width := index.map (·.map widthAt)
  let ev := p.evalAllFast width
  let loopRes :=
    if table.size < 16 then
      onePassLoop p table limits ev index width (Array.replicate n true) parents
        sp table.size 0 #[] 0 n (tag0Size table.size)
        (Array.replicate n 0) (Array.replicate n 0) #[]
    else
      onePassLoopBatch p table limits ev index width (Array.replicate n true)
        sp table.size table.size 0 #[] 0 n (tag0Size table.size) (Array.replicate n 0)
  match loopRes with
  | none => materializeTable p table roots limits widthAt
  | some (.error e) => .error e
  | some (.ok (entries, work, evWork, predicted)) =>
    if roots.foldl (fun acc r => acc + ev.cost[r]!) 0 > limits.maxMaterialize then
      throw (.resourceExhausted .materialize limits.maxMaterialize) else do
    let rs ← roots.mapM fun r => p.build ev index width false (p.dag.size + 1) r
    let work := work + evWork + roots.foldl (fun acc r => acc + ev.cost[r]!) 0
    if work > limits.maxMaterializeWork then
      throw (.resourceExhausted .materializeWork limits.maxMaterializeWork) else
    return (entries, rs, predicted + rootsCost ev.cost roots, work)

theorem materializeTableOnePassFast_eq (p : Prep) (sp : Array (Array Nat))
    (table roots : Array Nat) (limits : Limits) (widthAt : Nat → Nat) :
    materializeTableOnePassFast p (parentEdgeLists p.dag) sp table roots limits widthAt =
      materializeTableOnePassWithSpines p (parentEdgeLists p.dag) sp table roots limits widthAt := by
  unfold materializeTableOnePassFast materializeTableOnePassWithSpines
  simp only [Prep.evalAllFast_eq]
  split
  · rfl
  · split
    · rfl
    · rename_i htabBool
      have htabAll : table.all (· < p.dag.size) = true := by
        cases h : table.all (· < p.dag.size)
        · simp [h] at htabBool
        · rfl
      have htab : ∀ j, j < table.size → table[j]! < p.dag.size := by
        intro j hj
        rw [Array.all_eq_true] at htabAll
        rw [getElem!_pos table j hj]
        simpa using htabAll j hj
      split
      · rfl
      · rename_i hopBool
        have hop : onePassOrder p.dag table roots (indexOfPrefix p.dag.size table table.size) = true := by
          cases h : onePassOrder p.dag table roots (indexOfPrefix p.dag.size table table.size)
          · simp [h] at hopBool
          · rfl
        unfold onePassOrder at hop
        simp only [Bool.and_eq_true] at hop
        have hcp : childrenPrecede p.dag.nodes = true := hop.1.1.1
        have har : p.dag.nodes.all (fun node => node.children.size == node.head.arity) = true := hop.1.1.2
        have hloop :
            (if table.size < 16 then
              onePassLoop p table limits
                (p.evalAll ((indexOfPrefix p.dag.size table table.size).map (·.map widthAt)))
                (indexOfPrefix p.dag.size table table.size)
                ((indexOfPrefix p.dag.size table table.size).map (·.map widthAt))
                (Array.replicate p.dag.size true) (parentEdgeLists p.dag) sp table.size 0 #[] 0 p.dag.size
                (tag0Size table.size) (Array.replicate p.dag.size 0) (Array.replicate p.dag.size 0) #[]
            else
              onePassLoopBatch p table limits
                (p.evalAll ((indexOfPrefix p.dag.size table table.size).map (·.map widthAt)))
                (indexOfPrefix p.dag.size table table.size)
                ((indexOfPrefix p.dag.size table table.size).map (·.map widthAt))
                (Array.replicate p.dag.size true) sp table.size table.size 0 #[] 0 p.dag.size
                (tag0Size table.size) (Array.replicate p.dag.size 0)) =
            onePassLoop p table limits
              (p.evalAll ((indexOfPrefix p.dag.size table table.size).map (·.map widthAt)))
              (indexOfPrefix p.dag.size table table.size)
              ((indexOfPrefix p.dag.size table table.size).map (·.map widthAt))
              (Array.replicate p.dag.size true) (parentEdgeLists p.dag) sp table.size 0 #[] 0 p.dag.size
              (tag0Size table.size) (Array.replicate p.dag.size 0) (Array.replicate p.dag.size 0) #[] := by
          split
          · rfl
          · exact onePassLoopBatch_eq p table limits _ _ _ _ sp hcp har htab table.size table.size 0 #[] 0 p.dag.size
              (tag0Size table.size) (Array.replicate p.dag.size 0) (Array.replicate p.dag.size 0) #[]
              (Nat.le_refl _) (by omega) (by simp) (by simp)
              (fun u hu => by rw [getElem!_pos _ u (by simpa using hu)]; simp)
        rw [hloop]
        cases onePassLoop p table limits
            (p.evalAll ((indexOfPrefix p.dag.size table table.size).map (·.map widthAt)))
            (indexOfPrefix p.dag.size table table.size)
            ((indexOfPrefix p.dag.size table table.size).map (·.map widthAt))
            (Array.replicate p.dag.size true) (parentEdgeLists p.dag) sp table.size 0 #[] 0 p.dag.size
            (tag0Size table.size) (Array.replicate p.dag.size 0) (Array.replicate p.dag.size 0) #[] with
        | none => rfl
        | some res => cases res <;> rfl

/-- `rematerializeP` with `ReIndex.ofDag` and the spine parent lists passed in,
and avoiding `entries ++ roots` allocation. -/
def rematerializeIx (p : Prep) (reIx : ReIndex) (parents sp : Array (Array Nat))
    (layout : ShareLayout) (limits : Limits) (ex : Expanded)
    (order : Array Nat) (phase1Layout : Nat) : Except SharingError Rematerialized := do
  let (entries, roots, predicted, work) ←
    materializeTableOnePassFast p parents sp order ex.roots limits layout.widthAt
  let priced := layoutBytes layout entries roots
  checkInternalLazy (priced == predicted)
    (fun _ => s!"layout length {priced} differs from the evaluation {predicted}")
  checkInternalLazy (predicted ≤ phase1Layout)
    (fun _ => s!"re-materialization {predicted} is longer than phase 1 {phase1Layout}")
  let (entryIds, rootIds, _) ← reexpandWithIndex limits ex.dag reIx entries roots
  checkInternalLazy (entryIds == order)
    (fun _ => "re-materialized entries do not expand to the stored terms")
  checkInternalLazy (rootIds == ex.roots)
    (fun _ => "re-materialized roots do not expand to the input roots")
  checkInternalLazy (entries.all (fun e => (wireCounts e).isSome) &&
      roots.all (fun e => (wireCounts e).isSome))
    (fun _ => "a re-materialized expression has a count outside the wire domain")
  return { entries, roots, bytes := predicted, work, measured := priced }

theorem rematerializeIx_eq_P (p : Prep) (layout : ShareLayout) (limits : Limits) (ex : Expanded)
    (order : Array Nat) (phase1Layout : Nat) :
    rematerializeIx p (ReIndex.ofDag ex.dag) (parentEdgeLists p.dag)
        (spineParentLists p.dag p.family) layout limits ex order phase1Layout =
      rematerializeP p layout limits ex order phase1Layout := by
  unfold rematerializeIx rematerializeP
  simp only [materializeTableOnePassFast_eq, ← materializeTableOnePass_eq_withSpines,
    ← reexpand_eq_withIndex, array_all_append]

/-- Cached unshared (empty-dictionary) evaluation and root materialization,
shared across widths 1, 2, 3 and between phases 1 and 3 whenever the stored
table is empty (`#[]`). -/
structure EmptyCache where
  noneArr : Array (Option Nat)
  ev : Thunk DictEval
  rootCost : Thunk Nat
  built : Thunk (Except SharingError
    (Array Ixon.Expr × Except SharingError (Array Nat × Array Nat × Nat) × Nat × Bool))

def mkEmptyCache (p : Prep) (limits : Limits) (ex : Expanded) (reIx : ReIndex) : EmptyCache :=
  let noneArr := Array.replicate ex.dag.size none
  let ev := Thunk.mk fun _ => p.evalAllFast noneArr
  let rootCost := Thunk.mk fun _ => ex.roots.foldl (fun acc r => acc + ev.get.cost[r]!) 0
  let built := Thunk.mk fun _ =>
    (ex.roots.mapM fun r => p.build ev.get noneArr noneArr false (p.dag.size + 1) r).map fun rs =>
      (rs, reexpandWithIndex limits ex.dag reIx #[] rs,
       tag0Size 0 + exprsSize #[] + exprsSize rs,
       rs.all (fun e => (wireCounts e).isSome))
  { noneArr, ev, rootCost, built }

private theorem widthCs_empty_eq (w n : Nat) (cs : Array Nat) :
    (if cs.isEmpty then Array.replicate n none
     else cs.foldl (fun acc t => acc.set! t (some w)) (Array.replicate n none)) =
    cs.foldl (fun acc t => acc.set! t (some w)) (Array.replicate n none) := by
  split
  · rename_i h
    rw [Array.isEmpty_iff] at h
    subst h
    rfl
  · rfl

private theorem baseEv_empty_eq (w : Nat) (ex : Expanded) (cs : Array Nat) :
    (if cs.isEmpty then (Prep.ofDag ex.dag).evalAll (Array.replicate ex.dag.size none)
     else (Prep.ofDag ex.dag).eval
       (cs.foldl (fun acc t => acc.set! t (some w)) (Array.replicate ex.dag.size none))
       (Array.replicate ex.dag.size true)) =
    (Prep.ofDag ex.dag).eval
      (cs.foldl (fun acc t => acc.set! t (some w)) (Array.replicate ex.dag.size none))
      (Array.replicate ex.dag.size true) := by
  split
  · rename_i h
    rw [Array.isEmpty_iff] at h
    subst h
    rfl
  · rfl

/-- `uniformStageF` reusing the cached empty-dictionary evaluation when `cs` is empty. -/
def uniformStageCached (w : Nat) (ex : Expanded) (p : Prep) (f : GraphFacts)
    (cache : EmptyCache) : UStage :=
  let n := ex.dag.size
  let cand := searchCandidates p f w
  let b0 := uniformBoundsFast p w cand
  let vis0 := visibleCounts ex.dag ex.roots cand
  let nCand := (cand.filter id).size
  let thetaMax : _root_.Int := tag0StepBound nCand + 1
  let clsMax := classifyWith p f w b0 vis0 thetaMax
  let nCsMax := (clsMax.filter (· == .certainStored)).size
  let theta : _root_.Int := if tag0Size nCand == tag0Size nCsMax then 1 else thetaMax
  let cls := if theta == 1 then classifyWith p f w b0 vis0 1 else clsMax
  let pick (c : UClass) := (Array.range n).filter (cls[·]! == c)
  let cs := pick .certainStored
  let unc := pick .uncertain
  let opaq := cs.foldl (fun acc t => acc.set! t true) (Array.replicate n false)
  let widthCs : Array (Option Nat) :=
    if cs.isEmpty then cache.noneArr
    else cs.foldl (fun acc t => acc.set! t (some w)) (Array.replicate n none)
  let allTrue := Array.replicate n true
  let baseEv :=
    if cs.isEmpty then cache.ev.get
    else p.evalAllFast widthCs
  { f, cand, b0, vis0, theta, cls, cs, ce := pick .certainExcluded, unc,
    low := pick .lowDegree, opaq, up := UPrep.mk' p w opaq, widthCs, allTrue,
    baseEv, comps := uncertainComponentsFast ex.dag cls,
    slack := tag0Size (cs.size + unc.size) - tag0Size cs.size,
    rootCount := ex.roots.foldl (fun acc r => acc.modify r (· + 1)) (Array.replicate n 0) }

theorem uniformStageCached_eq_F (w : Nat) (limits : Limits) (ex : Expanded)
    (f : GraphFacts) (reIx : ReIndex) :
    uniformStageCached w ex (Prep.ofDag ex.dag) f
        (mkEmptyCache (Prep.ofDag ex.dag) limits ex reIx) =
      uniformStageF w ex (Prep.ofDag ex.dag) f := by
  unfold uniformStageCached uniformStageF mkEmptyCache
  dsimp only [Thunk.get]
  have hev : ∀ cs : Array Nat,
      (if cs.isEmpty then (Prep.ofDag ex.dag).evalAll (Array.replicate ex.dag.size none)
       else (Prep.ofDag ex.dag).evalAll
         (cs.foldl (fun acc t => acc.set! t (some w)) (Array.replicate ex.dag.size none))) =
      (Prep.ofDag ex.dag).eval
        (cs.foldl (fun acc t => acc.set! t (some w)) (Array.replicate ex.dag.size none))
        (Array.replicate ex.dag.size true) := by
    intro cs
    change (if cs.isEmpty then (Prep.ofDag ex.dag).evalAll (Array.replicate ex.dag.size none)
            else (Prep.ofDag ex.dag).eval
              (cs.foldl (fun acc t => acc.set! t (some w)) (Array.replicate ex.dag.size none))
              (Array.replicate ex.dag.size true)) = _
    exact baseEv_empty_eq w ex cs
  simp only [uniformBoundsFast_eq, Prep.evalAllFast_eq, uncertainComponentsFast_eq, widthCs_empty_eq, hev]

/-- `Prep.materializeDependent` with a precomputed dictionary evaluation `ev`. -/
def Prep.materializeDependentWithEv (p : Prep) (table roots : Array Nat)
    (width : Array (Option Nat)) (ev : DictEval) (limits : Limits) :
    Except SharingError (Array Ixon.Expr × Array Ixon.Expr × Nat × Nat) := do
  if table.size ≥ wordBound then throw (.formatBound "share index" table.size)
  let index := indexOfPairs p.dag.size table.toList.zipIdx
  let entryCost := table.foldl (fun acc t => acc + p.inlineCost ev index width t) 0
  let rootCost := roots.foldl (fun acc r => acc + ev.cost[r]!) 0
  let total := tag0Size table.size + entryCost + rootCost
  if total > limits.maxMaterialize then
    throw (.resourceExhausted .materialize limits.maxMaterialize)
  let es ← table.mapM fun t => p.build ev index width true (p.dag.size + 1) t
  let rs ← roots.mapM fun r => p.build ev index width false (p.dag.size + 1) r
  return (es, rs, total, ev.work + total)

theorem materializeDependent_eq_withEv (p : Prep) (table roots : Array Nat)
    (width : Array (Option Nat)) (limits : Limits) :
    p.materializeDependent table roots width limits =
      p.materializeDependentWithEv table roots width (p.evalAll width) limits := by
  unfold Prep.materializeDependent Prep.materializeDependentWithEv
  rfl

/-- `uniformFinishIx` when `c.stored` is empty, reusing `cache`. -/
def uniformFinishEmpty (limits : Limits) (ex : Expanded) (p : Prep)
    (c : UniformChoice) (cache : EmptyCache) : Except SharingError UniformSharingResult := do
  let n := ex.dag.size
  let model := c.model
  let total := tag0Size 0 + cache.rootCost.get
  if total > limits.maxMaterialize then
    throw (.resourceExhausted .materialize limits.maxMaterialize)
  let (roots, reex, measured, _) ← cache.built.get
  let work := cache.ev.get.work + total
  unless total == model do
    throw (.internal s!"uniform model length {model} differs from the full evaluation {total}")
  let (entryIds, rootIds, _) ← reex
  unless entryIds == #[] do
    throw (.internal "materialized entries do not expand to the stored terms")
  unless rootIds == ex.roots do
    throw (.internal "materialized roots do not expand to the input roots")
  let unshared := tag0Size 0 + rootsCost p.base ex.roots
  let stats : Stats :=
    { exprVisits := ex.visits, internedNodes := ex.internedNodes, distinctSubterms := n,
      candidates := c.certainStored.size + c.uncertain.size, statesExpanded := c.states,
      costEvals := c.costEvals, materializedNodes := work, outputBytes := measured }
  return {
    result := { roots, sharing := #[], tableTerms := #[], variableBytes := measured,
                modelBytes := model, unsharedBytes := unshared, stats }
    stored := #[], certainStored := c.certainStored, certainExcluded := c.certainExcluded,
    uncertain := c.uncertain, lowDegree := c.lowDegree, components := c.components,
    statesVisited := c.states, lowerBracket := c.lowerBracket }

theorem uniformFinishEmpty_eq_Ix (w : Nat) (limits : Limits) (ex : Expanded)
    (deg : Array Nat) (reIx : ReIndex) (c : UniformChoice) (hc : c.stored = #[]) :
    uniformFinishEmpty limits ex (Prep.ofDag ex.dag) c
        (mkEmptyCache (Prep.ofDag ex.dag) limits ex reIx) =
      uniformFinishIx w limits ex (Prep.ofDag ex.dag) deg reIx c := by
  unfold uniformFinishEmpty uniformFinishIx mkEmptyCache Prep.materializeDependent
  simp only [Prep.evalAllFast_eq]
  rw [hc]
  have h0 : (#[] : Array Nat).size = 0 := rfl
  have h1 : ((#[] : Array Nat).all (· < ex.dag.size)) = true := by simp
  have h2 : inClassCheckD deg #[] = true := by unfold inClassCheckD; simp
  have h3 : pinnedOrder ex.dag c.facts.deg #[] = #[] := rfl
  have h4 : (#[] : Array Nat).foldl (fun acc t => acc.set! t (some w))
      (Array.replicate ex.dag.size none) = Array.replicate ex.dag.size none := by simp
  have h5 : ¬ (0 ≥ wordBound) := by decide
  have h6 : indexOfPairs (Prep.ofDag ex.dag).dag.size (#[] : Array Nat).toList.zipIdx =
      Array.replicate ex.dag.size none := rfl
  have h8 : (#[] : Array Nat).foldl
      (fun acc t => acc + (Prep.ofDag ex.dag).inlineCost
        ((Prep.ofDag ex.dag).evalAll (Array.replicate ex.dag.size none))
        (Array.replicate ex.dag.size none) (Array.replicate ex.dag.size none) t) 0 = 0 := by simp
  have h9 : ((#[] : Array Nat).mapM fun t =>
      (Prep.ofDag ex.dag).build ((Prep.ofDag ex.dag).evalAll (Array.replicate ex.dag.size none))
        (Array.replicate ex.dag.size none) (Array.replicate ex.dag.size none)
        true ((Prep.ofDag ex.dag).dag.size + 1) t) =
      (.ok #[] : Except SharingError (Array Ixon.Expr)) := by simp; rfl
  dsimp only [Thunk.get, Bind.bind, Except.bind, Pure.pure, Except.pure, Functor.map, Except.map]
  simp only [h1, h2, h3, h4, h6, h8, h9, Nat.add_zero, ite_true]
  simp only [h0, h5, ite_false]
  by_cases hmat :
      tag0Size 0 +
        ex.roots.foldl
          (fun acc r => acc + ((Prep.ofDag ex.dag).evalAll (Array.replicate ex.dag.size none)).cost[r]!) 0 >
        limits.maxMaterialize
  · simp only [hmat, ite_true]
    rfl
  · simp only [hmat, ite_false]
    cases ex.roots.mapM fun r =>
        (Prep.ofDag ex.dag).build ((Prep.ofDag ex.dag).evalAll (Array.replicate ex.dag.size none))
          (Array.replicate ex.dag.size none) (Array.replicate ex.dag.size none)
          false ((Prep.ofDag ex.dag).dag.size + 1) r with
    | error e => rfl
    | ok rs => rfl

/-- `uniformFinishIx` reusing `cache` when `c.stored` is empty, and reusing
`(stage.widthCs, stage.baseEv)` when `c.stored == stage.cs`. -/
def uniformFinishCached (w : Nat) (limits : Limits) (ex : Expanded) (p : Prep) (deg : Array Nat)
    (reIx : ReIndex) (stage : UStage) (cache : EmptyCache) (c : UniformChoice) :
    Except SharingError UniformSharingResult := do
  if c.stored.isEmpty then
    uniformFinishEmpty limits ex p c cache
  else
    let n := ex.dag.size
    let stored := c.stored
    let model := c.model
    unless stored.all (· < n) do
      throw (.internal "stored term out of range")
    unless inClassCheckD deg stored do
      throw (.internal "stored terms are not increasing terms of in-degree at least 2")
    let order := pinnedOrder ex.dag c.facts.deg stored
    let width :=
      if stored == stage.cs then stage.widthCs
      else stored.foldl (fun acc t => acc.set! t (some w)) (Array.replicate n none)
    let ev :=
      if stored == stage.cs then stage.baseEv
      else p.evalAllFast width
    let (entries, roots, predicted, work) ←
      p.materializeDependentWithEv order ex.roots width ev limits
    unless predicted == model do
      throw (.internal s!"uniform model length {model} differs from the full evaluation {predicted}")
    let (entryIds, rootIds, _) ← reexpandWithIndex limits ex.dag reIx entries roots
    unless entryIds == order do
      throw (.internal "materialized entries do not expand to the stored terms")
    unless rootIds == ex.roots do
      throw (.internal "materialized roots do not expand to the input roots")
    let measured := tag0Size entries.size + exprsSize entries + exprsSize roots
    let unshared := tag0Size 0 + rootsCost p.base ex.roots
    let stats : Stats :=
      { exprVisits := ex.visits, internedNodes := ex.internedNodes, distinctSubterms := n,
        candidates := c.certainStored.size + c.uncertain.size, statesExpanded := c.states,
        costEvals := c.costEvals, materializedNodes := work, outputBytes := measured }
    return {
      result := { roots, sharing := entries, tableTerms := order, variableBytes := measured,
                  modelBytes := model, unsharedBytes := unshared, stats }
      stored, certainStored := c.certainStored, certainExcluded := c.certainExcluded,
      uncertain := c.uncertain, lowDegree := c.lowDegree, components := c.components,
      statesVisited := c.states, lowerBracket := c.lowerBracket }

theorem uniformFinishCached_eq_Ix (w : Nat) (limits : Limits) (ex : Expanded)
    (f : GraphFacts) (reIx : ReIndex) (c : UniformChoice) :
    uniformFinishCached w limits ex (Prep.ofDag ex.dag) f.deg reIx
        (uniformStageF w ex (Prep.ofDag ex.dag) f)
        (mkEmptyCache (Prep.ofDag ex.dag) limits ex reIx) c =
      uniformFinishIx w limits ex (Prep.ofDag ex.dag) f.deg reIx c := by
  unfold uniformFinishCached
  split
  · rename_i hEmpty
    exact uniformFinishEmpty_eq_Ix w limits ex f.deg reIx c (Array.isEmpty_iff.mp hEmpty)
  · unfold uniformFinishIx
    have hwidth :
        (if c.stored == (uniformStageF w ex (Prep.ofDag ex.dag) f).cs then
          (uniformStageF w ex (Prep.ofDag ex.dag) f).widthCs
        else
          c.stored.foldl (fun acc t => acc.set! t (some w)) (Array.replicate ex.dag.size none)) =
        c.stored.foldl (fun acc t => acc.set! t (some w)) (Array.replicate ex.dag.size none) := by
      split
      · rename_i hcs
        rw [eq_of_beq hcs]
        rfl
      · rfl
    have hev :
        (if c.stored == (uniformStageF w ex (Prep.ofDag ex.dag) f).cs then
          (uniformStageF w ex (Prep.ofDag ex.dag) f).baseEv
        else
          (Prep.ofDag ex.dag).evalAllFast
            (c.stored.foldl (fun acc t => acc.set! t (some w)) (Array.replicate ex.dag.size none))) =
        (Prep.ofDag ex.dag).evalAll
          (c.stored.foldl (fun acc t => acc.set! t (some w)) (Array.replicate ex.dag.size none)) := by
      split
      · rename_i hcs
        rw [eq_of_beq hcs]
        rfl
      · exact Prep.evalAllFast_eq _ _
    dsimp only []
    simp only [hwidth, hev, materializeDependent_eq_withEv]

private theorem checks_facts {ex : Expanded} (h : uniformDagChecks ex = .ok ()) :
    childrenPrecede ex.dag.nodes = true ∧
      (ex.dag.nodes.all fun node => node.children.size == node.head.arity) = true ∧
      ex.roots.all (· < ex.dag.size) = true := by
  unfold uniformDagChecks at h
  by_cases h1 : childrenPrecede ex.dag.nodes = true
  · by_cases h2 : (ex.dag.nodes.all fun node => node.children.size == node.head.arity) = true
    · by_cases h3 : ex.roots.all (· < ex.dag.size) = true
      · exact ⟨h1, h2, h3⟩
      · simp [h1, h2, h3] at h; cases h
    · simp [h1, h2] at h; cases h
  · simp [h1] at h; cases h

/-- `rematerializeIx` when `order` is empty, reusing `cache`. -/
def rematerializeEmpty (p : Prep) (limits : Limits) (ex : Expanded)
    (phase1Layout : Nat) (cache : EmptyCache) : Except SharingError Rematerialized := do
  let rootCost := cache.rootCost.get
  if rootCost > limits.maxMaterialize then
    throw (.resourceExhausted .materialize limits.maxMaterialize)
  let (roots, reex, priced, wireOK) ← cache.built.get
  let work := p.dag.size + rootCost
  if work > limits.maxMaterializeWork then
    throw (.resourceExhausted .materializeWork limits.maxMaterializeWork)
  let predicted := tag0Size 0 + rootsCost cache.ev.get.cost ex.roots
  checkInternalLazy (priced == predicted)
    (fun _ => s!"layout length {priced} differs from the evaluation {predicted}")
  checkInternalLazy (predicted ≤ phase1Layout)
    (fun _ => s!"re-materialization {predicted} is longer than phase 1 {phase1Layout}")
  let (entryIds, rootIds, _) ← reex
  checkInternalLazy (entryIds == #[])
    (fun _ => "re-materialized entries do not expand to the stored terms")
  checkInternalLazy (rootIds == ex.roots)
    (fun _ => "re-materialized roots do not expand to the input roots")
  checkInternalLazy wireOK
    (fun _ => "a re-materialized expression has a count outside the wire domain")
  return { entries := #[], roots, bytes := predicted, work, measured := priced }

theorem rematerializeEmpty_eq_Ix (layout : ShareLayout) (limits : Limits) (ex : Expanded)
    (reIx : ReIndex) (parents sp : Array (Array Nat)) (phase1Layout : Nat)
    (hchecks : uniformDagChecks ex = .ok ()) :
    rematerializeEmpty (Prep.ofDag ex.dag) limits ex phase1Layout
        (mkEmptyCache (Prep.ofDag ex.dag) limits ex reIx) =
      rematerializeIx (Prep.ofDag ex.dag) reIx parents sp layout limits ex #[] phase1Layout := by
  obtain ⟨hcp, har, hrt⟩ := checks_facts hchecks
  unfold rematerializeEmpty rematerializeIx mkEmptyCache materializeTableOnePassFast
  simp only [Prep.evalAllFast_eq]
  have h0 : (#[] : Array Nat).size = 0 := rfl
  have h1 : ¬ (0 ≥ wordBound) := by decide
  have h2 : ((#[] : Array Nat).all (· < (Prep.ofDag ex.dag).dag.size)) = true := by simp
  have h3 : indexOfPrefix (Prep.ofDag ex.dag).dag.size #[] 0 =
      Array.replicate ex.dag.size none := rfl
  have h4 : onePassOrder (Prep.ofDag ex.dag).dag #[] ex.roots
      (Array.replicate ex.dag.size none) = true := by
    unfold onePassOrder
    have hd : (Prep.ofDag ex.dag).dag = ex.dag := rfl
    rw [hd, hcp, har, hrt]
    rfl
  have h5 : (Array.replicate ex.dag.size (none : Option Nat)).map (·.map layout.widthAt) =
      Array.replicate ex.dag.size none := by
    rw [Array.map_replicate]
    rfl
  have h7 : ((#[] : Array Ixon.Expr).all fun e => (wireCounts e).isSome) = true := by simp
  dsimp only [Thunk.get, Bind.bind, Except.bind, Pure.pure, Except.pure,
    Functor.map, Except.map]
  simp only [h2, Bool.not_true, Bool.false_eq_true, ite_false, layoutBytes_eq_measured]
  have hlt16 : (0 : Nat) < 16 := by decide
  simp only [h0, h1, h3, h4, h5, hlt16, ite_true, onePassLoop, Bool.not_true, Bool.false_eq_true,
    ite_false, Nat.zero_add]
  by_cases hmat :
      ex.roots.foldl
        (fun acc r => acc + ((Prep.ofDag ex.dag).evalAll (Array.replicate ex.dag.size none)).cost[r]!) 0 >
        limits.maxMaterialize
  · simp only [hmat, ite_true]
    rfl
  · simp only [hmat, ite_false]
    cases ex.roots.mapM fun r =>
        (Prep.ofDag ex.dag).build ((Prep.ofDag ex.dag).evalAll (Array.replicate ex.dag.size none))
          (Array.replicate ex.dag.size none) (Array.replicate ex.dag.size none)
          false ((Prep.ofDag ex.dag).dag.size + 1) r with
    | error e => rfl
    | ok rs =>
      by_cases hwork :
          (Prep.ofDag ex.dag).dag.size +
            ex.roots.foldl
              (fun acc r => acc + ((Prep.ofDag ex.dag).evalAll (Array.replicate ex.dag.size none)).cost[r]!) 0 >
            limits.maxMaterializeWork
      · simp only [hwork, ite_true]
        rfl
      · simp only [hwork, ite_false, h7, Bool.true_and]
        rfl

/-- `rematerializeIx` reusing `cache` when `order` is empty. -/
def rematerializeCached (p : Prep) (reIx : ReIndex) (parents sp : Array (Array Nat))
    (layout : ShareLayout) (limits : Limits) (ex : Expanded)
    (order : Array Nat) (phase1Layout : Nat) (cache : EmptyCache) :
    Except SharingError Rematerialized :=
  if order.isEmpty then
    rematerializeEmpty p limits ex phase1Layout cache
  else
    rematerializeIx p reIx parents sp layout limits ex order phase1Layout

theorem rematerializeCached_eq_Ix (layout : ShareLayout) (limits : Limits) (ex : Expanded)
    (reIx : ReIndex) (parents sp : Array (Array Nat)) (order : Array Nat) (phase1Layout : Nat)
    (hchecks : uniformDagChecks ex = .ok ()) :
    rematerializeCached (Prep.ofDag ex.dag) reIx parents sp layout limits ex order phase1Layout
        (mkEmptyCache (Prep.ofDag ex.dag) limits ex reIx) =
      rematerializeIx (Prep.ofDag ex.dag) reIx parents sp layout limits ex order phase1Layout := by
  unfold rematerializeCached
  split
  · rename_i hEmpty
    rw [Array.isEmpty_iff.mp hEmpty]
    exact rematerializeEmpty_eq_Ix layout limits ex reIx parents sp phase1Layout hchecks
  · rfl

/-- One candidate (`tieredAtWidth`) after the DAG checks, with the
width-independent tables passed in. -/
def tieredAtWidthF (layout : ShareLayout) (limits : Limits) (ex : Expanded) (w : Nat)
    (p : Prep) (f : GraphFacts) (spine : Except SharingError Unit) (k : Nat) :
    Except SharingError TieredSharingResult := do
  let u ← optimizeUniformF w limits ex p f spine
  let a ← allocate layout limits ex.dag f.deg u.result.tableTerms u.result.sharing u.result.roots
  let phase1Layout := layoutBytes layout u.result.sharing u.result.roots
  let m ← rematerializeP p layout limits ex a.order phase1Layout
  return tieredResultF layout w u a m k phase1Layout

theorem tieredAtWidth_eq_F (layout : ShareLayout) (limits : Limits) (ex : Expanded) (w : Nat)
    (hw : (w == 0) = false) :
    tieredAtWidth layout limits ex w =
      (uniformDagChecks ex).bind fun _ =>
        tieredAtWidthF layout limits ex w (Prep.ofDag ex.dag) (graphFacts ex.dag ex.roots)
          (uniformSpineCheck ex (Prep.ofDag ex.dag))
          (tieredCandidateCount ex.dag.size (Prep.ofDag ex.dag) (graphFacts ex.dag ex.roots)) := by
  unfold tieredAtWidth tieredAtWidthF
  rw [optimizeUniformExpanded_eq_F]
  simp only [hw, Bool.false_eq_true, ite_false, tieredResult_eq_F, rematerialize_eq_P]
  cases uniformDagChecks ex <;> rfl

/-- `tieredAtWidthF` with the component loop on the areas. -/
def tieredAtWidthG (layout : ShareLayout) (limits : Limits) (ex : Expanded) (w : Nat)
    (p : Prep) (f : GraphFacts) (spine : Except SharingError Unit) (k : Nat) :
    Except SharingError TieredSharingResult := do
  let u ← optimizeUniformG w limits ex p f spine
  let a ← allocate layout limits ex.dag f.deg u.result.tableTerms u.result.sharing u.result.roots
  let phase1Layout := layoutBytes layout u.result.sharing u.result.roots
  let m ← rematerializeP p layout limits ex a.order phase1Layout
  return tieredResultF layout w u a m k phase1Layout

/-- `tieredAtWidthG` with `ReIndex.ofDag` and the spine parent lists passed in,
and reusing `u.result.variableBytes` instead of recomputing `layoutBytes`. -/
def tieredAtWidthIx (layout : ShareLayout) (limits : Limits) (ex : Expanded) (w : Nat)
    (p : Prep) (f : GraphFacts) (reIx : ReIndex) (parents sp : Array (Array Nat))
    (spine : Except SharingError Unit) (k : Nat) :
    Except SharingError TieredSharingResult := do
  let u ← optimizeUniformIx w limits ex p f reIx spine
  let a ← allocate layout limits ex.dag f.deg u.result.tableTerms u.result.sharing u.result.roots
  let phase1Layout := u.result.variableBytes
  let m ← rematerializeIx p reIx parents sp layout limits ex a.order phase1Layout
  return tieredResultF layout w u a m k phase1Layout

theorem tieredAtWidthIx_eq_G (layout : ShareLayout) (limits : Limits) (ex : Expanded)
    (w : Nat) (p : Prep) (f : GraphFacts) (spine : Except SharingError Unit) (k : Nat) :
    tieredAtWidthIx layout limits ex w p f (ReIndex.ofDag ex.dag)
        (parentEdgeLists p.dag) (spineParentLists p.dag p.family) spine k =
      tieredAtWidthG layout limits ex w p f spine k := by
  unfold tieredAtWidthIx tieredAtWidthG
  rw [optimizeUniformIx_eq_G]
  cases hu : optimizeUniformG w limits ex p f spine with
  | error e => rfl
  | ok u =>
    simp only [Bind.bind, Except.bind,
      optimizeUniformG_layoutBytes layout w limits ex p f spine hu,
      rematerializeIx_eq_P]

/-- `uniformChooseG` taking a prebuilt `UStage`. -/
def uniformChooseStage (limits : Limits) (ex : Expanded) (p : Prep) (sg : UStage) :
    Except SharingError UniformChoice := do
  unless componentsChecked ex.dag sg.cls sg.opaq sg.comps (componentLabels ex.dag.size sg.comps) do
    throw (.internal "uncertain components are not a separated partition")
  let (results, states, costEvals) ← searchComponentsArea limits ex sg.f sg.up sg.cand sg.b0
    sg.vis0 sg.rootCount sg.slack sg.theta sg.baseEv sg.widthCs sg.allTrue sg.unc sg.opaq sg.comps
  let (chosenDelta, chosenX, lowerBracket) ← uniformKnapsack limits sg.cs.size results
  let modelInt : _root_.Int := (csBase ex p sg : Nat) + chosenDelta +
    (tag0Size (sg.cs.size + chosenX.size) : _root_.Int)
  if modelInt < 0 then throw (.internal "negative model length")
  let model := modelInt.toNat
  if model > limits.maxOutputBytes then
    throw (.resourceExhausted .outputBytes limits.maxOutputBytes)
  return { facts := sg.f, certainStored := sg.cs, certainExcluded := sg.ce, uncertain := sg.unc,
           lowDegree := sg.low, components := sg.comps, stored := mergeSorted sg.cs chosenX, model,
           states, costEvals, lowerBracket }

/-- `optimizeUniformIx` reusing `EmptyCache`. -/
def optimizeUniformCached (w : Nat) (limits : Limits) (ex : Expanded)
    (p : Prep) (f : GraphFacts) (reIx : ReIndex) (spine : Except SharingError Unit)
    (cache : EmptyCache) : Except SharingError UniformSharingResult := do
  spine
  let stage := uniformStageCached w ex p f cache
  let c ← uniformChooseStage limits ex p stage
  uniformFinishCached w limits ex p f.deg reIx stage cache c

theorem optimizeUniformCached_eq_Ix (w : Nat) (limits : Limits) (ex : Expanded)
    (f : GraphFacts) (reIx : ReIndex) (spine : Except SharingError Unit) :
    optimizeUniformCached w limits ex (Prep.ofDag ex.dag) f reIx spine
        (mkEmptyCache (Prep.ofDag ex.dag) limits ex reIx) =
      optimizeUniformIx w limits ex (Prep.ofDag ex.dag) f reIx spine := by
  have hchoose : uniformChooseStage limits ex (Prep.ofDag ex.dag)
      (uniformStageF w ex (Prep.ofDag ex.dag) f) =
      uniformChooseG w limits ex (Prep.ofDag ex.dag) f := by
    unfold uniformChooseStage uniformChooseG; rfl
  unfold optimizeUniformCached optimizeUniformIx
  dsimp only [Bind.bind, Except.bind]
  rw [uniformStageCached_eq_F, hchoose]
  cases spine with
  | error e => rfl
  | ok _ =>
    cases uniformChooseG w limits ex (Prep.ofDag ex.dag) f with
    | error e => rfl
    | ok c =>
      exact uniformFinishCached_eq_Ix w limits ex f reIx c

/-- `tieredAtWidthIx` reusing `EmptyCache` across Phase 1 and Phase 3. -/
def tieredAtWidthCached (layout : ShareLayout) (limits : Limits) (ex : Expanded) (w : Nat)
    (p : Prep) (f : GraphFacts) (reIx : ReIndex) (parents sp : Array (Array Nat))
    (spine : Except SharingError Unit) (k : Nat) (cache : EmptyCache) :
    Except SharingError TieredSharingResult := do
  let u ← optimizeUniformCached w limits ex p f reIx spine cache
  let a ← allocate layout limits ex.dag f.deg u.result.tableTerms u.result.sharing u.result.roots
  let phase1Layout := u.result.variableBytes
  let m ← rematerializeCached p reIx parents sp layout limits ex a.order phase1Layout cache
  return tieredResultF layout w u a m k phase1Layout

theorem tieredAtWidthCached_eq_Ix (layout : ShareLayout) (limits : Limits) (ex : Expanded)
    (w : Nat) (f : GraphFacts) (reIx : ReIndex) (parents sp : Array (Array Nat))
    (spine : Except SharingError Unit) (k : Nat)
    (hchecks : uniformDagChecks ex = .ok ()) :
    tieredAtWidthCached layout limits ex w (Prep.ofDag ex.dag) f reIx parents sp spine k
        (mkEmptyCache (Prep.ofDag ex.dag) limits ex reIx) =
      tieredAtWidthIx layout limits ex w (Prep.ofDag ex.dag) f reIx parents sp spine k := by
  unfold tieredAtWidthCached tieredAtWidthIx
  rw [optimizeUniformCached_eq_Ix]
  cases optimizeUniformIx w limits ex (Prep.ofDag ex.dag) f reIx spine with
  | error e => rfl
  | ok u =>
    dsimp only [Bind.bind, Except.bind]
    cases allocate layout limits ex.dag f.deg u.result.tableTerms u.result.sharing u.result.roots with
    | error e => rfl
    | ok a =>
      dsimp only []
      rw [rematerializeCached_eq_Ix layout limits ex reIx parents sp a.order
        u.result.variableBytes hchecks]

private theorem tieredAtWidth_eq_G (layout : ShareLayout) (limits : Limits) (ex : Expanded)
    (w : Nat) (p : Prep) (f : GraphFacts) (spine : Except SharingError Unit) (k : Nat)
    (hp : p = Prep.ofDag ex.dag) (hdag : AreaProof.DagOK ex.dag) :
    tieredAtWidthG layout limits ex w p f spine k = tieredAtWidthF layout limits ex w p f spine k := by
  unfold tieredAtWidthG tieredAtWidthF
  rw [optimizeUniform_eq_G w limits ex p f spine hp hdag]

/-- A computation after the DAG checks may assume the facts they give. -/
private theorem checks_bind {α : Type} (ex : Expanded) (g g' : Unit → Except SharingError α)
    (h : AreaProof.DagOK ex.dag → g () = g' ()) :
    (uniformDagChecks ex).bind g = (uniformDagChecks ex).bind g' := by
  cases hc : uniformDagChecks ex with
  | error e => rfl
  | ok u => cases u; exact h (dagOK_of_checks hc)

/-- `tieredAtWidth` with the width-independent tables computed once for its
three phases. -/
def tieredAtWidthC (layout : ShareLayout) (limits : Limits) (ex : Expanded) (w : Nat) :
    Except SharingError TieredSharingResult :=
  if w == 0 then throw (.formatBound "uniform Share width" 0)
  else
    (uniformDagChecks ex).bind fun _ =>
      let p := Prep.ofDag ex.dag
      let f := graphFacts ex.dag ex.roots
      let parents := parentEdgeLists ex.dag
      let reIx : ReIndex := { parents, leaves := leafIndex ex.dag, nodes := Thunk.mk fun _ => nodeIndex ex.dag }
      let sp := spineParentLists ex.dag p.family
      tieredAtWidthIx layout limits ex w p f reIx parents sp (uniformSpineCheck ex p)
        (tieredCandidateCount ex.dag.size p f)

@[csimp] theorem tieredAtWidth_eq_C : @tieredAtWidth = @tieredAtWidthC := by
  funext layout limits ex w
  unfold tieredAtWidthC
  split
  · rename_i hw
    unfold tieredAtWidth
    rw [optimizeUniformExpanded_eq_F]
    simp only [hw, ite_true]
    rfl
  · rename_i hw
    rw [tieredAtWidth_eq_F layout limits ex w (by simpa using hw)]
    exact checks_bind ex _ _ (fun hdag =>
      ((tieredAtWidthIx_eq_G layout limits ex w (Prep.ofDag ex.dag)
        (graphFacts ex.dag ex.roots) _ _).trans
        (tieredAtWidth_eq_G layout limits ex w _ _ _ _ rfl hdag)).symm)

/-- The best of the three candidates with every candidate's length (the tail
of `canonicalTieredCore`). -/
def tieredPick (c1 c2 c3 : TieredSharingResult) : TieredSharingResult :=
  let best := #[c2, c3].foldl (fun b c => if tieredBetter c b then c else b) c1
  let lengths := #[c1, c2, c3].map fun c => (c.stats.w, c.stats.phase3LayoutBytes)
  { best with stats := { best.stats with candidateLengths := lengths } }

/-- Constants with at least this many distinct subterms compute their three
candidates as parallel tasks. -/
def tieredParMin : Nat := 1024

/-- The three candidates `run 1`, `run 2`, `run 3`, combined in width order
(the first failure in width order is the result). For a DAG of at least
`tieredParMin` terms the three are spawned as tasks before the first is
awaited; the value is the same (`(Task.spawn f).get = f ()`). -/
def tieredCandidates (n : Nat) (run : Nat → Except SharingError TieredSharingResult) :
    Except SharingError TieredSharingResult :=
  if n < tieredParMin then do
    let c1 ← run 1
    let c2 ← run 2
    let c3 ← run 3
    return tieredPick c1 c2 c3
  else
    let ts := #[1, 2, 3].map fun w => Task.spawn fun _ => run w
    do
      let c1 ← ts[0]!.get
      let c2 ← ts[1]!.get
      let c3 ← ts[2]!.get
      return tieredPick c1 c2 c3

theorem tieredCandidates_eq (n : Nat) (run : Nat → Except SharingError TieredSharingResult) :
    tieredCandidates n run = do
      let c1 ← run 1
      let c2 ← run 2
      let c3 ← run 3
      return tieredPick c1 c2 c3 := by
  unfold tieredCandidates
  split
  · rfl
  · simp [Task.spawn]

/-- `canonicalTieredCore` with the DAG checks run once, the width-independent
tables and empty-dictionary cache computed once for the three candidates, and
the candidates of a large DAG computed in parallel. -/
def canonicalTieredCoreC (layout : ShareLayout) (limits : Limits) (dag : Dag)
    (roots : Array Nat) : Except SharingError TieredSharingResult :=
  let ex : Expanded := { dag, roots, visits := 0, internedNodes := 0 }
  (uniformDagChecks ex).bind fun _ =>
    let p := Prep.ofDag dag
    let f := graphFacts dag roots
    let parents := parentEdgeLists dag
    let reIx : ReIndex := { parents, leaves := leafIndex dag, nodes := Thunk.mk fun _ => nodeIndex dag }
    let sp := spineParentLists dag p.family
    let spine := uniformSpineCheck ex p
    let k := tieredCandidateCount dag.size p f
    let cache := mkEmptyCache p limits ex reIx
    tieredCandidates dag.size fun w =>
      tieredAtWidthCached layout limits ex w p f reIx parents sp spine k cache

@[csimp] theorem canonicalTieredCore_eq_C : @canonicalTieredCore = @canonicalTieredCoreC := by
  funext layout limits dag roots
  unfold canonicalTieredCore canonicalTieredCoreC
  simp only [tieredAtWidth_eq_F _ _ _ 1 rfl, tieredAtWidth_eq_F _ _ _ 2 rfl,
    tieredAtWidth_eq_F _ _ _ 3 rfl, tieredCandidates_eq]
  cases hc : uniformDagChecks { dag, roots, visits := 0, internedNodes := 0 } with
  | error e => rfl
  | ok u =>
    have hdag := dagOK_of_checks hc
    have hRe : ({ parents := parentEdgeLists dag, leaves := leafIndex dag, nodes := Thunk.mk fun _ => nodeIndex dag } : ReIndex) =
        ReIndex.ofDag dag := rfl
    have hCached : ∀ w, tieredAtWidthCached layout limits { dag, roots, visits := 0, internedNodes := 0 } w
        (Prep.ofDag dag) (graphFacts dag roots) (ReIndex.ofDag dag)
        (parentEdgeLists dag) (spineParentLists dag (Prep.ofDag dag).family)
        (uniformSpineCheck { dag, roots, visits := 0, internedNodes := 0 } (Prep.ofDag dag))
        (tieredCandidateCount dag.size (Prep.ofDag dag) (graphFacts dag roots))
        (mkEmptyCache (Prep.ofDag dag) limits { dag, roots, visits := 0, internedNodes := 0 }
          (ReIndex.ofDag dag)) =
        tieredAtWidthF layout limits { dag, roots, visits := 0, internedNodes := 0 } w
        (Prep.ofDag dag) (graphFacts dag roots)
        (uniformSpineCheck { dag, roots, visits := 0, internedNodes := 0 } (Prep.ofDag dag))
        (tieredCandidateCount dag.size (Prep.ofDag dag) (graphFacts dag roots)) :=
      fun w => (tieredAtWidthCached_eq_Ix layout limits
        { dag, roots, visits := 0, internedNodes := 0 } w (graphFacts dag roots)
        (ReIndex.ofDag dag) (parentEdgeLists dag)
        (spineParentLists dag (Prep.ofDag dag).family) _ _ hc).trans
        ((tieredAtWidthIx_eq_G layout limits { dag, roots, visits := 0, internedNodes := 0 }
          w (Prep.ofDag dag) (graphFacts dag roots) _ _).trans
          (tieredAtWidth_eq_G _ _ _ w _ _ _ _ rfl hdag))
    simp only [hRe, hCached]
    rfl

/-- `canonicalTieredExpanded`, compiled with the parts above. -/
def canonicalTieredExpandedC (layout : ShareLayout) (limits : Limits) (ex : Expanded) :
    Except SharingError TieredSharingResult := do
  let r ← canonicalTieredCore layout limits ex.dag ex.roots
  return withExpansionStats ex r

@[csimp] theorem canonicalTieredExpanded_eq_C :
    @canonicalTieredExpanded = @canonicalTieredExpandedC := by
  funext layout limits ex
  unfold canonicalTieredExpanded canonicalTieredExpandedC
  rfl

/-- `optimizeUniformExpanded` with `Prep.ofDag` and the graph facts computed
once for its stages. -/
def optimizeUniformExpandedC (w : Nat) (limits : Limits) (ex : Expanded) :
    Except SharingError UniformSharingResult :=
  if w == 0 then throw (.formatBound "uniform Share width" 0)
  else (uniformDagChecks ex).bind fun _ =>
    let p := Prep.ofDag ex.dag
    let reIx : ReIndex := { parents := parentEdgeLists ex.dag, leaves := leafIndex ex.dag, nodes := Thunk.mk fun _ => nodeIndex ex.dag }
    optimizeUniformIx w limits ex p (graphFacts ex.dag ex.roots) reIx (uniformSpineCheck ex p)

@[csimp] theorem optimizeUniformExpanded_eq_C :
    @optimizeUniformExpanded = @optimizeUniformExpandedC := by
  funext w limits ex
  rw [optimizeUniformExpanded_eq_F w limits ex]
  unfold optimizeUniformExpandedC
  by_cases hw : (w == 0) = true
  · simp only [hw, ite_true]
  · simp only [hw, Bool.false_eq_true, ite_false]
    exact checks_bind ex _ _ (fun hdag => by
      have hRe : ({ parents := parentEdgeLists ex.dag, leaves := leafIndex ex.dag, nodes := Thunk.mk fun _ => nodeIndex ex.dag } : ReIndex) =
          ReIndex.ofDag ex.dag := rfl
      rw [hRe, optimizeUniformIx_eq_G]
      exact (optimizeUniform_eq_G w limits ex _ _ _ rfl hdag).symm)

end Ix.Sharing.Exact

end

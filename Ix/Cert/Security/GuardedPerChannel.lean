import Ix.Cert.Security.GuardedArity
import Cryptix.CertiFRI.Stark.PrefixChannels
import Cryptix.CertiFRI.Stark.StatementExact

set_option autoImplicit false

/-! # Per-channel and prefix-determined raw integer balance (IX-20)

`GuardedCounts` lifts the degree-guarded 133-bit byte-ROM field witness to
integer balance modulo trailing zeros (`TableBalanceBy trimZeros`), and
`GuardedArity` recovers raw (untrimmed) integer counts strictly above a width
cutoff `cut` (`70` on `ixvm-c`, `79` on `aggregation-c`), leaving shorter
messages ambiguous under plain `trimZeros`.

This module develops the general **tag-determined / prefix-determined raw
integer balance** theorem and wires it into the guarded 133-bit byte-ROM stack:

1. **General `trimZeros`-invariant channel theorem (`tableBalance_id_of_tagLength`,
   `rawCounts_of_tagLength`, `rawCounts_of_tagArity`):**
   Because `trimZeros` preserves every coordinate `m.getD i 0` (`getD_trimZeros`),
   any leading-word classifier (`tag0`, `tag01`, `prefixTag k`) is invariant
   under `trimZeros`. On any channel subset `P` (or the entire batch) where all
   participating messages sharing a tag have equal raw length, `trimZeros` is
   injective and `TableBalanceBy trimZeros` implies exact raw `TableBalanceBy id`
   and `RawCounts` — even for short messages with trailing zeros.
2. **Executable `k`-prefix channel checker (`systemPrefixArityOk`,
   `keyPrefixArityOk`, `publicPrefixArityOk`, `prefixArity_rawCounts`):**
   Checks that every lookup of a key has a constant `k`-word prefix whose arity
   is uniquely determined by that prefix, and that all public claims and batch
   messages match the same channel table. Passing this check discharges exact raw
   integer balance on the **entire** batch with no width cutoff.
3. **133-bit guarded byte-ROM composition (`guardedPerChannel_soundness_133`):**
   Composes directly with `guardedTrimmed_soundness_133` at the identical error
   bound, subsuming both `GuardedArityStatement` and full-batch prefix-determined
   raw counts with zero additional verifier checks.
4. **Shipped-key empirical scope & negative controls
   (`negControl_mixedWidth_sameTag_collision`,
   `negControl_prefixChansOk2_dynamicLookup_collision`):**
   Inspecting the shipped pinned keys reveals:
   - `ixvm-c.rust.key.bin` (275 circuits, 8,053 lookups, `keyWeight = 12`):
     `prefixChansOk 1 = false` (`tag0 = 1` spans 29 widths, `tag0 = 2` spans 19
     widths, `tag0 = 16` has unique width 3), **`prefixChansOk 2 = true`** across
     all 337 static `(tag0, tag1)` channels (2,887 sites, 0 conflicts), but
     `dynamicLookups 2 = 5,166` grouped-circuit dynamic lookups span 62 widths
     (`3..65, 140`). Only 2 of 630 unique lookup signatures are statically
     separated (`exactSigOk`).
   - `aggregation-c.rust.key.bin` (154 circuits, 3,219 lookups, `keyWeight = 30`):
     `prefixChansOk 1 = false` (`tag0 = 1` spans 27 widths, `tag0 = 2` spans 13
     widths, `tag0 = 16` has unique width 3), **`prefixChansOk 2 = true`** across
     all 187 static `(tag0, tag1)` channels (1,755 sites, 0 conflicts), but
     `dynamicLookups 2 = 1,464` grouped-circuit dynamic lookups span 40 widths
     (`3..79, 140`). 0 of 334 unique signatures are statically separated.
   - Because grouped circuits intentionally pad shorter calls with trailing zeros
     in dynamic lookups (`dynamicLookups 2 > 0`), `prefixChansOk 2 = true` alone
     does NOT prevent trailing-zero collisions on the shipped keys. The negative
     controls exhibit an explicit witness on a mixed-width channel (`len 4` vs
     `len 6` padded with `[0, 0]`) and a 1-circuit system passing
     `prefixChansOk 2 = true` with `dynamicLookups 2 = 1` where
     `TableBalanceBy trimZeros` holds while raw `TableBalanceBy id` fails.
-/

namespace Ix.Cert.Security

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model
  Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
  Cryptix.CertiFRI.P3.Exec Cryptix.CertiFRI.P3.ByteLinkPinnedFixed Cryptix.CertiFRI.P3.ByteLinkPinned
open Ix.Cert.MultiStark.Pinned Ix.Cert.MultiStark.BatchLogDeg23

/-! ## 1. `trimZeros`-Invariant Classifiers and General Per-Channel Raw Balance -/

/-- Coordinate `i` (reading `0` past the end) is preserved by `trimZeros`. -/
theorem getD_trimZeros (m : List Fp3Model) (i : ℕ) :
    (trimZeros m).getD i 0 = m.getD i 0 :=
  getD_eq_of_hornerPoly_eq (hornerPoly_trimZeros m) i

/-- Leading 1-word channel tag `msg[0]` (defaulting to `0` if empty). -/
def tag0 (m : List Fp3Model) : Fp3Model :=
  m.getD 0 0

/-- Leading 2-word channel tag `(msg[0], msg[1])` (defaulting to `0` past end). -/
def tag01 (m : List Fp3Model) : Fp3Model × Fp3Model :=
  (m.getD 0 0, m.getD 1 0)

/-- Leading `k`-word prefix tag `[msg[0], …, msg[k-1]]` (defaulting to `0` past end). -/
def prefixTag (k : ℕ) (m : List Fp3Model) : List Fp3Model :=
  (List.range k).map fun i => m.getD i 0

/-- `tag0` is invariant under `trimZeros`. -/
theorem tag0_trimZeros (m : List Fp3Model) : tag0 (trimZeros m) = tag0 m :=
  getD_trimZeros m 0

/-- `tag01` is invariant under `trimZeros`. -/
theorem tag01_trimZeros (m : List Fp3Model) : tag01 (trimZeros m) = tag01 m :=
  Prod.ext (getD_trimZeros m 0) (getD_trimZeros m 1)

/-- Any `k`-word prefix tag is invariant under `trimZeros`. -/
theorem prefixTag_trimZeros (k : ℕ) (m : List Fp3Model) :
    prefixTag k (trimZeros m) = prefixTag k m := by
  unfold prefixTag
  exact List.map_congr_left fun i _ => getD_trimZeros m i

/-- When a message has at least `k` words, `prefixTag k m` equals `m.take k`. -/
theorem prefixTag_eq_take_of_le {k : ℕ} {m : List Fp3Model} (hk : k ≤ m.length) :
    prefixTag k m = m.take k := by
  refine List.ext_getElem ?_ fun i h₁ h₂ => ?_
  · simp [prefixTag, hk]
  · simp only [prefixTag, List.getElem_map, List.getElem_range, List.getElem_take]
    have hi : i < m.length := lt_of_lt_of_le (by simpa [prefixTag] using h₁) hk
    exact List.getD_eq_getElem m 0 hi

/-- Filter a ledger of tagged items to those whose message satisfies `P (tag m)`.
Raw messages are kept unmodified. -/
def filterTag {γ α : Type} (tag : List Fp3Model → α) (P : α → Prop) [DecidablePred P]
    (xs : List (γ × List Fp3Model)) : List (γ × List Fp3Model) :=
  xs.filter fun t => decide (P (tag t.2))

/-- Any `trimZeros`-invariant channel predicate partitions `TableBalanceBy trimZeros`
without breaking balance. -/
theorem filterTag_tableBalance_trimZeros {α : Type} {tag : List Fp3Model → α}
    (htag : ∀ m, tag (trimZeros m) = tag m) (P : α → Prop) [DecidablePred P]
    {S : List (ℤ × List Fp3Model)} {T : List (Fp3Model × List Fp3Model)}
    (h : TableBalanceBy trimZeros S T) :
    TableBalanceBy trimZeros (filterTag tag P S) (filterTag tag P T) := by
  classical
  have hf {γ : Type} (xs : List (γ × List Fp3Model)) (m : List Fp3Model) :
      (filterTag tag P xs).filter
          (fun t => @decide (trimZeros t.2 = m) (Classical.propDecidable _)) =
        if P (tag m) then
          xs.filter (fun t => @decide (trimZeros t.2 = m) (Classical.propDecidable _))
        else [] := by
    rw [filterTag, List.filter_filter]
    split
    · next hP =>
      apply List.filter_congr
      intro t _
      by_cases he : trimZeros t.2 = m
      · have htP : P (tag t.2) := by
          rw [← htag t.2, he]
          exact hP
        simp [he, htP]
      · simp [he]
    · next hP =>
      apply List.filter_eq_nil_iff.mpr
      intro t _
      by_cases he : trimZeros t.2 = m
      · have htP : ¬ P (tag t.2) := by
          rw [← htag t.2, he]
          exact hP
        simp [he, htP]
      · simp [he]
  refine ⟨fun m hm => ?_, fun m => ?_⟩
  · unfold netBy at hm
    rw [hf] at hm
    split at hm
    · next hP =>
      obtain ⟨t, hmem, he⟩ := h.mem m hm
      have htP : P (tag t.2) := by
        rw [← htag t.2, he]
        exact hP
      exact ⟨t, List.mem_filter.mpr ⟨hmem, decide_eq_true htP⟩, he⟩
    · exact absurd rfl hm
  · unfold netBy
    rw [hf, hf]
    split
    · exact h.sum m
    · simp

/-- **General tag-determined raw table balance on a channel subset.**
If `tag` is invariant under `trimZeros` and all messages in the filtered subledger
`filterTag tag P S` and `filterTag tag P T` with equal `tag` have equal raw length,
then `trimZeros` is injective on those messages and `TableBalanceBy trimZeros S T`
yields exact raw `TableBalanceBy id` on the filtered subledger. -/
theorem tableBalance_id_of_tagLength {α : Type} {tag : List Fp3Model → α}
    (htag : ∀ m, tag (trimZeros m) = tag m) (P : α → Prop) [DecidablePred P]
    {S : List (ℤ × List Fp3Model)} {T : List (Fp3Model × List Fp3Model)}
    (h : TableBalanceBy trimZeros S T)
    (hlen : ∀ m₁ m₂,
      (m₁ ∈ (filterTag tag P S).map Prod.snd ∨ m₁ ∈ (filterTag tag P T).map Prod.snd) →
      (m₂ ∈ (filterTag tag P S).map Prod.snd ∨ m₂ ∈ (filterTag tag P T).map Prod.snd) →
      tag m₁ = tag m₂ → m₁.length = m₂.length) :
    TableBalanceBy id (filterTag tag P S) (filterTag tag P T) := by
  refine (filterTag_tableBalance_trimZeros htag P h).id_of_injOn
    (A := {m | m ∈ (filterTag tag P S).map Prod.snd ∨ m ∈ (filterTag tag P T).map Prod.snd})
    ?_ ?_ ?_
  · intro s hs
    exact Or.inl (List.mem_map_of_mem hs)
  · intro t ht
    exact Or.inr (List.mem_map_of_mem ht)
  · intro m₁ hm₁ m₂ hm₂ htrim
    have htagEq : tag m₁ = tag m₂ := by
      rw [← htag m₁, htrim, htag m₂]
    exact hornerPoly_inj_of_length_eq (hlen m₁ m₂ hm₁ hm₂ htagEq)
      (hornerPoly_eq_iff_trimZeros_eq.mpr htrim)

/-- **General tag-determined raw integer counts on a channel subset.** -/
theorem rawCounts_of_tagLength {α : Type} {tag : List Fp3Model → α}
    (htag : ∀ m, tag (trimZeros m) = tag m) (P : α → Prop) [DecidablePred P]
    {S : List (ℤ × List Fp3Model)} {T : List (Fp3Model × List Fp3Model)}
    (h : TableBalanceBy trimZeros S T)
    (hlen : ∀ m₁ m₂,
      (m₁ ∈ (filterTag tag P S).map Prod.snd ∨ m₁ ∈ (filterTag tag P T).map Prod.snd) →
      (m₂ ∈ (filterTag tag P S).map Prod.snd ∨ m₂ ∈ (filterTag tag P T).map Prod.snd) →
      tag m₁ = tag m₂ → m₁.length = m₂.length) :
    RawCounts (filterTag tag P S) (filterTag tag P T) := by
  have hraw := tableBalance_id_of_tagLength htag P h hlen
  obtain ⟨R, hR, hcast, hint, hsent⟩ := hraw.exists_intBalanced
  refine ⟨hraw, R, hR, fun m => ?_, hint, hsent⟩
  rw [hcast]
  congr 2
  exact List.filter_congr fun t _ => by simp

/-- **Whole-batch tag-determined raw table balance.**
When a `trimZeros`-invariant tag determines the raw length of every message in `S`
and `T` through an arity function `arity : α → ℕ`, `TableBalanceBy trimZeros S T`
implies exact raw `TableBalanceBy id S T` with no filtering. -/
theorem tableBalance_id_of_tagArity {α : Type} {tag : List Fp3Model → α}
    (htag : ∀ m, tag (trimZeros m) = tag m) (arity : α → ℕ)
    {S : List (ℤ × List Fp3Model)} {T : List (Fp3Model × List Fp3Model)}
    (hS : ∀ s ∈ S, s.2.length = arity (tag s.2))
    (hT : ∀ t ∈ T, t.2.length = arity (tag t.2))
    (h : TableBalanceBy trimZeros S T) :
    TableBalanceBy id S T := by
  refine h.id_of_injOn (A := {m | m.length = arity (tag m)}) hS hT ?_
  intro m₁ hm₁ m₂ hm₂ htrim
  have htagEq : tag m₁ = tag m₂ := by
    rw [← htag m₁, htrim, htag m₂]
  have hlen : m₁.length = m₂.length := by
    rw [hm₁, hm₂, htagEq]
  exact hornerPoly_inj_of_length_eq hlen (hornerPoly_eq_iff_trimZeros_eq.mpr htrim)

/-- **Whole-batch tag-determined raw integer counts.** -/
theorem rawCounts_of_tagArity {α : Type} {tag : List Fp3Model → α}
    (htag : ∀ m, tag (trimZeros m) = tag m) (arity : α → ℕ)
    {S : List (ℤ × List Fp3Model)} {T : List (Fp3Model × List Fp3Model)}
    (hS : ∀ s ∈ S, s.2.length = arity (tag s.2))
    (hT : ∀ t ∈ T, t.2.length = arity (tag t.2))
    (h : TableBalanceBy trimZeros S T) :
    RawCounts S T := by
  have hraw := tableBalance_id_of_tagArity htag arity hS hT h
  obtain ⟨R, hR, hcast, hint, hsent⟩ := hraw.exists_intBalanced
  refine ⟨hraw, R, hR, fun m => ?_, hint, hsent⟩
  rw [hcast]
  congr 2
  exact List.filter_congr fun t _ => by simp

/-! ## 2. Executable `k`-Prefix Channel Arity Checkers -/

/-- The prefix `p` is declared in `chans` with arity `n`. -/
def prefixChanMatch (chans : List (List Goldilocks × ℕ)) (p : List Goldilocks) (n : ℕ) : Bool :=
  chans.any fun c => (c.1 == p) && (c.2 == n)

/-- Every lookup argument in the first `k` positions is a constant node whose
prefix and arity are declared in `chans`. -/
def lookupPrefixArityOk (k : ℕ) (chans : List (List Goldilocks × ℕ))
    (nodes : Array (Node Goldilocks)) (l : Lookup) : Bool :=
  match lookupPrefix k nodes l with
  | some (p, n) => prefixChanMatch chans p n
  | none => false

/-- Key-only executable check: `chans` has pairwise distinct prefixes and every
lookup of every circuit has a constant `k`-word prefix declared in `chans` with
matching arity (forcing `dynamicLookups k sys = 0`). -/
def systemPrefixArityOk (k : ℕ) (chans : List (List Goldilocks × ℕ))
    (sys : System Goldilocks Digest) : Bool :=
  prefixChansDistinct chans &&
    sys.circuits.all fun c => c.graph.lookups.all (lookupPrefixArityOk k chans c.graph.nodes)

/-- Convenience key-only check using the key's own `prefixChans k sys`. -/
def keyPrefixArityOk (k : ℕ) (sys : System Goldilocks Digest) : Bool :=
  systemPrefixArityOk k (prefixChans k sys) sys

/-- Public claim or batch-message arguments have length at least `k` and a
`k`-word prefix declared in `chans` with matching arity. -/
def argsPrefixArityOk (k : ℕ) (chans : List (List Goldilocks × ℕ))
    (args : Array Goldilocks) : Bool :=
  decide (k ≤ args.size) && prefixChanMatch chans (args.toList.take k) args.size

/-- Public-transcript executable check matching `systemPrefixArityOk`. -/
def publicPrefixArityOk (k : ℕ) (chans : List (List Goldilocks × ℕ))
    (pre : BatchPreamble Goldilocks Digest) : Bool :=
  pre.headers.all (fun h => h.claims.all (argsPrefixArityOk k chans)) &&
    pre.messages.all fun m => argsPrefixArityOk k chans m.args

private theorem list_beq_iff_map_toModel {p q : List Goldilocks} :
    (p == q) = true ↔ p.map starkModel.base.toModel = q.map starkModel.base.toModel := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => simp
    | cons _ _ => simp
  | cons a as ih =>
    cases q with
    | nil => simp
    | cons b bs =>
      have hab : (a == b) = true ↔ starkModel.base.toModel a = starkModel.base.toModel b :=
        starkModel.base.beq_iff a b
      constructor
      · intro h
        have h' : (a == b) = true ∧ (as == bs) = true := by
          simpa [BEq.beq, List.beq, Bool.and_eq_true] using h
        exact congrArg₂ List.cons (hab.mp h'.1) (ih.mp h'.2)
      · intro h
        obtain ⟨h1, h2⟩ := List.cons.inj h
        have h1' : (a == b) = true := hab.mpr h1
        have h2' : (as == bs) = true := ih.mpr h2
        simpa [BEq.beq, List.beq, Bool.and_eq_true] using And.intro h1' h2'

private theorem prefixChansDistinct_unique {chans : List (List Goldilocks × ℕ)}
    (hd : prefixChansDistinct chans = true) {c₁ c₂ : List Goldilocks × ℕ}
    (hc₁ : c₁ ∈ chans) (hc₂ : c₂ ∈ chans)
    (heq : c₁.1.map starkModel.base.toModel = c₂.1.map starkModel.base.toModel) :
    c₁.2 = c₂.2 := by
  induction chans with
  | nil => cases hc₁
  | cons c cs ih =>
    simp only [prefixChansDistinct, Bool.and_eq_true, List.all_eq_true,
      Bool.not_eq_true'] at hd
    rcases List.mem_cons.mp hc₁ with rfl | hc₁'
    · rcases List.mem_cons.mp hc₂ with rfl | hc₂'
      · rfl
      · have hne := hd.1 c₂ hc₂'
        have hbe := list_beq_iff_map_toModel.mpr heq
        rw [hbe] at hne
        cases hne
    · rcases List.mem_cons.mp hc₂ with rfl | hc₂'
      · have hne := hd.1 c₁ hc₁'
        have hbe := list_beq_iff_map_toModel.mpr heq.symm
        rw [hbe] at hne
        cases hne
      · exact ih hd.2 hc₁' hc₂'

private theorem mapM_constAt_sound {nodes : Array (Node Goldilocks)}
    {v : RowValues Fp3Model} :
    ∀ {xs : List ℕ} {ps : List Goldilocks},
      xs.mapM (constAt nodes) = some ps →
      xs.map (fun a => (sweep starkModel.base.toModel nodes v).getD a 0) =
        ps.map starkModel.base.toModel
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | a :: xs, ps, h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff] at h
    obtain ⟨c, hc, rest, hrest, hps⟩ := h
    simp only [Option.pure_def, Option.some.injEq] at hps
    subst hps
    have hnode : nodes[a]? = some (Node.const c) := by
      unfold constAt at hc
      split at hc
      · next c' hn =>
        cases hc
        exact hn
      · cases hc
    simp only [List.map_cons]
    exact congrArg₂ List.cons (getD_sweep_const starkModel.base.toModel nodes v hnode)
      (mapM_constAt_sound hrest)

private theorem item_prefixChan {sys : System Goldilocks Digest}
    {pre : BatchPreamble Goldilocks Digest} {k : ℕ} {chans : List (List Goldilocks × ℕ)}
    (hk : systemPrefixArityOk k chans sys = true)
    (hp : publicPrefixArityOk k chans pre = true) (w : Selection (K := Fp3Model) sys) :
    ∀ t ∈ batchItemsJT starkModel sys (keyRecv sys) pre w,
      ∃ c ∈ chans,
        prefixTag k t.2.2 = c.1.map starkModel.base.toModel ∧ t.2.2.length = c.2 := by
  simp only [systemPrefixArityOk, publicPrefixArityOk, Bool.and_eq_true, Array.all_eq_true']
    at hk hp
  intro t ht
  rcases List.mem_append.mp ht with ht | ht
  · obtain ⟨e, he, ht⟩ := List.mem_flatMap.mp ht
    rcases List.mem_append.mp ht with ht | ht
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
      have hmem : e.1 ∈ pre.headers := Array.mem_toList_iff.mp
        (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp he))
      have harg := hp.1 e.1 hmem a (Array.mem_toList_iff.mp ha)
      simp only [argsPrefixArityOk, prefixChanMatch, Bool.and_eq_true, decide_eq_true_eq,
        List.any_eq_true, beq_iff_eq] at harg
      obtain ⟨hle, c, hc, hcp, hcn⟩ := harg
      refine ⟨c, hc, ?_, by simpa using hcn.symm⟩
      have hlen : k ≤ (a.toList.map starkModel.base.toModel).length := by simpa using hle
      rw [prefixTag_eq_take_of_le hlen, ← List.map_take]
      exact congrArg (List.map starkModel.base.toModel) hcp.symm
    · obtain ⟨p, _, ht⟩ := List.mem_flatMap.mp ht
      obtain ⟨r, _, ht⟩ := List.mem_flatMap.mp ht
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ht
      have hl' : l ∈ (sys.circuits.getD p.1 default).graph.lookups := Array.mem_toList_iff.mp hl
      have hmem : sys.circuits.getD p.1 default ∈ sys.circuits := by
        rw [Array.getD_eq_getD_getElem?] at hl' ⊢
        cases hi : sys.circuits[p.1]? with
        | some c => exact Array.mem_of_getElem? hi
        | none =>
          rw [hi, Option.getD_none] at hl'
          have he : (default : Circuit Goldilocks).graph.lookups = #[] := by with_unfolding_all rfl
          rw [he] at hl'
          exact absurd hl' (Array.not_mem_empty l)
      have hlk := hk.2 _ hmem l hl'
      unfold lookupPrefixArityOk at hlk
      cases hlp : lookupPrefix k (sys.circuits.getD p.1 default).graph.nodes l with
      | none =>
        rw [hlp] at hlk
        cases hlk
      | some pn =>
        rw [hlp] at hlk
        simp only [prefixChanMatch, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hlk
        obtain ⟨c, hc, hcp, hcn⟩ := hlk
        unfold lookupPrefix at hlp
        split at hlp
        · next hle =>
          cases hmap : (l.args.toList.take k).mapM
              (constAt (sys.circuits.getD p.1 default).graph.nodes) with
          | none =>
            rw [hmap] at hlp
            cases hlp
          | some ps =>
            simp only [hmap, Option.map_some, Option.some.injEq] at hlp
            subst hlp
            refine ⟨c, hc, ?_, by simpa using hcn.symm⟩
            rw [prefixTag_eq_take_of_le (by simpa using hle), ← List.map_take,
              mapM_constAt_sound hmap]
            exact congrArg (List.map starkModel.base.toModel) hcp.symm
        · simp at hlp
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ht
    have harg := hp.2 m (Array.mem_toList_iff.mp hm)
    simp only [argsPrefixArityOk, prefixChanMatch, Bool.and_eq_true, decide_eq_true_eq,
      List.any_eq_true, beq_iff_eq] at harg
    obtain ⟨hle, c, hc, hcp, hcn⟩ := harg
    refine ⟨c, hc, ?_, by simpa using hcn.symm⟩
    have hlen : k ≤ (m.args.toList.map starkModel.base.toModel).length := by simpa using hle
    rw [prefixTag_eq_take_of_le hlen, ← List.map_take]
    exact congrArg (List.map starkModel.base.toModel) hcp.symm

/-- **Full-batch raw table balance from the executable `k`-prefix channel checks.**
Every message (including short messages with trailing zeros) has its raw length
uniquely fixed by `prefixTag k`, so `TableBalanceBy trimZeros` implies exact raw
`TableBalanceBy id` across the entire batch. -/
theorem prefixArity_tableBalance {sys : System Goldilocks Digest}
    {pre : BatchPreamble Goldilocks Digest} {k : ℕ} {chans : List (List Goldilocks × ℕ)}
    (hk : systemPrefixArityOk k chans sys = true)
    (hp : publicPrefixArityOk k chans pre = true)
    {w : Selection (K := Fp3Model) sys} {S : List (ℤ × List Fp3Model)}
    (hs : S.map (fun it => ((it.1 : Fp3Model), it.2)) =
      sendersOf (batchItemsJT starkModel sys (keyRecv sys) pre w))
    (h : TableBalanceBy trimZeros S
      (receiversOf (batchItemsJT starkModel sys (keyRecv sys) pre w))) :
    TableBalanceBy id S (receiversOf (batchItemsJT starkModel sys (keyRecv sys) pre w)) := by
  have hd : prefixChansDistinct chans = true :=
    (Bool.and_eq_true _ _ |>.mp hk).1
  have hall := item_prefixChan hk hp w
  refine h.id_of_injOn
    (A := {m | ∃ c ∈ chans, prefixTag k m = c.1.map starkModel.base.toModel ∧ m.length = c.2})
    ?_ ?_ ?_
  · intro s hmem
    have hh : ((s.1 : Fp3Model), s.2) ∈
        sendersOf (batchItemsJT starkModel sys (keyRecv sys) pre w) :=
      hs ▸ List.mem_map_of_mem (f := fun it : ℤ × List Fp3Model => ((it.1 : Fp3Model), it.2)) hmem
    obtain ⟨t, ht, he⟩ := List.mem_map.mp hh
    have he' : t.2.2 = s.2 := congrArg Prod.snd he
    rw [← he']
    exact hall t (List.mem_of_mem_filter ht)
  · intro r hr
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    exact hall t (List.mem_of_mem_filter ht)
  · intro m₁ ⟨c₁, hc₁, hp₁, hl₁⟩ m₂ ⟨c₂, hc₂, hp₂, hl₂⟩ htrim
    have hpeq : c₁.1.map starkModel.base.toModel = c₂.1.map starkModel.base.toModel := by
      rw [← hp₁, ← hp₂, ← prefixTag_trimZeros k m₁, htrim, prefixTag_trimZeros k m₂]
    have hlen : m₁.length = m₂.length := by
      rw [hl₁, hl₂]
      exact prefixChansDistinct_unique hd hc₁ hc₂ hpeq
    exact hornerPoly_inj_of_length_eq hlen (hornerPoly_eq_iff_trimZeros_eq.mpr htrim)

/-- **Full-batch raw integer counts from the executable `k`-prefix channel checks.** -/
theorem prefixArity_rawCounts {sys : System Goldilocks Digest}
    {pre : BatchPreamble Goldilocks Digest} {k : ℕ} {chans : List (List Goldilocks × ℕ)}
    (hk : systemPrefixArityOk k chans sys = true)
    (hp : publicPrefixArityOk k chans pre = true)
    {w : Selection (K := Fp3Model) sys} {S : List (ℤ × List Fp3Model)}
    (hs : S.map (fun it => ((it.1 : Fp3Model), it.2)) =
      sendersOf (batchItemsJT starkModel sys (keyRecv sys) pre w))
    (h : TableBalanceBy trimZeros S
      (receiversOf (batchItemsJT starkModel sys (keyRecv sys) pre w))) :
    RawCounts S (receiversOf (batchItemsJT starkModel sys (keyRecv sys) pre w)) := by
  have hraw := prefixArity_tableBalance hk hp hs h
  obtain ⟨R, hR, hcast, hint, hsent⟩ := hraw.exists_intBalanced
  refine ⟨hraw, R, hR, fun m => ?_, hint, hsent⟩
  rw [hcast]
  congr 2
  exact List.filter_congr fun t _ => by simp

/-! ## 3. Guarded 133-Bit Byte-ROM Soundness with Per-Channel Raw Counts -/

/-- Combined per-channel, prefix-arity, and width-cutoff raw integer balance
statement derived from one stage-one witness and one sender lift. -/
def GuardedPerChannelStatement (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (B : BatchBounds) (pre : BatchPreamble Goldilocks Digest) : Prop :=
  ∃ w t, ∃ S : List (ℤ × List Fp3Model), FieldWitnessPlain starkModel sys T B pre w ∧
    StageOneTables starkModel sys T Goldilocks.toZMod pre w t ∧
    S.map (fun it : ℤ × List Fp3Model => ((it.1 : Fp3Model), it.2)) =
      sendersOf (batchItemsJT starkModel sys (keyRecv sys) pre w) ∧
    (S.map fun it => it.1.natAbs).sum ≤ balanceWeight B sys ∧
    TableBalanceBy trimZeros S (receiversOf (batchItemsJT starkModel sys (keyRecv sys) pre w)) ∧
    (∀ (α : Type) (tag : List Fp3Model → α) (P : α → Prop) [DecidablePred P],
      (∀ m, tag (trimZeros m) = tag m) →
      (∀ m₁ m₂,
        (m₁ ∈ (filterTag tag P S).map Prod.snd ∨
          m₁ ∈ (filterTag tag P
            (receiversOf (batchItemsJT starkModel sys (keyRecv sys) pre w))).map Prod.snd) →
        (m₂ ∈ (filterTag tag P S).map Prod.snd ∨
          m₂ ∈ (filterTag tag P
            (receiversOf (batchItemsJT starkModel sys (keyRecv sys) pre w))).map Prod.snd) →
        tag m₁ = tag m₂ → m₁.length = m₂.length) →
      RawCounts (filterTag tag P S)
        (filterTag tag P (receiversOf (batchItemsJT starkModel sys (keyRecv sys) pre w)))) ∧
    (∀ k chans, systemPrefixArityOk k chans sys = true →
      publicPrefixArityOk k chans pre = true →
      RawCounts S (receiversOf (batchItemsJT starkModel sys (keyRecv sys) pre w))) ∧
    (∀ cut width, lookupWidthsOk sys cut width = true →
      publicWidthsOk pre cut width = true →
      RawCounts (aboveCut cut S)
        (aboveCut cut (receiversOf (batchItemsJT starkModel sys (keyRecv sys) pre w))))

/-- Lift `GuardedTrimmedStatement` to `GuardedPerChannelStatement` with no extra
assumptions. -/
theorem guardedPerChannel_of_trimmed {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {B : BatchBounds} {pre : BatchPreamble Goldilocks Digest}
    (h : GuardedTrimmedStatement sys T B pre) :
    GuardedPerChannelStatement sys T B pre := by
  obtain ⟨w, t, hw, ht, S, _, hs, hb, hbal, _⟩ := h
  refine ⟨w, t, S, hw, ht, hs, hb, hbal, ?_, ?_, ?_⟩
  · intro α tag P _ htag hlen
    exact rawCounts_of_tagLength htag P hbal hlen
  · intro k chans hk hp
    exact prefixArity_rawCounts hk hp hs hbal
  · intro cut width hk hp
    have hraw := aboveCut_tableBalance hk hp hs hbal
    obtain ⟨R, hR, hcast, hint, hsent⟩ := hraw.exists_intBalanced
    refine ⟨hraw, R, hR, fun m => ?_, hint, hsent⟩
    rw [hcast]
    congr 2
    exact List.filter_congr fun t _ => by simp

/-- `GuardedPerChannelStatement` strictly subsumes `GuardedArityStatement`. -/
theorem guardedPerChannel_implies_guardedArity {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {B : BatchBounds} {pre : BatchPreamble Goldilocks Digest}
    (h : GuardedPerChannelStatement sys T B pre) :
    GuardedArityStatement sys T B pre := by
  obtain ⟨w, t, S, hw, ht, hs, hb, hbal, _, _, harity⟩ := h
  exact ⟨w, t, S, hw, ht, hs, hb, hbal, harity⟩

/-- **Guarded 133-bit byte-ROM soundness with per-channel and prefix-determined
raw integer balance.** Wires `guardedTrimmed_soundness_133` directly into
`GuardedPerChannelStatement` at the exact same error bound. -/
theorem guardedPerChannel_soundness_133 {vk : ByteArray} {k₀ : Wire.Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hk₀ : Wire.decodeKey vk = some k₀) (hkey : keyOk k₀ = true)
    (hfix : noFixedOk k₀ = false) (hsh : keyIxVmC2p23ShapeOkB k₀ = true)
    (hks : (templateKey k₀).toPinnedSystem = some sys)
    (hw : keyWeight sys ≤ 32768) (hT : fixedTraceOk sys T = true) (s₀ : Digest) :
    let P := { aiurProfile k₀ with bounds := ixVmC2p23Bounds k₀ }
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ByteLink.ComputesByteVerifier (ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T)
        (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteOracle.ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                guardedFieldAccepts k₀ G (Wire.encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2) ∧
              batchPolicyOk k₀ (output out.1.2).2.1 (output out.1.2).2.2 = true ∧
              ¬ GuardedPerChannelStatement sys T P.bounds
                (ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2).batch.preamble)
            (ByteLink.byteExperiment verifyM (ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv)
              fun p => (p.1, ByteLinkPinned.pinnedBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 133 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  intro P N NT SQ c
  obtain ⟨verifyM, hv, hbound⟩ := guardedTrimmed_soundness_133 hk₀ hkey hfix hsh hks hw hT s₀
  refine ⟨verifyM, hv, fun A adv Q hadv output =>
    (prob_mono (fun out l h => ?_) _ _).trans (hbound A adv Q hadv output)⟩
  exact ⟨h.1, h.2.1, fun htrim => h.2.2 (guardedPerChannel_of_trimmed htrim)⟩

open Ix.Cert.IxVMBridge Ix.Cert.ProgramBridge
open Ix.Cert.MultiStark (Fp)

/-- Discharge `publicPrefixArityOk` for a single entry claim and accepted batch
messages when the entry claim and every accepted closure message pass
`argsPrefixArityOk k chans`. -/
theorem publicPrefixArityOk_of_accepts {key : Wire.Key} {G : DomainSep.KeyedInput → Digest}
    {vk claims messages proof : ByteArray}
    (hacc : (aiurProfile key).verifyBytesPinnedOf G vk claims messages proof = true)
    (hpol : batchPolicyOk key messages proof = true)
    {idx k : ℕ} {chans : List (List Goldilocks × ℕ)} {ws : List Fp}
    (hcl : ClaimsForOf idx ws claims)
    (hclaimOk : ∀ a : Array Goldilocks,
      a.toList.map Goldilocks.toZMod = claimFpOf idx ws →
      argsPrefixArityOk k chans a = true)
    (hmsgOk : ∀ m : BatchMessage Goldilocks,
      m.args.size = 3 → m.args[0]?.map Goldilocks.toNat = some Ix.Cert.MultiStark.MEMSEG_CHANNEL →
      argsPrefixArityOk k chans m.args = true) :
    publicPrefixArityOk k chans (pinnedBatchOf proof).batch.preamble = true := by
  have hclaims := batchClaimsFp_of_acceptedOf (o := (claims, messages, proof)) hacc hcl
  simp only [publicPrefixArityOk, Bool.and_eq_true, Array.all_eq_true']
  constructor
  · intro h hh a ha
    have hmem : a.toList.map Goldilocks.toZMod ∈
        batchClaimsFp (pinnedBatchOf proof).batch.preamble :=
      List.mem_flatMap.mpr ⟨h, Array.mem_toList_iff.mpr hh,
        List.mem_map_of_mem (Array.mem_toList_iff.mpr ha)⟩
    rw [hclaims] at hmem
    exact hclaimOk a (List.mem_singleton.mp hmem)
  · obtain ⟨_, _, _, _, _, msgs, pb, _, _, _, _, hm, hb, _, _, _, hmsg, _⟩ :=
      Profile.verifyBytesPinnedOf_accepts hacc
    simp only [pinnedBatchOf, hb, Option.getD_some]
    rw [hmsg]
    simp only [batchPolicyOk, hm, hb, Bool.and_eq_true] at hpol
    have hp := hpol.1.1
    simp only [messagesOk, Bool.and_eq_true] at hp
    have hthree := checkClosurePairs_memseg hp.1.1
    intro m hm'
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hm'
    have hspec := hthree i (by simpa using hi)
    simp only [Array.getElem_map] at hspec
    exact hmsgOk msgs[i] hspec.1 hspec.2

/-! ## 4. Positive and Negative Controls -/

/-- Minimal 1-circuit system with two static 2-prefix channels sharing `tag0 = 1`
at different widths (`(1, 77)` of width 4 and `(1, 82)` of width 6), modeling an
ungrouped multi-function Aiur key. -/
private def staticMultiWidthCircuit : Circuit Goldilocks where
  graph :=
    { nodes := #[
        Node.const (Goldilocks.ofNat 1),   -- 0: tag0 = 1 (shared across functions)
        Node.const (Goldilocks.ofNat 77),  -- 1: tag1 = 77 (width 4)
        Node.const (Goldilocks.ofNat 82),  -- 2: tag1 = 82 (width 6)
        Node.var ⟨.main, false, 0⟩,        -- 3
        Node.var ⟨.main, false, 1⟩,        -- 4
        Node.var ⟨.main, false, 2⟩,        -- 5
        Node.var ⟨.main, false, 3⟩         -- 6
      ]
      zeros := #[]
      lookups := #[
        { multiplicity := 0, args := #[0, 1, 3, 4] },
        { multiplicity := 0, args := #[0, 2, 3, 4, 5, 6] }
      ] }
  mainWidth := 4
  preprocessedWidth := 0
  preprocessedHeight := 0
  stage2Width := 0
  lookupGroupSize := 1
  constraintCount := 0
  maxConstraintDegree := 2

private def staticMultiWidthSystem : System Goldilocks Digest where
  circuits := #[staticMultiWidthCircuit]
  preprocessedCommit := none
  preprocessedIndices := #[none]
  fri := FriParams.compact400KBBalanced
  maxLogDegree := 23

/-- **Positive control (`keyPrefixArityOk 2` strictly generalizes `systemArityOk`).**
Two function channels sharing `tag0 = 1` with different widths (`4` vs `6`) fail
CertiFRI's 1-word channel check (`systemArityOk` and `prefixChansOk 1`), yet pass
`keyPrefixArityOk 2` with `dynamicLookups 2 = 0`, unlocking full-batch raw integer
counts (`prefixArity_rawCounts`) even for short messages with trailing zeros. -/
theorem posControl_prefixArity2_beats_systemArityOk :
    systemArityOk (keyChans staticMultiWidthSystem) staticMultiWidthSystem = false ∧
    prefixChansOk 1 staticMultiWidthSystem = false ∧
    dynamicLookups 2 staticMultiWidthSystem = 0 ∧
    keyPrefixArityOk 2 staticMultiWidthSystem = true := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  simp [keyPrefixArityOk, systemPrefixArityOk, staticMultiWidthSystem, staticMultiWidthCircuit,
    prefixChans, lookupPrefix, lookupPrefixArityOk, addPrefixChan, prefixChansDistinct,
    prefixChanMatch, constAt]
  decide

/-- **Negative control 1 (mixed-width channel collision witness).**
When the same `(tag0, tag1)` channel appears at two different widths (here
length 4 vs length 6 padded with `[0, 0]`, matching grouped-circuit padding on
`aggregation-c` and `ixvm-c`), `TableBalanceBy trimZeros` HOLDS while raw
`TableBalanceBy id` and `RawCounts` FAIL. -/
theorem negControl_mixedWidth_sameTag_collision :
    let m4 : List Fp3Model := [1, 77, 5, 0]
    let m6 : List Fp3Model := [1, 77, 5, 0, 0, 0]
    let S : List (ℤ × List Fp3Model) := [(1, m4)]
    let T : List (Fp3Model × List Fp3Model) := [(-1, m6)]
    tag0 m4 = tag0 m6 ∧
    tag01 m4 = tag01 m6 ∧
    trimZeros m4 = trimZeros m6 ∧
    TableBalanceBy trimZeros S T ∧
    ¬ TableBalanceBy id S T ∧
    ¬ RawCounts S T := by
  intro m4 m6 S T
  have htrim : trimZeros m4 = trimZeros m6 := by
    have h5 : (5 : Fp3Model) ≠ 0 := by
      intro h
      have h' : ((5 : ℕ) : Fp3Model) = ((0 : ℕ) : Fp3Model) := by simpa using h
      have h50 : (5 : ℕ) = 0 :=
        Fp3Model.natCast_inj_le (N := 5) (by decide : 5 < Goldilocks.order)
          5 0 le_rfl (Nat.zero_le 5) h'
      omega
    simp [m4, m6, trimZeros, h5]
  have hne : m4 ≠ m6 := by
    intro h
    have hl := congrArg List.length h
    simp [m4, m6] at hl
  have hbalTrim : TableBalanceBy trimZeros S T := by
    classical
    refine ⟨fun m hm => ?_, fun m => ?_⟩
    · by_cases hEq : trimZeros m4 = m
      · exact ⟨(-1, m6), List.mem_cons_self, htrim.symm.trans hEq⟩
      · exfalso
        apply hm
        simp [netBy, S, hEq]
    · by_cases hEq : trimZeros m4 = m
      · have hEq6 : trimZeros m6 = m := htrim.symm.trans hEq
        simp [netBy, S, T, hEq, hEq6]
      · have hEq6 : trimZeros m6 ≠ m := fun h => hEq (htrim.trans h)
        simp [netBy, S, T, hEq, hEq6]
  have hnotId : ¬ TableBalanceBy id S T := by
    classical
    intro hid
    have hnet : netBy id S m4 ≠ 0 := by
      simp [netBy, S]
    obtain ⟨t, ht, htm⟩ := hid.mem m4 hnet
    simp only [T, List.mem_singleton] at ht
    subst ht
    exact hne htm.symm
  refine ⟨rfl, rfl, htrim, hbalTrim, hnotId, fun hraw => hnotId hraw.1⟩

/-- Minimal 1-circuit system modeling the exact structure of `ixvm-c` and
`aggregation-c`: every static-prefix lookup has a unique `(tag0, tag1) -> width`
mapping (`prefixChansOk 2 = true`), yet one grouped dynamic lookup of a wider
arity (`dynamicLookups 2 = 1`) enables trailing-zero collisions on the static
channel. -/
private def mixedDynamicCircuit : Circuit Goldilocks where
  graph :=
    { nodes := #[
        Node.const (Goldilocks.ofNat 1),   -- 0: tag0 = 1
        Node.const (Goldilocks.ofNat 77),  -- 1: tag1 = 77
        Node.const (Goldilocks.ofNat 0),   -- 2: constant 0 (padding)
        Node.var ⟨.main, false, 0⟩,        -- 3: dynamic word 0
        Node.var ⟨.main, false, 1⟩,        -- 4: dynamic word 1
        Node.var ⟨.main, false, 2⟩,        -- 5: dynamic word 2
        Node.var ⟨.main, false, 3⟩         -- 6: dynamic word 3
      ]
      zeros := #[]
      lookups := #[
        -- Static 2-prefix `(1, 77)`, width 4:
        { multiplicity := 0, args := #[0, 1, 3, 4] },
        -- Grouped dynamic lookup `(*, *, *, *, 0, 0)`, width 6:
        { multiplicity := 0, args := #[3, 4, 5, 6, 2, 2] }
      ] }
  mainWidth := 4
  preprocessedWidth := 0
  preprocessedHeight := 0
  stage2Width := 0
  lookupGroupSize := 1
  constraintCount := 0
  maxConstraintDegree := 2

private def mixedDynamicSystem : System Goldilocks Digest where
  circuits := #[mixedDynamicCircuit]
  preprocessedCommit := none
  preprocessedIndices := #[none]
  fri := FriParams.compact400KBBalanced
  maxLogDegree := 23

/-- A message `m` matches a lookup signature `σ` through `ι`: it has length
`σ.size` and equals `ι c` at every constant position `some c` of `σ`. -/
def MatchesLookupSig (ι : Goldilocks → Fp3Model) (σ : Array (Option Goldilocks))
    (m : List Fp3Model) : Prop :=
  m.length = σ.size ∧ ∀ (i : ℕ) (c : Goldilocks), σ[i]? = some (some c) → m[i]? = some (ι c)

/-- **Negative control 2 (`prefixChansOk 2 = true` is insufficient when
`dynamicLookups 2 > 0`).**
Just like `ixvm-c` (`337` static channels, `5,166` dynamic lookups) and
`aggregation-c` (`187` static channels, `1,464` dynamic lookups),
`mixedDynamicSystem` passes `prefixChansOk 2`, has `dynamicLookups 2 = 1`, is
rejected by `keyPrefixArityOk 2`, and admits a trailing-zero collision between
its static width-4 lookup and its grouped width-6 dynamic lookup. -/
theorem negControl_prefixChansOk2_dynamicLookup_collision :
    prefixChansOk 2 mixedDynamicSystem = true ∧
    dynamicLookups 2 mixedDynamicSystem = 1 ∧
    keyPrefixArityOk 2 mixedDynamicSystem = false ∧
    ∃ (m4 m6 : List Fp3Model),
      MatchesLookupSig starkModel.base.toModel
        (lookupSig mixedDynamicCircuit.graph.nodes mixedDynamicCircuit.graph.lookups[0]) m4 ∧
      MatchesLookupSig starkModel.base.toModel
        (lookupSig mixedDynamicCircuit.graph.nodes mixedDynamicCircuit.graph.lookups[1]) m6 ∧
      tag01 m4 = tag01 m6 ∧
      TableBalanceBy trimZeros [(1, m4)] [((-1 : Fp3Model), m6)] ∧
      ¬ TableBalanceBy id [(1, m4)] [((-1 : Fp3Model), m6)] := by
  have hp2 : prefixChansOk 2 mixedDynamicSystem = true := by decide
  have hdyn : dynamicLookups 2 mixedDynamicSystem = 1 := by decide
  have hrej : keyPrefixArityOk 2 mixedDynamicSystem = false := by
    simp [keyPrefixArityOk, systemPrefixArityOk, mixedDynamicSystem, mixedDynamicCircuit,
      lookupPrefixArityOk, lookupPrefix, constAt]
  have toModel_ofNat (n : ℕ) (hval : (Goldilocks.ofNat n).val.toNat = n) :
      starkModel.base.toModel (Goldilocks.ofNat n) = (n : Fp3Model) := by
    change Fp3Model.embedHom (Goldilocks.toZMod (Goldilocks.ofNat n)) = (n : Fp3Model)
    simp [Goldilocks.toZMod, hval]
  refine ⟨hp2, hdyn, hrej, [1, 77, 5, 0], [1, 77, 5, 0, 0, 0], ?_, ?_, ?_⟩
  · refine ⟨by simp [mixedDynamicCircuit, lookupSig], fun i c hc => ?_⟩
    rcases i with _ | _ | _ | _ | i
    · simp [mixedDynamicCircuit, lookupSig] at hc
      subst hc
      exact congrArg some (by simpa using (toModel_ofNat 1 (by decide)).symm)
    · simp [mixedDynamicCircuit, lookupSig] at hc
      subst hc
      exact congrArg some (by simpa using (toModel_ofNat 77 (by decide)).symm)
    · simp [mixedDynamicCircuit, lookupSig] at hc
    · simp [mixedDynamicCircuit, lookupSig] at hc
    · simp [mixedDynamicCircuit, lookupSig] at hc
  · refine ⟨by simp [mixedDynamicCircuit, lookupSig], fun i c hc => ?_⟩
    rcases i with _ | _ | _ | _ | _ | _ | i
    · simp [mixedDynamicCircuit, lookupSig] at hc
    · simp [mixedDynamicCircuit, lookupSig] at hc
    · simp [mixedDynamicCircuit, lookupSig] at hc
    · simp [mixedDynamicCircuit, lookupSig] at hc
    · simp [mixedDynamicCircuit, lookupSig] at hc
      subst hc
      exact congrArg some (by simpa using (toModel_ofNat 0 (by decide)).symm)
    · simp [mixedDynamicCircuit, lookupSig] at hc
      subst hc
      exact congrArg some (by simpa using (toModel_ofNat 0 (by decide)).symm)
    · simp [mixedDynamicCircuit, lookupSig] at hc
  · obtain ⟨_, htag01, _, hbal, hnotId, _⟩ := negControl_mixedWidth_sameTag_collision
    exact ⟨htag01, hbal, hnotId⟩

/-! ## 5. Axiom Checks -/

/-- info: 'Ix.Cert.Security.getD_trimZeros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Security.getD_trimZeros

/-- info: 'Ix.Cert.Security.tag0_trimZeros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Security.tag0_trimZeros

/-- info: 'Ix.Cert.Security.tag01_trimZeros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Security.tag01_trimZeros

/-- info: 'Ix.Cert.Security.prefixTag_trimZeros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Security.prefixTag_trimZeros

/-- info: 'Ix.Cert.Security.prefixTag_eq_take_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Security.prefixTag_eq_take_of_le

/-- info: 'Ix.Cert.Security.filterTag_tableBalance_trimZeros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Security.filterTag_tableBalance_trimZeros

/-- info: 'Ix.Cert.Security.tableBalance_id_of_tagLength' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Security.tableBalance_id_of_tagLength

/-- info: 'Ix.Cert.Security.rawCounts_of_tagLength' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Security.rawCounts_of_tagLength

/-- info: 'Ix.Cert.Security.tableBalance_id_of_tagArity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Security.tableBalance_id_of_tagArity

/-- info: 'Ix.Cert.Security.rawCounts_of_tagArity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Security.rawCounts_of_tagArity

/-- info: 'Ix.Cert.Security.prefixArity_tableBalance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Security.prefixArity_tableBalance

/-- info: 'Ix.Cert.Security.prefixArity_rawCounts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Security.prefixArity_rawCounts

/-- info: 'Ix.Cert.Security.guardedPerChannel_of_trimmed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Security.guardedPerChannel_of_trimmed

/-- info: 'Ix.Cert.Security.guardedPerChannel_implies_guardedArity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Security.guardedPerChannel_implies_guardedArity

/-- info: 'Ix.Cert.Security.guardedPerChannel_soundness_133' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Security.guardedPerChannel_soundness_133

/-- info: 'Ix.Cert.Security.publicPrefixArityOk_of_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Security.publicPrefixArityOk_of_accepts

/-- info: 'Ix.Cert.Security.posControl_prefixArity2_beats_systemArityOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Security.posControl_prefixArity2_beats_systemArityOk

/-- info: 'Ix.Cert.Security.negControl_mixedWidth_sameTag_collision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Security.negControl_mixedWidth_sameTag_collision

/-- info: 'Ix.Cert.Security.negControl_prefixChansOk2_dynamicLookup_collision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Security.negControl_prefixChansOk2_dynamicLookup_collision

end Ix.Cert.Security

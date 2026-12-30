import IxCCAiur.Compression.RowBudgetSpec
import IxCCAiur.Compression.WireBridge.Canonical
import IxCCAiur.Compression.WireBridge.Key

/-! # The row budgets of the two verifiers (`WireBridge.RowBudget`)

The pinned profile of a key checks the row budgets of a batch on its preamble
(`Admissible.rowBudgetOk` in `Profile.pinnedPreambleChecks`): every log trace height is at most
the system's largest, and two weighted sums of the trace heights of the pairs (shard, active
circuit), with weight `1` and with the circuit's number of lookups (`Admissible.preambleRows`), are
within the budgets of the key's bounds. The mirror checks the same sums (`rowBudgetOk`, over
`batchBudgetRows`) and the heights (`heightsFit` in `pcsFriVerify`).

* `shardBudgetRows_eq_TS`: the mirror's sums of one header are CertiFRI's sums over the active
  positions of the header (`TS`), when the header has one activation bit per circuit and one
  height per active circuit, as `shardRowsCheck` checks.
* `batchBudgetRows_eq_preambleRows`: the same over all headers, for headers related by
  `HeaderRel` (`WireBridge.Batch`) and a key related by `SysKeyRel` (`WireBridge.Key`).
* `messageLenMax_eq_lenBound`: the longest message of the two keys agrees, so the constants of
  `RowBudgetSpec.rowBudgetOk_iff_circuitBudgetOk` are CertiFRI's.
* `rowBudgetOk_bridge`: the mirror's acceptance of the budgets and heights is CertiFRI's
  `Admissible.rowBudgetOk` at the bounds of the key's Aiur profile, for a key that passes
  `keyAdmissionOk`.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

/-! ## Sums over the active positions -/

/-- The active positions of a bitmap, as `Stark.activeIndices` computes them on an array. -/
def activeL (bs : List Bool) : List Nat := (List.range bs.length).filter fun i => bs.getD i false

theorem activeIndices_eq_activeL (a : Array Bool) : Stark.activeIndices a = activeL a.toList := by
  simp only [Stark.activeIndices, activeL, Array.length_toList, Array.getD_eq_getD_getElem?,
    List.getD_eq_getElem?_getD, Array.getElem?_toList]

theorem activeL_cons (b : Bool) (bs : List Bool) :
    activeL (b :: bs) = (if b then [0] else []) ++ (activeL bs).map (· + 1) := by
  unfold activeL
  rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map]
  cases b <;> simp [Function.comp_def]

/-- A sum over the active positions of `bs`: `g ci pos` for the circuit `ci` at active position
`pos`. -/
def TS (bs : List Bool) (g : Nat → Nat → Nat) : Nat :=
  ((activeL bs).zipIdx.map fun p => g p.1 p.2).sum

theorem TS_nil (g : Nat → Nat → Nat) : TS [] g = 0 := rfl

theorem sum_map_zipIdx_succ (l : List Nat) (n : Nat) (g : Nat → Nat → Nat) :
    ((l.zipIdx (n + 1)).map fun p => g p.1 p.2).sum =
      ((l.zipIdx n).map fun p => g p.1 (p.2 + 1)).sum := by
  rw [List.zipIdx_succ, List.map_map]
  rfl

theorem sum_map_zipIdx_map_succ (l : List Nat) (n : Nat) (g : Nat → Nat → Nat) :
    (((l.map (· + 1)).zipIdx n).map fun p => g p.1 p.2).sum =
      ((l.zipIdx n).map fun p => g (p.1 + 1) p.2).sum := by
  rw [List.zipIdx_map, List.map_map]
  rfl

theorem TS_cons (b : Bool) (bs : List Bool) (g : Nat → Nat → Nat) :
    TS (b :: bs) g =
      if b then g 0 0 + TS bs (fun ci pos => g (ci + 1) (pos + 1))
      else TS bs (fun ci pos => g (ci + 1) pos) := by
  unfold TS
  rw [activeL_cons]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
    exact sum_map_zipIdx_map_succ _ 0 g
  · simp only [↓reduceIte, List.cons_append, List.nil_append, List.zipIdx_cons, List.map_cons,
      List.sum_cons]
    congr 1
    exact (sum_map_zipIdx_map_succ _ 1 g).trans
      (sum_map_zipIdx_succ (activeL bs) 0 (fun ci pos => g (ci + 1) pos))

/-! ## One header -/

theorem sysLookupListLen_eq_length :
    ∀ l : SysLookupList, sysLookupListLen l = (sysLookupListToList l).length
  | .nil => rfl
  | .cons _ rest => by
    simp only [sysLookupListLen, sysLookupListToList, List.length_cons,
      sysLookupListLen_eq_length rest]
    omega

theorem lookups_size_of_circuitRel {m : StarkWire.SysCircuit} {c : KeyCircuit}
    (h : CircuitRel m c) : sysLookupListLen m.lookups = c.graph.lookups.size := by
  rw [sysLookupListLen_eq_length, h.2.2.2.2.2.2.2.2.1.length_eq, Array.length_toList]

/-- **The mirror's sums of one header are CertiFRI's**: under one activation bit per circuit and
one log height per active circuit (`shardRowsCheck`), `shardBudgetRows` is the sum over the active
positions of `2 ^ ld` and of `2 ^ ld` times the circuit's number of lookups. -/
theorem shardBudgetRows_eq_TS :
    ∀ (cs : SysCircuitList) (kcs : List KeyCircuit) (act : NatList) (bs : List Bool)
      (lds : NatList),
      LRel CircuitRel (sysCircuitListToList cs) kcs →
      LRel BitRel (natListToList act) bs →
      (shardRowsCheck (circuitRowWeights cs) act lds).fst = 1 →
      shardBudgetRows cs act lds =
        { fst := TS bs fun _ pos => 2 ^ (natListToList lds).getD pos 0
          snd := TS bs fun ci pos =>
            2 ^ (natListToList lds).getD pos 0 * (kcs.getD ci default).graph.lookups.size }
  | .nil, kcs, act, bs, lds, hc, hb, hs => by
    cases kcs with
    | cons _ _ => exact absurd hc id
    | nil =>
      cases act with
      | cons _ _ => simp [circuitRowWeights, shardRowsCheck] at hs
      | nil =>
        cases bs with
        | cons _ _ => exact absurd hb id
        | nil => simp [shardBudgetRows, TS_nil]
  | .cons c rest, kcs, act, bs, lds, hc, hb, hs => by
    cases kcs with
    | nil => exact absurd hc id
    | cons kc kcs =>
    obtain ⟨hck, hcr⟩ := hc
    cases act with
    | nil => simp [circuitRowWeights, shardRowsCheck] at hs
    | cons a arest =>
    cases bs with
    | nil => exact absurd hb id
    | cons b brest =>
    obtain ⟨hab, hbr⟩ := hb
    cases b with
    | false =>
      have h00 : ((0 : Nat) != 0 && (0 : Nat) != 1) = false := rfl
      have e0 : ((0 : Nat) == 0) = true := rfl
      have ha : a = 0 := by simpa [BitRel] using hab
      subst ha
      have hs' : (shardRowsCheck (circuitRowWeights rest) arest lds).fst = 1 := by
        simpa only [circuitRowWeights, shardRowsCheck, h00, e0, Bool.false_eq_true, ↓reduceIte]
          using hs
      rw [TS_cons, TS_cons]
      simp only [shardBudgetRows, e0, Bool.false_eq_true, ↓reduceIte,
        shardBudgetRows_eq_TS rest kcs arest brest lds hcr hbr hs', List.getD_cons_succ]
    | true =>
      have ha : a = 1 := by simpa [BitRel] using hab
      subst ha
      cases lds with
      | nil => simp [circuitRowWeights, shardRowsCheck] at hs
      | cons ld lrest =>
      have h10 : ((1 : Nat) != 0 && (1 : Nat) != 1) = false := rfl
      have e1 : ((1 : Nat) == 0) = false := rfl
      simp only [circuitRowWeights, shardRowsCheck, h10, e1, Bool.false_eq_true, ↓reduceIte] at hs
      by_cases hld : ld > 32
      · simp [hld] at hs
      · simp only [hld, ↓reduceIte] at hs
        rw [TS_cons, TS_cons]
        have ih := shardBudgetRows_eq_TS rest kcs arest brest lrest hcr hbr hs
        simp only [shardBudgetRows, e1, Bool.false_eq_true, ↓reduceIte, ih, pow2NatExact_eq,
          budgetLookupLenAux_eq, Nat.add_zero, natListToList, List.getD_cons_zero,
          List.getD_cons_succ, lookups_size_of_circuitRel hck]

/-! ## The key's system -/

theorem pinnedSystem_circuits {k : Key} {S : Stark.System Goldilocks Digest}
    (h : k.toPinnedSystem = some S) : S.circuits = k.circuits.map KeyCircuit.toCircuit := by
  unfold Key.toPinnedSystem Key.buildSystem at h
  split at h
  · split at h
    · exact absurd h (by simp)
    · obtain ⟨commit, -, rfl⟩ := Option.map_eq_some_iff.mp h
      rfl
  · exact absurd h (by simp)

theorem pinnedSystem_maxLogDegree {k : Key} {S : Stark.System Goldilocks Digest}
    (h : k.toPinnedSystem = some S) : S.maxLogDegree = 32 - k.params.logBlowup := by
  unfold Key.toPinnedSystem Key.buildSystem at h
  split at h
  · split at h
    · exact absurd h (by simp)
    · obtain ⟨commit, -, rfl⟩ := Option.map_eq_some_iff.mp h
      rfl
  · exact absurd h (by simp)

theorem array_getD_toList {α : Type} (a : Array α) (i : Nat) (d : α) :
    a.getD i d = a.toList.getD i d := by
  simp only [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, Array.getElem?_toList]

theorem circuits_lookups_getD {k : Key} {S : Stark.System Goldilocks Digest}
    (h : k.toPinnedSystem = some S) (ci : Nat) :
    (S.circuits.getD ci default).graph.lookups.size =
      (k.circuits.toList.getD ci default).graph.lookups.size := by
  rw [pinnedSystem_circuits h]
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map, List.getD_eq_getElem?_getD,
    Array.getElem?_toList]
  cases k.circuits[ci]? with
  | none => rfl
  | some c => rfl

/-- `headerRows` of a header with the weights `1` and the number of lookups, as `TS`. -/
theorem headerRows_eq_TS {k : Key} {S : Stark.System Goldilocks Digest}
    (hS : k.toPinnedSystem = some S) (h : Stark.ShardHeader Goldilocks Digest) :
    Stark.Admissible.headerRows (fun _ => 1) S h =
        TS h.active.toList (fun _ pos => 2 ^ h.logDegrees.toList.getD pos 0) ∧
      Stark.Admissible.headerRows (fun c => c.graph.lookups.size) S h =
        TS h.active.toList (fun ci pos =>
          2 ^ h.logDegrees.toList.getD pos 0 * (k.circuits.toList.getD ci default).graph.lookups.size) := by
  refine ⟨?_, ?_⟩
  · unfold Stark.Admissible.headerRows TS
    rw [activeIndices_eq_activeL]
    congr 1
    refine List.map_congr_left fun p _ => ?_
    dsimp only
    rw [Nat.mul_one, array_getD_toList]
  · unfold Stark.Admissible.headerRows TS
    rw [activeIndices_eq_activeL]
    congr 1
    refine List.map_congr_left fun p _ => ?_
    dsimp only
    rw [circuits_lookups_getD hS, array_getD_toList]

theorem lrel_eq_iff {α : Type} : ∀ {as bs : List α}, LRel Eq as bs → as = bs
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨h, hr⟩ => by rw [h, lrel_eq_iff hr]

/-! ## All headers -/

/-- `batchRowsOk` accepts only headers each of which `shardRowsCheck` accepts. -/
theorem batchRowsOk_shards (ws : NatList) :
    ∀ (headers : ShardHeaderList) (acc : Nat), batchRowsOk ws headers acc = 1 →
      ∀ h ∈ shardHeaderListToList headers, (shardRowsCheck ws h.active h.logDegrees).fst = 1
  | .nil, _, _, _, hm => by cases hm
  | .cons h rest, acc, hok, x, hx => by
    simp only [batchRowsOk] at hok
    split at hok
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      simp only [shardHeaderListToList, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hc.1
      · exact batchRowsOk_shards ws rest _ hok x hx
    · cases hok

/-- **The mirror's row sums of a batch are CertiFRI's `preambleRows`.** -/
theorem batchBudgetRows_eq_preambleRows {m : SysKey} {k : Key} {S : Stark.System Goldilocks Digest}
    (hrel : SysKeyRel m k) (hS : k.toPinnedSystem = some S) :
    ∀ (mh : ShardHeaderList) (hs : List (Stark.ShardHeader Goldilocks Digest)),
      LRel HeaderRel (shardHeaderListToList mh) hs →
      (∀ h ∈ shardHeaderListToList mh,
        (shardRowsCheck (circuitRowWeights m.circuits) h.active h.logDegrees).fst = 1) →
      batchBudgetRows m.circuits mh =
        { fst := (hs.map (Stark.Admissible.headerRows (fun _ => 1) S)).sum
          snd := (hs.map (Stark.Admissible.headerRows (fun c => c.graph.lookups.size) S)).sum }
  | .nil, [], _, _ => by simp [batchBudgetRows]
  | .nil, _ :: _, hr, _ => absurd hr id
  | .cons _ _, [], hr, _ => absurd hr id
  | .cons mh mrest, h :: hrest, ⟨hh, hr⟩, hshape => by
    have hs1 := hshape mh (by simp [shardHeaderListToList])
    have hrestShape : ∀ x ∈ shardHeaderListToList mrest,
        (shardRowsCheck (circuitRowWeights m.circuits) x.active x.logDegrees).fst = 1 :=
      fun x hx => hshape x (by simp [shardHeaderListToList, hx])
    have hlds : natListToList mh.logDegrees = h.logDegrees.toList := lrel_eq_iff hh.2.2.1
    have hsh := shardBudgetRows_eq_TS m.circuits k.circuits.toList mh.active h.active.toList
      mh.logDegrees hrel.2.1 hh.1 hs1
    have ih := batchBudgetRows_eq_preambleRows hrel hS mrest hrest hr hrestShape
    obtain ⟨h1, h2⟩ := headerRows_eq_TS hS h
    simp only [batchBudgetRows, hsh, ih, List.map_cons, List.sum_cons, h1, h2, hlds]

/-! ## The longest message -/

theorem lookupArgsMax_eq :
    ∀ (lks : SysLookupList) (ls : List Stark.Lookup) (acc : Nat), LRel LookupRel (sysLookupListToList lks) ls →
      lookupArgsMax lks acc = ls.foldl (fun a l => max a l.args.size) acc
  | .nil, [], _, _ => rfl
  | .nil, _ :: _, _, hr => absurd hr id
  | .cons _ _, [], _, hr => absurd hr id
  | .cons lk rest, l :: ls, acc, ⟨hl, hr⟩ => by
    have hlen : natListLen lk.args = l.args.size := by
      rw [← Array.length_toList, ← hl.2]
      clear hl hr
      induction lk.args with
      | nil => rfl
      | cons _ _ ih => simp only [natListLen, natListToList, List.length_cons, ih]; omega
    simp only [lookupArgsMax, List.foldl_cons, budgetNatListLenAux_eq, Nat.add_zero, hlen]
    rw [lookupArgsMax_eq rest ls _ hr]
    congr 1
    split <;> omega

theorem messageLenMax_eq :
    ∀ (cs : SysCircuitList) (kcs : List KeyCircuit) (acc : Nat), LRel CircuitRel (sysCircuitListToList cs) kcs →
      messageLenMax cs acc =
        kcs.foldl (fun m c => c.graph.lookups.foldl (fun m l => max m l.args.size) m) acc
  | .nil, [], _, _ => rfl
  | .nil, _ :: _, _, hr => absurd hr id
  | .cons _ _, [], _, hr => absurd hr id
  | .cons c rest, kc :: kcs, acc, ⟨hc, hr⟩ => by
    simp only [messageLenMax, List.foldl_cons]
    rw [lookupArgsMax_eq c.lookups kc.graph.lookups.toList acc hc.2.2.2.2.2.2.2.2.1,
      ← Array.foldl_toList]
    exact messageLenMax_eq rest kcs _ hr

theorem foldl_max_eq {α : Type} (f : α → Nat) :
    ∀ (l : List α) (acc : Nat), l.foldl (fun a x => max a (f x)) acc =
      max acc (l.foldr (fun x a => max (f x) a) 0)
  | [], acc => by simp
  | x :: xs, acc => by
    simp only [List.foldl_cons, List.foldr_cons]
    rw [foldl_max_eq f xs]
    omega

theorem lookupsFold_eq (kcs : List KeyCircuit) (acc : Nat) :
    kcs.foldl (fun m c => c.graph.lookups.foldl (fun m l => max m l.args.size) m) acc =
      max acc ((kcs.map fun c => (c.graph.lookups.toList.map fun l => l.args.size).foldr max 0).foldr
        max 0) := by
  induction kcs generalizing acc with
  | nil => simp
  | cons c cs ih =>
    simp only [List.foldl_cons, List.map_cons, List.foldr_cons]
    rw [ih, ← Array.foldl_toList, foldl_max_eq (fun l : Stark.Lookup => l.args.size)]
    have : (c.graph.lookups.toList.map fun l => l.args.size).foldr max 0 =
        c.graph.lookups.toList.foldr (fun x a => max x.args.size a) 0 := by
      rw [List.foldr_map]
    rw [this]
    omega

/-- **The longest message of the two keys agrees**: the mirror's `messageLenMax` from `3` is
CertiFRI's `lenBound` at the Aiur size bounds. -/
theorem messageLenMax_eq_lenBound {m : SysKey} {k : Key} {S : Stark.System Goldilocks Digest}
    (hrel : SysKeyRel m k) (hS : k.toPinnedSystem = some S) :
    Stark.Admissible.lenBound S (Ix.Cert.MultiStark.Pinned.aiurSizeBounds k) =
      messageLenMax m.circuits 3 := by
  rw [messageLenMax_eq m.circuits k.circuits.toList 3 hrel.2.1, lookupsFold_eq]
  simp only [Stark.Admissible.lenBound, Ix.Cert.MultiStark.Pinned.aiurSizeBounds,
    Ix.Cert.MultiStark.Pinned.maxLookupLen, pinnedSystem_circuits hS, Array.toList_map,
    List.map_map]
  rw [← Array.foldl_toList, lookupsFold_eq]
  simp only [Function.comp_def, KeyCircuit.toCircuit]
  omega

/-! ## The bridge -/

theorem lrel_mem {α β : Type} {R : α → β → Prop} :
    ∀ {as : List α} {bs : List β}, LRel R as bs → ∀ {b : β}, b ∈ bs → ∃ a ∈ as, R a b
  | [], [], _, _, hb => by cases hb
  | a :: as, b' :: bs, ⟨hr, hrs⟩, b, hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨a, List.mem_cons_self, hr⟩
    · obtain ⟨a', ha', hr'⟩ := lrel_mem hrs hb
      exact ⟨a', List.mem_cons_of_mem _ ha', hr'⟩

theorem natInList_of_mem : ∀ {l : NatList} {x : Nat}, x ∈ natListToList l → natInList l x = 1
  | .nil, _, hx => by cases hx
  | .cons y rest, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact natInList_cons.mpr (Or.inl rfl)
    · exact natInList_cons.mpr (Or.inr (natInList_of_mem hx))

/-- **The row budgets**: for a key related to CertiFRI's key `k` (with system `S` that passes
`keyAdmissionOk`) under pinning, and headers related to CertiFRI's preamble `pre`, the mirror's
checks (`batchRowsOk`'s header shapes, `rowBudgetOk`, and every log height within
`32 - logBlowup`) give CertiFRI's `Admissible.rowBudgetOk` at the bounds of the key's profile. -/
theorem rowBudgetOk_bridge {m : SysKey} {k : Key} {S : Stark.System Goldilocks Digest}
    {mh : ShardHeaderList} {pre : Stark.BatchPreamble Goldilocks Digest}
    (hrel : SysKeyRel m k) (hS : k.toPinnedSystem = some S)
    (hB : Ix.Cert.MultiStark.Pinned.pinnedBuild k = some S)
    (hadm : Ix.Cert.MultiStark.Pinned.keyAdmissionOk k = true) (hpin : m.params.pinning = 1)
    (hH : LRel HeaderRel (shardHeaderListToList mh) pre.headers.toList)
    (hrows : batchRowsOk (circuitRowWeights m.circuits) mh 0 = 1)
    (hbud : rowBudgetOk m mh = 1)
    (hlog : ∀ h ∈ shardHeaderListToList mh, ∀ ld, natInList h.logDegrees ld = 1 →
      ld + m.params.logBlowup ≤ 32) :
    Stark.Admissible.rowBudgetOk S (Ix.Cert.MultiStark.Pinned.aiurProfile k).bounds pre = true := by
  have hsum := batchBudgetRows_eq_preambleRows hrel hS mh pre.headers.toList hH
    (batchRowsOk_shards _ mh 0 hrows)
  have hc := RowBudgetSpec.rowBudgetOk_implies_circuitBudgetOk m mh hpin k S
    (messageLenMax_eq_lenBound hrel hS) hbud
  rw [hsum] at hc
  have hb := (Ix.Cert.MultiStark.Pinned.circuitBudgetOk_iff_rowBudget hB hadm pre).mp hc
  simp only [Stark.Admissible.rowBudgetOk, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨?_, hb.1⟩, hb.2⟩
  simp only [Stark.Admissible.logDegreesOk, Array.all_eq_true', decide_eq_true_eq]
  intro h hmem ld hld
  rw [pinnedSystem_maxLogDegree hS, ← hrel.1.1]
  obtain ⟨mh', hmem', hhr⟩ := lrel_mem hH (Array.mem_toList_iff.mpr hmem)
  have hlds : natListToList mh'.logDegrees = h.logDegrees.toList := lrel_eq_iff hhr.2.2.1
  have := hlog mh' hmem' ld (natInList_of_mem (by rw [hlds]; exact Array.mem_toList_iff.mpr hld))
  omega

/-! ## The mirror's checks on an accepted batch -/

theorem batchRowsOk_zero_or_one (ws : NatList) :
    ∀ (headers : ShardHeaderList) (acc : Nat),
      batchRowsOk ws headers acc = 0 ∨ batchRowsOk ws headers acc = 1
  | .nil, _ => Or.inr rfl
  | .cons _ rest, _ => by
    simp only [batchRowsOk]
    split
    · exact batchRowsOk_zero_or_one ws rest _
    · exact Or.inl rfl

private theorem ite_zero_or_one {c : Prop} [Decidable c] {a b : Nat}
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) : (if c then a else b) = 0 ∨ (if c then a else b) = 1 := by
  split <;> assumption

theorem rowBudgetOk_zero_or_one (sys : SysKey) (headers : ShardHeaderList) :
    rowBudgetOk sys headers = 0 ∨ rowBudgetOk sys headers = 1 := by
  unfold rowBudgetOk rowBudgetOkWithFloor
  dsimp only
  repeat (first | apply ite_zero_or_one | exact Or.inl rfl | exact Or.inr rfl)

/-- A property of every header whose shard `verifyShardWithFloor 1` accepts holds of every
header of an accepted run of `verifyShardsWithFloor 1`. -/
theorem verifyShardsWithFloor_headers {sys : SysKey} (P : StarkWire.ShardHeader → Prop)
    (hP : ∀ (h : StarkWire.ShardHeader) (shard : Nat) (p : StarkWire.ShardProof) (input : ByteList)
      (lch fch z0 : ExtGl) (pins : ExtGlListList),
      (verifyShardWithFloor 1 sys h shard p input lch fch z0 pins).ok = 1 → P h) :
    ∀ (headers : ShardHeaderList) (proofs : ShardProofList) (pinned : OpenedRound) (shard : Nat)
      (input : ByteList) (lch fch z0 acc : ExtGl),
      (verifyShardsWithFloor 1 sys headers proofs pinned shard input lch fch z0 acc).ok ≠ 0 →
      ∀ h ∈ shardHeaderListToList headers, P h
  | .nil, _, _, _, _, _, _, _, _, _ => fun _ h => by cases h
  | .cons _ _, .nil, _, _, _, _, _, _, _, hok => by simp [verifyShardsWithFloor] at hok
  | .cons h hrest, .cons p prest, pinned, shard, input, lch, fch, z0, acc, hok => by
    unfold verifyShardsWithFloor at hok
    dsimp only at hok
    by_cases hr0 : (verifyShardWithFloor 1 sys h shard p input lch fch z0 (nextPins pinned)).ok = 0
    · simp [hr0] at hok
    have hr1 := (verifyShardWithFloor_ok_zero_or_one 1 sys h shard p input lch fch z0
      (nextPins pinned)).resolve_left hr0
    rw [ite_eq_right (by rw [beq_iff_eq]; exact hr0)] at hok
    intro x hx
    simp only [shardHeaderListToList, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hP _ _ _ _ _ _ _ _ hr1
    · exact verifyShardsWithFloor_headers P hP hrest prest _ _ _ _ _ _ _ hok x hx

/-- Every log height of a header whose shard is accepted is within `32 - logBlowup`. -/
theorem verifyShard_logDegrees {sys : SysKey} {h : StarkWire.ShardHeader} {shard : Nat}
    {p : StarkWire.ShardProof} {input : ByteList} {lch fch z0 : ExtGl} {pins : ExtGlListList}
    (hok : (verifyShardWithFloor 1 sys h shard p input lch fch z0 pins).ok = 1) :
    ∀ ld, natInList h.logDegrees ld = 1 → ld + sys.params.logBlowup ≤ 32 := by
  have hsa := verifyShard_core_sound (sys := sys) (header := h) (shard := shard) (proof := p)
    (input := input) (lch := lch) (fch := fch) (z0 := z0) (pins := pins) hok
  have hpcs := hsa.pcs_accepted
  intro ld hld
  rw [hsa.logDegrees_match] at hld
  have h1 := hpcs.heights_fit ld hld
  have h2 := hpcs.logGmax_le_32
  omega

/-- **The row checks of an accepted batch**: `batchRowsOk` and `rowBudgetOk` accept its headers,
and every log height of every header is within `32 - logBlowup`. -/
theorem verifyBatch_rowChecks {sys : SysKey} {batch : StarkWire.BatchProof}
    (hok : (verifyBatchWithFloor 1 sys batch).ok ≠ 0) :
    batchRowsOk (circuitRowWeights sys.circuits) batch.headers 0 = 1 ∧
      rowBudgetOk sys batch.headers = 1 ∧
      ∀ h ∈ shardHeaderListToList batch.headers, ∀ ld, natInList h.logDegrees ld = 1 →
        ld + sys.params.logBlowup ≤ 32 := by
  refine ⟨?_, ?_, ?_⟩
  · refine (batchRowsOk_zero_or_one _ _ _).resolve_left fun h0 => hok ?_
    simp [verifyBatchWithFloor, h0]
  · refine (rowBudgetOk_zero_or_one _ _).resolve_left fun h0 => hok ?_
    change rowBudgetOkWithFloor 1 sys batch.headers = 0 at h0
    simp [verifyBatchWithFloor, h0]
  · by_contra hC
    have hz : ∀ (input : ByteList) (lch fch z0 acc : ExtGl),
        (verifyShardsWithFloor 1 sys batch.headers batch.proofs batch.pinned 0 input lch fch z0
          acc).ok = 0 := fun input lch fch z0 acc =>
      (verifyShardsWithFloor_ok_zero_or_one 1 sys _ _ _ _ _ _ _ _ _).resolve_right fun h1 =>
        hC (verifyShardsWithFloor_headers _ (fun _ _ _ _ _ _ _ _ hs => verifyShard_logDegrees hs)
          _ _ _ _ _ _ _ _ _ (by rw [h1]; decide))
    apply hok
    simp [verifyBatchWithFloor, hz]

end WireBridge

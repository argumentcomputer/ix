import Ix.Cert.MultiStark.VerifierRefinement.Basic

/-! # Endpoint 1 verifier refinement, part 3: the Fiat–Shamir transcript

The executable `v6` transcript of `Ix.Cert.MultiStark.Transcript` against CertiFRI's
`challenger3V6Batch` and the messages of `Cryptix.CertiFRI.Stark`:

* `observeShape_eq`: the shape observation equals `shapeMessage` absorbed from `v6BatchInit`.
* `batchChallenger_refines`: `batchChallenger` computes CertiFRI's batch lookup challenges
  `lookupChallenges (observeAll (v6BatchInit sys) (batchFirstMessage sys' pre'))`.
* `shardAirChallenges_refines`: the per-shard `(α, ζ)` derivation equals CertiFRI's
  `mainChallenges` after absorbing the shard index.
-/

namespace Ix.Cert.MultiStark

open Cryptix.CertiFRI Cryptix.CertiFRI.P3

section TranscriptRefinement

private abbrev Obs := Observation Goldilocks GoldilocksExt3 Digest

theorem option_bind_eq_some' {α β : Type} {o : Option α} {f : α → Option β} {b : β}
    (h : o.bind f = some b) : ∃ a, o = some a ∧ f a = some b := by
  cases o with
  | none => exact absurd h (by simp)
  | some a => exact ⟨a, rfl, h⟩

theorem observeNat_eq_chal (s : ChallengerState) (n : Nat) :
    observeNat s n = challenger3V6Batch.observe s (Cryptix.CertiFRI.Stark.observeNat (F := F) (EF := EF) (D := D) n) := by
  show s.observe3 (.base (Goldilocks.ofNat n)) = s.observe3 (.base (Cryptix.CertiFRI.fieldOfNat n))
  rw [goldilocks_fieldOfNat_eq_ofNat]

theorem chal_observeNat (s : ChallengerState) (n : Nat) :
    challenger3V6Batch.observe s (Cryptix.CertiFRI.Stark.observeNat (F := F) (EF := EF) (D := D) n) =
      observeNat s n := (observeNat_eq_chal s n).symm

theorem observeAll_nil' (s : ChallengerState) : challenger3V6Batch.observeAll s [] = s := rfl

theorem observeAll_cons' (s : ChallengerState) (o : Obs) (os : List Obs) :
    challenger3V6Batch.observeAll s (o :: os) =
      challenger3V6Batch.observeAll (challenger3V6Batch.observe s o) os := rfl

theorem observeAll_append' (s : ChallengerState) (l l' : List Obs) :
    challenger3V6Batch.observeAll s (l ++ l') =
      challenger3V6Batch.observeAll (challenger3V6Batch.observeAll s l) l' := by
  unfold Challenger.observeAll; rw [List.foldl_append]

theorem observeAll_flatMap' {α : Type} (s : ChallengerState) (l : List α) (f : α → List Obs) :
    challenger3V6Batch.observeAll s (l.flatMap f) =
      l.foldl (fun s a => challenger3V6Batch.observeAll s (f a)) s := by
  induction l generalizing s with
  | nil => rfl
  | cons a rest ih => rw [List.flatMap_cons, observeAll_append', ih]; rfl

theorem observeAll_map' {α : Type} (s : ChallengerState) (l : List α) (f : α → Obs) :
    challenger3V6Batch.observeAll s (l.map f) =
      l.foldl (fun s a => challenger3V6Batch.observe s (f a)) s := by
  unfold Challenger.observeAll; rw [List.foldl_map]

private theorem list_foldl_congr {α β : Type} (f g : β → α → β) (h : ∀ b a, f b a = g b a)
    (l : List α) (b : β) : l.foldl f b = l.foldl g b := by
  induction l generalizing b with
  | nil => rfl
  | cons a rest ih => simp only [List.foldl_cons, h, ih]

private theorem gl_ofNat_one : Goldilocks.ofNat 1 = (1 : F) := by decide
private theorem gl_ofNat_zero : Goldilocks.ofNat 0 = (0 : F) := by decide

theorem observeBit_eq (a : ChallengerState) (b : Bool) :
    observeNat a (if b then 1 else 0) =
      challenger3V6Batch.observe a (.base (if b then (1 : F) else 0)) := by
  cases b
  · show a.observe3 (.base (Goldilocks.ofNat 0)) = a.observe3 (.base 0)
    rw [gl_ofNat_zero]
  · show a.observe3 (.base (Goldilocks.ofNat 1)) = a.observe3 (.base 1)
    rw [gl_ofNat_one]

/-- `observeShape` from the `v6` initial state equals `shapeMessage` absorbed from
`v6BatchInit`. -/
theorem observeShape_eq (sys : StarkSystem) :
    observeShape (initialChallenger sys.params) sys =
      challenger3V6Batch.observeAll (v6BatchInit sys)
        (Cryptix.CertiFRI.Stark.shapeMessage sys.toCertiFri) := by
  unfold observeShape Cryptix.CertiFRI.Stark.shapeMessage
  rw [observeAll_cons', observeAll_flatMap']
  have hsz : sys.toCertiFri.circuits.size = sys.circuits.size := Array.size_map ..
  have hl : sys.toCertiFri.circuits.toList = sys.circuits.toList.map SysCircuit.toCertiFri :=
    Array.toList_map ..
  rw [hsz, hl, List.foldl_map, ← observeNat_eq_chal, ← Array.foldl_toList]
  apply list_foldl_congr
  intro acc c
  rw [observeAll_cons', observeAll_cons', observeAll_cons', observeAll_cons', observeAll_cons',
    observeAll_cons', observeAll_cons', observeAll_nil', ← observeNat_eq_chal,
    ← observeNat_eq_chal, ← observeNat_eq_chal, ← observeNat_eq_chal, ← observeNat_eq_chal,
    ← observeNat_eq_chal, ← observeNat_eq_chal]
  dsimp only [SysCircuit.toCertiFri]

theorem observeAll_natArray (s : ChallengerState) (l : Array Nat) :
    challenger3V6Batch.observeAll s (l.toList.map Cryptix.CertiFRI.Stark.observeNat) =
      l.foldl (fun a n => observeNat a n) s := by
  rw [observeAll_map', ← Array.foldl_toList]
  apply list_foldl_congr
  intro a n
  exact chal_observeNat a n

theorem observeAll_activeMessage (s : ChallengerState) (active : Array Bool) :
    challenger3V6Batch.observeAll s (Cryptix.CertiFRI.Stark.activeMessage active) =
      active.foldl (fun a b => observeNat a (if b then 1 else 0)) s := by
  unfold Cryptix.CertiFRI.Stark.activeMessage
  rw [observeAll_map', ← Array.foldl_toList]
  apply list_foldl_congr
  intro a b
  exact (observeBit_eq a b).symm

theorem observeAll_claimsMessage (s : ChallengerState) (claims : Array (Array F)) :
    challenger3V6Batch.observeAll s (Cryptix.CertiFRI.Stark.claimsMessage claims) =
      observeClaims s claims := by
  unfold Cryptix.CertiFRI.Stark.claimsMessage observeClaims
  rw [observeAll_cons', observeAll_flatMap', chal_observeNat, ← Array.foldl_toList]
  apply list_foldl_congr
  intro a cl
  rw [observeAll_cons', observeAll_map', chal_observeNat, ← Array.foldl_toList]
  rfl

theorem getD_zero_of_size_one {α : Type} [Inhabited α] (a : Array α) (h : a.size = 1) :
    a.getD 0 default = a[0] := by
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega : 0 < a.size)]

/-- Absorbing one batch header. -/
private theorem header_step_refines (acc acc' : ChallengerState) (h : ShardHeader)
    (hstep : (do
        let acc := h.active.foldl (init := acc) fun a b => observeNat a (if b then 1 else 0)
        let acc ← observeCap? acc h.stage1Trace
        let acc := observeNat acc h.logDegrees.size
        let acc := h.logDegrees.foldl (init := acc) fun a ld => observeNat a ld
        pure (observeClaims acc h.claims) : Option ChallengerState) = some acc') :
    challenger3V6Batch.observeAll acc
      (Cryptix.CertiFRI.Stark.activeMessage h.toCertiFri.active ++ [.digest h.toCertiFri.stage1Commit]
        ++ Cryptix.CertiFRI.Stark.observeNat h.toCertiFri.logDegrees.size ::
          h.toCertiFri.logDegrees.toList.map Cryptix.CertiFRI.Stark.observeNat
        ++ Cryptix.CertiFRI.Stark.claimsMessage h.toCertiFri.claims) = acc' := by
  obtain ⟨a1, h1, h2⟩ := option_bind_eq_some' hstep
  have h2' : observeClaims (h.logDegrees.foldl (fun a ld => observeNat a ld)
      (observeNat a1 h.logDegrees.size)) h.claims = acc' := Option.some.inj h2
  unfold observeCap? at h1
  by_cases hsz : h.stage1Trace.size = 1
  swap
  · simp [hsz] at h1
  simp only [hsz, ↓reduceDIte, Option.some.injEq] at h1
  subst h2' h1
  dsimp only [ShardHeader.toCertiFri]
  rw [getD_zero_of_size_one _ hsz]
  simp only [observeAll_append', observeAll_cons', observeAll_nil']
  rw [observeAll_activeMessage, observeAll_natArray, observeAll_claimsMessage, chal_observeNat]
  rfl

/-- Sampling the two lookup challenges. -/
theorem sampleLookupChallenges_refines {s s' : ChallengerState} {beta gamma : EF}
    (hs : s.exhausted = false) (h : sampleLookupChallenges s = some (beta, gamma, s')) :
    Cryptix.CertiFRI.Stark.lookupChallenges challenger3V6Batch s = (beta, gamma, s') ∧
      s'.exhausted = false := by
  unfold sampleLookupChallenges at h
  obtain ⟨⟨b, s1⟩, h1, h⟩ := option_bind_eq_some' h
  obtain ⟨hb1, hs1⟩ := sampleExtStrict_refines_challenger3V6Batch hs h1
  obtain ⟨⟨g, s2⟩, h2, h⟩ := option_bind_eq_some' h
  obtain ⟨hb2, hs2⟩ := sampleExtStrict_refines_challenger3V6Batch
    (observe3_preserves_not_exhausted (.ext b) hs1) h2
  have h' : (b, g, s2.observe3 (.ext g)) = (beta, gamma, s') := Option.some.inj h
  simp only [Prod.mk.injEq] at h'
  obtain ⟨hb, hg, hs'⟩ := h'
  subst hb hg hs'
  refine ⟨?_, observe3_preserves_not_exhausted (.ext g) hs2⟩
  unfold Cryptix.CertiFRI.Stark.lookupChallenges
  rw [hb1]
  show (b, (challenger3V6Batch.sampleExt (s1.observe3 (.ext b))).1,
    challenger3V6Batch.observe (challenger3V6Batch.sampleExt (s1.observe3 (.ext b))).2
      (.ext (challenger3V6Batch.sampleExt (s1.observe3 (.ext b))).1)) = _
  rw [hb2]
  rfl

private theorem headers_foldlM_refines : ∀ (L : List ShardHeader) (s0 s1 : ChallengerState),
    L.foldlM (m := Option) (fun acc h => (do
        let acc := h.active.foldl (init := acc) fun a b => observeNat a (if b then 1 else 0)
        let acc ← observeCap? acc h.stage1Trace
        let acc := observeNat acc h.logDegrees.size
        let acc := h.logDegrees.foldl (init := acc) fun a ld => observeNat a ld
        pure (observeClaims acc h.claims) : Option ChallengerState)) s0 = some s1 →
    challenger3V6Batch.observeAll s0 ((L.map ShardHeader.toCertiFri).flatMap fun h =>
      Cryptix.CertiFRI.Stark.activeMessage h.active ++ [.digest h.stage1Commit]
        ++ Cryptix.CertiFRI.Stark.observeNat h.logDegrees.size ::
          h.logDegrees.toList.map Cryptix.CertiFRI.Stark.observeNat
        ++ Cryptix.CertiFRI.Stark.claimsMessage h.claims) = s1
  | [], s0, s1, h => Option.some.inj h
  | hd :: tl, s0, s1, h => by
    rw [List.foldlM_cons] at h
    obtain ⟨s', hstep, hrest⟩ := option_bind_eq_some' h
    rw [List.map_cons, List.flatMap_cons, observeAll_append', header_step_refines s0 s' hd hstep]
    exact headers_foldlM_refines tl s' s1 hrest

/-- The fixed-trace commitment step of `batchChallenger`. -/
private def fixedStep? (sys : StarkSystem) (s : ChallengerState) : Option ChallengerState :=
  match sys.preprocessedCommit with
  | none => some s
  | some cap => observeCap? s cap

/-- The part of `batchChallenger` after the fixed-trace commitment. -/
private def batchRest (pre : BatchPreamble) (s : ChallengerState) :
    Option (ChallengerState × EF × EF) := do
  let s := observeNat s pre.headers.size
  let s ← pre.headers.foldlM (init := s) fun acc h => do
    let acc := h.active.foldl (init := acc) fun a b => observeNat a (if b then 1 else 0)
    let acc ← observeCap? acc h.stage1Trace
    let acc := observeNat acc h.logDegrees.size
    let acc := h.logDegrees.foldl (init := acc) fun a ld => observeNat a ld
    pure (observeClaims acc h.claims)
  let s := observeNat s pre.messages.size
  let s := pre.messages.foldl (init := s) fun acc m =>
    let acc := observeNat acc m.args.size
    let acc := m.args.foldl (init := acc) fun a v => a.observe3 (.base v)
    acc.observe3 (.base m.multiplicity)
  let (beta, gamma, s) ← sampleLookupChallenges s
  pure (s, beta, gamma)

private theorem batchChallenger_eq (sys : StarkSystem) (pre : BatchPreamble) :
    batchChallenger sys pre =
      (fixedStep? sys (observeShape (initialChallenger sys.params) sys)).bind (batchRest pre) := by
  unfold batchChallenger fixedStep? batchRest
  cases sys.preprocessedCommit <;> rfl

/-- **Batch transcript.** `batchChallenger` computes CertiFRI's batch lookup challenges from
`v6BatchInit sys` and `batchFirstMessage`, ending in a non-exhausted state. -/
theorem batchChallenger_refines {sys : StarkSystem} {pre : BatchPreamble} {s : ChallengerState}
    {beta gamma : EF} (h : batchChallenger sys pre = some (s, beta, gamma)) :
    Cryptix.CertiFRI.Stark.lookupChallenges challenger3V6Batch
        (challenger3V6Batch.observeAll (v6BatchInit sys)
          (Cryptix.CertiFRI.Stark.batchFirstMessage sys.toCertiFri pre.toCertiFri)) = (beta, gamma, s) ∧
      s.exhausted = false := by
  rw [batchChallenger_eq] at h
  obtain ⟨s1, h1, h⟩ := option_bind_eq_some' h
  unfold batchRest at h
  obtain ⟨s2, h2, h⟩ := option_bind_eq_some' h
  obtain ⟨⟨b, g, s3⟩, h3, h⟩ := option_bind_eq_some' h
  have h' : (s3, b, g) = (s, beta, gamma) := Option.some.inj h
  simp only [Prod.mk.injEq] at h'
  obtain ⟨hs3, hb, hg⟩ := h'
  subst hs3 hb hg
  have hSex : (challenger3V6Batch.observeAll (v6BatchInit sys)
      (Cryptix.CertiFRI.Stark.batchFirstMessage sys.toCertiFri pre.toCertiFri)).exhausted = false :=
    observeAll_preserves_not_exhausted _ (v6BatchInit_not_exhausted sys)
  have hfix : challenger3V6Batch.observeAll (observeShape (initialChallenger sys.params) sys)
      (Cryptix.CertiFRI.Stark.fixedMessage sys.toCertiFri) = s1 := by
    unfold fixedStep? at h1
    unfold Cryptix.CertiFRI.Stark.fixedMessage StarkSystem.toCertiFri
    cases hpc : sys.preprocessedCommit with
    | none =>
      rw [hpc] at h1
      exact Option.some.inj h1
    | some cap =>
      rw [hpc] at h1
      unfold observeCap? at h1
      by_cases hsz : cap.size = 1
      · simp only [hsz, ↓reduceDIte, Option.some.injEq] at h1
        subst h1
        have hc : cap[0]? = some cap[0] := Array.getElem?_eq_getElem (by omega)
        simp only [Option.bind_some, hc]
        rfl
      · simp [hsz] at h1
  have hHs : pre.toCertiFri.headers.size = pre.headers.size := Array.size_map ..
  have hHl : pre.toCertiFri.headers.toList = pre.headers.toList.map ShardHeader.toCertiFri :=
    Array.toList_map ..
  have hMs : pre.toCertiFri.messages.size = pre.messages.size := Array.size_map ..
  have hMl : pre.toCertiFri.messages.toList = pre.messages.toList.map BatchMessage.toCertiFri :=
    Array.toList_map ..
  have hhdr := headers_foldlM_refines pre.headers.toList _ s2 (by rw [Array.foldlM_toList]; exact h2)
  have hS : challenger3V6Batch.observeAll (v6BatchInit sys)
      (Cryptix.CertiFRI.Stark.batchFirstMessage sys.toCertiFri pre.toCertiFri) =
      pre.messages.foldl (fun acc m =>
        (m.args.foldl (fun a v => a.observe3 (.base v)) (observeNat acc m.args.size)).observe3
          (.base m.multiplicity)) (observeNat s2 pre.messages.size) := by
    unfold Cryptix.CertiFRI.Stark.batchFirstMessage
    rw [observeAll_append', observeAll_append', observeAll_append', ← observeShape_eq, hfix,
      observeAll_cons', chal_observeNat, observeAll_cons', chal_observeNat, hHs, hHl, hhdr, hMs,
      observeAll_flatMap', hMl, List.foldl_map, ← Array.foldl_toList]
    apply list_foldl_congr
    intro acc m
    rw [observeAll_append', observeAll_cons', observeAll_nil', observeAll_cons', observeAll_map',
      chal_observeNat, ← Array.foldl_toList]
    rfl
  refine sampleLookupChallenges_refines hSex ?_
  rw [hS]
  exact h3

/-- **Shard transcript.** `shardAirChallenges` computes CertiFRI's `mainChallenges` after
absorbing the shard index, ending in a non-exhausted state; the stage-2 and quotient caps
are single roots. -/
theorem shardAirChallenges_refines {bs : ChallengerState} (hbs : bs.exhausted = false)
    {shardIdx : Nat} {proof : ShardProof} {alpha zeta : EF} {post : ChallengerState}
    (h : shardAirChallenges bs shardIdx proof = some (alpha, zeta, post)) :
    Cryptix.CertiFRI.Stark.mainChallenges challenger3V6Batch
        (challenger3V6Batch.observe bs (Cryptix.CertiFRI.Stark.observeNat shardIdx)) proof.toCertiFri =
      { alpha := alpha, zeta := zeta, state := post } ∧ post.exhausted = false ∧
      proof.commitments.stage2Trace.size = 1 ∧ proof.commitments.quotientChunks.size = 1 := by
  unfold shardAirChallenges at h
  obtain ⟨s1, h1, h⟩ := option_bind_eq_some' h
  obtain ⟨⟨a, s2⟩, h2, h⟩ := option_bind_eq_some' h
  obtain ⟨s3, h3, h⟩ := option_bind_eq_some' h
  obtain ⟨⟨z, s4⟩, h4, h⟩ := option_bind_eq_some' h
  have h' : (a, z, s4) = (alpha, zeta, post) := Option.some.inj h
  simp only [Prod.mk.injEq] at h'
  obtain ⟨ha, hz, hpost⟩ := h'
  subst ha hz hpost
  unfold observeCap? at h1 h3
  by_cases hs2 : proof.commitments.stage2Trace.size = 1
  swap
  · simp [hs2] at h1
  by_cases hq : proof.commitments.quotientChunks.size = 1
  swap
  · simp [hq] at h3
  simp only [hs2, hq, ↓reduceDIte, Option.some.injEq] at h1 h3
  subst h1 h3
  have hfold : challenger3V6Batch.observeAll
      (challenger3V6Batch.observe bs (Cryptix.CertiFRI.Stark.observeNat shardIdx))
      (Cryptix.CertiFRI.Stark.secondMessage proof.toCertiFri) =
      proof.intermediateAccumulators.foldl (fun acc v => acc.observe3 (.ext v))
        ((observeNat bs shardIdx).observe3 (.digest proof.commitments.stage2Trace[0])) := by
    unfold Cryptix.CertiFRI.Stark.secondMessage
    have hc : proof.toCertiFri.stage2Commit = proof.commitments.stage2Trace[0] := by
      show proof.commitments.stage2Trace.getD 0 default = _
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega : 0 < proof.commitments.stage2Trace.size)]
    rw [observeAll_cons', observeAll_map', ← observeNat_eq_chal, ← Array.foldl_toList, hc]
    rfl
  have hfoldEx : (proof.intermediateAccumulators.foldl (fun acc v => acc.observe3 (.ext v))
      ((observeNat bs shardIdx).observe3 (.digest proof.commitments.stage2Trace[0]))).exhausted = false := by
    rw [← hfold]
    exact observeAll_preserves_not_exhausted _ (observe3_preserves_not_exhausted _ hbs)
  obtain ⟨hb2, hs2ex⟩ := sampleExtStrict_refines_challenger3V6Batch hfoldEx h2
  obtain ⟨hb4, hs4ex⟩ := sampleExtStrict_refines_challenger3V6Batch
    (observe3_preserves_not_exhausted _ hs2ex) h4
  refine ⟨?_, hs4ex, hs2, hq⟩
  have hqc : proof.toCertiFri.quotientCommit = proof.commitments.quotientChunks[0] := by
    show proof.commitments.quotientChunks.getD 0 default = _
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega : 0 < proof.commitments.quotientChunks.size)]
  unfold Cryptix.CertiFRI.Stark.mainChallenges
  rw [hfold, hb2]
  dsimp only
  rw [hqc]
  have hobs : challenger3V6Batch.observe s2 (.digest proof.commitments.quotientChunks[0]) =
      s2.observe3 (.digest proof.commitments.quotientChunks[0]) := rfl
  rw [hobs, hb4]

end TranscriptRefinement

end Ix.Cert.MultiStark

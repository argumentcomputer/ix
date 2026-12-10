import IxCCAiur.Compression.Refine.Lenient.Claimed
import IxCCAiur.Compression.Refine.Transcript.FiatShamir

/-! # Uniform fuel-parameterized extension sampling (`Refine.Lenient.SampleBound`)

`SampleBound fuel cs` packages the property that every `Transcript::ch_sample_ext` sub-derivation
whose recorded calls lie in `cs` is refined by the lenient extension sampler `chSampleExtF fuel`
(which accepts with `.ok = 1`).

It admits three immediate instantiations:
1. `sampleBound_of_length`: **unconditional** for any derivation `cs`, at `fuel = cs.length + 1`
   (by `drawn_injective` and `stream_det`, each rejected word produces a distinct call in `cs`).
2. `sampleBound_of_claimed`: **uniform constant fuel `N`** (e.g. `circuitFuel = 2 ^ 39`) under
   `ClaimTable` + `CallsClaimed` on a valid ROM (`ch_sample_ext_claimed`).
3. `sampleBound_of_strict`: **strict fuel `64`** (`chSampleExtF 64 = chSampleExt`) whenever every
   `ch_sample_ext` call in `cs` succeeds within 64 rejections.

Because `SampleBound fuel cs` is monotone under list inclusion (`SampleBound.mono`), every
refinement lemma above `Transcript::ch_sample_ext` (Fiat–Shamir, PCS, shard, batch, recursion
entry) can be proved **once** against `SampleBound fuel cs` and instantiated at all three fuels. -/

set_option autoImplicit false

namespace Refine.Lenient

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open Refine.Transcript (ChRep RepExtSample chSampleGlFuel_len chSampleGlFuel_val
  ch_sample_ext_refines)
open WireBridge (ofBytes)

/-! ## Determinism of heap byte streams -/

private theorem stream_det {h : Heap F} : ∀ {l₁ l₂ : List UInt8} {v : SourceValue F},
    MultiStarkSource.Aggregate.Leaf.Stream h l₁ v →
    MultiStarkSource.Aggregate.Leaf.Stream h l₂ v → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, .nil c₁, .cons c₂ _ _ => by
    rw [c₁] at c₂; simp at c₂
  | _ :: _, [], _, .cons c₁ _ _, .nil c₂ => by
    rw [c₁] at c₂; simp at c₂
  | b₁ :: r₁, b₂ :: r₂, _, .cons c₁ h₁ t₁, .cons c₂ h₂ t₂ => by
    rw [c₁] at c₂
    injection c₂ with he
    injection he with _ _ hargs
    injection hargs with hb ht
    injection ht with htail _
    subst htail
    rw [h₁, h₂] at hb
    injection hb with hbf
    rw [u8_cast_inj hbf, stream_det t₁ t₂]

private theorem chRep_det {h : Heap F} {s₁ s₂ : ChallengerState} {ip op : SourceValue F}
    (c₁ : ChRep h s₁ ip op) (c₂ : ChRep h s₂ ip op) : s₁ = s₂ := by
  obtain ⟨⟨li₁, ei₁, si₁⟩, ⟨lo₁, eo₁, so₁⟩, -⟩ := c₁
  obtain ⟨⟨li₂, ei₂, si₂⟩, ⟨lo₂, eo₂, so₂⟩, -⟩ := c₂
  have hi := stream_det si₁ si₂
  have ho := stream_det so₁ so₂
  rcases s₁ with ⟨i₁, o₁⟩
  rcases s₂ with ⟨i₂, o₂⟩
  simp only at ei₁ eo₁ ei₂ eo₂
  subst ei₁ eo₁ ei₂ eo₂ hi ho
  rfl

private theorem sampleCall_det {s₁ s₂ : ChallengerState} {c : Call F}
    (h₁ : SampleCall s₁ c) (h₂ : SampleCall s₂ c) : s₁ = s₂ := by
  obtain ⟨-, ip₁, op₁, ha₁, hc₁⟩ := h₁
  obtain ⟨-, ip₂, op₂, ha₂, hc₂⟩ := h₂
  rw [ha₁] at ha₂
  injection ha₂ with hip htl
  injection htl with hop _
  subst hip hop
  exact chRep_det hc₁ hc₂

/-! ## Unconditional rejection bound from call list length -/

private theorem rejections_le_calls {k : Nat} {st : ChallengerState} {calls : List (Call F)}
    (hrej : ∀ j, j < k → Rejects (drawn st j)) (hacc : ¬Rejects (drawn st k))
    (hcalls : ∀ j, 1 ≤ j → j ≤ k → ∃ c ∈ calls, SampleCall (drawn st j) c) :
    k ≤ calls.length := by
  have hT : ∀ j : Fin k, ∃ c ∈ calls, SampleCall (drawn st (j.val + 1)) c :=
    fun j => hcalls (j.val + 1) (by omega) (by omega)
  choose f hf using hT
  have inj : Function.Injective f := by
    intro a b hab
    have h1 := (hf a).2
    have h2 := (hf b).2
    rw [hab] at h1
    have heq := sampleCall_det h1 h2
    have hval := drawn_injective hrej hacc (by omega) (by omega) heq
    exact Fin.ext (by omega)
  have sub : (List.finRange k).map f ⊆ calls := by
    intro c hc
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hc
    exact (hf j).1
  have nd : ((List.finRange k).map f).Nodup := List.Nodup.map inj (List.nodup_finRange _)
  have hle := (nd.subperm sub).length_le
  simpa using hle

theorem ch_sample_field_of_len {fuel : Nat} {st : ChallengerState} {ip op r : SourceValue F}
    {h h' : Heap F} {cs calls : List (Call F)} (hsub : ∀ c ∈ cs, c ∈ calls)
    (hfuel : calls.length + 1 ≤ fuel) (hs : ChRep h st ip op)
    (ob : ObsFn W "Transcript::ch_sample_field" [ip, op] h r h' cs) :
    (chSampleGlF fuel st).ok = 1 ∧ Heap.Extends h h' ∧
      Refine.Transcript.RepWordState h' (chSampleGlF fuel st).raw (chSampleGlF fuel st).state r := by
  obtain ⟨k, hrej, hacc, hcs, ext, rep⟩ := ch_sample_field_run cs.length (le_refl _) hs ob
  have hk : k ≤ calls.length := rejections_le_calls hrej hacc fun j h1 h2 => by
    obtain ⟨c, hc, hsc⟩ := hcs j h1 h2
    exact ⟨c, hsub c hc, hsc⟩
  have hok := chSampleGlF_accepts hrej hacc
  rw [chSampleGlF_mono (by omega : k + 1 ≤ fuel) (by rw [hok]; exact Nat.one_ne_zero)]
  exact ⟨hok, ext, rep⟩

/-! ## `SampleBound` -/

/-- Every `Transcript::ch_sample_ext` sub-derivation whose recorded calls lie in `cs` is refined
by the lenient extension sampler `chSampleExtF fuel` (which accepts). -/
def SampleBound (fuel : Nat) (cs : List (Call F)) : Prop :=
  ∀ {st : ChallengerState} {ip op r : SourceValue F} {h h' : Heap F} {cs' : List (Call F)},
    (∀ c ∈ cs', c ∈ cs) → ChRep h st ip op →
    ObsFn W "Transcript::ch_sample_ext" [ip, op] h r h' cs' →
    (chSampleExtF fuel st).ok = 1 ∧ Heap.Extends h h' ∧ RepExtSample h' (chSampleExtF fuel st) r

theorem SampleBound.mono {fuel : Nat} {cs₁ cs₂ : List (Call F)}
    (hsub : ∀ c ∈ cs₁, c ∈ cs₂) (hb : SampleBound fuel cs₂) : SampleBound fuel cs₁ :=
  fun hsub' => hb (fun c hc => hsub c (hsub' c hc))

/-- **Unconditional instantiation**: every derivation `cs` satisfies `SampleBound (cs.length + 1) cs`. -/
theorem sampleBound_of_length (cs : List (Call F)) : SampleBound (cs.length + 1) cs := by
  intro st ip op r h h' cs' hsub hs ob
  obtain ⟨m0, cs0, c0, i0, o0, m1, cs1, c1, i1, o1, m2, cs2, c2, i2, o2, e0, e1, e2, hr, hh,
    hcalls⟩ := MultiStarkSource.Aggregate.Obs.«Transcript::ch_sample_ext».obs ob
  subst hcalls
  obtain ⟨k0, x0, w0⟩ := ch_sample_field_of_len
    (fun c hc => hsub c (by simp [hc])) (le_refl _) hs e0
  obtain ⟨hw0, i0', o0', he0, hc0⟩ := w0
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he0
  obtain ⟨rfl, rfl, rfl⟩ := he0
  obtain ⟨k1, x1, w1⟩ := ch_sample_field_of_len
    (fun c hc => hsub c (by simp [hc])) (le_refl _) hc0 e1
  obtain ⟨hw1, i1', o1', he1, hc1⟩ := w1
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he1
  obtain ⟨rfl, rfl, rfl⟩ := he1
  obtain ⟨k2, x2, w2⟩ := ch_sample_field_of_len
    (fun c hc => hsub c (by simp [hc])) (le_refl _) hc1 e2
  obtain ⟨hw2, i2', o2', he2, hc2⟩ := w2
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he2
  obtain ⟨rfl, rfl, rfl⟩ := he2
  subst hr hh
  rw [chSampleExtF_of_ok k0 k1 k2]
  exact ⟨rfl, x0.trans (x1.trans x2), hw0, hw1, hw2, i2, o2, rfl, hc2⟩

/-- **Claim-table instantiation**: under `ClaimTable` and `CallsClaimed` on a valid ROM,
`SampleBound N cs` holds at the uniform constant fuel `N` (e.g. `circuitFuel = 2 ^ 39`). -/
theorem sampleBound_of_claimed {N : Nat} {names : String → Prop} {rom : ROM F}
    {claimed : String → List (Value F) → Prop} (valid : rom.Valid)
    (hname : names "Transcript::ch_sample_field") (table : ClaimTable names claimed N)
    {cs : List (Call F)} (claims : CallsClaimed names rom claimed cs) :
    SampleBound N cs := by
  intro st ip op r h h' cs' hsub hs ob
  exact ch_sample_ext_claimed valid hname table (claims.mono hsub) hs ob

/-- **Strict fuel-64 instantiation**: if every `ch_sample_ext` sub-derivation in `cs` succeeds
within 64 rejections, then `SampleBound 64 cs` holds. -/
theorem sampleBound_of_strict {cs : List (Call F)}
    (h64 : ∀ {st : ChallengerState} {ip op r : SourceValue F} {h h' : Heap F} {cs' : List (Call F)},
      (∀ c ∈ cs', c ∈ cs) → ChRep h st ip op →
      ObsFn W "Transcript::ch_sample_ext" [ip, op] h r h' cs' →
      (chSampleExt st).ok = 1) :
    SampleBound 64 cs := by
  intro st ip op r h h' cs' hsub hs ob
  have hok : (chSampleExt st).ok = 1 := h64 hsub hs ob
  obtain ⟨ext, rep⟩ := ch_sample_ext_refines hs hok ob.erase
  rw [chSampleExtF_64]
  exact ⟨hok, ext, rep⟩

/-! ## Properties of `chSampleExtF` -/

private theorem chSampleExtF_ok_parts {fuel : Nat} {st : ChallengerState}
    (hok : (chSampleExtF fuel st).ok = 1) :
    (chSampleGlF fuel st).ok = 1 ∧ (chSampleGlF fuel (chSampleGlF fuel st).state).ok = 1 ∧
      (chSampleGlF fuel (chSampleGlF fuel (chSampleGlF fuel st).state).state).ok = 1 ∧
      chSampleExtF fuel st =
        { ok := 1
          r0 := (chSampleGlF fuel st).raw
          r1 := (chSampleGlF fuel (chSampleGlF fuel st).state).raw
          r2 := (chSampleGlF fuel (chSampleGlF fuel (chSampleGlF fuel st).state).state).raw
          val := ⟨(chSampleGlF fuel st).val, (chSampleGlF fuel (chSampleGlF fuel st).state).val,
            (chSampleGlF fuel (chSampleGlF fuel (chSampleGlF fuel st).state).state).val⟩
          state := (chSampleGlF fuel (chSampleGlF fuel (chSampleGlF fuel st).state).state).state } := by
  have o0 := chSampleGlF_ok01 fuel st
  unfold chSampleExtF at hok ⊢
  dsimp only at hok ⊢
  generalize chSampleGlF fuel st = s0 at hok o0 ⊢
  have o1 := chSampleGlF_ok01 fuel s0.state
  generalize chSampleGlF fuel s0.state = s1 at hok o1 ⊢
  have o2 := chSampleGlF_ok01 fuel s1.state
  generalize chSampleGlF fuel s1.state = s2 at hok o2 ⊢
  rcases o0 with e0 | e0 <;> rcases o1 with e1 | e1 <;> rcases o2 with e2 | e2 <;>
    simp [e0, e1, e2] at hok ⊢

theorem chSampleExtF_len_of {fuel : Nat} {st : ChallengerState}
    (hs : st.output = .nil ∨ byteListLen st.input = 32)
    (hok : (chSampleExtF fuel st).ok = 1) : byteListLen (chSampleExtF fuel st).state.input = 32 := by
  obtain ⟨k0, k1, k2, he⟩ := chSampleExtF_ok_parts hok
  rw [he]
  have l0 := chSampleGlFuel_len fuel st hs k0
  have l1 := chSampleGlFuel_len fuel _ (.inr l0) k1
  exact chSampleGlFuel_len fuel _ (.inr l1) k2

theorem chSampleExtF_len {fuel : Nat} {st : ChallengerState} (hs : st.output = .nil)
    (hok : (chSampleExtF fuel st).ok = 1) : byteListLen (chSampleExtF fuel st).state.input = 32 :=
  chSampleExtF_len_of (.inl hs) hok

theorem chSampleExtF_vals {fuel : Nat} {st : ChallengerState} (hok : (chSampleExtF fuel st).ok = 1) :
    glLtPBytes (chSampleExtF fuel st).r0 = 1 ∧ glLtPBytes (chSampleExtF fuel st).r1 = 1 ∧
      glLtPBytes (chSampleExtF fuel st).r2 = 1 ∧
      (chSampleExtF fuel st).val = ⟨glValBytes (chSampleExtF fuel st).r0,
        glValBytes (chSampleExtF fuel st).r1, glValBytes (chSampleExtF fuel st).r2⟩ := by
  obtain ⟨k0, k1, k2, he⟩ := chSampleExtF_ok_parts hok
  rw [he]
  obtain ⟨a0, b0⟩ := chSampleGlFuel_val fuel st k0
  obtain ⟨a1, b1⟩ := chSampleGlFuel_val fuel _ k1
  obtain ⟨a2, b2⟩ := chSampleGlFuel_val fuel _ k2
  exact ⟨a0, a1, a2, by simp only [chSampleGlF] at b0 b1 b2 ⊢; rw [b0, b1, b2]⟩

end Refine.Lenient

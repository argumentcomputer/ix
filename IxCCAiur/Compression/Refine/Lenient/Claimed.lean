import IxCCAiur.Compression.Refine.Lenient.Mono
import IxCCAiur.Compression.Refine.Transcript.Sample
import Aiur.Generic.CallsClaimed

/-! # The deployed sampler against the lenient one, and the fuel the circuit needs

`Transcript::ch_sample_field(input, output)` draws a word; if it is not below `p` it calls itself
on the streams after the word. A derivation that rejects `k` words therefore accepts word `k`
and records `k` recursive calls, the `j`-th on the challenger state after `j` drawn words
(`drawn st j`).

* `ch_sample_field_run`: a derivation determines the number `k` of rejected words; the lenient
  sampler accepts at fuel `k + 1` and returns what the derivation returns, and every state
  `drawn st j`, `1 ≤ j ≤ k`, is the argument of a recorded call.
* `ch_sample_field_refinesF`: hence `(chSampleGlF fuel st).ok = 1` and the refinement at every
  fuel `≥ k + 1` (`chSampleGlF_mono`).
* The states `drawn st 0, …, drawn st k` of an accepting run are pairwise distinct
  (`drawn_injective`): a repeated state would repeat forever, and the run would never accept.
* Distinct states have distinct argument lists in a ROM (`chRep_target_inj`: a valid ROM
  represents a stream by its bytes). The circuit's memo table claims at most `N` argument lists
  per retained function (`ClaimTable`), and every recorded call is claimed (`CallsClaimed`), so
  `k + 1 ≤ N`.
* `ch_sample_field_claimed`, `ch_sample_ext_claimed`: under `ClaimTable … N` and `CallsClaimed`
  over the call and its recorded calls, the deployed samplers are the lenient ones at fuel `N`.
  With the row bound `N = 2 ^ 39` this is the fuel the deployed circuit needs. -/

set_option autoImplicit false

namespace Refine.Lenient

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open Refine.Transcript (ChRep RepWordState RepExtSample ch_sample8_refines gl_lt_p_bytes)
open WireBridge (ofBytes)

/-! ## The states of a rejection run -/

/-- The challenger state after `j` drawn words. -/
def drawn (st : ChallengerState) : Nat → ChallengerState
  | 0 => st
  | j + 1 => drawn (chSample8 st).state j

/-- The next word drawn from `st` is rejected (not below `p`). -/
def Rejects (st : ChallengerState) : Prop := glLtPBytes (chSample8 st).word ≠ 1

theorem drawn_add (st : ChallengerState) : ∀ a b : Nat, drawn st (a + b) = drawn (drawn st a) b
  | 0, b => by simp [drawn]
  | a + 1, b => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    exact drawn_add (chSample8 st).state a b

theorem drawn_succ (st : ChallengerState) (j : Nat) :
    drawn st (j + 1) = (chSample8 (drawn st j)).state := by
  rw [drawn_add st j 1]
  rfl

/-- With `k` rejected words in front, `k` more fuel reaches the state after them. -/
theorem chSampleGlF_drawn : ∀ (k n : Nat) (st : ChallengerState),
    (∀ j, j < k → Rejects (drawn st j)) →
    chSampleGlF (k + n) st = chSampleGlF n (drawn st k)
  | 0, n, st, _ => by simp [drawn]
  | k + 1, n, st, hrej => by
    have h0 : Rejects st := hrej 0 (by omega)
    have hs : chSampleGlF ((k + n) + 1) st = chSampleGlF (k + n) (chSample8 st).state := by
      simp only [chSampleGlF]
      conv_lhs => unfold chSampleGlFuel
      simp only [show (glLtPBytes (chSample8 st).word == 1) = false from beq_false_of_ne h0,
        Bool.false_eq_true, ↓reduceIte]
    rw [show k + 1 + n = (k + n) + 1 by omega, hs]
    exact chSampleGlF_drawn k n (chSample8 st).state
      (fun j hj => by simpa [drawn] using hrej (j + 1) (by omega))

/-- A run that rejects `k` words and accepts the next one accepts at fuel `k + 1`. -/
theorem chSampleGlF_accepts {k : Nat} {st : ChallengerState}
    (hrej : ∀ j, j < k → Rejects (drawn st j)) (hacc : ¬Rejects (drawn st k)) :
    (chSampleGlF (k + 1) st).ok = 1 := by
  rw [chSampleGlF_drawn k 1 st hrej]
  unfold chSampleGlF chSampleGlFuel
  simp only [Rejects, not_not] at hacc
  simp [hacc]

/-- **No state repeats in an accepting run.** -/
theorem drawn_injective {k : Nat} {st : ChallengerState}
    (hrej : ∀ j, j < k → Rejects (drawn st j)) (hacc : ¬Rejects (drawn st k)) {a b : Nat}
    (ha : a ≤ k) (hb : b ≤ k) (heq : drawn st a = drawn st b) : a = b := by
  rcases Nat.lt_trichotomy a b with hab | hab | hab
  · exfalso
    have e : drawn st k = drawn st (a + (k - b)) := by
      have h1 : drawn st k = drawn (drawn st b) (k - b) := by
        rw [← drawn_add]; congr 1; omega
      rw [h1, ← heq, ← drawn_add]
    exact (hrej (a + (k - b)) (by omega)) (e ▸ hacc |> fun h => by
      simpa [Rejects] using h)
  · exact hab
  · exfalso
    have e : drawn st k = drawn st (b + (k - a)) := by
      have h1 : drawn st k = drawn (drawn st a) (k - a) := by
        rw [← drawn_add]; congr 1; omega
      rw [h1, heq, ← drawn_add]
    exact (hrej (b + (k - a)) (by omega)) (e ▸ hacc |> fun h => by
      simpa [Rejects] using h)

/-! ## A derivation of `Transcript::ch_sample_field` -/

/-- A recorded call of `Transcript::ch_sample_field` on streams holding the state `s`. -/
abbrev SampleCall (s : ChallengerState) (c : Call F) : Prop :=
  c.name = "Transcript::ch_sample_field" ∧ ∃ ip op : SourceValue F, c.args = [ip, op] ∧
    ChRep c.heap s ip op

/-- **A derivation of `ch_sample_field` is a rejection run.** It rejects some number `k` of
words and accepts word `k`; the lenient sampler accepts at fuel `k + 1` and the result
represents it; the state after `j` words, `1 ≤ j ≤ k`, is the argument of a recorded call. -/
theorem ch_sample_field_run (n : Nat) : ∀ {st : ChallengerState} {ip op r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}, cs.length ≤ n → ChRep h st ip op →
    ObsFn W "Transcript::ch_sample_field" [ip, op] h r h' cs →
    ∃ k, (∀ j, j < k → Rejects (drawn st j)) ∧ ¬Rejects (drawn st k) ∧
      (∀ j, 1 ≤ j → j ≤ k → ∃ c ∈ cs, SampleCall (drawn st j) c) ∧
      Heap.Extends h h' ∧
      RepWordState h' (chSampleGlF (k + 1) st).raw (chSampleGlF (k + 1) st).state r := by
  induction n with
  | zero =>
    intro st ip op r h h' cs hcs _ ob
    rcases MultiStarkSource.Aggregate.Obs.«Transcript::ch_sample_field».obs ob with
      ⟨m, cs1, raw, i1, o1, m', cs2, ev8, evp, hr, hh, hcalls⟩ |
      ⟨m, cs1, raw, i1, o1, v, m', cs2, cs3, ev8, evp, hv, evr, hcalls⟩ <;>
    · subst hcalls
      simp at hcs
  | succ n ih =>
    intro st ip op r h h' cs hcs hs ob
    rcases MultiStarkSource.Aggregate.Obs.«Transcript::ch_sample_field».obs ob with
      ⟨m, cs1, raw, i1, o1, m', cs2, ev8, evp, hr, hh, -⟩ |
      ⟨m, cs1, raw, i1, o1, v, m', cs2, cs3, ev8, evp, hv, evr, hcalls⟩
    · obtain ⟨ext, hw, i', o', he, hc⟩ := ch_sample8_refines hs ev8.erase
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      obtain ⟨rfl, hacc⟩ := gl_lt_p_bytes hw evp.erase
      have hlt := hacc.mp rfl
      have hc' : chSampleGlF (0 + 1) st =
          { ok := 1, raw := (chSample8 st).word, val := glValBytes (chSample8 st).word,
            state := (chSample8 st).state } := by
        simp only [chSampleGlF, chSampleGlFuel, hlt, beq_self_eq_true, ↓reduceIte]
      subst hr hh
      refine ⟨0, fun j hj => absurd hj (Nat.not_lt_zero j), ?_, fun j h1 h2 => by omega, ext, ?_⟩
      · simp only [Rejects, drawn, ne_eq, not_not]
        exact hlt
      · rw [hc']
        exact ⟨hw, i1, o1, rfl, hc⟩
    · obtain ⟨ext, hw, i', o', he, hc⟩ := ch_sample8_refines hs ev8.erase
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      obtain ⟨rfl, hacc⟩ := gl_lt_p_bytes hw evp.erase
      have hge : Rejects st := fun e => hv (hacc.mpr e)
      have hlen : cs3.length ≤ n := by
        rw [hcalls] at hcs
        simp only [List.length_cons, List.length_append] at hcs
        omega
      obtain ⟨k, hrej, hacc', hcs3, ext1, rep⟩ := ih hlen hc evr
      have hstep : chSampleGlF (k + 1 + 1) st = chSampleGlF (k + 1) (chSample8 st).state := by
        conv_lhs => unfold chSampleGlF chSampleGlFuel
        simp only [show (glLtPBytes (chSample8 st).word == 1) = false from beq_false_of_ne hge,
          Bool.false_eq_true, ↓reduceIte]
        rfl
      refine ⟨k + 1, ?_, hacc', ?_, ext.trans ext1, ?_⟩
      · intro j hj
        cases j with
        | zero => exact hge
        | succ j => exact hrej j (by omega)
      · intro j h1 h2
        rcases Nat.lt_or_ge j 2 with hj | hj
        · obtain rfl : j = 1 := by omega
          refine ⟨⟨"Transcript::ch_sample_field", [i1, o1], _⟩, ?_, rfl, i1, o1, rfl, hc⟩
          rw [hcalls]
          simp
        · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
          obtain ⟨c, hc3, hsc⟩ := hcs3 j' (by omega) (by omega)
          refine ⟨c, ?_, hsc⟩
          rw [hcalls]
          simp [hc3]
      · rw [hstep]
        exact rep

/-- **`Transcript::ch_sample_field` is the lenient sampler at every fuel past its rejections.**
A derivation rejects some number `k` of words; at every fuel `≥ k + 1` the lenient sampler
accepts and the result represents it. -/
theorem ch_sample_field_refinesF {st : ChallengerState} {ip op r : SourceValue F} {h h' : Heap F}
    (hs : ChRep h st ip op) (ev : EvalFn W "Transcript::ch_sample_field" [ip, op] h r h') :
    ∃ k, (∀ j, j < k → Rejects (drawn st j)) ∧ ¬Rejects (drawn st k) ∧
      ∀ fuel, k + 1 ≤ fuel →
        (chSampleGlF fuel st).ok = 1 ∧ Heap.Extends h h' ∧
          RepWordState h' (chSampleGlF fuel st).raw (chSampleGlF fuel st).state r := by
  obtain ⟨cs, ob⟩ := ev.observe
  obtain ⟨k, hrej, hacc, -, ext, rep⟩ := ch_sample_field_run cs.length (le_refl _) hs ob
  have hok := chSampleGlF_accepts hrej hacc
  refine ⟨k, hrej, hacc, fun fuel hf => ?_⟩
  rw [chSampleGlF_mono hf (by rw [hok]; exact Nat.one_ne_zero)]
  exact ⟨hok, ext, rep⟩

/-! ## Distinct states have distinct claimed arguments -/

theorem represents_ptr_inv {rom : ROM F} {h : Heap F} {ty : Aiur.Ty} {addr : Nat} {t : Value F}
    (hr : Represents rom h (.ptr ty addr) t) :
    ∃ (stored : SourceValue F) (address : F) (encoded : Value F),
      h[addr]? = some stored ∧ (address, encoded) ∈ rom.entries ∧
      Represents rom h stored encoded ∧ t = .ptr encoded.type address := by
  generalize hv : (Value.ptr ty addr : SourceValue F) = v at hr
  cases hr with
  | field => cases hv
  | tuple _ => cases hv
  | construct _ => cases hv
  | ptr source cell contents =>
    injection hv with _ ha
    subst ha
    exact ⟨_, _, _, source, cell, contents, rfl⟩

theorem represents_construct_inv {rom : ROM F} {h : Heap F} {e c : String}
    {xs : List (SourceValue F)} {t : Value F}
    (hr : Represents rom h (.construct e c xs) t) :
    ∃ ts : List (Value F), t = .construct e c ts ∧ List.Forall₂ (Represents rom h) xs ts := by
  generalize hv : (Value.construct e c xs : SourceValue F) = v at hr
  cases hr with
  | field => cases hv
  | tuple _ => cases hv
  | ptr _ _ _ => cases hv
  | construct items =>
    injection hv with he hc hx
    subst he hc hx
    exact ⟨_, rfl, items⟩

theorem u8_cast_inj {x y : UInt8} (h : ((x.toNat : F)) = (y.toNat : F)) : x = y := by
  have := MultiStarkSource.Aggregate.Leaf.cast_inj
    (show x.toNat < 4294967296 by have := x.toNat_lt; omega)
    (show y.toNat < 4294967296 by have := y.toNat_lt; omega) h
  exact UInt8.toNat_inj.mp this

/-- **A valid ROM represents a byte stream by its bytes**: two streams represented by the same
ROM value hold the same bytes. -/
theorem stream_target_inj {rom : ROM F} (valid : rom.Valid) {h₁ : Heap F} {l₁ : List UInt8}
    {v₁ : SourceValue F} (s₁ : MultiStarkSource.Aggregate.Leaf.Stream h₁ l₁ v₁) :
    ∀ {h₂ : Heap F} {l₂ : List UInt8} {v₂ : SourceValue F} {t : Value F},
      Represents rom h₁ v₁ t → MultiStarkSource.Aggregate.Leaf.Stream h₂ l₂ v₂ →
      Represents rom h₂ v₂ t → l₁ = l₂ := by
  induction s₁ with
  | nil cell₁ =>
    intro h₂ l₂ v₂ t r₁ s₂ r₂
    obtain ⟨st₁, a₁, e₁, g₁, m₁, c₁, rfl⟩ := represents_ptr_inv r₁
    rw [cell₁] at g₁
    cases g₁
    obtain ⟨ts₁, rfl, f₁⟩ := represents_construct_inv c₁
    cases f₁
    cases s₂ with
    | nil _ => rfl
    | cons cell₂ _ _ =>
      obtain ⟨st₂, a₂, e₂, g₂, m₂, c₂, ht⟩ := represents_ptr_inv r₂
      rw [cell₂] at g₂
      cases g₂
      obtain ⟨ts₂, rfl, f₂⟩ := represents_construct_inv c₂
      injection ht with hty ha
      subst ha
      have := ROM.functional valid m₁ m₂ (by simp [Value.type])
      injection this with _ hctor
      exact absurd hctor (by decide)
  | cons cell₁ head₁ _ ih =>
    intro h₂ l₂ v₂ t r₁ s₂ r₂
    obtain ⟨st₁, a₁, e₁, g₁, m₁, c₁, rfl⟩ := represents_ptr_inv r₁
    rw [cell₁] at g₁
    cases g₁
    obtain ⟨ts₁, rfl, f₁⟩ := represents_construct_inv c₁
    cases f₁ with
    | cons rh f₁' =>
    cases f₁' with
    | cons rt f₁'' =>
    cases f₁''
    cases s₂ with
    | nil cell₂ =>
      obtain ⟨st₂, a₂, e₂, g₂, m₂, c₂, ht⟩ := represents_ptr_inv r₂
      rw [cell₂] at g₂
      cases g₂
      obtain ⟨ts₂, rfl, f₂⟩ := represents_construct_inv c₂
      injection ht with hty ha
      subst ha
      have := ROM.functional valid m₁ m₂ (by simp [Value.type])
      injection this with _ hctor
      exact absurd hctor (by decide)
    | cons cell₂ head₂ tail₂ =>
      obtain ⟨st₂, a₂, e₂, g₂, m₂, c₂, ht⟩ := represents_ptr_inv r₂
      rw [cell₂] at g₂
      cases g₂
      obtain ⟨ts₂, rfl, f₂⟩ := represents_construct_inv c₂
      cases f₂ with
      | cons rh₂ f₂' =>
      cases f₂' with
      | cons rt₂ f₂'' =>
      cases f₂''
      injection ht with hty ha
      subst ha
      have hf := ROM.functional valid m₁ m₂ (by simp [Value.type])
      injection hf with _ _ hargs
      injection hargs with hth htl
      injection htl with htt _
      subst hth htt
      have e₁ := represents_field (head₁ ▸ rh)
      have e₂ := represents_field (head₂ ▸ rh₂)
      rw [e₁] at e₂
      injection e₂ with hb
      rw [ih rt tail₂ rt₂, u8_cast_inj hb]

/-- Two challenger states whose streams a valid ROM represents by the same values are equal. -/
theorem chRep_target_inj {rom : ROM F} (valid : rom.Valid) {h₁ h₂ : Heap F}
    {s₁ s₂ : ChallengerState} {ip₁ op₁ ip₂ op₂ : SourceValue F} {ti tO : Value F}
    (c₁ : ChRep h₁ s₁ ip₁ op₁) (ri₁ : Represents rom h₁ ip₁ ti) (ro₁ : Represents rom h₁ op₁ tO)
    (c₂ : ChRep h₂ s₂ ip₂ op₂) (ri₂ : Represents rom h₂ ip₂ ti) (ro₂ : Represents rom h₂ op₂ tO) :
    s₁ = s₂ := by
  obtain ⟨⟨li₁, ei₁, si₁⟩, ⟨lo₁, eo₁, so₁⟩, -⟩ := c₁
  obtain ⟨⟨li₂, ei₂, si₂⟩, ⟨lo₂, eo₂, so₂⟩, -⟩ := c₂
  have hi := stream_target_inj valid si₁ ri₁ si₂ ri₂
  have ho := stream_target_inj valid so₁ ro₁ so₂ ro₂
  rcases s₁ with ⟨i₁, o₁⟩
  rcases s₂ with ⟨i₂, o₂⟩
  simp only at ei₁ eo₁ ei₂ eo₂
  subst ei₁ eo₁ ei₂ eo₂ hi ho
  rfl

/-- The claimed argument lists of two calls on the states `s₁`, `s₂` are equal only if the
states are. -/
theorem sampleCall_target_inj {rom : ROM F} (valid : rom.Valid) {s₁ s₂ : ChallengerState}
    {c₁ c₂ : Call F} {t : List (Value F)} (h₁ : SampleCall s₁ c₁)
    (r₁ : RepresentsArgs rom c₁.heap c₁.args t) (h₂ : SampleCall s₂ c₂)
    (r₂ : RepresentsArgs rom c₂.heap c₂.args t) : s₁ = s₂ := by
  obtain ⟨-, ip₁, op₁, ha₁, hc₁⟩ := h₁
  obtain ⟨-, ip₂, op₂, ha₂, hc₂⟩ := h₂
  rw [ha₁] at r₁
  rw [ha₂] at r₂
  rcases r₁ with _ | ⟨ri₁, r₁⟩
  rcases r₁ with _ | ⟨ro₁, r₁⟩
  rcases r₂ with _ | ⟨ri₂, r₂⟩
  rcases r₂ with _ | ⟨ro₂, r₂⟩
  exact chRep_target_inj valid hc₁ ri₁ ro₁ hc₂ ri₂ ro₂

/-! ## The fuel bound from the claim table -/

/-- **The rejections of a claimed run are bounded by the claim table.** If at most `N` argument
lists of `Transcript::ch_sample_field` are claimed and every call of the run (the call itself
and its recorded calls) is claimed, the run rejects fewer than `N` words. -/
theorem rejections_lt_claims {N : Nat} {names : String → Prop} {rom : ROM F}
    {claimed : String → List (Value F) → Prop} (valid : rom.Valid)
    (hname : names "Transcript::ch_sample_field") (table : ClaimTable names claimed N)
    {st : ChallengerState} {k : Nat} {calls : List (Call F)}
    (hrej : ∀ j, j < k → Rejects (drawn st j)) (hacc : ¬Rejects (drawn st k))
    (hcalls : ∀ j, j ≤ k → ∃ c ∈ calls, SampleCall (drawn st j) c)
    (claims : CallsClaimed names rom claimed calls) : k + 1 ≤ N := by
  obtain ⟨tbl, hlen, hin⟩ := table _ hname
  have hT : ∀ j : Fin (k + 1), ∃ t : List (Value F), ∃ c ∈ calls,
      SampleCall (drawn st j) c ∧ claimed "Transcript::ch_sample_field" t ∧
        RepresentsArgs rom c.heap c.args t := by
    intro j
    obtain ⟨c, hc, hsc⟩ := hcalls j (Nat.le_of_lt_succ j.isLt)
    obtain ⟨t, hcl, hrep⟩ := claims c hc (hsc.1 ▸ hname)
    exact ⟨t, c, hc, hsc, hsc.1 ▸ hcl, hrep⟩
  choose f hf using hT
  have inj : Function.Injective f := by
    intro a b hab
    obtain ⟨ca, -, sa, -, ra⟩ := hf a
    obtain ⟨cb, -, sb, -, rb⟩ := hf b
    rw [hab] at ra
    have e := sampleCall_target_inj valid sa ra sb rb
    exact Fin.ext (drawn_injective hrej hacc (Nat.le_of_lt_succ a.isLt)
      (Nat.le_of_lt_succ b.isLt) e)
  have sub : (List.finRange (k + 1)).map f ⊆ tbl := by
    intro t ht
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp ht
    obtain ⟨-, -, -, hcl, -⟩ := hf j
    exact hin _ hcl
  have nd : ((List.finRange (k + 1)).map f).Nodup := List.Nodup.map inj (List.nodup_finRange _)
  have := (nd.subperm sub).length_le
  simp only [List.length_map, List.length_finRange] at this
  omega

/-- **`Transcript::ch_sample_field` is the lenient sampler at fuel `N`**, when the circuit's memo
table claims at most `N` argument lists of it (`ClaimTable`) and the call and every recorded call
are claimed (`CallsClaimed`). -/
theorem ch_sample_field_claimed {N : Nat} {names : String → Prop} {rom : ROM F}
    {claimed : String → List (Value F) → Prop} (valid : rom.Valid)
    (hname : names "Transcript::ch_sample_field") (table : ClaimTable names claimed N)
    {st : ChallengerState} {ip op r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (claims : CallsClaimed names rom claimed (⟨"Transcript::ch_sample_field", [ip, op], h⟩ :: cs))
    (hs : ChRep h st ip op) (ob : ObsFn W "Transcript::ch_sample_field" [ip, op] h r h' cs) :
    (chSampleGlF N st).ok = 1 ∧ Heap.Extends h h' ∧
      RepWordState h' (chSampleGlF N st).raw (chSampleGlF N st).state r := by
  obtain ⟨k, hrej, hacc, hcs, ext, rep⟩ := ch_sample_field_run cs.length (le_refl _) hs ob
  have hcalls : ∀ j, j ≤ k → ∃ c ∈ (⟨"Transcript::ch_sample_field", [ip, op], h⟩ :: cs : List _),
      SampleCall (drawn st j) c := by
    intro j hj
    cases j with
    | zero => exact ⟨_, List.mem_cons_self .., rfl, ip, op, rfl, hs⟩
    | succ j =>
      obtain ⟨c, hc, hsc⟩ := hcs (j + 1) (by omega) hj
      exact ⟨c, List.mem_cons_of_mem _ hc, hsc⟩
  have hN := rejections_lt_claims valid hname table hrej hacc hcalls claims
  have hok := chSampleGlF_accepts hrej hacc
  rw [chSampleGlF_mono hN (by rw [hok]; exact Nat.one_ne_zero)]
  exact ⟨hok, ext, rep⟩

theorem chSampleExtF_of_ok {k : Nat} {st : ChallengerState} (h0 : (chSampleGlF k st).ok = 1)
    (h1 : (chSampleGlF k (chSampleGlF k st).state).ok = 1)
    (h2 : (chSampleGlF k (chSampleGlF k (chSampleGlF k st).state).state).ok = 1) :
    chSampleExtF k st =
      { ok := 1
        r0 := (chSampleGlF k st).raw
        r1 := (chSampleGlF k (chSampleGlF k st).state).raw
        r2 := (chSampleGlF k (chSampleGlF k (chSampleGlF k st).state).state).raw
        val := ⟨(chSampleGlF k st).val, (chSampleGlF k (chSampleGlF k st).state).val,
          (chSampleGlF k (chSampleGlF k (chSampleGlF k st).state).state).val⟩
        state := (chSampleGlF k (chSampleGlF k (chSampleGlF k st).state).state).state } := by
  unfold chSampleExtF
  simp [h0, h1, h2]

set_option maxRecDepth 20000 in
/-- **`Transcript::ch_sample_ext` is the lenient extension sampler at fuel `N`**, when at most
`N` argument lists of `Transcript::ch_sample_field` are claimed and every recorded call is. -/
theorem ch_sample_ext_claimed {N : Nat} {names : String → Prop} {rom : ROM F}
    {claimed : String → List (Value F) → Prop} (valid : rom.Valid)
    (hname : names "Transcript::ch_sample_field") (table : ClaimTable names claimed N)
    {st : ChallengerState} {ip op r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (claims : CallsClaimed names rom claimed cs)
    (hs : ChRep h st ip op) (ob : ObsFn W "Transcript::ch_sample_ext" [ip, op] h r h' cs) :
    (chSampleExtF N st).ok = 1 ∧ Heap.Extends h h' ∧ RepExtSample h' (chSampleExtF N st) r := by
  obtain ⟨m0, cs0, c0, i0, o0, m1, cs1, c1, i1, o1, m2, cs2, c2, i2, o2, e0, e1, e2, hr, hh,
    hcalls⟩ := MultiStarkSource.Aggregate.Obs.«Transcript::ch_sample_ext».obs ob
  subst hcalls
  obtain ⟨k0, x0, w0⟩ := ch_sample_field_claimed valid hname table
    (claims.mono (by intro c hc; simp only [List.mem_cons, List.mem_append] at hc ⊢; tauto)) hs e0
  obtain ⟨hw0, i0', o0', he0, hc0⟩ := w0
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he0
  obtain ⟨rfl, rfl, rfl⟩ := he0
  obtain ⟨k1, x1, w1⟩ := ch_sample_field_claimed valid hname table
    (claims.mono (by intro c hc; simp only [List.mem_cons, List.mem_append] at hc ⊢; tauto)) hc0 e1
  obtain ⟨hw1, i1', o1', he1, hc1⟩ := w1
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he1
  obtain ⟨rfl, rfl, rfl⟩ := he1
  obtain ⟨k2, x2, w2⟩ := ch_sample_field_claimed valid hname table
    (claims.mono (by intro c hc; simp only [List.mem_cons, List.mem_append] at hc ⊢; tauto)) hc1 e2
  obtain ⟨hw2, i2', o2', he2, hc2⟩ := w2
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he2
  obtain ⟨rfl, rfl, rfl⟩ := he2
  subst hr hh
  rw [chSampleExtF_of_ok k0 k1 k2]
  exact ⟨rfl, x0.trans (x1.trans x2), hw0, hw1, hw2, i2, o2, rfl, hc2⟩

end Refine.Lenient

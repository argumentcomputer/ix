import Ix.Cert.MultiStark.OuterCompiled.ProofsBase

/-! # Compiled Outer Verifier Wire & Claims Proofs (`Ix.Cert.MultiStark.OuterCompiled.ProofsWire`)

Exact equivalence lemmas for indexed `ByteArray` wire decoder combinators (`DecAt`, `DecRel`,
primitive readers, `readMany*`, and `decodeClaims32_eq`). -/

set_option autoImplicit false

namespace Ix.Cert.MultiStark.OuterCompiled

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

section Proofs

/-! ### 10.5 Wire Decoders & Claims -/

private instance : LawfulMonad Decoder where
  map_const := by intros; rfl
  id_map := by
    intro α x; funext bs
    change (match x bs with | some (a, rest) => some (a, rest) | none => none) = x bs
    cases x bs <;> rfl
  seqLeft_eq := by
    intro α β x y; funext bs
    simp only [SeqLeft.seqLeft, Seq.seq, Functor.map, Decoder.bind, Decoder.pure, Function.comp]
    cases x bs with | none => rfl | some p => rcases p with ⟨a, r1⟩; cases y r1 <;> rfl
  seqRight_eq := by
    intro α β x y; funext bs
    simp only [SeqRight.seqRight, Seq.seq, Functor.map, Decoder.bind, Decoder.pure, Function.comp, Function.const]
    cases x bs with
    | none => rfl
    | some p =>
      rcases p with ⟨a, r1⟩; dsimp only
      cases y r1 with | none => rfl | some q => rcases q with ⟨b, r2⟩; rfl
  pure_seq := by
    intro α β g x; funext bs
    simp only [Seq.seq, Functor.map, pure, Decoder.bind, Decoder.pure, Function.comp]
  bind_pure_comp := by
    intro α β f x; funext bs
    simp only [Functor.map, bind, pure, Decoder.bind, Decoder.pure, Function.comp]
  bind_map := by
    intro α β f x; funext bs
    simp only [Seq.seq, Functor.map, bind, Decoder.bind, Decoder.pure, Function.comp]
  pure_bind := by intro α β a f; rfl
  bind_assoc := by
    intro α β γ x f g; funext bs
    simp only [bind, Decoder.bind]
    cases x bs <;> rfl

def suf (bs : ByteArray) (pos : Nat) : List UInt8 :=
  bs.data.toList.drop pos

theorem suf_length (bs : ByteArray) (pos : Nat) :
    (suf bs pos).length = bs.size - pos := by
  unfold suf ByteArray.size
  rw [List.length_drop, Array.length_toList]

private theorem suf_cons (bs : ByteArray) {pos : Nat} (h : pos < bs.size) :
    suf bs pos = bs.get pos h :: suf bs (pos + 1) := by
  unfold suf
  have hi : pos < bs.data.toList.length := by
    rw [Array.length_toList]; exact h
  rw [List.drop_eq_getElem_cons hi]
  rfl

private theorem suf_eq_nil_of_ge (bs : ByteArray) {pos : Nat} (h : bs.size ≤ pos) :
    suf bs pos = [] := by
  unfold suf
  apply List.drop_eq_nil_of_le
  rw [Array.length_toList]; exact h

private theorem suf_eq_nil_iff (bs : ByteArray) {pos : Nat} (h : pos ≤ bs.size) :
    suf bs pos = [] ↔ pos = bs.size := by
  constructor
  · intro hnil
    have hlen := congrArg List.length hnil
    rw [suf_length] at hlen; simp at hlen; omega
  · intro heq; subst heq; exact suf_eq_nil_of_ge bs (Nat.le_refl _)

def DecAt {α β : Type} (emb : β → α) (bs : ByteArray) (pos : Nat)
    (res : Option (α × Nat)) (spec : Option (β × List UInt8)) : Prop :=
  match res, spec with
  | none, none => True
  | some (a, p), some (b, rest) => a = emb b ∧ pos ≤ p ∧ p ≤ bs.size ∧ rest = suf bs p
  | _, _ => False

def DecRel {α β : Type} (emb : β → α)
    (f : ByteArray → Nat → Option (α × Nat)) (d : Wire.Decoder β) : Prop :=
  ∀ (bs : ByteArray) (pos : Nat), DecAt emb bs pos (f bs pos) (d (suf bs pos))

theorem decAt_step {α₁ β₁ α₂ β₂ : Type} {emb₁ : β₁ → α₁} {emb₂ : β₂ → α₂}
    {bs : ByteArray} {pos : Nat}
    {r₁ : Option (α₁ × Nat)} {d₁ : Decoder β₁}
    {res : Option (α₂ × Nat)} {k₂ : β₁ → Decoder β₂}
    (h₁ : DecAt emb₁ bs pos r₁ (d₁ (suf bs pos)))
    (hNone : r₁ = none → res = none)
    (hSome : ∀ b p, pos ≤ p → p ≤ bs.size → r₁ = some (emb₁ b, p) →
      DecAt emb₂ bs p res (k₂ b (suf bs p))) :
    DecAt emb₂ bs pos res ((d₁ >>= k₂) (suf bs pos)) := by
  dsimp only [bind, Decoder.bind]
  cases hr : r₁ with
  | none =>
    rw [hr] at h₁
    rw [hNone hr]
    cases hs : d₁ (suf bs pos) with
    | none => trivial
    | some _ => rw [hs] at h₁; exact False.elim h₁
  | some ap =>
    rcases ap with ⟨a, p⟩; rw [hr] at h₁
    cases hs : d₁ (suf bs pos) with
    | none => rw [hs] at h₁; exact False.elim h₁
    | some br =>
      rcases br with ⟨b, rest⟩; rw [hs] at h₁
      rcases h₁ with ⟨rfl, hpos, hle, rfl⟩
      dsimp only
      have hsub := hSome b p hpos hle hr
      cases hres : res with
      | none =>
        rw [hres] at hsub
        cases hk2 : k₂ b (suf bs p) with
        | none => trivial
        | some _ => rw [hk2] at hsub; exact False.elim hsub
      | some ap2 =>
        rcases ap2 with ⟨a2, p2⟩; rw [hres] at hsub
        cases hk2 : k₂ b (suf bs p) with
        | none => rw [hk2] at hsub; exact False.elim hsub
        | some br2 =>
          rcases br2 with ⟨b2, rest2⟩; rw [hk2] at hsub
          rcases hsub with ⟨rfl, hp2, hle2, rfl⟩
          exact ⟨rfl, Nat.le_trans hpos hp2, hle2, rfl⟩

theorem decAt_pure {α β : Type} {emb : β → α} {bs : ByteArray} {pos : Nat}
    (hle : pos ≤ bs.size) (b : β) :
    DecAt emb bs pos (some (emb b, pos)) ((pure b : Decoder β) (suf bs pos)) :=
  ⟨rfl, Nat.le_refl _, hle, rfl⟩

def finishDec {α : Type} (bs : ByteArray) : Option (α × Nat) → Option α
  | some (a, p) => if p == bs.size then some a else none
  | none => none

theorem decAt_run {α β : Type} (emb : β → α) (bs : ByteArray)
    {res : Option (α × Nat)} {d : Decoder β} :
    DecAt emb bs 0 res (d (suf bs 0)) →
    finishDec bs res = (Decoder.run d bs).map emb := by
  intro h
  unfold finishDec Decoder.run Decoder.runList
  have hsuf0 : suf bs 0 = bs.data.toList := rfl
  rw [hsuf0] at h
  cases res with
  | none =>
    cases hs : d bs.data.toList with
    | none => rfl
    | some _ => rw [hs] at h; exact False.elim h
  | some ap =>
    rcases ap with ⟨a, p⟩
    cases hs : d bs.data.toList with
    | none => rw [hs] at h; exact False.elim h
    | some br =>
      rcases br with ⟨b, rest⟩
      rw [hs] at h
      rcases h with ⟨rfl, _, hle, rfl⟩
      by_cases hp : p = bs.size
      · subst hp
        rw [suf_eq_nil_of_ge bs (Nat.le_refl _)]
        simp
      · have hne : suf bs p ≠ [] := fun hn => hp ((suf_eq_nil_iff bs hle).mp hn)
        have hbf : (p == bs.size) = false := beq_false_of_ne hp
        cases hsp : suf bs p with
        | nil => exact absurd hsp hne
        | cons _ _ => simp [hbf]

theorem uLEAux_minBytes :
    ∀ (k : Nat) (l : List UInt8) (n : Nat) (rest : List UInt8),
      uLEAux k l = some (n, rest) → rest.length + k = l.length
  | 0, l, _, rest, h => by simp [uLEAux] at h; rcases h with ⟨_, rfl⟩; simp
  | k + 1, [], _, _, h => by simp [uLEAux] at h
  | k + 1, b :: bs, n, rest, h => by
    simp only [uLEAux] at h
    cases hu : uLEAux k bs with
    | none => rw [hu] at h; cases h
    | some nr =>
      rw [hu] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩
      have ih := uLEAux_minBytes k bs nr.1 nr.2 hu
      simp only [List.length_cons]; omega

theorem manyAux_minBytes {α : Type} {d : Decoder α} {k : Nat}
    (hk : ∀ l a rest, d l = some (a, rest) → rest.length + k ≤ l.length) :
    ∀ (n : Nat) (acc : Array α) (l : List UInt8) (out : Array α) (rest : List UInt8),
      manyAux d n acc l = some (out, rest) → rest.length + n * k ≤ l.length
  | 0, _, l, _, rest, h => by
    simp [manyAux] at h; rcases h with ⟨_, rfl⟩; simp
  | n + 1, acc, l, out, rest, h => by
    simp only [manyAux] at h
    cases hd : d l with
    | none => rw [hd] at h; cases h
    | some ar =>
      rw [hd] at h
      have h1 := hk l ar.1 ar.2 hd
      have h2 := manyAux_minBytes hk n (acc.push ar.1) ar.2 out rest h
      have : (n + 1) * k = n * k + k := by rw [Nat.succ_mul]
      omega

theorem manyAux_none_of_short {α : Type} {d : Decoder α} {k : Nat}
    (hk : ∀ l a rest, d l = some (a, rest) → rest.length + k ≤ l.length)
    (n : Nat) (acc : Array α) (l : List UInt8) (hshort : n * k > l.length) :
    manyAux d n acc l = none := by
  cases hm : manyAux d n acc l with
  | none => rfl
  | some or =>
    have := manyAux_minBytes hk n acc l or.1 or.2 hm
    omega

theorem readU8_decRel : DecRel id readU8 Wire.u8 := by
  intro bs pos
  unfold readU8 Wire.u8 uLE
  by_cases h : pos < bs.size
  · simp only [h, ↓reduceDIte]
    rw [suf_cons bs h]
    simp only [uLEAux, Nat.mul_zero, Nat.add_zero]
    exact ⟨rfl, by omega, by omega, rfl⟩
  · simp only [h, ↓reduceDIte]
    rw [suf_eq_nil_of_ge bs (by omega)]
    trivial

theorem readU16_decRel : DecRel id readU16 Wire.u16 := by
  intro bs pos
  unfold readU16 Wire.u16 uLE
  by_cases h : pos + 1 < bs.size
  · simp only [h, ↓reduceDIte]
    have h0 : pos < bs.size := by omega
    rw [suf_cons bs h0, suf_cons bs h]
    simp only [uLEAux, Nat.mul_zero, Nat.add_zero]
    exact ⟨rfl, by omega, by omega, rfl⟩
  · simp only [h, ↓reduceDIte]
    by_cases h0 : pos < bs.size
    · rw [suf_cons bs h0, suf_eq_nil_of_ge bs (by omega)]
      trivial
    · rw [suf_eq_nil_of_ge bs (by omega)]
      trivial

private theorem readU32W_decRel : DecRel UInt32.ofNat readU32W Wire.u32 := by
  intro bs pos
  unfold readU32W Wire.u32 uLE
  by_cases h : pos + 3 < bs.size
  · simp only [h, ↓reduceDIte]
    have h0 : pos < bs.size := by omega
    have h1 : pos + 1 < bs.size := by omega
    have h2 : pos + 2 < bs.size := by omega
    rw [suf_cons bs h0, suf_cons bs h1, suf_cons bs h2, suf_cons bs h]
    simp only [uLEAux, Nat.mul_zero, Nat.add_zero]
    refine ⟨?_, by omega, by omega, rfl⟩
    apply UInt32.toNat_inj.mp
    rw [u32_combine4_toNat, uint32_ofNat_toNat_eq]
    have hb0 := (bs.get pos h0).toNat_lt
    have hb1 := (bs.get (pos + 1) h1).toNat_lt
    have hb2 := (bs.get (pos + 2) h2).toNat_lt
    have hb3 := (bs.get (pos + 3) h).toNat_lt
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · simp only [h, ↓reduceDIte]
    by_cases h0 : pos < bs.size
    · rw [suf_cons bs h0]
      by_cases h1 : pos + 1 < bs.size
      · rw [suf_cons bs h1]
        by_cases h2 : pos + 2 < bs.size
        · rw [suf_cons bs h2, suf_eq_nil_of_ge bs (by omega)]
          trivial
        · rw [suf_eq_nil_of_ge bs (by omega)]; trivial
      · rw [suf_eq_nil_of_ge bs (by omega)]; trivial
    · rw [suf_eq_nil_of_ge bs (by omega)]; trivial

theorem uLE4_lt (l : List UInt8) (n : Nat) (rest : List UInt8)
    (h : uLEAux 4 l = some (n, rest)) : n < 2 ^ 32 := by
  cases l with
  | nil => simp [uLEAux] at h
  | cons b0 l1 =>
    cases l1 with
    | nil => simp [uLEAux] at h
    | cons b1 l2 =>
      cases l2 with
      | nil => simp [uLEAux] at h
      | cons b2 l3 =>
        cases l3 with
        | nil => simp [uLEAux] at h
        | cons b3 l4 =>
          simp only [uLEAux, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, _⟩
          have := b0.toNat_lt; have := b1.toNat_lt; have := b2.toNat_lt; have := b3.toNat_lt
          omega

theorem uLE2_lt (l : List UInt8) (n : Nat) (rest : List UInt8)
    (h : uLEAux 2 l = some (n, rest)) : n < 2 ^ 16 := by
  cases l with
  | nil => simp [uLEAux] at h
  | cons b0 l1 =>
    cases l1 with
    | nil => simp [uLEAux] at h
    | cons b1 l2 =>
      simp only [uLEAux, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩
      have := b0.toNat_lt; have := b1.toNat_lt
      omega

private theorem uLE8_eq_split (l : List UInt8) :
    uLEAux 8 l =
      match uLEAux 4 l with
      | none => none
      | some (lo, r1) =>
        match uLEAux 4 r1 with
        | none => none
        | some (hi, r2) => some (lo + 4294967296 * hi, r2) := by
  cases l with
  | nil => rfl
  | cons b0 l1 =>
    cases l1 with
    | nil => rfl
    | cons b1 l2 =>
      cases l2 with
      | nil => rfl
      | cons b2 l3 =>
        cases l3 with
        | nil => rfl
        | cons b3 l4 =>
          cases l4 with
          | nil => rfl
          | cons b4 l5 =>
            cases l5 with
            | nil => rfl
            | cons b5 l6 =>
              cases l6 with
              | nil => rfl
              | cons b6 l7 =>
                cases l7 with
                | nil => rfl
                | cons b7 l8 =>
                  simp only [uLEAux, Option.some.injEq, Prod.mk.injEq]
                  exact ⟨by omega, trivial⟩

theorem decAt_step_u32W {α₂ β₂ : Type} {emb₂ : β₂ → α₂}
    {bs : ByteArray} {pos : Nat}
    {res : Option (α₂ × Nat)} {k₂ : Nat → Decoder β₂}
    (hNone : readU32W bs pos = none → res = none)
    (hSome : ∀ n p, n < 2 ^ 32 → pos ≤ p → p ≤ bs.size → readU32W bs pos = some (UInt32.ofNat n, p) →
      DecAt emb₂ bs p res (k₂ n (suf bs p))) :
    DecAt emb₂ bs pos res ((Wire.u32 >>= k₂) (suf bs pos)) := by
  dsimp only [bind, Decoder.bind]
  have h1 := readU32W_decRel bs pos
  cases hr : readU32W bs pos with
  | none =>
    rw [hr] at h1; rw [hNone hr]
    cases hs : Wire.u32 (suf bs pos) with | none => trivial | some _ => rw [hs] at h1; exact False.elim h1
  | some wp =>
    rcases wp with ⟨w, p⟩; rw [hr] at h1
    cases hs : Wire.u32 (suf bs pos) with
    | none => rw [hs] at h1; exact False.elim h1
    | some nr =>
      rcases nr with ⟨n, rest⟩; rw [hs] at h1
      rcases h1 with ⟨rfl, hpos, hle, rfl⟩
      dsimp only
      have hsub := hSome n p (uLE4_lt _ _ _ hs) hpos hle hr
      cases hres : res with
      | none =>
        rw [hres] at hsub
        cases hk2 : k₂ n (suf bs p) with | none => trivial | some _ => rw [hk2] at hsub; exact False.elim hsub
      | some ap2 =>
        rcases ap2 with ⟨a2, p2⟩; rw [hres] at hsub
        cases hk2 : k₂ n (suf bs p) with
        | none => rw [hk2] at hsub; exact False.elim hsub
        | some br2 =>
          rcases br2 with ⟨b2, rest2⟩; rw [hk2] at hsub
          rcases hsub with ⟨rfl, hp2, hle2, rfl⟩
          exact ⟨rfl, Nat.le_trans hpos hp2, hle2, rfl⟩

theorem decAt_step_id {β₁ α₂ β₂ : Type} {emb₂ : β₂ → α₂}
    {bs : ByteArray} {pos : Nat}
    {r₁ : Option (β₁ × Nat)} {d₁ : Decoder β₁}
    {res : Option (α₂ × Nat)} {k₂ : β₁ → Decoder β₂}
    (h₁ : DecAt id bs pos r₁ (d₁ (suf bs pos)))
    (hNone : r₁ = none → res = none)
    (hSome : ∀ b p, pos ≤ p → p ≤ bs.size → r₁ = some (b, p) →
      DecAt emb₂ bs p res (k₂ b (suf bs p))) :
    DecAt emb₂ bs pos res ((d₁ >>= k₂) (suf bs pos)) :=
  decAt_step h₁ hNone hSome

theorem decAt_step_u16 {α₂ β₂ : Type} {emb₂ : β₂ → α₂}
    {bs : ByteArray} {pos : Nat}
    {res : Option (α₂ × Nat)} {k₂ : Nat → Decoder β₂}
    (hNone : readU16 bs pos = none → res = none)
    (hSome : ∀ n p, n < 2 ^ 16 → pos ≤ p → p ≤ bs.size → readU16 bs pos = some (n, p) →
      DecAt emb₂ bs p res (k₂ n (suf bs p))) :
    DecAt emb₂ bs pos res ((Wire.u16 >>= k₂) (suf bs pos)) := by
  dsimp only [bind, Decoder.bind]
  have h1 := readU16_decRel bs pos
  cases hr : readU16 bs pos with
  | none =>
    rw [hr] at h1; rw [hNone hr]
    cases hs : Wire.u16 (suf bs pos) with | none => trivial | some _ => rw [hs] at h1; exact False.elim h1
  | some np =>
    rcases np with ⟨n, p⟩; rw [hr] at h1
    cases hs : Wire.u16 (suf bs pos) with
    | none => rw [hs] at h1; exact False.elim h1
    | some nr =>
      rcases nr with ⟨n', rest⟩; rw [hs] at h1
      rcases h1 with ⟨rfl, hpos, hle, rfl⟩
      dsimp only
      have hsub := hSome n p (uLE2_lt _ _ _ hs) hpos hle hr
      cases hres : res with
      | none =>
        rw [hres] at hsub
        cases hk2 : k₂ n (suf bs p) with | none => trivial | some _ => rw [hk2] at hsub; exact False.elim hsub
      | some ap2 =>
        rcases ap2 with ⟨a2, p2⟩; rw [hres] at hsub
        cases hk2 : k₂ n (suf bs p) with
        | none => rw [hk2] at hsub; exact False.elim hsub
        | some br2 =>
          rcases br2 with ⟨b2, rest2⟩; rw [hk2] at hsub
          rcases hsub with ⟨rfl, hp2, hle2, rfl⟩
          exact ⟨rfl, Nat.le_trans hpos hp2, hle2, rfl⟩

theorem readU32_decRel : DecRel id readU32 Wire.u32 := by
  intro bs pos
  unfold readU32
  have h := readU32W_decRel bs pos
  cases hr : readU32W bs pos with
  | none =>
    rw [hr] at h
    cases hs : Wire.u32 (suf bs pos) with
    | none => trivial
    | some _ => rw [hs] at h; exact False.elim h
  | some wp =>
    rcases wp with ⟨w, p⟩; rw [hr] at h
    cases hs : Wire.u32 (suf bs pos) with
    | none => rw [hs] at h; exact False.elim h
    | some nr =>
      rcases nr with ⟨n, rest⟩; rw [hs] at h
      rcases h with ⟨rfl, h1, h2, rfl⟩
      have hlt : n < 2 ^ 32 := uLE4_lt _ _ _ hs
      exact ⟨by rw [uint32_ofNat_toNat_eq, Nat.mod_eq_of_lt hlt]; rfl, h1, h2, rfl⟩

theorem feltOfNat?_u64 (lo hi : UInt32) :
    feltOfNat? (lo.toNat + 4294967296 * hi.toNat) =
      Goldilocks.ofCanonical? (lo.toUInt64 ||| (hi.toUInt64 <<< 32)) := by
  unfold feltOfNat? Goldilocks.ofCanonical?
  have hpack := u64_pack_toNat lo hi
  have h42 : (4294967296 : Nat) = 2 ^ 32 := rfl
  have hval : (lo.toUInt64 ||| (hi.toUInt64 <<< 32)).toNat = lo.toNat + 4294967296 * hi.toNat := by
    rw [hpack, h42, Nat.mul_comm]
  have hlt64 : lo.toNat + 4294967296 * hi.toNat < 2 ^ 64 := by
    have := lo.toNat_lt; have := hi.toNat_lt; omega
  have hu64 : UInt64.ofNat (lo.toNat + 4294967296 * hi.toNat) = lo.toUInt64 ||| (hi.toUInt64 <<< 32) := by
    apply UInt64.toNat_inj.mp
    rw [uint64_ofNat_toNat_eq, Nat.mod_eq_of_lt hlt64, hval]
  have hord : Goldilocks.order = (0xFFFFFFFF00000001 : UInt64).toNat := by decide
  rw [hu64]
  by_cases hlt : lo.toUInt64 ||| (hi.toUInt64 <<< 32) < (0xFFFFFFFF00000001 : UInt64)
  · have hltNat : lo.toNat + 4294967296 * hi.toNat < Goldilocks.order := by
      rw [hord, ← hval]; exact UInt64.lt_iff_toNat_lt.mp hlt
    simp [hlt, hltNat]
  · have hgeNat : ¬ (lo.toNat + 4294967296 * hi.toNat < Goldilocks.order) := by
      rw [hord, ← hval]
      intro hltN; exact hlt (UInt64.lt_iff_toNat_lt.mpr hltN)
    simp [hlt, hgeNat]

theorem u64_eq_split_bind {α : Type} (k : Nat → Decoder α) (l : List UInt8) :
    (Wire.u64 >>= k) l =
      (Wire.u32 >>= fun lo => Wire.u32 >>= fun hi => k (lo + 4294967296 * hi)) l := by
  simp only [bind, Decoder.bind, Wire.u64, Wire.u32, uLE, uLE8_eq_split]
  cases uLEAux 4 l with
  | none => rfl
  | some p1 =>
    rcases p1 with ⟨lo, r1⟩; dsimp only
    cases uLEAux 4 r1 with
    | none => rfl
    | some p2 => rcases p2 with ⟨hi, r2⟩; rfl

theorem readF32_decRel : DecRel ofG readF32 Wire.felt := by
  intro bs pos
  unfold readF32 Wire.felt
  rw [u64_eq_split_bind]
  refine decAt_step_u32W (fun h => by rw [h]) fun loN p1 hloLt _ _ h1 => ?_
  rw [h1]; dsimp only
  refine decAt_step_u32W (fun h => by rw [h]) fun hiN p2 hhiLt _ hp2 h2 => ?_
  rw [h2]; dsimp only
  have hloNat : (UInt32.ofNat loN).toNat = loN := by
    rw [uint32_ofNat_toNat_eq, Nat.mod_eq_of_lt hloLt]
  have hhiNat : (UInt32.ofNat hiN).toNat = hiN := by
    rw [uint32_ofNat_toNat_eq, Nat.mod_eq_of_lt hhiLt]
  rw [F32.ofCanonical?_eq, ← feltOfNat?_u64, hloNat, hhiNat]
  cases feltOfNat? (loN + 4294967296 * hiN) with
  | none => trivial
  | some g => exact decAt_pure hp2 g

private theorem readE32_decRel : DecRel ofE readE32 Wire.ext3 := by
  intro bs pos
  unfold readE32 Wire.ext3
  refine decAt_step (readF32_decRel bs pos) (fun h => by rw [h]) fun c0 p1 _ _ h1 => ?_
  rw [h1]; dsimp only
  refine decAt_step (readF32_decRel bs p1) (fun h => by rw [h]) fun c1 p2 _ _ h2 => ?_
  rw [h2]; dsimp only
  refine decAt_step (readF32_decRel bs p2) (fun h => by rw [h]) fun c2 p3 _ hp3 h3 => ?_
  rw [h3]; dsimp only
  exact decAt_pure hp3 ({ c0, c1, c2 } : GoldilocksExt3)

private theorem word32At_eq_uLE4 (bs : ByteArray) {pos : Nat} (h : pos + 3 < bs.size) :
    ∃ n, Wire.u32 (suf bs pos) = some (n, suf bs (pos + 4)) ∧ word32At bs pos = UInt32.ofNat n := by
  have hrel := readU32W_decRel bs pos
  have hread : readU32W bs pos = some (word32At bs pos, pos + 4) := by
    unfold readU32W word32At byteAt
    have h0 : pos < bs.size := by omega
    have h1 : pos + 1 < bs.size := by omega
    have h2 : pos + 2 < bs.size := by omega
    simp [h, h0, h1, h2]
  rw [hread] at hrel
  cases hu : Wire.u32 (suf bs pos) with
  | none => rw [hu] at hrel; exact False.elim hrel
  | some nr =>
    rcases nr with ⟨n, rest⟩; rw [hu] at hrel
    rcases hrel with ⟨hw, _, _, rfl⟩
    exact ⟨n, rfl, hw⟩

theorem readDigest_decRel : DecRel id readDigest Wire.digest := by
  intro bs pos
  unfold readDigest Wire.digest
  simp only [bind, Decoder.bind, pure, Decoder.pure]
  by_cases h : pos + 32 ≤ bs.size
  · simp only [h, ↓reduceIte]
    obtain ⟨n0, hs0, hw0⟩ := word32At_eq_uLE4 bs (pos := pos) (by omega)
    obtain ⟨n1, hs1, hw1⟩ := word32At_eq_uLE4 bs (pos := pos + 4) (by omega)
    obtain ⟨n2, hs2, hw2⟩ := word32At_eq_uLE4 bs (pos := pos + 8) (by omega)
    obtain ⟨n3, hs3, hw3⟩ := word32At_eq_uLE4 bs (pos := pos + 12) (by omega)
    obtain ⟨n4, hs4, hw4⟩ := word32At_eq_uLE4 bs (pos := pos + 16) (by omega)
    obtain ⟨n5, hs5, hw5⟩ := word32At_eq_uLE4 bs (pos := pos + 20) (by omega)
    obtain ⟨n6, hs6, hw6⟩ := word32At_eq_uLE4 bs (pos := pos + 24) (by omega)
    obtain ⟨n7, hs7, hw7⟩ := word32At_eq_uLE4 bs (pos := pos + 28) (by omega)
    rw [hs0]; dsimp only
    rw [hs1]; dsimp only
    rw [hs2]; dsimp only
    rw [hs3]; dsimp only
    rw [hs4]; dsimp only
    rw [hs5]; dsimp only
    rw [hs6]; dsimp only
    rw [hs7]; dsimp only
    exact ⟨by simp [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7], by omega, h, rfl⟩
  · simp only [h, ↓reduceIte]
    have hlen : (suf bs pos).length < 32 := by rw [suf_length]; omega
    cases s0 : Wire.u32 (suf bs pos) with
    | none => trivial
    | some p0 =>
      rcases p0 with ⟨_, r0⟩; dsimp only; have l0 := uLEAux_minBytes 4 _ _ _ s0
      cases s1 : Wire.u32 r0 with
      | none => trivial
      | some p1 =>
        rcases p1 with ⟨_, r1⟩; dsimp only; have l1 := uLEAux_minBytes 4 _ _ _ s1
        cases s2 : Wire.u32 r1 with
        | none => trivial
        | some p2 =>
          rcases p2 with ⟨_, r2⟩; dsimp only; have l2 := uLEAux_minBytes 4 _ _ _ s2
          cases s3 : Wire.u32 r2 with
          | none => trivial
          | some p3 =>
            rcases p3 with ⟨_, r3⟩; dsimp only; have l3 := uLEAux_minBytes 4 _ _ _ s3
            cases s4 : Wire.u32 r3 with
            | none => trivial
            | some p4 =>
              rcases p4 with ⟨_, r4⟩; dsimp only; have l4 := uLEAux_minBytes 4 _ _ _ s4
              cases s5 : Wire.u32 r4 with
              | none => trivial
              | some p5 =>
                rcases p5 with ⟨_, r5⟩; dsimp only; have l5 := uLEAux_minBytes 4 _ _ _ s5
                cases s6 : Wire.u32 r5 with
                | none => trivial
                | some p6 =>
                  rcases p6 with ⟨_, r6⟩; dsimp only; have l6 := uLEAux_minBytes 4 _ _ _ s6
                  cases s7 : Wire.u32 r6 with
                  | none => trivial
                  | some p7 =>
                    rcases p7 with ⟨_, r7⟩; dsimp only; have l7 := uLEAux_minBytes 4 _ _ _ s7
                    omega

theorem felt_minBytes (l : List UInt8) (a : Goldilocks) (rest : List UInt8)
    (h : Wire.felt l = some (a, rest)) : rest.length + 8 ≤ l.length := by
  unfold Wire.felt at h
  simp only [bind, Decoder.bind] at h
  cases hu : Wire.u64 l with
  | none => rw [hu] at h; cases h
  | some nr =>
    rcases nr with ⟨n, r0⟩; rw [hu] at h; dsimp only at h
    have hlen := uLEAux_minBytes 8 l n r0 hu
    cases hf : feltOfNat? n with
    | none => rw [hf] at h; cases h
    | some g =>
      rw [hf] at h; injection h with h'; injection h' with _ hr; subst hr
      omega

theorem ext3_minBytes (l : List UInt8) (e : GoldilocksExt3) (rest : List UInt8)
    (h : Wire.ext3 l = some (e, rest)) : rest.length + 24 ≤ l.length := by
  unfold Wire.ext3 at h
  simp only [bind, Decoder.bind, pure, Decoder.pure] at h
  cases h0 : Wire.felt l with
  | none => rw [h0] at h; cases h
  | some p0 =>
    rcases p0 with ⟨_, r0⟩; rw [h0] at h; dsimp only at h; have l0 := felt_minBytes _ _ _ h0
    cases h1 : Wire.felt r0 with
    | none => rw [h1] at h; cases h
    | some p1 =>
      rcases p1 with ⟨_, r1⟩; rw [h1] at h; dsimp only at h; have l1 := felt_minBytes _ _ _ h1
      cases h2 : Wire.felt r1 with
      | none => rw [h2] at h; cases h
      | some p2 =>
        rcases p2 with ⟨_, r2⟩; rw [h2] at h; dsimp only at h; have l2 := felt_minBytes _ _ _ h2
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩; omega

theorem digest_minBytes (l : List UInt8) (d : Digest) (rest : List UInt8)
    (h : Wire.digest l = some (d, rest)) : rest.length + 32 ≤ l.length := by
  unfold Wire.digest at h
  simp only [bind, Decoder.bind, pure, Decoder.pure] at h
  cases h0 : Wire.u32 l with
  | none => rw [h0] at h; cases h
  | some p0 =>
    rcases p0 with ⟨_, r0⟩; rw [h0] at h; dsimp only at h; have l0 := uLEAux_minBytes 4 _ _ _ h0
    cases h1 : Wire.u32 r0 with
    | none => rw [h1] at h; cases h
    | some p1 =>
      rcases p1 with ⟨_, r1⟩; rw [h1] at h; dsimp only at h; have l1 := uLEAux_minBytes 4 _ _ _ h1
      cases h2 : Wire.u32 r1 with
      | none => rw [h2] at h; cases h
      | some p2 =>
        rcases p2 with ⟨_, r2⟩; rw [h2] at h; dsimp only at h; have l2 := uLEAux_minBytes 4 _ _ _ h2
        cases h3 : Wire.u32 r2 with
        | none => rw [h3] at h; cases h
        | some p3 =>
          rcases p3 with ⟨_, r3⟩; rw [h3] at h; dsimp only at h; have l3 := uLEAux_minBytes 4 _ _ _ h3
          cases h4 : Wire.u32 r3 with
          | none => rw [h4] at h; cases h
          | some p4 =>
            rcases p4 with ⟨_, r4⟩; rw [h4] at h; dsimp only at h; have l4 := uLEAux_minBytes 4 _ _ _ h4
            cases h5 : Wire.u32 r4 with
            | none => rw [h5] at h; cases h
            | some p5 =>
              rcases p5 with ⟨_, r5⟩; rw [h5] at h; dsimp only at h; have l5 := uLEAux_minBytes 4 _ _ _ h5
              cases h6 : Wire.u32 r5 with
              | none => rw [h6] at h; cases h
              | some p6 =>
                rcases p6 with ⟨_, r6⟩; rw [h6] at h; dsimp only at h; have l6 := uLEAux_minBytes 4 _ _ _ h6
                cases h7 : Wire.u32 r6 with
                | none => rw [h7] at h; cases h
                | some p7 =>
                  rcases p7 with ⟨_, r7⟩; rw [h7] at h; dsimp only at h; have l7 := uLEAux_minBytes 4 _ _ _ h7
                  simp only [Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨_, rfl⟩; omega

theorem readMany_decAt_generic {α β : Type} (emb : β → α)
    (readOne : ByteArray → Nat → Option (α × Nat)) (decOne : Decoder β)
    (hOne : DecRel emb readOne decOne)
    (readMany : ByteArray → Nat → Nat → Array α → Option (Array α × Nat))
    (hZero : ∀ bs pos acc, readMany bs 0 pos acc = some (acc, pos))
    (hNone : ∀ bs n pos acc, readOne bs pos = none → readMany bs (n + 1) pos acc = none)
    (hSome : ∀ bs n pos acc v p, readOne bs pos = some (v, p) →
      readMany bs (n + 1) pos acc = readMany bs n p (acc.push v)) :
    ∀ (bs : ByteArray) (n pos : Nat) (acc : Array β), pos ≤ bs.size →
      DecAt (Array.map emb) bs pos (readMany bs n pos (acc.map emb))
        (manyAux decOne n acc (suf bs pos))
  | bs, 0, pos, acc, hle => by
    rw [hZero]; simp only [manyAux]
    exact ⟨rfl, Nat.le_refl _, hle, rfl⟩
  | bs, n + 1, pos, acc, hle => by
    simp only [manyAux]
    have h1 := hOne bs pos
    cases hr : readOne bs pos with
    | none =>
      rw [hr] at h1; rw [hNone bs n pos _ hr]
      cases hs : decOne (suf bs pos) with | none => trivial | some _ => rw [hs] at h1; exact False.elim h1
    | some vp =>
      rcases vp with ⟨v, p⟩; rw [hr] at h1
      cases hs : decOne (suf bs pos) with
      | none => rw [hs] at h1; exact False.elim h1
      | some br =>
        rcases br with ⟨b, rest⟩; rw [hs] at h1
        rcases h1 with ⟨rfl, hpos, hple, rfl⟩
        rw [hSome bs n pos _ _ _ hr]; dsimp only
        have hpush : (acc.map emb).push (emb b) = (acc.push b).map emb := by simp [Array.map_push]
        rw [hpush]
        have ih := readMany_decAt_generic emb readOne decOne hOne readMany hZero hNone hSome bs n p (acc.push b) hple
        cases hm : readMany bs n p ((acc.push b).map emb) with
        | none =>
          rw [hm] at ih
          cases hms : manyAux decOne n (acc.push b) (suf bs p) with | none => trivial | some _ => rw [hms] at ih; exact False.elim ih
        | some or =>
          rcases or with ⟨out, p'⟩; rw [hm] at ih
          cases hms : manyAux decOne n (acc.push b) (suf bs p) with
          | none => rw [hms] at ih; exact False.elim ih
          | some sr =>
            rcases sr with ⟨sout, srest⟩; rw [hms] at ih
            rcases ih with ⟨rfl, hp', hple', rfl⟩
            exact ⟨rfl, Nat.le_trans hpos hp', hple', rfl⟩

theorem array_emptyWithCapacity_map {α β : Type} (f : α → β) (n : Nat) :
    Array.emptyWithCapacity n = (#[] : Array α).map f := by
  apply Array.toList_inj.mp; simp [Array.emptyWithCapacity]

theorem array_map_id_eq {α : Type} : (Array.map (id : α → α)) = id := by
  funext a; exact Array.map_id a

theorem readManyU8_decRel (n : Nat) (bs : ByteArray) {pos : Nat} (hle : pos ≤ bs.size) :
    DecAt id bs pos (readManyU8 bs n pos (Array.emptyWithCapacity n)) (many Wire.u8 n (suf bs pos)) := by
  have h := readMany_decAt_generic id readU8 Wire.u8 readU8_decRel readManyU8
    (fun _ _ _ => rfl) (fun _ _ _ _ h => by unfold readManyU8; rw [h])
    (fun _ _ _ _ _ _ h => by conv => lhs; unfold readManyU8; rw [h]) bs n pos #[] hle
  rw [← array_emptyWithCapacity_map id n, array_map_id_eq] at h
  exact h

theorem readManyU16_decRel (n : Nat) (bs : ByteArray) {pos : Nat} (hle : pos ≤ bs.size) :
    DecAt id bs pos (readManyU16 bs n pos (Array.emptyWithCapacity n)) (many Wire.u16 n (suf bs pos)) := by
  have h := readMany_decAt_generic id readU16 Wire.u16 readU16_decRel readManyU16
    (fun _ _ _ => rfl) (fun _ _ _ _ h => by unfold readManyU16; rw [h])
    (fun _ _ _ _ _ _ h => by conv => lhs; unfold readManyU16; rw [h]) bs n pos #[] hle
  rw [← array_emptyWithCapacity_map id n, array_map_id_eq] at h
  exact h

theorem readManyF32_decRel (n : Nat) (bs : ByteArray) {pos : Nat} (hle : pos ≤ bs.size) :
    DecAt (Array.map ofG) bs pos (readManyF32 bs n pos (Array.emptyWithCapacity n))
      (many Wire.felt n (suf bs pos)) := by
  have h := readMany_decAt_generic ofG readF32 Wire.felt readF32_decRel readManyF32
    (fun _ _ _ => rfl) (fun _ _ _ _ h => by unfold readManyF32; rw [h])
    (fun _ _ _ _ _ _ h => by conv => lhs; unfold readManyF32; rw [h]) bs n pos #[] hle
  rw [← array_emptyWithCapacity_map ofG n] at h
  exact h

theorem readManyE32_decRel (n : Nat) (bs : ByteArray) {pos : Nat} (hle : pos ≤ bs.size) :
    DecAt (Array.map ofE) bs pos (readManyE32 bs n pos (Array.emptyWithCapacity n))
      (many Wire.ext3 n (suf bs pos)) := by
  have h := readMany_decAt_generic ofE readE32 Wire.ext3 readE32_decRel readManyE32
    (fun _ _ _ => rfl) (fun _ _ _ _ h => by unfold readManyE32; rw [h])
    (fun _ _ _ _ _ _ h => by conv => lhs; unfold readManyE32; rw [h]) bs n pos #[] hle
  rw [← array_emptyWithCapacity_map ofE n] at h
  exact h

theorem readManyDigest_decRel (n : Nat) (bs : ByteArray) {pos : Nat} (hle : pos ≤ bs.size) :
    DecAt id bs pos (readManyDigest bs n pos (Array.emptyWithCapacity n))
      (many Wire.digest n (suf bs pos)) := by
  have h := readMany_decAt_generic id readDigest Wire.digest readDigest_decRel readManyDigest
    (fun _ _ _ => rfl) (fun _ _ _ _ h => by unfold readManyDigest; rw [h])
    (fun _ _ _ _ _ _ h => by conv => lhs; unfold readManyDigest; rw [h]) bs n pos #[] hle
  rw [← array_emptyWithCapacity_map id n, array_map_id_eq] at h
  exact h

private theorem readVecLen_spec (bs : ByteArray) (pos : Nat) :
    match readVecLen bs pos, Wire.u64 (suf bs pos) with
    | none, none => True
    | none, some (n, rest) => n > rest.length
    | some (n, p), some (n', rest) => n = n' ∧ pos ≤ p ∧ p ≤ bs.size ∧ rest = suf bs p ∧ n ≤ bs.size - p
    | some _, none => False := by
  unfold readVecLen Wire.u64 uLE
  rw [uLE8_eq_split]
  have h1 := readU32W_decRel bs pos
  unfold Wire.u32 uLE at h1
  cases hr1 : readU32W bs pos with
  | none =>
    rw [hr1] at h1
    cases hs1 : uLEAux 4 (suf bs pos) with
    | none => trivial
    | some _ => rw [hs1] at h1; exact False.elim h1
  | some p1 =>
    rcases p1 with ⟨lo, pos1⟩; rw [hr1] at h1
    cases hs1 : uLEAux 4 (suf bs pos) with
    | none => rw [hs1] at h1; exact False.elim h1
    | some sr1 =>
      rcases sr1 with ⟨loN, rest1⟩; rw [hs1] at h1
      rcases h1 with ⟨rfl, hpos1, hle1, rfl⟩
      dsimp only
      have hloLt : loN < 2 ^ 32 := uLE4_lt _ _ _ hs1
      have hloNat : (UInt32.ofNat loN).toNat = loN := by
        rw [uint32_ofNat_toNat_eq, Nat.mod_eq_of_lt hloLt]
      have h2 := readU32W_decRel bs pos1
      unfold Wire.u32 uLE at h2
      cases hr2 : readU32W bs pos1 with
      | none =>
        rw [hr2] at h2
        cases hs2 : uLEAux 4 (suf bs pos1) with
        | none => trivial
        | some _ => rw [hs2] at h2; exact False.elim h2
      | some p2 =>
        rcases p2 with ⟨hi, pos2⟩; rw [hr2] at h2
        cases hs2 : uLEAux 4 (suf bs pos1) with
        | none => rw [hs2] at h2; exact False.elim h2
        | some sr2 =>
          rcases sr2 with ⟨hiN, rest2⟩; rw [hs2] at h2
          rcases h2 with ⟨rfl, hpos2, hle2, rfl⟩
          have hhiLt : hiN < 2 ^ 32 := uLE4_lt _ _ _ hs2
          have hhiNat : (UInt32.ofNat hiN).toNat = hiN := by
            rw [uint32_ofNat_toNat_eq, Nat.mod_eq_of_lt hhiLt]
          dsimp only
          rw [hloNat, hhiNat]
          have hlen : (suf bs pos2).length = bs.size - pos2 := suf_length bs pos2
          by_cases hgt : hiN > (bs.size - pos2) / 4294967296
          · simp only [hgt, ↓reduceIte]; omega
          · simp only [hgt, ↓reduceIte]
            by_cases heq : hiN = (bs.size - pos2) / 4294967296 ∧ loN > (bs.size - pos2) % 4294967296
            · have hb : ((hiN == (bs.size - pos2) / 4294967296) && decide (loN > (bs.size - pos2) % 4294967296)) = true := by
                simp [heq.1, heq.2]
              simp only [hb, ↓reduceIte]; omega
            · have hb : ((hiN == (bs.size - pos2) / 4294967296) && decide (loN > (bs.size - pos2) % 4294967296)) = false := by
                cases h1 : (hiN == (bs.size - pos2) / 4294967296)
                · rfl
                · have heq1 : hiN = (bs.size - pos2) / 4294967296 := beq_iff_eq.mp h1
                  simp only [Bool.true_and, decide_eq_false_iff_not]; omega
              simp only [hb, Bool.false_eq_true, ↓reduceIte]
              exact ⟨trivial, by omega, hle2, trivial, by omega⟩

private theorem vecFelt_minBytes (l : List UInt8) (a : Array Goldilocks) (rest : List UInt8)
    (h : Wire.vec Wire.felt l = some (a, rest)) : rest.length + 8 ≤ l.length := by
  unfold Wire.vec at h
  simp only [bind, Decoder.bind] at h
  cases hu : Wire.u64 l with
  | none => rw [hu] at h; cases h
  | some nr =>
    rcases nr with ⟨n, r⟩; rw [hu] at h; dsimp only at h
    have l1 := uLEAux_minBytes 8 l n r hu
    have l2 := manyAux_minBytes felt_minBytes n #[] r a rest h
    omega

private theorem decAt_vecLen_many {α β : Type} {emb : β → α}
    {bs : ByteArray} {pos k : Nat} (hkpos : 1 ≤ k)
    {readMany : Nat → Nat → Option (Array α × Nat)} {d : Decoder β}
    (hk : ∀ l b rest, d l = some (b, rest) → rest.length + k ≤ l.length)
    (hmany : ∀ n p, p ≤ bs.size → DecAt (Array.map emb) bs p (readMany n p) (many d n (suf bs p))) :
    DecAt (Array.map emb) bs pos
      (match readVecLen bs pos with
       | none => none
       | some (n, p1) => if n * k > bs.size - p1 then none else readMany n p1)
      (Wire.vec d (suf bs pos)) := by
  unfold Wire.vec
  simp only [bind, Decoder.bind]
  have hvl := readVecLen_spec bs pos
  cases hr : readVecLen bs pos with
  | none =>
    rw [hr] at hvl
    cases hu : Wire.u64 (suf bs pos) with
    | none => trivial
    | some nr =>
      rcases nr with ⟨n, r⟩; rw [hu] at hvl; dsimp only
      have hmul : n * k ≥ n := by
        have := Nat.mul_le_mul_left n hkpos; simpa using this
      have hnone : many d n r = none :=
        manyAux_none_of_short hk n #[] r (by omega)
      rw [hnone]; trivial
  | some np =>
    rcases np with ⟨n, p1⟩; rw [hr] at hvl
    cases hu : Wire.u64 (suf bs pos) with
    | none => rw [hu] at hvl; exact False.elim hvl
    | some nr =>
      rcases nr with ⟨n', rest1⟩; rw [hu] at hvl
      rcases hvl with ⟨rfl, hp1, hle1, rfl, _⟩
      dsimp only
      by_cases hshort : n * k > bs.size - p1
      · simp only [hshort, ↓reduceIte]
        have hnone : many d n (suf bs p1) = none :=
          manyAux_none_of_short hk n #[] (suf bs p1) (by rw [suf_length]; omega)
        rw [hnone]; trivial
      · simp only [hshort, ↓reduceIte]
        have hm := hmany n p1 hle1
        cases r2 : readMany n p1 with
        | none =>
          rw [r2] at hm
          cases s2 : many d n (suf bs p1) with | none => trivial | some _ => rw [s2] at hm; exact False.elim hm
        | some cp =>
          rcases cp with ⟨c, p2⟩; rw [r2] at hm
          cases s2 : many d n (suf bs p1) with
          | none => rw [s2] at hm; exact False.elim hm
          | some cr =>
            rcases cr with ⟨c', rest2⟩; rw [s2] at hm
            rcases hm with ⟨rfl, hp2, hle2, rfl⟩
            exact ⟨rfl, by omega, hle2, rfl⟩

private theorem readClaimOne_decRel :
    DecRel (Array.map ofG)
      (fun bs pos =>
        match readVecLen bs pos with
        | none => none
        | some (m, p1) =>
          if m * 8 > bs.size - p1 then none
          else readManyF32 bs m p1 (Array.emptyWithCapacity m))
      (Wire.vec Wire.felt) :=
  fun bs pos => decAt_vecLen_many (k := 8) (by omega) felt_minBytes (fun m _ hp => readManyF32_decRel m bs hp)

theorem decodeClaims32_eq (bs : ByteArray) :
    decodeClaims32 bs = (Wire.decodeClaims bs).map (Array.map (Array.map ofG)) := by
  unfold decodeClaims32 Wire.decodeClaims Wire.claims
  have hmany : ∀ n p, p ≤ bs.size →
      DecAt (Array.map (Array.map ofG)) bs p
        (readClaimVec bs n p (Array.emptyWithCapacity n))
        (many (Wire.vec Wire.felt) n (suf bs p)) := by
    intro n p hp
    have h := readMany_decAt_generic (Array.map ofG) _ (Wire.vec Wire.felt) readClaimOne_decRel
      readClaimVec (fun _ _ _ => rfl)
      (fun bs n pos acc h => by
        conv => lhs; unfold readClaimVec
        cases hr : readVecLen bs pos with
        | none => rfl
        | some mp =>
          rcases mp with ⟨m, p1⟩; rw [hr] at h; dsimp only at h ⊢
          by_cases hs : m * 8 > bs.size - p1
          · simp [hs]
          · simp only [hs, ↓reduceIte] at h ⊢; rw [h])
      (fun bs n pos acc v p h => by
        conv => lhs; unfold readClaimVec
        cases hr : readVecLen bs pos with
        | none => rw [hr] at h; cases h
        | some mp =>
          rcases mp with ⟨m, p1⟩; rw [hr] at h; dsimp only at h ⊢
          by_cases hs : m * 8 > bs.size - p1
          · simp [hs] at h
          · simp only [hs, ↓reduceIte] at h ⊢; rw [h])
      bs n p #[] hp
    rw [← array_emptyWithCapacity_map (Array.map ofG) n] at h
    exact h
  have hdec := decAt_vecLen_many (bs := bs) (pos := 0) (k := 8) (by omega) vecFelt_minBytes hmany
  have hrun := decAt_run (Array.map (Array.map ofG)) bs hdec
  have heq : (match readVecLen bs 0 with
      | none => none
      | some (n, p1) => if n * 8 > bs.size - p1 then none
        else match readClaimVec bs n p1 (Array.emptyWithCapacity n) with
          | some (cs, p2) => if p2 == bs.size then some cs else none | none => none) =
      finishDec bs (match readVecLen bs 0 with
        | none => none
        | some (n, p1) => if n * 8 > bs.size - p1 then none else readClaimVec bs n p1 (Array.emptyWithCapacity n)) := by
    cases readVecLen bs 0 with | none => rfl | some np =>
    rcases np with ⟨n, p1⟩; dsimp only; split
    · rfl
    · cases readClaimVec bs n p1 (Array.emptyWithCapacity n) with | none => rfl | some cp => rcases cp with ⟨cs, p2⟩; rfl
  exact heq.trans hrun

theorem decAt_step_short_many {α β α₂ β₂ : Type} {emb : β → α} {emb₂ : β₂ → α₂}
    {bs : ByteArray} {pos n k : Nat}
    {readMany : Option (Array α × Nat)} {d : Decoder β}
    {res : Option (α₂ × Nat)} {k₂ : Array β → Decoder β₂}
    (hk : ∀ l b rest, d l = some (b, rest) → rest.length + k ≤ l.length)
    (hmany : DecAt (Array.map emb) bs pos readMany (many d n (suf bs pos)))
    (hShort : n * k > bs.size - pos → res = none)
    (hNone : ¬ (n * k > bs.size - pos) → readMany = none → res = none)
    (hSome : ∀ arr p, ¬ (n * k > bs.size - pos) → pos ≤ p → p ≤ bs.size →
      readMany = some (arr.map emb, p) → DecAt emb₂ bs p res (k₂ arr (suf bs p))) :
    DecAt emb₂ bs pos res ((many d n >>= k₂) (suf bs pos)) := by
  by_cases hshort : n * k > bs.size - pos
  · rw [hShort hshort]
    have hnone : many d n (suf bs pos) = none :=
      manyAux_none_of_short hk n #[] (suf bs pos) (by rw [suf_length]; omega)
    simp only [bind, Decoder.bind, hnone]; trivial
  · exact decAt_step hmany (hNone hshort) (fun arr p hp1 hp2 hr => hSome arr p hshort hp1 hp2 hr)

theorem decAt_step_short_many_id {α α₂ β₂ : Type} {emb₂ : β₂ → α₂}
    {bs : ByteArray} {pos n k : Nat}
    {readMany : Option (Array α × Nat)} {d : Decoder α}
    {res : Option (α₂ × Nat)} {k₂ : Array α → Decoder β₂}
    (hk : ∀ l b rest, d l = some (b, rest) → rest.length + k ≤ l.length)
    (hmany : DecAt id bs pos readMany (many d n (suf bs pos)))
    (hShort : n * k > bs.size - pos → res = none)
    (hNone : ¬ (n * k > bs.size - pos) → readMany = none → res = none)
    (hSome : ∀ arr p, ¬ (n * k > bs.size - pos) → pos ≤ p → p ≤ bs.size →
      readMany = some (arr, p) → DecAt emb₂ bs p res (k₂ arr (suf bs p))) :
    DecAt emb₂ bs pos res ((many d n >>= k₂) (suf bs pos)) := by
  by_cases hshort : n * k > bs.size - pos
  · rw [hShort hshort]
    have hnone : many d n (suf bs pos) = none :=
      manyAux_none_of_short hk n #[] (suf bs pos) (by rw [suf_length]; omega)
    simp only [bind, Decoder.bind, hnone]; trivial
  · exact decAt_step_id hmany (hNone hshort) (fun arr p hp1 hp2 hr => hSome arr p hshort hp1 hp2 hr)

theorem decAt_step_ensure {α β : Type} {emb : β → α} {bs : ByteArray} {pos : Nat}
    (b : Bool) {res : Option (α × Nat)} {k : Decoder β}
    (hFalse : b = false → res = none)
    (hTrue : b = true → DecAt emb bs pos res (k (suf bs pos))) :
    DecAt emb bs pos res ((Decoder.ensure b >>= fun _ => k) (suf bs pos)) := by
  cases b with
  | false => rw [hFalse rfl]; simp only [Decoder.ensure, bind, Decoder.bind, Bool.false_eq_true, ↓reduceIte]; trivial
  | true => simp only [Decoder.ensure, bind, Decoder.bind, ↓reduceIte]; exact hTrue rfl


end Proofs

end Ix.Cert.MultiStark.OuterCompiled

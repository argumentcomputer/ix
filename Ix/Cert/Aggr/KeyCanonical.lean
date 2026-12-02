import CertiFriProofs.P3.WireRoundTrip
import CertiFriProofs.P3.KeyChecks
import CertiFriProofs.P3.VerifyBytesPinnedBaseImported
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false

/-! # The key decoder is canonical (`Ix.Cert.Aggr.KeyCanonical`)

CertiFRI proves that `Wire.decodeKey` reads back what `Wire.encodeKey` writes
(`Wire.decodeKey_encodeKey`). This file proves the converse: every byte string `decodeKey`
accepts is the encoding of the key it decodes to (`encodeKey_of_decodeKey`), so two byte strings
that decode to the same key are equal (`decodeKey_injective`).

Each decoder of the key layout reads a value and returns the bytes after it; `Reads p enc` says
that the bytes `p` consumed are exactly `enc` of the value it returned. Every field of the layout
has one encoding:

* integers are fixed-width little-endian, so every byte string of the width is the encoding of
  the integer it reads (`uLEAux_reads`);
* a field element is read only below the order (`feltOfNat?`), a digest word is a `u32`;
* a flag, a tag of an option or commitment, and the version, extension-degree and batching
  fields are checked against their values;
* a node constant is read with tag `0` below `2 ^ 16` and with tag `1` only from `2 ^ 16` on,
  which is the choice `encNode` makes; a column tag is in `10..15`, which
  `sourceOfCode`/`sourceCode` map one-to-one onto the source and row;
* a preprocessed index `0xFFFF` is `none`, every other `u16` is `some`;
* every count is the length of the array read after it;
* `run` accepts only when every byte is consumed.
-/

namespace Ix.Cert.Aggr.KeyCanonical

open CertiFri CertiFri.Stark CertiFri.P3 CertiFri.P3.Wire CertiFri.P3.Wire.Decoder

variable {α β : Type}

/-- The bytes `p` consumes are `enc` of the value it returns. -/
def Reads (p : Decoder α) (enc : α → List UInt8) : Prop :=
  ∀ {bs : List UInt8} {x : α} {rest : List UInt8}, p bs = some (x, rest) → enc x ++ rest = bs

/-! ## Inverting the combinators -/

theorem bind_some {p : Decoder α} {f : α → Decoder β} {bs : List UInt8}
    {r : β × List UInt8} (h : (p >>= f) bs = some r) :
    ∃ a mid, p bs = some (a, mid) ∧ f a mid = some r := by
  change Decoder.bind p f bs = some r at h
  unfold Decoder.bind at h
  split at h
  · rename_i a mid hp; exact ⟨a, mid, hp, h⟩
  · cases h

theorem pure_some {a : α} {bs : List UInt8} {r : α × List UInt8}
    (h : (pure a : Decoder α) bs = some r) : r = (a, bs) :=
  (Option.some.inj h).symm

theorem fail_some {bs : List UInt8} {r : α × List UInt8}
    (h : (Decoder.fail : Decoder α) bs = some r) : False := by
  cases h

theorem ensure_some {c : Bool} {bs : List UInt8} {r : Unit × List UInt8}
    (h : ensure c bs = some r) : c = true ∧ r.2 = bs := by
  unfold ensure at h
  split at h
  · rename_i hc; cases h; exact ⟨hc, rfl⟩
  · cases h

theorem ite_pos' {γ : Type} {c : Prop} [Decidable c] {a b : γ} (hc : c) :
    (if c then a else b) = a := by simp [hc]

theorem ite_neg' {γ : Type} {c : Prop} [Decidable c] {a b : γ} (hc : ¬c) :
    (if c then a else b) = b := by simp [hc]

/-! ## Integers -/

theorem uLEAux_reads : ∀ (k : Nat) {bs : List UInt8} {n : Nat} {rest : List UInt8},
    uLEAux k bs = some (n, rest) → n < 256 ^ k ∧ encLE k n ++ rest = bs
  | 0, bs, n, rest, h => by
    simp only [uLEAux, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simp, rfl⟩
  | k + 1, [], n, rest, h => by simp [uLEAux] at h
  | k + 1, b :: bs, n, rest, h => by
    rcases hm : uLEAux k bs with _ | ⟨m, r⟩
    · simp [uLEAux, hm] at h
    · simp only [uLEAux, hm, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hlt, henc⟩ := uLEAux_reads k hm
      have hb := b.toNat_lt
      refine ⟨by rw [Nat.pow_succ]; omega, ?_⟩
      have hdiv : (b.toNat + 256 * m) / 256 = m := by omega
      have hbyte : UInt8.ofNat (b.toNat + 256 * m) = b := by
        apply UInt8.toNat_inj.mp
        rw [UInt8.toNat_ofNat']
        omega
      simp only [encLE, hdiv, hbyte, List.cons_append, henc]

theorem u8_reads {bs : List UInt8} {n : Nat} {rest : List UInt8}
    (h : u8 bs = some (n, rest)) : n < 256 ∧ encU8 n ++ rest = bs :=
  uLEAux_reads 1 h

theorem u16_reads {bs : List UInt8} {n : Nat} {rest : List UInt8}
    (h : u16 bs = some (n, rest)) : n < 65536 ∧ encU16 n ++ rest = bs :=
  uLEAux_reads 2 h

theorem u32_reads {bs : List UInt8} {n : Nat} {rest : List UInt8}
    (h : u32 bs = some (n, rest)) : n < 4294967296 ∧ encU32 n ++ rest = bs :=
  uLEAux_reads 4 h

theorem u64_reads {bs : List UInt8} {n : Nat} {rest : List UInt8}
    (h : u64 bs = some (n, rest)) : n < 18446744073709551616 ∧ encU64 n ++ rest = bs :=
  uLEAux_reads 8 h

/-! ## Field elements and digests -/

theorem feltOfNat?_some {n : Nat} {a : Goldilocks} (h : feltOfNat? n = some a) :
    a.val.toNat = n := by
  unfold feltOfNat? Goldilocks.ofCanonical? at h
  split at h
  · rename_i hn
    split at h
    · cases h
      exact UInt64.toNat_ofNat_of_lt' (Nat.lt_trans hn (by decide))
    · cases h
  · cases h

theorem felt_reads : Reads felt encFelt := by
  intro bs x rest h
  replace h := bind_some h
  obtain ⟨n, m, hn, h⟩ := h
  obtain ⟨-, hen⟩ := u64_reads hn
  generalize ha : feltOfNat? n = o at h
  cases o with
  | none => exact (fail_some h).elim
  | some a =>
    have h' : (pure a : Decoder Goldilocks) m = some (x, rest) := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_some h')
    rw [encFelt, feltOfNat?_some ha, hen]

theorem u32_ofNat_toNat {n : Nat} (h : n < 4294967296) : (UInt32.ofNat n).toNat = n :=
  UInt32.toNat_ofNat_of_lt' h

theorem digest_reads : Reads digest encDigest := by
  intro bs x rest h
  replace h := bind_some h
  obtain ⟨w0, m0, h0, h⟩ := h
  replace h := bind_some h
  obtain ⟨w1, m1, h1, h⟩ := h
  replace h := bind_some h
  obtain ⟨w2, m2, h2, h⟩ := h
  replace h := bind_some h
  obtain ⟨w3, m3, h3, h⟩ := h
  replace h := bind_some h
  obtain ⟨w4, m4, h4, h⟩ := h
  replace h := bind_some h
  obtain ⟨w5, m5, h5, h⟩ := h
  replace h := bind_some h
  obtain ⟨w6, m6, h6, h⟩ := h
  replace h := bind_some h
  obtain ⟨w7, m7, h7, h⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_some h)
  obtain ⟨l0, e0⟩ := u32_reads h0
  obtain ⟨l1, e1⟩ := u32_reads h1
  obtain ⟨l2, e2⟩ := u32_reads h2
  obtain ⟨l3, e3⟩ := u32_reads h3
  obtain ⟨l4, e4⟩ := u32_reads h4
  obtain ⟨l5, e5⟩ := u32_reads h5
  obtain ⟨l6, e6⟩ := u32_reads h6
  obtain ⟨l7, e7⟩ := u32_reads h7
  subst e0 e1 e2 e3 e4 e5 e6 e7
  simp only [encDigest, u32_ofNat_toNat l0, u32_ofNat_toNat l1, u32_ofNat_toNat l2,
    u32_ofNat_toNat l3, u32_ofNat_toNat l4, u32_ofNat_toNat l5, u32_ofNat_toNat l6,
    u32_ofNat_toNat l7, List.append_assoc]

/-! ## Sequences -/

theorem manyAux_reads {p : Decoder α} {enc : α → List UInt8} (hp : Reads p enc) :
    ∀ (n : Nat) (acc : Array α) {bs : List UInt8} {xs : Array α} {rest : List UInt8},
      manyAux p n acc bs = some (xs, rest) →
      ∃ ys : List α, xs.toList = acc.toList ++ ys ∧ ys.length = n ∧
        ys.flatMap enc ++ rest = bs
  | 0, acc, bs, xs, rest, h => by
    simp only [manyAux, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], by simp, rfl, rfl⟩
  | n + 1, acc, bs, xs, rest, h => by
    simp only [manyAux] at h
    split at h
    · rename_i a r ha
      obtain ⟨ys, hxs, hlen, henc⟩ := manyAux_reads hp n (acc.push a) h
      refine ⟨a :: ys, by simp [hxs], by simp [hlen], ?_⟩
      rw [List.flatMap_cons, List.append_assoc, henc, hp ha]
    · cases h

theorem many_reads {p : Decoder α} {enc : α → List UInt8} (hp : Reads p enc) {n : Nat}
    {bs : List UInt8} {xs : Array α} {rest : List UInt8} (h : many p n bs = some (xs, rest)) :
    xs.size = n ∧ encMany enc xs ++ rest = bs := by
  obtain ⟨ys, hxs, hlen, henc⟩ := manyAux_reads hp n #[] h
  simp only [List.nil_append] at hxs
  refine ⟨by rw [← Array.length_toList, hxs, hlen], ?_⟩
  rw [encMany, hxs, henc]

theorem u16_reads' : Reads u16 encU16 := fun h => (u16_reads h).2

/-! ## Nodes, lookups and circuits -/

theorem sourceCode_sourceOfCode {k : Nat} (hk : k ≤ 2) : sourceCode (sourceOfCode k) = k := by
  interval_cases k <;> rfl

theorem binop_reads {op : Nat → Nat → Node Goldilocks} {bs : List UInt8} {x : Node Goldilocks}
    {rest : List UInt8}
    (h : (do let a ← u16; let b ← u16; pure (op a b) : Decoder (Node Goldilocks)) bs =
      some (x, rest)) :
    ∃ a b, x = op a b ∧ encU16 a ++ encU16 b ++ rest = bs := by
  replace h := bind_some h
  obtain ⟨a, m2, ha, h⟩ := h
  replace h := bind_some h
  obtain ⟨b, m3, hb, h⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_some h)
  obtain ⟨-, hae⟩ := u16_reads ha
  obtain ⟨-, hbe⟩ := u16_reads hb
  exact ⟨a, b, rfl, by rw [List.append_assoc, hbe, hae]⟩

theorem node_reads : Reads node encNode := by
  intro bs x rest h
  replace h := bind_some h
  obtain ⟨tag, m, ht, h⟩ := h
  obtain ⟨-, hte⟩ := u8_reads ht
  rw [← hte]
  clear ht hte
  by_cases h0 : tag = 0
  · rw [ite_pos' h0] at h
    subst h0
    replace h := bind_some h
    obtain ⟨v, m2, hv, h⟩ := h
    obtain ⟨hvl, hve⟩ := u16_reads hv
    rw [← hve]
    generalize ha : feltOfNat? v = o at h
    cases o with
    | none => exact (fail_some h).elim
    | some a =>
      have h' : (pure (Node.const a) : Decoder (Node Goldilocks)) m2 = some (x, rest) := h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_some h')
      have hav := feltOfNat?_some ha
      simp only [encNode, hav, hvl, ↓reduceIte, List.append_assoc]
  rw [ite_neg' h0] at h
  by_cases h1 : tag = 1
  · rw [ite_pos' h1] at h
    subst h1
    replace h := bind_some h
    obtain ⟨v, m2, hv, h⟩ := h
    obtain ⟨-, hve⟩ := u64_reads hv
    rw [← hve]
    by_cases hsmall : v < 65536
    · rw [ite_pos' hsmall] at h
      exact (fail_some h).elim
    · rw [ite_neg' hsmall] at h
      generalize ha : feltOfNat? v = o at h
      cases o with
      | none => exact (fail_some h).elim
      | some a =>
        have h' : (pure (Node.const a) : Decoder (Node Goldilocks)) m2 = some (x, rest) := h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_some h')
        have hav := feltOfNat?_some ha
        simp only [encNode, hav, hsmall, ↓reduceIte, List.append_assoc]
  rw [ite_neg' h1] at h
  by_cases h2 : tag = 2
  · rw [ite_pos' h2] at h
    subst h2
    replace h := bind_some h
    obtain ⟨i, m2, hi, h⟩ := h
    obtain ⟨-, hie⟩ := u8_reads hi
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_some h)
    rw [← hie]
    simp only [encNode, List.append_assoc]
  rw [ite_neg' h2] at h
  by_cases h3 : tag = 3
  · rw [ite_pos' h3] at h
    subst h3
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_some h)
    rfl
  rw [ite_neg' h3] at h
  by_cases h4 : tag = 4
  · rw [ite_pos' h4] at h
    subst h4
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_some h)
    rfl
  rw [ite_neg' h4] at h
  by_cases h5 : tag = 5
  · rw [ite_pos' h5] at h
    subst h5
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_some h)
    rfl
  rw [ite_neg' h5] at h
  by_cases h6 : tag = 6
  · rw [ite_pos' h6] at h
    subst h6
    obtain ⟨a, b, rfl, e⟩ := binop_reads h
    rw [← e]
    simp only [encNode, List.append_assoc]
  rw [ite_neg' h6] at h
  by_cases h7 : tag = 7
  · rw [ite_pos' h7] at h
    subst h7
    obtain ⟨a, b, rfl, e⟩ := binop_reads h
    rw [← e]
    simp only [encNode, List.append_assoc]
  rw [ite_neg' h7] at h
  by_cases h8 : tag = 8
  · rw [ite_pos' h8] at h
    subst h8
    obtain ⟨a, b, rfl, e⟩ := binop_reads h
    rw [← e]
    simp only [encNode, List.append_assoc]
  rw [ite_neg' h8] at h
  by_cases h9 : tag = 9
  · rw [ite_pos' h9] at h
    subst h9
    replace h := bind_some h
    obtain ⟨a, m2, ha, h⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_some h)
    obtain ⟨-, hae⟩ := u16_reads ha
    rw [← hae]
    simp only [encNode, List.append_assoc]
  rw [ite_neg' h9] at h
  by_cases h10 : 10 ≤ tag ∧ tag ≤ 15
  · rw [ite_pos' h10] at h
    replace h := bind_some h
    obtain ⟨col, m2, hc, h⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_some h)
    obtain ⟨-, hce⟩ := u16_reads hc
    rw [← hce]
    obtain ⟨hlo, hhi⟩ := h10
    have htag : 10 + 2 * sourceCode (sourceOfCode ((tag - 10) / 2)) +
        (if ((tag - 10) % 2 == 1) = true then 1 else 0) = tag := by
      rw [sourceCode_sourceOfCode (by omega)]
      interval_cases tag <;> rfl
    simp only [encNode, htag, List.append_assoc]
  rw [ite_neg' h10] at h
  exact (fail_some h).elim

theorem lookup_reads : Reads lookup encLookup := by
  intro bs x rest h
  replace h := bind_some h
  obtain ⟨mult, m1, h1, h⟩ := h
  replace h := bind_some h
  obtain ⟨n, m2, h2, h⟩ := h
  replace h := bind_some h
  obtain ⟨args, m3, h3, h⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_some h)
  obtain ⟨-, e1⟩ := u16_reads h1
  obtain ⟨-, e2⟩ := u16_reads h2
  obtain ⟨hsz, e3⟩ := many_reads u16_reads' h3
  subst e1 e2 e3
  simp only [encLookup, hsz, List.append_assoc]

theorem keyCircuit_reads : Reads keyCircuit encKeyCircuit := by
  intro bs x rest h
  replace h := bind_some h
  obtain ⟨mw, m1, h1, h⟩ := h
  replace h := bind_some h
  obtain ⟨pw, m2, h2, h⟩ := h
  replace h := bind_some h
  obtain ⟨ph, m3, h3, h⟩ := h
  replace h := bind_some h
  obtain ⟨mcd, m4, h4, h⟩ := h
  replace h := bind_some h
  obtain ⟨lgs, m5, h5, h⟩ := h
  replace h := bind_some h
  obtain ⟨nc, m6, h6, h⟩ := h
  replace h := bind_some h
  obtain ⟨lpl, m7, h7, h⟩ := h
  replace h := bind_some h
  obtain ⟨nodes, m8, h8, h⟩ := h
  replace h := bind_some h
  obtain ⟨zc, m9, h9, h⟩ := h
  replace h := bind_some h
  obtain ⟨zeros, m10, h10, h⟩ := h
  replace h := bind_some h
  obtain ⟨lc, m11, h11, h⟩ := h
  replace h := bind_some h
  obtain ⟨lookups, m12, h12, h⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_some h)
  obtain ⟨-, e1⟩ := u16_reads h1
  obtain ⟨-, e2⟩ := u16_reads h2
  obtain ⟨-, e3⟩ := u32_reads h3
  obtain ⟨-, e4⟩ := u16_reads h4
  obtain ⟨-, e5⟩ := u8_reads h5
  obtain ⟨-, e6⟩ := u16_reads h6
  obtain ⟨-, e7⟩ := u16_reads h7
  obtain ⟨s8, e8⟩ := many_reads node_reads h8
  obtain ⟨-, e9⟩ := u16_reads h9
  obtain ⟨s10, e10⟩ := many_reads u16_reads' h10
  obtain ⟨-, e11⟩ := u16_reads h11
  obtain ⟨s12, e12⟩ := many_reads lookup_reads h12
  subst e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12
  simp only [encKeyCircuit, s8, s10, s12, List.append_assoc]

/-! ## The key -/

theorem flag16_reads : Reads flag16 encFlag16 := by
  intro bs x rest h
  replace h := bind_some h
  obtain ⟨v, m, hv, h⟩ := h
  obtain ⟨-, hve⟩ := u16_reads hv
  subst hve
  split_ifs at h with h0 h1
  · subst h0
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_some h)
    rfl
  · subst h1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_some h)
    rfl
  · exact (fail_some h).elim

theorem keyParams_reads : Reads keyParams encKeyParams := by
  intro bs x rest h
  replace h := bind_some h
  obtain ⟨a1, m1, h1, h⟩ := h
  replace h := bind_some h
  obtain ⟨a2, m2, h2, h⟩ := h
  replace h := bind_some h
  obtain ⟨a3, m3, h3, h⟩ := h
  replace h := bind_some h
  obtain ⟨a4, m4, h4, h⟩ := h
  replace h := bind_some h
  obtain ⟨a5, m5, h5, h⟩ := h
  replace h := bind_some h
  obtain ⟨a6, m6, h6, h⟩ := h
  replace h := bind_some h
  obtain ⟨a7, m7, h7, h⟩ := h
  replace h := bind_some h
  obtain ⟨a8, m8, h8, h⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_some h)
  obtain ⟨-, e1⟩ := u16_reads h1
  obtain ⟨-, e2⟩ := u16_reads h2
  obtain ⟨-, e3⟩ := u16_reads h3
  obtain ⟨-, e4⟩ := u16_reads h4
  obtain ⟨-, e5⟩ := u16_reads h5
  obtain ⟨-, e6⟩ := u16_reads h6
  obtain ⟨-, e7⟩ := u16_reads h7
  have e8 := flag16_reads h8
  subst e1 e2 e3 e4 e5 e6 e7 e8
  simp only [encKeyParams, List.append_assoc]

theorem keyCommit_reads : Reads keyCommit encKeyCommit := by
  intro bs x rest h
  replace h := bind_some h
  obtain ⟨tag, m, ht, h⟩ := h
  obtain ⟨-, hte⟩ := u8_reads ht
  subst hte
  split_ifs at h with h0 h1
  · subst h0
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_some h)
    rfl
  · subst h1
    replace h := bind_some h
    obtain ⟨n, m2, hn, h⟩ := h
    replace h := bind_some h
    obtain ⟨cap, m3, hc, h⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_some h)
    obtain ⟨-, hne⟩ := u16_reads hn
    obtain ⟨hsz, hce⟩ := many_reads digest_reads hc
    subst hne hce
    simp only [encKeyCommit, hsz, List.append_assoc]
  · exact (fail_some h).elim

theorem prepIndex_reads : Reads prepIndex encPrepIndex := by
  intro bs x rest h
  replace h := bind_some h
  obtain ⟨v, m, hv, h⟩ := h
  obtain ⟨-, hve⟩ := u16_reads hv
  subst hve
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_some h)
  by_cases h65 : v = 65535
  · subst h65; rfl
  · simp only [h65, ↓reduceIte, encPrepIndex]

theorem key_reads : Reads key encKey := by
  intro bs x rest h
  replace h := bind_some h
  obtain ⟨ver, m1, h1, h⟩ := h
  replace h := bind_some h
  obtain ⟨u1, m1', g1, h⟩ := h
  replace h := bind_some h
  obtain ⟨ext, m2, h2, h⟩ := h
  replace h := bind_some h
  obtain ⟨u2, m2', g2, h⟩ := h
  replace h := bind_some h
  obtain ⟨bat, m3, h3, h⟩ := h
  replace h := bind_some h
  obtain ⟨u3, m3', g3, h⟩ := h
  replace h := bind_some h
  obtain ⟨vkd, m4, h4, h⟩ := h
  replace h := bind_some h
  obtain ⟨par, m5, h5, h⟩ := h
  replace h := bind_some h
  obtain ⟨n, m6, h6, h⟩ := h
  replace h := bind_some h
  obtain ⟨cs, m7, h7, h⟩ := h
  replace h := bind_some h
  obtain ⟨cm, m8, h8, h⟩ := h
  replace h := bind_some h
  obtain ⟨idx, m9, h9, h⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_some h)
  obtain ⟨c1, r1⟩ := ensure_some g1
  obtain ⟨c2, r2⟩ := ensure_some g2
  obtain ⟨c3, r3⟩ := ensure_some g3
  simp only [beq_iff_eq] at c1 c2 c3
  simp only at r1 r2 r3
  subst c1 c2 c3 r1 r2 r3
  obtain ⟨-, e1⟩ := u16_reads h1
  obtain ⟨-, e2⟩ := u16_reads h2
  obtain ⟨-, e3⟩ := u16_reads h3
  have e4 := digest_reads h4
  have e5 := keyParams_reads h5
  obtain ⟨-, e6⟩ := u16_reads h6
  obtain ⟨s7, e7⟩ := many_reads keyCircuit_reads h7
  have e8 := keyCommit_reads h8
  obtain ⟨-, e9⟩ := many_reads prepIndex_reads h9
  subst e1 e2 e3 e4 e5 e6 e7 e8 e9
  simp only [encKey, s7, List.append_assoc]

/-! ## Canonicity -/

/-- **Every byte string the key decoder accepts is the encoding of its key.** -/
theorem encodeKey_of_run {b : ByteArray} {k : Key} (h : run key b = some k) :
    encodeKey k = b := by
  unfold run runList at h
  split at h
  · rename_i a ha
    cases h
    have e := key_reads ha
    rw [List.append_nil] at e
    cases b with
    | mk data =>
      simp only [encodeKey, ByteArray.mk.injEq]
      rw [e]
  · cases h

/-- **`decodeKey` is canonical**: the bytes it accepts are the encoding of the key it returns. -/
theorem encodeKey_of_decodeKey {b : ByteArray} {k : Key} (h : decodeKey b = some k) :
    encodeKey k = b := by
  unfold decodeKey at h
  split at h
  · rename_i k' hk
    split at h
    · cases h; exact encodeKey_of_run hk
    · cases h
  · cases h

/-- Two byte strings that decode to the same key are equal. -/
theorem decodeKey_injective {a b : ByteArray} {k : Key} (ha : decodeKey a = some k)
    (hb : decodeKey b = some k) : a = b :=
  (encodeKey_of_decodeKey ha).symm.trans (encodeKey_of_decodeKey hb)

/-- **Deployed key bytes are a member of their key's family.** If `vk` decodes to `k` and passes
CertiFRI's imported-key checker, then `vk` is, byte for byte, the encoding of `keyWith k d₀` at the
root `d₀ = fixedRoot sys T` of the fixed traces, the form `familyIdx` tests node keys against. -/
theorem vk_eq_encodeKey_keyWith {P : Profile} {pre : Preset} {vk : ByteArray} {k : Key}
    {T : FixedKeygen.FixedTrace Goldilocks} {balance plain : Bool} (hdec : decodeKey vk = some k)
    (hchk : P.keyChecksPinnedImported pre vk T balance plain = true) :
    ∃ sys : System Goldilocks Digest, k.toPinnedSystem = some sys ∧
      vk = encodeKey (ByteLinkPinnedFixed.keyWith k (FixedKeygen.fixedRoot sys T)) := by
  obtain ⟨k', sys, hd, hs, -, -, -, hroot, -⟩ :=
    CertiFri.P3.KeyChecked.keyChecksPinnedImported_spec hchk
  obtain rfl : k' = k := Option.some.inj (hd.symm.trans hdec)
  refine ⟨sys, hs, ?_⟩
  rw [VerifyBytesPinnedImported.keyWith_eq_self hroot]
  exact (encodeKey_of_decodeKey hdec).symm

end Ix.Cert.Aggr.KeyCanonical

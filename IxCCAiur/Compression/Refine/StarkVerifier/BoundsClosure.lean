import IxCCAiur.Compression.Refine.StarkVerifier.BoundsShard

/-! # The closure messages of a batch (`Refine.StarkVerifier.BoundsClosure`)

The closure messages come in pairs `(pull, push)`, each with the three arguments
`(16, width, address)`. `StarkVerifier::assert_closure_pairs_n` checks every pair (a pull of
multiplicity `-1` and a push of multiplicity `1`, both of the memory segment `16`, of one width,
with a strictly larger push address) and the order of the pairs (widths increase, and within a
width the intervals do not overlap); the mirror is `assertClosurePairs`. The comparisons are on
words: `StarkVerifier::bytes8_le` is the mirror's `u64BytesLe`, byte by byte from the top
(`le_step`, `lexStep`). -/

set_option autoImplicit false

namespace Refine.StarkVerifier

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open MultiStarkSource.Aggregate.Obs.Names
open Refine.ProofDes (messagesL)

/-! ## Lexicographic comparison of words -/

/-- One byte of the lexicographic comparison: `1` if `a < b`, the comparison `r` of the lower
bytes if `a = b`, `0` otherwise. -/
def lexStep (a b r : Nat) : Nat := if a < b then 1 else if a = b then r else 0

theorem lexStep_ne {a b r : Nat} :
    lexStep a b r = if a != b then (if a < b then 1 else 0) else r := by
  unfold lexStep
  by_cases h1 : a < b
  · have : (a != b) = true := by simp; omega
    simp [h1, this]
  · by_cases h2 : a = b
    · subst h2; simp
    · have : (a != b) = true := by simp; omega
      simp [h1, h2, this]

theorem lexStep_one {a b : Nat} : lexStep a b 1 = if a ≤ b then 1 else 0 := by
  unfold lexStep
  by_cases h1 : a < b
  · simp [h1, Nat.le_of_lt h1]
  · by_cases h2 : a = b
    · subst h2; simp
    · have : ¬ a ≤ b := by omega
      simp [h1, h2, this]

/-- `u64BytesLe` is the byte-wise lexicographic comparison from the top byte. -/
theorem u64BytesLe_lex (x y : U64Bytes) :
    u64BytesLe x y = lexStep x.b7 y.b7 (lexStep x.b6 y.b6 (lexStep x.b5 y.b5
      (lexStep x.b4 y.b4 (lexStep x.b3 y.b3 (lexStep x.b2 y.b2 (lexStep x.b1 y.b1
        (lexStep x.b0 y.b0 1))))))) := by
  rw [lexStep_one]
  simp only [u64BytesLe, lexStep_ne]

theorem lexStep_le_one {a b r : Nat} (hr : r ≤ 1) : lexStep a b r ≤ 1 := by
  unfold lexStep; split_ifs <;> omega

theorem u64BytesLe_le_one (x y : U64Bytes) : u64BytesLe x y ≤ 1 := by
  rw [u64BytesLe_lex]
  repeat apply lexStep_le_one
  exact Nat.le_refl 1

/-! ## `le_step`, `bytes8_le`, `three_limbs` -/

/-- **`StarkVerifier::le_step(x, y, rest)`** on bytes is `lexStep`. -/
theorem le_step_refines {a b R : Nat} (ha : a < 256) (hb : b < 256) {r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (ob : ObsFn W "StarkVerifier::le_step" [natV a, natV b, natV R] h r h' cs) :
    h' = h ∧ r = natV (lexStep a b R) := by
  obtain ⟨lt, y, m1, cs1, iz, m2, cs2, d, m3, xa, yb, m4, cs3, cs4, elt, ta, tb, hsub, eiz, hh,
    hmul, hadd, -⟩ := MultiStarkSource.Aggregate.Obs.«StarkVerifier::le_step».obs ob
  obtain ⟨rfl, rfl⟩ := u8_less_than ha hb elt.erase
  obtain ⟨rfl, rfl⟩ := u8_to_field ta.erase
  obtain ⟨rfl, rfl⟩ := u8_to_field tb.erase
  simp only [natV] at hsub
  rw [sub_field] at hsub
  cases hsub
  obtain ⟨rfl, rfl⟩ := fields_is_zero eiz.erase
  simp only [natV] at hmul hadd
  rw [mul_field] at hmul
  cases hmul
  rw [add_field] at hadd
  cases hadd
  refine ⟨hh, ?_⟩
  have hab : ((a : F) - (b : F) = 0) ↔ a = b := by
    rw [sub_eq_zero]
    exact ⟨fun e => natCast_inj (canon_of_lt (by omega)) (canon_of_lt (by omega)) e,
      fun e => by rw [e]⟩
  unfold lexStep
  by_cases h1 : a < b
  · have : ¬ ((a : F) - (b : F) = 0) := fun e => by have := hab.mp e; omega
    simp [h1, this, natV]
  · by_cases h2 : a = b
    · subst h2
      simp [natV]
    · have : ¬ ((a : F) - (b : F) = 0) := fun e => h2 (hab.mp e)
      simp [h1, h2, this, natV]

theorem field_one_natV_b : (Value.field 1 : SourceValue F) = natV 1 := by simp [natV]

/-- **`StarkVerifier::bytes8_le(x, y)`** on two words is `u64BytesLe x y`. -/
theorem bytes8_le_refines {x y : U64Bytes} (hx : U64Ok x) (hy : U64Ok y) {r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (ob : ObsFn W "StarkVerifier::bytes8_le" [u64V x, u64V y] h r h' cs) :
    h' = h ∧ r = natV (u64BytesLe x y) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, px7, py7, px6, py6, px5, py5, px4, py4, px3, py3, px2, py2, px1,
    py1, px0, py0, s0, s1, s2, s3, s4, s5, s6, s7, -⟩ :=
    MultiStarkSource.Aggregate.Obs.«StarkVerifier::bytes8_le».obs ob
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7⟩ := proj_u64V x
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7⟩ := proj_u64V y
  rw [x0] at px0; rw [x1] at px1; rw [x2] at px2; rw [x3] at px3
  rw [x4] at px4; rw [x5] at px5; rw [x6] at px6; rw [x7] at px7
  rw [y0] at py0; rw [y1] at py1; rw [y2] at py2; rw [y3] at py3
  rw [y4] at py4; rw [y5] at py5; rw [y6] at py6; rw [y7] at py7
  cases px0; cases px1; cases px2; cases px3; cases px4; cases px5; cases px6; cases px7
  cases py0; cases py1; cases py2; cases py3; cases py4; cases py5; cases py6; cases py7
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := hx
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := hy
  rw [field_one_natV_b] at s0
  obtain ⟨rfl, rfl⟩ := le_step_refines a0 b0 s0
  obtain ⟨rfl, rfl⟩ := le_step_refines a1 b1 s1
  obtain ⟨rfl, rfl⟩ := le_step_refines a2 b2 s2
  obtain ⟨rfl, rfl⟩ := le_step_refines a3 b3 s3
  obtain ⟨rfl, rfl⟩ := le_step_refines a4 b4 s4
  obtain ⟨rfl, rfl⟩ := le_step_refines a5 b5 s5
  obtain ⟨rfl, rfl⟩ := le_step_refines a6 b6 s6
  obtain ⟨rfl, rfl⟩ := le_step_refines a7 b7 s7
  exact ⟨rfl, by rw [u64BytesLe_lex]⟩

/-- **`StarkVerifier::three_limbs(args)`** on a list of three words returns them. -/
theorem three_limbs_refines {l : U64List} {v r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hl : RepU64List h l v)
    (ob : ObsFn W "StarkVerifier::three_limbs" [v] h r h' cs) :
    h' = h ∧ ∃ a b c, l = .cons a (.cons b (.cons c .nil)) ∧ U64Ok a ∧ U64Ok b ∧ U64Ok c ∧
      r = .tuple [u64V a, u64V b, u64V c] := by
  obtain ⟨xa, r1, xb, r2, xc, r3, ld1, ld2, ld3, ld4, hr, hh, -⟩ :=
    MultiStarkSource.Aggregate.Obs.«StarkVerifier::three_limbs».obs ob
  obtain ⟨a, l1, rfl, rfl, ha, hl1⟩ := u64L_cons hl ld1
  obtain ⟨b, l2, rfl, rfl, hb, hl2⟩ := u64L_cons hl1 ld2
  obtain ⟨c, l3, rfl, rfl, hc, hl3⟩ := u64L_cons hl2 ld3
  obtain rfl := u64L_nil hl3 ld4
  exact ⟨hh, a, b, c, rfl, ha, hb, hc, hr⟩

/-! ## Messages -/

theorem messageNodeEnum_eq :
    messageNodeEnum = «Lists::Node<ProofDeserialize::BatchMessage>» := by decide +kernel

theorem msgL_nil {h : Heap F} {l : BatchMessageList} {v : SourceValue F}
    (hl : RepMessages h l v)
    (ld : loadValue h v = .ok (.construct «Lists::Node<ProofDeserialize::BatchMessage>» "Nil" [])) :
    l = .nil := by
  unfold RepMessages at hl
  rw [messageNodeEnum_eq] at hl
  have e := repList_nil hl ld
  cases l with
  | nil => rfl
  | cons _ _ => simp [messagesL] at e

theorem msgL_cons {h : Heap F} {l : BatchMessageList} {v x y : SourceValue F}
    (hl : RepMessages h l v)
    (ld : loadValue h v =
      .ok (.construct «Lists::Node<ProofDeserialize::BatchMessage>» "Cons" [x, y])) :
    ∃ m l', l = .cons m l' ∧ RepMessage h m x ∧ RepMessages h l' y := by
  unfold RepMessages at hl
  rw [messageNodeEnum_eq] at hl
  obtain ⟨z, zs, he, hx, ht⟩ := repList_cons hl ld
  cases l with
  | nil => simp [messagesL] at he
  | cons m l' =>
    simp only [messagesL, List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine ⟨m, l', rfl, hx, ?_⟩
    unfold RepMessages
    rw [messageNodeEnum_eq]
    exact ht

/-! ## Goldilocks words -/

theorem u64BytesToNat_eq (x : U64Bytes) : CompressWrapSpec.u64BytesToNat x = u64Nat x := rfl

/-- `Goldilocks::gl_lt_p` returning `1` makes a word canonical. -/
theorem lt_p_of_gl {x : U64Bytes} (hx : U64Ok x) {v : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (ev : ObsFn W "Goldilocks::gl_lt_p" [u64V x] h v h' cs)
    (hv : v = .field 1) : h' = h ∧ glLtPBytes x = 1 ∧ u64Nat x < p := by
  obtain ⟨hh, hiff⟩ := Refine.Transcript.gl_lt_p_bytes hx ev.erase
  have hlt := hiff.mp hv
  exact ⟨hh, hlt, (CompressWrapSpec.glLtPBytes_eq_one_iff hx).mp hlt⟩

/-- `Goldilocks::gl_val` of a word: its value. -/
theorem gl_val_nat {x : U64Bytes} (hx : U64Ok x) {v : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (ev : ObsFn W "Goldilocks::gl_val" [u64V x] h v h' cs) :
    h' = h ∧ v = natV (u64Nat x) :=
  Refine.Goldilocks.gl_val_refines hx ev.erase

/-- `Goldilocks::gl_to_bytes` of a canonical word's value: the word. -/
theorem gl_to_bytes_word {x : U64Bytes} (hx : U64Ok x) (hp : u64Nat x < p) {v : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "Goldilocks::gl_to_bytes" [natV (u64Nat x)] h v h' cs) :
    h' = h ∧ v = u64V x := by
  obtain ⟨hh, rfl⟩ := Refine.Goldilocks.gl_to_bytes_refines ev.erase
  refine ⟨hh, ?_⟩
  rw [val_natCast hp, u64BytesOfNat_u64Nat hx]

theorem glValBytes_of_lt {x : U64Bytes} (hx : U64Ok x) (hlt : glLtPBytes x = 1) :
    glValBytes x = u64Nat x :=
  (CompressWrapSpec.glValBytes_of_ltP hx hlt).1

theorem natV_eq_field {n : Nat} {c : F} (hn : Canon n) (hc : c = ((c.val : Nat) : F))
    (e : (natV n : SourceValue F) = .field c) : n = c.val :=
  natCast_inj hn (ZMod.val_lt c) (by rw [← hc]; exact Value.field.inj e)

theorem canon_16 : Canon 16 := canon_of_lt (by omega)

/-- A canonical natural whose field element is `k` (a small literal) is `k`. -/
theorem nat_of_field_lit {n k : Nat} (hn : Canon n) (hk : k < 2 ^ 32)
    (e : (natV n : SourceValue F) = natV k) : n = k :=
  natV_inj hn (canon_of_lt (by omega)) e

/-! ## `assert_closure_pairs_n` -/

theorem natV_zero' : (natV 0 : SourceValue F) = .field 0 := by simp [natV]

theorem glAdd_eq_zero {n : Nat} (e : ((n : F) + 1) = 0) : glAdd n 1 = 0 := by
  have e' : ((n + 1 : Nat) : F) = ((0 : Nat) : F) := by push_cast; exact e
  have hd := (ZMod.natCast_eq_natCast_iff' (n + 1) 0 p).1 e'
  simp only [glAdd, CompressWrapSpec.glPrime_val]
  simpa using hd

theorem u64BytesEq_eq (a b : U64Bytes) : u64BytesEq a b = if a = b then 1 else 0 := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := a
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := b
  by_cases e : a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 ∧ a5 = b5 ∧ a6 = b6 ∧ a7 = b7
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
    simp [u64BytesEq]
  · have : ¬ (U64Bytes.mk a0 a1 a2 a3 a4 a5 a6 a7 = U64Bytes.mk b0 b1 b2 b3 b4 b5 b6 b7) := by
      simp only [U64Bytes.mk.injEq]; exact e
    simp only [this, ↓reduceIte]
    simp only [u64BytesEq, Bool.and_eq_true, beq_iff_eq]
    split_ifs with h
    · exact absurd ⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2,
        h.1.1.2, h.1.2, h.2⟩ e
    · rfl

theorem obtain_mk {a b c d : SourceValue F}
    (e : (Value.construct "ProofDeserialize::BatchMessage" "Mk" [a, b] : SourceValue F) =
      .construct "ProofDeserialize::BatchMessage" "Mk" [c, d]) : a = c ∧ b = d := by
  simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at e
  exact e

theorem tuple3 {a b c a' b' c' : SourceValue F}
    (e : (Value.tuple [a, b, c] : SourceValue F) = .tuple [a', b', c']) :
    a = a' ∧ b = b' ∧ c = c' := by
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at e
  exact e

/-- **`StarkVerifier::assert_closure_pairs_n(ms, prev_w, prev_b, count)`**, from the previous
pair's width `prevW` and push address `prevB` (canonical words, passed as their values) and the
pair count `count`, returns `1` and the mirror's `assertClosurePairs` accepts. -/
theorem assert_closure_pairs_n_le (n : Nat) : ∀ (ms : BatchMessageList) {prevW prevB : U64Bytes}
    {count : Nat} {mv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    (messagesL ms).length ≤ n → RepMessages h ms mv → U64Ok prevW → U64Ok prevB →
    u64Nat prevW < p → u64Nat prevB < p → Canon count →
    ObsFn W "StarkVerifier::assert_closure_pairs_n"
      [mv, natV (u64Nat prevW), natV (u64Nat prevB), natV count] h r h' cs →
    h' = h ∧ r = .field 1 ∧ assertClosurePairs ms prevW prevB count = 1 := by
  induction n with
  | zero =>
    intro ms prevW prevB count mv r h h' cs hn hm _ _ _ _ _ ob
    cases ms with
    | cons _ _ => simp [messagesL] at hn
    | nil =>
      rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::assert_closure_pairs_n».obs ob with
        ⟨ld, hr, hh, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, _, _, _, _, _, _, _, _, _, ld, -⟩
      · exact ⟨hh, hr, by simp [assertClosurePairs]⟩
      · obtain ⟨m, l', he, -⟩ := msgL_cons hm ld
        cases he
  | succ n ih =>
    intro ms prevW prevB count mv r h h' cs hn hm hw hb hwp hbp hc ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::assert_closure_pairs_n».obs ob with
      ⟨ld, hr, hh, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, ld, elt, hlt1, ld2, gp, hgp, gq, hgq, vp, ga, hga, vq,
        hvq, tp, tq, l1, hl1, l2, hl2, l3, hl3, l4, hl4, l5, hl5, l6, hl6, vpc, hvpc, vqc, hvqc,
        vpw, vqw, hww, vqb, le1, hle1, sub1, iz, gtb1, le2, sub2, gtb2, le3, hmul, hadd, hord,
        addc, rec, -⟩
    · obtain rfl := msgL_nil hm ld
      exact ⟨hh, hr, by simp [assertClosurePairs]⟩
    · obtain ⟨pull, ms1, rfl, ⟨pav, hpv, hpargs, hpmok⟩, hm1⟩ := msgL_cons hm ld
      obtain ⟨rfl, rfl⟩ := obtain_mk hpv
      obtain ⟨la, lb, rfl, rfl⟩ := less_than_fields elt.erase
      have hcnt : count < 65536 := by
        have := flag_one hlt1
        rwa [val_natCast hc, show ((65536 : F)).val = 65536 from rfl] at this
      obtain ⟨push, ms2, rfl, ⟨qav, hqv, hqargs, hqmok⟩, hm2⟩ := msgL_cons hm1 ld2
      obtain ⟨rfl, rfl⟩ := obtain_mk hqv
      obtain ⟨rfl, hpm, -⟩ := lt_p_of_gl hpmok gp hgp
      obtain ⟨rfl, hqm, hqmp⟩ := lt_p_of_gl hqmok gq hgq
      obtain ⟨rfl, rfl⟩ := gl_val_nat hpmok vp
      obtain ⟨rfl, rfl⟩ := MultiStarkSource.Aggregate.Field.gl_add_spec ga.erase
      obtain ⟨rfl, rfl⟩ := gl_val_nat hqmok vq
      obtain ⟨rfl, pc, pw, pa, hpa, opc, opw, opa, hpt⟩ := three_limbs_refines hpargs tp
      obtain ⟨rfl, rfl, rfl⟩ := tuple3 hpt
      obtain ⟨rfl, qc, qw, qb, hqa, oqc, oqw, oqb, hqt⟩ := three_limbs_refines hqargs tq
      obtain ⟨rfl, rfl, rfl⟩ := tuple3 hqt
      obtain ⟨rfl, hpcl, hpcp⟩ := lt_p_of_gl opc l1 hl1
      obtain ⟨rfl, -, hpwp⟩ := lt_p_of_gl opw l2 hl2
      obtain ⟨rfl, -, -⟩ := lt_p_of_gl opa l3 hl3
      obtain ⟨rfl, hqcl, hqcp⟩ := lt_p_of_gl oqc l4 hl4
      obtain ⟨rfl, -, hqwp⟩ := lt_p_of_gl oqw l5 hl5
      obtain ⟨rfl, -, hqbp⟩ := lt_p_of_gl oqb l6 hl6
      obtain ⟨rfl, rfl⟩ := gl_val_nat opc vpc
      obtain ⟨rfl, rfl⟩ := gl_val_nat oqc vqc
      obtain ⟨rfl, rfl⟩ := gl_val_nat opw vpw
      obtain ⟨rfl, rfl⟩ := gl_val_nat oqw vqw
      obtain ⟨rfl, rfl⟩ := gl_val_nat oqb vqb
      obtain ⟨rfl, rfl⟩ := bytes8_le_refines oqb opa le1
      simp only [natV] at sub1
      rw [sub_field] at sub1
      cases sub1
      obtain ⟨rfl, rfl⟩ := fields_is_zero iz.erase
      obtain ⟨rfl, rfl⟩ := gl_to_bytes_word hw hwp gtb1
      obtain ⟨rfl, rfl⟩ := bytes8_le_refines opw hw le2
      simp only [natV] at sub2
      rw [sub_field] at sub2
      cases sub2
      obtain ⟨rfl, rfl⟩ := gl_to_bytes_word hb hbp gtb2
      obtain ⟨rfl, rfl⟩ := bytes8_le_refines hb opa le3
      simp only [natV] at hmul
      rw [mul_field] at hmul
      cases hmul
      rw [add_field] at hadd
      cases hadd
      simp only [natV] at addc
      rw [add_field] at addc
      cases addc
      have hrec : (Value.field ((count : F) + 1) : SourceValue F) = natV (count + 1) := by
        simp [natV]
      rw [hrec] at rec
      have hlen : (messagesL ms2).length ≤ n := by
        simp [messagesL] at hn
        omega
      obtain ⟨hh, hr, hrest⟩ := ih ms2 hlen hm2 opw oqb hpwp hqbp (canon_of_lt (by omega)) rec
      refine ⟨hh, hr, ?_⟩
      have e_pm : glAdd (glValBytes pull.multiplicity) 1 = 0 := by
        rw [glValBytes_of_lt hpmok hpm]
        exact glAdd_eq_zero (Value.field.inj hga)
      have e_qm : glValBytes push.multiplicity = 1 := by
        rw [glValBytes_of_lt hqmok hqm]
        exact natV_inj hqmp (canon_of_lt (by omega)) (hvq.trans field_one_natV_b)
      have e_pc : glValBytes pc = 16 := by
        rw [glValBytes_of_lt opc hpcl]
        exact natV_inj hpcp canon_16 (hvpc.trans (by simp [natV]))
      have e_qc : glValBytes qc = 16 := by
        rw [glValBytes_of_lt oqc hqcl]
        exact natV_inj hqcp canon_16 (hvqc.trans (by simp [natV]))
      have e_w : qw = pw := (u64Nat_inj oqw opw).mp (natV_inj hqwp hpwp hww)
      subst e_w
      have hL1 := u64BytesLe_le_one qb pa
      have e_le1 : u64BytesLe qb pa = 0 := by
        have := natV_inj (canon_of_lt (by omega)) (canon_of_lt (by omega))
          (hle1.trans natV_zero'.symm)
        exact this
      have hL2 := u64BytesLe_le_one qw prevW
      have hL3 := u64BytesLe_le_one prevB pa
      have hE : ((u64Nat qw : F) - (u64Nat prevW : F) = 0) ↔ qw = prevW := by
        rw [sub_eq_zero]
        constructor
        · intro e
          exact (u64Nat_inj oqw hw).mp (natCast_inj hqwp hwp e)
        · rintro rfl
          rfl
      have key : ((1 - u64BytesLe qw prevW + (if qw = prevW then 1 else 0) *
          u64BytesLe prevB pa : Nat) : F) = 1 := by
        rw [← Value.field.inj hord]
        rw [Nat.cast_add, Nat.cast_sub hL2, Nat.cast_mul]
        by_cases hpe : qw = prevW
        · simp [hpe]
        · simp [hpe, hE]
      have hbound : 1 - u64BytesLe qw prevW + (if qw = prevW then 1 else 0) *
          u64BytesLe prevB pa ≤ 2 := by
        by_cases hpe : qw = prevW <;> simp [hpe] <;> omega
      have keyN : 1 - u64BytesLe qw prevW + (if qw = prevW then 1 else 0) *
          u64BytesLe prevB pa = 1 :=
        natCast_inj (canon_of_lt (by omega)) (canon_of_lt (by omega))
          (key.trans Nat.cast_one.symm)
      have hord' : (if u64BytesLe qw prevW = 0 then 1 else 0) +
          u64BytesEq qw prevW * u64BytesLe prevB pa = 1 := by
        rw [u64BytesEq_eq]
        split_ifs at keyN ⊢ <;> omega
      rw [assertClosurePairs]
      simp only [hpa, hqa]
      simp [Nat.not_le.mpr hcnt, e_pm, e_qm, e_pc, e_qc, u64BytesEq_self, e_le1, hord', hrest]

/-- **`StarkVerifier::assert_closure_pairs(ms, 0, 0)`** returns `1` and the mirror accepts. -/
theorem assert_closure_pairs_refines {ms : BatchMessageList} {mv r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} (hm : RepMessages h ms mv)
    (ob : ObsFn W "StarkVerifier::assert_closure_pairs" [mv, .field 0, .field 0] h r h' cs) :
    h' = h ∧ r = .field 1 ∧ assertClosurePairs ms u64Zero u64Zero 0 = 1 := by
  obtain ⟨cs1, ob1, -⟩ := MultiStarkSource.Aggregate.Obs.«StarkVerifier::assert_closure_pairs».obs ob
  have z : u64Nat u64Zero = 0 := rfl
  have zok : U64Ok u64Zero := by unfold U64Ok; decide
  have hz : (Value.field 0 : SourceValue F) = natV (u64Nat u64Zero) := by rw [z]; simp [natV]
  rw [hz] at ob1
  have := assert_closure_pairs_n_le _ ms (le_refl _) hm zok zok (by rw [z]; rw [p_eq]; omega)
    (by rw [z]; rw [p_eq]; omega) (by rw [z]; exact canon_of_lt (by omega)) ob1
  rwa [z] at this

/-- **The closure-pairs leaf** (`ClosurePairsLeaf`). -/
theorem closurePairsLeaf : ClosurePairsLeaf := by
  intro M mv r h h' cs hm _ ob _
  obtain ⟨-, -, hs⟩ := assert_closure_pairs_refines hm ob
  exact ⟨ob.heap_extends, fun _ => hs⟩

end Refine.StarkVerifier

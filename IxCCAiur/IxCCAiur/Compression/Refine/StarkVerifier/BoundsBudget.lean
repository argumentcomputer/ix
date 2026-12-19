import IxCCAiur.Compression.Refine.StarkVerifier.BoundsBatch
import Ix.Cert.MultiStarkSource.Obs.Sv5Budget

/-! # Lookup totals, message lengths, `u64_max`, and claim statistics (`Refine.StarkVerifier.BoundsBudget`)

The row budget of a key reads its total lookup count (`lookups_total`), its longest lookup
message (`message_len_max`, `lookup_args_max` from `BoundsLists`), `u64` maximum
(`SystemDeserialize::u64_max`), and claim count / max claim length across shard headers
(`claims_stats`, `headers_claims_stats`). -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

#multistark_obs_ext_names "StarkVerifier::claims_stats"

#multistark_obs_ext "StarkVerifier::claims_stats"

namespace Refine.StarkVerifier

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure RowBudgetSpec
open MultiStark (F)
open MultiStarkSource.Aggregate.Obs.Names
open Aiur.Library.List (RepList nodeEnumName)
open Refine.ProofDes (headersL)

/-- The argument counts of a key's lookups are `u16` counts. -/
def LookupArgCountsOk (C : SysCircuitList) : Prop :=
  ∀ c ∈ circuitsL C, ∀ lk ∈ lookupsL c.lookups, lk.args.toL.length < 2 ^ 16

theorem lookupsTotal_cons (c : SysCircuit) (rest : SysCircuitList) :
    lookupsTotal (.cons c rest) = sysLookupListLen c.lookups + lookupsTotal rest := by
  rw [lookupsTotal, budgetLookupLenAux_eq, Nat.add_zero]

/-- **`StarkVerifier::lookups_total(circuits)`** is `lookupsTotal circuits` as a field
element. -/
theorem lookups_total_refines (C : SysCircuitList) : ∀ {v r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}, RepSysCircuits h C v →
    ObsFn W "StarkVerifier::lookups_total" [v] h r h' cs →
    h' = h ∧ r = .field ((lookupsTotal C : Nat) : F) := by
  induction C with
  | nil =>
    intro v r h h' cs hc ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::lookups_total».obs ob with
      ⟨ld, hr, hh, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ld, -⟩
    · exact ⟨hh, by simp [hr, lookupsTotal]⟩
    · obtain ⟨_, _, he, -⟩ := circL_cons hc ld
      cases he
  | cons c0 rest0 ih =>
    intro v r h h' cs hc ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::lookups_total».obs ob with
      ⟨ld, hr, hh, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ld, len, rec, add⟩
    · cases circL_nil hc ld
    · obtain ⟨c, rest, he, hcc, hrest⟩ := circL_cons hc ld
      cases he
      obtain ⟨-, hl, -, -, -, -⟩ := circuit_mk hcc
      rw [lookupsLength_name] at len
      obtain ⟨rfl, rfl⟩ := listLength_obs _ hl len
      obtain ⟨hh, rfl⟩ := ih hrest rec
      rw [add_field] at add
      cases add
      refine ⟨hh, ?_⟩
      rw [lookupsTotal_cons, sysLookupListLen_toL]
      push_cast
      rfl

/-- **`StarkVerifier::message_len_max(circuits, acc)`** is `messageLenMax circuits acc`. -/
theorem message_len_max_refines (C : SysCircuitList) : ∀ {acc : Nat} {v r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}, acc < 2 ^ 32 → RepSysCircuits h C v →
    LookupArgCountsOk C →
    ObsFn W "StarkVerifier::message_len_max" [v, natV acc] h r h' cs →
    h' = h ∧ r = natV (messageLenMax C acc) ∧ messageLenMax C acc < 2 ^ 32 := by
  induction C with
  | nil =>
    intro acc v r h h' cs hacc hc _ ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::message_len_max».obs ob with
      ⟨ld, hr, hh, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ld, -⟩
    · subst hr
      exact ⟨hh, by simp [messageLenMax], by simpa [messageLenMax] using hacc⟩
    · obtain ⟨_, _, he, -⟩ := circL_cons hc ld
      cases he
  | cons c0 rest0 ih =>
    intro acc v r h h' cs hacc hc hargs ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::message_len_max».obs ob with
      ⟨ld, hr, hh, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ld, lam, rec⟩
    · cases circL_nil hc ld
    · obtain ⟨c, rest, he, hcc, hrest⟩ := circL_cons hc ld
      cases he
      obtain ⟨-, hl, -, -, -, -⟩ := circuit_mk hcc
      obtain ⟨rfl, rfl, hlt⟩ := lookup_args_max_refines _ hacc hl
        (hargs c0 (by simp [circuitsL])) lam
      have hargs' : LookupArgCountsOk rest0 := fun c hm => hargs c (by simp [circuitsL, hm])
      obtain ⟨hh, rfl, hlt'⟩ := ih hlt hrest hargs' rec
      exact ⟨hh, by simp [messageLenMax], by simpa [messageLenMax] using hlt'⟩

/-! ## `SystemDeserialize::u64_max` -/

private theorem lexStep_val {a b r k u v : Nat}
    (hu : u < k) (hv : v < k) (hr : r = if u ≤ v then 1 else 0) :
    lexStep a b r = if a * k + u ≤ b * k + v then 1 else 0 := by
  unfold lexStep
  by_cases hlt : a < b
  · have hle : a * k + u ≤ b * k + v := by
      have h1 : (a + 1) * k ≤ b * k := Nat.mul_le_mul_right k hlt
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    simp [hlt, hle]
  · by_cases hgt : b < a
    · have hnle : ¬ (a * k + u ≤ b * k + v) := by
        have h1 : (b + 1) * k ≤ a * k := Nat.mul_le_mul_right k hgt
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      simp [hlt, show a ≠ b by omega, hnle]
    · have heq : a = b := by omega
      subst heq; simp [hr]

theorem u64BytesLe_eq_decide {a b : U64Bytes} (ha : U64Ok a) (hb : U64Ok b) :
    u64BytesLe a b = if u64Nat a ≤ u64Nat b then 1 else 0 := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := ha
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := hb
  rw [u64BytesLe_lex]
  have s0 : lexStep a.b0 b.b0 1 = if a.b0 ≤ b.b0 then 1 else 0 := by
    have := lexStep_val (a := a.b0) (b := b.b0) (r := 1) (k := 1) (u := 0) (v := 0)
      (by omega) (by omega) (by simp)
    simpa using this
  have s1 := lexStep_val (a := a.b1) (b := b.b1) (k := 256) a0 b0 s0
  have s2 := lexStep_val (a := a.b2) (b := b.b2) (k := 65536) (by omega) (by omega) s1
  have s3 := lexStep_val (a := a.b3) (b := b.b3) (k := 16777216) (by omega) (by omega) s2
  have s4 := lexStep_val (a := a.b4) (b := b.b4) (k := 4294967296) (by omega) (by omega) s3
  have s5 := lexStep_val (a := a.b5) (b := b.b5) (k := 1099511627776) (by omega) (by omega) s4
  have s6 := lexStep_val (a := a.b6) (b := b.b6) (k := 281474976710656) (by omega) (by omega) s5
  have s7 := lexStep_val (a := a.b7) (b := b.b7) (k := 72057594037927936) (by omega) (by omega) s6
  rw [s7]; unfold u64Nat WireBridge.u64Val
  have hL : a.b7 * 72057594037927936 + (a.b6 * 281474976710656 + (a.b5 * 1099511627776 +
      (a.b4 * 4294967296 + (a.b3 * 16777216 + (a.b2 * 65536 + (a.b1 * 256 + a.b0)))))) =
      a.b0 + 256 * a.b1 + 65536 * a.b2 + 16777216 * a.b3 +
        4294967296 * (a.b4 + 256 * a.b5 + 65536 * a.b6 + 16777216 * a.b7) := by ring
  have hR : b.b7 * 72057594037927936 + (b.b6 * 281474976710656 + (b.b5 * 1099511627776 +
      (b.b4 * 4294967296 + (b.b3 * 16777216 + (b.b2 * 65536 + (b.b1 * 256 + b.b0)))))) =
      b.b0 + 256 * b.b1 + 65536 * b.b2 + 16777216 * b.b3 +
        4294967296 * (b.b4 + 256 * b.b5 + 65536 * b.b6 + 16777216 * b.b7) := by ring
  rw [hL, hR]

/-- **`SystemDeserialize::u64_max(a, b)`** returns the larger `u64` word without modifying the heap. -/
theorem u64_max_refines {a b : U64Bytes} (ha : U64Ok a) (hb : U64Ok b) {r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (ob : ObsFn W "SystemDeserialize::u64_max" [u64V a, u64V b] h r h' cs) :
    h' = h ∧ r = u64V (if u64Nat a < u64Nat b then b else a) := by
  cases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::u64_max».obs ob with
  | n1 =>
    rename_i ele hr hh _
    obtain ⟨rfl, hv⟩ := bytes8_le_refines ha hb ele
    rw [u64BytesLe_eq_decide ha hb] at hv
    have hle : u64Nat a ≤ u64Nat b := by
      by_contra hgt
      simp [hgt, natV] at hv
    subst hr hh
    by_cases hlt : u64Nat a < u64Nat b
    · exact ⟨rfl, by simp [hlt]⟩
    · have heq : u64Nat a = u64Nat b := by omega
      have hab : a = b := (u64Nat_inj ha hb).mp heq
      exact ⟨rfl, by simp [hlt, hab]⟩
  | other =>
    rename_i ele hne hr hh _
    obtain ⟨rfl, rfl⟩ := bytes8_le_refines ha hb ele
    rw [u64BytesLe_eq_decide ha hb] at hne
    have hgt : ¬ (u64Nat a ≤ u64Nat b) := fun hle => hne (by simp [hle, natV])
    subst hr hh
    exact ⟨rfl, by simp [show ¬ (u64Nat a < u64Nat b) by omega]⟩

/-- **`SystemDeserialize::u64_max`** on words constructed from naturals `< 2^64`. -/
theorem u64_max_nat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) {r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (ob : ObsFn W "SystemDeserialize::u64_max"
      [u64V (u64BytesOfNat a), u64V (u64BytesOfNat b)] h r h' cs) :
    h' = h ∧ r = u64V (u64BytesOfNat (if a < b then b else a)) := by
  obtain ⟨hh, hr⟩ := u64_max_refines (u64Ok_ofNat a) (u64Ok_ofNat b) ob
  rw [u64Nat_ofNat ha, u64Nat_ofNat hb] at hr
  refine ⟨hh, ?_⟩
  rw [hr]; split <;> rfl

/-! ## `claims_stats` and `headers_claims_stats` -/

theorem u64Length_name : «Lists::length<[Field; 8]>» =
    (Instance.mk "Lists::length" [.array .field 8]).symbol := by
  decide +kernel

theorem u64ListLen_toL : ∀ xs : U64List, u64ListLen xs = xs.toL.length
  | .nil => rfl
  | .cons _ rest => by simp [u64ListLen, U64List.toL, u64ListLen_toL rest]; omega

theorem claimsStats_fst_add (claims : U64ListList) : ∀ (c m : Nat),
    (claimsStats claims c m).fst = c + claims.toL.length := by
  induction claims with
  | nil => intro c m; simp [claimsStats, U64ListList.toL]
  | cons x rest ih =>
    intro c m
    simp only [claimsStats, U64ListList.toL, List.length_cons, ih]
    omega

theorem claimsStats_snd_eq (claims : U64ListList) : ∀ (c1 c2 m : Nat),
    (claimsStats claims c1 m).snd = (claimsStats claims c2 m).snd := by
  induction claims with
  | nil => intro _ _ _; rfl
  | cons x rest ih =>
    intro c1 c2 m
    simp only [claimsStats]
    exact ih (c1 + 1) (c2 + 1) _

theorem headersClaimsStats_fst_add (H : ShardHeaderList) : ∀ (c m : Nat),
    (headersClaimsStats H c m).fst = c + (headersClaimsStats H 0 m).fst := by
  induction H with
  | nil => intro c m; simp [headersClaimsStats]
  | cons hd rest ih =>
    intro c m
    simp only [headersClaimsStats]
    rw [ih (claimsStats hd.claims c m).fst, ih (claimsStats hd.claims 0 m).fst,
      claimsStats_fst_add, claimsStats_fst_add, claimsStats_snd_eq hd.claims c 0 m]
    omega

theorem headersClaimsStats_snd_eq (H : ShardHeaderList) : ∀ (c1 c2 m : Nat),
    (headersClaimsStats H c1 m).snd = (headersClaimsStats H c2 m).snd := by
  induction H with
  | nil => intro _ _ _; rfl
  | cons hd rest ih =>
    intro c1 c2 m
    simp only [headersClaimsStats, claimsStats_snd_eq hd.claims c1 c2 m]
    exact ih _ _ _

/-- **`StarkVerifier::claims_stats(claims, count, max_len)`** refines `CompressWrapPure.claimsStats`
in checked `u64` count arithmetic and `field_max` length arithmetic. -/
theorem claims_stats_refines (claims : U64ListList) :
    ∀ {count maxLen : Nat} {cv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      count < 2 ^ 64 → maxLen < 2 ^ 32 →
      RepU64ListList h claims cv → (∀ c ∈ claims.toL, c.toL.length < p) →
      ObsFn W "StarkVerifier::claims_stats"
        [cv, u64V (u64BytesOfNat count), natV maxLen] h r h' cs →
      let s := claimsStats claims count maxLen
      h' = h ∧ s.snd < 2 ^ 32 ∧
        r = .tuple [u64V (u64BytesOfNat (s.fst % 2 ^ 64)), natV s.snd,
          natV (if s.fst < 2 ^ 64 then 1 else 0)] := by
  induction claims with
  | nil =>
    intro count maxLen cv r h h' cs hcnt hml hrep _ ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::claims_stats».obs ob with
    | Nil =>
      rename_i _ hr hh _
      subst hr hh
      refine ⟨rfl, hml, ?_⟩
      simp only [claimsStats, Nat.mod_eq_of_lt hcnt, hcnt, ↓reduceIte, natV, Nat.cast_one]
    | Cons =>
      rename_i ld _ _ _ _ _ _ _ _
      obtain ⟨_, _, he, -⟩ := u64LL_cons hrep ld; cases he
  | cons c0 rest0 ih =>
    intro count maxLen cv r h h' cs hcnt hml hrep hwf ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::claims_stats».obs ob with
    | Nil =>
      rename_i ld _ _ _
      cases u64LL_nil hrep ld
    | Cons =>
      rename_i ld eca elen efm rec hr hmul hh _
      obtain ⟨c', rest', he, hc0, hrest⟩ := u64LL_cons hrep ld; cases he
      have hOne : (Value.tuple [.field 1, .field 0, .field 0, .field 0, .field 0, .field 0,
          .field 0, .field 0] : SourceValue F) = u64V (u64BytesOfNat 1) := by
        simp [u64V, u64BytesOfNat, natV]
      rw [hOne] at eca
      have hca := checked_add_refines (u64Ok_ofNat count) (u64Ok_ofNat 1) eca.erase
      rw [u64Nat_ofNat hcnt, u64Nat_ofNat (by omega)] at hca
      obtain ⟨rfl, hcaT⟩ := hca
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hcaT
      obtain ⟨rfl, rfl⟩ := hcaT
      rw [u64Length_name] at elen
      obtain ⟨rfl, rfl⟩ := listLength_obs _ hc0 elen
      have hc0Lt : c0.toL.length < p := hwf c0 (by simp [U64ListList.toL])
      rw [show (Value.field ((c0.toL.length : Nat) : F) : SourceValue F) =
        natV c0.toL.length from rfl] at efm
      obtain ⟨rfl, -, hc032, rfl⟩ := field_max_refines (canon_of_lt (by omega))
        (canon_of_lt (by rw [p_eq] at hc0Lt; omega)) efm.erase
      have hml1 : max2Nat maxLen c0.toL.length < 2 ^ 32 := by
        unfold max2Nat; split_ifs <;> omega
      have hcaLt : (u64AddChecked count 1).1 < 2 ^ 64 := by
        unfold u64AddChecked; split
        · assumption
        · exact Nat.mod_lt _ (by decide)
      have hwfR : ∀ c ∈ rest0.toL, c.toL.length < p :=
        fun c hm => hwf c (by simp [U64ListList.toL, hm])
      obtain ⟨rfl, hml2, hrec⟩ := ih hcaLt hml1 hrest hwfR rec
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrec
      obtain ⟨rfl, rfl, rfl⟩ := hrec
      rw [show evalBinOp .mul (natV (u64AddChecked count 1).2 : SourceValue F)
          (natV (if (claimsStats rest0 (u64AddChecked count 1).1 (max2Nat maxLen c0.toL.length)).fst < 2 ^ 64 then 1 else 0)) =
          .ok (natV ((u64AddChecked count 1).2 *
            (if (claimsStats rest0 (u64AddChecked count 1).1 (max2Nat maxLen c0.toL.length)).fst < 2 ^ 64 then 1 else 0))) by
        simp [natV, mul_field]] at hmul
      cases hmul
      subst hr hh
      have hmlEq : (if maxLen < budgetU64ListLenAux c0 0 then budgetU64ListLenAux c0 0 else maxLen) =
          max2Nat maxLen c0.toL.length := by
        simp [budgetU64ListLenAux_eq, u64ListLen_toL, max2Nat]
      have hSnd : (claimsStats (.cons c0 rest0) count maxLen).snd =
          (claimsStats rest0 (u64AddChecked count 1).1 (max2Nat maxLen c0.toL.length)).snd := by
        simp only [claimsStats, hmlEq]
        exact claimsStats_snd_eq rest0 (count + 1) _ _
      have hFst : (claimsStats (.cons c0 rest0) count maxLen).fst =
          count + 1 + rest0.toL.length := by
        rw [claimsStats_fst_add]; simp [U64ListList.toL]; omega
      have hRecFst : (claimsStats rest0 (u64AddChecked count 1).1 (max2Nat maxLen c0.toL.length)).fst =
          (u64AddChecked count 1).1 + rest0.toL.length :=
        claimsStats_fst_add rest0 _ _
      refine ⟨rfl, hSnd ▸ hml2, ?_⟩
      rw [hSnd, hFst, hRecFst]
      unfold u64AddChecked
      by_cases hc1 : count + 1 < 2 ^ 64
      · simp only [hc1, ↓reduceIte, Nat.one_mul]
      · have heq64 : count + 1 = 2 ^ 64 := by omega
        have hmod : (count + 1) % 2 ^ 64 = 0 := by rw [heq64]; decide
        have hmod2 : (count + 1 + rest0.toL.length) % 2 ^ 64 = rest0.toL.length % 2 ^ 64 := by
          rw [heq64, Nat.add_mod]; simp
        have hge : ¬ (count + 1 + rest0.toL.length < 2 ^ 64) := by omega
        simp only [hc1, ↓reduceIte, hmod, Nat.zero_add, hmod2, Nat.zero_mul, hge]

/-- **`StarkVerifier::headers_claims_stats(headers, count, max_len)`** refines
`CompressWrapPure.headersClaimsStats` in checked `u64` count arithmetic and `field_max` length
arithmetic. -/
theorem headers_claims_stats_refines (H : ShardHeaderList) :
    ∀ {count maxLen : Nat} {hv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      count < 2 ^ 64 → maxLen < 2 ^ 32 →
      RepHeaders h H hv → (∀ hd ∈ headersL H, ∀ c ∈ hd.claims.toL, c.toL.length < p) →
      ObsFn W "StarkVerifier::headers_claims_stats"
        [hv, u64V (u64BytesOfNat count), natV maxLen] h r h' cs →
      let s := headersClaimsStats H count maxLen
      h' = h ∧ s.snd < 2 ^ 32 ∧
        r = .tuple [u64V (u64BytesOfNat (s.fst % 2 ^ 64)), natV s.snd,
          natV (if s.fst < 2 ^ 64 then 1 else 0)] := by
  induction H with
  | nil =>
    intro count maxLen hv r h h' cs hcnt hml hh _ ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::headers_claims_stats».obs ob with
    | Nil =>
      rename_i _ hr hhe _
      subst hr hhe
      refine ⟨rfl, hml, ?_⟩
      simp only [headersClaimsStats, Nat.mod_eq_of_lt hcnt, hcnt, ↓reduceIte, natV, Nat.cast_one]
    | Cons =>
      rename_i ld _ _ _ _ _ _
      obtain ⟨_, _, he, -⟩ := hdrL_cons hh ld; cases he
  | cons hd0 rest0 ih =>
    intro count maxLen hv r h h' cs hcnt hml hh hwf ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::headers_claims_stats».obs ob with
    | Nil =>
      rename_i ld _ _ _
      cases hdrL_nil hh ld
    | Cons =>
      rename_i ld ecs rec hr hmul hhe _
      obtain ⟨hd', rest', he, ⟨av, cv, lv, kv, hdv, -, -, -, hcl⟩, hrest⟩ := hdrL_cons hh ld
      cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hdv
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hdv
      have hwf0 : ∀ c ∈ hd0.claims.toL, c.toL.length < p := hwf hd0 (by simp [headersL])
      have hwfR : ∀ hd ∈ headersL rest0, ∀ c ∈ hd.claims.toL, c.toL.length < p :=
        fun hd hm => hwf hd (by simp [headersL, hm])
      obtain ⟨rfl, hml1, hcs1⟩ := claims_stats_refines hd0.claims hcnt hml hcl hwf0 ecs
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hcs1
      obtain ⟨rfl, rfl, rfl⟩ := hcs1
      set s1 := claimsStats hd0.claims count maxLen
      have hmodLt : s1.fst % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
      obtain ⟨rfl, hml2, hrec⟩ := ih hmodLt hml1 hrest hwfR rec
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrec
      obtain ⟨rfl, rfl, rfl⟩ := hrec
      set s2 := headersClaimsStats rest0 (s1.fst % 2 ^ 64) s1.snd
      rw [show evalBinOp .mul (natV (if s1.fst < 2 ^ 64 then 1 else 0) : SourceValue F)
          (natV (if s2.fst < 2 ^ 64 then 1 else 0)) =
          .ok (natV ((if s1.fst < 2 ^ 64 then 1 else 0) * (if s2.fst < 2 ^ 64 then 1 else 0))) by
        simp [natV, mul_field]] at hmul
      cases hmul
      subst hr hhe
      have hSnd : (headersClaimsStats (.cons hd0 rest0) count maxLen).snd = s2.snd := by
        simp only [headersClaimsStats]
        exact headersClaimsStats_snd_eq rest0 s1.fst (s1.fst % 2 ^ 64) s1.snd
      have hFst : (headersClaimsStats (.cons hd0 rest0) count maxLen).fst =
          s1.fst + (headersClaimsStats rest0 0 s1.snd).fst := by
        simp only [headersClaimsStats]
        exact headersClaimsStats_fst_add rest0 s1.fst s1.snd
      have hS2Fst : s2.fst = s1.fst % 2 ^ 64 + (headersClaimsStats rest0 0 s1.snd).fst :=
        headersClaimsStats_fst_add rest0 (s1.fst % 2 ^ 64) s1.snd
      refine ⟨rfl, hSnd ▸ hml2, ?_⟩
      rw [hSnd, hFst]
      have hmodEq : s2.fst % 2 ^ 64 = (s1.fst + (headersClaimsStats rest0 0 s1.snd).fst) % 2 ^ 64 := by
        rw [hS2Fst, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [hmodEq]
      by_cases hs1 : s1.fst < 2 ^ 64
      · rw [hS2Fst, Nat.mod_eq_of_lt hs1]
        simp only [hs1, ↓reduceIte, Nat.one_mul]
      · have hge : ¬ (s1.fst + (headersClaimsStats rest0 0 s1.snd).fst < 2 ^ 64) := by omega
        simp only [hs1, ↓reduceIte, Nat.zero_mul, hge]

end Refine.StarkVerifier

import IxCCAiur.Compression.Refine.StarkVerifier.BoundsLists

/-! # Affine normal-form and canonical range-check refinements (`Refine.StarkVerifier.BoundsAff`)

Shared representations for the monomorphic `StarkVerifier` AdmissionSpec parity ADTs
(`AffTerm`, `OptAff`, `AffNode`, `FieldPair`, `TagEq`, `ExclEdge`, `ZwoAff`, `TripleZero`,
`BoolFacts`, `Clique`, `NegBucket`), canonical scalar range checks (`field_le_u24`,
`field_lt_16`, `field_le_64`, `field_is_neg_le_64`, `overflow_weight_of`, `rom_lanes_of`),
list utilities (`pair_in_list`, `add_field_uniq`, `add_pair_uniq`), and the sparse affine
normal-form table (`aff_terms_scale`, `aff_terms_add`, `aff_terms_eq`, `aff_eq_up_to_sign`,
`aff_drop_power`, `aff_lookup_small`, `aff_lookup_jumps`, `prior_aff`, `aff_as_const`,
`build_affs`). -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000

namespace Refine.StarkVerifier

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open MultiStarkSource.Aggregate.Obs.Names
open Aiur.Library.List (RepList nodeEnumName)

/-! ## Bundled circuit well-formedness from `SysOk` -/

/-- All circuit-level bounds provided by `SysOk` for a decoded `SysCircuit`. -/
def CircuitOk (c : SysCircuit) : Prop :=
  CircuitDagOk c ∧ c.mainWidth < 2 ^ 16 ∧ c.prepWidth < 2 ^ 16 ∧
    (lookupsL c.lookups).length < 2 ^ 16 ∧
    ∀ lk ∈ lookupsL c.lookups, lk.args.toL.length < 2 ^ 16

theorem SysOk.circuitOk {S : SysKey} (h : SysOk S) :
    ∀ c ∈ circuitsL S.circuits, CircuitOk c :=
  fun c hc => ⟨h.dagOk c hc, (h.widths c hc).1, (h.widths c hc).2,
    h.lookupCounts c hc, h.lookupArgCounts c hc⟩

/-! ## Goldilocks modular arithmetic helpers -/

theorem glPrime_eq_p : glPrime = p := rfl

theorem glAdd_canon (a b : Nat) : Canon (glAdd a b) :=
  Nat.mod_lt _ (by rw [glPrime_eq_p, p_eq]; omega)

theorem glSub_canon (a b : Nat) : Canon (glSub a b) :=
  Nat.mod_lt _ (by rw [glPrime_eq_p, p_eq]; omega)

theorem glMul_canon (a b : Nat) : Canon (glMul a b) :=
  Nat.mod_lt _ (by rw [glPrime_eq_p, p_eq]; omega)

theorem glNeg_canon (a : Nat) : Canon (glNeg a) := by
  unfold glNeg Canon
  rw [glPrime_eq_p]
  split
  · rw [p_eq]; omega
  · next h =>
    have hlt := Nat.mod_lt a (show 0 < p by rw [p_eq]; omega)
    have hnz : a % p ≠ 0 := by simpa using h
    omega

theorem natCast_mod_p (n : Nat) : ((n % p : Nat) : F) = (n : F) :=
  ZMod.natCast_mod n p

theorem glAdd_cast (a b : Nat) : ((glAdd a b : Nat) : F) = (a : F) + (b : F) := by
  unfold glAdd
  rw [glPrime_eq_p, natCast_mod_p]
  push_cast; rfl

theorem glMul_cast (a b : Nat) : ((glMul a b : Nat) : F) = (a : F) * (b : F) := by
  unfold glMul
  rw [glPrime_eq_p, natCast_mod_p]
  push_cast; rfl

theorem glNeg_cast (a : Nat) : ((glNeg a : Nat) : F) = -(a : F) := by
  unfold glNeg
  rw [glPrime_eq_p]
  split
  · next h =>
    have hm : a % p = 0 := by simpa using h
    have ha0 : (a : F) = 0 := by rw [← natCast_mod_p, hm]; simp
    simp [ha0]
  · next h =>
    have hlt : a % p < p := Nat.mod_lt a (by rw [p_eq]; omega)
    rw [Nat.cast_sub (Nat.le_of_lt hlt)]
    have hp0 : (p : F) = 0 := by decide
    rw [hp0, zero_sub, natCast_mod_p]

theorem glSub_cast (a b : Nat) : ((glSub a b : Nat) : F) = (a : F) - (b : F) := by
  unfold glSub
  rw [glPrime_eq_p, natCast_mod_p]
  have hlt : b % p ≤ a + p := by
    have := Nat.mod_lt b (show 0 < p by rw [p_eq]; omega)
    omega
  rw [Nat.cast_sub hlt, Nat.cast_add]
  have hp0 : (p : F) = 0 := by decide
  rw [hp0, add_zero, natCast_mod_p]

theorem natV_glAdd (a b : Nat) :
    evalBinOp .add (natV a : SourceValue F) (natV b) = .ok (natV (glAdd a b)) := by
  simp only [natV, add_field, Except.ok.injEq, Value.field.injEq]
  exact (glAdd_cast a b).symm

theorem natV_glSub (a b : Nat) :
    evalBinOp .sub (natV a : SourceValue F) (natV b) = .ok (natV (glSub a b)) := by
  simp only [natV, sub_field, Except.ok.injEq, Value.field.injEq]
  exact (glSub_cast a b).symm

theorem natV_glMul' (a b : Nat) :
    evalBinOp .mul (natV a : SourceValue F) (natV b) = .ok (natV (glMul a b)) := by
  simp only [natV, mul_field, Except.ok.injEq, Value.field.injEq]
  exact (glMul_cast a b).symm

theorem natV_glNeg (a : Nat) :
    evalBinOp .sub (.field 0 : SourceValue F) (natV a) = .ok (natV (glNeg a)) := by
  simp only [natV, sub_field, Except.ok.injEq, Value.field.injEq, zero_sub]
  exact (glNeg_cast a).symm

theorem natCast_eq_zero_iff (a : Nat) : (a : F) = 0 ↔ a % p = 0 := by
  constructor
  · intro h
    have hval := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_zero] at hval
    exact hval
  · intro h
    rw [← natCast_mod_p, h]; simp

theorem natCast_eq_iff (a b : Nat) : (a : F) = (b : F) ↔ a % p = b % p := by
  constructor
  · intro h
    have hval := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_natCast] at hval
    exact hval
  · intro h
    rw [← natCast_mod_p a, ← natCast_mod_p b, h]

theorem fields_is_zero_natV {a : Nat} {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ob : ObsFn W "Fields::is_zero" [natV a] h r h' cs) :
    h' = h ∧ r = natV (glIsZero a) := by
  obtain ⟨hr, hh⟩ := fields_is_zero ob.erase
  refine ⟨hh, ?_⟩
  rw [hr]
  unfold glIsZero
  rw [glPrime_eq_p]
  by_cases h0 : a % p = 0
  · simp [h0, (natCast_eq_zero_iff a).mpr h0, natV]
  · have hne : (a : F) ≠ 0 := fun e => h0 ((natCast_eq_zero_iff a).mp e)
    simp [h0, hne, natV]

theorem glIsZero_sub_eq_glEq (a b : Nat) : glIsZero (glSub a b) = glEq a b := by
  unfold glIsZero glEq
  rw [glPrime_eq_p]
  have hiff : glSub a b % p = 0 ↔ a % p = b % p := by
    rw [← natCast_eq_zero_iff, glSub_cast, sub_eq_zero, natCast_eq_iff]
  by_cases h : a % p = b % p
  · simp [h, hiff.mpr h]
  · have h2 : glSub a b % p ≠ 0 := fun e => h (hiff.mp e)
    simp [h, h2]

theorem glIsZero_le_one (a : Nat) : glIsZero a ≤ 1 := by
  unfold glIsZero; split <;> omega

theorem glEq_le_one (a b : Nat) : glEq a b ≤ 1 := by
  unfold glEq; split <;> omega

theorem glEq_canon_iff {a b : Nat} (ha : Canon a) (hb : Canon b) :
    glEq a b = 1 ↔ a = b := by
  unfold glEq Canon at *
  rw [glPrime_eq_p, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  split <;> simp_all

theorem glIsZero_canon_iff {a : Nat} (ha : Canon a) :
    glIsZero a = 1 ↔ a = 0 := by
  unfold glIsZero Canon at *
  rw [glPrime_eq_p, Nat.mod_eq_of_lt ha]
  split <;> simp_all

theorem bit_mul_le_one {a b : Nat} (ha : a ≤ 1) (hb : b ≤ 1) : a * b ≤ 1 := by
  have := Nat.mul_le_mul ha hb; simpa using this

theorem bit_mul_eq_one {a b : Nat} (ha : a ≤ 1) (h : a * b = 1) : a = 1 ∧ b = 1 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl
  · simp at h
  · simpa using h

theorem gl_to_bytes_natV {x : Nat} (hx : Canon x) {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (ob : ObsFn W "Goldilocks::gl_to_bytes" [natV x] h r h' cs) :
    h' = h ∧ r = u64V (u64BytesOfNat x) := by
  obtain ⟨hh, hr⟩ := Refine.Goldilocks.gl_to_bytes_refines ob.erase
  rw [val_natCast hx] at hr
  exact ⟨hh, hr⟩

/-! ## Canonical scalar range checks -/

private theorem u64Bytes_spec {x : Nat} (hx : x < 2 ^ 64) :
    let u := u64BytesOfNat x
    u.b0 < 256 ∧ u.b1 < 256 ∧ u.b2 < 256 ∧ u.b3 < 256 ∧
    u.b4 < 256 ∧ u.b5 < 256 ∧ u.b6 < 256 ∧ u.b7 < 256 ∧
    x = u.b0 + 256 * u.b1 + 65536 * u.b2 + 16777216 * u.b3 +
        4294967296 * u.b4 + 1099511627776 * u.b5 +
        281474976710656 * u.b6 + 72057594037927936 * u.b7 := by
  have hok := u64Ok_ofNat x
  have hnat := u64Nat_ofNat hx
  unfold U64Ok at hok
  unfold u64Nat WireBridge.u64Val at hnat
  dsimp only
  omega

private theorem proj_u64V_0 (u : U64Bytes) : projectValue (u64V u) 0 = .ok (natV u.b0) := rfl
private theorem proj_u64V_1 (u : U64Bytes) : projectValue (u64V u) 1 = .ok (natV u.b1) := rfl
private theorem proj_u64V_2 (u : U64Bytes) : projectValue (u64V u) 2 = .ok (natV u.b2) := rfl
private theorem proj_u64V_3 (u : U64Bytes) : projectValue (u64V u) 3 = .ok (natV u.b3) := rfl
private theorem proj_u64V_4 (u : U64Bytes) : projectValue (u64V u) 4 = .ok (natV u.b4) := rfl
private theorem proj_u64V_5 (u : U64Bytes) : projectValue (u64V u) 5 = .ok (natV u.b5) := rfl
private theorem proj_u64V_6 (u : U64Bytes) : projectValue (u64V u) 6 = .ok (natV u.b6) := rfl
private theorem proj_u64V_7 (u : U64Bytes) : projectValue (u64V u) 7 = .ok (natV u.b7) := rfl

theorem byte_add_natV {a b : Nat} {v : SourceValue F}
    (h : evalBinOp .add (natV a : SourceValue F) (natV b) = .ok v) : v = natV (a + b) := by
  simp only [natV, add_field, Except.ok.injEq] at h
  rw [← h, natV]; push_cast; rfl

theorem byte_mul_natV {a b : Nat} {v : SourceValue F}
    (h : evalBinOp .mul (natV a : SourceValue F) (natV b) = .ok v) : v = natV (a * b) := by
  simp only [natV, mul_field, Except.ok.injEq] at h
  rw [← h, natV]; push_cast; rfl

/-- **`StarkVerifier::field_le_u24(x)`** is `fieldLeU24 x` for every canonical `x < p`. -/
theorem field_le_u24_refines {x : Nat} (hx : Canon x) {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (ob : ObsFn W "StarkVerifier::field_le_u24" [natV x] h r h' cs) :
    h' = h ∧ r = natV (fieldLeU24 x) := by
  have hp : p = 18446744069414584321 := rfl
  have hxlt : x < 2 ^ 64 := by unfold Canon at hx; omega
  cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::field_le_u24».obs ob
  rename_i egb p4 t4 p5 t5 a45 p6 t6 a456 p7 t7 a4567 ezHi p3 t3 p0 t0 p1 t1 a01 p2 t2 a012
    ezLo ezB3 subB3 ezB3m1 hh mulLo addB3 mulFin _
  obtain ⟨rfl, rfl⟩ := gl_to_bytes_natV hx egb
  rw [proj_u64V_4] at p4; cases p4; obtain ⟨rfl, rfl⟩ := u8_to_field t4.erase
  rw [proj_u64V_5] at p5; cases p5; obtain ⟨rfl, rfl⟩ := u8_to_field t5.erase
  obtain rfl := byte_add_natV a45
  rw [proj_u64V_6] at p6; cases p6; obtain ⟨rfl, rfl⟩ := u8_to_field t6.erase
  obtain rfl := byte_add_natV a456
  rw [proj_u64V_7] at p7; cases p7; obtain ⟨rfl, rfl⟩ := u8_to_field t7.erase
  obtain rfl := byte_add_natV a4567
  obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezHi
  rw [proj_u64V_3] at p3; cases p3; obtain ⟨rfl, rfl⟩ := u8_to_field t3.erase
  rw [proj_u64V_0] at p0; cases p0; obtain ⟨rfl, rfl⟩ := u8_to_field t0.erase
  rw [proj_u64V_1] at p1; cases p1; obtain ⟨rfl, rfl⟩ := u8_to_field t1.erase
  obtain rfl := byte_add_natV a01
  rw [proj_u64V_2] at p2; cases p2; obtain ⟨rfl, rfl⟩ := u8_to_field t2.erase
  obtain rfl := byte_add_natV a012
  obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezLo
  obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezB3
  rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glSub] at subB3; cases subB3
  obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezB3m1
  rw [glIsZero_sub_eq_glEq] at mulLo
  obtain rfl := byte_mul_natV mulLo
  obtain rfl := byte_add_natV addB3
  obtain rfl := byte_mul_natV mulFin
  refine ⟨hh, ?_⟩
  obtain ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hxeq⟩ := u64Bytes_spec hxlt
  set u := u64BytesOfNat x
  have h1 : u.b4 + u.b5 + u.b6 + u.b7 < p := by rw [hp]; omega
  have h2 : u.b0 + u.b1 + u.b2 < p := by rw [hp]; omega
  have h3 : u.b3 < p := by rw [hp]; omega
  simp only [glIsZero, glEq, glPrime_eq_p, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2,
    Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt (show 1 < p by rw [hp]; omega), fieldLeU24]
  apply congrArg natV
  by_cases hle : x ≤ 16777216
  · by_cases heq : x = 16777216
    · have hhi : u.b4 + u.b5 + u.b6 + u.b7 = 0 := by omega
      have hb3e : u.b3 = 1 := by omega
      have hlo : u.b0 + u.b1 + u.b2 = 0 := by omega
      simp [hle, hhi, hb3e, hlo]; try omega
    · have hhi : u.b4 + u.b5 + u.b6 + u.b7 = 0 := by omega
      have hb3e : u.b3 = 0 := by omega
      simp [hle, hhi, hb3e]
  · by_cases hhi : u.b4 + u.b5 + u.b6 + u.b7 = 0
    · by_cases hb3e : u.b3 = 1
      · have hlo : u.b0 + u.b1 + u.b2 ≠ 0 := by omega
        simp [hle, hhi, hb3e, hlo]; try omega
      · have hb30 : u.b3 ≠ 0 := by omega
        simp [hle, hhi, hb30, hb3e]
    · simp [hle, hhi]; omega

/-- **`StarkVerifier::field_lt_16(x)`** is `fieldLt16 x` for every canonical `x < p`. -/
theorem field_lt_16_refines {x : Nat} (hx : Canon x) {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (ob : ObsFn W "StarkVerifier::field_lt_16" [natV x] h r h' cs) :
    h' = h ∧ r = natV (fieldLt16 x) := by
  have hp : p = 18446744069414584321 := rfl
  have hxlt : x < 2 ^ 64 := by unfold Canon at hx; omega
  cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::field_lt_16».obs ob
  rename_i egb p1 t1 p2 t2 a12 p3 t3 a123 p4 t4 a1234 p5 t5 a12345 p6 t6 a123456 p7 t7 a1234567
    ezHi p0 elt mulFin _
  obtain ⟨rfl, rfl⟩ := gl_to_bytes_natV hx egb
  rw [proj_u64V_1] at p1; cases p1; obtain ⟨rfl, rfl⟩ := u8_to_field t1.erase
  rw [proj_u64V_2] at p2; cases p2; obtain ⟨rfl, rfl⟩ := u8_to_field t2.erase
  obtain rfl := byte_add_natV a12
  rw [proj_u64V_3] at p3; cases p3; obtain ⟨rfl, rfl⟩ := u8_to_field t3.erase
  obtain rfl := byte_add_natV a123
  rw [proj_u64V_4] at p4; cases p4; obtain ⟨rfl, rfl⟩ := u8_to_field t4.erase
  obtain rfl := byte_add_natV a1234
  rw [proj_u64V_5] at p5; cases p5; obtain ⟨rfl, rfl⟩ := u8_to_field t5.erase
  obtain rfl := byte_add_natV a12345
  rw [proj_u64V_6] at p6; cases p6; obtain ⟨rfl, rfl⟩ := u8_to_field t6.erase
  obtain rfl := byte_add_natV a123456
  rw [proj_u64V_7] at p7; cases p7; obtain ⟨rfl, rfl⟩ := u8_to_field t7.erase
  obtain rfl := byte_add_natV a1234567
  obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezHi
  rw [proj_u64V_0] at p0; cases p0
  rw [show (Value.field 16 : SourceValue F) = natV 16 by rfl] at elt
  obtain ⟨rfl, rfl⟩ := u8_less_than (by simp [u64BytesOfNat]; omega) (by omega) elt.erase
  obtain rfl := byte_mul_natV mulFin
  refine ⟨rfl, ?_⟩
  obtain ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hxeq⟩ := u64Bytes_spec hxlt
  set u := u64BytesOfNat x
  have hsum : u.b1 + u.b2 + u.b3 + u.b4 + u.b5 + u.b6 + u.b7 < p := by rw [hp]; omega
  simp only [glIsZero, glPrime_eq_p, Nat.mod_eq_of_lt hsum, fieldLt16]
  apply congrArg natV
  by_cases hlt : x < 16
  · have hhi : u.b1 + u.b2 + u.b3 + u.b4 + u.b5 + u.b6 + u.b7 = 0 := by omega
    have hlo : u.b0 < 16 := by omega
    simp [hlt, hhi, hlo]
  · by_cases hhi : u.b1 + u.b2 + u.b3 + u.b4 + u.b5 + u.b6 + u.b7 = 0
    · have hlo : ¬ u.b0 < 16 := by omega
      simp [hlt, hhi, hlo]
    · simp [hlt, hhi]; omega

/-- **`StarkVerifier::field_le_64(x)`** is `fieldLe64 x` for every canonical `x < p`. -/
theorem field_le_64_refines {x : Nat} (hx : Canon x) {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (ob : ObsFn W "StarkVerifier::field_le_64" [natV x] h r h' cs) :
    h' = h ∧ r = natV (fieldLe64 x) := by
  have hp : p = 18446744069414584321 := rfl
  have hxlt : x < 2 ^ 64 := by unfold Canon at hx; omega
  cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::field_le_64».obs ob
  rename_i egb p1 t1 p2 t2 a12 p3 t3 a123 p4 t4 a1234 p5 t5 a12345 p6 t6 a123456 p7 t7 a1234567
    ezHi p0 elt mulFin _
  obtain ⟨rfl, rfl⟩ := gl_to_bytes_natV hx egb
  rw [proj_u64V_1] at p1; cases p1; obtain ⟨rfl, rfl⟩ := u8_to_field t1.erase
  rw [proj_u64V_2] at p2; cases p2; obtain ⟨rfl, rfl⟩ := u8_to_field t2.erase
  obtain rfl := byte_add_natV a12
  rw [proj_u64V_3] at p3; cases p3; obtain ⟨rfl, rfl⟩ := u8_to_field t3.erase
  obtain rfl := byte_add_natV a123
  rw [proj_u64V_4] at p4; cases p4; obtain ⟨rfl, rfl⟩ := u8_to_field t4.erase
  obtain rfl := byte_add_natV a1234
  rw [proj_u64V_5] at p5; cases p5; obtain ⟨rfl, rfl⟩ := u8_to_field t5.erase
  obtain rfl := byte_add_natV a12345
  rw [proj_u64V_6] at p6; cases p6; obtain ⟨rfl, rfl⟩ := u8_to_field t6.erase
  obtain rfl := byte_add_natV a123456
  rw [proj_u64V_7] at p7; cases p7; obtain ⟨rfl, rfl⟩ := u8_to_field t7.erase
  obtain rfl := byte_add_natV a1234567
  obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezHi
  rw [proj_u64V_0] at p0; cases p0
  rw [show (Value.field 65 : SourceValue F) = natV 65 by rfl] at elt
  obtain ⟨rfl, rfl⟩ := u8_less_than (by simp [u64BytesOfNat]; omega) (by omega) elt.erase
  obtain rfl := byte_mul_natV mulFin
  refine ⟨rfl, ?_⟩
  obtain ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hxeq⟩ := u64Bytes_spec hxlt
  set u := u64BytesOfNat x
  have hsum : u.b1 + u.b2 + u.b3 + u.b4 + u.b5 + u.b6 + u.b7 < p := by rw [hp]; omega
  simp only [glIsZero, glPrime_eq_p, Nat.mod_eq_of_lt hsum, fieldLe64]
  apply congrArg natV
  by_cases hle : x ≤ 64
  · have hhi : u.b1 + u.b2 + u.b3 + u.b4 + u.b5 + u.b6 + u.b7 = 0 := by omega
    have hlo : u.b0 < 65 := by omega
    simp [hle, hhi, hlo]
  · by_cases hhi : u.b1 + u.b2 + u.b3 + u.b4 + u.b5 + u.b6 + u.b7 = 0
    · have hlo : ¬ u.b0 < 65 := by omega
      simp [hle, hhi, hlo]
    · simp [hle, hhi]; omega

/-- **`StarkVerifier::field_le_128(x)`** is `fieldLe128 x` for every canonical `x < p`. -/
theorem field_le_128_refines {x : Nat} (hx : Canon x) {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (ob : ObsFn W "StarkVerifier::field_le_128" [natV x] h r h' cs) :
    h' = h ∧ r = natV (fieldLe128 x) := by
  have hp : p = 18446744069414584321 := rfl
  have hxlt : x < 2 ^ 64 := by unfold Canon at hx; omega
  cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::field_le_128».obs ob
  rename_i egb p1 t1 p2 t2 a12 p3 t3 a123 p4 t4 a1234 p5 t5 a12345 p6 t6 a123456 p7 t7 a1234567
    ezHi p0 elt mulFin _
  obtain ⟨rfl, rfl⟩ := gl_to_bytes_natV hx egb
  rw [proj_u64V_1] at p1; cases p1; obtain ⟨rfl, rfl⟩ := u8_to_field t1.erase
  rw [proj_u64V_2] at p2; cases p2; obtain ⟨rfl, rfl⟩ := u8_to_field t2.erase
  obtain rfl := byte_add_natV a12
  rw [proj_u64V_3] at p3; cases p3; obtain ⟨rfl, rfl⟩ := u8_to_field t3.erase
  obtain rfl := byte_add_natV a123
  rw [proj_u64V_4] at p4; cases p4; obtain ⟨rfl, rfl⟩ := u8_to_field t4.erase
  obtain rfl := byte_add_natV a1234
  rw [proj_u64V_5] at p5; cases p5; obtain ⟨rfl, rfl⟩ := u8_to_field t5.erase
  obtain rfl := byte_add_natV a12345
  rw [proj_u64V_6] at p6; cases p6; obtain ⟨rfl, rfl⟩ := u8_to_field t6.erase
  obtain rfl := byte_add_natV a123456
  rw [proj_u64V_7] at p7; cases p7; obtain ⟨rfl, rfl⟩ := u8_to_field t7.erase
  obtain rfl := byte_add_natV a1234567
  obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezHi
  rw [proj_u64V_0] at p0; cases p0
  rw [show (Value.field 129 : SourceValue F) = natV 129 by rfl] at elt
  obtain ⟨rfl, rfl⟩ := u8_less_than (by simp [u64BytesOfNat]; omega) (by omega) elt.erase
  obtain rfl := byte_mul_natV mulFin
  refine ⟨rfl, ?_⟩
  obtain ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hxeq⟩ := u64Bytes_spec hxlt
  set u := u64BytesOfNat x
  have hsum : u.b1 + u.b2 + u.b3 + u.b4 + u.b5 + u.b6 + u.b7 < p := by rw [hp]; omega
  simp only [glIsZero, glPrime_eq_p, Nat.mod_eq_of_lt hsum, fieldLe128]
  apply congrArg natV
  by_cases hle : x ≤ 128
  · have hhi : u.b1 + u.b2 + u.b3 + u.b4 + u.b5 + u.b6 + u.b7 = 0 := by omega
    have hlo : u.b0 < 129 := by omega
    simp [hle, hhi, hlo]
  · by_cases hhi : u.b1 + u.b2 + u.b3 + u.b4 + u.b5 + u.b6 + u.b7 = 0
    · have hlo : ¬ u.b0 < 129 := by omega
      simp [hle, hhi, hlo]
    · simp [hle, hhi]; omega

theorem fieldLe128_le_one (x : Nat) : fieldLe128 x ≤ 1 := by
  unfold fieldLe128; split <;> omega

theorem fieldLe128_eq_one_iff {x : Nat} : fieldLe128 x = 1 ↔ x ≤ 128 := by
  unfold fieldLe128; split <;> simp_all

/-- **`StarkVerifier::field_is_neg_le_64(x)`** is `fieldIsNegLe64 x` for canonical `x < p`. -/
theorem field_is_neg_le_64_refines {x : Nat} (_hx : Canon x) {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (ob : ObsFn W "StarkVerifier::field_is_neg_le_64" [natV x] h r h' cs) :
    h' = h ∧ r = .tuple [natV (fieldIsNegLe64 x).fst, natV (fieldIsNegLe64 x).snd] := by
  cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::field_is_neg_le_64».obs ob
  rename_i hneg ez hsub1 ele64 hmulOk hr hmulD hh _
  rw [natV_glNeg] at hneg; cases hneg
  obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez
  rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glSub] at hsub1; cases hsub1
  obtain ⟨rfl, rfl⟩ := field_le_64_refines (glNeg_canon x) ele64
  obtain rfl := byte_mul_natV hmulOk
  obtain rfl := byte_mul_natV hmulD
  subst hr hh
  refine ⟨rfl, ?_⟩
  unfold fieldIsNegLe64 fieldLe64
  set d := glNeg x
  have hd : Canon d := glNeg_canon x
  by_cases hd0 : d = 0
  · simp [hd0, glIsZero, glSub, glPrime_eq_p, p_eq, natV]
  · have hdz : glIsZero d = 0 := by
      have := glIsZero_canon_iff hd
      have hle := glIsZero_le_one d
      omega
    have hs1 : glSub 1 0 = 1 := by simp [glSub, glPrime_eq_p, p_eq]
    by_cases h64 : d ≤ 64
    · simp [hd0, hdz, hs1, h64, natV]
    · simp [hd0, hdz, hs1, h64, natV]

/-- **`StarkVerifier::overflow_weight_of(send_sum)`** is `overflowWeightOf send_sum` for
`send_sum < 2^56`. -/
theorem overflow_weight_of_refines {x : Nat} (hx : x < 2 ^ 56) {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (ob : ObsFn W "StarkVerifier::overflow_weight_of" [natV x] h r h' cs) :
    h' = h ∧ r = natV (overflowWeightOf x) := by
  have hp : p = 18446744069414584321 := rfl
  have hxC : Canon x := canon_of_lt (by omega)
  cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::overflow_weight_of».obs ob with
  | n1 =>
    rename_i ele hr hh _
    obtain ⟨rfl, he⟩ := field_le_u24_refines hxC ele
    have hle : x ≤ 16777216 := by
      unfold fieldLeU24 at he
      by_contra hgt; simp [hgt, natV] at he
    exact ⟨hh, by rw [hr]; simp [overflowWeightOf, hle, natV]⟩
  | other =>
    rename_i ele hne egb p3 t3 p4 t4 m4 a34 p5 t5 m5 a345 p6 t6 m6 a3456 p0 t0 p1 t1 a01
      p2 t2 a012 ezLo subNz hh addFin _
    obtain ⟨rfl, rfl⟩ := field_le_u24_refines hxC ele
    have hgt : ¬ x ≤ 16777216 := by
      intro hle; apply hne; simp [fieldLeU24, hle, natV]
    obtain ⟨rfl, rfl⟩ := gl_to_bytes_natV hxC egb
    rw [proj_u64V_3] at p3; cases p3; obtain ⟨rfl, rfl⟩ := u8_to_field t3.erase
    rw [proj_u64V_4] at p4; cases p4; obtain ⟨rfl, rfl⟩ := u8_to_field t4.erase
    rw [show (Value.field 256 : SourceValue F) = natV 256 by rfl] at m4
    obtain rfl := byte_mul_natV m4; obtain rfl := byte_add_natV a34
    rw [proj_u64V_5] at p5; cases p5; obtain ⟨rfl, rfl⟩ := u8_to_field t5.erase
    rw [show (Value.field 65536 : SourceValue F) = natV 65536 by rfl] at m5
    obtain rfl := byte_mul_natV m5; obtain rfl := byte_add_natV a345
    rw [proj_u64V_6] at p6; cases p6; obtain ⟨rfl, rfl⟩ := u8_to_field t6.erase
    rw [show (Value.field 16777216 : SourceValue F) = natV 16777216 by rfl] at m6
    obtain rfl := byte_mul_natV m6; obtain rfl := byte_add_natV a3456
    rw [proj_u64V_0] at p0; cases p0; obtain ⟨rfl, rfl⟩ := u8_to_field t0.erase
    rw [proj_u64V_1] at p1; cases p1; obtain ⟨rfl, rfl⟩ := u8_to_field t1.erase
    obtain rfl := byte_add_natV a01
    rw [proj_u64V_2] at p2; cases p2; obtain ⟨rfl, rfl⟩ := u8_to_field t2.erase
    obtain rfl := byte_add_natV a012
    obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezLo
    rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glSub] at subNz; cases subNz
    obtain rfl := byte_add_natV addFin
    refine ⟨hh, ?_⟩
    obtain ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hxeq⟩ := u64Bytes_spec (by omega : x < 2 ^ 64)
    set u := u64BytesOfNat x
    have hb7z : u.b7 = 0 := by omega
    have hloLt : u.b0 + u.b1 + u.b2 < p := by rw [hp]; omega
    simp only [overflowWeightOf, hgt, ↓reduceIte, glIsZero, glSub, glPrime_eq_p,
      Nat.mod_eq_of_lt hloLt, hp]
    apply congrArg natV
    by_cases hrem : u.b0 + u.b1 + u.b2 = 0
    · simp only [hrem, ↓reduceIte, beq_self_eq_true]; omega
    · simp only [hrem, beq_iff_eq, ↓reduceIte]; omega

/-- **`StarkVerifier::rom_lanes_of(w)`** is `romLanesOf w` for every canonical `w < p`. -/
theorem rom_lanes_of_refines {w : Nat} (hw : Canon w) {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (ob : ObsFn W "StarkVerifier::rom_lanes_of" [natV w] h r h' cs) :
    h' = h ∧ r = natV (romLanesOf w) := by
  have eqK : ∀ k : Nat, k ≤ 12 → (natV w : SourceValue F) = .field (k : F) → w = k := fun k hk e =>
    natCast_inj hw (canon_of_lt (by omega)) (Value.field.inj e)
  cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::rom_lanes_of».obs ob with
  | n0 => rename_i e hr hh _; have := eqK 0 (by omega) (by simpa using e); subst this; exact ⟨hh, by rw [hr]; rfl⟩
  | n1 => rename_i _ e hr hh _; have := eqK 1 (by omega) (by simpa using e); subst this; exact ⟨hh, by rw [hr]; rfl⟩
  | n2 => rename_i _ _ e hr hh _; have := eqK 2 (by omega) (by simpa using e); subst this; exact ⟨hh, by rw [hr]; rfl⟩
  | n3 => rename_i _ _ _ e hr hh _; have := eqK 3 (by omega) (by simpa using e); subst this; exact ⟨hh, by rw [hr]; rfl⟩
  | n4 => rename_i _ _ _ _ e hr hh _; have := eqK 4 (by omega) (by simpa using e); subst this; exact ⟨hh, by rw [hr]; rfl⟩
  | n5 => rename_i _ _ _ _ _ e hr hh _; have := eqK 5 (by omega) (by simpa using e); subst this; exact ⟨hh, by rw [hr]; rfl⟩
  | n6 => rename_i _ _ _ _ _ _ e hr hh _; have := eqK 6 (by omega) (by simpa using e); subst this; exact ⟨hh, by rw [hr]; rfl⟩
  | n7 => rename_i _ _ _ _ _ _ _ e hr hh _; have := eqK 7 (by omega) (by simpa using e); subst this; exact ⟨hh, by rw [hr]; rfl⟩
  | n8 => rename_i _ _ _ _ _ _ _ _ e hr hh _; have := eqK 8 (by omega) (by simpa using e); subst this; exact ⟨hh, by rw [hr]; rfl⟩
  | n9 => rename_i _ _ _ _ _ _ _ _ _ e hr hh _; have := eqK 9 (by omega) (by simpa using e); subst this; exact ⟨hh, by rw [hr]; rfl⟩
  | n10 => rename_i _ _ _ _ _ _ _ _ _ _ e hr hh _; have := eqK 10 (by omega) (by simpa using e); subst this; exact ⟨hh, by rw [hr]; rfl⟩
  | n11 => rename_i _ _ _ _ _ _ _ _ _ _ _ e hr hh _; have := eqK 11 (by omega) (by simpa using e); subst this; exact ⟨hh, by rw [hr]; rfl⟩
  | n12 => rename_i _ _ _ _ _ _ _ _ _ _ _ _ e hr hh _; have := eqK 12 (by omega) (by simpa using e); subst this; exact ⟨hh, by rw [hr]; rfl⟩
  | other =>
    rename_i h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hr hh _
    have hgt : ¬ w ≤ 12 := by
      intro hle
      have hne : ∀ k : Nat, (natV w : SourceValue F) ≠ .field (k : F) → w ≠ k := fun k h e =>
        h (by simp [natV, e])
      have := hne 0 (by simpa using h0); have := hne 1 (by simpa using h1)
      have := hne 2 (by simpa using h2); have := hne 3 (by simpa using h3)
      have := hne 4 (by simpa using h4); have := hne 5 (by simpa using h5)
      have := hne 6 (by simpa using h6); have := hne 7 (by simpa using h7)
      have := hne 8 (by simpa using h8); have := hne 9 (by simpa using h9)
      have := hne 10 (by simpa using h10); have := hne 11 (by simpa using h11)
      have := hne 12 (by simpa using h12)
      omega
    exact ⟨hh, by rw [hr]; unfold romLanesOf; split_ifs <;> first | omega | rfl⟩

/-! ## ADT list conversions and representations -/

def affTermsL : AffTermList → List AffTerm
  | .nil => []
  | .cons x xs => x :: affTermsL xs

def optAffsL : OptAffList → List OptAff
  | .nil => []
  | .cons x xs => x :: optAffsL xs

def affNodesL : AffNodeList → List AffNode
  | .nil => []
  | .cons x xs => x :: affNodesL xs

def fieldPairsL : FieldPairList → List FieldPair
  | .nil => []
  | .cons x xs => x :: fieldPairsL xs

def tagEqsL : TagEqList → List TagEq
  | .nil => []
  | .cons x xs => x :: tagEqsL xs

def exclEdgesL : ExclEdgeList → List ExclEdge
  | .nil => []
  | .cons x xs => x :: exclEdgesL xs

def zwoAffsL : ZwoAffList → List ZwoAff
  | .nil => []
  | .cons x xs => x :: zwoAffsL xs

def tripleZerosL : TripleZeroList → List TripleZero
  | .nil => []
  | .cons x xs => x :: tripleZerosL xs

def colListsL : ColListList → List ColList
  | .nil => []
  | .cons x xs => x :: colListsL xs

def colListPairsL : ColListPairList → List ColListPair
  | .nil => []
  | .cons x xs => x :: colListPairsL xs

def cliquesL : CliqueList → List Clique
  | .nil => []
  | .cons x xs => x :: cliquesL xs

def negBucketsL : NegBucketList → List NegBucket
  | .nil => []
  | .cons x xs => x :: negBucketsL xs

theorem affTermListLen_eq : ∀ ts : AffTermList, affTermListLen ts = (affTermsL ts).length
  | .nil => rfl
  | .cons _ rest => by simp [affTermListLen, affTermsL, affTermListLen_eq rest]; omega

def RepAffTerm (_h : Heap F) (t : AffTerm) (v : SourceValue F) : Prop :=
  v = .construct "StarkVerifier::AffTerm" "Mk" [natV t.col, natV t.coeff] ∧
    t.col < 2 ^ 16 ∧ Canon t.coeff

def RepAffTermList (h : Heap F) (ts : AffTermList) (v : SourceValue F) : Prop :=
  RepList «Lists::Node<StarkVerifier::AffTerm>» RepAffTerm h (affTermsL ts) v

def RepOptAff (h : Heap F) : OptAff → SourceValue F → Prop
  | .none, v => v = .construct "StarkVerifier::OptAff" "None" []
  | .some c ts, v => ∃ tv, v = .construct "StarkVerifier::OptAff" "Some" [natV c, tv] ∧
      Canon c ∧ RepAffTermList h ts tv ∧ (affTermsL ts).length ≤ 128

def RepOptAffList (h : Heap F) (xs : OptAffList) (v : SourceValue F) : Prop :=
  RepList «Lists::Node<StarkVerifier::OptAff>» RepOptAff h (optAffsL xs) v

def RepAffNode (h : Heap F) (n : AffNode) (v : SourceValue F) : Prop :=
  ∃ tv, v = .construct "StarkVerifier::AffNode" "Mk" [natV n.c, tv] ∧
    Canon n.c ∧ RepAffTermList h n.ts tv ∧ (affTermsL n.ts).length ≤ 128

def RepAffNodeList (h : Heap F) (xs : AffNodeList) (v : SourceValue F) : Prop :=
  RepList «Lists::Node<StarkVerifier::AffNode>» RepAffNode h (affNodesL xs) v

def RepFieldPair (_h : Heap F) (pr : FieldPair) (v : SourceValue F) : Prop :=
  v = .construct "StarkVerifier::FieldPair" "Mk" [natV pr.fst, natV pr.snd] ∧
    Canon pr.fst ∧ Canon pr.snd

def RepFieldPairList (h : Heap F) (xs : FieldPairList) (v : SourceValue F) : Prop :=
  RepList «Lists::Node<StarkVerifier::FieldPair>» RepFieldPair h (fieldPairsL xs) v

def RepTagEq (_h : Heap F) (tg : TagEq) (v : SourceValue F) : Prop :=
  v = .construct "StarkVerifier::TagEq" "Mk" [natV tg.xCol, natV tg.uCol, natV tg.val] ∧
    Canon tg.xCol ∧ Canon tg.uCol ∧ Canon tg.val

def RepTagEqList (h : Heap F) (xs : TagEqList) (v : SourceValue F) : Prop :=
  RepList «Lists::Node<StarkVerifier::TagEq>» RepTagEq h (tagEqsL xs) v

def RepExclEdge (h : Heap F) (e : ExclEdge) (v : SourceValue F) : Prop :=
  ∃ cv, v = .construct "StarkVerifier::ExclEdge" "Mk" [natV e.uCol, cv] ∧
    Canon e.uCol ∧ RepNatList h e.cols cv

def RepExclEdgeList (h : Heap F) (xs : ExclEdgeList) (v : SourceValue F) : Prop :=
  RepList «Lists::Node<StarkVerifier::ExclEdge>» RepExclEdge h (exclEdgesL xs) v

def RepZwoAff (h : Heap F) (z : ZwoAff) (v : SourceValue F) : Prop :=
  ∃ tv, v = .construct "StarkVerifier::ZwoAff" "Mk" [natV z.sCol, natV z.c, tv] ∧
    Canon z.sCol ∧ Canon z.c ∧ RepAffTermList h z.ts tv ∧ (affTermsL z.ts).length ≤ 128

def RepZwoAffList (h : Heap F) (xs : ZwoAffList) (v : SourceValue F) : Prop :=
  RepList «Lists::Node<StarkVerifier::ZwoAff>» RepZwoAff h (zwoAffsL xs) v

def RepTripleZero (h : Heap F) (t : TripleZero) (v : SourceValue F) : Prop :=
  ∃ v0 v1 v2, v = .construct "StarkVerifier::TripleZero" "Mk" [v0, v1, v2] ∧
    RepAffNode h t.f0 v0 ∧ RepAffNode h t.f1 v1 ∧ RepAffNode h t.f2 v2

def RepTripleZeroList (h : Heap F) (xs : TripleZeroList) (v : SourceValue F) : Prop :=
  RepList «Lists::Node<StarkVerifier::TripleZero>» RepTripleZero h (tripleZerosL xs) v

def RepColList (h : Heap F) (cl : ColList) (v : SourceValue F) : Prop :=
  ∃ cv, v = .construct "StarkVerifier::ColList" "Mk" [cv] ∧ RepNatList h cl.cols cv

def RepColListList (h : Heap F) (xs : ColListList) (v : SourceValue F) : Prop :=
  RepList «Lists::Node<StarkVerifier::ColList>» RepColList h (colListsL xs) v

def RepColListPair (h : Heap F) (cp : ColListPair) (v : SourceValue F) : Prop :=
  ∃ av rv, v = .construct "StarkVerifier::ColListPair" "Mk" [av, rv] ∧
    RepNatList h cp.acols av ∧ RepNatList h cp.rcols rv

def RepColListPairList (h : Heap F) (xs : ColListPairList) (v : SourceValue F) : Prop :=
  RepList «Lists::Node<StarkVerifier::ColListPair>» RepColListPair h (colListPairsL xs) v

def RepBoolFacts (h : Heap F) (f : BoolFacts) (v : SourceValue F) : Prop :=
  ∃ zv vb zw dj za mb, v = .construct "StarkVerifier::BoolFacts" "Mk" [zv, vb, zw, dj, za, mb] ∧
    RepNatList h f.zvars zv ∧ RepNatList h f.vbool vb ∧ RepFieldPairList h f.zwo zw ∧
    RepFieldPairList h f.disj dj ∧ RepZwoAffList h f.zaffs za ∧ RepAffNodeList h f.mbools mb

def RepClique (h : Heap F) (cl : Clique) (v : SourceValue F) : Prop :=
  ∃ cv, v = .construct "StarkVerifier::Clique" "Mk" [cv, natV cl.maxCoeff] ∧
    RepNatList h cl.cols cv ∧ cl.maxCoeff ≤ 2 ^ 24

def RepCliqueList (h : Heap F) (xs : CliqueList) (v : SourceValue F) : Prop :=
  RepList «Lists::Node<StarkVerifier::Clique>» RepClique h (cliquesL xs) v

def RepNegBucket (h : Heap F) (bk : NegBucket) (v : SourceValue F) : Prop :=
  ∃ pv, v = .construct "StarkVerifier::Bucket" "Mk" [natV bk.posCol, pv] ∧
    Canon bk.posCol ∧ RepNatList h bk.placed pv

def RepNegBucketList (h : Heap F) (xs : NegBucketList) (v : SourceValue F) : Prop :=
  RepList «Lists::Node<StarkVerifier::Bucket>» RepNegBucket h (negBucketsL xs) v

/-! ## Heap monotonicity -/

theorem repAffTerm_mono : HeapMono₂ RepAffTerm := fun _ _ _ _ _ r => r
theorem repAffTermList_mono : HeapMono₂ RepAffTermList :=
  fun _ _ _ _ ext r => Aiur.Library.List.repList_heapMono₂ _ repAffTerm_mono ext r
theorem repOptAff_mono : HeapMono₂ RepOptAff := by
  intro _ _ x _ ext r
  cases x with
  | none => exact r
  | some c ts =>
    obtain ⟨tv, hv, hc, hts, hlen⟩ := r
    exact ⟨tv, hv, hc, repAffTermList_mono ext hts, hlen⟩
theorem repOptAffList_mono : HeapMono₂ RepOptAffList :=
  fun _ _ _ _ ext r => Aiur.Library.List.repList_heapMono₂ _ repOptAff_mono ext r
theorem repAffNode_mono : HeapMono₂ RepAffNode := by
  intro _ _ _ _ ext ⟨tv, hv, hc, hts, hlen⟩
  exact ⟨tv, hv, hc, repAffTermList_mono ext hts, hlen⟩
theorem repAffNodeList_mono : HeapMono₂ RepAffNodeList :=
  fun _ _ _ _ ext r => Aiur.Library.List.repList_heapMono₂ _ repAffNode_mono ext r
theorem repFieldPair_mono : HeapMono₂ RepFieldPair := fun _ _ _ _ _ r => r
theorem repFieldPairList_mono : HeapMono₂ RepFieldPairList :=
  fun _ _ _ _ ext r => Aiur.Library.List.repList_heapMono₂ _ repFieldPair_mono ext r
theorem repTagEq_mono : HeapMono₂ RepTagEq := fun _ _ _ _ _ r => r
theorem repTagEqList_mono : HeapMono₂ RepTagEqList :=
  fun _ _ _ _ ext r => Aiur.Library.List.repList_heapMono₂ _ repTagEq_mono ext r
theorem repExclEdge_mono : HeapMono₂ RepExclEdge := by
  intro _ _ _ _ ext ⟨cv, hv, hc, hcs⟩
  exact ⟨cv, hv, hc, repNatList_mono ext hcs⟩
theorem repExclEdgeList_mono : HeapMono₂ RepExclEdgeList :=
  fun _ _ _ _ ext r => Aiur.Library.List.repList_heapMono₂ _ repExclEdge_mono ext r
theorem repZwoAff_mono : HeapMono₂ RepZwoAff := by
  intro _ _ _ _ ext ⟨tv, hv, hs, hc, hts, hlen⟩
  exact ⟨tv, hv, hs, hc, repAffTermList_mono ext hts, hlen⟩
theorem repZwoAffList_mono : HeapMono₂ RepZwoAffList :=
  fun _ _ _ _ ext r => Aiur.Library.List.repList_heapMono₂ _ repZwoAff_mono ext r
theorem repTripleZero_mono : HeapMono₂ RepTripleZero := by
  intro _ _ _ _ ext ⟨v0, v1, v2, hv, h0, h1, h2⟩
  exact ⟨v0, v1, v2, hv, repAffNode_mono ext h0, repAffNode_mono ext h1, repAffNode_mono ext h2⟩
theorem repTripleZeroList_mono : HeapMono₂ RepTripleZeroList :=
  fun _ _ _ _ ext r => Aiur.Library.List.repList_heapMono₂ _ repTripleZero_mono ext r
theorem repColList_mono : HeapMono₂ RepColList := by
  intro _ _ _ _ ext ⟨cv, hv, hcs⟩
  exact ⟨cv, hv, repNatList_mono ext hcs⟩
theorem repColListList_mono : HeapMono₂ RepColListList :=
  fun _ _ _ _ ext r => Aiur.Library.List.repList_heapMono₂ _ repColList_mono ext r
theorem repColListPair_mono : HeapMono₂ RepColListPair := by
  intro _ _ _ _ ext ⟨av, rv, hv, ha, hr⟩
  exact ⟨av, rv, hv, repNatList_mono ext ha, repNatList_mono ext hr⟩
theorem repColListPairList_mono : HeapMono₂ RepColListPairList :=
  fun _ _ _ _ ext r => Aiur.Library.List.repList_heapMono₂ _ repColListPair_mono ext r
theorem repBoolFacts_mono : HeapMono₂ RepBoolFacts := by
  intro _ _ _ _ ext ⟨zv, vb, zw, dj, za, mb, hv, h1, h2, h3, h4, h5, h6⟩
  exact ⟨zv, vb, zw, dj, za, mb, hv, repNatList_mono ext h1, repNatList_mono ext h2,
    repFieldPairList_mono ext h3, repFieldPairList_mono ext h4, repZwoAffList_mono ext h5,
    repAffNodeList_mono ext h6⟩
theorem repClique_mono : HeapMono₂ RepClique := by
  intro _ _ _ _ ext ⟨cv, hv, hcs, hm⟩
  exact ⟨cv, hv, repNatList_mono ext hcs, hm⟩
theorem repCliqueList_mono : HeapMono₂ RepCliqueList :=
  fun _ _ _ _ ext r => Aiur.Library.List.repList_heapMono₂ _ repClique_mono ext r
theorem repNegBucket_mono : HeapMono₂ RepNegBucket := by
  intro _ _ _ _ ext ⟨pv, hv, hc, hp⟩
  exact ⟨pv, hv, hc, repNatList_mono ext hp⟩
theorem repNegBucketList_mono : HeapMono₂ RepNegBucketList :=
  fun _ _ _ _ ext r => Aiur.Library.List.repList_heapMono₂ _ repNegBucket_mono ext r

/-! ## Generic list store / inversion helpers -/

theorem repList_store_nil {α : Type} {en : String} {R : Heap F → α → SourceValue F → Prop}
    (h : Heap F) :
    RepList en R (h ++ [.construct en "Nil" []]) [] (.ptr (.enum en) h.length) :=
  .nil (by simp)

theorem repList_store_cons {α : Type} {en : String} {R : Heap F → α → SourceValue F → Prop}
    (hR : HeapMono₂ R) {h : Heap F} {x : α} {xs : List α} {xv p : SourceValue F}
    (hx : R h x xv) (hxs : RepList en R h xs p) :
    RepList en R (h ++ [.construct en "Cons" [xv, p]]) (x :: xs) (.ptr (.enum en) h.length) :=
  .cons (by simp) (hR (Heap.Extends.snoc _ _) hx)
    (Aiur.Library.List.repList_heapMono₂ _ hR (Heap.Extends.snoc _ _) hxs)

theorem affTermL_nil {h : Heap F} {l : AffTermList} {v : SourceValue F}
    (hl : RepAffTermList h l v)
    (ld : loadValue h v = .ok (.construct «Lists::Node<StarkVerifier::AffTerm>» "Nil" [])) :
    l = .nil := by
  have e := repList_nil hl ld
  cases l with | nil => rfl | cons _ _ => simp [affTermsL] at e

theorem affTermL_cons {h : Heap F} {l : AffTermList} {v x y : SourceValue F}
    (hl : RepAffTermList h l v)
    (ld : loadValue h v = .ok (.construct «Lists::Node<StarkVerifier::AffTerm>» "Cons" [x, y])) :
    ∃ t l', l = .cons t l' ∧ RepAffTerm h t x ∧ RepAffTermList h l' y := by
  obtain ⟨z, zs, he, hx, ht⟩ := repList_cons hl ld
  cases l with
  | nil => simp [affTermsL] at he
  | cons t l' =>
    simp only [affTermsL, List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨t, l', rfl, hx, ht⟩

theorem affTermL_not_nil {h : Heap F} {l : AffTermList} {v w : SourceValue F}
    (hl : RepAffTermList h l v) (ld : loadValue h v = .ok w)
    (hne : w ≠ .construct «Lists::Node<StarkVerifier::AffTerm>» "Nil" []) :
    ∃ t l', l = .cons t l' := by
  rcases repList_load hl ld with ⟨-, he⟩ | ⟨z, zs, -, -, he, -, -, -⟩
  · exact absurd he hne
  · cases l with
    | nil => simp [affTermsL] at he
    | cons t l' => exact ⟨t, l', rfl⟩

theorem optAffL_nil {h : Heap F} {l : OptAffList} {v : SourceValue F}
    (hl : RepOptAffList h l v)
    (ld : loadValue h v = .ok (.construct «Lists::Node<StarkVerifier::OptAff>» "Nil" [])) :
    l = .nil := by
  have e := repList_nil hl ld
  cases l with | nil => rfl | cons _ _ => simp [optAffsL] at e

theorem optAffL_cons {h : Heap F} {l : OptAffList} {v x y : SourceValue F}
    (hl : RepOptAffList h l v)
    (ld : loadValue h v = .ok (.construct «Lists::Node<StarkVerifier::OptAff>» "Cons" [x, y])) :
    ∃ a l', l = .cons a l' ∧ RepOptAff h a x ∧ RepOptAffList h l' y := by
  obtain ⟨z, zs, he, hx, ht⟩ := repList_cons hl ld
  cases l with
  | nil => simp [optAffsL] at he
  | cons a l' =>
    simp only [optAffsL, List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨a, l', rfl, hx, ht⟩

theorem fieldPairL_nil {h : Heap F} {l : FieldPairList} {v : SourceValue F}
    (hl : RepFieldPairList h l v)
    (ld : loadValue h v = .ok (.construct «Lists::Node<StarkVerifier::FieldPair>» "Nil" [])) :
    l = .nil := by
  have e := repList_nil hl ld
  cases l with | nil => rfl | cons _ _ => simp [fieldPairsL] at e

theorem fieldPairL_cons {h : Heap F} {l : FieldPairList} {v x y : SourceValue F}
    (hl : RepFieldPairList h l v)
    (ld : loadValue h v = .ok (.construct «Lists::Node<StarkVerifier::FieldPair>» "Cons" [x, y])) :
    ∃ pr l', l = .cons pr l' ∧ RepFieldPair h pr x ∧ RepFieldPairList h l' y := by
  obtain ⟨z, zs, he, hx, ht⟩ := repList_cons hl ld
  cases l with
  | nil => simp [fieldPairsL] at he
  | cons pr l' =>
    simp only [fieldPairsL, List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨pr, l', rfl, hx, ht⟩

theorem affNodeL_nil {h : Heap F} {l : AffNodeList} {v : SourceValue F}
    (hl : RepAffNodeList h l v)
    (ld : loadValue h v = .ok (.construct «Lists::Node<StarkVerifier::AffNode>» "Nil" [])) :
    l = .nil := by
  have e := repList_nil hl ld
  cases l with | nil => rfl | cons _ _ => simp [affNodesL] at e

theorem affNodeL_cons {h : Heap F} {l : AffNodeList} {v x y : SourceValue F}
    (hl : RepAffNodeList h l v)
    (ld : loadValue h v = .ok (.construct «Lists::Node<StarkVerifier::AffNode>» "Cons" [x, y])) :
    ∃ a l', l = .cons a l' ∧ RepAffNode h a x ∧ RepAffNodeList h l' y := by
  obtain ⟨z, zs, he, hx, ht⟩ := repList_cons hl ld
  cases l with
  | nil => simp [affNodesL] at he
  | cons a l' =>
    simp only [affNodesL, List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨a, l', rfl, hx, ht⟩

theorem tagEqL_nil {h : Heap F} {l : TagEqList} {v : SourceValue F}
    (hl : RepTagEqList h l v)
    (ld : loadValue h v = .ok (.construct «Lists::Node<StarkVerifier::TagEq>» "Nil" [])) :
    l = .nil := by
  have e := repList_nil hl ld
  cases l with | nil => rfl | cons _ _ => simp [tagEqsL] at e

theorem tagEqL_cons {h : Heap F} {l : TagEqList} {v x y : SourceValue F}
    (hl : RepTagEqList h l v)
    (ld : loadValue h v = .ok (.construct «Lists::Node<StarkVerifier::TagEq>» "Cons" [x, y])) :
    ∃ a l', l = .cons a l' ∧ RepTagEq h a x ∧ RepTagEqList h l' y := by
  obtain ⟨z, zs, he, hx, ht⟩ := repList_cons hl ld
  cases l with
  | nil => simp [tagEqsL] at he
  | cons a l' =>
    simp only [tagEqsL, List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨a, l', rfl, hx, ht⟩

theorem exclEdgeL_nil {h : Heap F} {l : ExclEdgeList} {v : SourceValue F}
    (hl : RepExclEdgeList h l v)
    (ld : loadValue h v = .ok (.construct «Lists::Node<StarkVerifier::ExclEdge>» "Nil" [])) :
    l = .nil := by
  have e := repList_nil hl ld
  cases l with | nil => rfl | cons _ _ => simp [exclEdgesL] at e

theorem exclEdgeL_cons {h : Heap F} {l : ExclEdgeList} {v x y : SourceValue F}
    (hl : RepExclEdgeList h l v)
    (ld : loadValue h v = .ok (.construct «Lists::Node<StarkVerifier::ExclEdge>» "Cons" [x, y])) :
    ∃ a l', l = .cons a l' ∧ RepExclEdge h a x ∧ RepExclEdgeList h l' y := by
  obtain ⟨z, zs, he, hx, ht⟩ := repList_cons hl ld
  cases l with
  | nil => simp [exclEdgesL] at he
  | cons a l' =>
    simp only [exclEdgesL, List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨a, l', rfl, hx, ht⟩

theorem zwoAffL_nil {h : Heap F} {l : ZwoAffList} {v : SourceValue F}
    (hl : RepZwoAffList h l v)
    (ld : loadValue h v = .ok (.construct «Lists::Node<StarkVerifier::ZwoAff>» "Nil" [])) :
    l = .nil := by
  have e := repList_nil hl ld
  cases l with | nil => rfl | cons _ _ => simp [zwoAffsL] at e

theorem zwoAffL_cons {h : Heap F} {l : ZwoAffList} {v x y : SourceValue F}
    (hl : RepZwoAffList h l v)
    (ld : loadValue h v = .ok (.construct «Lists::Node<StarkVerifier::ZwoAff>» "Cons" [x, y])) :
    ∃ a l', l = .cons a l' ∧ RepZwoAff h a x ∧ RepZwoAffList h l' y := by
  obtain ⟨z, zs, he, hx, ht⟩ := repList_cons hl ld
  cases l with
  | nil => simp [zwoAffsL] at he
  | cons a l' =>
    simp only [zwoAffsL, List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨a, l', rfl, hx, ht⟩

theorem tripleZeroL_nil {h : Heap F} {l : TripleZeroList} {v : SourceValue F}
    (hl : RepTripleZeroList h l v)
    (ld : loadValue h v = .ok (.construct «Lists::Node<StarkVerifier::TripleZero>» "Nil" [])) :
    l = .nil := by
  have e := repList_nil hl ld
  cases l with | nil => rfl | cons _ _ => simp [tripleZerosL] at e

theorem tripleZeroL_cons {h : Heap F} {l : TripleZeroList} {v x y : SourceValue F}
    (hl : RepTripleZeroList h l v)
    (ld : loadValue h v = .ok (.construct «Lists::Node<StarkVerifier::TripleZero>» "Cons" [x, y])) :
    ∃ a l', l = .cons a l' ∧ RepTripleZero h a x ∧ RepTripleZeroList h l' y := by
  obtain ⟨z, zs, he, hx, ht⟩ := repList_cons hl ld
  cases l with
  | nil => simp [tripleZerosL] at he
  | cons a l' =>
    simp only [tripleZerosL, List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨a, l', rfl, hx, ht⟩

theorem colListL_nil {h : Heap F} {l : ColListList} {v : SourceValue F}
    (hl : RepColListList h l v)
    (ld : loadValue h v = .ok (.construct «Lists::Node<StarkVerifier::ColList>» "Nil" [])) :
    l = .nil := by
  have e := repList_nil hl ld
  cases l with | nil => rfl | cons _ _ => simp [colListsL] at e

theorem colListL_cons {h : Heap F} {l : ColListList} {v x y : SourceValue F}
    (hl : RepColListList h l v)
    (ld : loadValue h v = .ok (.construct «Lists::Node<StarkVerifier::ColList>» "Cons" [x, y])) :
    ∃ a l', l = .cons a l' ∧ RepColList h a x ∧ RepColListList h l' y := by
  obtain ⟨z, zs, he, hx, ht⟩ := repList_cons hl ld
  cases l with
  | nil => simp [colListsL] at he
  | cons a l' =>
    simp only [colListsL, List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨a, l', rfl, hx, ht⟩

theorem colListPairL_nil {h : Heap F} {l : ColListPairList} {v : SourceValue F}
    (hl : RepColListPairList h l v)
    (ld : loadValue h v = .ok (.construct «Lists::Node<StarkVerifier::ColListPair>» "Nil" [])) :
    l = .nil := by
  have e := repList_nil hl ld
  cases l with | nil => rfl | cons _ _ => simp [colListPairsL] at e

theorem colListPairL_cons {h : Heap F} {l : ColListPairList} {v x y : SourceValue F}
    (hl : RepColListPairList h l v)
    (ld : loadValue h v = .ok (.construct «Lists::Node<StarkVerifier::ColListPair>» "Cons" [x, y])) :
    ∃ a l', l = .cons a l' ∧ RepColListPair h a x ∧ RepColListPairList h l' y := by
  obtain ⟨z, zs, he, hx, ht⟩ := repList_cons hl ld
  cases l with
  | nil => simp [colListPairsL] at he
  | cons a l' =>
    simp only [colListPairsL, List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨a, l', rfl, hx, ht⟩

theorem cliqueL_nil {h : Heap F} {l : CliqueList} {v : SourceValue F}
    (hl : RepCliqueList h l v)
    (ld : loadValue h v = .ok (.construct «Lists::Node<StarkVerifier::Clique>» "Nil" [])) :
    l = .nil := by
  have e := repList_nil hl ld
  cases l with | nil => rfl | cons _ _ => simp [cliquesL] at e

theorem cliqueL_cons {h : Heap F} {l : CliqueList} {v x y : SourceValue F}
    (hl : RepCliqueList h l v)
    (ld : loadValue h v = .ok (.construct «Lists::Node<StarkVerifier::Clique>» "Cons" [x, y])) :
    ∃ a l', l = .cons a l' ∧ RepClique h a x ∧ RepCliqueList h l' y := by
  obtain ⟨z, zs, he, hx, ht⟩ := repList_cons hl ld
  cases l with
  | nil => simp [cliquesL] at he
  | cons a l' =>
    simp only [cliquesL, List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨a, l', rfl, hx, ht⟩

theorem negBucketL_nil {h : Heap F} {l : NegBucketList} {v : SourceValue F}
    (hl : RepNegBucketList h l v)
    (ld : loadValue h v = .ok (.construct «Lists::Node<StarkVerifier::Bucket>» "Nil" [])) :
    l = .nil := by
  have e := repList_nil hl ld
  cases l with | nil => rfl | cons _ _ => simp [negBucketsL] at e

theorem negBucketL_cons {h : Heap F} {l : NegBucketList} {v x y : SourceValue F}
    (hl : RepNegBucketList h l v)
    (ld : loadValue h v = .ok (.construct «Lists::Node<StarkVerifier::Bucket>» "Cons" [x, y])) :
    ∃ a l', l = .cons a l' ∧ RepNegBucket h a x ∧ RepNegBucketList h l' y := by
  obtain ⟨z, zs, he, hx, ht⟩ := repList_cons hl ld
  cases l with
  | nil => simp [negBucketsL] at he
  | cons a l' =>
    simp only [negBucketsL, List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨a, l', rfl, hx, ht⟩

theorem sysNodeL_nil {h : Heap F} {l : SysNodeList} {v : SourceValue F}
    (hl : RepSysNodes h l v)
    (ld : loadValue h v = .ok (.construct «Lists::Node<SystemDeserialize::SysNode>» "Nil" [])) :
    l = .nil := by
  unfold RepSysNodes at hl
  rw [show sysNodeNodeEnum = «Lists::Node<SystemDeserialize::SysNode>» by decide +kernel] at hl
  have e := repList_nil hl ld
  cases l with | nil => rfl | cons _ _ => simp [sysNodesL] at e

theorem sysNodeL_cons {h : Heap F} {l : SysNodeList} {v x y : SourceValue F}
    (hl : RepSysNodes h l v)
    (ld : loadValue h v = .ok (.construct «Lists::Node<SystemDeserialize::SysNode>» "Cons" [x, y])) :
    ∃ nd l', l = .cons nd l' ∧ RepSysNode h nd x ∧ RepSysNodes h l' y := by
  unfold RepSysNodes at hl
  rw [show sysNodeNodeEnum = «Lists::Node<SystemDeserialize::SysNode>» by decide +kernel] at hl
  obtain ⟨z, zs, he, hx, ht⟩ := repList_cons hl ld
  cases l with
  | nil => simp [sysNodesL] at he
  | cons nd l' =>
    simp only [sysNodesL, List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine ⟨nd, l', rfl, hx, ?_⟩
    unfold RepSysNodes
    rw [show sysNodeNodeEnum = «Lists::Node<SystemDeserialize::SysNode>» by decide +kernel]
    exact ht

/-! ## List set operations -/

theorem pair_in_list_refines (ps : FieldPairList) : ∀ {a b : Nat} {pv r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}, Canon a → Canon b → RepFieldPairList h ps pv →
    ObsFn W "StarkVerifier::pair_in_list" [pv, natV a, natV b] h r h' cs →
    h' = h ∧ r = natV (pairInList ps a b) := by
  induction ps with
  | nil =>
    intro a b pv r h h' cs _ _ hps ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::pair_in_list».obs ob with
    | Nil => rename_i _ hr hh _; exact ⟨hh, by rw [hr]; rfl⟩
    | Cons_n1 => rename_i ld _ _ _ _ _ _ _ _; obtain ⟨_, _, he, -⟩ := fieldPairL_cons hps ld; cases he
    | Cons_other => rename_i ld _ _ _ _ _ _ _ _; obtain ⟨_, _, he, -⟩ := fieldPairL_cons hps ld; cases he
  | cons pr rest ih =>
    intro a b pv r h h' cs ha hb hps ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::pair_in_list».obs ob with
    | Nil => rename_i ld _ _ _; cases fieldPairL_nil hps ld
    | Cons_n1 =>
      rename_i ld hsub1 ez1 hsub2 ez2 hmul hr hh _
      obtain ⟨pr', rest', he, ⟨hpr, hpx, hpy⟩, hrest⟩ := fieldPairL_cons hps ld
      cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hpr
      obtain ⟨rfl, rfl⟩ := hpr
      rw [natV_glSub] at hsub1 hsub2; cases hsub1; cases hsub2
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez1
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez2
      rw [glIsZero_sub_eq_glEq, glIsZero_sub_eq_glEq] at hmul
      obtain h1 := byte_mul_natV hmul
      have hm1 : glEq pr.fst a * glEq pr.snd b = 1 :=
        natCast_inj (canon_of_lt (by have := bit_mul_le_one (glEq_le_one pr.fst a) (glEq_le_one pr.snd b); omega))
          (canon_of_lt (by omega)) (by simpa [natV] using (Value.field.inj h1).symm)
      obtain ⟨ha1, hb1⟩ := bit_mul_eq_one (glEq_le_one pr.fst a) hm1
      have ha' : pr.fst = a := (glEq_canon_iff hpx ha).mp ha1
      have hb' : pr.snd = b := (glEq_canon_iff hpy hb).mp hb1
      exact ⟨hh, by rw [hr]; simp [pairInList, ha', hb', natV]⟩
    | Cons_other =>
      rename_i ld hsub1 ez1 hsub2 ez2 hmul hne rec _
      obtain ⟨pr', rest', he, ⟨hpr, hpx, hpy⟩, hrest⟩ := fieldPairL_cons hps ld
      cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hpr
      obtain ⟨rfl, rfl⟩ := hpr
      rw [natV_glSub] at hsub1 hsub2; cases hsub1; cases hsub2
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez1
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez2
      rw [glIsZero_sub_eq_glEq, glIsZero_sub_eq_glEq] at hmul
      obtain rfl := byte_mul_natV hmul
      have hnot : ¬ (pr.fst == a && pr.snd == b) = true := by
        intro hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        apply hne
        simp [(glEq_canon_iff hpx ha).mpr hc.1, (glEq_canon_iff hpy hb).mpr hc.2, natV]
      obtain ⟨hh, hr⟩ := ih ha hb hrest rec
      exact ⟨hh, by rw [hr]; simp [pairInList, hnot]⟩

theorem add_field_uniq_refines {xs : NatList} {x : Nat} {xv r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} (hx : Canon x) (hxs : RepNatList h xs xv)
    (ob : ObsFn W "StarkVerifier::add_field_uniq" [xv, natV x] h r h' cs) :
    Heap.Extends h h' ∧ RepNatList h' (addFieldUniq xs x) r := by
  cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::add_field_uniq».obs ob with
  | n1 =>
    rename_i ein hr hh _
    obtain ⟨rfl, he⟩ := field_in_list_refines xs hx hxs ein
    have h1 : natInList xs x = 1 :=
      natCast_inj (canon_of_lt (by have := natInList_le_one xs x; omega))
        (canon_of_lt (by omega)) (by simpa [natV] using (Value.field.inj he).symm)
    subst hr hh
    exact ⟨Heap.Extends.refl _, by simp [addFieldUniq, h1, hxs]⟩
  | other =>
    rename_i ein hne hr hh _
    obtain ⟨rfl, rfl⟩ := field_in_list_refines xs hx hxs ein
    have h0 : natInList xs x ≠ 1 := fun e => hne (by simp [e, natV])
    subst hr hh
    refine ⟨Heap.Extends.snoc _ _, ?_⟩
    simp only [addFieldUniq, h0, beq_iff_eq, ↓reduceIte]
    exact natL_store_cons hx hxs

theorem add_pair_uniq_refines {ps : FieldPairList} {a b : Nat} {pv r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} (ha : Canon a) (hb : Canon b)
    (hps : RepFieldPairList h ps pv)
    (ob : ObsFn W "StarkVerifier::add_pair_uniq" [pv, natV a, natV b] h r h' cs) :
    Heap.Extends h h' ∧ RepFieldPairList h' (addPairUniq ps a b) r := by
  have hle : ∀ l, pairInList l a b ≤ 1 := by
    intro l; induction l with | nil => simp [pairInList] | cons _ _ ih => unfold pairInList; split <;> omega
  cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::add_pair_uniq».obs ob with
  | n1 =>
    rename_i ein hr hh _
    obtain ⟨rfl, he⟩ := pair_in_list_refines ps ha hb hps ein
    have h1 : pairInList ps a b = 1 :=
      natCast_inj (canon_of_lt (by have := hle ps; omega))
        (canon_of_lt (by omega)) (by simpa [natV] using (Value.field.inj he).symm)
    subst hr hh
    exact ⟨Heap.Extends.refl _, by simp [addPairUniq, h1, hps]⟩
  | other =>
    rename_i ein hne hr hh _
    obtain ⟨rfl, rfl⟩ := pair_in_list_refines ps ha hb hps ein
    have h0 : pairInList ps a b ≠ 1 := fun e => hne (by simp [e, natV])
    subst hr hh
    refine ⟨Heap.Extends.snoc _ _, ?_⟩
    simp only [addPairUniq, h0, beq_iff_eq, ↓reduceIte]
    exact repList_store_cons repFieldPair_mono ⟨rfl, ha, hb⟩ hps

/-! ## Affine term operations -/

theorem affTermsScaleNonzero_len (ts : AffTermList) (s : Nat) :
    (affTermsL (affTermsScaleNonzero ts s)).length = (affTermsL ts).length := by
  induction ts with
  | nil => rfl
  | cons _ _ ih => simp [affTermsScaleNonzero, affTermsL, ih]

theorem affTermsScale_len_le (ts : AffTermList) (s : Nat) :
    (affTermsL (affTermsScale ts s)).length ≤ (affTermsL ts).length := by
  unfold affTermsScale
  split
  · simp [affTermsL]
  · rw [affTermsScaleNonzero_len]

theorem aff_terms_scale_refines (ts : AffTermList) : ∀ {s : Nat} {tv r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}, Canon s → RepAffTermList h ts tv →
    ObsFn W "StarkVerifier::aff_terms_scale" [tv, natV s] h r h' cs →
    Heap.Extends h h' ∧ RepAffTermList h' (affTermsScale ts s) r := by
  induction ts with
  | nil =>
    intro s tv r h h' cs hs hts ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::aff_terms_scale».obs ob with
    | n1 =>
      rename_i ez hr hh _
      obtain ⟨rfl, he⟩ := fields_is_zero_natV ez
      have h1 : glIsZero s = 1 :=
        natCast_inj (canon_of_lt (by have := glIsZero_le_one s; omega))
          (canon_of_lt (by omega)) (by simpa [natV] using (Value.field.inj he).symm)
      subst hr hh
      exact ⟨Heap.Extends.snoc _ _, by simp [affTermsScale, h1]; exact repList_store_nil _⟩
    | other_Nil =>
      rename_i ez hne _ hr hh _
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez
      have h0 : glIsZero s ≠ 1 := fun e => hne (by simp [e, natV])
      subst hr hh
      exact ⟨Heap.Extends.snoc _ _, by simp [affTermsScale, affTermsScaleNonzero, h0]; exact repList_store_nil _⟩
    | other_Cons =>
      rename_i ez _ ld _ _ _ _ _
      obtain ⟨rfl, _⟩ := fields_is_zero_natV ez
      obtain ⟨_, _, he, -⟩ := affTermL_cons hts ld; cases he
  | cons t rest ih =>
    intro s tv r h h' cs hs hts ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::aff_terms_scale».obs ob with
    | n1 =>
      rename_i ez hr hh _
      obtain ⟨rfl, he⟩ := fields_is_zero_natV ez
      have h1 : glIsZero s = 1 :=
        natCast_inj (canon_of_lt (by have := glIsZero_le_one s; omega))
          (canon_of_lt (by omega)) (by simpa [natV] using (Value.field.inj he).symm)
      subst hr hh
      exact ⟨Heap.Extends.snoc _ _, by simp [affTermsScale, h1]; exact repList_store_nil _⟩
    | other_Nil =>
      rename_i ez _ ld _ _ _
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez
      cases affTermL_nil hts ld
    | other_Cons =>
      rename_i ez hne ld hr hh hmul rec _
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez
      have h0 : glIsZero s ≠ 1 := fun e => hne (by simp [e, natV])
      obtain ⟨t', rest', he, ⟨htv, hcol, hcoeff⟩, hrest⟩ := affTermL_cons hts ld
      cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at htv
      obtain ⟨rfl, rfl⟩ := htv
      rw [natV_glMul'] at hmul; cases hmul
      obtain ⟨ext, hrec⟩ := ih hs hrest rec
      subst hr hh
      refine ⟨ext.trans (Heap.Extends.snoc _ _), ?_⟩
      simp only [affTermsScale, h0, beq_iff_eq, ↓reduceIte, affTermsScaleNonzero] at hrec ⊢
      exact repList_store_cons repAffTerm_mono ⟨rfl, hcol, glMul_canon t.coeff s⟩ hrec

theorem affTermsAddFuel_eq_of_le : ∀ (n fuel₁ fuel₂ : Nat) (a b : AffTermList) (rem : Nat),
    affTermListLen a + affTermListLen b ≤ n →
    affTermListLen a + affTermListLen b ≤ fuel₁ →
    affTermListLen a + affTermListLen b ≤ fuel₂ →
    affTermsAddFuel fuel₁ a b rem = affTermsAddFuel fuel₂ a b rem
  | _, _, _, .nil, .nil, _, _, _, _ => by simp [affTermsAddFuel]
  | 0, _, _, .nil, .cons _ _, _, hn, _, _ => by simp [affTermListLen] at hn
  | 0, _, _, .cons _ _, _, _, hn, _, _ => by simp [affTermListLen] at hn
  | n + 1, 0, _, .nil, .cons _ _, _, _, h1, _ => by simp [affTermListLen] at h1
  | n + 1, _, 0, .nil, .cons _ _, _, _, _, h2 => by simp [affTermListLen] at h2
  | n + 1, f1 + 1, f2 + 1, .nil, .cons tb br, 0, _, _, _ => by simp [affTermsAddFuel]
  | n + 1, f1 + 1, f2 + 1, .nil, .cons tb br, rem + 1, hn, h1, h2 => by
    simp only [affTermsAddFuel]
    have hlt : affTermListLen .nil + affTermListLen br ≤ n := by simp [affTermListLen] at hn ⊢; omega
    have hlt1 : affTermListLen .nil + affTermListLen br ≤ f1 := by simp [affTermListLen] at h1 ⊢; omega
    have hlt2 : affTermListLen .nil + affTermListLen br ≤ f2 := by simp [affTermListLen] at h2 ⊢; omega
    rw [affTermsAddFuel_eq_of_le n f1 f2 .nil br rem hlt hlt1 hlt2]
  | n + 1, 0, _, .cons _ _, .nil, _, _, h1, _ => by simp [affTermListLen] at h1
  | n + 1, _, 0, .cons _ _, .nil, _, _, _, h2 => by simp [affTermListLen] at h2
  | n + 1, f1 + 1, f2 + 1, .cons ta ar, .nil, 0, _, _, _ => by simp [affTermsAddFuel]
  | n + 1, f1 + 1, f2 + 1, .cons ta ar, .nil, rem + 1, hn, h1, h2 => by
    simp only [affTermsAddFuel]
    have hlt : affTermListLen ar + affTermListLen .nil ≤ n := by simp [affTermListLen] at hn ⊢; omega
    have hlt1 : affTermListLen ar + affTermListLen .nil ≤ f1 := by simp [affTermListLen] at h1 ⊢; omega
    have hlt2 : affTermListLen ar + affTermListLen .nil ≤ f2 := by simp [affTermListLen] at h2 ⊢; omega
    rw [affTermsAddFuel_eq_of_le n f1 f2 ar .nil rem hlt hlt1 hlt2]
  | n + 1, 0, _, .cons _ _, .cons _ _, _, _, h1, _ => by simp [affTermListLen] at h1
  | n + 1, _, 0, .cons _ _, .cons _ _, _, _, _, h2 => by simp [affTermListLen] at h2
  | n + 1, f1 + 1, f2 + 1, .cons ta ar, .cons tb br, 0, _, _, _ => by simp [affTermsAddFuel]
  | n + 1, f1 + 1, f2 + 1, .cons ta ar, .cons tb br, rem + 1, hn, h1, h2 => by
    simp only [affTermsAddFuel]
    split
    · split
      · exact affTermsAddFuel_eq_of_le n f1 f2 ar br (rem + 1)
          (by simp [affTermListLen] at hn ⊢; omega)
          (by simp [affTermListLen] at h1 ⊢; omega)
          (by simp [affTermListLen] at h2 ⊢; omega)
      · rw [affTermsAddFuel_eq_of_le n f1 f2 ar br rem
          (by simp [affTermListLen] at hn ⊢; omega)
          (by simp [affTermListLen] at h1 ⊢; omega)
          (by simp [affTermListLen] at h2 ⊢; omega)]
    · split
      · rw [affTermsAddFuel_eq_of_le n f1 f2 ar (.cons tb br) rem
          (by simp [affTermListLen] at hn ⊢; omega)
          (by simp [affTermListLen] at h1 ⊢; omega)
          (by simp [affTermListLen] at h2 ⊢; omega)]
      · rw [affTermsAddFuel_eq_of_le n f1 f2 (.cons ta ar) br rem
          (by simp [affTermListLen] at hn ⊢; omega)
          (by simp [affTermListLen] at h1 ⊢; omega)
          (by simp [affTermListLen] at h2 ⊢; omega)]

theorem affTermsAddFuel_len_le : ∀ (fuel : Nat) (a b : AffTermList) (rem : Nat),
    (affTermsAddFuel fuel a b rem).ok = 1 →
    (affTermsL (affTermsAddFuel fuel a b rem).terms).length ≤ rem
  | _, .nil, .nil, _, _ => by simp [affTermsAddFuel, affTermsL]
  | 0, .nil, .cons _ _, _, h => by simp [affTermsAddFuel] at h
  | _ + 1, .nil, .cons _ _, 0, h => by simp [affTermsAddFuel] at h
  | f + 1, .nil, .cons tb br, rem + 1, h => by
    simp only [affTermsAddFuel] at h ⊢
    have ih := affTermsAddFuel_len_le f .nil br rem h
    simp only [affTermsL, List.length_cons]; omega
  | 0, .cons _ _, .nil, _, h => by simp [affTermsAddFuel] at h
  | _ + 1, .cons _ _, .nil, 0, h => by simp [affTermsAddFuel] at h
  | f + 1, .cons ta ar, .nil, rem + 1, h => by
    simp only [affTermsAddFuel] at h ⊢
    have ih := affTermsAddFuel_len_le f ar .nil rem h
    simp only [affTermsL, List.length_cons]; omega
  | 0, .cons _ _, .cons _ _, _, h => by simp [affTermsAddFuel] at h
  | _ + 1, .cons _ _, .cons _ _, 0, h => by simp [affTermsAddFuel] at h
  | f + 1, .cons ta ar, .cons tb br, rem + 1, h => by
    simp only [affTermsAddFuel] at h ⊢
    by_cases hcol : ta.col = tb.col
    · simp only [hcol, beq_self_eq_true, ↓reduceIte] at h ⊢
      by_cases hsv : glIsZero (glAdd ta.coeff tb.coeff) = 1
      · simp only [hsv, beq_self_eq_true, ↓reduceIte] at h ⊢
        exact affTermsAddFuel_len_le f ar br (rem + 1) h
      · simp only [hsv, beq_iff_eq, ↓reduceIte] at h ⊢
        have ih := affTermsAddFuel_len_le f ar br rem h
        simp only [affTermsL, List.length_cons]; omega
    · simp only [hcol, beq_iff_eq, ↓reduceIte] at h ⊢
      by_cases hlt : ta.col < tb.col
      · simp only [hlt, ↓reduceIte] at h ⊢
        have ih := affTermsAddFuel_len_le f ar (.cons tb br) rem h
        simp only [affTermsL, List.length_cons]; omega
      · simp only [hlt, ↓reduceIte] at h ⊢
        have ih := affTermsAddFuel_len_le f (.cons ta ar) br rem h
        simp only [affTermsL, List.length_cons]; omega

theorem affTermsAdd_len_le (a b : AffTermList) (rem : Nat)
    (hok : (affTermsAdd a b rem).ok = 1) :
    (affTermsL (affTermsAdd a b rem).terms).length ≤ rem :=
  affTermsAddFuel_len_le _ a b rem hok

theorem aff_terms_add_refines : ∀ (n : Nat) (a b : AffTermList) {rem : Nat}
    {av bv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    affTermListLen a + affTermListLen b ≤ n → rem < 2 ^ 16 →
    RepAffTermList h a av → RepAffTermList h b bv →
    ObsFn W "StarkVerifier::aff_terms_add" [av, bv, natV rem] h r h' cs →
    Heap.Extends h h' ∧
      ∃ tv, r = .tuple [natV (affTermsAdd a b rem).ok, tv] ∧
        RepAffTermList h' (affTermsAdd a b rem).terms tv
  | n, a, b, rem, av, bv, r, h, h', cs, hn, hrem, ha, hb, ob => by
    have hremC : Canon rem := canon_of_lt (by omega)
    have hrem_sub : ∀ {rem' : Nat} {v : SourceValue F}, rem = rem' + 1 →
        evalBinOp .sub (natV rem) (.field 1) = .ok v → v = natV rem' := by
      intro rem' v hre hsub
      subst hre; simp only [natV, sub_field, Except.ok.injEq] at hsub
      rw [← hsub, natV]; push_cast; ring_nf
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::aff_terms_add».obs ob with
    | Nil_Nil =>
      rename_i lda ldb hr hm hh _
      cases affTermL_nil ha lda; cases affTermL_nil hb ldb
      subst hr hm hh
      exact ⟨Heap.Extends.snoc _ _, _, rfl, by simp [affTermsAdd, affTermsAddFuel]; exact repList_store_nil _⟩
    | Nil_Cons_n0 =>
      rename_i lda ldb h0 hr hm hh _
      cases affTermL_nil ha lda
      obtain ⟨tb, br, rfl, -, -⟩ := affTermL_cons hb ldb
      have hr0 : rem = 0 := natCast_inj hremC (canon_of_lt (by omega)) (by simpa [natV] using Value.field.inj h0)
      subst hr0 hr hm hh
      have heq : affTermsAdd .nil (.cons tb br) 0 = { ok := 0, terms := .nil } := by
        simp only [affTermsAdd, affTermListLen, Nat.zero_add]
        rw [show 1 + affTermListLen br = affTermListLen br + 1 by omega]; rfl
      rw [heq]; exact ⟨Heap.Extends.snoc _ _, _, rfl, repList_store_nil _⟩
    | Nil_Cons_other =>
      rename_i lda ldb hne hsub rec hr hm hh _
      cases affTermL_nil ha lda
      obtain ⟨tb, br, rfl, htb, hbr⟩ := affTermL_cons hb ldb
      cases rem with
      | zero => exact (hne (by simp [natV])).elim
      | succ rem' =>
        obtain rfl := hrem_sub rfl hsub
        cases n with
        | zero => simp [affTermListLen] at hn
        | succ n' =>
          obtain ⟨ext, tv, hr1, htv⟩ := aff_terms_add_refines n' .nil br
            (by simp [affTermListLen] at hn ⊢; omega) (by omega) ha hbr rec
          simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr1
          obtain ⟨rfl, rfl⟩ := hr1
          subst hr hm hh
          have heq : affTermsAdd .nil (.cons tb br) (rem' + 1) =
              let r := affTermsAdd .nil br rem'
              { ok := r.ok, terms := .cons tb r.terms } := by
            simp only [affTermsAdd, affTermListLen, Nat.zero_add]
            rw [show 1 + affTermListLen br = affTermListLen br + 1 by omega]
            simp only [affTermsAddFuel]
          rw [heq]
          exact ⟨ext.trans (Heap.Extends.snoc _ _), _, rfl,
            repList_store_cons repAffTerm_mono (repAffTerm_mono ext htb) htv⟩
    | Cons_Nil_n0 =>
      rename_i lda ldb h0 hr hm hh _
      obtain ⟨ta, ar, rfl, -, -⟩ := affTermL_cons ha lda
      cases affTermL_nil hb ldb
      have hr0 : rem = 0 := natCast_inj hremC (canon_of_lt (by omega)) (by simpa [natV] using Value.field.inj h0)
      subst hr0 hr hm hh
      have heq : affTermsAdd (.cons ta ar) .nil 0 = { ok := 0, terms := .nil } := by
        simp only [affTermsAdd, affTermListLen, Nat.add_zero]
        rw [show 1 + affTermListLen ar = affTermListLen ar + 1 by omega]; rfl
      rw [heq]; exact ⟨Heap.Extends.snoc _ _, _, rfl, repList_store_nil _⟩
    | Cons_Nil_other =>
      rename_i lda ldb hne hsub rec hr hm hh _
      obtain ⟨ta, ar, rfl, hta, har⟩ := affTermL_cons ha lda
      cases affTermL_nil hb ldb
      cases rem with
      | zero => exact (hne (by simp [natV])).elim
      | succ rem' =>
        obtain rfl := hrem_sub rfl hsub
        cases n with
        | zero => simp [affTermListLen] at hn
        | succ n' =>
          obtain ⟨ext, tv, hr1, htv⟩ := aff_terms_add_refines n' ar .nil
            (by simp [affTermListLen] at hn ⊢; omega) (by omega) har hb rec
          simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr1
          obtain ⟨rfl, rfl⟩ := hr1
          subst hr hm hh
          have heq : affTermsAdd (.cons ta ar) .nil (rem' + 1) =
              let r := affTermsAdd ar .nil rem'
              { ok := r.ok, terms := .cons ta r.terms } := by
            simp only [affTermsAdd, affTermListLen, Nat.add_zero]
            rw [show 1 + affTermListLen ar = affTermListLen ar + 1 by omega]
            simp only [affTermsAddFuel]
          rw [heq]
          exact ⟨ext.trans (Heap.Extends.snoc _ _), _, rfl,
            repList_store_cons repAffTerm_mono (repAffTerm_mono ext hta) htv⟩
    | Cons_Cons_n0 =>
      rename_i lda ldb h0 hr hm hh _
      obtain ⟨ta, ar, rfl, -, -⟩ := affTermL_cons ha lda
      obtain ⟨tb, br, rfl, -, -⟩ := affTermL_cons hb ldb
      have hr0 : rem = 0 := natCast_inj hremC (canon_of_lt (by omega)) (by simpa [natV] using Value.field.inj h0)
      subst hr0 hr hm hh
      have heq : affTermsAdd (.cons ta ar) (.cons tb br) 0 = { ok := 0, terms := .nil } := by
        simp only [affTermsAdd, affTermListLen]
        rw [show 1 + affTermListLen ar + (1 + affTermListLen br) = (affTermListLen ar + affTermListLen br + 1) + 1 by omega]; rfl
      rw [heq]; exact ⟨Heap.Extends.snoc _ _, _, rfl, repList_store_nil _⟩
    | Cons_Cons_other_n1_n1 =>
      rename_i lda ldb hne hsubk ezk hadd ezs rec _
      obtain ⟨ta, ar, rfl, ⟨htav, hka, hva⟩, har⟩ := affTermL_cons ha lda
      obtain ⟨tb, br, rfl, ⟨htbv, hkb, hvb⟩, hbr⟩ := affTermL_cons hb ldb
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at htav htbv
      obtain ⟨rfl, rfl⟩ := htav; obtain ⟨rfl, rfl⟩ := htbv
      cases rem with
      | zero => exact (hne (by simp [natV])).elim
      | succ rem' =>
        rw [natV_glSub] at hsubk; cases hsubk
        obtain ⟨rfl, hek⟩ := fields_is_zero_natV ezk
        rw [glIsZero_sub_eq_glEq] at hek
        have hkEq : ta.col = tb.col := (glEq_canon_iff (canon_of_lt (by omega)) (canon_of_lt (by omega))).mp
          (natCast_inj (canon_of_lt (by have := glEq_le_one ta.col tb.col; omega)) (canon_of_lt (by omega))
            (by simpa [natV] using (Value.field.inj hek).symm))
        rw [natV_glAdd] at hadd; cases hadd
        obtain ⟨rfl, hes⟩ := fields_is_zero_natV ezs
        have hsv0 : glIsZero (glAdd ta.coeff tb.coeff) = 1 :=
          natCast_inj (canon_of_lt (by have := glIsZero_le_one (glAdd ta.coeff tb.coeff); omega)) (canon_of_lt (by omega))
            (by simpa [natV] using (Value.field.inj hes).symm)
        cases n with
        | zero => simp [affTermListLen] at hn
        | succ n' =>
          obtain ⟨ext, tv, hr1, htv⟩ := aff_terms_add_refines n' ar br
            (by simp [affTermListLen] at hn ⊢; omega) hrem har hbr rec
          have heq : affTermsAdd (.cons ta ar) (.cons tb br) (rem' + 1) = affTermsAdd ar br (rem' + 1) := by
            simp only [affTermsAdd, affTermListLen]
            rw [show 1 + affTermListLen ar + (1 + affTermListLen br) = (affTermListLen ar + affTermListLen br + 1) + 1 by omega]
            simp only [affTermsAddFuel, hkEq, beq_self_eq_true, hsv0, beq_iff_eq, ↓reduceIte]
            exact affTermsAddFuel_eq_of_le (affTermListLen ar + affTermListLen br) _ _ ar br (rem' + 1)
              (Nat.le_refl _) (by omega) (Nat.le_refl _)
          rw [heq]
          exact ⟨ext, tv, hr1, htv⟩
    | Cons_Cons_other_n1_other =>
      rename_i lda ldb hne hsubk ezk hadd ezs hnes hsubr rec hr hm hh _
      obtain ⟨ta, ar, rfl, ⟨htav, hka, hva⟩, har⟩ := affTermL_cons ha lda
      obtain ⟨tb, br, rfl, ⟨htbv, hkb, hvb⟩, hbr⟩ := affTermL_cons hb ldb
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at htav htbv
      obtain ⟨rfl, rfl⟩ := htav; obtain ⟨rfl, rfl⟩ := htbv
      cases rem with
      | zero => exact (hne (by simp [natV])).elim
      | succ rem' =>
        obtain rfl := hrem_sub rfl hsubr
        rw [natV_glSub] at hsubk; cases hsubk
        obtain ⟨rfl, hek⟩ := fields_is_zero_natV ezk
        rw [glIsZero_sub_eq_glEq] at hek
        have hkEq : ta.col = tb.col := (glEq_canon_iff (canon_of_lt (by omega)) (canon_of_lt (by omega))).mp
          (natCast_inj (canon_of_lt (by have := glEq_le_one ta.col tb.col; omega)) (canon_of_lt (by omega))
            (by simpa [natV] using (Value.field.inj hek).symm))
        rw [natV_glAdd] at hadd; cases hadd
        obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezs
        have hsv0 : glIsZero (glAdd ta.coeff tb.coeff) ≠ 1 := fun e => hnes (by simp [e, natV])
        cases n with
        | zero => simp [affTermListLen] at hn
        | succ n' =>
          obtain ⟨ext, tv, hr1, htv⟩ := aff_terms_add_refines n' ar br
            (by simp [affTermListLen] at hn ⊢; omega) (by omega) har hbr rec
          simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr1
          obtain ⟨rfl, rfl⟩ := hr1
          subst hr hm hh
          have heq : affTermsAdd (.cons ta ar) (.cons tb br) (rem' + 1) =
              let r := affTermsAdd ar br rem'
              { ok := r.ok, terms := .cons { col := ta.col, coeff := glAdd ta.coeff tb.coeff } r.terms } := by
            simp only [affTermsAdd, affTermListLen]
            rw [show 1 + affTermListLen ar + (1 + affTermListLen br) = (affTermListLen ar + affTermListLen br + 1) + 1 by omega]
            simp only [affTermsAddFuel, hkEq, beq_self_eq_true, hsv0, beq_iff_eq, ↓reduceIte]
            rw [affTermsAddFuel_eq_of_le (affTermListLen ar + affTermListLen br) _ _ ar br rem'
              (Nat.le_refl _) (by omega) (Nat.le_refl _)]
          rw [heq]
          exact ⟨ext.trans (Heap.Extends.snoc _ _), _, rfl,
            repList_store_cons repAffTerm_mono ⟨rfl, hka, glAdd_canon ta.coeff tb.coeff⟩ htv⟩
    | Cons_Cons_other_other_n1 =>
      rename_i lda ldb hne hsubk ezk hnek elt hsubr rec hr hm hh _
      obtain ⟨ta, ar, rfl, ⟨htav, hka, hva⟩, har⟩ := affTermL_cons ha lda
      obtain ⟨tb, br, rfl, ⟨htbv, hkb, hvb⟩, hbr⟩ := affTermL_cons hb ldb
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at htav htbv
      obtain ⟨rfl, rfl⟩ := htav; obtain ⟨rfl, rfl⟩ := htbv
      cases rem with
      | zero => exact (hne (by simp [natV])).elim
      | succ rem' =>
        obtain rfl := hrem_sub rfl hsubr
        rw [natV_glSub] at hsubk; cases hsubk
        obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezk
        rw [glIsZero_sub_eq_glEq] at hnek
        have hkNe : ta.col ≠ tb.col := fun e => hnek (by simp [(glEq_canon_iff (canon_of_lt (by omega)) (canon_of_lt (by omega))).mpr e, natV])
        obtain ⟨-, -, hltv, rfl⟩ := less_than_fields elt.erase
        rw [val_natCast (canon_of_lt (by omega)), val_natCast (canon_of_lt (by omega))] at hltv
        have hlt : ta.col < tb.col := by by_contra hge; simp [hge] at hltv
        cases n with
        | zero => simp [affTermListLen] at hn
        | succ n' =>
          obtain ⟨ext, tv, hr1, htv⟩ := aff_terms_add_refines n' ar (.cons tb br)
            (by simp [affTermListLen] at hn ⊢; omega) (by omega) har hb rec
          simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr1
          obtain ⟨rfl, rfl⟩ := hr1
          subst hr hm hh
          have heq : affTermsAdd (.cons ta ar) (.cons tb br) (rem' + 1) =
              let r := affTermsAdd ar (.cons tb br) rem'
              { ok := r.ok, terms := .cons ta r.terms } := by
            simp only [affTermsAdd, affTermListLen]
            rw [show 1 + affTermListLen ar + (1 + affTermListLen br) = (affTermListLen ar + (1 + affTermListLen br)) + 1 by omega]
            simp only [affTermsAddFuel, hkNe, beq_iff_eq, ↓reduceIte, hlt]
          rw [heq]
          exact ⟨ext.trans (Heap.Extends.snoc _ _), _, rfl,
            repList_store_cons repAffTerm_mono ⟨rfl, hka, hva⟩ htv⟩
    | Cons_Cons_other_other_other =>
      rename_i lda ldb hne hsubk ezk hnek elt hnelt hsubr rec hr hm hh _
      obtain ⟨ta, ar, rfl, ⟨htav, hka, hva⟩, har⟩ := affTermL_cons ha lda
      obtain ⟨tb, br, rfl, ⟨htbv, hkb, hvb⟩, hbr⟩ := affTermL_cons hb ldb
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at htav htbv
      obtain ⟨rfl, rfl⟩ := htav; obtain ⟨rfl, rfl⟩ := htbv
      cases rem with
      | zero => exact (hne (by simp [natV])).elim
      | succ rem' =>
        obtain rfl := hrem_sub rfl hsubr
        rw [natV_glSub] at hsubk; cases hsubk
        obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezk
        rw [glIsZero_sub_eq_glEq] at hnek
        have hkNe : ta.col ≠ tb.col := fun e => hnek (by simp [(glEq_canon_iff (canon_of_lt (by omega)) (canon_of_lt (by omega))).mpr e, natV])
        obtain ⟨-, -, rfl, rfl⟩ := less_than_fields elt.erase
        rw [val_natCast (canon_of_lt (by omega)), val_natCast (canon_of_lt (by omega))] at hnelt
        have hge : ¬ ta.col < tb.col := fun hlt => hnelt (by simp [hlt])
        cases n with
        | zero => simp [affTermListLen] at hn
        | succ n' =>
          obtain ⟨ext, tv, hr1, htv⟩ := aff_terms_add_refines n' (.cons ta ar) br
            (by simp [affTermListLen] at hn ⊢; omega) (by omega) ha hbr rec
          simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr1
          obtain ⟨rfl, rfl⟩ := hr1
          subst hr hm hh
          have heq : affTermsAdd (.cons ta ar) (.cons tb br) (rem' + 1) =
              let r := affTermsAdd (.cons ta ar) br rem'
              { ok := r.ok, terms := .cons tb r.terms } := by
            simp only [affTermsAdd, affTermListLen]
            rw [show 1 + affTermListLen ar + (1 + affTermListLen br) = ((1 + affTermListLen ar) + affTermListLen br) + 1 by omega]
            simp only [affTermsAddFuel, hkNe, beq_iff_eq, ↓reduceIte, hge]
          rw [heq]
          exact ⟨ext.trans (Heap.Extends.snoc _ _), _, rfl,
            repList_store_cons repAffTerm_mono ⟨rfl, hkb, hvb⟩ htv⟩

theorem aff_terms_eq_refines (a : AffTermList) : ∀ {b : AffTermList} {av bv r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}, RepAffTermList h a av → RepAffTermList h b bv →
    ObsFn W "StarkVerifier::aff_terms_eq" [av, bv] h r h' cs →
    h' = h ∧ r = natV (affTermsEq a b) := by
  induction a with
  | nil =>
    intro b av bv r h h' cs ha hb ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::aff_terms_eq».obs ob with
    | Nil_Nil => rename_i _ ldb hr hh _; cases affTermL_nil hb ldb; exact ⟨hh, by rw [hr]; rfl⟩
    | Nil_other =>
      rename_i _ ldb hne hr hh _
      obtain ⟨_, _, rfl⟩ := affTermL_not_nil hb ldb (fun e => hne [] rfl e)
      exact ⟨hh, by rw [hr]; rfl⟩
    | Cons_Nil => rename_i lda _ _ _ _; obtain ⟨_, _, he, -⟩ := affTermL_cons ha lda; cases he
    | Cons_Cons_n1 => rename_i lda _ _ _ _ _ _ _ _; obtain ⟨_, _, he, -⟩ := affTermL_cons ha lda; cases he
    | Cons_Cons_other => rename_i lda _ _ _ _ _ _ _ _ _ _; obtain ⟨_, _, he, -⟩ := affTermL_cons ha lda; cases he
  | cons ta ar ih =>
    intro b av bv r h h' cs ha hb ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::aff_terms_eq».obs ob with
    | Nil_Nil => rename_i lda _ _ _ _; cases affTermL_nil ha lda
    | Nil_other => rename_i lda _ _ _ _ _; cases affTermL_nil ha lda
    | Cons_Nil => rename_i _ ldb hr hh _; cases affTermL_nil hb ldb; exact ⟨hh, by rw [hr]; rfl⟩
    | Cons_Cons_n1 =>
      rename_i lda ldb hsub1 ez1 hsub2 ez2 hmul rec _
      obtain ⟨ta', ar', he1, ⟨htav, hka, hva⟩, har⟩ := affTermL_cons ha lda
      cases he1
      obtain ⟨tb, br, rfl, ⟨htbv, hkb, hvb⟩, hbr⟩ := affTermL_cons hb ldb
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at htav htbv
      obtain ⟨rfl, rfl⟩ := htav; obtain ⟨rfl, rfl⟩ := htbv
      rw [natV_glSub] at hsub1 hsub2; cases hsub1; cases hsub2
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez1
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez2
      rw [glIsZero_sub_eq_glEq, glIsZero_sub_eq_glEq] at hmul
      obtain h1 := byte_mul_natV hmul
      have hm1 : glEq ta.col tb.col * glEq ta.coeff tb.coeff = 1 :=
        natCast_inj (canon_of_lt (by have := bit_mul_le_one (glEq_le_one ta.col tb.col) (glEq_le_one ta.coeff tb.coeff); omega))
          (canon_of_lt (by omega)) (by simpa [natV] using (Value.field.inj h1).symm)
      obtain ⟨hk1', hv1⟩ := bit_mul_eq_one (glEq_le_one ta.col tb.col) hm1
      have hk1 : ta.col = tb.col := (glEq_canon_iff (canon_of_lt (by omega)) (canon_of_lt (by omega))).mp hk1'
      obtain ⟨hh, hr⟩ := ih har hbr rec
      exact ⟨hh, by rw [hr]; simp [affTermsEq, hk1, hv1]⟩
    | Cons_Cons_other =>
      rename_i lda ldb hsub1 ez1 hsub2 ez2 hmul hne hr hh _
      obtain ⟨ta', ar', he1, ⟨htav, hka, hva⟩, har⟩ := affTermL_cons ha lda
      cases he1
      obtain ⟨tb, br, rfl, ⟨htbv, hkb, hvb⟩, hbr⟩ := affTermL_cons hb ldb
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at htav htbv
      obtain ⟨rfl, rfl⟩ := htav; obtain ⟨rfl, rfl⟩ := htbv
      rw [natV_glSub] at hsub1 hsub2; cases hsub1; cases hsub2
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez1
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez2
      rw [glIsZero_sub_eq_glEq, glIsZero_sub_eq_glEq] at hmul
      obtain rfl := byte_mul_natV hmul
      have hnot : ¬ (ta.col == tb.col && glEq ta.coeff tb.coeff == 1) = true := by
        intro hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        apply hne
        simp [(glEq_canon_iff (canon_of_lt (by omega)) (canon_of_lt (by omega))).mpr hc.1, hc.2, natV]
      exact ⟨hh, by rw [hr]; simp [affTermsEq, hnot, natV]⟩

theorem aff_eq_up_to_sign_refines {ca cb : Nat} {ta tb : AffTermList}
    {tav tbv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (_hca : Canon ca) (_hcb : Canon cb) (hta : RepAffTermList h ta tav)
    (htb : RepAffTermList h tb tbv)
    (ob : ObsFn W "StarkVerifier::aff_eq_up_to_sign" [natV ca, tav, natV cb, tbv] h r h' cs) :
    Heap.Extends h h' ∧ r = natV (affEqUpToSign ca ta cb tb) := by
  have hteLe : ∀ x y, affTermsEq x y ≤ 1 := by
    intro x; induction x with
    | nil => intro y; cases y <;> simp [affTermsEq]
    | cons _ _ ih => intro y; cases y with | nil => simp [affTermsEq] | cons _ _ => unfold affTermsEq; split <;> [exact ih _; omega]
  cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::aff_eq_up_to_sign».obs ob with
  | n1 =>
    rename_i hsub ez eeq hmul hr hh _
    rw [natV_glSub] at hsub; cases hsub
    obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez
    rw [glIsZero_sub_eq_glEq] at hmul
    obtain ⟨rfl, rfl⟩ := aff_terms_eq_refines ta hta htb eeq
    obtain h1 := byte_mul_natV hmul
    have hm1 : glEq ca cb * affTermsEq ta tb = 1 :=
      natCast_inj (canon_of_lt (by have := bit_mul_le_one (glEq_le_one ca cb) (hteLe ta tb); omega))
        (canon_of_lt (by omega)) (by simpa [natV] using (Value.field.inj h1).symm)
    obtain ⟨h1a, h1b⟩ := bit_mul_eq_one (glEq_le_one ca cb) hm1
    subst hr hh
    exact ⟨Heap.Extends.refl _, by simp [affEqUpToSign, h1a, h1b, natV]⟩
  | other =>
    rename_i hsub ez eeq hmul hne hadd ez2 hneg esc eeq2 hmul2 _
    rw [natV_glSub] at hsub; cases hsub
    obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez
    rw [glIsZero_sub_eq_glEq] at hmul
    obtain ⟨rfl, rfl⟩ := aff_terms_eq_refines ta hta htb eeq
    obtain rfl := byte_mul_natV hmul
    have hnot1 : ¬ (glEq ca cb == 1 && affTermsEq ta tb == 1) = true := by
      intro hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
      apply hne; simp [hc.1, hc.2, natV]
    rw [natV_glAdd] at hadd; cases hadd
    obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez2
    rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glNeg] at hneg; cases hneg
    obtain ⟨ext, hsc⟩ := aff_terms_scale_refines tb (glNeg_canon 1) htb esc
    obtain ⟨rfl, rfl⟩ := aff_terms_eq_refines ta (repAffTermList_mono ext hta) hsc eeq2
    obtain rfl := byte_mul_natV hmul2
    refine ⟨ext, ?_⟩
    unfold affEqUpToSign
    simp only [hnot1, Bool.false_eq_true, ↓reduceIte]
    have hle1 := glIsZero_le_one (glAdd ca cb)
    have hle2 := hteLe ta (affTermsScale tb (glNeg 1))
    by_cases hc2 : glIsZero (glAdd ca cb) = 1 ∧ affTermsEq ta (affTermsScale tb (glNeg 1)) = 1
    · simp [hc2.1, hc2.2, natV]
    · have hm0 : glIsZero (glAdd ca cb) * affTermsEq ta (affTermsScale tb (glNeg 1)) = 0 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
        · simp [h0]
        · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle2 with h0' | h1'
          · simp [h0']
          · exact (hc2 ⟨h1, h1'⟩).elim
      have hbf : ¬ (glIsZero (glAdd ca cb) == 1 && affTermsEq ta (affTermsScale tb (glNeg 1)) == 1) = true := by
        intro hc'; simp only [Bool.and_eq_true, beq_iff_eq] at hc'; exact hc2 hc'
      simp [hbf, hm0, natV]

/-! ## O(log n) jump lookup on `OptAffList` and `build_affs` -/

theorem optAffListLookup_get : ∀ (xs : OptAffList) (i : Nat) (hi : i < (optAffsL xs).length),
    optAffListLookup xs i = (optAffsL xs)[i]
  | .nil, _, hi => by simp [optAffsL] at hi
  | .cons x _, 0, _ => rfl
  | .cons _ rest, i + 1, hi => by
    simp only [optAffListLookup, optAffsL, List.getElem_cons_succ]
    exact optAffListLookup_get rest i (by simpa [optAffsL] using hi)

theorem aff_drop_power_refines : ∀ (k : Nat) {xs : List OptAff} {v r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}, k ≤ 15 →
    RepList «Lists::Node<StarkVerifier::OptAff>» RepOptAff h xs v →
    ObsFn W "StarkVerifier::aff_drop_power" [v, natV k] h r h' cs →
    h' = h ∧ 2 ^ k ≤ xs.length ∧
      RepList «Lists::Node<StarkVerifier::OptAff>» RepOptAff h (xs.drop (2 ^ k)) r
  | 0, xs, v, r, h, h', cs, _, hxs, ob => by
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::aff_drop_power».obs ob with
    | n0 =>
      rename_i _ ld hr hh _
      obtain ⟨y, ys, rfl, -, ht⟩ := repList_cons hxs ld
      exact ⟨hh, by simp, by simpa [hr] using ht⟩
    | other => rename_i hne _ _ _ _; exact (hne (by simp [natV])).elim
  | k + 1, xs, v, r, h, h', cs, hk, hxs, ob => by
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::aff_drop_power».obs ob with
    | n0 =>
      rename_i h0 _ _ _ _
      have := natCast_inj (a := k + 1) (b := 0) (canon_of_lt (by omega)) (canon_of_lt (by omega))
        (by simpa [natV] using Value.field.inj h0)
      omega
    | other =>
      rename_i _ hsub e1 e2 _
      have hv : (Value.field (((k + 1 : Nat) : F) - 1) : SourceValue F) = natV k := by simp [natV]
      simp only [natV, sub_field, Except.ok.injEq] at hsub
      subst hsub
      rw [hv] at e1 e2
      obtain ⟨rfl, hl1, h1⟩ := aff_drop_power_refines k (by omega) hxs e1
      obtain ⟨rfl, hl2, h2⟩ := aff_drop_power_refines k (by omega) h1 e2
      rw [List.length_drop] at hl2
      rw [List.drop_drop, show 2 ^ k + 2 ^ k = 2 ^ (k + 1) by rw [Nat.pow_succ]; omega] at h2
      exact ⟨rfl, by omega, h2⟩

theorem aff_lookup_small_refines : ∀ (d : Nat) {xs : List OptAff} {v r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}, Canon d →
    RepList «Lists::Node<StarkVerifier::OptAff>» RepOptAff h xs v →
    ObsFn W "StarkVerifier::aff_lookup_small" [v, natV d] h r h' cs →
    h' = h ∧ ∃ hlt : d < xs.length, RepOptAff h xs[d] r
  | 0, xs, v, r, h, h', cs, _, hxs, ob => by
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::aff_lookup_small».obs ob with
    | n0 =>
      rename_i ld _ hr hh _
      obtain ⟨y, ys, rfl, hy, -⟩ := repList_cons hxs ld
      exact ⟨hh, by simp, by simpa [hr] using hy⟩
    | other => rename_i _ hne _ _ _; exact (hne (by simp [natV])).elim
  | d + 1, xs, v, r, h, h', cs, hd, hxs, ob => by
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::aff_lookup_small».obs ob with
    | n0 =>
      rename_i _ h0 _ _ _
      have := natCast_inj (b := 0) hd (canon_of_lt (by omega)) (by simpa [natV] using Value.field.inj h0)
      omega
    | other =>
      rename_i ld _ hsub rec _
      obtain ⟨y, ys, rfl, -, hys⟩ := repList_cons hxs ld
      have hv : (Value.field (((d + 1 : Nat) : F) - 1) : SourceValue F) = natV d := by simp [natV]
      simp only [natV, sub_field, Except.ok.injEq] at hsub
      subst hsub
      rw [hv] at rec
      obtain ⟨rfl, hlt, hy⟩ := aff_lookup_small_refines d (by unfold Canon at hd ⊢; omega) hys rec
      exact ⟨rfl, by simp; omega, by simpa using hy⟩

theorem aff_lookup_jumps_refines : ∀ (rounds : Nat) {xs : List OptAff} {d : Nat}
    {v r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}, rounds ≤ 12 → Canon d →
    RepList «Lists::Node<StarkVerifier::OptAff>» RepOptAff h xs v →
    ObsFn W "StarkVerifier::aff_lookup_jumps" [v, natV d, natV rounds] h r h' cs →
    h' = h ∧ ∃ hlt : d < xs.length, RepOptAff h xs[d] r
  | 0, xs, d, v, r, h, h', cs, _, hd, hxs, ob => by
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::aff_lookup_jumps».obs ob with
    | n1 =>
      rename_i elt esm _
      obtain ⟨-, -, -, rfl⟩ := less_than_fields elt.erase
      exact aff_lookup_small_refines d hd hxs esm
    | other_n0 =>
      rename_i elt _ _ esm _
      obtain ⟨-, -, -, rfl⟩ := less_than_fields elt.erase
      exact aff_lookup_small_refines d hd hxs esm
    | other_other_n1 => rename_i _ _ hne _ _ _ _ _ _; exact (hne (by simp [natV])).elim
    | other_other_other => rename_i _ _ hne _ _ _ _ _ _ _ _ _; exact (hne (by simp [natV])).elim
  | k + 1, xs, d, v, r, h, h', cs, hk, hd, hxs, ob => by
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::aff_lookup_jumps».obs ob with
    | n1 =>
      rename_i elt esm _
      obtain ⟨-, -, -, rfl⟩ := less_than_fields elt.erase
      exact aff_lookup_small_refines d hd hxs esm
    | other_n0 =>
      rename_i _ _ h0 _ _
      have := natCast_inj (a := k + 1) (b := 0) (canon_of_lt (by omega)) (canon_of_lt (by omega))
        (by simpa [natV] using Value.field.inj h0)
      omega
    | other_other_n1 =>
      rename_i elt1 _ _ hadd epow elt2 hsub rec _
      obtain ⟨-, -, -, rfl⟩ := less_than_fields elt1.erase
      rw [show (Value.field 3 : SourceValue F) = natV 3 by rfl] at hadd
      obtain rfl := byte_add_natV hadd
      obtain ⟨rfl, rfl⟩ := pow2_refines_b (k + 1 + 3) (canon_of_lt (by omega)) epow
      rw [pow2NatExact_eq] at elt2; try rw [pow2NatExact_eq] at hsubd
      obtain ⟨-, -, -, rfl⟩ := less_than_fields elt2.erase
      have hv : (Value.field (((k + 1 : Nat) : F) - 1) : SourceValue F) = natV k := by simp [natV]
      simp only [natV, sub_field, Except.ok.injEq] at hsub; subst hsub; rw [hv] at rec
      exact aff_lookup_jumps_refines k (by omega) hd hxs rec
    | other_other_other =>
      rename_i elt1 _ _ hadd epow elt2 hne2 edrop hsubd hsubk rec _
      obtain ⟨-, -, -, rfl⟩ := less_than_fields elt1.erase
      rw [show (Value.field 3 : SourceValue F) = natV 3 by rfl] at hadd
      obtain rfl := byte_add_natV hadd
      obtain ⟨rfl, rfl⟩ := pow2_refines_b (k + 1 + 3) (canon_of_lt (by omega)) epow
      rw [pow2NatExact_eq] at elt2; try rw [pow2NatExact_eq] at hsubd
      have hstepLt : 2 ^ (k + 1 + 3) < 2 ^ 32 := by
        have := Nat.pow_le_pow_right (by omega : 0 < 2) (show k + 1 + 3 ≤ 15 by omega); omega
      obtain ⟨hd32, -, rfl, rfl⟩ := less_than_fields elt2.erase
      rw [val_natCast hd, val_natCast (canon_of_lt (by omega))] at hne2
      have hge : 2 ^ (k + 1 + 3) ≤ d := by by_contra hlt; apply hne2; simp [hlt]
      obtain ⟨rfl, -, hdrop⟩ := aff_drop_power_refines (k + 1 + 3) (by omega) hxs edrop
      have hsd : evalBinOp .sub (natV d : SourceValue F) (natV (2 ^ (k + 1 + 3))) =
          .ok (natV (d - 2 ^ (k + 1 + 3))) := by
        simp only [natV, sub_field, Except.ok.injEq, Value.field.injEq]
        rw [Nat.cast_sub hge]
      rw [hsd] at hsubd; cases hsubd
      have hsk : (Value.field (((k + 1 : Nat) : F) - 1) : SourceValue F) = natV k := by simp [natV]
      simp only [natV, sub_field, Except.ok.injEq] at hsubk; subst hsubk; rw [hsk] at rec
      obtain ⟨rfl, hlt, hy⟩ := aff_lookup_jumps_refines k (by omega)
        (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hd) hdrop rec
      rw [List.length_drop] at hlt
      have hlt' : d < xs.length := by omega
      refine ⟨rfl, hlt', ?_⟩
      rw [List.getElem_drop] at hy
      simpa only [show 2 ^ (k + 1 + 3) + (d - 2 ^ (k + 1 + 3)) = d by omega] using hy

/-- **`StarkVerifier::prior_aff(xs, n, child)`** automatically enforces `child < n` and returns
`priorAff xs n child`. -/
theorem prior_aff_refines {xs : OptAffList} {n child : Nat} {xv r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} (hn : n < 2 ^ 16) (hc : child < 2 ^ 16)
    (hlen : (optAffsL xs).length = n) (hxs : RepOptAffList h xs xv)
    (ob : ObsFn W "StarkVerifier::prior_aff" [xv, natV n, natV child] h r h' cs) :
    h' = h ∧ child < n ∧ RepOptAff h (priorAff xs n child) r := by
  cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::prior_aff».obs ob
  rename_i hsub1 hsub2 ejmp _
  rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glSub] at hsub1; cases hsub1
  rw [natV_glSub] at hsub2; cases hsub2
  have hdC : Canon (glSub (glSub n 1) child) := glSub_canon _ _
  have h12 : (Value.field 12 : SourceValue F) = natV 12 := by simp [natV]
  rw [h12] at ejmp
  obtain ⟨rfl, hlt, hy⟩ := aff_lookup_jumps_refines 12 (by omega) hdC hxs ejmp
  have hltN : glSub (glSub n 1) child < n := by omega
  have hp : p = 18446744069414584321 := rfl
  have hsubEq : ∀ a b : Nat, a < p → b < p → glSub a b = if b ≤ a then a - b else p + a - b := by
    intro a b ha hb
    unfold glSub; rw [glPrime_eq_p, Nat.mod_eq_of_lt hb]
    by_cases hba : b ≤ a
    · simp only [hba, ↓reduceIte]
      have : a + p - b = (a - b) + p := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · simp only [hba, ↓reduceIte]
      have : a + p - b = p + a - b := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
  have hs1 : glSub n 1 = if 1 ≤ n then n - 1 else p - 1 := by
    rw [hsubEq n 1 (by omega) (by omega)]; split <;> omega
  have hcn : child < n := by
    by_contra hge
    rw [hs1] at hltN
    by_cases hn0 : 1 ≤ n
    · simp only [hn0, ↓reduceIte] at hltN
      rw [hsubEq (n - 1) child (by omega) (by omega)] at hltN
      have hnc : ¬ child ≤ n - 1 := by omega
      simp only [hnc, ↓reduceIte] at hltN
      omega
    · simp only [hn0, ↓reduceIte] at hltN
      rw [hsubEq (p - 1) child (by omega) (by omega)] at hltN
      have hcp : child ≤ p - 1 := by omega
      simp only [hcp, ↓reduceIte] at hltN
      omega
  have hdist : glSub (glSub n 1) child = n - 1 - child := by
    rw [hs1, ite_eq_left (by omega), hsubEq (n - 1) child (by omega) (by omega), ite_eq_left (by omega)]
  refine ⟨rfl, hcn, ?_⟩
  unfold priorAff
  simp only [hcn, ↓reduceIte]
  rw [optAffListLookup_get xs (n - 1 - child) (by omega)]
  simpa [hdist] using hy

theorem aff_as_const_refines {oa : OptAff} {v r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hoa : RepOptAff h oa v)
    (ob : ObsFn W "StarkVerifier::aff_as_const" [v] h r h' cs) :
    h' = h ∧ r = .tuple [natV (affAsConst oa).fst, natV (affAsConst oa).snd] ∧
      Canon (affAsConst oa).snd := by
  cases oa with
  | none =>
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::aff_as_const».obs ob with
    | Some_Nil => rename_i heq _ _ _ _; exact (ctor_ne (by decide) (hoa.symm.trans heq)).elim
    | Some_other => rename_i heq _ _ _ _ _; exact (ctor_ne (by decide) (hoa.symm.trans heq)).elim
    | other => rename_i _ hr hh _; exact ⟨hh, by rw [hr]; rfl, canon_of_lt (n := 0) (by omega)⟩
  | some c ts =>
    obtain ⟨tv, hv, hc, hts, _⟩ := hoa
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::aff_as_const».obs ob with
    | Some_Nil =>
      rename_i heq ld hr hh _
      rw [hv] at heq
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at heq
      obtain ⟨rfl, rfl⟩ := heq
      cases affTermL_nil hts ld
      exact ⟨hh, by rw [hr]; simp [affAsConst, natV], hc⟩
    | Some_other =>
      rename_i heq ld hne hr hh _
      rw [hv] at heq
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at heq
      obtain ⟨rfl, rfl⟩ := heq
      obtain ⟨_, _, rfl⟩ := affTermL_not_nil hts ld (fun e => hne [] rfl e)
      exact ⟨hh, by rw [hr]; simp [affAsConst, natV], canon_of_lt (n := 0) (by omega)⟩
    | other => rename_i hne _ _ _; exact (hne [natV c, tv] rfl hv).elim

private theorem affAsConst_fst_one {oa : OptAff}
    (h : (natV (affAsConst oa).fst : SourceValue F) = .field 1) :
    (affAsConst oa).fst = 1 := by
  cases oa with
  | none => exact (zero_ne_one_F (Value.field.inj h)).elim
  | some c ts =>
    cases ts with
    | nil => rfl
    | cons _ _ => exact (zero_ne_one_F (Value.field.inj h)).elim

private theorem affTermsAdd_ok_le_one (a b : AffTermList) (rem : Nat) :
    (affTermsAdd a b rem).ok ≤ 1 := by
  suffices ∀ f x y r, (affTermsAddFuel f x y r).ok ≤ 1 from this _ _ _ _
  intro f; induction f with
  | zero => intro x y r; cases x <;> cases y <;> simp [affTermsAddFuel]
  | succ f ih =>
    intro x y r; cases x <;> cases y <;> cases r <;> simp [affTermsAddFuel]
    · exact ih _ _ _
    · exact ih _ _ _
    · split <;> [split <;> exact ih _ _ _; split <;> exact ih _ _ _]

private def buildAffsStep (acc : OptAffList) (idx : Nat) (nd : SysNode) : OptAff :=
  match nd with
  | .const c => .some c .nil
  | .var src off col =>
    if src == 1 && off == 0 then .some 0 (.cons { col := col, coeff := 1 } .nil) else .none
  | .neg a =>
    match priorAff acc idx a with
    | .some ca ta => .some (glNeg ca) (affTermsScale ta (glNeg 1))
    | .none => .none
  | .add a b =>
    match priorAff acc idx a, priorAff acc idx b with
    | .some ca ta, .some cb tb =>
      let ra := affTermsAdd ta tb 128
      if ra.ok == 1 then .some (glAdd ca cb) ra.terms else .none
    | _, _ => .none
  | .sub a b =>
    match priorAff acc idx a, priorAff acc idx b with
    | .some ca ta, .some cb tb =>
      let ra := affTermsAdd ta (affTermsScale tb (glNeg 1)) 128
      if ra.ok == 1 then .some (glSub ca cb) ra.terms else .none
    | _, _ => .none
  | .mul a b =>
    let oa := priorAff acc idx a
    let ob := priorAff acc idx b
    let ca := affAsConst oa
    if ca.fst == 1 then
      match ob with
      | .some cb tb => .some (glMul ca.snd cb) (affTermsScale tb ca.snd)
      | .none => .none
    else
      let cb := affAsConst ob
      if cb.fst == 1 then
        match oa with
        | .some ca2 ta => .some (glMul ca2 cb.snd) (affTermsScale ta cb.snd)
        | .none => .none
      else .none
  | _ => .none

private theorem buildAffs_cons_eq (nd : SysNode) (rest : SysNodeList) (acc : OptAffList) (idx : Nat) :
    buildAffs (.cons nd rest) acc idx = buildAffs rest (.cons (buildAffsStep acc idx nd) acc) (idx + 1) := rfl

private theorem build_affs_seg_refines {nd : SysNode} {acc : OptAffList} {idx : Nat}
    {nv restv nodesv accv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hidx : idx < 2 ^ 16) (hlen : (optAffsL acc).length = idx)
    (hnd : RepSysNode h nd nv) (hdag : NodeDagOk nd) (hacc : RepOptAffList h acc accv)
    (seg : MultiStarkSource.Aggregate.Obs.«StarkVerifier::build_affs».Seg_ihihynes
      nv restv nodesv accv (natV idx) h r h' cs) :
    Heap.Extends h h' ∧ RepOptAff h' (buildAffsStep acc idx nd) r := by
  have noCtor : ∀ {c : String} {vs : List (SourceValue F)} {c' : String} {vs' : List (SourceValue F)},
      c ≠ c' → Value.construct sysNodeE c vs ≠ Value.construct sysNodeE c' vs' :=
    fun hne => ctor_ne hne
  cases seg with
  | Const =>
    rename_i heq hr hm hh _
    cases nd with
    | const c =>
      obtain ⟨hndv, hc⟩ := hnd
      rw [hndv] at heq; simp only [sysNodeE, Value.construct.injEq, List.cons.injEq, and_true, true_and] at heq
      subst heq hr hm hh
      exact ⟨Heap.Extends.snoc _ _, by simp [buildAffsStep]; exact ⟨_, rfl, hc, repList_store_nil _, by simp [affTermsL]⟩⟩
    | _ =>
      exfalso; first | (obtain ⟨hndv, -⟩ := hnd; exact noCtor (by decide) (hndv.symm.trans heq))
                     | exact noCtor (by decide) (hnd.symm.trans heq)
  | Var_n1 =>
    rename_i _ heq hsub ez1 ez2 hmul hr hm1 hm2 hh _
    cases nd with
    | var src off col =>
      obtain ⟨hndv, hsrc, hoff, hcol⟩ := hnd
      rw [hndv] at heq; simp only [sysNodeE, Value.construct.injEq, List.cons.injEq, and_true, true_and] at heq
      obtain ⟨rfl, rfl, rfl⟩ := heq
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glSub] at hsub; cases hsub
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez1
      rw [glIsZero_sub_eq_glEq] at hmul
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez2
      obtain h1 := byte_mul_natV hmul
      have hm1' : glEq src 1 * glIsZero off = 1 :=
        natCast_inj (canon_of_lt (by have := bit_mul_le_one (glEq_le_one src 1) (glIsZero_le_one off); omega))
          (canon_of_lt (by omega)) (by simpa [natV] using (Value.field.inj h1).symm)
      obtain ⟨hs1', ho0'⟩ := bit_mul_eq_one (glEq_le_one src 1) hm1'
      have hs1 : src = 1 := (glEq_canon_iff hsrc (canon_of_lt (by omega))).mp hs1'
      have ho0 : off = 0 := (glIsZero_canon_iff hoff).mp ho0'
      subst hr hm1 hm2 hh
      refine ⟨(Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _), ?_⟩
      simp only [buildAffsStep, hs1, ho0, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      refine ⟨_, rfl, canon_of_lt (by omega), ?_, by simp [affTermsL]⟩
      exact repList_store_cons repAffTerm_mono ⟨rfl, hdag, canon_of_lt (n := 1) (by omega)⟩ (repList_store_nil _)
    | _ =>
      exfalso; first | (obtain ⟨hndv, -⟩ := hnd; exact noCtor (by decide) (hndv.symm.trans heq))
                     | exact noCtor (by decide) (hnd.symm.trans heq)
  | Var_other =>
    rename_i _ heq hsub ez1 ez2 hmul hne hr hh _
    cases nd with
    | var src off col =>
      obtain ⟨hndv, hsrc, hoff, _⟩ := hnd
      rw [hndv] at heq; simp only [sysNodeE, Value.construct.injEq, List.cons.injEq, and_true, true_and] at heq
      obtain ⟨rfl, rfl, rfl⟩ := heq
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glSub] at hsub; cases hsub
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez1
      rw [glIsZero_sub_eq_glEq] at hmul
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez2
      obtain rfl := byte_mul_natV hmul
      have hnot : ¬ (src == 1 && off == 0) = true := by
        intro hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
        apply hne; simp [(glEq_canon_iff hsrc (canon_of_lt (by omega))).mpr hc.1,
          (glIsZero_canon_iff hoff).mpr hc.2, natV]
      subst hr hh
      exact ⟨Heap.Extends.refl _, by simp [buildAffsStep, hnot]; rfl⟩
    | _ =>
      exfalso; first | (obtain ⟨hndv, -⟩ := hnd; exact noCtor (by decide) (hndv.symm.trans heq))
                     | exact noCtor (by decide) (hnd.symm.trans heq)
  | Neg_Some =>
    rename_i _ _ heq epa hr hneg1 hneg2 esc hh _
    cases nd with
    | neg a =>
      obtain ⟨hndv, _⟩ := hnd
      rw [hndv] at heq; simp only [sysNodeE, Value.construct.injEq, List.cons.injEq, and_true, true_and] at heq
      subst heq
      obtain ⟨rfl, -, hpa⟩ := prior_aff_refines hidx hdag hlen hacc epa
      cases hpa_eq : priorAff acc idx a with
      | none => rw [hpa_eq] at hpa; exact (ctor_ne (by decide) hpa).elim
      | some ca ta =>
        rw [hpa_eq] at hpa
        obtain ⟨tv, htv, hca, hta, htaLen⟩ := hpa
        simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at htv
        obtain ⟨rfl, rfl⟩ := htv
        rw [natV_glNeg] at hneg1; cases hneg1
        rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glNeg] at hneg2; cases hneg2
        obtain ⟨ext, hsc⟩ := aff_terms_scale_refines ta (glNeg_canon 1) hta esc
        subst hr hh
        exact ⟨ext, by simp [buildAffsStep, hpa_eq]; exact ⟨_, rfl, glNeg_canon ca, hsc, (affTermsScale_len_le ta _).trans htaLen⟩⟩
    | _ =>
      exfalso; first | (obtain ⟨hndv, -⟩ := hnd; exact noCtor (by decide) (hndv.symm.trans heq))
                     | exact noCtor (by decide) (hnd.symm.trans heq)
  | Neg_other =>
    rename_i _ _ heq epa hne hr hh _
    cases nd with
    | neg a =>
      obtain ⟨hndv, _⟩ := hnd
      rw [hndv] at heq; simp only [sysNodeE, Value.construct.injEq, List.cons.injEq, and_true, true_and] at heq
      subst heq
      obtain ⟨rfl, -, hpa⟩ := prior_aff_refines hidx hdag hlen hacc epa
      cases hpa_eq : priorAff acc idx a with
      | none => subst hr hh; exact ⟨Heap.Extends.refl _, by simp [buildAffsStep, hpa_eq]; rfl⟩
      | some ca ta =>
        rw [hpa_eq] at hpa; obtain ⟨tv, htv, -⟩ := hpa
        exact (hne [natV ca, tv] rfl htv).elim
    | _ =>
      exfalso; first | (obtain ⟨hndv, -⟩ := hnd; exact noCtor (by decide) (hndv.symm.trans heq))
                     | exact noCtor (by decide) (hnd.symm.trans heq)
  | Add_Some_Some_n1 =>
    rename_i _ _ _ heq epa epb eadd hr hadd hh _
    cases nd with
    | add a b =>
      obtain ⟨hndv, _, _⟩ := hnd
      rw [hndv] at heq; simp only [sysNodeE, Value.construct.injEq, List.cons.injEq, and_true, true_and] at heq
      obtain ⟨rfl, rfl⟩ := heq
      obtain ⟨rfl, -, hpa⟩ := prior_aff_refines hidx hdag.1 hlen hacc epa
      obtain ⟨rfl, -, hpb⟩ := prior_aff_refines hidx hdag.2 hlen hacc epb
      cases hpa_eq : priorAff acc idx a with
      | none => rw [hpa_eq] at hpa; exact (ctor_ne (by decide) hpa).elim
      | some ca ta =>
        cases hpb_eq : priorAff acc idx b with
        | none => rw [hpb_eq] at hpb; exact (ctor_ne (by decide) hpb).elim
        | some cb tb =>
          rw [hpa_eq] at hpa; rw [hpb_eq] at hpb
          obtain ⟨tav, htav, hca, hta, _⟩ := hpa
          obtain ⟨tbv, htbv, hcb, htb, _⟩ := hpb
          simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at htav htbv
          obtain ⟨rfl, rfl⟩ := htav; obtain ⟨rfl, rfl⟩ := htbv
          rw [show (Value.field 128 : SourceValue F) = natV 128 by rfl] at eadd
          obtain ⟨ext, tv, htr, htv⟩ := aff_terms_add_refines (affTermListLen ta + affTermListLen tb)
            ta tb (Nat.le_refl _) (by omega) hta htb eadd
          simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htr
          obtain ⟨hokV, rfl⟩ := htr
          have hok1 : (affTermsAdd ta tb 128).ok = 1 :=
            natCast_inj (canon_of_lt (by have := affTermsAdd_ok_le_one ta tb 128; omega))
              (canon_of_lt (by omega)) (by simpa [natV] using (Value.field.inj hokV).symm)
          rw [natV_glAdd] at hadd; cases hadd
          subst hr hh
          exact ⟨ext, by simp [buildAffsStep, hpa_eq, hpb_eq, hok1]; exact ⟨_, rfl, glAdd_canon ca cb, htv, affTermsAdd_len_le ta tb 128 hok1⟩⟩
    | _ =>
      exfalso; first | (obtain ⟨hndv, -⟩ := hnd; exact noCtor (by decide) (hndv.symm.trans heq))
                     | exact noCtor (by decide) (hnd.symm.trans heq)
  | Add_Some_Some_other =>
    rename_i _ _ _ heq epa epb eadd hne hr hh _
    cases nd with
    | add a b =>
      obtain ⟨hndv, _, _⟩ := hnd
      rw [hndv] at heq; simp only [sysNodeE, Value.construct.injEq, List.cons.injEq, and_true, true_and] at heq
      obtain ⟨rfl, rfl⟩ := heq
      obtain ⟨rfl, -, hpa⟩ := prior_aff_refines hidx hdag.1 hlen hacc epa
      obtain ⟨rfl, -, hpb⟩ := prior_aff_refines hidx hdag.2 hlen hacc epb
      cases hpa_eq : priorAff acc idx a with
      | none => rw [hpa_eq] at hpa; exact (ctor_ne (by decide) hpa).elim
      | some ca ta =>
        cases hpb_eq : priorAff acc idx b with
        | none => rw [hpb_eq] at hpb; exact (ctor_ne (by decide) hpb).elim
        | some cb tb =>
          rw [hpa_eq] at hpa; rw [hpb_eq] at hpb
          obtain ⟨tav, htav, _, hta, _⟩ := hpa
          obtain ⟨tbv, htbv, _, htb, _⟩ := hpb
          simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at htav htbv
          obtain ⟨rfl, rfl⟩ := htav; obtain ⟨rfl, rfl⟩ := htbv
          rw [show (Value.field 128 : SourceValue F) = natV 128 by rfl] at eadd
          obtain ⟨ext, tv, htr, _⟩ := aff_terms_add_refines (affTermListLen ta + affTermListLen tb)
            ta tb (Nat.le_refl _) (by omega) hta htb eadd
          simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htr
          obtain ⟨rfl, rfl⟩ := htr
          have hok0 : (affTermsAdd ta tb 128).ok ≠ 1 := fun e => hne (by simp [e, natV])
          subst hr hh
          exact ⟨ext, by simp [buildAffsStep, hpa_eq, hpb_eq, hok0]; rfl⟩
    | _ =>
      exfalso; first | (obtain ⟨hndv, -⟩ := hnd; exact noCtor (by decide) (hndv.symm.trans heq))
                     | exact noCtor (by decide) (hnd.symm.trans heq)
  | Add_Some_other =>
    rename_i _ _ _ heq epa epb hne hr hh _
    cases nd with
    | add a b =>
      obtain ⟨hndv, _, _⟩ := hnd
      rw [hndv] at heq; simp only [sysNodeE, Value.construct.injEq, List.cons.injEq, and_true, true_and] at heq
      obtain ⟨rfl, rfl⟩ := heq
      obtain ⟨rfl, -, hpa⟩ := prior_aff_refines hidx hdag.1 hlen hacc epa
      obtain ⟨rfl, -, hpb⟩ := prior_aff_refines hidx hdag.2 hlen hacc epb
      cases hpa_eq : priorAff acc idx a with
      | none => rw [hpa_eq] at hpa; exact (ctor_ne (by decide) hpa).elim
      | some ca ta =>
        cases hpb_eq : priorAff acc idx b with
        | none => subst hr hh; exact ⟨Heap.Extends.refl _, by simp [buildAffsStep, hpa_eq, hpb_eq]; rfl⟩
        | some cb tb =>
          rw [hpb_eq] at hpb; obtain ⟨tbv, htbv, -⟩ := hpb
          exact (hne [natV cb, tbv] rfl htbv).elim
    | _ =>
      exfalso; first | (obtain ⟨hndv, -⟩ := hnd; exact noCtor (by decide) (hndv.symm.trans heq))
                     | exact noCtor (by decide) (hnd.symm.trans heq)
  | Add_other =>
    rename_i _ _ _ heq epa hne hr hh _
    cases nd with
    | add a b =>
      obtain ⟨hndv, _, _⟩ := hnd
      rw [hndv] at heq; simp only [sysNodeE, Value.construct.injEq, List.cons.injEq, and_true, true_and] at heq
      obtain ⟨rfl, rfl⟩ := heq
      obtain ⟨rfl, -, hpa⟩ := prior_aff_refines hidx hdag.1 hlen hacc epa
      cases hpa_eq : priorAff acc idx a with
      | none => subst hr hh; exact ⟨Heap.Extends.refl _, by simp [buildAffsStep, hpa_eq]; rfl⟩
      | some ca ta =>
        rw [hpa_eq] at hpa; obtain ⟨tav, htav, -⟩ := hpa
        exact (hne [natV ca, tav] rfl htav).elim
    | _ =>
      exfalso; first | (obtain ⟨hndv, -⟩ := hnd; exact noCtor (by decide) (hndv.symm.trans heq))
                     | exact noCtor (by decide) (hnd.symm.trans heq)
  | Sub_Some_Some_n1 =>
    rename_i _ _ _ _ heq epa epb hneg esc eadd hr hsub hh _
    cases nd with
    | sub a b =>
      obtain ⟨hndv, _, _⟩ := hnd
      rw [hndv] at heq; simp only [sysNodeE, Value.construct.injEq, List.cons.injEq, and_true, true_and] at heq
      obtain ⟨rfl, rfl⟩ := heq
      obtain ⟨rfl, -, hpa⟩ := prior_aff_refines hidx hdag.1 hlen hacc epa
      obtain ⟨rfl, -, hpb⟩ := prior_aff_refines hidx hdag.2 hlen hacc epb
      cases hpa_eq : priorAff acc idx a with
      | none => rw [hpa_eq] at hpa; exact (ctor_ne (by decide) hpa).elim
      | some ca ta =>
        cases hpb_eq : priorAff acc idx b with
        | none => rw [hpb_eq] at hpb; exact (ctor_ne (by decide) hpb).elim
        | some cb tb =>
          rw [hpa_eq] at hpa; rw [hpb_eq] at hpb
          obtain ⟨tav, htav, hca, hta, _⟩ := hpa
          obtain ⟨tbv, htbv, hcb, htb, _⟩ := hpb
          simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at htav htbv
          obtain ⟨rfl, rfl⟩ := htav; obtain ⟨rfl, rfl⟩ := htbv
          rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glNeg] at hneg; cases hneg
          obtain ⟨ext1, hsc⟩ := aff_terms_scale_refines tb (glNeg_canon 1) htb esc
          rw [show (Value.field 128 : SourceValue F) = natV 128 by rfl] at eadd
          obtain ⟨ext2, tv, htr, htv⟩ := aff_terms_add_refines
            (affTermListLen ta + affTermListLen (affTermsScale tb (glNeg 1)))
            ta (affTermsScale tb (glNeg 1)) (Nat.le_refl _) (by omega)
            (repAffTermList_mono ext1 hta) hsc eadd
          simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htr
          obtain ⟨hokV, rfl⟩ := htr
          have hok1 : (affTermsAdd ta (affTermsScale tb (glNeg 1)) 128).ok = 1 :=
            natCast_inj (canon_of_lt (by have := affTermsAdd_ok_le_one ta (affTermsScale tb (glNeg 1)) 128; omega))
              (canon_of_lt (by omega)) (by simpa [natV] using (Value.field.inj hokV).symm)
          rw [natV_glSub] at hsub; cases hsub
          subst hr hh
          exact ⟨ext1.trans ext2, by simp [buildAffsStep, hpa_eq, hpb_eq, hok1]; exact ⟨_, rfl, glSub_canon ca cb, htv, affTermsAdd_len_le _ _ 128 hok1⟩⟩
    | _ =>
      exfalso; first | (obtain ⟨hndv, -⟩ := hnd; exact noCtor (by decide) (hndv.symm.trans heq))
                     | exact noCtor (by decide) (hnd.symm.trans heq)
  | Sub_Some_Some_other =>
    rename_i _ _ _ _ heq epa epb hneg esc eadd hne hr hh _
    cases nd with
    | sub a b =>
      obtain ⟨hndv, _, _⟩ := hnd
      rw [hndv] at heq; simp only [sysNodeE, Value.construct.injEq, List.cons.injEq, and_true, true_and] at heq
      obtain ⟨rfl, rfl⟩ := heq
      obtain ⟨rfl, -, hpa⟩ := prior_aff_refines hidx hdag.1 hlen hacc epa
      obtain ⟨rfl, -, hpb⟩ := prior_aff_refines hidx hdag.2 hlen hacc epb
      cases hpa_eq : priorAff acc idx a with
      | none => rw [hpa_eq] at hpa; exact (ctor_ne (by decide) hpa).elim
      | some ca ta =>
        cases hpb_eq : priorAff acc idx b with
        | none => rw [hpb_eq] at hpb; exact (ctor_ne (by decide) hpb).elim
        | some cb tb =>
          rw [hpa_eq] at hpa; rw [hpb_eq] at hpb
          obtain ⟨tav, htav, _, hta, _⟩ := hpa
          obtain ⟨tbv, htbv, _, htb, _⟩ := hpb
          simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at htav htbv
          obtain ⟨rfl, rfl⟩ := htav; obtain ⟨rfl, rfl⟩ := htbv
          rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glNeg] at hneg; cases hneg
          obtain ⟨ext1, hsc⟩ := aff_terms_scale_refines tb (glNeg_canon 1) htb esc
          rw [show (Value.field 128 : SourceValue F) = natV 128 by rfl] at eadd
          obtain ⟨ext2, tv, htr, _⟩ := aff_terms_add_refines
            (affTermListLen ta + affTermListLen (affTermsScale tb (glNeg 1)))
            ta (affTermsScale tb (glNeg 1)) (Nat.le_refl _) (by omega)
            (repAffTermList_mono ext1 hta) hsc eadd
          simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htr
          obtain ⟨rfl, rfl⟩ := htr
          have hok0 : (affTermsAdd ta (affTermsScale tb (glNeg 1)) 128).ok ≠ 1 := fun e => hne (by simp [e, natV])
          subst hr hh
          exact ⟨ext1.trans ext2, by simp [buildAffsStep, hpa_eq, hpb_eq, hok0]; rfl⟩
    | _ =>
      exfalso; first | (obtain ⟨hndv, -⟩ := hnd; exact noCtor (by decide) (hndv.symm.trans heq))
                     | exact noCtor (by decide) (hnd.symm.trans heq)
  | Sub_Some_other =>
    rename_i _ _ _ _ heq epa epb hne hr hh _
    cases nd with
    | sub a b =>
      obtain ⟨hndv, _, _⟩ := hnd
      rw [hndv] at heq; simp only [sysNodeE, Value.construct.injEq, List.cons.injEq, and_true, true_and] at heq
      obtain ⟨rfl, rfl⟩ := heq
      obtain ⟨rfl, -, hpa⟩ := prior_aff_refines hidx hdag.1 hlen hacc epa
      obtain ⟨rfl, -, hpb⟩ := prior_aff_refines hidx hdag.2 hlen hacc epb
      cases hpa_eq : priorAff acc idx a with
      | none => rw [hpa_eq] at hpa; exact (ctor_ne (by decide) hpa).elim
      | some ca ta =>
        cases hpb_eq : priorAff acc idx b with
        | none => subst hr hh; exact ⟨Heap.Extends.refl _, by simp [buildAffsStep, hpa_eq, hpb_eq]; rfl⟩
        | some cb tb =>
          rw [hpb_eq] at hpb; obtain ⟨tbv, htbv, -⟩ := hpb
          exact (hne [natV cb, tbv] rfl htbv).elim
    | _ =>
      exfalso; first | (obtain ⟨hndv, -⟩ := hnd; exact noCtor (by decide) (hndv.symm.trans heq))
                     | exact noCtor (by decide) (hnd.symm.trans heq)
  | Sub_other =>
    rename_i _ _ _ _ heq epa hne hr hh _
    cases nd with
    | sub a b =>
      obtain ⟨hndv, _, _⟩ := hnd
      rw [hndv] at heq; simp only [sysNodeE, Value.construct.injEq, List.cons.injEq, and_true, true_and] at heq
      obtain ⟨rfl, rfl⟩ := heq
      obtain ⟨rfl, -, hpa⟩ := prior_aff_refines hidx hdag.1 hlen hacc epa
      cases hpa_eq : priorAff acc idx a with
      | none => subst hr hh; exact ⟨Heap.Extends.refl _, by simp [buildAffsStep, hpa_eq]; rfl⟩
      | some ca ta =>
        rw [hpa_eq] at hpa; obtain ⟨tav, htav, -⟩ := hpa
        exact (hne [natV ca, tav] rfl htav).elim
    | _ =>
      exfalso; first | (obtain ⟨hndv, -⟩ := hnd; exact noCtor (by decide) (hndv.symm.trans heq))
                     | exact noCtor (by decide) (hnd.symm.trans heq)
  | Mul_n1_Some =>
    rename_i _ _ _ _ _ heq epa epb eac hr hmul esc hh _
    cases nd with
    | mul a b =>
      obtain ⟨hndv, _, _⟩ := hnd
      rw [hndv] at heq; simp only [sysNodeE, Value.construct.injEq, List.cons.injEq, and_true, true_and] at heq
      obtain ⟨rfl, rfl⟩ := heq
      obtain ⟨rfl, -, hpa⟩ := prior_aff_refines hidx hdag.1 hlen hacc epa
      obtain ⟨rfl, -, hpb⟩ := prior_aff_refines hidx hdag.2 hlen hacc epb
      obtain ⟨rfl, hac, hcaC⟩ := aff_as_const_refines hpa eac
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hac
      obtain ⟨hca1V, rfl⟩ := hac
      have hca1 : (affAsConst (priorAff acc idx a)).fst = 1 := affAsConst_fst_one hca1V.symm
      cases hpb_eq : priorAff acc idx b with
      | none => rw [hpb_eq] at hpb; exact (ctor_ne (by decide) hpb).elim
      | some cb tb =>
        rw [hpb_eq] at hpb
        obtain ⟨tbv, htbv, hcb, htb, htbLen⟩ := hpb
        simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at htbv
        obtain ⟨rfl, rfl⟩ := htbv
        rw [natV_glMul'] at hmul; cases hmul
        obtain ⟨ext, hsc⟩ := aff_terms_scale_refines tb hcaC htb esc
        subst hr hh
        refine ⟨ext, ?_⟩
        simp only [buildAffsStep, hca1, beq_self_eq_true, ↓reduceIte, hpb_eq]
        exact ⟨_, rfl, glMul_canon _ cb, hsc, (affTermsScale_len_le tb _).trans htbLen⟩
    | _ =>
      exfalso; first | (obtain ⟨hndv, -⟩ := hnd; exact noCtor (by decide) (hndv.symm.trans heq))
                     | exact noCtor (by decide) (hnd.symm.trans heq)
  | Mul_n1_other =>
    rename_i _ _ _ _ _ heq epa epb eac hne hr hh _
    cases nd with
    | mul a b =>
      obtain ⟨hndv, _, _⟩ := hnd
      rw [hndv] at heq; simp only [sysNodeE, Value.construct.injEq, List.cons.injEq, and_true, true_and] at heq
      obtain ⟨rfl, rfl⟩ := heq
      obtain ⟨rfl, -, hpa⟩ := prior_aff_refines hidx hdag.1 hlen hacc epa
      obtain ⟨rfl, -, hpb⟩ := prior_aff_refines hidx hdag.2 hlen hacc epb
      obtain ⟨rfl, hac, _⟩ := aff_as_const_refines hpa eac
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hac
      obtain ⟨hca1V, _⟩ := hac
      have hca1 : (affAsConst (priorAff acc idx a)).fst = 1 := affAsConst_fst_one hca1V.symm
      cases hpb_eq : priorAff acc idx b with
      | none => subst hr hh; exact ⟨Heap.Extends.refl _, by simp [buildAffsStep, hca1, hpb_eq]; rfl⟩
      | some cb tb =>
        rw [hpb_eq] at hpb; obtain ⟨tbv, htbv, -⟩ := hpb
        exact (hne [natV cb, tbv] rfl htbv).elim
    | _ =>
      exfalso; first | (obtain ⟨hndv, -⟩ := hnd; exact noCtor (by decide) (hndv.symm.trans heq))
                     | exact noCtor (by decide) (hnd.symm.trans heq)
  | Mul_other_n1_Some =>
    rename_i _ _ _ _ _ heq epa epb eac hne ebc hr hmul esc hh _
    cases nd with
    | mul a b =>
      obtain ⟨hndv, _, _⟩ := hnd
      rw [hndv] at heq; simp only [sysNodeE, Value.construct.injEq, List.cons.injEq, and_true, true_and] at heq
      obtain ⟨rfl, rfl⟩ := heq
      obtain ⟨rfl, -, hpa⟩ := prior_aff_refines hidx hdag.1 hlen hacc epa
      obtain ⟨rfl, -, hpb⟩ := prior_aff_refines hidx hdag.2 hlen hacc epb
      obtain ⟨rfl, hac, _⟩ := aff_as_const_refines hpa eac
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hac
      obtain ⟨rfl, rfl⟩ := hac
      have hca0 : (affAsConst (priorAff acc idx a)).fst ≠ 1 := fun e => hne (by simp [e, natV])
      obtain ⟨rfl, hbc, hcbC⟩ := aff_as_const_refines hpb ebc
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hbc
      obtain ⟨hcb1V, rfl⟩ := hbc
      have hcb1 : (affAsConst (priorAff acc idx b)).fst = 1 := affAsConst_fst_one hcb1V.symm
      cases hpa_eq : priorAff acc idx a with
      | none => rw [hpa_eq] at hpa; exact (ctor_ne (by decide) hpa).elim
      | some ca2 ta =>
        rw [hpa_eq] at hpa
        obtain ⟨tav, htav, hca2, hta, htaLen⟩ := hpa
        simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at htav
        obtain ⟨rfl, rfl⟩ := htav
        rw [natV_glMul'] at hmul; cases hmul
        obtain ⟨ext, hsc⟩ := aff_terms_scale_refines ta hcbC hta esc
        subst hr hh
        refine ⟨ext, ?_⟩
        rw [hpa_eq] at hca0; simp only [buildAffsStep, hpa_eq, hca0, beq_iff_eq, ↓reduceIte, hcb1]
        exact ⟨_, rfl, glMul_canon ca2 _, hsc, (affTermsScale_len_le ta _).trans htaLen⟩
    | _ =>
      exfalso; first | (obtain ⟨hndv, -⟩ := hnd; exact noCtor (by decide) (hndv.symm.trans heq))
                     | exact noCtor (by decide) (hnd.symm.trans heq)
  | Mul_other_n1_other =>
    rename_i _ _ _ _ _ heq epa epb eac hne ebc hnea hr hh _
    cases nd with
    | mul a b =>
      obtain ⟨hndv, _, _⟩ := hnd
      rw [hndv] at heq; simp only [sysNodeE, Value.construct.injEq, List.cons.injEq, and_true, true_and] at heq
      obtain ⟨rfl, rfl⟩ := heq
      obtain ⟨rfl, -, hpa⟩ := prior_aff_refines hidx hdag.1 hlen hacc epa
      obtain ⟨rfl, -, hpb⟩ := prior_aff_refines hidx hdag.2 hlen hacc epb
      obtain ⟨rfl, hac, _⟩ := aff_as_const_refines hpa eac
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hac
      obtain ⟨rfl, rfl⟩ := hac
      have hca0 : (affAsConst (priorAff acc idx a)).fst ≠ 1 := fun e => hne (by simp [e, natV])
      obtain ⟨rfl, hbc, _⟩ := aff_as_const_refines hpb ebc
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hbc
      obtain ⟨hcb1V, _⟩ := hbc
      have hcb1 : (affAsConst (priorAff acc idx b)).fst = 1 := affAsConst_fst_one hcb1V.symm
      cases hpa_eq : priorAff acc idx a with
      | none => subst hr hh; exact ⟨Heap.Extends.refl _, by simp [buildAffsStep, hca0, hcb1, hpa_eq]; rfl⟩
      | some ca2 ta =>
        rw [hpa_eq] at hpa; obtain ⟨tav, htav, -⟩ := hpa
        exact (hnea [natV ca2, tav] rfl htav).elim
    | _ =>
      exfalso; first | (obtain ⟨hndv, -⟩ := hnd; exact noCtor (by decide) (hndv.symm.trans heq))
                     | exact noCtor (by decide) (hnd.symm.trans heq)
  | Mul_other_other =>
    rename_i _ _ _ _ _ heq epa epb eac hne ebc hne2 hr hh _
    cases nd with
    | mul a b =>
      obtain ⟨hndv, _, _⟩ := hnd
      rw [hndv] at heq; simp only [sysNodeE, Value.construct.injEq, List.cons.injEq, and_true, true_and] at heq
      obtain ⟨rfl, rfl⟩ := heq
      obtain ⟨rfl, -, hpa⟩ := prior_aff_refines hidx hdag.1 hlen hacc epa
      obtain ⟨rfl, -, hpb⟩ := prior_aff_refines hidx hdag.2 hlen hacc epb
      obtain ⟨rfl, hac, _⟩ := aff_as_const_refines hpa eac
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hac
      obtain ⟨rfl, rfl⟩ := hac
      have hca0 : (affAsConst (priorAff acc idx a)).fst ≠ 1 := fun e => hne (by simp [e, natV])
      obtain ⟨rfl, hbc, _⟩ := aff_as_const_refines hpb ebc
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hbc
      obtain ⟨rfl, rfl⟩ := hbc
      have hcb0 : (affAsConst (priorAff acc idx b)).fst ≠ 1 := fun e => hne2 (by simp [e, natV])
      subst hr hh
      exact ⟨Heap.Extends.refl _, by simp [buildAffsStep, hca0, hcb0]; rfl⟩
    | _ =>
      exfalso; first | (obtain ⟨hndv, -⟩ := hnd; exact noCtor (by decide) (hndv.symm.trans heq))
                     | exact noCtor (by decide) (hnd.symm.trans heq)
  | other =>
    rename_i hnc hnv hnn hna hns hnm hr hh _
    cases nd with
    | const c => obtain ⟨hndv, -⟩ := hnd; exact (hnc [natV c] rfl hndv).elim
    | var s o c => obtain ⟨hndv, -⟩ := hnd; exact (hnv [natV s, natV o, natV c] rfl hndv).elim
    | neg a => obtain ⟨hndv, -⟩ := hnd; exact (hnn [natV a] rfl hndv).elim
    | add a b => obtain ⟨hndv, -⟩ := hnd; exact (hna [natV a, natV b] rfl hndv).elim
    | sub a b => obtain ⟨hndv, -⟩ := hnd; exact (hns [natV a, natV b] rfl hndv).elim
    | mul a b => obtain ⟨hndv, -⟩ := hnd; exact (hnm [natV a, natV b] rfl hndv).elim
    | pub _ | isFirstRow | isLastRow | isTransition =>
      subst hr hh; exact ⟨Heap.Extends.refl _, by simp [buildAffsStep]; rfl⟩

theorem buildAffs_len : ∀ (nodes : SysNodeList) (acc : OptAffList) (idx : Nat),
    (optAffsL (buildAffs nodes acc idx)).length = (optAffsL acc).length + (sysNodesL nodes).length
  | .nil, acc, _ => by simp [buildAffs, sysNodesL]
  | .cons _ rest, acc, idx => by
    simp only [buildAffs, sysNodesL, List.length_cons]
    rw [buildAffs_len rest _ (idx + 1)]
    simp only [optAffsL, List.length_cons]; omega

/-- **`StarkVerifier::build_affs(nodes, acc, idx)`** refines `buildAffs nodes acc idx` and
preserves the `OptAffList` representation. -/
theorem build_affs_refines (nodes : SysNodeList) : ∀ {acc : OptAffList} {idx : Nat}
    {nv accv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    idx + (sysNodesL nodes).length < 2 ^ 16 → (optAffsL acc).length = idx →
    RepSysNodes h nodes nv → (∀ nd ∈ sysNodesL nodes, NodeDagOk nd) →
    RepOptAffList h acc accv →
    ObsFn W "StarkVerifier::build_affs" [nv, accv, natV idx] h r h' cs →
    Heap.Extends h h' ∧ RepOptAffList h' (buildAffs nodes acc idx) r := by
  induction nodes with
  | nil =>
    intro acc idx nv accv r h h' cs _ _ hn _ hacc ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::build_affs».obs ob with
    | Nil => rename_i _ hr hh _; subst hr hh; exact ⟨Heap.Extends.refl _, hacc⟩
    | Cons => rename_i ld _ _ _ _ _; obtain ⟨_, _, he, -⟩ := sysNodeL_cons hn ld; cases he
  | cons nd rest ih =>
    intro acc idx nv accv r h h' cs hbound hlen hn hdag hacc ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::build_affs».obs ob with
    | Nil => rename_i ld _ _ _; cases sysNodeL_nil hn ld
    | Cons _ _ vCur m1 _ _ _ _ ld seg hm hadd rec _ =>
      obtain ⟨nd', rest', he, hnd, hrest⟩ := sysNodeL_cons hn ld
      cases he
      have hdag0 : NodeDagOk nd := hdag nd (by simp [sysNodesL])
      have hdagR : ∀ n ∈ sysNodesL rest, NodeDagOk n := fun n hm => hdag n (by simp [sysNodesL, hm])
      have hidx : idx < 2 ^ 16 := by simp [sysNodesL] at hbound; omega
      obtain ⟨ext1, hcur⟩ := build_affs_seg_refines hidx hlen hnd hdag0 hacc seg
      subst hm
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl] at hadd
      obtain rfl := byte_add_natV hadd
      have ext2 := Heap.Extends.snoc m1 (.construct «Lists::Node<StarkVerifier::OptAff>» "Cons" [vCur, accv])
      have hacc1 : RepOptAffList _ (.cons (buildAffsStep acc idx nd) acc) _ :=
        repList_store_cons repOptAff_mono hcur (repOptAffList_mono ext1 hacc)
      rw [buildAffs_cons_eq]
      obtain ⟨ext3, hres⟩ := ih (by simp [sysNodesL] at hbound; omega)
        (by simp [optAffsL, hlen]) (repSysNodes_mono (ext1.trans ext2) hrest) hdagR hacc1 rec
      exact ⟨(ext1.trans ext2).trans ext3, hres⟩

end Refine.StarkVerifier

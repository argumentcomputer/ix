import IxCCAiur.Compression.Refine.SysDes.Circuit
import IxCCAiur.Compression.Refine.SysDes.VkHash
import IxCCAiur.Compression.Refine.SysDes.VkSize
import IxCCAiur.Compression.Refine.StarkVerifier.OodQd

set_option linter.unusedTactic false

/-! # The verifying key (`Refine.SysDes.System`)

* `read_sys_params_step`: `SystemDeserialize::read_sys_params` reads the seven FRI/STARK
  parameters and the required stage-1 pinning flag with their transcript limbs, as in the
  mirror's `readSysParams`.
* `concat_u64_obs`: `Lists::concat` of two word lists is their concatenation.
* `read_system_obs_admissible` / `read_system_obs`: `SystemDeserialize::read_system` reads the
  key (`readSystemOpen`) and enforces Vector A/D/E admission (`ReadSystemAdmissible`).
* `SystemDeserialize.read_system_refines_admissible` / `read_system_refines`: the same on
  `RepBytes`, in the form of the aggregation slice: when the deployed rest stream is empty,
  `readSystem` (and `readSystemStrict`) accepts, `ReadSystemAdmissible` holds, and the result
  represents the key. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.SysDes

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire WireBridge
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open MultiStarkSource.Aggregate.Leaf (byteV Stream)
open Aiur.Library.List (RepList repList_heapMono₂)
open MultiStarkSource.Aggregate.Obs.Names («Lists::Node<[Field; 8]>»)
open Refine.StarkVerifier (u64Nat u64Ok_ofNat u64Nat_ofNat)

/-- The transcript limb `1`. -/
def limbOne : U64Bytes := { b0 := 1, b1 := 0, b2 := 0, b3 := 0, b4 := 0, b5 := 0, b6 := 0, b7 := 0 }

theorem u64V_small (n : Nat) :
    u64V ({ b0 := n, b1 := 0, b2 := 0, b3 := 0, b4 := 0, b5 := 0, b6 := 0, b7 := 0 } : U64Bytes) =
      (.tuple [.field (n : F), .field 0, .field 0, .field 0, .field 0, .field 0, .field 0,
        .field 0] : SourceValue F) := by
  simp [u64V, natV]

theorem u64Ok_small {n : Nat} (hn : n < 256) :
    U64Ok ({ b0 := n, b1 := 0, b2 := 0, b3 := 0, b4 := 0, b5 := 0, b6 := 0, b7 := 0 } : U64Bytes) := by
  simp only [U64Ok]; omega

/-- **`read_sys_params(s)`** reads the parameters and their transcript limbs: the mirror's
`readSysParams`. -/
theorem read_sys_params_step_pinned {l : List UInt8} {s pv lv s' : SourceValue F} {h m : Heap F}
    {cs : List (Call F)} (hs : Stream h l s)
    (ev : ObsFn W "SystemDeserialize::read_sys_params" [s] h (.tuple [pv, lv, s']) m cs) :
    Heap.Extends h m ∧ ∃ p lim l',
      readSysParams (ofBytes l) = { ok := 1, val := p, limbs := lim, rest := ofBytes l' } ∧
      p.pinning = 1 ∧ RepSysParams m p pv ∧ RepU64List m lim lv ∧ Stream m l' s' := by
  obtain ⟨m0, _, p0, l0v, j0, m1, _, p1, l1v, j1, m2, _, p2, l2v, j2, m3, _, p3, l3v, j3, m4, _,
    p4, l4v, j4, m5, _, p5, l5v, j5, m6, _, p6, l6v, j6, m7, _, j7, m8, md, mA, mB, mC,
    mD, mE, mF, mG, h1, h2, h3, h4, h5, h6, h7, h8, hcons, hnil, h10, h11, h12, h13, h14, h15,
    h16, h17, h18, _⟩ := MultiStarkSource.Aggregate.Obs.«SystemDeserialize::read_sys_params».obs ev
  obtain ⟨rfl, a0, a1, k0, rfl, rfl, rfl, q0⟩ := vk_u16_limb_step hs h1
  obtain ⟨rfl, b0, b1, k1, rfl, rfl, rfl, q1⟩ := vk_u16_limb_step q0 h2
  obtain ⟨rfl, c0, c1, k2, rfl, rfl, rfl, q2⟩ := vk_u16_limb_step q1 h3
  obtain ⟨rfl, d0, d1, k3, rfl, rfl, rfl, q3⟩ := vk_u16_limb_step q2 h4
  obtain ⟨rfl, e0, e1, k4, rfl, rfl, rfl, q4⟩ := vk_u16_limb_step q3 h5
  obtain ⟨rfl, f0, f1, k5, rfl, rfl, rfl, q5⟩ := vk_u16_limb_step q4 h6
  obtain ⟨rfl, g0, g1, k6, rfl, rfl, rfl, q6⟩ := vk_u16_limb_step q5 h7
  obtain ⟨rfl, i0, i1, k7, rfl, hp1, q7⟩ := vk_u16_step q6 h8
  have hp : u16 i0 i1 = 1 :=
    natCast_inj (canonU16 i0 i1) (canon_of_lt32 (by omega)) (by simpa using (Value.field.inj hp1).symm)
  have hpin : Heap.Extends m7 m8 ∧ RepU64List m8 (pinningSeedLimbs (u16 i0 i1))
      (.ptr (.enum «Lists::Node<[Field; 8]>») md.length) := by
    rw [hp]
    subst hcons hnil
    refine ⟨(Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _), ?_⟩
    unfold RepU64List
    rw [u64NodeEnum_eq]
    simp only [pinningSeedLimbs, beq_self_eq_true, ↓reduceIte, U64List.toL]
    refine repList_cons_snoc repU64_mono (x := limbOne) ⟨?_, u64Ok_small (by omega)⟩
      (repList_nil_snoc _ _ _)
    simp [limbOne, u64V, natV]
  obtain ⟨extp, hrp⟩ := hpin
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at h10
  obtain ⟨rfl, rfl, rfl⟩ := h10
  subst h18
  subst h11
  subst h12
  subst h13
  subst h14
  subst h15
  subst h16
  subst h17
  refine ⟨extp.trans ⟨_, by simp only [List.append_assoc]; try rfl⟩, SysParams.mk (u16 a0 a1) (u16 b0 b1) (u16 c0 c1) (u16 d0 d1) (u16 e0 e1)
      (u16 f0 f1) (u16 g0 g1) (u16 i0 i1),
    .cons (limb16 a0 a1) (.cons (limb16 b0 b1) (.cons (limb16 c0 c1) (.cons (limb16 d0 d1)
      (.cons (limb16 e0 e1) (.cons (limb16 f0 f1) (.cons (limb16 g0 g1)
        (pinningSeedLimbs (u16 i0 i1)))))))), k7, ?_, hp, ⟨?_, ?_⟩, ?_, stream_mono (extp.trans ⟨_, by simp only [List.append_assoc]; try rfl⟩) q7⟩
  · simp only [readSysParams, readU16Limb_bytes, readU16LE_bytes, hp]
    simp
  · simp [sysParamsV, natV, hp]
  · exact ⟨canonU16 a0 a1, canonU16 b0 b1, canonU16 c0 c1, canonU16 d0 d1, canonU16 e0 e1,
      canonU16 f0 f1, canonU16 g0 g1, canon_of_lt32 (show u16 i0 i1 < 4294967296 by omega)⟩
  · unfold RepU64List at hrp ⊢
    rw [u64NodeEnum_eq] at hrp ⊢
    simp only [U64List.toL]
    have r6 := repList_cons_snoc repU64_mono (x := limb16 g0 g1) ⟨rfl, u64Ok_limb16 g0 g1⟩ hrp
    have r5 := repList_cons_snoc repU64_mono (x := limb16 f0 f1) ⟨rfl, u64Ok_limb16 f0 f1⟩ r6
    have r4 := repList_cons_snoc repU64_mono (x := limb16 e0 e1) ⟨rfl, u64Ok_limb16 e0 e1⟩ r5
    have r3 := repList_cons_snoc repU64_mono (x := limb16 d0 d1) ⟨rfl, u64Ok_limb16 d0 d1⟩ r4
    have r2 := repList_cons_snoc repU64_mono (x := limb16 c0 c1) ⟨rfl, u64Ok_limb16 c0 c1⟩ r3
    have r1 := repList_cons_snoc repU64_mono (x := limb16 b0 b1) ⟨rfl, u64Ok_limb16 b0 b1⟩ r2
    exact repList_cons_snoc repU64_mono (x := limb16 a0 a1) ⟨rfl, u64Ok_limb16 a0 a1⟩ r1

theorem read_sys_params_step {l : List UInt8} {s pv lv s' : SourceValue F} {h m : Heap F}
    {cs : List (Call F)} (hs : Stream h l s)
    (ev : ObsFn W "SystemDeserialize::read_sys_params" [s] h (.tuple [pv, lv, s']) m cs) :
    Heap.Extends h m ∧ ∃ p lim l',
      readSysParams (ofBytes l) = { ok := 1, val := p, limbs := lim, rest := ofBytes l' } ∧
      RepSysParams m p pv ∧ RepU64List m lim lv ∧ Stream m l' s' := by
  obtain ⟨ext, p, lim, l', parsed, _, params, limbs, rest⟩ := read_sys_params_step_pinned hs ev
  exact ⟨ext, p, lim, l', parsed, params, limbs, rest⟩

/-! ## Concatenation of word lists -/

/-- The name of `Lists::concat` at `UInt64::U64`. -/
theorem concat_name :
    MultiStarkSource.Aggregate.Obs.Names.«Lists::concat<[Field; 8]>» =
      ({ name := "Lists::concat", types := [.array .field 8] } : Aiur.Generic.Instance).symbol := by
  decide +kernel

theorem node_name :
    ({ name := "Lists::Node", types := [.array .field 8] } : Aiur.Generic.Instance).symbol =
      «Lists::Node<[Field; 8]>» := by
  decide +kernel

/-- **`Lists::concat(a, b)`** of two word lists holding `xs` and `ys` holds `xs ++ ys`. -/
theorem concat_u64_obs : ∀ (xs : List U64Bytes) {ys : List U64Bytes} {a b r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)},
    RepList «Lists::Node<[Field; 8]>» RepU64 h xs a →
    RepList «Lists::Node<[Field; 8]>» RepU64 h ys b →
    ObsFn W MultiStarkSource.Aggregate.Obs.Names.«Lists::concat<[Field; 8]>» [a, b] h r h' cs →
    Heap.Extends h h' ∧ RepList «Lists::Node<[Field; 8]>» RepU64 h' (xs ++ ys) r := by
  intro xs
  induction xs with
  | nil =>
    intro ys a b r h h' cs ha hb ev
    rw [concat_name] at ev
    rcases MultiStarkSource.Aggregate.Obs.«Lists::concat».obs ev with
      ⟨hl, hr, hh, _⟩ | ⟨xv, xrest, vp, m, _, hl, _, _, _, _⟩
    · subst hr hh
      exact ⟨Heap.Extends.refl _, hb⟩
    · rw [node_name] at hl
      rcases repList_load ha hl with ⟨_, he⟩ | ⟨_, _, _, _, hx, _⟩
      · injection he with _ hc
        exact absurd hc (by decide)
      · simp at hx
  | cons x xs ih =>
    intro ys a b r h h' cs ha hb ev
    rw [concat_name] at ev
    rcases MultiStarkSource.Aggregate.Obs.«Lists::concat».obs ev with
      ⟨hl, _, _, _⟩ | ⟨xv, xrest, vp, m, _, hl, hr, hh, erec, _⟩
    · rw [node_name] at hl
      rcases repList_load ha hl with ⟨hx, _⟩ | ⟨_, _, _, _, _, he, _⟩
      · simp at hx
      · injection he with _ hc
        exact absurd hc (by decide)
    · rw [node_name] at hl hr hh
      rcases repList_load ha hl with ⟨hx, _⟩ | ⟨x', xs', hv, q, hx, he, hrx, hq⟩
      · simp at hx
      simp only [List.cons.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      injection he with _ _ hargs
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl⟩ := hargs
      rw [← concat_name] at erec
      obtain ⟨ext, hrep⟩ := ih hq hb erec
      subst hr hh
      exact ⟨ext.trans (Heap.Extends.snoc _ _),
        repList_cons_snoc repU64_mono (repU64_mono ext hrx) hrep⟩

/-! ## The key -/

theorem u64ListAppend_toL : ∀ (a b : U64List), (u64ListAppend a b).toL = a.toL ++ b.toL
  | .nil, b => by simp [u64ListAppend, U64List.toL]
  | .cons x a, b => by simp [u64ListAppend, U64List.toL, u64ListAppend_toL a b]

/-- A word whose first byte is `x` and the others zero. -/
abbrev lit8 (x : F) : SourceValue F :=
  .tuple [.field x, .field 0, .field 0, .field 0, .field 0, .field 0, .field 0, .field 0]

/-- A small word as a list element. -/
theorem repU64_small {h : Heap F} (n : Nat) (hn : n < 256) {v : SourceValue F}
    (hv : v = u64V { b0 := n, b1 := 0, b2 := 0, b3 := 0, b4 := 0, b5 := 0, b6 := 0, b7 := 0 }) :
    RepU64 h { b0 := n, b1 := 0, b2 := 0, b3 := 0, b4 := 0, b5 := 0, b6 := 0, b7 := 0 } v :=
  ⟨hv, u64Ok_small hn⟩

theorem rankedCount_le : ∀ is : OptIdxList, rankedCount is ≤ is.toL.length
  | .nil => by simp [rankedCount]
  | .cons .noIdx is => by
    have := rankedCount_le is; simp only [rankedCount, OptIdxList.toL, List.length_cons]; omega
  | .cons (.someIdx _) is => by
    have := rankedCount_le is; simp only [rankedCount, OptIdxList.toL, List.length_cons]; omega

theorem readOptIdxN_len (s : ByteList) (hc : Nat) : ∀ (n cnt : Nat),
    (readOptIdxN s hc n cnt).ok = 1 → (readOptIdxN s hc n cnt).val.toL.length = n
  | 0, _, _ => by simp [readOptIdxN, OptIdxList.toL]
  | n + 1, cnt, hok => by
    simp only [readOptIdxN] at hok ⊢
    split at hok
    · simp at hok
    · split at hok
      · have := readOptIdxN_len _ hc n cnt hok
        simp_all [OptIdxList.toL]
      · split at hok
        · have := readOptIdxN_len _ hc n (cnt + 1) hok
          simp_all [OptIdxList.toL]
        · simp at hok

theorem readSysCircuitsN_len : ∀ (n : Nat) (s : ByteList),
    (readSysCircuitsN s n).ok = 1 → (readSysCircuitsN s n).val.toL.length = n
  | 0, _, _ => by simp [readSysCircuitsN, SysCircuitList.toL]
  | n + 1, s, hok => by
    simp only [readSysCircuitsN] at hok ⊢
    split at hok
    · simp at hok
    · rename_i hne0
      simp only [hne0, Bool.false_eq_true, ↓reduceIte, SysCircuitList.toL, List.length_cons]
      have := readSysCircuitsN_len n _ hok
      omega

/-- Whether the key has a preprocessed commitment. -/
def hasCommitOf : OptCommit → Nat
  | .noCommit => 0
  | .someCommit _ => 1

/-- **`SystemDeserialize::assert_circuits_qd_ok`** refines `StarkWire.assertCircuitsQdOk`. -/
private theorem assert_circuits_qd_ok_obs : ∀ (cs : SysCircuitList) {maxQd : Nat}
    {cp r : SourceValue F} {h h' : Heap F} {calls : List (Call F)},
    maxQd < 2 ^ 31 → RepSysCircuitList h cs cp →
    ObsFn W "SystemDeserialize::assert_circuits_qd_ok" [cp, natV maxQd] h r h' calls →
    h' = h ∧ r = .field 1 ∧ assertCircuitsQdOk cs maxQd = 1 := by
  intro cs
  induction cs with
  | nil =>
    intro maxQd cp r h h' calls _ hc ob
    unfold RepSysCircuitList at hc; rw [sysCircuitNodeEnum_eq] at hc
    rcases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::assert_circuits_qd_ok».obs ob with
      ⟨_, hr, hh, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ld, _⟩
    · exact ⟨hh, hr, rfl⟩
    · obtain ⟨_, _, eq, _, _⟩ := StarkVerifier.repList_cons_inv hc ld; cases eq
  | cons c rest ih =>
    intro maxQd cp r h h' calls hmax hc ob
    unfold RepSysCircuitList at hc; rw [sysCircuitNodeEnum_eq] at hc
    rcases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::assert_circuits_qd_ok».obs ob with
      ⟨ld, _, _, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ld, eqd, hadd, hlt, hlt1, erec, _⟩
    · cases StarkVerifier.repList_nil_inv hc ld
    · obtain ⟨hcc, hrest⟩ := VkDigest.repConsParts hc ld
      obtain ⟨_, _, _, hmk, -, -, -, -, hmdC, -⟩ := hcc
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hmk
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hmk
      obtain ⟨rfl, rfl⟩ := StarkVerifier.quotient_degree_of_refines hmdC eqd.erase
      rw [← sysQuotientDegreeOf_eq] at hlt
      have hqdLe : sysQuotientDegreeOf c.maxDegree ≤ 32 := by
        unfold sysQuotientDegreeOf; split_ifs <;> omega
      obtain rfl := natV_add_one hadd
      obtain ⟨hltQd, rfl⟩ := lessThanFields_one (canon_of_lt32 (by omega))
        (canon_of_lt32 (by omega)) hlt hlt1
      rw [← sysCircuitNodeEnum_eq] at hrest
      obtain ⟨rfl, hr, hok⟩ := ih hmax hrest erec
      refine ⟨rfl, hr, ?_⟩
      unfold assertCircuitsQdOk
      simp [show sysQuotientDegreeOf c.maxDegree ≤ maxQd by omega, hok]

/-- Vector A/D/E key-admission invariants established by `SystemDeserialize::read_system` on top
of `readSystemOpen`. -/
def ReadSystemAdmissible (key : SysKey) : Prop :=
  1 ≤ key.params.logBlowup ∧ key.params.logBlowup ≤ 4 ∧
  circuitsPlainBoundsOk key.circuits = true ∧
  (∀ c ∈ key.circuits.toL, c.prepHeight ≤ 2 ^ (32 - key.params.logBlowup)) ∧
  circuitsMaxZetaBound key.circuits (2 ^ (32 - key.params.logBlowup)) < 2 ^ 64 ∧
  PinningBudgetOk
    (circuitsMaxZetaBound key.circuits (2 ^ (32 - key.params.logBlowup)))
    key.circuits.toL.length
    (circuitsMaxCb key.circuits)
    (circuitsMaxLen key.circuits)
    5

/-- **`read_system(s)`** reads the verifying key (`readSystemOpen`) and establishes Vector A/D/E
admission (`ReadSystemAdmissible`). -/
theorem read_system_obs_admissible {l : List UInt8} {s r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hs : Stream h l s)
    (ev : ObsFn W "SystemDeserialize::read_system" [s] h r h' cs) :
    Heap.Extends h h' ∧ ∃ key l' sysV q,
      readSystemOpen (ofBytes l) = { ok := 1, val := key, rest := ofBytes l' } ∧
      ReadSystemAdmissible key ∧
      r = .tuple [sysV, q] ∧ RepSys h' key sysV ∧ Stream h' l' q := by
  cases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::read_system».obs ev with
  | run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ m_azlr _ _ _ v_wgcj m_cryb _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      h1 h2 h3 h4 h5 h6 h7 h8 hlb1 hlb1_eq hlb2 hlb2_eq hsub32 hp2max h9 h10
      hDigest hp2 hqd hqd_eq hpinBud hpinBud_eq
      h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28
      h29 h30 h31 h32 h33 h34 h35 _ =>
  -- the header
  obtain ⟨rfl, p0, p1, l1, rfl, rfl, q1⟩ := vk_u16_step hs h1
  have hp7 : u16 p0 p1 = 7 :=
    natCast_inj (canonU16 p0 p1) (canon_of_lt32 (by omega)) (by simpa using Value.field.inj h2)
  obtain ⟨rfl, e0, e1, l2, rfl, rfl, q2⟩ := vk_u16_step q1 h3
  have he3 : u16 e0 e1 = 3 :=
    natCast_inj (canonU16 e0 e1) (canon_of_lt32 (by omega)) (by simpa using Value.field.inj h4)
  obtain ⟨rfl, f0, f1, l3, rfl, rfl, q3⟩ := vk_u16_step q2 h5
  have hf1 : u16 f0 f1 = 1 :=
    natCast_inj (canonU16 f0 f1) (canon_of_lt32 (by omega)) (by simpa using Value.field.inj h6)
  obtain ⟨rfl, d, l4, hmd, rfl, hdok, q4⟩ := vk_digest_step q3 h7
  obtain ⟨extp, prm, lim, l5, hmp, hpin, ⟨hparEq, hpc⟩, hrlim, q5⟩ := read_sys_params_step_pinned q4 h8
  simp only [sysParamsV, Value.construct.injEq, List.cons.injEq, true_and, and_true] at hparEq
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hparEq
  -- blowup range (`1 ≤ logBlowup ≤ 4`) and max preprocessed height `2^(32 - logBlowup)`
  rw [field_zero_natV] at hlb1
  obtain ⟨hlbPos, rfl⟩ := lessThanFields_one (canon_of_lt32 (by omega)) hpc.1 hlb1 hlb1_eq
  rw [show (Value.field 5 : SourceValue F) = natV 5 by simp [natV]] at hlb2
  obtain ⟨hlbLt5, rfl⟩ := lessThanFields_one hpc.1 (canon_of_lt32 (by omega)) hlb2 hlb2_eq
  obtain rfl := VkDigest.subNat (a := 32) (b := prm.logBlowup) (by omega) (by simpa [natV] using hsub32)
  obtain ⟨rfl, rfl⟩ := StarkVerifier.pow2_refines_b (32 - prm.logBlowup) (canon_of_lt32 (by omega)) hp2max
  rw [StarkVerifier.pow2NatExact_eq] at h10
  have hmaxH1 : 1 ≤ 2 ^ (32 - prm.logBlowup) := Nat.one_le_two_pow
  have hmaxH32 : 2 ^ (32 - prm.logBlowup) + 1 < 2 ^ 32 := by
    have hle : 2 ^ (32 - prm.logBlowup) ≤ 2 ^ 31 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  obtain ⟨rfl, n0, n1, l6, rfl, rfl, rfl, q6⟩ := vk_u16_limb_step q5 h9
  -- circuits, VK digest, quotient-degree check, and Vector E pinning budget (`L = 5`)
  obtain ⟨parsedExt, cl, clim, l7, cv, lv, q7', material, mp, hmc, hplOk, hphOk, hzbLt, hcbLt,
    hlenLt, hrc, rc, rl, qs, rm⟩ :=
    read_sys_circuits_n_obs (u16 n0 n1) (canonU16 n0 n1) hmaxH1 hmaxH32 q6 h10
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrc
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hrc
  have hclLen : cl.toL.length = u16 n0 n1 := by
    have := readSysCircuitsN_len (u16 n0 n1) (ofBytes l6) (by rw [hmc])
    rw [hmc] at this; exact this
  have fits := readSysCircuitsN_hash_input_size (ofBytes l6) (u16_lt n0 n1)
  rw [hmc] at fits
  obtain ⟨checkedExt, digestOk⟩ := VkDigest.assert_digest_refines hdok (canonU16 n0 n1) rm fits hDigest
  obtain ⟨rfl, rfl⟩ := StarkVerifier.pow2_refines_b prm.logBlowup hpc.1 hp2
  have hpowEq : CompressWrapPure.pow2NatExact prm.logBlowup = pow2Lb prm.logBlowup := by
    have h14 : 1 ≤ prm.logBlowup ∧ prm.logBlowup ≤ 4 := ⟨by omega, by omega⟩
    interval_cases prm.logBlowup <;> decide
  have hpowLe : pow2Lb prm.logBlowup < 2 ^ 31 := by
    unfold pow2Lb; split_ifs <;> omega
  rw [hpowEq] at hqd
  obtain ⟨rfl, _, hqdOk⟩ := assert_circuits_qd_ok_obs cl hpowLe (repSysCircuitList_mono checkedExt rc) hqd
  rw [show (Value.field 5 : SourceValue F) = natV 5 by simp [natV]] at hpinBud
  obtain ⟨rfl, _, hpinOk⟩ := assert_pinning_budget_obs (u64Ok_ofNat _) (canonU16 n0 n1)
    (canon_of_lt32 hcbLt) (canon_of_lt32 hlenLt) (canon_of_lt32 (by omega)) hpinBud
  rw [u64Nat_ofNat hzbLt, ← hclLen] at hpinOk
  -- commitment, indices and the trailer
  have extc := parsedExt.trans checkedExt
  have hrepc := repSysCircuitList_mono checkedExt rc
  have hrepcl := repU64List_mono checkedExt rl
  obtain ⟨exto, oc, l8, hmo, hrepo, q8⟩ := read_opt_commit_step (stream_mono checkedExt qs) h11
  have hseg : v_wgcj = natV (hasCommitOf oc) ∧ m_cryb = m_azlr := by
    rcases h12 with ⟨hc0, hv, hh0, _⟩ | ⟨xc, _, hc1, hv, hh1, _⟩
    · cases oc with
      | noCommit => exact ⟨by rw [hv]; simp [hasCommitOf, natV], hh0⟩
      | someCommit c =>
        obtain ⟨a, ha, _⟩ := hrepo
        rw [ha] at hc0
        injection hc0 with _ hcon
        exact absurd hcon (by decide)
    · cases oc with
      | noCommit =>
        rw [hrepo] at hc1
        injection hc1 with _ hcon
        exact absurd hcon (by decide)
      | someCommit c => exact ⟨by rw [hv]; simp [hasCommitOf, natV], hh1⟩
  obtain ⟨rfl, rfl⟩ := hseg
  rw [field_zero_natV] at h13
  have hhc : hasCommitOf oc ≤ 1 := by cases oc <;> simp [hasCommitOf]
  obtain ⟨exti, is, l9, iv, q9', hmi, hri, hrepi, q9⟩ :=
    read_opt_idx_n_obs (u16 n0 n1) (cnt := 0) (by simpa using canonU16 n0 n1) hhc q8 h13
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hri
  obtain ⟨rfl, rfl⟩ := hri
  obtain ⟨htr, rfl, rfl⟩ := trailer_ranked_obs cl (repSysCircuitList_mono (exto.trans exti) hrepc)
    hrepi h14
  have hrcc : Canon (rankedCount is) := by
    have h1 := rankedCount_le is
    have h2 := readOptIdxN_len (ofBytes l8) (hasCommitOf oc) (u16 n0 n1) 0 (by rw [hmi])
    rw [hmi] at h2
    have := u16_lt n0 n1
    exact canon_of_lt32 (by simp only at h2; omega)
  obtain ⟨hz1, _, rfl⟩ := isZero_natV hrcc h15
  have htrail : trailerOk oc cl is = 1 := by
    cases oc with
    | noCommit => simpa [trailerOk] using htr
    | someCommit c =>
      have hrc0 : rankedCount is ≠ 0 := by
        intro e
        have hy := hz1.mpr e
        subst hy
        simp only [hasCommitOf, natV, mul_field, Except.ok.injEq] at h16
        rw [← h16] at h17
        simp at h17
      simp [trailerOk, hrc0, htr]
  -- the transcript limbs
  obtain rfl := (Except.ok.inj h25).symm
  obtain rfl := (Except.ok.inj h27).symm
  obtain rfl := (Except.ok.inj h29).symm
  obtain rfl := (Except.ok.inj h31).symm
  subst h18 h19 h20 h21 h22 h23 h24 h26 h28 h30 h32 h33 h35
  have extk := extc.trans (exto.trans exti)
  obtain ⟨dk0, dk1, dk2, dk3⟩ := hdok
  unfold RepU64List at hrlim hrepcl
  rw [u64NodeEnum_eq] at hrlim hrepcl
  have R1 := repList_cons_snoc repU64_mono (repU64_small 1 (v := lit8 1) (by omega) (by simp [lit8, u64V, natV]))
    (repList_heapMono₂ _ repU64_mono extk hrlim)
  have R0 := repList_cons_snoc repU64_mono (repU64_small 0 (v := lit8 0) (by omega) (by simp [lit8, u64V, natV])) R1
  have R2 := repList_cons_snoc repU64_mono (repU64_small 2 (v := lit8 2) (by omega) (by simp [lit8, u64V, natV])) R0
  have R3 := repList_cons_snoc repU64_mono (repU64_small 3 (v := lit8 3) (by omega) (by simp [lit8, u64V, natV])) R2
  obtain ⟨extt, hcat⟩ := concat_u64_obs _
    (repList_heapMono₂ _ repU64_mono ⟨_, by simp only [List.append_assoc]; try rfl⟩ R3)
    (repList_cons_snoc repU64_mono
      (repU64_small 3 (v := lit8 3) (by omega) (by simp [lit8, u64V, natV]))
    (repList_cons_snoc repU64_mono
      (repU64_small 2 (v := lit8 2) (by omega) (by simp [lit8, u64V, natV]))
    (repList_cons_snoc repU64_mono (x := d.d0) ⟨rfl, dk0⟩
    (repList_cons_snoc repU64_mono (x := d.d1) ⟨rfl, dk1⟩
    (repList_cons_snoc repU64_mono (x := d.d2) ⟨rfl, dk2⟩
    (repList_cons_snoc repU64_mono (x := d.d3) ⟨rfl, dk3⟩
    (repList_cons_snoc repU64_mono (x := limb16 n0 n1) ⟨rfl, u64Ok_limb16 n0 n1⟩
      (repList_heapMono₂ _ repU64_mono
        (exto.trans (exti.trans ⟨_, by simp only [List.append_assoc]; try rfl⟩)) hrepcl))))))))
    h34
  refine ⟨extp.trans (extk.trans (Heap.Extends.trans ⟨_, by simp only [List.append_assoc]; try rfl⟩ extt)),
    { params := prm,
      transcriptLimbs := u64ListAppend
        (.cons { b0 := 3, b1 := 0, b2 := 0, b3 := 0, b4 := 0, b5 := 0, b6 := 0, b7 := 0 }
          (.cons { b0 := 2, b1 := 0, b2 := 0, b3 := 0, b4 := 0, b5 := 0, b6 := 0, b7 := 0 }
            (.cons u64Zero (.cons limbOne lim))))
        (.cons { b0 := 3, b1 := 0, b2 := 0, b3 := 0, b4 := 0, b5 := 0, b6 := 0, b7 := 0 }
          (.cons { b0 := 2, b1 := 0, b2 := 0, b3 := 0, b4 := 0, b5 := 0, b6 := 0, b7 := 0 }
            (.cons d.d0 (.cons d.d1 (.cons d.d2 (.cons d.d3 (.cons (limb16 n0 n1) clim))))))),
      circuits := cl, prepCommit := oc, prepIndices := is },
    l9, _, _, ?_, ⟨by dsimp; omega, by dsimp; omega, hplOk, hphOk, hzbLt, hpinOk⟩, rfl, ?_,
    stream_mono (Heap.Extends.trans ⟨_, by simp only [List.append_assoc]; try rfl⟩ extt) q9⟩
  · have hlb1' : ¬ prm.logBlowup < 1 := by omega
    have hlb4' : ¬ 4 < prm.logBlowup := by omega
    cases oc <;> simp only [hasCommitOf] at hmi <;>
      simp [readSystemOpen, readU16LE_bytes, hp7, he3, hf1, hmd, hmp, hpin, hlb1', hlb4', hqdOk,
        readU16Limb_bytes, hmc, hmo, hmi, htrail, digestOk, limbOne, u64Zero]
  · refine ⟨_, _, _, _, rfl, hpc, ?_,
      repSysCircuitList_mono ((exto.trans exti).trans
        (Heap.Extends.trans ⟨_, by simp only [List.append_assoc]; try rfl⟩ extt)) hrepc,
      repOptCommit_mono (exti.trans (Heap.Extends.trans ⟨_, by simp only [List.append_assoc]; try rfl⟩ extt)) hrepo,
      repOptIdxList_mono (Heap.Extends.trans ⟨_, by simp only [List.append_assoc]; try rfl⟩ extt) hrepi⟩
    unfold RepU64List
    rw [u64NodeEnum_eq, u64ListAppend_toL]
    simpa [U64List.toL, limbOne, u64Zero] using hcat

/-- **`read_system(s)`** reads the verifying key: the mirror's `readSystemOpen`. -/
theorem read_system_obs {l : List UInt8} {s r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hs : Stream h l s)
    (ev : ObsFn W "SystemDeserialize::read_system" [s] h r h' cs) :
    Heap.Extends h h' ∧ ∃ key l' sysV q,
      readSystemOpen (ofBytes l) = { ok := 1, val := key, rest := ofBytes l' } ∧
      r = .tuple [sysV, q] ∧ RepSys h' key sysV ∧ Stream h' l' q := by
  obtain ⟨ext, key, l', sysV, q, hmir, _, hr, hrep, hq⟩ := read_system_obs_admissible hs ev
  exact ⟨ext, key, l', sysV, q, hmir, hr, hrep, hq⟩

end Refine.SysDes

namespace Refine.SystemDeserialize

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire WireBridge
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open Refine.SysDes

/-- **`SystemDeserialize::read_system` refines `readSystemOpen` with Vector A/D/E admissibility**. -/
theorem read_system_refines_open_admissible {kb : ByteList} {s r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "SystemDeserialize::read_system" [s] h r h') (hkb : RepBytes h kb s) :
    Heap.Extends h h' ∧ (readSystemOpen kb).ok = 1 ∧
      ReadSystemAdmissible (readSystemOpen kb).val ∧ ∃ sysV restV,
      r = .tuple [sysV, restV] ∧ RepSys h' (readSystemOpen kb).val sysV ∧
      RepBytes h' (readSystemOpen kb).rest restV := by
  obtain ⟨l, rfl, hs⟩ := hkb
  obtain ⟨cs, ob⟩ := ev.observe
  obtain ⟨ext, key, l', sysV, q, hmir, hadm, hr, hrep, hq⟩ := read_system_obs_admissible hs ob
  rw [hmir]
  exact ⟨ext, rfl, hadm, sysV, q, hr, hrep, l', rfl, hq⟩

/-- **`SystemDeserialize::read_system` refines `readSystemOpen`**: the key and the bytes after
it. -/
theorem read_system_refines_open {kb : ByteList} {s r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "SystemDeserialize::read_system" [s] h r h') (hkb : RepBytes h kb s) :
    Heap.Extends h h' ∧ (readSystemOpen kb).ok = 1 ∧ ∃ sysV restV,
      r = .tuple [sysV, restV] ∧ RepSys h' (readSystemOpen kb).val sysV ∧
      RepBytes h' (readSystemOpen kb).rest restV := by
  obtain ⟨ext, hok, _, sysV, restV, hr, hrep, hrest⟩ := read_system_refines_open_admissible ev hkb
  exact ⟨ext, hok, sysV, restV, hr, hrep, hrest⟩

/-- **`SystemDeserialize::read_system` refines `readSystem` and `readSystemStrict` with Vector
A/D/E admissibility**. -/
theorem read_system_refines_admissible {kb : ByteList} {s r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "SystemDeserialize::read_system" [s] h r h') (hkb : RepBytes h kb s) :
    Heap.Extends h h' ∧ ∃ sysV restV rb, r = .tuple [sysV, restV] ∧ RepBytes h' rb restV ∧
      (rb = .nil → (readSystem kb).ok = 1 ∧ (readSystemStrict kb).ok = 1 ∧
        ReadSystemAdmissible (readSystem kb).val ∧ RepSys h' (readSystem kb).val sysV) := by
  obtain ⟨ext, hok, hadm, sysV, restV, hr, hrep, hrest⟩ := read_system_refines_open_admissible ev hkb
  refine ⟨ext, sysV, restV, (readSystemOpen kb).rest, hr, hrest, fun hnil => ?_⟩
  have hsys := readSystem_eq_open kb hok hnil
  rw [hsys]
  have hpl : circuitsPlainBoundsOk (readSystemOpen kb).val.circuits = true := hadm.2.2.1
  refine ⟨hok, ?_, hadm, hrep⟩
  simp [readSystemStrict, hsys, hok, hpl]

/-- **`SystemDeserialize::read_system` refines `readSystem`**: when the deployed reader leaves
no bytes, the mirror accepts the key and the result represents it. -/
theorem read_system_refines {kb : ByteList} {s r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "SystemDeserialize::read_system" [s] h r h') (hkb : RepBytes h kb s) :
    Heap.Extends h h' ∧ ∃ sysV restV rb, r = .tuple [sysV, restV] ∧ RepBytes h' rb restV ∧
      (rb = .nil → (readSystem kb).ok = 1 ∧ RepSys h' (readSystem kb).val sysV) := by
  obtain ⟨ext, sysV, restV, rb, hr, hrest, hfn⟩ := read_system_refines_admissible ev hkb
  exact ⟨ext, sysV, restV, rb, hr, hrest, fun hnil => let ⟨h1, _, _, h4⟩ := hfn hnil; ⟨h1, h4⟩⟩

end Refine.SystemDeserialize

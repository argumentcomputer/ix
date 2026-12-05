import IxCCAiur.Compression.Refine.SysDes.Nodes

/-! # Circuits of the key (`Refine.SysDes.Circuit`)

* `read_sys_circuit_step`: `SystemDeserialize::read_sys_circuit` reads one circuit (widths,
  preprocessed height, maximum degree, lookup group size, nodes, zero constraints, lookups) and
  its seven transcript limbs: the mirror's `readSysCircuit`. Its assertions are the mirror's
  checks: equal zero-ness of preprocessed width and height, a power-of-two (or zero) height
  (byte popcount at most one), a lookup group size in `1 … 8`, a lookup prefix at most the node
  count. The limbs of the circuit's counts are `Goldilocks::gl_to_bytes` of naturals below
  `2^32`: the mirror's `u64BytesOfU32`.
* `cons_shape7_obs`: `cons_shape7` prepends the seven limbs to a list: `u64ListAppend`.
* `read_sys_circuits_n_obs`: `read_sys_circuits_n` reads `n` circuits and concatenates their
  limbs: the mirror's `readSysCircuitsN`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.SysDes

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire WireBridge
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open MultiStarkSource.Aggregate.Leaf (byteV Stream)
open Aiur.Library.List (RepList repList_heapMono₂)

/-- Seven words as a mirror list. -/
def list7 (w0 w1 w2 w3 w4 w5 w6 : U64Bytes) : U64List :=
  .cons w0 (.cons w1 (.cons w2 (.cons w3 (.cons w4 (.cons w5 (.cons w6 .nil))))))

/-- **`cons_shape7(l, tail)`** prepends the seven words of `l` to `tail`. -/
theorem cons_shape7_obs {w0 w1 w2 w3 w4 w5 w6 : U64Bytes} {ws : U64List}
    (o0 : U64Ok w0) (o1 : U64Ok w1) (o2 : U64Ok w2) (o3 : U64Ok w3) (o4 : U64Ok w4)
    (o5 : U64Ok w5) (o6 : U64Ok w6) {tail r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (ht : RepU64List h ws tail)
    (ev : ObsFn W "SystemDeserialize::cons_shape7"
      [.tuple [u64V w0, u64V w1, u64V w2, u64V w3, u64V w4, u64V w5, u64V w6], tail] h r h' cs) :
    Heap.Extends h h' ∧ RepU64List h' (u64ListAppend (list7 w0 w1 w2 w3 w4 w5 w6) ws) r := by
  obtain ⟨v0, m1, v1, m2, v2, m3, v3, m4, v4, m5, v5, m6, v6, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    h10, h11, h12, h13, h14, h15, _⟩ :=
    MultiStarkSource.Aggregate.Obs.«SystemDeserialize::cons_shape7».obs ev
  obtain rfl := (Except.ok.inj h3).symm
  obtain rfl := (Except.ok.inj h5).symm
  obtain rfl := (Except.ok.inj h7).symm
  obtain rfl := (Except.ok.inj h9).symm
  obtain rfl := (Except.ok.inj h11).symm
  obtain rfl := (Except.ok.inj h13).symm
  obtain rfl := (Except.ok.inj h15).symm
  subst h14 h12 h10 h8 h6 h4 h2 h1
  refine ⟨⟨_, by simp only [List.append_assoc]; try rfl⟩, ?_⟩
  unfold RepU64List at ht ⊢
  rw [u64NodeEnum_eq] at ht ⊢
  simp only [list7, u64ListAppend, U64List.toL]
  have r6 := repList_cons_snoc repU64_mono (show RepU64 h w6 (u64V w6) from ⟨rfl, o6⟩) ht
  have r5 := repList_cons_snoc repU64_mono (show RepU64 _ w5 (u64V w5) from ⟨rfl, o5⟩) r6
  have r4 := repList_cons_snoc repU64_mono (show RepU64 _ w4 (u64V w4) from ⟨rfl, o4⟩) r5
  have r3 := repList_cons_snoc repU64_mono (show RepU64 _ w3 (u64V w3) from ⟨rfl, o3⟩) r4
  have r2 := repList_cons_snoc repU64_mono (show RepU64 _ w2 (u64V w2) from ⟨rfl, o2⟩) r3
  have r1 := repList_cons_snoc repU64_mono (show RepU64 _ w1 (u64V w1) from ⟨rfl, o1⟩) r2
  exact repList_cons_snoc repU64_mono (show RepU64 _ w0 (u64V w0) from ⟨rfl, o0⟩) r1

theorem lookupGroupsCount_le : ∀ (n rem k : Nat), lookupGroupsCount n rem k ≤ n
  | 0, _, _ => by simp [lookupGroupsCount]
  | n + 1, 0, k => by
    have := lookupGroupsCount_le n (k - 1) k
    simp only [lookupGroupsCount]; omega
  | n + 1, rem + 1, k => by
    have := lookupGroupsCount_le n rem k
    simp only [lookupGroupsCount]; omega

theorem bytePopcount_le (b : Nat) : bytePopcount b ≤ 8 := by
  rw [bytePopcount_eq]; omega

/-- A field relation `t (t - 1) = 0` on a canonical natural is `t ≤ 1`. -/
theorem le_one_of_mul_pred {t : Nat} (ht : Canon t)
    (h : (t : F) * ((t : F) - 1) = 0) : t ≤ 1 := by
  rcases mul_eq_zero.mp h with h0 | h1
  · have := natCast_eq_zero ht h0; omega
  · have : (t : F) = ((1 : Nat) : F) := by rw [Nat.cast_one]; exact sub_eq_zero.mp h1
    have := natCast_inj ht (canon_of_lt32 (by omega)) this
    omega

theorem field_isZero_eq {a b : Nat} (ha : Canon a) (hb : Canon b)
    (h : (.field (if (a : F) = 0 then 1 else 0) : SourceValue F) =
      .field (if (b : F) = 0 then 1 else 0)) : (a = 0 ↔ b = 0) := by
  have ea : ((a : F) = 0) ↔ a = 0 := ⟨fun e => natCast_eq_zero ha e, fun e => by simp [e]⟩
  have eb : ((b : F) = 0) ↔ b = 0 := ⟨fun e => natCast_eq_zero hb e, fun e => by simp [e]⟩
  by_cases h0 : a = 0 <;> by_cases h1 : b = 0 <;> simp_all

theorem natV_add {a b : Nat} {v : SourceValue F}
    (h : evalBinOp .add (natV a) (natV b : SourceValue F) = .ok v) : v = natV (a + b) := by
  simp only [natV, add_field, Except.ok.injEq] at h
  rw [← h]
  congr 1
  push_cast
  ring

theorem field_zero_natV : (.field 0 : SourceValue F) = natV 0 := by simp [natV]

theorem field_nine_natV : (.field 9 : SourceValue F) = natV 9 := by simp [natV]

/-- **`read_sys_circuit(s)`** reads a circuit and its seven transcript limbs: the mirror's
`readSysCircuit`. -/
theorem read_sys_circuit_step {l : List UInt8} {s x lv s' : SourceValue F} {h m : Heap F}
    {cs : List (Call F)} (hs : Stream h l s)
    (ev : ObsFn W "SystemDeserialize::read_sys_circuit" [s] h (.tuple [x, lv, s']) m cs) :
    Heap.Extends h m ∧ ∃ c w0 w1 w2 w3 w4 w5 w6 l',
      readSysCircuit (ofBytes l) =
        { ok := 1, val := c, limbs := list7 w0 w1 w2 w3 w4 w5 w6, rest := ofBytes l' } ∧
      RepSysCircuit m c x ∧
      lv = .tuple [u64V w0, u64V w1, u64V w2, u64V w3, u64V w4, u64V w5, u64V w6] ∧
      U64Ok w0 ∧ U64Ok w1 ∧ U64Ok w2 ∧ U64Ok w3 ∧ U64Ok w4 ∧ U64Ok w5 ∧ U64Ok w6 ∧
      Stream m l' s' := by
  obtain ⟨m_bmhmnkcf, _, x_mw, x_mwl, x_c1, m_kjoiaepp, _, x_pw, x_pwl, x_c2, m_yzwfcmzc, _, x_ph,
    x_phl, x_c3, v_uayrnwjz, v_ajggpriy, m_rjnpdnzi, _, m_mqiunwyn, _, v_tcennirv, m_azuyrknh,
    x_hprzcmgi, y_vewkmtfn, m_kquvlivy, x_fylsavyg, y_xmqudniq, m_vfypoorq, x_soltumjh,
    y_unusnhyi, m_pjinkauj, _, v_hdrbcylo, _, v_nojhihpo, _, v_wstfhxrh, _, v_sgryyusg,
    v_ucoremow, y_exmpqhej, m_ailvfvei, _, x_md, x_mdl, x_c4, m_eqryrlyq, _, x_k, x_c4b,
    v_nrflzoso, m_czuaafch, _, v_qwuazlgl, m_fgzwgaza, _, m_erblfchg, _, x_ncount, x_c5a,
    m_fdorcvlw, _, x_lplen, x_c5, v_duuabhuy, m_chcvlgoc, _, v_oovsntok, m_rwdrgcls, _, x_nodes,
    x_c6, m_hxbsxlnj, _, x_zcount, x_c7, m_ekkitjck, _, x_zeros, x_c8, m_vxpxatsk, _, x_lcount,
    x_c9, m_khjsofty, _, x_lks, x_c10, v_cntdcvid, m_knqcgbpd, _, v_zlqagted, m_clxbouab,
    y_flfptnxf, _, v_ndgflieh, x_gydmccbu, v_moqxfeot, m_noiinahl, _, v_nmftwvgb, v_annhtdgd,
    m_unuopana, _, v_sldmikis, m_qhqkerfq, _, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31,
    h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, _⟩ :=
    MultiStarkSource.Aggregate.Obs.«SystemDeserialize::read_sys_circuit».obs ev
  -- widths and the preprocessed height
  obtain ⟨rfl, a0, a1, l1, rfl, rfl, rfl, q1⟩ := vk_u16_limb_step hs h1
  obtain ⟨rfl, c0, c1, l2, rfl, rfl, rfl, q2⟩ := vk_u16_limb_step q1 h2
  obtain ⟨rfl, d0, d1, d2, d3, l3, rfl, rfl, rfl, q3⟩ := vk_u32_limb_step q2 h3
  obtain ⟨rfl, rfl⟩ := isZero_obs h4
  obtain ⟨rfl, rfl⟩ := isZero_obs h5
  have hcph : Canon (le4 d0 d1 d2 d3) := canon_of_lt32 (le4_lt d0 d1 d2 d3)
  have hpz := field_isZero_eq (canonU16 c0 c1) hcph h6
  rw [u64V_limb32] at h7 h9 h12 h15
  obtain rfl := (Except.ok.inj h7).symm
  obtain rfl := (Except.ok.inj h9).symm
  obtain rfl := (Except.ok.inj h12).symm
  obtain rfl := (Except.ok.inj h15).symm
  obtain ⟨rfl, rfl⟩ := byte_popcount_obs h8
  obtain ⟨rfl, rfl⟩ := byte_popcount_obs h10
  obtain ⟨rfl, rfl⟩ := byte_popcount_obs h13
  obtain ⟨rfl, rfl⟩ := byte_popcount_obs h16
  obtain rfl := natV_add h11
  obtain rfl := natV_add h14
  obtain rfl := natV_add h17
  simp only [natV, sub_field, Except.ok.injEq] at h18
  subst h18
  simp only [natV, mul_field, Except.ok.injEq] at h19
  subst h19
  have hpopc : Canon (bytePopcount d0.toNat + bytePopcount d1.toNat + bytePopcount d2.toNat +
      bytePopcount d3.toNat) := canon_of_lt32 (by
    have := bytePopcount_le d0.toNat; have := bytePopcount_le d1.toNat
    have := bytePopcount_le d2.toNat; have := bytePopcount_le d3.toNat; omega)
  have hpop1 := le_one_of_mul_pred hpopc (Value.field.inj h20)
  -- degree, lookup group size, node count and lookup prefix
  obtain ⟨rfl, e0, e1, l4, rfl, rfl, rfl, q4⟩ := vk_u16_limb_step q3 h21
  obtain ⟨rfl, kb, l5, rfl, rfl, q5⟩ := vk_tag_step q4 h22
  have hkc : Canon kb.toNat := canon_of_lt32 (by have := kb.toNat_lt; omega)
  obtain ⟨_, hk0, rfl⟩ := isZero_natV hkc h23
  have hk : kb.toNat ≠ 0 := hk0.mp h24
  rw [field_nine_natV] at h25
  obtain ⟨hk9, rfl⟩ := lessThanFields_one hkc (canon_of_lt32 (by omega)) h25 h26
  obtain ⟨rfl, g0, g1, l6, rfl, rfl, q6⟩ := vk_u16_step q5 h27
  obtain ⟨rfl, j0, j1, l7, rfl, rfl, q7⟩ := vk_u16_step q6 h28
  obtain rfl := natV_add_one h29
  obtain ⟨hlp, rfl⟩ := lessThanFields_one (canonU16 j0 j1)
    (canon_of_lt32 (by have := u16_lt g0 g1; omega)) h30 h31
  -- nodes, zero constraints and lookups
  rw [field_zero_natV] at h32 h37
  obtain ⟨ext1, ns, l8, nv, q, hmn, hrn, hrepn, q8⟩ :=
    read_nodes_n_obs (u16 g0 g1) (idx := 0) (by have := u16_lt g0 g1; omega) q7 h32
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrn
  obtain ⟨rfl, rfl⟩ := hrn
  obtain ⟨rfl, z0, z1, l9, rfl, rfl, q9⟩ := vk_u16_step q8 h33
  obtain ⟨ext2, zs, l10, zv, q', hmz, hrz, hrepz, q10⟩ :=
    read_node_ids_n_obs (u16 z0 z1) (canonU16 z0 z1) q9 h34
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrz
  obtain ⟨rfl, rfl⟩ := hrz
  obtain ⟨rfl, f0, f1, l11, rfl, rfl, q11⟩ := vk_u16_step q10 h35
  obtain ⟨ext3, lks, l12, lkv, q'', hml, hrl, hrepl, q12⟩ :=
    read_sys_lookups_n_obs (u16 f0 f1) (canonU16 f0 f1) q11 h36
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrl
  obtain ⟨rfl, rfl⟩ := hrl
  -- the stage-2 width and the limbs
  obtain ⟨rfl, rfl⟩ := lookup_groups_count_obs (u16 f0 f1) (canonU16 f0 f1) (by omega)
    (by have := kb.toNat_lt; omega) h37
  have hgle := lookupGroupsCount_le (u16 f0 f1) 0 kb.toNat
  have hgc : Canon (lookupGroupsCount (u16 f0 f1) 0 kb.toNat) :=
    canon_of_lt32 (by have := u16_lt f0 f1; omega)
  obtain ⟨hgz1, hgz0, rfl⟩ := isZero_natV hgc h38
  have hvgs : v_zlqagted = natV (if lookupGroupsCount (u16 f0 f1) 0 kb.toNat = 0 then 1
      else lookupGroupsCount (u16 f0 f1) 0 kb.toNat) := by
    by_cases hg0 : lookupGroupsCount (u16 f0 f1) 0 kb.toNat = 0
    · rw [hgz1.mpr hg0] at h39
      simp only [natV, add_field, Except.ok.injEq] at h39
      rw [← h39]
      simp [hg0]
    · rw [hgz0.mpr hg0] at h39
      simp only [natV, add_field, Except.ok.injEq] at h39
      rw [← h39]
      simp [hg0]
  subst hvgs
  obtain rfl := natV_add h40
  obtain rfl := natV_add h41
  obtain rfl := natV_add h42
  have hgsle : (if lookupGroupsCount (u16 f0 f1) 0 kb.toNat = 0 then 1
      else lookupGroupsCount (u16 f0 f1) 0 kb.toNat) ≤ 65536 := by
    have := u16_lt f0 f1; split <;> omega
  generalize hGS : (if lookupGroupsCount (u16 f0 f1) 0 kb.toNat = 0 then 1
      else lookupGroupsCount (u16 f0 f1) 0 kb.toNat) = GS at *
  obtain ⟨rfl, rfl⟩ := glToBytes_obs (by have := u16_lt z0 z1; omega) h43
  obtain ⟨rfl, rfl⟩ := glToBytes_obs (by omega) h44
  obtain ⟨rfl, rfl⟩ := glToBytes_obs (n := kb.toNat) (by have := kb.toNat_lt; omega) h45
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at h46
  obtain ⟨rfl, rfl, rfl⟩ := h46
  subst h47
  -- the mirror
  have ext := ext1.trans (ext2.trans ext3)
  refine ⟨ext, SysCircuit.mk ns (u16 g0 g1) zs (u16 e0 e1) lks kb.toNat (u16 a0 a1) (u16 c0 c1)
      (le4 d0 d1 d2 d3) (GS + GS + GS),
    u64BytesOfU32 (u16 z0 z1 + (GS + GS + GS)), limb16 e0 e1, limb32 d0 d1 d2 d3, limb16 c0 c1,
    limb16 a0 a1, u64BytesOfU32 (GS + GS + GS), u64BytesOfU32 kb.toNat, l12, ?_, ⟨x_nodes, x_zeros, x_lks, rfl,
    repSysNodeList_mono (ext2.trans ext3) hrepn, repNatList_mono ext3 hrepz, hrepl,
    canonU16 g0 g1, canonU16 e0 e1, hkc, canonU16 a0 a1, canonU16 c0 c1, hcph,
    canon_of_lt32 (show GS + GS + GS < 4294967296 by omega)⟩, rfl, ?_, u64Ok_limb16 e0 e1, u64Ok_limb32 d0 d1 d2 d3,
    u64Ok_limb16 c0 c1, u64Ok_limb16 a0 a1, ?_, ?_, q12⟩
  · have hpz' : (u16 c0 c1 == 0) = (le4 d0 d1 d2 d3 == 0) := by
      by_cases e : u16 c0 c1 = 0
      · simp [e, hpz.mp e]
      · have e' : le4 d0 d1 d2 d3 ≠ 0 := fun e2 => e (hpz.mpr e2)
        simp [e, e']
    have hk9' : ¬ 9 ≤ kb.toNat := by omega
    have hlp' : ¬ u16 g0 g1 < u16 j0 j1 := by omega
    have hpop' : ¬ 1 < bytePopcount d0.toNat + bytePopcount d1.toNat + bytePopcount d2.toNat +
        bytePopcount d3.toNat := by omega
    simp only [readSysCircuit, readU16Limb_bytes, readU32Limb_bytes, readU8_cons,
      readU16LE_bytes, hmn, hmz, hml, limb32]
    simp [hk, hk9', hlp', hpz', hpop', list7, hGS]
  · simp only [U64Ok, u64BytesOfU32]; omega
  · simp only [U64Ok, u64BytesOfU32]; omega
  · simp only [U64Ok, u64BytesOfU32]; omega

/-- **`read_sys_circuits_n(s, c)`** reads `c` circuits and their transcript limbs: the mirror's
`readSysCircuitsN`. -/
theorem read_sys_circuits_n_obs : ∀ (c : Nat) {l : List UInt8} {s r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}, Canon c → Stream h l s →
    ObsFn W "SystemDeserialize::read_sys_circuits_n" [s, natV c] h r h' cs →
    Heap.Extends h h' ∧ ∃ cl lim l' cv lv q,
      readSysCircuitsN (ofBytes l) c = { ok := 1, val := cl, limbs := lim, rest := ofBytes l' } ∧
      r = .tuple [cv, lv, q] ∧ RepSysCircuitList h' cl cv ∧ RepU64List h' lim lv ∧
      Stream h' l' q := by
  intro c
  induction c with
  | zero =>
    intro l s r h h' cs _ hs ev
    rcases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::read_sys_circuits_n».obs ev with
      ⟨m1, m2, _, h2, h3, h4, h5, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, _, _, _, _, _, _, _, _⟩
    · subst h3 h4 h5
      have e1 := Heap.Extends.snoc h
        (.construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<SystemDeserialize::SysCircuit>»
          "Nil" [])
      have e2 := Heap.Extends.snoc (h ++ [.construct
        MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<SystemDeserialize::SysCircuit>» "Nil" []])
        (.construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<[Field; 8]>» "Nil" [])
      refine ⟨e1.trans e2, .nil, .nil, l, _, _, s, by simp [readSysCircuitsN], h2, ?_, ?_,
        stream_mono (e1.trans e2) hs⟩
      · unfold RepSysCircuitList
        rw [sysCircuitNodeEnum_eq]
        exact repList_heapMono₂ _ repSysCircuit_mono e2 (repList_nil_snoc _ _ h)
      · unfold RepU64List
        rw [u64NodeEnum_eq]
        exact repList_nil_snoc _ _ _
    · exact absurd (by simp) h1
  | succ c ih =>
    intro l s r h h' cs hc hs ev
    rcases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::read_sys_circuits_n».obs ev with
      ⟨m1, m2, h1, _, _, _, _, _⟩ |
      ⟨m1, _, xx, xxl, xj, m2, _, vsub, xrest, xlrest, xj2, vr, m3, m4, _, _, h2, h3, h4, h5, h6, h7,
        h8, _⟩
    · exact absurd h1 (natV_succ_ne_zero hc)
    · obtain ⟨ext1, cc, w0, w1, w2, w3, w4, w5, w6, l1, hmc, hrepc, rfl, o0, o1, o2, o3, o4, o5,
        o6, q1⟩ := read_sys_circuit_step hs h2
      obtain rfl := natV_sub_one h3
      obtain ⟨ext2, cl, lim, l', cv, lv, q, hmir, hrr, hrepl, hrepw, hq⟩ :=
        ih (Nat.lt_of_succ_lt hc) q1 h4
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrr
      obtain ⟨rfl, rfl, rfl⟩ := hrr
      have e3 : Heap.Extends m2 m3 := ⟨_, h6⟩
      subst h6
      obtain ⟨e4, hw⟩ := cons_shape7_obs o0 o1 o2 o3 o4 o5 o6
        (repU64List_mono e3 hrepw) h7
      subst h8 h5
      refine ⟨ext1.trans (ext2.trans (e3.trans e4)), .cons cc cl,
        u64ListAppend (list7 w0 w1 w2 w3 w4 w5 w6) lim, l', _, vr, _, ?_, rfl, ?_, hw,
        stream_mono (e3.trans e4) hq⟩
      · simp [readSysCircuitsN, hmc, hmir]
      · unfold RepSysCircuitList at hrepl ⊢
        rw [sysCircuitNodeEnum_eq] at hrepl ⊢
        exact repList_heapMono₂ _ repSysCircuit_mono e4
          (repList_cons_snoc repSysCircuit_mono (repSysCircuit_mono ext2 hrepc) hrepl)

end Refine.SysDes

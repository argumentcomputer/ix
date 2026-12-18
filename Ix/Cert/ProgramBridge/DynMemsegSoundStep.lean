import Ix.Cert.ProgramBridge.DynMemsegSoundCore
import Ix.Cert.ProgramBridge.DynMemsegSoundCopy

set_option autoImplicit false

/-! # Per-Row Soundness of `buildInnerStep` / `buildInnerFixpoint` (Tier C)

Every rule of `buildInnerStep` (0/0b/zwo/1/1b/2/2b/2c/3/3b) preserves `RowSound` and `ZwoSound`.
The proofs work on `Copy.stepCopy` (`= buildInnerStep` by `Copy.buildInnerStep_eq_copy`), one
lemma per named loop body. -/

namespace Ix.Cert.ProgramBridge.DynamicMemsegCert

open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.AdmissionSpec
open BoolAnalysis
open Copy

variable {ρ : Nat → Nat}

/-! ## Section 1: Local Invariants -/

/-- A `HashSet` all of whose members satisfy `R`. -/
def SetR (e : Std.HashSet.Raw Nat) (R : Nat → Prop) : Prop :=
  e.WF ∧ ∀ x, e.contains x = true → R x

/-- Candidate product pairs (affine level) each with a vanishing factor. -/
def NPSound (ρ : Nat → Nat) (np : Array (Affine × Affine)) : Prop :=
  ∀ pr ∈ np.toList, ev ρ pr.1 = 0 ∨ ev ρ pr.2 = 0

theorem NPSound.push {np : Array (Affine × Affine)} (h : NPSound ρ np) {a b : Affine}
    (hab : ev ρ a = 0 ∨ ev ρ b = 0) : NPSound ρ (np.push (a, b)) := by
  intro pr hpr
  rw [Array.toList_push, List.mem_append, List.mem_singleton] at hpr
  rcases hpr with hpr | rfl
  · exact h pr hpr
  · exact hab

theorem NPSound.empty : NPSound ρ #[] := fun _ h => by cases h

theorem oneMinus_ne_zero {a : Affine} {s : Nat} (h : isOneMinusVar? a = some s)
    (hs : ρ s % GOLDILOCKS_P_NAT = 0) : ev ρ a ≠ 0 := by
  have := ev_isOneMinusVar ρ h
  rw [hs] at this
  rw [P_eq] at *
  omega

theorem singleVar_ne_zero {a : Affine} {s : Nat} (h : isSingleVar? a = some s)
    (hs : ρ s % GOLDILOCKS_P_NAT = 1) : ev ρ a ≠ 0 := by
  have := ev_isSingleVar ρ h
  rw [hs] at this
  rw [P_eq] at *
  omega

theorem list_sum_mod_zero : ∀ (l : List Nat), (∀ x ∈ l, x % GOLDILOCKS_P_NAT = 0) →
    l.sum % GOLDILOCKS_P_NAT = 0
  | [], _ => by simp
  | x :: xs, h => by
    rw [List.sum_cons, Nat.add_mod, h x (List.mem_cons_self ..),
      list_sum_mod_zero xs (fun y hy => h y (List.mem_cons_of_mem x hy))]
    simp

/-- Lookup of a boolean flag through `internMap` (the `internSt.match_1` shape of the source). -/
theorem boolLookup_true {st : BuildState} (a : Affine)
    (h : internSt.match_1 (fun (_ : Option Nat) => Bool) st.internMap[a]?
      (fun (sid : Nat) => st.isBool[sid]!) (fun (_ : Unit) => false) = true) :
    ∃ sid, st.internMap[a]? = some sid ∧ st.isBool[sid]! = true := by
  revert h
  cases hm : st.internMap[a]? with
  | none => intro h; cases h
  | some sid => intro h; exact ⟨sid, rfl, h⟩

/-- An affine whose every term lies on a vanishing current-row column vanishes. -/
theorem terms_ev_zero (e : Affine) (hc : e.c = 0) (f : Nat × Nat → Bool)
    (hall : e.terms.all f = true)
    (hf : ∀ k v, f (k, v) = true → k % 2 = 0 ∧ ρ (k / 2) % GOLDILOCKS_P_NAT = 0) :
    ev ρ e = 0 := by
  rw [ev_eq_sum, hc, Nat.zero_add]
  apply list_sum_mod_zero
  intro x hx
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
  obtain ⟨k, v⟩ := t
  have hkv : f (k, v) = true :=
    Array.all_eq_true_iff_forall_mem.mp hall (k, v) (Array.mem_toList_iff.mp ht)
  obtain ⟨hk, hz⟩ := hf k v hkv
  simp only [termVal, hk, ↓reduceIte]
  rw [Nat.mul_mod, hz, Nat.mul_zero, Nat.zero_mod]

/-! ## Section 2: `zwoCols` Scan and Transitive Closure -/

theorem zwoScanBody_sound {st : BuildState} (h : RowSound ρ st) (x : Nat × Nat)
    (hx : x ∈ st.prodPairs.toList) (z : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat))
    (hz : ZwoSound ρ z) : ZwoSound ρ (zwoScanBody st x z).run.value := by
  obtain ⟨pi, qi⟩ := x
  have hp := (h.pairs _ hx).2.2
  unfold zwoScanBody
  dsimp only at hp ⊢
  split
  · rename_i s col hs hcol
    split
    · exact MapSetInv.insert_getD hz s col (fun h0 => by
        rcases hp with hp | hp
        · exact absurd hp (oneMinus_ne_zero hs h0)
        · exact singleVar_zero hcol hp)
    · exact hz
  · exact hz

theorem zwoGcBody_sound (R : Nat → Prop) (gc : Nat) (hgc : R gc)
    (e : Std.HashSet.Raw Nat × Bool) (he : SetR e.1 R) :
    SetR (zwoGcBody gc e).run.value.1 R := by
  obtain ⟨en, up⟩ := e
  unfold zwoGcBody
  dsimp only at he ⊢
  split
  · refine ⟨he.1.insert, fun y hy => ?_⟩
    rcases (set_contains_insert he.1 gc y).mp hy with rfl | hy
    · exact hgc
    · exact he.2 y hy
  · exact he

theorem zwoPBody_sound {zwo : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat)} (hz : ZwoSound ρ zwo)
    (s p : Nat) (hsp : ρ s % GOLDILOCKS_P_NAT = 0 → ρ p % GOLDILOCKS_P_NAT = 0)
    (e : Std.HashSet.Raw Nat × Bool)
    (he : SetR e.1 (fun x => ρ s % GOLDILOCKS_P_NAT = 0 → ρ x % GOLDILOCKS_P_NAT = 0)) :
    SetR (zwoPBody zwo p e).run.value.1
      (fun x => ρ s % GOLDILOCKS_P_NAT = 0 → ρ x % GOLDILOCKS_P_NAT = 0) := by
  obtain ⟨en, up⟩ := e
  unfold zwoPBody
  dsimp only at he ⊢
  split
  · rename_i gcs hg
    obtain ⟨hgw, hgR⟩ := hz.val p gcs hg
    refine id_run_bind_of
      (Q := fun r : ForInStep (Std.HashSet.Raw Nat × Bool) =>
        SetR r.value.1 (fun x => ρ s % GOLDILOCKS_P_NAT = 0 → ρ x % GOLDILOCKS_P_NAT = 0))
      (R := fun e : Std.HashSet.Raw Nat × Bool =>
        SetR e.1 (fun x => ρ s % GOLDILOCKS_P_NAT = 0 → ρ x % GOLDILOCKS_P_NAT = 0)) ?_ ?_
    · exact forIn_set_inv (fun e : Std.HashSet.Raw Nat × Bool =>
          SetR e.1 (fun x => ρ s % GOLDILOCKS_P_NAT = 0 → ρ x % GOLDILOCKS_P_NAT = 0))
        gcs hgw _ _ he (fun gc hgc e' he' =>
          zwoGcBody_sound _ gc (fun h0 => hgR gc hgc (hsp h0)) e' he')
    · intro r hr
      exact hr
  · exact he

theorem zwoClosureBody_sound (s : Nat) (ps : Std.HashSet.Raw Nat)
    (hps : SetR ps (fun p => ρ s % GOLDILOCKS_P_NAT = 0 → ρ p % GOLDILOCKS_P_NAT = 0))
    (st : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool) (hst : ZwoSound ρ st.1) :
    ZwoSound ρ (zwoClosureBody (s, ps) st).run.value.1 := by
  obtain ⟨zwo, ch⟩ := st
  unfold zwoClosureBody
  dsimp only at hst ⊢
  have hent := MapSetInv.getD hst s
  refine id_run_bind_of
    (Q := fun r : ForInStep (Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool) =>
      ZwoSound ρ r.value.1)
    (R := fun e : Std.HashSet.Raw Nat × Bool =>
      SetR e.1 (fun x => ρ s % GOLDILOCKS_P_NAT = 0 → ρ x % GOLDILOCKS_P_NAT = 0)) ?_ ?_
  · exact forIn_set_inv (fun e : Std.HashSet.Raw Nat × Bool =>
        SetR e.1 (fun x => ρ s % GOLDILOCKS_P_NAT = 0 → ρ x % GOLDILOCKS_P_NAT = 0))
      ps hps.1 _ _ hent (fun p hp e he => zwoPBody_sound hst s p (hps.2 p hp) e he)
  · intro r hr
    split
    · exact MapSetInv.insert hst s r.1 hr.1 hr.2
    · exact hst

/-! ## Section 3: Rule 1 (gated three-factor zeros) -/

theorem rule1PermBody_sound {st : BuildState} (h : RowSound ρ st)
    {zwo : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat)} (hz : ZwoSound ρ zwo) (si ai bi : Nat)
    (ht : ev ρ st.affs[si]! = 0 ∨ ev ρ st.affs[ai]! = 0 ∨ ev ρ st.affs[bi]! = 0)
    (np : Array (Affine × Affine)) (hnp : NPSound ρ np) :
    NPSound ρ (rule1PermBody st zwo (si, ai, bi) np).run.value := by
  unfold rule1PermBody
  dsimp only
  split
  · rename_i s hs
    split
    · rename_i sid hsid
      split
      · rename_i hok
        split
        · rename_i hzw
          apply hnp.push
          have hsb : st.isBool[sid]! = true := ((Bool.and_eq_true _ _).mp hok).1
          rcases h.boolCol hsid hsb with h0 | h1
          · have hZ : ∀ k, (k / 2 = s ∨ st.zeroVars.contains (k / 2) = true ∨
                (zwo.getD s rawSetEmpty).contains (k / 2) = true) →
                ρ (k / 2) % GOLDILOCKS_P_NAT = 0 := by
              intro k hk
              rcases hk with hk | hk | hk
              · rw [hk]; exact h0
              · exact h.zeros _ hk
              · exact (MapSetInv.getD hz s).2 _ hk h0
            rcases Bool.or_eq_true_iff.mp hzw with hza | hzb
            · obtain ⟨hc, hall⟩ := (Bool.and_eq_true _ _).mp hza
              refine Or.inl (terms_ev_zero _ (beq_iff_eq.mp hc) _ hall (fun k v hkv => ?_))
              simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hkv
              exact ⟨hkv.1, hZ k (by rcases hkv.2 with (h' | h') | h' <;> simp [h'])⟩
            · obtain ⟨hc, hall⟩ := (Bool.and_eq_true _ _).mp hzb
              refine Or.inr (terms_ev_zero _ (beq_iff_eq.mp hc) _ hall (fun k v hkv => ?_))
              simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hkv
              exact ⟨hkv.1, hZ k (by rcases hkv.2 with (h' | h') | h' <;> simp [h'])⟩
          · have hne := singleVar_ne_zero hs h1
            rcases ht with h' | h' | h'
            · exact absurd h' hne
            · exact Or.inl h'
            · exact Or.inr h'
        · exact hnp
      · exact hnp
    · split
      · rename_i hok
        simp at hok
      · exact hnp
  · exact hnp

theorem rule1Body_sound {st : BuildState} (h : RowSound ρ st)
    {zwo : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat)} (hz : ZwoSound ρ zwo) (t : Nat × Nat × Nat)
    (ht : ev ρ st.affs[t.1]! = 0 ∨ ev ρ st.affs[t.2.1]! = 0 ∨ ev ρ st.affs[t.2.2]! = 0)
    (np : Array (Affine × Affine)) (hnp : NPSound ρ np) :
    NPSound ρ (rule1Body st zwo t np).run.value := by
  obtain ⟨i0, i1, i2⟩ := t
  unfold rule1Body
  dsimp only at ht ⊢
  refine id_run_bind_of
    (Q := fun r : ForInStep (Array (Affine × Affine)) => NPSound ρ r.value)
    (R := NPSound ρ) ?_ ?_
  · refine forIn_array_inv (NPSound ρ) _ _ _ hnp ?_
    intro x hx np' hnp'
    simp at hx
    rcases hx with rfl | rfl | rfl
    · exact rule1PermBody_sound h hz _ _ _ ht np' hnp'
    · refine rule1PermBody_sound h hz _ _ _ ?_ np' hnp'
      rcases ht with h' | h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inl h'
      · exact Or.inr (Or.inr h')
    · refine rule1PermBody_sound h hz _ _ _ ?_ np' hnp'
      rcases ht with h' | h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr h')
      · exact Or.inl h'
  · intro r hr
    exact hr

/-! ## Section 4: Sound State Extensions -/

/-- `s'` is a row-sound, monotone extension of `s`. -/
def Ext (ρ : Nat → Nat) (s s' : BuildState) : Prop := RowSound ρ s' ∧ BSMono s s'

theorem Ext.refl {s : BuildState} (h : RowSound ρ s) : Ext ρ s s := ⟨h, BSMono.refl s⟩

theorem Ext.trans {s1 s2 s3 : BuildState} (h1 : Ext ρ s1 s2) (h2 : Ext ρ s2 s3) :
    Ext ρ s1 s3 := ⟨h2.1, h1.2.trans h2.2⟩

theorem Ext.setBool {s0 s : BuildState} (h : Ext ρ s0 s) (id : Nat)
    (hb : IsB (ev ρ s.affs[id]!)) : Ext ρ s0 { s with isBool := s.isBool.set! id true } :=
  ⟨h.1.setBool id hb, h.2.trans (setBool_spec s id h.1.bs).2⟩

theorem Ext.insertPair {s0 s : BuildState} (h : Ext ρ s0 s) (i j : Nat) (hi : i < s.affs.size)
    (hj : j < s.affs.size) (hz : ev ρ s.affs[i]! = 0 ∨ ev ρ s.affs[j]! = 0) :
    Ext ρ s0 { s with prodSet := s.prodSet.insert (i, j), prodPairs := s.prodPairs.push (i, j) } :=
  ⟨h.1.insertPair i j hi hj hz, h.2.trans (insertProd_spec s (i, j) h.1.bs).2.1⟩

theorem Ext.intern {s0 s : BuildState} (h : Ext ρ s0 s) (a : Affine) :
    Ext ρ s0 (internSt s a).2 ∧ (internSt s a).2.affs[(internSt s a).1]! = a ∧
      (internSt s a).1 < (internSt s a).2.affs.size := by
  obtain ⟨h1, hm1, hget, hlt⟩ := internSt_sound h.1 a
  exact ⟨⟨h1, h.2.trans hm1⟩, hget, hlt⟩

theorem Ext.recordPair {s0 s : BuildState} (h : Ext ρ s0 s) (a b : Affine)
    (hab : ev ρ a = 0 ∨ ev ρ b = 0) : Ext ρ s0 (recordPairSt s a b).2 :=
  let r := recordPairSt_sound h.1 a b hab
  ⟨r.1, h.2.trans r.2⟩

theorem Ext.sortPairs {s0 s : BuildState} (h : Ext ρ s0 s) : Ext ρ s0 (sortPairs s) :=
  ⟨sortPairs_sound h.1, h.2.trans (sortPairs_spec s h.1.bs).2⟩

theorem Ext.aff {s0 s : BuildState} (h : Ext ρ s0 s) {i : Nat} (hi : i < s0.affs.size) :
    i < s.affs.size ∧ s.affs[i]! = s0.affs[i]! := h.2.affs i hi

/-- Pair-flag lookup through `internMap` (the `internSt.match_1` shape of the source). -/
theorem pairLookup_true {st : BuildState} (a : Affine) (qi : Nat)
    (h : internSt.match_1 (fun (_ : Option Nat) => Bool) st.internMap[a]?
      (fun (vid : Nat) => st.prodSet.contains (vid, qi)) (fun (_ : Unit) => false) = true) :
    ∃ vid, st.internMap[a]? = some vid ∧ st.prodSet.contains (vid, qi) = true := by
  revert h
  cases hm : st.internMap[a]? with
  | none => intro h; cases h
  | some vid => intro h; exact ⟨vid, rfl, h⟩

/-! ## Section 5: Rule 1b (linear branch sums) -/

theorem candJp_fst (le : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat)) (bid sid : Nat)
    (negCols : Array Nat) (st : BuildState) (ch : Bool) :
    (candJp le bid sid negCols () st ch).run.value.1 = st := by
  unfold candJp
  dsimp only
  split <;> rfl

theorem candBody_sound {one : Affine} (hone : one = Affine.constant 1) (cand : Affine)
    (hc : ev ρ cand = 0) (s : BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool)
    (hs : RowSound ρ s.1) : Ext ρ s.1 (candBody one cand s).run.value.1 := by
  obtain ⟨st, le, ch⟩ := s
  dsimp only at hs ⊢
  unfold candBody
  dsimp only
  split
  · have hb : ev ρ (one.sub cand) = 1 := by rw [hone, ev_sub, ev_one, hc, P_eq]
    obtain ⟨h1, hget, hlt⟩ := Ext.intern (Ext.refl hs) (one.sub cand)
    generalize internSt st (one.sub cand) = r at h1 hget hlt ⊢
    obtain ⟨bid, st1⟩ := r
    dsimp only at h1 hget hlt ⊢
    split
    · exact h1.setBool bid (by rw [hget, hb]; exact Or.inr rfl)
    · exact h1
  · split
    · refine id_run_bind_of (R := fun _ => True)
        (Q := fun r : ForInStep (BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool) =>
          Ext ρ st r.value.1) trivial ?_
      intro r _
      obtain ⟨pos, neg, ok⟩ := r
      dsimp only
      split
      · split
        · rename_i s
          generalize hD : internSt.match_1 (fun (_ : Option Nat) => Option Nat)
            st.internMap[Affine.mainCur s]?
            (fun (id : Nat) => if st.isBool[id]! = true then some id else none)
            (fun (_ : Unit) => none) = sidOpt
          have hsb : ∀ sid, sidOpt = some sid → IsB (ρ s % GOLDILOCKS_P_NAT) := by
            intro sid hsid
            rw [← hD] at hsid
            revert hsid
            cases hm : st.internMap[Affine.mainCur s]? with
            | none => intro hsid; cases hsid
            | some id =>
              intro hsid
              dsimp only at hsid
              split at hsid
              · rename_i hb
                exact hs.boolCol hm hb
              · cases hsid
          split
          · rename_i sid hsid
            have hsB := hsb sid (Prod.mk.inj hsid).1
            have hev : IsB (ev ρ ((Affine.mainCur s).sub cand)) := by
              rw [ev_sub, ev_mainCur, hc, P_eq]
              unfold IsB at hsB ⊢
              rw [P_eq] at hsB
              omega
            obtain ⟨h1, hget, hlt⟩ := Ext.intern (Ext.refl hs) ((Affine.mainCur s).sub cand)
            generalize internSt st ((Affine.mainCur s).sub cand) = r at h1 hget hlt ⊢
            obtain ⟨bid, st1⟩ := r
            dsimp only at h1 hget hlt ⊢
            split
            · rw [candJp_fst]
              exact h1.setBool bid (by rw [hget]; exact hev)
            · rw [candJp_fst]
              exact h1
          · exact Ext.refl hs
        · exact Ext.refl hs
      · exact Ext.refl hs
    · exact Ext.refl hs

theorem rule1bBody_sound {one : Affine} (hone : one = Affine.constant 1) (lz : Affine)
    (hlz : ev ρ lz = 0) (s : BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool)
    (hs : RowSound ρ s.1) : Ext ρ s.1 (rule1bBody one lz s).run.value.1 := by
  obtain ⟨st, le, ch⟩ := s
  dsimp only at hs ⊢
  unfold rule1bBody
  dsimp only
  have hd : ev ρ ((dropZeroVarsOpt lz st.zeroVars).getD lz) = 0 := by
    rw [ev_dropZeroVarsOpt ρ lz _ hs.zeros]; exact hlz
  refine id_run_bind_of
    (R := fun r : BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool => Ext ρ st r.1)
    (Q := fun r : ForInStep (BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool) =>
      Ext ρ st r.value.1) ?_ ?_
  · refine forIn_array_inv
      (fun r : BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool => Ext ρ st r.1)
      _ _ _ (Ext.refl hs) ?_
    intro cand hcand r hr
    have hcz : ev ρ cand = 0 := by
      simp at hcand
      rcases hcand with rfl | rfl
      · exact hd
      · rw [ev_neg, hd, P_eq]
    exact Ext.trans hr (candBody_sound hone cand hcz r hr.1)
  · intro r hr
    exact hr

/-! ## Section 6: Rules 2 and 2b (boolean self-cancellation, product-zero term cancellation) -/

theorem rule2_key {one pa pAff q : Affine} (hone : one = Affine.constant 1)
    (hb : IsB (ev ρ pa)) (hpa : pa = pAff ∨ pa = pAff.neg) (hz : ev ρ pAff = 0 ∨ ev ρ q = 0) :
    (ev ρ pa = 0 ∨ ev ρ ((one.sub pa).sub q) = 0) ∧
      (ev ρ pa = 0 ∨ ev ρ ((one.sub pa).add q) = 0) := by
  subst hone
  have e1 := ev_sub ρ ((Affine.constant 1).sub pa) q
  have e2 := ev_add ρ ((Affine.constant 1).sub pa) q
  have e3 := ev_sub ρ (Affine.constant 1) pa
  rw [ev_one] at e3
  have hA := ev_lt ρ pAff
  have hQ := ev_lt ρ q
  have hP := ev_lt ρ pa
  have hrel : ev ρ pa = ev ρ pAff ∨ ev ρ pa = (GOLDILOCKS_P_NAT - ev ρ pAff) % GOLDILOCKS_P_NAT := by
    rcases hpa with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (ev_neg ρ pAff)
  unfold IsB at hb
  rw [e1, e2, e3]
  rw [P_eq] at *
  omega

theorem rule2Body_sound {st : BuildState} (h : RowSound ρ st) {one : Affine}
    (hone : one = Affine.constant 1) (x : Nat × Nat) (hx : x ∈ st.prodPairs.toList)
    (np : Array (Affine × Affine)) (hnp : NPSound ρ np) :
    NPSound ρ (rule2Body one st x np).run.value := by
  obtain ⟨pi, qi⟩ := x
  have hp := (h.pairs _ hx).2.2
  dsimp only at hp
  unfold rule2Body
  dsimp only
  split
  · exact hnp
  · split
    · exact hnp
    · generalize hD : (if st.isBool[pi]! = true then some st.affs[pi]! else
          internSt.match_1 (fun (_ : Option Nat) => Option Affine)
            st.internMap[Affine.neg st.affs[pi]!]?
            (fun (id : Nat) => if st.isBool[id]! = true then some (Affine.neg st.affs[pi]!) else none)
            (fun (_ : Unit) => none)) = pPos
      split
      · rename_i pa
        have hpos : IsB (ev ρ pa) ∧ (pa = st.affs[pi]! ∨ pa = st.affs[pi]!.neg) := by
          revert hD
          split
          · rename_i hb
            intro hD
            cases hD
            exact ⟨h.bools pi hb, Or.inl rfl⟩
          · cases hm : st.internMap[Affine.neg st.affs[pi]!]? with
            | none => intro hD; cases hD
            | some id =>
              intro hD
              dsimp only at hD
              split at hD
              · rename_i hb
                cases hD
                exact ⟨h.bool_of_intern hm hb, Or.inr rfl⟩
              · cases hD
        obtain ⟨hk1, hk2⟩ := rule2_key hone hpos.1 hpos.2 hp
        repeat' split
        all_goals first | exact hnp | exact hnp.push hk1 | exact hnp.push hk2
      · exact hnp

theorem zwvBody_sound {st : BuildState} (h : RowSound ρ st) (x : Nat × Nat)
    (hx : x ∈ st.prodPairs.toList) (z : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat))
    (hz : MapSetInv z (fun pi col => ev ρ st.affs[pi]! = 0 ∨ ρ col % GOLDILOCKS_P_NAT = 0)) :
    MapSetInv (zwvBody st x z).run.value
      (fun pi col => ev ρ st.affs[pi]! = 0 ∨ ρ col % GOLDILOCKS_P_NAT = 0) := by
  obtain ⟨pi, qi⟩ := x
  have hp := (h.pairs _ hx).2.2
  dsimp only at hp
  unfold zwvBody
  dsimp only
  split
  · rename_i col hcol
    refine MapSetInv.insert_getD hz pi col ?_
    rcases hp with hp | hp
    · exact Or.inl hp
    · exact Or.inr (singleVar_zero hcol hp)
  · exact hz

theorem rule2bBody_sound {st : BuildState} (h : RowSound ρ st)
    {zwv : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat)}
    (hz : MapSetInv zwv (fun pi col => ev ρ st.affs[pi]! = 0 ∨ ρ col % GOLDILOCKS_P_NAT = 0))
    (x : Nat × Nat) (hx : x ∈ st.prodPairs.toList) (np : Array (Affine × Affine))
    (hnp : NPSound ρ np) : NPSound ρ (rule2bBody st zwv x np).run.value := by
  obtain ⟨pi, qi⟩ := x
  have hp := (h.pairs _ hx).2.2
  dsimp only at hp
  unfold rule2bBody
  dsimp only
  split
  · rename_i zcols hzc
    obtain ⟨_, hzR⟩ := hz.val pi zcols hzc
    repeat' split
    all_goals first
      | exact hnp
      | (refine hnp.push ?_
         by_cases h0 : ev ρ st.affs[pi]! = 0
         · exact Or.inl h0
         · right
           have hq : ev ρ st.affs[qi]! = 0 := by
             rcases hp with hp | hp
             · exact absurd hp h0
             · exact hp
           rw [ev_filter]
           · exact hq
           · intro t _ hk
             obtain ⟨k, v⟩ := t
             simp only [Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq] at hk
             have hcol : ρ (k / 2) % GOLDILOCKS_P_NAT = 0 := by
               rcases hzR _ hk.2 with h' | h'
               · exact absurd h' h0
               · exact h'
             simp only [termVal, hk.1, ↓reduceIte]
             rw [Nat.mul_mod, hcol, Nat.mul_zero, Nat.zero_mod])
  · exact hnp

/-- Close an `Ext` goal whose state is `h`'s state, optionally extended by the pair `(i, j)` and
then `(j, i)` (`dsimp`-flattened record updates are accepted up to definitional equality). -/
syntax "ext_two " term:max term:max term:max term:max term:max term:max term:max : tactic
macro_rules
  | `(tactic| ext_two $h $i $j $hi $hj $hz $hz') => `(tactic| first
      | exact $h
      | exact Ext.insertPair $h $i $j $hi $hj $hz
      | exact Ext.insertPair $h $j $i $hj $hi $hz'
      | exact Ext.insertPair (Ext.insertPair $h $i $j $hi $hj $hz) $j $i $hj $hi $hz')

/-- Close an `Ext` goal whose state is `h`'s state with optional boolean marks at `i`, then `j`. -/
syntax "ext_bools " term:max term:max term:max term:max term:max : tactic
macro_rules
  | `(tactic| ext_bools $h $i $hi $j $hj) => `(tactic| first
      | exact $h
      | exact Ext.setBool $h $i $hi
      | exact Ext.setBool $h $j $hj
      | exact Ext.setBool (Ext.setBool $h $i $hi) $j $hj)

/-! ## Section 7: Rule 2c (exhaustive boolean sums) -/

theorem r2cJp_fst (le : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat)) (bAff : Affine) (bid : Nat)
    (st : BuildState) (ch : Bool) : (r2cJp le bAff bid () st ch).run.value.1 = st := rfl

theorem rule2c_bool {st : BuildState} (_h : RowSound ρ st) {qi : Nat} {b : Affine}
    (hrel : ev ρ st.affs[qi]! = 0 → ev ρ b = 1) (f : Nat × Nat → Bool)
    (hguard : ¬(b.c != 0 || decide (b.terms.size < 2) || !b.terms.all f) = true)
    (hf' : ∀ k v, f (k, v) = true → k % 2 = 0 ∧ v = 1)
    (g : Nat × Nat → Bool) (hg : b.terms.all g = true)
    (hg' : ∀ k v, g (k, v) = true →
      IsB (ρ (k / 2) % GOLDILOCKS_P_NAT) ∧
        (ρ (k / 2) % GOLDILOCKS_P_NAT = 0 ∨ ev ρ st.affs[qi]! = 0)) :
    IsB (ev ρ b) := by
  have hc : b.c = 0 := by
    apply Classical.byContradiction; intro hne
    exact hguard (by simp [hne])
  have hf : b.terms.all f = true := by
    apply Classical.byContradiction; intro hne
    simp only [Bool.not_eq_true] at hne
    exact hguard (by simp [hne])
  by_cases h1 : ev ρ b = 1
  · exact Or.inr h1
  · left
    have hall : ∀ t ∈ b.terms.toList, t.1 % 2 = 0 ∧ t.2 = 1 := fun t ht => by
      obtain ⟨k, v⟩ := t
      exact hf' k v (Array.all_eq_true_iff_forall_mem.mp hf (k, v) (Array.mem_toList_iff.mp ht))
    have hzero : ∀ t ∈ b.terms.toList, ρ (t.1 / 2) % GOLDILOCKS_P_NAT = 0 := fun t ht => by
      obtain ⟨k, v⟩ := t
      have := (hg' k v (Array.all_eq_true_iff_forall_mem.mp hg (k, v)
        (Array.mem_toList_iff.mp ht))).2
      rcases this with h' | h'
      · exact h'
      · exact absurd (hrel h') h1
    rw [ev_uniform_sum ρ b 1 hc hall, Nat.one_mul]
    apply list_sum_mod_zero
    intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    rw [hzero t ht]
    rfl

theorem rule2cBody_sound {one : Affine} (hone : one = Affine.constant 1) (qi : Nat)
    (s : BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool) (hs : RowSound ρ s.1) :
    Ext ρ s.1 (rule2cBody one qi s).run.value.1 := by
  obtain ⟨st, le, ch⟩ := s
  dsimp only at hs ⊢
  unfold rule2cBody
  dsimp only
  have hrel : ev ρ st.affs[qi]! = 0 → ev ρ (if (st.affs[qi]!.c == GOLDILOCKS_P_MINUS_1) = true then
      one.add st.affs[qi]! else one.sub st.affs[qi]!) = 1 := by
    intro h0
    split
    · rw [hone, ev_add, ev_one, h0, P_eq]
    · rw [hone, ev_sub, ev_one, h0, P_eq]
  generalize (if (st.affs[qi]!.c == GOLDILOCKS_P_MINUS_1) = true then
      one.add st.affs[qi]! else one.sub st.affs[qi]!) = b at hrel ⊢
  split
  · exact Ext.refl hs
  · rename_i hguard
    generalize internSt.match_1 (fun (_ : Option Nat) => Bool) st.internMap[b]?
      (fun (bid : Nat) => st.isBool[bid]!) (fun (_ : Unit) => false) = ab
    split
    · exact Ext.refl hs
    · split
      · rename_i hallOk
        have hB : IsB (ev ρ b) := by
          refine rule2c_bool hs hrel _ hguard (fun k v hkv => ?_) _ hallOk (fun k v hkv => ?_)
          · simp only [Bool.and_eq_true, beq_iff_eq] at hkv
            exact hkv
          · simp only [Bool.and_eq_true, Bool.or_eq_true] at hkv
            obtain ⟨hv, hq⟩ := hkv
            obtain ⟨vid, hm, hb⟩ := boolLookup_true _ hv
            refine ⟨hs.boolCol hm hb, ?_⟩
            rcases hq with hq | hq
            · obtain ⟨vid', hm', hc'⟩ := pairLookup_true _ qi hq
              have := hs.pair_of_contains hc'
              rwa [hs.aff_of_intern hm', ev_mainCur] at this
            · obtain ⟨vid', hm', hc'⟩ := pairLookup_true _ qi hq
              have := hs.pair_of_contains hc'
              rw [hs.aff_of_intern hm', ev_neg, ev_mainCur] at this
              rcases this with h' | h'
              · left
                have hlt : ρ (k / 2) % GOLDILOCKS_P_NAT < GOLDILOCKS_P_NAT :=
                  Nat.mod_lt _ (by rw [P_eq]; omega)
                rw [P_eq] at *
                omega
              · exact Or.inr h'
        obtain ⟨h1, hget, hlt⟩ := Ext.intern (Ext.refl hs) b
        generalize internSt st b = r at h1 hget hlt ⊢
        obtain ⟨bid, st1⟩ := r
        dsimp only at h1 hget hlt ⊢
        split
        · rw [r2cJp_fst]
          exact h1.setBool bid (by rw [hget]; exact hB)
        · rw [r2cJp_fst]
          exact h1
      · exact Ext.refl hs

/-! ## Section 8: Recording, Projection (0b) and `zwoCols`-Boolean (3b) Loops -/

theorem recBody_sound {s0 : BuildState} (x : Affine × Affine) (hx : ev ρ x.1 = 0 ∨ ev ρ x.2 = 0)
    (s : BuildState × Bool) (hs : Ext ρ s0 s.1) : Ext ρ s0 (recBody x s).run.value.1 := by
  obtain ⟨a, b⟩ := x
  obtain ⟨st, ch⟩ := s
  dsimp only at hx hs
  have hr := hs.recordPair a b hx
  unfold recBody
  dsimp only
  generalize recordPairSt st a b = r at hr ⊢
  obtain ⟨f, st'⟩ := r
  exact hr

theorem droppedPairsBody_sound {st : BuildState} (h : RowSound ρ st) (idx : Nat)
    (np : Array (Affine × Affine)) (hnp : NPSound ρ np) :
    NPSound ρ (droppedPairsBody st idx np).run.value := by
  unfold droppedPairsBody
  dsimp only
  have hpair := h.pairAt idx
  generalize st.prodPairs[idx]! = pr at hpair ⊢
  obtain ⟨pi, qi⟩ := pr
  dsimp only at hpair ⊢
  have hda := ev_dropZeroVarsOpt ρ st.affs[pi]! st.zeroVars h.zeros
  have hdb := ev_dropZeroVarsOpt ρ st.affs[qi]! st.zeroVars h.zeros
  have hk : ev ρ ((dropZeroVarsOpt st.affs[pi]! st.zeroVars).getD st.affs[pi]!) = 0 ∨
      ev ρ ((dropZeroVarsOpt st.affs[qi]! st.zeroVars).getD st.affs[qi]!) = 0 := by
    rw [hda, hdb]; exact hpair.2.2
  repeat' split
  all_goals first | exact hnp | exact hnp.push hk

theorem droppedBoolsBody_sound {st : BuildState} (h : RowSound ρ st) (id : Nat)
    (arr : Array Affine) (harr : ∀ a ∈ arr.toList, IsB (ev ρ a)) :
    ∀ a ∈ (droppedBoolsBody st id arr).run.value.toList, IsB (ev ρ a) := by
  unfold droppedBoolsBody
  dsimp only
  split
  · exact harr
  · rename_i hb
    have hb' : st.isBool[id]! = true := by simpa using hb
    split
    · rename_i da hda
      have hev : IsB (ev ρ da) := by
        rw [ev_dropZeroVarsOpt_some ρ _ _ _ h.zeros hda]
        exact h.bools id hb'
      repeat' split
      all_goals first
        | exact harr
        | (intro a ha
           have ha' : a ∈ (arr.push da).toList := ha
           rw [Array.toList_push, List.mem_append, List.mem_singleton] at ha'
           rcases ha' with ha' | rfl
           · exact harr a ha'
           · exact hev)
    · exact harr

theorem droppedBoolsRecBody_sound {s0 : BuildState} (da : Affine) (hda : IsB (ev ρ da))
    (s : BuildState × Bool) (hs : Ext ρ s0 s.1) : Ext ρ s0 (droppedBoolsRecBody da s).run.value.1 := by
  obtain ⟨st, ch⟩ := s
  dsimp only at hs
  obtain ⟨h1, hget, hlt⟩ := hs.intern da
  unfold droppedBoolsRecBody
  dsimp only
  generalize internSt st da = r at h1 hget hlt ⊢
  obtain ⟨did, st1⟩ := r
  dsimp only at h1 hget hlt ⊢
  split
  · exact h1.setBool did (by rw [hget]; exact hda)
  · exact h1

/-- Pending `(sid, bid)` pairs of rule 3b: both boolean, `bid ≤ sid`. -/
def ZBSound (ρ : Nat → Nat) (st : BuildState) (zb : Array (Nat × Nat)) : Prop :=
  ∀ p ∈ zb.toList, p.1 < st.affs.size ∧ p.2 < st.affs.size ∧ IsB (ev ρ st.affs[p.1]!) ∧
    IsB (ev ρ st.affs[p.2]!) ∧ (ev ρ st.affs[p.1]! = 0 → ev ρ st.affs[p.2]! = 0)

theorem zwoBidBody_sound {st : BuildState} (h : RowSound ρ st) {s : Nat}
    {zset : Std.HashSet.Raw Nat} {sid : Nat} (hsid : st.internMap[Affine.mainCur s]? = some sid)
    (hsb : st.isBool[sid]! = true)
    (hz : ∀ c, zset.contains c = true → ρ s % GOLDILOCKS_P_NAT = 0 → ρ c % GOLDILOCKS_P_NAT = 0)
    (bid : Nat) (zb : Array (Nat × Nat)) (hzb : ZBSound ρ st zb) :
    ZBSound ρ st (zwoBidBody st s zset sid bid zb).run.value := by
  unfold zwoBidBody
  dsimp only
  split
  · rename_i hc
    have hbb : st.isBool[bid]! = true := ((Bool.and_eq_true _ _).mp hc).1
    split
    · rename_i hc2
      split
      · rename_i hall
        intro p hp
        have hp' : p ∈ (zb.push (sid, bid)).toList := hp
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at hp'
        rcases hp' with hp' | rfl
        · exact hzb p hp'
        · have hsidA := h.aff_of_intern hsid
          refine ⟨(h.bs.intern_sound _ _ hsid).1, ?_, ?_, h.bools bid hbb, ?_⟩
          · have := lt_of_getElem!_true hbb
            rw [h.bs.boolSz] at this
            exact this
          · show IsB (ev ρ st.affs[sid]!)
            rw [hsidA, ev_mainCur]
            exact h.boolCol hsid hsb
          · intro h0
            change ev ρ st.affs[sid]! = 0 at h0
            rw [hsidA, ev_mainCur] at h0
            exact terms_ev_zero _ (beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hc2).1) _ hall
              (fun k v hkv => by
                simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hkv
                refine ⟨hkv.1, ?_⟩
                rcases hkv.2 with h' | h'
                · rw [h']; exact h0
                · exact hz _ h' h0)
      · exact hzb
    · exact hzb
  · exact hzb

theorem zwoBoolsBody_sound {st : BuildState} (h : RowSound ρ st)
    {zwo : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat)} (hzwo : ZwoSound ρ zwo) (curLen : Nat)
    (s : Nat) (zset : Std.HashSet.Raw Nat) (hx : zwo[s]? = some zset) (zb : Array (Nat × Nat))
    (hzb : ZBSound ρ st zb) : ZBSound ρ st (zwoBoolsBody st curLen (s, zset) zb).run.value := by
  obtain ⟨_, hzR⟩ := hzwo.val s zset hx
  unfold zwoBoolsBody
  dsimp only
  split
  · rename_i sid hsid
    split
    · rename_i hsb
      refine id_run_bind_of (R := ZBSound ρ st)
        (Q := fun r : ForInStep (Array (Nat × Nat)) => ZBSound ρ st r.value) ?_ ?_
      · exact forIn_range_inv (ZBSound ρ st) _ _ _ hzb
          (fun bid _ zb' hzb' => zwoBidBody_sound h hsid hsb hzR bid zb' hzb')
      · intro r hr
        exact hr
    · exact hzb
  · exact hzb

theorem zwoBoolsRecBody_sound {s0 : BuildState} (x : Nat × Nat)
    (hx : x.1 < s0.affs.size ∧ x.2 < s0.affs.size ∧ IsB (ev ρ s0.affs[x.1]!) ∧
      IsB (ev ρ s0.affs[x.2]!) ∧ (ev ρ s0.affs[x.1]! = 0 → ev ρ s0.affs[x.2]! = 0))
    (s : BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool) (hs : Ext ρ s0 s.1) :
    Ext ρ s0 (zwoBoolsRecBody x s).run.value.1 := by
  obtain ⟨sid, bid⟩ := x
  obtain ⟨st, le, ch⟩ := s
  dsimp only at hx hs
  obtain ⟨hsl, hbl, hSb, hBb, himp⟩ := hx
  have hsa := hs.aff hsl
  have hba := hs.aff hbl
  have hd : IsB (ev ρ (st.affs[sid]!.sub st.affs[bid]!)) ∧
      (ev ρ st.affs[bid]! = 0 ∨ ev ρ (st.affs[sid]!.sub st.affs[bid]!) = 0) := by
    rw [ev_sub, hsa.2, hba.2]
    have := ev_lt ρ s0.affs[sid]!
    have := ev_lt ρ s0.affs[bid]!
    unfold IsB at *
    rw [P_eq] at *
    omega
  unfold zwoBoolsRecBody
  dsimp only
  split
  · obtain ⟨h1, hm1, hget, hlt⟩ := internSt_sound hs.1 (st.affs[sid]!.sub st.affs[bid]!)
    have h1' : Ext ρ s0 (internSt st (st.affs[sid]!.sub st.affs[bid]!)).2 := ⟨h1, hs.2.trans hm1⟩
    generalize internSt st (st.affs[sid]!.sub st.affs[bid]!) = r at h1 hm1 hget hlt h1' ⊢
    obtain ⟨did, st1⟩ := r
    dsimp only at h1 hm1 hget hlt h1' ⊢
    have hb1 := hm1.affs bid hba.1
    have hbl1 : bid < st1.affs.size := hb1.1
    have hev : IsB (ev ρ st1.affs[did]!) := by rw [hget]; exact hd.1
    have hz1 : ev ρ st1.affs[bid]! = 0 ∨ ev ρ st1.affs[did]! = 0 := by
      rw [hb1.2, hget]; exact hd.2
    have hz2 : ev ρ st1.affs[did]! = 0 ∨ ev ρ st1.affs[bid]! = 0 := hz1.symm
    repeat' split
    all_goals first | ext_two h1' bid did hbl1 hlt hz1 hz2 | ext_two (Ext.setBool h1' did hev) bid did hbl1 hlt hz1 hz2
  · exact hs

/-! ## Section 9: Rule 3 (disjoint sums, inverse split, activated complements) -/

theorem rule3QJp_sound {s0 : BuildState} {a qCand : Affine} (aid : Nat) (hA : IsB (ev ρ a))
    (hAQ : ev ρ a = 1 ∨ ev ρ qCand = 0) (st : BuildState)
    (le : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat)) (ch : Bool) (hs : Ext ρ s0 st) :
    Ext ρ s0 (rule3QJp a qCand aid () st le ch).run.value.1 := by
  unfold rule3QJp
  dsimp only
  split
  · rename_i qid hqid
    split
    · rename_i hqb
      have hQ : IsB (ev ρ qCand) := hs.1.bool_of_intern hqid hqb
      have hqA : st.affs[qid]! = qCand := hs.1.aff_of_intern hqid
      have hql : qid < st.affs.size := (hs.1.bs.intern_sound _ _ hqid).1
      have hd : IsB (ev ρ (a.sub qCand)) ∧ (ev ρ qCand = 0 ∨ ev ρ (a.sub qCand) = 0) := by
        rw [ev_sub]
        have := ev_lt ρ a
        have := ev_lt ρ qCand
        unfold IsB at *
        rw [P_eq] at *
        omega
      split
      · obtain ⟨h1, hm1, hget, hlt⟩ := internSt_sound hs.1 (a.sub qCand)
        have h1' : Ext ρ s0 (internSt st (a.sub qCand)).2 := ⟨h1, hs.2.trans hm1⟩
        generalize internSt st (a.sub qCand) = r at h1 hm1 hget hlt h1' ⊢
        obtain ⟨did, st1⟩ := r
        dsimp only at h1 hm1 hget hlt h1' ⊢
        have hq1 := hm1.affs qid hql
        have hql1 : qid < st1.affs.size := hq1.1
        have hev : IsB (ev ρ st1.affs[did]!) := by rw [hget]; exact hd.1
        have hz1 : ev ρ st1.affs[qid]! = 0 ∨ ev ρ st1.affs[did]! = 0 := by
          rw [hq1.2, hqA, hget]; exact hd.2
        have hz2 : ev ρ st1.affs[did]! = 0 ∨ ev ρ st1.affs[qid]! = 0 := hz1.symm
        repeat' split
        all_goals first | ext_two h1' qid did hql1 hlt hz1 hz2 | ext_two (Ext.setBool h1' did hev) qid did hql1 hlt hz1 hz2
      · exact hs
    · exact hs
  · exact hs

theorem rule3QBody_sound {s0 : BuildState} {a : Affine} (aid : Nat) (hA : IsB (ev ρ a))
    (qCand : Affine) (hAQ : ev ρ a = 1 ∨ ev ρ qCand = 0)
    (s : BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool) (hs : Ext ρ s0 s.1) :
    Ext ρ s0 (rule3QBody a aid qCand s).run.value.1 := by
  obtain ⟨st, le, ch⟩ := s
  dsimp only at hs
  have hjp := rule3QJp_sound (s0 := s0) aid hA hAQ
  unfold rule3QBody
  dsimp only
  split
  · exact hs
  · split
    · split
      · rename_i bid hbid
        split
        · rename_i hbb
          have hB : IsB (ev ρ (a.sub qCand)) := hs.1.bool_of_intern hbid hbb
          have hbA : st.affs[bid]! = a.sub qCand := hs.1.aff_of_intern hbid
          have hbl : bid < st.affs.size := (hs.1.bs.intern_sound _ _ hbid).1
          have hq : IsB (ev ρ qCand) ∧ (ev ρ qCand = 0 ∨ ev ρ (a.sub qCand) = 0) := by
            have e := ev_sub ρ a qCand
            have := ev_lt ρ a
            have := ev_lt ρ qCand
            unfold IsB at *
            rw [P_eq] at *
            omega
          obtain ⟨h1, hm1, hget, hlt⟩ := internSt_sound hs.1 qCand
          have h1' : Ext ρ s0 (internSt st qCand).2 := ⟨h1, hs.2.trans hm1⟩
          generalize internSt st qCand = r at h1 hm1 hget hlt h1' ⊢
          obtain ⟨qid, st1⟩ := r
          dsimp only at h1 hm1 hget hlt h1' ⊢
          have hb1 := hm1.affs bid hbl
          have hbl1 : bid < st1.affs.size := hb1.1
          have hev : IsB (ev ρ st1.affs[qid]!) := by rw [hget]; exact hq.1
          have hz1 : ev ρ st1.affs[bid]! = 0 ∨ ev ρ st1.affs[qid]! = 0 := by
            rw [hb1.2, hbA, hget]; exact hq.2.symm
          have hz2 : ev ρ st1.affs[qid]! = 0 ∨ ev ρ st1.affs[bid]! = 0 := hz1.symm
          repeat' split
          all_goals first
            | ext_two h1' qid bid hlt hbl1 hz2 hz1
            | ext_two (Ext.setBool h1' qid hev) qid bid hlt hbl1 hz2 hz1
            | (apply hjp; first
                | ext_two h1' qid bid hlt hbl1 hz2 hz1
                | ext_two (Ext.setBool h1' qid hev) qid bid hlt hbl1 hz2 hz1)
        · exact hjp _ _ _ hs
      · exact hjp _ _ _ hs
    · exact hjp _ _ _ hs

theorem rule3Act_sound {s0 : BuildState} {one pAff qAff : Affine}
    (hone : one = Affine.constant 1) (pc qc : Nat) (hpq : ev ρ pAff = 0 ∨ ev ρ qAff = 0)
    (st : BuildState) (le : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat)) (ch : Bool)
    (hs : Ext ρ s0 st) : Ext ρ s0 (rule3Act one pAff qAff pc qc () st le ch).run.value.1 := by
  unfold rule3Act
  dsimp only
  have haP : ∀ a, (a = one.sub pAff ∨ a = one.add pAff) → (ev ρ a = 1 ↔ ev ρ pAff = 0) := by
    intro a ha
    have := ev_lt ρ pAff
    rcases ha with rfl | rfl
    · rw [hone, ev_sub, ev_one]; rw [P_eq] at *; omega
    · rw [hone, ev_add, ev_one]; rw [P_eq] at *; omega
  have haP' := haP (if (pc == 1) = true then one.sub pAff else one.add pAff)
    (by split <;> simp)
  generalize (if (pc == 1) = true then one.sub pAff else one.add pAff) = a at haP' ⊢
  split
  · split
    · split
      · rename_i aid haid
        split
        · rename_i hab
          have hA : IsB (ev ρ a) := hs.1.bool_of_intern haid hab
          refine id_run_bind_of
            (R := fun r : BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool =>
              Ext ρ s0 r.1)
            (Q := fun r : ForInStep (BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool) =>
              Ext ρ s0 r.value.1) ?_ ?_
          · refine forIn_array_inv
              (fun r : BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool => Ext ρ s0 r.1)
              _ _ _ hs ?_
            intro qCand hq r hr
            have hAQ : ev ρ a = 1 ∨ ev ρ qCand = 0 := by
              simp at hq
              rcases hpq with h0 | h0
              · exact Or.inl (haP'.mpr h0)
              · right
                rcases hq with rfl | rfl
                · exact h0
                · rw [ev_neg, h0, P_eq]
            exact rule3QBody_sound aid hA qCand hAQ r hr
          · intro r hr
            exact hr
        · exact hs
      · exact hs
    · exact hs
  · exact hs

theorem rule3Diff_sound {s0 : BuildState} {pAff qAff : Affine} {pi : Nat}
    (hpi : pi < s0.affs.size) (hpA : s0.affs[pi]! = pAff) (hpq : ev ρ pAff = 0 ∨ ev ρ qAff = 0)
    {jp : Unit → BuildState → Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) → Bool →
      Id (ForInStep (BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool))}
    (hjp : ∀ st le ch, Ext ρ s0 st → Ext ρ s0 (jp () st le ch).run.value.1)
    (st : BuildState) (le : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat)) (ch : Bool)
    (hs : Ext ρ s0 st) : Ext ρ s0 (rule3Diff pAff qAff pi jp () st le ch).run.value.1 := by
  unfold rule3Diff
  dsimp only
  split
  · split
    · rename_i sid hsid
      split
      · rename_i hsb
        have hD : IsB (ev ρ (pAff.sub qAff)) := hs.1.bool_of_intern hsid hsb
        have hk : IsB (ev ρ pAff) ∧ IsB (ev ρ qAff.neg) := by
          have e := ev_sub ρ pAff qAff
          have e2 := ev_neg ρ qAff
          have := ev_lt ρ pAff
          have := ev_lt ρ qAff
          unfold IsB at *
          rw [P_eq] at *
          omega
        obtain ⟨h1, hget, hlt⟩ := hs.intern qAff.neg
        generalize internSt st qAff.neg = r at h1 hget hlt ⊢
        obtain ⟨nqid, st1⟩ := r
        dsimp only at h1 hget hlt ⊢
        have hp1 := h1.aff hpi
        have hev1 : IsB (ev ρ st1.affs[pi]!) := by rw [hp1.2, hpA]; exact hk.1
        have hev2 : IsB (ev ρ st1.affs[nqid]!) := by rw [hget]; exact hk.2
        repeat' split
        all_goals (apply hjp; ext_bools h1 pi hev1 nqid hev2)
      · exact hjp _ _ _ hs
    · exact hjp _ _ _ hs
  · exact hjp _ _ _ hs

theorem rule3Sum_sound {s0 : BuildState} {pAff qAff : Affine} {pi qi : Nat}
    (hpi : pi < s0.affs.size) (hpA : s0.affs[pi]! = pAff)
    (hqi : qi < s0.affs.size) (hqA : s0.affs[qi]! = qAff)
    (hpq : ev ρ pAff = 0 ∨ ev ρ qAff = 0)
    {jp : Unit → BuildState → Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) → Bool →
      Id (ForInStep (BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool))}
    (hjp : ∀ st le ch, Ext ρ s0 st → Ext ρ s0 (jp () st le ch).run.value.1)
    (st : BuildState) (le : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat)) (ch : Bool)
    (hs : Ext ρ s0 st) : Ext ρ s0 (rule3Sum pAff qAff pi qi jp () st le ch).run.value.1 := by
  have hdiff := rule3Diff_sound hpi hpA hpq hjp
  unfold rule3Sum
  dsimp only
  split
  · split
    · rename_i sid hsid
      split
      · rename_i hsb
        have hS : IsB (ev ρ (pAff.add qAff)) := hs.1.bool_of_intern hsid hsb
        have hk : IsB (ev ρ pAff) ∧ IsB (ev ρ qAff) := by
          have e := ev_add ρ pAff qAff
          have := ev_lt ρ pAff
          have := ev_lt ρ qAff
          unfold IsB at *
          rw [P_eq] at *
          omega
        have hp1 := hs.aff hpi
        have hq1 := hs.aff hqi
        have hev1 : IsB (ev ρ st.affs[pi]!) := by rw [hp1.2, hpA]; exact hk.1
        have hev2 : IsB (ev ρ st.affs[qi]!) := by rw [hq1.2, hqA]; exact hk.2
        repeat' split
        all_goals (apply hdiff; ext_bools hs pi hev1 qi hev2)
      · exact hdiff _ _ _ hs
    · exact hdiff _ _ _ hs
  · exact hdiff _ _ _ hs

theorem posId_spec {st : BuildState} (h : RowSound ρ st) {i j : Nat}
    (hD : (if st.isBool[i]! = true then some i else
      internSt.match_1 (fun (_ : Option Nat) => Option Nat) st.internMap[Affine.neg st.affs[i]!]?
        (fun (id : Nat) => if st.isBool[id]! = true then some id else none)
        (fun (_ : Unit) => none)) = some j) :
    IsB (ev ρ st.affs[j]!) ∧ (st.affs[j]! = st.affs[i]! ∨ st.affs[j]! = st.affs[i]!.neg) := by
  revert hD
  split
  · rename_i hb
    intro hD
    cases hD
    exact ⟨h.bools _ hb, Or.inl rfl⟩
  · cases hm : st.internMap[Affine.neg st.affs[i]!]? with
    | none => intro hD; cases hD
    | some id =>
      intro hD
      dsimp only at hD
      split at hD
      · rename_i hb
        cases hD
        exact ⟨h.bools _ hb, Or.inr (h.aff_of_intern hm)⟩
      · cases hD

theorem rule3Body_sound {st : BuildState} (hs : RowSound ρ st) {one : Affine}
    (hone : one = Affine.constant 1) (idx : Nat) (le : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat))
    (ch : Bool) : Ext ρ st (rule3Body one idx (st, le, ch)).run.value.1 := by
  have hpair := hs.pairAt idx
  unfold rule3Body
  dsimp only
  generalize st.prodPairs[idx]! = pr at hpair ⊢
  obtain ⟨pi, qi⟩ := pr
  dsimp only at hpair ⊢
  obtain ⟨hpi, hqi, hpq⟩ := hpair
  have hact := rule3Act_sound (s0 := st) hone (st.affs[pi]!.c) (st.affs[qi]!.c) hpq
  have hsum := rule3Sum_sound (s0 := st) hpi rfl hqi rfl hpq hact
  split
  · generalize hP : (if st.isBool[pi]! = true then some pi else
        internSt.match_1 (fun (_ : Option Nat) => Option Nat) st.internMap[Affine.neg st.affs[pi]!]?
          (fun (id : Nat) => if st.isBool[id]! = true then some id else none)
          (fun (_ : Unit) => none)) = paId
    generalize hQ : (if st.isBool[qi]! = true then some qi else
        internSt.match_1 (fun (_ : Option Nat) => Option Nat) st.internMap[Affine.neg st.affs[qi]!]?
          (fun (id : Nat) => if st.isBool[id]! = true then some id else none)
          (fun (_ : Unit) => none)) = qaId
    split
    · rename_i pai qai
      have hpa := posId_spec hs hP
      have hqa := posId_spec hs hQ
      have hS : IsB (ev ρ (st.affs[pai]!.add st.affs[qai]!)) := by
        have e := ev_add ρ st.affs[pai]! st.affs[qai]!
        have hA := hpa.1
        have hB := hqa.1
        have h1 : ev ρ st.affs[pai]! = 0 ∨ ev ρ st.affs[qai]! = 0 := by
          have l1 := ev_lt ρ st.affs[pi]!
          have l2 := ev_lt ρ st.affs[qi]!
          have r1 : ev ρ st.affs[pai]! = ev ρ st.affs[pi]! ∨
              ev ρ st.affs[pai]! = (GOLDILOCKS_P_NAT - ev ρ st.affs[pi]!) % GOLDILOCKS_P_NAT := by
            rcases hpa.2 with e' | e'
            · exact Or.inl (by rw [e'])
            · exact Or.inr (by rw [e', ev_neg])
          have r2 : ev ρ st.affs[qai]! = ev ρ st.affs[qi]! ∨
              ev ρ st.affs[qai]! = (GOLDILOCKS_P_NAT - ev ρ st.affs[qi]!) % GOLDILOCKS_P_NAT := by
            rcases hqa.2 with e' | e'
            · exact Or.inl (by rw [e'])
            · exact Or.inr (by rw [e', ev_neg])
          rw [P_eq] at *
          omega
        unfold IsB at *
        rw [P_eq] at *
        omega
      split
      · obtain ⟨h1, hget, hlt⟩ := (Ext.refl hs).intern (st.affs[pai]!.add st.affs[qai]!)
        generalize internSt st (st.affs[pai]!.add st.affs[qai]!) = r at h1 hget hlt ⊢
        obtain ⟨sid, st1⟩ := r
        dsimp only at h1 hget hlt ⊢
        have hev : IsB (ev ρ st1.affs[sid]!) := by rw [hget]; exact hS
        repeat' split
        all_goals (apply hsum; ext_bools h1 sid hev sid hev)
      · exact hsum _ _ _ (Ext.refl hs)
    · exact hsum _ _ _ (Ext.refl hs)
  · exact hact _ _ _ (Ext.refl hs)

/-! ## Section 10: `buildInnerStep` and `buildInnerFixpoint` -/

/-- Recorded three-factor zeros `(i0, i1, i2)`: interned ids with a vanishing factor. -/
def TriSound (ρ : Nat → Nat) (st : BuildState) (tz : Array (Nat × Nat × Nat)) : Prop :=
  ∀ t ∈ tz.toList, t.1 < st.affs.size ∧ t.2.1 < st.affs.size ∧ t.2.2 < st.affs.size ∧
    (ev ρ st.affs[t.1]! = 0 ∨ ev ρ st.affs[t.2.1]! = 0 ∨ ev ρ st.affs[t.2.2]! = 0)

theorem TriSound.mono {s s' : BuildState} {tz : Array (Nat × Nat × Nat)} (h : TriSound ρ s tz)
    (hm : BSMono s s') : TriSound ρ s' tz := by
  intro t ht
  obtain ⟨h1, h2, h3, h4⟩ := h t ht
  have e1 := hm.affs _ h1
  have e2 := hm.affs _ h2
  have e3 := hm.affs _ h3
  refine ⟨e1.1, e2.1, e3.1, ?_⟩
  rw [e1.2, e2.2, e3.2]
  exact h4

/-- Recorded linear zeros vanish on the row. -/
def LinSound (ρ : Nat → Nat) (lz : Array Affine) : Prop := ∀ l ∈ lz.toList, ev ρ l = 0

/-- Post-condition of one `buildInnerStep`: sound monotone `BuildState` and sound `zwoCols`. -/
def StepOut (ρ : Nat → Nat) (st0 : BuildState)
    (r : Bool × Nat × Nat × BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) ×
      Std.HashMap.Raw Nat (Std.HashSet.Raw Nat)) : Prop :=
  Ext ρ st0 r.2.2.2.1 ∧ ZwoSound ρ r.2.2.2.2.2

theorem stepCopy_sound (assumedOne : Option Nat) (bpl bal zf : Nat)
    (tz : Array (Nat × Nat × Nat)) (lz : Array Affine) (ifi : Bool) (pzl pbc : Nat)
    (st0 : BuildState) (le0 zwo0 : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat))
    (h : RowSound ρ st0) (hz : ZwoSound ρ zwo0) (hlz : LinSound ρ lz) (htz : TriSound ρ st0 tz) :
    StepOut ρ st0 (stepCopy assumedOne bpl bal zf tz lz ifi pzl pbc st0 le0 zwo0) := by
  unfold stepCopy
  extract_lets (config := { underBinder := false }) one st leEdges zwoCols prevZeroLen prevBoolCount changed curBoolCount jpA
  have hone : one = Affine.constant 1 := rfl
  have hjpA : ∀ (r : Unit) (s : BuildState) (pb : Nat) (ch : Bool), Ext ρ st0 s →
      StepOut ρ st0 (jpA r s pb ch).run := by
    intro r s pb ch hs
    dsimp (config := { zeta := false }) only [jpA]
    extract_lets (config := { underBinder := false }) jpB
    have hjpB : ∀ (r' : Unit) (s' : BuildState) (pz : Nat) (ch' : Bool), Ext ρ st0 s' →
        StepOut ρ st0 (jpB r' s' pz ch').run := by
      intro r' s' pz ch' hs'
      have htz' : TriSound ρ s' tz := htz.mono hs'.2
      dsimp (config := { zeta := false }) only [jpB]
      refine id_run_bind_of (R := ZwoSound ρ) (Q := StepOut ρ st0) ?_ ?_
      · exact forIn_array_inv (ZwoSound ρ) _ _ _ hz
          (fun x hx z hz' => zwoScanBody_sound hs'.1 x hx z hz')
      intro z1 hz1
      extract_lets (config := { underBinder := false }) zwo1 zwoSnap
      refine id_run_bind_of
        (R := fun p : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool => ZwoSound ρ p.1)
        (Q := StepOut ρ st0) ?_ ?_
      · refine forIn_array_inv
          (fun p : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool => ZwoSound ρ p.1)
          _ _ _ hz1 ?_
        intro x hx p hp
        obtain ⟨s1, ps⟩ := x
        exact zwoClosureBody_sound s1 ps (MapSetInv.of_toArray hz1 hx) p hp
      intro p2 hp2
      extract_lets (config := { underBinder := false }) zwo2 ch2
      refine id_run_bind_of (R := NPSound ρ) (Q := StepOut ρ st0) ?_ ?_
      · refine forIn_array_inv (NPSound ρ) _ _ _ NPSound.empty ?_
        intro t ht np hnp
        exact rule1Body_sound hs'.1 hp2 t (htz' t ht).2.2.2 np hnp
      intro np1 hnp1
      extract_lets (config := { underBinder := false }) np1'
      refine id_run_bind_of
        (R := fun p : BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool =>
          Ext ρ st0 p.1)
        (Q := StepOut ρ st0) ?_ ?_
      · refine forIn_array_inv
          (fun p : BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool => Ext ρ st0 p.1)
          _ _ _ hs' ?_
        intro l hl p hp
        exact hp.trans (rule1bBody_sound hone l (hlz l hl) p hp.1)
      intro p3 hp3
      extract_lets (config := { underBinder := false }) st3 s3 le3 ch3
      refine id_run_bind_of (R := NPSound ρ) (Q := StepOut ρ st0) ?_ ?_
      · exact forIn_array_inv (NPSound ρ) _ _ _ hnp1
          (fun x hx np hnp => rule2Body_sound hp3.1 hone x hx np hnp)
      intro np2 hnp2
      extract_lets (config := { underBinder := false }) np2' zwv0
      refine id_run_bind_of
        (R := fun z => MapSetInv z
          (fun pi col => ev ρ st3.affs[pi]! = 0 ∨ ρ col % GOLDILOCKS_P_NAT = 0))
        (Q := StepOut ρ st0) ?_ ?_
      · exact forIn_array_inv (fun z => MapSetInv z (fun pi col => ev ρ st3.affs[pi]! = 0 ∨ ρ col % GOLDILOCKS_P_NAT = 0)) _ _ _ (MapSetInv.empty _)
          (fun x hx z hz' => zwvBody_sound hp3.1 x hx z hz')
      intro zwv hzwv
      extract_lets (config := { underBinder := false }) zwv'
      refine id_run_bind_of (R := NPSound ρ) (Q := StepOut ρ st0) ?_ ?_
      · exact forIn_array_inv (NPSound ρ) _ _ _ hnp2
          (fun x hx np hnp => rule2bBody_sound hp3.1 hzwv x hx np hnp)
      intro np3 hnp3
      extract_lets (config := { underBinder := false }) np3' cs0
      refine id_run_bind_of (R := fun c : Std.HashSet.Raw Nat => c.WF) (Q := StepOut ρ st0) ?_ ?_
      · refine forIn_array_inv (fun c : Std.HashSet.Raw Nat => c.WF) _ _ _ rawSetEmpty_wf ?_
        intro x _ c hc
        obtain ⟨pi, qi⟩ := x
        unfold candSumsBody
        dsimp only
        split
        · exact hc.insert
        · exact hc
      intro cs hcs
      extract_lets (config := { underBinder := false }) cs'
      refine id_run_bind_of
        (R := fun p : BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool =>
          Ext ρ st0 p.1)
        (Q := StepOut ρ st0) ?_ ?_
      · exact forIn_set_inv
          (fun p : BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool => Ext ρ st0 p.1)
          _ hcs _ _ hp3 (fun qi _ p hp => hp.trans (rule2cBody_sound hone qi p hp.1))
      intro p4 hp4
      extract_lets (config := { underBinder := false }) st4 s4 le4 ch4 jpC
      have hjpC : ∀ (r'' : Unit) (s5 : BuildState) (ch5 : Bool), Ext ρ st0 s5 →
          StepOut ρ st0 (jpC r'' s5 ch5).run := by
        intro r'' s5 ch5 hs5
        dsimp (config := { zeta := false }) only [jpC]
        extract_lets (config := { underBinder := false }) snapLen
        refine id_run_bind_of
          (R := fun p : BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool =>
            Ext ρ st0 p.1)
          (Q := StepOut ρ st0) ?_ ?_
        · refine forIn_range_inv
            (fun p : BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool =>
              Ext ρ st0 p.1) _ _ _ hs5 ?_
          intro idx _ p hp
          obtain ⟨a, b, c⟩ := p
          exact hp.trans (rule3Body_sound hp.1 hone idx b c)
        intro p6 hp6
        extract_lets (config := { underBinder := false }) st6 s6 le6 ch6 curLen zb0
        refine id_run_bind_of (R := ZBSound ρ st6) (Q := StepOut ρ st0) ?_ ?_
        · exact forIn_map_inv (ZBSound ρ st6) _ hp2.wf _ _ (fun _ h' => by cases h')
            (fun k v hkv zb hzb => zwoBoolsBody_sound hp6.1 hp2 curLen k v hkv zb hzb)
        intro zb hzb
        extract_lets (config := { underBinder := false }) zb'
        refine id_run_bind_of
          (R := fun p : BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool =>
            Ext ρ st6 p.1)
          (Q := StepOut ρ st0) ?_ ?_
        · exact forIn_array_inv (fun p : BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool => Ext ρ st6 p.1) _ _ _ (Ext.refl hp6.1)
            (fun x hx p hp => zwoBoolsRecBody_sound x (hzb x hx) p hp)
        intro p7 hp7
        extract_lets (config := { underBinder := false }) st7 s7 le7 ch7
        exact ⟨hp6.trans hp7, hp2⟩
      clear_value jpC
      split
      · refine id_run_bind_of (R := fun p : BuildState × Bool => Ext ρ st0 p.1)
          (Q := StepOut ρ st0) ?_ ?_
        · exact forIn_array_inv (fun p : BuildState × Bool => Ext ρ st0 p.1) _ _ _ hp4 (fun x hx p hp => recBody_sound x (hnp3 x hx) p hp)
        intro p5 hp5
        extract_lets (config := { underBinder := false }) st5 ch5 st5'
        exact hjpC _ _ _ hp5.sortPairs
      · exact hjpC _ _ _ hp4
    clear_value jpB
    split
    · refine id_run_bind_of (R := NPSound ρ) (Q := StepOut ρ st0) ?_ ?_
      · exact forIn_range_inv (NPSound ρ) _ _ _ NPSound.empty
          (fun idx _ np hnp => droppedPairsBody_sound hs.1 idx np hnp)
      intro dp hdp
      extract_lets (config := { underBinder := false }) dp' jpD
      have hjpD : ∀ (r'' : Unit) (s'' : BuildState) (ch'' : Bool), Ext ρ st0 s'' →
          StepOut ρ st0 (jpD r'' s'' ch'').run := by
        intro r'' s'' ch'' hs''
        dsimp (config := { zeta := false }) only [jpD]
        extract_lets (config := { underBinder := false }) db0
        refine id_run_bind_of (R := fun arr : Array Affine => ∀ a ∈ arr.toList, IsB (ev ρ a))
          (Q := StepOut ρ st0) ?_ ?_
        · exact forIn_range_inv (fun arr : Array Affine => ∀ a ∈ arr.toList, IsB (ev ρ a)) _ _ _ (fun _ ha => by cases ha)
            (fun id _ arr harr => droppedBoolsBody_sound hs''.1 id arr harr)
        intro db hdb
        extract_lets (config := { underBinder := false }) db'
        refine id_run_bind_of (R := fun p : BuildState × Bool => Ext ρ st0 p.1)
          (Q := StepOut ρ st0) ?_ ?_
        · exact forIn_array_inv (fun p : BuildState × Bool => Ext ρ st0 p.1) _ _ _ hs''
            (fun da hda p hp => droppedBoolsRecBody_sound da (hdb da hda) p hp)
        intro p hp
        extract_lets (config := { underBinder := false }) st2 ch2
        exact hjpB _ _ _ _ hp
      clear_value jpD
      split
      · refine id_run_bind_of (R := fun p : BuildState × Bool => Ext ρ st0 p.1)
          (Q := StepOut ρ st0) ?_ ?_
        · exact forIn_array_inv (fun p : BuildState × Bool => Ext ρ st0 p.1) _ _ _ hs (fun x hx p hp => recBody_sound x (hdp x hx) p hp)
        intro p hp
        extract_lets (config := { underBinder := false }) st2 ch2
        exact hjpD _ _ _ hp
      · exact hjpD _ _ _ hs
    · exact hjpB _ _ _ _ hs
  clear_value jpA
  split
  · have hfx := discoverZeroVarsFixpoint_sound bpl lz hlz zf st false h
    have hfm := (discoverZeroVarsFixpoint_frame bpl lz zf st false).bsMono
    generalize discoverZeroVarsFixpoint bpl lz zf st false = res at hfx hfm ⊢
    obtain ⟨zAdded, st'⟩ := res
    dsimp only at hfx hfm ⊢
    split
    · exact hjpA _ _ _ _ ⟨hfx, hfm⟩
    · exact hjpA _ _ _ _ ⟨hfx, hfm⟩
  · exact hjpA _ _ _ _ (Ext.refl h)

theorem buildInnerStep_sound (assumedOne : Option Nat) (bpl bal zf : Nat)
    (tz : Array (Nat × Nat × Nat)) (lz : Array Affine) (ifi : Bool) (pzl pbc : Nat)
    (st0 : BuildState) (le0 zwo0 : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat))
    (h : RowSound ρ st0) (hz : ZwoSound ρ zwo0) (hlz : LinSound ρ lz) (htz : TriSound ρ st0 tz) :
    StepOut ρ st0 (buildInnerStep assumedOne bpl bal zf tz lz ifi pzl pbc st0 le0 zwo0) := by
  rw [buildInnerStep_eq_copy]
  exact stepCopy_sound assumedOne bpl bal zf tz lz ifi pzl pbc st0 le0 zwo0 h hz hlz htz

theorem buildInnerFixpoint_sound (assumedOne : Option Nat) (bpl bal zf : Nat)
    (tz : Array (Nat × Nat × Nat)) (lz : Array Affine) (hlz : LinSound ρ lz) :
    ∀ (fuel : Nat) (ifi : Bool) (pzl pbc : Nat) (st : BuildState)
      (le zwo : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat)),
      RowSound ρ st → ZwoSound ρ zwo → TriSound ρ st tz →
      RowSound ρ (buildInnerFixpoint assumedOne bpl bal zf tz lz fuel ifi pzl pbc st le zwo).1 ∧
        ZwoSound ρ (buildInnerFixpoint assumedOne bpl bal zf tz lz fuel ifi pzl pbc st le zwo).2.2
  | 0, _, _, _, _, _, _, h, hz, _ => ⟨h, hz⟩
  | fuel + 1, ifi, pzl, pbc, st, le, zwo, h, hz, htz => by
    unfold buildInnerFixpoint
    have hs := buildInnerStep_sound assumedOne bpl bal zf tz lz ifi pzl pbc st le zwo h hz hlz htz
    generalize buildInnerStep assumedOne bpl bal zf tz lz ifi pzl pbc st le zwo = res at hs ⊢
    obtain ⟨ch, pzl', pbc', st', le', zwo'⟩ := res
    dsimp only at hs ⊢
    split
    · exact buildInnerFixpoint_sound assumedOne bpl bal zf tz lz hlz fuel false pzl' pbc' st' le'
        zwo' hs.1.1 hs.2 (htz.mono hs.1.2)
    · exact ⟨hs.1.1, hs.2⟩

/-- info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.stepCopy_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stepCopy_sound
/-- info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.buildInnerStep_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms buildInnerStep_sound
/-- info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.buildInnerFixpoint_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms buildInnerFixpoint_sound

end Ix.Cert.ProgramBridge.DynamicMemsegCert

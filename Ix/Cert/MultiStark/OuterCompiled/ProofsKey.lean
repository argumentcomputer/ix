import Ix.Cert.MultiStark.OuterCompiled.ProofsWire

/-! # Compiled Outer Verifier Key Proofs (`Ix.Cert.MultiStark.OuterCompiled.ProofsKey`)

Exact equivalence lemmas for verifying-key decoding (`readKeyRaw32_eq`), structural validation
(`keyCheck32_eq`), and system construction (`keyToSystem32_eq`). -/

set_option autoImplicit false

namespace Ix.Cert.MultiStark.OuterCompiled

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

section Proofs

/-! ### 10.6 Key Decoding, Validation & System Construction -/

private theorem readNode32_decRel : DecRel ofNode readNode32 Wire.node := by
  intro bs pos
  unfold readNode32 Wire.node
  refine decAt_step_id (readU8_decRel bs pos) (fun h => by rw [h]) fun tag p1 _ hl1 h1 => ?_
  rw [h1]; dsimp only
  by_cases h0 : tag = 0
  · subst h0
    simp only [beq_self_eq_true, ↓reduceIte]
    refine decAt_step_u16 (fun h => by rw [h]) fun v p2 hvlt _ hl2 h2 => ?_
    rw [h2]; dsimp only
    have hord : v < Goldilocks.order := by
      have : (2 ^ 16 : Nat) < Goldilocks.order := by decide
      omega
    have hltP : UInt64.ofNat v < (0xFFFFFFFF00000001 : UInt64) := UInt64.lt_iff_toNat_lt.mpr (by
      rw [uint64_ofNat_toNat_eq, Nat.mod_eq_of_lt (by omega)]
      have : (0xFFFFFFFF00000001 : UInt64).toNat = Goldilocks.order := by decide
      omega)
    have hfelt : feltOfNat? v = some ⟨UInt64.ofNat v, hltP⟩ := by
      unfold feltOfNat? Goldilocks.ofCanonical?; simp [hord, hltP]
    rw [hfelt]
    refine ⟨?_, Nat.le_refl _, hl2, rfl⟩
    simp only [ofNode, ofG]
  · have h0b : (tag == 0) = false := beq_false_of_ne h0
    simp only [h0, h0b, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : tag = 1
    · subst h1
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [u64_eq_split_bind]
      refine decAt_step_u32W (fun h => by rw [h]) fun loN p2 hloLt _ _ h2 => ?_
      rw [h2]; dsimp only
      refine decAt_step_u32W (fun h => by rw [h]) fun hiN p3 hhiLt _ hl3 h3 => ?_
      rw [h3]; dsimp only
      have hloNat : (UInt32.ofNat loN).toNat = loN := by rw [uint32_ofNat_toNat_eq, Nat.mod_eq_of_lt hloLt]
      have hhiNat : (UInt32.ofNat hiN).toNat = hiN := by rw [uint32_ofNat_toNat_eq, Nat.mod_eq_of_lt hhiLt]
      have hsm : ((UInt32.ofNat hiN == 0) && decide (UInt32.ofNat loN < 65536)) =
          decide (loN + 4294967296 * hiN < 65536) := by
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, UInt32.lt_iff_toNat_lt, ← UInt32.toNat_inj]
        rw [hhiNat, hloNat]
        have hz : (0 : UInt32).toNat = 0 := rfl
        have h65 : (65536 : UInt32).toNat = 65536 := by decide
        rw [hz, h65]; omega
      rw [hsm]
      by_cases hlt65 : loN + 4294967296 * hiN < 65536
      · simp only [hlt65, decide_true, ↓reduceIte, Decoder.fail]; trivial
      · simp only [hlt65, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [F32.ofCanonical?_eq, ← feltOfNat?_u64, hloNat, hhiNat]
        cases feltOfNat? (loN + 4294967296 * hiN) with
        | none => trivial
        | some g => exact decAt_pure hl3 (Node.const g)
    · have h1b : (tag == 1) = false := beq_false_of_ne h1
      simp only [h1, h1b, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : tag = 2
      · subst h2; simp only [beq_self_eq_true, ↓reduceIte]
        refine decAt_step_id (readU8_decRel bs p1) (fun h => by rw [h]) fun i p2 _ hl2 h2 => ?_
        rw [h2]; exact decAt_pure hl2 (Node.pub i)
      · have h2b : (tag == 2) = false := beq_false_of_ne h2
        simp only [h2, h2b, Bool.false_eq_true, ↓reduceIte]
        by_cases h3 : tag = 3
        · subst h3; simp only [beq_self_eq_true, ↓reduceIte]; exact decAt_pure hl1 (Node.isFirstRow : Node Goldilocks)
        · have h3b : (tag == 3) = false := beq_false_of_ne h3
          simp only [h3, h3b, Bool.false_eq_true, ↓reduceIte]
          by_cases h4 : tag = 4
          · subst h4; simp only [beq_self_eq_true, ↓reduceIte]; exact decAt_pure hl1 (Node.isLastRow : Node Goldilocks)
          · have h4b : (tag == 4) = false := beq_false_of_ne h4
            simp only [h4, h4b, Bool.false_eq_true, ↓reduceIte]
            by_cases h5 : tag = 5
            · subst h5; simp only [beq_self_eq_true, ↓reduceIte]; exact decAt_pure hl1 (Node.isTransition : Node Goldilocks)
            · have h5b : (tag == 5) = false := beq_false_of_ne h5
              simp only [h5, h5b, Bool.false_eq_true, ↓reduceIte]
              by_cases h6 : tag = 6
              · subst h6; simp only [beq_self_eq_true, ↓reduceIte]
                refine decAt_step_id (readU16_decRel bs p1) (fun h => by rw [h]) fun a p2 _ _ h2 => ?_
                rw [h2]; dsimp only
                refine decAt_step_id (readU16_decRel bs p2) (fun h => by rw [h]) fun b p3 _ hl3 h3 => ?_
                rw [h3]; exact decAt_pure hl3 (Node.add a b : Node Goldilocks)
              · have h6b : (tag == 6) = false := beq_false_of_ne h6
                simp only [h6, h6b, Bool.false_eq_true, ↓reduceIte]
                by_cases h7 : tag = 7
                · subst h7; simp only [beq_self_eq_true, ↓reduceIte]
                  refine decAt_step_id (readU16_decRel bs p1) (fun h => by rw [h]) fun a p2 _ _ h2 => ?_
                  rw [h2]; dsimp only
                  refine decAt_step_id (readU16_decRel bs p2) (fun h => by rw [h]) fun b p3 _ hl3 h3 => ?_
                  rw [h3]; exact decAt_pure hl3 (Node.sub a b : Node Goldilocks)
                · have h7b : (tag == 7) = false := beq_false_of_ne h7
                  simp only [h7, h7b, Bool.false_eq_true, ↓reduceIte]
                  by_cases h8 : tag = 8
                  · subst h8; simp only [beq_self_eq_true, ↓reduceIte]
                    refine decAt_step_id (readU16_decRel bs p1) (fun h => by rw [h]) fun a p2 _ _ h2 => ?_
                    rw [h2]; dsimp only
                    refine decAt_step_id (readU16_decRel bs p2) (fun h => by rw [h]) fun b p3 _ hl3 h3 => ?_
                    rw [h3]; exact decAt_pure hl3 (Node.mul a b : Node Goldilocks)
                  · have h8b : (tag == 8) = false := beq_false_of_ne h8
                    simp only [h8, h8b, Bool.false_eq_true, ↓reduceIte]
                    by_cases h9 : tag = 9
                    · subst h9; simp only [beq_self_eq_true, ↓reduceIte]
                      refine decAt_step_id (readU16_decRel bs p1) (fun h => by rw [h]) fun a p2 _ hl2 h2 => ?_
                      rw [h2]; exact decAt_pure hl2 (Node.neg a : Node Goldilocks)
                    · have h9b : (tag == 9) = false := beq_false_of_ne h9
                      simp only [h9, h9b, Bool.false_eq_true, ↓reduceIte]
                      by_cases hv : 10 ≤ tag ∧ tag ≤ 15
                      · simp only [hv, decide_true, Bool.true_and, ↓reduceIte]
                        refine decAt_step_id (readU16_decRel bs p1) (fun h => by rw [h]) fun col p2 _ hl2 h2 => ?_
                        rw [h2]
                        exact decAt_pure hl2 (Node.var ⟨sourceOfCode ((tag - 10) / 2), (tag - 10) % 2 == 1, col⟩ : Node Goldilocks)
                      · have hvb : (decide (10 ≤ tag) && decide (tag ≤ 15)) = false := by
                          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
                        simp only [hv, hvb, Bool.false_eq_true, ↓reduceIte, Decoder.fail]; trivial

private theorem node_minBytes (l : List UInt8) (nd : Node Goldilocks) (rest : List UInt8)
    (h : Wire.node l = some (nd, rest)) : rest.length + 1 ≤ l.length := by
  unfold Wire.node at h
  simp only [bind, pure] at h
  dsimp only [Decoder.bind] at h
  cases ht : Wire.u8 l with
  | none => rw [ht] at h; cases h
  | some tp =>
    rcases tp with ⟨tag, r0⟩; rw [ht] at h; dsimp only at h
    have lt := uLEAux_minBytes 1 l tag r0 ht
    have hge : rest.length ≤ r0.length := by
      by_cases h0 : tag = 0
      · simp only [h0, ↓reduceIte, Decoder.bind] at h
        cases hu : Wire.u16 r0 with
        | none => rw [hu] at h; cases h
        | some vp =>
          rcases vp with ⟨v, r1⟩; rw [hu] at h; dsimp only at h; have l1 := uLEAux_minBytes 2 _ _ _ hu
          cases hf : feltOfNat? v with
          | none => rw [hf] at h; cases h
          | some _ => rw [hf] at h; injection h with h'; injection h' with _ hr; subst hr; omega
      · simp only [h0, ↓reduceIte] at h
        by_cases h1 : tag = 1
        · simp only [h1, ↓reduceIte, Decoder.bind] at h
          cases hu : Wire.u64 r0 with
          | none => rw [hu] at h; cases h
          | some vp =>
            rcases vp with ⟨v, r1⟩; rw [hu] at h; dsimp only at h; have l1 := uLEAux_minBytes 8 _ _ _ hu
            by_cases hsm : v < 65536
            · simp only [hsm, ↓reduceIte] at h; cases h
            · simp only [hsm, ↓reduceIte] at h
              cases hf : feltOfNat? v with
              | none => rw [hf] at h; cases h
              | some _ => rw [hf] at h; injection h with h'; injection h' with _ hr; subst hr; omega
        · simp only [h1, ↓reduceIte] at h
          by_cases h2 : tag = 2
          · simp only [h2, ↓reduceIte, Decoder.bind] at h
            cases hu : Wire.u8 r0 with
            | none => rw [hu] at h; cases h
            | some vp => rcases vp with ⟨_, r1⟩; rw [hu] at h; dsimp only at h; have l1 := uLEAux_minBytes 1 _ _ _ hu; injection h with h'; injection h' with _ hr; subst hr; omega
          · simp only [h2, ↓reduceIte] at h
            by_cases h3 : tag = 3
            · simp only [h3, ↓reduceIte] at h; injection h with h'; injection h' with _ hr; subst hr; omega
            · simp only [h3, ↓reduceIte] at h
              by_cases h4 : tag = 4
              · simp only [h4, ↓reduceIte] at h; injection h with h'; injection h' with _ hr; subst hr; omega
              · simp only [h4, ↓reduceIte] at h
                by_cases h5 : tag = 5
                · simp only [h5, ↓reduceIte] at h; injection h with h'; injection h' with _ hr; subst hr; omega
                · simp only [h5, ↓reduceIte] at h
                  by_cases h6 : tag = 6
                  · simp only [h6, ↓reduceIte, Decoder.bind] at h
                    cases hu : Wire.u16 r0 with
                    | none => rw [hu] at h; cases h
                    | some vp =>
                      rcases vp with ⟨_, r1⟩; rw [hu] at h; dsimp only at h; have l1 := uLEAux_minBytes 2 _ _ _ hu
                      cases hv : Wire.u16 r1 with
                      | none => rw [hv] at h; cases h
                      | some wp => rcases wp with ⟨_, r2⟩; rw [hv] at h; dsimp only at h; have l2 := uLEAux_minBytes 2 _ _ _ hv; injection h with h'; injection h' with _ hr; subst hr; omega
                  · simp only [h6, ↓reduceIte] at h
                    by_cases h7 : tag = 7
                    · simp only [h7, ↓reduceIte, Decoder.bind] at h
                      cases hu : Wire.u16 r0 with
                      | none => rw [hu] at h; cases h
                      | some vp =>
                        rcases vp with ⟨_, r1⟩; rw [hu] at h; dsimp only at h; have l1 := uLEAux_minBytes 2 _ _ _ hu
                        cases hv : Wire.u16 r1 with
                        | none => rw [hv] at h; cases h
                        | some wp => rcases wp with ⟨_, r2⟩; rw [hv] at h; dsimp only at h; have l2 := uLEAux_minBytes 2 _ _ _ hv; injection h with h'; injection h' with _ hr; subst hr; omega
                    · simp only [h7, ↓reduceIte] at h
                      by_cases h8 : tag = 8
                      · simp only [h8, ↓reduceIte, Decoder.bind] at h
                        cases hu : Wire.u16 r0 with
                        | none => rw [hu] at h; cases h
                        | some vp =>
                          rcases vp with ⟨_, r1⟩; rw [hu] at h; dsimp only at h; have l1 := uLEAux_minBytes 2 _ _ _ hu
                          cases hv : Wire.u16 r1 with
                          | none => rw [hv] at h; cases h
                          | some wp => rcases wp with ⟨_, r2⟩; rw [hv] at h; dsimp only at h; have l2 := uLEAux_minBytes 2 _ _ _ hv; injection h with h'; injection h' with _ hr; subst hr; omega
                      · simp only [h8, ↓reduceIte] at h
                        by_cases h9 : tag = 9
                        · simp only [h9, ↓reduceIte, Decoder.bind] at h
                          cases hu : Wire.u16 r0 with
                          | none => rw [hu] at h; cases h
                          | some vp => rcases vp with ⟨_, r1⟩; rw [hu] at h; dsimp only at h; have l1 := uLEAux_minBytes 2 _ _ _ hu; injection h with h'; injection h' with _ hr; subst hr; omega
                        · simp only [h9, ↓reduceIte] at h
                          by_cases h10 : 10 ≤ tag ∧ tag ≤ 15
                          · simp only [h10, and_self, ↓reduceIte, Decoder.bind] at h
                            cases hu : Wire.u16 r0 with
                            | none => rw [hu] at h; cases h
                            | some vp => rcases vp with ⟨_, r1⟩; rw [hu] at h; dsimp only at h; have l1 := uLEAux_minBytes 2 _ _ _ hu; injection h with h'; injection h' with _ hr; subst hr; omega
                          · simp only [h10, ↓reduceIte] at h; cases h
    omega

private theorem u16_minBytes (l : List UInt8) (a : Nat) (rest : List UInt8)
    (h : Wire.u16 l = some (a, rest)) : rest.length + 2 ≤ l.length := by
  have := uLEAux_minBytes 2 l a rest h; omega

private theorem readLookup32_decRel : DecRel id readLookup32 Wire.lookup := by
  intro bs pos
  unfold readLookup32 Wire.lookup
  refine decAt_step_id (readU16_decRel bs pos) (fun h => by rw [h]) fun mult p1 _ _ h1 => ?_
  rw [h1]; dsimp only
  refine decAt_step_id (readU16_decRel bs p1) (fun h => by rw [h]) fun n p2 _ hl2 h2 => ?_
  rw [h2]; dsimp only
  refine decAt_step_short_many_id (k := 2) u16_minBytes (readManyU16_decRel n bs hl2)
    (fun hs => by simp only [hs, ↓reduceIte])
    (fun hs hn => by simp only [hs, ↓reduceIte, hn]) fun args p3 hs _ hl3 h3 => ?_
  simp only [hs, ↓reduceIte, h3]
  exact decAt_pure hl3 ({ multiplicity := mult, args } : Lookup)

private theorem lookup_minBytes (l : List UInt8) (lk : Lookup) (rest : List UInt8)
    (h : Wire.lookup l = some (lk, rest)) : rest.length + 4 ≤ l.length := by
  unfold Wire.lookup at h
  dsimp only [bind, Decoder.bind, pure, Decoder.pure] at h
  cases h1 : Wire.u16 l with
  | none => rw [h1] at h; cases h
  | some p1 =>
    rcases p1 with ⟨_, r1⟩; rw [h1] at h; dsimp only at h; have l1 := uLEAux_minBytes 2 _ _ _ h1
    cases h2 : Wire.u16 r1 with
    | none => rw [h2] at h; cases h
    | some p2 =>
      rcases p2 with ⟨n, r2⟩; rw [h2] at h; dsimp only at h; have l2 := uLEAux_minBytes 2 _ _ _ h2
      cases h3 : many Wire.u16 n r2 with
      | none => rw [h3] at h; cases h
      | some p3 =>
        rcases p3 with ⟨_, r3⟩; rw [h3] at h; dsimp only at h
        have l3 := manyAux_minBytes u16_minBytes n #[] r2 _ r3 h3
        injection h with h'; injection h' with _ hr; subst hr; omega

private theorem readKeyCircuit32_decRel : DecRel ofKeyCircuit readKeyCircuit32 Wire.keyCircuit := by
  intro bs pos
  unfold readKeyCircuit32 Wire.keyCircuit
  refine decAt_step_id (readU16_decRel bs pos) (fun h => by rw [h]) fun mw p1 _ _ h1 => ?_; rw [h1]; dsimp only
  refine decAt_step_id (readU16_decRel bs p1) (fun h => by rw [h]) fun pw p2 _ _ h2 => ?_; rw [h2]; dsimp only
  refine decAt_step_id (readU32_decRel bs p2) (fun h => by rw [h]) fun ph p3 _ _ h3 => ?_; rw [h3]; dsimp only
  refine decAt_step_id (readU16_decRel bs p3) (fun h => by rw [h]) fun md p4 _ _ h4 => ?_; rw [h4]; dsimp only
  refine decAt_step_id (readU8_decRel bs p4) (fun h => by rw [h]) fun lgs p5 _ _ h5 => ?_; rw [h5]; dsimp only
  refine decAt_step_id (readU16_decRel bs p5) (fun h => by rw [h]) fun nc p6 _ _ h6 => ?_; rw [h6]; dsimp only
  refine decAt_step_id (readU16_decRel bs p6) (fun h => by rw [h]) fun lpl p7 _ hl7 h7 => ?_; rw [h7]; dsimp only
  have hnodes : DecAt (Array.map ofNode) bs p7
      (readManyNode32 bs nc p7 (Array.emptyWithCapacity nc)) (many Wire.node nc (suf bs p7)) := by
    have h := readMany_decAt_generic ofNode readNode32 Wire.node readNode32_decRel readManyNode32
      (fun _ _ _ => rfl) (fun _ _ _ _ hh => by unfold readManyNode32; rw [hh])
      (fun _ _ _ _ _ _ hh => by conv => lhs; unfold readManyNode32; rw [hh]) bs nc p7 #[] hl7
    rw [← array_emptyWithCapacity_map ofNode nc] at h; exact h
  refine decAt_step_short_many (emb := ofNode) (k := 1) node_minBytes hnodes
    (fun hs => by simp only [Nat.mul_one] at hs; simp only [hs, ↓reduceIte])
    (fun hs hn => by simp only [Nat.mul_one] at hs; simp only [hs, ↓reduceIte, hn]) fun nodes p8 hs _ _ h8 => ?_
  simp only [Nat.mul_one] at hs; simp only [hs, ↓reduceIte, h8]
  refine decAt_step_id (readU16_decRel bs p8) (fun h => by rw [h]) fun zc p9 _ hl9 h9 => ?_; rw [h9]; dsimp only
  refine decAt_step_short_many_id (k := 2) u16_minBytes (readManyU16_decRel zc bs hl9)
    (fun hs => by simp only [hs, ↓reduceIte])
    (fun hs hn => by simp only [hs, ↓reduceIte, hn]) fun zeros p10 hs _ _ h10 => ?_
  simp only [hs, ↓reduceIte, h10]
  refine decAt_step_id (readU16_decRel bs p10) (fun h => by rw [h]) fun lc p11 _ hl11 h11 => ?_; rw [h11]; dsimp only
  have hlookups : DecAt id bs p11
      (readManyLookup32 bs lc p11 (Array.emptyWithCapacity lc)) (many Wire.lookup lc (suf bs p11)) := by
    have h := readMany_decAt_generic id readLookup32 Wire.lookup readLookup32_decRel readManyLookup32
      (fun _ _ _ => rfl) (fun _ _ _ _ hh => by unfold readManyLookup32; rw [hh])
      (fun _ _ _ _ _ _ hh => by conv => lhs; unfold readManyLookup32; rw [hh]) bs lc p11 #[] hl11
    rw [← array_emptyWithCapacity_map id lc, array_map_id_eq] at h; exact h
  refine decAt_step_short_many_id (k := 4) lookup_minBytes hlookups
    (fun hs => by simp only [hs, ↓reduceIte])
    (fun hs hn => by simp only [hs, ↓reduceIte, hn]) fun lookups p12 hs _ hl12 h12 => ?_
  simp only [hs, ↓reduceIte, h12]
  exact decAt_pure (emb := ofKeyCircuit) hl12 ⟨mw, pw, ph, md, lgs, lpl, ⟨nodes, zeros, lookups⟩⟩

private theorem keyCircuit_minBytes_and_small (l : List UInt8) (c : KeyCircuit) (rest : List UInt8)
    (h : Wire.keyCircuit l = some (c, rest)) :
    rest.length + 19 ≤ l.length ∧ c.maxConstraintDegree < 2 ^ 16 ∧ c.preprocessedHeight < 2 ^ 32 := by
  unfold Wire.keyCircuit at h
  dsimp only [bind, Decoder.bind, pure, Decoder.pure] at h
  cases h1 : Wire.u16 l with
  | none => rw [h1] at h; cases h
  | some p1 =>
    rcases p1 with ⟨_, r1⟩; rw [h1] at h; dsimp only at h; have l1 := uLEAux_minBytes 2 _ _ _ h1
    cases h2 : Wire.u16 r1 with
    | none => rw [h2] at h; cases h
    | some p2 =>
      rcases p2 with ⟨_, r2⟩; rw [h2] at h; dsimp only at h; have l2 := uLEAux_minBytes 2 _ _ _ h2
      cases h3 : Wire.u32 r2 with
      | none => rw [h3] at h; cases h
      | some p3 =>
        rcases p3 with ⟨ph, r3⟩; rw [h3] at h; dsimp only at h; have l3 := uLEAux_minBytes 4 _ _ _ h3; have hph := uLE4_lt _ _ _ h3
        cases h4 : Wire.u16 r3 with
        | none => rw [h4] at h; cases h
        | some p4 =>
          rcases p4 with ⟨md, r4⟩; rw [h4] at h; dsimp only at h; have l4 := uLEAux_minBytes 2 _ _ _ h4; have hmd := uLE2_lt _ _ _ h4
          cases h5 : Wire.u8 r4 with
          | none => rw [h5] at h; cases h
          | some p5 =>
            rcases p5 with ⟨_, r5⟩; rw [h5] at h; dsimp only at h; have l5 := uLEAux_minBytes 1 _ _ _ h5
            cases h6 : Wire.u16 r5 with
            | none => rw [h6] at h; cases h
            | some p6 =>
              rcases p6 with ⟨nc, r6⟩; rw [h6] at h; dsimp only at h; have l6 := uLEAux_minBytes 2 _ _ _ h6
              cases h7 : Wire.u16 r6 with
              | none => rw [h7] at h; cases h
              | some p7 =>
                rcases p7 with ⟨_, r7⟩; rw [h7] at h; dsimp only at h; have l7 := uLEAux_minBytes 2 _ _ _ h7
                cases h8 : many Wire.node nc r7 with
                | none => rw [h8] at h; cases h
                | some p8 =>
                  rcases p8 with ⟨_, r8⟩; rw [h8] at h; dsimp only at h; have l8 := manyAux_minBytes node_minBytes nc #[] r7 _ r8 h8
                  cases h9 : Wire.u16 r8 with
                  | none => rw [h9] at h; cases h
                  | some p9 =>
                    rcases p9 with ⟨zc, r9⟩; rw [h9] at h; dsimp only at h; have l9 := uLEAux_minBytes 2 _ _ _ h9
                    cases h10 : many Wire.u16 zc r9 with
                    | none => rw [h10] at h; cases h
                    | some p10 =>
                      rcases p10 with ⟨_, r10⟩; rw [h10] at h; dsimp only at h
                      have l10 := manyAux_minBytes u16_minBytes zc #[] r9 _ r10 h10
                      cases h11 : Wire.u16 r10 with
                      | none => rw [h11] at h; cases h
                      | some p11 =>
                        rcases p11 with ⟨lc, r11⟩; rw [h11] at h; dsimp only at h; have l11 := uLEAux_minBytes 2 _ _ _ h11
                        cases h12 : many Wire.lookup lc r11 with
                        | none => rw [h12] at h; cases h
                        | some p12 =>
                          rcases p12 with ⟨_, r12⟩; rw [h12] at h; dsimp only at h
                          have l12 := manyAux_minBytes lookup_minBytes lc #[] r11 _ r12 h12
                          injection h with h'; injection h' with hc hr; subst hc; subst hr
                          exact ⟨by omega, hmd, hph⟩

theorem manyAux_prop {α : Type} {d : Decoder α} {P : α → Prop}
    (hP : ∀ l a r, d l = some (a, r) → P a) :
    ∀ (n : Nat) (acc : Array α) (l : List UInt8) (out : Array α) (rest : List UInt8),
      (∀ x ∈ acc.toList, P x) → manyAux d n acc l = some (out, rest) → ∀ x ∈ out.toList, P x
  | 0, acc, _, _, _, hacc, hm => by simp [manyAux] at hm; rcases hm with ⟨rfl, _⟩; exact hacc
  | n + 1, acc, l, out, rest, hacc, hm => by
    simp only [manyAux] at hm
    cases hd : d l with
    | none => rw [hd] at hm; cases hm
    | some ar =>
      rw [hd] at hm
      apply manyAux_prop hP n (acc.push ar.1) ar.2 out rest _ hm
      intro x hx
      rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hacc x hx
      · exact hP l ar.1 ar.2 hd

private theorem readFlag16_decRel : DecRel id readFlag16 Wire.flag16 := by
  intro bs pos
  unfold readFlag16 Wire.flag16
  refine decAt_step_id (readU16_decRel bs pos) (fun h => by rw [h]) fun v p _ hl h1 => ?_
  rw [h1]; dsimp only
  by_cases h0 : v = 0
  · subst h0; simp only [beq_self_eq_true, ↓reduceIte]; exact decAt_pure hl false
  · have h0b : (v == 0) = false := beq_false_of_ne h0
    simp only [h0, h0b, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : v = 1
    · subst h1; simp only [beq_self_eq_true, ↓reduceIte]; exact decAt_pure hl true
    · have h1b : (v == 1) = false := beq_false_of_ne h1
      simp only [h1, h1b, Bool.false_eq_true, ↓reduceIte, Decoder.fail]; trivial

private theorem readKeyParams32_decRel : DecRel id readKeyParams32 Wire.keyParams := by
  intro bs pos
  unfold readKeyParams32 Wire.keyParams
  refine decAt_step_id (readU16_decRel bs pos) (fun h => by rw [h]) fun a p1 _ _ h1 => ?_; rw [h1]; dsimp only
  refine decAt_step_id (readU16_decRel bs p1) (fun h => by rw [h]) fun b p2 _ _ h2 => ?_; rw [h2]; dsimp only
  refine decAt_step_id (readU16_decRel bs p2) (fun h => by rw [h]) fun c p3 _ _ h3 => ?_; rw [h3]; dsimp only
  refine decAt_step_id (readU16_decRel bs p3) (fun h => by rw [h]) fun d p4 _ _ h4 => ?_; rw [h4]; dsimp only
  refine decAt_step_id (readU16_decRel bs p4) (fun h => by rw [h]) fun e p5 _ _ h5 => ?_; rw [h5]; dsimp only
  refine decAt_step_id (readU16_decRel bs p5) (fun h => by rw [h]) fun f p6 _ _ h6 => ?_; rw [h6]; dsimp only
  refine decAt_step_id (readU16_decRel bs p6) (fun h => by rw [h]) fun g p7 _ _ h7 => ?_; rw [h7]; dsimp only
  refine decAt_step_id (readFlag16_decRel bs p7) (fun h => by rw [h]) fun fl p8 _ hl8 h8 => ?_; rw [h8]; dsimp only
  exact decAt_pure hl8 ({ logBlowup := a, capHeight := b, logFinalPolyLen := c, maxLogArity := d, numQueries := e, commitPowBits := f, queryPowBits := g, stage1Pinning := fl } : KeyParams)

private theorem readKeyCommit32_decRel : DecRel id readKeyCommit32 Wire.keyCommit := by
  intro bs pos
  unfold readKeyCommit32 Wire.keyCommit
  refine decAt_step_id (readU8_decRel bs pos) (fun h => by rw [h]) fun tag p1 _ hl1 h1 => ?_
  rw [h1]; dsimp only
  by_cases h0 : tag = 0
  · subst h0; simp only [beq_self_eq_true, ↓reduceIte]; exact decAt_pure hl1 (none : Option (Array Digest))
  · have h0b : (tag == 0) = false := beq_false_of_ne h0
    simp only [h0, h0b, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : tag = 1
    · subst h1; simp only [beq_self_eq_true, ↓reduceIte]
      refine decAt_step_id (readU16_decRel bs p1) (fun h => by rw [h]) fun n p2 _ hl2 h2 => ?_
      rw [h2]; dsimp only
      refine decAt_step_short_many_id (k := 32) digest_minBytes (readManyDigest_decRel n bs hl2)
        (fun hs => by simp only [hs, ↓reduceIte])
        (fun hs hn => by simp only [hs, ↓reduceIte, hn]) fun cap p3 hs _ hl3 h3 => ?_
      simp only [hs, ↓reduceIte, h3]
      exact decAt_pure hl3 (some cap)
    · have h1b : (tag == 1) = false := beq_false_of_ne h1
      simp only [h1, h1b, Bool.false_eq_true, ↓reduceIte, Decoder.fail]; trivial

private theorem prepIndex_decRel :
    DecRel id
      (fun bs pos =>
        match readU16 bs pos with
        | none => none
        | some (v, p) => some (if v == 65535 then none else some v, p))
      Wire.prepIndex := by
  intro bs pos
  dsimp only
  unfold Wire.prepIndex
  refine decAt_step_id (readU16_decRel bs pos) (fun h => by rw [h]) fun v p _ hl h1 => ?_
  rw [h1]; dsimp only
  by_cases hv : v = 65535
  · subst hv; simp only [beq_self_eq_true, ↓reduceIte]; exact decAt_pure hl (none : Option Nat)
  · have hvb : (v == 65535) = false := beq_false_of_ne hv
    simp only [hv, hvb, Bool.false_eq_true, ↓reduceIte]; exact decAt_pure hl (some v)

private theorem prepIndex_minBytes (l : List UInt8) (o : Option Nat) (rest : List UInt8)
    (h : Wire.prepIndex l = some (o, rest)) : rest.length + 2 ≤ l.length := by
  unfold Wire.prepIndex at h
  dsimp only [bind, Decoder.bind, pure, Decoder.pure] at h
  cases hu : Wire.u16 l with
  | none => rw [hu] at h; cases h
  | some vp =>
    rcases vp with ⟨_, r1⟩; rw [hu] at h; dsimp only at h; have l1 := uLEAux_minBytes 2 _ _ _ hu
    injection h with h'; injection h' with _ hr; subst hr; omega

private theorem readKeyRaw32_decAt (bs : ByteArray) :
    DecAt ofKey bs 0
      (match readU16 bs 0 with
      | none => none
      | some (version, p1) =>
        if version != 7 then none else
        match readU16 bs p1 with
        | none => none
        | some (extDeg, p2) =>
          if extDeg != 3 then none else
          match readU16 bs p2 with
          | none => none
          | some (batching, p3) =>
            if batching != 1 then none else
            match readDigest bs p3 with
            | none => none
            | some (vkDigest, p4) =>
            match readKeyParams32 bs p4 with
            | none => none
            | some (params, p5) =>
            match readU16 bs p5 with
            | none => none
            | some (n, p6) =>
              if n * 19 > bs.size - p6 then none else
              match readManyKeyCircuit32 bs n p6 (Array.emptyWithCapacity n) with
              | none => none
              | some (circuits, p7) =>
              match readKeyCommit32 bs p7 with
              | none => none
              | some (preprocessedCommit, p8) =>
                if n * 2 > bs.size - p8 then none else
                match readManyPrepIndex32 bs n p8 (Array.emptyWithCapacity n) with
                | none => none
                | some (preprocessedIndices, p9) =>
                  some (⟨vkDigest, params, circuits, preprocessedCommit, preprocessedIndices⟩, p9))
      (Wire.key (suf bs 0)) := by
  unfold Wire.key keyVersion
  refine decAt_step_id (readU16_decRel bs 0) (fun h => by rw [h]) fun ver p1 _ _ h1 => ?_; rw [h1]; dsimp only
  refine decAt_step_ensure (ver == 7) (fun hf => by simp only [bne, hf, Bool.not_false, ↓reduceIte]) fun ht => ?_; simp only [bne, ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine decAt_step_id (readU16_decRel bs p1) (fun h => by rw [h]) fun ed p2 _ _ h2 => ?_; rw [h2]; dsimp only
  refine decAt_step_ensure (ed == 3) (fun hf => by simp only [hf, Bool.not_false, ↓reduceIte]) fun ht => ?_; simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine decAt_step_id (readU16_decRel bs p2) (fun h => by rw [h]) fun ba p3 _ _ h3 => ?_; rw [h3]; dsimp only
  refine decAt_step_ensure (ba == 1) (fun hf => by simp only [hf, Bool.not_false, ↓reduceIte]) fun ht => ?_; simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine decAt_step_id (readDigest_decRel bs p3) (fun h => by rw [h]) fun vkd p4 _ _ h4 => ?_; rw [h4]; dsimp only
  refine decAt_step_id (readKeyParams32_decRel bs p4) (fun h => by rw [h]) fun params p5 _ _ h5 => ?_; rw [h5]; dsimp only
  refine decAt_step_id (readU16_decRel bs p5) (fun h => by rw [h]) fun n p6 _ hl6 h6 => ?_; rw [h6]; dsimp only
  have hcs : DecAt (Array.map ofKeyCircuit) bs p6
      (readManyKeyCircuit32 bs n p6 (Array.emptyWithCapacity n)) (many Wire.keyCircuit n (suf bs p6)) := by
    have h := readMany_decAt_generic ofKeyCircuit readKeyCircuit32 Wire.keyCircuit readKeyCircuit32_decRel
      readManyKeyCircuit32 (fun _ _ _ => rfl) (fun _ _ _ _ hh => by unfold readManyKeyCircuit32; rw [hh])
      (fun _ _ _ _ _ _ hh => by conv => lhs; unfold readManyKeyCircuit32; rw [hh]) bs n p6 #[] hl6
    rw [← array_emptyWithCapacity_map ofKeyCircuit n] at h; exact h
  refine decAt_step_short_many (emb := ofKeyCircuit) (k := 19)
    (fun l c r hc => (keyCircuit_minBytes_and_small l c r hc).1) hcs
    (fun hs => by simp only [hs, ↓reduceIte])
    (fun hs hn => by simp only [hs, ↓reduceIte, hn]) fun circuits p7 hs _ _ h7 => ?_
  simp only [hs, ↓reduceIte, h7]
  refine decAt_step_id (readKeyCommit32_decRel bs p7) (fun h => by rw [h]) fun pc p8 _ hl8 h8 => ?_; rw [h8]; dsimp only
  have hpi : DecAt id bs p8
      (readManyPrepIndex32 bs n p8 (Array.emptyWithCapacity n)) (many Wire.prepIndex n (suf bs p8)) := by
    have h := readMany_decAt_generic id _ Wire.prepIndex prepIndex_decRel
      readManyPrepIndex32 (fun _ _ _ => rfl)
      (fun bs n pos acc hh => by
        conv => lhs; unfold readManyPrepIndex32
        cases hr : readU16 bs pos with
        | none => rfl
        | some vp => rcases vp with ⟨v, p⟩; rw [hr] at hh; cases hh)
      (fun bs n pos acc v p hh => by
        conv => lhs; unfold readManyPrepIndex32
        cases hr : readU16 bs pos with
        | none => rw [hr] at hh; cases hh
        | some vp =>
          rcases vp with ⟨v0, p0⟩; rw [hr] at hh
          injection hh with h'; injection h' with hv hp
          rw [← hv, ← hp])
      bs n p8 #[] hl8
    rw [← array_emptyWithCapacity_map id n, array_map_id_eq] at h; exact h
  refine decAt_step_short_many_id (k := 2) prepIndex_minBytes hpi
    (fun hs => by simp only [hs, ↓reduceIte])
    (fun hs hn => by simp only [hs, ↓reduceIte, hn]) fun pi p9 hs _ hl9 h9 => ?_
  simp only [hs, ↓reduceIte, h9]
  exact decAt_pure (emb := ofKey) hl9 ⟨vkd, params, circuits, pc, pi⟩

theorem readKeyRaw32_eq (bs : ByteArray) :
    readKeyRaw32 bs = (Decoder.run Wire.key bs).map ofKey ∧
      ∀ k, Decoder.run Wire.key bs = some k → KeySmall k := by
  have hsmall : ∀ k, Decoder.run Wire.key bs = some k → KeySmall k := by
    intro k hk
    unfold Decoder.run Decoder.runList Wire.key at hk
    simp only [bind, Decoder.bind, Decoder.ensure, pure, Decoder.pure] at hk
    cases h1 : Wire.u16 bs.data.toList with
    | none => rw [h1] at hk; cases hk
    | some p1 =>
      rcases p1 with ⟨v1, r1⟩; rw [h1] at hk; dsimp only at hk
      by_cases e1 : (v1 == keyVersion) = true
      · simp only [e1, ↓reduceIte] at hk
        cases h2 : Wire.u16 r1 with
        | none => rw [h2] at hk; cases hk
        | some p2 =>
          rcases p2 with ⟨v2, r2⟩; rw [h2] at hk; dsimp only at hk
          by_cases e2 : (v2 == 3) = true
          · simp only [e2, ↓reduceIte] at hk
            cases h3 : Wire.u16 r2 with
            | none => rw [h3] at hk; cases hk
            | some p3 =>
              rcases p3 with ⟨v3, r3⟩; rw [h3] at hk; dsimp only at hk
              by_cases e3 : (v3 == 1) = true
              · simp only [e3, ↓reduceIte] at hk
                cases h4 : Wire.digest r3 with
                | none => rw [h4] at hk; cases hk
                | some p4 =>
                  rcases p4 with ⟨_, r4⟩; rw [h4] at hk; dsimp only at hk
                  cases h5 : Wire.keyParams r4 with
                  | none => rw [h5] at hk; cases hk
                  | some p5 =>
                    rcases p5 with ⟨_, r5⟩; rw [h5] at hk; dsimp only at hk
                    cases h6 : Wire.u16 r5 with
                    | none => rw [h6] at hk; cases hk
                    | some p6 =>
                      rcases p6 with ⟨n, r6⟩; rw [h6] at hk; dsimp only at hk
                      cases h7 : many Wire.keyCircuit n r6 with
                      | none => rw [h7] at hk; cases hk
                      | some p7 =>
                        rcases p7 with ⟨cs, r7⟩; rw [h7] at hk; dsimp only at hk
                        cases h8 : Wire.keyCommit r7 with
                        | none => rw [h8] at hk; cases hk
                        | some p8 =>
                          rcases p8 with ⟨_, r8⟩; rw [h8] at hk; dsimp only at hk
                          cases h9 : many Wire.prepIndex n r8 with
                          | none => rw [h9] at hk; cases hk
                          | some p9 =>
                            rcases p9 with ⟨_, r9⟩; rw [h9] at hk; dsimp only at hk
                            cases hr9 : r9 with
                            | cons _ _ => rw [hr9] at hk; cases hk
                            | nil =>
                              rw [hr9] at hk; simp at hk; subst hk
                              exact manyAux_prop (fun l c r hc =>
                                let ⟨_, hmd, hph⟩ := keyCircuit_minBytes_and_small l c r hc
                                ⟨hmd, hph⟩) n #[] r6 cs r7 (by simp) h7
              · simp [e3] at hk
          · simp [e2] at hk
      · simp [e1] at hk
  refine ⟨?_, hsmall⟩
  have hrun := decAt_run ofKey bs (readKeyRaw32_decAt bs)
  have heq : readKeyRaw32 bs =
      finishDec bs (match readU16 bs 0 with
      | none => none
      | some (version, p1) =>
        if version != 7 then none else
        match readU16 bs p1 with
        | none => none
        | some (extDeg, p2) =>
          if extDeg != 3 then none else
          match readU16 bs p2 with
          | none => none
          | some (batching, p3) =>
            if batching != 1 then none else
            match readDigest bs p3 with
            | none => none
            | some (vkDigest, p4) =>
            match readKeyParams32 bs p4 with
            | none => none
            | some (params, p5) =>
            match readU16 bs p5 with
            | none => none
            | some (n, p6) =>
              if n * 19 > bs.size - p6 then none else
              match readManyKeyCircuit32 bs n p6 (Array.emptyWithCapacity n) with
              | none => none
              | some (circuits, p7) =>
              match readKeyCommit32 bs p7 with
              | none => none
              | some (preprocessedCommit, p8) =>
                if n * 2 > bs.size - p8 then none else
                match readManyPrepIndex32 bs n p8 (Array.emptyWithCapacity n) with
                | none => none
                | some (preprocessedIndices, p9) =>
                  some (⟨vkDigest, params, circuits, preprocessedCommit, preprocessedIndices⟩, p9)) := by
    unfold readKeyRaw32
    cases readU16 bs 0 with | none => rfl | some p1 =>
    rcases p1 with ⟨ver, pos1⟩; dsimp only; split
    · rfl
    · cases readU16 bs pos1 with | none => rfl | some p2 =>
      rcases p2 with ⟨ed, pos2⟩; dsimp only; split
      · rfl
      · cases readU16 bs pos2 with | none => rfl | some p3 =>
        rcases p3 with ⟨ba, pos3⟩; dsimp only; split
        · rfl
        · cases readDigest bs pos3 with | none => rfl | some p4 =>
          rcases p4 with ⟨vkd, pos4⟩; dsimp only
          cases readKeyParams32 bs pos4 with | none => rfl | some p5 =>
          rcases p5 with ⟨params, pos5⟩; dsimp only
          cases readU16 bs pos5 with | none => rfl | some p6 =>
          rcases p6 with ⟨n, pos6⟩; dsimp only; split
          · rfl
          · cases readManyKeyCircuit32 bs n pos6 (Array.emptyWithCapacity n) with | none => rfl | some p7 =>
            rcases p7 with ⟨cs, pos7⟩; dsimp only
            cases readKeyCommit32 bs pos7 with | none => rfl | some p8 =>
            rcases p8 with ⟨pc, pos8⟩; dsimp only; split
            · rfl
            · cases readManyPrepIndex32 bs n pos8 (Array.emptyWithCapacity n) with
              | none => rfl | some p9 => rcases p9 with ⟨pi, pos9⟩; rfl
  rw [heq]; exact hrun

/-! ### Key Structural Checks Equivalence -/

private def nodeDegOpt (degs : Array Nat) : Node Goldilocks → Option Nat
  | .const _ | .pub _ | .isTransition => some 0
  | .var _ | .isFirstRow | .isLastRow => some 1
  | .add a b | .sub a b => do let da ← degs[a]?; let db ← degs[b]?; some (max da db)
  | .mul a b => do let da ← degs[a]?; let db ← degs[b]?; if da + db ≤ maxNodeDegree then some (da + db) else none
  | .neg a => degs[a]?

private theorem recomputeDegreesLoop_eq (nodes : Array (Node Goldilocks)) :
    ∀ (rem i : Nat) (degs : Array Nat), i + rem = nodes.size →
      recomputeDegreesLoop (nodes.map ofNode) i rem degs =
        (nodes.toList.drop i).foldlM (init := degs) fun degs nd =>
          (nodeDegOpt degs nd).bind fun d => some (degs.push d)
  | 0, i, degs, h => by
    have hge : nodes.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [recomputeDegreesLoop, List.drop_eq_nil_of_le hge]
  | rem + 1, i, degs, h => by
    unfold recomputeDegreesLoop
    have hi : i < nodes.size := by omega
    have hiM : i < (nodes.map ofNode).size := by simpa using hi
    have hiL : i < nodes.toList.length := by simpa using hi
    simp only [hiM, ↓reduceDIte, Array.getElem_map]
    rw [List.drop_eq_getElem_cons hiL, List.foldlM_cons]
    simp only [Array.getElem_toList]
    have hstep :
        (match ofNode nodes[i] with
          | .const _ | .pub _ | .isTransition => some 0
          | .var _ | .isFirstRow | .isLastRow => some 1
          | .add a b | .sub a b =>
            if ha : a < degs.size then
              if hb : b < degs.size then some (max degs[a] degs[b]) else none
            else none
          | .mul a b =>
            if ha : a < degs.size then
              if hb : b < degs.size then
                let s := degs[a] + degs[b]
                if s ≤ 0xFFFFFFFF then some s else none
              else none
            else none
          | .neg a => if ha : a < degs.size then some degs[a] else none) =
        nodeDegOpt degs nodes[i] := by
      cases nodes[i] with
      | const _ | pub _ | isTransition | var _ | isFirstRow | isLastRow => rfl
      | add a b | sub a b =>
        by_cases ha : a < degs.size
        · by_cases hb : b < degs.size
          · simp [ofNode, nodeDegOpt, ha, hb]
          · simp [ofNode, nodeDegOpt, ha, hb]
        · simp [ofNode, nodeDegOpt, ha]
      | mul a b =>
        by_cases ha : a < degs.size
        · by_cases hb : b < degs.size
          · simp only [ofNode, nodeDegOpt, ha, hb, ↓reduceDIte, Array.getElem?_eq_getElem, maxNodeDegree, bind, Option.bind]
            rfl
          · simp [ofNode, nodeDegOpt, ha, hb]
        · simp [ofNode, nodeDegOpt, ha]
      | neg a =>
        by_cases ha : a < degs.size
        · simp [ofNode, nodeDegOpt, ha]
        · simp [ofNode, nodeDegOpt, ha]
    refine (congrArg (fun x => match x with
      | some d => recomputeDegreesLoop (nodes.map ofNode) (i + 1) rem (degs.push d)
      | none => none) hstep).trans ?_
    cases nodeDegOpt degs nodes[i] with
    | none => rfl
    | some d =>
      dsimp only [bind, Option.bind]
      exact recomputeDegreesLoop_eq nodes rem (i + 1) (degs.push d) (by omega)

private theorem recomputeDegrees32_eq (nodes : Array (Node Goldilocks)) :
    recomputeDegrees32 (nodes.map ofNode) = recomputeDegrees? nodes := by
  unfold recomputeDegrees32 recomputeDegrees?
  rw [Array.size_map, array_emptyWithCapacity_map id nodes.size, Array.map_id]
  rw [recomputeDegreesLoop_eq nodes nodes.size 0 #[] (Nat.zero_add _), List.drop_zero, ← Array.foldlM_toList]
  congr 1
  funext degs nd
  cases nd with
  | const _ | pub _ | isTransition | var _ | isFirstRow | isLastRow => rfl
  | add a b | sub a b =>
    unfold nodeDegOpt; dsimp only
    cases degs[a]? with | none => rfl | some _ => cases degs[b]? <;> rfl
  | mul a b =>
    unfold nodeDegOpt; dsimp only
    cases degs[a]? with
    | none => rfl
    | some da =>
      cases degs[b]? with
      | none => rfl
      | some db => by_cases h : da + db ≤ maxNodeDegree <;> simp only [bind, Option.bind, h, ↓reduceIte] <;> rfl
  | neg a => unfold nodeDegOpt; dsimp only; cases degs[a]? <;> rfl

private theorem nodeBoundsLoop_eq (c : KeyCircuit) :
    ∀ (rem i : Nat), i + rem = c.graph.nodes.size →
      nodeBoundsLoop (ofKeyCircuit c) (ofKeyCircuit c).stage2Width i rem =
        (c.graph.nodes.toList.drop i).all fun nd =>
          match nd with
          | .pub idx => decide (idx < numPublics)
          | .var col =>
            let width := match col.source with
              | .preprocessed => c.preprocessedWidth
              | .main => c.mainWidth
              | .stage2 => c.stage2Width
            decide (col.index < width)
          | _ => true
  | 0, i, h => by
    have hge : c.graph.nodes.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [nodeBoundsLoop, List.drop_eq_nil_of_le hge]
  | rem + 1, i, h => by
    unfold nodeBoundsLoop
    have hi : i < c.graph.nodes.size := by omega
    have hiM : i < (ofKeyCircuit c).graph.nodes.size := by simpa [ofKeyCircuit, ofGraph] using hi
    have hiL : i < c.graph.nodes.toList.length := by simpa using hi
    simp only [hiM, ↓reduceDIte]
    rw [List.drop_eq_getElem_cons hiL, List.all_cons]
    simp only [Array.getElem_toList]
    have hs2 : (ofKeyCircuit c).stage2Width = c.stage2Width := rfl
    have hnd : (ofKeyCircuit c).graph.nodes[i]'hiM = ofNode c.graph.nodes[i] := by
      simp [ofKeyCircuit, ofGraph]
    rw [hnd, hs2]
    have hok :
        (match ofNode c.graph.nodes[i] with
          | .pub idx => decide (idx < 12)
          | .var col =>
            let w := match col.source with
              | .preprocessed => (ofKeyCircuit c).preprocessedWidth
              | .main => (ofKeyCircuit c).mainWidth
              | .stage2 => c.stage2Width
            decide (col.index < w)
          | _ => true) =
        (match c.graph.nodes[i] with
          | .pub idx => decide (idx < numPublics)
          | .var col =>
            let width := match col.source with
              | .preprocessed => c.preprocessedWidth
              | .main => c.mainWidth
              | .stage2 => c.stage2Width
            decide (col.index < width)
          | _ => true) := by
      cases c.graph.nodes[i] <;> rfl
    exact (congrArg (fun b => if b == true then nodeBoundsLoop (ofKeyCircuit c) c.stage2Width (i + 1) rem else false) hok).trans (by
      cases (match c.graph.nodes[i] with
        | .pub idx => decide (idx < numPublics)
        | .var col =>
          let width := match col.source with
            | .preprocessed => c.preprocessedWidth
            | .main => c.mainWidth
            | .stage2 => c.stage2Width
          decide (col.index < width)
        | _ => true) with
      | false => rfl
      | true =>
        simp only [beq_self_eq_true, Bool.true_and, ↓reduceIte]
        exact nodeBoundsLoop_eq c rem (i + 1) (by omega))

private theorem allLtNatLoop_eq (a : Array Nat) (bound : Nat) :
    ∀ (rem i : Nat), i + rem = a.size →
      allLtNatLoop a bound i rem = (a.toList.drop i).all (· < bound)
  | 0, i, h => by
    have hge : a.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [allLtNatLoop, List.drop_eq_nil_of_le hge]
  | rem + 1, i, h => by
    unfold allLtNatLoop
    have hi : i < a.size := by omega
    have hiL : i < a.toList.length := by simpa using hi
    simp only [hi, ↓reduceDIte]
    rw [List.drop_eq_getElem_cons hiL, List.all_cons]
    simp only [Array.getElem_toList]
    by_cases hlt : a[i] < bound
    · simp only [hlt, decide_true, Bool.true_and, ↓reduceIte]
      exact allLtNatLoop_eq a bound rem (i + 1) (by omega)
    · simp [hlt]

private theorem lookupsInPrefixLoop_eq (lookups : Array Lookup) (pref : Nat) :
    ∀ (rem i : Nat), i + rem = lookups.size →
      lookupsInPrefixLoop lookups pref i rem =
        (lookups.toList.drop i).all (fun l => (lookupRoots l).all (· < pref))
  | 0, i, h => by
    have hge : lookups.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [lookupsInPrefixLoop, List.drop_eq_nil_of_le hge]
  | rem + 1, i, h => by
    unfold lookupsInPrefixLoop
    have hi : i < lookups.size := by omega
    have hiL : i < lookups.toList.length := by simpa using hi
    simp only [hi, ↓reduceDIte]
    rw [List.drop_eq_getElem_cons hiL, List.all_cons, lookupRoots, List.all_cons]
    simp only [Array.getElem_toList]
    rw [allLtNatLoop_eq lookups[i].args pref lookups[i].args.size 0 (Nat.zero_add _), List.drop_zero]
    cases (decide (lookups[i].multiplicity < pref) && lookups[i].args.toList.all (· < pref)) with
    | false => rfl
    | true => simpa using lookupsInPrefixLoop_eq lookups pref rem (i + 1) (by omega)

private theorem contextsPrefixLoop_eq (nodes : Array (Node Goldilocks)) :
    ∀ (rem id : Nat),
      (Id.run (forIn (m := Id) (List.range' id rem 1) (none, PUnit.unit) fun (k : Nat) _ =>
        match nodes[k]? with
        | some (.pub _) | some .isFirstRow | some .isLastRow | some .isTransition =>
          pure (ForInStep.done (some false, PUnit.unit))
        | some (.var col) =>
          if col.source == .stage2 then pure (ForInStep.done (some false, PUnit.unit))
          else pure (ForInStep.yield (none, PUnit.unit))
        | _ => pure (ForInStep.yield (none, PUnit.unit)))).1 =
      if contextsPrefixLoop (nodes.map ofNode) id rem then none else some false
  | 0, _ => rfl
  | rem + 1, id => by
    rw [List.range'_succ]
    unfold contextsPrefixLoop
    simp only [List.forIn_cons, Id.run_bind]
    by_cases hid : id < nodes.size
    · have hidM : id < (nodes.map ofNode).size := by simpa using hid
      simp only [hidM, ↓reduceDIte, Array.getElem_map, Array.getElem?_eq_getElem hid]
      cases hnd : nodes[id] with
      | pub _ | isFirstRow | isLastRow | isTransition => rfl
      | const _ | add _ _ | sub _ _ | mul _ _ | neg _ =>
        exact contextsPrefixLoop_eq nodes rem (id + 1)
      | var col =>
        cases hsrc : col.source == .stage2
        · simp only [ofNode, bne, hsrc, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
          exact contextsPrefixLoop_eq nodes rem (id + 1)
        · simp [ofNode, bne, hsrc]
    · have hidM : ¬ (id < (nodes.map ofNode).size) := by simpa using hid
      simp only [hidM, ↓reduceDIte, Array.getElem?_eq_none (Nat.le_of_not_lt hid)]
      exact contextsPrefixLoop_eq nodes rem (id + 1)

private theorem markZerosLoop_eq (zeros : Array Nat) :
    ∀ (rem i : Nat) (reached : Array Bool), i + rem = zeros.size →
      markZerosLoop zeros i rem reached =
        Id.run (forIn (m := Id) (zeros.toList.drop i) reached fun (z : Nat) r =>
          pure (ForInStep.yield (r.set! z true)))
  | 0, i, reached, h => by
    have hge : zeros.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [markZerosLoop, List.drop_eq_nil_of_le hge]
  | rem + 1, i, reached, h => by
    unfold markZerosLoop
    have hi : i < zeros.size := by omega
    have hiL : i < zeros.toList.length := by simpa using hi
    simp only [hi, ↓reduceDIte]
    rw [List.drop_eq_getElem_cons hiL]
    simp only [Array.getElem_toList, List.forIn_cons, Id.run_bind, Id.run_pure]
    exact markZerosLoop_eq zeros rem (i + 1) (reached.setIfInBounds zeros[i] true) (by omega)

private theorem contextsBackLoop_eq (nodes : Array (Node Goldilocks)) :
    ∀ (rem i : Nat) (reached : Array Bool),
      (Id.run (forIn (m := Id) (List.range' i rem 1) (none, reached) fun (k : Nat) st =>
        let id := nodes.size - 1 - k
        if st.2.getD id false then
          match nodes[id]? with
          | some (.var col) =>
            if col.source == .stage2 then pure (ForInStep.done (some false, st.2))
            else pure (ForInStep.yield (none, st.2))
          | some (.add a b) | some (.sub a b) | some (.mul a b) =>
            pure (ForInStep.yield (none, (st.2.set! a true).set! b true))
          | some (.neg a) => pure (ForInStep.yield (none, st.2.set! a true))
          | _ => pure (ForInStep.yield (none, st.2))
        else pure (ForInStep.yield (none, st.2)))).1 =
      if contextsBackLoop (nodes.map ofNode) i rem reached then none else some false
  | 0, _, _ => rfl
  | rem + 1, i, reached => by
    rw [List.range'_succ]
    unfold contextsBackLoop
    simp only [Array.size_map, List.forIn_cons, Id.run_bind]
    by_cases hreach : reached.getD (nodes.size - 1 - i) false = true
    · simp only [hreach, ↓reduceIte]
      by_cases hid : nodes.size - 1 - i < nodes.size
      · simp only [hid, ↓reduceDIte, Array.getElem_map, Array.getElem?_eq_getElem hid]
        cases hnd : nodes[nodes.size - 1 - i] with
        | var col =>
          cases hsrc : col.source == .stage2
          · simp only [ofNode, hsrc, Bool.false_eq_true, ↓reduceIte, Id.run_pure]
            exact contextsBackLoop_eq nodes rem (i + 1) reached
          · simp [ofNode, hsrc]
        | add a b | sub a b | mul a b =>
          simp only [ofNode, Id.run_pure]
          exact contextsBackLoop_eq nodes rem (i + 1) ((reached.setIfInBounds a true).setIfInBounds b true)
        | neg a =>
          simp only [ofNode, Id.run_pure]
          exact contextsBackLoop_eq nodes rem (i + 1) (reached.setIfInBounds a true)
        | const _ | pub _ | isFirstRow | isLastRow | isTransition =>
          simp only [ofNode, Id.run_pure]
          exact contextsBackLoop_eq nodes rem (i + 1) reached
      · simp only [hid, ↓reduceDIte, Array.getElem?_eq_none (Nat.le_of_not_lt hid), Id.run_pure]
        exact contextsBackLoop_eq nodes rem (i + 1) reached
    · simp only [hreach]
      exact contextsBackLoop_eq nodes rem (i + 1) reached

private theorem contextsOk32_eq (c : KeyCircuit) :
    contextsOk32 (ofKeyCircuit c) = c.contextsOk := by
  unfold contextsOk32 KeyCircuit.contextsOk
  simp only [ofKeyCircuit, ofGraph, Array.size_map, replicateBool_eq]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one, Id.run_bind]
  have hzero :
      Id.run (forIn (m := Id) c.graph.zeros (Array.replicate c.graph.nodes.size false)
        fun z r => pure (ForInStep.yield (r.set! z true))) =
      markZerosLoop c.graph.zeros 0 c.graph.zeros.size (Array.replicate c.graph.nodes.size false) := by
    rw [markZerosLoop_eq c.graph.zeros c.graph.zeros.size 0 _ (Nat.zero_add _), List.drop_zero,
      Array.forIn_toList]
  have hpf1 : ∀ (f : Nat → Option Bool × PUnit → Id (ForInStep (Option Bool × PUnit))),
      (∀ id s, f id s =
        match c.graph.nodes[id]? with
        | some (.pub _) | some .isFirstRow | some .isLastRow | some .isTransition =>
          pure (ForInStep.done (some false, PUnit.unit))
        | some (.var col) =>
          if col.source == .stage2 then pure (ForInStep.done (some false, PUnit.unit))
          else pure (ForInStep.yield (none, PUnit.unit))
        | _ => pure (ForInStep.yield (none, PUnit.unit))) →
      (Id.run (forIn (m := Id) (List.range' 0 c.lookupPrefixLen 1) (none, ()) f)).1 =
        if contextsPrefixLoop (c.graph.nodes.map ofNode) 0 c.lookupPrefixLen then none else some false := by
    intro f hf
    have heqf : f = fun k _ =>
        match c.graph.nodes[k]? with
        | some (.pub _) | some .isFirstRow | some .isLastRow | some .isTransition =>
          pure (ForInStep.done (some false, PUnit.unit))
        | some (.var col) =>
          if col.source == .stage2 then pure (ForInStep.done (some false, PUnit.unit))
          else pure (ForInStep.yield (none, PUnit.unit))
        | _ => pure (ForInStep.yield (none, PUnit.unit)) := funext fun k => funext fun s => hf k s
    rw [heqf]
    exact contextsPrefixLoop_eq c.graph.nodes c.lookupPrefixLen 0
  rw [hpf1 _ (fun id _ => by cases c.graph.nodes[id]? with | none => rfl | some nd => cases nd <;> rfl)]
  cases contextsPrefixLoop (c.graph.nodes.map ofNode) 0 c.lookupPrefixLen with
  | false => rfl
  | true =>
    simp only [↓reduceIte, Id.run_bind]
    rw [hzero]
    have hpf2 : ∀ (f : Nat → Option Bool × Array Bool → Id (ForInStep (Option Bool × Array Bool))),
        (∀ k st, f k st =
          let id := c.graph.nodes.size - 1 - k
          if st.2.getD id false then
            match c.graph.nodes[id]? with
            | some (.var col) =>
              if col.source == .stage2 then pure (ForInStep.done (some false, st.2))
              else pure (ForInStep.yield (none, st.2))
            | some (.add a b) | some (.sub a b) | some (.mul a b) =>
              pure (ForInStep.yield (none, (st.2.set! a true).set! b true))
            | some (.neg a) => pure (ForInStep.yield (none, st.2.set! a true))
            | _ => pure (ForInStep.yield (none, st.2))
          else pure (ForInStep.yield (none, st.2))) →
        (Id.run (forIn (m := Id) (List.range' 0 c.graph.nodes.size 1)
          (none, markZerosLoop c.graph.zeros 0 c.graph.zeros.size (Array.replicate c.graph.nodes.size false)) f)).1 =
          if contextsBackLoop (c.graph.nodes.map ofNode) 0 c.graph.nodes.size
              (markZerosLoop c.graph.zeros 0 c.graph.zeros.size (Array.replicate c.graph.nodes.size false))
          then none else some false := by
      intro f hf
      have heqf : f = fun k st =>
          let id := c.graph.nodes.size - 1 - k
          if st.2.getD id false then
            match c.graph.nodes[id]? with
            | some (.var col) =>
              if col.source == .stage2 then pure (ForInStep.done (some false, st.2))
              else pure (ForInStep.yield (none, st.2))
            | some (.add a b) | some (.sub a b) | some (.mul a b) =>
              pure (ForInStep.yield (none, (st.2.set! a true).set! b true))
            | some (.neg a) => pure (ForInStep.yield (none, st.2.set! a true))
            | _ => pure (ForInStep.yield (none, st.2))
          else pure (ForInStep.yield (none, st.2)) := funext fun k => funext fun st => hf k st
      rw [heqf]
      exact contextsBackLoop_eq c.graph.nodes c.graph.nodes.size 0 _
    rw [hpf2 _ (fun i st => by
      dsimp only
      by_cases hr : st.2.getD (c.graph.nodes.size - 1 - i) false = true
      · simp only [hr, ↓reduceIte]
        cases c.graph.nodes[c.graph.nodes.size - 1 - i]? with
        | none => rfl | some nd => cases nd <;> rfl
      · simp only [hr, Bool.false_eq_true, ↓reduceIte])]
    cases contextsBackLoop (c.graph.nodes.map ofNode) 0 c.graph.nodes.size _ <;> rfl

private theorem maxDegOfIndices_eq (degrees indices : Array Nat) :
    ∀ (rem i acc : Nat), i + rem = indices.size →
      maxDegOfIndices degrees indices i rem acc =
        (indices.toList.drop i).foldl (fun a n => max a (degrees.getD n 0)) acc
  | 0, i, acc, h => by
    have hge : indices.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [maxDegOfIndices, List.drop_eq_nil_of_le hge]
  | rem + 1, i, acc, h => by
    unfold maxDegOfIndices
    have hi : i < indices.size := by omega
    have hiL : i < indices.toList.length := by simpa using hi
    simp only [hi, ↓reduceDIte]
    rw [List.drop_eq_getElem_cons hiL, List.foldl_cons]
    exact maxDegOfIndices_eq degrees indices rem (i + 1) _ (by omega)

private theorem lookupGroupArgDegs_eq (lookups : Array Lookup) (degrees : Array Nat) :
    ∀ (rem j sum : Nat) (argDegs : Array Nat),
      lookupGroupArgDegs lookups degrees j rem sum argDegs =
        let r := Id.run (forIn (m := Id) (List.range' j rem 1) (argDegs, sum) fun (idx : Nat) st =>
          let l := lookups.getD idx default
          let md := l.args.foldl (fun acc n => max acc (degrees.getD n 0)) 0
          pure (ForInStep.yield (st.1.push md, st.2 + md)))
        (r.2, r.1)
  | 0, _, _, _ => rfl
  | rem + 1, j, sum, argDegs => by
    rw [List.range'_succ]
    unfold lookupGroupArgDegs
    simp only [List.forIn_cons, Id.run_bind, Id.run_pure]
    have hmd : maxDegOfIndices degrees (lookups.getD j default).args 0 (lookups.getD j default).args.size 0 =
        (lookups.getD j default).args.foldl (fun acc n => max acc (degrees.getD n 0)) 0 := by
      rw [maxDegOfIndices_eq _ _ _ 0 0 (Nat.zero_add _), List.drop_zero, Array.foldl_toList]
    rw [hmd]
    exact lookupGroupArgDegs_eq lookups degrees rem (j + 1) _ _

private theorem lookupGroupMultMax_eq (lookups : Array Lookup) (degrees argDegs : Array Nat)
    (start sum : Nat) :
    ∀ (rem off res : Nat),
      lookupGroupMultMax lookups degrees argDegs start sum off rem res =
        Id.run (forIn (m := Id) (List.range' off rem 1) res fun (o : Nat) r =>
          let l := lookups.getD (start + o) default
          pure (ForInStep.yield (max r (degrees.getD l.multiplicity 0 + (sum - argDegs.getD o 0)))))
  | 0, _, _ => rfl
  | rem + 1, off, res => by
    rw [List.range'_succ]
    unfold lookupGroupMultMax
    simp only [List.forIn_cons, Id.run_bind, Id.run_pure]
    exact lookupGroupMultMax_eq lookups degrees argDegs start sum rem (off + 1) _

private theorem lookupDegreeLoop_eq (lookups : Array Lookup) (degrees : Array Nat) (k : Nat) :
    ∀ (rem g res : Nat),
      lookupDegreeLoop lookups degrees k g rem res =
        Id.run (forIn (m := Id) (List.range' g rem 1) res fun (gr : Nat) r => do
          let start := gr * k
          let stop := min (start + k) lookups.size
          let (argDegs, sum) := Id.run (forIn (m := Id) (List.range' start (stop - start) 1) (#[], 0) fun (j : Nat) st =>
            let l := lookups.getD j default
            let md := l.args.foldl (fun acc n => max acc (degrees.getD n 0)) 0
            pure (ForInStep.yield (st.1.push md, st.2 + md)))
          let r1 := max r (sum + 1)
          let r2 := Id.run (forIn (m := Id) (List.range' 0 (stop - start) 1) r1 fun (o : Nat) acc =>
            let l := lookups.getD (start + o) default
            pure (ForInStep.yield (max acc (degrees.getD l.multiplicity 0 + (sum - argDegs.getD o 0)))))
          pure (ForInStep.yield r2))
  | 0, _, _ => rfl
  | rem + 1, g, res => by
    rw [List.range'_succ]
    unfold lookupDegreeLoop
    simp only [List.forIn_cons, Id.run_bind, Id.run_pure]
    have hemp : Array.emptyWithCapacity (min (g * k + k) lookups.size - g * k) = (#[] : Array Nat) := by
      apply Array.toList_inj.mp; simp [Array.emptyWithCapacity]
    rw [hemp, lookupGroupArgDegs_eq, lookupGroupMultMax_eq]
    exact lookupDegreeLoop_eq lookups degrees k rem (g + 1) _

private theorem lookupDegree32_eq (c : KeyCircuit) (degrees : Array Nat) :
    lookupDegree32 (ofKeyCircuit c) degrees = c.lookupDegree degrees := by
  unfold lookupDegree32 KeyCircuit.lookupDegree
  simp only [ofKeyCircuit, ofGraph, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  rw [lookupDegreeLoop_eq]
  rfl

private theorem min_max_nat (c a b : Nat) : max (min c a) (min c b) = min c (max a b) := by
  omega

private theorem min_add_min_nat (c a b : Nat) : min c (min c a + min c b) = min c (a + b) := by
  omega

private theorem sweepDegCappedLoop_eq (cap dcol dsel : Nat) (nodes : Array (Node Goldilocks)) :
    ∀ (rem i : Nat) (bufC buf : Array Nat), i + rem = nodes.size →
      bufC.size = buf.size →
      (∀ j, bufC.getD j 0 = min cap (buf.getD j 0)) →
      let outC := sweepDegCappedLoop cap dcol dsel (nodes.map ofNode) i rem bufC
      let out := (nodes.toList.drop i).foldl (fun b nd => b.push (Admissible.nodeDeg dcol dsel b nd)) buf
      outC.size = out.size ∧ ∀ j, outC.getD j 0 = min cap (out.getD j 0)
  | 0, i, bufC, buf, h, hsz, hinv => by
    have hge : nodes.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp only [sweepDegCappedLoop, List.drop_eq_nil_of_le hge, List.foldl_nil]
    exact ⟨hsz, hinv⟩
  | rem + 1, i, bufC, buf, h, hsz, hinv => by
    unfold sweepDegCappedLoop
    have hi : i < nodes.size := by omega
    have hiM : i < (nodes.map ofNode).size := by simpa using hi
    have hiL : i < nodes.toList.length := by simpa using hi
    simp only [hiM, ↓reduceDIte, Array.getElem_map]
    rw [List.drop_eq_getElem_cons hiL, List.foldl_cons]
    simp only [Array.getElem_toList]
    have hd :
        (match ofNode nodes[i] with
          | .const _ | .pub _ => 0
          | .var _ => min cap dcol
          | .isFirstRow | .isLastRow => min cap dsel
          | .isTransition => min cap 1
          | .add a b | .sub a b => max (bufC.getD a 0) (bufC.getD b 0)
          | .mul a b => min cap (bufC.getD a 0 + bufC.getD b 0)
          | .neg a => bufC.getD a 0) =
        min cap (Admissible.nodeDeg dcol dsel buf nodes[i]) := by
      cases nodes[i] with
      | const _ | pub _ => simp [ofNode, Admissible.nodeDeg]
      | var _ | isFirstRow | isLastRow | isTransition => rfl
      | add a b | sub a b =>
        simp only [ofNode, Admissible.nodeDeg, hinv a, hinv b]; exact min_max_nat cap _ _
      | mul a b =>
        simp only [ofNode, Admissible.nodeDeg, hinv a, hinv b]; exact min_add_min_nat cap _ _
      | neg a =>
        simp only [ofNode, Admissible.nodeDeg, hinv a]
    refine Eq.subst (motive := fun d =>
      let outC := sweepDegCappedLoop cap dcol dsel (nodes.map ofNode) (i + 1) rem (bufC.push d)
      let out := (nodes.toList.drop (i + 1)).foldl (fun b nd => b.push (Admissible.nodeDeg dcol dsel b nd))
        (buf.push (Admissible.nodeDeg dcol dsel buf nodes[i]))
      outC.size = out.size ∧ ∀ j, outC.getD j 0 = min cap (out.getD j 0)) hd.symm ?_
    apply sweepDegCappedLoop_eq cap dcol dsel nodes rem (i + 1) _ _ (by omega)
    · simp [hsz]
    · intro j
      by_cases hj : j < buf.size
      · have hjC : j < bufC.size := by omega
        have hj1 : j < (buf.push (Admissible.nodeDeg dcol dsel buf nodes[i])).size := by simp; omega
        have hjC1 : j < (bufC.push (min cap (Admissible.nodeDeg dcol dsel buf nodes[i]))).size := by simp; omega
        rw [array_getD_lt _ _ hjC1, array_getD_lt _ _ hj1, Array.getElem_push_lt hjC, Array.getElem_push_lt hj]
        have h1 := hinv j
        rw [array_getD_lt _ _ hjC, array_getD_lt _ _ hj] at h1
        exact h1
      · by_cases heq : j = buf.size
        · subst heq
          have h1 : buf.size < (buf.push (Admissible.nodeDeg dcol dsel buf nodes[i])).size := by simp
          have h2 : buf.size < (bufC.push (min cap (Admissible.nodeDeg dcol dsel buf nodes[i]))).size := by simp [hsz]
          rw [array_getD_lt _ _ h2, array_getD_lt _ _ h1, Array.getElem_push_eq]
          have h3 : (bufC.push (min cap (Admissible.nodeDeg dcol dsel buf nodes[i])))[buf.size]'h2 =
              min cap (Admissible.nodeDeg dcol dsel buf nodes[i]) := by
            simp [← hsz]
          rw [h3]
        · have h1 : ¬ (j < (buf.push (Admissible.nodeDeg dcol dsel buf nodes[i])).size) := by simp; omega
          have h2 : ¬ (j < (bufC.push (min cap (Admissible.nodeDeg dcol dsel buf nodes[i]))).size) := by simp [hsz]; omega
          rw [array_getD_ge _ _ h2, array_getD_ge _ _ h1]
          simp

private theorem zerosUnderCap_eq (degsC degs zeros : Array Nat) (cap : Nat)
    (hinv : ∀ j, degsC.getD j 0 = min cap (degs.getD j 0)) :
    ∀ (rem i : Nat), i + rem = zeros.size →
      zerosUnderCap degsC zeros cap i rem =
        (zeros.toList.drop i).all (fun z => decide (degs.getD z 0 < cap))
  | 0, i, h => by
    have hge : zeros.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [zerosUnderCap, List.drop_eq_nil_of_le hge]
  | rem + 1, i, h => by
    unfold zerosUnderCap
    have hi : i < zeros.size := by omega
    have hiL : i < zeros.toList.length := by simpa using hi
    simp only [hi, ↓reduceDIte, hinv]
    rw [List.drop_eq_getElem_cons hiL, List.all_cons]
    simp only [Array.getElem_toList]
    have hiff : (min cap (degs.getD zeros[i] 0) < cap) ↔ (degs.getD zeros[i] 0 < cap) := by omega
    by_cases hlt : degs.getD zeros[i] 0 < cap
    · have hlt' : min cap (degs.getD zeros[i] 0) < cap := hiff.mpr hlt
      simp only [hlt, hlt', decide_true, Bool.true_and, ↓reduceIte]
      exact zerosUnderCap_eq degsC degs zeros cap hinv rem (i + 1) (by omega)
    · have hlt' : ¬ (min cap (degs.getD zeros[i] 0) < cap) := fun hx => hlt (hiff.mp hx)
      simp only [hlt, hlt', decide_false, Bool.false_and, ↓reduceIte]

private theorem maxDegOfIndices_minCap (degsC degs indices : Array Nat) (cap : Nat)
    (hinv : ∀ j, degsC.getD j 0 = min cap (degs.getD j 0)) :
    ∀ (rem i acc : Nat), i + rem = indices.size →
      maxDegOfIndices degsC indices i rem (min cap acc) =
        min cap (maxDegOfIndices degs indices i rem acc)
  | 0, _, _, _ => rfl
  | rem + 1, i, acc, h => by
    unfold maxDegOfIndices
    have hi : i < indices.size := by omega
    simp only [hi, ↓reduceDIte, hinv]
    rw [min_max_nat]
    exact maxDegOfIndices_minCap degsC degs indices cap hinv rem (i + 1) _ (by omega)

private theorem lookupGroupSumCapped_eq (degsC degs : Array Nat) (lookups : Array Lookup) (cap : Nat)
    (hinv : ∀ j, degsC.getD j 0 = min cap (degs.getD j 0)) :
    ∀ (rem j acc : Nat),
      lookupGroupSumCapped degsC lookups cap j rem (min cap acc) =
        min cap (acc + ((List.range' j rem 1).map fun idx =>
          Model.lookupArgDeg degs (lookups.getD idx default)).sum)
  | 0, _, acc => by simp [lookupGroupSumCapped]
  | rem + 1, j, acc => by
    unfold lookupGroupSumCapped
    dsimp only
    rw [List.range'_succ, List.map_cons, List.sum_cons]
    have hmd : maxDegOfIndices degsC (lookups.getD j default).args 0 (lookups.getD j default).args.size 0 =
        min cap (Model.lookupArgDeg degs (lookups.getD j default)) := by
      have hm := maxDegOfIndices_minCap degsC degs (lookups.getD j default).args cap hinv
        (lookups.getD j default).args.size 0 0 (Nat.zero_add _)
      simp only [Nat.min_zero] at hm
      rw [hm]
      congr 1
      rw [maxDegOfIndices_eq degs _ _ 0 0 (Nat.zero_add _), List.drop_zero,
        Model.lookupArgDeg, Array.foldl_toList]
    rw [hmd, min_add_min_nat, lookupGroupSumCapped_eq degsC degs lookups cap hinv rem (j + 1)]
    congr 1; omega

private theorem lookupGroupMultUnderCap_eq (degsC degs : Array Nat) (lookups : Array Lookup)
    (s cap : Nat) (hinv : ∀ j, degsC.getD j 0 = min cap (degs.getD j 0)) (hs : s < cap) :
    ∀ (rem j : Nat),
      (∀ idx, j ≤ idx → idx < j + rem → Model.lookupArgDeg degs (lookups.getD idx default) ≤ s) →
      lookupGroupMultUnderCap degsC lookups s cap j rem =
        (List.range' j rem 1).all fun idx =>
          decide (degs.getD (lookups.getD idx default).multiplicity 0 +
            (s - Model.lookupArgDeg degs (lookups.getD idx default)) < cap)
  | 0, _, _ => rfl
  | rem + 1, j, hle => by
    unfold lookupGroupMultUnderCap
    dsimp only
    rw [List.range'_succ, List.all_cons]
    have hj : Model.lookupArgDeg degs (lookups.getD j default) ≤ s := hle j (Nat.le_refl _) (by omega)
    have hmd : maxDegOfIndices degsC (lookups.getD j default).args 0 (lookups.getD j default).args.size 0 =
        Model.lookupArgDeg degs (lookups.getD j default) := by
      have hm := maxDegOfIndices_minCap degsC degs (lookups.getD j default).args cap hinv
        (lookups.getD j default).args.size 0 0 (Nat.zero_add _)
      simp only [Nat.min_zero] at hm
      rw [hm, maxDegOfIndices_eq degs _ _ 0 0 (Nat.zero_add _), List.drop_zero]
      have hf : ((lookups.getD j default).args.toList).foldl (fun a n => max a (degs.getD n 0)) 0 =
          Model.lookupArgDeg degs (lookups.getD j default) := by
        unfold Model.lookupArgDeg; rw [Array.foldl_toList]
      rw [hf]; omega
    rw [hmd, hinv]
    have hiff : (min cap (degs.getD (lookups.getD j default).multiplicity 0) +
        (s - Model.lookupArgDeg degs (lookups.getD j default)) < cap) ↔
        (degs.getD (lookups.getD j default).multiplicity 0 +
          (s - Model.lookupArgDeg degs (lookups.getD j default)) < cap) := by omega
    by_cases hok : degs.getD (lookups.getD j default).multiplicity 0 +
        (s - Model.lookupArgDeg degs (lookups.getD j default)) < cap
    · have hok' := hiff.mpr hok
      simp only [hok, hok', decide_true, Bool.true_and, ↓reduceIte]
      exact lookupGroupMultUnderCap_eq degsC degs lookups s cap hinv hs rem (j + 1)
        (fun idx h1 h2 => hle idx (by omega) (by omega))
    · have hok' : ¬ (min cap (degs.getD (lookups.getD j default).multiplicity 0) +
        (s - Model.lookupArgDeg degs (lookups.getD j default)) < cap) := fun hx => hok (hiff.mp hx)
      simp only [hok, hok', decide_false, Bool.false_and, ↓reduceIte]

theorem extract_getD_eq {α : Type} [Inhabited α] (a : Array α) (start stop off : Nat)
    (hoff : off < min stop a.size - start) :
    (a.extract start stop).getD off default = a.getD (start + off) default := by
  have hsz : (a.extract start stop).size = min stop a.size - start := by simp [Array.size_extract]
  have h1 : off < (a.extract start stop).size := by omega
  have h2 : start + off < a.size := by omega
  rw [array_getD_lt _ _ h1, array_getD_lt _ _ h2, Array.getElem_extract]

private theorem list_range_map_shift {α : Type} (f : Nat → α) :
    ∀ n start, (List.range n).map (fun o => f (start + o)) = (List.range' start n 1).map f
  | 0, _ => rfl
  | n + 1, start => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.range'_succ, List.map_cons, Nat.add_zero]
    congr 1
    have hcomp : ((fun o => f (start + o)) ∘ Nat.succ) = fun o => f ((start + 1) + o) := by
      funext o; show f (start + (o + 1)) = f ((start + 1) + o); congr 1; omega
    rw [hcomp]
    exact list_range_map_shift f n (start + 1)

private theorem list_sum_ge_elem (f : Nat → Nat) :
    ∀ (rem start idx : Nat), start ≤ idx → idx < start + rem →
      f idx ≤ ((List.range' start rem 1).map f).sum
  | 0, _, _, h1, h2 => by omega
  | rem + 1, start, idx, h1, h2 => by
    rw [List.range'_succ, List.map_cons, List.sum_cons]
    by_cases heq : idx = start
    · subst heq; omega
    · have ih := list_sum_ge_elem f rem (start + 1) idx (by omega) (by omega)
      omega

private theorem lookupGroupsFitLoop_eq (degsC degs : Array Nat) (lookups : Array Lookup)
    (n cap size : Nat) (hinv : ∀ j, degsC.getD j 0 = min cap (degs.getD j 0)) :
    ∀ (rem j : Nat),
      lookupGroupsFitLoop degsC lookups n cap size j rem =
        (List.range' j rem 1).all fun g =>
          Model.lookupGroupFits degs n cap (lookups.extract (g * size) ((g + 1) * size))
  | 0, _ => rfl
  | rem + 1, j => by
    unfold lookupGroupsFitLoop
    dsimp only
    rw [List.range'_succ, List.all_cons]
    have hstop : (j + 1) * size = j * size + size := by rw [Nat.succ_mul]
    have hgsz : (lookups.extract (j * size) ((j + 1) * size)).size =
        min (j * size + size) lookups.size - j * size := by
      simp [Array.size_extract, hstop]
    let start := j * size
    let cnt := min (start + size) lookups.size - start
    have hmap :
        ((List.range (lookups.extract start ((j + 1) * size)).size).map fun o =>
          Model.lookupArgDeg degs ((lookups.extract start ((j + 1) * size)).getD o default)) =
        ((List.range' start cnt 1).map fun idx => Model.lookupArgDeg degs (lookups.getD idx default)) := by
      rw [hgsz, ← list_range_map_shift]
      apply List.map_congr_left
      intro o ho
      rw [List.mem_range] at ho
      rw [extract_getD_eq lookups start ((j + 1) * size) o (by rw [hstop]; exact ho)]
    have hsC : lookupGroupSumCapped degsC lookups cap start cnt 0 =
        min cap ((List.range' start cnt 1).map fun idx =>
          Model.lookupArgDeg degs (lookups.getD idx default)).sum := by
      have hm := lookupGroupSumCapped_eq degsC degs lookups cap hinv cnt start 0
      simp only [Nat.min_zero, Nat.zero_add] at hm
      exact hm
    let sRaw := ((List.range' start cnt 1).map fun idx =>
      Model.lookupArgDeg degs (lookups.getD idx default)).sum
    have hgroupEq :
        (decide (min cap sRaw + (n - 1) < cap) &&
          lookupGroupMultUnderCap degsC lookups (min cap sRaw) cap start cnt) =
        Model.lookupGroupFits degs n cap (lookups.extract start ((j + 1) * size)) := by
      unfold Model.lookupGroupFits
      dsimp only
      rw [hmap]
      by_cases hlt : sRaw + (n - 1) < cap
      · have hsLt : sRaw < cap := by omega
        have hmin : min cap sRaw = sRaw := by omega
        rw [hmin]
        have hltD : ((List.range' start cnt 1).map fun idx =>
            Model.lookupArgDeg degs (lookups.getD idx default)).sum + (n - 1) < cap := hlt
        simp only [hlt, hltD, decide_true, Bool.true_and]
        rw [lookupGroupMultUnderCap_eq degsC degs lookups sRaw cap hinv hsLt cnt start
          (fun idx h1 h2 => list_sum_ge_elem (fun k => Model.lookupArgDeg degs (lookups.getD k default)) cnt start idx h1 h2)]
        rw [hgsz]
        have hmap2 :
            ((List.range cnt).map fun o =>
              decide (degs.getD ((lookups.extract start ((j + 1) * size)).getD o default).multiplicity 0 +
                (sRaw - Model.lookupArgDeg degs ((lookups.extract start ((j + 1) * size)).getD o default)) < cap)) =
            ((List.range' start cnt 1).map fun idx =>
              decide (degs.getD (lookups.getD idx default).multiplicity 0 +
                (sRaw - Model.lookupArgDeg degs (lookups.getD idx default)) < cap)) := by
          rw [← list_range_map_shift]
          apply List.map_congr_left
          intro o ho
          rw [List.mem_range] at ho
          rw [extract_getD_eq lookups start ((j + 1) * size) o (by rw [hstop]; exact ho)]
        have hall_eq : ∀ {α : Type} (l1 l2 : List α) (f1 f2 : α → Bool),
            l1.map f1 = l2.map f2 → l1.all f1 = l2.all f2 := by
          intro α l1
          induction l1 with
          | nil =>
            intro l2 f1 f2 hm
            cases l2 with | nil => rfl | cons _ _ => simp at hm
          | cons x xs ih =>
            intro l2 f1 f2 hm
            cases l2 with
            | nil => simp at hm
            | cons y ys =>
              simp only [List.map_cons, List.cons.injEq] at hm
              simp only [List.all_cons, hm.1, ih ys f1 f2 hm.2]
        exact (hall_eq _ _ _ _ hmap2).symm
      · have hlt' : ¬ (min cap sRaw + (n - 1) < cap) := by omega
        have hltD : ¬ (((List.range' start cnt 1).map fun idx =>
            Model.lookupArgDeg degs (lookups.getD idx default)).sum + (n - 1) < cap) := hlt
        simp only [hlt', hltD, decide_false, Bool.false_and]
    dsimp only [sRaw] at hgroupEq
    change (if (decide (lookupGroupSumCapped degsC lookups cap start cnt 0 + (n - 1) < cap) &&
        lookupGroupMultUnderCap degsC lookups (lookupGroupSumCapped degsC lookups cap start cnt 0) cap start cnt) = true then _ else false) = _
    rw [hsC, hgroupEq]
    cases Model.lookupGroupFits degs n cap (lookups.extract start ((j + 1) * size)) with
    | false => rfl
    | true =>
      simp only [Bool.true_and, ↓reduceIte]
      exact lookupGroupsFitLoop_eq degsC degs lookups n cap size hinv rem (j + 1)

private theorem quotientFitsAt32_eq (g : Graph Goldilocks) (qd gs k : Nat) :
    quotientFitsAt32 (ofGraph g) qd gs k = g.quotientFitsAt qd gs k := by
  unfold quotientFitsAt32 Graph.quotientFitsAt lookupGroups
  dsimp only [ofGraph]
  let n := 2 ^ k
  let cap := (qd + 1) * n
  have hemp : Array.emptyWithCapacity g.nodes.size = (#[] : Array Nat) := by
    apply Array.toList_inj.mp; simp [Array.emptyWithCapacity]
  rw [Array.size_map, hemp]
  have ⟨_, hinv⟩ := sweepDegCappedLoop_eq cap (n - 1) (n - 1) g.nodes g.nodes.size 0 #[] #[]
    (Nat.zero_add _) rfl (fun j => by simp [Array.getD])
  have hsweep : (g.nodes.toList.drop 0).foldl (fun b nd => b.push (Admissible.nodeDeg (n - 1) (n - 1) b nd)) #[] =
      Admissible.sweepDeg (n - 1) (n - 1) g.nodes := by
    simp [Admissible.sweepDeg, Array.foldl_toList]
  rw [hsweep] at hinv
  rw [zerosUnderCap_eq _ _ g.zeros cap hinv g.zeros.size 0 (Nat.zero_add _), List.drop_zero,
    Array.all_toList]
  rw [lookupGroupsFitLoop_eq _ _ g.lookups n cap (max gs 1) hinv]
  have hrange : List.range' 0 (max ((g.lookups.size + (max gs 1 - 1)) / max gs 1) 1) 1 =
      List.range (max ((g.lookups.size + (max gs 1 - 1)) / max gs 1) 1) := by
    simp [List.range_eq_range']
  rw [hrange]

private theorem quotientFitsLoop32_eq (g : Graph Goldilocks) (qd gs : Nat) :
    ∀ (rem k : Nat),
      quotientFitsLoop32 (ofGraph g) qd gs k rem =
        (List.range' k rem 1).all fun j => g.quotientFitsAt qd gs j
  | 0, _ => rfl
  | rem + 1, k => by
    unfold quotientFitsLoop32
    rw [List.range'_succ, List.all_cons, quotientFitsAt32_eq]
    cases g.quotientFitsAt qd gs k with
    | false => rfl
    | true => simpa using quotientFitsLoop32_eq g qd gs rem (k + 1)

private theorem validateCircuit32_eq (logBlowup : Nat) (c : KeyCircuit)
    (hsmall : c.maxConstraintDegree < 2 ^ 16) :
    validateCircuit32 logBlowup (ofKeyCircuit c) = c.validate logBlowup := by
  unfold validateCircuit32 KeyCircuit.validate
  have hqd := keyCircuit32_quotientDegree_eq c hsmall
  have hbody :
      (if !(1 ≤ c.lookupGroupSize && c.lookupGroupSize ≤ 8) then none
       else if !(c.lookupPrefixLen ≤ (ofKeyCircuit c).graph.nodes.size) then none
       else match recomputeDegrees32 (ofKeyCircuit c).graph.nodes with
         | none => none
         | some degrees =>
           if !nodeBoundsLoop (ofKeyCircuit c) (ofKeyCircuit c).stage2Width 0 (ofKeyCircuit c).graph.nodes.size then none
           else if !allLtNatLoop c.graph.zeros (ofKeyCircuit c).graph.nodes.size 0 c.graph.zeros.size then none
           else if !lookupsInPrefixLoop c.graph.lookups c.lookupPrefixLen 0 c.graph.lookups.size then none
           else if !contextsOk32 (ofKeyCircuit c) then none
           else
             let userMax := maxDegOfIndices degrees c.graph.zeros 0 c.graph.zeros.size 0
             if max userMax (lookupDegree32 (ofKeyCircuit c) degrees) != c.maxConstraintDegree then none
             else if !decide ((ofKeyCircuit c).quotientDegree ≤ 2 ^ logBlowup) then none
             else if !quotientFitsLoop32 (ofKeyCircuit c).graph (ofKeyCircuit c).quotientDegree c.lookupGroupSize 0 33 then none
             else some userMax) =
      (if !(1 ≤ c.lookupGroupSize && c.lookupGroupSize ≤ maxLookupGroup) then none
       else if !(c.lookupPrefixLen ≤ c.graph.nodes.size) then none
       else do
         let degrees ← recomputeDegrees? c.graph.nodes
         if !c.nodeBoundsOk then none
         if !c.graph.zeros.all (· < c.graph.nodes.size) then none
         if !c.graph.lookups.all (fun l => (lookupRoots l).all (· < c.lookupPrefixLen)) then none
         if !c.contextsOk then none
         let userMax := c.graph.zeros.foldl (fun acc z => max acc (degrees.getD z 0)) 0
         if max userMax (c.lookupDegree degrees) != c.maxConstraintDegree then none
         if !decide (c.quotientDegree ≤ 2 ^ logBlowup) then none
         if !c.graph.quotientFits c.quotientDegree c.lookupGroupSize twoAdicity then none
         some userMax) := by
    have hmlg : (decide (1 ≤ c.lookupGroupSize) && decide (c.lookupGroupSize ≤ 8)) =
        (decide (1 ≤ c.lookupGroupSize) && decide (c.lookupGroupSize ≤ maxLookupGroup)) := rfl
    rw [hmlg]
    cases (decide (1 ≤ c.lookupGroupSize) && decide (c.lookupGroupSize ≤ maxLookupGroup)) with
    | false => rfl
    | true =>
      have hsz : (ofKeyCircuit c).graph.nodes.size = c.graph.nodes.size := Array.size_map
      rw [hsz]
      cases decide (c.lookupPrefixLen ≤ c.graph.nodes.size) with
      | false => rfl
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind, Option.bind]
        have hrec : recomputeDegrees32 (ofKeyCircuit c).graph.nodes = recomputeDegrees? c.graph.nodes :=
          recomputeDegrees32_eq c.graph.nodes
        rw [hrec]
        cases recomputeDegrees? c.graph.nodes with
        | none => rfl
        | some degrees =>
          dsimp only
          have hnb : nodeBoundsLoop (ofKeyCircuit c) (ofKeyCircuit c).stage2Width 0 c.graph.nodes.size = c.nodeBoundsOk := by
            have h1 := nodeBoundsLoop_eq c c.graph.nodes.size 0 (Nat.zero_add _)
            rw [List.drop_zero, Array.all_toList] at h1
            rw [h1]; rfl
          rw [hnb]
          cases c.nodeBoundsOk with
          | false => rfl
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            rw [allLtNatLoop_eq c.graph.zeros c.graph.nodes.size c.graph.zeros.size 0 (Nat.zero_add _),
              List.drop_zero, Array.all_toList]
            cases c.graph.zeros.all (· < c.graph.nodes.size) with
            | false => rfl
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              rw [lookupsInPrefixLoop_eq c.graph.lookups c.lookupPrefixLen c.graph.lookups.size 0 (Nat.zero_add _),
                List.drop_zero, Array.all_toList]
              cases c.graph.lookups.all (fun l => (lookupRoots l).all (· < c.lookupPrefixLen)) with
              | false => rfl
              | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                rw [contextsOk32_eq]
                cases c.contextsOk with
                | false => rfl
                | true =>
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  rw [maxDegOfIndices_eq degrees c.graph.zeros c.graph.zeros.size 0 0 (Nat.zero_add _),
                    List.drop_zero, ← Array.foldl_toList]
                  rw [lookupDegree32_eq]
                  cases (max (c.graph.zeros.toList.foldl (fun a n => max a (degrees.getD n 0)) 0)
                      (c.lookupDegree degrees) != c.maxConstraintDegree) with
                  | true => rfl
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    rw [hqd]
                    cases decide (c.quotientDegree ≤ 2 ^ logBlowup) with
                    | false => rfl
                    | true =>
                      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                      change (if !quotientFitsLoop32 (ofGraph c.graph) c.quotientDegree c.lookupGroupSize 0 33 then none else _) = _
                      rw [quotientFitsLoop32_eq]
                      have hr : List.range' 0 33 1 = List.range (twoAdicity + 1) := by
                        simp [twoAdicity, List.range_eq_range']
                      rw [hr]; rfl
  dsimp only [ofKeyCircuit]
  cases hh0 : c.preprocessedHeight == 0 with
  | true =>
    cases hpw : c.preprocessedWidth == 0 with
    | true =>
      have hpw' : (c.preprocessedWidth != 0) = false := by simp [bne, hpw]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpw']
      exact hbody
    | false =>
      have hpw' : (c.preprocessedWidth != 0) = true := by simp [bne, hpw]
      simp [hpw']
  | false =>
    cases hpow : (c.preprocessedHeight &&& (c.preprocessedHeight - 1)) == 0 with
    | true =>
      have hpow' : ((c.preprocessedHeight &&& (c.preprocessedHeight - 1)) != 0) = false := by simp [bne, hpow]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpow']
      exact hbody
    | false =>
      have hpow' : ((c.preprocessedHeight &&& (c.preprocessedHeight - 1)) != 0) = true := by simp [bne, hpow]
      simp [hpow']

private theorem validateCircuitsLoop_eq (logBlowup : Nat) (circuits : Array KeyCircuit)
    (hsmall : ∀ c ∈ circuits.toList, c.maxConstraintDegree < 2 ^ 16) :
    ∀ (rem i : Nat) (acc : Array Nat), i + rem = circuits.size →
      validateCircuitsLoop logBlowup (circuits.map ofKeyCircuit) i rem acc =
        (circuits.toList.drop i).foldlM (init := acc) fun a c => do
          let um ← c.validate logBlowup
          some (a.push um)
  | 0, i, acc, h => by
    have hge : circuits.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [validateCircuitsLoop, List.drop_eq_nil_of_le hge]
  | rem + 1, i, acc, h => by
    unfold validateCircuitsLoop
    have hi : i < circuits.size := by omega
    have hiM : i < (circuits.map ofKeyCircuit).size := by simpa using hi
    have hiL : i < circuits.toList.length := by simpa using hi
    simp only [hiM, ↓reduceDIte, Array.getElem_map]
    rw [List.drop_eq_getElem_cons hiL, List.foldlM_cons]
    simp only [Array.getElem_toList]
    have hmem : circuits[i] ∈ circuits.toList := Array.getElem_mem_toList hi
    rw [validateCircuit32_eq logBlowup circuits[i] (hsmall _ hmem)]
    cases circuits[i].validate logBlowup with
    | none => rfl
    | some um =>
      dsimp only [bind, Option.bind]
      exact validateCircuitsLoop_eq logBlowup circuits hsmall rem (i + 1) (acc.push um) (by omega)

private theorem pushVkNode_toList (buf : ByteArray) (nd : Node Goldilocks) :
    (pushVkNode buf (ofNode nd)).data.toList =
      buf.data.toList ++
        match nd with
        | .const a => encU8 0 ++ encFelt a
        | .var col => encU8 1 ++ encU8 (sourceCode col.source) ++ encU8 (if col.next then 1 else 0) ++ encU32 col.index
        | .pub i => encU8 2 ++ encU32 i
        | .isFirstRow => encU8 3
        | .isLastRow => encU8 4
        | .isTransition => encU8 5
        | .add a b => encU8 6 ++ encU32 a ++ encU32 b
        | .sub a b => encU8 7 ++ encU32 a ++ encU32 b
        | .mul a b => encU8 8 ++ encU32 a ++ encU32 b
        | .neg a => encU8 9 ++ encU32 a := by
  cases nd with
  | const a =>
    dsimp only [pushVkNode, ofNode]
    have hfb : ∀ b, (F32.pushBytes b (ofG a)).data.toList = b.data.toList ++ encU64 a.val.toNat := by
      intro b
      unfold F32.pushBytes F32.lo F32.hi ofG
      have h1 : (a.val.toUInt32).toNat = a.val.toNat % 2 ^ 32 := UInt64.toNat_toUInt32 a.val
      have h2 : ((a.val >>> 32).toUInt32).toNat = a.val.toNat / 2 ^ 32 := by
        have h32 : (32 : UInt64).toNat % 64 = 32 := by decide
        have hv := a.val.toNat_lt
        rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, h32, Nat.shiftRight_eq_div_pow,
          Nat.mod_eq_of_lt (by omega)]
      have hl : a.val.toUInt32 = UInt32.ofNat a.val.toNat := by
        apply UInt32.toNat_inj.mp; rw [h1, uint32_ofNat_toNat_eq]
      have hh : (a.val >>> 32).toUInt32 = UInt32.ofNat (a.val.toNat >>> 32) := by
        apply UInt32.toNat_inj.mp; rw [h2, uint32_ofNat_toNat_eq, Nat.shiftRight_eq_div_pow]
        have hv := a.val.toNat_lt; rw [Nat.mod_eq_of_lt (by omega)]
      dsimp only
      rw [hl, hh]
      exact pushU64Nat_toList b a.val.toNat
    rw [hfb, pushU8_toList, List.append_assoc]; rfl
  | var col =>
    rcases col with ⟨src, nxt, idx⟩
    cases src <;> cases nxt <;>
      simp [pushVkNode, ofNode, sourceCode, pushU8_toList, pushU32_toList, encU8, encLE, List.append_assoc]
  | pub _ | isFirstRow | isLastRow | isTransition | add _ _ | sub _ _ | mul _ _ | neg _ =>
    simp [pushVkNode, ofNode, pushU8_toList, pushU32_toList, encU8, encLE, List.append_assoc]

private theorem pushVkNodesLoop_toList (nodes : Array (Node Goldilocks)) :
    ∀ (rem i : Nat) (buf : ByteArray), i + rem = nodes.size →
      (pushVkNodesLoop (nodes.map ofNode) i rem buf).data.toList =
        buf.data.toList ++ (nodes.toList.drop i).flatMap fun
          | .const a => encU8 0 ++ encFelt a
          | .var col => encU8 1 ++ encU8 (sourceCode col.source) ++ encU8 (if col.next then 1 else 0) ++ encU32 col.index
          | .pub i => encU8 2 ++ encU32 i
          | .isFirstRow => encU8 3
          | .isLastRow => encU8 4
          | .isTransition => encU8 5
          | .add a b => encU8 6 ++ encU32 a ++ encU32 b
          | .sub a b => encU8 7 ++ encU32 a ++ encU32 b
          | .mul a b => encU8 8 ++ encU32 a ++ encU32 b
          | .neg a => encU8 9 ++ encU32 a
  | 0, i, buf, h => by
    have hge : nodes.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [pushVkNodesLoop, List.drop_eq_nil_of_le hge]
  | rem + 1, i, buf, h => by
    unfold pushVkNodesLoop
    have hi : i < nodes.size := by omega
    have hiM : i < (nodes.map ofNode).size := by simpa using hi
    have hiL : i < nodes.toList.length := by simpa using hi
    simp only [hiM, ↓reduceDIte, Array.getElem_map]
    rw [List.drop_eq_getElem_cons hiL, List.flatMap_cons]
    simp only [Array.getElem_toList]
    rw [pushVkNodesLoop_toList nodes rem (i + 1) _ (by omega), pushVkNode_toList, List.append_assoc]

private theorem pushU32ArrayLoop_toList (xs : Array Nat) :
    ∀ (rem i : Nat) (buf : ByteArray), i + rem = xs.size →
      (pushU32ArrayLoop xs i rem buf).data.toList =
        buf.data.toList ++ (xs.toList.drop i).flatMap encU32
  | 0, i, buf, h => by
    have hge : xs.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [pushU32ArrayLoop, List.drop_eq_nil_of_le hge]
  | rem + 1, i, buf, h => by
    unfold pushU32ArrayLoop
    have hi : i < xs.size := by omega
    have hiL : i < xs.toList.length := by simpa using hi
    simp only [hi, ↓reduceDIte]
    rw [List.drop_eq_getElem_cons hiL, List.flatMap_cons]
    simp only [Array.getElem_toList]
    rw [pushU32ArrayLoop_toList xs rem (i + 1) _ (by omega), pushU32_toList, List.append_assoc]

private theorem pushVkLookupsLoop_toList (lookups : Array Lookup) :
    ∀ (rem i : Nat) (buf : ByteArray), i + rem = lookups.size →
      (pushVkLookupsLoop lookups i rem buf).data.toList =
        buf.data.toList ++ (lookups.toList.drop i).flatMap fun l =>
          encU32 l.multiplicity ++ encU64 l.args.size ++ encMany encU32 l.args
  | 0, i, buf, h => by
    have hge : lookups.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [pushVkLookupsLoop, List.drop_eq_nil_of_le hge]
  | rem + 1, i, buf, h => by
    unfold pushVkLookupsLoop
    have hi : i < lookups.size := by omega
    have hiL : i < lookups.toList.length := by simpa using hi
    simp only [hi, ↓reduceDIte]
    rw [List.drop_eq_getElem_cons hiL, List.flatMap_cons]
    simp only [Array.getElem_toList]
    rw [pushVkLookupsLoop_toList lookups rem (i + 1) _ (by omega),
      pushU32ArrayLoop_toList _ _ 0 _ (Nat.zero_add _), List.drop_zero,
      pushU64Nat_toList, pushU32_toList]
    simp [encMany, List.append_assoc]

private theorem pushVkCircuitsLoop_toList (circuits : Array KeyCircuit) (userMax : Array Nat) :
    ∀ (rem i : Nat) (buf : ByteArray), i + rem = circuits.size →
      (pushVkCircuitsLoop (circuits.map ofKeyCircuit) userMax i rem buf).data.toList =
        buf.data.toList ++ ((circuits.toList.drop i).zipIdx i).flatMap fun (c, idx) =>
          encU64 c.mainWidth ++ encU64 c.preprocessedWidth ++ encU64 c.preprocessedHeight
            ++ encU64 c.graph.lookups.size ++ encU64 c.stage2Width ++ encU64 numPublics
            ++ encU64 c.lookupGroupSize ++ encU64 c.constraintCount ++ encU64 c.maxConstraintDegree
            ++ encU64 c.lookupPrefixLen ++ encU32 (userMax.getD idx 0)
            ++ encU64 c.graph.nodes.size
            ++ (c.graph.nodes.toList.flatMap fun
              | .const a => encU8 0 ++ encFelt a
              | .var col => encU8 1 ++ encU8 (sourceCode col.source) ++ encU8 (if col.next then 1 else 0) ++ encU32 col.index
              | .pub p => encU8 2 ++ encU32 p
              | .isFirstRow => encU8 3
              | .isLastRow => encU8 4
              | .isTransition => encU8 5
              | .add a b => encU8 6 ++ encU32 a ++ encU32 b
              | .sub a b => encU8 7 ++ encU32 a ++ encU32 b
              | .mul a b => encU8 8 ++ encU32 a ++ encU32 b
              | .neg a => encU8 9 ++ encU32 a)
            ++ encU64 c.graph.zeros.size ++ encMany encU32 c.graph.zeros
            ++ encU64 c.graph.lookups.size
            ++ (c.graph.lookups.toList.flatMap fun l =>
              encU32 l.multiplicity ++ encU64 l.args.size ++ encMany encU32 l.args)
  | 0, i, buf, h => by
    have hge : circuits.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [pushVkCircuitsLoop, List.drop_eq_nil_of_le hge]
  | rem + 1, i, buf, h => by
    unfold pushVkCircuitsLoop
    have hi : i < circuits.size := by omega
    have hiM : i < (circuits.map ofKeyCircuit).size := by simpa using hi
    have hiL : i < circuits.toList.length := by simpa using hi
    simp only [hiM, ↓reduceDIte, Array.getElem_map]
    rw [List.drop_eq_getElem_cons hiL, List.zipIdx_cons, List.flatMap_cons]
    simp only [Array.getElem_toList]
    rw [pushVkCircuitsLoop_toList circuits userMax rem (i + 1) _ (by omega)]
    have hszN : (ofKeyCircuit circuits[i]).graph.nodes.size = circuits[i].graph.nodes.size := Array.size_map
    have hst2 : (ofKeyCircuit circuits[i]).stage2Width = circuits[i].stage2Width := rfl
    have hcc : (ofKeyCircuit circuits[i]).constraintCount = circuits[i].constraintCount := rfl
    rw [hszN, hst2, hcc]
    dsimp only [ofKeyCircuit, ofGraph]
    rw [pushVkLookupsLoop_toList _ _ 0 _ (Nat.zero_add _), List.drop_zero,
      pushU64Nat_toList,
      pushU32ArrayLoop_toList _ _ 0 _ (Nat.zero_add _), List.drop_zero,
      pushU64Nat_toList,
      pushVkNodesLoop_toList _ _ 0 _ (Nat.zero_add _), List.drop_zero]
    simp only [pushU64Nat_toList, pushU32_toList, encMany, numPublics, List.append_assoc]

private theorem vkDigestOf32_eq (circuits : Array KeyCircuit) (userMax : Array Nat) :
    vkDigestOf32 (circuits.map ofKeyCircuit) userMax = vkDigestOf circuits userMax := by
  unfold vkDigestOf32 vkDigestOf
  rw [b3HashVk_eq]
  congr 1
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simp only [Array.size_map]
  rw [pushVkCircuitsLoop_toList circuits userMax circuits.size 0 _ (Nat.zero_add _), List.drop_zero]
  simp only [vkDigestPreimage, pushU64Nat_toList, pushU8_toList, emptyWithCapacity_eq_empty,
    encU8, encLE, List.append_assoc]
  rfl

private theorem trailerLoop32_eq (k : Key) (hsmall : KeySmall k) :
    ∀ (rem ci ranked maxPrepLog : Nat), ci + rem = k.circuits.size →
      trailerLoop32 (ofKey k) ci rem ranked maxPrepLog =
        let res := Id.run (forIn (m := Id) (List.range' ci rem 1) ((none : Option Bool), ranked, maxPrepLog) fun (idx : Nat) st =>
          let c := k.circuits.getD idx default
          let hasPrep := c.preprocessedHeight != 0
          match k.preprocessedIndices.getD idx none with
          | none => if hasPrep then pure (ForInStep.done (some false, st.2.1, st.2.2)) else pure (ForInStep.yield (none, st.2.1, st.2.2))
          | some v =>
            if !hasPrep || v != st.2.1 then pure (ForInStep.done (some false, st.2.1, st.2.2))
            else pure (ForInStep.yield (none, st.2.1 + 1, max st.2.2 (Nat.log2 c.preprocessedHeight))))
        match res.1 with
        | some r => r
        | none =>
          match k.preprocessedCommit with
          | none => res.2.1 == 0
          | some cap =>
            if res.2.1 == 0 then false
            else
              let shift := min k.params.capHeight (res.2.2 + k.params.logBlowup)
              decide (shift < 16) && cap.size == 2 ^ shift
  | 0, _, _, _, _ => rfl
  | rem + 1, ci, ranked, maxPrepLog, h => by
    rw [List.range'_succ]
    unfold trailerLoop32
    simp only [List.forIn_cons, Id.run_bind]
    have hci : ci < k.circuits.size := by omega
    have hciM : ci < (k.circuits.map ofKeyCircuit).size := by simpa using hci
    have hget : (ofKey k).circuits.getD ci default = ofKeyCircuit (k.circuits.getD ci default) := by
      dsimp only [ofKey]
      rw [array_getD_lt _ _ hciM, array_getD_lt _ _ hci, Array.getElem_map]
    rw [hget]
    have hmem : k.circuits.getD ci default ∈ k.circuits.toList := by
      rw [array_getD_lt _ _ hci]
      exact Array.getElem_mem_toList hci
    have hph : (k.circuits.getD ci default).preprocessedHeight < 2 ^ 64 := by
      have := (hsmall _ hmem).2; omega
    dsimp only [ofKey, ofKeyCircuit]
    cases hpi : k.preprocessedIndices.getD ci none with
    | none =>
      dsimp only
      by_cases hhp : ((k.circuits.getD ci default).preprocessedHeight != 0) = true
      · simp only [hhp, ↓reduceIte]; rfl
      · simp only [hhp]
        exact trailerLoop32_eq k hsmall rem (ci + 1) ranked maxPrepLog (by omega)
    | some v =>
      dsimp only
      by_cases hbad : (!((k.circuits.getD ci default).preprocessedHeight != 0) || v != ranked) = true
      · simp only [hbad, ↓reduceIte]; rfl
      · simp only [hbad]
        rw [natLog2_eq hph]
        exact trailerLoop32_eq k hsmall rem (ci + 1) (ranked + 1) _ (by omega)

private theorem trailerOk32_eq (k : Key) (hsmall : KeySmall k) :
    trailerOk32 (ofKey k) = k.trailerOk := by
  unfold trailerOk32 Key.trailerOk
  have hszEq : (ofKey k).circuits.size = k.circuits.size := Array.size_map
  have hpiEq : (ofKey k).preprocessedIndices = k.preprocessedIndices := rfl
  rw [hszEq, hpiEq]
  cases hsz : k.preprocessedIndices.size != k.circuits.size with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Std.Legacy.Range.forIn_eq_forIn_range',
      Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, Id.run_bind]
    have htr := trailerLoop32_eq k hsmall k.circuits.size 0 0 0 (Nat.zero_add _)
    rw [htr]
    have hforEq : ∀ (f : Nat → Option Bool × Nat × Nat → Id (ForInStep (Option Bool × Nat × Nat))),
        (∀ idx st, f idx st =
          let c := k.circuits.getD idx default
          let hasPrep := c.preprocessedHeight != 0
          match k.preprocessedIndices.getD idx none with
          | none => if hasPrep then pure (ForInStep.done (some false, st.2.1, st.2.2)) else pure (ForInStep.yield (none, st.2.1, st.2.2))
          | some v =>
            if !hasPrep || v != st.2.1 then pure (ForInStep.done (some false, st.2.1, st.2.2))
            else pure (ForInStep.yield (none, st.2.1 + 1, max st.2.2 (Nat.log2 c.preprocessedHeight)))) →
        Id.run (forIn (m := Id) (List.range' 0 k.circuits.size 1) ((none : Option Bool), 0, 0) f) =
        Id.run (forIn (m := Id) (List.range' 0 k.circuits.size 1) ((none : Option Bool), 0, 0) fun (idx : Nat) st =>
          let c := k.circuits.getD idx default
          let hasPrep := c.preprocessedHeight != 0
          match k.preprocessedIndices.getD idx none with
          | none => if hasPrep then pure (ForInStep.done (some false, st.2.1, st.2.2)) else pure (ForInStep.yield (none, st.2.1, st.2.2))
          | some v =>
            if !hasPrep || v != st.2.1 then pure (ForInStep.done (some false, st.2.1, st.2.2))
            else pure (ForInStep.yield (none, st.2.1 + 1, max st.2.2 (Nat.log2 c.preprocessedHeight)))) := by
      intro f hf; congr 2; funext idx st; exact hf idx st
    rw [hforEq _ (fun idx st => by cases k.preprocessedIndices.getD idx none <;> rfl)]
    conv => rhs; rw [hforEq _ (fun idx st => by cases k.preprocessedIndices.getD idx none <;> rfl)]
    dsimp only
    generalize Id.run (forIn (m := Id) (List.range' 0 k.circuits.size 1) ((none : Option Bool), 0, 0) _) = res
    cases res.1 with
    | some _ => rfl
    | none =>
      cases k.preprocessedCommit with
      | none => rfl
      | some cap =>
        cases res.2.1 == 0 <;> rfl

theorem keyCheck32_eq (k : Key) (hsmall : KeySmall k) :
    keyCheck32 (ofKey k) = k.check := by
  unfold keyCheck32 Key.check KeyParams.ok
  have h2a : decide (k.params.logBlowup ≤ 32) = decide (k.params.logBlowup ≤ twoAdicity) := rfl
  have hcp : decide (k.params.commitPowBits ≤ 32) = decide (k.params.commitPowBits ≤ maxPowBits) := rfl
  have hqp : decide (k.params.queryPowBits ≤ 32) = decide (k.params.queryPowBits ≤ maxPowBits) := rfl
  have hmc : validateCircuitsLoop k.params.logBlowup (k.circuits.map ofKeyCircuit) 0 (k.circuits.map ofKeyCircuit).size
      (Array.emptyWithCapacity (k.circuits.map ofKeyCircuit).size) = k.circuits.mapM (KeyCircuit.validate k.params.logBlowup) := by
    rw [Array.size_map]
    have hemp : Array.emptyWithCapacity k.circuits.size = (#[] : Array Nat) := by
      apply Array.toList_inj.mp; simp [Array.emptyWithCapacity]
    rw [hemp, validateCircuitsLoop_eq k.params.logBlowup k.circuits (fun c hc => (hsmall c hc).1) k.circuits.size 0 #[] (Nat.zero_add _),
      List.drop_zero, Array.mapM_eq_foldlM, Array.foldlM_toList]
    congr 1; funext a c; cases c.validate k.params.logBlowup <;> rfl
  have htr := trailerOk32_eq k hsmall
  change (decide (1 ≤ k.params.logBlowup) && decide (k.params.logBlowup ≤ 32) &&
    decide (k.params.commitPowBits ≤ 32) && decide (k.params.queryPowBits ≤ 32) &&
    match validateCircuitsLoop k.params.logBlowup (k.circuits.map ofKeyCircuit) 0 (k.circuits.map ofKeyCircuit).size
      (Array.emptyWithCapacity (k.circuits.map ofKeyCircuit).size) with
    | none => false
    | some userMax => digestBeq k.vkDigest (vkDigestOf32 (k.circuits.map ofKeyCircuit) userMax) && trailerOk32 (ofKey k)) = _
  rw [h2a, hcp, hqp, hmc, htr]
  cases k.circuits.mapM (KeyCircuit.validate k.params.logBlowup) with
  | none => rfl
  | some userMax => dsimp only; rw [digestBeq_eq, vkDigestOf32_eq]

private theorem keyCircuitsToCircuits_eq (cs : Array KeyCircuit) :
    ∀ (rem i : Nat) (acc : Array (Circuit F32)), i + rem = cs.size →
      (keyCircuitsToCircuits (cs.map ofKeyCircuit) i rem acc).toList =
        acc.toList ++ (cs.toList.drop i).map (fun c => ofCircuit c.toCircuit)
  | 0, i, acc, h => by
    have hge : cs.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [keyCircuitsToCircuits, List.drop_eq_nil_of_le hge]
  | rem + 1, i, acc, h => by
    unfold keyCircuitsToCircuits
    have hi : i < cs.size := by omega
    have hiM : i < (cs.map ofKeyCircuit).size := by simpa using hi
    have hiL : i < cs.toList.length := by simpa using hi
    simp only [hiM, ↓reduceDIte, Array.getElem_map]
    rw [List.drop_eq_getElem_cons hiL, List.map_cons]
    simp only [Array.getElem_toList]
    rw [keyCircuitsToCircuits_eq cs rem (i + 1) _ (by omega), Array.toList_push, List.append_assoc]
    rfl

theorem keyToSystem32_eq (k : Key) :
    keyToSystem32 (ofKey k) = k.toSystem.map ofSystem := by
  unfold keyToSystem32 Key.toSystem Key.buildSystem unpinnedMaxLogLdeHeight
  dsimp only [ofKey]
  by_cases hsp : k.params.stage1Pinning = true
  · simp [hsp]
  · have hspF : k.params.stage1Pinning = false := Bool.eq_false_iff.mpr hsp
    simp only [hspF, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    by_cases hch : (k.params.capHeight != 0) = true
    · simp [hch]
    · have hchF : (k.params.capHeight != 0) = false := Bool.eq_false_iff.mpr hch
      simp only [hchF, Bool.false_eq_true, ↓reduceIte]
      have hcirc : keyCircuitsToCircuits (k.circuits.map ofKeyCircuit) 0 (k.circuits.map ofKeyCircuit).size
          (Array.emptyWithCapacity (k.circuits.map ofKeyCircuit).size) =
          (k.circuits.map KeyCircuit.toCircuit).map ofCircuit := by
        apply Array.toList_inj.mp
        rw [Array.size_map, keyCircuitsToCircuits_eq k.circuits k.circuits.size 0 _ (Nat.zero_add _),
          List.drop_zero]
        simp [Array.emptyWithCapacity, Array.toList_map]
      cases k.preprocessedCommit with
      | none =>
        rw [hcirc]; rfl
      | some cap =>
        dsimp only
        cases hcap : cap.toList with
        | nil =>
          have hsz : cap.size = 0 := by
            have := congrArg List.length hcap; simpa using this
          simp [hsz]
        | cons d rest =>
          cases rest with
          | nil =>
            have hsz : cap.size = 1 := by
              have := congrArg List.length hcap; simpa using this
            have hd0 : cap.getD 0 default = d := by
              have h0 : 0 < cap.size := by omega
              have hget : cap[0] = d := by
                have := congrArg (fun l => l[0]?) hcap
                simpa [Array.getElem?_toList, Array.getElem?_eq_getElem h0] using this
              rw [array_getD_lt _ _ h0, hget]
            rw [hcirc]
            simp only [hsz, beq_self_eq_true, ↓reduceIte, hd0]
            rfl
          | cons _ _ =>
            have hsz : cap.size ≥ 2 := by
              have := congrArg List.length hcap; simp at this; omega
            have hne : (cap.size == 1) = false := beq_false_of_ne (by omega)
            simp [hne]


end Proofs

end Ix.Cert.MultiStark.OuterCompiled

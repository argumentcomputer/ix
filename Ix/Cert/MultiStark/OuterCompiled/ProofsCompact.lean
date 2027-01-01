import Ix.Cert.MultiStark.OuterCompiled.ProofsWire

/-! # Compiled Outer Verifier Compact Proof Proofs (`Ix.Cert.MultiStark.OuterCompiled.ProofsCompact`)

Exact equivalence lemmas for compact `v6` proof decoding and canonical re-encoding
(`decodeCompactV6_32_eq`). -/

set_option autoImplicit false

namespace Ix.Cert.MultiStark.OuterCompiled

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

section Proofs

/-! ### 10.7 Compact Proof Decoder & Canonical Re-Encoder -/

private theorem u8_minBytes (l : List UInt8) (a : Nat) (rest : List UInt8)
    (h : Wire.u8 l = some (a, rest)) : rest.length + 1 ≤ l.length := by
  have := uLEAux_minBytes 1 l a rest h; omega

private theorem decAt_foldlM_push {γ α β : Type} (emb : β → α)
    (f32 : ByteArray → γ → Nat → Option (α × Nat)) (d : γ → Decoder β)
    (hOne : ∀ g bs pos, pos ≤ bs.size → DecAt emb bs pos (f32 bs g pos) (d g (suf bs pos)))
    (loop : ByteArray → List γ → Nat → Array α → Option (Array α × Nat))
    (hNil : ∀ bs pos acc, loop bs [] pos acc = some (acc, pos))
    (hNone : ∀ bs g gs pos acc, f32 bs g pos = none → loop bs (g :: gs) pos acc = none)
    (hSome : ∀ bs g gs pos acc v p, f32 bs g pos = some (v, p) →
      loop bs (g :: gs) pos acc = loop bs gs p (acc.push v)) :
    ∀ (bs : ByteArray) (gs : List γ) (pos : Nat) (acc : Array β), pos ≤ bs.size →
      DecAt (Array.map emb) bs pos (loop bs gs pos (acc.map emb))
        ((gs.foldlM (fun (a : Array β) g => do let y ← d g; pure (a.push y)) acc) (suf bs pos))
  | bs, [], pos, acc, hle => by
    rw [hNil, List.foldlM_nil]
    exact decAt_pure (emb := Array.map emb) hle acc
  | bs, g :: gs, pos, acc, hle => by
    rw [List.foldlM_cons]
    dsimp only [bind, Decoder.bind, pure, Decoder.pure]
    have h1 := hOne g bs pos hle
    cases hr : f32 bs g pos with
    | none =>
      rw [hr] at h1; rw [hNone bs g gs pos _ hr]
      cases hs : d g (suf bs pos) with | none => trivial | some _ => rw [hs] at h1; exact False.elim h1
    | some vp =>
      rcases vp with ⟨v, p⟩; rw [hr] at h1
      cases hs : d g (suf bs pos) with
      | none => rw [hs] at h1; exact False.elim h1
      | some br =>
        rcases br with ⟨b, rest⟩; rw [hs] at h1
        rcases h1 with ⟨rfl, hpos, hple, rfl⟩
        rw [hSome bs g gs pos _ _ _ hr]; dsimp only
        have hpush : (acc.map emb).push (emb b) = (acc.push b).map emb := by simp [Array.map_push]
        rw [hpush]
        have ih := decAt_foldlM_push emb f32 d hOne loop hNil hNone hSome bs gs p (acc.push b) hple
        cases hm : loop bs gs p ((acc.push b).map emb) with
        | none =>
          rw [hm] at ih
          cases hms : (gs.foldlM (fun (a : Array β) g => do let y ← d g; pure (a.push y)) (acc.push b)) (suf bs p) with
          | none => trivial | some _ => rw [hms] at ih; exact False.elim ih
        | some or =>
          rcases or with ⟨out, p'⟩; rw [hm] at ih
          cases hms : (gs.foldlM (fun (a : Array β) g => do let y ← d g; pure (a.push y)) (acc.push b)) (suf bs p) with
          | none => rw [hms] at ih; exact False.elim ih
          | some sr =>
            rcases sr with ⟨sout, srest⟩; rw [hms] at ih
            rcases ih with ⟨rfl, hp', hple', rfl⟩
            exact ⟨rfl, Nat.le_trans hpos hp', hple', rfl⟩

private theorem array_mapM_decoder_eq_foldlM {γ β : Type} (xs : Array γ) (d : γ → Decoder β) :
    xs.mapM d = xs.toList.foldlM (fun (a : Array β) g => do let y ← d g; pure (a.push y)) #[] := by
  rw [Array.mapM_eq_foldlM, Array.foldlM_toList]; congr 1

private theorem activeIndicesLoop_eq (active : Array Bool) :
    ∀ (rem i : Nat), i + rem = active.size →
      activeIndicesLoop active i rem = (List.range' i rem 1).filter (fun idx => active.getD idx false)
  | 0, _, _ => rfl
  | rem + 1, i, h => by
    unfold activeIndicesLoop
    rw [List.range'_succ, List.filter_cons]
    cases active.getD i false with
    | false => exact activeIndicesLoop_eq active rem (i + 1) (by omega)
    | true =>
      simp only [↓reduceIte]
      congr 1
      exact activeIndicesLoop_eq active rem (i + 1) (by omega)

theorem activeIndices32_eq (active : Array Bool) :
    activeIndices32 active = activeIndices active := by
  unfold activeIndices32 activeIndices
  rw [activeIndicesLoop_eq active active.size 0 (Nat.zero_add _), List.range_eq_range']

private theorem activeIndices_lt (active : Array Bool) :
    ∀ ci ∈ activeIndices active, ci < active.size := by
  intro ci hci
  unfold activeIndices at hci
  rw [List.mem_filter, List.mem_range] at hci
  exact hci.1

private theorem nat_testBit_eq_mod2 (b i : Nat) :
    ((b >>> i) % 2 == 1) = b.testBit i := by
  unfold Nat.testBit
  rw [Nat.and_comm, Nat.and_one_is_mod]
  cases h : (b >>> i) % 2 with
  | zero => rfl
  | succ k =>
    have hlt : (b >>> i) % 2 < 2 := Nat.mod_lt _ (by omega)
    have hk : k = 0 := by omega
    subst hk; rfl

private theorem pushByteBits_toList (b : Nat) :
    ∀ (rem i : Nat) (acc : Array Bool),
      (pushByteBits b i rem acc).toList = acc.toList ++ (List.range' i rem 1).map (fun k => b.testBit k)
  | 0, _, acc => by simp [pushByteBits]
  | rem + 1, i, acc => by
    unfold pushByteBits
    rw [List.range'_succ, List.map_cons, pushByteBits_toList b rem (i + 1), Array.toList_push,
      nat_testBit_eq_mod2, List.append_assoc]
    rfl

private theorem pushByteBits_eq_append (b used : Nat) (acc : Array Bool) :
    pushByteBits b 0 used acc = acc ++ (Array.range used).map (fun i => b.testBit i) := by
  apply Array.toList_inj.mp
  rw [pushByteBits_toList, Array.toList_append, Array.toList_map, Array.toList_range, List.range_eq_range']

private theorem readActiveBitsLoop_decAt (bs : ByteArray) (n : Nat) :
    ∀ (rem j pos : Nat) (acc : Array Bool), pos ≤ bs.size →
      DecAt id bs pos
        (readActiveBitsLoop bs n j rem pos acc)
        (((List.range' j rem 1).foldlM
          (fun (a : Array Bool) (k : Nat) => do
            let g ← Wire.activeByte (min 8 (n - 8 * k))
            pure (a ++ g)) acc) (suf bs pos))
  | 0, _, pos, acc, hle => by
    unfold readActiveBitsLoop; rw [List.range'_zero, List.foldlM_nil]
    exact decAt_pure (emb := id) hle acc
  | rem + 1, j, pos, acc, hle => by
    unfold readActiveBitsLoop
    rw [List.range'_succ, List.foldlM_cons]
    dsimp only [Wire.activeByte]
    rw [bind_assoc, bind_assoc]
    refine decAt_step_id (readU8_decRel bs pos) (fun h => by rw [h]) fun b p1 _ hle1 h1 => ?_
    rw [h1]; dsimp only
    rw [bind_assoc]
    refine decAt_step_ensure (decide (b < 2 ^ min 8 (n - 8 * j)))
      (fun hf => by
        have hnot : ¬ (b < 2 ^ min 8 (n - 8 * j)) := of_decide_eq_false hf
        simp only [hnot, ↓reduceIte])
      fun ht => ?_
    have hlt : b < 2 ^ min 8 (n - 8 * j) := of_decide_eq_true ht
    simp only [hlt, ↓reduceIte, pure_bind]
    rw [pushByteBits_eq_append]
    exact readActiveBitsLoop_decAt bs n rem (j + 1) p1 _ hle1

private theorem foldlM_append_eq_mapM_foldl {γ α : Type} (d : γ → Decoder (Array α)) :
    ∀ (gs : List γ) (acc : Array α),
      (gs.foldlM (fun (a : Array α) g => do let y ← d g; pure (a ++ y)) acc) =
      (do let ys ← gs.foldlM (fun (a : Array (Array α)) g => do let y ← d g; pure (a.push y)) #[]; pure (ys.foldl (· ++ ·) acc))
  | [], acc => by simp only [List.foldlM_nil, pure_bind, Array.foldl_empty]
  | g :: gs, acc => by
    have hstep : ∀ (hs : List γ) (a0 : Array α) (as : Array (Array α)),
        (do let ys ← hs.foldlM (fun (a : Array (Array α)) h => do let z ← d h; pure (a.push z)) as; pure (ys.foldl (· ++ ·) a0)) =
        (do let ys ← hs.foldlM (fun (a : Array (Array α)) h => do let z ← d h; pure (a.push z)) #[]; pure (ys.foldl (· ++ ·) (as.foldl (· ++ ·) a0))) := by
      intro hs
      induction hs with
      | nil => intro a0 as; simp only [List.foldlM_nil, pure_bind, Array.foldl_empty]
      | cons h hs' ih =>
        intro a0 as
        funext l
        rw [List.foldlM_cons, List.foldlM_cons, bind_assoc, bind_assoc]
        dsimp only [bind, Decoder.bind, pure, Decoder.pure]
        cases d h l with
        | none => rfl
        | some p =>
          rcases p with ⟨z, r⟩; dsimp only
          have h1 := congrFun (ih a0 (as.push z)) r
          have h2 := congrFun (ih (as.foldl (· ++ ·) a0) (#[].push z)) r
          have hfz : (#[].push z).foldl (· ++ ·) (as.foldl (· ++ ·) a0) = (as.push z).foldl (· ++ ·) a0 := by
            simp only [Array.foldl_push, Array.foldl_empty]
          rw [hfz] at h2
          dsimp only [bind, Decoder.bind, pure, Decoder.pure] at h1 h2 ⊢
          rw [h1, ← h2]
    funext l
    rw [List.foldlM_cons, List.foldlM_cons, bind_assoc, bind_assoc]
    dsimp only [bind, Decoder.bind, pure, Decoder.pure]
    cases d g l with
    | none => rfl
    | some p =>
      rcases p with ⟨y, r⟩; dsimp only
      have ih := congrFun (foldlM_append_eq_mapM_foldl d gs (acc ++ y)) r
      have hs := congrFun (hstep gs acc (#[].push y)) r
      have hfy : (#[].push y).foldl (· ++ ·) acc = acc ++ y := by
        simp only [Array.foldl_push, Array.foldl_empty]
      rw [hfy] at hs
      dsimp only [bind, Decoder.bind, pure, Decoder.pure] at ih hs ⊢
      rw [ih, ← hs]

private theorem readActiveBits32_decAt (bs : ByteArray) {pos : Nat} (n : Nat) (hle : pos ≤ bs.size) :
    DecAt id bs pos (readActiveBits32 bs pos n) (Wire.activeBits n (suf bs pos)) := by
  unfold readActiveBits32 Wire.activeBits
  rw [array_mapM_decoder_eq_foldlM, Array.toList_range, List.range_eq_range', ← foldlM_append_eq_mapM_foldl]
  have hemp : Array.emptyWithCapacity n = (#[] : Array Bool) := by
    apply Array.toList_inj.mp; simp [Array.emptyWithCapacity]
  rw [hemp]
  exact readActiveBitsLoop_decAt bs n ((n + 7) / 8) 0 pos #[] hle

private theorem activeByte_size (used : Nat) (l : List UInt8) (arr : Array Bool) (rest : List UInt8)
    (h : Wire.activeByte used l = some (arr, rest)) : arr.size = used := by
  unfold Wire.activeByte at h
  dsimp only [bind, Decoder.bind, Decoder.ensure, pure, Decoder.pure, Decoder.fail] at h
  cases hu : Wire.u8 l with
  | none => rw [hu] at h; cases h
  | some bp =>
    rcases bp with ⟨b, r1⟩; rw [hu] at h; dsimp only at h
    by_cases hlt : b < 2 ^ used
    · simp only [hlt, decide_true, ↓reduceIte] at h
      injection h with h'; injection h' with ha _; subst ha; simp
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at h; cases h

private theorem readActiveBitsLoop_size (bs : ByteArray) (n : Nat) :
    ∀ (rem j pos : Nat) (acc out : Array Bool) (p : Nat),
      readActiveBitsLoop bs n j rem pos acc = some (out, p) →
      out.size = acc.size + ((List.range' j rem 1).map fun k => min 8 (n - 8 * k)).sum
  | 0, _, _, acc, out, _, h => by
    unfold readActiveBitsLoop at h; injection h with h'; injection h' with ho _; subst ho; simp
  | rem + 1, j, pos, acc, out, p, h => by
    unfold readActiveBitsLoop at h
    cases hu : readU8 bs pos with
    | none => rw [hu] at h; cases h
    | some bp =>
      rcases bp with ⟨b, p1⟩; rw [hu] at h; dsimp only at h
      by_cases hlt : b < 2 ^ min 8 (n - 8 * j)
      · simp only [hlt, ↓reduceIte] at h
        have ih := readActiveBitsLoop_size bs n rem (j + 1) p1 _ out p h
        rw [List.range'_succ, List.map_cons, List.sum_cons, ih, pushByteBits_eq_append]
        simp; omega
      · simp only [hlt, ↓reduceIte] at h; cases h

private theorem sum_min8_blocks (n : Nat) :
    ∀ (rem j : Nat), 8 * (j + rem) ≥ n → 8 * j ≤ n →
      ((List.range' j rem 1).map fun k => min 8 (n - 8 * k)).sum = n - 8 * j
  | 0, j, hge, hle => by simp; omega
  | rem + 1, j, hge, hle => by
    rw [List.range'_succ, List.map_cons, List.sum_cons]
    by_cases h8 : 8 * (j + 1) ≤ n
    · have ih := sum_min8_blocks n rem (j + 1) (by omega) h8
      rw [ih]; omega
    · have hzero : ∀ (r k : Nat), n ≤ 8 * k →
          ((List.range' k r 1).map fun m => min 8 (n - 8 * m)).sum = 0 := by
        intro r
        induction r with
        | zero => intro _ _; rfl
        | succ r' ih' =>
          intro k hk
          rw [List.range'_succ, List.map_cons, List.sum_cons, ih' (k + 1) (by omega)]
          omega
      rw [hzero rem (j + 1) (by omega)]; omega

private theorem readActiveBits32_size (bs : ByteArray) (pos n : Nat) (active : Array Bool) (p : Nat)
    (h : readActiveBits32 bs pos n = some (active, p)) : active.size = n := by
  unfold readActiveBits32 at h
  have hs := readActiveBitsLoop_size bs n ((n + 7) / 8) 0 pos _ active p h
  rw [sum_min8_blocks n ((n + 7) / 8) 0 (by omega) (by omega)] at hs
  simp [Array.emptyWithCapacity] at hs
  exact hs

private theorem readOodMatrix_decAt_aux (bs : ByteArray) (width : Nat) :
    ∀ (pts pos : Nat) (acc : Array (Array GoldilocksExt3)), pos ≤ bs.size →
      DecAt (Array.map (Array.map ofE)) bs pos
        (readOodMatrix bs width pts pos (acc.map (Array.map ofE)))
        (manyAux (many Wire.ext3 width) pts acc (suf bs pos))
  | 0, pos, acc, hle => by
    unfold readOodMatrix manyAux; exact decAt_pure hle acc
  | pts + 1, pos, acc, hle => by
    unfold readOodMatrix manyAux
    by_cases hshort : width * 24 > bs.size - pos
    · simp only [hshort, ↓reduceIte]
      have hnone : many Wire.ext3 width (suf bs pos) = none :=
        manyAux_none_of_short ext3_minBytes width #[] (suf bs pos) (by rw [suf_length]; omega)
      rw [hnone]; trivial
    · simp only [hshort, ↓reduceIte]
      have h1 := readManyE32_decRel width bs hle
      cases hr : readManyE32 bs width pos (Array.emptyWithCapacity width) with
      | none =>
        rw [hr] at h1
        cases hs : many Wire.ext3 width (suf bs pos) with
        | none => trivial | some _ => rw [hs] at h1; exact False.elim h1
      | some vp =>
        rcases vp with ⟨v, p1⟩; rw [hr] at h1
        cases hs : many Wire.ext3 width (suf bs pos) with
        | none => rw [hs] at h1; exact False.elim h1
        | some br =>
          rcases br with ⟨b, rest⟩; rw [hs] at h1
          rcases h1 with ⟨rfl, hpos, hle1, rfl⟩
          dsimp only
          have hpush : (acc.map (Array.map ofE)).push (b.map ofE) = (acc.push b).map (Array.map ofE) := by
            simp [Array.map_push]
          rw [hpush]
          have ih := readOodMatrix_decAt_aux bs width pts p1 (acc.push b) hle1
          cases hm : readOodMatrix bs width pts p1 ((acc.push b).map (Array.map ofE)) with
          | none =>
            rw [hm] at ih
            cases hms : manyAux (many Wire.ext3 width) pts (acc.push b) (suf bs p1) with
            | none => trivial | some _ => rw [hms] at ih; exact False.elim ih
          | some or =>
            rcases or with ⟨out, p2⟩; rw [hm] at ih
            cases hms : manyAux (many Wire.ext3 width) pts (acc.push b) (suf bs p1) with
            | none => rw [hms] at ih; exact False.elim ih
            | some sr =>
              rcases sr with ⟨sout, srest⟩; rw [hms] at ih
              rcases ih with ⟨rfl, hp2, hle2, rfl⟩
              exact ⟨rfl, Nat.le_trans hpos hp2, hle2, rfl⟩

private theorem readOodMatrix_decAt (bs : ByteArray) (width pts pos : Nat) (hle : pos ≤ bs.size) :
    DecAt (Array.map (Array.map ofE)) bs pos
      (readOodMatrix bs width pts pos (Array.emptyWithCapacity pts))
      (many (many Wire.ext3 width) pts (suf bs pos)) := by
  have h := readOodMatrix_decAt_aux bs width pts pos #[] hle
  rw [← array_emptyWithCapacity_map (Array.map ofE) pts] at h
  exact h

private theorem readOodRound32_decAt (bs : ByteArray) (shapes : List (Nat × Nat)) {pos : Nat} (hle : pos ≤ bs.size) :
    DecAt (Array.map ofMatE) bs pos
      (readOodRound32 bs shapes pos #[])
      (Wire.oodRound shapes (suf bs pos)) := by
  unfold Wire.oodRound
  rw [array_mapM_decoder_eq_foldlM, List.toList_toArray]
  have h := decAt_foldlM_push ofMatE
    (fun bs s p => (readOodMatrix bs s.2 s.1 p (Array.emptyWithCapacity s.1)).map fun vp => (⟨vp.1⟩, vp.2))
    (fun s => many (many Wire.ext3 s.2) s.1)
    (fun s bs p hp => by
      have hm := readOodMatrix_decAt bs s.2 s.1 p hp
      cases hr : readOodMatrix bs s.2 s.1 p (Array.emptyWithCapacity s.1) with
      | none =>
        rw [hr] at hm; simp only [Option.map_none]
        cases hs : many (many Wire.ext3 s.2) s.1 (suf bs p) with
        | none => trivial | some _ => rw [hs] at hm; exact False.elim hm
      | some vp =>
        rcases vp with ⟨v, p1⟩; rw [hr] at hm; simp only [Option.map_some]
        cases hs : many (many Wire.ext3 s.2) s.1 (suf bs p) with
        | none => rw [hs] at hm; exact False.elim hm
        | some br =>
          rcases br with ⟨b, rest⟩; rw [hs] at hm
          rcases hm with ⟨rfl, hpos, hle1, rfl⟩
          exact ⟨rfl, hpos, hle1, rfl⟩)
    readOodRound32 (fun _ _ _ => rfl)
    (fun bs s gs p acc hh => by
      conv => lhs; unfold readOodRound32
      cases hr : readOodMatrix bs s.2 s.1 p (Array.emptyWithCapacity s.1) with
      | none => rfl
      | some vp => rw [hr] at hh; cases hh)
    (fun bs s gs p acc v p1 hh => by
      conv => lhs; unfold readOodRound32
      cases hr : readOodMatrix bs s.2 s.1 p (Array.emptyWithCapacity s.1) with
      | none => rw [hr] at hh; cases hh
      | some vp =>
        rcases vp with ⟨mat, p1'⟩; rw [hr] at hh; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hh
        rcases hh with ⟨rfl, rfl⟩; rfl)
    bs shapes pos #[] hle
  simpa using h

private theorem readPrunedHashes32_decRel :
    DecRel id readPrunedHashes32 Wire.prunedHashes := by
  intro bs pos
  unfold readPrunedHashes32 Wire.prunedHashes
  refine decAt_step_id (readU32_decRel bs pos) (fun h => by rw [h]) fun n p1 _ hle1 h1 => ?_
  rw [h1]; dsimp only
  refine decAt_step_short_many_id (k := 32) digest_minBytes (readManyDigest_decRel n bs hle1)
    (fun hs => by simp only [hs, ↓reduceIte])
    (fun hs hn => by simp only [hs, ↓reduceIte, hn]) fun hsArr p2 hs _ hle2 h2 => ?_
  simp only [hs, ↓reduceIte, h2]
  exact decAt_pure hle2 ({ siblingHashes := hsArr } : PrunedPaths Digest)

private theorem readQueryInputRows_decAt (bs : ByteArray) (ws : List Nat) {pos : Nat} (hle : pos ≤ bs.size) :
    DecAt (Array.map (Array.map ofG)) bs pos
      (readQueryInputRows bs ws pos (Array.emptyWithCapacity ws.length))
      ((ws.toArray.mapM fun w => many Wire.felt w) (suf bs pos)) := by
  rw [array_mapM_decoder_eq_foldlM, List.toList_toArray]
  have h := decAt_foldlM_push (Array.map ofG)
    (fun bs w p => if w * 8 > bs.size - p then none else readManyF32 bs w p (Array.emptyWithCapacity w))
    (fun w => many Wire.felt w)
    (fun w bs p hp => by
      by_cases hshort : w * 8 > bs.size - p
      · simp only [hshort, ↓reduceIte]
        have hnone : many Wire.felt w (suf bs p) = none :=
          manyAux_none_of_short felt_minBytes w #[] (suf bs p) (by rw [suf_length]; omega)
        rw [hnone]; trivial
      · simp only [hshort, ↓reduceIte]; exact readManyF32_decRel w bs hp)
    readQueryInputRows (fun _ _ _ => rfl)
    (fun bs w gs p acc hh => by
      conv => lhs; unfold readQueryInputRows
      by_cases hs : w * 8 > bs.size - p
      · simp [hs]
      · simp only [hs, ↓reduceIte] at hh ⊢; rw [hh])
    (fun bs w gs p acc v p1 hh => by
      conv => lhs; unfold readQueryInputRows
      by_cases hs : w * 8 > bs.size - p
      · simp [hs] at hh
      · simp only [hs, ↓reduceIte] at hh ⊢; rw [hh])
    bs ws pos #[] hle
  rw [← array_emptyWithCapacity_map (Array.map ofG) ws.length] at h
  exact h

private theorem readBatchOpeningQueries_decAt_direct (bs : ByteArray) (ws : List Nat) :
    ∀ (q pos : Nat) (acc : Array (Array (Array Goldilocks))), pos ≤ bs.size →
      DecAt (Array.map ofMatF) bs pos
        (readBatchOpeningQueries bs ws q pos (acc.map ofMatF))
        (manyAux (ws.toArray.mapM fun w => many Wire.felt w) q acc (suf bs pos))
  | 0, pos, acc, hle => by
    unfold readBatchOpeningQueries manyAux; exact decAt_pure hle acc
  | q + 1, pos, acc, hle => by
    unfold readBatchOpeningQueries manyAux
    have h1 := readQueryInputRows_decAt bs ws hle
    cases hr : readQueryInputRows bs ws pos (Array.emptyWithCapacity ws.length) with
    | none =>
      rw [hr] at h1
      cases hs : (ws.toArray.mapM fun w => many Wire.felt w) (suf bs pos) with
      | none => trivial | some _ => rw [hs] at h1; exact False.elim h1
    | some vp =>
      rcases vp with ⟨v, p1⟩; rw [hr] at h1
      cases hs : (ws.toArray.mapM fun w => many Wire.felt w) (suf bs pos) with
      | none => rw [hs] at h1; exact False.elim h1
      | some br =>
        rcases br with ⟨b, rest⟩; rw [hs] at h1
        rcases h1 with ⟨rfl, hpos, hle1, rfl⟩
        dsimp only
        have hpush : (acc.map ofMatF).push ⟨b.map (Array.map ofG)⟩ =
            (acc.push b).map ofMatF := by simp [Array.map_push, ofMatF]
        rw [hpush]
        have ih := readBatchOpeningQueries_decAt_direct bs ws q p1 (acc.push b) hle1
        cases hm : readBatchOpeningQueries bs ws q p1 ((acc.push b).map ofMatF) with
        | none =>
          rw [hm] at ih
          cases hms : manyAux (ws.toArray.mapM fun w => many Wire.felt w) q (acc.push b) (suf bs p1) with
          | none => trivial | some _ => rw [hms] at ih; exact False.elim ih
        | some or =>
          rcases or with ⟨out, p2⟩; rw [hm] at ih
          cases hms : manyAux (ws.toArray.mapM fun w => many Wire.felt w) q (acc.push b) (suf bs p1) with
          | none => rw [hms] at ih; exact False.elim ih
          | some sr =>
            rcases sr with ⟨sout, srest⟩; rw [hms] at ih
            rcases ih with ⟨rfl, hp2, hle2, rfl⟩
            exact ⟨rfl, Nat.le_trans hpos hp2, hle2, rfl⟩

private theorem readInputOpenings32_decAt (bs : ByteArray) (numQueries : Nat)
    (bws : List (List Nat)) {pos : Nat} (hle : pos ≤ bs.size) :
    DecAt (Array.map ofBatchOpening) bs pos
      (readInputOpenings32 bs numQueries bws pos #[])
      ((bws.toArray.mapM fun (ws : List Nat) => do
        let openedValues ← many (ws.toArray.mapM fun w => many Wire.felt w) numQueries
        let openingProof ← Wire.prunedHashes
        pure ({ openedValues, openingProof } : BatchOpening Goldilocks (PrunedPaths Digest))) (suf bs pos)) := by
  rw [array_mapM_decoder_eq_foldlM, List.toList_toArray]
  have hOne : ∀ (ws : List Nat) bs p, p ≤ bs.size →
      DecAt ofBatchOpening bs p
        (match readBatchOpeningQueries bs ws numQueries p (Array.emptyWithCapacity numQueries) with
         | none => none
         | some (openedValues, p1) =>
           match readPrunedHashes32 bs p1 with
           | none => none
           | some (openingProof, p2) => some ({ openedValues, openingProof }, p2))
        ((do
          let openedValues ← many (ws.toArray.mapM fun w => many Wire.felt w) numQueries
          let openingProof ← Wire.prunedHashes
          pure ({ openedValues, openingProof } : BatchOpening Goldilocks (PrunedPaths Digest))) (suf bs p)) := by
    intro ws bs' p' hp'
    have hq := readBatchOpeningQueries_decAt_direct bs' ws numQueries p' #[] hp'
    rw [← array_emptyWithCapacity_map ofMatF numQueries] at hq
    refine decAt_step hq (fun h => by rw [h]) fun ov p1 _ _ h1 => ?_
    rw [h1]; dsimp only
    refine decAt_step_id (readPrunedHashes32_decRel bs' p1) (fun h => by rw [h]) fun op p2 _ hle2 h2 => ?_
    rw [h2]; dsimp only
    exact decAt_pure (emb := ofBatchOpening) hle2 { openedValues := ov, openingProof := op }
  have h := decAt_foldlM_push ofBatchOpening _ _ hOne
    (fun bs gs p acc => readInputOpenings32 bs numQueries gs p acc)
    (fun _ _ _ => rfl)
    (fun bs ws gs p acc hh => by
      conv => lhs; unfold readInputOpenings32
      cases hq : readBatchOpeningQueries bs ws numQueries p (Array.emptyWithCapacity numQueries) with
      | none => rfl
      | some ovp =>
        rcases ovp with ⟨ov, p1⟩; rw [hq] at hh; dsimp only at hh ⊢
        cases hp : readPrunedHashes32 bs p1 with
        | none => rfl
        | some opp => rcases opp with ⟨op, p2⟩; rw [hp] at hh; cases hh)
    (fun bs ws gs p acc v p2 hh => by
      conv => lhs; unfold readInputOpenings32
      cases hq : readBatchOpeningQueries bs ws numQueries p (Array.emptyWithCapacity numQueries) with
      | none => rw [hq] at hh; cases hh
      | some ovp =>
        rcases ovp with ⟨ov, p1⟩; rw [hq] at hh; dsimp only at hh ⊢
        cases hp : readPrunedHashes32 bs p1 with
        | none => rw [hp] at hh; cases hh
        | some opp =>
          rcases opp with ⟨op, p2'⟩; rw [hp] at hh; dsimp only at hh ⊢
          injection hh with h'; injection h' with hv hp2; subst hv; subst hp2; rfl)
    bs bws pos #[] hle
  simpa using h

private theorem readSiblingsQueries_decAt (bs : ByteArray) (sibLen : Nat) :
    ∀ (q pos : Nat) (acc : Array (Array GoldilocksExt3)), pos ≤ bs.size →
      DecAt (Array.map (Array.map ofE)) bs pos
        (readSiblingsQueries bs sibLen q pos (acc.map (Array.map ofE)))
        (manyAux (many Wire.ext3 sibLen) q acc (suf bs pos))
  | 0, pos, acc, hle => by
    unfold readSiblingsQueries manyAux; exact decAt_pure hle acc
  | q + 1, pos, acc, hle => by
    unfold readSiblingsQueries manyAux
    by_cases hshort : sibLen * 24 > bs.size - pos
    · simp only [hshort, ↓reduceIte]
      have hnone : many Wire.ext3 sibLen (suf bs pos) = none :=
        manyAux_none_of_short ext3_minBytes sibLen #[] (suf bs pos) (by rw [suf_length]; omega)
      rw [hnone]; trivial
    · simp only [hshort, ↓reduceIte]
      have h1 := readManyE32_decRel sibLen bs hle
      cases hr : readManyE32 bs sibLen pos (Array.emptyWithCapacity sibLen) with
      | none =>
        rw [hr] at h1
        cases hs : many Wire.ext3 sibLen (suf bs pos) with
        | none => trivial | some _ => rw [hs] at h1; exact False.elim h1
      | some vp =>
        rcases vp with ⟨v, p1⟩; rw [hr] at h1
        cases hs : many Wire.ext3 sibLen (suf bs pos) with
        | none => rw [hs] at h1; exact False.elim h1
        | some br =>
          rcases br with ⟨b, rest⟩; rw [hs] at h1
          rcases h1 with ⟨rfl, hpos, hle1, rfl⟩
          dsimp only
          have hpush : (acc.map (Array.map ofE)).push (b.map ofE) = (acc.push b).map (Array.map ofE) := by
            simp [Array.map_push]
          rw [hpush]
          have ih := readSiblingsQueries_decAt bs sibLen q p1 (acc.push b) hle1
          cases hm : readSiblingsQueries bs sibLen q p1 ((acc.push b).map (Array.map ofE)) with
          | none =>
            rw [hm] at ih
            cases hms : manyAux (many Wire.ext3 sibLen) q (acc.push b) (suf bs p1) with
            | none => trivial | some _ => rw [hms] at ih; exact False.elim ih
          | some or =>
            rcases or with ⟨out, p2⟩; rw [hm] at ih
            cases hms : manyAux (many Wire.ext3 sibLen) q (acc.push b) (suf bs p1) with
            | none => rw [hms] at ih; exact False.elim ih
            | some sr =>
              rcases sr with ⟨sout, srest⟩; rw [hms] at ih
              rcases ih with ⟨rfl, hp2, hle2, rfl⟩
              exact ⟨rfl, Nat.le_trans hpos hp2, hle2, rfl⟩

private theorem readCommitSteps32_loop_decAt (bs : ByteArray) (numQueries : Nat) (arities : Array Nat) :
    ∀ (rem i pos : Nat) (acc : Array (CommitPhaseStep GoldilocksExt3 (PrunedPaths Digest))),
      i + rem = arities.size → pos ≤ bs.size →
      DecAt (Array.map ofCommitPhaseStep) bs pos
        (readCommitSteps32 bs numQueries arities i rem pos (acc.map ofCommitPhaseStep))
        (((arities.toList.drop i).foldlM (fun (a : Array (CommitPhaseStep GoldilocksExt3 (PrunedPaths Digest))) la => do
          let siblingValues ← many (many Wire.ext3 (2 ^ la - 1)) numQueries
          let openingProof ← Wire.prunedHashes
          pure (a.push ({ logArity := la, siblingValues, openingProof } : CommitPhaseStep GoldilocksExt3 (PrunedPaths Digest)))) acc) (suf bs pos))
  | 0, i, pos, acc, h, hle => by
    have hge : arities.toList.length ≤ i := by rw [Array.length_toList]; omega
    unfold readCommitSteps32; rw [List.drop_eq_nil_of_le hge, List.foldlM_nil]
    exact decAt_pure hle acc
  | rem + 1, i, pos, acc, h, hle => by
    unfold readCommitSteps32
    have hi : i < arities.size := by omega
    have hiL : i < arities.toList.length := by simpa using hi
    simp only [hi, ↓reduceDIte]
    rw [List.drop_eq_getElem_cons hiL, List.foldlM_cons]
    simp only [Array.getElem_toList]
    let la := arities[i]
    have hsib := readSiblingsQueries_decAt bs (2 ^ la - 1) numQueries pos #[] hle
    rw [← array_emptyWithCapacity_map (Array.map ofE) numQueries] at hsib
    rw [bind_assoc]
    refine decAt_step hsib (fun h1 => by rw [h1]) fun sv p1 _ _ h1 => ?_
    rw [h1]; dsimp only
    rw [bind_assoc]
    refine decAt_step_id (readPrunedHashes32_decRel bs p1) (fun h2 => by rw [h2]) fun op p2 _ hle2 h2 => ?_
    rw [h2]; dsimp only
    rw [pure_bind]
    have hpush : (acc.map ofCommitPhaseStep).push ({ logArity := la, siblingValues := sv.map (Array.map ofE), openingProof := op }) =
        (acc.push ({ logArity := la, siblingValues := sv, openingProof := op })).map ofCommitPhaseStep := by
      simp [Array.map_push, ofCommitPhaseStep]
    rw [hpush]
    exact readCommitSteps32_loop_decAt bs numQueries arities rem (i + 1) p2 _ (by omega) hle2

private theorem readCommitSteps32_decAt (bs : ByteArray) (numQueries : Nat) (arities : Array Nat)
    {pos : Nat} (hle : pos ≤ bs.size) :
    DecAt (Array.map ofCommitPhaseStep) bs pos
      (readCommitSteps32 bs numQueries arities 0 arities.size pos (Array.emptyWithCapacity arities.size))
      ((arities.mapM fun la => do
        let siblingValues ← many (many Wire.ext3 (2 ^ la - 1)) numQueries
        let openingProof ← Wire.prunedHashes
        pure ({ logArity := la, siblingValues, openingProof } : CommitPhaseStep GoldilocksExt3 (PrunedPaths Digest))) (suf bs pos)) := by
  have h := readCommitSteps32_loop_decAt bs numQueries arities arities.size 0 pos #[] (Nat.zero_add _) hle
  rw [← array_emptyWithCapacity_map ofCommitPhaseStep arities.size, List.drop_zero] at h
  rw [array_mapM_decoder_eq_foldlM]
  have hfn : (fun (a : Array (CommitPhaseStep GoldilocksExt3 (PrunedPaths Digest))) (g : Nat) =>
      (many (many Wire.ext3 (2 ^ g - 1)) numQueries >>= fun siblingValues =>
        Wire.prunedHashes >>= fun openingProof =>
        pure ({ logArity := g, siblingValues, openingProof } : CommitPhaseStep GoldilocksExt3 (PrunedPaths Digest))) >>= fun y =>
      pure (a.push y)) =
      (fun (a : Array (CommitPhaseStep GoldilocksExt3 (PrunedPaths Digest))) (la : Nat) =>
        many (many Wire.ext3 (2 ^ la - 1)) numQueries >>= fun siblingValues =>
        Wire.prunedHashes >>= fun openingProof =>
        pure (a.push ({ logArity := la, siblingValues, openingProof } : CommitPhaseStep GoldilocksExt3 (PrunedPaths Digest)))) := by
    funext a la; simp only [bind_assoc, pure_bind]
  rw [hfn]; exact h

private theorem maxNatArrLoop_eq (a : Array Nat) :
    ∀ (rem i acc : Nat), i + rem = a.size →
      maxNatArrLoop a i rem acc = (a.toList.drop i).foldl max acc
  | 0, i, acc, h => by
    have hge : a.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [maxNatArrLoop, List.drop_eq_nil_of_le hge]
  | rem + 1, i, acc, h => by
    unfold maxNatArrLoop
    have hi : i < a.size := by omega
    have hiL : i < a.toList.length := by simpa using hi
    simp only [hi, ↓reduceDIte]
    rw [List.drop_eq_getElem_cons hiL, List.foldl_cons]
    simp only [Array.getElem_toList]
    exact maxNatArrLoop_eq a rem (i + 1) (max acc a[i]) (by omega)

private theorem aritiesOk32_eq (sh : CompactShape) (arities : Array Nat) :
    ∀ (rem i maxLogLde : Nat), i + rem = arities.size →
      aritiesOk32 sh.logBlowup sh.logFinalPolyLen sh.maxLogArity maxLogLde arities i rem =
        sh.aritiesOk maxLogLde (arities.toList.drop i)
  | 0, i, maxLogLde, h => by
    have hge : arities.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [aritiesOk32, CompactShape.aritiesOk, List.drop_eq_nil_of_le hge]
  | rem + 1, i, maxLogLde, h => by
    unfold aritiesOk32
    have hi : i < arities.size := by omega
    have hiL : i < arities.toList.length := by simpa using hi
    simp only [hi, ↓reduceDIte]
    rw [List.drop_eq_getElem_cons hiL, CompactShape.aritiesOk]
    simp only [Array.getElem_toList]
    cases (decide (1 ≤ arities[i]) && decide (arities[i] ≤ sh.maxLogArity) && decide (arities[i] ≤ maxLogLde)) with
    | false => rfl
    | true =>
      simp only [Bool.true_and, ↓reduceIte]
      exact aritiesOk32_eq sh arities rem (i + 1) (maxLogLde - arities[i]) (by omega)

private theorem compactShape_circuit_lt (k : Key) {ci : Nat} (hci : ci < k.circuits.size) :
    k.compactShape.circuit ci =
      { mainWidth := k.circuits[ci].mainWidth
        stage2Width := k.circuits[ci].stage2Width
        quotientWidth := k.circuits[ci].quotientDegree * 3
        preprocessedWidth := k.circuits[ci].preprocessedWidth
        hasPreprocessed := (k.preprocessedIndices.getD ci none).isSome } := by
  unfold CompactShape.circuit Key.compactShape
  have hlt : ci < (k.circuits.zipIdx.map fun (x : KeyCircuit × Nat) =>
      ({ mainWidth := x.1.mainWidth, stage2Width := x.1.stage2Width, quotientWidth := x.1.quotientDegree * 3,
         preprocessedWidth := x.1.preprocessedWidth, hasPreprocessed := (k.preprocessedIndices.getD x.2 none).isSome } : CompactCircuit)).size := by
    simp [hci]
  rw [array_getD_lt _ _ hlt, Array.getElem_map, Array.getElem_zipIdx]
  simp only [Nat.zero_add]

private theorem stage1Shapes32_eq (k : Key) :
    ∀ (act : List Nat), (∀ ci ∈ act, ci < k.circuits.size) →
      stage1Shapes32 (ofKey k) act = k.compactShape.stage1Shapes act
  | [], _ => rfl
  | ci :: rest, hact => by
    unfold stage1Shapes32 CompactShape.stage1Shapes
    have hci : ci < k.circuits.size := hact ci List.mem_cons_self
    have hciM : ci < (k.circuits.map ofKeyCircuit).size := by simpa using hci
    rw [List.map_cons, compactShape_circuit_lt k hci]
    congr 1
    · dsimp only [ofKey]
      rw [array_getD_lt _ _ hciM, Array.getElem_map]; rfl
    · exact stage1Shapes32_eq k rest (fun x hx => hact x (List.mem_cons_of_mem _ hx))

private theorem stage2Shapes32_eq (k : Key) :
    ∀ (act : List Nat), (∀ ci ∈ act, ci < k.circuits.size) →
      stage2Shapes32 (ofKey k) act = k.compactShape.stage2Shapes act
  | [], _ => by simp [stage2Shapes32, CompactShape.stage2Shapes, Key.compactShape]
  | ci :: rest, hact => by
    unfold stage2Shapes32 CompactShape.stage2Shapes
    have hci : ci < k.circuits.size := hact ci List.mem_cons_self
    have hciM : ci < (k.circuits.map ofKeyCircuit).size := by simpa using hci
    have hmask : k.compactShape.stage2Mask = false := rfl
    simp only [hmask, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.append_nil]
    rw [List.map_cons, compactShape_circuit_lt k hci]
    congr 1
    · dsimp only [ofKey]
      rw [array_getD_lt _ _ hciM, Array.getElem_map]; rfl
    · have ih := stage2Shapes32_eq k rest (fun x hx => hact x (List.mem_cons_of_mem _ hx))
      unfold CompactShape.stage2Shapes at ih
      simp only [hmask, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.append_nil] at ih
      exact ih

private theorem quotientShapes32_eq (k : Key) (hsmall : KeySmall k) :
    ∀ (act : List Nat), (∀ ci ∈ act, ci < k.circuits.size) →
      quotientShapes32 (ofKey k) act = k.compactShape.quotientShapes act
  | [], _ => by simp [quotientShapes32, CompactShape.quotientShapes, Key.compactShape]
  | ci :: rest, hact => by
    unfold quotientShapes32 CompactShape.quotientShapes
    have hci : ci < k.circuits.size := hact ci List.mem_cons_self
    have hciM : ci < (k.circuits.map ofKeyCircuit).size := by simpa using hci
    have hrand : k.compactShape.quotientRandomizer = none := rfl
    simp only [hrand, List.append_nil]
    rw [List.map_cons, compactShape_circuit_lt k hci]
    congr 1
    · dsimp only [ofKey]
      rw [array_getD_lt _ _ hciM, Array.getElem_map]
      have hmem : k.circuits[ci] ∈ k.circuits.toList := Array.getElem_mem_toList hci
      rw [keyCircuit32_quotientDegree_eq k.circuits[ci] (hsmall _ hmem).1]
    · have ih := quotientShapes32_eq k hsmall rest (fun x hx => hact x (List.mem_cons_of_mem _ hx))
      unfold CompactShape.quotientShapes at ih
      simp only [hrand, List.append_nil] at ih
      exact ih

private theorem prepShapesLoop32_eq (k : Key) (active : Array Bool) :
    ∀ (rem ci : Nat), ci + rem = k.circuits.size →
      prepShapesLoop32 (ofKey k) active ci rem =
        (List.range' ci rem 1).filterMap fun idx =>
          let c := k.compactShape.circuit idx
          if c.hasPreprocessed then
            some (if active.getD idx false then c.preprocessedPoints else k.compactShape.inactivePreprocessedPoints,
              c.preprocessedWidth)
          else none
  | 0, _, _ => rfl
  | rem + 1, ci, h => by
    unfold prepShapesLoop32
    have hci : ci < k.circuits.size := by omega
    have hciM : ci < (k.circuits.map ofKeyCircuit).size := by simpa using hci
    rw [List.range'_succ, List.filterMap_cons, compactShape_circuit_lt k hci,
      prepShapesLoop32_eq k active rem (ci + 1) (by omega)]
    dsimp only [ofKey]
    by_cases hp : (k.preprocessedIndices.getD ci none).isSome = true
    · simp only [hp, ↓reduceIte]
      rw [array_getD_lt _ _ hciM, Array.getElem_map]; rfl
    · have hpF : (k.preprocessedIndices.getD ci none).isSome = false := Bool.eq_false_iff.mpr hp
      simp only [hpF, Bool.false_eq_true, ↓reduceIte]

private theorem sndList_eq (l : List (Nat × Nat)) : sndList l = l.map (·.2) := by
  induction l with
  | nil => rfl
  | cons x xs ih => rcases x with ⟨a, b⟩; simp [sndList, ih]

private theorem batchWidths32_eq (k : Key) (hsmall : KeySmall k) (active : Array Bool)
    (hsz : active.size = k.circuits.size) :
    batchWidths32 (ofKey k) active (activeIndices32 active) = k.compactShape.batchWidths active := by
  unfold batchWidths32 CompactShape.batchWidths
  rw [activeIndices32_eq]
  have hact : ∀ ci ∈ activeIndices active, ci < k.circuits.size := fun ci hci =>
    hsz ▸ activeIndices_lt active ci hci
  rw [stage1Shapes32_eq k _ hact, stage2Shapes32_eq k _ hact, quotientShapes32_eq k hsmall _ hact,
    sndList_eq, sndList_eq, sndList_eq]
  have hszM : (ofKey k).circuits.size = k.circuits.size := Array.size_map
  have hszSh : k.compactShape.circuits.size = k.circuits.size := by simp [Key.compactShape]
  have hpcEq : (ofKey k).preprocessedCommit.isSome = k.compactShape.hasPreprocessedCommit := rfl
  rw [hpcEq]
  by_cases hpc : k.compactShape.hasPreprocessedCommit = true
  · simp only [hpc, ↓reduceIte]
    rw [hszM, sndList_eq, prepShapesLoop32_eq k active k.circuits.size 0 (Nat.zero_add _)]
    unfold CompactShape.preprocessedShapes
    rw [hszSh, List.range_eq_range']
  · have hpcF : k.compactShape.hasPreprocessedCommit = false := Bool.eq_false_iff.mpr hpc
    simp only [hpcF, Bool.false_eq_true, ↓reduceIte, List.append_nil]

private theorem readCompactProof32_decAt (k : Key) (hsmall : KeySmall k) (bs : ByteArray) :
    DecAt ofProof bs 0
      (match readU8 bs 0 with
      | none => none
      | some (ver, p1) =>
        if ver != 1 || k.params.capHeight != 0 then none else
        match readActiveBits32 bs p1 (ofKey k).circuits.size with
        | none => none
        | some (active, p2) =>
          let act := activeIndices32 active
          let m := act.length
          if m == 0 then none else
          if m > bs.size - p2 then none else
          match readManyU8 bs m p2 (Array.emptyWithCapacity m) with
          | none => none
          | some (logDegrees, p3) =>
          if m * 24 > bs.size - p3 then none else
          match readManyE32 bs m p3 (Array.emptyWithCapacity m) with
          | none => none
          | some (accs, p4) =>
          match readDigest bs p4 with
          | none => none
          | some (stage1Commit, p5) =>
          match readDigest bs p5 with
          | none => none
          | some (stage2Commit, p6) =>
          match readDigest bs p6 with
          | none => none
          | some (quotientCommit, p7) =>
          match readOodRound32 bs (stage1Shapes32 (ofKey k) act) p7 #[] with
          | none => none
          | some (stage1Opened, p8) =>
          match readOodRound32 bs (stage2Shapes32 (ofKey k) act) p8 #[] with
          | none => none
          | some (stage2Opened, p9) =>
          match readOodRound32 bs (quotientShapes32 (ofKey k) act) p9 #[] with
          | none => none
          | some (quotientOpened, p10) =>
          let prepRes :=
            if (ofKey k).preprocessedCommit.isSome then
              readOodRound32 bs (prepShapesLoop32 (ofKey k) active 0 (ofKey k).circuits.size) p10 #[]
            else some (#[], p10)
          match prepRes with
          | none => none
          | some (preprocessedOpened, p11) =>
          match readU8 bs p11 with
          | none => none
          | some (rounds, p12) =>
          if rounds > bs.size - p12 then none else
          match readManyU8 bs rounds p12 (Array.emptyWithCapacity rounds) with
          | none => none
          | some (arities, p13) =>
          let maxLogLde := maxNatArrLoop logDegrees 0 logDegrees.size 0 + k.params.logBlowup
          if !aritiesOk32 k.params.logBlowup k.params.logFinalPolyLen k.params.maxLogArity
              maxLogLde arities 0 arities.size then none
          else if rounds * 32 > bs.size - p13 then none else
          match readManyDigest bs rounds p13 (Array.emptyWithCapacity rounds) with
          | none => none
          | some (commits, p14) =>
          if rounds * 8 > bs.size - p14 then none else
          match readManyF32 bs rounds p14 (Array.emptyWithCapacity rounds) with
          | none => none
          | some (pows, p15) =>
          match readF32 bs p15 with
          | none => none
          | some (queryPow, p16) =>
          let fpLen := 2 ^ k.params.logFinalPolyLen
          if fpLen * 24 > bs.size - p16 then none else
          match readManyE32 bs fpLen p16 (Array.emptyWithCapacity fpLen) with
          | none => none
          | some (finalPoly, p17) =>
          match readInputOpenings32 bs k.params.numQueries (batchWidths32 (ofKey k) active act) p17 #[] with
          | none => none
          | some (inputs, p18) =>
          match readCommitSteps32 bs k.params.numQueries arities 0 arities.size p18
              (Array.emptyWithCapacity arities.size) with
          | none => none
          | some (steps, p19) =>
            some ({
              active, stage1Commit, stage2Commit, quotientCommit,
              intermediateAccumulators := accs, logDegrees,
              quotientOpened, preprocessedOpened, stage1Opened, stage2Opened,
              openingProof := {
                commitPhaseCommits := commits, commitPowWitnesses := pows,
                inputOpenings := inputs, commitPhaseOpenings := steps,
                finalPoly, queryPowWitness := queryPow
              }
            }, p19))
      (Wire.compactProof k.compactShape Wire.prunedHashes Wire.prunedHashes (suf bs 0)) := by
  unfold Wire.compactProof compactVersion
  have hszM : (ofKey k).circuits.size = k.circuits.size := Array.size_map
  have hszSh : k.compactShape.circuits.size = k.circuits.size := by simp [Key.compactShape]
  refine decAt_step_id (readU8_decRel bs 0) (fun h => by rw [h]) fun ver p1 _ hl1 h1 => ?_; rw [h1]; dsimp only
  refine decAt_step_ensure (ver == 1) (fun hf => by simp only [bne, hf, Bool.not_false, Bool.true_or, ↓reduceIte]) fun ht => ?_
  simp only [bne, ht, Bool.not_true, Bool.false_or]
  have hcapEq : k.compactShape.capHeight = k.params.capHeight := rfl
  rw [hcapEq]
  refine decAt_step_ensure (k.params.capHeight == 0) (fun hf => by simp only [hf, Bool.not_false, ↓reduceIte]) fun ht2 => ?_
  simp only [ht2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [hszM, hszSh]
  refine decAt_step_id (readActiveBits32_decAt bs k.circuits.size hl1) (fun h => by rw [h]) fun active p2 _ hl2 h2 => ?_
  rw [h2]; dsimp only
  have hactSz : active.size = k.circuits.size := readActiveBits32_size bs p1 k.circuits.size active p2 h2
  have hactLt : ∀ ci ∈ activeIndices active, ci < k.circuits.size := fun ci hci =>
    hactSz ▸ activeIndices_lt active ci hci
  rw [activeIndices32_eq]
  have hneEq : ((activeIndices active).length == 0) = (activeIndices active).isEmpty := by
    cases activeIndices active <;> rfl
  refine decAt_step_ensure (!(activeIndices active).isEmpty)
    (fun hf => by
      have hem : (activeIndices active).isEmpty = true := by cases h : (activeIndices active).isEmpty <;> simp_all
      rw [hneEq, hem]; rfl)
    fun ht3 => ?_
  have hnem : (activeIndices active).isEmpty = false := by cases h : (activeIndices active).isEmpty <;> simp_all
  simp only [hneEq, hnem, Bool.false_eq_true, ↓reduceIte]
  refine decAt_step_short_many_id (k := 1) u8_minBytes (readManyU8_decRel (activeIndices active).length bs hl2)
    (fun hs => by simp only [Nat.mul_one] at hs; simp only [hs, ↓reduceIte])
    (fun hs hn => by simp only [Nat.mul_one] at hs; simp only [hs, ↓reduceIte, hn]) fun logDegrees p3 hs _ hl3 h3 => ?_
  simp only [Nat.mul_one] at hs; simp only [hs, ↓reduceIte, h3]
  refine decAt_step_short_many (emb := ofE) (k := 24) ext3_minBytes (readManyE32_decRel (activeIndices active).length bs hl3)
    (fun hs => by simp only [hs, ↓reduceIte])
    (fun hs hn => by simp only [hs, ↓reduceIte, hn]) fun accs p4 hs _ hl4 h4 => ?_
  simp only [hs, ↓reduceIte, h4]
  refine decAt_step_id (readDigest_decRel bs p4) (fun h => by rw [h]) fun s1c p5 _ _ h5 => ?_; rw [h5]; dsimp only
  refine decAt_step_id (readDigest_decRel bs p5) (fun h => by rw [h]) fun s2c p6 _ _ h6 => ?_; rw [h6]; dsimp only
  refine decAt_step_id (readDigest_decRel bs p6) (fun h => by rw [h]) fun qc p7 _ hl7 h7 => ?_; rw [h7]; dsimp only
  rw [stage1Shapes32_eq k _ hactLt]
  refine decAt_step (readOodRound32_decAt bs _ hl7) (fun h => by rw [h]) fun s1o p8 _ hl8 h8 => ?_; rw [h8]; dsimp only
  rw [stage2Shapes32_eq k _ hactLt]
  refine decAt_step (readOodRound32_decAt bs _ hl8) (fun h => by rw [h]) fun s2o p9 _ hl9 h9 => ?_; rw [h9]; dsimp only
  rw [quotientShapes32_eq k hsmall _ hactLt]
  refine decAt_step (readOodRound32_decAt bs _ hl9) (fun h => by rw [h]) fun qo p10 _ hl10 h10 => ?_; rw [h10]; dsimp only
  have hprepDec : DecAt (Array.map ofMatE) bs p10
      (if (ofKey k).preprocessedCommit.isSome then
         readOodRound32 bs (prepShapesLoop32 (ofKey k) active 0 k.circuits.size) p10 #[]
       else some (#[], p10))
      ((if k.compactShape.hasPreprocessedCommit then Wire.oodRound (k.compactShape.preprocessedShapes active) else pure #[]) (suf bs p10)) := by
    have hpc : (ofKey k).preprocessedCommit.isSome = k.compactShape.hasPreprocessedCommit := rfl
    rw [hpc]
    cases k.compactShape.hasPreprocessedCommit with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h0 := decAt_pure (emb := Array.map ofMatE) hl10 (#[] : Array (Array (Array GoldilocksExt3)))
      simpa using h0
    | true =>
      simp only [↓reduceIte]
      rw [prepShapesLoop32_eq k active k.circuits.size 0 (Nat.zero_add _)]
      unfold CompactShape.preprocessedShapes
      rw [hszSh, List.range_eq_range']
      exact readOodRound32_decAt bs _ hl10
  have hprepBind : ∀ {α : Type} (f : Array (Array (Array GoldilocksExt3)) → Decoder α),
      (if k.compactShape.hasPreprocessedCommit then
        Wire.oodRound (k.compactShape.preprocessedShapes active) >>= f
      else pure #[] >>= f) (suf bs p10) =
      (((if k.compactShape.hasPreprocessedCommit then
          Wire.oodRound (k.compactShape.preprocessedShapes active) else pure #[]) >>= f) (suf bs p10)) := by
    intro α f; cases k.compactShape.hasPreprocessedCommit <;> rfl
  have hprepJp : ∀ {α : Type} (f : Array (Array (Array GoldilocksExt3)) → Decoder α),
      (let __do_jp := f; if k.compactShape.hasPreprocessedCommit then
        Wire.oodRound (k.compactShape.preprocessedShapes active) >>= __do_jp
      else pure #[] >>= __do_jp) (suf bs p10) =
      (((if k.compactShape.hasPreprocessedCommit then
          Wire.oodRound (k.compactShape.preprocessedShapes active) else pure #[]) >>= f) (suf bs p10)) := by
    intro α f; exact hprepBind f
  rw [hprepJp]
  refine decAt_step hprepDec (fun h => by rw [h]) fun po p11 _ hl11 h11 => ?_; rw [h11]; dsimp only
  refine decAt_step_id (readU8_decRel bs p11) (fun h => by rw [h]) fun rounds p12 _ hl12 h12 => ?_; rw [h12]; dsimp only
  refine decAt_step_short_many_id (k := 1) u8_minBytes (readManyU8_decRel rounds bs hl12)
    (fun hs => by simp only [Nat.mul_one] at hs; simp only [hs, ↓reduceIte])
    (fun hs hn => by simp only [Nat.mul_one] at hs; simp only [hs, ↓reduceIte, hn]) fun arities p13 hs _ hl13 h13 => ?_
  simp only [Nat.mul_one] at hs; simp only [hs, ↓reduceIte, h13]
  have hmaxEq : maxNatArrLoop logDegrees 0 logDegrees.size 0 + k.params.logBlowup =
      logDegrees.foldl max 0 + k.compactShape.ldeShift + k.compactShape.logBlowup := by
    rw [maxNatArrLoop_eq logDegrees logDegrees.size 0 0 (Nat.zero_add _), List.drop_zero, ← Array.foldl_toList]
    have hsh : k.compactShape.ldeShift = 0 := rfl
    have hlb : k.compactShape.logBlowup = k.params.logBlowup := rfl
    rw [hsh, hlb, Nat.add_zero]
  have harEq : aritiesOk32 k.params.logBlowup k.params.logFinalPolyLen k.params.maxLogArity
      (maxNatArrLoop logDegrees 0 logDegrees.size 0 + k.params.logBlowup) arities 0 arities.size =
      k.compactShape.aritiesOk (logDegrees.foldl max 0 + k.compactShape.ldeShift + k.compactShape.logBlowup) arities.toList := by
    rw [hmaxEq]
    have h := aritiesOk32_eq k.compactShape arities arities.size 0
      (logDegrees.foldl max 0 + k.compactShape.ldeShift + k.compactShape.logBlowup) (Nat.zero_add _)
    rw [List.drop_zero] at h
    exact h
  rw [harEq]
  refine decAt_step_ensure (k.compactShape.aritiesOk (logDegrees.foldl max 0 + k.compactShape.ldeShift + k.compactShape.logBlowup) arities.toList)
    (fun hf => by simp only [hf, Bool.not_false, ↓reduceIte]) fun ht4 => ?_
  simp only [ht4, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine decAt_step_short_many_id (k := 32) digest_minBytes (readManyDigest_decRel rounds bs hl13)
    (fun hs => by simp only [hs, ↓reduceIte])
    (fun hs hn => by simp only [hs, ↓reduceIte, hn]) fun commits p14 hs _ hl14 h14 => ?_
  simp only [hs, ↓reduceIte, h14]
  refine decAt_step_short_many (emb := ofG) (k := 8) felt_minBytes (readManyF32_decRel rounds bs hl14)
    (fun hs => by simp only [hs, ↓reduceIte])
    (fun hs hn => by simp only [hs, ↓reduceIte, hn]) fun pows p15 hs _ hl15 h15 => ?_
  simp only [hs, ↓reduceIte, h15]
  refine decAt_step (readF32_decRel bs p15) (fun h => by rw [h]) fun qpow p16 _ hl16 h16 => ?_; rw [h16]; dsimp only
  have hlfp : k.compactShape.logFinalPolyLen = k.params.logFinalPolyLen := rfl
  rw [hlfp]
  refine decAt_step_short_many (emb := ofE) (k := 24) ext3_minBytes (readManyE32_decRel (2 ^ k.params.logFinalPolyLen) bs hl16)
    (fun hs => by simp only [hs, ↓reduceIte])
    (fun hs hn => by simp only [hs, ↓reduceIte, hn]) fun finalPoly p17 hs _ hl17 h17 => ?_
  simp only [hs, ↓reduceIte, h17]
  have hbw : batchWidths32 (ofKey k) active (activeIndices active) = k.compactShape.batchWidths active := by
    rw [← activeIndices32_eq active]
    exact batchWidths32_eq k hsmall active hactSz
  rw [hbw]
  have hnq : k.compactShape.numQueries = k.params.numQueries := rfl
  rw [hnq]
  refine decAt_step (readInputOpenings32_decAt bs k.params.numQueries _ hl17) (fun h => by rw [h]) fun inputs p18 _ hl18 h18 => ?_
  rw [h18]; dsimp only
  refine decAt_step (readCommitSteps32_decAt bs k.params.numQueries arities hl18) (fun h => by rw [h]) fun steps p19 _ hl19 h19 => ?_
  rw [h19]; dsimp only
  exact decAt_pure (emb := ofProof) hl19
    { active, stage1Commit := s1c, stage2Commit := s2c, quotientCommit := qc,
      intermediateAccumulators := accs, logDegrees,
      quotientOpened := qo, preprocessedOpened := po, stage1Opened := s1o, stage2Opened := s2o,
      openingProof := {
        commitPhaseCommits := commits, commitPowWitnesses := pows,
        inputOpenings := inputs, commitPhaseOpenings := steps,
        finalPoly, queryPowWitness := qpow
      } }

private theorem readCompactProof32_eq (k : Key) (hsmall : KeySmall k) (bs : ByteArray) :
    readCompactProof32 (ofKey k) bs =
      (Decoder.run (Wire.compactProof k.compactShape Wire.prunedHashes Wire.prunedHashes) bs).map ofProof := by
  have hrun := decAt_run ofProof bs (readCompactProof32_decAt k hsmall bs)
  have heq : readCompactProof32 (ofKey k) bs = finishDec bs (match readU8 bs 0 with
      | none => none
      | some (ver, p1) =>
        if ver != 1 || k.params.capHeight != 0 then none else
        match readActiveBits32 bs p1 (ofKey k).circuits.size with
        | none => none
        | some (active, p2) =>
          let act := activeIndices32 active
          let m := act.length
          if m == 0 then none else
          if m > bs.size - p2 then none else
          match readManyU8 bs m p2 (Array.emptyWithCapacity m) with
          | none => none
          | some (logDegrees, p3) =>
          if m * 24 > bs.size - p3 then none else
          match readManyE32 bs m p3 (Array.emptyWithCapacity m) with
          | none => none
          | some (accs, p4) =>
          match readDigest bs p4 with
          | none => none
          | some (stage1Commit, p5) =>
          match readDigest bs p5 with
          | none => none
          | some (stage2Commit, p6) =>
          match readDigest bs p6 with
          | none => none
          | some (quotientCommit, p7) =>
          match readOodRound32 bs (stage1Shapes32 (ofKey k) act) p7 #[] with
          | none => none
          | some (stage1Opened, p8) =>
          match readOodRound32 bs (stage2Shapes32 (ofKey k) act) p8 #[] with
          | none => none
          | some (stage2Opened, p9) =>
          match readOodRound32 bs (quotientShapes32 (ofKey k) act) p9 #[] with
          | none => none
          | some (quotientOpened, p10) =>
          let prepRes :=
            if (ofKey k).preprocessedCommit.isSome then
              readOodRound32 bs (prepShapesLoop32 (ofKey k) active 0 (ofKey k).circuits.size) p10 #[]
            else some (#[], p10)
          match prepRes with
          | none => none
          | some (preprocessedOpened, p11) =>
          match readU8 bs p11 with
          | none => none
          | some (rounds, p12) =>
          if rounds > bs.size - p12 then none else
          match readManyU8 bs rounds p12 (Array.emptyWithCapacity rounds) with
          | none => none
          | some (arities, p13) =>
          let maxLogLde := maxNatArrLoop logDegrees 0 logDegrees.size 0 + k.params.logBlowup
          if !aritiesOk32 k.params.logBlowup k.params.logFinalPolyLen k.params.maxLogArity
              maxLogLde arities 0 arities.size then none
          else if rounds * 32 > bs.size - p13 then none else
          match readManyDigest bs rounds p13 (Array.emptyWithCapacity rounds) with
          | none => none
          | some (commits, p14) =>
          if rounds * 8 > bs.size - p14 then none else
          match readManyF32 bs rounds p14 (Array.emptyWithCapacity rounds) with
          | none => none
          | some (pows, p15) =>
          match readF32 bs p15 with
          | none => none
          | some (queryPow, p16) =>
          let fpLen := 2 ^ k.params.logFinalPolyLen
          if fpLen * 24 > bs.size - p16 then none else
          match readManyE32 bs fpLen p16 (Array.emptyWithCapacity fpLen) with
          | none => none
          | some (finalPoly, p17) =>
          match readInputOpenings32 bs k.params.numQueries (batchWidths32 (ofKey k) active act) p17 #[] with
          | none => none
          | some (inputs, p18) =>
          match readCommitSteps32 bs k.params.numQueries arities 0 arities.size p18
              (Array.emptyWithCapacity arities.size) with
          | none => none
          | some (steps, p19) =>
            some ({
              active, stage1Commit, stage2Commit, quotientCommit,
              intermediateAccumulators := accs, logDegrees,
              quotientOpened, preprocessedOpened, stage1Opened, stage2Opened,
              openingProof := {
                commitPhaseCommits := commits, commitPowWitnesses := pows,
                inputOpenings := inputs, commitPhaseOpenings := steps,
                finalPoly, queryPowWitness := queryPow
              }
            }, p19)) := by
    unfold readCompactProof32
    have hpar : (ofKey k).params = k.params := rfl
    rw [hpar]
    have hite : ∀ {α : Type} (c : Prop) [Decidable c] (t : Option (α × Nat)),
        finishDec bs (if c then none else t) = if c then none else finishDec bs t := by
      intro α c _ t; by_cases h : c <;> simp [h, finishDec]
    cases readU8 bs 0 with | none => rfl | some p1 =>
    rcases p1 with ⟨ver, pos1⟩; dsimp only; rw [hite]; congr 1
    cases readActiveBits32 bs pos1 (ofKey k).circuits.size with | none => rfl | some p2 =>
    rcases p2 with ⟨active, pos2⟩; dsimp only; rw [hite]; congr 1; rw [hite]; congr 1
    cases readManyU8 bs (activeIndices32 active).length pos2 (Array.emptyWithCapacity (activeIndices32 active).length) with | none => rfl | some p3 =>
    rcases p3 with ⟨ld, pos3⟩; dsimp only; rw [hite]; congr 1
    cases readManyE32 bs (activeIndices32 active).length pos3 (Array.emptyWithCapacity (activeIndices32 active).length) with | none => rfl | some p4 =>
    rcases p4 with ⟨accs, pos4⟩; dsimp only
    cases readDigest bs pos4 with | none => rfl | some p5 =>
    rcases p5 with ⟨s1c, pos5⟩; dsimp only
    cases readDigest bs pos5 with | none => rfl | some p6 =>
    rcases p6 with ⟨s2c, pos6⟩; dsimp only
    cases readDigest bs pos6 with | none => rfl | some p7 =>
    rcases p7 with ⟨qc, pos7⟩; dsimp only
    cases readOodRound32 bs (stage1Shapes32 (ofKey k) (activeIndices32 active)) pos7 #[] with | none => rfl | some p8 =>
    rcases p8 with ⟨s1o, pos8⟩; dsimp only
    cases readOodRound32 bs (stage2Shapes32 (ofKey k) (activeIndices32 active)) pos8 #[] with | none => rfl | some p9 =>
    rcases p9 with ⟨s2o, pos9⟩; dsimp only
    cases readOodRound32 bs (quotientShapes32 (ofKey k) (activeIndices32 active)) pos9 #[] with | none => rfl | some p10 =>
    rcases p10 with ⟨qo, pos10⟩; dsimp only
    cases (if (ofKey k).preprocessedCommit.isSome then readOodRound32 bs (prepShapesLoop32 (ofKey k) active 0 (ofKey k).circuits.size) pos10 #[] else some (#[], pos10)) with
    | none => rfl | some p11 =>
    rcases p11 with ⟨po, pos11⟩; dsimp only
    cases readU8 bs pos11 with | none => rfl | some p12 =>
    rcases p12 with ⟨rounds, pos12⟩; dsimp only; rw [hite]; congr 1
    cases readManyU8 bs rounds pos12 (Array.emptyWithCapacity rounds) with | none => rfl | some p13 =>
    rcases p13 with ⟨arities, pos13⟩; dsimp only; rw [hite]; congr 1; rw [hite]; congr 1
    cases readManyDigest bs rounds pos13 (Array.emptyWithCapacity rounds) with | none => rfl | some p14 =>
    rcases p14 with ⟨commits, pos14⟩; dsimp only; rw [hite]; congr 1
    cases readManyF32 bs rounds pos14 (Array.emptyWithCapacity rounds) with | none => rfl | some p15 =>
    rcases p15 with ⟨pows, pos15⟩; dsimp only
    cases readF32 bs pos15 with | none => rfl | some p16 =>
    rcases p16 with ⟨qpow, pos16⟩; dsimp only; rw [hite]; congr 1
    cases readManyE32 bs (2 ^ k.params.logFinalPolyLen) pos16 (Array.emptyWithCapacity (2 ^ k.params.logFinalPolyLen)) with | none => rfl | some p17 =>
    rcases p17 with ⟨fp, pos17⟩; dsimp only
    cases readInputOpenings32 bs k.params.numQueries (batchWidths32 (ofKey k) active (activeIndices32 active)) pos17 #[] with | none => rfl | some p18 =>
    rcases p18 with ⟨inputs, pos18⟩; dsimp only
    cases readCommitSteps32 bs k.params.numQueries arities 0 arities.size pos18 (Array.emptyWithCapacity arities.size) with
    | none => rfl | some p19 => rcases p19 with ⟨steps, pos19⟩; rfl
  rw [heq]; exact hrun

/-! ### Canonical Re-Encoder Equivalence -/

private theorem f32_pushBytes_toList (buf : ByteArray) (a : Goldilocks) :
    (F32.pushBytes buf (ofG a)).data.toList = buf.data.toList ++ encFelt a := by
  unfold F32.pushBytes F32.lo F32.hi ofG encFelt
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
  exact pushU64Nat_toList buf a.val.toNat

private theorem e32_pushBytes_toList (buf : ByteArray) (e : GoldilocksExt3) :
    (E32.pushBytes buf (ofE e)).data.toList = buf.data.toList ++ encExt3 e := by
  unfold E32.pushBytes ofE encExt3
  rw [f32_pushBytes_toList, f32_pushBytes_toList, f32_pushBytes_toList]
  simp only [List.append_assoc]

private theorem packActiveByte_eq (active : Array Bool) (base : Nat) :
    ∀ (rem i acc : Nat),
      packActiveByte active base i rem acc =
        acc + (((active.toList.drop (base + i)).take rem).zipIdx i |>.map fun (b, k) => if b then 2 ^ k else 0).sum
  | 0, _, acc => by simp [packActiveByte]
  | rem + 1, i, acc => by
    unfold packActiveByte
    by_cases h : base + i < active.size
    · have hL : base + i < active.toList.length := by simpa using h
      simp only [h, ↓reduceIte]
      rw [List.drop_eq_getElem_cons hL, List.take_succ_cons, List.zipIdx_cons, List.map_cons, List.sum_cons,
        array_getD_lt _ _ h, Array.getElem_toList]
      have ih := packActiveByte_eq active base rem (i + 1) (if active[base + i] then acc + 2 ^ i else acc)
      have hadd : base + i + 1 = base + (i + 1) := by omega
      rw [hadd, ih]
      cases active[base + i] <;> simp <;> omega
    · have hge : active.toList.length ≤ base + i := by rw [Array.length_toList]; omega
      simp only [h, ↓reduceIte, List.drop_eq_nil_of_le hge, List.take_nil, List.zipIdx_nil,
        List.map_nil, List.sum_nil, Nat.add_zero]

private theorem pushActiveLoop_toList (active : Array Bool) :
    ∀ (rem j : Nat) (buf : ByteArray),
      (pushActiveLoop active j rem buf).data.toList =
        buf.data.toList ++ (List.range' j rem 1).map (fun k => encActiveByte ((active.toList.drop (8 * k)).take 8))
  | 0, _, buf => by simp [pushActiveLoop]
  | rem + 1, j, buf => by
    unfold pushActiveLoop
    rw [List.range'_succ, List.map_cons, pushActiveLoop_toList active rem (j + 1), pushU8_toList,
      packActiveByte_eq active (8 * j) 8 0 0, Nat.add_zero, Nat.zero_add]
    simp only [encActiveByte, List.append_assoc, List.singleton_append]

private theorem pushU8ArrayLoop_toList (xs : Array Nat) :
    ∀ (rem i : Nat) (buf : ByteArray), i + rem = xs.size →
      (pushU8ArrayLoop xs i rem buf).data.toList = buf.data.toList ++ (xs.toList.drop i).flatMap encU8
  | 0, i, buf, h => by
    have hge : xs.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [pushU8ArrayLoop, List.drop_eq_nil_of_le hge]
  | rem + 1, i, buf, h => by
    unfold pushU8ArrayLoop
    have hi : i < xs.size := by omega
    have hiL : i < xs.toList.length := by simpa using hi
    simp only [hi, ↓reduceDIte]
    rw [List.drop_eq_getElem_cons hiL, List.flatMap_cons]
    simp only [Array.getElem_toList]
    rw [pushU8ArrayLoop_toList xs rem (i + 1) _ (by omega), pushU8_toList, List.append_assoc]; rfl

private theorem pushF32ArrayLoop_toList (xs : Array Goldilocks) :
    ∀ (rem i : Nat) (buf : ByteArray), i + rem = xs.size →
      (pushF32ArrayLoop (xs.map ofG) i rem buf).data.toList = buf.data.toList ++ (xs.toList.drop i).flatMap encFelt
  | 0, i, buf, h => by
    have hge : xs.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [pushF32ArrayLoop, List.drop_eq_nil_of_le hge]
  | rem + 1, i, buf, h => by
    unfold pushF32ArrayLoop
    have hi : i < xs.size := by omega
    have hiM : i < (xs.map ofG).size := by simpa using hi
    have hiL : i < xs.toList.length := by simpa using hi
    simp only [hiM, ↓reduceDIte, Array.getElem_map]
    rw [List.drop_eq_getElem_cons hiL, List.flatMap_cons]
    simp only [Array.getElem_toList]
    rw [pushF32ArrayLoop_toList xs rem (i + 1) _ (by omega), f32_pushBytes_toList, List.append_assoc]

private theorem pushE32ArrayLoop_toList (xs : Array GoldilocksExt3) :
    ∀ (rem i : Nat) (buf : ByteArray), i + rem = xs.size →
      (pushE32ArrayLoop (xs.map ofE) i rem buf).data.toList = buf.data.toList ++ (xs.toList.drop i).flatMap encExt3
  | 0, i, buf, h => by
    have hge : xs.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [pushE32ArrayLoop, List.drop_eq_nil_of_le hge]
  | rem + 1, i, buf, h => by
    unfold pushE32ArrayLoop
    have hi : i < xs.size := by omega
    have hiM : i < (xs.map ofE).size := by simpa using hi
    have hiL : i < xs.toList.length := by simpa using hi
    simp only [hiM, ↓reduceDIte, Array.getElem_map]
    rw [List.drop_eq_getElem_cons hiL, List.flatMap_cons]
    simp only [Array.getElem_toList]
    rw [pushE32ArrayLoop_toList xs rem (i + 1) _ (by omega), e32_pushBytes_toList, List.append_assoc]

private theorem pushDigestArrayLoop_toList (xs : Array Digest) :
    ∀ (rem i : Nat) (buf : ByteArray), i + rem = xs.size →
      (pushDigestArrayLoop xs i rem buf).data.toList = buf.data.toList ++ (xs.toList.drop i).flatMap encDigest
  | 0, i, buf, h => by
    have hge : xs.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [pushDigestArrayLoop, List.drop_eq_nil_of_le hge]
  | rem + 1, i, buf, h => by
    unfold pushDigestArrayLoop
    have hi : i < xs.size := by omega
    have hiL : i < xs.toList.length := by simpa using hi
    simp only [hi, ↓reduceDIte]
    rw [List.drop_eq_getElem_cons hiL, List.flatMap_cons]
    simp only [Array.getElem_toList]
    rw [pushDigestArrayLoop_toList xs rem (i + 1) _ (by omega), pushDigest_toList, List.append_assoc]

private theorem pushE32MatLoop_toList (mat : Array (Array GoldilocksExt3)) :
    ∀ (rem i : Nat) (buf : ByteArray), i + rem = mat.size →
      (pushE32MatLoop (mat.map (Array.map ofE)) i rem buf).data.toList =
        buf.data.toList ++ (mat.toList.drop i).flatMap (encMany encExt3)
  | 0, i, buf, h => by
    have hge : mat.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [pushE32MatLoop, List.drop_eq_nil_of_le hge]
  | rem + 1, i, buf, h => by
    unfold pushE32MatLoop
    have hi : i < mat.size := by omega
    have hiM : i < (mat.map (Array.map ofE)).size := by simpa using hi
    have hiL : i < mat.toList.length := by simpa using hi
    simp only [hiM, ↓reduceDIte, Array.getElem_map]
    rw [List.drop_eq_getElem_cons hiL, List.flatMap_cons]
    simp only [Array.getElem_toList, Array.size_map]
    rw [pushE32MatLoop_toList mat rem (i + 1) _ (by omega),
      pushE32ArrayLoop_toList _ _ 0 _ (Nat.zero_add _), List.drop_zero, List.append_assoc]
    rfl

private theorem pushOodRoundLoop_toList (r : Array (Array (Array GoldilocksExt3))) :
    ∀ (rem i : Nat) (buf : ByteArray), i + rem = r.size →
      (pushOodRoundLoop (r.map ofMatE) i rem buf).data.toList =
        buf.data.toList ++ (r.toList.drop i).flatMap (encMany (encMany encExt3))
  | 0, i, buf, h => by
    have hge : r.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [pushOodRoundLoop, List.drop_eq_nil_of_le hge]
  | rem + 1, i, buf, h => by
    unfold pushOodRoundLoop
    have hi : i < r.size := by omega
    have hiM : i < (r.map ofMatE).size := by simpa using hi
    have hiL : i < r.toList.length := by simpa using hi
    simp only [hiM, ↓reduceDIte, Array.getElem_map, ofMatE]
    rw [List.drop_eq_getElem_cons hiL, List.flatMap_cons]
    simp only [Array.getElem_toList, Array.size_map]
    rw [pushOodRoundLoop_toList r rem (i + 1) _ (by omega),
      pushE32MatLoop_toList _ _ 0 _ (Nat.zero_add _), List.drop_zero, List.append_assoc]
    rfl

private theorem pushF32MatLoop_toList (mat : Array (Array Goldilocks)) :
    ∀ (rem i : Nat) (buf : ByteArray), i + rem = mat.size →
      (pushF32MatLoop (mat.map (Array.map ofG)) i rem buf).data.toList =
        buf.data.toList ++ (mat.toList.drop i).flatMap (encMany encFelt)
  | 0, i, buf, h => by
    have hge : mat.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [pushF32MatLoop, List.drop_eq_nil_of_le hge]
  | rem + 1, i, buf, h => by
    unfold pushF32MatLoop
    have hi : i < mat.size := by omega
    have hiM : i < (mat.map (Array.map ofG)).size := by simpa using hi
    have hiL : i < mat.toList.length := by simpa using hi
    simp only [hiM, ↓reduceDIte, Array.getElem_map]
    rw [List.drop_eq_getElem_cons hiL, List.flatMap_cons]
    simp only [Array.getElem_toList, Array.size_map]
    rw [pushF32MatLoop_toList mat rem (i + 1) _ (by omega),
      pushF32ArrayLoop_toList _ _ 0 _ (Nat.zero_add _), List.drop_zero, List.append_assoc]
    rfl

private theorem pushF32CubeLoop_toList (cube : Array (Array (Array Goldilocks))) :
    ∀ (rem i : Nat) (buf : ByteArray), i + rem = cube.size →
      (pushF32CubeLoop (cube.map ofMatF) i rem buf).data.toList =
        buf.data.toList ++ (cube.toList.drop i).flatMap (encMany (encMany encFelt))
  | 0, i, buf, h => by
    have hge : cube.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [pushF32CubeLoop, List.drop_eq_nil_of_le hge]
  | rem + 1, i, buf, h => by
    unfold pushF32CubeLoop
    have hi : i < cube.size := by omega
    have hiM : i < (cube.map ofMatF).size := by simpa using hi
    have hiL : i < cube.toList.length := by simpa using hi
    simp only [hiM, ↓reduceDIte, Array.getElem_map, ofMatF]
    rw [List.drop_eq_getElem_cons hiL, List.flatMap_cons]
    simp only [Array.getElem_toList, Array.size_map]
    rw [pushF32CubeLoop_toList cube rem (i + 1) _ (by omega),
      pushF32MatLoop_toList _ _ 0 _ (Nat.zero_add _), List.drop_zero, List.append_assoc]
    rfl

private theorem pushPruned32_toList (buf : ByteArray) (p : PrunedPaths Digest) :
    (pushPruned32 buf p).data.toList = buf.data.toList ++ encPrunedHashes p := by
  unfold pushPruned32 encPrunedHashes
  rw [pushDigestArrayLoop_toList _ _ 0 _ (Nat.zero_add _), List.drop_zero, pushU32_toList, List.append_assoc]
  rfl

private theorem pushStepAritiesLoop_toList (steps : Array (CommitPhaseStep GoldilocksExt3 (PrunedPaths Digest))) :
    ∀ (rem i : Nat) (buf : ByteArray), i + rem = steps.size →
      (pushStepAritiesLoop (steps.map ofCommitPhaseStep) i rem buf).data.toList =
        buf.data.toList ++ (steps.toList.drop i).flatMap (fun s => encU8 s.logArity)
  | 0, i, buf, h => by
    have hge : steps.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [pushStepAritiesLoop, List.drop_eq_nil_of_le hge]
  | rem + 1, i, buf, h => by
    unfold pushStepAritiesLoop
    have hi : i < steps.size := by omega
    have hiM : i < (steps.map ofCommitPhaseStep).size := by simpa using hi
    have hiL : i < steps.toList.length := by simpa using hi
    simp only [hiM, ↓reduceDIte, Array.getElem_map]
    rw [List.drop_eq_getElem_cons hiL, List.flatMap_cons]
    simp only [Array.getElem_toList]
    rw [pushStepAritiesLoop_toList steps rem (i + 1) _ (by omega), pushU8_toList, List.append_assoc]
    rfl

private theorem pushInputOpeningsLoop_toList (ops : Array (BatchOpening Goldilocks (PrunedPaths Digest))) :
    ∀ (rem i : Nat) (buf : ByteArray), i + rem = ops.size →
      (pushInputOpeningsLoop (ops.map ofBatchOpening) i rem buf).data.toList =
        buf.data.toList ++ (ops.toList.drop i).flatMap (fun o =>
          encMany (encMany (encMany encFelt)) o.openedValues ++ encPrunedHashes o.openingProof)
  | 0, i, buf, h => by
    have hge : ops.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [pushInputOpeningsLoop, List.drop_eq_nil_of_le hge]
  | rem + 1, i, buf, h => by
    unfold pushInputOpeningsLoop
    have hi : i < ops.size := by omega
    have hiM : i < (ops.map ofBatchOpening).size := by simpa using hi
    have hiL : i < ops.toList.length := by simpa using hi
    simp only [hiM, ↓reduceDIte, Array.getElem_map]
    rw [List.drop_eq_getElem_cons hiL, List.flatMap_cons]
    simp only [Array.getElem_toList]
    rw [pushInputOpeningsLoop_toList ops rem (i + 1) _ (by omega)]
    dsimp only [ofBatchOpening]
    rw [pushPruned32_toList]
    simp only [Array.size_map]
    rw [pushF32CubeLoop_toList _ _ 0 _ (Nat.zero_add _), List.drop_zero]
    simp only [encMany, List.append_assoc]

private theorem pushCommitStepsLoop_toList (steps : Array (CommitPhaseStep GoldilocksExt3 (PrunedPaths Digest))) :
    ∀ (rem i : Nat) (buf : ByteArray), i + rem = steps.size →
      (pushCommitStepsLoop (steps.map ofCommitPhaseStep) i rem buf).data.toList =
        buf.data.toList ++ (steps.toList.drop i).flatMap (fun s =>
          encMany (encMany encExt3) s.siblingValues ++ encPrunedHashes s.openingProof)
  | 0, i, buf, h => by
    have hge : steps.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [pushCommitStepsLoop, List.drop_eq_nil_of_le hge]
  | rem + 1, i, buf, h => by
    unfold pushCommitStepsLoop
    have hi : i < steps.size := by omega
    have hiM : i < (steps.map ofCommitPhaseStep).size := by simpa using hi
    have hiL : i < steps.toList.length := by simpa using hi
    simp only [hiM, ↓reduceDIte, Array.getElem_map]
    rw [List.drop_eq_getElem_cons hiL, List.flatMap_cons]
    simp only [Array.getElem_toList]
    rw [pushCommitStepsLoop_toList steps rem (i + 1) _ (by omega)]
    dsimp only [ofCommitPhaseStep]
    rw [pushPruned32_toList]
    simp only [Array.size_map]
    rw [pushE32MatLoop_toList _ _ 0 _ (Nat.zero_add _), List.drop_zero]
    simp only [encMany, List.append_assoc]

private theorem encodeCompactV6_32_eq (p : ShardProof) :
    (encodeCompactV6_32 (ofProof p)).data.toList =
      encCompactProof encPrunedHashes encPrunedHashes p := by
  unfold encodeCompactV6_32 encCompactProof
  dsimp only [ofProof, ofFriProof]
  simp only [Array.size_map]
  rw [pushCommitStepsLoop_toList _ _ 0 _ (Nat.zero_add _), List.drop_zero,
    pushInputOpeningsLoop_toList _ _ 0 _ (Nat.zero_add _), List.drop_zero,
    pushE32ArrayLoop_toList _ _ 0 _ (Nat.zero_add _), List.drop_zero,
    f32_pushBytes_toList,
    pushF32ArrayLoop_toList _ _ 0 _ (Nat.zero_add _), List.drop_zero,
    pushDigestArrayLoop_toList _ _ 0 _ (Nat.zero_add _), List.drop_zero,
    pushStepAritiesLoop_toList _ _ 0 _ (Nat.zero_add _), List.drop_zero,
    pushU8_toList,
    pushOodRoundLoop_toList _ _ 0 _ (Nat.zero_add _), List.drop_zero,
    pushOodRoundLoop_toList _ _ 0 _ (Nat.zero_add _), List.drop_zero,
    pushOodRoundLoop_toList _ _ 0 _ (Nat.zero_add _), List.drop_zero,
    pushOodRoundLoop_toList _ _ 0 _ (Nat.zero_add _), List.drop_zero,
    pushDigest_toList, pushDigest_toList, pushDigest_toList,
    pushE32ArrayLoop_toList _ _ 0 _ (Nat.zero_add _), List.drop_zero,
    pushU8ArrayLoop_toList _ _ 0 _ (Nat.zero_add _), List.drop_zero,
    pushActiveLoop_toList, pushU8_toList, emptyWithCapacity_eq_empty]
  have hem : ByteArray.empty.data.toList = [] := rfl
  rw [hem, List.nil_append]
  simp only [compactVersion, encActive, encRound, encMany, encU8, encLE, List.range_eq_range',
    List.append_assoc]

theorem decodeCompactV6_32_eq (k : Key) (hsmall : KeySmall k) (bs : ByteArray) :
    decodeCompactV6_32 (ofKey k) bs = (decodeCompactV6 k.compactShape bs).map ofProof := by
  unfold decodeCompactV6_32 decodeCompactV6 decodeCompactWith
  rw [readCompactProof32_eq k hsmall bs]
  cases Decoder.run (Wire.compactProof k.compactShape Wire.prunedHashes Wire.prunedHashes) bs with
  | none => rfl
  | some p =>
    dsimp only [Option.map_some]
    rw [bytesEq_eq, encodeCompactV6_32_eq]
    cases (encCompactProof encPrunedHashes encPrunedHashes p == bs.data.toList) <;> rfl


end Proofs

end Ix.Cert.MultiStark.OuterCompiled

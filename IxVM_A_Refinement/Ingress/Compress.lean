import IxVM_A_Refinement.Ingress.Prim

/-! # BLAKE3's compression function at source level

`Blake3::g_function`, `Blake3::compress_inner_j`, `Blake3::permute_state`, `Blake3::compress` and
`Blake3::compress_init` as the observed source semantics evaluates them, against
`Blake3.Pure.compress` (through the models of `Aiur.Library.Blake3`: `compressInnerJ`,
`permute`, `finalizeState`, `compress_spec`).

`compress_inner_j` has no generated path lemmas (its eight `g` steps and thirty-two
updates exceed the generator's variable-lookup budget); it is inverted here one `g` step
at a time (`gStep_inv`), against its elaborated body (`cij_body`).
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics

namespace IxVM.Refinement.Ingress

open IxVM_A (F)
open IxVM.Refinement.Blake3Obs
open Aiur.Library.Blake3 (wordOfBytes wordOfBytes_toNat)

local macro "find_loc" : tactic =>
  `(tactic| repeat (first | exact obs_find_head | apply obs_find_tail (by decide)))

/-! ## Vectors of words and the compression state -/

/-- **A vector of words** (a chaining value `[U32; 8]`, a block `[U32; 16]`). -/
def vecV {n : Nat} (v : Vector UInt32 n) : SourceValue F :=
  .tuple (List.ofFn fun k : Fin n => wv v[k])

/-- **`compress`'s state** `[U32; 32]`: the sixteen state words, then the sixteen message
words. -/
def stateV (s m : Blake3.Pure.Block) : SourceValue F :=
  .tuple (List.ofFn (fun k : Fin 16 => (wv s[k] : SourceValue F)) ++
    List.ofFn (fun k : Fin 16 => (wv m[k] : SourceValue F)))

theorem vecV_four (v : Vector UInt32 4) :
    (vecV v : SourceValue F) = .tuple [wv v[0], wv v[1], wv v[2], wv v[3]] := rfl

theorem proj_vecV {n : Nat} (v : Vector UInt32 n) (i : Nat) (hi : i < n) :
    projectValue (vecV v : SourceValue F) i = .ok (wv v[i]) := by
  have hl : i < (List.ofFn fun k : Fin n => (wv v[k] : SourceValue F)).length := by simpa using hi
  rw [vecV, proj_getElem _ _ hl]
  simp

/-- The state's word list. -/
def stateL (s m : Blake3.Pure.Block) : List (SourceValue F) :=
  List.ofFn (fun k : Fin 16 => (wv s[k] : SourceValue F)) ++
    List.ofFn (fun k : Fin 16 => (wv m[k] : SourceValue F))

theorem stateV_eq (s m : Blake3.Pure.Block) : (stateV s m : SourceValue F) = .tuple (stateL s m) :=
  rfl

theorem stateL_length (s m : Blake3.Pure.Block) : (stateL s m : List (SourceValue F)).length = 32 := by
  simp [stateL]

theorem proj_stateV_lo (s m : Blake3.Pure.Block) (i : Nat) (hi : i < 16) :
    projectValue (stateV s m : SourceValue F) i = .ok (wv s[i]) := by
  have hl : i < (stateL s m : List (SourceValue F)).length := by rw [stateL_length]; omega
  have hl' : i < (List.ofFn (fun k : Fin 16 => (wv s[k] : SourceValue F))).length := by
    simpa using hi
  rw [stateV_eq, proj_getElem _ _ hl]
  simp only [stateL]
  rw [List.getElem_append_left hl', List.getElem_ofFn]
  first
  | rfl
  | (simp [Fin.getElem_fin]; done)

theorem proj_stateV_hi (s m : Blake3.Pure.Block) (j : Nat) (hj : j < 16) :
    projectValue (stateV s m : SourceValue F) (16 + j) = .ok (wv m[j]) := by
  have hl : 16 + j < (stateL s m : List (SourceValue F)).length := by rw [stateL_length]; omega
  have hl' : (List.ofFn (fun k : Fin 16 => (wv s[k] : SourceValue F))).length ≤ 16 + j := by
    simp
  rw [stateV_eq, proj_getElem _ _ hl]
  simp only [stateL]
  rw [List.getElem_append_right hl', List.getElem_ofFn]
  first
  | (simp [Fin.getElem_fin]; done)
  | (simp; done)

/-! ## Updates of a tuple -/

theorem mapM_some_eq {α β : Type} (f : α → Option β) (g : α → β) (hfg : ∀ a, f a = some (g a)) :
    ∀ l : List α, l.mapM f = some (l.map g)
  | [] => rfl
  | a :: l => by simp [List.mapM_cons, hfg, mapM_some_eq f g hfg l]

theorem zipIdx_map_set {α : Type} (vs : List α) (i : Nat) (x : α) :
    (vs.zipIdx.map fun p => if p.2 == i then x else p.1) = vs.set i x := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_set]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := fun e => hij e.symm
    simp [hij, hji]

theorem mapM_zipIdx_set {α : Type} (vs : List α) (i : Nat) (x : α) :
    (vs.zipIdx.mapM fun p => if (p.2 == i) = true then (some x : Option α) else some p.1) =
      some (vs.set i x) := by
  rw [mapM_some_eq _ (fun p => if (p.2 == i) = true then x else p.1)
    (fun p => by by_cases h : (p.2 == i) = true <;> simp [h]), zipIdx_map_set]

theorem mapM_zipIdx_set' {α : Type} (vs : List α) (i : Nat) (x : α) :
    (vs.zipIdx.mapM fun p => if p.2 = i then (some x : Option α) else some p.1) =
      some (vs.set i x) := by
  simpa using mapM_zipIdx_set vs i x

/-- **An update of one component of a tuple** replaces it. -/
theorem update_index (types : List (String × Aiur.Generic.Ty)) (vs : List (SourceValue F))
    (i n : Nat) (x : SourceValue F) (hn : vs.length = n) :
    Update.value types [[.index i n]] [.tuple vs, x] = .ok (.tuple (vs.set i x)) := by
  subst hn
  simp only [Update.value, Update.apply, Update.replace, Update.unpack, Update.pack,
    UpdateStep.owner, UpdateStep.width, UpdateStep.position]
  first
  | (simp only [Option.bind_some, mapM_zipIdx_set]; rfl)
  | (simp only [Option.bind_some, mapM_zipIdx_set]; done)
  | (simp only [ite_true, Option.bind_some, mapM_zipIdx_set]; rfl)
  | (simp [mapM_zipIdx_set, mapM_zipIdx_set']; done)
  | (simp [mapM_zipIdx_set']; rfl)

theorem update_inv {types : List (String × Aiur.Generic.Ty)} {vs : List (SourceValue F)}
    {i n : Nat} {x v : SourceValue F} (hn : vs.length = n)
    (h : Update.value types [[.index i n]] [.tuple vs, x] = .ok v) : v = .tuple (vs.set i x) := by
  rw [update_index types vs i n x hn] at h
  exact (Except.ok.inj h).symm

theorem ofFn_set (v : Vector UInt32 16) (i : Nat) (hi : i < 16) (w : UInt32) :
    (List.ofFn fun k : Fin 16 => (wv v[k] : SourceValue F)).set i (wv w) =
      List.ofFn fun k : Fin 16 => (wv (v.set i w hi)[k] : SourceValue F) := by
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp only [List.getElem_set, List.getElem_ofFn, Fin.getElem_fin, Vector.getElem_set]
  by_cases h : i = k <;> simp [h]

theorem update_stateV (types : List (String × Aiur.Generic.Ty)) (s m : Blake3.Pure.Block)
    (i : Fin 16) (w : UInt32) :
    Update.value types [[.index i.val 32]] [stateV s m, wv w] = .ok (stateV (s.set i w) m) := by
  rw [stateV_eq, update_index types (stateL s m) i.val 32 (wv w) (stateL_length s m), stateV_eq]
  congr 2
  have hi : i.val < (List.ofFn (fun k : Fin 16 => (wv s[k] : SourceValue F))).length := by simp
  simp only [stateL]
  rw [List.set_append_left i.val (wv w) hi, ofFn_set s i.val i.isLt w]

theorem update_stateV_hi (types : List (String × Aiur.Generic.Ty)) (s m : Blake3.Pure.Block)
    (j : Fin 16) (w : UInt32) :
    Update.value types [[.index (16 + j.val) 32]] [stateV s m, wv w] = .ok (stateV s (m.set j w)) := by
  rw [stateV_eq, update_index types (stateL s m) (16 + j.val) 32 (wv w) (stateL_length s m), stateV_eq]
  congr 2
  apply List.ext_getElem (by simp [stateL])
  intro k h1 h2
  simp only [stateL, List.getElem_set]
  by_cases hlt : k < 16
  · have hne : 16 + j.val ≠ k := by omega
    have hl : k < (List.ofFn (fun i : Fin 16 => (wv s[i] : SourceValue F))).length := by simpa using hlt
    simp only [hne, ↓reduceIte, List.getElem_append_left hl]
  · have hge : (List.ofFn (fun i : Fin 16 => (wv s[i] : SourceValue F))).length ≤ k := by simp; omega
    rw [List.getElem_append_right hge, List.getElem_append_right hge]
    simp only [List.length_ofFn, List.getElem_ofFn, Fin.getElem_fin, Vector.getElem_set]
    by_cases heq : 16 + j.val = k
    · subst heq; simp
    · have hj' : j.val ≠ k - 16 := by omega
      simp [heq, hj']

theorem update_stateV_hi_inv {s m : Blake3.Pure.Block} {j : Fin 16} {w : UInt32} {v : SourceValue F}
    (h : Update.value [] [[.index (16 + j.val) 32]] [stateV s m, wv w] = .ok v) :
    v = stateV s (m.set j w) := by
  rw [update_stateV_hi [] s m j w] at h
  exact (Except.ok.inj h).symm

theorem permute_eq_sets (m : Blake3.Pure.Block) :
    ((((((((((((((((m.set 0 m[2]).set 1 m[6]).set 2 m[3]).set 3 m[10]).set 4 m[7]).set
      5 m[0]).set 6 m[4]).set 7 m[13]).set 8 m[1]).set 9 m[11]).set 10 m[12]).set
      11 m[5]).set 12 m[9]).set 13 m[14]).set 14 m[15]).set 15 m[8]) =
      Aiur.Library.Blake3.permute m := by
  apply Vector.ext
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Aiur.Library.Blake3.permute, Vector.getElem_set]

theorem permute16_inv {s m s1 : Blake3.Pure.Block}
    {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
      u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 : SourceValue F}
    (pr0 : projectValue (stateV s m : SourceValue F) 18 = .ok x0)
    (up0 : Update.value [] [[.index 16 32]] [stateV s1 m, x0] = .ok u0)
    (pr1 : projectValue (stateV s m : SourceValue F) 22 = .ok x1)
    (up1 : Update.value [] [[.index 17 32]] [u0, x1] = .ok u1)
    (pr2 : projectValue (stateV s m : SourceValue F) 19 = .ok x2)
    (up2 : Update.value [] [[.index 18 32]] [u1, x2] = .ok u2)
    (pr3 : projectValue (stateV s m : SourceValue F) 26 = .ok x3)
    (up3 : Update.value [] [[.index 19 32]] [u2, x3] = .ok u3)
    (pr4 : projectValue (stateV s m : SourceValue F) 23 = .ok x4)
    (up4 : Update.value [] [[.index 20 32]] [u3, x4] = .ok u4)
    (pr5 : projectValue (stateV s m : SourceValue F) 16 = .ok x5)
    (up5 : Update.value [] [[.index 21 32]] [u4, x5] = .ok u5)
    (pr6 : projectValue (stateV s m : SourceValue F) 20 = .ok x6)
    (up6 : Update.value [] [[.index 22 32]] [u5, x6] = .ok u6)
    (pr7 : projectValue (stateV s m : SourceValue F) 29 = .ok x7)
    (up7 : Update.value [] [[.index 23 32]] [u6, x7] = .ok u7)
    (pr8 : projectValue (stateV s m : SourceValue F) 17 = .ok x8)
    (up8 : Update.value [] [[.index 24 32]] [u7, x8] = .ok u8)
    (pr9 : projectValue (stateV s m : SourceValue F) 27 = .ok x9)
    (up9 : Update.value [] [[.index 25 32]] [u8, x9] = .ok u9)
    (pr10 : projectValue (stateV s m : SourceValue F) 28 = .ok x10)
    (up10 : Update.value [] [[.index 26 32]] [u9, x10] = .ok u10)
    (pr11 : projectValue (stateV s m : SourceValue F) 21 = .ok x11)
    (up11 : Update.value [] [[.index 27 32]] [u10, x11] = .ok u11)
    (pr12 : projectValue (stateV s m : SourceValue F) 25 = .ok x12)
    (up12 : Update.value [] [[.index 28 32]] [u11, x12] = .ok u12)
    (pr13 : projectValue (stateV s m : SourceValue F) 30 = .ok x13)
    (up13 : Update.value [] [[.index 29 32]] [u12, x13] = .ok u13)
    (pr14 : projectValue (stateV s m : SourceValue F) 31 = .ok x14)
    (up14 : Update.value [] [[.index 30 32]] [u13, x14] = .ok u14)
    (pr15 : projectValue (stateV s m : SourceValue F) 24 = .ok x15)
    (up15 : Update.value [] [[.index 31 32]] [u14, x15] = .ok u15) :
    u15 = stateV s1 (Aiur.Library.Blake3.permute m) := by
  obtain rfl := ok_inj ((proj_stateV_hi s m 2 (by decide)).symm.trans pr0)
  obtain rfl := update_stateV_hi_inv (j := 0) up0
  obtain rfl := ok_inj ((proj_stateV_hi s m 6 (by decide)).symm.trans pr1)
  obtain rfl := update_stateV_hi_inv (j := 1) up1
  obtain rfl := ok_inj ((proj_stateV_hi s m 3 (by decide)).symm.trans pr2)
  obtain rfl := update_stateV_hi_inv (j := 2) up2
  obtain rfl := ok_inj ((proj_stateV_hi s m 10 (by decide)).symm.trans pr3)
  obtain rfl := update_stateV_hi_inv (j := 3) up3
  obtain rfl := ok_inj ((proj_stateV_hi s m 7 (by decide)).symm.trans pr4)
  obtain rfl := update_stateV_hi_inv (j := 4) up4
  obtain rfl := ok_inj ((proj_stateV_hi s m 0 (by decide)).symm.trans pr5)
  obtain rfl := update_stateV_hi_inv (j := 5) up5
  obtain rfl := ok_inj ((proj_stateV_hi s m 4 (by decide)).symm.trans pr6)
  obtain rfl := update_stateV_hi_inv (j := 6) up6
  obtain rfl := ok_inj ((proj_stateV_hi s m 13 (by decide)).symm.trans pr7)
  obtain rfl := update_stateV_hi_inv (j := 7) up7
  obtain rfl := ok_inj ((proj_stateV_hi s m 1 (by decide)).symm.trans pr8)
  obtain rfl := update_stateV_hi_inv (j := 8) up8
  obtain rfl := ok_inj ((proj_stateV_hi s m 11 (by decide)).symm.trans pr9)
  obtain rfl := update_stateV_hi_inv (j := 9) up9
  obtain rfl := ok_inj ((proj_stateV_hi s m 12 (by decide)).symm.trans pr10)
  obtain rfl := update_stateV_hi_inv (j := 10) up10
  obtain rfl := ok_inj ((proj_stateV_hi s m 5 (by decide)).symm.trans pr11)
  obtain rfl := update_stateV_hi_inv (j := 11) up11
  obtain rfl := ok_inj ((proj_stateV_hi s m 9 (by decide)).symm.trans pr12)
  obtain rfl := update_stateV_hi_inv (j := 12) up12
  obtain rfl := ok_inj ((proj_stateV_hi s m 14 (by decide)).symm.trans pr13)
  obtain rfl := update_stateV_hi_inv (j := 13) up13
  obtain rfl := ok_inj ((proj_stateV_hi s m 15 (by decide)).symm.trans pr14)
  obtain rfl := update_stateV_hi_inv (j := 14) up14
  obtain rfl := ok_inj ((proj_stateV_hi s m 8 (by decide)).symm.trans pr15)
  obtain rfl := update_stateV_hi_inv (j := 15) up15
  exact congrArg (stateV s1) (permute_eq_sets m)

/-! ## Matching the four results of `g` -/

theorem matchArray4 {types : List (String × Aiur.Generic.Ty)} (heap : Heap F)
    (x0 x1 x2 x3 : SourceValue F) :
    W.matchPattern types heap (.array [.bind "a", .bind "b", .bind "c", .bind "d"])
        (.tuple [x0, x1, x2, x3]) =
      .ok (some [("a", x0), ("b", x1), ("c", x2), ("d", x3)]) := by
  rw [matchPattern_array]
  simp [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure]

/-! ## `Blake3::iv` and `Blake3::g_function` -/

theorem iv_bytes : (Blake3.Pure.iv : Blake3.Pure.CV) =
    #v[wordOfBytes 103 230 9 106, wordOfBytes 133 174 103 187, wordOfBytes 114 243 110 60,
      wordOfBytes 58 245 79 165, wordOfBytes 127 82 14 81, wordOfBytes 140 104 5 155,
      wordOfBytes 171 217 131 31, wordOfBytes 25 205 224 91] :=
  Aiur.Library.Blake3.iv_spec.symm

/-- A literal byte as the circuit writes it. -/
theorem w4_lit (b0 b1 b2 b3 : UInt8) :
    (w4 b0 b1 b2 b3 : SourceValue F) =
      .tuple [.field (b0.toNat : F), .field (b1.toNat : F), .field (b2.toNat : F),
        .field (b3.toNat : F)] := rfl

/-- **`Blake3::iv()`** is BLAKE3's initialization vector. -/
theorem iv_src {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "Blake3::iv" [] h r h' cs) : r = vecV Blake3.Pure.iv ∧ h' = h := by
  obtain ⟨v3, v4, v5, v6, v7, v8, v9, v10, m13, cs21, m62, cs70, m111, cs119, m160, cs168, m209,
    cs217, m258, cs266, m307, cs315, m356, cs364, rfl, ev23, ev72, ev121, ev170, ev219, ev268,
    ev317, ev366, rfl, -⟩ := «Blake3::iv».obs ev
  obtain ⟨rfl, rfl⟩ := u32_fromBytes ev23
  obtain ⟨rfl, rfl⟩ := u32_fromBytes ev72
  obtain ⟨rfl, rfl⟩ := u32_fromBytes ev121
  obtain ⟨rfl, rfl⟩ := u32_fromBytes ev170
  obtain ⟨rfl, rfl⟩ := u32_fromBytes ev219
  obtain ⟨rfl, rfl⟩ := u32_fromBytes ev268
  obtain ⟨rfl, rfl⟩ := u32_fromBytes ev317
  obtain ⟨rfl, rfl⟩ := u32_fromBytes ev366
  refine ⟨?_, rfl⟩
  rw [iv_bytes]
  have e : (vecV #v[wordOfBytes 103 230 9 106, wordOfBytes 133 174 103 187, wordOfBytes 114 243 110 60,
      wordOfBytes 58 245 79 165, wordOfBytes 127 82 14 81, wordOfBytes 140 104 5 155,
      wordOfBytes 171 217 131 31, wordOfBytes 25 205 224 91] : SourceValue F) =
      .tuple [wv (wordOfBytes 103 230 9 106), wv (wordOfBytes 133 174 103 187),
        wv (wordOfBytes 114 243 110 60), wv (wordOfBytes 58 245 79 165),
        wv (wordOfBytes 127 82 14 81), wv (wordOfBytes 140 104 5 155),
        wv (wordOfBytes 171 217 131 31), wv (wordOfBytes 25 205 224 91)] := rfl
  rw [e]
  simp only [wv_wordOfBytes, w4_lit]
  first
  | (simp; done)
  | (norm_num; done)
  | rfl

private def gFunctionExpr : Aiur.Generic.Expr F :=
  .letValue (.tuple [.bind "a", .bind "d"])
    (.call "UInt32::add3_xor_rotr16" (some []) [.var "a", .var "b", .var "x", .var "d"]) <|
  .letValue (.tuple [.bind "c", .bind "b"])
    (.call "UInt32::add_xor_rotr12" (some []) [.var "c", .var "d", .var "b"]) <|
  .letValue (.tuple [.bind "a", .bind "d"])
    (.call "UInt32::add3_xor_rotr8" (some []) [.var "a", .var "b", .var "y", .var "d"]) <|
  .letValue (.tuple [.bind "c", .bind "b"])
    (.call "UInt32::add_xor_rotr7" (some []) [.var "c", .var "d", .var "b"]) <|
  .array [.var "a", .var "b", .var "c", .var "d"]

/-- **`Blake3::g_function` computes BLAKE3's `mix`** on words. -/
theorem g_function_spec {a b c d x y : UInt32} {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (ev : ObsFn W "Blake3::g_function" [wv a, wv b, wv c, wv d, wv x, wv y] h r h' cs) :
    r = vecV (Blake3.Pure.mix a b c d x y) ∧ h' = h := by
  have d0 := ObsFn.function_inv (s := IxVM_A_Refinement.Blake3World.source) IxVM_A_Refinement.Blake3World.Blake3.g_function.lookup
    (by simp [IxVM_A_Refinement.Blake3World.Blake3.g_function, ControlLower.hasControl]) ev
  change ObsExpr W []
    [("a", wv a), ("b", wv b), ("c", wv c), ("d", wv d), ("x", wv x), ("y", wv y)]
    gFunctionExpr h r h' cs at d0
  unfold gFunctionExpr at d0
  obtain ⟨va1, vd1, h1, _, _, dc1, d1⟩ := obsLetTuple2_inv d0
  obtain ⟨u0, u1, u2, u3, _, _, _, _, _, _, _, _, _, du0, du1, du2, du3, ev1⟩ := obsCall4_inv dc1
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) du0
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) du1
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) du2
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) du3
  obtain ⟨hr1, rfl⟩ := u32_add3_xor_rotr16 ev1
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr1
  rcases hr1 with ⟨rfl, rfl⟩
  obtain ⟨vc1, vb1, h2, _, _, dc2, d2⟩ := obsLetTuple2_inv d1
  obtain ⟨v0, v1, v2, _, _, _, _, _, _, _, dv0, dv1, dv2, ev2⟩ := obsCall3_inv dc2
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) dv0
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) dv1
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) dv2
  obtain ⟨hr2, rfl⟩ := u32_add_xor_rotr12 ev2
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr2
  rcases hr2 with ⟨rfl, rfl⟩
  obtain ⟨va2, vd2, h3, _, _, dc3, d3⟩ := obsLetTuple2_inv d2
  obtain ⟨w0, w1, w2, w3, _, _, _, _, _, _, _, _, _, dw0, dw1, dw2, dw3, ev3⟩ := obsCall4_inv dc3
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) dw0
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) dw1
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) dw2
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) dw3
  obtain ⟨hr3, rfl⟩ := u32_add3_xor_rotr8 ev3
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr3
  rcases hr3 with ⟨rfl, rfl⟩
  obtain ⟨vc2, vb2, h4, _, _, dc4, d4⟩ := obsLetTuple2_inv d3
  obtain ⟨z0, z1, z2, _, _, _, _, _, _, _, dz0, dz1, dz2, ev4⟩ := obsCall3_inv dc4
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) dz0
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) dz1
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) dz2
  obtain ⟨hr4, rfl⟩ := u32_add_xor_rotr7 ev4
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr4
  rcases hr4 with ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := obsArray4_vars_inv (by find_loc) (by find_loc) (by find_loc) (by find_loc) d4
  exact ⟨rfl, rfl⟩

/-! ## `Blake3::compress_inner_j`, one `g` step at a time -/

/-- One `g` step of `compress_inner_j`'s body: `g_function` on four state words and two
message words, then the four updates. -/
def gStep (a b c d : Fin 16) (jx jy : Nat) (rest : Aiur.Generic.Expr F) : Aiur.Generic.Expr F :=
  .letValue (.array [.bind "a", .bind "b", .bind "c", .bind "d"])
    (.call "Blake3::g_function" (some [])
      [.index (.var "state") a.val, .index (.var "state") b.val, .index (.var "state") c.val,
        .index (.var "state") d.val, .index (.var "state") (16 + jx),
        .index (.var "state") (16 + jy)])
    (.letValue (.bind "state") (.update [[.index a.val 32]] [.var "state", .var "a"])
      (.letValue (.bind "state") (.update [[.index b.val 32]] [.var "state", .var "b"])
        (.letValue (.bind "state") (.update [[.index c.val 32]] [.var "state", .var "c"])
          (.letValue (.bind "state") (.update [[.index d.val 32]] [.var "state", .var "d"])
            rest))))

/-- The elaborated body of `compress_inner_j`: its eight `g` steps. -/
def cijExpr : Aiur.Generic.Expr F :=
  gStep 0 4 8 12 0 1 (gStep 1 5 9 13 2 3 (gStep 2 6 10 14 4 5 (gStep 3 7 11 15 6 7
    (gStep 0 5 10 15 8 9 (gStep 1 6 11 12 10 11 (gStep 2 7 8 13 12 13 (gStep 3 4 9 14 14 15
      (.var "state"))))))))

theorem cij_body : IxVM_A_Refinement.Blake3World.Blake3.compress_inner_j.body = cijExpr := rfl

theorem idx_inv {types : List (String × Aiur.Generic.Ty)} {locals : Environment F Nat}
    {st : SourceValue F} (hloc : locals.find? (·.1 == "state") = some ("state", st)) {k : Nat}
    {before after : Heap F} {v : SourceValue F} {c : List (Call F)}
    (d : ObsExpr W types locals (.index (.var "state") k) before v after c) :
    projectValue st k = .ok v ∧ after = before := by
  obtain ⟨inp, dv, pr⟩ := d.index_inv
  obtain ⟨l, rfl, rfl⟩ := dv.var_inv
  obtain rfl := (Prod.mk.inj (Option.some.inj (hloc.symm.trans l))).2
  exact ⟨pr, rfl⟩

/-- **One update step of `compress_inner_j`**: `let state = (state with { [i] = n })`. -/
theorem updStep_inv {types : List (String × Aiur.Generic.Ty)} {locals : Environment F Nat}
    {s m : Blake3.Pure.Block} {i : Fin 16} {n : String} {w : UInt32} {rest : Aiur.Generic.Expr F}
    {before after : Heap F} {result : SourceValue F} {calls : List (Call F)}
    (hs : locals.find? (·.1 == "state") = some ("state", stateV s m))
    (hn : locals.find? (·.1 == n) = some (n, wv w))
    (ev : ObsExpr W types locals (.letValue (.bind "state")
      (.update [[.index i.val 32]] [.var "state", .var n]) rest) before result after calls) :
    ∃ calls', ObsExpr W types (("state", stateV (s.set i w) m) :: locals) rest before result after
      calls' := by
  obtain ⟨v, m1, bs, c1, c2, dx, mt, db, rfl⟩ := ev.letValue_inv
  obtain ⟨vals, au, up⟩ := dx.update_inv
  obtain ⟨v1, vs1, m2, c3, c4, rfl, d1, a1, rfl⟩ := au.cons_inv
  obtain ⟨l1, rfl, rfl⟩ := d1.var_inv
  obtain rfl := (Prod.mk.inj (Option.some.inj (hs.symm.trans l1))).2
  obtain ⟨v2, vs2, m3, c5, c6, rfl, d2, a2, rfl⟩ := a1.cons_inv
  obtain ⟨l2, rfl, rfl⟩ := d2.var_inv
  obtain rfl := (Prod.mk.inj (Option.some.inj (hn.symm.trans l2))).2
  obtain ⟨rfl, rfl, rfl⟩ := a2.nil_inv
  rw [update_stateV] at up
  cases up
  rw [matchPattern_bind] at mt
  cases mt
  exact ⟨_, db⟩

theorem find_skip4 {locals : Environment F Nat} {st : SourceValue F}
    (hloc : locals.find? (·.1 == "state") = some ("state", st)) (x0 x1 x2 x3 : SourceValue F) :
    ([("a", x0), ("b", x1), ("c", x2), ("d", x3)] ++ locals).find? (·.1 == "state") =
      some ("state", st) := by
  first
  | simpa using hloc
  | (simp only [List.cons_append, List.nil_append, List.find?_cons]; simpa using hloc)
  | exact hloc

/-- **One `g` step of `compress_inner_j`** computes `Blake3.Pure.g` on the state it reads. -/
theorem gStep_inv {types : List (String × Aiur.Generic.Ty)} {locals : Environment F Nat}
    {s m : Blake3.Pure.Block} {a b c d : Fin 16} {jx jy : Nat} (hjx : jx < 16) (hjy : jy < 16)
    {rest : Aiur.Generic.Expr F} {before after : Heap F} {result : SourceValue F}
    {calls : List (Call F)}
    (hloc : locals.find? (·.1 == "state") = some ("state", stateV s m))
    (ev : ObsExpr W types locals (gStep a b c d jx jy rest) before result after calls) :
    ∃ (locals' : Environment F Nat) (calls' : List (Call F)),
      locals'.find? (·.1 == "state") =
        some ("state", stateV (Blake3.Pure.g s a b c d m[jx] m[jy]) m) ∧
      ObsExpr W types locals' rest before result after calls' := by
  unfold gStep at ev
  obtain ⟨v, m1, bs, c1, c2, dx, mt, db, rfl⟩ := ev.letValue_inv
  obtain ⟨vs, mid, ca, cg, args, evg, rfl⟩ := dx.call_inv
  rw [instanceName_plain_some] at evg
  obtain ⟨u1, us1, n1, e1, f1, rfl, d1, a1, rfl⟩ := args.cons_inv
  obtain ⟨p1, rfl⟩ := idx_inv hloc d1
  obtain rfl := ok_inj ((proj_stateV_lo s m a.val a.isLt).symm.trans p1)
  obtain ⟨u2, us2, n2, e2, f2, rfl, d2, a2, rfl⟩ := a1.cons_inv
  obtain ⟨p2, rfl⟩ := idx_inv hloc d2
  obtain rfl := ok_inj ((proj_stateV_lo s m b.val b.isLt).symm.trans p2)
  obtain ⟨u3, us3, n3, e3, f3, rfl, d3, a3, rfl⟩ := a2.cons_inv
  obtain ⟨p3, rfl⟩ := idx_inv hloc d3
  obtain rfl := ok_inj ((proj_stateV_lo s m c.val c.isLt).symm.trans p3)
  obtain ⟨u4, us4, n4, e4, f4, rfl, d4, a4, rfl⟩ := a3.cons_inv
  obtain ⟨p4, rfl⟩ := idx_inv hloc d4
  obtain rfl := ok_inj ((proj_stateV_lo s m d.val d.isLt).symm.trans p4)
  obtain ⟨u5, us5, n5, e5, f5, rfl, d5, a5, rfl⟩ := a4.cons_inv
  obtain ⟨p5, rfl⟩ := idx_inv hloc d5
  obtain rfl := ok_inj ((proj_stateV_hi s m jx hjx).symm.trans p5)
  obtain ⟨u6, us6, n6, e6, f6, rfl, d6, a6, rfl⟩ := a5.cons_inv
  obtain ⟨p6, rfl⟩ := idx_inv hloc d6
  obtain rfl := ok_inj ((proj_stateV_hi s m jy hjy).symm.trans p6)
  obtain ⟨rfl, rfl, rfl⟩ := a6.nil_inv
  obtain ⟨rfl, rfl⟩ := g_function_spec evg
  rw [vecV_four, matchArray4] at mt
  cases mt
  obtain ⟨c5, db1⟩ := updStep_inv (i := a) (n := "a") (find_skip4 hloc _ _ _ _)
    (by first | rfl | simp) db
  obtain ⟨c6, db2⟩ := updStep_inv (i := b) (n := "b") (by first | rfl | simp)
    (by first | rfl | simp) db1
  obtain ⟨c7, db3⟩ := updStep_inv (i := c) (n := "c") (by first | rfl | simp)
    (by first | rfl | simp) db2
  obtain ⟨c8, db4⟩ := updStep_inv (i := d) (n := "d") (by first | rfl | simp)
    (by first | rfl | simp) db3
  exact ⟨_, _, by first | rfl | simp, db4⟩

/-- **`Blake3::compress_inner_j` computes one BLAKE3 round** (`compressInnerJ`, which is
`Blake3.Pure.round` at the first schedule), leaving the message words in place. -/
theorem cij_spec {s m : Blake3.Pure.Block} {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (ev : ObsFn W "Blake3::compress_inner_j" [stateV s m] h r h' cs) :
    r = stateV (Aiur.Library.Blake3.compressInnerJ s m) m ∧ h' = h := by
  have d0 := ObsFn.function_inv (s := IxVM_A_Refinement.Blake3World.source) IxVM_A_Refinement.Blake3World.Blake3.compress_inner_j.lookup
    (by first | rfl | decide | simp [IxVM_A_Refinement.Blake3World.Blake3.compress_inner_j, ControlLower.hasControl]) ev
  rw [cij_body] at d0
  obtain ⟨l1, k1, h1, d1⟩ := gStep_inv (s := s) (m := m) (a := 0) (b := 4) (c := 8) (d := 12)
    (jx := 0) (jy := 1) (by decide) (by decide)
    (by first | rfl | simp [IxVM_A_Refinement.Blake3World.Blake3.compress_inner_j]) d0
  obtain ⟨l2, k2, h2, d2⟩ := gStep_inv (a := 1) (b := 5) (c := 9) (d := 13) (jx := 2) (jy := 3)
    (by decide) (by decide) h1 d1
  obtain ⟨l3, k3, h3, d3⟩ := gStep_inv (a := 2) (b := 6) (c := 10) (d := 14) (jx := 4) (jy := 5)
    (by decide) (by decide) h2 d2
  obtain ⟨l4, k4, h4, d4⟩ := gStep_inv (a := 3) (b := 7) (c := 11) (d := 15) (jx := 6) (jy := 7)
    (by decide) (by decide) h3 d3
  obtain ⟨l5, k5, h5, d5⟩ := gStep_inv (a := 0) (b := 5) (c := 10) (d := 15) (jx := 8) (jy := 9)
    (by decide) (by decide) h4 d4
  obtain ⟨l6, k6, h6, d6⟩ := gStep_inv (a := 1) (b := 6) (c := 11) (d := 12) (jx := 10) (jy := 11)
    (by decide) (by decide) h5 d5
  obtain ⟨l7, k7, h7, d7⟩ := gStep_inv (a := 2) (b := 7) (c := 8) (d := 13) (jx := 12) (jy := 13)
    (by decide) (by decide) h6 d6
  obtain ⟨l8, k8, h8, d8⟩ := gStep_inv (a := 3) (b := 4) (c := 9) (d := 14) (jx := 14) (jy := 15)
    (by decide) (by decide) h7 d7
  obtain ⟨l9, rfl, -⟩ := d8.var_inv
  obtain rfl := (Prod.mk.inj (Option.some.inj (h8.symm.trans l9))).2
  exact ⟨rfl, rfl⟩

/-! ## `Blake3::permute_state`, `Blake3::compress`, and `Blake3::compress_init` -/

private theorem obsArgs_map_inv {α : Type*} {types : Types} {locals : Environment F Nat}
    {f : α → Aiur.Generic.Expr F} {g : α → SourceValue F} (xs : List α)
    (heach : ∀ x ∈ xs, ∀ h r h' cs,
      ObsExpr W types locals (f x) h r h' cs → r = g x ∧ h' = h)
    {h h' : Heap F} {vs : List (SourceValue F)} {cs : List (Call F)}
    (d : ObsArgs W types locals (xs.map f) h vs h' cs) :
    vs = xs.map g ∧ h' = h := by
  induction xs generalizing h vs cs with
  | nil =>
    obtain ⟨rfl, rfl, rfl⟩ := d.nil_inv
    exact ⟨rfl, rfl⟩
  | cons x tl ih =>
    obtain ⟨v, vt, hm, _, _, rfl, hd, htl, -⟩ := d.cons_inv
    obtain ⟨rfl, rfl⟩ := heach x List.mem_cons_self _ _ _ _ hd
    obtain ⟨rfl, rfl⟩ := ih (fun y hy => heach y (List.mem_cons_of_mem _ hy)) htl
    exact ⟨rfl, rfl⟩

private theorem obsArray_map_inv {α : Type*} {types : Types} {locals : Environment F Nat}
    {f : α → Aiur.Generic.Expr F} {g : α → SourceValue F} (xs : List α)
    (heach : ∀ x ∈ xs, ∀ h r h' cs,
      ObsExpr W types locals (f x) h r h' cs → r = g x ∧ h' = h)
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (d : ObsExpr W types locals (.array (xs.map f)) h r h' cs) :
    r = .tuple (xs.map g) ∧ h' = h := by
  obtain ⟨vs, dargs, rfl⟩ := d.array_inv
  obtain ⟨rfl, rfl⟩ := obsArgs_map_inv xs heach dargs
  exact ⟨rfl, rfl⟩

private theorem obsArgs_append_inv {types : Types} {locals : Environment F Nat}
    {l1 l2 : List (Aiur.Generic.Expr F)} {h h' : Heap F} {vs : List (SourceValue F)}
    {cs : List (Call F)}
    (d : ObsArgs W types locals (l1 ++ l2) h vs h' cs) :
    ∃ vs1 vs2 hm c1 c2, vs = vs1 ++ vs2 ∧
      ObsArgs W types locals l1 h vs1 hm c1 ∧
      ObsArgs W types locals l2 hm vs2 h' c2 := by
  induction l1 generalizing h vs cs with
  | nil => exact ⟨[], vs, h, [], cs, rfl, .nil, d⟩
  | cons e es ih =>
    obtain ⟨v, vt, h1, c1, c2, rfl, hd, htl, -⟩ := d.cons_inv
    obtain ⟨vs1, vs2, hm, c1', c2', rfl, d1, d2⟩ := ih htl
    exact ⟨v :: vs1, vs2, hm, c1 ++ c1', c2', rfl, .cons hd d1, d2⟩

private def permuteStateIndices : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
   18, 22, 19, 26, 23, 16, 20, 29, 17, 27, 28, 21, 25, 30, 31, 24]

/-- **`Blake3::permute_state`** keeps the 16 state words and permutes the 16 message words
by BLAKE3's schedule (`Aiur.Library.Blake3.permute`). -/
theorem permute_state_spec {s m : Blake3.Pure.Block} {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (ev : ObsFn W "Blake3::permute_state" [stateV s m] h r h' cs) :
    r = stateV s (Aiur.Library.Blake3.permute m) ∧ h' = h := by
  have d0 := ObsFn.function_inv (s := IxVM_A_Refinement.Blake3World.source) IxVM_A_Refinement.Blake3World.Blake3.permute_state.lookup
    (by simp [IxVM_A_Refinement.Blake3World.Blake3.permute_state, ControlLower.hasControl]) ev
  change ObsExpr W [] [("state", stateV s m)]
    (.array (permuteStateIndices.map fun i => .index (.var "state") i)) h r h' cs at d0
  have hi32 : ∀ x ∈ permuteStateIndices, x < 32 := by decide
  obtain ⟨rfl, rfl⟩ := obsArray_map_inv permuteStateIndices
    (g := fun i =>
      if hi : i < 16 then wv s[i]
      else if hi2 : i - 16 < 16 then wv m[i - 16]
      else .tuple [])
    (fun i hi _ _ _ _ de => by
      obtain ⟨hpr, rfl⟩ := obsIdx_inv obs_find_head de
      by_cases h16 : i < 16
      · simp only [h16, ↓reduceDIte]
        exact ⟨(ok_inj ((proj_stateV_lo s m i h16).symm.trans hpr)).symm, trivial⟩
      · have hhi : i - 16 < 16 := by have := hi32 i hi; omega
        have hproj : projectValue (stateV s m : SourceValue F) i = .ok (wv m[i - 16]) := by
          have h16eq : 16 + (i - 16) = i := by omega
          simpa only [h16eq] using proj_stateV_hi s m (i - 16) hhi
        simp only [h16, ↓reduceDIte, hhi]
        exact ⟨(ok_inj (hproj.symm.trans hpr)).symm, trivial⟩) d0
  exact ⟨rfl, rfl⟩

/-- Byte `i` of a 64-bit counter. -/
def u64b (c : UInt64) (i : Nat) : UInt8 := (c.toNat / 256 ^ i).toUInt8

/-- **A 64-bit counter** (`UInt64::U64 = [U8; 8]`) as IxVM holds it. -/
def u64v (c : UInt64) : SourceValue F := .tuple (List.ofFn fun i : Fin 8 => bv (u64b c i))

theorem u64b_toNat (c : UInt64) (i : Nat) : (u64b c i).toNat = c.toNat / 256 ^ i % 256 := by
  simp [u64b, Nat.toUInt8_eq, UInt8.toNat_ofNat']

theorem lo_word (c : UInt64) :
    wordOfBytes (u64b c 0) (u64b c 1) (u64b c 2) (u64b c 3) = c.toUInt32 := by
  apply UInt32.ext
  rw [wordOfBytes_toNat, UInt64.toNat_toUInt32]
  simp only [u64b_toNat, Aiur.Library.U32.pack]
  first
  | (norm_num; omega)
  | omega
  | (simp; omega)

theorem hi_word (c : UInt64) :
    wordOfBytes (u64b c 4) (u64b c 5) (u64b c 6) (u64b c 7) = (c >>> 32).toUInt32 := by
  apply UInt32.ext
  rw [wordOfBytes_toNat, UInt64.toNat_toUInt32, UInt64.toNat_shiftRight]
  have hshift : (32 : UInt64).toNat % 64 = 32 := by decide
  rw [hshift, Nat.shiftRight_eq_div_pow]
  simp only [u64b_toNat, Aiur.Library.U32.pack]
  first
  | (norm_num; omega)
  | omega
  | (simp; omega)

theorem small_word {n : Nat} (hn : n < 256) :
    (.tuple [.field (n : F), .field 0, .field 0, .field 0] : SourceValue F) = wv n.toUInt32 := by
  have e : wordOfBytes (UInt8.ofNat n) 0 0 0 = n.toUInt32 := by
    apply UInt32.ext
    rw [wordOfBytes_toNat, toNat_ofNat_lt hn]
    simp only [Aiur.Library.U32.pack]
    first
    | (simp; omega)
    | (simp; done)
    | (rw [Nat.toUInt32_eq, UInt32.toNat_ofNat']; simp; omega)
  rw [← e, wv_wordOfBytes, w4]
  simp [bv_ofNat hn]

theorem u8_fromField_lit {x : Nat} (hx : x < 256) {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (ev : ObsFn W "UInt8::from_field" [.field (x : F)] h r h' cs) :
    r = .field (x : F) ∧ h' = h := by
  obtain ⟨rfl, rfl⟩ := obs_map_row fromField_none (fromField_row hx) ev
  exact ⟨by simp [Constant.toValue, Value.mapAddress], rfl⟩

private theorem byte0_const :
    W.constant "UInt8::BYTE_0" (Generic.Ty.field.subst []) = .ok (.literal (0 : F)) :=
  eq_of_isLiteral (by decide +kernel)

private theorem obsSmallWord_inv {locals : Environment F Nat} {vname : String} {n : Nat}
    (hn : n < 256) (hloc : locals.find? (·.1 == vname) = some (vname, .field (n : F)))
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (d : ObsExpr W [] locals
      (.call "UInt32::from_bytes" (some [])
        [.array [.call "UInt8::from_field" (some []) [.var vname],
                 .global "UInt8::BYTE_0" (some .field),
                 .global "UInt8::BYTE_0" (some .field),
                 .global "UInt8::BYTE_0" (some .field)]]) h r h' cs) :
    r = .tuple [.field (n : F), .field 0, .field 0, .field 0] ∧ h' = h := by
  obtain ⟨va, ha, _, _, darr, evfb⟩ := obsCall1_inv d
  obtain ⟨vs, dargs, rfl⟩ := darr.array_inv
  obtain ⟨u0, us0, m0, _, _, rfl, d0, a1, -⟩ := dargs.cons_inv
  obtain ⟨u1, us1, m1, _, _, rfl, d1, a2, -⟩ := a1.cons_inv
  obtain ⟨u2, us2, m2, _, _, rfl, d2, a3, -⟩ := a2.cons_inv
  obtain ⟨u3, us3, m3, _, _, rfl, d3, a4, -⟩ := a3.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := a4.nil_inv
  obtain ⟨v0, m0a, _, _, dv0, evff⟩ := obsCall1_inv d0
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv hloc dv0
  obtain ⟨rfl, rfl⟩ := u8_fromField_lit hn evff
  obtain ⟨rfl, rfl, rfl⟩ := d1.global_literal_inv byte0_const
  obtain ⟨rfl, rfl, rfl⟩ := d2.global_literal_inv byte0_const
  obtain ⟨rfl, rfl, rfl⟩ := d3.global_literal_inv byte0_const
  exact u32_fromBytes evfb

private def finalizeOutputsExpr : Nat → Aiur.Generic.Expr F
  | 0 => .array ((List.range 8).map fun i => .var s!"output{i}")
  | k + 1 =>
    let idx := 8 - (k + 1)
    .letValue (.bind s!"output{idx}")
      (.call "UInt32::xor" (some []) [.index (.var "s7") idx, .index (.var "s7") (idx + 8)])
      (finalizeOutputsExpr k)

private def blake3CompressExpr : Aiur.Generic.Expr F :=
  .letValue (.bind "IV") (.call "Blake3::iv" (some []) []) <|
  .letValue (.bind "IV0") (.index (.var "IV") 0) <|
  .letValue (.bind "IV1") (.index (.var "IV") 1) <|
  .letValue (.bind "IV2") (.index (.var "IV") 2) <|
  .letValue (.bind "IV3") (.index (.var "IV") 3) <|
  .letValue (.bind "counter_low")
    (.call "UInt32::from_bytes" (some []) [.slice (.var "counter") 0 (some 4)]) <|
  .letValue (.bind "counter_high")
    (.call "UInt32::from_bytes" (some []) [.slice (.var "counter") 4 (some 8)]) <|
  .letValue (.bind "block_len_u32")
    (.call "UInt32::from_bytes" (some [])
      [.array [.call "UInt8::from_field" (some []) [.var "block_len"],
               .global "UInt8::BYTE_0" (some .field),
               .global "UInt8::BYTE_0" (some .field),
               .global "UInt8::BYTE_0" (some .field)]]) <|
  .letValue (.bind "flags_u32")
    (.call "UInt32::from_bytes" (some [])
      [.array [.call "UInt8::from_field" (some []) [.var "flags"],
               .global "UInt8::BYTE_0" (some .field),
               .global "UInt8::BYTE_0" (some .field),
               .global "UInt8::BYTE_0" (some .field)]]) <|
  .letValue (.bind "s0")
    (.builtin (.ascribe (.array (.array .field 4) 32))
      [.array
        ((List.range 8).map (fun i => .index (.var "chaining_value") i) ++
         [.var "IV0", .var "IV1", .var "IV2", .var "IV3",
          .var "counter_low", .var "counter_high", .var "block_len_u32", .var "flags_u32"] ++
         (List.range 16).map (fun i => .index (.var "block_words") i))]) <|
  .letValue (.bind "s1")
    (.call "Blake3::permute_state" (some []) [.call "Blake3::compress_inner_j" (some []) [.var "s0"]]) <|
  .letValue (.bind "s2")
    (.call "Blake3::permute_state" (some []) [.call "Blake3::compress_inner_j" (some []) [.var "s1"]]) <|
  .letValue (.bind "s3")
    (.call "Blake3::permute_state" (some []) [.call "Blake3::compress_inner_j" (some []) [.var "s2"]]) <|
  .letValue (.bind "s4")
    (.call "Blake3::permute_state" (some []) [.call "Blake3::compress_inner_j" (some []) [.var "s3"]]) <|
  .letValue (.bind "s5")
    (.call "Blake3::permute_state" (some []) [.call "Blake3::compress_inner_j" (some []) [.var "s4"]]) <|
  .letValue (.bind "s6")
    (.call "Blake3::permute_state" (some []) [.call "Blake3::compress_inner_j" (some []) [.var "s5"]]) <|
  .letValue (.bind "s7")
    (.call "Blake3::compress_inner_j" (some []) [.var "s6"]) <|
  finalizeOutputsExpr 8

private theorem obsRoundPermuteStep_inv {locals : Environment F Nat}
    {prev next : String} {s m : Blake3.Pure.Block} {rest : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (hp : locals.find? (·.1 == prev) = some (prev, stateV s m))
    (ev : ObsExpr W [] locals
      (.letValue (.bind next)
        (.call "Blake3::permute_state" (some [])
          [.call "Blake3::compress_inner_j" (some []) [.var prev]])
        rest) h r h' cs) :
    ∃ c', ObsExpr W []
      ((next, stateV (Aiur.Library.Blake3.compressInnerJ s m) (Aiur.Library.Blake3.permute m)) :: locals)
      rest h r h' c' := by
  obtain ⟨vnext, h1, _, c2, dp, dr⟩ := obsLetBind_inv ev
  obtain ⟨vcij, h2, _, _, dcij, evp⟩ := obsCall1_inv dp
  obtain ⟨vst, h3, _, _, dvst, evcij⟩ := obsCall1_inv dcij
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv hp dvst
  obtain ⟨rfl, rfl⟩ := cij_spec evcij
  obtain ⟨rfl, rfl⟩ := permute_state_spec evp
  exact ⟨c2, dr⟩

private theorem output_ne_s7 (n : Nat) (hn : n < 8) : (s!"output{n}" == "s7") = false := by
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem output_ne_output {m n : Nat} (hm : m < 8) (hn : n < 8) (hne : m ≠ n) :
    (s!"output{m}" == s!"output{n}") = false := by
  rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  first | exact absurd rfl hne | decide

private theorem obsFinalizeOutputs_inv {s7 m : Blake3.Pure.Block} :
    ∀ (k : Nat) (hk : k ≤ 8) {locals : Environment F Nat} {h h' : Heap F}
      {r : SourceValue F} {cs : List (Call F)},
      locals.find? (·.1 == "s7") = some ("s7", stateV s7 m) →
      (∀ i (hi : i < 8 - k), locals.find? (·.1 == s!"output{i}") =
        some (s!"output{i}", wv (s7[i]'(by omega) ^^^ s7[i + 8]'(by omega)))) →
      ObsExpr W [] locals (finalizeOutputsExpr k) h r h' cs →
      r = vecV (Aiur.Library.Blake3.finalizeState s7) ∧ h' = h
  | 0, _, locals, h, h', r, cs, _, houts, ev => by
    simp only [finalizeOutputsExpr] at ev
    obtain ⟨rfl, rfl⟩ := obsArray_map_inv (List.range 8)
      (g := fun i => if hi : i < 8 then wv (s7[i]'(by omega) ^^^ s7[i + 8]'(by omega)) else .tuple [])
      (fun i hi _ _ _ _ de => by
        have hlt : i < 8 := List.mem_range.mp hi
        simp only [hlt, ↓reduceDIte]
        obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (houts i (by omega)) de
        exact ⟨rfl, rfl⟩) ev
    refine ⟨?_, rfl⟩
    simp only [vecV, Aiur.Library.Blake3.finalizeState]
    congr 1
  | k + 1, hk, locals, h, h', r, cs, hs7, houts, ev => by
    simp only [finalizeOutputsExpr] at ev
    set idx := 8 - (k + 1)
    obtain ⟨vo, h1, _, _, dc, db⟩ := obsLetBind_inv ev
    obtain ⟨va, vb, h1a, h1b, _, _, _, da, db', evx⟩ := obsCall2_inv dc
    obtain ⟨pra, rfl⟩ := obsIdx_inv hs7 da
    obtain rfl := ok_inj ((proj_stateV_lo s7 m idx (by omega)).symm.trans pra)
    obtain ⟨prb, rfl⟩ := obsIdx_inv hs7 db'
    obtain rfl := ok_inj ((proj_stateV_lo s7 m (idx + 8) (by omega)).symm.trans prb)
    obtain ⟨rfl, rfl⟩ := u32_xor evx
    have hs7' : ((s!"output{idx}", wv (s7[idx]'(by omega) ^^^ s7[idx + 8]'(by omega))) :: locals).find?
        (·.1 == "s7") = some ("s7", stateV s7 m) :=
      obs_find_tail (output_ne_s7 idx (by omega)) hs7
    have houts' : ∀ i (hi : i < 8 - k),
        ((s!"output{idx}", wv (s7[idx]'(by omega) ^^^ s7[idx + 8]'(by omega))) :: locals).find?
          (·.1 == s!"output{i}") =
          some (s!"output{i}", wv (s7[i]'(by omega) ^^^ s7[i + 8]'(by omega))) := by
      intro i hi
      by_cases heq : i = idx
      · subst heq; exact obs_find_head
      · exact obs_find_tail (output_ne_output (by omega) (by omega) (Ne.symm heq)) (houts i (by omega))
    exact obsFinalizeOutputs_inv k (by omega) hs7' houts' db

/-- **`Blake3::compress`** initializes the 16-word state from its inputs, runs all seven
BLAKE3 rounds in one branchless row, and finalizes the 8 output words. -/
theorem compress_spec {cv : Blake3.Pure.CV} {m : Blake3.Pure.Block} {c : UInt64}
    {len fl : Nat} (hlen : len < 256) (hfl : fl < 256) {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (ev : ObsFn W "Blake3::compress" [vecV cv, vecV m, u64v c, .field (len : F), .field (fl : F)]
      h r h' cs) :
    r = vecV (Blake3.Pure.compress cv m c len.toUInt32 fl.toUInt32) ∧ h' = h := by
  have d0 := ObsFn.function_inv (s := IxVM_A_Refinement.Blake3World.source) IxVM_A_Refinement.Blake3World.Blake3.compress.lookup
    (by simp [IxVM_A_Refinement.Blake3World.Blake3.compress, ControlLower.hasControl]) ev
  change ObsExpr W []
    [("chaining_value", vecV cv), ("block_words", vecV m), ("counter", u64v c),
     ("block_len", .field (len : F)), ("flags", .field (fl : F))]
    blake3CompressExpr h r h' cs at d0
  unfold blake3CompressExpr at d0
  obtain ⟨vIV, h1, _, _, dIV, d1⟩ := obsLetBind_inv d0
  obtain ⟨_, evIV⟩ := obsCall0_inv dIV
  obtain ⟨rfl, rfl⟩ := iv_src evIV
  obtain ⟨vIV0, h2, _, _, dIV0, d2⟩ := obsLetBind_inv d1
  obtain ⟨pr0, rfl⟩ := obsIdx_inv (by find_loc) dIV0
  obtain rfl := ok_inj ((proj_vecV Blake3.Pure.iv 0 (by decide)).symm.trans pr0)
  obtain ⟨vIV1, h3, _, _, dIV1, d3⟩ := obsLetBind_inv d2
  obtain ⟨pr1, rfl⟩ := obsIdx_inv (by find_loc) dIV1
  obtain rfl := ok_inj ((proj_vecV Blake3.Pure.iv 1 (by decide)).symm.trans pr1)
  obtain ⟨vIV2, h4, _, _, dIV2, d4⟩ := obsLetBind_inv d3
  obtain ⟨pr2, rfl⟩ := obsIdx_inv (by find_loc) dIV2
  obtain rfl := ok_inj ((proj_vecV Blake3.Pure.iv 2 (by decide)).symm.trans pr2)
  obtain ⟨vIV3, h5, _, _, dIV3, d5⟩ := obsLetBind_inv d4
  obtain ⟨pr3, rfl⟩ := obsIdx_inv (by find_loc) dIV3
  obtain rfl := ok_inj ((proj_vecV Blake3.Pure.iv 3 (by decide)).symm.trans pr3)
  obtain ⟨vclo, h6, _, _, dclo, d6⟩ := obsLetBind_inv d5
  obtain ⟨vsl0, h6a, _, _, dsl0, evclo⟩ := obsCall1_inv dclo
  obtain ⟨vc0, dvc0, hsl0⟩ := dsl0.slice_inv
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) dvc0
  obtain rfl := ok_inj ((show sliceValue (u64v c : SourceValue F) 0 (some 4) =
    .ok (w4 (u64b c 0) (u64b c 1) (u64b c 2) (u64b c 3)) from rfl).symm.trans hsl0)
  obtain ⟨rfl, rfl⟩ := u32_fromBytes evclo
  obtain ⟨vchi, h7, _, _, dchi, d7⟩ := obsLetBind_inv d6
  obtain ⟨vsl1, h7a, _, _, dsl1, evchi⟩ := obsCall1_inv dchi
  obtain ⟨vc1, dvc1, hsl1⟩ := dsl1.slice_inv
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) dvc1
  obtain rfl := ok_inj ((show sliceValue (u64v c : SourceValue F) 4 (some 8) =
    .ok (w4 (u64b c 4) (u64b c 5) (u64b c 6) (u64b c 7)) from rfl).symm.trans hsl1)
  obtain ⟨rfl, rfl⟩ := u32_fromBytes evchi
  obtain ⟨vlen, h8, _, _, dlen, d8⟩ := obsLetBind_inv d7
  obtain ⟨rfl, rfl⟩ := obsSmallWord_inv hlen (by find_loc) dlen
  obtain ⟨vfl, h9, _, _, dfl, d9⟩ := obsLetBind_inv d8
  obtain ⟨rfl, rfl⟩ := obsSmallWord_inv hfl (by find_loc) dfl
  obtain ⟨vs0, h10, _, _, ds0, d10⟩ := obsLetBind_inv d9
  obtain ⟨vasc, dasc_args, hap_asc⟩ := ds0.builtin_inv
  obtain ⟨varr, vasc', hasc, _, _, rfl, darr, dasc_nil, -⟩ := dasc_args.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := dasc_nil.nil_inv
  obtain rfl := Builtin.ascribe_inv hap_asc
  obtain ⟨vs_all, dargs_all, rfl⟩ := darr.array_inv
  obtain ⟨vs_lo, vs_hi, h_lo, _, _, rfl, dlo, dhi⟩ := obsArgs_append_inv dargs_all
  obtain ⟨vs_cv, vs_mid, h_cv, _, _, rfl, dcv, dmid⟩ := obsArgs_append_inv dlo
  obtain ⟨rfl, rfl⟩ := obsArgs_map_inv (List.range 8)
    (g := fun i => if hi : i < 8 then wv cv[i] else .field 0)
    (fun i hi _ _ _ _ di => by
      have hlt : i < 8 := List.mem_range.mp hi
      obtain ⟨hpr, rfl⟩ := obsIdx_inv (by find_loc) di
      simp only [hlt, ↓reduceDIte]
      exact ⟨(ok_inj ((proj_vecV cv i hlt).symm.trans hpr)).symm, trivial⟩) dcv
  obtain ⟨v_iv0, _, hm0, _, _, rfl, div0, dm1, -⟩ := dmid.cons_inv
  obtain ⟨v_iv1, _, hm1, _, _, rfl, div1, dm2, -⟩ := dm1.cons_inv
  obtain ⟨v_iv2, _, hm2, _, _, rfl, div2, dm3, -⟩ := dm2.cons_inv
  obtain ⟨v_iv3, _, hm3, _, _, rfl, div3, dm4, -⟩ := dm3.cons_inv
  obtain ⟨v_clo, _, hm4, _, _, rfl, dclo', dm5, -⟩ := dm4.cons_inv
  obtain ⟨v_chi, _, hm5, _, _, rfl, dchi', dm6, -⟩ := dm5.cons_inv
  obtain ⟨v_len, _, hm6, _, _, rfl, dlen', dm7, -⟩ := dm6.cons_inv
  obtain ⟨v_fl, _, hm7, _, _, rfl, dfl', dm8, -⟩ := dm7.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := dm8.nil_inv
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) div0
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) div1
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) div2
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) div3
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) dclo'
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) dchi'
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) dlen'
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) dfl'
  obtain ⟨rfl, rfl⟩ := obsArgs_map_inv (List.range 16)
    (g := fun i => if hi : i < 16 then wv m[i] else .field 0)
    (fun i hi _ _ _ _ di => by
      have hlt : i < 16 := List.mem_range.mp hi
      obtain ⟨hpr, rfl⟩ := obsIdx_inv (by find_loc) di
      simp only [hlt, ↓reduceDIte]
      exact ⟨(ok_inj ((proj_vecV m i hlt).symm.trans hpr)).symm, trivial⟩) dhi
  have hst : (Value.tuple (
      ((List.range 8).map fun i => if hi : i < 8 then wv cv[i] else (.field 0 : SourceValue F)) ++
      [wv Blake3.Pure.iv[0], wv Blake3.Pure.iv[1], wv Blake3.Pure.iv[2], wv Blake3.Pure.iv[3],
       w4 (u64b c 0) (u64b c 1) (u64b c 2) (u64b c 3), w4 (u64b c 4) (u64b c 5) (u64b c 6) (u64b c 7),
       .tuple [.field (len : F), .field 0, .field 0, .field 0],
       .tuple [.field (fl : F), .field 0, .field 0, .field 0]] ++
      ((List.range 16).map fun i => if hi : i < 16 then wv m[i] else (.field 0 : SourceValue F))) :
      SourceValue F) =
      stateV (Blake3.Pure.initialWords cv c len.toUInt32 fl.toUInt32) m := by
    rw [small_word hlen, small_word hfl, ← wv_wordOfBytes (u64b c 0), lo_word,
      ← wv_wordOfBytes (u64b c 4), hi_word]
    simp only [stateV]
    congr 1
  rw [hst] at d10
  obtain ⟨_, d11⟩ := obsRoundPermuteStep_inv obs_find_head d10
  obtain ⟨_, d12⟩ := obsRoundPermuteStep_inv obs_find_head d11
  obtain ⟨_, d13⟩ := obsRoundPermuteStep_inv obs_find_head d12
  obtain ⟨_, d14⟩ := obsRoundPermuteStep_inv obs_find_head d13
  obtain ⟨_, d15⟩ := obsRoundPermuteStep_inv obs_find_head d14
  obtain ⟨_, d16⟩ := obsRoundPermuteStep_inv obs_find_head d15
  obtain ⟨vs7, h17, _, _, dcij7, d17⟩ := obsLetBind_inv d16
  obtain ⟨vs6, h17a, _, _, dvs6, evcij7⟩ := obsCall1_inv dcij7
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv obs_find_head dvs6
  obtain ⟨rfl, rfl⟩ := cij_spec evcij7
  obtain ⟨hr, hh⟩ := obsFinalizeOutputs_inv 8 (by decide) obs_find_head (fun _ hi => by omega) d17
  exact ⟨hr.trans (congrArg vecV (Aiur.Library.Blake3.compress_spec cv m c len.toUInt32 fl.toUInt32)), hh⟩

/-- **`Blake3::compress_init`** is `Blake3.Pure.compress` of its chaining value, block,
counter, block length and flags (the last two checked bytes). -/
theorem compress_init_spec {cv : Blake3.Pure.CV} {m : Blake3.Pure.Block} {c : UInt64}
    {len fl : Nat} (hlen : len < 256) (hfl : fl < 256) {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (ev : ObsFn W "Blake3::compress_init" [vecV cv, vecV m, u64v c, .field (len : F), .field (fl : F)]
      h r h' cs) :
    r = vecV (Blake3.Pure.compress cv m c len.toUInt32 fl.toUInt32) ∧ h' = h := by
  have d0 := ObsFn.function_inv (s := IxVM_A_Refinement.Blake3World.source) IxVM_A_Refinement.Blake3World.Blake3.compress_init.lookup
    (by simp [IxVM_A_Refinement.Blake3World.Blake3.compress_init, ControlLower.hasControl]) ev
  change ObsExpr W []
    [("chaining_value", vecV cv), ("block_words", vecV m), ("counter", u64v c),
     ("block_len", .field (len : F)), ("flags", .field (fl : F))]
    (.call "Blake3::compress" (some [])
      [.var "chaining_value", .var "block_words", .var "counter", .var "block_len", .var "flags"])
    h r h' cs at d0
  obtain ⟨v0, v1, v2, v3, v4, _, _, _, _, _, _, _, _, _, _, _, e0, e1, e2, e3, e4, evc⟩ :=
    obsCall5_inv d0
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) e0
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) e1
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) e2
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) e3
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) e4
  exact compress_spec hlen hfl evc

end IxVM.Refinement.Ingress

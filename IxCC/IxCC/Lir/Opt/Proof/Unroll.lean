import IxCC.Lir.Opt.Unroll
import IxCC.Lir.Proof.Opt.Potential
import IxCC.Lir.Proof.Opt.Inline
import IxCC.Lir.Proof.Steps
import IxCC.Lir.Proof.Eval
import IxCC.Src.Proof.NatMap
import IxCC.Sem.Forward
import IxCC.Sem.Simulation

/-!
# Direct soundness proof for general 4× straight-line array-loop strip-mining (`Lir.Opt.Unroll`)

Proves:
- `stripMine4LoopSite_sim : Sem.Sim Eq (fun k => 4 * k + 3)` directly via `PotentialForward`,
- `stripMine4LoopSiteChecked_wellFormed` and `stripMine4LoopSiteChecked_sim`,
- `stripMine4Program_wellFormed` and `stripMine4Program_sim`.
-/

set_option autoImplicit false

namespace IxCC.Lir.Opt

open IxCC.Lir (VReg Label FunId Width Ext Base Addr Arg Cond BinOp Ovf LimbOp
  Rhs Stmt Edge Term Block Func Program Word Env Frame State Step semStep
  semStep_next semStep_fail semStep_trap semStep_done evalArgs bindParams enter
  takeEdge step step_stmt step_call step_term step_jump step_br step_brOvf
  step_ret_done step_ret_caller step_tail step_fail step_trap star_of_step
  eval eval_mono runs_eval env_insert_self env_insert_ne env_insert_get env_empty)

/-! ## Part 1: `NatSet`, `List`, `vregsNoDup`, and `listIndexOf` helpers -/

private theorem sm_natSet_contains_leaf (k : Nat) :
    (Src.NatMap.leaf : Src.NatSet).contains k = false := rfl

private theorem sm_natSet_contains_insert (s : Src.NatSet) (k k' : Nat) :
    (s.insert k).contains k' = (k' == k || s.contains k') := by
  simp only [Src.NatSet.insert, Src.NatMap.contains, Src.NatMap.get?_insert]
  by_cases h : k' = k
  · subst h; simp
  · have hne : (k' == k) = false := beq_false_of_ne h
    simp [h, hne]

private theorem sm_natSet_contains_foldl_insert :
    ∀ (xs : List Nat) (s : Src.NatSet) (k : Nat),
      (xs.foldl (fun a x => a.insert x) s).contains k = true ↔ k ∈ xs ∨ s.contains k = true
  | [], s, k => by simp
  | x :: rest, s, k => by
      simp only [List.foldl_cons, List.mem_cons]
      rw [sm_natSet_contains_foldl_insert rest (s.insert x) k, sm_natSet_contains_insert]
      simp only [Bool.or_eq_true, beq_iff_eq]
      constructor
      · rintro (hr | (rfl | hs))
        · exact .inl (.inr hr)
        · exact .inl (.inl rfl)
        · exact .inr hs
      · rintro ((rfl | hr) | hs)
        · exact .inr (.inl rfl)
        · exact .inl hr
        · exact .inr (.inr hs)

private theorem sm_natSet_ofList_contains (xs : List Nat) (k : Nat) :
    (Src.NatSet.ofList xs).contains k = true ↔ k ∈ xs := by
  have hfold : ∀ (ys : List Nat) (m : Src.NatSet),
      ((ys.map (·, ())).foldl (fun m (p : Nat × Unit) => Src.NatMap.insert m p.1 p.2) m).contains k = true ↔
        k ∈ ys ∨ m.contains k = true := by
    intro ys
    induction ys with
    | nil => intro m; simp
    | cons y rest ih =>
        intro m
        simp only [List.map_cons, List.foldl_cons, List.mem_cons]
        rw [ih (Src.NatMap.insert m y ())]
        have hi : (Src.NatMap.insert m y ()).contains k = (k == y || m.contains k) :=
          sm_natSet_contains_insert m y k
        rw [hi]; simp only [Bool.or_eq_true, beq_iff_eq]
        constructor
        · rintro (hr | (rfl | hm))
          · exact .inl (.inr hr)
          · exact .inl (.inl rfl)
          · exact .inr hm
        · rintro ((rfl | hr) | hm)
          · exact .inr (.inl rfl)
          · exact .inl hr
          · exact .inr (.inr hm)
  simpa [Src.NatSet.ofList, Src.NatMap.ofList, sm_natSet_contains_leaf] using hfold xs .leaf

private theorem sm_natSet_ofList_contains_false (xs : List Nat) (k : Nat) :
    (Src.NatSet.ofList xs).contains k = false ↔ k ∉ xs := by
  cases h : (Src.NatSet.ofList xs).contains k
  · constructor
    · intro _ hmem; have := (sm_natSet_ofList_contains xs k).2 hmem; rw [h] at this; cases this
    · intro _; rfl
  · constructor
    · intro hf; cases hf
    · intro hnm; exact absurd ((sm_natSet_ofList_contains xs k).1 h) hnm

private theorem sm_collectBodyDefs_contains (blk : Block) (x : VReg) :
    (collectBodyDefs blk).contains x = true ↔ ∃ s ∈ blk.body.toList, x ∈ s.defs := by
  have hgo : ∀ (ss : List Stmt) (acc : Src.NatSet),
      (ss.foldl (fun s st => st.defs.foldl (fun a y => a.insert y) s) acc).contains x = true ↔
        (∃ s ∈ ss, x ∈ s.defs) ∨ acc.contains x = true := by
    intro ss
    induction ss with
    | nil => intro acc; simp
    | cons s rest ih =>
        intro acc
        simp only [List.foldl_cons]
        rw [ih, sm_natSet_contains_foldl_insert]
        constructor
        · rintro (⟨s', hs', hx⟩ | hx | hacc)
          · exact .inl ⟨s', List.mem_cons_of_mem _ hs', hx⟩
          · exact .inl ⟨s, List.mem_cons_self, hx⟩
          · exact .inr hacc
        · rintro (⟨s', hs', hx⟩ | hacc)
          · rcases List.mem_cons.1 hs' with rfl | hrest
            · exact .inr (.inl hx)
            · exact .inl ⟨s', hrest, hx⟩
          · exact .inr (.inr hacc)
  simpa [collectBodyDefs, sm_natSet_contains_leaf] using hgo blk.body.toList .leaf

private theorem list_contains_eq_false {xs : List Nat} {x : Nat} (h : xs.contains x = false) :
    x ∉ xs := by
  intro hm
  have hc : xs.contains x = true := List.contains_iff_mem.2 hm
  rw [h] at hc; cases hc

private theorem list_contains_of_not_mem {xs : List Nat} {x : Nat} (h : x ∉ xs) :
    xs.contains x = false := by
  cases hc : xs.contains x
  · rfl
  · exact absurd (List.contains_iff_mem.1 hc) h

private theorem vregsNoDup_not_mem {x : VReg} {xs : List VReg}
    (h : vregsNoDup (x :: xs) = true) : x ∉ xs ∧ vregsNoDup xs = true := by
  simp only [vregsNoDup, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨list_contains_eq_false h.1, h.2⟩

private theorem listIndexOf_go_getElem? :
    ∀ (xs : List Nat) (x idx k : Nat),
      listIndexOf.go x idx xs = some k → idx ≤ k ∧ xs[k - idx]? = some x
  | [], _, _, _, h => by simp [listIndexOf.go] at h
  | y :: rest, x, idx, k, h => by
      simp only [listIndexOf.go] at h
      split at h
      · rename_i heq
        simp only [beq_iff_eq] at heq
        simp only [Option.some.injEq] at h
        subst heq; subst h
        exact ⟨Nat.le_refl _, by simp⟩
      · obtain ⟨hle, hget⟩ := listIndexOf_go_getElem? rest x (idx + 1) k h
        have hlt : idx < k := Nat.lt_of_lt_of_le (Nat.lt_succ_self idx) hle
        have hsub : k - idx = (k - (idx + 1)) + 1 := by omega
        rw [hsub]; exact ⟨Nat.le_of_lt hlt, hget⟩

private theorem listIndexOf_getElem? {xs : List Nat} {x k : Nat}
    (h : listIndexOf xs x = some k) : xs[k]? = some x := by
  simpa [listIndexOf] using (listIndexOf_go_getElem? xs x 0 k h).2

private theorem listIndexOf_go_of_nodup :
    ∀ (xs : List Nat) (x idx k : Nat),
      vregsNoDup xs = true → xs[k]? = some x → listIndexOf.go x idx xs = some (idx + k)
  | [], _, _, _, _, h => by simp at h
  | y :: rest, x, idx, 0, _, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h; simp [listIndexOf.go]
  | y :: rest, x, idx, k + 1, hnd, h => by
      obtain ⟨hnm, hnd'⟩ := vregsNoDup_not_mem hnd
      simp only [List.getElem?_cons_succ] at h
      have hne : y ≠ x := fun heq => hnm (heq ▸ List.mem_of_getElem? h)
      have hbeq : (y == x) = false := beq_false_of_ne hne
      simp only [listIndexOf.go, hbeq, Bool.false_eq_true, ↓reduceIte]
      rw [listIndexOf_go_of_nodup rest x (idx + 1) k hnd' h]
      congr 1; omega

private theorem listIndexOf_of_vregsNoDup {xs : List Nat} {x k : Nat}
    (hnd : vregsNoDup xs = true) (h : xs[k]? = some x) : listIndexOf xs x = some k := by
  simpa [listIndexOf] using listIndexOf_go_of_nodup xs x 0 k hnd h

private theorem listIndexOf_go_none :
    ∀ (xs : List Nat) (x idx : Nat), x ∉ xs → listIndexOf.go x idx xs = none
  | [], _, _, _ => rfl
  | y :: rest, x, idx, hnm => by
      have hne : y ≠ x := fun h => hnm (by simp [h])
      have hnm' : x ∉ rest := fun h => hnm (List.mem_cons_of_mem _ h)
      simp [listIndexOf.go, beq_false_of_ne hne, listIndexOf_go_none rest x (idx + 1) hnm']

private theorem listIndexOf_none {xs : List Nat} {x : Nat} (hnm : x ∉ xs) :
    listIndexOf xs x = none :=
  listIndexOf_go_none xs x 0 hnm

private theorem listIndexOf_mem {xs : List Nat} {x k : Nat}
    (h : listIndexOf xs x = some k) : x ∈ xs :=
  List.mem_of_getElem? (listIndexOf_getElem? h)

private theorem bindParams_of_len :
    ∀ {ps : List VReg} {vs : List Word} (ρ : Env),
      ps.length = vs.length → ∃ ρ', bindParams ρ ps vs = some ρ'
  | [], [], ρ, _ => ⟨ρ, rfl⟩
  | p :: ps, v :: vs, ρ, h => bindParams_of_len (ρ.insert p v) (by simpa using h)
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h

private theorem bindParams_get_of_not_mem :
    ∀ {ps : List VReg} {vs : List Word} {ρ ρ' : Env} {r : VReg},
      bindParams ρ ps vs = some ρ' → r ∉ ps → ρ'[r]? = ρ[r]?
  | [], [], _, _, _, h, _ => by cases h; rfl
  | p :: ps, v :: vs, ρ, ρ', r, h, hnm => by
      have hne : p ≠ r := fun heq => hnm (by simp [heq])
      have hnm' : r ∉ ps := fun hm => hnm (List.mem_cons_of_mem _ hm)
      rw [bindParams_get_of_not_mem (ρ := ρ.insert p v) h hnm', env_insert_ne _ _ hne]
  | [], _ :: _, _, _, _, h, _ => by cases h
  | _ :: _, [], _, _, _, h, _ => by cases h

private theorem bindParams_get_of_nodup :
    ∀ {ps : List VReg} {vs : List Word} {ρ ρ' : Env} {k : Nat} {pk : VReg} {vk : Word},
      vregsNoDup ps = true → bindParams ρ ps vs = some ρ' →
      ps[k]? = some pk → vs[k]? = some vk → ρ'[pk]? = some vk
  | [], [], _, _, _, _, _, _, _, hp, _ => by simp at hp
  | p :: ps, v :: vs, ρ, ρ', 0, pk, vk, hnd, h, hp, hv => by
      obtain ⟨hnm, _⟩ := vregsNoDup_not_mem hnd
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hp hv
      subst hp; subst hv
      rw [bindParams_get_of_not_mem (ρ := ρ.insert p v) h hnm, env_insert_self]
  | p :: ps, v :: vs, ρ, ρ', k + 1, pk, vk, hnd, h, hp, hv => by
      obtain ⟨_, hnd'⟩ := vregsNoDup_not_mem hnd
      exact bindParams_get_of_nodup (ρ := ρ.insert p v) hnd' h (by simpa using hp) (by simpa using hv)
  | [], _ :: _, _, _, _, _, _, _, h, _, _ => by cases h
  | _ :: _, [], _, _, _, _, _, _, h, _, _ => by cases h

private theorem range_map_shift (off start m : Nat) :
    (List.range (m + 1)).map (fun k => off + 1 + (start + k)) =
      (off + 1 + start) :: (List.range m).map (fun k => off + 1 + ((start + 1) + k)) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  have h1 : off + 1 + (start + 0) = off + 1 + start := by omega
  have h2 : List.map ((fun k => off + 1 + (start + k)) ∘ fun x => x + 1) (List.range m) =
      List.map (fun k => off + 1 + (start + 1 + k)) (List.range m) := by
    apply List.map_congr_left
    intro k _; dsimp only [Function.comp]; omega
  rw [h1, h2]

private theorem bindParams_ps4_nodup (off n : Nat) :
    vregsNoDup ((List.range n).map (smParamReg off)) = true := by
  have hgo : ∀ (start len : Nat),
      vregsNoDup ((List.range len).map fun k => off + 1 + (start + k)) = true := by
    intro start len
    induction len generalizing start with
    | zero => rfl
    | succ m ih =>
        rw [range_map_shift]
        simp only [vregsNoDup, Bool.and_eq_true, Bool.not_eq_true']
        refine ⟨list_contains_of_not_mem ?_, ih (start + 1)⟩
        intro hmem
        rcases List.mem_map.1 hmem with ⟨k, _, hk⟩
        omega
  have h0 : (List.range n).map (smParamReg off) =
      (List.range n).map (fun k => off + 1 + (0 + k)) := by
    apply List.map_congr_left; intro k _; simp [smParamReg]
  rw [h0]; exact hgo 0 n

private theorem evalArgs_ps4 {off n : Nat} {ρ : Env} {vs : List Word}
    (hlen : vs.length = n)
    (hget : ∀ k, k < n → ρ[smParamReg off k]? = vs[k]?) :
    evalArgs ρ (((List.range n).map (smParamReg off)).map Arg.v) = some vs := by
  have hgo : ∀ (start len : Nat) (ws : List Word),
      ws.length = len →
      (∀ k, k < len → ρ[off + 1 + (start + k)]? = ws[k]?) →
      evalArgs ρ (((List.range len).map fun k => off + 1 + (start + k)).map Arg.v) = some ws := by
    intro start len
    induction len generalizing start with
    | zero =>
        intro ws hlen' _
        cases ws with
        | nil => rfl
        | cons _ _ => simp at hlen'
    | succ m ih =>
        intro ws hlen' hg
        cases ws with
        | nil => simp at hlen'
        | cons w rest =>
            rw [range_map_shift, List.map_cons]
            have h0 : ρ[off + 1 + start]? = some w := by
              simpa using hg 0 (Nat.zero_lt_succ m)
            have hrest := ih (start + 1) rest (by simpa using hlen') fun k hk => by
              have := hg (k + 1) (Nat.succ_lt_succ hk)
              simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
            simp only [evalArgs, List.mapM_cons, Arg.eval, h0]
            rw [show List.mapM (Arg.eval ρ) (((List.range m).map fun k => off + 1 + (start + 1 + k)).map Arg.v) = some rest from hrest]
            rfl
  have h0 : (List.range n).map (smParamReg off) =
      (List.range n).map (fun k => off + 1 + (0 + k)) := by
    apply List.map_congr_left; intro k _; simp [smParamReg]
  rw [h0]
  exact hgo 0 n vs hlen fun k hk => by simpa [smParamReg] using hget k hk

private theorem evalArgs_eq_of_agree {ρ₁ ρ₂ : Env} {as : List Arg}
    (hag : ∀ x ∈ as.flatMap Arg.uses, ρ₂[x]? = ρ₁[x]?) :
    evalArgs ρ₂ as = evalArgs ρ₁ as := by
  induction as with
  | nil => rfl
  | cons a rest ih =>
      have ha : a.eval ρ₂ = a.eval ρ₁ := by
        cases a with
        | imm _ => rfl
        | v x => exact hag x (by simp [Arg.uses, Arg.vreg?])
      have hrest : evalArgs ρ₂ rest = evalArgs ρ₁ rest :=
        ih fun x hx => hag x (by simp [hx])
      unfold evalArgs at hrest ⊢
      simp only [List.mapM_cons, ha]
      cases a.eval ρ₁ with
      | none => rfl
      | some v => simp only [bind, Option.bind_some, hrest]

private theorem evalArgs_getElem? {ρ : Env} {as : List Arg} {vs : List Word}
    (h : evalArgs ρ as = some vs) {k : Nat} {a : Arg} (ha : as[k]? = some a) :
    ∃ v, vs[k]? = some v ∧ a.eval ρ = some v := by
  induction as generalizing vs k with
  | nil => simp at ha
  | cons a0 rest ih =>
      simp only [evalArgs, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
        pure, Option.some.injEq] at h
      obtain ⟨v0, hv0, vs', hvs', rfl⟩ := h
      cases k with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
          subst ha; exact ⟨v0, rfl, hv0⟩
      | succ k' =>
          exact ih hvs' (by simpa using ha)

/-! ## Part 2: `dispWord`, `UInt64`, `IvExpr`, and `classifyIvRhs` arithmetic soundness -/

private theorem dispWord_add (a b : Int) :
    Lir.dispWord (a + b) = Lir.dispWord a + Lir.dispWord b := by
  simp only [Lir.dispWord]
  apply UInt64.eq_of_toBitVec_eq
  simp [BitVec.ofInt_add]

private theorem dispWord_sub (a b : Int) :
    Lir.dispWord (a - b) = Lir.dispWord a - Lir.dispWord b := by
  simp only [Lir.dispWord]
  apply UInt64.eq_of_toBitVec_eq
  rw [show a - b = a + (-b) by omega]
  simp [BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]

private theorem dispWord_mul (a b : Int) :
    Lir.dispWord (a * b) = Lir.dispWord a * Lir.dispWord b := by
  simp only [Lir.dispWord]
  apply UInt64.eq_of_toBitVec_eq
  simp [BitVec.ofInt_mul]

private theorem dispWord_ofNat (n : Nat) :
    Lir.dispWord (n : Int) = UInt64.ofNat n := by
  simp only [Lir.dispWord]
  apply UInt64.eq_of_toBitVec_eq
  simp [BitVec.ofInt_natCast]
  rfl

private theorem dispWord_scaleInt (sc : X86.Scale) :
    Lir.dispWord (scaleInt sc) = sc.word := by
  cases sc <;> decide

private theorem word_ofNat_toNat_lt {m : Nat} (h : m < 2 ^ 64) : (UInt64.ofNat m).toNat = m := by
  simp [UInt64.toNat, UInt64.ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem word_add_dispWord_toNat (x : Word) (d : Int)
    (hlo : 0 ≤ (x.toNat : Int) + d) (hhi : (x.toNat : Int) + d < 2 ^ 64) :
    (x + Lir.dispWord d).toNat = ((x.toNat : Int) + d).toNat := by
  by_cases hd : 0 ≤ d
  · have hdn : d = (d.toNat : Int) := (Int.toNat_of_nonneg hd).symm
    rw [hdn, dispWord_ofNat]
    have hlt : x.toNat + d.toNat < 2 ^ 64 := by omega
    have hdlt : d.toNat < 2 ^ 64 := by omega
    rw [UInt64.toNat_add, word_ofNat_toNat_lt hdlt, Nat.mod_eq_of_lt hlt]
    omega
  · have hneg : d < 0 := Int.lt_of_not_ge hd
    let m : Nat := (-d).toNat
    have hdm : d = -(m : Int) := by omega
    have hsub : Lir.dispWord d = 0 - UInt64.ofNat m := by
      rw [hdm, show -(m : Int) = 0 - (m : Int) by omega, dispWord_sub, dispWord_ofNat]
      rfl
    have hmlt : m ≤ x.toNat := by omega
    have hxlt : x.toNat < 2 ^ 64 := x.toNat_lt_size
    have hmlt64 : m < 2 ^ 64 := Nat.lt_of_le_of_lt hmlt hxlt
    have heq : x + (0 - UInt64.ofNat m) = x - UInt64.ofNat m := by
      apply UInt64.eq_of_toBitVec_eq
      simp [BitVec.sub_eq_add_neg]
    rw [hsub, heq, UInt64.toNat_sub_of_le]
    · rw [word_ofNat_toNat_lt hmlt64]; omega
    · show (UInt64.ofNat m).toNat ≤ x.toNat
      rw [word_ofNat_toNat_lt hmlt64]; exact hmlt

/-- Semantic value of a tracked `IvExpr` on `lane ∈ {0..3}` of a 4× chunk starting at `iv0`. -/
def IvExpr.eval (step : Nat) (iv0 : Word) (lane : Nat) : IvExpr → Word
  | .ivOff d => iv0 + UInt64.ofNat (lane * step) + Lir.dispWord d
  | .idxOff d => (iv0 >>> 1) + UInt64.ofNat lane + Lir.dispWord d

private theorem word_shr1_toNat (w : Word) : (w >>> (1 : Word)).toNat = w.toNat / 2 := by
  simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]

private theorem classifyIvRhs_eval {step iv minIv minIv' lane : Nat} {iv0 : Word}
    {ivMap : Src.NatMap IvExpr} {rhs : Rhs} {e' : IvExpr}
    {ρ : Env} {mem : X86.Memory} {ctx : Word}
    (hstep : step = 1 ∨ step = 2) (hlane : lane < 4)
    (hlo : minIv' ≤ iv0.toNat) (hhi : iv0.toNat < 2 ^ 58)
    (hiv : ρ[iv]? = some (iv0 + UInt64.ofNat (lane * step)))
    (hmap : ∀ x e, ivMap.get? x = some e → ρ[x]? = some (e.eval step iv0 lane))
    (hcl : classifyIvRhs step iv ivMap minIv rhs = some (e', minIv')) :
    minIv ≤ minIv' ∧ Rhs.eval ρ mem ctx rhs = some (e'.eval step iv0 lane) := by
  have htr64 : ∀ w : Word, X86.Width.w64.truncate w = w := fun w => by
    apply UInt64.eq_of_toBitVec_eq
    simp only [X86.Width.truncate, X86.Width.mask, UInt64.toBitVec_and]
    change w.toBitVec &&& BitVec.allOnes 64 = w.toBitVec
    exact BitVec.and_allOnes
  have hls_lt : lane * step < 2 ^ 64 := by rcases hstep with rfl | rfl <;> omega
  have hivL_toNat : (iv0 + UInt64.ofNat (lane * step)).toNat = iv0.toNat + lane * step := by
    rw [UInt64.toNat_add, word_ofNat_toNat_lt hls_lt]
    have : iv0.toNat + lane * step < 2 ^ 64 := by rcases hstep with rfl | rfl <;> omega
    exact Nat.mod_eq_of_lt this
  cases rhs with
  | arg a =>
      cases a with
      | imm _ => simp [classifyIvRhs] at hcl
      | v x =>
          simp only [classifyIvRhs] at hcl
          cases hgx : ivMap.get? x with
          | none => rw [hgx] at hcl; cases hcl
          | some e =>
              rw [hgx] at hcl; simp only [Option.some.injEq, Prod.mk.injEq] at hcl
              obtain ⟨rfl, rfl⟩ := hcl
              exact ⟨Nat.le_refl _, by simp [Rhs.eval, Arg.eval, hmap x e hgx]⟩
  | bin o w a b =>
      cases o with
      | add =>
          cases w with
          | w64 =>
              cases a with
              | v x =>
                  cases b with
                  | v _ => simp [classifyIvRhs] at hcl
                  | imm k =>
                      simp only [classifyIvRhs] at hcl
                      split at hcl
                      · rename_i hk
                        cases hgx : ivMap.get? x with
                        | none => rw [hgx] at hcl; cases hcl
                        | some e =>
                            rw [hgx] at hcl
                            cases e with
                            | ivOff d =>
                                dsimp only at hcl
                                split at hcl
                                · simp only [Option.some.injEq, Prod.mk.injEq] at hcl
                                  obtain ⟨rfl, rfl⟩ := hcl
                                  refine ⟨Nat.le_refl _, ?_⟩
                                  simp only [Rhs.eval, Arg.eval, hmap x _ hgx, bind, Option.bind_some,
                                    BinOp.eval, htr64, Option.some.injEq, IvExpr.eval]
                                  rw [dispWord_add, dispWord_ofNat, UInt64.ofNat_toNat, UInt64.add_assoc]
                                · cases hcl
                            | idxOff d =>
                                dsimp only at hcl
                                split at hcl
                                · simp only [Option.some.injEq, Prod.mk.injEq] at hcl
                                  obtain ⟨rfl, rfl⟩ := hcl
                                  refine ⟨Nat.le_refl _, ?_⟩
                                  simp only [Rhs.eval, Arg.eval, hmap x _ hgx, bind, Option.bind_some,
                                    BinOp.eval, htr64, Option.some.injEq, IvExpr.eval]
                                  rw [dispWord_add, dispWord_ofNat, UInt64.ofNat_toNat, UInt64.add_assoc]
                                · cases hcl
                      · cases hcl
              | imm k =>
                  cases b with
                  | imm _ => simp [classifyIvRhs] at hcl
                  | v x =>
                      simp only [classifyIvRhs] at hcl
                      split at hcl
                      · rename_i hk
                        cases hgx : ivMap.get? x with
                        | none => rw [hgx] at hcl; cases hcl
                        | some e =>
                            rw [hgx] at hcl
                            cases e with
                            | ivOff d =>
                                dsimp only at hcl
                                split at hcl
                                · simp only [Option.some.injEq, Prod.mk.injEq] at hcl
                                  obtain ⟨rfl, rfl⟩ := hcl
                                  refine ⟨Nat.le_refl _, ?_⟩
                                  simp only [Rhs.eval, Arg.eval, hmap x _ hgx, bind, Option.bind_some,
                                    BinOp.eval, htr64, Option.some.injEq, IvExpr.eval]
                                  rw [UInt64.add_comm k, dispWord_add, dispWord_ofNat, UInt64.ofNat_toNat, UInt64.add_assoc]
                                · cases hcl
                            | idxOff d =>
                                dsimp only at hcl
                                split at hcl
                                · simp only [Option.some.injEq, Prod.mk.injEq] at hcl
                                  obtain ⟨rfl, rfl⟩ := hcl
                                  refine ⟨Nat.le_refl _, ?_⟩
                                  simp only [Rhs.eval, Arg.eval, hmap x _ hgx, bind, Option.bind_some,
                                    BinOp.eval, htr64, Option.some.injEq, IvExpr.eval]
                                  rw [UInt64.add_comm k, dispWord_add, dispWord_ofNat, UInt64.ofNat_toNat, UInt64.add_assoc]
                                · cases hcl
                      · cases hcl
          | _ => simp [classifyIvRhs] at hcl
      | sub =>
          cases w with
          | w64 =>
              cases a with
              | imm _ => simp [classifyIvRhs] at hcl
              | v x =>
                  cases b with
                  | v _ => simp [classifyIvRhs] at hcl
                  | imm k =>
                      simp only [classifyIvRhs] at hcl
                      split at hcl
                      · cases hgx : ivMap.get? x with
                        | none => rw [hgx] at hcl; cases hcl
                        | some e =>
                            rw [hgx] at hcl
                            cases e with
                            | ivOff d =>
                                dsimp only at hcl
                                split at hcl
                                · simp only [Option.some.injEq, Prod.mk.injEq] at hcl
                                  obtain ⟨rfl, rfl⟩ := hcl
                                  refine ⟨Nat.le_max_left _ _, ?_⟩
                                  simp only [Rhs.eval, Arg.eval, hmap x _ hgx, bind, Option.bind_some,
                                    BinOp.eval, htr64, Option.some.injEq, IvExpr.eval]
                                  rw [dispWord_sub, dispWord_ofNat, UInt64.ofNat_toNat]
                                  apply UInt64.eq_of_toBitVec_eq; simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
                                · cases hcl
                            | idxOff d =>
                                dsimp only at hcl
                                split at hcl
                                · simp only [Option.some.injEq, Prod.mk.injEq] at hcl
                                  obtain ⟨rfl, rfl⟩ := hcl
                                  refine ⟨Nat.le_max_left _ _, ?_⟩
                                  simp only [Rhs.eval, Arg.eval, hmap x _ hgx, bind, Option.bind_some,
                                    BinOp.eval, htr64, Option.some.injEq, IvExpr.eval]
                                  rw [dispWord_sub, dispWord_ofNat, UInt64.ofNat_toNat]
                                  apply UInt64.eq_of_toBitVec_eq; simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
                                · cases hcl
                      · cases hcl
          | _ => simp [classifyIvRhs] at hcl
      | shr =>
          cases w with
          | w64 =>
              cases a with
              | imm _ => simp [classifyIvRhs] at hcl
              | v x =>
                  cases b with
                  | v _ => simp [classifyIvRhs] at hcl
                  | imm k =>
                      simp only [classifyIvRhs] at hcl
                      split at hcl
                      · rename_i hsk
                        simp only [Bool.and_eq_true, beq_iff_eq] at hsk
                        obtain ⟨rfl, rfl⟩ := hsk
                        cases hgx : ivMap.get? x with
                        | none => rw [hgx] at hcl; cases hcl
                        | some e =>
                            rw [hgx] at hcl
                            cases e with
                            | idxOff _ => simp at hcl
                            | ivOff d =>
                                dsimp only at hcl
                                split at hcl
                                · rename_i hdb
                                  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hdb
                                  obtain ⟨⟨hdlo, hdhi⟩, hmod⟩ := hdb
                                  simp only [Option.some.injEq, Prod.mk.injEq] at hcl
                                  obtain ⟨rfl, rfl⟩ := hcl
                                  refine ⟨Nat.le_max_left _ _, ?_⟩
                                  simp only [Rhs.eval, Arg.eval, hmap x _ hgx, bind, Option.bind_some,
                                    BinOp.eval, htr64, Option.some.injEq, IvExpr.eval]
                                  have hmask : (1 : Word) &&& Lir.shiftMask .w64 = 1 := by decide
                                  rw [hmask]
                                  apply UInt64.eq_of_toBitVec_eq
                                  apply BitVec.eq_of_toNat_eq
                                  change ((iv0 + UInt64.ofNat (lane * 2) + Lir.dispWord d) >>> 1).toNat =
                                    ((iv0 >>> 1) + UInt64.ofNat lane + Lir.dispWord (d / 2)).toNat
                                  have hreq : (if d < 0 then (-d).toNat else 0) ≤ iv0.toNat :=
                                    Nat.le_trans (Nat.le_max_right _ _) hlo
                                  have hlo1 : 0 ≤ ((iv0 + UInt64.ofNat (lane * 2)).toNat : Int) + d := by
                                    rw [hivL_toNat]; split at hreq <;> omega
                                  have hhi1 : ((iv0 + UInt64.ofNat (lane * 2)).toNat : Int) + d < 2 ^ 64 := by
                                    rw [hivL_toNat]; omega
                                  have hLhs := word_add_dispWord_toNat (iv0 + UInt64.ofNat (lane * 2)) d hlo1 hhi1
                                  rw [word_shr1_toNat, hLhs, hivL_toNat]
                                  have hbase : ((iv0 >>> 1) + UInt64.ofNat lane).toNat = iv0.toNat / 2 + lane := by
                                    have hlt1 : lane < 2 ^ 64 := by omega
                                    have hlt2 : iv0.toNat / 2 + lane < 2 ^ 64 := by omega
                                    rw [UInt64.toNat_add, word_shr1_toNat, word_ofNat_toNat_lt hlt1, Nat.mod_eq_of_lt hlt2]
                                  have hlo2 : 0 ≤ (((iv0 >>> 1) + UInt64.ofNat lane).toNat : Int) + d / 2 := by
                                    rw [hbase]; split at hreq <;> omega
                                  have hhi2 : (((iv0 >>> 1) + UInt64.ofNat lane).toNat : Int) + d / 2 < 2 ^ 64 := by
                                    rw [hbase]; omega
                                  rw [word_add_dispWord_toNat _ (d / 2) hlo2 hhi2, hbase]
                                  omega
                                · cases hcl
                      · cases hcl
          | _ => simp [classifyIvRhs] at hcl
      | _ => simp [classifyIvRhs] at hcl
  | select c w a b t f =>
      cases c with
      | ult =>
          cases w with
          | w64 =>
              cases a with
              | imm _ => simp [classifyIvRhs] at hcl
              | v r =>
                  cases b with
                  | v _ => simp [classifyIvRhs] at hcl
                  | imm cval =>
                      cases t with
                      | v _ => simp [classifyIvRhs] at hcl
                      | imm tval =>
                          cases f with
                          | imm _ => simp [classifyIvRhs] at hcl
                          | v r2 =>
                              simp only [classifyIvRhs] at hcl
                              split at hcl
                              · rename_i hrc
                                simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hrc
                                obtain ⟨rfl, _⟩ := hrc
                                cases hgr2 : ivMap.get? r2 with
                                | none => rw [hgr2] at hcl; cases hcl
                                | some e2 =>
                                    rw [hgr2] at hcl
                                    simp only [Option.some.injEq, Prod.mk.injEq] at hcl
                                    obtain ⟨rfl, rfl⟩ := hcl
                                    refine ⟨Nat.le_max_left _ _, ?_⟩
                                    have hc_le : cval.toNat ≤ (iv0 + UInt64.ofNat (lane * step)).toNat := by
                                      rw [hivL_toNat]
                                      have := Nat.le_trans (Nat.le_max_right minIv cval.toNat) hlo
                                      omega
                                    have hcond : Cond.holds .ult .w64 (iv0 + UInt64.ofNat (lane * step)) cval = false := by
                                      simp only [Cond.holds, htr64, decide_eq_false_iff_not]
                                      intro hlt
                                      have hltN : (iv0 + UInt64.ofNat (lane * step)).toNat < cval.toNat := hlt
                                      omega
                                    simp only [Rhs.eval, Arg.eval, bind, Option.bind_some, hiv, hmap r2 e2 hgr2, hcond, Bool.false_eq_true, ↓reduceIte]
                              · cases hcl
          | _ => simp [classifyIvRhs] at hcl
      | _ => simp [classifyIvRhs] at hcl
  | _ => simp [classifyIvRhs] at hcl

private theorem classifyIvRhs_minIv_le {step iv minIv minIv' : Nat}
    {ivMap : Src.NatMap IvExpr} {rhs : Rhs} {e' : IvExpr}
    (hcl : classifyIvRhs step iv ivMap minIv rhs = some (e', minIv')) :
    minIv ≤ minIv' := by
  unfold classifyIvRhs at hcl
  split at hcl
  · split at hcl <;> simp at hcl; obtain ⟨_, rfl⟩ := hcl; exact Nat.le_refl _
  · split at hcl
    · split at hcl
      · dsimp only at hcl; split at hcl
        · simp at hcl; obtain ⟨_, rfl⟩ := hcl; exact Nat.le_refl _
        · cases hcl
      · dsimp only at hcl; split at hcl
        · simp at hcl; obtain ⟨_, rfl⟩ := hcl; exact Nat.le_refl _
        · cases hcl
      · cases hcl
    · cases hcl
  · split at hcl
    · split at hcl
      · dsimp only at hcl; split at hcl
        · simp at hcl; obtain ⟨_, rfl⟩ := hcl; exact Nat.le_refl _
        · cases hcl
      · dsimp only at hcl; split at hcl
        · simp at hcl; obtain ⟨_, rfl⟩ := hcl; exact Nat.le_refl _
        · cases hcl
      · cases hcl
    · cases hcl
  · split at hcl
    · split at hcl
      · dsimp only at hcl; split at hcl
        · simp at hcl; obtain ⟨_, rfl⟩ := hcl; exact Nat.le_max_left _ _
        · cases hcl
      · dsimp only at hcl; split at hcl
        · simp at hcl; obtain ⟨_, rfl⟩ := hcl; exact Nat.le_max_left _ _
        · cases hcl
      · cases hcl
    · cases hcl
  · split at hcl
    · split at hcl
      · dsimp only at hcl; split at hcl
        · simp at hcl; obtain ⟨_, rfl⟩ := hcl; exact Nat.le_max_left _ _
        · cases hcl
      · cases hcl
    · cases hcl
  · split at hcl
    · split at hcl
      · simp at hcl; obtain ⟨_, rfl⟩ := hcl; exact Nat.le_max_left _ _
      · cases hcl
    · cases hcl
  · cases hcl

/-! ## Part 3: `analyzeStripMine4BodyGo` invariants, prefix decomposition, and lane execution -/

private theorem sm_natMap_contains_insert {α : Type} (m : Src.NatMap α) (k : Nat) (v : α) (x : Nat) :
    (m.insert k v).contains x = (x == k || m.contains x) := by
  simp only [Src.NatMap.contains, Src.NatMap.get?_insert]
  by_cases h : x = k
  · subst h; simp
  · simp [h, beq_false_of_ne h]

private theorem analyzeGo_mono {ps : List VReg} {psSet : Src.NatSet} {ivIdx iv step : Nat}
    {bDefs : Src.NatSet} {off : VReg} :
    ∀ (rest : List Stmt) (ivMap : Src.NatMap IvExpr) (minIv : Nat)
      (nonIvDefs : Src.NatSet) (revEm : List Stmt) (info : StripMine4BodyInfo),
      (∀ x, ivMap.contains x = true → nonIvDefs.contains x = false) →
      analyzeStripMine4BodyGo ps psSet ivIdx iv step bDefs off ivMap minIv nonIvDefs revEm rest = some info →
      minIv ≤ info.minIv ∧
      (∃ suffEm : List Stmt, info.emitted = revEm.reverse ++ suffEm) ∧
      (∀ x e, ivMap.get? x = some e → info.ivMap.get? x = some e) ∧
      (∀ x, nonIvDefs.contains x = true → info.nonIvDefs.contains x = true) ∧
      (∀ x, info.ivMap.contains x = true → ivMap.contains x = true ∨ ∃ s ∈ rest, x ∈ s.defs) ∧
      (∀ x, info.nonIvDefs.contains x = true → nonIvDefs.contains x = true ∨ ∃ s ∈ rest, x ∈ s.defs) ∧
      (∀ x, info.ivMap.contains x = true → info.nonIvDefs.contains x = false) := by
  intro rest
  induction rest with
  | nil =>
      intro ivMap minIv nonIvDefs revEm info hdisj h
      simp only [analyzeStripMine4BodyGo, Option.some.injEq] at h
      subst h
      exact ⟨Nat.le_refl _, ⟨[], by simp⟩, fun _ _ hx => hx, fun _ hx => hx,
        fun _ hx => .inl hx, fun _ hx => .inl hx, hdisj⟩
  | cons s ss ih =>
      intro ivMap minIv nonIvDefs revEm info hdisj h
      simp only [analyzeStripMine4BodyGo] at h
      cases s with
      | call _ _ _ => cases h
      | assign x rhs =>
          dsimp only at h
          split at h
          · cases h
          · rename_i hfresh
            simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hfresh
            obtain ⟨⟨_, hnotIv⟩, hnotNonIv⟩ := hfresh
            cases hcl : classifyIvRhs step iv ivMap minIv rhs with
            | some pair =>
                obtain ⟨expr, minIv'⟩ := pair
                rw [hcl] at h; dsimp only at h
                have hminStep : minIv ≤ minIv' := classifyIvRhs_minIv_le hcl
                have hdisj' : ∀ y, (ivMap.insert x expr).contains y = true → nonIvDefs.contains y = false := by
                  intro y hy
                  rw [sm_natMap_contains_insert] at hy
                  simp only [Bool.or_eq_true, beq_iff_eq] at hy
                  rcases hy with rfl | hy
                  · exact hnotNonIv
                  · exact hdisj y hy
                obtain ⟨hm, hem, hivm, hnon, hivDom, hnonDom, hdisjOut⟩ := ih _ _ _ _ _ hdisj' h
                refine ⟨Nat.le_trans hminStep hm, hem, ?_, hnon, ?_, ?_, hdisjOut⟩
                · intro y e hye
                  apply hivm y e
                  rw [Src.NatMap.get?_insert]
                  have hne : y ≠ x := by
                    intro heq; subst heq
                    simp [Src.NatMap.contains, hye] at hnotIv
                  simp [hne, hye]
                · intro y hy
                  rcases hivDom y hy with hy' | ⟨s', hs', hy'⟩
                  · rw [sm_natMap_contains_insert] at hy'
                    simp only [Bool.or_eq_true, beq_iff_eq] at hy'
                    rcases hy' with rfl | hy'
                    · exact .inr ⟨.assign y rhs, List.mem_cons_self, by simp [Stmt.defs]⟩
                    · exact .inl hy'
                  · exact .inr ⟨s', List.mem_cons_of_mem _ hs', hy'⟩
                · intro y hy
                  rcases hnonDom y hy with hy' | ⟨s', hs', hy'⟩
                  · exact .inl hy'
                  · exact .inr ⟨s', List.mem_cons_of_mem _ hs', hy'⟩
            | none =>
                rw [hcl] at h; dsimp only at h
                split at h
                · have hdisj' : ∀ y, ivMap.contains y = true → (nonIvDefs.insert x).contains y = false := by
                    intro y hy
                    rw [sm_natSet_contains_insert]
                    have hne : y ≠ x := by
                      intro heq; subst heq; rw [hnotIv] at hy; cases hy
                    simp [beq_false_of_ne hne, hdisj y hy]
                  obtain ⟨hm, ⟨suff, hem⟩, hivm, hnon, hivDom, hnonDom, hdisjOut⟩ := ih _ _ _ _ _ hdisj' h
                  refine ⟨hm, ⟨(.assign x rhs) :: suff, by simpa [List.reverse_cons, List.append_assoc] using hem⟩,
                    hivm, ?_, ?_, ?_, hdisjOut⟩
                  · intro y hy
                    apply hnon y
                    rw [sm_natSet_contains_insert]; simp [hy]
                  · intro y hy
                    rcases hivDom y hy with hy' | ⟨s', hs', hy'⟩
                    · exact .inl hy'
                    · exact .inr ⟨s', List.mem_cons_of_mem _ hs', hy'⟩
                  · intro y hy
                    rcases hnonDom y hy with hy' | ⟨s', hs', hy'⟩
                    · rw [sm_natSet_contains_insert] at hy'
                      simp only [Bool.or_eq_true, beq_iff_eq] at hy'
                      rcases hy' with rfl | hy'
                      · exact .inr ⟨.assign y rhs, List.mem_cons_self, by simp [Stmt.defs]⟩
                      · exact .inl hy'
                    · exact .inr ⟨s', List.mem_cons_of_mem _ hs', hy'⟩
                · cases h
      | limb r1 r2 op =>
          dsimp only at h
          split at h
          · cases h
          · rename_i hfresh
            simp only [Bool.or_eq_true, not_or, beq_iff_eq, Bool.not_eq_true] at hfresh
            obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hni1⟩, hni2⟩, _⟩, _⟩ := hfresh
            split at h
            · have hdisj' : ∀ y, ivMap.contains y = true → ((nonIvDefs.insert r1).insert r2).contains y = false := by
                intro y hy
                rw [sm_natSet_contains_insert, sm_natSet_contains_insert]
                have hne1 : y ≠ r1 := fun heq => by subst heq; rw [hni1] at hy; cases hy
                have hne2 : y ≠ r2 := fun heq => by subst heq; rw [hni2] at hy; cases hy
                simp [beq_false_of_ne hne1, beq_false_of_ne hne2, hdisj y hy]
              obtain ⟨hm, ⟨suff, hem⟩, hivm, hnon, hivDom, hnonDom, hdisjOut⟩ := ih _ _ _ _ _ hdisj' h
              refine ⟨hm, ⟨(.limb r1 r2 op) :: suff, by simpa [List.reverse_cons, List.append_assoc] using hem⟩,
                hivm, ?_, ?_, ?_, hdisjOut⟩
              · intro y hy
                apply hnon y
                rw [sm_natSet_contains_insert, sm_natSet_contains_insert]; simp [hy]
              · intro y hy
                rcases hivDom y hy with hy' | ⟨s', hs', hy'⟩
                · exact .inl hy'
                · exact .inr ⟨s', List.mem_cons_of_mem _ hs', hy'⟩
              · intro y hy
                rcases hnonDom y hy with hy' | ⟨s', hs', hy'⟩
                · rw [sm_natSet_contains_insert, sm_natSet_contains_insert] at hy'
                  simp only [Bool.or_eq_true, beq_iff_eq] at hy'
                  rcases hy' with rfl | rfl | hy'
                  · exact .inr ⟨.limb r1 y op, List.mem_cons_self, by simp [Stmt.defs]⟩
                  · exact .inr ⟨.limb y r2 op, List.mem_cons_self, by simp [Stmt.defs]⟩
                  · exact .inl hy'
                · exact .inr ⟨s', List.mem_cons_of_mem _ hs', hy'⟩
            · cases h
      | store w m val =>
          dsimp only at h
          split at h
          · obtain ⟨hm, ⟨suff, hem⟩, hivm, hnon, hivDom, hnonDom, hdisjOut⟩ := ih _ _ _ _ _ hdisj h
            refine ⟨hm, ⟨(.store w m val) :: suff, by simpa [List.reverse_cons, List.append_assoc] using hem⟩,
              hivm, hnon, ?_, ?_, hdisjOut⟩
            · intro y hy
              rcases hivDom y hy with hy' | ⟨s', hs', hy'⟩
              · exact .inl hy'
              · exact .inr ⟨s', List.mem_cons_of_mem _ hs', hy'⟩
            · intro y hy
              rcases hnonDom y hy with hy' | ⟨s', hs', hy'⟩
              · exact .inl hy'
              · exact .inr ⟨s', List.mem_cons_of_mem _ hs', hy'⟩
          · cases h

/-- Prefix analysis state obtained by scanning the first `k` statements of a loop body. -/
def smPrefixStep (ps : List VReg) (psSet : Src.NatSet) (ivIdx iv step : Nat)
    (bDefs : Src.NatSet) (off : VReg) :
    Src.NatMap IvExpr × Nat × Src.NatSet × List Stmt → List Stmt →
    Option (Src.NatMap IvExpr × Nat × Src.NatSet × List Stmt)
  | st, [] => some st
  | (ivMap, minIv, nonIvDefs, revEm), s :: rest =>
      match s with
      | .call .. => none
      | .assign x rhs =>
          if psSet.contains x || ivMap.contains x || nonIvDefs.contains x then none
          else match classifyIvRhs step iv ivMap minIv rhs with
          | some (expr, minIv') =>
              smPrefixStep ps psSet ivIdx iv step bDefs off
                (ivMap.insert x expr, minIv', nonIvDefs, revEm) rest
          | none =>
              if smRhsOk ps ivIdx step ivMap bDefs nonIvDefs off rhs then
                smPrefixStep ps psSet ivIdx iv step bDefs off
                  (ivMap, minIv, nonIvDefs.insert x, s :: revEm) rest
              else none
      | .limb r1 r2 op =>
          if r1 == r2 || psSet.contains r1 || psSet.contains r2 ||
             ivMap.contains r1 || ivMap.contains r2 ||
             nonIvDefs.contains r1 || nonIvDefs.contains r2 then none
          else if smLimbOpOk ivMap bDefs nonIvDefs op then
            smPrefixStep ps psSet ivIdx iv step bDefs off
              (ivMap, minIv, (nonIvDefs.insert r1).insert r2, s :: revEm) rest
          else none
      | .store w m val =>
          if smArgOk ivMap bDefs nonIvDefs val &&
             smAddrOk ps ivIdx step ivMap bDefs nonIvDefs off (some w) m then
            smPrefixStep ps psSet ivIdx iv step bDefs off
              (ivMap, minIv, nonIvDefs, s :: revEm) rest
          else none

private theorem analyzeGo_append {ps : List VReg} {psSet : Src.NatSet} {ivIdx iv step : Nat}
    {bDefs : Src.NatSet} {off : VReg} :
    ∀ (pref suff : List Stmt) (ivMap : Src.NatMap IvExpr) (minIv : Nat)
      (nonIvDefs : Src.NatSet) (revEm : List Stmt) (info : StripMine4BodyInfo),
      analyzeStripMine4BodyGo ps psSet ivIdx iv step bDefs off ivMap minIv nonIvDefs revEm (pref ++ suff) = some info →
      ∃ ivMapP minIvP nonIvP revEmP,
        smPrefixStep ps psSet ivIdx iv step bDefs off (ivMap, minIv, nonIvDefs, revEm) pref =
          some (ivMapP, minIvP, nonIvP, revEmP) ∧
        analyzeStripMine4BodyGo ps psSet ivIdx iv step bDefs off ivMapP minIvP nonIvP revEmP suff = some info := by
  intro pref
  induction pref with
  | nil =>
      intro suff ivMap minIv nonIvDefs revEm info h
      exact ⟨ivMap, minIv, nonIvDefs, revEm, rfl, h⟩
  | cons s rest ih =>
      intro suff ivMap minIv nonIvDefs revEm info h
      simp only [List.cons_append, analyzeStripMine4BodyGo] at h
      simp only [smPrefixStep]
      cases s with
      | call _ _ _ => cases h
      | assign x rhs =>
          dsimp only at h ⊢
          split at h
          · cases h
          · rename_i hf; simp only [hf, Bool.false_eq_true, ↓reduceIte]
            cases hcl : classifyIvRhs step iv ivMap minIv rhs with
            | some pair =>
                rw [hcl] at h; dsimp only at h ⊢
                exact ih suff _ _ _ _ info h
            | none =>
                rw [hcl] at h; dsimp only at h ⊢
                split at h
                · rename_i hok; simp only [hok, ↓reduceIte]
                  exact ih suff _ _ _ _ info h
                · cases h
      | limb r1 r2 op =>
          dsimp only at h ⊢
          split at h
          · cases h
          · rename_i hf; simp only [hf, Bool.false_eq_true, ↓reduceIte]
            split at h
            · rename_i hok; simp only [hok, ↓reduceIte]
              exact ih suff _ _ _ _ info h
            · cases h
      | store w m val =>
          dsimp only at h ⊢
          split at h
          · rename_i hok; simp only [hok, ↓reduceIte]
            exact ih suff _ _ _ _ info h
          · cases h

private theorem smPrefixStep_snoc {ps : List VReg} {psSet : Src.NatSet} {ivIdx iv step : Nat}
    {bDefs : Src.NatSet} {off : VReg} :
    ∀ (pref : List Stmt) (s : Stmt) (st0 st1 st2 : Src.NatMap IvExpr × Nat × Src.NatSet × List Stmt),
      smPrefixStep ps psSet ivIdx iv step bDefs off st0 pref = some st1 →
      smPrefixStep ps psSet ivIdx iv step bDefs off st1 [s] = some st2 →
      smPrefixStep ps psSet ivIdx iv step bDefs off st0 (pref ++ [s]) = some st2 := by
  intro pref
  induction pref with
  | nil =>
      intro s st0 st1 st2 h1 h2
      simp only [smPrefixStep, Option.some.injEq] at h1; subst h1; exact h2
  | cons s0 rest ih =>
      intro s st0 st1 st2 h1 h2
      rcases st0 with ⟨ivMap, minIv, nonIvDefs, revEm⟩
      simp only [List.cons_append, smPrefixStep] at h1 ⊢
      cases s0 with
      | call _ _ _ => cases h1
      | assign x rhs =>
          dsimp only at h1 ⊢
          split at h1
          · cases h1
          · rename_i hf; simp only [hf, Bool.false_eq_true, ↓reduceIte]
            cases hcl : classifyIvRhs step iv ivMap minIv rhs with
            | some pair => rw [hcl] at h1; dsimp only at h1 ⊢; exact ih s _ st1 st2 h1 h2
            | none =>
                rw [hcl] at h1; dsimp only at h1 ⊢
                split at h1
                · rename_i hok; simp only [hok, ↓reduceIte]; exact ih s _ st1 st2 h1 h2
                · cases h1
      | limb r1 r2 op =>
          dsimp only at h1 ⊢
          split at h1
          · cases h1
          · rename_i hf; simp only [hf, Bool.false_eq_true, ↓reduceIte]
            split at h1
            · rename_i hok; simp only [hok, ↓reduceIte]; exact ih s _ st1 st2 h1 h2
            · cases h1
      | store w m val =>
          dsimp only at h1 ⊢
          split at h1
          · rename_i hok; simp only [hok, ↓reduceIte]; exact ih s _ st1 st2 h1 h2
          · cases h1

/-- Number of emitted payload statements in the first `k` statements of `bBlk.body`. -/
def smEmittedBefore (F : Func) (site : StripMine4Site) (k : Nat) : Nat :=
  let ps := (F.blocks[site.h]?.map (·.params)).getD []
  match F.blocks[site.b]? with
  | none => 0
  | some bBlk =>
      let bDefs := collectBodyDefs bBlk
      match smPrefixStep ps (Src.NatSet.ofList ps) site.ivIdx site.iv site.step bDefs site.off
        (Src.NatMap.leaf.insert site.iv (.ivOff 0), 0, .leaf, []) (bBlk.body.toList.take k) with
      | some (_, _, _, revEm) => revEm.length
      | none => 0

/-! ### Equivalence of `smMapArg` / `smMapAddr` / `smMapRhs` / `smMapLimbOp` / `smEmitStmt` -/

/-- Agreement conditions needed to evaluate a non-IV payload statement on `lane < 4`. -/
private structure LaneAgree (ps : List VReg) (ivIdx step : Nat) (bDefs : Src.NatSet) (off : VReg)
    (ivMapP : Src.NatMap IvExpr) (nonIvP : Src.NatSet) (info : StripMine4BodyInfo)
    (iv0 : Word) (lane : Nat) (ρ₁ ρ₂ : Env) : Prop where
  hnd : vregsNoDup ps = true
  hstep : step = 1 ∨ step = 2
  hlane : lane < 4
  hivIdx : ivIdx < ps.length
  hoff : ∀ r, (info.nonIvDefs.contains r = true → r < off)
  hiv0 : ρ₂[smParamReg off ivIdx]? = some iv0
  hidx0 : step = 2 → ρ₂[smIdx0Reg off ps.length]? = some (iv0 >>> 1)
  hparams : ∀ k pk, k < ps.length → k ≠ ivIdx → ps[k]? = some pk →
    ρ₂[smParamReg off k]? = ρ₁[pk]?
  houter : ∀ r, r < off → bDefs.contains r = false → (Src.NatSet.ofList ps).contains r = false →
    ρ₂[r]? = ρ₁[r]?
  hivMap : ∀ x e, ivMapP.get? x = some e → ρ₁[x]? = some (e.eval step iv0 lane)
  hnonIv : ∀ x, nonIvP.contains x = true → ρ₂[smLaneReg off ps.length lane x]? = ρ₁[x]?
  hsubIv : ∀ x e, ivMapP.get? x = some e → info.ivMap.get? x = some e
  hsubNon : ∀ x, nonIvP.contains x = true → info.nonIvDefs.contains x = true
  hdomNon : ∀ x, info.nonIvDefs.contains x = true → bDefs.contains x = true
  hdomIv : ∀ x, info.ivMap.contains x = true → ivMapP.contains x = true ∨ bDefs.contains x = true
  hdisjInfo : ∀ x, info.ivMap.contains x = true → info.nonIvDefs.contains x = false
  hdisjPsB : ∀ x, (Src.NatSet.ofList ps).contains x = true → bDefs.contains x = false
  hdisjPsNon : ∀ x, (Src.NatSet.ofList ps).contains x = true → info.nonIvDefs.contains x = false
  hivMem : ps[ivIdx]? = some (ps[ivIdx]!)
  hivInMap : ivMapP.get? (ps[ivIdx]!) = some (.ivOff 0)

private theorem smArgOk_eval {ps : List VReg} {ivIdx step : Nat} {bDefs : Src.NatSet} {off : VReg}
    {ivMapP : Src.NatMap IvExpr} {nonIvP : Src.NatSet} {info : StripMine4BodyInfo}
    {iv0 : Word} {lane : Nat} {ρ₁ ρ₂ : Env}
    (hla : LaneAgree ps ivIdx step bDefs off ivMapP nonIvP info iv0 lane ρ₁ ρ₂)
    {a : Arg} (haLt : ∀ r ∈ a.uses, r < off) (hok : smArgOk ivMapP bDefs nonIvP a = true) :
    (smMapArg ps info.nonIvDefs off lane a).eval ρ₂ = a.eval ρ₁ := by
  cases a with
  | imm _ => rfl
  | v x =>
      simp only [smArgOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hok
      obtain ⟨hnotIv, hdom⟩ := hok
      simp only [smMapArg, Arg.eval, smMapReg]
      by_cases hnon : nonIvP.contains x = true
      · have hnonI := hla.hsubNon x hnon
        simp only [hnonI, ↓reduceIte]
        exact hla.hnonIv x hnon
      · have hnotB : bDefs.contains x = false := by
          rcases hdom with h | h
          · exact h
          · exact absurd h hnon
        have hnotNonI : info.nonIvDefs.contains x = false := by
          cases hc : info.nonIvDefs.contains x
          · rfl
          · have := hla.hdomNon x hc; rw [hnotB] at this; cases this
        simp only [hnotNonI, Bool.false_eq_true, ↓reduceIte]
        cases hidx : listIndexOf ps x with
        | some k =>
            have hpk := listIndexOf_getElem? hidx
            have hklt : k < ps.length := (List.getElem?_eq_some_iff.1 hpk).1
            have hne : k ≠ ivIdx := by
              intro heq; subst heq
              have hpeq : ps[k]! = x := by
                have := hla.hivMem; rw [hpk] at this; exact (Option.some.inj this).symm
              have := hla.hivInMap
              rw [hpeq] at this
              simp [Src.NatMap.contains, this] at hnotIv
            exact hla.hparams k x hklt hne hpk
        | none =>
            have hnotPs : (Src.NatSet.ofList ps).contains x = false := by
              rw [sm_natSet_ofList_contains_false]
              intro hmem
              obtain ⟨k, hget⟩ := List.mem_iff_getElem?.1 hmem
              have := listIndexOf_of_vregsNoDup hla.hnd hget
              rw [hidx] at this; cases this
            exact hla.houter x (haLt x (by simp [Arg.uses, Arg.vreg?])) hnotB hnotPs

private theorem smAddrOk_eval {ps : List VReg} {ivIdx step : Nat} {bDefs : Src.NatSet} {off : VReg}
    {ivMapP : Src.NatMap IvExpr} {nonIvP : Src.NatSet} {info : StripMine4BodyInfo}
    {iv0 : Word} {lane : Nat} {ρ₁ ρ₂ : Env} {ctx : Word} {sw? : Option Width}
    (hla : LaneAgree ps ivIdx step bDefs off ivMapP nonIvP info iv0 lane ρ₁ ρ₂)
    {m : Addr} (hmLt : ∀ r ∈ m.uses, r < off)
    (hok : smAddrOk ps ivIdx step ivMapP bDefs nonIvP off sw? m = true) :
    (smMapAddr ps ivIdx step info.ivMap info.nonIvDefs off lane m).eval ρ₂ ctx = m.eval ρ₁ ctx := by
  simp only [smAddrOk, Bool.and_eq_true] at hok
  obtain ⟨⟨hbaseOk, hidxOk⟩, _⟩ := hok
  have hbase_eq :
      ∀ (k : Word → Option Word),
        (match m.base.map (smMapBase ps info.nonIvDefs off lane) with
         | none => Option.bind (some (0 : Word)) k
         | some (.v x) => Option.bind (ρ₂[x]?) k
         | some .ctx => Option.bind (some ctx) k) =
        (match m.base with
         | none => Option.bind (some (0 : Word)) k
         | some (.v x) => Option.bind (ρ₁[x]?) k
         | some .ctx => Option.bind (some ctx) k) := by
    intro k
    cases hb : m.base with
    | none => rfl
    | some b0 =>
        cases b0 with
        | ctx => rfl
        | v x =>
            rw [hb] at hbaseOk
            have harg := smArgOk_eval hla (a := .v x)
              (fun r hr => hmLt r (by
                have hrx : r = x := by simpa [Arg.uses, Arg.vreg?] using hr
                subst hrx; simp [Addr.uses, Base.uses, hb]))
              (by simpa [smArgOk] using hbaseOk)
            simp only [smMapArg, Arg.eval] at harg
            simp only [Option.map_some, smMapBase, harg]
  have hbase_congr :
      ∀ (k₁ k₂ : Word → Option Word), (∀ bv, k₁ bv = k₂ bv) →
        (match m.base.map (smMapBase ps info.nonIvDefs off lane) with
         | none => Option.bind (some (0 : Word)) k₁
         | some (.v x) => Option.bind (ρ₂[x]?) k₁
         | some .ctx => Option.bind (some ctx) k₁) =
        (match m.base with
         | none => Option.bind (some (0 : Word)) k₂
         | some (.v x) => Option.bind (ρ₁[x]?) k₂
         | some .ctx => Option.bind (some ctx) k₂) := by
    intro k₁ k₂ hk
    rw [hbase_eq k₁]
    have hfun : k₁ = k₂ := funext hk
    rw [hfun]
  rcases m with ⟨mb, mi, md⟩
  dsimp only at hbase_congr hidxOk hmLt ⊢
  cases mi with
  | none =>
      unfold smMapAddr Addr.eval; dsimp only; simp only [bind]
      exact hbase_congr _ _ (fun _ => rfl)
  | some xs =>
      obtain ⟨x, sc⟩ := xs
      dsimp only at hidxOk ⊢
      cases hgx : ivMapP.get? x with
      | some e =>
          rw [hgx] at hidxOk
          have hgxI := hla.hsubIv x e hgx
          have hrx := hla.hivMap x e hgx
          cases e with
          | ivOff d =>
              unfold smMapAddr Addr.eval; dsimp only
              rw [hgxI]; dsimp only; simp only [bind]
              refine hbase_congr _ _ fun bv => ?_
              simp only [IvExpr.eval] at hrx
              simp only [hrx, hla.hiv0, Option.map_eq_map, Option.map_some, Option.bind_some, Option.some.injEq]
              rw [dispWord_add, dispWord_mul, dispWord_add, dispWord_ofNat, dispWord_scaleInt]
              apply UInt64.eq_of_toBitVec_eq
              simp only [UInt64.toBitVec_add, UInt64.toBitVec_mul, BitVec.add_mul]
              ac_rfl
          | idxOff d =>
              simp only [beq_iff_eq] at hidxOk
              have hidx := hla.hidx0 hidxOk
              unfold smMapAddr Addr.eval; dsimp only
              rw [hgxI]; dsimp only; simp only [bind]
              refine hbase_congr _ _ fun bv => ?_
              simp only [IvExpr.eval] at hrx
              simp only [hrx, hidx, Option.map_eq_map, Option.map_some, Option.bind_some, Option.some.injEq]
              rw [dispWord_add, dispWord_mul, dispWord_add, dispWord_ofNat, dispWord_scaleInt]
              apply UInt64.eq_of_toBitVec_eq
              simp only [UInt64.toBitVec_add, UInt64.toBitVec_mul, BitVec.add_mul]
              ac_rfl
      | none =>
          rw [hgx] at hidxOk
          dsimp only at hidxOk
          have hgxI : info.ivMap.get? x = none := by
            cases hgi : info.ivMap.get? x with
            | none => rfl
            | some e =>
                have hci : info.ivMap.contains x = true := by simp [Src.NatMap.contains, hgi]
                rcases hla.hdomIv x hci with hcP | hbX
                · simp [Src.NatMap.contains, hgx] at hcP
                · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hidxOk
                  rcases hidxOk with hnb | hnonP
                  · rw [hbX] at hnb; cases hnb
                  · have hnonI := hla.hsubNon x hnonP
                    have := hla.hdisjInfo x hci
                    rw [hnonI] at this; cases this
          have harg : (smMapArg ps info.nonIvDefs off lane (.v x)).eval ρ₂ = (Arg.v x).eval ρ₁ :=
            smArgOk_eval hla (a := .v x)
              (fun r hr => hmLt r (by
                have hrx : r = x := by simpa [Arg.uses, Arg.vreg?] using hr
                subst hrx; simp [Addr.uses]))
              (by unfold smArgOk; dsimp only; rw [hidxOk]; simp [Src.NatMap.contains, hgx])
          simp only [smMapArg, Arg.eval] at harg
          unfold smMapAddr Addr.eval; dsimp only
          rw [hgxI]; dsimp only; simp only [bind]
          refine hbase_congr _ _ fun bv => ?_
          rw [harg]

private theorem smRhsOk_eval {ps : List VReg} {ivIdx step : Nat} {bDefs : Src.NatSet} {off : VReg}
    {ivMapP : Src.NatMap IvExpr} {nonIvP : Src.NatSet} {info : StripMine4BodyInfo}
    {iv0 : Word} {lane : Nat} {ρ₁ ρ₂ : Env} {mem : X86.Memory} {ctx : Word}
    (hla : LaneAgree ps ivIdx step bDefs off ivMapP nonIvP info iv0 lane ρ₁ ρ₂)
    {rhs : Rhs} (hrLt : ∀ r ∈ rhs.uses, r < off)
    (hok : smRhsOk ps ivIdx step ivMapP bDefs nonIvP off rhs = true) :
    (smMapRhs ps ivIdx step info.ivMap info.nonIvDefs off lane rhs).eval ρ₂ mem ctx =
      rhs.eval ρ₁ mem ctx := by
  cases rhs with
  | arg a =>
      exact smArgOk_eval hla (fun r hr => hrLt r (by simpa [Rhs.uses] using hr)) hok
  | bin o w a b =>
      simp only [smRhsOk, Bool.and_eq_true] at hok
      have ha := smArgOk_eval hla (fun r hr => hrLt r (by simp [Rhs.uses, hr])) hok.1
      have hb := smArgOk_eval hla (fun r hr => hrLt r (by simp [Rhs.uses, hr])) hok.2
      simp [smMapRhs, Rhs.eval, ha, hb]
  | load w e m =>
      have hm := smAddrOk_eval (ctx := ctx) (sw? := none) hla (fun r hr => hrLt r (by simpa [Rhs.uses] using hr)) hok
      simp [smMapRhs, Rhs.eval, hm]
  | addr m =>
      have hm := smAddrOk_eval (ctx := ctx) (sw? := none) hla (fun r hr => hrLt r (by simpa [Rhs.uses] using hr)) hok
      simp [smMapRhs, Rhs.eval, hm]
  | select c w a b t f =>
      simp only [smRhsOk, Bool.and_eq_true] at hok
      have ha := smArgOk_eval hla (fun r hr => hrLt r (by simp [Rhs.uses, hr])) hok.1.1.1
      have hb := smArgOk_eval hla (fun r hr => hrLt r (by simp [Rhs.uses, hr])) hok.1.1.2
      have ht := smArgOk_eval hla (fun r hr => hrLt r (by simp [Rhs.uses, hr])) hok.1.2
      have hf := smArgOk_eval hla (fun r hr => hrLt r (by simp [Rhs.uses, hr])) hok.2
      simp [smMapRhs, Rhs.eval, ha, hb, ht, hf]
  | test c w a b =>
      simp only [smRhsOk, Bool.and_eq_true] at hok
      have ha := smArgOk_eval hla (fun r hr => hrLt r (by simp [Rhs.uses, hr])) hok.1
      have hb := smArgOk_eval hla (fun r hr => hrLt r (by simp [Rhs.uses, hr])) hok.2
      simp [smMapRhs, Rhs.eval, ha, hb]
  | bsr64 a =>
      have ha := smArgOk_eval hla (fun r hr => hrLt r (by simpa [Rhs.uses] using hr)) hok
      simp [smMapRhs, Rhs.eval, ha]

private theorem smLimbOpOk_eval {ps : List VReg} {ivIdx step : Nat} {bDefs : Src.NatSet} {off : VReg}
    {ivMapP : Src.NatMap IvExpr} {nonIvP : Src.NatSet} {info : StripMine4BodyInfo}
    {iv0 : Word} {lane : Nat} {ρ₁ ρ₂ : Env}
    (hla : LaneAgree ps ivIdx step bDefs off ivMapP nonIvP info iv0 lane ρ₁ ρ₂)
    {op : LimbOp} (hoLt : ∀ r ∈ op.uses, r < off)
    (hok : smLimbOpOk ivMapP bDefs nonIvP op = true) :
    (smMapLimbOp ps info.nonIvDefs off lane op).eval ρ₂ = op.eval ρ₁ := by
  cases op with
  | mulWide64 a b =>
      simp only [smLimbOpOk, Bool.and_eq_true] at hok
      have ha := smArgOk_eval hla (fun r hr => hoLt r (by simp [LimbOp.uses, hr])) hok.1
      have hb := smArgOk_eval hla (fun r hr => hoLt r (by simp [LimbOp.uses, hr])) hok.2
      simp [smMapLimbOp, LimbOp.eval, ha, hb]
  | divWide64 hi lo d =>
      simp only [smLimbOpOk, Bool.and_eq_true] at hok
      have h1 := smArgOk_eval hla (fun r hr => hoLt r (by simp [LimbOp.uses, hr])) hok.1.1
      have h2 := smArgOk_eval hla (fun r hr => hoLt r (by simp [LimbOp.uses, hr])) hok.1.2
      have h3 := smArgOk_eval hla (fun r hr => hoLt r (by simp [LimbOp.uses, hr])) hok.2
      simp [smMapLimbOp, LimbOp.eval, h1, h2, h3]
  | addCarry64 a b c =>
      simp only [smLimbOpOk, Bool.and_eq_true] at hok
      have h1 := smArgOk_eval hla (fun r hr => hoLt r (by simp [LimbOp.uses, hr])) hok.1.1
      have h2 := smArgOk_eval hla (fun r hr => hoLt r (by simp [LimbOp.uses, hr])) hok.1.2
      have h3 := smArgOk_eval hla (fun r hr => hoLt r (by simp [LimbOp.uses, hr])) hok.2
      simp [smMapLimbOp, LimbOp.eval, h1, h2, h3]
  | subBorrow64 a b c =>
      simp only [smLimbOpOk, Bool.and_eq_true] at hok
      have h1 := smArgOk_eval hla (fun r hr => hoLt r (by simp [LimbOp.uses, hr])) hok.1.1
      have h2 := smArgOk_eval hla (fun r hr => hoLt r (by simp [LimbOp.uses, hr])) hok.1.2
      have h3 := smArgOk_eval hla (fun r hr => hoLt r (by simp [LimbOp.uses, hr])) hok.2
      simp [smMapLimbOp, LimbOp.eval, h1, h2, h3]
  | mulAddCarry64 a b acc c =>
      simp only [smLimbOpOk, Bool.and_eq_true] at hok
      have h1 := smArgOk_eval hla (fun r hr => hoLt r (by simp [LimbOp.uses, hr])) hok.1.1.1
      have h2 := smArgOk_eval hla (fun r hr => hoLt r (by simp [LimbOp.uses, hr])) hok.1.1.2
      have h3 := smArgOk_eval hla (fun r hr => hoLt r (by simp [LimbOp.uses, hr])) hok.1.2
      have h4 := smArgOk_eval hla (fun r hr => hoLt r (by simp [LimbOp.uses, hr])) hok.2
      simp [smMapLimbOp, LimbOp.eval, h1, h2, h3, h4]

/-! ## Part 4: `buildStripMine4Func` block and statement layout lemmas -/

private theorem buildSM4_blocks_size (F : Func) (site : StripMine4Site) (hph : site.ph < F.blocks.size) :
    (buildStripMine4Func F site).blocks.size = F.blocks.size + 10 := by
  have hsome : ∃ phBlk, F.blocks[site.ph]? = some phBlk := ⟨F.blocks[site.ph], by simp [hph]⟩
  obtain ⟨phBlk, hphBlk⟩ := hsome
  simp [buildStripMine4Func, hphBlk, Array.size_append]

private theorem buildSM4_get_orig_ne (F : Func) (site : StripMine4Site)
    (hph : site.ph < F.blocks.size) {u : Label} (hu : u < F.blocks.size) (hne : u ≠ site.ph) :
    (buildStripMine4Func F site).blocks[u]? = F.blocks[u]? := by
  have hphBlk : F.blocks[site.ph]? = some F.blocks[site.ph] := by simp [hph]
  unfold buildStripMine4Func
  rw [hphBlk]; dsimp only
  have hsz : (F.blocks.set! site.ph { F.blocks[site.ph] with term := .jump { target := F.blocks.size, args := [] } }).size = F.blocks.size := by
    simp
  rw [Array.getElem?_append_left (by rw [hsz]; exact hu)]
  simp [Ne.symm hne]

private theorem buildSM4_get_orig_ph (F : Func) (site : StripMine4Site) {phBlk : Block}
    (hphBlk : F.blocks[site.ph]? = some phBlk) :
    (buildStripMine4Func F site).blocks[site.ph]? =
      some { phBlk with term := .jump { target := F.blocks.size, args := [] } } := by
  have hph : site.ph < F.blocks.size := (Array.getElem?_eq_some_iff.1 hphBlk).1
  unfold buildStripMine4Func
  rw [hphBlk]; dsimp only
  have hsz : (F.blocks.set! site.ph { phBlk with term := .jump { target := F.blocks.size, args := [] } }).size = F.blocks.size := by
    simp
  rw [Array.getElem?_append_left (by rw [hsz]; exact hph)]
  simp [hph]

private theorem buildSM4_get_extra (F : Func) (site : StripMine4Site)
    (hph : site.ph < F.blocks.size) (k : Nat) (hk : k < 10) :
    let n := F.blocks.size
    let ps := (F.blocks[site.h]?.map (·.params)).getD []
    let off := site.off
    let lim4Reg := smLim4Reg off
    let ps4 := (List.range ps.length).map (smParamReg off)
    let iv4Param := smParamReg off site.ivIdx
    let idx0Reg := smIdx0Reg off ps.length
    let ivNext4Reg := smIvNext4Reg off ps.length
    let minLim : Word := UInt64.ofNat (3 * site.step + 1)
    let subAmt : Word := UInt64.ofNat (3 * site.step)
    let minIvW : Word := UInt64.ofNat site.info.minIv
    let step4W : Word := UInt64.ofNat (4 * site.step)
    let prefixStmts : List Stmt :=
      if site.step == 2 then [.assign idx0Reg (.bin .shr .w64 (.v iv4Param) (.imm 1))] else []
    let laneStmts : List Stmt :=
      [0, 1, 2, 3].flatMap fun lane =>
        site.info.emitted.map (smEmitStmt ps site.ivIdx site.step site.info.ivMap site.info.nonIvDefs off lane)
    let tailIvStmt : Stmt := .assign ivNext4Reg (.bin .add .w64 (.v iv4Param) (.imm step4W))
    let backArgs4 : List Arg :=
      (List.range ps.length).map fun k =>
        if k == site.ivIdx then .v ivNext4Reg else .v (smParamReg off k)
    let extra : Array Block :=
      #[ { params := [], body := #[]
           term := .br .uge .w64 site.limAtPh (.imm minLim) { target := n + 1, args := [] } { target := n + 2, args := [] }
           cold := false },
         { params := [], body := #[.assign lim4Reg (.bin .sub .w64 site.limAtPh (.imm subAmt))]
           term := .br .ult .w64 (.v lim4Reg) (.imm smLim58) { target := n + 3, args := [] } { target := n + 4, args := [] }
           cold := false },
         { params := [], body := #[], term := .jump { target := site.h, args := site.initArgs }, cold := true },
         { params := [], body := #[]
           term := .br .uge .w64 site.ivInit (.imm minIvW) { target := n + 5, args := [] } { target := n + 6, args := [] }
           cold := false },
         { params := [], body := #[], term := .jump { target := site.h, args := site.initArgs }, cold := true },
         { params := [], body := #[], term := .jump { target := n + 7, args := site.initArgs }, cold := false },
         { params := [], body := #[], term := .jump { target := site.h, args := site.initArgs }, cold := true },
         { params := ps4, body := #[]
           term := .br .ult .w64 (.v iv4Param) (.v lim4Reg) { target := n + 8, args := [] } { target := n + 9, args := [] }
           cold := false },
         { params := [], body := (prefixStmts ++ laneStmts ++ [tailIvStmt]).toArray
           term := .jump { target := n + 7, args := backArgs4 }, cold := false },
         { params := [], body := #[], term := .jump { target := site.h, args := ps4.map .v }, cold := false } ]
    (buildStripMine4Func F site).blocks[n + k]? = extra[k]? := by
  have hphBlk : F.blocks[site.ph]? = some F.blocks[site.ph] := by simp [hph]
  unfold buildStripMine4Func
  rw [hphBlk]; dsimp only
  have hsz : (F.blocks.set! site.ph { F.blocks[site.ph] with term := .jump { target := F.blocks.size, args := [] } }).size = F.blocks.size := by
    simp
  rw [Array.getElem?_append_right (by rw [hsz]; omega)]
  simp

private theorem buildSM4_get_g0 (F : Func) (site : StripMine4Site) (hph : site.ph < F.blocks.size) :
    (buildStripMine4Func F site).blocks[F.blocks.size]? =
      some { params := [], body := #[]
             term := .br .uge .w64 site.limAtPh (.imm (UInt64.ofNat (3 * site.step + 1)))
               { target := F.blocks.size + 1, args := [] } { target := F.blocks.size + 2, args := [] }
             cold := false } := by
  simpa using buildSM4_get_extra F site hph 0 (by omega)

private theorem buildSM4_get_g1 (F : Func) (site : StripMine4Site) (hph : site.ph < F.blocks.size) :
    (buildStripMine4Func F site).blocks[F.blocks.size + 1]? =
      some { params := []
             body := #[.assign (smLim4Reg site.off) (.bin .sub .w64 site.limAtPh (.imm (UInt64.ofNat (3 * site.step))))]
             term := .br .ult .w64 (.v (smLim4Reg site.off)) (.imm smLim58)
               { target := F.blocks.size + 3, args := [] } { target := F.blocks.size + 4, args := [] }
             cold := false } := by
  simpa using buildSM4_get_extra F site hph 1 (by omega)

private theorem buildSM4_get_hopOrig0 (F : Func) (site : StripMine4Site) (hph : site.ph < F.blocks.size) :
    (buildStripMine4Func F site).blocks[F.blocks.size + 2]? =
      some { params := [], body := #[], term := .jump { target := site.h, args := site.initArgs }, cold := true } := by
  simpa using buildSM4_get_extra F site hph 2 (by omega)

private theorem buildSM4_get_g2 (F : Func) (site : StripMine4Site) (hph : site.ph < F.blocks.size) :
    (buildStripMine4Func F site).blocks[F.blocks.size + 3]? =
      some { params := [], body := #[]
             term := .br .uge .w64 site.ivInit (.imm (UInt64.ofNat site.info.minIv))
               { target := F.blocks.size + 5, args := [] } { target := F.blocks.size + 6, args := [] }
             cold := false } := by
  simpa using buildSM4_get_extra F site hph 3 (by omega)

private theorem buildSM4_get_hopOrig1 (F : Func) (site : StripMine4Site) (hph : site.ph < F.blocks.size) :
    (buildStripMine4Func F site).blocks[F.blocks.size + 4]? =
      some { params := [], body := #[], term := .jump { target := site.h, args := site.initArgs }, cold := true } := by
  simpa using buildSM4_get_extra F site hph 4 (by omega)

private theorem buildSM4_get_hopFast (F : Func) (site : StripMine4Site) (hph : site.ph < F.blocks.size) :
    (buildStripMine4Func F site).blocks[F.blocks.size + 5]? =
      some { params := [], body := #[], term := .jump { target := F.blocks.size + 7, args := site.initArgs }, cold := false } := by
  simpa using buildSM4_get_extra F site hph 5 (by omega)

private theorem buildSM4_get_hopOrig2 (F : Func) (site : StripMine4Site) (hph : site.ph < F.blocks.size) :
    (buildStripMine4Func F site).blocks[F.blocks.size + 6]? =
      some { params := [], body := #[], term := .jump { target := site.h, args := site.initArgs }, cold := true } := by
  simpa using buildSM4_get_extra F site hph 6 (by omega)

private theorem buildSM4_get_h4 (F : Func) (site : StripMine4Site) (hph : site.ph < F.blocks.size)
    {hBlk : Block} (hh : F.blocks[site.h]? = some hBlk) :
    (buildStripMine4Func F site).blocks[F.blocks.size + 7]? =
      some { params := (List.range hBlk.params.length).map (smParamReg site.off), body := #[]
             term := .br .ult .w64 (.v (smParamReg site.off site.ivIdx)) (.v (smLim4Reg site.off))
               { target := F.blocks.size + 8, args := [] } { target := F.blocks.size + 9, args := [] }
             cold := false } := by
  have h := buildSM4_get_extra F site hph 7 (by omega)
  simpa [hh] using h

private theorem buildSM4_get_fastBody (F : Func) (site : StripMine4Site) (hph : site.ph < F.blocks.size)
    {hBlk : Block} (hh : F.blocks[site.h]? = some hBlk) :
    (buildStripMine4Func F site).blocks[F.blocks.size + 8]? =
      some { params := []
             body := ((if site.step == 2 then
                 [Stmt.assign (smIdx0Reg site.off hBlk.params.length)
                   (.bin .shr .w64 (.v (smParamReg site.off site.ivIdx)) (.imm 1))] else []) ++
               ([0, 1, 2, 3].flatMap fun lane =>
                 site.info.emitted.map (smEmitStmt hBlk.params site.ivIdx site.step site.info.ivMap site.info.nonIvDefs site.off lane)) ++
               [Stmt.assign (smIvNext4Reg site.off hBlk.params.length)
                 (.bin .add .w64 (.v (smParamReg site.off site.ivIdx)) (.imm (UInt64.ofNat (4 * site.step))))]).toArray
             term := .jump {
               target := F.blocks.size + 7
               args := (List.range hBlk.params.length).map fun k =>
                 if k == site.ivIdx then .v (smIvNext4Reg site.off hBlk.params.length) else .v (smParamReg site.off k) }
             cold := false } := by
  have h := buildSM4_get_extra F site hph 8 (by omega)
  simpa [hh] using h

private theorem buildSM4_get_hopTail (F : Func) (site : StripMine4Site) (hph : site.ph < F.blocks.size)
    {hBlk : Block} (hh : F.blocks[site.h]? = some hBlk) :
    (buildStripMine4Func F site).blocks[F.blocks.size + 9]? =
      some { params := [], body := #[]
             term := .jump { target := site.h, args := ((List.range hBlk.params.length).map (smParamReg site.off)).map .v }
             cold := false } := by
  have h := buildSM4_get_extra F site hph 9 (by omega)
  simpa [hh] using h

private theorem flatMap_lanes_getElem? {α : Type} (f : Nat → List α) (L : Nat)
    (hlen : ∀ l, l < 4 → (f l).length = L) {lane j : Nat} (hlane : lane < 4) (hj : j < L) :
    ([0, 1, 2, 3].flatMap f)[lane * L + j]? = (f lane)[j]? := by
  have h0 := hlen 0 (by omega)
  have h1 := hlen 1 (by omega)
  have h2 := hlen 2 (by omega)
  have h3 := hlen 3 (by omega)
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have hcase : lane = 0 ∨ lane = 1 ∨ lane = 2 ∨ lane = 3 := by omega
  rcases hcase with rfl | rfl | rfl | rfl
  · simp only [Nat.zero_mul, Nat.zero_add]
    rw [List.getElem?_append_left (by omega)]
  · simp only [Nat.one_mul]
    rw [List.getElem?_append_right (by omega), List.getElem?_append_left (by omega)]
    congr 1; omega
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
      List.getElem?_append_left (by omega)]
    congr 1; omega
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
      List.getElem?_append_right (by omega)]
    congr 1; omega

private theorem flatMap_lanes_length {α : Type} (f : Nat → List α) (L : Nat)
    (hlen : ∀ l, l < 4 → (f l).length = L) :
    ([0, 1, 2, 3].flatMap f).length = 4 * L := by
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
    hlen 0 (by omega), hlen 1 (by omega), hlen 2 (by omega), hlen 3 (by omega)]
  omega

/-! ## Part 5: Unpacking `checkStripMine4Site` and `PotentialForward` simulation -/

/-- Structured facts extracted from `checkStripMine4Site F ph h b ivIdx step = some site`. -/
private structure SmSiteFacts (F : Func) (site : StripMine4Site) : Prop where
  hstep : site.step = 1 ∨ site.step = 2
  hh_pos : 0 < site.h
  hph_lt : site.ph < site.h
  hh_lt : site.h < site.b
  hb_lt : site.b < F.blocks.size
  hphBlk : F.blocks[site.ph]? = some F.blocks[site.ph]!
  hhBlk : F.blocks[site.h]? = some F.blocks[site.h]!
  hbBlk : F.blocks[site.b]? = some F.blocks[site.b]!
  hhBody : F.blocks[site.h]!.body = #[]
  hbParams : F.blocks[site.b]!.params = []
  hnd : vregsNoDup F.blocks[site.h]!.params = true
  hiv : F.blocks[site.h]!.params[site.ivIdx]? = some site.iv
  hphTerm : F.blocks[site.ph]!.term = .jump { target := site.h, args := site.initArgs }
  heInitLen : site.initArgs.length = F.blocks[site.h]!.params.length
  hivInit : site.initArgs[site.ivIdx]? = some site.ivInit
  hhTerm : F.blocks[site.h]!.term =
    .br .ult .w64 (.v site.iv) site.limArg { target := site.b, args := [] } site.exitEdge
  hexitNeH : site.exitEdge.target ≠ site.h
  hexitNeB : site.exitEdge.target ≠ site.b
  hexitLt : site.exitEdge.target < F.blocks.size
  hbTerm : ∃ backArgs : List Arg,
    F.blocks[site.b]!.term = .jump { target := site.h, args := backArgs } ∧
    backArgs.length = F.blocks[site.h]!.params.length ∧
    backArgs[site.ivIdx]? = some (.v site.ivNext) ∧
    (∀ k, k < F.blocks[site.h]!.params.length → k ≠ site.ivIdx →
      ∀ pk, F.blocks[site.h]!.params[k]? = some pk → backArgs[k]? = some (.v pk))
  hlimSpec : match site.limArg with
    | .imm k => site.limAtPh = .imm k
    | .v r =>
        r ≠ site.iv ∧ (collectBodyDefs F.blocks[site.b]!).contains r = false ∧
        match listIndexOf F.blocks[site.h]!.params r with
        | some k => site.initArgs[k]? = some site.limAtPh
        | none => site.limAtPh = .v r
  husesDisj : ∀ u, u < F.blocks.size → u ≠ site.b →
    ∀ blk, F.blocks[u]? = some blk → blockUsesDisjoint blk (collectBodyDefs F.blocks[site.b]!) = true
  hoffPos : 0 < site.off
  hoffLt : funcRegsLt F site.off = true
  hinfo : analyzeStripMine4Body F.blocks[site.h]!.params site.ivIdx site.iv site.step
    (collectBodyDefs F.blocks[site.b]!) site.off F.blocks[site.b]!.body.toList = some site.info
  hemNonEmpty : 0 < site.info.emitted.length
  hminIvLe : site.info.minIv ≤ 16
  hivNextMap : site.info.ivMap.get? site.ivNext = some (.ivOff (site.step : Int))

private abbrev SmSiteFacts.phBlk {F : Func} {site : StripMine4Site} (_ : SmSiteFacts F site) : Block :=
  F.blocks[site.ph]!

private abbrev SmSiteFacts.hBlk {F : Func} {site : StripMine4Site} (_ : SmSiteFacts F site) : Block :=
  F.blocks[site.h]!

private abbrev SmSiteFacts.bBlk {F : Func} {site : StripMine4Site} (_ : SmSiteFacts F site) : Block :=
  F.blocks[site.b]!

private theorem array_getElem!_of_getElem? {α : Type} [Inhabited α] {a : Array α} {i : Nat} {x : α}
    (h : a[i]? = some x) : a[i]! = x := by
  obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.1 h
  simp [hlt]

private theorem opt_guard_bind_some {α : Type} {c : Bool} {k : Unit → Option α} {v : α}
    (h : ((guard (c = true) : Option Unit) >>= k) = some v) :
    c = true ∧ k () = some v := by
  by_cases hc : c = true
  · simp [guard, hc] at h; exact ⟨hc, h⟩
  · simp [guard, Alternative.failure, hc] at h

private theorem opt_guard_bind_prop {α : Type} {p : Prop} [Decidable p] {k : Unit → Option α} {v : α}
    (h : ((guard p : Option Unit) >>= k) = some v) :
    p ∧ k () = some v := by
  by_cases hp : p
  · simp [guard, hp] at h; exact ⟨hp, h⟩
  · simp [guard, Alternative.failure, hp] at h

private theorem opt_bind_some {α β : Type} {x : Option α} {k : α → Option β} {v : β}
    (h : (x >>= k) = some v) : ∃ a, x = some a ∧ k a = some v := by
  cases x with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

private theorem opt_ite_some_bind {α : Type} {c : Bool} {x : Option α} {v : α}
    (h : (if c = true then x else none) = some v) :
    c = true ∧ x = some v := by
  by_cases hc : c = true
  · simp [hc] at h; exact ⟨hc, h⟩
  · simp [hc] at h

private theorem opt_ite_none_left {α : Type} {c : Bool} {x : Option α} {v : α}
    (h : (if c = true then none else x) = some v) :
    c = false ∧ x = some v := by
  cases hc : c
  · rw [hc] at h; exact ⟨rfl, by simpa using h⟩
  · rw [hc] at h; simp at h

private theorem smSiteFacts_of_check {F : Func} {ph h b ivIdx step : Nat} {site : StripMine4Site}
    (hc : checkStripMine4Site F ph h b ivIdx step = some site) :
    SmSiteFacts F site := by
  unfold checkStripMine4Site at hc
  dsimp only at hc
  obtain ⟨hst, hc⟩ := opt_guard_bind_some hc
  obtain ⟨hord, hc⟩ := opt_guard_bind_some hc
  obtain ⟨phBlk, hphBlk, hc⟩ := opt_bind_some hc
  obtain ⟨hBlk, hhBlk, hc⟩ := opt_bind_some hc
  obtain ⟨bBlk, hbBlk, hc⟩ := opt_bind_some hc
  obtain ⟨hbh, hc⟩ := opt_guard_bind_some hc
  obtain ⟨hnd, hc⟩ := opt_guard_bind_some hc
  obtain ⟨iv, hiv, hc⟩ := opt_bind_some hc
  cases hphTerm : phBlk.term with
  | jump eInit =>
      rw [hphTerm] at hc; dsimp only at hc
      obtain ⟨heInitTgt, hc⟩ := opt_ite_some_bind hc
      obtain ⟨_, heq, hc⟩ := opt_bind_some hc; cases heq
      obtain ⟨heInitLen, hc⟩ := opt_guard_bind_some hc
      obtain ⟨ivInit, hivInit, hc⟩ := opt_bind_some hc
      cases hhTerm : hBlk.term with
      | br c w a1 limArg eT eF =>
          rw [hhTerm] at hc
          cases c <;> try (cases hc)
          cases w <;> try (cases hc)
          cases a1 <;> try (cases hc)
          rename_i iv'
          obtain ⟨hbrOk, hc⟩ := opt_ite_some_bind hc
          obtain ⟨_, heq, hc⟩ := opt_bind_some hc; cases heq
          cases hbTerm : bBlk.term with
          | jump eBack =>
              rw [hbTerm] at hc; dsimp only at hc
              obtain ⟨heBackTgt, hc⟩ := opt_ite_some_bind hc
              obtain ⟨_, heq, hc⟩ := opt_bind_some hc; cases heq
              obtain ⟨heBackLen, hc⟩ := opt_guard_bind_some hc
              cases heBackIv : eBack.args[ivIdx]? with
              | none => rw [heBackIv] at hc; cases hc
              | some aiv =>
                  rw [heBackIv] at hc
                  cases aiv with
                  | imm _ => cases hc
                  | v ivNext =>
                      obtain ⟨_, heq, hc⟩ := opt_bind_some hc; cases heq
                      obtain ⟨hinvOk, hc⟩ := opt_guard_bind_some hc
                      have hlimCase : ∃ limAtPh,
                          (match limArg with
                           | .imm k => limAtPh = .imm k
                           | .v r => r ≠ iv ∧ (collectBodyDefs bBlk).contains r = false ∧
                               match listIndexOf hBlk.params r with
                               | some k => eInit.args[k]? = some limAtPh
                               | none => limAtPh = .v r) ∧
                          (((guard (((List.range F.blocks.size).all fun u =>
                              if u == b then true else match F.blocks[u]? with
                              | some blk => blockUsesDisjoint blk (collectBodyDefs bBlk) | none => false) = true) : Option Unit) >>= fun _ =>
                            (guard ((decide (0 < nextFreshVReg F) && funcRegsLt F (nextFreshVReg F)) = true) : Option Unit) >>= fun _ =>
                              (analyzeStripMine4Body hBlk.params ivIdx iv step (collectBodyDefs bBlk) (nextFreshVReg F) bBlk.body.toList) >>= fun info =>
                                (guard ((!info.emitted.isEmpty) = true) : Option Unit) >>= fun _ =>
                                  (guard (info.minIv ≤ 16) : Option Unit) >>= fun _ =>
                                    (guard ((info.ivMap.get? ivNext == some (.ivOff (step : Int))) = true) : Option Unit) >>= fun _ =>
                                      some { ph, h, b, ivIdx, iv, step, limArg, limAtPh, initArgs := eInit.args, ivInit, exitEdge := eF, ivNext, off := nextFreshVReg F, info }) = some site) := by
                        cases limArg with
                        | imm k =>
                            obtain ⟨_, heq, hc'⟩ := opt_bind_some hc; cases heq
                            exact ⟨.imm k, rfl, hc'⟩
                        | v r =>
                            dsimp only at hc
                            obtain ⟨hokR, hc'⟩ := opt_ite_none_left hc
                            simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hokR
                            cases hli : listIndexOf hBlk.params r with
                            | none =>
                                rw [hli] at hc'
                                obtain ⟨_, heq, hc''⟩ := opt_bind_some hc'; cases heq
                                exact ⟨.v r, ⟨hokR.1, hokR.2, by rw [hli]⟩, hc''⟩
                            | some k =>
                                rw [hli] at hc'
                                obtain ⟨la, hla, hc''⟩ := opt_bind_some hc'
                                exact ⟨la, ⟨hokR.1, hokR.2, by rw [hli]; exact hla⟩, hc''⟩
                      obtain ⟨limAtPh, hlimSpec', hc⟩ := hlimCase
                      obtain ⟨husesDisj, hc⟩ := opt_guard_bind_some hc
                      obtain ⟨hoffOk, hc⟩ := opt_guard_bind_some hc
                      obtain ⟨info, hinfo, hc⟩ := opt_bind_some hc
                      obtain ⟨hemNe, hc⟩ := opt_guard_bind_some hc
                      obtain ⟨hminLe, hc⟩ := opt_guard_bind_prop hc
                      obtain ⟨hivNextMap, hc⟩ := opt_guard_bind_some hc
                      simp only [Option.some.injEq] at hc
                      subst hc
                      simp only [Bool.or_eq_true, beq_iff_eq] at hst
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hord
                      obtain ⟨⟨⟨hh0, hphh⟩, hhb⟩, hbn⟩ := hord
                      simp only [Bool.and_eq_true, Array.isEmpty_iff, List.isEmpty_iff] at hbh
                      simp only [beq_iff_eq] at heInitTgt heInitLen heBackTgt heBackLen hivNextMap
                      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, List.isEmpty_iff, decide_eq_true_eq] at hbrOk
                      obtain ⟨⟨⟨⟨⟨rfl, htgt⟩, hargs⟩, hneH⟩, hneB⟩, hlt⟩ := hbrOk
                      have heTeq : eT = { target := b, args := [] } := by
                        cases eT; simp only at htgt hargs; subst htgt; subst hargs; rfl
                      subst heTeq
                      have heInitEq : eInit = { target := h, args := eInit.args } := by
                        cases eInit; simp only at heInitTgt; subst heInitTgt; rfl
                      have heBackEq : eBack = { target := h, args := eBack.args } := by
                        cases eBack; simp only at heBackTgt; subst heBackTgt; rfl
                      have hphEq : F.blocks[ph]! = phBlk := array_getElem!_of_getElem? hphBlk
                      have hhEq : F.blocks[h]! = hBlk := array_getElem!_of_getElem? hhBlk
                      have hbEq : F.blocks[b]! = bBlk := array_getElem!_of_getElem? hbBlk
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hoffOk
                      simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff] at hemNe
                      refine {
                        hstep := hst, hh_pos := hh0, hph_lt := hphh, hh_lt := hhb, hb_lt := hbn,
                        hphBlk := by rw [hphEq]; exact hphBlk,
                        hhBlk := by rw [hhEq]; exact hhBlk,
                        hbBlk := by rw [hbEq]; exact hbBlk,
                        hhBody := by rw [hhEq]; exact hbh.1,
                        hbParams := by rw [hbEq]; exact hbh.2,
                        hnd := by rw [hhEq]; exact hnd,
                        hiv := by rw [hhEq]; exact hiv,
                        hphTerm := by rw [hphEq, hphTerm, heInitEq],
                        heInitLen := by rw [hhEq]; exact heInitLen,
                        hivInit,
                        hhTerm := by rw [hhEq]; exact hhTerm,
                        hexitNeH := hneH, hexitNeB := hneB, hexitLt := hlt,
                        hbTerm := ⟨eBack.args, by rw [hbEq, hbTerm, heBackEq],
                          by rw [hhEq]; exact heBackLen, heBackIv, by
                            rw [hhEq]
                            intro k hk hne pk hpk
                            simp only [List.all_eq_true, List.mem_range] at hinvOk
                            have := hinvOk k hk
                            simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte, hpk] at this
                            cases hg : eBack.args[k]? <;> simp [hg] at this
                            rename_i ak; cases ak <;> simp at this; subst this; rfl⟩,
                        hlimSpec := by rw [hbEq, hhEq]; exact hlimSpec',
                        husesDisj := by
                          rw [hbEq]
                          intro u hu hne blk hblk
                          simp only [List.all_eq_true, List.mem_range] at husesDisj
                          have := husesDisj u hu
                          simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte, hblk] at this
                          exact this,
                        hoffPos := hoffOk.1, hoffLt := hoffOk.2,
                        hinfo := by rw [hhEq, hbEq]; exact hinfo,
                        hemNonEmpty := by cases h : info.emitted with | nil => exact absurd h hemNe | cons _ _ => simp,
                        hminIvLe := hminLe, hivNextMap
                      }
          | _ => rw [hbTerm] at hc; cases hc
      | _ => rw [hhTerm] at hc; cases hc
  | _ => rw [hphTerm] at hc; cases hc

/-- Collects all registers defined in the first `k` statements of `blk.body`. -/
private def defsBefore (blk : Block) (k : Nat) : List VReg :=
  (blk.body.toList.take k).flatMap Stmt.defs

private theorem funcRegsLt_block {F : Func} {off : VReg} (h : funcRegsLt F off = true)
    {u : Label} {blk : Block} (hb : F.blocks[u]? = some blk) :
    (∀ x ∈ blk.params, x < off) ∧
    (∀ s ∈ blk.body.toList, (∀ x ∈ s.defs, x < off) ∧ (∀ x ∈ s.uses, x < off)) ∧
    (∀ x ∈ blk.term.defs, x < off) ∧
    (∀ x ∈ blk.term.uses, x < off) ∧
    (∀ x ∈ blk.term.edgeUses, x < off) := by
  simp only [funcRegsLt, blockRegsLt, listLt, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  have hmem : blk ∈ F.blocks.toList := Array.mem_toList_iff.2 (Array.mem_of_getElem? hb)
  have hblk := h.2 blk hmem
  exact ⟨hblk.1.1.1.1, fun s hs => ⟨(hblk.1.1.1.2 s hs).2, (hblk.1.1.1.2 s hs).1⟩,
    hblk.1.2, hblk.1.1.2, hblk.2⟩

private theorem sm_block_stmt_uses_ok {F : Func} {site : StripMine4Site} (sf : SmSiteFacts F site)
    {k : Nat} {s : Stmt} (hs : sf.bBlk.body[k]? = some s) :
    ∀ x ∈ s.uses, (collectBodyDefs sf.bBlk).contains x = false ∨ x ∈ defsBefore sf.bBlk k := by
  have htake : sf.bBlk.body.toList = sf.bBlk.body.toList.take k ++ s :: sf.bBlk.body.toList.drop (k + 1) := by
    have hget : sf.bBlk.body.toList[k]? = some s := by simpa using hs
    have hlt : k < sf.bBlk.body.toList.length := (List.getElem?_eq_some_iff.1 hget).1
    have heq : sf.bBlk.body.toList[k]'hlt = s := (List.getElem?_eq_some_iff.1 hget).2
    have hdrop : sf.bBlk.body.toList.drop k = s :: sf.bBlk.body.toList.drop (k + 1) := by
      rw [List.drop_eq_getElem_cons hlt, heq]
    rw [← hdrop, List.take_append_drop]
  have hinfo := sf.hinfo
  unfold analyzeStripMine4Body at hinfo
  rw [htake] at hinfo
  obtain ⟨ivMapP, minIvP, nonIvP, revEmP, hpref, hsuff⟩ := analyzeGo_append _ _ _ _ _ _ _ hinfo
  -- Every register in `ivMapP` (except `iv`) or `nonIvP` was defined in `take k`
  have hprefDefs : ∀ (pref : List Stmt) (ivM : Src.NatMap IvExpr) (mI : Nat) (nI : Src.NatSet) (rE : List Stmt)
      (ivM' : Src.NatMap IvExpr) (mI' : Nat) (nI' : Src.NatSet) (rE' : List Stmt),
      smPrefixStep sf.hBlk.params (Src.NatSet.ofList sf.hBlk.params) site.ivIdx site.iv site.step
        (collectBodyDefs sf.bBlk) site.off (ivM, mI, nI, rE) pref = some (ivM', mI', nI', rE') →
      (∀ y, ivM'.contains y = true → ivM.contains y = true ∨ y ∈ pref.flatMap Stmt.defs) ∧
      (∀ y, nI'.contains y = true → nI.contains y = true ∨ y ∈ pref.flatMap Stmt.defs) := by
    intro pref
    induction pref with
    | nil =>
        intro _ _ _ _ _ _ _ _ h; simp [smPrefixStep] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h; exact ⟨fun _ h => .inl h, fun _ h => .inl h⟩
    | cons s0 rest ih =>
        intro ivM mI nI rE ivM' mI' nI' rE' h
        simp only [smPrefixStep] at h
        cases s0 with
        | call _ _ _ => cases h
        | assign y rhs =>
            dsimp only at h
            split at h
            · cases h
            · cases hcl : classifyIvRhs site.step site.iv ivM mI rhs with
              | some pair =>
                  rw [hcl] at h; dsimp only at h
                  obtain ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ h
                  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
                  · rcases h1 z hz with hz' | hz'
                    · rw [sm_natMap_contains_insert] at hz'
                      simp only [Bool.or_eq_true, beq_iff_eq] at hz'
                      rcases hz' with rfl | hz'
                      · exact .inr (by simp [Stmt.defs])
                      · exact .inl hz'
                    · exact .inr (by simp [hz'])
                  · rcases h2 z hz with hz' | hz'
                    · exact .inl hz'
                    · exact .inr (by simp [hz'])
              | none =>
                  rw [hcl] at h; dsimp only at h
                  split at h
                  · obtain ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ h
                    refine ⟨fun z hz => (h1 z hz).imp id (fun hmem => by simp [hmem]), fun z hz => ?_⟩
                    rcases h2 z hz with hz' | hz'
                    · rw [sm_natSet_contains_insert] at hz'
                      simp only [Bool.or_eq_true, beq_iff_eq] at hz'
                      rcases hz' with rfl | hz'
                      · exact .inr (by simp [Stmt.defs])
                      · exact .inl hz'
                    · exact .inr (by simp [hz'])
                  · cases h
        | limb r1 r2 op =>
            dsimp only at h
            split at h
            · cases h
            · split at h
              · obtain ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ h
                refine ⟨fun z hz => (h1 z hz).imp id (fun hmem => by simp [hmem]), fun z hz => ?_⟩
                rcases h2 z hz with hz' | hz'
                · rw [sm_natSet_contains_insert, sm_natSet_contains_insert] at hz'
                  simp only [Bool.or_eq_true, beq_iff_eq] at hz'
                  rcases hz' with rfl | rfl | hz'
                  · exact .inr (by simp [Stmt.defs])
                  · exact .inr (by simp [Stmt.defs])
                  · exact .inl hz'
                · exact .inr (by simp [hz'])
              · cases h
        | store w m val =>
            dsimp only at h
            split at h
            · obtain ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ h
              exact ⟨fun z hz => (h1 z hz).imp id (fun hmem => by simp [hmem]),
                     fun z hz => (h2 z hz).imp id (fun hmem => by simp [hmem])⟩
            · cases h
  obtain ⟨hdomIvP, hdomNonP⟩ := hprefDefs _ _ _ _ _ _ _ _ _ hpref
  -- Also `iv` is not in `collectBodyDefs sf.bBlk` because `analyzeStripMine4Body` rejects defining any `x ∈ ps`
  have hivNotB : (collectBodyDefs sf.bBlk).contains site.iv = false := by
    have hpsNotDef : ∀ (ss : List Stmt) (ivM : Src.NatMap IvExpr) (mI : Nat) (nI : Src.NatSet) (rE : List Stmt) (inf : StripMine4BodyInfo),
        analyzeStripMine4BodyGo sf.hBlk.params (Src.NatSet.ofList sf.hBlk.params) site.ivIdx site.iv site.step
          (collectBodyDefs sf.bBlk) site.off ivM mI nI rE ss = some inf →
        ∀ st ∈ ss, ∀ y ∈ st.defs, (Src.NatSet.ofList sf.hBlk.params).contains y = false := by
      intro ss
      induction ss with
      | nil => intro _ _ _ _ _ _ _ h; cases h
      | cons s0 rest ih =>
          intro ivM mI nI rE inf h st hst y hy
          simp only [analyzeStripMine4BodyGo] at h
          cases s0 with
          | call _ _ _ => cases h
          | assign z rhs =>
              dsimp only at h; split at h
              · cases h
              · rename_i hf
                simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hf
                rcases List.mem_cons.1 hst with rfl | hrest
                · simp only [Stmt.defs, List.mem_singleton] at hy; subst hy; exact hf.1.1
                · cases hcl : classifyIvRhs site.step site.iv ivM mI rhs with
                  | some pair => rw [hcl] at h; exact ih _ _ _ _ _ h st hrest y hy
                  | none =>
                      rw [hcl] at h; dsimp only at h; split at h
                      · exact ih _ _ _ _ _ h st hrest y hy
                      · cases h
          | limb r1 r2 op =>
              dsimp only at h; split at h
              · cases h
              · rename_i hf
                simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hf
                rcases List.mem_cons.1 hst with rfl | hrest
                · simp only [Stmt.defs, List.mem_cons, List.not_mem_nil, or_false] at hy
                  rcases hy with rfl | rfl
                  · exact hf.1.1.1.1.1.2
                  · exact hf.1.1.1.1.2
                · split at h
                  · exact ih _ _ _ _ _ h st hrest y hy
                  · cases h
          | store w m val =>
              dsimp only at h; split at h
              · rcases List.mem_cons.1 hst with rfl | hrest
                · simp [Stmt.defs] at hy
                · exact ih _ _ _ _ _ h st hrest y hy
              · cases h
    cases hc : (collectBodyDefs sf.bBlk).contains site.iv
    · rfl
    · obtain ⟨st, hst, hivd⟩ := (sm_collectBodyDefs_contains sf.bBlk site.iv).1 hc
      have hnot := hpsNotDef _ _ _ _ _ _ sf.hinfo st hst site.iv hivd
      have hmem : site.iv ∈ sf.hBlk.params := List.mem_of_getElem? sf.hiv
      have := (sm_natSet_ofList_contains sf.hBlk.params site.iv).2 hmem
      rw [hnot] at this; cases this
  have hfromIv : ∀ x, ivMapP.contains x = true →
      (collectBodyDefs sf.bBlk).contains x = false ∨ x ∈ defsBefore sf.bBlk k := by
    intro x hx
    rcases hdomIvP x hx with hx0 | hdef
    · rw [sm_natMap_contains_insert] at hx0
      simp only [Bool.or_eq_true, beq_iff_eq] at hx0
      rcases hx0 with rfl | hf
      · exact .inl hivNotB
      · simp [Src.NatMap.contains, Src.NatMap.get?] at hf
    · exact .inr hdef
  have hfromNon : ∀ x, nonIvP.contains x = true → x ∈ defsBefore sf.bBlk k := by
    intro x hx
    rcases hdomNonP x hx with hx0 | hdef
    · simp [sm_natSet_contains_leaf] at hx0
    · exact hdef
  have hfromArg : ∀ a : Arg, smArgOk ivMapP (collectBodyDefs sf.bBlk) nonIvP a = true →
      ∀ x ∈ a.uses, (collectBodyDefs sf.bBlk).contains x = false ∨ x ∈ defsBefore sf.bBlk k := by
    intro a hok x hx
    cases a with
    | imm _ => simp [Arg.uses, Arg.vreg?] at hx
    | v y =>
        have hxy : x = y := by simpa [Arg.uses, Arg.vreg?] using hx
        subst hxy
        simp only [smArgOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hok
        rcases hok.2 with hnb | hni
        · exact .inl hnb
        · exact .inr (hfromNon x hni)
  have hfromAddr : ∀ (sw? : Option Width) (m : Addr),
      smAddrOk sf.hBlk.params site.ivIdx site.step ivMapP (collectBodyDefs sf.bBlk) nonIvP site.off sw? m = true →
      ∀ x ∈ m.uses, (collectBodyDefs sf.bBlk).contains x = false ∨ x ∈ defsBefore sf.bBlk k := by
    intro sw? m hok x hx
    simp only [smAddrOk, Bool.and_eq_true] at hok
    obtain ⟨⟨hbok, hiok⟩, _⟩ := hok
    rcases m with ⟨mb, mi, md⟩
    simp only [Addr.uses, List.mem_append] at hx
    dsimp only at hbok hiok
    rcases hx with hxb | hxi
    · cases mb with
      | none => simp at hxb
      | some b0 =>
          cases b0 with
          | ctx => simp [Base.uses] at hxb
          | v y =>
              have hxy : x = y := by simpa [Base.uses] using hxb
              subst hxy
              simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hbok
              rcases hbok.2 with hnb | hni
              · exact .inl hnb
              · exact .inr (hfromNon x hni)
    · cases mi with
      | none => simp at hxi
      | some xs =>
          obtain ⟨y, sc⟩ := xs
          have hxy : x = y := by simpa using hxi
          subst hxy
          dsimp only at hiok
          cases hgy : ivMapP.get? x with
          | some _ => exact hfromIv x (by simp [Src.NatMap.contains, hgy])
          | none =>
              rw [hgy] at hiok
              simp only [Bool.or_eq_true, Bool.not_eq_true'] at hiok
              rcases hiok with hnb | hni
              · exact .inl hnb
              · exact .inr (hfromNon x hni)
  have hfromRhs : ∀ rhs : Rhs,
      smRhsOk sf.hBlk.params site.ivIdx site.step ivMapP (collectBodyDefs sf.bBlk) nonIvP site.off rhs = true →
      ∀ x ∈ rhs.uses, (collectBodyDefs sf.bBlk).contains x = false ∨ x ∈ defsBefore sf.bBlk k := by
    intro rhs hok x hx
    cases rhs with
    | arg a => exact hfromArg a hok x (by simpa [Rhs.uses] using hx)
    | bin _ _ a b =>
        simp only [smRhsOk, Bool.and_eq_true] at hok
        simp only [Rhs.uses, List.mem_append] at hx
        rcases hx with h1 | h2
        · exact hfromArg a hok.1 x h1
        · exact hfromArg b hok.2 x h2
    | load _ _ m => exact hfromAddr none m hok x (by simpa [Rhs.uses] using hx)
    | addr m => exact hfromAddr none m hok x (by simpa [Rhs.uses] using hx)
    | select _ _ a b t f =>
        simp only [smRhsOk, Bool.and_eq_true] at hok
        simp only [Rhs.uses, List.mem_append] at hx
        rcases hx with ((h1 | h2) | h3) | h4
        · exact hfromArg a hok.1.1.1 x h1
        · exact hfromArg b hok.1.1.2 x h2
        · exact hfromArg t hok.1.2 x h3
        · exact hfromArg f hok.2 x h4
    | test _ _ a b =>
        simp only [smRhsOk, Bool.and_eq_true] at hok
        simp only [Rhs.uses, List.mem_append] at hx
        rcases hx with h1 | h2
        · exact hfromArg a hok.1 x h1
        · exact hfromArg b hok.2 x h2
    | bsr64 a => exact hfromArg a hok x (by simpa [Rhs.uses] using hx)
  -- Now inspect `hsuff` on `s :: drop (k + 1)`
  simp only [analyzeStripMine4BodyGo] at hsuff
  cases s with
  | call _ _ _ => cases hsuff
  | assign y rhs =>
      dsimp only at hsuff
      split at hsuff
      · cases hsuff
      · cases hcl : classifyIvRhs site.step site.iv ivMapP minIvP rhs with
        | some pair =>
            intro x hx
            simp only [Stmt.uses] at hx
            unfold classifyIvRhs at hcl
            split at hcl
            · rename_i z
              cases hgz : ivMapP.get? z <;> simp [hgz] at hcl
              have hxz : x = z := by simpa [Rhs.uses, Arg.uses, Arg.vreg?] using hx
              subst hxz; exact hfromIv x (by simp [Src.NatMap.contains, hgz])
            · rename_i z k0
              split at hcl
              · cases hgz : ivMapP.get? z <;> simp [hgz] at hcl
                have hxz : x = z := by simpa [Rhs.uses, Arg.uses, Arg.vreg?] using hx
                subst hxz; exact hfromIv x (by simp [Src.NatMap.contains, hgz])
              · cases hcl
            · rename_i k0 z
              split at hcl
              · cases hgz : ivMapP.get? z <;> simp [hgz] at hcl
                have hxz : x = z := by simpa [Rhs.uses, Arg.uses, Arg.vreg?] using hx
                subst hxz; exact hfromIv x (by simp [Src.NatMap.contains, hgz])
              · cases hcl
            · rename_i z k0
              split at hcl
              · cases hgz : ivMapP.get? z <;> simp [hgz] at hcl
                have hxz : x = z := by simpa [Rhs.uses, Arg.uses, Arg.vreg?] using hx
                subst hxz; exact hfromIv x (by simp [Src.NatMap.contains, hgz])
              · cases hcl
            · rename_i z k0
              split at hcl
              · cases hgz : ivMapP.get? z <;> simp [hgz] at hcl
                have hxz : x = z := by simpa [Rhs.uses, Arg.uses, Arg.vreg?] using hx
                subst hxz; exact hfromIv x (by simp [Src.NatMap.contains, hgz])
              · cases hcl
            · rename_i r cval tval r2
              split at hcl
              · rename_i hrc
                simp only [Bool.and_eq_true, beq_iff_eq] at hrc
                cases hgr2 : ivMapP.get? r2 <;> simp [hgr2] at hcl
                have hx' : x = r ∨ x = r2 := by simpa [Rhs.uses, Arg.uses, Arg.vreg?] using hx
                rcases hx' with rfl | rfl
                · rw [hrc.1]; exact .inl hivNotB
                · exact hfromIv x (by simp [Src.NatMap.contains, hgr2])
              · cases hcl
            · cases hcl
        | none =>
            rw [hcl] at hsuff; dsimp only at hsuff
            split at hsuff
            · rename_i hok
              intro x hx; exact hfromRhs rhs hok x (by simpa [Stmt.uses] using hx)
            · cases hsuff
  | limb r1 r2 op =>
      dsimp only at hsuff
      split at hsuff
      · cases hsuff
      · split at hsuff
        · rename_i hok
          intro x hx
          simp only [Stmt.uses] at hx
          cases op with
          | mulWide64 a b =>
              simp only [smLimbOpOk, Bool.and_eq_true] at hok
              simp only [LimbOp.uses, List.mem_append] at hx
              rcases hx with h1 | h2
              · exact hfromArg a hok.1 x h1
              · exact hfromArg b hok.2 x h2
          | divWide64 hi lo d =>
              simp only [smLimbOpOk, Bool.and_eq_true] at hok
              simp only [LimbOp.uses, List.mem_append] at hx
              rcases hx with (h1 | h2) | h3
              · exact hfromArg hi hok.1.1 x h1
              · exact hfromArg lo hok.1.2 x h2
              · exact hfromArg d hok.2 x h3
          | addCarry64 a b c =>
              simp only [smLimbOpOk, Bool.and_eq_true] at hok
              simp only [LimbOp.uses, List.mem_append] at hx
              rcases hx with (h1 | h2) | h3
              · exact hfromArg a hok.1.1 x h1
              · exact hfromArg b hok.1.2 x h2
              · exact hfromArg c hok.2 x h3
          | subBorrow64 a b c =>
              simp only [smLimbOpOk, Bool.and_eq_true] at hok
              simp only [LimbOp.uses, List.mem_append] at hx
              rcases hx with (h1 | h2) | h3
              · exact hfromArg a hok.1.1 x h1
              · exact hfromArg b hok.1.2 x h2
              · exact hfromArg c hok.2 x h3
          | mulAddCarry64 a b acc c =>
              simp only [smLimbOpOk, Bool.and_eq_true] at hok
              simp only [LimbOp.uses, List.mem_append] at hx
              rcases hx with ((h1 | h2) | h3) | h4
              · exact hfromArg a hok.1.1.1 x h1
              · exact hfromArg b hok.1.1.2 x h2
              · exact hfromArg acc hok.1.2 x h3
              · exact hfromArg c hok.2 x h4
        · cases hsuff
  | store w m val =>
      dsimp only at hsuff
      split at hsuff
      · rename_i hok
        simp only [Bool.and_eq_true] at hok
        intro x hx
        simp only [Stmt.uses, List.mem_append] at hx
        rcases hx with h1 | h2
        · exact hfromAddr (some w) m hok.2 x h1
        · exact hfromArg val hok.1 x h2
      · cases hsuff

/-! ### Agreement helpers for executing identical statements/terms in `normal` mode -/

private theorem agree_arg_eval {ρ₁ ρ₂ : Env} {a : Arg}
    (hag : ∀ x ∈ a.uses, ρ₂[x]? = ρ₁[x]?) : a.eval ρ₂ = a.eval ρ₁ := by
  cases a with
  | imm _ => rfl
  | v x => exact hag x (by simp [Arg.uses, Arg.vreg?])

private theorem agree_addr_eval {ρ₁ ρ₂ : Env} {ctx : Word} {m : Addr}
    (hag : ∀ x ∈ m.uses, ρ₂[x]? = ρ₁[x]?) : m.eval ρ₂ ctx = m.eval ρ₁ ctx := by
  rcases m with ⟨mb, mi, md⟩
  unfold Addr.eval; dsimp only
  cases mb with
  | none =>
      cases mi with
      | none => rfl
      | some xs =>
          obtain ⟨x, s⟩ := xs
          have hx := hag x (by simp [Addr.uses])
          simp only [hx]
  | some b0 =>
      cases b0 with
      | ctx =>
          cases mi with
          | none => rfl
          | some xs =>
              obtain ⟨x, s⟩ := xs
              have hx := hag x (by simp [Addr.uses])
              simp only [hx]
      | v bx =>
          have hbx := hag bx (by simp [Addr.uses, Base.uses])
          cases mi with
          | none => simp only [hbx]
          | some xs =>
              obtain ⟨x, s⟩ := xs
              have hx := hag x (by simp [Addr.uses])
              simp only [hbx, hx]

private theorem agree_rhs_eval {ρ₁ ρ₂ : Env} {mem : X86.Memory} {ctx : Word} {rhs : Rhs}
    (hag : ∀ x ∈ rhs.uses, ρ₂[x]? = ρ₁[x]?) : rhs.eval ρ₂ mem ctx = rhs.eval ρ₁ mem ctx := by
  cases rhs with
  | arg a => exact agree_arg_eval fun x hx => hag x (by simpa [Rhs.uses] using hx)
  | bin o w a b =>
      simp [Rhs.eval,
        agree_arg_eval (a := a) fun x hx => hag x (by simp [Rhs.uses, hx]),
        agree_arg_eval (a := b) fun x hx => hag x (by simp [Rhs.uses, hx])]
  | load w e m => simp [Rhs.eval, agree_addr_eval (m := m) fun x hx => hag x (by simpa [Rhs.uses] using hx)]
  | addr m => exact agree_addr_eval (m := m) fun x hx => hag x (by simpa [Rhs.uses] using hx)
  | select c w a b t f =>
      simp [Rhs.eval,
        agree_arg_eval (a := a) fun x hx => hag x (by simp [Rhs.uses, hx]),
        agree_arg_eval (a := b) fun x hx => hag x (by simp [Rhs.uses, hx]),
        agree_arg_eval (a := t) fun x hx => hag x (by simp [Rhs.uses, hx]),
        agree_arg_eval (a := f) fun x hx => hag x (by simp [Rhs.uses, hx])]
  | test c w a b =>
      simp [Rhs.eval,
        agree_arg_eval (a := a) fun x hx => hag x (by simp [Rhs.uses, hx]),
        agree_arg_eval (a := b) fun x hx => hag x (by simp [Rhs.uses, hx])]
  | bsr64 a => simp [Rhs.eval, agree_arg_eval (a := a) fun x hx => hag x (by simpa [Rhs.uses] using hx)]

private theorem agree_limb_eval {ρ₁ ρ₂ : Env} {op : LimbOp}
    (hag : ∀ x ∈ op.uses, ρ₂[x]? = ρ₁[x]?) : op.eval ρ₂ = op.eval ρ₁ := by
  cases op with
  | mulWide64 a b =>
      simp [LimbOp.eval,
        agree_arg_eval (a := a) fun x hx => hag x (by simp [LimbOp.uses, hx]),
        agree_arg_eval (a := b) fun x hx => hag x (by simp [LimbOp.uses, hx])]
  | divWide64 hi lo d =>
      simp [LimbOp.eval,
        agree_arg_eval (a := hi) fun x hx => hag x (by simp [LimbOp.uses, hx]),
        agree_arg_eval (a := lo) fun x hx => hag x (by simp [LimbOp.uses, hx]),
        agree_arg_eval (a := d) fun x hx => hag x (by simp [LimbOp.uses, hx])]
  | addCarry64 a b c =>
      simp [LimbOp.eval,
        agree_arg_eval (a := a) fun x hx => hag x (by simp [LimbOp.uses, hx]),
        agree_arg_eval (a := b) fun x hx => hag x (by simp [LimbOp.uses, hx]),
        agree_arg_eval (a := c) fun x hx => hag x (by simp [LimbOp.uses, hx])]
  | subBorrow64 a b c =>
      simp [LimbOp.eval,
        agree_arg_eval (a := a) fun x hx => hag x (by simp [LimbOp.uses, hx]),
        agree_arg_eval (a := b) fun x hx => hag x (by simp [LimbOp.uses, hx]),
        agree_arg_eval (a := c) fun x hx => hag x (by simp [LimbOp.uses, hx])]
  | mulAddCarry64 a b acc c =>
      simp [LimbOp.eval,
        agree_arg_eval (a := a) fun x hx => hag x (by simp [LimbOp.uses, hx]),
        agree_arg_eval (a := b) fun x hx => hag x (by simp [LimbOp.uses, hx]),
        agree_arg_eval (a := acc) fun x hx => hag x (by simp [LimbOp.uses, hx]),
        agree_arg_eval (a := c) fun x hx => hag x (by simp [LimbOp.uses, hx])]

private theorem agree_stmt_exec {ρ₁ ρ₂ ρ₁' : Env} {mem mem' : X86.Memory} {ctx : Word} {s : Stmt}
    (hag : ∀ x ∈ s.uses, ρ₂[x]? = ρ₁[x]?)
    (hex : s.exec ρ₁ mem ctx = some (ρ₁', mem')) :
    ∃ ρ₂', s.exec ρ₂ mem ctx = some (ρ₂', mem') ∧
      (∀ x, x ∈ s.defs → ρ₂'[x]? = ρ₁'[x]?) ∧
      (∀ x, x ∉ s.defs → ρ₂'[x]? = ρ₂[x]? ∧ ρ₁'[x]? = ρ₁[x]?) := by
  cases s with
  | call _ _ _ => simp [Stmt.exec] at hex
  | assign r rhs =>
      simp only [Stmt.exec, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
        Prod.mk.injEq] at hex
      obtain ⟨v, hv, rfl, rfl⟩ := hex
      have hv2 : rhs.eval ρ₂ mem ctx = some v := by
        rw [agree_rhs_eval fun x hx => hag x (by simpa [Stmt.uses] using hx)]; exact hv
      refine ⟨ρ₂.insert r v, by simp [Stmt.exec, hv2], ?_, ?_⟩
      · intro x hx; simp only [Stmt.defs, List.mem_singleton] at hx; subst hx; simp
      · intro x hx
        have hne : r ≠ x := fun h => hx (by simp [Stmt.defs, h])
        exact ⟨env_insert_ne _ _ hne, env_insert_ne _ _ hne⟩
  | limb r1 r2 op =>
      simp only [Stmt.exec, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
        Prod.mk.injEq] at hex
      obtain ⟨⟨v1, v2⟩, hv, rfl, rfl⟩ := hex
      have hv2 : op.eval ρ₂ = some (v1, v2) := by
        rw [agree_limb_eval fun x hx => hag x (by simpa [Stmt.uses] using hx)]; exact hv
      refine ⟨(ρ₂.insert r1 v1).insert r2 v2, by simp [Stmt.exec, hv2], ?_, ?_⟩
      · intro x hx
        simp only [Stmt.defs, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · by_cases h12 : r2 = x
          · subst h12; simp
          · rw [env_insert_ne _ _ h12, env_insert_ne _ _ h12, env_insert_self, env_insert_self]
        · simp
      · intro x hx
        have hne1 : r1 ≠ x := fun h => hx (by simp [Stmt.defs, h])
        have hne2 : r2 ≠ x := fun h => hx (by simp [Stmt.defs, h])
        exact ⟨by rw [env_insert_ne _ _ hne2, env_insert_ne _ _ hne1],
               by rw [env_insert_ne _ _ hne2, env_insert_ne _ _ hne1]⟩
  | store w m val =>
      simp only [Stmt.exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at hex
      obtain ⟨addr, haddr, v, hv, hwr⟩ := hex
      cases hm1 : mem.write? w addr v with
      | error _ => simp [hm1] at hwr
      | ok m1 =>
          simp only [hm1, Option.some.injEq, Prod.mk.injEq] at hwr
          obtain ⟨rfl, rfl⟩ := hwr
          have haddr2 : m.eval ρ₂ ctx = some addr := by
            rw [agree_addr_eval fun x hx => hag x (by simp [Stmt.uses, hx])]; exact haddr
          have hv2 : val.eval ρ₂ = some v := by
            rw [agree_arg_eval fun x hx => hag x (by simp [Stmt.uses, hx])]; exact hv
          refine ⟨ρ₂, by simp [Stmt.exec, haddr2, hv2, hm1], ?_, fun _ _ => ⟨rfl, rfl⟩⟩
          intro x hx; simp [Stmt.defs] at hx

/-! ### Simulation relation and potential -/

/-- Caller-stack frame relation (only non-top frames waiting for a callee return). -/
private def SmCallerRel (F : Func) (site : StripMine4Site) (fi : FunId)
    (bDefs : Src.NatSet) (fr₁ fr₂ : Frame) : Prop :=
  if fr₁.fn = fi then
    fr₂.fn = fi ∧ fr₁.label < F.blocks.size ∧ fr₂.label = fr₁.label ∧
    fr₂.pos = fr₁.pos ∧ fr₂.dsts = fr₁.dsts ∧
    (∀ r, r < site.off → bDefs.contains r = false → fr₂.env[r]? = fr₁.env[r]?) ∧
    (fr₁.label ≠ site.b)
  else
    fr₁ = fr₂

/-- Top-frame simulation relation with 5 modes for `fr₁.fn = fi`:
`normal`, `preEntry`, `atH4`, `inLane`, and `betweenLanes`. -/
private inductive SmTopRel (F : Func) (site : StripMine4Site) (fi : FunId)
    (sf : SmSiteFacts F site) : Frame → Frame → Prop
  | other {fr : Frame} (hne : fr.fn ≠ fi) :
      SmTopRel F site fi sf fr fr
  | normal {fr₁ fr₂ : Frame}
      (hfn1 : fr₁.fn = fi) (hfn2 : fr₂.fn = fi)
      (hlt : fr₁.label < F.blocks.size)
      (hlbl : fr₂.label = fr₁.label) (hpos : fr₂.pos = fr₁.pos) (hdsts : fr₂.dsts = fr₁.dsts)
      (houter : ∀ r, r < site.off → (collectBodyDefs sf.bBlk).contains r = false →
        fr₂.env[r]? = fr₁.env[r]?)
      (hbdef : fr₁.label = site.b →
        ∀ r, r ∈ defsBefore sf.bBlk fr₁.pos → fr₂.env[r]? = fr₁.env[r]?) :
      SmTopRel F site fi sf fr₁ fr₂
  | preEntry {fr₁ fr₂ : Frame} {ρ₀ : Env} {vs : List Word}
      (hfn1 : fr₁.fn = fi) (hfn2 : fr₂.fn = fi)
      (hlbl1 : fr₁.label = site.h) (hpos1 : fr₁.pos = 0)
      (hlbl2 : fr₂.label = F.blocks.size) (hpos2 : fr₂.pos = 0)
      (hdsts : fr₂.dsts = fr₁.dsts)
      (hargs : evalArgs ρ₀ site.initArgs = some vs)
      (hbind : bindParams ρ₀ sf.hBlk.params vs = some fr₁.env)
      (houter : ∀ r, r < site.off → (collectBodyDefs sf.bBlk).contains r = false →
        fr₂.env[r]? = ρ₀[r]?) :
      SmTopRel F site fi sf fr₁ fr₂
  | atH4 {fr₁ fr₂ : Frame} {vLim vIv0 : Word}
      (hfn1 : fr₁.fn = fi) (hfn2 : fr₂.fn = fi)
      (hlbl1 : fr₁.label = site.h) (hpos1 : fr₁.pos = 0)
      (hlbl2 : fr₂.label = F.blocks.size + 7) (hpos2 : fr₂.pos = 0)
      (hdsts : fr₂.dsts = fr₁.dsts)
      (hlimLo : 3 * site.step + 1 ≤ vLim.toNat)
      (hlimHi : (vLim - UInt64.ofNat (3 * site.step)).toNat < 2 ^ 58)
      (hivLo : site.info.minIv ≤ vIv0.toNat)
      (hlim4 : fr₂.env[smLim4Reg site.off]? = some (vLim - UInt64.ofNat (3 * site.step)))
      (hlimVal : site.limArg.eval fr₁.env = some vLim)
      (hivVal : fr₁.env[site.iv]? = some vIv0)
      (hparams : ∀ k pk, k < sf.hBlk.params.length → sf.hBlk.params[k]? = some pk →
        fr₂.env[smParamReg site.off k]? = fr₁.env[pk]?)
      (hparamsDef : ∀ k, k < sf.hBlk.params.length → ∃ v, fr₂.env[smParamReg site.off k]? = some v)
      (houter : ∀ r, r < site.off → (collectBodyDefs sf.bBlk).contains r = false →
        (Src.NatSet.ofList sf.hBlk.params).contains r = false →
        fr₂.env[r]? = fr₁.env[r]?) :
      SmTopRel F site fi sf fr₁ fr₂
  | inLane {fr₁ fr₂ : Frame} {lane : Nat} {vLim vIv0 : Word}
      {ivMapP : Src.NatMap IvExpr} {minIvP : Nat} {nonIvP : Src.NatSet} {revEmP : List Stmt}
      (hfn1 : fr₁.fn = fi) (hfn2 : fr₂.fn = fi)
      (hlane : lane < 4)
      (hlbl1 : fr₁.label = site.b) (hposLe : fr₁.pos ≤ sf.bBlk.body.size)
      (hlbl2 : fr₂.label = F.blocks.size + 8)
      (hdsts : fr₂.dsts = fr₁.dsts)
      (hpref : smPrefixStep sf.hBlk.params (Src.NatSet.ofList sf.hBlk.params) site.ivIdx site.iv site.step
        (collectBodyDefs sf.bBlk) site.off
        (Src.NatMap.leaf.insert site.iv (.ivOff 0), 0, .leaf, [])
        (sf.bBlk.body.toList.take fr₁.pos) = some (ivMapP, minIvP, nonIvP, revEmP))
      (hsuff : analyzeStripMine4BodyGo sf.hBlk.params (Src.NatSet.ofList sf.hBlk.params)
        site.ivIdx site.iv site.step (collectBodyDefs sf.bBlk) site.off
        ivMapP minIvP nonIvP revEmP (sf.bBlk.body.toList.drop fr₁.pos) = some site.info)
      (hpos2 : fr₂.pos = (if site.step == 2 then 1 else 0) + lane * site.info.emitted.length + revEmP.length)
      (hlimLo : 3 * site.step + 1 ≤ vLim.toNat)
      (hlimHi : (vLim - UInt64.ofNat (3 * site.step)).toNat < 2 ^ 58)
      (hivLo : site.info.minIv ≤ vIv0.toNat)
      (hivLt : vIv0.toNat < (vLim - UInt64.ofNat (3 * site.step)).toNat)
      (hlim4 : fr₂.env[smLim4Reg site.off]? = some (vLim - UInt64.ofNat (3 * site.step)))
      (hlimVal : site.limArg.eval fr₁.env = some vLim)
      (hiv1 : fr₁.env[site.iv]? = some (vIv0 + UInt64.ofNat (lane * site.step)))
      (hiv0 : fr₂.env[smParamReg site.off site.ivIdx]? = some vIv0)
      (hidx0 : site.step = 2 → fr₂.env[smIdx0Reg site.off sf.hBlk.params.length]? = some (vIv0 >>> 1))
      (hparams : ∀ k pk, k < sf.hBlk.params.length → k ≠ site.ivIdx → sf.hBlk.params[k]? = some pk →
        fr₂.env[smParamReg site.off k]? = fr₁.env[pk]?)
      (hparamsDef : ∀ k, k < sf.hBlk.params.length → ∃ v, fr₂.env[smParamReg site.off k]? = some v)
      (houter : ∀ r, r < site.off → (collectBodyDefs sf.bBlk).contains r = false →
        (Src.NatSet.ofList sf.hBlk.params).contains r = false →
        fr₂.env[r]? = fr₁.env[r]?)
      (hivMap : ∀ x e, ivMapP.get? x = some e → fr₁.env[x]? = some (e.eval site.step vIv0 lane))
      (hnonIv : ∀ x, nonIvP.contains x = true →
        fr₂.env[smLaneReg site.off sf.hBlk.params.length lane x]? = fr₁.env[x]?) :
      SmTopRel F site fi sf fr₁ fr₂
  | betweenLanes {fr₁ fr₂ : Frame} {lane : Nat} {vLim vIv0 : Word}
      (hfn1 : fr₁.fn = fi) (hfn2 : fr₂.fn = fi)
      (hlanePos : 0 < lane) (hlaneLt : lane < 4)
      (hlbl1 : fr₁.label = site.h) (hpos1 : fr₁.pos = 0)
      (hlbl2 : fr₂.label = F.blocks.size + 8)
      (hdsts : fr₂.dsts = fr₁.dsts)
      (hpos2 : fr₂.pos = (if site.step == 2 then 1 else 0) + lane * site.info.emitted.length)
      (hlimLo : 3 * site.step + 1 ≤ vLim.toNat)
      (hlimHi : (vLim - UInt64.ofNat (3 * site.step)).toNat < 2 ^ 58)
      (hivLo : site.info.minIv ≤ vIv0.toNat)
      (hivLt : vIv0.toNat < (vLim - UInt64.ofNat (3 * site.step)).toNat)
      (hlim4 : fr₂.env[smLim4Reg site.off]? = some (vLim - UInt64.ofNat (3 * site.step)))
      (hlimVal : site.limArg.eval fr₁.env = some vLim)
      (hiv1 : fr₁.env[site.iv]? = some (vIv0 + UInt64.ofNat (lane * site.step)))
      (hiv0 : fr₂.env[smParamReg site.off site.ivIdx]? = some vIv0)
      (hidx0 : site.step = 2 → fr₂.env[smIdx0Reg site.off sf.hBlk.params.length]? = some (vIv0 >>> 1))
      (hparams : ∀ k pk, k < sf.hBlk.params.length → k ≠ site.ivIdx → sf.hBlk.params[k]? = some pk →
        fr₂.env[smParamReg site.off k]? = fr₁.env[pk]?)
      (hparamsDef : ∀ k, k < sf.hBlk.params.length → ∃ v, fr₂.env[smParamReg site.off k]? = some v)
      (houter : ∀ r, r < site.off → (collectBodyDefs sf.bBlk).contains r = false →
        (Src.NatSet.ofList sf.hBlk.params).contains r = false →
        fr₂.env[r]? = fr₁.env[r]?) :
      SmTopRel F site fi sf fr₁ fr₂

private inductive SmStackRel (F : Func) (site : StripMine4Site) (fi : FunId)
    (bDefs : Src.NatSet) : List Frame → List Frame → Prop
  | nil : SmStackRel F site fi bDefs [] []
  | cons {f1 f2 : Frame} {r1 r2 : List Frame} :
      SmCallerRel F site fi bDefs f1 f2 → SmStackRel F site fi bDefs r1 r2 →
      SmStackRel F site fi bDefs (f1 :: r1) (f2 :: r2)

private def SmStateRel (F : Func) (site : StripMine4Site) (fi : FunId)
    (sf : SmSiteFacts F site) (s₁ s₂ : State) : Prop :=
  s₁.mem = s₂.mem ∧ s₁.ctx = s₂.ctx ∧
  match s₁.stack, s₂.stack with
  | [], [] => True
  | fr₁ :: rest₁, fr₂ :: rest₂ =>
      SmTopRel F site fi sf fr₁ fr₂ ∧
      SmStackRel F site fi (collectBodyDefs sf.bBlk) rest₁ rest₂
  | _, _ => False

/-- Nonnegative potential for `PotentialForward` with `mult = 4` and `initPot = 3`. -/
private def smPot (F : Func) (site : StripMine4Site) (fi : FunId) (s₁ s₂ : State) : Nat :=
  match s₁.stack, s₂.stack with
  | fr₁ :: _, fr₂ :: _ =>
      let n := F.blocks.size
      let L := site.info.emitted.length
      let pref := if site.step == 2 then 1 else 0
      if fr₁.fn == fi && fr₂.label == n + 8 then
        if fr₁.label == site.b then
          3 - (fr₂.pos - pref - smEmittedBefore F site fr₁.pos) / L
        else
          3 - (fr₂.pos - pref) / L
      else 3
  | _, _ => 3

private theorem smPot_normal (F : Func) (site : StripMine4Site) (fi : FunId)
    {s₁ s₂ : State} {fr₁ fr₂ : Frame} {rest₁ rest₂ : List Frame}
    (hs1 : s₁.stack = fr₁ :: rest₁) (hs2 : s₂.stack = fr₂ :: rest₂)
    (hne : fr₁.fn ≠ fi ∨ fr₂.label ≠ F.blocks.size + 8) :
    smPot F site fi s₁ s₂ = 3 := by
  unfold smPot; rw [hs1, hs2]; dsimp only
  rcases hne with h | h <;> simp [beq_false_of_ne h]

private theorem smPot_inLane (F : Func) (site : StripMine4Site) (fi : FunId)
    (sf : SmSiteFacts F site) {s₁ s₂ : State} {fr₁ fr₂ : Frame} {rest₁ rest₂ : List Frame}
    {lane : Nat} {ivMapP : Src.NatMap IvExpr} {minIvP : Nat} {nonIvP : Src.NatSet} {revEmP : List Stmt}
    (hs1 : s₁.stack = fr₁ :: rest₁) (hs2 : s₂.stack = fr₂ :: rest₂)
    (hfn1 : fr₁.fn = fi) (hlbl1 : fr₁.label = site.b) (hlbl2 : fr₂.label = F.blocks.size + 8)
    (hpref : smPrefixStep sf.hBlk.params (Src.NatSet.ofList sf.hBlk.params) site.ivIdx site.iv site.step
      (collectBodyDefs sf.bBlk) site.off
      (Src.NatMap.leaf.insert site.iv (.ivOff 0), 0, .leaf, [])
      (sf.bBlk.body.toList.take fr₁.pos) = some (ivMapP, minIvP, nonIvP, revEmP))
    (hpos2 : fr₂.pos = (if site.step == 2 then 1 else 0) + lane * site.info.emitted.length + revEmP.length) :
    smPot F site fi s₁ s₂ = 3 - lane := by
  unfold smPot; rw [hs1, hs2]; dsimp only
  simp only [hfn1, hlbl1, hlbl2, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  have hem : smEmittedBefore F site fr₁.pos = revEmP.length := by
    unfold smEmittedBefore; rw [sf.hhBlk, sf.hbBlk]
    simp only [Option.map_some, Option.getD_some]
    rw [hpref]
  rw [hem, hpos2]
  have hsub : (if site.step == 2 then 1 else 0) + lane * site.info.emitted.length + revEmP.length -
      (if site.step == 2 then 1 else 0) - revEmP.length = lane * site.info.emitted.length := by omega
  rw [hsub, Nat.mul_div_cancel lane sf.hemNonEmpty]

private theorem smPot_betweenLanes (F : Func) (site : StripMine4Site) (fi : FunId)
    (sf : SmSiteFacts F site) {s₁ s₂ : State} {fr₁ fr₂ : Frame} {rest₁ rest₂ : List Frame}
    {lane : Nat}
    (hs1 : s₁.stack = fr₁ :: rest₁) (hs2 : s₂.stack = fr₂ :: rest₂)
    (hfn1 : fr₁.fn = fi) (hlbl1 : fr₁.label = site.h) (hlbl2 : fr₂.label = F.blocks.size + 8)
    (hpos2 : fr₂.pos = (if site.step == 2 then 1 else 0) + lane * site.info.emitted.length) :
    smPot F site fi s₁ s₂ = 3 - lane := by
  unfold smPot; rw [hs1, hs2]; dsimp only
  have hhb : site.h ≠ site.b := Nat.ne_of_lt sf.hh_lt
  simp only [hfn1, hlbl1, hlbl2, beq_self_eq_true, Bool.and_self, beq_false_of_ne hhb, ↓reduceIte,
    Bool.false_eq_true]
  rw [hpos2]
  have hsub : (if (site.step == 2) = true then 1 else 0) + lane * site.info.emitted.length -
      (if (site.step == 2) = true then 1 else 0) = lane * site.info.emitted.length := by omega
  rw [hsub, Nat.mul_div_cancel lane sf.hemNonEmpty]

private theorem sm_toArray_getElem? {α : Type} (xs : List α) (i : Nat) :
    xs.toArray[i]? = xs[i]? := by
  simp

private theorem sm_idx0_ne_lim4 (off np : Nat) : (smIdx0Reg off np : Nat) ≠ smLim4Reg off := by
  intro h; change off + 1 + np = off at h; omega
private theorem sm_idx0_ne_param (off np k : Nat) (hk : k < np) : (smIdx0Reg off np : Nat) ≠ smParamReg off k := by
  intro h; change off + 1 + np = off + 1 + k at h; omega
private theorem sm_idx0_ne_lt (off np r : Nat) (hr : r < off) : (smIdx0Reg off np : Nat) ≠ r := by
  intro h; change off + 1 + np = r at h; omega
private theorem sm_lim4_ne_lt (off r : Nat) (hr : r < off) : (smLim4Reg off : Nat) ≠ r := by
  intro h; change off = r at h; omega
private theorem sm_param_ne_lim4 (off k : Nat) : (smParamReg off k : Nat) ≠ smLim4Reg off := by
  intro h; change off + 1 + k = off at h; omega
private theorem sm_param_ne_lt (off k r : Nat) (hr : r < off) : (smParamReg off k : Nat) ≠ r := by
  intro h; change off + 1 + k = r at h; omega
private theorem sm_lane_ne_lim4 (off np lane x : Nat) : (smLaneReg off np lane x : Nat) ≠ smLim4Reg off := by
  intro h; change off + 3 + np + lane * off + x = off at h; omega
private theorem sm_lane_ne_param (off np lane x k : Nat) (hk : k < np) : (smLaneReg off np lane x : Nat) ≠ smParamReg off k := by
  intro h; change off + 3 + np + lane * off + x = off + 1 + k at h; omega
private theorem sm_lane_ne_idx0 (off np lane x : Nat) : (smLaneReg off np lane x : Nat) ≠ smIdx0Reg off np := by
  intro h; change off + 3 + np + lane * off + x = off + 1 + np at h; omega
private theorem sm_lane_ne_lt (off np lane x r : Nat) (hr : r < off) : (smLaneReg off np lane x : Nat) ≠ r := by
  intro h; change off + 3 + np + lane * off + x = r at h; omega
private theorem sm_lane_ne_lane (off np lane x y : Nat) (hxy : x ≠ y) : (smLaneReg off np lane x : Nat) ≠ smLaneReg off np lane y := by
  intro h; change off + 3 + np + lane * off + x = off + 3 + np + lane * off + y at h; omega
private theorem sm_ivNext4_ne_lim4 (off np : Nat) : (smIvNext4Reg off np : Nat) ≠ smLim4Reg off := by
  intro h; change off + 2 + np = off at h; omega
private theorem sm_ivNext4_ne_param (off np k : Nat) (hk : k < np) : (smIvNext4Reg off np : Nat) ≠ smParamReg off k := by
  intro h; change off + 2 + np = off + 1 + k at h; omega
private theorem sm_ivNext4_ne_lt (off np r : Nat) (hr : r < off) : (smIvNext4Reg off np : Nat) ≠ r := by
  intro h; change off + 2 + np = r at h; omega

private theorem sm_w64_tr (w : Word) : X86.Width.w64.truncate w = w := by
  apply UInt64.eq_of_toBitVec_eq
  simp only [X86.Width.truncate, X86.Width.mask, UInt64.toBitVec_and]
  change w.toBitVec &&& BitVec.allOnes 64 = w.toBitVec
  exact BitVec.and_allOnes

private theorem sm_cond_ult64 (a b : Word) :
    Cond.holds .ult .w64 a b = decide (a.toNat < b.toNat) := by
  simp [Cond.holds, sm_w64_tr, UInt64.lt_iff_toNat_lt]

private theorem sm_cond_uge64 (a b : Word) :
    Cond.holds .uge .w64 a b = decide (b.toNat ≤ a.toNat) := by
  simp [Cond.holds, sm_w64_tr, ge_iff_le, UInt64.le_iff_toNat_le]

private theorem sm_star_trans {S R : Type} {st : S → Sem.Step S R} {a b c : S} {n m : Nat}
    (h1 : Sem.Star st a n b) (h2 : Sem.Star st b m c) : Sem.Star st a (n + m) c := by
  induction h1 with
  | refl => simpa using h2
  | free hst _ ih => exact .free hst (ih h2)
  | charge hst _ ih =>
      have := Sem.Star.charge hst (ih h2)
      rwa [Nat.succ_add]

private theorem sm_q_funcs_eq {p : Program} {fi : FunId} {F : Func} {site : StripMine4Site}
    (hpfi : p.funcs[fi]? = some F) :
    let q : Program := { p with funcs := p.funcs.set! fi (buildStripMine4Func F site) }
    q.funcs[fi]? = some (buildStripMine4Func F site) ∧
    ∀ g, g ≠ fi → q.funcs[g]? = p.funcs[g]? := by
  have hfiLt : fi < p.funcs.size := (Array.getElem?_eq_some_iff.1 hpfi).1
  refine ⟨by simp [hfiLt], fun g hne => by simp [Ne.symm hne]⟩

private theorem sm_enter_eq {p : Program} {fi : FunId} {F : Func} {site : StripMine4Site}
    (hpfi : p.funcs[fi]? = some F) (g : FunId) (vs : List Word) :
    enter { p with funcs := p.funcs.set! fi (buildStripMine4Func F site) } g vs = enter p g vs := by
  obtain ⟨hqfi, hqne⟩ := sm_q_funcs_eq (site := site) hpfi
  unfold enter
  by_cases h : g = fi
  · subst h; rw [hqfi, hpfi]; rfl
  · rw [hqne g h]

private theorem sm_lim_sub_toNat {step : Nat} {vLim : Word}
    (hstep : step = 1 ∨ step = 2) (hlo : 3 * step + 1 ≤ vLim.toNat) :
    (vLim - UInt64.ofNat (3 * step)).toNat = vLim.toNat - 3 * step := by
  have hlt : 3 * step < 2 ^ 64 := by rcases hstep with rfl | rfl <;> omega
  have hle : UInt64.ofNat (3 * step) ≤ vLim := by
    change (UInt64.ofNat (3 * step)).toNat ≤ vLim.toNat
    rw [word_ofNat_toNat_lt hlt]; omega
  rw [UInt64.toNat_sub_of_le vLim _ hle, word_ofNat_toNat_lt hlt]

private theorem sm_step_stmt {p : Program} {F : Func} {B : Block} {fr : Frame} {rest : List Frame}
    {mem mem' : X86.Memory} {ctx : Word} {s : Stmt} {ρ' : Env}
    (hf : p.funcs[fr.fn]? = some F) (hb : F.blocks[fr.label]? = some B)
    (hs : B.body[fr.pos]? = some s) (hnc : s.isCall = false)
    (hx : s.exec fr.env mem ctx = some (ρ', mem')) :
    step p { mem, ctx, stack := fr :: rest } =
      .next { mem := mem', ctx, stack := { fr with pos := fr.pos + 1, env := ρ' } :: rest } false := by
  have ⟨hlt, hget⟩ := Array.getElem?_eq_some_iff.1 hs
  exact step_stmt hf hb hlt hget hnc hx

private theorem sm_step_call {p : Program} {F : Func} {B : Block} {fr : Frame} {rest : List Frame}
    {mem : X86.Memory} {ctx : Word} {rs : List VReg} {g : FunId} {as : List Arg}
    {vs : List Word} {callee : Frame}
    (hf : p.funcs[fr.fn]? = some F) (hb : F.blocks[fr.label]? = some B)
    (hs : B.body[fr.pos]? = some (.call rs g as))
    (ha : evalArgs fr.env as = some vs) (he : enter p g vs = some callee) :
    step p { mem, ctx, stack := fr :: rest } =
      .next { mem, ctx, stack := callee :: { fr with pos := fr.pos + 1, dsts := rs } :: rest } true := by
  have ⟨hlt, hget⟩ := Array.getElem?_eq_some_iff.1 hs
  exact step_call hf hb hlt hget ha he

private theorem sm_bindParams_len : ∀ {ρ ρ' : Env} {ps : List VReg} {vs : List Word},
    bindParams ρ ps vs = some ρ' → ps.length = vs.length
  | _, _, [], [], _ => rfl
  | _, _, _ :: _, _ :: _, h => congrArg Nat.succ (sm_bindParams_len h)
  | _, _, [], _ :: _, h => by cases h
  | _, _, _ :: _, [], h => by cases h

private theorem buildSM4_get_orig_params (F : Func) (site : StripMine4Site)
    (sf : SmSiteFacts F site) {u : Label} {blk : Block} (hu : F.blocks[u]? = some blk) :
    ∃ blk', (buildStripMine4Func F site).blocks[u]? = some blk' ∧ blk'.params = blk.params := by
  have hphLt : site.ph < F.blocks.size := Nat.lt_trans sf.hph_lt (Nat.lt_trans sf.hh_lt sf.hb_lt)
  have huLt : u < F.blocks.size := (Array.getElem?_eq_some_iff.1 hu).1
  by_cases hup : u = site.ph
  · subst hup
    rw [sf.hphBlk] at hu; cases hu
    exact ⟨{ sf.phBlk with term := .jump { target := F.blocks.size, args := [] } },
      buildSM4_get_orig_ph F site sf.hphBlk, rfl⟩
  · exact ⟨blk, by rw [buildSM4_get_orig_ne F site hphLt huLt hup]; exact hu, rfl⟩

private theorem sm_bindParams_agree {off : VReg} {bDefs : Src.NatSet} {ρ₁ ρ₂ ρ₁' ρ₂' : Env}
    (hag : ∀ r, r < off → bDefs.contains r = false → ρ₂[r]? = ρ₁[r]?) :
    ∀ {ps : List VReg} {vs : List Word},
      bindParams ρ₁ ps vs = some ρ₁' →
      bindParams ρ₂ ps vs = some ρ₂' →
      (∀ r, r < off → bDefs.contains r = false → ρ₂'[r]? = ρ₁'[r]?)
  | [], [], h1, h2 => by cases h1; cases h2; exact hag
  | p :: ps, v :: vs, h1, h2 => by
      simp only [bindParams] at h1 h2
      exact sm_bindParams_agree (fun r hr hnb => by
        by_cases hpr : p = r
        · subst hpr; simp
        · rw [env_insert_ne _ _ hpr, env_insert_ne _ _ hpr]; exact hag r hr hnb) h1 h2
  | [], _ :: _, h1, _ => by cases h1
  | _ :: _, [], h1, _ => by cases h1

/-- Uniform edge-taking lemma in `normal` mode (for any edge `e` targeting `u < F.blocks.size`). -/
private theorem sm_takeEdge_normal {F : Func} {site : StripMine4Site} (sf : SmSiteFacts F site)
    {fi : FunId} {fr₁ fr₂ : Frame} {rest₁ rest₂ : List Frame} {mem : X86.Memory} {ctx : Word}
    {e : Edge} {s₁' : State} {bch : Bool}
    (hfn1 : fr₁.fn = fi) (hfn2 : fr₂.fn = fi)
    (hlbl : fr₂.label = fr₁.label) (hdsts : fr₂.dsts = fr₁.dsts)
    (heArgs : ∀ x ∈ e.args.flatMap Arg.uses, fr₂.env[x]? = fr₁.env[x]?)
    (houter : ∀ r, r < site.off → (collectBodyDefs sf.bBlk).contains r = false →
      fr₂.env[r]? = fr₁.env[r]?)
    (hrest : SmStackRel F site fi (collectBodyDefs sf.bBlk) rest₁ rest₂)
    (htake : takeEdge F { mem, ctx, stack := fr₁ :: rest₁ } fr₁ rest₁ fr₁.env e = .next s₁' bch) :
    ∃ s₂',
      takeEdge (buildStripMine4Func F site) { mem, ctx, stack := fr₂ :: rest₂ } fr₂ rest₂ fr₂.env e = .next s₂' bch ∧
      SmStateRel F site fi sf s₁' s₂' ∧
      smPot F site fi s₁' s₂' = 3 := by
  unfold takeEdge at htake ⊢
  cases htb : F.blocks[e.target]? with
  | none => rw [htb] at htake; simp at htake
  | some target =>
      rw [htb] at htake
      have htLt : e.target < F.blocks.size := (Array.getElem?_eq_some_iff.1 htb).1
      obtain ⟨target', htb', hparams'⟩ := buildSM4_get_orig_params F site sf htb
      rw [htb']
      cases hvs : evalArgs fr₁.env e.args with
      | none => rw [hvs] at htake; simp at htake
      | some vs =>
          have hvs2 : evalArgs fr₂.env e.args = some vs := by
            rw [evalArgs_eq_of_agree heArgs]; exact hvs
          rw [hvs] at htake; rw [hvs2]
          dsimp only at htake ⊢
          cases hbp : bindParams fr₁.env target.params vs with
          | none => rw [hbp] at htake; simp at htake
          | some ρ₁' =>
              rw [hbp] at htake
              simp only [Step.next.injEq] at htake
              obtain ⟨rfl, rfl⟩ := htake
              have hlen : target.params.length = vs.length := sm_bindParams_len hbp
              obtain ⟨ρ₂', hbp2⟩ := bindParams_of_len fr₂.env ((congrArg List.length hparams').trans hlen)
              rw [hbp2]
              have hbp2' : bindParams fr₂.env target.params vs = some ρ₂' := by rwa [hparams'] at hbp2
              have houter' := sm_bindParams_agree houter hbp hbp2'
              have hneTgt : ({ fr₂ with label := e.target, pos := 0, env := ρ₂' } : Frame).label ≠ F.blocks.size + 8 := by
                dsimp only; exact Nat.ne_of_lt (Nat.lt_of_lt_of_le htLt (Nat.le_add_right _ _))
              refine ⟨{ mem, ctx, stack := { fr₂ with label := e.target, pos := 0, env := ρ₂' } :: rest₂ },
                by simp [hlbl],
                ⟨rfl, rfl, SmTopRel.normal hfn1 hfn2 htLt rfl rfl hdsts houter'
                  (fun _ r hr => by simp [defsBefore] at hr), hrest⟩,
                smPot_normal F site fi rfl rfl (.inr hneTgt)⟩

/-- Stepping `h`'s branch in `normal` mode (shared by `normal`, `preEntry`, and `atH4`). -/
private theorem sm_step_h_normal {p : Program} {fi : FunId} {F : Func} {site : StripMine4Site}
    (hpfi : p.funcs[fi]? = some F) (sf : SmSiteFacts F site)
    {fr₁ fr₂ : Frame} {rest₁ rest₂ : List Frame} {mem : X86.Memory} {ctx : Word}
    {s₁' : State} {bch : Bool}
    (hfn1 : fr₁.fn = fi) (hfn2 : fr₂.fn = fi)
    (hlbl1 : fr₁.label = site.h) (hpos1 : fr₁.pos = 0)
    (hlbl2 : fr₂.label = site.h) (hpos2 : fr₂.pos = 0)
    (hdsts : fr₂.dsts = fr₁.dsts)
    (houter : ∀ r, r < site.off → (collectBodyDefs sf.bBlk).contains r = false →
      fr₂.env[r]? = fr₁.env[r]?)
    (hrest : SmStackRel F site fi (collectBodyDefs sf.bBlk) rest₁ rest₂)
    (hst1 : step p { mem, ctx, stack := fr₁ :: rest₁ } = .next s₁' bch) :
    let q : Program := { p with funcs := p.funcs.set! fi (buildStripMine4Func F site) }
    ∃ s₂',
      Sem.Star (semStep q) { mem, ctx, stack := fr₂ :: rest₂ } bch.toNat s₂' ∧
      SmStateRel F site fi sf s₁' s₂' ∧
      smPot F site fi s₁' s₂' = 3 := by
  intro q
  obtain ⟨hqfi, _⟩ := sm_q_funcs_eq (site := site) hpfi
  have hphLt : site.ph < F.blocks.size := Nat.lt_trans sf.hph_lt (Nat.lt_trans sf.hh_lt sf.hb_lt)
  have hhLt : site.h < F.blocks.size := Nat.lt_trans sf.hh_lt sf.hb_lt
  have hqH : (buildStripMine4Func F site).blocks[site.h]? = some sf.hBlk := by
    rw [buildSM4_get_orig_ne F site hphLt hhLt (Nat.ne_of_gt sf.hph_lt)]; exact sf.hhBlk
  have hdisjH := sf.husesDisj site.h hhLt (Nat.ne_of_lt sf.hh_lt) sf.hBlk sf.hhBlk
  simp only [blockUsesDisjoint, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hdisjH
  have hltH := funcRegsLt_block sf.hoffLt sf.hhBlk
  have hszH : sf.hBlk.body.size = 0 := by simp [sf.hhBody]
  have hstep1' := step_term (p := p) (mem := mem) (ctx := ctx)
    (fr := fr₁) (rest := rest₁) (F := F) (B := sf.hBlk)
    (by rw [hfn1]; exact hpfi) (by rw [hlbl1]; exact sf.hhBlk) (by rw [hpos1, hszH])
  rw [hstep1', sf.hhTerm] at hst1
  dsimp only at hst1
  have hbr : ∃ va vb, (Arg.v site.iv).eval fr₁.env = some va ∧ site.limArg.eval fr₁.env = some vb := by
    cases ha : (Arg.v site.iv).eval fr₁.env with
    | none => simp [ha] at hst1
    | some va =>
        cases hb : site.limArg.eval fr₁.env with
        | none => simp [ha, hb] at hst1
        | some vb => exact ⟨va, vb, rfl, rfl⟩
  obtain ⟨va, vb, hva, hvb⟩ := hbr
  have hva2 : (Arg.v site.iv).eval fr₂.env = some va := by
    rw [agree_arg_eval fun x hx =>
      houter x (hltH.2.2.2.1 x (by simp [sf.hhTerm, Term.uses, hx]))
               (hdisjH.1.2 x (by simp [sf.hhTerm, Term.uses, hx]))]
    exact hva
  have hvb2 : site.limArg.eval fr₂.env = some vb := by
    rw [agree_arg_eval fun x hx =>
      houter x (hltH.2.2.2.1 x (by simp [sf.hhTerm, Term.uses, hx]))
               (hdisjH.1.2 x (by simp [sf.hhTerm, Term.uses, hx]))]
    exact hvb
  rw [hva, hvb] at hst1; dsimp only at hst1
  have hst2 := step_br (p := q) (mem := mem) (ctx := ctx) (fr := fr₂) (rest := rest₂)
    (by rw [hfn2]; exact hqfi) (by rw [hlbl2]; exact hqH) (by rw [hpos2, hszH]) sf.hhTerm hva2 hvb2
  cases hcond : Cond.holds .ult .w64 va vb with
  | true =>
      simp only [hcond, ↓reduceIte] at hst1 hst2
      obtain ⟨s₂', htk2, hrel', hpot'⟩ :=
        sm_takeEdge_normal sf hfn1 hfn2 (by rw [hlbl1, hlbl2]) hdsts (fun _ h => by simp at h) houter hrest hst1
      rw [htk2] at hst2
      exact ⟨s₂', star_of_step hst2, hrel', hpot'⟩
  | false =>
      simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hst1 hst2
      have hExitUse : ∀ x ∈ site.exitEdge.args.flatMap Arg.uses, x ∈ sf.hBlk.term.edgeUses := fun x hx => by
        rw [sf.hhTerm]; simp only [Term.edgeUses, Term.edges, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.mem_append]; exact .inr hx
      have heArgs : ∀ x ∈ site.exitEdge.args.flatMap Arg.uses, fr₂.env[x]? = fr₁.env[x]? := fun x hx =>
        houter x (hltH.2.2.2.2 x (hExitUse x hx)) (hdisjH.2 x (hExitUse x hx))
      obtain ⟨s₂', htk2, hrel', hpot'⟩ :=
        sm_takeEdge_normal sf hfn1 hfn2 (by rw [hlbl1, hlbl2]) hdsts heArgs houter hrest hst1
      rw [htk2] at hst2
      exact ⟨s₂', star_of_step hst2, hrel', hpot'⟩

/-- Stepping from `atH4` (`F` at `h`, `G` at `h4 = n + 7`). -/
private theorem sm_step_atH4 {p : Program} {fi : FunId} {F : Func} {site : StripMine4Site}
    (hpfi : p.funcs[fi]? = some F) (sf : SmSiteFacts F site)
    {fr₁ fr₂ : Frame} {rest₁ rest₂ : List Frame} {mem : X86.Memory} {ctx : Word}
    {vLim vIv0 : Word} {s₁' : State} {bch : Bool}
    (hfn1 : fr₁.fn = fi) (hfn2 : fr₂.fn = fi)
    (hlbl1 : fr₁.label = site.h) (hpos1 : fr₁.pos = 0)
    (hlbl2 : fr₂.label = F.blocks.size + 7) (hpos2 : fr₂.pos = 0)
    (hdsts : fr₂.dsts = fr₁.dsts)
    (hlimLo : 3 * site.step + 1 ≤ vLim.toNat)
    (hlimHi : (vLim - UInt64.ofNat (3 * site.step)).toNat < 2 ^ 58)
    (hivLo : site.info.minIv ≤ vIv0.toNat)
    (hlim4 : fr₂.env[smLim4Reg site.off]? = some (vLim - UInt64.ofNat (3 * site.step)))
    (hlimVal : site.limArg.eval fr₁.env = some vLim)
    (hivVal : fr₁.env[site.iv]? = some vIv0)
    (hparams : ∀ k pk, k < sf.hBlk.params.length → sf.hBlk.params[k]? = some pk →
      fr₂.env[smParamReg site.off k]? = fr₁.env[pk]?)
    (hparamsDef : ∀ k, k < sf.hBlk.params.length → ∃ v, fr₂.env[smParamReg site.off k]? = some v)
    (houter : ∀ r, r < site.off → (collectBodyDefs sf.bBlk).contains r = false →
      (Src.NatSet.ofList sf.hBlk.params).contains r = false →
      fr₂.env[r]? = fr₁.env[r]?)
    (hrest : SmStackRel F site fi (collectBodyDefs sf.bBlk) rest₁ rest₂)
    (hst1 : step p { mem, ctx, stack := fr₁ :: rest₁ } = .next s₁' bch) :
    let q : Program := { p with funcs := p.funcs.set! fi (buildStripMine4Func F site) }
    ∃ c s₂',
      Sem.Star (semStep q) { mem, ctx, stack := fr₂ :: rest₂ } c s₂' ∧
      SmStateRel F site fi sf s₁' s₂' ∧
      bch.toNat + smPot F site fi s₁' s₂' ≤ 4 * c + 3 := by
  intro q
  obtain ⟨hqfi, _⟩ := sm_q_funcs_eq (site := site) hpfi
  have hphLt : site.ph < F.blocks.size := Nat.lt_trans sf.hph_lt (Nat.lt_trans sf.hh_lt sf.hb_lt)
  have hhLt : site.h < F.blocks.size := Nat.lt_trans sf.hh_lt sf.hb_lt
  have hivIdxLt : site.ivIdx < sf.hBlk.params.length := (List.getElem?_eq_some_iff.1 sf.hiv).1
  have hszH : sf.hBlk.body.size = 0 := by simp [sf.hhBody]
  have hqH4 := buildSM4_get_h4 F site hphLt sf.hhBlk
  have hqFB := buildSM4_get_fastBody F site hphLt sf.hhBlk
  have hqTail := buildSM4_get_hopTail F site hphLt sf.hhBlk
  have hiv4Val : fr₂.env[smParamReg site.off site.ivIdx]? = some vIv0 := by
    rw [hparams site.ivIdx site.iv hivIdxLt sf.hiv, hivVal]
  let lim4W := vLim - UInt64.ofNat (3 * site.step)
  have hlim4Nat : lim4W.toNat = vLim.toNat - 3 * site.step := sm_lim_sub_toNat sf.hstep hlimLo
  have hbrH4 := step_br (p := q) (mem := mem) (ctx := ctx) (fr := fr₂) (rest := rest₂)
    (va := vIv0) (vb := vLim - UInt64.ofNat (3 * site.step))
    (by rw [hfn2]; exact hqfi) (by rw [hlbl2]; exact hqH4) (by rw [hpos2]; rfl) rfl
    (by simpa [Arg.eval] using hiv4Val) (by simpa [Arg.eval] using hlim4)
  by_cases hlt : vIv0.toNat < lim4W.toNat
  · have hcond1 : Cond.holds .ult .w64 vIv0 vLim = true := by
      rw [sm_cond_ult64]; exact decide_eq_true (by omega)
    have hcond2 : Cond.holds .ult .w64 vIv0 (vLim - UInt64.ofNat (3 * site.step)) = true := by
      rw [sm_cond_ult64]; exact decide_eq_true hlt
    have hst1' := step_br (p := p) (mem := mem) (ctx := ctx) (fr := fr₁) (rest := rest₁)
      (va := vIv0) (vb := vLim)
      (by rw [hfn1]; exact hpfi) (by rw [hlbl1]; exact sf.hhBlk) (by rw [hpos1, hszH]) sf.hhTerm
      (by simpa [Arg.eval] using hivVal) hlimVal
    simp only [hcond1, ↓reduceIte] at hst1'
    have hch1 : decide (site.b ≤ fr₁.label) = false := by
      rw [hlbl1]; exact decide_eq_false (Nat.not_le_of_lt sf.hh_lt)
    simp only [takeEdge, sf.hbBlk, sf.hbParams, evalArgs, List.mapM_nil, pure, bindParams, hch1] at hst1'
    rw [hst1'] at hst1; simp only [Step.next.injEq] at hst1
    obtain ⟨rfl, rfl⟩ := hst1
    simp only [hcond2, ↓reduceIte] at hbrH4
    have hch2 : decide (F.blocks.size + 8 ≤ fr₂.label) = false := by
      rw [hlbl2]; exact decide_eq_false (by omega)
    simp only [takeEdge, hqFB, evalArgs, List.mapM_nil, pure, bindParams, hch2] at hbrH4
    have hstar1 : Sem.Star (semStep q) { mem, ctx, stack := fr₂ :: rest₂ } 0
        { mem, ctx, stack := { fr₂ with label := F.blocks.size + 8, pos := 0 } :: rest₂ } :=
      by simpa using star_of_step hbrH4
    have hinfo0 : analyzeStripMine4BodyGo sf.hBlk.params (Src.NatSet.ofList sf.hBlk.params)
        site.ivIdx site.iv site.step (collectBodyDefs sf.bBlk) site.off
        (Src.NatMap.leaf.insert site.iv (IvExpr.ivOff 0)) 0 .leaf [] (sf.bBlk.body.toList.drop 0) = some site.info := by
      simpa [analyzeStripMine4Body] using sf.hinfo
    have hiv0eq : vIv0 + UInt64.ofNat (0 * site.step) = vIv0 := by simp
    have hivMap0 : ∀ x e, (Src.NatMap.leaf.insert site.iv (IvExpr.ivOff 0)).get? x = some e →
        fr₁.env[x]? = some (e.eval site.step vIv0 0) := by
      intro x e hgx
      rw [Src.NatMap.get?_insert] at hgx
      split at hgx
      · rename_i heq; subst heq; cases hgx
        simp [IvExpr.eval, Lir.dispWord, hivVal]
      · simp [Src.NatMap.get?] at hgx
    have hprefBase : smPrefixStep sf.hBlk.params (Src.NatSet.ofList sf.hBlk.params) site.ivIdx site.iv site.step
        (collectBodyDefs sf.bBlk) site.off
        (Src.NatMap.leaf.insert site.iv (IvExpr.ivOff 0), 0, .leaf, [])
        (sf.bBlk.body.toList.take 0) =
        some (Src.NatMap.leaf.insert site.iv (IvExpr.ivOff 0), 0, .leaf, []) := rfl
    rcases sf.hstep with hst1eq | hst2eq
    · have hpos0 : (0 : Nat) = (if site.step == 2 then 1 else 0) + 0 * site.info.emitted.length + ([] : List Stmt).length := by
        simp [hst1eq]
      have hrel' : SmStateRel F site fi sf
          { mem, ctx, stack := { fr₁ with label := site.b, pos := 0 } :: rest₁ }
          { mem, ctx, stack := { fr₂ with label := F.blocks.size + 8, pos := 0 } :: rest₂ } :=
        ⟨rfl, rfl, SmTopRel.inLane (lane := 0) (vLim := vLim) (vIv0 := vIv0)
          hfn1 hfn2 (by omega) rfl (Nat.zero_le _) rfl hdsts hprefBase hinfo0 hpos0
          hlimLo hlimHi hivLo hlt hlim4 hlimVal (by rw [hiv0eq]; exact hivVal) hiv4Val
          (fun h2 => by omega) (fun k pk hk _ hpk => hparams k pk hk hpk) hparamsDef houter
          hivMap0 (fun x hx => by simp [sm_natSet_contains_leaf] at hx), hrest⟩
      have hpot' : smPot F site fi
          { mem, ctx, stack := { fr₁ with label := site.b, pos := 0 } :: rest₁ }
          { mem, ctx, stack := { fr₂ with label := F.blocks.size + 8, pos := 0 } :: rest₂ } = 3 - 0 :=
        smPot_inLane F site fi sf rfl rfl hfn1 rfl rfl hprefBase hpos0
      exact ⟨0, _, hstar1, hrel', by rw [hpot']; simp⟩
    · have hpos1' : (1 : Nat) = (if site.step == 2 then 1 else 0) + 0 * site.info.emitted.length + ([] : List Stmt).length := by
        simp [hst2eq]
      let idx0Reg := smIdx0Reg site.off sf.hBlk.params.length
      let s0 : Stmt := .assign idx0Reg (.bin .shr .w64 (.v (smParamReg site.off site.ivIdx)) (.imm 1))
      have hs0get : ((if site.step == 2 then [s0] else []) ++
          ([0, 1, 2, 3].flatMap fun lane =>
            site.info.emitted.map (smEmitStmt sf.hBlk.params site.ivIdx site.step site.info.ivMap site.info.nonIvDefs site.off lane)) ++
          [Stmt.assign (smIvNext4Reg site.off sf.hBlk.params.length)
            (.bin .add .w64 (.v (smParamReg site.off site.ivIdx)) (.imm (UInt64.ofNat (4 * site.step))))]).toArray[0]? = some s0 := by
        simp [hst2eq]
      have hmask : (1 : Word) &&& Lir.shiftMask .w64 = 1 := by decide
      have hex0 : s0.exec fr₂.env mem ctx = some (fr₂.env.insert idx0Reg (vIv0 >>> 1), mem) := by
        simp [s0, Stmt.exec, Rhs.eval, Arg.eval, hiv4Val, BinOp.eval, sm_w64_tr, hmask]
      have hstepIdx := sm_step_stmt (p := q) (mem := mem) (ctx := ctx)
        (fr := { fr₂ with label := F.blocks.size + 8, pos := 0 }) (rest := rest₂)
        (by rw [hfn2]; exact hqfi) hqFB hs0get rfl hex0
      have hstar2 : Sem.Star (semStep q) { mem, ctx, stack := fr₂ :: rest₂ } 0
          { mem, ctx, stack := { fr₂ with label := F.blocks.size + 8, pos := 1, env := fr₂.env.insert idx0Reg (vIv0 >>> 1) } :: rest₂ } :=
        by simpa using sm_star_trans hstar1 (star_of_step hstepIdx)
      have hneLim : idx0Reg ≠ smLim4Reg site.off := sm_idx0_ne_lim4 site.off sf.hBlk.params.length
      have hneParam : ∀ k, k < sf.hBlk.params.length → idx0Reg ≠ smParamReg site.off k :=
        fun k hk => sm_idx0_ne_param site.off sf.hBlk.params.length k hk
      have hneOuter : ∀ r, r < site.off → idx0Reg ≠ r :=
        fun r hr => sm_idx0_ne_lt site.off sf.hBlk.params.length r hr
      have hrel' : SmStateRel F site fi sf
          { mem, ctx, stack := { fr₁ with label := site.b, pos := 0 } :: rest₁ }
          { mem, ctx, stack := { fr₂ with label := F.blocks.size + 8, pos := 1, env := fr₂.env.insert idx0Reg (vIv0 >>> 1) } :: rest₂ } :=
        ⟨rfl, rfl, SmTopRel.inLane (lane := 0) (vLim := vLim) (vIv0 := vIv0)
          hfn1 hfn2 (by omega) rfl (Nat.zero_le _) rfl hdsts hprefBase hinfo0 hpos1'
          hlimLo hlimHi hivLo hlt
          (by rw [env_insert_ne _ _ hneLim]; exact hlim4) hlimVal (by rw [hiv0eq]; exact hivVal)
          (by rw [env_insert_ne _ _ (hneParam _ hivIdxLt)]; exact hiv4Val)
          (fun _ => by simp [idx0Reg])
          (fun k pk hk _ hpk => by rw [env_insert_ne _ _ (hneParam k hk)]; exact hparams k pk hk hpk)
          (fun k hk => by rw [env_insert_ne _ _ (hneParam k hk)]; exact hparamsDef k hk)
          (fun r hr hnb hnp => by rw [env_insert_ne _ _ (hneOuter r hr)]; exact houter r hr hnb hnp)
          hivMap0 (fun x hx => by simp [sm_natSet_contains_leaf] at hx), hrest⟩
      have hpot' : smPot F site fi
          { mem, ctx, stack := { fr₁ with label := site.b, pos := 0 } :: rest₁ }
          { mem, ctx, stack := { fr₂ with label := F.blocks.size + 8, pos := 1, env := fr₂.env.insert idx0Reg (vIv0 >>> 1) } :: rest₂ } = 3 - 0 :=
        smPot_inLane F site fi sf rfl rfl hfn1 rfl rfl hprefBase hpos1'
      exact ⟨0, _, hstar2, hrel', by rw [hpot']; simp⟩
  · -- Tail exit: `vIv0 ≥ vLim - 3*step`, hop `h4 → hopTail → h` (`c = 1`), then `sm_step_h_normal`
    have hcond2 : Cond.holds .ult .w64 vIv0 (vLim - UInt64.ofNat (3 * site.step)) = false := by
      rw [sm_cond_ult64]; exact decide_eq_false hlt
    simp only [hcond2, Bool.false_eq_true, ↓reduceIte] at hbrH4
    have hch2 : decide (F.blocks.size + 9 ≤ fr₂.label) = false := by
      rw [hlbl2]; exact decide_eq_false (by omega)
    simp only [takeEdge, hqTail, evalArgs, List.mapM_nil, pure, bindParams, hch2] at hbrH4
    have hstar1 : Sem.Star (semStep q) { mem, ctx, stack := fr₂ :: rest₂ } 0
        { mem, ctx, stack := { fr₂ with label := F.blocks.size + 9, pos := 0 } :: rest₂ } :=
      by simpa using star_of_step hbrH4
    have hqH : (buildStripMine4Func F site).blocks[site.h]? = some sf.hBlk := by
      rw [buildSM4_get_orig_ne F site hphLt hhLt (Nat.ne_of_gt sf.hph_lt)]; exact sf.hhBlk
    let vs : List Word := (List.range sf.hBlk.params.length).map fun k =>
      (fr₂.env[smParamReg site.off k]?).getD 0
    have hvsLen : vs.length = sf.hBlk.params.length := by simp [vs]
    have hvsGet : ∀ k, k < sf.hBlk.params.length → fr₂.env[smParamReg site.off k]? = vs[k]? := by
      intro k hk
      obtain ⟨v, hv⟩ := hparamsDef k hk
      simp [vs, hk, hv]
    have hevPs4 : evalArgs fr₂.env (((List.range sf.hBlk.params.length).map (smParamReg site.off)).map Arg.v) = some vs :=
      evalArgs_ps4 hvsLen hvsGet
    obtain ⟨ρ₂', hbp2⟩ := bindParams_of_len fr₂.env hvsLen.symm
    have hchTail : decide (site.h ≤ F.blocks.size + 9) = true :=
      decide_eq_true (Nat.le_of_lt (Nat.lt_of_lt_of_le hhLt (Nat.le_add_right _ _)))
    have hjmpTail := step_jump (p := q) (mem := mem) (ctx := ctx)
      (fr := { fr₂ with label := F.blocks.size + 9, pos := 0 }) (rest := rest₂)
      (by rw [hfn2]; exact hqfi) hqTail rfl rfl
    simp only [takeEdge, hqH, hevPs4, hbp2, hchTail] at hjmpTail
    have hstar2 : Sem.Star (semStep q) { mem, ctx, stack := fr₂ :: rest₂ } 1
        { mem, ctx, stack := { fr₂ with label := site.h, pos := 0, env := ρ₂' } :: rest₂ } :=
      by simpa using sm_star_trans hstar1 (star_of_step hjmpTail)
    have houterH : ∀ r, r < site.off → (collectBodyDefs sf.bBlk).contains r = false → ρ₂'[r]? = fr₁.env[r]? := by
      intro r hr hnb
      by_cases hmem : r ∈ sf.hBlk.params
      · obtain ⟨k, hpk⟩ := List.mem_iff_getElem?.1 hmem
        have hklt : k < sf.hBlk.params.length := (List.getElem?_eq_some_iff.1 hpk).1
        obtain ⟨vk, hvk⟩ := hparamsDef k hklt
        have hvsK : vs[k]? = some vk := by rw [← hvsGet k hklt]; exact hvk
        rw [bindParams_get_of_nodup sf.hnd hbp2 hpk hvsK, ← hvk]
        exact hparams k r hklt hpk
      · rw [bindParams_get_of_not_mem hbp2 hmem]
        exact houter r hr hnb ((sm_natSet_ofList_contains_false sf.hBlk.params r).2 hmem)
    obtain ⟨s₂', hstar3, hrel', hpot'⟩ :=
      sm_step_h_normal (fr₂ := { fr₂ with label := site.h, pos := 0, env := ρ₂' })
        hpfi sf hfn1 hfn2 hlbl1 hpos1 rfl rfl hdsts houterH hrest hst1
    exact ⟨1 + bch.toNat, s₂', sm_star_trans hstar2 hstar3, hrel', by rw [hpot']; cases bch <;> simp⟩

/-- Stepping from `preEntry` (`F` at `h`, `G` at `g0 = n`). -/
private theorem sm_step_preEntry {p : Program} {fi : FunId} {F : Func} {site : StripMine4Site}
    (hpfi : p.funcs[fi]? = some F) (sf : SmSiteFacts F site)
    {fr₁ fr₂ : Frame} {rest₁ rest₂ : List Frame} {mem : X86.Memory} {ctx : Word}
    {ρ₀ : Env} {vs : List Word} {s₁' : State} {bch : Bool}
    (hfn1 : fr₁.fn = fi) (hfn2 : fr₂.fn = fi)
    (hlbl1 : fr₁.label = site.h) (hpos1 : fr₁.pos = 0)
    (hlbl2 : fr₂.label = F.blocks.size) (hpos2 : fr₂.pos = 0)
    (hdsts : fr₂.dsts = fr₁.dsts)
    (hargs : evalArgs ρ₀ site.initArgs = some vs)
    (hbind : bindParams ρ₀ sf.hBlk.params vs = some fr₁.env)
    (houter : ∀ r, r < site.off → (collectBodyDefs sf.bBlk).contains r = false →
      fr₂.env[r]? = ρ₀[r]?)
    (hrest : SmStackRel F site fi (collectBodyDefs sf.bBlk) rest₁ rest₂)
    (hst1 : step p { mem, ctx, stack := fr₁ :: rest₁ } = .next s₁' bch) :
    let q : Program := { p with funcs := p.funcs.set! fi (buildStripMine4Func F site) }
    ∃ c s₂',
      Sem.Star (semStep q) { mem, ctx, stack := fr₂ :: rest₂ } c s₂' ∧
      SmStateRel F site fi sf s₁' s₂' ∧
      bch.toNat + smPot F site fi s₁' s₂' ≤ 4 * c + 3 := by
  intro q
  obtain ⟨hqfi, _⟩ := sm_q_funcs_eq (site := site) hpfi
  have hphLt : site.ph < F.blocks.size := Nat.lt_trans sf.hph_lt (Nat.lt_trans sf.hh_lt sf.hb_lt)
  have hhLt : site.h < F.blocks.size := Nat.lt_trans sf.hh_lt sf.hb_lt
  have hivIdxLt : site.ivIdx < sf.hBlk.params.length := (List.getElem?_eq_some_iff.1 sf.hiv).1
  have hszH : sf.hBlk.body.size = 0 := by simp [sf.hhBody]
  have hpsEq : (F.blocks[site.h]?.map (·.params)).getD [] = sf.hBlk.params := by rw [sf.hhBlk]; rfl
  have hdisjPh := sf.husesDisj site.ph hphLt (Nat.ne_of_lt (Nat.lt_trans sf.hph_lt sf.hh_lt)) sf.phBlk sf.hphBlk
  simp only [blockUsesDisjoint, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hdisjPh
  have hltPh := funcRegsLt_block sf.hoffLt sf.hphBlk
  have hltH := funcRegsLt_block sf.hoffLt sf.hhBlk
  have hdisjH := sf.husesDisj site.h hhLt (Nat.ne_of_lt sf.hh_lt) sf.hBlk sf.hhBlk
  simp only [blockUsesDisjoint, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hdisjH
  -- Evaluate `initArgs` in `fr₂.env`
  have hinitEdgeUse : ∀ x ∈ site.initArgs.flatMap Arg.uses, x ∈ sf.phBlk.term.edgeUses := fun x hx => by
    rw [sf.hphTerm]; simp only [Term.edgeUses, Term.edges, List.flatMap_cons, List.flatMap_nil, List.append_nil]; exact hx
  have hargs2 : evalArgs fr₂.env site.initArgs = some vs := by
    rw [evalArgs_eq_of_agree fun x hx =>
      houter x (hltPh.2.2.2.2 x (hinitEdgeUse x hx)) (hdisjPh.2 x (hinitEdgeUse x hx))]
    exact hargs
  -- Extract `vIv0` and `vLim` from `hst1` at `h`
  have hstep1' := step_term (p := p) (mem := mem) (ctx := ctx)
    (fr := fr₁) (rest := rest₁) (F := F) (B := sf.hBlk)
    (by rw [hfn1]; exact hpfi) (by rw [hlbl1]; exact sf.hhBlk) (by rw [hpos1, hszH])
  have hbr : ∃ vIv0 vLim, fr₁.env[site.iv]? = some vIv0 ∧ site.limArg.eval fr₁.env = some vLim := by
    have hst1c := hst1
    rw [hstep1', sf.hhTerm] at hst1c
    dsimp only at hst1c
    cases ha : (Arg.v site.iv).eval fr₁.env with
    | none => simp [ha] at hst1c
    | some vIv0 =>
        cases hb : site.limArg.eval fr₁.env with
        | none => simp [ha, hb] at hst1c
        | some vLim => exact ⟨vIv0, vLim, (by simpa [Arg.eval] using ha), rfl⟩
  obtain ⟨vIv0, vLim, hivVal, hlimVal⟩ := hbr
  -- `site.ivInit` evaluates to `vIv0` in `fr₂.env`
  have hivInit2 : site.ivInit.eval fr₂.env = some vIv0 := by
    obtain ⟨v0, hvs0, hev0⟩ := evalArgs_getElem? hargs sf.hivInit
    have hbindIv := bindParams_get_of_nodup sf.hnd hbind sf.hiv hvs0
    rw [hivVal] at hbindIv; cases hbindIv
    obtain ⟨v0', hvs0', hev0'⟩ := evalArgs_getElem? hargs2 sf.hivInit
    rw [hvs0] at hvs0'; cases hvs0'; exact hev0'
  -- `site.limAtPh` evaluates to `vLim` in `fr₂.env`
  have hlimPh2 : site.limAtPh.eval fr₂.env = some vLim := by
    have hspec := sf.hlimSpec
    cases hlim : site.limArg with
    | imm k =>
        rw [hlim] at hspec hlimVal
        simp only [Arg.eval, Option.some.injEq] at hlimVal
        subst hlimVal; simp [hspec, Arg.eval]
    | v r =>
        rw [hlim] at hspec hlimVal
        obtain ⟨_, hnotB, hliSpec⟩ := hspec
        cases hli : listIndexOf sf.hBlk.params r with
        | some k =>
            rw [hli] at hliSpec
            have hpk := listIndexOf_getElem? hli
            obtain ⟨vk, hvsK, _⟩ := evalArgs_getElem? hargs hliSpec
            have hbrK := bindParams_get_of_nodup sf.hnd hbind hpk hvsK
            simp only [Arg.eval] at hlimVal
            rw [hlimVal] at hbrK; cases hbrK
            obtain ⟨vk', hvsK', hevK'⟩ := evalArgs_getElem? hargs2 hliSpec
            rw [hvsK] at hvsK'; cases hvsK'; exact hevK'
        | none =>
            rw [hli] at hliSpec
            have hnotMem : r ∉ sf.hBlk.params := by
              intro hm
              obtain ⟨k, hpk⟩ := List.mem_iff_getElem?.1 hm
              have := listIndexOf_of_vregsNoDup sf.hnd hpk
              rw [hli] at this; cases this
            have hrLt : r < site.off := hltH.2.2.2.1 r (by simp [sf.hhTerm, hlim, Term.uses, Arg.uses, Arg.vreg?])
            have hbm := bindParams_get_of_not_mem hbind hnotMem
            simp only [Arg.eval] at hlimVal
            rw [hliSpec, Arg.eval, houter r hrLt hnotB, ← hbm, hlimVal]
  -- Helper: from any `hopOrig*` block (`k ∈ {2, 4, 6}`), jump to `h` with `c = 1` and run `sm_step_h_normal`
  have hhopOrig : ∀ (k : Nat) (hk : k = 2 ∨ k = 4 ∨ k = 6) (ρcur : Env),
      (∀ r, r < site.off → (collectBodyDefs sf.bBlk).contains r = false → ρcur[r]? = ρ₀[r]?) →
      evalArgs ρcur site.initArgs = some vs →
      ∃ s₂',
        Sem.Star (semStep q) { mem, ctx, stack := { fr₂ with label := F.blocks.size + k, pos := 0, env := ρcur } :: rest₂ }
          (1 + bch.toNat) s₂' ∧
        SmStateRel F site fi sf s₁' s₂' ∧
        smPot F site fi s₁' s₂' = 3 := by
    intro k hk ρcur hcurOuter hcurArgs
    have hqHop : (buildStripMine4Func F site).blocks[F.blocks.size + k]? =
        some { params := [], body := #[], term := .jump { target := site.h, args := site.initArgs }, cold := true } := by
      rcases hk with rfl | rfl | rfl
      · exact buildSM4_get_hopOrig0 F site hphLt
      · exact buildSM4_get_hopOrig1 F site hphLt
      · exact buildSM4_get_hopOrig2 F site hphLt
    have hqH : (buildStripMine4Func F site).blocks[site.h]? = some sf.hBlk := by
      rw [buildSM4_get_orig_ne F site hphLt hhLt (Nat.ne_of_gt sf.hph_lt)]; exact sf.hhBlk
    have hvsLen : sf.hBlk.params.length = vs.length := sm_bindParams_len hbind
    obtain ⟨ρ₂', hbp2⟩ := bindParams_of_len ρcur hvsLen
    have hchHop : decide (site.h ≤ F.blocks.size + k) = true :=
      decide_eq_true (Nat.le_of_lt (Nat.lt_of_lt_of_le hhLt (Nat.le_add_right _ _)))
    have hjmp := step_jump (p := q) (mem := mem) (ctx := ctx)
      (fr := { fr₂ with label := F.blocks.size + k, pos := 0, env := ρcur }) (rest := rest₂)
      (by rw [hfn2]; exact hqfi) hqHop rfl rfl
    simp only [takeEdge, hqH, hcurArgs, hbp2, hchHop] at hjmp
    have houterH := sm_bindParams_agree hcurOuter hbind hbp2
    obtain ⟨s₂', hstarH, hrel', hpot'⟩ :=
      sm_step_h_normal (fr₂ := { fr₂ with label := site.h, pos := 0, env := ρ₂' })
        hpfi sf hfn1 hfn2 hlbl1 hpos1 rfl rfl hdsts houterH hrest hst1
    exact ⟨s₂', sm_star_trans (star_of_step hjmp) hstarH, hrel', hpot'⟩
  -- Blocks `g0`, `g1`, `g2`, `hopFast`, `h4`
  have hqG0 := buildSM4_get_g0 F site hphLt
  have hqG1 := buildSM4_get_g1 F site hphLt
  have hqHop0 := buildSM4_get_hopOrig0 F site hphLt
  have hqG2 := buildSM4_get_g2 F site hphLt
  have hqHop1 := buildSM4_get_hopOrig1 F site hphLt
  have hqFast := buildSM4_get_hopFast F site hphLt
  have hqHop2 := buildSM4_get_hopOrig2 F site hphLt
  have hqH4 := buildSM4_get_h4 F site hphLt sf.hhBlk
  have hminLimNat : (UInt64.ofNat (3 * site.step + 1)).toNat = 3 * site.step + 1 :=
    word_ofNat_toNat_lt (by rcases sf.hstep with h | h <;> (rw [h]; omega))
  have hbrG0 := step_br (p := q) (mem := mem) (ctx := ctx) (fr := fr₂) (rest := rest₂)
    (va := vLim) (vb := UInt64.ofNat (3 * site.step + 1))
    (by rw [hfn2]; exact hqfi) (by rw [hlbl2]; exact hqG0) (by rw [hpos2]; rfl) rfl
    hlimPh2 (by rfl)
  by_cases hlimLo : 3 * site.step + 1 ≤ vLim.toNat
  · -- Guard 0 passes (`g0 → g1`)
    have hc0 : Cond.holds .uge .w64 vLim (UInt64.ofNat (3 * site.step + 1)) = true := by
      rw [sm_cond_uge64, hminLimNat]; exact decide_eq_true hlimLo
    simp only [hc0, ↓reduceIte] at hbrG0
    have hch0 : decide (F.blocks.size + 1 ≤ fr₂.label) = false := by
      rw [hlbl2]; exact decide_eq_false (by omega)
    simp only [takeEdge, hqG1, evalArgs, List.mapM_nil, pure, bindParams, hch0] at hbrG0
    have hstarG1 : Sem.Star (semStep q) { mem, ctx, stack := fr₂ :: rest₂ } 0
        { mem, ctx, stack := { fr₂ with label := F.blocks.size + 1, pos := 0 } :: rest₂ } :=
      by simpa using star_of_step hbrG0
    -- Execute `lim4Reg := sub.64 limAtPh, (3*step)` at `g1[0]`
    let lim4W := vLim - UInt64.ofNat (3 * site.step)
    let sLim4 : Stmt := .assign (smLim4Reg site.off) (.bin .sub .w64 site.limAtPh (.imm (UInt64.ofNat (3 * site.step))))
    have hexLim4 : sLim4.exec fr₂.env mem ctx = some (fr₂.env.insert (smLim4Reg site.off) lim4W, mem) := by
      dsimp only [sLim4, Stmt.exec, Rhs.eval]
      rw [hlimPh2]
      simp [lim4W, Arg.eval, BinOp.eval, sm_w64_tr]
    have hstLim4 := sm_step_stmt (p := q) (mem := mem) (ctx := ctx)
      (fr := { fr₂ with label := F.blocks.size + 1, pos := 0 }) (rest := rest₂)
      (by rw [hfn2]; exact hqfi) hqG1 (by rfl) rfl hexLim4
    let ρg1 := fr₂.env.insert (smLim4Reg site.off) lim4W
    have hstarG1b : Sem.Star (semStep q) { mem, ctx, stack := fr₂ :: rest₂ } 0
        { mem, ctx, stack := { fr₂ with label := F.blocks.size + 1, pos := 1, env := ρg1 } :: rest₂ } :=
      by simpa using sm_star_trans hstarG1 (star_of_step hstLim4)
    have houterG1 : ∀ r, r < site.off → (collectBodyDefs sf.bBlk).contains r = false → ρg1[r]? = ρ₀[r]? := by
      intro r hr hnb
      rw [env_insert_ne _ _ (sm_lim4_ne_lt site.off r hr)]
      exact houter r hr hnb
    have hargsG1 : evalArgs ρg1 site.initArgs = some vs := by
      rw [evalArgs_eq_of_agree (ρ₁ := fr₂.env) (ρ₂ := ρg1) fun x hx => by
        exact env_insert_ne _ _ (sm_lim4_ne_lt site.off x (hltPh.2.2.2.2 x (hinitEdgeUse x hx)))]
      exact hargs2
    have hlim4G1 : ρg1[smLim4Reg site.off]? = some lim4W := by simp [ρg1]
    have hbrG1 := step_br (p := q) (mem := mem) (ctx := ctx)
      (fr := { fr₂ with label := F.blocks.size + 1, pos := 1, env := ρg1 }) (rest := rest₂)
      (va := lim4W) (vb := smLim58)
      (by rw [hfn2]; exact hqfi) hqG1 (by rfl) rfl (by simpa [Arg.eval] using hlim4G1) (by rfl)
    have hlim58Nat : smLim58.toNat = 2 ^ 58 := word_ofNat_toNat_lt (by omega)
    by_cases hlimHi : lim4W.toNat < 2 ^ 58
    · -- Guard 1 passes (`g1 → g2`)
      have hc1 : Cond.holds .ult .w64 lim4W smLim58 = true := by
        rw [sm_cond_ult64, hlim58Nat]; exact decide_eq_true hlimHi
      simp only [hc1, ↓reduceIte] at hbrG1
      have hch1 : decide (F.blocks.size + 3 ≤ F.blocks.size + 1) = false := decide_eq_false (by omega)
      simp only [takeEdge, hqG2, evalArgs, List.mapM_nil, pure, bindParams, hch1] at hbrG1
      have hstarG2 : Sem.Star (semStep q) { mem, ctx, stack := fr₂ :: rest₂ } 0
          { mem, ctx, stack := { fr₂ with label := F.blocks.size + 3, pos := 0, env := ρg1 } :: rest₂ } :=
        by simpa using sm_star_trans hstarG1b (star_of_step hbrG1)
      have hivInitG1 : site.ivInit.eval ρg1 = some vIv0 := by
        rw [agree_arg_eval (ρ₁ := fr₂.env) (ρ₂ := ρg1) fun x hx => by
          have hmem : x ∈ site.initArgs.flatMap Arg.uses :=
            List.mem_flatMap.2 ⟨site.ivInit, List.mem_of_getElem? sf.hivInit, hx⟩
          exact env_insert_ne _ _ (sm_lim4_ne_lt site.off x (hltPh.2.2.2.2 x (hinitEdgeUse x hmem)))]
        exact hivInit2
      have hminIvNat : (UInt64.ofNat site.info.minIv).toNat = site.info.minIv :=
        word_ofNat_toNat_lt (by have := sf.hminIvLe; omega)
      have hbrG2 := step_br (p := q) (mem := mem) (ctx := ctx)
        (fr := { fr₂ with label := F.blocks.size + 3, pos := 0, env := ρg1 }) (rest := rest₂)
        (va := vIv0) (vb := UInt64.ofNat site.info.minIv)
        (by rw [hfn2]; exact hqfi) hqG2 (by rfl) rfl hivInitG1 (by rfl)
      by_cases hivLo : site.info.minIv ≤ vIv0.toNat
      · -- Guard 2 passes (`g2 → hopFast → h4`), then delegate to `sm_step_atH4`!
        have hc2 : Cond.holds .uge .w64 vIv0 (UInt64.ofNat site.info.minIv) = true := by
          rw [sm_cond_uge64, hminIvNat]; exact decide_eq_true hivLo
        simp only [hc2, ↓reduceIte] at hbrG2
        have hch2 : decide (F.blocks.size + 5 ≤ F.blocks.size + 3) = false := decide_eq_false (by omega)
        simp only [takeEdge, hqFast, evalArgs, List.mapM_nil, pure, bindParams, hch2] at hbrG2
        have hstarFast : Sem.Star (semStep q) { mem, ctx, stack := fr₂ :: rest₂ } 0
            { mem, ctx, stack := { fr₂ with label := F.blocks.size + 5, pos := 0, env := ρg1 } :: rest₂ } :=
          by simpa using sm_star_trans hstarG2 (star_of_step hbrG2)
        have hvsLen : sf.hBlk.params.length = vs.length := sm_bindParams_len hbind
        obtain ⟨ρh4, hbp4⟩ := bindParams_of_len ρg1 (by simp [hvsLen] : ((List.range sf.hBlk.params.length).map (smParamReg site.off)).length = vs.length)
        have hchFast : decide (F.blocks.size + 7 ≤ F.blocks.size + 5) = false := decide_eq_false (by omega)
        have hjmpFast := step_jump (p := q) (mem := mem) (ctx := ctx)
          (fr := { fr₂ with label := F.blocks.size + 5, pos := 0, env := ρg1 }) (rest := rest₂)
          (by rw [hfn2]; exact hqfi) hqFast rfl rfl
        simp only [takeEdge, hqH4, hargsG1, hbp4, hchFast] at hjmpFast
        have hstarH4 : Sem.Star (semStep q) { mem, ctx, stack := fr₂ :: rest₂ } 0
            { mem, ctx, stack := { fr₂ with label := F.blocks.size + 7, pos := 0, env := ρh4 } :: rest₂ } :=
          by simpa using sm_star_trans hstarFast (star_of_step hjmpFast)
        have hlim4H4 : ρh4[smLim4Reg site.off]? = some lim4W := by
          rw [bindParams_get_of_not_mem hbp4 (fun hm => by
            rcases List.mem_map.1 hm with ⟨k, _, hk⟩; exact sm_param_ne_lim4 site.off k hk)]
          exact hlim4G1
        have hparamsH4 : ∀ k pk, k < sf.hBlk.params.length → sf.hBlk.params[k]? = some pk →
            ρh4[smParamReg site.off k]? = fr₁.env[pk]? := by
          intro k pk hk hpk
          have hkvs : k < vs.length := by omega
          have hvsK : vs[k]? = some vs[k] := by simp [hkvs]
          have hps4K : ((List.range sf.hBlk.params.length).map (smParamReg site.off))[k]? = some (smParamReg site.off k) := by
            simp [hk]
          rw [bindParams_get_of_nodup (bindParams_ps4_nodup site.off sf.hBlk.params.length) hbp4 hps4K hvsK,
              bindParams_get_of_nodup sf.hnd hbind hpk hvsK]
        have hparamsDefH4 : ∀ k, k < sf.hBlk.params.length → ∃ v, ρh4[smParamReg site.off k]? = some v := by
          intro k hk
          have hkvs : k < vs.length := by omega
          have hps4K : ((List.range sf.hBlk.params.length).map (smParamReg site.off))[k]? = some (smParamReg site.off k) := by
            simp [hk]
          exact ⟨vs[k], bindParams_get_of_nodup (bindParams_ps4_nodup site.off sf.hBlk.params.length) hbp4 hps4K (by simp [hkvs])⟩
        have houterH4 : ∀ r, r < site.off → (collectBodyDefs sf.bBlk).contains r = false →
            (Src.NatSet.ofList sf.hBlk.params).contains r = false → ρh4[r]? = fr₁.env[r]? := by
          intro r hr hnb hnp
          rw [bindParams_get_of_not_mem hbp4 (fun hm => by
            rcases List.mem_map.1 hm with ⟨k, _, hk⟩; exact sm_param_ne_lt site.off k r hr hk)]
          rw [houterG1 r hr hnb]
          exact (bindParams_get_of_not_mem hbind ((sm_natSet_ofList_contains_false sf.hBlk.params r).1 hnp)).symm
        obtain ⟨c, s₂', hstarAt, hrel', hpot'⟩ :=
          sm_step_atH4 (fr₂ := { fr₂ with label := F.blocks.size + 7, pos := 0, env := ρh4 })
            hpfi sf hfn1 hfn2 hlbl1 hpos1 rfl rfl hdsts
            hlimLo hlimHi hivLo hlim4H4 hlimVal hivVal hparamsH4 hparamsDefH4 houterH4 hrest hst1
        exact ⟨c, s₂', by simpa using sm_star_trans hstarH4 hstarAt, hrel', hpot'⟩
      · -- Guard 2 fails (`g2 → hopOrig2 → h`)
        have hc2 : Cond.holds .uge .w64 vIv0 (UInt64.ofNat site.info.minIv) = false := by
          rw [sm_cond_uge64, hminIvNat]; exact decide_eq_false hivLo
        simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hbrG2
        have hch2 : decide (F.blocks.size + 6 ≤ F.blocks.size + 3) = false := decide_eq_false (by omega)
        simp only [takeEdge, hqHop2, evalArgs, List.mapM_nil, pure, bindParams, hch2] at hbrG2
        have hstarHop2 : Sem.Star (semStep q) { mem, ctx, stack := fr₂ :: rest₂ } 0
            { mem, ctx, stack := { fr₂ with label := F.blocks.size + 6, pos := 0, env := ρg1 } :: rest₂ } :=
          by simpa using sm_star_trans hstarG2 (star_of_step hbrG2)
        obtain ⟨s₂', hstarH, hrel', hpot'⟩ := hhopOrig 6 (.inr (.inr rfl)) ρg1 houterG1 hargsG1
        exact ⟨1 + bch.toNat, s₂', by simpa using sm_star_trans hstarHop2 hstarH, hrel',
          by rw [hpot']; cases bch <;> simp⟩
    · -- Guard 1 fails (`g1 → hopOrig1 → h`)
      have hc1 : Cond.holds .ult .w64 lim4W smLim58 = false := by
        rw [sm_cond_ult64, hlim58Nat]; exact decide_eq_false hlimHi
      simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hbrG1
      have hch1 : decide (F.blocks.size + 4 ≤ F.blocks.size + 1) = false := decide_eq_false (by omega)
      simp only [takeEdge, hqHop1, evalArgs, List.mapM_nil, pure, bindParams, hch1] at hbrG1
      have hstarHop1 : Sem.Star (semStep q) { mem, ctx, stack := fr₂ :: rest₂ } 0
          { mem, ctx, stack := { fr₂ with label := F.blocks.size + 4, pos := 0, env := ρg1 } :: rest₂ } :=
        by simpa using sm_star_trans hstarG1b (star_of_step hbrG1)
      obtain ⟨s₂', hstarH, hrel', hpot'⟩ := hhopOrig 4 (.inr (.inl rfl)) ρg1 houterG1 hargsG1
      exact ⟨1 + bch.toNat, s₂', by simpa using sm_star_trans hstarHop1 hstarH, hrel',
        by rw [hpot']; cases bch <;> simp⟩
  · -- Guard 0 fails (`g0 → hopOrig0 → h`)
    have hc0 : Cond.holds .uge .w64 vLim (UInt64.ofNat (3 * site.step + 1)) = false := by
      rw [sm_cond_uge64, hminLimNat]; exact decide_eq_false hlimLo
    simp only [hc0, Bool.false_eq_true, ↓reduceIte] at hbrG0
    have hch0 : decide (F.blocks.size + 2 ≤ fr₂.label) = false := by
      rw [hlbl2]; exact decide_eq_false (by omega)
    simp only [takeEdge, hqHop0, evalArgs, List.mapM_nil, pure, bindParams, hch0] at hbrG0
    have hstarHop0 : Sem.Star (semStep q) { mem, ctx, stack := fr₂ :: rest₂ } 0
        { mem, ctx, stack := { fr₂ with label := F.blocks.size + 2, pos := 0 } :: rest₂ } :=
      by simpa using star_of_step hbrG0
    obtain ⟨s₂', hstarH, hrel', hpot'⟩ := hhopOrig 2 (.inl rfl) fr₂.env houter hargs2
    exact ⟨1 + bch.toNat, s₂', by simpa using sm_star_trans hstarHop0 hstarH, hrel',
      by rw [hpot']; cases bch <;> simp⟩

/-- Stepping from `betweenLanes lane` (`0 < lane < 4`, `F` at `h`, `G` at `fastBody`). -/
private theorem sm_step_betweenLanes {p : Program} {fi : FunId} {F : Func} {site : StripMine4Site}
    (hpfi : p.funcs[fi]? = some F) (sf : SmSiteFacts F site)
    {fr₁ fr₂ : Frame} {rest₁ rest₂ : List Frame} {mem : X86.Memory} {ctx : Word}
    {lane : Nat} {vLim vIv0 : Word} {s₁' : State} {bch : Bool}
    (hfn1 : fr₁.fn = fi) (hfn2 : fr₂.fn = fi)
    (hlanePos : 0 < lane) (hlaneLt : lane < 4)
    (hlbl1 : fr₁.label = site.h) (hpos1 : fr₁.pos = 0)
    (hlbl2 : fr₂.label = F.blocks.size + 8)
    (hdsts : fr₂.dsts = fr₁.dsts)
    (hpos2 : fr₂.pos = (if site.step == 2 then 1 else 0) + lane * site.info.emitted.length)
    (hlimLo : 3 * site.step + 1 ≤ vLim.toNat)
    (hlimHi : (vLim - UInt64.ofNat (3 * site.step)).toNat < 2 ^ 58)
    (hivLo : site.info.minIv ≤ vIv0.toNat)
    (hivLt : vIv0.toNat < (vLim - UInt64.ofNat (3 * site.step)).toNat)
    (hlim4 : fr₂.env[smLim4Reg site.off]? = some (vLim - UInt64.ofNat (3 * site.step)))
    (hlimVal : site.limArg.eval fr₁.env = some vLim)
    (hiv1 : fr₁.env[site.iv]? = some (vIv0 + UInt64.ofNat (lane * site.step)))
    (hiv0 : fr₂.env[smParamReg site.off site.ivIdx]? = some vIv0)
    (hidx0 : site.step = 2 → fr₂.env[smIdx0Reg site.off sf.hBlk.params.length]? = some (vIv0 >>> 1))
    (hparams : ∀ k pk, k < sf.hBlk.params.length → k ≠ site.ivIdx → sf.hBlk.params[k]? = some pk →
      fr₂.env[smParamReg site.off k]? = fr₁.env[pk]?)
    (hparamsDef : ∀ k, k < sf.hBlk.params.length → ∃ v, fr₂.env[smParamReg site.off k]? = some v)
    (houter : ∀ r, r < site.off → (collectBodyDefs sf.bBlk).contains r = false →
      (Src.NatSet.ofList sf.hBlk.params).contains r = false →
      fr₂.env[r]? = fr₁.env[r]?)
    (hrest : SmStackRel F site fi (collectBodyDefs sf.bBlk) rest₁ rest₂)
    (hst1 : step p { mem, ctx, stack := fr₁ :: rest₁ } = .next s₁' bch) :
    let q : Program := { p with funcs := p.funcs.set! fi (buildStripMine4Func F site) }
    ∃ c s₂',
      Sem.Star (semStep q) { mem, ctx, stack := fr₂ :: rest₂ } c s₂' ∧
      SmStateRel F site fi sf s₁' s₂' ∧
      bch.toNat + smPot F site fi s₁' s₂' ≤ 4 * c + (3 - lane) := by
  intro q
  have hszH : sf.hBlk.body.size = 0 := by simp [sf.hhBody]
  have hlim4Nat := sm_lim_sub_toNat sf.hstep hlimLo
  have hlsLt : lane * site.step < 2 ^ 64 := by rcases sf.hstep with h | h <;> (rw [h]; omega)
  have hivLNat : (vIv0 + UInt64.ofNat (lane * site.step)).toNat = vIv0.toNat + lane * site.step := by
    rw [UInt64.toNat_add, word_ofNat_toNat_lt hlsLt]
    have : vIv0.toNat + lane * site.step < 2 ^ 64 := by rcases sf.hstep with h | h <;> (rw [h]; omega)
    exact Nat.mod_eq_of_lt this
  have hcond : Cond.holds .ult .w64 (vIv0 + UInt64.ofNat (lane * site.step)) vLim = true := by
    rw [sm_cond_ult64, hivLNat]
    exact decide_eq_true (by rcases sf.hstep with h | h <;> (rw [h]; omega))
  have hst1' := step_br (p := p) (mem := mem) (ctx := ctx) (fr := fr₁) (rest := rest₁)
    (va := vIv0 + UInt64.ofNat (lane * site.step)) (vb := vLim)
    (by rw [hfn1]; exact hpfi) (by rw [hlbl1]; exact sf.hhBlk) (by rw [hpos1, hszH]) sf.hhTerm
    (by simpa [Arg.eval] using hiv1) hlimVal
  simp only [hcond, ↓reduceIte] at hst1'
  have hch1 : decide (site.b ≤ fr₁.label) = false := by
    rw [hlbl1]; exact decide_eq_false (Nat.not_le_of_lt sf.hh_lt)
  simp only [takeEdge, sf.hbBlk, sf.hbParams, evalArgs, List.mapM_nil, pure, bindParams, hch1] at hst1'
  rw [hst1'] at hst1; simp only [Step.next.injEq] at hst1
  obtain ⟨rfl, rfl⟩ := hst1
  have hinfo0 : analyzeStripMine4BodyGo sf.hBlk.params (Src.NatSet.ofList sf.hBlk.params)
      site.ivIdx site.iv site.step (collectBodyDefs sf.bBlk) site.off
      (Src.NatMap.leaf.insert site.iv (IvExpr.ivOff 0)) 0 .leaf [] (sf.bBlk.body.toList.drop 0) = some site.info := by
    simpa [analyzeStripMine4Body] using sf.hinfo
  have hivMap0 : ∀ x e, (Src.NatMap.leaf.insert site.iv (IvExpr.ivOff 0)).get? x = some e →
      fr₁.env[x]? = some (e.eval site.step vIv0 lane) := by
    intro x e hgx
    rw [Src.NatMap.get?_insert] at hgx
    split at hgx
    · rename_i heq; subst heq; cases hgx
      simp [IvExpr.eval, Lir.dispWord, hiv1]
    · simp [Src.NatMap.get?] at hgx
  have hprefBase : smPrefixStep sf.hBlk.params (Src.NatSet.ofList sf.hBlk.params) site.ivIdx site.iv site.step
      (collectBodyDefs sf.bBlk) site.off
      (Src.NatMap.leaf.insert site.iv (IvExpr.ivOff 0), 0, .leaf, [])
      (sf.bBlk.body.toList.take 0) =
      some (Src.NatMap.leaf.insert site.iv (IvExpr.ivOff 0), 0, .leaf, []) := rfl
  have hpos2' : fr₂.pos = (if site.step == 2 then 1 else 0) + lane * site.info.emitted.length + ([] : List Stmt).length := by
    simpa using hpos2
  have hrel' : SmStateRel F site fi sf
      { mem, ctx, stack := { fr₁ with label := site.b, pos := 0 } :: rest₁ }
      { mem, ctx, stack := fr₂ :: rest₂ } :=
    ⟨rfl, rfl, SmTopRel.inLane (lane := lane) (vLim := vLim) (vIv0 := vIv0)
      hfn1 hfn2 hlaneLt rfl (Nat.zero_le _) hlbl2 hdsts hprefBase hinfo0 hpos2'
      hlimLo hlimHi hivLo hivLt hlim4 hlimVal hiv1 hiv0 hidx0 hparams hparamsDef houter
      hivMap0 (fun x hx => by simp [sm_natSet_contains_leaf] at hx), hrest⟩
  have hpot' : smPot F site fi
      { mem, ctx, stack := { fr₁ with label := site.b, pos := 0 } :: rest₁ }
      { mem, ctx, stack := fr₂ :: rest₂ } = 3 - lane :=
    smPot_inLane F site fi sf rfl rfl hfn1 rfl hlbl2 hprefBase hpos2'
  exact ⟨0, _, .refl _, hrel', by rw [hpot']; simp⟩

/-- Helper: `analyzeStripMine4Body` implies every `r` in `info.nonIvDefs` is `< off` and in `bDefs`,
and every `r ∈ ps` is NOT in `bDefs` or `info.nonIvDefs`. -/
private theorem sm_body_info_props {F : Func} {site : StripMine4Site} (sf : SmSiteFacts F site) :
    (∀ x, site.info.nonIvDefs.contains x = true → (collectBodyDefs sf.bBlk).contains x = true ∧ x < site.off) ∧
    (∀ x, (Src.NatSet.ofList sf.hBlk.params).contains x = true → (collectBodyDefs sf.bBlk).contains x = false) := by
  have hltB := funcRegsLt_block sf.hoffLt sf.hbBlk
  have hdisj0 : ∀ x, (Src.NatMap.leaf.insert site.iv (IvExpr.ivOff 0)).contains x = true →
      (Src.NatMap.leaf : Src.NatSet).contains x = false := fun _ _ => rfl
  obtain ⟨_, _, _, _, _, hnonDom, _⟩ := analyzeGo_mono _ _ _ _ _ _ hdisj0 sf.hinfo
  have hnonB : ∀ x, site.info.nonIvDefs.contains x = true → (collectBodyDefs sf.bBlk).contains x = true ∧ x < site.off := by
    intro x hx
    rcases hnonDom x hx with hleaf | ⟨s, hs, hxd⟩
    · simp [sm_natSet_contains_leaf] at hleaf
    · exact ⟨(sm_collectBodyDefs_contains sf.bBlk x).2 ⟨s, hs, hxd⟩, (hltB.2.1 s hs).1 x hxd⟩
  have hpsNotDef : ∀ (ss : List Stmt) (ivM : Src.NatMap IvExpr) (mI : Nat) (nI : Src.NatSet) (rE : List Stmt) (inf : StripMine4BodyInfo),
      analyzeStripMine4BodyGo sf.hBlk.params (Src.NatSet.ofList sf.hBlk.params) site.ivIdx site.iv site.step
        (collectBodyDefs sf.bBlk) site.off ivM mI nI rE ss = some inf →
      ∀ st ∈ ss, ∀ y ∈ st.defs, (Src.NatSet.ofList sf.hBlk.params).contains y = false := by
    intro ss
    induction ss with
    | nil => intro _ _ _ _ _ _ _ h; cases h
    | cons s0 rest ih =>
        intro ivM mI nI rE inf h st hst y hy
        simp only [analyzeStripMine4BodyGo] at h
        cases s0 with
        | call _ _ _ => cases h
        | assign z rhs =>
            dsimp only at h; split at h
            · cases h
            · rename_i hf
              simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hf
              rcases List.mem_cons.1 hst with rfl | hrest
              · simp only [Stmt.defs, List.mem_singleton] at hy; subst hy; exact hf.1.1
              · cases hcl : classifyIvRhs site.step site.iv ivM mI rhs with
                | some pair => rw [hcl] at h; exact ih _ _ _ _ _ h st hrest y hy
                | none =>
                    rw [hcl] at h; dsimp only at h; split at h
                    · exact ih _ _ _ _ _ h st hrest y hy
                    · cases h
        | limb r1 r2 op =>
            dsimp only at h; split at h
            · cases h
            · rename_i hf
              simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hf
              rcases List.mem_cons.1 hst with rfl | hrest
              · simp only [Stmt.defs, List.mem_cons, List.not_mem_nil, or_false] at hy
                rcases hy with rfl | rfl
                · exact hf.1.1.1.1.1.2
                · exact hf.1.1.1.1.2
              · split at h
                · exact ih _ _ _ _ _ h st hrest y hy
                · cases h
        | store w m val =>
            dsimp only at h; split at h
            · rcases List.mem_cons.1 hst with rfl | hrest
              · simp [Stmt.defs] at hy
              · exact ih _ _ _ _ _ h st hrest y hy
            · cases h
  refine ⟨hnonB, fun x hx => ?_⟩
  cases hc : (collectBodyDefs sf.bBlk).contains x
  · rfl
  · obtain ⟨st, hst, hxd⟩ := (sm_collectBodyDefs_contains sf.bBlk x).1 hc
    have hnot := hpsNotDef _ _ _ _ _ _ sf.hinfo st hst x hxd
    rw [hnot] at hx; cases hx

private theorem sm_prefix_disj {ps : List VReg} {psSet : Src.NatSet} {ivIdx iv step : Nat}
    {bDefs : Src.NatSet} {off : VReg} :
    ∀ (pref : List Stmt) (ivM : Src.NatMap IvExpr) (mI : Nat) (nI : Src.NatSet) (rE : List Stmt)
      (ivM' : Src.NatMap IvExpr) (mI' : Nat) (nI' : Src.NatSet) (rE' : List Stmt),
      (∀ x, ivM.contains x = true → nI.contains x = false) →
      ivM.get? iv = some (.ivOff 0) →
      smPrefixStep ps psSet ivIdx iv step bDefs off (ivM, mI, nI, rE) pref = some (ivM', mI', nI', rE') →
      (∀ x, ivM'.contains x = true → nI'.contains x = false) ∧ ivM'.get? iv = some (.ivOff 0) := by
  intro pref
  induction pref with
  | nil =>
      intro _ _ _ _ _ _ _ _ hd hiv h; simp [smPrefixStep] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h; exact ⟨hd, hiv⟩
  | cons s0 rest ih =>
      intro ivM mI nI rE ivM' mI' nI' rE' hd hiv h
      simp only [smPrefixStep] at h
      cases s0 with
      | call _ _ _ => cases h
      | assign x rhs =>
          dsimp only at h; split at h
          · cases h
          · rename_i hf
            simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hf
            obtain ⟨⟨_, hni⟩, hnn⟩ := hf
            cases hcl : classifyIvRhs step iv ivM mI rhs with
            | some pair =>
                rw [hcl] at h; dsimp only at h
                have hne : iv ≠ x := fun heq => by subst heq; simp [Src.NatMap.contains, hiv] at hni
                exact ih _ _ _ _ _ _ _ _ (fun y hy => by
                  rw [sm_natMap_contains_insert] at hy; simp only [Bool.or_eq_true, beq_iff_eq] at hy
                  rcases hy with rfl | hy
                  · exact hnn
                  · exact hd y hy)
                  (by rw [Src.NatMap.get?_insert]; simp [hne, hiv]) h
            | none =>
                rw [hcl] at h; dsimp only at h; split at h
                · exact ih _ _ _ _ _ _ _ _ (fun y hy => by
                    rw [sm_natSet_contains_insert]
                    have hne : y ≠ x := fun heq => by subst heq; rw [hni] at hy; cases hy
                    simp [beq_false_of_ne hne, hd y hy]) hiv h
                · cases h
      | limb r1 r2 op =>
          dsimp only at h; split at h
          · cases h
          · rename_i hf
            simp only [Bool.or_eq_true, not_or, beq_iff_eq, Bool.not_eq_true] at hf
            obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hni1⟩, hni2⟩, _⟩, _⟩ := hf
            split at h
            · exact ih _ _ _ _ _ _ _ _ (fun y hy => by
                rw [sm_natSet_contains_insert, sm_natSet_contains_insert]
                have hne1 : y ≠ r1 := fun heq => by subst heq; rw [hni1] at hy; cases hy
                have hne2 : y ≠ r2 := fun heq => by subst heq; rw [hni2] at hy; cases hy
                simp [beq_false_of_ne hne1, beq_false_of_ne hne2, hd y hy]) hiv h
            · cases h
      | store w m val =>
          dsimp only at h; split at h
          · exact ih _ _ _ _ _ _ _ _ hd hiv h
          · cases h

/-- Stepping from `inLane lane` (`lane < 4`, `F` at `(b, pos)`, `G` at `fastBody`). -/
private theorem sm_step_inLane {p : Program} {fi : FunId} {F : Func} {site : StripMine4Site}
    (hpfi : p.funcs[fi]? = some F) (sf : SmSiteFacts F site)
    {fr₁ fr₂ : Frame} {rest₁ rest₂ : List Frame} {mem : X86.Memory} {ctx : Word}
    {lane : Nat} {vLim vIv0 : Word}
    {ivMapP : Src.NatMap IvExpr} {minIvP : Nat} {nonIvP : Src.NatSet} {revEmP : List Stmt}
    {s₁' : State} {bch : Bool}
    (hfn1 : fr₁.fn = fi) (hfn2 : fr₂.fn = fi)
    (hlane : lane < 4)
    (hlbl1 : fr₁.label = site.b) (hposLe : fr₁.pos ≤ sf.bBlk.body.size)
    (hlbl2 : fr₂.label = F.blocks.size + 8)
    (hdsts : fr₂.dsts = fr₁.dsts)
    (hpref : smPrefixStep sf.hBlk.params (Src.NatSet.ofList sf.hBlk.params) site.ivIdx site.iv site.step
      (collectBodyDefs sf.bBlk) site.off
      (Src.NatMap.leaf.insert site.iv (.ivOff 0), 0, .leaf, [])
      (sf.bBlk.body.toList.take fr₁.pos) = some (ivMapP, minIvP, nonIvP, revEmP))
    (hsuff : analyzeStripMine4BodyGo sf.hBlk.params (Src.NatSet.ofList sf.hBlk.params)
      site.ivIdx site.iv site.step (collectBodyDefs sf.bBlk) site.off
      ivMapP minIvP nonIvP revEmP (sf.bBlk.body.toList.drop fr₁.pos) = some site.info)
    (hpos2 : fr₂.pos = (if site.step == 2 then 1 else 0) + lane * site.info.emitted.length + revEmP.length)
    (hlimLo : 3 * site.step + 1 ≤ vLim.toNat)
    (hlimHi : (vLim - UInt64.ofNat (3 * site.step)).toNat < 2 ^ 58)
    (hivLo : site.info.minIv ≤ vIv0.toNat)
    (hivLt : vIv0.toNat < (vLim - UInt64.ofNat (3 * site.step)).toNat)
    (hlim4 : fr₂.env[smLim4Reg site.off]? = some (vLim - UInt64.ofNat (3 * site.step)))
    (hlimVal : site.limArg.eval fr₁.env = some vLim)
    (hiv1 : fr₁.env[site.iv]? = some (vIv0 + UInt64.ofNat (lane * site.step)))
    (hiv0 : fr₂.env[smParamReg site.off site.ivIdx]? = some vIv0)
    (hidx0 : site.step = 2 → fr₂.env[smIdx0Reg site.off sf.hBlk.params.length]? = some (vIv0 >>> 1))
    (hparams : ∀ k pk, k < sf.hBlk.params.length → k ≠ site.ivIdx → sf.hBlk.params[k]? = some pk →
      fr₂.env[smParamReg site.off k]? = fr₁.env[pk]?)
    (hparamsDef : ∀ k, k < sf.hBlk.params.length → ∃ v, fr₂.env[smParamReg site.off k]? = some v)
    (houter : ∀ r, r < site.off → (collectBodyDefs sf.bBlk).contains r = false →
      (Src.NatSet.ofList sf.hBlk.params).contains r = false →
      fr₂.env[r]? = fr₁.env[r]?)
    (hivMap : ∀ x e, ivMapP.get? x = some e → fr₁.env[x]? = some (e.eval site.step vIv0 lane))
    (hnonIv : ∀ x, nonIvP.contains x = true →
      fr₂.env[smLaneReg site.off sf.hBlk.params.length lane x]? = fr₁.env[x]?)
    (hrest : SmStackRel F site fi (collectBodyDefs sf.bBlk) rest₁ rest₂)
    (hst1 : step p { mem, ctx, stack := fr₁ :: rest₁ } = .next s₁' bch) :
    let q : Program := { p with funcs := p.funcs.set! fi (buildStripMine4Func F site) }
    ∃ c s₂',
      Sem.Star (semStep q) { mem, ctx, stack := fr₂ :: rest₂ } c s₂' ∧
      SmStateRel F site fi sf s₁' s₂' ∧
      bch.toNat + smPot F site fi s₁' s₂' ≤ 4 * c + (3 - lane) := by
  intro q
  obtain ⟨hqfi, _⟩ := sm_q_funcs_eq (site := site) hpfi
  have hphLt : site.ph < F.blocks.size := Nat.lt_trans sf.hph_lt (Nat.lt_trans sf.hh_lt sf.hb_lt)
  have hivIdxLt : site.ivIdx < sf.hBlk.params.length := (List.getElem?_eq_some_iff.1 sf.hiv).1
  have hpsEq : (F.blocks[site.h]?.map (·.params)).getD [] = sf.hBlk.params := by rw [sf.hhBlk]; rfl
  have hqH4 := buildSM4_get_h4 F site hphLt sf.hhBlk
  have hqFB := buildSM4_get_fastBody F site hphLt sf.hhBlk
  have hltB := funcRegsLt_block sf.hoffLt sf.hbBlk
  have hlim4Nat := sm_lim_sub_toNat sf.hstep hlimLo
  have hiv0Hi : vIv0.toNat < 2 ^ 58 := Nat.lt_trans hivLt hlimHi
  obtain ⟨hdisjP, hivP⟩ := sm_prefix_disj _ _ _ _ _ _ _ _ _ (fun _ _ => rfl)
    (by simp [Src.NatMap.get?_insert]) hpref
  obtain ⟨hminP, ⟨suffEm, hemEq⟩, hsubIv, hsubNon, hdomIv, hdomNon, hdisjInfo⟩ :=
    analyzeGo_mono _ _ _ _ _ _ hdisjP hsuff
  obtain ⟨hnonBLt, hpsNotB⟩ := sm_body_info_props sf
  -- Helper: `limArg.eval` is invariant when inserting a `bDefs` reg `y` into `fr₁.env`
  have hlimInv : ∀ (y : VReg) (vy : Word), (collectBodyDefs sf.bBlk).contains y = true →
      site.limArg.eval (fr₁.env.insert y vy) = some vLim := by
    intro y vy hyb
    have hspec := sf.hlimSpec
    cases hlim : site.limArg with
    | imm k => rw [hlim] at hlimVal; exact hlimVal
    | v r =>
        rw [hlim] at hspec hlimVal
        have hne : y ≠ r := fun heq => by subst heq; have hnb := hspec.2.1; rw [hyb] at hnb; cases hnb
        simpa [Arg.eval, env_insert_ne _ _ hne] using hlimVal
  by_cases hlt : fr₁.pos < sf.bBlk.body.size
  · -- Body statement `s = sf.bBlk.body[fr₁.pos]`
    have hsGet : sf.bBlk.body[fr₁.pos]? = some sf.bBlk.body[fr₁.pos] := by simp [hlt]
    let s := sf.bBlk.body[fr₁.pos]
    change sf.bBlk.body[fr₁.pos]? = some s at hsGet
    have hdrop : sf.bBlk.body.toList.drop fr₁.pos = s :: sf.bBlk.body.toList.drop (fr₁.pos + 1) := by
      have hltL : fr₁.pos < sf.bBlk.body.toList.length := by simpa using hlt
      rw [List.drop_eq_getElem_cons hltL]; rfl
    have htakeSucc : sf.bBlk.body.toList.take (fr₁.pos + 1) = sf.bBlk.body.toList.take fr₁.pos ++ [s] := by
      have hltL : fr₁.pos < sf.bBlk.body.toList.length := by simpa using hlt
      rw [List.take_succ_eq_append_getElem hltL]; rfl
    have hsMem : s ∈ sf.bBlk.body.toList := Array.mem_toList_iff.2 (Array.mem_of_getElem? hsGet)
    have hdefB : ∀ y ∈ s.defs, (collectBodyDefs sf.bBlk).contains y = true := fun y hy =>
      (sm_collectBodyDefs_contains sf.bBlk y).2 ⟨s, hsMem, hy⟩
    have hdefLt : ∀ y ∈ s.defs, y < site.off := (hltB.2.1 s hsMem).1
    have huseLt : ∀ y ∈ s.uses, y < site.off := (hltB.2.1 s hsMem).2
    -- Build `LaneAgree` for non-IV statement execution
    have hLA : LaneAgree sf.hBlk.params site.ivIdx site.step (collectBodyDefs sf.bBlk) site.off
        ivMapP nonIvP site.info vIv0 lane fr₁.env fr₂.env := {
      hnd := sf.hnd, hstep := sf.hstep, hlane, hivIdx := hivIdxLt,
      hoff := fun r hr => (hnonBLt r hr).2, hiv0, hidx0, hparams, houter, hivMap, hnonIv,
      hsubIv, hsubNon, hdomNon := fun r hr => (hnonBLt r hr).1,
      hdomIv := fun x hx => by
        rcases hdomIv x hx with h | ⟨s', hs', hxd⟩
        · exact .inl h
        · exact .inr ((sm_collectBodyDefs_contains sf.bBlk x).2 ⟨s', List.mem_of_mem_drop hs', hxd⟩),
      hdisjInfo, hdisjPsB := hpsNotB,
      hdisjPsNon := fun x hx => (by
        cases hc : site.info.nonIvDefs.contains x
        · rfl
        · have := (hnonBLt x hc).1; rw [hpsNotB x hx] at this; cases this),
      hivMem := by rw [sf.hiv]; simp [List.getElem!_eq_getElem?_getD, sf.hiv],
      hivInMap := by rw [List.getElem!_eq_getElem?_getD, sf.hiv]; exact hivP
    }
    -- Build `fastBody.body[fr₂.pos]?` lookup for emitted statements
    have hfbStmt : ∀ (hhead : suffEm.head? = some s),
        (buildStripMine4Func F site).blocks[F.blocks.size + 8]?.bind (fun blk => blk.body[fr₂.pos]?) =
          some (smEmitStmt sf.hBlk.params site.ivIdx site.step site.info.ivMap site.info.nonIvDefs site.off lane s) := by
      intro hhead
      rw [hqFB]
      have hlenE : revEmP.length < site.info.emitted.length := by
        cases suffEm with
        | nil => simp at hhead
        | cons s' rest =>
            simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
            rw [hemEq]; simp
      have hgetE : site.info.emitted[revEmP.length]? = some s := by
        cases suffEm with
        | nil => simp at hhead
        | cons s' rest =>
            simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
            rw [hemEq, List.getElem?_append_right (by simp)]
            simp
      have hprefLen : (if site.step == 2 then
          [Stmt.assign (smIdx0Reg site.off sf.hBlk.params.length)
            (.bin .shr .w64 (.v (smParamReg site.off site.ivIdx)) (.imm 1))] else []).length =
          (if site.step == 2 then 1 else 0) := by
        split <;> rfl
      have hlanesLen : ([0, 1, 2, 3].flatMap fun l =>
          site.info.emitted.map (smEmitStmt sf.hBlk.params site.ivIdx site.step site.info.ivMap site.info.nonIvDefs site.off l)).length =
          4 * site.info.emitted.length :=
        flatMap_lanes_length _ site.info.emitted.length (fun _ _ => by simp)
      simp only [Option.bind_some, sm_toArray_getElem?]
      rw [hpos2]
      have hlaneBound : lane * site.info.emitted.length + revEmP.length < 4 * site.info.emitted.length := by
        have hle3 : lane ≤ 3 := by omega
        have hmul : lane * site.info.emitted.length ≤ 3 * site.info.emitted.length := Nat.mul_le_mul_right _ hle3
        omega
      rw [List.getElem?_append_left (by rw [List.length_append, hprefLen, hlanesLen]; omega)]
      rw [List.getElem?_append_right (by rw [hprefLen]; omega)]
      have hidxEq : (if site.step == 2 then 1 else 0) + lane * site.info.emitted.length + revEmP.length -
          (if site.step == 2 then [Stmt.assign (smIdx0Reg site.off sf.hBlk.params.length)
            (.bin .shr .w64 (.v (smParamReg site.off site.ivIdx)) (.imm 1))] else []).length =
          lane * site.info.emitted.length + revEmP.length := by rw [hprefLen]; omega
      rw [hidxEq, flatMap_lanes_getElem? _ site.info.emitted.length (fun _ _ => by simp) hlane hlenE]
      simp [List.getElem?_map, hgetE]
    rw [hdrop] at hsuff
    simp only [analyzeStripMine4BodyGo] at hsuff
    cases hs : s with
    | call _ _ _ => rw [hs] at hsuff; cases hsuff
    | assign x rhs =>
        rw [hs] at hsuff hsGet hdefB hdefLt huseLt htakeSucc hdrop hfbStmt
        dsimp only at hsuff
        split at hsuff
        · cases hsuff
        · rename_i hfresh
          simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hfresh
          obtain ⟨⟨hnotPsX, hnotIvX⟩, hnotNonX⟩ := hfresh
          have hxB : (collectBodyDefs sf.bBlk).contains x = true := hdefB x (by simp [Stmt.defs])
          have hxLt : x < site.off := hdefLt x (by simp [Stmt.defs])
          have hxNeIv : x ≠ site.iv := fun heq => by
            subst heq; simp [Src.NatMap.contains, hivP] at hnotIvX
          have hxNePs : ∀ k pk, k < sf.hBlk.params.length → sf.hBlk.params[k]? = some pk → x ≠ pk := by
            intro k pk _ hpk heq; subst heq
            have := (sm_natSet_ofList_contains sf.hBlk.params x).2 (List.mem_of_getElem? hpk)
            rw [hnotPsX] at this; cases this
          -- Unpack source step on `.assign x rhs`
          have hst1Eq : step p { mem, ctx, stack := fr₁ :: rest₁ } =
              match rhs.eval fr₁.env mem ctx with
              | some v => .next { mem, ctx, stack := { fr₁ with pos := fr₁.pos + 1, env := fr₁.env.insert x v } :: rest₁ } false
              | none => .stuck := by
            cases hv : rhs.eval fr₁.env mem ctx with
            | some v =>
                exact sm_step_stmt (p := p) (mem := mem) (ctx := ctx) (fr := fr₁) (rest := rest₁)
                  (by rw [hfn1]; exact hpfi) (by rw [hlbl1]; exact sf.hbBlk) hsGet rfl (by simp [Stmt.exec, hv])
            | none =>
                unfold step; simp only [hfn1, hpfi, hlbl1, sf.hbBlk, hlt, ↓reduceDIte]
                rw [show sf.bBlk.body[fr₁.pos] = .assign x rhs from hs]; simp [Stmt.exec, hv]
          rw [hst1Eq] at hst1
          cases hv : rhs.eval fr₁.env mem ctx with
          | none => rw [hv] at hst1; cases hst1
          | some v =>
              rw [hv] at hst1; simp only [Step.next.injEq] at hst1
              obtain ⟨rfl, rfl⟩ := hst1
              cases hcl : classifyIvRhs site.step site.iv ivMapP minIvP rhs with
              | some pair =>
                  obtain ⟨expr, minIv'⟩ := pair
                  rw [hcl] at hsuff; dsimp only at hsuff
                  have hdisjNext : ∀ y, (ivMapP.insert x expr).contains y = true → nonIvP.contains y = false := by
                    intro y hy
                    rw [sm_natMap_contains_insert] at hy; simp only [Bool.or_eq_true, beq_iff_eq] at hy
                    rcases hy with rfl | hy
                    · exact hnotNonX
                    · exact hdisjP y hy
                  obtain ⟨hminLe', _, _, _, _, _, _⟩ := analyzeGo_mono _ _ _ _ _ _ hdisjNext hsuff
                  obtain ⟨_, hrv⟩ := classifyIvRhs_eval sf.hstep hlane (Nat.le_trans hminLe' hivLo) hiv0Hi hiv1 hivMap hcl
                  rw [hv] at hrv; cases hrv
                  have hpref' : smPrefixStep sf.hBlk.params (Src.NatSet.ofList sf.hBlk.params) site.ivIdx site.iv site.step
                      (collectBodyDefs sf.bBlk) site.off
                      (Src.NatMap.leaf.insert site.iv (.ivOff 0), 0, .leaf, [])
                      (sf.bBlk.body.toList.take (fr₁.pos + 1)) =
                      some (ivMapP.insert x expr, minIv', nonIvP, revEmP) := by
                    rw [htakeSucc]
                    refine smPrefixStep_snoc _ _ _ _ _ hpref ?_
                    simp [smPrefixStep, hnotPsX, hnotIvX, hnotNonX, hcl]
                  have hrel' : SmStateRel F site fi sf
                      { mem, ctx, stack := { fr₁ with pos := fr₁.pos + 1, env := fr₁.env.insert x (expr.eval site.step vIv0 lane) } :: rest₁ }
                      { mem, ctx, stack := fr₂ :: rest₂ } :=
                    ⟨rfl, rfl, SmTopRel.inLane (lane := lane) (vLim := vLim) (vIv0 := vIv0)
                      hfn1 hfn2 hlane hlbl1 (Nat.succ_le_of_lt hlt) hlbl2 hdsts hpref' hsuff hpos2
                      hlimLo hlimHi hivLo hivLt hlim4 (hlimInv x _ hxB)
                      (by rw [env_insert_ne _ _ hxNeIv]; exact hiv1) hiv0 hidx0
                      (fun k pk hk hne hpk => by rw [env_insert_ne _ _ (hxNePs k pk hk hpk)]; exact hparams k pk hk hne hpk)
                      hparamsDef
                      (fun r hr hnb hnp => by
                        have hne : x ≠ r := fun heq => by subst heq; rw [hxB] at hnb; cases hnb
                        rw [env_insert_ne _ _ hne]; exact houter r hr hnb hnp)
                      (fun y e hy => by
                        rw [Src.NatMap.get?_insert] at hy
                        by_cases hyx : y = x
                        · subst hyx; simp only [↓reduceIte, Option.some.injEq] at hy; subst hy; simp
                        · simp only [hyx, ↓reduceIte] at hy
                          rw [env_insert_ne _ _ (Ne.symm hyx)]; exact hivMap y e hy)
                      (fun y hy => by
                        have hne : x ≠ y := fun heq => by subst heq; rw [hnotNonX] at hy; cases hy
                        rw [env_insert_ne _ _ hne]; exact hnonIv y hy), hrest⟩
                  have hpot' : smPot F site fi
                      { mem, ctx, stack := { fr₁ with pos := fr₁.pos + 1, env := fr₁.env.insert x (expr.eval site.step vIv0 lane) } :: rest₁ }
                      { mem, ctx, stack := fr₂ :: rest₂ } = 3 - lane :=
                    smPot_inLane F site fi sf rfl rfl hfn1 hlbl1 hlbl2 hpref' hpos2
                  exact ⟨0, _, .refl _, hrel', by rw [hpot']; simp⟩
              | none =>
                  rw [hcl] at hsuff; dsimp only at hsuff
                  split at hsuff
                  · rename_i hrOk
                    have hhead : suffEm.head? = some (.assign x rhs) := by
                      obtain ⟨_, ⟨suff2, hem2⟩, _, _, _, _, _⟩ := analyzeGo_mono _ _ _ _ _ _ (fun y hy => by
                        rw [sm_natSet_contains_insert]
                        have hne : y ≠ x := fun heq => by subst heq; rw [hnotIvX] at hy; cases hy
                        simp [beq_false_of_ne hne, hdisjP y hy]) hsuff
                      have heq : revEmP.reverse ++ suffEm = revEmP.reverse ++ (.assign x rhs :: suff2) := by
                        rw [← hemEq, hem2]; simp [List.reverse_cons, List.append_assoc]
                      have := List.append_cancel_left heq; rw [this]; rfl
                    have hfbGet := hfbStmt hhead
                    rw [hqFB] at hfbGet; simp only [Option.bind_some] at hfbGet
                    have hrv2 : (smMapRhs sf.hBlk.params site.ivIdx site.step site.info.ivMap site.info.nonIvDefs site.off lane rhs).eval fr₂.env mem ctx = some v := by
                      rw [smRhsOk_eval hLA (fun r hr => huseLt r (by simpa [Stmt.uses] using hr)) hrOk, hv]
                    let lx := smLaneReg site.off sf.hBlk.params.length lane x
                    have hst2 := sm_step_stmt (p := q) (mem := mem) (ctx := ctx) (fr := fr₂) (rest := rest₂)
                      (ρ' := fr₂.env.insert lx v) (mem' := mem)
                      (by rw [hfn2]; exact hqfi) (by rw [hlbl2]; exact hqFB) hfbGet rfl
                      (by simp [lx, smEmitStmt, Stmt.exec, hrv2])
                    have hpref' : smPrefixStep sf.hBlk.params (Src.NatSet.ofList sf.hBlk.params) site.ivIdx site.iv site.step
                        (collectBodyDefs sf.bBlk) site.off
                        (Src.NatMap.leaf.insert site.iv (.ivOff 0), 0, .leaf, [])
                        (sf.bBlk.body.toList.take (fr₁.pos + 1)) =
                        some (ivMapP, minIvP, nonIvP.insert x, .assign x rhs :: revEmP) := by
                      rw [htakeSucc]
                      refine smPrefixStep_snoc _ _ _ _ _ hpref ?_
                      simp [smPrefixStep, hnotPsX, hnotIvX, hnotNonX, hcl, hrOk]
                    have hlxLim : lx ≠ smLim4Reg site.off := sm_lane_ne_lim4 site.off sf.hBlk.params.length lane x
                    have hlxParam : ∀ k, k < sf.hBlk.params.length → lx ≠ smParamReg site.off k :=
                      fun k hk => sm_lane_ne_param site.off sf.hBlk.params.length lane x k hk
                    have hlxIdx : lx ≠ smIdx0Reg site.off sf.hBlk.params.length :=
                      sm_lane_ne_idx0 site.off sf.hBlk.params.length lane x
                    have hlxOuter : ∀ r, r < site.off → lx ≠ r :=
                      fun r hr => sm_lane_ne_lt site.off sf.hBlk.params.length lane x r hr
                    have hpos2' : fr₂.pos + 1 = (if site.step == 2 then 1 else 0) + lane * site.info.emitted.length +
                        (.assign x rhs :: revEmP).length := by simp [hpos2]; omega
                    have hrel' : SmStateRel F site fi sf
                        { mem, ctx, stack := { fr₁ with pos := fr₁.pos + 1, env := fr₁.env.insert x v } :: rest₁ }
                        { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 1, env := fr₂.env.insert lx v } :: rest₂ } :=
                      ⟨rfl, rfl, SmTopRel.inLane (lane := lane) (vLim := vLim) (vIv0 := vIv0)
                        hfn1 hfn2 hlane hlbl1 (Nat.succ_le_of_lt hlt) hlbl2 hdsts hpref' hsuff hpos2'
                        hlimLo hlimHi hivLo hivLt
                        (by rw [env_insert_ne _ _ hlxLim]; exact hlim4) (hlimInv x v hxB)
                        (by rw [env_insert_ne _ _ hxNeIv]; exact hiv1)
                        (by rw [env_insert_ne _ _ (hlxParam _ hivIdxLt)]; exact hiv0)
                        (fun h2 => by rw [env_insert_ne _ _ hlxIdx]; exact hidx0 h2)
                        (fun k pk hk hne hpk => by
                          rw [env_insert_ne _ _ (hlxParam k hk), env_insert_ne _ _ (hxNePs k pk hk hpk)]
                          exact hparams k pk hk hne hpk)
                        (fun k hk => by rw [env_insert_ne _ _ (hlxParam k hk)]; exact hparamsDef k hk)
                        (fun r hr hnb hnp => by
                          have hne : x ≠ r := fun heq => by subst heq; rw [hxB] at hnb; cases hnb
                          rw [env_insert_ne _ _ (hlxOuter r hr), env_insert_ne _ _ hne]
                          exact houter r hr hnb hnp)
                        (fun y e hy => by
                          have hne : x ≠ y := fun heq => by subst heq; simp [Src.NatMap.contains, hy] at hnotIvX
                          rw [env_insert_ne _ _ hne]; exact hivMap y e hy)
                        (fun y hy => by
                          rw [sm_natSet_contains_insert] at hy; simp only [Bool.or_eq_true, beq_iff_eq] at hy
                          rcases hy with rfl | hy
                          · simp [lx]
                          · have hne : x ≠ y := fun heq => by subst heq; rw [hnotNonX] at hy; cases hy
                            have hlne : lx ≠ smLaneReg site.off sf.hBlk.params.length lane y :=
                              sm_lane_ne_lane site.off sf.hBlk.params.length lane x y hne
                            rw [env_insert_ne _ _ hlne, env_insert_ne _ _ hne]; exact hnonIv y hy), hrest⟩
                    have hpot' : smPot F site fi
                        { mem, ctx, stack := { fr₁ with pos := fr₁.pos + 1, env := fr₁.env.insert x v } :: rest₁ }
                        { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 1, env := fr₂.env.insert lx v } :: rest₂ } = 3 - lane :=
                      smPot_inLane F site fi sf rfl rfl hfn1 hlbl1 hlbl2 hpref' hpos2'
                    exact ⟨0, _, by simpa using star_of_step hst2, hrel', by rw [hpot']; simp⟩
                  · cases hsuff
    | limb r1 r2 op =>
        rw [hs] at hsuff hsGet hdefB hdefLt huseLt htakeSucc hdrop hfbStmt
        dsimp only at hsuff
        split at hsuff
        · cases hsuff
        · rename_i hfresh
          simp only [Bool.or_eq_true, not_or, beq_iff_eq, Bool.not_eq_true] at hfresh
          obtain ⟨⟨⟨⟨⟨⟨hr12, hnotPs1⟩, hnotPs2⟩, hnotIv1⟩, hnotIv2⟩, hnotNon1⟩, hnotNon2⟩ := hfresh
          split at hsuff
          · rename_i hopOk
            have hr1B : (collectBodyDefs sf.bBlk).contains r1 = true := hdefB r1 (by simp [Stmt.defs])
            have hr2B : (collectBodyDefs sf.bBlk).contains r2 = true := hdefB r2 (by simp [Stmt.defs])
            have hr1Lt : r1 < site.off := hdefLt r1 (by simp [Stmt.defs])
            have hr2Lt : r2 < site.off := hdefLt r2 (by simp [Stmt.defs])
            have hr1NeIv : r1 ≠ site.iv := fun heq => by subst heq; simp [Src.NatMap.contains, hivP] at hnotIv1
            have hr2NeIv : r2 ≠ site.iv := fun heq => by subst heq; simp [Src.NatMap.contains, hivP] at hnotIv2
            have hr1NePs : ∀ k pk, k < sf.hBlk.params.length → sf.hBlk.params[k]? = some pk → r1 ≠ pk := by
              intro k pk _ hpk heq; subst heq
              have := (sm_natSet_ofList_contains sf.hBlk.params r1).2 (List.mem_of_getElem? hpk)
              rw [hnotPs1] at this; cases this
            have hr2NePs : ∀ k pk, k < sf.hBlk.params.length → sf.hBlk.params[k]? = some pk → r2 ≠ pk := by
              intro k pk _ hpk heq; subst heq
              have := (sm_natSet_ofList_contains sf.hBlk.params r2).2 (List.mem_of_getElem? hpk)
              rw [hnotPs2] at this; cases this
            have hst1Eq : step p { mem, ctx, stack := fr₁ :: rest₁ } =
                match op.eval fr₁.env with
                | some (v1, v2) => .next { mem, ctx, stack := { fr₁ with pos := fr₁.pos + 1, env := (fr₁.env.insert r1 v1).insert r2 v2 } :: rest₁ } false
                | none => .stuck := by
              cases hv : op.eval fr₁.env with
              | some p12 =>
                  exact sm_step_stmt (p := p) (mem := mem) (ctx := ctx) (fr := fr₁) (rest := rest₁)
                    (by rw [hfn1]; exact hpfi) (by rw [hlbl1]; exact sf.hbBlk) hsGet rfl (by simp [Stmt.exec, hv])
              | none =>
                  unfold step; simp only [hfn1, hpfi, hlbl1, sf.hbBlk, hlt, ↓reduceDIte]
                  rw [show sf.bBlk.body[fr₁.pos] = .limb r1 r2 op from hs]; simp [Stmt.exec, hv]
            rw [hst1Eq] at hst1
            cases hv : op.eval fr₁.env with
            | none => rw [hv] at hst1; cases hst1
            | some v12 =>
                obtain ⟨v1, v2⟩ := v12
                rw [hv] at hst1; simp only [Step.next.injEq] at hst1
                obtain ⟨rfl, rfl⟩ := hst1
                have hhead : suffEm.head? = some (.limb r1 r2 op) := by
                  obtain ⟨_, ⟨suff2, hem2⟩, _, _, _, _, _⟩ := analyzeGo_mono _ _ _ _ _ _ (fun y hy => by
                    rw [sm_natSet_contains_insert, sm_natSet_contains_insert]
                    have h1 : y ≠ r1 := fun heq => by subst heq; rw [hnotIv1] at hy; cases hy
                    have h2 : y ≠ r2 := fun heq => by subst heq; rw [hnotIv2] at hy; cases hy
                    simp [beq_false_of_ne h1, beq_false_of_ne h2, hdisjP y hy]) hsuff
                  have heq : revEmP.reverse ++ suffEm = revEmP.reverse ++ (.limb r1 r2 op :: suff2) := by
                    rw [← hemEq, hem2]; simp [List.reverse_cons, List.append_assoc]
                  have := List.append_cancel_left heq; rw [this]; rfl
                have hfbGet := hfbStmt hhead
                rw [hqFB] at hfbGet; simp only [Option.bind_some] at hfbGet
                have hop2 : (smMapLimbOp sf.hBlk.params site.info.nonIvDefs site.off lane op).eval fr₂.env = some (v1, v2) := by
                  rw [smLimbOpOk_eval hLA (fun r hr => huseLt r (by simpa [Stmt.uses] using hr)) hopOk, hv]
                let lr1 := smLaneReg site.off sf.hBlk.params.length lane r1
                let lr2 := smLaneReg site.off sf.hBlk.params.length lane r2
                have hst2 := sm_step_stmt (p := q) (mem := mem) (ctx := ctx) (fr := fr₂) (rest := rest₂)
                  (ρ' := (fr₂.env.insert lr1 v1).insert lr2 v2) (mem' := mem)
                  (by rw [hfn2]; exact hqfi) (by rw [hlbl2]; exact hqFB) hfbGet rfl
                  (by simp [lr1, lr2, smEmitStmt, Stmt.exec, hop2])
                have hpref' : smPrefixStep sf.hBlk.params (Src.NatSet.ofList sf.hBlk.params) site.ivIdx site.iv site.step
                    (collectBodyDefs sf.bBlk) site.off
                    (Src.NatMap.leaf.insert site.iv (.ivOff 0), 0, .leaf, [])
                    (sf.bBlk.body.toList.take (fr₁.pos + 1)) =
                    some (ivMapP, minIvP, (nonIvP.insert r1).insert r2, .limb r1 r2 op :: revEmP) := by
                  rw [htakeSucc]
                  refine smPrefixStep_snoc _ _ _ _ _ hpref ?_
                  simp [smPrefixStep, beq_false_of_ne hr12, hnotPs1, hnotPs2, hnotIv1, hnotIv2, hnotNon1, hnotNon2, hopOk]
                have hlr12 : lr2 ≠ lr1 := sm_lane_ne_lane site.off sf.hBlk.params.length lane r2 r1 (Ne.symm hr12)
                have hpos2' : fr₂.pos + 1 = (if site.step == 2 then 1 else 0) + lane * site.info.emitted.length +
                    (.limb r1 r2 op :: revEmP).length := by simp [hpos2]; omega
                have hlimInv2 : site.limArg.eval ((fr₁.env.insert r1 v1).insert r2 v2) = some vLim := by
                  have hspec := sf.hlimSpec
                  cases hlim : site.limArg with
                  | imm k => rw [hlim] at hlimVal; exact hlimVal
                  | v r =>
                      rw [hlim] at hspec hlimVal
                      have h1 : r1 ≠ r := fun heq => by subst heq; have hnb := hspec.2.1; rw [hr1B] at hnb; cases hnb
                      have h2 : r2 ≠ r := fun heq => by subst heq; have hnb := hspec.2.1; rw [hr2B] at hnb; cases hnb
                      simpa [Arg.eval, env_insert_ne _ _ h2, env_insert_ne _ _ h1] using hlimVal
                have hrel' : SmStateRel F site fi sf
                    { mem, ctx, stack := { fr₁ with pos := fr₁.pos + 1, env := (fr₁.env.insert r1 v1).insert r2 v2 } :: rest₁ }
                    { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 1, env := (fr₂.env.insert lr1 v1).insert lr2 v2 } :: rest₂ } :=
                  ⟨rfl, rfl, SmTopRel.inLane (lane := lane) (vLim := vLim) (vIv0 := vIv0)
                    hfn1 hfn2 hlane hlbl1 (Nat.succ_le_of_lt hlt) hlbl2 hdsts hpref' hsuff hpos2'
                    hlimLo hlimHi hivLo hivLt
                    (by rw [env_insert_ne _ _ (sm_lane_ne_lim4 site.off sf.hBlk.params.length lane r2),
                            env_insert_ne _ _ (sm_lane_ne_lim4 site.off sf.hBlk.params.length lane r1)]; exact hlim4)
                    hlimInv2
                    (by rw [env_insert_ne _ _ hr2NeIv, env_insert_ne _ _ hr1NeIv]; exact hiv1)
                    (by rw [env_insert_ne _ _ (sm_lane_ne_param site.off sf.hBlk.params.length lane r2 _ hivIdxLt),
                            env_insert_ne _ _ (sm_lane_ne_param site.off sf.hBlk.params.length lane r1 _ hivIdxLt)]; exact hiv0)
                    (fun h2 => by
                      rw [env_insert_ne _ _ (sm_lane_ne_idx0 site.off sf.hBlk.params.length lane r2),
                          env_insert_ne _ _ (sm_lane_ne_idx0 site.off sf.hBlk.params.length lane r1)]; exact hidx0 h2)
                    (fun k pk hk hne hpk => by
                      rw [env_insert_ne _ _ (sm_lane_ne_param site.off sf.hBlk.params.length lane r2 k hk),
                          env_insert_ne _ _ (sm_lane_ne_param site.off sf.hBlk.params.length lane r1 k hk),
                          env_insert_ne _ _ (hr2NePs k pk hk hpk),
                          env_insert_ne _ _ (hr1NePs k pk hk hpk)]
                      exact hparams k pk hk hne hpk)
                    (fun k hk => by
                      rw [env_insert_ne _ _ (sm_lane_ne_param site.off sf.hBlk.params.length lane r2 k hk),
                          env_insert_ne _ _ (sm_lane_ne_param site.off sf.hBlk.params.length lane r1 k hk)]
                      exact hparamsDef k hk)
                    (fun r hr hnb hnp => by
                      have h1 : r1 ≠ r := fun heq => by subst heq; rw [hr1B] at hnb; cases hnb
                      have h2 : r2 ≠ r := fun heq => by subst heq; rw [hr2B] at hnb; cases hnb
                      rw [env_insert_ne _ _ (sm_lane_ne_lt site.off sf.hBlk.params.length lane r2 r hr),
                          env_insert_ne _ _ (sm_lane_ne_lt site.off sf.hBlk.params.length lane r1 r hr),
                          env_insert_ne _ _ h2, env_insert_ne _ _ h1]
                      exact houter r hr hnb hnp)
                    (fun y e hy => by
                      have h1 : r1 ≠ y := fun heq => by subst heq; simp [Src.NatMap.contains, hy] at hnotIv1
                      have h2 : r2 ≠ y := fun heq => by subst heq; simp [Src.NatMap.contains, hy] at hnotIv2
                      rw [env_insert_ne _ _ h2, env_insert_ne _ _ h1]; exact hivMap y e hy)
                    (fun y hy => by
                      rw [sm_natSet_contains_insert, sm_natSet_contains_insert] at hy
                      simp only [Bool.or_eq_true, beq_iff_eq] at hy
                      rcases hy with rfl | rfl | hy
                      · simp [lr2]
                      · rw [env_insert_ne _ _ hlr12, env_insert_ne _ _ (Ne.symm hr12), env_insert_self, env_insert_self]
                      · have h1 : r1 ≠ y := fun heq => by subst heq; rw [hnotNon1] at hy; cases hy
                        have h2 : r2 ≠ y := fun heq => by subst heq; rw [hnotNon2] at hy; cases hy
                        rw [env_insert_ne _ _ (sm_lane_ne_lane site.off sf.hBlk.params.length lane r2 y h2),
                            env_insert_ne _ _ (sm_lane_ne_lane site.off sf.hBlk.params.length lane r1 y h1),
                            env_insert_ne _ _ h2, env_insert_ne _ _ h1]
                        exact hnonIv y hy), hrest⟩
                have hpot' : smPot F site fi
                    { mem, ctx, stack := { fr₁ with pos := fr₁.pos + 1, env := (fr₁.env.insert r1 v1).insert r2 v2 } :: rest₁ }
                    { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 1, env := (fr₂.env.insert lr1 v1).insert lr2 v2 } :: rest₂ } = 3 - lane :=
                  smPot_inLane F site fi sf rfl rfl hfn1 hlbl1 hlbl2 hpref' hpos2'
                exact ⟨0, _, by simpa using star_of_step hst2, hrel', by rw [hpot']; simp⟩
          · cases hsuff
    | store w m val =>
        rw [hs] at hsuff hsGet hdefB hdefLt huseLt htakeSucc hdrop hfbStmt
        dsimp only at hsuff
        split at hsuff
        · rename_i hok
          simp only [Bool.and_eq_true] at hok
          obtain ⟨hvalOk, hmOk⟩ := hok
          have hst1Eq : step p { mem, ctx, stack := fr₁ :: rest₁ } =
              match m.eval fr₁.env ctx, val.eval fr₁.env with
              | some addr, some v =>
                  match mem.write? w addr v with
                  | .ok mem' => .next { mem := mem', ctx, stack := { fr₁ with pos := fr₁.pos + 1 } :: rest₁ } false
                  | .error _ => .stuck
              | _, _ => .stuck := by
            cases ha : m.eval fr₁.env ctx with
            | none =>
                unfold step; simp only [hfn1, hpfi, hlbl1, sf.hbBlk, hlt, ↓reduceDIte]
                rw [show sf.bBlk.body[fr₁.pos] = .store w m val from hs]; simp [Stmt.exec, ha]
            | some addr =>
                cases hv : val.eval fr₁.env with
                | none =>
                    unfold step; simp only [hfn1, hpfi, hlbl1, sf.hbBlk, hlt, ↓reduceDIte]
                    rw [show sf.bBlk.body[fr₁.pos] = .store w m val from hs]; simp [Stmt.exec, ha, hv]
                | some v =>
                    cases hw : mem.write? w addr v with
                    | error _ =>
                        unfold step; simp only [hfn1, hpfi, hlbl1, sf.hbBlk, hlt, ↓reduceDIte]
                        rw [show sf.bBlk.body[fr₁.pos] = .store w m val from hs]
                        simp [Stmt.exec, ha, hv, hw]
                    | ok mem' =>
                        dsimp only; rw [hw]; dsimp only
                        have hstep := sm_step_stmt (p := p) (mem := mem) (ctx := ctx) (fr := fr₁) (rest := rest₁)
                          (ρ' := fr₁.env) (mem' := mem')
                          (by rw [hfn1]; exact hpfi) (by rw [hlbl1]; exact sf.hbBlk) hsGet rfl
                          (by simp [Stmt.exec, ha, hv, hw])
                        have hfeq : { fr₁ with pos := fr₁.pos + 1, env := fr₁.env } = { fr₁ with pos := fr₁.pos + 1 } := by
                          cases fr₁; rfl
                        rw [hfeq] at hstep; exact hstep
          rw [hst1Eq] at hst1
          cases ha : m.eval fr₁.env ctx with
          | none => rw [ha] at hst1; cases hst1
          | some addr =>
              rw [ha] at hst1
              cases hv : val.eval fr₁.env with
              | none => rw [hv] at hst1; cases hst1
              | some v =>
                  rw [hv] at hst1; dsimp only at hst1
                  cases hw : mem.write? w addr v with
                  | error _ => rw [hw] at hst1; cases hst1
                  | ok mem' =>
                      rw [hw] at hst1; simp only [Step.next.injEq] at hst1
                      obtain ⟨rfl, rfl⟩ := hst1
                      have hhead : suffEm.head? = some (.store w m val) := by
                        obtain ⟨_, ⟨suff2, hem2⟩, _, _, _, _, _⟩ := analyzeGo_mono _ _ _ _ _ _ hdisjP hsuff
                        have heq : revEmP.reverse ++ suffEm = revEmP.reverse ++ (.store w m val :: suff2) := by
                          rw [← hemEq, hem2]; simp [List.reverse_cons, List.append_assoc]
                        have := List.append_cancel_left heq; rw [this]; rfl
                      have hfbGet := hfbStmt hhead
                      rw [hqFB] at hfbGet; simp only [Option.bind_some] at hfbGet
                      have ha2 : (smMapAddr sf.hBlk.params site.ivIdx site.step site.info.ivMap site.info.nonIvDefs site.off lane m).eval fr₂.env ctx = some addr := by
                        rw [smAddrOk_eval hLA (fun r hr => huseLt r (by simp [Stmt.uses, hr])) hmOk, ha]
                      have hv2 : (smMapArg sf.hBlk.params site.info.nonIvDefs site.off lane val).eval fr₂.env = some v := by
                        rw [smArgOk_eval hLA (fun r hr => huseLt r (by simp [Stmt.uses, hr])) hvalOk, hv]
                      have hst2 := sm_step_stmt (p := q) (mem := mem) (ctx := ctx) (fr := fr₂) (rest := rest₂)
                        (ρ' := fr₂.env) (mem' := mem')
                        (by rw [hfn2]; exact hqfi) (by rw [hlbl2]; exact hqFB) hfbGet rfl
                        (by simp [smEmitStmt, Stmt.exec, ha2, hv2, hw])
                      have hpref' : smPrefixStep sf.hBlk.params (Src.NatSet.ofList sf.hBlk.params) site.ivIdx site.iv site.step
                          (collectBodyDefs sf.bBlk) site.off
                          (Src.NatMap.leaf.insert site.iv (.ivOff 0), 0, .leaf, [])
                          (sf.bBlk.body.toList.take (fr₁.pos + 1)) =
                          some (ivMapP, minIvP, nonIvP, .store w m val :: revEmP) := by
                        rw [htakeSucc]
                        refine smPrefixStep_snoc _ _ _ _ _ hpref ?_
                        simp [smPrefixStep, hvalOk, hmOk]
                      have hpos2' : fr₂.pos + 1 = (if site.step == 2 then 1 else 0) + lane * site.info.emitted.length +
                          (.store w m val :: revEmP).length := by simp [hpos2]; omega
                      have hrel' : SmStateRel F site fi sf
                          { mem := mem', ctx, stack := { fr₁ with pos := fr₁.pos + 1 } :: rest₁ }
                          { mem := mem', ctx, stack := { fr₂ with pos := fr₂.pos + 1 } :: rest₂ } :=
                        ⟨rfl, rfl, SmTopRel.inLane (lane := lane) (vLim := vLim) (vIv0 := vIv0)
                          hfn1 hfn2 hlane hlbl1 (Nat.succ_le_of_lt hlt) hlbl2 hdsts hpref' hsuff hpos2'
                          hlimLo hlimHi hivLo hivLt hlim4 hlimVal hiv1 hiv0 hidx0 hparams hparamsDef houter
                          hivMap hnonIv, hrest⟩
                      have hpot' : smPot F site fi
                          { mem := mem', ctx, stack := { fr₁ with pos := fr₁.pos + 1 } :: rest₁ }
                          { mem := mem', ctx, stack := { fr₂ with pos := fr₂.pos + 1 } :: rest₂ } = 3 - lane :=
                        smPot_inLane F site fi sf rfl rfl hfn1 hlbl1 hlbl2 hpref' hpos2'
                      exact ⟨0, _, by simpa using star_of_step hst2, hrel', by rw [hpot']; simp⟩
        · cases hsuff
  · -- End of body (`fr₁.pos = sf.bBlk.body.size`): source jumps `b → h` (charges `bch = true`!)
    have hposEq : fr₁.pos = sf.bBlk.body.size := Nat.le_antisymm hposLe (Nat.not_lt.1 hlt)
    have hdropNil : sf.bBlk.body.toList.drop fr₁.pos = [] := by
      rw [List.drop_eq_nil_iff]; simp [hposEq]
    rw [hdropNil] at hsuff
    simp only [analyzeStripMine4BodyGo, Option.some.injEq] at hsuff
    have hivMapEq : ivMapP = site.info.ivMap := by rw [← hsuff]
    have hemLen : revEmP.length = site.info.emitted.length := by rw [← hsuff]; simp
    obtain ⟨backArgs, hbTerm, hbaLen, hbaIv, hbaInv⟩ := sf.hbTerm
    have hivNextVal : fr₁.env[site.ivNext]? = some (vIv0 + UInt64.ofNat ((lane + 1) * site.step)) := by
      have h1 := hivMap site.ivNext (.ivOff (site.step : Int)) (by rw [hivMapEq]; exact sf.hivNextMap)
      simp only [IvExpr.eval, dispWord_ofNat] at h1
      rw [h1]; apply congrArg some
      apply UInt64.eq_of_toBitVec_eq
      rw [Nat.succ_mul]
      simp [UInt64.ofNat_add, BitVec.add_assoc]
    have hstep1 := step_jump (p := p) (mem := mem) (ctx := ctx) (fr := fr₁) (rest := rest₁)
      (by rw [hfn1]; exact hpfi) (by rw [hlbl1]; exact sf.hbBlk) hposEq hbTerm
    rw [hstep1] at hst1
    unfold takeEdge at hst1
    rw [sf.hhBlk] at hst1
    cases hba : evalArgs fr₁.env backArgs with
    | none => rw [hba] at hst1; simp at hst1
    | some bvs =>
        rw [hba] at hst1; dsimp only at hst1
        cases hbp1 : bindParams fr₁.env sf.hBlk.params bvs with
        | none => rw [hbp1] at hst1; simp at hst1
        | some ρ₁' =>
            rw [hbp1] at hst1
            have hch1 : decide (site.h ≤ fr₁.label) = true := by
              rw [hlbl1]; exact decide_eq_true (Nat.le_of_lt sf.hh_lt)
            simp only [hch1, Step.next.injEq] at hst1
            obtain ⟨rfl, rfl⟩ := hst1
            -- Check updated values of `ps` in `ρ₁'`
            have hivNext' : ρ₁'[site.iv]? = some (vIv0 + UInt64.ofNat ((lane + 1) * site.step)) := by
              obtain ⟨vn, hbvn, hevn⟩ := evalArgs_getElem? hba hbaIv
              simp only [Arg.eval] at hevn; rw [hivNextVal] at hevn; cases hevn
              exact bindParams_get_of_nodup sf.hnd hbp1 sf.hiv hbvn
            have hinv' : ∀ k pk, k < sf.hBlk.params.length → k ≠ site.ivIdx → sf.hBlk.params[k]? = some pk →
                ρ₁'[pk]? = fr₁.env[pk]? := by
              intro k pk hk hne hpk
              obtain ⟨vk, hbvk, hevk⟩ := evalArgs_getElem? hba (hbaInv k hk hne pk hpk)
              simp only [Arg.eval] at hevk
              rw [bindParams_get_of_nodup sf.hnd hbp1 hpk hbvk, hevk]
            have houter' : ∀ r, r < site.off → (collectBodyDefs sf.bBlk).contains r = false →
                (Src.NatSet.ofList sf.hBlk.params).contains r = false → fr₂.env[r]? = ρ₁'[r]? := by
              intro r hr hnb hnp
              rw [bindParams_get_of_not_mem hbp1 ((sm_natSet_ofList_contains_false sf.hBlk.params r).1 hnp)]
              exact houter r hr hnb hnp
            have hlimVal' : site.limArg.eval ρ₁' = some vLim := by
              have hspec := sf.hlimSpec
              cases hlim : site.limArg with
              | imm k => rw [hlim] at hlimVal; exact hlimVal
              | v r =>
                  rw [hlim] at hspec hlimVal
                  cases hli : listIndexOf sf.hBlk.params r with
                  | some k =>
                      have hpk := listIndexOf_getElem? hli
                      have hklt : k < sf.hBlk.params.length := (List.getElem?_eq_some_iff.1 hpk).1
                      have hkne : k ≠ site.ivIdx := fun heq => by
                        subst heq; rw [sf.hiv] at hpk; exact hspec.1 (Option.some.inj hpk).symm
                      simp only [Arg.eval] at hlimVal ⊢
                      rw [hinv' k r hklt hkne hpk]; exact hlimVal
                  | none =>
                      have hnm : r ∉ sf.hBlk.params := fun hm => by
                        obtain ⟨k, hpk⟩ := List.mem_iff_getElem?.1 hm
                        have := listIndexOf_of_vregsNoDup sf.hnd hpk; rw [hli] at this; cases this
                      simp only [Arg.eval] at hlimVal ⊢
                      rw [bindParams_get_of_not_mem hbp1 hnm]; exact hlimVal
            have hpos2Next : fr₂.pos = (if site.step == 2 then 1 else 0) + (lane + 1) * site.info.emitted.length := by
              rw [hpos2, hemLen, Nat.succ_mul]; omega
            by_cases hl3 : lane < 3
            · -- Lanes 0, 1, 2: target takes 0 steps, transitions to `betweenLanes (lane + 1)`
              have hrel' : SmStateRel F site fi sf
                  { mem, ctx, stack := { fr₁ with label := site.h, pos := 0, env := ρ₁' } :: rest₁ }
                  { mem, ctx, stack := fr₂ :: rest₂ } :=
                ⟨rfl, rfl, SmTopRel.betweenLanes (lane := lane + 1) (vLim := vLim) (vIv0 := vIv0)
                  hfn1 hfn2 (Nat.succ_pos lane) (by omega) rfl rfl hlbl2 hdsts hpos2Next
                  hlimLo hlimHi hivLo hivLt hlim4 hlimVal' hivNext' hiv0 hidx0
                  (fun k pk hk hne hpk => by rw [hinv' k pk hk hne hpk]; exact hparams k pk hk hne hpk)
                  hparamsDef houter', hrest⟩
              have hpot' : smPot F site fi
                  { mem, ctx, stack := { fr₁ with label := site.h, pos := 0, env := ρ₁' } :: rest₁ }
                  { mem, ctx, stack := fr₂ :: rest₂ } = 3 - (lane + 1) :=
                smPot_betweenLanes F site fi sf rfl rfl hfn1 rfl hlbl2 hpos2Next
              exact ⟨0, _, .refl _, hrel', by rw [hpot']; simp; omega⟩
            · -- Lane 3: target executes `tailIvStmt` + `jump h4(backArgs4)` (`c = 1`), transitions to `atH4`!
              have hlane3 : lane = 3 := by omega
              subst hlane3
              let ivNext4Reg := smIvNext4Reg site.off sf.hBlk.params.length
              let tailIvStmt : Stmt := .assign ivNext4Reg
                (.bin .add .w64 (.v (smParamReg site.off site.ivIdx)) (.imm (UInt64.ofNat (4 * site.step))))
              have hprefLen : (if site.step == 2 then
                  [Stmt.assign (smIdx0Reg site.off sf.hBlk.params.length)
                    (.bin .shr .w64 (.v (smParamReg site.off site.ivIdx)) (.imm 1))] else []).length =
                  (if site.step == 2 then 1 else 0) := by split <;> rfl
              have hlanesLen : ([0, 1, 2, 3].flatMap fun l =>
                  site.info.emitted.map (smEmitStmt sf.hBlk.params site.ivIdx site.step site.info.ivMap site.info.nonIvDefs site.off l)).length =
                  4 * site.info.emitted.length :=
                flatMap_lanes_length _ site.info.emitted.length (fun _ _ => by simp)
              have htailGet : ((if site.step == 2 then
                  [Stmt.assign (smIdx0Reg site.off sf.hBlk.params.length)
                    (.bin .shr .w64 (.v (smParamReg site.off site.ivIdx)) (.imm 1))] else []) ++
                  ([0, 1, 2, 3].flatMap fun l =>
                    site.info.emitted.map (smEmitStmt sf.hBlk.params site.ivIdx site.step site.info.ivMap site.info.nonIvDefs site.off l)) ++
                  [tailIvStmt]).toArray[fr₂.pos]? = some tailIvStmt := by
                rw [sm_toArray_getElem?, hpos2Next]
                rw [List.getElem?_append_right (by rw [List.length_append, hprefLen, hlanesLen]; omega)]
                have hz : (if site.step == 2 then 1 else 0) + 4 * site.info.emitted.length -
                    ((if site.step == 2 then [Stmt.assign (smIdx0Reg site.off sf.hBlk.params.length)
                      (.bin .shr .w64 (.v (smParamReg site.off site.ivIdx)) (.imm 1))] else []) ++
                     ([0, 1, 2, 3].flatMap fun l =>
                       site.info.emitted.map (smEmitStmt sf.hBlk.params site.ivIdx site.step site.info.ivMap site.info.nonIvDefs site.off l))).length = 0 := by
                  rw [List.length_append, hprefLen, hlanesLen]; omega
                rw [hz]; rfl
              let vIv4 := vIv0 + UInt64.ofNat (4 * site.step)
              have hexTail : tailIvStmt.exec fr₂.env mem ctx = some (fr₂.env.insert ivNext4Reg vIv4, mem) := by
                simp [tailIvStmt, vIv4, Stmt.exec, Rhs.eval, Arg.eval, hiv0, BinOp.eval, sm_w64_tr]
              have hstTail := sm_step_stmt (p := q) (mem := mem) (ctx := ctx) (fr := fr₂) (rest := rest₂)
                (by rw [hfn2]; exact hqfi) (by rw [hlbl2]; exact hqFB) htailGet rfl hexTail
              let ρt := fr₂.env.insert ivNext4Reg vIv4
              have hfbSize : ((if site.step == 2 then
                  [Stmt.assign (smIdx0Reg site.off sf.hBlk.params.length)
                    (.bin .shr .w64 (.v (smParamReg site.off site.ivIdx)) (.imm 1))] else []) ++
                  ([0, 1, 2, 3].flatMap fun l =>
                    site.info.emitted.map (smEmitStmt sf.hBlk.params site.ivIdx site.step site.info.ivMap site.info.nonIvDefs site.off l)) ++
                  [tailIvStmt]).toArray.size = fr₂.pos + 1 := by
                simp only [List.size_toArray, List.length_append, List.length_singleton, hprefLen, hlanesLen, hpos2Next]
              -- Build `vs4` for `backArgs4`
              let vs4 : List Word := (List.range sf.hBlk.params.length).map fun k =>
                if k == site.ivIdx then vIv4 else (fr₂.env[smParamReg site.off k]?).getD 0
              have hvs4Len : vs4.length = sf.hBlk.params.length := by simp [vs4]
              have hevBack4 : evalArgs ρt ((List.range sf.hBlk.params.length).map fun k =>
                  if k == site.ivIdx then .v (smIvNext4Reg site.off sf.hBlk.params.length) else .v (smParamReg site.off k)) = some vs4 := by
                have hgo : ∀ (ks : List Nat), (∀ k ∈ ks, k < sf.hBlk.params.length) →
                    evalArgs ρt (ks.map fun k => if k == site.ivIdx then .v (smIvNext4Reg site.off sf.hBlk.params.length) else .v (smParamReg site.off k)) =
                    some (ks.map fun k => if k == site.ivIdx then vIv4 else (fr₂.env[smParamReg site.off k]?).getD 0) := by
                  intro ks
                  induction ks with
                  | nil => intro _; rfl
                  | cons k rest ih =>
                      intro hks
                      have hk : k < sf.hBlk.params.length := hks k List.mem_cons_self
                      have hrestK := ih fun j hj => hks j (List.mem_cons_of_mem _ hj)
                      have hhead : (if k == site.ivIdx then Arg.v (smIvNext4Reg site.off sf.hBlk.params.length) else .v (smParamReg site.off k)).eval ρt =
                          some (if k == site.ivIdx then vIv4 else (fr₂.env[smParamReg site.off k]?).getD 0) := by
                        by_cases hki : k = site.ivIdx
                        · subst hki; simp [ρt, ivNext4Reg, Arg.eval]
                        · obtain ⟨vk, hvk⟩ := hparamsDef k hk
                          have hne : ivNext4Reg ≠ smParamReg site.off k :=
                            sm_ivNext4_ne_param site.off sf.hBlk.params.length k hk
                          simp [beq_false_of_ne hki, ρt, Arg.eval, env_insert_ne _ _ hne, hvk]
                      unfold evalArgs at hrestK ⊢
                      simp only [List.map_cons, List.mapM_cons, hhead, bind, Option.bind_some, hrestK]
                      rfl
                exact hgo (List.range sf.hBlk.params.length) fun k hk => List.mem_range.1 hk
              obtain ⟨ρh4, hbp4⟩ := bindParams_of_len ρt (by simp [hvs4Len] :
                ((List.range sf.hBlk.params.length).map (smParamReg site.off)).length = vs4.length)
              have hchBack : decide (F.blocks.size + 7 ≤ F.blocks.size + 8) = true := decide_eq_true (by omega)
              have hjmp4 := step_jump (p := q) (mem := mem) (ctx := ctx)
                (fr := { fr₂ with label := F.blocks.size + 8, pos := fr₂.pos + 1, env := ρt }) (rest := rest₂)
                (by rw [hfn2]; exact hqfi) hqFB hfbSize.symm rfl
              simp only [takeEdge, hqH4, hevBack4, hbp4, hchBack] at hjmp4
              have hstar4 : Sem.Star (semStep q) { mem, ctx, stack := fr₂ :: rest₂ } 1
                  { mem, ctx, stack := { fr₂ with label := F.blocks.size + 7, pos := 0, env := ρh4 } :: rest₂ } := by
                have hs1 := star_of_step hstTail
                have hs2 := star_of_step hjmp4
                rw [hlbl2] at hs1
                simpa using sm_star_trans hs1 hs2
              have hvIv4Lo : site.info.minIv ≤ vIv4.toNat := by
                have h4lt : 4 * site.step < 2 ^ 64 := by rcases sf.hstep with h | h <;> (rw [h]; omega)
                have hsumLt : vIv0.toNat + 4 * site.step < 2 ^ 64 := by rcases sf.hstep with h | h <;> (rw [h]; omega)
                have hv4Nat : vIv4.toNat = vIv0.toNat + 4 * site.step := by
                  simp only [vIv4]; rw [UInt64.toNat_add, word_ofNat_toNat_lt h4lt, Nat.mod_eq_of_lt hsumLt]
                omega
              have hlim4H4 : ρh4[smLim4Reg site.off]? = some (vLim - UInt64.ofNat (3 * site.step)) := by
                rw [bindParams_get_of_not_mem hbp4 (fun hm => by
                  rcases List.mem_map.1 hm with ⟨k, _, hk⟩; exact sm_param_ne_lim4 site.off k hk)]
                rw [env_insert_ne _ _ (sm_ivNext4_ne_lim4 site.off sf.hBlk.params.length)]
                exact hlim4
              have hparamsH4 : ∀ k pk, k < sf.hBlk.params.length → sf.hBlk.params[k]? = some pk →
                  ρh4[smParamReg site.off k]? = ρ₁'[pk]? := by
                intro k pk hk hpk
                have hps4K : ((List.range sf.hBlk.params.length).map (smParamReg site.off))[k]? = some (smParamReg site.off k) := by
                  simp [hk]
                by_cases hki : k = site.ivIdx
                · subst hki
                  have hpkIv : pk = site.iv := by rw [sf.hiv] at hpk; exact (Option.some.inj hpk).symm
                  subst hpkIv
                  have hvsK : vs4[site.ivIdx]? = some vIv4 := by simp [vs4, hk]
                  rw [bindParams_get_of_nodup (bindParams_ps4_nodup site.off sf.hBlk.params.length) hbp4 hps4K hvsK, hivNext']
                · obtain ⟨vk, hvk⟩ := hparamsDef k hk
                  have hvsK : vs4[k]? = some vk := by simp [vs4, hk, hki, hvk]
                  rw [bindParams_get_of_nodup (bindParams_ps4_nodup site.off sf.hBlk.params.length) hbp4 hps4K hvsK,
                      hinv' k pk hk hki hpk, ← hparams k pk hk hki hpk, hvk]
              have hparamsDefH4 : ∀ k, k < sf.hBlk.params.length → ∃ v, ρh4[smParamReg site.off k]? = some v := by
                intro k hk
                have hps4K : ((List.range sf.hBlk.params.length).map (smParamReg site.off))[k]? = some (smParamReg site.off k) := by
                  simp [hk]
                have hkvs : k < vs4.length := by omega
                exact ⟨vs4[k], bindParams_get_of_nodup (bindParams_ps4_nodup site.off sf.hBlk.params.length) hbp4 hps4K (by simp [hkvs])⟩
              have houterH4 : ∀ r, r < site.off → (collectBodyDefs sf.bBlk).contains r = false →
                  (Src.NatSet.ofList sf.hBlk.params).contains r = false → ρh4[r]? = ρ₁'[r]? := by
                intro r hr hnb hnp
                rw [bindParams_get_of_not_mem hbp4 (fun hm => by
                  rcases List.mem_map.1 hm with ⟨k, _, hk⟩; exact sm_param_ne_lt site.off k r hr hk)]
                rw [env_insert_ne _ _ (sm_ivNext4_ne_lt site.off sf.hBlk.params.length r hr)]
                exact houter' r hr hnb hnp
              have hrel' : SmStateRel F site fi sf
                  { mem, ctx, stack := { fr₁ with label := site.h, pos := 0, env := ρ₁' } :: rest₁ }
                  { mem, ctx, stack := { fr₂ with label := F.blocks.size + 7, pos := 0, env := ρh4 } :: rest₂ } :=
                ⟨rfl, rfl, SmTopRel.atH4 (vLim := vLim) (vIv0 := vIv4)
                  hfn1 hfn2 rfl rfl rfl rfl hdsts hlimLo hlimHi hvIv4Lo
                  hlim4H4 hlimVal' hivNext' hparamsH4 hparamsDefH4 houterH4, hrest⟩
              have hpot' : smPot F site fi
                  { mem, ctx, stack := { fr₁ with label := site.h, pos := 0, env := ρ₁' } :: rest₁ }
                  { mem, ctx, stack := { fr₂ with label := F.blocks.size + 7, pos := 0, env := ρh4 } :: rest₂ } = 3 :=
                smPot_normal F site fi rfl rfl (.inr (by change F.blocks.size + 7 ≠ F.blocks.size + 8; omega))
              exact ⟨1, _, hstar4, hrel', by rw [hpot']; simp⟩

private theorem sm_step_term_ge {p : Program} {F : Func} {B : Block} {fr : Frame} {rest : List Frame}
    {mem : X86.Memory} {ctx : Word}
    (hf : p.funcs[fr.fn]? = some F) (hb : F.blocks[fr.label]? = some B)
    (hpos : B.body.size ≤ fr.pos) :
    step p { mem, ctx, stack := fr :: rest } =
      match B.term with
      | .jump e => takeEdge F { mem, ctx, stack := fr :: rest } fr rest fr.env e
      | .br c w a b' t e =>
          match a.eval fr.env, b'.eval fr.env with
          | some va, some vb =>
            takeEdge F { mem, ctx, stack := fr :: rest } fr rest fr.env (if c.holds w va vb then t else e)
          | _, _ => .stuck
      | .brOvf o x a b' ok ovf =>
          match a.eval fr.env, b'.eval fr.env with
          | some va, some vb =>
              let (r, carry) := o.eval va vb
              takeEdge F { mem, ctx, stack := fr :: rest } fr rest (fr.env.insert x r) (if carry then ovf else ok)
          | _, _ => .stuck
      | .ret as =>
          match evalArgs fr.env as with
          | none => .stuck
          | some vals =>
              match rest with
              | [] => .done vals mem
              | caller :: rest' =>
                  match bindParams caller.env caller.dsts vals with
                  | some ρ => .next { mem, ctx, stack := { caller with env := ρ, dsts := [] } :: rest' } false
                  | none => .stuck
      | .tail g as =>
          match evalArgs fr.env as >>= enter p g with
          | some callee => .next { mem, ctx, stack := callee :: rest } true
          | none => .stuck
      | .fail r => .fail r
      | .trap => .trap := by
  unfold step
  simp only [hf, hb, Nat.not_lt.2 hpos, ↓reduceDIte]
  rfl

private theorem sm_enter_frame {p : Program} {g : FunId} {vs : List Word} {callee : Frame}
    (hent : enter p g vs = some callee) :
    callee.fn = g ∧ callee.label = 0 ∧ callee.pos = 0 := by
  unfold enter at hent
  cases hg : p.funcs[g]? with
  | none => rw [hg] at hent; cases hent
  | some cg =>
      rw [hg] at hent; dsimp only [bind, Option.bind] at hent
      cases hbp : bindParams {} cg.params vs with
      | none => rw [hbp] at hent; cases hent
      | some ρc => rw [hbp] at hent; simp at hent; cases hent; exact ⟨rfl, rfl, rfl⟩

private theorem sm_callee_rel {F : Func} {site : StripMine4Site} {fi : FunId}
    (sf : SmSiteFacts F site) {g : FunId} {callee : Frame}
    (hcfn : callee.fn = g ∧ callee.label = 0 ∧ callee.pos = 0) :
    SmTopRel F site fi sf callee callee ∧
    (callee.label : Nat) ≠ F.blocks.size + 8 := by
  refine ⟨?_, by rw [hcfn.2.1]; exact Nat.ne_of_lt (Nat.zero_lt_succ _)⟩
  by_cases hgf : g = fi
  · subst hgf
    exact SmTopRel.normal hcfn.1 hcfn.1
      (by rw [hcfn.2.1]; exact Nat.lt_trans sf.hh_pos (Nat.lt_trans sf.hh_lt sf.hb_lt))
      rfl rfl rfl (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  · exact SmTopRel.other (by rw [hcfn.1]; exact hgf)

private theorem sm_ret_caller_step {F : Func} {site : StripMine4Site} {fi : FunId}
    (sf : SmSiteFacts F site) {c1 c2 : Frame} {r1' r2' : List Frame}
    {mem : X86.Memory} {ctx : Word} {vals : List Word} {ρc1 : Env}
    (hcal : SmCallerRel F site fi (collectBodyDefs sf.bBlk) c1 c2)
    (hrest' : SmStackRel F site fi (collectBodyDefs sf.bBlk) r1' r2')
    (hbp1 : bindParams c1.env c1.dsts vals = some ρc1) :
    ∃ ρc2,
      bindParams c2.env c2.dsts vals = some ρc2 ∧
      SmStateRel F site fi sf
        { mem, ctx, stack := { c1 with env := ρc1, dsts := [] } :: r1' }
        { mem, ctx, stack := { c2 with env := ρc2, dsts := [] } :: r2' } ∧
      smPot F site fi
        { mem, ctx, stack := { c1 with env := ρc1, dsts := [] } :: r1' }
        { mem, ctx, stack := { c2 with env := ρc2, dsts := [] } :: r2' } = 3 := by
  unfold SmCallerRel at hcal
  by_cases hcf : c1.fn = fi
  · simp only [hcf, ↓reduceIte] at hcal
    obtain ⟨hcf2, hclt, hclbl, hcpos, hcdsts, hcouter, hcneB⟩ := hcal
    have hlen : c1.dsts.length = vals.length := sm_bindParams_len hbp1
    obtain ⟨ρc2, hbp2⟩ := bindParams_of_len c2.env ((congrArg List.length hcdsts).trans hlen)
    have hbp2' : bindParams c2.env c1.dsts vals = some ρc2 := by rwa [hcdsts] at hbp2
    have hcouter' := sm_bindParams_agree hcouter hbp1 hbp2'
    have hne8 : ({ c2 with env := ρc2, dsts := [] } : Frame).label ≠ F.blocks.size + 8 := by
      dsimp only; rw [hclbl]; exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hclt (Nat.le_add_right _ _))
    exact ⟨ρc2, hbp2,
      ⟨rfl, rfl, SmTopRel.normal hcf hcf2 hclt hclbl hcpos rfl hcouter'
        (fun hEq => absurd hEq hcneB), hrest'⟩,
      smPot_normal F site fi rfl rfl (.inr hne8)⟩
  · simp only [hcf, ↓reduceIte] at hcal; subst hcal
    exact ⟨ρc1, hbp1,
      ⟨rfl, rfl, SmTopRel.other hcf, hrest'⟩,
      smPot_normal F site fi rfl rfl (.inl hcf)⟩

private theorem sm_step_other {p : Program} {fi : FunId} {F : Func} {site : StripMine4Site}
    (hpfi : p.funcs[fi]? = some F) (sf : SmSiteFacts F site)
    {fr₁ : Frame} {rest₁ rest₂ : List Frame} {mem : X86.Memory} {ctx : Word}
    {s₁' : State} {bch : Bool}
    (hne : fr₁.fn ≠ fi)
    (hrest : SmStackRel F site fi (collectBodyDefs sf.bBlk) rest₁ rest₂)
    (hst1 : step p { mem, ctx, stack := fr₁ :: rest₁ } = .next s₁' bch) :
    let q : Program := { p with funcs := p.funcs.set! fi (buildStripMine4Func F site) }
    ∃ c s₂',
      Sem.Star (semStep q) { mem, ctx, stack := fr₁ :: rest₂ } c s₂' ∧
      SmStateRel F site fi sf s₁' s₂' ∧
      bch.toNat + smPot F site fi s₁' s₂' ≤ 4 * c + 3 := by
  intro q
  obtain ⟨_, hqne⟩ := sm_q_funcs_eq (site := site) hpfi
  cases hfn : p.funcs[fr₁.fn]? with
  | none => unfold step at hst1; simp only [hfn] at hst1; cases hst1
  | some G =>
      have hqG : q.funcs[fr₁.fn]? = some G := by rw [hqne _ hne]; exact hfn
      cases hblk : G.blocks[fr₁.label]? with
      | none => unfold step at hst1; simp only [hfn, hblk] at hst1; cases hst1
      | some blk =>
          by_cases hpos : fr₁.pos < blk.body.size
          · have hsGet : blk.body[fr₁.pos]? = some blk.body[fr₁.pos] := by simp [hpos]
            cases hst : blk.body[fr₁.pos] with
            | call rs g as =>
                rw [hst] at hsGet
                unfold step at hst1
                simp only [hfn, hblk, hpos, ↓reduceDIte, hst] at hst1
                cases hvs : evalArgs fr₁.env as with
                | none => rw [hvs] at hst1; cases hst1
                | some vs =>
                    rw [hvs] at hst1; dsimp only [bind, Option.bind] at hst1
                    cases hent : enter p g vs with
                    | none => rw [hent] at hst1; cases hst1
                    | some callee =>
                        rw [hent] at hst1; simp only [Step.next.injEq] at hst1
                        obtain ⟨rfl, rfl⟩ := hst1
                        have hent2 : enter q g vs = some callee := by rw [sm_enter_eq hpfi]; exact hent
                        have hst2 := sm_step_call (p := q) (mem := mem) (ctx := ctx) (fr := fr₁) (rest := rest₂)
                          hqG hblk hsGet hvs hent2
                        obtain ⟨htop', hne8⟩ := sm_callee_rel sf (sm_enter_frame hent)
                        have hcaller : SmCallerRel F site fi (collectBodyDefs sf.bBlk)
                            { fr₁ with pos := fr₁.pos + 1, dsts := rs }
                            { fr₁ with pos := fr₁.pos + 1, dsts := rs } := by
                          unfold SmCallerRel; simp [hne]
                        have hpot' : smPot F site fi
                            { mem, ctx, stack := callee :: { fr₁ with pos := fr₁.pos + 1, dsts := rs } :: rest₁ }
                            { mem, ctx, stack := callee :: { fr₁ with pos := fr₁.pos + 1, dsts := rs } :: rest₂ } = 3 :=
                          smPot_normal F site fi rfl rfl (.inr hne8)
                        exact ⟨1, _, star_of_step hst2, ⟨rfl, rfl, htop', .cons hcaller hrest⟩, by rw [hpot']; simp⟩
            | assign _ _ | limb _ _ _ | store _ _ _ =>
                rw [hst] at hsGet
                unfold step at hst1
                simp only [hfn, hblk, hpos, ↓reduceDIte, hst] at hst1
                cases hex : (blk.body[fr₁.pos]).exec fr₁.env mem ctx with
                | none => rw [hst] at hex; rw [hex] at hst1; cases hst1
                | some rm =>
                    obtain ⟨ρ', mem'⟩ := rm
                    rw [hst] at hex; rw [hex] at hst1; dsimp only at hst1
                    simp only [Step.next.injEq] at hst1
                    obtain ⟨rfl, rfl⟩ := hst1
                    have hst2 := sm_step_stmt (p := q) (mem := mem) (ctx := ctx) (fr := fr₁) (rest := rest₂)
                      hqG hblk hsGet rfl hex
                    have hpot' : smPot F site fi
                        { mem := mem', ctx, stack := { fr₁ with pos := fr₁.pos + 1, env := ρ' } :: rest₁ }
                        { mem := mem', ctx, stack := { fr₁ with pos := fr₁.pos + 1, env := ρ' } :: rest₂ } = 3 :=
                      smPot_normal F site fi rfl rfl (.inl hne)
                    exact ⟨0, { mem := mem', ctx, stack := { fr₁ with pos := fr₁.pos + 1, env := ρ' } :: rest₂ },
                      by simpa using star_of_step hst2, ⟨rfl, rfl, SmTopRel.other hne, hrest⟩, by rw [hpot']; simp⟩
          · have hposGe : blk.body.size ≤ fr₁.pos := Nat.not_lt.1 hpos
            have hst1' := sm_step_term_ge (p := p) (mem := mem) (ctx := ctx) (fr := fr₁) (rest := rest₁) hfn hblk hposGe
            have hst2' := sm_step_term_ge (p := q) (mem := mem) (ctx := ctx) (fr := fr₁) (rest := rest₂) hqG hblk hposGe
            rw [hst1'] at hst1
            have htakeOther : ∀ (ρe : Env) (e : Edge),
                takeEdge G { mem, ctx, stack := fr₁ :: rest₁ } fr₁ rest₁ ρe e = .next s₁' bch →
                ∃ s₂', takeEdge G { mem, ctx, stack := fr₁ :: rest₂ } fr₁ rest₂ ρe e = .next s₂' bch ∧
                  SmStateRel F site fi sf s₁' s₂' ∧ smPot F site fi s₁' s₂' = 3 := by
              intro ρe e ht
              unfold takeEdge at ht ⊢
              cases htb : G.blocks[e.target]? with
              | none => rw [htb] at ht; simp at ht
              | some target =>
                  rw [htb] at ht
                  cases hvs : evalArgs ρe e.args with
                  | none => rw [hvs] at ht; simp at ht
                  | some vs =>
                      rw [hvs] at ht; dsimp only at ht ⊢
                      cases hbp : bindParams ρe target.params vs with
                      | none => rw [hbp] at ht; cases ht
                      | some ρ' =>
                          rw [hbp] at ht; simp only [Step.next.injEq] at ht
                          obtain ⟨rfl, rfl⟩ := ht
                          exact ⟨_, rfl, ⟨rfl, rfl, SmTopRel.other hne, hrest⟩,
                            smPot_normal F site fi rfl rfl (.inl hne)⟩
            cases ht : blk.term with
            | jump e =>
                rw [ht] at hst1 hst2'; dsimp only at hst1 hst2'
                obtain ⟨s₂', htk2, hrel', hpot'⟩ := htakeOther fr₁.env e hst1
                rw [htk2] at hst2'
                exact ⟨bch.toNat, s₂', star_of_step hst2', hrel', by rw [hpot']; cases bch <;> simp⟩
            | br c w a b t f =>
                rw [ht] at hst1 hst2'; dsimp only at hst1 hst2'
                cases ha : a.eval fr₁.env with
                | none => rw [ha] at hst1; cases hst1
                | some va =>
                    rw [ha] at hst1 hst2'
                    cases hb : b.eval fr₁.env with
                    | none => rw [hb] at hst1; cases hst1
                    | some vb =>
                        rw [hb] at hst1 hst2'; dsimp only at hst1 hst2'
                        obtain ⟨s₂', htk2, hrel', hpot'⟩ := htakeOther fr₁.env _ hst1
                        rw [htk2] at hst2'
                        exact ⟨bch.toNat, s₂', star_of_step hst2', hrel', by rw [hpot']; cases bch <;> simp⟩
            | brOvf o x a b ok ovf =>
                rw [ht] at hst1 hst2'; dsimp only at hst1 hst2'
                cases ha : a.eval fr₁.env with
                | none => rw [ha] at hst1; cases hst1
                | some va =>
                    rw [ha] at hst1 hst2'
                    cases hb : b.eval fr₁.env with
                    | none => rw [hb] at hst1; cases hst1
                    | some vb =>
                        rw [hb] at hst1 hst2'; dsimp only at hst1 hst2'
                        obtain ⟨s₂', htk2, hrel', hpot'⟩ := htakeOther _ _ hst1
                        rw [htk2] at hst2'
                        exact ⟨bch.toNat, s₂', star_of_step hst2', hrel', by rw [hpot']; cases bch <;> simp⟩
            | ret as =>
                rw [ht] at hst1 hst2'; dsimp only at hst1 hst2'
                cases hvs : evalArgs fr₁.env as with
                | none => rw [hvs] at hst1; cases hst1
                | some vals =>
                    rw [hvs] at hst1 hst2'; dsimp only at hst1 hst2'
                    cases hrest with
                    | nil => cases hst1
                    | cons hcal hrest' =>
                        rename_i c1 c2 r1' r2'
                        dsimp only at hst1 hst2'
                        cases hbp1 : bindParams c1.env c1.dsts vals with
                        | none => rw [hbp1] at hst1; cases hst1
                        | some ρc1 =>
                            rw [hbp1] at hst1; simp only [Step.next.injEq] at hst1
                            obtain ⟨rfl, rfl⟩ := hst1
                            obtain ⟨ρc2, hbp2, hrel', hpot'⟩ := sm_ret_caller_step sf hcal hrest' hbp1
                            rw [hbp2] at hst2'
                            exact ⟨0, { mem, ctx, stack := { c2 with env := ρc2, dsts := [] } :: r2' },
                              by simpa using star_of_step hst2', hrel', by rw [hpot']; simp⟩
            | tail g as =>
                rw [ht] at hst1 hst2'; dsimp only at hst1 hst2'
                cases hvs : evalArgs fr₁.env as with
                | none => rw [hvs] at hst1; cases hst1
                | some vs =>
                    rw [hvs] at hst1 hst2'
                    simp only [bind, Option.bind] at hst1 hst2'
                    cases hent : enter p g vs with
                    | none => rw [hent] at hst1; cases hst1
                    | some callee =>
                        rw [hent] at hst1; dsimp only at hst1
                        simp only [Step.next.injEq] at hst1
                        obtain ⟨rfl, rfl⟩ := hst1
                        have hent2 : enter q g vs = some callee := by rw [sm_enter_eq hpfi]; exact hent
                        rw [hent2] at hst2'; dsimp only at hst2'
                        obtain ⟨htop', hne8⟩ := sm_callee_rel sf (sm_enter_frame hent)
                        have hpot' : smPot F site fi
                            { mem, ctx, stack := callee :: rest₁ }
                            { mem, ctx, stack := callee :: rest₂ } = 3 :=
                          smPot_normal F site fi rfl rfl (.inr hne8)
                        exact ⟨1, _, star_of_step hst2', ⟨rfl, rfl, htop', hrest⟩, by rw [hpot']; simp⟩
            | fail _ | trap => rw [ht] at hst1; cases hst1

private theorem sm_step_normal {p : Program} {fi : FunId} {F : Func} {site : StripMine4Site}
    (hpfi : p.funcs[fi]? = some F) (sf : SmSiteFacts F site)
    {fr₁ fr₂ : Frame} {rest₁ rest₂ : List Frame} {mem : X86.Memory} {ctx : Word}
    {s₁' : State} {bch : Bool}
    (hfn1 : fr₁.fn = fi) (hfn2 : fr₂.fn = fi)
    (hlt : fr₁.label < F.blocks.size)
    (hlbl : fr₂.label = fr₁.label) (hpos : fr₂.pos = fr₁.pos) (hdsts : fr₂.dsts = fr₁.dsts)
    (houter : ∀ r, r < site.off → (collectBodyDefs sf.bBlk).contains r = false →
      fr₂.env[r]? = fr₁.env[r]?)
    (hbdef : fr₁.label = site.b →
      ∀ r, r ∈ defsBefore sf.bBlk fr₁.pos → fr₂.env[r]? = fr₁.env[r]?)
    (hrest : SmStackRel F site fi (collectBodyDefs sf.bBlk) rest₁ rest₂)
    (hst1 : step p { mem, ctx, stack := fr₁ :: rest₁ } = .next s₁' bch) :
    let q : Program := { p with funcs := p.funcs.set! fi (buildStripMine4Func F site) }
    ∃ c s₂',
      Sem.Star (semStep q) { mem, ctx, stack := fr₂ :: rest₂ } c s₂' ∧
      SmStateRel F site fi sf s₁' s₂' ∧
      bch.toNat + smPot F site fi s₁' s₂' ≤ 4 * c + 3 := by
  intro q
  obtain ⟨hqfi, _⟩ := sm_q_funcs_eq (site := site) hpfi
  have hphLt : site.ph < F.blocks.size := Nat.lt_trans sf.hph_lt (Nat.lt_trans sf.hh_lt sf.hb_lt)
  cases hblk : F.blocks[fr₁.label]? with
  | none => unfold step at hst1; simp only [hfn1, hpfi, hblk] at hst1; cases hst1
  | some blk =>
      have hltBlk := funcRegsLt_block sf.hoffLt hblk
      by_cases hposLt : fr₁.pos < blk.body.size
      · -- Body statement in `normal` mode (`blk.body` is identical in `F` and `G` even when `label = ph`)
        have hqBlkBody : ∃ blk2, (buildStripMine4Func F site).blocks[fr₂.label]? = some blk2 ∧
            blk2.body = blk.body := by
          rw [hlbl]
          by_cases hph : fr₁.label = site.ph
          · rw [hph] at hblk ⊢; rw [sf.hphBlk] at hblk; cases hblk
            exact ⟨_, buildSM4_get_orig_ph F site sf.hphBlk, rfl⟩
          · exact ⟨blk, by rw [buildSM4_get_orig_ne F site hphLt hlt hph]; exact hblk, rfl⟩
        obtain ⟨blk2, hqBlk2, hbodyEq⟩ := hqBlkBody
        have hsGet : blk.body[fr₁.pos]? = some blk.body[fr₁.pos] := by simp [hposLt]
        have hsGet2 : blk2.body[fr₂.pos]? = some blk.body[fr₁.pos] := by rw [hbodyEq, hpos]; exact hsGet
        have hsMem : blk.body[fr₁.pos] ∈ blk.body.toList := Array.mem_toList_iff.2 (Array.mem_of_getElem? hsGet)
        have husesAgree : ∀ x ∈ (blk.body[fr₁.pos]).uses, fr₂.env[x]? = fr₁.env[x]? := by
          intro x hx
          by_cases hlb : fr₁.label = site.b
          · rw [hlb] at hblk; rw [sf.hbBlk] at hblk; cases hblk
            rcases sm_block_stmt_uses_ok sf hsGet x hx with hnb | hdb
            · exact houter x ((hltBlk.2.1 _ hsMem).2 x hx) hnb
            · exact hbdef hlb x hdb
          · have hdj := sf.husesDisj fr₁.label hlt hlb blk hblk
            simp only [blockUsesDisjoint, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hdj
            exact houter x ((hltBlk.2.1 _ hsMem).2 x hx) (hdj.1.1 _ hsMem x hx)
        cases hst : blk.body[fr₁.pos] with
        | call rs g as =>
            have hneB : fr₁.label ≠ site.b := by
              intro hEq; rw [hEq] at hblk; rw [sf.hbBlk] at hblk; cases hblk
              have hinfo := sf.hinfo; unfold analyzeStripMine4Body at hinfo
              have htake : sf.bBlk.body.toList = sf.bBlk.body.toList.take fr₁.pos ++
                  (.call rs g as) :: sf.bBlk.body.toList.drop (fr₁.pos + 1) := by
                have hltL : fr₁.pos < sf.bBlk.body.toList.length := by simpa using hposLt
                have heq : sf.bBlk.body.toList[fr₁.pos]'hltL = .call rs g as := by simpa using hst
                rw [← heq, ← List.drop_eq_getElem_cons hltL, List.take_append_drop]
              rw [htake] at hinfo
              obtain ⟨_, _, _, _, _, hsuff⟩ := analyzeGo_append _ _ _ _ _ _ _ hinfo
              simp [analyzeStripMine4BodyGo] at hsuff
            rw [hst] at hsGet hsGet2 husesAgree
            have hfn1p : p.funcs[fr₁.fn]? = some F := by rw [hfn1]; exact hpfi
            unfold step at hst1
            simp only [hfn1p, hblk, hposLt, ↓reduceDIte, hst] at hst1
            cases hvs : evalArgs fr₁.env as with
            | none => rw [hvs] at hst1; cases hst1
            | some vs =>
                rw [hvs] at hst1; dsimp only [bind, Option.bind] at hst1
                cases hent : enter p g vs with
                | none => rw [hent] at hst1; cases hst1
                | some callee =>
                    rw [hent] at hst1; dsimp only at hst1
                    simp only [Step.next.injEq] at hst1
                    obtain ⟨rfl, rfl⟩ := hst1
                    have hvs2 : evalArgs fr₂.env as = some vs := by
                      rw [evalArgs_eq_of_agree fun x hx => husesAgree x hx]; exact hvs
                    have hent2 : enter q g vs = some callee := by rw [sm_enter_eq hpfi]; exact hent
                    have hst2 := sm_step_call (p := q) (mem := mem) (ctx := ctx) (fr := fr₂) (rest := rest₂)
                      (by rw [hfn2]; exact hqfi) hqBlk2 hsGet2 hvs2 hent2
                    obtain ⟨htop', hne8⟩ := sm_callee_rel sf (sm_enter_frame hent)
                    have hcaller : SmCallerRel F site fi (collectBodyDefs sf.bBlk)
                        { fr₁ with pos := fr₁.pos + 1, dsts := rs }
                        { fr₂ with pos := fr₂.pos + 1, dsts := rs } := by
                      unfold SmCallerRel; dsimp only; simp only [hfn1, ↓reduceIte]
                      exact ⟨hfn2, hlt, hlbl, by rw [hpos], trivial, houter, hneB⟩
                    have hpot' : smPot F site fi
                        { mem, ctx, stack := callee :: { fr₁ with pos := fr₁.pos + 1, dsts := rs } :: rest₁ }
                        { mem, ctx, stack := callee :: { fr₂ with pos := fr₂.pos + 1, dsts := rs } :: rest₂ } = 3 :=
                      smPot_normal F site fi rfl rfl (.inr hne8)
                    exact ⟨1, { mem, ctx, stack := callee :: { fr₂ with pos := fr₂.pos + 1, dsts := rs } :: rest₂ },
                      star_of_step hst2, ⟨rfl, rfl, htop', .cons hcaller hrest⟩, by rw [hpot']; simp⟩
        | assign _ _ | limb _ _ _ | store _ _ _ =>
            rw [hst] at hsGet hsGet2 husesAgree
            have hfn1p : p.funcs[fr₁.fn]? = some F := by rw [hfn1]; exact hpfi
            unfold step at hst1
            simp only [hfn1p, hblk, hposLt, ↓reduceDIte, hst] at hst1
            cases hex : (blk.body[fr₁.pos]).exec fr₁.env mem ctx with
            | none => rw [hst] at hex; rw [hex] at hst1; cases hst1
            | some rm =>
                obtain ⟨ρ₁', mem'⟩ := rm
                rw [hst] at hex; rw [hex] at hst1; dsimp only at hst1
                simp only [Step.next.injEq] at hst1
                obtain ⟨rfl, rfl⟩ := hst1
                obtain ⟨ρ₂', hex2, hdefsEq, hotherEq⟩ := agree_stmt_exec husesAgree hex
                have hst2 := sm_step_stmt (p := q) (mem := mem) (ctx := ctx) (fr := fr₂) (rest := rest₂)
                  (by rw [hfn2]; exact hqfi) hqBlk2 hsGet2 rfl hex2
                have houter' : ∀ r, r < site.off → (collectBodyDefs sf.bBlk).contains r = false →
                    ρ₂'[r]? = ρ₁'[r]? := by
                  intro r hr hnb
                  by_cases hd : r ∈ (blk.body[fr₁.pos]).defs
                  · rw [hst] at hd; exact hdefsEq r hd
                  · rw [hst] at hd; obtain ⟨h2, h1⟩ := hotherEq r hd
                    rw [h2, h1]; exact houter r hr hnb
                have hbdef' : fr₁.label = site.b → ∀ r ∈ defsBefore sf.bBlk (fr₁.pos + 1), ρ₂'[r]? = ρ₁'[r]? := by
                  intro hlb r hr
                  rw [hlb] at hblk; rw [sf.hbBlk] at hblk; cases hblk
                  have htake : sf.bBlk.body.toList.take (fr₁.pos + 1) =
                      sf.bBlk.body.toList.take fr₁.pos ++ [sf.bBlk.body[fr₁.pos]] := by
                    have hltL : fr₁.pos < sf.bBlk.body.toList.length := by simpa using hposLt
                    rw [List.take_succ_eq_append_getElem hltL]; rfl
                  simp only [defsBefore, htake, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                    List.append_nil, List.mem_append] at hr
                  by_cases hd : r ∈ (sf.bBlk.body[fr₁.pos]).defs
                  · rw [hst] at hd; exact hdefsEq r hd
                  · rcases hr with hprev | hcur
                    · rw [hst] at hd; obtain ⟨h2, h1⟩ := hotherEq r hd
                      rw [h2, h1]; exact hbdef hlb r hprev
                    · exact absurd hcur hd
                have hne8 : ({ fr₂ with pos := fr₂.pos + 1, env := ρ₂' } : Frame).label ≠ F.blocks.size + 8 := by
                  dsimp only; rw [hlbl]; exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _))
                have hpot' : smPot F site fi
                    { mem := mem', ctx, stack := { fr₁ with pos := fr₁.pos + 1, env := ρ₁' } :: rest₁ }
                    { mem := mem', ctx, stack := { fr₂ with pos := fr₂.pos + 1, env := ρ₂' } :: rest₂ } = 3 :=
                  smPot_normal F site fi rfl rfl (.inr hne8)
                exact ⟨0, { mem := mem', ctx, stack := { fr₂ with pos := fr₂.pos + 1, env := ρ₂' } :: rest₂ },
                  by simpa using star_of_step hst2,
                  ⟨rfl, rfl, SmTopRel.normal hfn1 hfn2 hlt hlbl (by rw [hpos]) hdsts houter' hbdef', hrest⟩,
                  by rw [hpot']; simp⟩
      · -- Terminator in `normal` mode
        have hposGe : blk.body.size ≤ fr₁.pos := Nat.not_lt.1 hposLt
        by_cases hph : fr₁.label = site.ph
        · -- Preheader `ph`: `F` jumps `ph → h`, `G` jumps `ph → g0`, transitions `normal → preEntry`!
          rw [hph] at hblk; rw [sf.hphBlk] at hblk; cases hblk
          have hqPh := buildSM4_get_orig_ph F site sf.hphBlk
          have hqG0 := buildSM4_get_g0 F site hphLt
          have hst1' := sm_step_term_ge (p := p) (mem := mem) (ctx := ctx) (fr := fr₁) (rest := rest₁)
            (by rw [hfn1]; exact hpfi) (by rw [hph]; exact sf.hphBlk) hposGe
          rw [hst1', sf.hphTerm] at hst1; dsimp only at hst1
          unfold takeEdge at hst1
          rw [sf.hhBlk] at hst1
          cases hvs : evalArgs fr₁.env site.initArgs with
          | none => rw [hvs] at hst1; simp at hst1
          | some vs =>
              rw [hvs] at hst1; dsimp only at hst1
              cases hbp : bindParams fr₁.env sf.hBlk.params vs with
              | none => rw [hbp] at hst1; cases hst1
              | some ρ₁' =>
                  rw [hbp] at hst1
                  have hch1 : decide (site.h ≤ fr₁.label) = false := by
                    rw [hph]; exact decide_eq_false (Nat.not_le_of_lt sf.hph_lt)
                  simp only [hch1, Step.next.injEq] at hst1
                  obtain ⟨rfl, rfl⟩ := hst1
                  have hposGe2 : ({ sf.phBlk with term := .jump { target := F.blocks.size, args := [] } } : Block).body.size ≤ fr₂.pos := by
                    dsimp only; rw [hpos]; exact hposGe
                  have hst2 := sm_step_term_ge (p := q) (mem := mem) (ctx := ctx) (fr := fr₂) (rest := rest₂)
                    (by rw [hfn2]; exact hqfi) (by rw [hlbl, hph]; exact hqPh) hposGe2
                  have hch2 : decide (F.blocks.size ≤ fr₂.label) = false := by
                    rw [hlbl, hph]; exact decide_eq_false (Nat.not_le_of_lt hphLt)
                  simp only [takeEdge, hqG0, evalArgs, List.mapM_nil, pure, bindParams, hch2] at hst2
                  have hne8 : ({ fr₂ with label := F.blocks.size, pos := 0 } : Frame).label ≠ F.blocks.size + 8 := by
                    dsimp only; change F.blocks.size ≠ F.blocks.size + 8; omega
                  have hpot' : smPot F site fi
                      { mem, ctx, stack := { fr₁ with label := site.h, pos := 0, env := ρ₁' } :: rest₁ }
                      { mem, ctx, stack := { fr₂ with label := F.blocks.size, pos := 0 } :: rest₂ } = 3 :=
                    smPot_normal F site fi rfl rfl (.inr hne8)
                  exact ⟨0, { mem, ctx, stack := { fr₂ with label := F.blocks.size, pos := 0 } :: rest₂ },
                    by simpa using star_of_step hst2,
                    ⟨rfl, rfl, SmTopRel.preEntry hfn1 hfn2 rfl rfl rfl rfl hdsts hvs hbp houter, hrest⟩,
                    by rw [hpot']; simp⟩
        · -- Non-preheader terminator in `normal` mode: identical in `F` and `G`!
          have hqBlk : (buildStripMine4Func F site).blocks[fr₂.label]? = some blk := by
            rw [hlbl, buildSM4_get_orig_ne F site hphLt hlt hph]; exact hblk
          have hposGe2 : blk.body.size ≤ fr₂.pos := by rw [hpos]; exact hposGe
          have htermAgree : ∀ x ∈ blk.term.uses ++ blk.term.edgeUses, fr₂.env[x]? = fr₁.env[x]? := by
            intro x hx
            have hxLt : x < site.off := by
              rcases List.mem_append.1 hx with hu | he
              · exact hltBlk.2.2.2.1 x hu
              · exact hltBlk.2.2.2.2 x he
            by_cases hlb : fr₁.label = site.b
            · rw [hlb] at hblk; rw [sf.hbBlk] at hblk; cases hblk
              by_cases hcb : (collectBodyDefs sf.bBlk).contains x = true
              · obtain ⟨s0, hs0, hxd⟩ := (sm_collectBodyDefs_contains sf.bBlk x).1 hcb
                have htakeAll : sf.bBlk.body.toList.take fr₁.pos = sf.bBlk.body.toList :=
                  List.take_of_length_le (by simpa using hposGe)
                exact hbdef hlb x (by simp only [defsBefore, htakeAll, List.mem_flatMap]; exact ⟨s0, hs0, hxd⟩)
              · exact houter x hxLt (Bool.eq_false_iff.2 hcb)
            · have hdj := sf.husesDisj fr₁.label hlt hlb blk hblk
              simp only [blockUsesDisjoint, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hdj
              rcases List.mem_append.1 hx with hu | he
              · exact houter x hxLt (hdj.1.2 x hu)
              · exact houter x hxLt (hdj.2 x he)
          have hst1' := sm_step_term_ge (p := p) (mem := mem) (ctx := ctx) (fr := fr₁) (rest := rest₁)
            (by rw [hfn1]; exact hpfi) hblk hposGe
          have hst2' := sm_step_term_ge (p := q) (mem := mem) (ctx := ctx) (fr := fr₂) (rest := rest₂)
            (by rw [hfn2]; exact hqfi) hqBlk hposGe2
          rw [hst1'] at hst1
          cases ht : blk.term with
          | jump e =>
              rw [ht] at hst1 hst2' htermAgree; dsimp only at hst1 hst2'
              have heA : ∀ x ∈ e.args.flatMap Arg.uses, fr₂.env[x]? = fr₁.env[x]? := fun x hx =>
                htermAgree x (by simp only [Term.edgeUses, Term.edges, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append]; exact .inr hx)
              obtain ⟨s₂', htk2, hrel', hpot'⟩ := sm_takeEdge_normal sf hfn1 hfn2 hlbl hdsts heA houter hrest hst1
              rw [htk2] at hst2'
              exact ⟨bch.toNat, s₂', star_of_step hst2', hrel', by rw [hpot']; cases bch <;> simp⟩
          | br c w a b t f =>
              rw [ht] at hst1 hst2' htermAgree; dsimp only at hst1 hst2'
              have haEq : a.eval fr₂.env = a.eval fr₁.env :=
                agree_arg_eval fun x hx => htermAgree x (by simp [Term.uses, hx])
              have hbEq : b.eval fr₂.env = b.eval fr₁.env :=
                agree_arg_eval fun x hx => htermAgree x (by simp [Term.uses, hx])
              rw [haEq, hbEq] at hst2'
              cases ha : a.eval fr₁.env with
              | none => rw [ha] at hst1; cases hst1
              | some va =>
                  rw [ha] at hst1 hst2'
                  cases hb : b.eval fr₁.env with
                  | none => rw [hb] at hst1; cases hst1
                  | some vb =>
                      rw [hb] at hst1 hst2'; dsimp only at hst1 hst2'
                      have heA : ∀ x ∈ (if c.holds w va vb then t else f).args.flatMap Arg.uses, fr₂.env[x]? = fr₁.env[x]? := by
                        intro x hx; apply htermAgree x
                        simp only [Term.edgeUses, Term.edges, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append]
                        split at hx
                        · exact .inr (.inl hx)
                        · exact .inr (.inr hx)
                      obtain ⟨s₂', htk2, hrel', hpot'⟩ :=
                        sm_takeEdge_normal sf hfn1 hfn2 hlbl hdsts heA houter hrest hst1
                      rw [htk2] at hst2'
                      exact ⟨bch.toNat, s₂', star_of_step hst2', hrel', by rw [hpot']; cases bch <;> simp⟩
          | brOvf o x a b ok ovf =>
              rw [ht] at hst1 hst2' htermAgree; dsimp only at hst1 hst2'
              have haEq : a.eval fr₂.env = a.eval fr₁.env :=
                agree_arg_eval fun y hy => htermAgree y (by simp [Term.uses, hy])
              have hbEq : b.eval fr₂.env = b.eval fr₁.env :=
                agree_arg_eval fun y hy => htermAgree y (by simp [Term.uses, hy])
              rw [haEq, hbEq] at hst2'
              cases ha : a.eval fr₁.env with
              | none => rw [ha] at hst1; cases hst1
              | some va =>
                  rw [ha] at hst1 hst2'
                  cases hb : b.eval fr₁.env with
                  | none => rw [hb] at hst1; cases hst1
                  | some vb =>
                      rw [hb] at hst1 hst2'; dsimp only at hst1 hst2'
                      let res := o.eval va vb
                      have houterIns : ∀ r, r < site.off → (collectBodyDefs sf.bBlk).contains r = false →
                          (fr₂.env.insert x res.1)[r]? = (fr₁.env.insert x res.1)[r]? := by
                        intro r hr hnb
                        by_cases hxr : x = r
                        · subst hxr; simp
                        · rw [env_insert_ne _ _ hxr, env_insert_ne _ _ hxr]; exact houter r hr hnb
                      have heA : ∀ y ∈ (if res.2 then ovf else ok).args.flatMap Arg.uses,
                          (fr₂.env.insert x res.1)[y]? = (fr₁.env.insert x res.1)[y]? := by
                        intro y hy
                        by_cases hxy : x = y
                        · subst hxy; simp
                        · rw [env_insert_ne _ _ hxy, env_insert_ne _ _ hxy]
                          apply htermAgree y
                          simp only [Term.edgeUses, Term.edges, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append]
                          split at hy
                          · exact .inr (.inr hy)
                          · exact .inr (.inl hy)
                      have hst1'': takeEdge F { mem, ctx, stack := { fr₁ with env := fr₁.env.insert x res.1 } :: rest₁ }
                          { fr₁ with env := fr₁.env.insert x res.1 } rest₁ (fr₁.env.insert x res.1) (if res.2 then ovf else ok) = .next s₁' bch := hst1
                      obtain ⟨s₂', htk2, hrel', hpot'⟩ :=
                        sm_takeEdge_normal sf (fr₁ := { fr₁ with env := fr₁.env.insert x res.1 })
                          (fr₂ := { fr₂ with env := fr₂.env.insert x res.1 })
                          hfn1 hfn2 hlbl hdsts heA houterIns hrest hst1''
                      have htk2' : takeEdge (buildStripMine4Func F site) { mem, ctx, stack := fr₂ :: rest₂ } fr₂ rest₂
                          (fr₂.env.insert x res.1) (if res.2 then ovf else ok) = .next s₂' bch := htk2
                      rw [htk2'] at hst2'
                      exact ⟨bch.toNat, s₂', star_of_step hst2', hrel', by rw [hpot']; cases bch <;> simp⟩
          | ret as =>
              rw [ht] at hst1 hst2' htermAgree; dsimp only at hst1 hst2'
              have hvsEq : evalArgs fr₂.env as = evalArgs fr₁.env as :=
                evalArgs_eq_of_agree fun x hx => htermAgree x (by simp only [Term.uses, List.mem_append]; exact .inl hx)
              rw [hvsEq] at hst2'
              cases hvs : evalArgs fr₁.env as with
              | none => rw [hvs] at hst1; cases hst1
              | some vals =>
                  rw [hvs] at hst1 hst2'; dsimp only at hst1 hst2'
                  cases hrest with
                  | nil => cases hst1
                  | cons hcal hrest' =>
                      rename_i c1 c2 r1' r2'
                      dsimp only at hst1 hst2'
                      cases hbp1 : bindParams c1.env c1.dsts vals with
                      | none => rw [hbp1] at hst1; cases hst1
                      | some ρc1 =>
                          rw [hbp1] at hst1; simp only [Step.next.injEq] at hst1
                          obtain ⟨rfl, rfl⟩ := hst1
                          obtain ⟨ρc2, hbp2, hrel', hpot'⟩ := sm_ret_caller_step sf hcal hrest' hbp1
                          rw [hbp2] at hst2'
                          exact ⟨0, { mem, ctx, stack := { c2 with env := ρc2, dsts := [] } :: r2' },
                            by simpa using star_of_step hst2', hrel', by rw [hpot']; simp⟩
          | tail g as =>
              rw [ht] at hst1 hst2' htermAgree; dsimp only at hst1 hst2'
              have hvsEq : evalArgs fr₂.env as = evalArgs fr₁.env as :=
                evalArgs_eq_of_agree fun x hx => htermAgree x (by simp only [Term.uses, List.mem_append]; exact .inl hx)
              rw [hvsEq] at hst2'
              cases hvs : evalArgs fr₁.env as with
              | none => rw [hvs] at hst1; cases hst1
              | some vs =>
                  rw [hvs] at hst1 hst2'
                  simp only [bind, Option.bind] at hst1 hst2'
                  cases hent : enter p g vs with
                  | none => rw [hent] at hst1; cases hst1
                  | some callee =>
                      rw [hent] at hst1; dsimp only at hst1
                      simp only [Step.next.injEq] at hst1
                      obtain ⟨rfl, rfl⟩ := hst1
                      have hent2 : enter q g vs = some callee := by rw [sm_enter_eq hpfi]; exact hent
                      rw [hent2] at hst2'; dsimp only at hst2'
                      obtain ⟨htop', hne8⟩ := sm_callee_rel sf (sm_enter_frame hent)
                      have hpot' : smPot F site fi
                          { mem, ctx, stack := callee :: rest₁ }
                          { mem, ctx, stack := callee :: rest₂ } = 3 :=
                        smPot_normal F site fi rfl rfl (.inr hne8)
                      exact ⟨1, _, star_of_step hst2', ⟨rfl, rfl, htop', hrest⟩, by rw [hpot']; simp⟩
          | fail _ | trap => rw [ht] at hst1; cases hst1

private theorem sm_semStep_final_cases {p : Program} {s : State} {r : Sem.Result (List Word × X86.Memory)}
    (hfin : Sem.Final (semStep p s) r) (hne : r ≠ .stuck) :
    (∃ vals mem', step p s = .done vals mem' ∧ r = .ok (vals, mem')) ∨
    (∃ res, step p s = .fail res ∧ r = .resource res) ∨
    (step p s = .trap ∧ r = .trap) := by
  cases hs : step p s with
  | next _ _ => rw [semStep, hs] at hfin; cases hfin
  | done _ _ => rw [semStep, hs] at hfin; cases hfin; exact .inl ⟨_, _, rfl, rfl⟩
  | fail _ => rw [semStep, hs] at hfin; cases hfin; exact .inr (.inl ⟨_, rfl, rfl⟩)
  | trap => rw [semStep, hs] at hfin; cases hfin; exact .inr (.inr ⟨rfl, rfl⟩)
  | stuck => rw [semStep, hs] at hfin; cases hfin; exact absurd rfl hne

private theorem sm_takeEdge_not_final {F : Func} {s : State} {fr : Frame} {rest : List Frame}
    {ρ : Env} {e : Edge}
    (h : (∃ v m, takeEdge F s fr rest ρ e = .done v m) ∨
         (∃ res, takeEdge F s fr rest ρ e = .fail res) ∨
         takeEdge F s fr rest ρ e = .trap) : False := by
  unfold takeEdge at h
  cases hvs : evalArgs ρ e.args with
  | none =>
      cases htb : F.blocks[e.target]? <;>
        (rcases h with ⟨_, _, h⟩ | ⟨_, h⟩ | h <;> (rw [hvs, htb] at h; cases h))
  | some vs =>
      cases htb : F.blocks[e.target]? with
      | none => rcases h with ⟨_, _, h⟩ | ⟨_, h⟩ | h <;> (rw [hvs, htb] at h; cases h)
      | some target =>
          cases hbp : bindParams ρ target.params vs <;>
            (rcases h with ⟨_, _, h⟩ | ⟨_, h⟩ | h <;> (rw [hvs, htb] at h; dsimp only at h; rw [hbp] at h; cases h))

private theorem sm_step_not_final_stmt {p : Program} {F : Func} {B : Block} {fr : Frame} {rest : List Frame}
    {mem : X86.Memory} {ctx : Word}
    (hf : p.funcs[fr.fn]? = some F) (hb : F.blocks[fr.label]? = some B)
    (hpos : fr.pos < B.body.size)
    (h : (∃ v m, step p { mem, ctx, stack := fr :: rest } = .done v m) ∨
         (∃ res, step p { mem, ctx, stack := fr :: rest } = .fail res) ∨
         step p { mem, ctx, stack := fr :: rest } = .trap) : False := by
  have hst : step p { mem, ctx, stack := fr :: rest } =
      match B.body[fr.pos] with
      | .call rs f as =>
          match evalArgs fr.env as >>= enter p f with
          | some callee => .next { mem, ctx, stack := callee :: { fr with pos := fr.pos + 1, dsts := rs } :: rest } true
          | none => .stuck
      | s =>
          match s.exec fr.env mem ctx with
          | some (ρ', mem') => .next { mem := mem', ctx, stack := { fr with pos := fr.pos + 1, env := ρ' } :: rest } false
          | none => .stuck := by
    unfold step; simp only [hf, hb, hpos, ↓reduceDIte]; rfl
  cases hs : B.body[fr.pos] with
  | call rs f as =>
      rw [hs] at hst; dsimp only at hst
      cases hcall : evalArgs fr.env as >>= enter p f <;>
        (rw [hcall] at hst; rcases h with ⟨_, _, h⟩ | ⟨_, h⟩ | h <;> (rw [hst] at h; cases h))
  | assign _ _ | limb _ _ _ | store _ _ _ =>
      rw [hs] at hst; dsimp only at hst
      cases hex : (B.body[fr.pos]).exec fr.env mem ctx <;>
        (rw [hs] at hex; rw [hex] at hst; rcases h with ⟨_, _, h⟩ | ⟨_, h⟩ | h <;> (rw [hst] at h; cases h))

private theorem sm_final_forget {p : Program} {s : State} {r : Sem.Result (List Word × X86.Memory)}
    (h : (∃ vals mem', step p s = .done vals mem' ∧ r = .ok (vals, mem')) ∨
         (∃ res, step p s = .fail res ∧ r = .resource res) ∨
         (step p s = .trap ∧ r = .trap)) :
    (∃ vals mem', step p s = .done vals mem') ∨
    (∃ res, step p s = .fail res) ∨
    step p s = .trap := by
  rcases h with ⟨v, m, h, _⟩ | ⟨res, h, _⟩ | ⟨h, _⟩
  · exact .inl ⟨v, m, h⟩
  · exact .inr (.inl ⟨res, h⟩)
  · exact .inr (.inr h)

private theorem sm_final_other {p : Program} {fi : FunId} {F : Func} {site : StripMine4Site}
    (hpfi : p.funcs[fi]? = some F) (sf : SmSiteFacts F site)
    {fr₁ : Frame} {rest₁ rest₂ : List Frame} {mem : X86.Memory} {ctx : Word}
    {r : Sem.Result (List Word × X86.Memory)}
    (hne : fr₁.fn ≠ fi)
    (hrest : SmStackRel F site fi (collectBodyDefs sf.bBlk) rest₁ rest₂)
    (hfin : Sem.Final (semStep p { mem, ctx, stack := fr₁ :: rest₁ }) r)
    (hneStuck : r ≠ .stuck) :
    let q : Program := { p with funcs := p.funcs.set! fi (buildStripMine4Func F site) }
    ∃ s₂',
      Sem.Star (semStep q) { mem, ctx, stack := fr₁ :: rest₂ } 0 s₂' ∧
      Sem.Final (semStep q s₂') r := by
  intro q
  obtain ⟨_, hqne⟩ := sm_q_funcs_eq (site := site) hpfi
  have hstF := sm_semStep_final_cases hfin hneStuck
  have hstF0 := sm_final_forget hstF
  cases hfn : p.funcs[fr₁.fn]? with
  | none =>
      rcases hstF0 with ⟨_, _, h⟩ | ⟨_, h⟩ | h <;> (unfold step at h; simp only [hfn] at h; cases h)
  | some G =>
      have hqG : q.funcs[fr₁.fn]? = some G := by rw [hqne _ hne]; exact hfn
      cases hblk : G.blocks[fr₁.label]? with
      | none =>
          rcases hstF0 with ⟨_, _, h⟩ | ⟨_, h⟩ | h <;> (unfold step at h; simp only [hfn, hblk] at h; cases h)
      | some blk =>
          by_cases hpos : fr₁.pos < blk.body.size
          · exact absurd (sm_step_not_final_stmt hfn hblk hpos hstF0) id
          · have hposGe : blk.body.size ≤ fr₁.pos := Nat.not_lt.1 hpos
            have hst1' := sm_step_term_ge (p := p) (mem := mem) (ctx := ctx) (fr := fr₁) (rest := rest₁) hfn hblk hposGe
            have hst2' := sm_step_term_ge (p := q) (mem := mem) (ctx := ctx) (fr := fr₁) (rest := rest₂) hqG hblk hposGe
            cases ht : blk.term with
            | fail res =>
                rw [ht] at hst1' hst2'
                rcases hstF with ⟨_, _, h, _⟩ | ⟨res', h, rfl⟩ | ⟨h, _⟩
                · rw [hst1'] at h; cases h
                · rw [hst1'] at h; cases h; exact ⟨_, .refl _, by rw [semStep, hst2']; exact .fail⟩
                · rw [hst1'] at h; cases h
            | trap =>
                rw [ht] at hst1' hst2'
                rcases hstF with ⟨_, _, h, _⟩ | ⟨_, h, _⟩ | ⟨h, rfl⟩
                · rw [hst1'] at h; cases h
                · rw [hst1'] at h; cases h
                · exact ⟨_, .refl _, by rw [semStep, hst2']; exact .trap⟩
            | ret as =>
                rw [ht] at hst1' hst2'; dsimp only at hst1' hst2'
                cases hvs : evalArgs fr₁.env as with
                | none =>
                    rw [hvs] at hst1'
                    rcases hstF0 with ⟨_, _, h⟩ | ⟨_, h⟩ | h <;> (rw [hst1'] at h; cases h)
                | some vals =>
                    rw [hvs] at hst1' hst2'; dsimp only at hst1' hst2'
                    cases hrest with
                    | nil =>
                        rcases hstF with ⟨vs', m', h, rfl⟩ | ⟨_, h, _⟩ | ⟨h, _⟩
                        · rw [hst1'] at h; cases h; exact ⟨_, .refl _, by rw [semStep, hst2']; exact .done⟩
                        · rw [hst1'] at h; cases h
                        · rw [hst1'] at h; cases h
                    | cons _ _ =>
                        exfalso
                        rename_i c1 _ _ _ _ _
                        dsimp only at hst1'
                        cases hbp : bindParams c1.env c1.dsts vals <;>
                          (rw [hbp] at hst1'; rcases hstF0 with ⟨_, _, h⟩ | ⟨_, h⟩ | h <;> (rw [hst1'] at h; cases h))
            | jump e =>
                exfalso; rw [ht] at hst1'
                rw [hst1'] at hstF0; exact sm_takeEdge_not_final hstF0
            | br c w a b t f =>
                exfalso; rw [ht] at hst1'; dsimp only at hst1'
                cases ha : a.eval fr₁.env with
                | none => rw [ha] at hst1'; rcases hstF0 with ⟨_, _, h⟩ | ⟨_, h⟩ | h <;> (rw [hst1'] at h; cases h)
                | some va =>
                    rw [ha] at hst1'
                    cases hb : b.eval fr₁.env with
                    | none => rw [hb] at hst1'; rcases hstF0 with ⟨_, _, h⟩ | ⟨_, h⟩ | h <;> (rw [hst1'] at h; cases h)
                    | some vb =>
                        rw [hb] at hst1'; dsimp only at hst1'
                        rw [hst1'] at hstF0; exact sm_takeEdge_not_final hstF0
            | brOvf o x a b ok ovf =>
                exfalso; rw [ht] at hst1'; dsimp only at hst1'
                cases ha : a.eval fr₁.env with
                | none => rw [ha] at hst1'; rcases hstF0 with ⟨_, _, h⟩ | ⟨_, h⟩ | h <;> (rw [hst1'] at h; cases h)
                | some va =>
                    rw [ha] at hst1'
                    cases hb : b.eval fr₁.env with
                    | none => rw [hb] at hst1'; rcases hstF0 with ⟨_, _, h⟩ | ⟨_, h⟩ | h <;> (rw [hst1'] at h; cases h)
                    | some vb =>
                        rw [hb] at hst1'; dsimp only at hst1'
                        rw [hst1'] at hstF0; exact sm_takeEdge_not_final hstF0
            | tail g as =>
                exfalso; rw [ht] at hst1'; dsimp only at hst1'
                cases hcall : evalArgs fr₁.env as >>= enter p g <;>
                  (rw [hcall] at hst1'; rcases hstF0 with ⟨_, _, h⟩ | ⟨_, h⟩ | h <;> (rw [hst1'] at h; cases h))

private theorem sm_final_normal {p : Program} {fi : FunId} {F : Func} {site : StripMine4Site}
    (hpfi : p.funcs[fi]? = some F) (sf : SmSiteFacts F site)
    {fr₁ fr₂ : Frame} {rest₁ rest₂ : List Frame} {mem : X86.Memory} {ctx : Word}
    {r : Sem.Result (List Word × X86.Memory)}
    (hfn1 : fr₁.fn = fi) (hfn2 : fr₂.fn = fi)
    (hlt : fr₁.label < F.blocks.size)
    (hlbl : fr₂.label = fr₁.label) (hpos : fr₂.pos = fr₁.pos)
    (houter : ∀ r, r < site.off → (collectBodyDefs sf.bBlk).contains r = false →
      fr₂.env[r]? = fr₁.env[r]?)
    (hbdef : fr₁.label = site.b →
      ∀ r, r ∈ defsBefore sf.bBlk fr₁.pos → fr₂.env[r]? = fr₁.env[r]?)
    (hrest : SmStackRel F site fi (collectBodyDefs sf.bBlk) rest₁ rest₂)
    (hfin : Sem.Final (semStep p { mem, ctx, stack := fr₁ :: rest₁ }) r)
    (hneStuck : r ≠ .stuck) :
    let q : Program := { p with funcs := p.funcs.set! fi (buildStripMine4Func F site) }
    ∃ s₂',
      Sem.Star (semStep q) { mem, ctx, stack := fr₂ :: rest₂ } 0 s₂' ∧
      Sem.Final (semStep q s₂') r := by
  intro q
  obtain ⟨hqfi, _⟩ := sm_q_funcs_eq (site := site) hpfi
  have hphLt : site.ph < F.blocks.size := Nat.lt_trans sf.hph_lt (Nat.lt_trans sf.hh_lt sf.hb_lt)
  have hstF := sm_semStep_final_cases hfin hneStuck
  have hstF0 := sm_final_forget hstF
  cases hblk : F.blocks[fr₁.label]? with
  | none =>
      rcases hstF0 with ⟨_, _, h⟩ | ⟨_, h⟩ | h <;> (unfold step at h; simp only [hfn1, hpfi, hblk] at h; cases h)
  | some blk =>
      by_cases hposLt : fr₁.pos < blk.body.size
      · exact absurd (sm_step_not_final_stmt (by rw [hfn1]; exact hpfi) hblk hposLt hstF0) id
      · have hposGe : blk.body.size ≤ fr₁.pos := Nat.not_lt.1 hposLt
        have hst1' := sm_step_term_ge (p := p) (mem := mem) (ctx := ctx) (fr := fr₁) (rest := rest₁)
          (by rw [hfn1]; exact hpfi) hblk hposGe
        have hnePh : fr₁.label ≠ site.ph := by
          intro hEq; rw [hEq] at hblk; rw [sf.hphBlk] at hblk; cases hblk
          rw [sf.hphTerm] at hst1'
          rw [hst1'] at hstF0; exact sm_takeEdge_not_final hstF0
        have hqBlk : (buildStripMine4Func F site).blocks[fr₂.label]? = some blk := by
          rw [hlbl, buildSM4_get_orig_ne F site hphLt hlt hnePh]; exact hblk
        have hposGe2 : blk.body.size ≤ fr₂.pos := by rw [hpos]; exact hposGe
        have hst2' := sm_step_term_ge (p := q) (mem := mem) (ctx := ctx) (fr := fr₂) (rest := rest₂)
          (by rw [hfn2]; exact hqfi) hqBlk hposGe2
        have hltBlk := funcRegsLt_block sf.hoffLt hblk
        cases ht : blk.term with
        | fail res =>
            rw [ht] at hst1' hst2'
            rcases hstF with ⟨_, _, h, _⟩ | ⟨res', h, rfl⟩ | ⟨h, _⟩
            · rw [hst1'] at h; cases h
            · rw [hst1'] at h; cases h; exact ⟨_, .refl _, by rw [semStep, hst2']; exact .fail⟩
            · rw [hst1'] at h; cases h
        | trap =>
            rw [ht] at hst1' hst2'
            rcases hstF with ⟨_, _, h, _⟩ | ⟨_, h, _⟩ | ⟨h, rfl⟩
            · rw [hst1'] at h; cases h
            · rw [hst1'] at h; cases h
            · exact ⟨_, .refl _, by rw [semStep, hst2']; exact .trap⟩
        | ret as =>
            rw [ht] at hst1' hst2'; dsimp only at hst1' hst2'
            have hvsEq : evalArgs fr₂.env as = evalArgs fr₁.env as := by
              refine evalArgs_eq_of_agree fun x hx => ?_
              have hxU : x ∈ blk.term.uses := by rw [ht]; exact hx
              have hxLt : x < site.off := hltBlk.2.2.2.1 x hxU
              by_cases hlb : fr₁.label = site.b
              · rw [hlb] at hblk; rw [sf.hbBlk] at hblk; cases hblk
                by_cases hcb : (collectBodyDefs sf.bBlk).contains x = true
                · obtain ⟨s0, hs0, hxd⟩ := (sm_collectBodyDefs_contains sf.bBlk x).1 hcb
                  have htakeAll : sf.bBlk.body.toList.take fr₁.pos = sf.bBlk.body.toList :=
                    List.take_of_length_le (by simpa using hposGe)
                  exact hbdef hlb x (by simp only [defsBefore, htakeAll, List.mem_flatMap]; exact ⟨s0, hs0, hxd⟩)
                · exact houter x hxLt (Bool.eq_false_iff.2 hcb)
              · have hdj := sf.husesDisj fr₁.label hlt hlb blk hblk
                simp only [blockUsesDisjoint, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hdj
                exact houter x hxLt (hdj.1.2 x hxU)
            rw [hvsEq] at hst2'
            cases hvs : evalArgs fr₁.env as with
            | none =>
                rw [hvs] at hst1'
                rcases hstF0 with ⟨_, _, h⟩ | ⟨_, h⟩ | h <;> (rw [hst1'] at h; cases h)
            | some vals =>
                rw [hvs] at hst1' hst2'; dsimp only at hst1' hst2'
                cases hrest with
                | nil =>
                    rcases hstF with ⟨vs', m', h, rfl⟩ | ⟨_, h, _⟩ | ⟨h, _⟩
                    · rw [hst1'] at h; cases h; exact ⟨_, .refl _, by rw [semStep, hst2']; exact .done⟩
                    · rw [hst1'] at h; cases h
                    · rw [hst1'] at h; cases h
                | cons _ _ =>
                    exfalso
                    rename_i c1 _ _ _ _ _
                    dsimp only at hst1'
                    cases hbp : bindParams c1.env c1.dsts vals <;>
                      (rw [hbp] at hst1'; rcases hstF0 with ⟨_, _, h⟩ | ⟨_, h⟩ | h <;> (rw [hst1'] at h; cases h))
        | jump e =>
            exfalso; rw [ht] at hst1'
            rw [hst1'] at hstF0; exact sm_takeEdge_not_final hstF0
        | br c w a b t f =>
            exfalso; rw [ht] at hst1'; dsimp only at hst1'
            cases ha : a.eval fr₁.env with
            | none => rw [ha] at hst1'; rcases hstF0 with ⟨_, _, h⟩ | ⟨_, h⟩ | h <;> (rw [hst1'] at h; cases h)
            | some va =>
                rw [ha] at hst1'
                cases hb : b.eval fr₁.env with
                | none => rw [hb] at hst1'; rcases hstF0 with ⟨_, _, h⟩ | ⟨_, h⟩ | h <;> (rw [hst1'] at h; cases h)
                | some vb =>
                    rw [hb] at hst1'; dsimp only at hst1'
                    rw [hst1'] at hstF0; exact sm_takeEdge_not_final hstF0
        | brOvf o x a b ok ovf =>
            exfalso; rw [ht] at hst1'; dsimp only at hst1'
            cases ha : a.eval fr₁.env with
            | none => rw [ha] at hst1'; rcases hstF0 with ⟨_, _, h⟩ | ⟨_, h⟩ | h <;> (rw [hst1'] at h; cases h)
            | some va =>
                rw [ha] at hst1'
                cases hb : b.eval fr₁.env with
                | none => rw [hb] at hst1'; rcases hstF0 with ⟨_, _, h⟩ | ⟨_, h⟩ | h <;> (rw [hst1'] at h; cases h)
                | some vb =>
                    rw [hb] at hst1'; dsimp only at hst1'
                    rw [hst1'] at hstF0; exact sm_takeEdge_not_final hstF0
        | tail g as =>
            exfalso; rw [ht] at hst1'; dsimp only at hst1'
            cases hcall : evalArgs fr₁.env as >>= enter p g <;>
              (rw [hcall] at hst1'; rcases hstF0 with ⟨_, _, h⟩ | ⟨_, h⟩ | h <;> (rw [hst1'] at h; cases h))

/-- Main `PotentialForward` diagram (`mult = 4`) for `stripMine4LoopSite`. -/
private theorem stripMine4LoopSite_forward {p : Program} {fi ph h b ivIdx stepW : Nat}
    {F : Func} {site : StripMine4Site}
    (hpfi : p.funcs[fi]? = some F)
    (hchk : checkStripMine4Site F ph h b ivIdx stepW = some site) :
    let q : Program := { p with funcs := p.funcs.set! fi (buildStripMine4Func F site) }
    PotentialForward (semStep p) (semStep q) Eq
      (SmStateRel F site fi (smSiteFacts_of_check hchk))
      (smPot F site fi) 4 := by
  intro q
  have sf := smSiteFacts_of_check hchk
  refine { mult_pos := by omega, next := ?_, final := ?_ }
  · intro s₁ s₁' s₂ bch hrel hstep1
    rcases s₁ with ⟨mem₁, ctx₁, st₁⟩
    rcases s₂ with ⟨mem₂, ctx₂, st₂⟩
    rcases hrel with ⟨rfl, rfl, hstRel⟩
    cases st₁ with
    | nil => simp only [semStep, step] at hstep1; cases hstep1
    | cons fr₁ rest₁ =>
        cases st₂ with
        | nil => cases hstRel
        | cons fr₂ rest₂ =>
            rcases hstRel with ⟨htop, hrest⟩
            have hst1 : step p { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₁ } = .next s₁' bch := by
              unfold semStep at hstep1
              cases hs : step p { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₁ } <;> rw [hs] at hstep1 <;> cases hstep1
              rfl
            cases htop with
            | other hne =>
                have hpot0 : smPot F site fi
                    { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₁ }
                    { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₂ } = 3 :=
                  smPot_normal F site fi rfl rfl (.inl hne)
                obtain ⟨c, s₂', hstar, hrel', hpot'⟩ := sm_step_other hpfi sf hne hrest hst1
                exact .inl ⟨c, s₂', hstar, hrel', by rw [hpot0]; exact hpot'⟩
            | normal hfn1 hfn2 hlt hlbl hpos hdsts houter hbdef =>
                have hne8 : fr₂.label ≠ F.blocks.size + 8 := by
                  rw [hlbl]; exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _))
                have hpot0 : smPot F site fi
                    { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₁ }
                    { mem := mem₁, ctx := ctx₁, stack := fr₂ :: rest₂ } = 3 :=
                  smPot_normal F site fi rfl rfl (.inr hne8)
                obtain ⟨c, s₂', hstar, hrel', hpot'⟩ :=
                  sm_step_normal hpfi sf hfn1 hfn2 hlt hlbl hpos hdsts houter hbdef hrest hst1
                exact .inl ⟨c, s₂', hstar, hrel', by rw [hpot0]; exact hpot'⟩
            | preEntry hfn1 hfn2 hlbl1 hpos1 hlbl2 hpos2 hdsts hargs hbind houter =>
                have hne8 : fr₂.label ≠ F.blocks.size + 8 := by
                  rw [hlbl2]; change F.blocks.size ≠ F.blocks.size + 8; omega
                have hpot0 : smPot F site fi
                    { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₁ }
                    { mem := mem₁, ctx := ctx₁, stack := fr₂ :: rest₂ } = 3 :=
                  smPot_normal F site fi rfl rfl (.inr hne8)
                obtain ⟨c, s₂', hstar, hrel', hpot'⟩ :=
                  sm_step_preEntry hpfi sf hfn1 hfn2 hlbl1 hpos1 hlbl2 hpos2 hdsts hargs hbind houter hrest hst1
                exact .inl ⟨c, s₂', hstar, hrel', by rw [hpot0]; exact hpot'⟩
            | atH4 hfn1 hfn2 hlbl1 hpos1 hlbl2 hpos2 hdsts hlimLo hlimHi hivLo hlim4 hlimVal hivVal hparams hparamsDef houter =>
                have hne8 : fr₂.label ≠ F.blocks.size + 8 := by
                  rw [hlbl2]; change F.blocks.size + 7 ≠ F.blocks.size + 8; omega
                have hpot0 : smPot F site fi
                    { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₁ }
                    { mem := mem₁, ctx := ctx₁, stack := fr₂ :: rest₂ } = 3 :=
                  smPot_normal F site fi rfl rfl (.inr hne8)
                obtain ⟨c, s₂', hstar, hrel', hpot'⟩ :=
                  sm_step_atH4 hpfi sf hfn1 hfn2 hlbl1 hpos1 hlbl2 hpos2 hdsts hlimLo hlimHi hivLo hlim4 hlimVal hivVal hparams hparamsDef houter hrest hst1
                exact .inl ⟨c, s₂', hstar, hrel', by rw [hpot0]; exact hpot'⟩
            | inLane hfn1 hfn2 hlane hlbl1 hposLe hlbl2 hdsts hpref hsuff hpos2
                hlimLo hlimHi hivLo hivLt hlim4 hlimVal hiv1 hiv0 hidx0 hparams hparamsDef houter hivMap hnonIv =>
                have hpot0 : smPot F site fi
                    { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₁ }
                    { mem := mem₁, ctx := ctx₁, stack := fr₂ :: rest₂ } = 3 - _ :=
                  smPot_inLane F site fi sf rfl rfl hfn1 hlbl1 hlbl2 hpref hpos2
                obtain ⟨c, s₂', hstar, hrel', hpot'⟩ :=
                  sm_step_inLane hpfi sf hfn1 hfn2 hlane hlbl1 hposLe hlbl2 hdsts hpref hsuff hpos2
                    hlimLo hlimHi hivLo hivLt hlim4 hlimVal hiv1 hiv0 hidx0 hparams hparamsDef houter hivMap hnonIv hrest hst1
                exact .inl ⟨c, s₂', hstar, hrel', by rw [hpot0]; exact hpot'⟩
            | betweenLanes hfn1 hfn2 hlanePos hlaneLt hlbl1 hpos1 hlbl2 hdsts hpos2
                hlimLo hlimHi hivLo hivLt hlim4 hlimVal hiv1 hiv0 hidx0 hparams hparamsDef houter =>
                have hpot0 : smPot F site fi
                    { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₁ }
                    { mem := mem₁, ctx := ctx₁, stack := fr₂ :: rest₂ } = 3 - _ :=
                  smPot_betweenLanes F site fi sf rfl rfl hfn1 hlbl1 hlbl2 hpos2
                obtain ⟨c, s₂', hstar, hrel', hpot'⟩ :=
                  sm_step_betweenLanes hpfi sf hfn1 hfn2 hlanePos hlaneLt hlbl1 hpos1 hlbl2 hdsts hpos2
                    hlimLo hlimHi hivLo hivLt hlim4 hlimVal hiv1 hiv0 hidx0 hparams hparamsDef houter hrest hst1
                exact .inl ⟨c, s₂', hstar, hrel', by rw [hpot0]; exact hpot'⟩
  · intro s₁ s₂ r hrel hfin hneStuck
    rcases s₁ with ⟨mem₁, ctx₁, st₁⟩
    rcases s₂ with ⟨mem₂, ctx₂, st₂⟩
    rcases hrel with ⟨rfl, rfl, hstRel⟩
    cases st₁ with
    | nil =>
        cases hfin with
        | stuck => exact absurd rfl hneStuck
        | _ => simp [semStep, step] at *
    | cons fr₁ rest₁ =>
        cases st₂ with
        | nil => cases hstRel
        | cons fr₂ rest₂ =>
            rcases hstRel with ⟨htop, hrest⟩
            have hstF0 := sm_final_forget (sm_semStep_final_cases hfin hneStuck)
            have hNotFinAtH : fr₁.fn = fi → fr₁.label = site.h → fr₁.pos = 0 → False := by
              intro hfn1 hlbl1 hpos1
              have hszH : sf.hBlk.body.size = 0 := by simp [sf.hhBody]
              have hst := step_term (p := p) (mem := mem₁) (ctx := ctx₁) (fr := fr₁) (rest := rest₁)
                (by rw [hfn1]; exact hpfi) (by rw [hlbl1]; exact sf.hhBlk) (by rw [hpos1, hszH])
              rw [sf.hhTerm] at hst; dsimp only at hst
              cases ha : (Arg.v site.iv).eval fr₁.env with
              | none => rw [ha] at hst; rcases hstF0 with ⟨_, _, h⟩ | ⟨_, h⟩ | h <;> (rw [hst] at h; cases h)
              | some va =>
                  rw [ha] at hst
                  cases hb : site.limArg.eval fr₁.env with
                  | none => rw [hb] at hst; rcases hstF0 with ⟨_, _, h⟩ | ⟨_, h⟩ | h <;> (rw [hst] at h; cases h)
                  | some vb =>
                      rw [hb] at hst; dsimp only at hst
                      rw [hst] at hstF0; exact sm_takeEdge_not_final hstF0
            cases htop with
            | other hne =>
                obtain ⟨s₂', hstar, hfin2⟩ := sm_final_other hpfi sf hne hrest hfin hneStuck
                exact .inl ⟨0, s₂', r, hstar, hfin2, Sem.Result.Refines.refl (fun _ => rfl)⟩
            | normal hfn1 hfn2 hlt hlbl hpos _ houter hbdef =>
                obtain ⟨s₂', hstar, hfin2⟩ := sm_final_normal hpfi sf hfn1 hfn2 hlt hlbl hpos houter hbdef hrest hfin hneStuck
                exact .inl ⟨0, s₂', r, hstar, hfin2, Sem.Result.Refines.refl (fun _ => rfl)⟩
            | preEntry hfn1 _ hlbl1 hpos1 _ _ _ _ _ _ => exact absurd (hNotFinAtH hfn1 hlbl1 hpos1) id
            | atH4 hfn1 _ hlbl1 hpos1 _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd (hNotFinAtH hfn1 hlbl1 hpos1) id
            | betweenLanes hfn1 _ _ _ hlbl1 hpos1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd (hNotFinAtH hfn1 hlbl1 hpos1) id
            | inLane hfn1 _ _ hlbl1 hposLe _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
                exfalso
                by_cases hlt : fr₁.pos < sf.bBlk.body.size
                · exact sm_step_not_final_stmt (by rw [hfn1]; exact hpfi) (by rw [hlbl1]; exact sf.hbBlk) hlt hstF0
                · have hposEq : fr₁.pos = sf.bBlk.body.size := Nat.le_antisymm hposLe (Nat.not_lt.1 hlt)
                  obtain ⟨_, hbTerm, _, _, _⟩ := sf.hbTerm
                  have hst := step_jump (p := p) (mem := mem₁) (ctx := ctx₁) (fr := fr₁) (rest := rest₁)
                    (by rw [hfn1]; exact hpfi) (by rw [hlbl1]; exact sf.hbBlk) hposEq hbTerm
                  rw [hst] at hstF0; exact sm_takeEdge_not_final hstF0
/-! ### Public `stripMine4LoopSite` and `stripMine4Program` theorems -/

/-- **Single-site 4× straight-line array-loop strip-mining simulation**:
`stripMine4LoopSite p fi ph h b ivIdx step = some q` simulates `p` with exact
value/memory equality and linear clock map `k ↦ 4 * k + 3`. -/
theorem stripMine4LoopSite_sim {p q : Program} {fi ph h b ivIdx step : Nat}
    (hsm : stripMine4LoopSite p fi ph h b ivIdx step = some q)
    (args : List Word) (mem : X86.Memory) (ctx : Word) :
    Sem.Sim Eq (fun k => 4 * k + 3)
      (fun k => eval p k args mem ctx) (fun k => eval q k args mem ctx) := by
  unfold stripMine4LoopSite at hsm
  cases hpfi : p.funcs[fi]? with
  | none => rw [hpfi] at hsm; cases hsm
  | some F =>
      rw [hpfi] at hsm; dsimp only at hsm
      cases hchk : checkStripMine4Site F ph h b ivIdx step with
      | none => rw [hchk] at hsm; cases hsm
      | some site =>
          rw [hchk] at hsm; simp only [Option.some.injEq] at hsm; subst hsm
          have sf := smSiteFacts_of_check hchk
          have hfwd := stripMine4LoopSite_forward hpfi hchk
          cases hinit1 : Lir.State.initial p args mem ctx with
          | none =>
              refine ⟨fun k _ => ⟨0, by simp [eval, hinit1]; exact .stuck⟩,
                fun k hk => by simp [eval, hinit1] at hk⟩
          | some s₁ =>
              simp only [Lir.State.initial, Option.bind_eq_bind, Option.bind_eq_some_iff,
                Option.some.injEq] at hinit1
              obtain ⟨fr₁, hent₁, rfl⟩ := hinit1
              have hent₂ : enter { p with funcs := p.funcs.set! fi (buildStripMine4Func F site) } p.main args = some fr₁ := by
                rw [sm_enter_eq hpfi]; exact hent₁
              have hinit2 : Lir.State.initial { p with funcs := p.funcs.set! fi (buildStripMine4Func F site) } args mem ctx =
                  some { mem := mem, ctx := ctx, stack := [fr₁] } := by
                unfold Lir.State.initial; rw [hent₂]; rfl
              obtain ⟨htop0, hne0⟩ := sm_callee_rel sf (sm_enter_frame hent₁)
              have hrel0 : SmStateRel F site fi sf
                  { mem := mem, ctx := ctx, stack := [fr₁] }
                  { mem := mem, ctx := ctx, stack := [fr₁] } :=
                ⟨rfl, rfl, htop0, .nil⟩
              have hpot0 : smPot F site fi { mem := mem, ctx := ctx, stack := [fr₁] }
                  { mem := mem, ctx := ctx, stack := [fr₁] } ≤ 3 := by
                rw [smPot_normal F site fi rfl rfl (.inr hne0)]
                exact Nat.le_refl 3
              exact hfwd.sim hrel0 hpot0
                (runs_eval (by unfold Lir.State.initial; rw [hent₁]; rfl))
                (runs_eval hinit2)

/-- Checked single-site 4× strip-mining preserves `Program.wellFormed`. -/
theorem stripMine4LoopSiteChecked_wellFormed {p : Program} {fi ph h b ivIdx step : Nat}
    (hwf : p.wellFormed = true) :
    (stripMine4LoopSiteChecked p fi ph h b ivIdx step).1.wellFormed = true := by
  unfold stripMine4LoopSiteChecked
  cases stripMine4LoopSite p fi ph h b ivIdx step with
  | none => exact hwf
  | some q =>
      dsimp only
      split
      · rename_i hok; simp [hwf] at hok; exact hok
      · exact hwf

/-- Checked single-site 4× strip-mining simulation (`k ↦ 4 * k + 3`). -/
theorem stripMine4LoopSiteChecked_sim (p : Program) (fi ph h b ivIdx step : Nat)
    (args : List Word) (mem : X86.Memory) (ctx : Word) :
    Sem.Sim Eq (fun k => 4 * k + 3)
      (fun k => eval p k args mem ctx)
      (fun k => eval (stripMine4LoopSiteChecked p fi ph h b ivIdx step).1 k args mem ctx) := by
  have hself : Sem.Sim Eq (fun k => 4 * k + 3)
      (fun k => eval p k args mem ctx) (fun k => eval p k args mem ctx) := by
    refine ⟨fun k _ => ⟨k, Sem.Result.Refines.refl (fun _ => rfl)⟩, fun k hk => ?_⟩
    by_cases h1 : eval p k args mem ctx = .timeout
    · exact .inl h1
    · exfalso
      have hm := eval_mono p args mem ctx (by omega : k ≤ 4 * k + 3) h1
      dsimp only at hm; rw [hk] at hm; exact h1 hm.symm
  unfold stripMine4LoopSiteChecked
  cases hsm : stripMine4LoopSite p fi ph h b ivIdx step with
  | none => exact hself
  | some q =>
      dsimp only
      split
      · exact stripMine4LoopSite_sim hsm args mem ctx
      · exact hself

/-- `stripMine4ProgramFuel` preserves `Program.wellFormed`. -/
theorem stripMine4ProgramFuel_wellFormed :
    ∀ (fuel : Nat) (doneFns : Src.NatSet) (p : Program),
      p.wellFormed = true → (stripMine4ProgramFuel fuel doneFns p).wellFormed = true
  | 0, _, _, hwf => hwf
  | fuel + 1, doneFns, p, hwf => by
      unfold stripMine4ProgramFuel
      dsimp only
      split
      · exact hwf
      · rename_i fi ph h b ivIdx step _
        split
        · exact stripMine4ProgramFuel_wellFormed fuel (doneFns.insert fi) _
            (stripMine4LoopSiteChecked_wellFormed hwf)
        · exact hwf

/-- `stripMine4Program` preserves `Program.wellFormed`. -/
theorem stripMine4Program_wellFormed {p : Program} (hwf : p.wellFormed = true) :
    (stripMine4Program p).wellFormed = true :=
  stripMine4ProgramFuel_wellFormed stripMine4Fuel .leaf p hwf

/-- `stripMine4ProgramFuel` preserves exact semantics with clock `stripMine4Clock fuel`. -/
theorem stripMine4ProgramFuel_sim :
    ∀ (fuel : Nat) (doneFns : Src.NatSet) (p : Program)
      (args : List Word) (mem : X86.Memory) (ctx : Word),
      Sem.Sim Eq (stripMine4Clock fuel)
        (fun k => eval p k args mem ctx)
        (fun k => eval (stripMine4ProgramFuel fuel doneFns p) k args mem ctx)
  | 0, _, p, args, mem, ctx =>
      ⟨fun k _ => ⟨k, Sem.Result.Refines.refl (fun _ => rfl)⟩, fun _ hk => .inl hk⟩
  | fuel + 1, doneFns, p, args, mem, ctx => by
      have hmono : ∀ n k, k ≤ stripMine4Clock n k := by
        intro n; induction n with
        | zero => intro k; exact Nat.le_refl k
        | succ m ih => intro k; simp only [stripMine4Clock]; have := ih k; omega
      have hself : Sem.Sim Eq (stripMine4Clock (fuel + 1))
          (fun k => eval p k args mem ctx) (fun k => eval p k args mem ctx) := by
        refine ⟨fun k _ => ⟨k, Sem.Result.Refines.refl (fun _ => rfl)⟩, fun k hk => ?_⟩
        by_cases h1 : eval p k args mem ctx = .timeout
        · exact .inl h1
        · exfalso
          have hm := eval_mono p args mem ctx (hmono (fuel + 1) k) h1
          dsimp only at hm; rw [hk] at hm; exact h1 hm.symm
      unfold stripMine4ProgramFuel
      dsimp only
      split
      · exact hself
      · rename_i fi ph h b ivIdx step _
        split
        · have h1 := stripMine4LoopSiteChecked_sim p fi ph h b ivIdx step args mem ctx
          have h2 := stripMine4ProgramFuel_sim fuel (doneFns.insert fi)
            (stripMine4LoopSiteChecked p fi ph h b ivIdx step).1 args mem ctx
          have hcomp := sim_eq_comp (eval_mono _ args mem ctx) h1 h2
          simpa [stripMine4Clock] using hcomp
        · exact hself

/-- **Certified program-level 4× straight-line array-loop strip-mining simulation**:
`stripMine4Program p` preserves exact value/memory semantics with linear clock bound
`stripMine4Clock stripMine4Fuel`. -/
theorem stripMine4Program_sim (p : Program) (args : List Word) (mem : X86.Memory) (ctx : Word) :
    Sem.Sim Eq (stripMine4Clock stripMine4Fuel)
      (fun k => eval p k args mem ctx)
      (fun k => eval (stripMine4Program p) k args mem ctx) :=
  stripMine4ProgramFuel_sim stripMine4Fuel .leaf p args mem ctx

end IxCC.Lir.Opt

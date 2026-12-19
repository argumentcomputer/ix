import IxCC.Lir.Opt.Trmc
import IxCC.Lir.Proof.Opt.Potential
import IxCC.Lir.Proof.Opt.Mem
import IxCC.Lir.Proof.Run

/-!
# Soundness of Certified Single-Pass LIR Destination-Passing TRMC (`IxCC.Lir.Proof.Opt.Trmc`)

Proves that `Lir.Opt.Trmc.trmcFuncInProgram` and `Lir.Opt.Trmc.trmcProgram`
preserve the exact clocked small-step semantics of `P` with zero clock overhead
(`PotentialForward` with `mult = 1`, `pot = 0` → `Sem.Sim Eq id`) under the
non-aliasing and writability invariant `HoleIsolated`:

1. **Patch-list memory algebra (`applyPatches`)**: 8-byte disjoint `write64`
   patches commute with arbitrary disjoint loads (`applyPatches_loadWord_disjoint`)
   and stores (`applyPatches_write_comm`, `applyPatches_write?_comm`), and
   preserve memory permissions.
2. **Environment monotonicity (`EnvBelow`, `EnvExtends`, `maxVRegFunc`)**:
   fresh DPS registers (`vHasHead`, `vHead`, `vHole`, `vRetVal`, `vCell`,
   `vNextHole`, `vRecParams`) lie strictly above `maxVRegFunc F` and never
   interfere with original virtual registers.
3. **Call-graph isolation (`noMutualRecursion_sound`)**: no helper `g ≠ fnId`
   called by `F` can transitively re-enter `fnId` during an active TRMC chain.
4. **Lock-step `PotentialForward` & `Sem.Sim Eq id`**: `trmcFunc_forward`,
   `trmcFunc_sim`, and `trmcProgram_sim`.
-/

set_option autoImplicit false

namespace IxCC.Lir.Opt.Trmc

open IxCC.Lir
open IxCC.Lir.Opt (BytesDisjoint mem_ext loadWord_write_disjoint write_write_comm PotentialForward sim_eq_comp sim_eq_refl)

/-! ## Section 1: Patch-list memory algebra (`applyPatches`) -/

/-- Apply a list of pending 8-byte `(address, value)` writes in order. -/
def applyPatches (mem : X86.Memory) : List (Word × Word) → X86.Memory
  | [] => mem
  | (a, v) :: ps => applyPatches (mem.write .w64 a v) ps

theorem applyPatches_writable (mem : X86.Memory) :
    ∀ ps : List (Word × Word), (applyPatches mem ps).writable = mem.writable
  | [] => rfl
  | (a, v) :: ps => by
      simp only [applyPatches, applyPatches_writable, X86.Memory.write, X86.Stream.writeLittle_writable]

theorem applyPatches_readable (mem : X86.Memory) :
    ∀ ps : List (Word × Word), (applyPatches mem ps).readable = mem.readable
  | [] => rfl
  | (a, v) :: ps => by
      simp only [applyPatches, applyPatches_readable, X86.Memory.write, X86.Stream.writeLittle_readable]

theorem applyPatches_loadWord_disjoint (mem : X86.Memory) :
    ∀ (ps : List (Word × Word)) {w : Width} {e : Ext} {a : Word},
      (∀ p ∈ ps, BytesDisjoint a w.bytes p.1 8) →
      loadWord (applyPatches mem ps) w e a = loadWord mem w e a
  | [], _, _, _, _ => rfl
  | (pa, pv) :: ps, w, e, a, hdisj => by
      simp only [applyPatches]
      rw [applyPatches_loadWord_disjoint (mem.write .w64 pa pv) ps (fun p hp => hdisj p (List.mem_cons_of_mem _ hp))]
      exact loadWord_write_disjoint mem (w2 := .w64) (hdisj (pa, pv) List.mem_cons_self)

theorem applyPatches_write_comm (mem : X86.Memory) :
    ∀ (ps : List (Word × Word)) {w : Width} {a v : Word},
      (∀ p ∈ ps, BytesDisjoint a w.bytes p.1 8) →
      (applyPatches mem ps).write w a v = applyPatches (mem.write w a v) ps
  | [], _, _, _, _ => rfl
  | (pa, pv) :: ps, w, a, v, hdisj => by
      simp only [applyPatches]
      rw [applyPatches_write_comm (mem.write .w64 pa pv) ps (fun p hp => hdisj p (List.mem_cons_of_mem _ hp))]
      rw [write_write_comm mem (w1 := .w64) (w2 := w) (hdisj (pa, pv) List.mem_cons_self).symm]

theorem applyPatches_write?_comm (mem : X86.Memory) (ps : List (Word × Word))
    {w : Width} {a v : Word} {mem' : X86.Memory}
    (hdisj : ∀ p ∈ ps, BytesDisjoint a w.bytes p.1 8)
    (hw : mem.write? w a v = .ok mem') :
    (applyPatches mem ps).write? w a v = .ok (applyPatches mem' ps) := by
  unfold X86.Memory.write? at hw ⊢
  rw [applyPatches_writable]
  by_cases ha : X86.Memory.rangeAllowed mem.writable a w.bytes = true
  · simp only [ha, ↓reduceIte, Except.ok.injEq] at hw ⊢
    subst hw
    exact applyPatches_write_comm mem ps hdisj
  · simp [ha] at hw

theorem applyPatches_write64?_ok (mem : X86.Memory) (ps : List (Word × Word))
    {a v : Word} (hw : X86.Memory.rangeAllowed mem.writable a 8 = true) :
    (applyPatches mem ps).write? .w64 a v = .ok ((applyPatches mem ps).write .w64 a v) := by
  unfold X86.Memory.write?
  rw [applyPatches_writable]
  change (if X86.Memory.rangeAllowed mem.writable a 8 = true then _ else _) = _
  simp only [hw, ↓reduceIte]

/-! ## Section 2: `EnvBelow`, `EnvExtends`, and `maxVRegFunc` bounds -/

/-- Every key bound in `ρ` is at most `bound`. -/
def EnvBelow (bound : Nat) (ρ : Env) : Prop :=
  ∀ (x : VReg) (v : Word), ρ[x]? = some v → x ≤ bound

/-- Every key bound in `ρ₁` has the exact same value in `ρ₂`. -/
def EnvExtends (ρ₁ ρ₂ : Env) : Prop :=
  ∀ (x : VReg) (v : Word), ρ₁[x]? = some v → ρ₂[x]? = some v

theorem envBelow_empty (bound : Nat) : EnvBelow bound {} := by
  intro x v h
  simp at h

theorem envBelow_insert {bound : Nat} {ρ : Env} {x : VReg} {v : Word}
    (hb : EnvBelow bound ρ) (hx : x ≤ bound) : EnvBelow bound (ρ.insert x v) := by
  intro y w hy
  by_cases hxy : x = y
  · subst hxy; exact hx
  · rw [Std.HashMap.getElem?_insert] at hy
    simp only [beq_iff_eq, hxy, ↓reduceIte] at hy
    exact hb y w hy

theorem envExtends_insert {ρ₁ ρ₂ : Env} {x : VReg} {v : Word}
    (hext : EnvExtends ρ₁ ρ₂) : EnvExtends (ρ₁.insert x v) (ρ₂.insert x v) := by
  intro y w hy
  by_cases hxy : x = y
  · subst hxy
    rw [Std.HashMap.getElem?_insert_self] at hy ⊢
    exact hy
  · rw [Std.HashMap.getElem?_insert] at hy ⊢
    simp only [beq_iff_eq, hxy, ↓reduceIte] at hy ⊢
    exact hext y w hy

theorem envExtends_insert_fresh {bound : Nat} {ρ₁ ρ₂ : Env} {x : VReg} {v : Word}
    (hb : EnvBelow bound ρ₁) (hext : EnvExtends ρ₁ ρ₂) (hgt : bound < x) :
    EnvExtends ρ₁ (ρ₂.insert x v) := by
  intro y w hy
  have hle : y ≤ bound := hb y w hy
  have hne : x ≠ y := Nat.ne_of_gt (Nat.lt_of_le_of_lt hle hgt)
  rw [Std.HashMap.getElem?_insert]
  simp only [beq_iff_eq, hne, ↓reduceIte]
  exact hext y w hy

theorem bindParams_below {bound : Nat} :
    ∀ {ρ ρ' : Env} {xs : List VReg} {vs : List Word},
      EnvBelow bound ρ → (∀ x ∈ xs, x ≤ bound) → bindParams ρ xs vs = some ρ' → EnvBelow bound ρ'
  | _, _, [], [], hb, _, hbp => by
      simp only [bindParams, Option.some.injEq] at hbp
      subst hbp; exact hb
  | _, _, [], _ :: _, _, _, hbp => by cases hbp
  | _, _, _ :: _, [], _, _, hbp => by cases hbp
  | ρ, ρ', x :: xs, v :: vs, hb, hxs, hbp => by
      simp only [bindParams] at hbp
      exact bindParams_below (envBelow_insert hb (hxs x List.mem_cons_self))
        (fun y hy => hxs y (List.mem_cons_of_mem _ hy)) hbp

theorem bindParams_mono :
    ∀ {ρ₁ ρ₂ ρ₁' : Env} {xs : List VReg} {vs : List Word},
      EnvExtends ρ₁ ρ₂ → bindParams ρ₁ xs vs = some ρ₁' →
      ∃ ρ₂', bindParams ρ₂ xs vs = some ρ₂' ∧ EnvExtends ρ₁' ρ₂' ∧
        (∀ y, y ∉ xs → ρ₂'[y]? = ρ₂[y]?)
  | _, ρ₂, _, [], [], hext, hbp => by
      simp only [bindParams, Option.some.injEq] at hbp
      subst hbp
      exact ⟨ρ₂, rfl, hext, fun _ _ => rfl⟩
  | _, _, _, [], _ :: _, _, hbp => by cases hbp
  | _, _, _, _ :: _, [], _, hbp => by cases hbp
  | ρ₁, ρ₂, ρ₁', x :: xs, v :: vs, hext, hbp => by
      simp only [bindParams] at hbp
      obtain ⟨ρ₂', hbp2, hext', hpres⟩ := bindParams_mono (envExtends_insert hext (x := x) (v := v)) hbp
      refine ⟨ρ₂', hbp2, hext', fun y hy => ?_⟩
      have hne : x ≠ y := fun h => hy (h ▸ List.mem_cons_self)
      have hnot : y ∉ xs := fun h => hy (List.mem_cons_of_mem _ h)
      rw [hpres y hnot, Std.HashMap.getElem?_insert]
      simp only [beq_iff_eq, hne, ↓reduceIte]

theorem bindParams_some_of_eq_len (ρ : Env) :
    ∀ (xs : List VReg) (vs : List Word), xs.length = vs.length →
      ∃ ρ', bindParams ρ xs vs = some ρ' ∧ (∀ y, y ∉ xs → ρ'[y]? = ρ[y]?)
  | [], [], _ => ⟨ρ, rfl, fun _ _ => rfl⟩
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, v :: vs, h => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      obtain ⟨ρ', hbp, hpres⟩ := bindParams_some_of_eq_len (ρ.insert x v) xs vs h
      refine ⟨ρ', hbp, fun y hy => ?_⟩
      have hne : x ≠ y := fun h' => hy (h' ▸ List.mem_cons_self)
      have hnot : y ∉ xs := fun h' => hy (List.mem_cons_of_mem _ h')
      rw [hpres y hnot, Std.HashMap.getElem?_insert]
      simp only [beq_iff_eq, hne, ↓reduceIte]

theorem bindParams_append :
    ∀ (ρ : Env) (xs ys : List VReg) (vs ws : List Word),
      xs.length = vs.length →
      bindParams ρ (xs ++ ys) (vs ++ ws) = (bindParams ρ xs vs >>= fun ρ' => bindParams ρ' ys ws)
  | ρ, [], ys, [], ws, _ => rfl
  | _, [], _, _ :: _, _, h => by simp at h
  | _, _ :: _, _, [], _, h => by simp at h
  | ρ, x :: xs, ys, v :: vs, ws, h => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.cons_append, bindParams]
      exact bindParams_append (ρ.insert x v) xs ys vs ws h

theorem bindParams_evalArgs_nodup :
    ∀ (ρ : Env) (xs : List VReg) (vs : List Word) (ρ' : Env),
      nodupNat xs = true → bindParams ρ xs vs = some ρ' → evalArgs ρ' (xs.map .v) = some vs
  | _, [], [], _, _, hbp => by
      simp only [bindParams, Option.some.injEq] at hbp
      rfl
  | _, [], _ :: _, _, _, hbp => by cases hbp
  | _, _ :: _, [], _, _, hbp => by cases hbp
  | ρ, x :: xs, v :: vs, ρ', hnd, hbp => by
      simp only [nodupNat, Bool.and_eq_true, Bool.not_eq_true'] at hnd
      have hnot : x ∉ xs := fun hm => by
        rw [List.contains_iff_mem.2 hm] at hnd
        cases hnd.1
      simp only [bindParams] at hbp
      have ih := bindParams_evalArgs_nodup (ρ.insert x v) xs vs ρ' hnd.2 hbp
      have hlen : xs.length = vs.length := by
        have aux : ∀ (r : Env) (a : List VReg) (b : List Word) (r' : Env),
            bindParams r a b = some r' → a.length = b.length := by
          intro r a
          induction a generalizing r with
          | nil => intro b r' h; cases b with | nil => rfl | cons _ _ => cases h
          | cons p ps ihp => intro b r' h; cases b with | nil => cases h | cons q qs => simp [ihp _ _ _ h]
        exact aux _ _ _ _ hbp
      obtain ⟨ρ'', hbp'', hpres⟩ := bindParams_some_of_eq_len (ρ.insert x v) xs vs hlen
      rw [hbp] at hbp''
      cases hbp''
      have hx : ρ'[x]? = some v := by
        rw [hpres x hnot, Std.HashMap.getElem?_insert_self]
      simp only [List.map_cons, evalArgs, List.mapM_cons, Arg.eval, hx, Option.bind_eq_bind, Option.bind_some]
      simp only [evalArgs] at ih
      rw [ih]
      rfl

theorem arg_eval_mono {ρ₁ ρ₂ : Env} {a : Arg} {v : Word}
    (hext : EnvExtends ρ₁ ρ₂) (ha : a.eval ρ₁ = some v) : a.eval ρ₂ = some v := by
  cases a with
  | v x => exact hext x v ha
  | imm w => exact ha

theorem evalArgs_mono {ρ₁ ρ₂ : Env} {as : List Arg} {vs : List Word}
    (hext : EnvExtends ρ₁ ρ₂) (ha : evalArgs ρ₁ as = some vs) : evalArgs ρ₂ as = some vs := by
  induction as generalizing vs with
  | nil => exact ha
  | cons a rest ih =>
      simp only [evalArgs, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at ha ⊢
      obtain ⟨v, hv, ws, hws, rfl⟩ := ha
      exact ⟨v, arg_eval_mono hext hv, ws, ih hws, rfl⟩

theorem evalArgs_append (ρ : Env) (as bs : List Arg) :
    evalArgs ρ (as ++ bs) = (do let vs ← evalArgs ρ as; let ws ← evalArgs ρ bs; pure (vs ++ ws)) := by
  induction as with
  | nil => simp [evalArgs]
  | cons a rest ih =>
      simp only [List.cons_append, evalArgs, List.mapM_cons, Option.bind_eq_bind]
      cases a.eval ρ with
      | none => rfl
      | some v =>
          simp only [Option.bind_some]
          simp only [evalArgs] at ih
          rw [ih]
          cases rest.mapM (Arg.eval ρ) with
          | none => rfl
          | some vs =>
              simp only [Option.bind_some]
              cases bs.mapM (Arg.eval ρ) with
              | none => rfl
              | some ws => rfl

theorem addr_eval_mono {ρ₁ ρ₂ : Env} {ctx : Word} {m : Addr} {a : Word}
    (hext : EnvExtends ρ₁ ρ₂) (hm : m.eval ρ₁ ctx = some a) : m.eval ρ₂ ctx = some a := by
  cases m with | mk base index disp =>
  unfold Addr.eval at hm ⊢
  cases base with
  | none =>
      cases index with
      | none => exact hm
      | some xs =>
          simp only [Option.bind_eq_bind, Option.bind_some, Option.map_eq_map, Option.bind_eq_some_iff,
            Option.map_eq_some_iff] at hm ⊢
          obtain ⟨i, ⟨val, hval, rfl⟩, hres⟩ := hm
          exact ⟨val * xs.2.word, ⟨val, hext xs.1 val hval, rfl⟩, hres⟩
  | some b =>
      cases b with
      | ctx =>
          cases index with
          | none => exact hm
          | some xs =>
              simp only [Option.bind_eq_bind, Option.bind_some, Option.map_eq_map, Option.bind_eq_some_iff,
                Option.map_eq_some_iff] at hm ⊢
              obtain ⟨i, ⟨val, hval, rfl⟩, hres⟩ := hm
              exact ⟨val * xs.2.word, ⟨val, hext xs.1 val hval, rfl⟩, hres⟩
      | v x =>
          cases index with
          | none =>
              simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at hm ⊢
              obtain ⟨bv, hbv, hres⟩ := hm
              exact ⟨bv, hext x bv hbv, hres⟩
          | some xs =>
              simp only [Option.bind_eq_bind, Option.map_eq_map, Option.bind_eq_some_iff,
                Option.map_eq_some_iff] at hm ⊢
              obtain ⟨bv, hbv, i, ⟨val, hval, rfl⟩, hres⟩ := hm
              exact ⟨bv, hext x bv hbv, val * xs.2.word, ⟨val, hext xs.1 val hval, rfl⟩, hres⟩

theorem limbOp_eval_mono {ρ₁ ρ₂ : Env} {op : LimbOp} {vv : Word × Word}
    (hext : EnvExtends ρ₁ ρ₂) (hop : op.eval ρ₁ = some vv) : op.eval ρ₂ = some vv := by
  cases op <;> unfold LimbOp.eval at hop ⊢ <;>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hop ⊢
  · obtain ⟨va, ha, vb, hb, hr⟩ := hop
    exact ⟨va, arg_eval_mono hext ha, vb, arg_eval_mono hext hb, hr⟩
  · obtain ⟨vhi, hhi, vlo, hlo, vd, hd, hr⟩ := hop
    exact ⟨vhi, arg_eval_mono hext hhi, vlo, arg_eval_mono hext hlo, vd, arg_eval_mono hext hd, hr⟩
  · obtain ⟨va, ha, vb, hb, vc, hc, hr⟩ := hop
    exact ⟨va, arg_eval_mono hext ha, vb, arg_eval_mono hext hb, vc, arg_eval_mono hext hc, hr⟩
  · obtain ⟨va, ha, vb, hb, vc, hc, hr⟩ := hop
    exact ⟨va, arg_eval_mono hext ha, vb, arg_eval_mono hext hb, vc, arg_eval_mono hext hc, hr⟩
  · obtain ⟨va, ha, vb, hb, vacc, hacc, vc, hc, hr⟩ := hop
    exact ⟨va, arg_eval_mono hext ha, vb, arg_eval_mono hext hb, vacc, arg_eval_mono hext hacc,
      vc, arg_eval_mono hext hc, hr⟩

theorem rhs_eval_mono_patches {ρ₁ ρ₂ : Env} {mem : X86.Memory} {ctx : Word} {ps : List (Word × Word)}
    {r : Rhs} {v : Word} (hext : EnvExtends ρ₁ ρ₂)
    (hdisj : ∀ w e m a, r = .load w e m → m.eval ρ₁ ctx = some a → ∀ p ∈ ps, BytesDisjoint a w.bytes p.1 8)
    (hr : r.eval ρ₁ mem ctx = some v) :
    r.eval ρ₂ (applyPatches mem ps) ctx = some v := by
  cases r with
  | arg a => exact arg_eval_mono hext hr
  | bin o w a b =>
      unfold Rhs.eval at hr ⊢
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hr ⊢
      obtain ⟨va, ha, vb, hb, hres⟩ := hr
      exact ⟨va, arg_eval_mono hext ha, vb, arg_eval_mono hext hb, hres⟩
  | load w e m =>
      unfold Rhs.eval at hr ⊢
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hr ⊢
      obtain ⟨a, ha, hld⟩ := hr
      refine ⟨a, addr_eval_mono hext ha, ?_⟩
      rw [applyPatches_loadWord_disjoint mem ps (hdisj w e m a rfl ha)]
      exact hld
  | addr m => exact addr_eval_mono hext hr
  | select c w a b t f =>
      unfold Rhs.eval at hr ⊢
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hr ⊢
      obtain ⟨va, ha, vb, hb, vt, ht, vf, hf, hres⟩ := hr
      exact ⟨va, arg_eval_mono hext ha, vb, arg_eval_mono hext hb,
        vt, arg_eval_mono hext ht, vf, arg_eval_mono hext hf, hres⟩
  | test c w a b =>
      unfold Rhs.eval at hr ⊢
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hr ⊢
      obtain ⟨va, ha, vb, hb, hres⟩ := hr
      exact ⟨va, arg_eval_mono hext ha, vb, arg_eval_mono hext hb, hres⟩
  | bsr64 a =>
      unfold Rhs.eval at hr ⊢
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hr ⊢
      obtain ⟨va, ha, hres⟩ := hr
      exact ⟨va, arg_eval_mono hext ha, hres⟩

theorem stmt_exec_mono_patches {ρ₁ ρ₂ ρ₁' : Env} {mem mem' : X86.Memory} {ctx : Word}
    {ps : List (Word × Word)} {s : Stmt}
    (hext : EnvExtends ρ₁ ρ₂)
    (hload : ∀ x w e m a, s = .assign x (.load w e m) → m.eval ρ₁ ctx = some a →
      ∀ p ∈ ps, BytesDisjoint a w.bytes p.1 8)
    (hstore : ∀ w m arg a, s = .store w m arg → m.eval ρ₁ ctx = some a →
      ∀ p ∈ ps, BytesDisjoint a w.bytes p.1 8)
    (hex : s.exec ρ₁ mem ctx = some (ρ₁', mem')) :
    ∃ ρ₂', s.exec ρ₂ (applyPatches mem ps) ctx = some (ρ₂', applyPatches mem' ps) ∧
      EnvExtends ρ₁' ρ₂' ∧ (∀ y, y ∉ s.defs → ρ₂'[y]? = ρ₂[y]?) := by
  cases s with
  | assign x r =>
      unfold Stmt.exec at hex ⊢
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hex ⊢
      obtain ⟨v, hv, rfl, rfl⟩ := hex
      have hv' := rhs_eval_mono_patches hext (fun w e m a hrm ha => hload x w e m a (hrm ▸ rfl) ha) hv
      refine ⟨ρ₂.insert x v, ⟨v, hv', rfl, rfl⟩, envExtends_insert hext, fun y hy => ?_⟩
      have hne : x ≠ y := fun h => hy (by simp [Stmt.defs, h])
      rw [Std.HashMap.getElem?_insert]
      simp only [beq_iff_eq, hne, ↓reduceIte]
  | limb r1 r2 op =>
      unfold Stmt.exec at hex ⊢
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hex ⊢
      obtain ⟨⟨v1, v2⟩, hop, rfl, rfl⟩ := hex
      have hop' := limbOp_eval_mono hext hop
      refine ⟨(ρ₂.insert r1 v1).insert r2 v2, ⟨(v1, v2), hop', rfl, rfl⟩,
        envExtends_insert (envExtends_insert hext), fun y hy => ?_⟩
      have hne1 : r1 ≠ y := fun h => hy (by simp [Stmt.defs, h])
      have hne2 : r2 ≠ y := fun h => hy (by simp [Stmt.defs, h])
      rw [Std.HashMap.getElem?_insert, Std.HashMap.getElem?_insert]
      simp only [beq_iff_eq, hne1, hne2, ↓reduceIte]
  | store w m a =>
      unfold Stmt.exec at hex ⊢
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hex ⊢
      obtain ⟨addr, haddr, v, hv, hw⟩ := hex
      cases hwr : mem.write? w addr v with
      | error _ => rw [hwr] at hw; cases hw
      | ok mem'' =>
          rw [hwr] at hw
          simp only [Option.some.injEq, Prod.mk.injEq] at hw
          obtain ⟨rfl, rfl⟩ := hw
          have hwr' := applyPatches_write?_comm mem ps (hstore w m a addr rfl haddr) hwr
          refine ⟨ρ₂, ⟨addr, addr_eval_mono hext haddr, v, arg_eval_mono hext hv, ?_⟩, hext, fun _ _ => rfl⟩
          rw [hwr']
  | call _ _ _ => cases hex

/-! ## `maxVRegFunc` upper-bound lemmas -/

private theorem le_maxList {l : List Nat} {x : Nat} (hx : x ∈ l) : x ≤ maxList l := by
  induction l with
  | nil => cases hx
  | cons a as ih =>
      simp only [maxList]
      rcases List.mem_cons.1 hx with rfl | hx
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih hx) (Nat.le_max_right _ _)

private theorem le_foldl_max {α : Type} (f : α → Nat) :
    ∀ (l : List α) (init : Nat),
      init ≤ l.foldl (fun acc a => max acc (f a)) init ∧
      ∀ a ∈ l, f a ≤ l.foldl (fun acc a => max acc (f a)) init
  | [], init => ⟨Nat.le_refl _, fun _ h => by cases h⟩
  | x :: xs, init => by
      simp only [List.foldl_cons]
      obtain ⟨hle, hmem⟩ := le_foldl_max f xs (max init (f x))
      refine ⟨Nat.le_trans (Nat.le_max_left _ _) hle, fun a ha => ?_⟩
      rcases List.mem_cons.1 ha with rfl | ha
      · exact Nat.le_trans (Nat.le_max_right _ _) hle
      · exact hmem a ha

theorem param_le_maxVReg {F : Func} {x : VReg} (hx : x ∈ F.params) : x ≤ maxVRegFunc F :=
  Nat.le_trans (le_maxList hx) (Nat.le_max_left _ _)

theorem block_le_maxVReg {F : Func} {l : Nat} {B : Block} (hB : F.blocks[l]? = some B) :
    maxVRegBlock B ≤ maxVRegFunc F := by
  have hmem : B ∈ F.blocks.toList := by
    have hlt := (Array.getElem?_eq_some_iff.1 hB).1
    have heq := (Array.getElem?_eq_some_iff.1 hB).2
    rw [← heq]
    exact Array.getElem_mem_toList hlt
  have hfold := (le_foldl_max maxVRegBlock F.blocks.toList 0).2 B hmem
  rw [Array.foldl_toList] at hfold
  exact Nat.le_trans hfold (Nat.le_max_right _ _)

theorem blockParam_le_maxVReg {F : Func} {l : Nat} {B : Block} {x : VReg}
    (hB : F.blocks[l]? = some B) (hx : x ∈ B.params) : x ≤ maxVRegFunc F := by
  have h1 : x ≤ maxList B.params := le_maxList hx
  have h2 : maxList B.params ≤ maxVRegBlock B :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  exact Nat.le_trans (Nat.le_trans h1 h2) (block_le_maxVReg hB)

theorem stmtDef_le_maxVReg {F : Func} {l pos : Nat} {B : Block} {x : VReg}
    (hB : F.blocks[l]? = some B) (hpos : pos < B.body.size) (hx : x ∈ B.body[pos].defs) :
    x ≤ maxVRegFunc F := by
  have hmem : B.body[pos] ∈ B.body.toList := Array.getElem_mem_toList hpos
  have h1 : x ≤ maxVRegStmt B.body[pos] := Nat.le_trans (le_maxList hx) (Nat.le_max_right _ _)
  have h2 := (le_foldl_max maxVRegStmt B.body.toList 0).2 B.body[pos] hmem
  rw [Array.foldl_toList] at h2
  have h3 : B.body.foldl (fun acc s => max acc (maxVRegStmt s)) 0 ≤ maxVRegBlock B :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
  exact Nat.le_trans (Nat.le_trans (Nat.le_trans h1 h2) h3) (block_le_maxVReg hB)

theorem termDef_le_maxVReg {F : Func} {l : Nat} {B : Block} {x : VReg}
    (hB : F.blocks[l]? = some B) (hx : x ∈ B.term.defs) : x ≤ maxVRegFunc F := by
  have h1 : x ≤ maxVRegTerm B.term :=
    Nat.le_trans (Nat.le_trans (le_maxList hx) (Nat.le_max_right _ _)) (Nat.le_max_left _ _)
  have h2 : maxVRegTerm B.term ≤ maxVRegBlock B := Nat.le_max_right _ _
  exact Nat.le_trans (Nat.le_trans h1 h2) (block_le_maxVReg hB)

theorem nodupNat_recParams (base n : Nat) :
    nodupNat ((List.range n).map (base + ·)) = true := by
  have aux : ∀ (k b : Nat), nodupNat ((List.range k).map (b + ·)) = true := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
        intro b
        have hmap : (List.range (k + 1)).map (b + ·) = b :: (List.range k).map ((b + 1) + ·) := by
          rw [List.range_succ_eq_map, List.map_cons, List.map_map]
          congr 1
          apply List.map_congr_left
          intro i _
          simp only [Function.comp]
          omega
        rw [hmap]
        simp only [nodupNat, Bool.and_eq_true, Bool.not_eq_true']
        refine ⟨?_, ih (b + 1)⟩
        cases hc : ((List.range k).map ((b + 1) + ·)).contains b with
        | false => rfl
        | true =>
            have hmem := List.contains_iff_mem.1 hc
            rw [List.mem_map] at hmem
            obtain ⟨i, _, hi⟩ := hmem
            omega
  exact aux n base

/-! ## Section 3: Call-graph isolation (`noMutualRecursion_sound`) -/

private theorem treeSet_size_le_of_lt :
    ∀ (N : Nat) (s : NatSet), (∀ x, s.contains x = true → x < N) → s.size ≤ N
  | 0, s, hlt => by
      cases hl : s.toList with
      | nil =>
          have hs := Std.TreeSet.length_toList (t := s)
          rw [hl] at hs
          simp only [List.length_nil] at hs
          omega
      | cons x xs =>
          have hmem : x ∈ s.toList := by rw [hl]; exact List.mem_cons_self
          have hcont : s.contains x = true := Std.TreeSet.mem_iff_contains.1 (Std.TreeSet.mem_toList.1 hmem)
          have := hlt x hcont
          omega
  | N + 1, s, hlt => by
      have hsub : ∀ x, (s.erase N).contains x = true → x < N := by
        intro x hx
        simp only [Std.TreeSet.contains_erase, Bool.and_eq_true, bne_iff_ne] at hx
        have hlt' := hlt x hx.2
        have hne : x ≠ N := by
          intro heq; subst heq; simp at hx
        omega
      have ih := treeSet_size_le_of_lt N (s.erase N) hsub
      have hsz := Std.TreeSet.size_erase (t := s) (k := N)
      split at hsz <;> omega

private theorem bfsReach_fold_inv (P : Program) :
    ∀ (frontier : List FunId) (seen : NatSet) (acc : List FunId),
      (∀ f, seen.contains f = true → f < P.funcs.size) →
      (∀ f ∈ acc, seen.contains f = true) →
      let r := frontier.foldl (init := (seen, acc)) fun (s, acc) f =>
        if f < P.funcs.size && !s.contains f then (s.insert f, f :: acc) else (s, acc)
      (∀ f, seen.contains f = true → r.1.contains f = true) ∧
      (∀ f, r.1.contains f = true → f < P.funcs.size) ∧
      (∀ f ∈ frontier, f < P.funcs.size → r.1.contains f = true) ∧
      (∀ f, r.1.contains f = true → seen.contains f = true ∨ f ∈ r.2) ∧
      (∀ f ∈ acc, f ∈ r.2) ∧
      seen.size ≤ r.1.size ∧
      ((∀ f ∈ frontier, f < P.funcs.size → seen.contains f = true) ∨ seen.size < r.1.size)
  | [], seen, acc, hlt, _ => by
      dsimp only
      refine ⟨fun _ h => h, hlt, (fun _ h _ => by cases h), fun _ h => .inl h, fun _ h => h, Nat.le_refl _,
        .inl (fun _ h _ => by cases h)⟩
  | x :: xs, seen, acc, hlt, hacc => by
      simp only [List.foldl_cons]
      by_cases hx : x < P.funcs.size ∧ seen.contains x = false
      · have hcond : (x < P.funcs.size && !seen.contains x) = true := by simp [hx.1, hx.2]
        simp only [hcond, ↓reduceIte]
        have hlt' : ∀ f, (seen.insert x).contains f = true → f < P.funcs.size := by
          intro f hf
          rw [Std.TreeSet.contains_insert] at hf
          simp only [Bool.or_eq_true, beq_iff_eq, Nat.compare_eq_eq] at hf
          rcases hf with rfl | hf
          · exact hx.1
          · exact hlt f hf
        have hacc' : ∀ f ∈ x :: acc, (seen.insert x).contains f = true := by
          intro f hf
          rw [Std.TreeSet.contains_insert]
          simp only [Bool.or_eq_true, beq_iff_eq, Nat.compare_eq_eq]
          rcases List.mem_cons.1 hf with rfl | hf
          · exact .inl rfl
          · exact .inr (hacc f hf)
        have hsz : (seen.insert x).size = seen.size + 1 := by
          have := Std.TreeSet.size_insert (t := seen) (k := x)
          rw [hx.2] at this
          simpa using this
        obtain ⟨hmono, hltR, hfrontR, hnewR, haccR, hleR, _⟩ :=
          bfsReach_fold_inv P xs (seen.insert x) (x :: acc) hlt' hacc'
        refine ⟨?_, hltR, ?_, ?_, ?_,
          Nat.le_trans (Nat.le_of_lt (by omega)) hleR,
          .inr (Nat.lt_of_lt_of_le (by omega) hleR)⟩
        · intro f hf
          exact hmono f (by rw [Std.TreeSet.contains_insert]; simp [hf])
        · intro f hf hflt
          rcases List.mem_cons.1 hf with rfl | hf
          · exact hmono f (by rw [Std.TreeSet.contains_insert]; simp)
          · exact hfrontR f hf hflt
        · intro f hf
          rcases hnewR f hf with hins | hmem
          · rw [Std.TreeSet.contains_insert] at hins
            simp only [Bool.or_eq_true, beq_iff_eq, Nat.compare_eq_eq] at hins
            rcases hins with rfl | hseen
            · exact .inr (haccR x List.mem_cons_self)
            · exact .inl hseen
          · exact .inr hmem
        · intro f hf
          exact haccR f (List.mem_cons_of_mem _ hf)
      · have hcond : (x < P.funcs.size && !seen.contains x) = false := by
          by_cases h1 : x < P.funcs.size
          · have h2 : seen.contains x = true := by
              cases hc : seen.contains x
              · exact absurd ⟨h1, hc⟩ hx
              · rfl
            simp [h1, h2]
          · simp [h1]
        simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hmono, hltR, hfrontR, hnewR, haccR, hleR, hprog⟩ :=
          bfsReach_fold_inv P xs seen acc hlt hacc
        have hxIn : x < P.funcs.size → seen.contains x = true := by
          intro h1
          cases hc : seen.contains x
          · exact absurd ⟨h1, hc⟩ hx
          · rfl
        refine ⟨hmono, hltR, ?_, hnewR, haccR, hleR, ?_⟩
        · intro f hf hflt
          rcases List.mem_cons.1 hf with rfl | hf
          · exact hmono f (hxIn hflt)
          · exact hfrontR f hf hflt
        · rcases hprog with hall | hgt
          · left
            intro f hf hflt
            rcases List.mem_cons.1 hf with rfl | hf
            · exact hxIn hflt
            · exact hall f hf hflt
          · exact .inr hgt

private theorem bfsReach_inv (P : Program) :
    ∀ (fuel : Nat) (seen : NatSet) (frontier : List FunId),
      (∀ f, seen.contains f = true → f < P.funcs.size) →
      (∀ f, seen.contains f = true → ∀ c ∈ calleesOf P f, c < P.funcs.size → seen.contains c = true ∨ c ∈ frontier) →
      P.funcs.size + 1 ≤ seen.size + fuel →
      let res := bfsReach P fuel seen frontier
      (∀ f, seen.contains f = true → res.contains f = true) ∧
      (∀ f ∈ frontier, f < P.funcs.size → res.contains f = true) ∧
      (∀ f, res.contains f = true → f < P.funcs.size) ∧
      (∀ f, res.contains f = true → ∀ c ∈ calleesOf P f, c < P.funcs.size → res.contains c = true)
  | 0, seen, _, hlt, _, hfuel => by
      have hle := treeSet_size_le_of_lt P.funcs.size seen hlt
      omega
  | fuel + 1, seen, [], hlt, hcl, _ => by
      unfold bfsReach
      refine ⟨fun _ h => h, (fun _ h _ => by cases h), hlt, ?_⟩
      intro f hf c hc hclt
      rcases hcl f hf c hc hclt with h | h
      · exact h
      · cases h
  | fuel + 1, seen, x :: xs, hlt, hcl, hfuel => by
      unfold bfsReach
      dsimp only
      obtain ⟨hmono, hlt', hfront', hnew', _, _, hprog⟩ :=
        bfsReach_fold_inv P (x :: xs) seen [] hlt (fun _ h => by cases h)
      let r := (x :: xs).foldl (init := (seen, ([] : List FunId))) fun (s, acc) f =>
        if f < P.funcs.size && !s.contains f then (s.insert f, f :: acc) else (s, acc)
      have hcl' : ∀ f, r.1.contains f = true → ∀ c ∈ calleesOf P f, c < P.funcs.size →
          r.1.contains c = true ∨ c ∈ r.2.reverse.flatMap (calleesOf P) := by
        intro f hf c hc hclt
        rcases hnew' f hf with hseen | hfresh
        · rcases hcl f hseen c hc hclt with hcseen | hcfront
          · exact .inl (hmono c hcseen)
          · exact .inl (hfront' c hcfront hclt)
        · right
          rw [List.mem_flatMap]
          exact ⟨f, List.mem_reverse.2 hfresh, hc⟩
      rcases hprog with hall | hgt
      · have hr2 : r.2 = [] := by
          have hfoldNil : ∀ (l : List FunId) (s : NatSet),
              (∀ f ∈ l, f < P.funcs.size → s.contains f = true) →
              l.foldl (init := (s, ([] : List FunId))) (fun (s, acc) f =>
                if f < P.funcs.size && !s.contains f then (s.insert f, f :: acc) else (s, acc)) = (s, []) := by
            intro l
            induction l with
            | nil => intro s _; rfl
            | cons a as ih =>
                intro s hl
                simp only [List.foldl_cons]
                have hcond : (a < P.funcs.size && !s.contains a) = false := by
                  by_cases h1 : a < P.funcs.size
                  · simp [h1, hl a List.mem_cons_self h1]
                  · simp [h1]
                simp only [hcond, Bool.false_eq_true, ↓reduceIte]
                exact ih s (fun f hf => hl f (List.mem_cons_of_mem _ hf))
          exact congrArg Prod.snd (hfoldNil (x :: xs) seen hall)
        change (let res := bfsReach P fuel r.1 (r.2.reverse.flatMap (calleesOf P)); _)
        rw [hr2]
        simp only [List.reverse_nil, List.flatMap_nil]
        have hbfsNil : bfsReach P fuel r.1 [] = r.1 := by cases fuel <;> rfl
        rw [hbfsNil]
        refine ⟨hmono, hfront', hlt', ?_⟩
        intro f hf c hc hclt
        rcases hcl' f hf c hc hclt with h | h
        · exact h
        · rw [hr2] at h; simp at h
      · have hgt' : seen.size < r.1.size := hgt
        have hfuel' : P.funcs.size + 1 ≤ r.1.size + fuel := by omega
        obtain ⟨hmono2, _, hlt2, hcl2⟩ := bfsReach_inv P fuel r.1 (r.2.reverse.flatMap (calleesOf P)) hlt' hcl' hfuel'
        exact ⟨fun f hf => hmono2 f (hmono f hf), fun f hf hflt => hmono2 f (hfront' f hf hflt), hlt2, hcl2⟩

/-- The set of helpers reachable from `fnId` via non-self calls/tail-calls. -/
def helperSet (P : Program) (fnId : FunId) : NatSet :=
  bfsReach P (P.funcs.size + 1) {} ((calleesOf P fnId).filter (· != fnId))

theorem noMutualRecursion_sound {P : Program} {fnId : FunId}
    (h : noMutualRecursion P fnId = true) :
    (helperSet P fnId).contains fnId = false ∧
    (∀ g ∈ calleesOf P fnId, g ≠ fnId → g < P.funcs.size → (helperSet P fnId).contains g = true) ∧
    (∀ g, (helperSet P fnId).contains g = true → ∀ c ∈ calleesOf P g, c < P.funcs.size →
      (helperSet P fnId).contains c = true) := by
  have hnot : (helperSet P fnId).contains fnId = false := by
    unfold noMutualRecursion at h
    unfold helperSet
    simpa [Bool.not_eq_true'] using h
  have ⟨_, hfront, _, hcl⟩ := bfsReach_inv P (P.funcs.size + 1) {} ((calleesOf P fnId).filter (· != fnId))
    (fun _ hx => by simp at hx) (fun _ hx => by simp at hx) (by simp)
  refine ⟨hnot, fun g hg hne hlt => ?_, hcl⟩
  apply hfront g _ hlt
  rw [List.mem_filter]
  exact ⟨hg, bne_iff_ne.2 hne⟩

theorem helperSet_ne_self {P : Program} {fnId g : FunId}
    (h : noMutualRecursion P fnId = true) (hg : (helperSet P fnId).contains g = true) : g ≠ fnId := by
  intro heq
  subst heq
  rw [(noMutualRecursion_sound h).1] at hg
  cases hg

/-! ## Section 4: `rewriteTrmcFunc` block-lookup lemmas -/

/-- Shorthand for the extra-block base label of original block `l` in `rewriteTrmcFunc fnId F`. -/
def extraBaseOf (fnId : FunId) (F : Func) (l : Nat) : Nat :=
  2 + F.blocks.size + offsetIdx (extraBlocksOf fnId F.params.length (allocFresh F)) 0 F.blocks.toList l

theorem rewriteMainBlocks_length (fnId : FunId) (paramArity : Nat) (fr : FreshRegs) :
    ∀ (idx nextExtra : Nat) (xs : List Block),
      (rewriteMainBlocks fnId paramArity fr idx nextExtra xs).length = xs.length
  | _, _, [] => rfl
  | idx, nextExtra, b :: rest => by
      simp only [rewriteMainBlocks, List.length_cons,
        rewriteMainBlocks_length fnId paramArity fr (idx + 1) _ rest]

theorem getElem?_rewriteMainBlocks (fnId : FunId) (paramArity : Nat) (fr : FreshRegs) :
    ∀ (idx nextExtra : Nat) (xs : List Block) (k : Nat) (B : Block),
      xs[k]? = some B →
      (rewriteMainBlocks fnId paramArity fr idx nextExtra xs)[k]? =
        some (rewriteBlockAt fnId paramArity fr (idx + k)
          (nextExtra + offsetIdx (extraBlocksOf fnId paramArity fr) idx xs k) B)
  | _, _, [], _, _, h => by cases h
  | idx, nextExtra, x :: rest, 0, B, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [rewriteMainBlocks, List.getElem?_cons_zero, offsetIdx, Nat.add_zero]
  | idx, nextExtra, x :: rest, k + 1, B, h => by
      simp only [List.getElem?_cons_succ] at h
      simp only [rewriteMainBlocks, List.getElem?_cons_succ, offsetIdx]
      have ih := getElem?_rewriteMainBlocks fnId paramArity fr (idx + 1)
        (nextExtra + (extraBlocksOf fnId paramArity fr idx x).length) rest k B h
      have h1 : idx + 1 + k = idx + (k + 1) := by omega
      have h2 : nextExtra + (extraBlocksOf fnId paramArity fr idx x).length +
          offsetIdx (extraBlocksOf fnId paramArity fr) (idx + 1) rest k =
          nextExtra + ((extraBlocksOf fnId paramArity fr idx x).length +
          offsetIdx (extraBlocksOf fnId paramArity fr) (idx + 1) rest k) := by omega
      rw [h1, h2] at ih
      exact ih

theorem getElem?_flatMapIdx {α β : Type} (f : Nat → α → List β) :
    ∀ (idx : Nat) (xs : List α) (k : Nat) (a : α) (j : Nat),
      xs[k]? = some a → j < (f (idx + k) a).length →
      (flatMapIdx f idx xs)[offsetIdx f idx xs k + j]? = (f (idx + k) a)[j]?
  | _, [], _, _, _, h, _ => by cases h
  | idx, x :: rest, 0, a, j, h, hj => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [flatMapIdx, offsetIdx, Nat.add_zero, Nat.zero_add] at hj ⊢
      exact List.getElem?_append_left hj
  | idx, x :: rest, k + 1, a, j, h, hj => by
      simp only [List.getElem?_cons_succ] at h
      simp only [flatMapIdx, offsetIdx, Nat.add_assoc]
      rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      have hEq : idx + 1 + k = idx + (k + 1) := by omega
      rw [← hEq] at hj ⊢
      exact getElem?_flatMapIdx f (idx + 1) rest k a j h hj

theorem rewriteTrmcFunc_block0 (fnId : FunId) (F : Func) :
    let fr := allocFresh F
    (rewriteTrmcFunc fnId F).blocks[0]? =
      some { params := [], body := #[], term := .jump ⟨1, fr.entryParams.map .v ++ [.imm 0, .imm 0, .imm 0]⟩ } := by
  rfl

theorem rewriteTrmcFunc_block1 (fnId : FunId) (F : Func) :
    let fr := allocFresh F
    (rewriteTrmcFunc fnId F).blocks[1]? =
      some { params := F.params ++ [fr.hasHead, fr.head, fr.hole], body := #[], term := .jump ⟨2, []⟩ } := by
  rfl

theorem rewriteTrmcFunc_block_shift (fnId : FunId) (F : Func) {l : Nat} {B : Block}
    (hB : F.blocks[l]? = some B) :
    (rewriteTrmcFunc fnId F).blocks[l + 2]? =
      some (rewriteBlockAt fnId F.params.length (allocFresh F) l (extraBaseOf fnId F l) B) := by
  have hlt : l < F.blocks.size := (Array.getElem?_eq_some_iff.1 hB).1
  have hBl : F.blocks.toList[l]? = some B := by rwa [Array.getElem?_toList]
  have hlen : (rewriteMainBlocks fnId F.params.length (allocFresh F) 0 (2 + F.blocks.size) F.blocks.toList).length = F.blocks.size := by
    rw [rewriteMainBlocks_length, Array.length_toList]
  unfold rewriteTrmcFunc
  dsimp only
  rw [List.getElem?_toArray, List.append_assoc, List.cons_append, List.cons_append, List.nil_append,
    List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_append_left (by omega)]
  simpa [extraBaseOf] using
    getElem?_rewriteMainBlocks fnId F.params.length (allocFresh F) 0 (2 + F.blocks.size) F.blocks.toList l B hBl

theorem rewriteTrmcFunc_extra (fnId : FunId) (F : Func) {l j : Nat} {B : Block}
    (hB : F.blocks[l]? = some B)
    (hj : j < (extraBlocksOf fnId F.params.length (allocFresh F) l B).length) :
    (rewriteTrmcFunc fnId F).blocks[extraBaseOf fnId F l + j]? =
      (extraBlocksOf fnId F.params.length (allocFresh F) l B)[j]? := by
  have hBl : F.blocks.toList[l]? = some B := by rwa [Array.getElem?_toList]
  have hlen : (rewriteMainBlocks fnId F.params.length (allocFresh F) 0 (2 + F.blocks.size) F.blocks.toList).length = F.blocks.size := by
    rw [rewriteMainBlocks_length, Array.length_toList]
  let off := offsetIdx (extraBlocksOf fnId F.params.length (allocFresh F)) 0 F.blocks.toList l
  have hidx : extraBaseOf fnId F l + j = (F.blocks.size + (off + j)) + 2 := by
    simp only [extraBaseOf, off]; omega
  rw [hidx]
  unfold rewriteTrmcFunc
  dsimp only
  rw [List.getElem?_toArray, List.append_assoc, List.cons_append, List.cons_append, List.nil_append,
    List.getElem?_cons_succ, List.getElem?_cons_succ,
    List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left]
  simpa [off] using
    getElem?_flatMapIdx (extraBlocksOf fnId F.params.length (allocFresh F)) 0 F.blocks.toList l B j hBl (by simpa using hj)

theorem rewriteTrmcFunc_trmc_first (fnId : FunId) (F : Func) {l : Nat} {B : Block} {site : TrmcSite}
    (hB : F.blocks[l]? = some B) (hm : matchTrmcBlock fnId F.params.length B = some site) :
    let fr := allocFresh F
    (rewriteTrmcFunc fnId F).blocks[extraBaseOf fnId F l]? =
      some { params := [], body := #[],
             term := .jump ⟨1, site.recArgs ++ [.imm 1, .v site.cellReg, .v (fr.nextHoleBase + l)]⟩,
             cold := B.cold } := by
  have h := rewriteTrmcFunc_extra fnId F (j := 0) hB (by simp [extraBlocksOf, hm])
  simpa [extraBlocksOf, hm] using h

theorem rewriteTrmcFunc_trmc_link (fnId : FunId) (F : Func) {l : Nat} {B : Block} {site : TrmcSite}
    (hB : F.blocks[l]? = some B) (hm : matchTrmcBlock fnId F.params.length B = some site) :
    let fr := allocFresh F
    (rewriteTrmcFunc fnId F).blocks[extraBaseOf fnId F l + 1]? =
      some { params := [],
             body := #[Stmt.store .w64 { base := some (.v fr.hole), index := none, disp := 0 } (.v site.cellReg)],
             term := .jump ⟨1, site.recArgs ++ [.imm 1, .v fr.head, .v (fr.nextHoleBase + l)]⟩,
             cold := B.cold } := by
  have h := rewriteTrmcFunc_extra fnId F (j := 1) hB (by simp [extraBlocksOf, hm])
  simpa [extraBlocksOf, hm] using h

theorem rewriteTrmcFunc_ret_direct (fnId : FunId) (F : Func) {l : Nat} {B : Block} {arg : Arg}
    (hB : F.blocks[l]? = some B) (hm : matchTrmcBlock fnId F.params.length B = none) (ht : B.term = .ret [arg]) :
    (rewriteTrmcFunc fnId F).blocks[extraBaseOf fnId F l]? =
      some { params := [], body := #[], term := .ret [arg], cold := B.cold } := by
  have h := rewriteTrmcFunc_extra fnId F (j := 0) hB (by simp [extraBlocksOf, hm, ht])
  simpa [extraBlocksOf, hm, ht] using h

theorem rewriteTrmcFunc_ret_patch (fnId : FunId) (F : Func) {l : Nat} {B : Block} {arg : Arg}
    (hB : F.blocks[l]? = some B) (hm : matchTrmcBlock fnId F.params.length B = none) (ht : B.term = .ret [arg]) :
    let fr := allocFresh F
    (rewriteTrmcFunc fnId F).blocks[extraBaseOf fnId F l + 1]? =
      some { params := [],
             body := #[Stmt.store .w64 { base := some (.v fr.hole), index := none, disp := 0 } arg],
             term := .ret [.v fr.head],
             cold := B.cold } := by
  have h := rewriteTrmcFunc_extra fnId F (j := 1) hB (by simp [extraBlocksOf, hm, ht])
  simpa [extraBlocksOf, hm, ht] using h

/-! ## Section 5: Pending TRMC holes & `HoleIsolated` -/

/-- Pending TRMC hole addresses for all suspended TRMC frames of `fnId` on `stk`. -/
def pendingHoles (P : Program) (fnId : FunId) : List Frame → List Word
  | [] => []
  | fr :: rest =>
      match P.funcs[fnId]? with
      | some F =>
          if fr.fn == fnId then
            match F.blocks[fr.label]? with
            | some B =>
                match matchTrmcBlock fnId F.params.length B with
                | some site =>
                    if fr.pos == site.prefixLen + 1 && fr.dsts == [site.retReg] then
                      match fr.env[site.cellReg]? with
                      | some cellVal => (cellVal + dispWord site.fieldOff) :: pendingHoles P fnId rest
                      | none => pendingHoles P fnId rest
                    else pendingHoles P fnId rest
                | none => pendingHoles P fnId rest
            | none => pendingHoles P fnId rest
          else pendingHoles P fnId rest
      | none => []

/-- Single-step non-aliasing and writability safety obligation at source state `s`
relative to active pending TRMC holes `holes`:
1. Every memory load or store executed while `holes` are pending is 8-byte disjoint
   from every address in `holes`.
2. Every TRMC self-call site has its cell pointer defined, its target hole 8-byte
   writable, and its target hole 8-byte disjoint from all earlier holes in `holes`. -/
def HoleStepSafe (P : Program) (fnId : FunId) (holes : List Word) (s : State) : Prop :=
  match s.stack with
  | [] => True
  | fr :: _ =>
      match P.funcs[fr.fn]? with
      | none => True
      | some F_cur =>
          match F_cur.blocks[fr.label]? with
          | none => True
          | some B =>
              if hpos : fr.pos < B.body.size then
                (∀ x w e m a, B.body[fr.pos] = .assign x (.load w e m) →
                  m.eval fr.env s.ctx = some a → ∀ h ∈ holes, BytesDisjoint a w.bytes h 8) ∧
                (∀ w m arg a, B.body[fr.pos] = .store w m arg →
                  m.eval fr.env s.ctx = some a → ∀ h ∈ holes, BytesDisjoint a w.bytes h 8) ∧
                (∀ site, fr.fn = fnId → matchTrmcBlock fnId F_cur.params.length B = some site →
                  fr.pos = site.prefixLen →
                  ∃ cellVal, fr.env[site.cellReg]? = some cellVal ∧
                    X86.Memory.rangeAllowed s.mem.writable (cellVal + dispWord site.fieldOff) 8 = true ∧
                    (∀ h ∈ holes, BytesDisjoint (cellVal + dispWord site.fieldOff) 8 h 8))
              else True

/-- A source execution starting from `s₀` satisfies `HoleIsolated P fnId s₀` when
every reachable state satisfies `HoleStepSafe` against its pending TRMC holes. -/
def HoleIsolated (P : Program) (fnId : FunId) (s₀ : State) : Prop :=
  ∀ c s, Sem.Star (semStep P) s₀ c s → HoleStepSafe P fnId (pendingHoles P fnId s.stack) s

theorem holeIsolated_step {P : Program} {fnId : FunId} {s s' : State} {b : Bool}
    (hiso : HoleIsolated P fnId s) (hst : semStep P s = .next s' b) :
    HoleIsolated P fnId s' :=
  fun c s'' hstar => hiso (b.toNat + c) s'' (Sem.Star.head hst hstar)

theorem holeIsolated_here {P : Program} {fnId : FunId} {s : State}
    (hiso : HoleIsolated P fnId s) :
    HoleStepSafe P fnId (pendingHoles P fnId s.stack) s :=
  hiso 0 s (Sem.Star.refl s)

/-! ## Section 6: TRMC frame chain, `TrmcRel`, and lock-step simulation -/

/-- Decoded metadata for one suspended TRMC frame on the source stack. -/
structure TrmcFrameData where
  frame : Frame
  site : TrmcSite
  cellVal : Word
  holeAddr : Word

/-- Unwinding patch list starting from `val` into `tfs` (innermost-first). -/
def unwindPatches (val : Word) : List TrmcFrameData → List (Word × Word)
  | [] => []
  | tf :: rest => (tf.holeAddr, val) :: unwindPatches tf.cellVal rest

/-- Patches already written in Target's memory for an active TRMC chain `tfs`
(innermost-first: `tfs.head`'s hole is still open, earlier holes are linked). -/
def linkedPatches : List TrmcFrameData → List (Word × Word)
  | [] => []
  | tf :: rest => unwindPatches tf.cellVal rest

/-- The outermost cell pointer `cell_0` of a non-empty innermost-first TRMC chain. -/
def outerCell : List TrmcFrameData → Word → Word
  | [], fallback => fallback
  | [tf], _ => tf.cellVal
  | _ :: rest, fallback => outerCell rest fallback

theorem outerCell_cons_cons (a b : TrmcFrameData) (rest : List TrmcFrameData) (fb : Word) :
    outerCell (a :: b :: rest) fb = outerCell (b :: rest) fb := rfl

theorem mem_unwindPatches_addr :
    ∀ (val : Word) (tfs : List TrmcFrameData) (p : Word × Word),
      p ∈ unwindPatches val tfs → p.1 ∈ tfs.map (·.holeAddr)
  | _, [], _, hp => by cases hp
  | val, tf :: rest, p, hp => by
      simp only [unwindPatches, List.mem_cons] at hp
      simp only [List.map_cons, List.mem_cons]
      rcases hp with rfl | hp
      · exact .inl rfl
      · exact .inr (mem_unwindPatches_addr tf.cellVal rest p hp)

theorem mem_linkedPatches_addr :
    ∀ (tfs : List TrmcFrameData) (p : Word × Word),
      p ∈ linkedPatches tfs → p.1 ∈ tfs.map (·.holeAddr)
  | [], _, hp => by cases hp
  | tf :: rest, p, hp => by
      simp only [linkedPatches] at hp
      exact List.mem_cons_of_mem _ (mem_unwindPatches_addr tf.cellVal rest p hp)

/-- Pairwise 8-byte disjointness of all hole addresses in `tfs`. -/
def HolesPairwiseDisjoint : List TrmcFrameData → Prop
  | [] => True
  | tf :: rest =>
      (∀ tf' ∈ rest, BytesDisjoint tf.holeAddr 8 tf'.holeAddr 8) ∧ HolesPairwiseDisjoint rest

/-- Validity of a single suspended TRMC frame on the source stack. -/
def ValidTrmcFrame (F : Func) (fnId : FunId) (mem : X86.Memory) (tf : TrmcFrameData) : Prop :=
  tf.frame.fn = fnId ∧
  (∃ B, F.blocks[tf.frame.label]? = some B ∧ matchTrmcBlock fnId F.params.length B = some tf.site) ∧
  tf.frame.pos = tf.site.prefixLen + 1 ∧
  tf.frame.dsts = [tf.site.retReg] ∧
  EnvBelow (maxVRegFunc F) tf.frame.env ∧
  tf.frame.env[tf.site.cellReg]? = some tf.cellVal ∧
  tf.holeAddr = tf.cellVal + dispWord tf.site.fieldOff ∧
  X86.Memory.rangeAllowed mem.writable tf.holeAddr 8 = true

theorem validTrmcFrame_mem_writable {F : Func} {fnId : FunId} {mem mem' : X86.Memory} {tf : TrmcFrameData}
    (hw : mem'.writable = mem.writable) (hv : ValidTrmcFrame F fnId mem tf) :
    ValidTrmcFrame F fnId mem' tf := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hv
  exact ⟨h1, h2, h3, h4, h5, h6, h7, hw ▸ h8⟩

/-- Target DPS control registers `(hasHead, head, hole)` match the active chain `tfs`. -/
def DpsRegsOk (F : Func) (ρ₂ : Env) (tfs : List TrmcFrameData) : Prop :=
  let fr := allocFresh F
  match tfs with
  | [] => ρ₂[fr.hasHead]? = some 0 ∧ (∃ hd, ρ₂[fr.head]? = some hd) ∧ (∃ hl, ρ₂[fr.hole]? = some hl)
  | tf :: rest =>
      ρ₂[fr.hasHead]? = some 1 ∧
      ρ₂[fr.head]? = some (outerCell (tf :: rest) 0) ∧
      ρ₂[fr.hole]? = some tf.holeAddr

theorem dpsRegsOk_preserve {F : Func} {ρ₂ ρ₂' : Env} {tfs : List TrmcFrameData}
    (h1 : ρ₂'[(allocFresh F).hasHead]? = ρ₂[(allocFresh F).hasHead]?)
    (h2 : ρ₂'[(allocFresh F).head]? = ρ₂[(allocFresh F).head]?)
    (h3 : ρ₂'[(allocFresh F).hole]? = ρ₂[(allocFresh F).hole]?)
    (hdps : DpsRegsOk F ρ₂ tfs) : DpsRegsOk F ρ₂' tfs := by
  cases tfs with
  | nil =>
      simp only [DpsRegsOk] at hdps ⊢
      rw [h1, h2, h3]
      exact hdps
  | cons tf rest =>
      simp only [DpsRegsOk] at hdps ⊢
      rw [h1, h2, h3]
      exact hdps

/-- Helper frames above an active TRMC frame live inside `helperSet P fnId` (hence `≠ fnId`). -/
def HelpersOk (P : Program) (fnId : FunId) (helpers : List Frame) : Prop :=
  ∀ fr ∈ helpers, (helperSet P fnId).contains fr.fn = true

/-- Outer caller frames below a TRMC chain never belong to `fnId`. -/
def OuterOk (fnId : FunId) (outer : List Frame) : Prop :=
  ∀ fr ∈ outer, fr.fn ≠ fnId

/-- Active frame `activeFr` of `fnId` is at a valid pre-TRMC position (`pos ≤ site.prefixLen`
if its block is a TRMC block, so it is NOT counted as a suspended TRMC frame in `pendingHoles`). -/
def ActivePosOk (F : Func) (fnId : FunId) (fr : Frame) : Prop :=
  fr.fn = fnId ∧
  fr.label < F.blocks.size ∧
  EnvBelow (maxVRegFunc F) fr.env ∧
  (∀ x ∈ fr.dsts, x ≤ maxVRegFunc F) ∧
  (∀ B site, F.blocks[fr.label]? = some B → matchTrmcBlock fnId F.params.length B = some site →
    fr.pos ≤ site.prefixLen)

private theorem pendingHoles_append_no_fn {P : Program} {fnId : FunId} :
    ∀ (xs ys : List Frame), (∀ fr ∈ xs, fr.fn ≠ fnId) →
      pendingHoles P fnId (xs ++ ys) = pendingHoles P fnId ys
  | [], _, _ => rfl
  | fr :: rest, ys, hne => by
      simp only [List.cons_append, pendingHoles]
      cases hF : P.funcs[fnId]? with
      | none =>
          cases ys with
          | nil => rfl
          | cons y ys' => simp [pendingHoles, hF]
      | some F =>
          have hneq : (fr.fn == fnId) = false := beq_false_of_ne (hne fr List.mem_cons_self)
          simp only [hneq, Bool.false_eq_true, ↓reduceIte]
          exact pendingHoles_append_no_fn rest ys (fun f hf => hne f (List.mem_cons_of_mem _ hf))

private theorem pendingHoles_outer_nil {P : Program} {fnId : FunId} :
    ∀ (outer : List Frame), OuterOk fnId outer → pendingHoles P fnId outer = []
  | [], _ => rfl
  | fr :: rest, hout => by
      have h := pendingHoles_append_no_fn (P := P) (fnId := fnId) [fr] rest
        (fun f hf => by rw [List.mem_singleton] at hf; rw [hf]; exact hout fr List.mem_cons_self)
      simpa using h.trans (pendingHoles_outer_nil rest (fun f hf => hout f (List.mem_cons_of_mem _ hf)))

private theorem pendingHoles_tfs {P : Program} {fnId : FunId} {F : Func} {mem : X86.Memory}
    (hF : P.funcs[fnId]? = some F) :
    ∀ (tfs : List TrmcFrameData) (outer : List Frame),
      (∀ tf ∈ tfs, ValidTrmcFrame F fnId mem tf) →
      OuterOk fnId outer →
      pendingHoles P fnId (tfs.map (·.frame) ++ outer) = tfs.map (·.holeAddr)
  | [], outer, _, hout => by
      simp only [List.map_nil, List.nil_append]
      exact pendingHoles_outer_nil outer hout
  | tf :: rest, outer, hvt, hout => by
      obtain ⟨hfn, ⟨B, hB, hsite⟩, hpos, hdsts, _, hcell, hhole, _⟩ := hvt tf List.mem_cons_self
      simp only [List.map_cons, List.cons_append, pendingHoles, hF, hfn, beq_self_eq_true, ↓reduceIte,
        hB, hsite, hpos, hdsts, Bool.and_self, hcell, ← hhole]
      congr 1
      exact pendingHoles_tfs hF rest outer (fun t ht => hvt t (List.mem_cons_of_mem _ ht)) hout

private theorem pendingHoles_active {P : Program} {fnId : FunId} {F : Func} {mem : X86.Memory}
    (hchk : noMutualRecursion P fnId = true) (hF : P.funcs[fnId]? = some F)
    {helpers outer : List Frame} {activeFr : Frame} {tfs : List TrmcFrameData}
    (hh : HelpersOk P fnId helpers) (ha : ActivePosOk F fnId activeFr)
    (hvt : ∀ tf ∈ tfs, ValidTrmcFrame F fnId mem tf) (hout : OuterOk fnId outer) :
    pendingHoles P fnId (helpers ++ activeFr :: (tfs.map (·.frame) ++ outer)) = tfs.map (·.holeAddr) := by
  rw [pendingHoles_append_no_fn helpers _ (fun fr hfr => helperSet_ne_self hchk (hh fr hfr))]
  unfold pendingHoles
  simp only [hF, ha.1, beq_self_eq_true, ↓reduceIte]
  cases hB : F.blocks[activeFr.label]? with
  | none => exact pendingHoles_tfs hF tfs outer hvt hout
  | some B =>
      dsimp only
      cases hsite : matchTrmcBlock fnId F.params.length B with
      | none => exact pendingHoles_tfs hF tfs outer hvt hout
      | some site =>
          dsimp only
          have hle := ha.2.2.2.2 B site hB hsite
          have hne : (activeFr.pos == site.prefixLen + 1) = false := beq_false_of_ne (by omega)
          simp only [hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          exact pendingHoles_tfs hF tfs outer hvt hout

/-- **Main TRMC simulation relation (`TrmcRel`)** between source state `s₁` in `P` and
target state `s₂` in `trmcFuncInProgram P fnId` (with `P.funcs[fnId]? = some F`). -/
inductive TrmcRel (P : Program) (fnId : FunId) (F : Func) : State → State → Prop
  | outside {s : State} :
      OuterOk fnId s.stack →
      HoleIsolated P fnId s →
      TrmcRel P fnId F s s
  | active {mem : X86.Memory} {ctx : Word} {helpers outer : List Frame}
      {activeFr : Frame} {ρ₂ : Env} {tfs : List TrmcFrameData} :
      HelpersOk P fnId helpers →
      OuterOk fnId outer →
      ActivePosOk F fnId activeFr →
      (helpers = [] → activeFr.dsts = []) →
      (∀ tf ∈ tfs, ValidTrmcFrame F fnId mem tf) →
      HolesPairwiseDisjoint tfs →
      EnvExtends activeFr.env ρ₂ →
      DpsRegsOk F ρ₂ tfs →
      HoleIsolated P fnId ⟨mem, ctx, helpers ++ activeFr :: (tfs.map (·.frame) ++ outer)⟩ →
      TrmcRel P fnId F
        ⟨mem, ctx, helpers ++ activeFr :: (tfs.map (·.frame) ++ outer)⟩
        ⟨applyPatches mem (linkedPatches tfs), ctx,
          helpers ++ { activeFr with label := activeFr.label + 2, env := ρ₂ } :: outer⟩
  | unwindStore {mem : X86.Memory} {ctx : Word} {outer : List Frame}
      {tf : TrmcFrameData} {rest : List TrmcFrameData} {curVal : Word} {ρ₂ : Env} {retLbl : Label} :
      OuterOk fnId outer →
      (∀ t ∈ tf :: rest, ValidTrmcFrame F fnId mem t) →
      HolesPairwiseDisjoint (tf :: rest) →
      ρ₂[(allocFresh F).head]? = some (outerCell (tf :: rest) 0) →
      (∃ b, (rewriteTrmcFunc fnId F).blocks[retLbl]? = some b ∧ b.body.size = 1 ∧ b.term = .ret [.v (allocFresh F).head]) →
      HoleIsolated P fnId ⟨mem, ctx, { tf.frame with env := tf.frame.env.insert tf.site.retReg curVal, dsts := [] } :: (rest.map (·.frame) ++ outer)⟩ →
      TrmcRel P fnId F
        ⟨mem, ctx, { tf.frame with env := tf.frame.env.insert tf.site.retReg curVal, dsts := [] } :: (rest.map (·.frame) ++ outer)⟩
        ⟨applyPatches mem (unwindPatches curVal (tf :: rest)), ctx,
          { fn := fnId, label := retLbl, pos := 1, env := ρ₂, dsts := [] } :: outer⟩
  | unwindRet {mem : X86.Memory} {ctx : Word} {outer : List Frame}
      {tf : TrmcFrameData} {rest : List TrmcFrameData} {curVal : Word} {ρ₂ : Env} {retLbl : Label} :
      OuterOk fnId outer →
      (∀ t ∈ tf :: rest, ValidTrmcFrame F fnId mem t) →
      HolesPairwiseDisjoint (tf :: rest) →
      ρ₂[(allocFresh F).head]? = some (outerCell (tf :: rest) 0) →
      (∃ b, (rewriteTrmcFunc fnId F).blocks[retLbl]? = some b ∧ b.body.size = 1 ∧ b.term = .ret [.v (allocFresh F).head]) →
      HoleIsolated P fnId ⟨mem, ctx, { tf.frame with pos := tf.site.prefixLen + 2, env := tf.frame.env.insert tf.site.retReg curVal, dsts := [] } :: (rest.map (·.frame) ++ outer)⟩ →
      TrmcRel P fnId F
        ⟨mem, ctx, { tf.frame with pos := tf.site.prefixLen + 2, env := tf.frame.env.insert tf.site.retReg curVal, dsts := [] } :: (rest.map (·.frame) ++ outer)⟩
        ⟨applyPatches mem (unwindPatches tf.cellVal rest), ctx,
          { fn := fnId, label := retLbl, pos := 1, env := ρ₂, dsts := [] } :: outer⟩

/-! ## Helper lemmas for `trmcFuncInProgram` and target micro-steps -/

theorem trmcFunc_get_self {P : Program} {fnId : FunId} {F : Func}
    (hchk : checkTrmcFunc P fnId = true) (hF : P.funcs[fnId]? = some F) :
    (trmcFuncInProgram P fnId).funcs[fnId]? = some (rewriteTrmcFunc fnId F) := by
  have hlt : fnId < P.funcs.size := (Array.getElem?_eq_some_iff.1 hF).1
  have hEq : P.funcs[fnId] = F := (Array.getElem?_eq_some_iff.1 hF).2
  unfold trmcFuncInProgram
  simp only [hchk, hlt, ↓reduceIte, ↓reduceDIte, Array.getElem?_set_self, hEq]

theorem trmcFunc_get_ne {P : Program} {fnId g : FunId} (hne : g ≠ fnId) :
    (trmcFuncInProgram P fnId).funcs[g]? = P.funcs[g]? := by
  unfold trmcFuncInProgram
  split
  · split
    · rename_i hlt
      exact Array.getElem?_set_ne hlt (Ne.symm hne)
    · rfl
  · rfl

theorem checkTrmcFunc_parts {P : Program} {fnId : FunId} {F : Func}
    (hchk : checkTrmcFunc P fnId = true) (hF : P.funcs[fnId]? = some F) :
    F.results = 1 ∧
    (∃ b0, F.blocks[0]? = some b0 ∧ b0.params = []) ∧
    nodupNat F.params = true ∧
    (∀ (l : Nat) (B : Block), F.blocks[l]? = some B → checkBlockForTrmc fnId F.params.length F.blocks.size B = true) ∧
    noMutualRecursion P fnId = true := by
  unfold checkTrmcFunc at hchk
  rw [hF] at hchk
  dsimp only at hchk
  cases hb0 : F.blocks[0]? with
  | none => simp [hb0] at hchk
  | some b0 =>
      rw [hb0] at hchk
      dsimp only at hchk
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hchk
      obtain ⟨⟨⟨⟨⟨hres, hb0p⟩, hnd⟩, hall⟩, _⟩, hnm⟩ := hchk
      refine ⟨hres, ⟨b0, rfl, List.isEmpty_iff.1 hb0p⟩, hnd, fun l B hB => ?_, hnm⟩
      have hmem : B ∈ F.blocks.toList := by
        have hlt := (Array.getElem?_eq_some_iff.1 hB).1
        have heq := (Array.getElem?_eq_some_iff.1 hB).2
        rw [← heq]
        exact Array.getElem_mem_toList hlt
      exact hall B hmem

theorem matchTrmcBlock_spec {fnId paramArity : FunId} {B : Block} {site : TrmcSite}
    (hm : matchTrmcBlock fnId paramArity B = some site) :
    2 ≤ B.body.size ∧
    site.prefixLen = B.body.size - 2 ∧
    B.body[site.prefixLen]? = some (.call [site.retReg] fnId site.recArgs) ∧
    B.body[site.prefixLen + 1]? = some (.store .w64 { base := some (.v site.cellReg), index := none, disp := site.fieldOff } (.v site.retReg)) ∧
    B.term = .ret [.v site.cellReg] ∧
    site.retReg ≠ site.cellReg ∧
    site.recArgs.length = paramArity ∧
    (∀ i < site.prefixLen, ∀ s, B.body[i]? = some s → stmtCallsFn fnId s = false) := by
  unfold matchTrmcBlock at hm
  split at hm
  · rename_i hge
    dsimp only at hm
    cases hm0 : B.body[B.body.size - 2]? with
    | none => simp [hm0] at hm
    | some s0 =>
        cases hm1 : B.body[B.body.size - 2 + 1]? with
        | none => simp [hm0, hm1] at hm
        | some s1 =>
            rw [hm0, hm1] at hm
            cases s0 with
            | call rs g recArgs =>
                cases rs with
                | nil => cases hm
                | cons r rs' =>
                    cases rs' with
                    | cons _ _ => cases hm
                    | nil =>
                        cases s1 with
                        | store w addr arg =>
                            cases w <;> try (cases hm)
                            cases addr with | mk base idx disp =>
                            cases base with
                            | none => cases hm
                            | some b =>
                                cases b with
                                | ctx => cases hm
                                | v cell =>
                                    cases idx with
                                    | some _ => cases hm
                                    | none =>
                                        cases arg with
                                        | imm _ => cases hm
                                        | v r' =>
                                            cases ht : B.term with
                                            | ret args =>
                                                rw [ht] at hm
                                                cases args with
                                                | nil => cases hm
                                                | cons a as' =>
                                                    cases as' with
                                                    | cons _ _ => simp at hm
                                                    | nil =>
                                                        cases a with
                                                        | imm _ => simp at hm
                                                        | v cell' =>
                                                            simp only at hm
                                                            split at hm
                                                            · rename_i hcond
                                                              simp only [Option.some.injEq] at hm
                                                              subst hm
                                                              simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne,
                                                                List.all_eq_true, Bool.not_eq_true'] at hcond
                                                              obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hne⟩, hlen⟩, _⟩, hpref⟩ := hcond
                                                              refine ⟨hge, rfl, hm0, hm1, rfl, hne, hlen, ?_⟩
                                                              intro i hi s hs
                                                              have hmem : s ∈ B.body.toList.take (B.body.size - 2) := by
                                                                have hlt : i < (B.body.toList.take (B.body.size - 2)).length := by
                                                                  simp; omega
                                                                have hget : (B.body.toList.take (B.body.size - 2))[i]? = some s := by
                                                                  rw [List.getElem?_take_of_lt hi, Array.getElem?_toList]
                                                                  exact hs
                                                                have heq := (List.getElem?_eq_some_iff.1 hget).2
                                                                rw [← heq]
                                                                exact List.getElem_mem hlt
                                                              exact hpref s hmem
                                                            · cases hm
                                            | _ => rw [ht] at hm; cases hm
                        | _ => cases hm
            | _ => cases hm
  · cases hm

private theorem fresh_gt_max (F : Func) :
    let fr := allocFresh F
    maxVRegFunc F < fr.hasHead ∧
    maxVRegFunc F < fr.head ∧
    maxVRegFunc F < fr.hole ∧
    (∀ r ∈ fr.entryParams, maxVRegFunc F < r) ∧
    (∀ idx : Nat, maxVRegFunc F < fr.nextHoleBase + idx) := by
  simp only [allocFresh, List.mem_map, List.mem_range]
  refine ⟨by omega, by omega, by omega, ?_, fun idx => by omega⟩
  rintro r ⟨i, _, rfl⟩
  omega

private theorem env_get_insert_ne (ρ : Env) {k k' : VReg} {v : Word} (hne : k ≠ k') :
    (ρ.insert k v)[k']? = ρ[k']? := by
  rw [Std.HashMap.getElem?_insert, beq_false_of_ne hne]; rfl

private theorem allocFresh_nh_distinct (F : Func) (idx : Nat) :
    let fr := allocFresh F
    fr.nextHoleBase + idx ≠ fr.hasHead ∧
    fr.nextHoleBase + idx ≠ fr.head ∧
    fr.nextHoleBase + idx ≠ fr.hole := by
  dsimp only
  simp only [allocFresh, VReg]
  exact ⟨by omega, by omega, by omega⟩

private theorem dispWord_zero : dispWord 0 = 0 := by decide

private theorem rewriteBlockAt_params (fnId : FunId) (paramArity : Nat) (fr : FreshRegs)
    (idx extraBase : Nat) (b : Block) :
    (rewriteBlockAt fnId paramArity fr idx extraBase b).params = b.params := by
  unfold rewriteBlockAt
  cases matchTrmcBlock fnId paramArity b with
  | some _ => rfl
  | none =>
      dsimp only
      cases b.term with
      | tail g as => dsimp only; split <;> rfl
      | ret args =>
          cases args with
          | nil => rfl
          | cons a rest =>
              cases rest with
              | nil => rfl
              | cons _ _ => rfl
      | _ => rfl

private theorem bindParams_len {ρ ρ' : Env} {xs : List VReg} {vs : List Word}
    (h : bindParams ρ xs vs = some ρ') : xs.length = vs.length := by
  induction xs generalizing ρ vs with
  | nil => cases vs with | nil => rfl | cons _ _ => cases h
  | cons x xs ih =>
      cases vs with
      | nil => cases h
      | cons v vs => simp only [List.length_cons, Nat.add_right_cancel_iff]; exact ih h

private theorem bindParams_three_regs (F : Func) (ρ : Env) (hh hd hl : Word) :
    let fr := allocFresh F
    let ρ' := ((ρ.insert fr.hasHead hh).insert fr.head hd).insert fr.hole hl
    bindParams ρ [fr.hasHead, fr.head, fr.hole] [hh, hd, hl] = some ρ' ∧
    ρ'[fr.hasHead]? = some hh ∧ ρ'[fr.head]? = some hd ∧ ρ'[fr.hole]? = some hl := by
  dsimp only [allocFresh, bindParams]
  have h12 : maxVRegFunc F + 1 + 1 ≠ maxVRegFunc F + 1 := by omega
  have h13 : maxVRegFunc F + 1 + 2 ≠ maxVRegFunc F + 1 := by omega
  have h23 : maxVRegFunc F + 1 + 2 ≠ maxVRegFunc F + 1 + 1 := by omega
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rw [env_get_insert_ne _ h13, env_get_insert_ne _ h12, Std.HashMap.getElem?_insert_self]
  · rw [env_get_insert_ne _ h23, Std.HashMap.getElem?_insert_self]
  · exact Std.HashMap.getElem?_insert_self

private theorem envExtends_insert_three (F : Func) {ρ₁ ρ₂ : Env} (hh hd hl : Word)
    (hb : EnvBelow (maxVRegFunc F) ρ₁) (hext : EnvExtends ρ₁ ρ₂) :
    let fr := allocFresh F
    EnvExtends ρ₁ (((ρ₂.insert fr.hasHead hh).insert fr.head hd).insert fr.hole hl) := by
  have ⟨h1, h2, h3, _, _⟩ := fresh_gt_max F
  exact envExtends_insert_fresh hb (envExtends_insert_fresh hb (envExtends_insert_fresh hb hext h1) h2) h3

/-- Step 1 free step from Block `1` (TRMC loop header) to Block `2` (`0 + 2`). -/
theorem header_step {P : Program} {fnId : FunId} {F : Func}
    (hchk : checkTrmcFunc P fnId = true) (hF : P.funcs[fnId]? = some F)
    {mem : X86.Memory} {ctx : Word} {ρ₂ : Env} {outer : List Frame} :
    semStep (trmcFuncInProgram P fnId)
      ⟨mem, ctx, { fn := fnId, label := 1, pos := 0, env := ρ₂, dsts := [] } :: outer⟩ =
      .next ⟨mem, ctx, { fn := fnId, label := 2, pos := 0, env := ρ₂, dsts := [] } :: outer⟩ false := by
  have ⟨_, ⟨b0, hb0, hb0p⟩, _, _, _⟩ := checkTrmcFunc_parts hchk hF
  have hQfn := trmcFunc_get_self hchk hF
  have hblk2 := rewriteTrmcFunc_block_shift fnId F hb0
  have hb2p : (rewriteBlockAt fnId F.params.length (allocFresh F) 0 (extraBaseOf fnId F 0) b0).params = [] := by
    rw [rewriteBlockAt_params, hb0p]
  apply semStep_next.2
  unfold step
  simp only [hQfn, rewriteTrmcFunc_block1, Array.size_empty, Nat.not_lt_zero, ↓reduceDIte]
  unfold takeEdge
  simp only [evalArgs, List.mapM_nil, hblk2, hb2p, bindParams, Option.pure_def]
  rfl

/-- Entering `fnId` in `Q = trmcFuncInProgram P fnId` succeeds via `fr.entryParams`
and takes 2 free steps (`0 → 1 → 2`) into Block 2 with `(hasHead, head, hole) = (0, 0, 0)`
and `EnvExtends ρ₁ ρ₂`. -/
theorem trampoline_steps {P : Program} {fnId : FunId} {F : Func}
    (hchk : checkTrmcFunc P fnId = true) (hF : P.funcs[fnId]? = some F)
    {mem : X86.Memory} {ctx : Word} {vs : List Word} {ρ₁ : Env} {outer : List Frame}
    (hbp : bindParams {} F.params vs = some ρ₁) :
    ∃ ρEntry ρ₂,
      enter (trmcFuncInProgram P fnId) fnId vs = some { fn := fnId, label := 0, pos := 0, env := ρEntry } ∧
      Sem.Star (semStep (trmcFuncInProgram P fnId))
        ⟨mem, ctx, { fn := fnId, label := 0, pos := 0, env := ρEntry, dsts := [] } :: outer⟩
        0
        ⟨mem, ctx, { fn := fnId, label := 2, pos := 0, env := ρ₂, dsts := [] } :: outer⟩ ∧
      EnvExtends ρ₁ ρ₂ ∧ DpsRegsOk F ρ₂ [] := by
  let fr := allocFresh F
  have hQfn := trmcFunc_get_self hchk hF
  have hlen := bindParams_len hbp
  have hlenE : (allocFresh F).entryParams.length = vs.length := by
    simp [allocFresh, hlen]
  obtain ⟨ρEntry, hbpEntry, _⟩ := bindParams_some_of_eq_len {} (allocFresh F).entryParams vs hlenE
  have hQen : enter (trmcFuncInProgram P fnId) fnId vs =
      some { fn := fnId, label := 0, pos := 0, env := ρEntry } := by
    unfold enter
    simp only [hQfn, rewriteTrmcFunc, hbpEntry, Option.bind_eq_bind, Option.bind_some]
  have hndE : nodupNat (allocFresh F).entryParams = true :=
    nodupNat_recParams (maxVRegFunc F + 1 + 3) F.params.length
  have hb1 : EnvBelow (maxVRegFunc F) ρ₁ :=
    bindParams_below (envBelow_empty _) (fun x hx => param_le_maxVReg hx) hbp
  have hev : evalArgs ρEntry ((allocFresh F).entryParams.map .v ++ [.imm 0, .imm 0, .imm 0]) =
      some (vs ++ [0, 0, 0]) := by
    rw [evalArgs_append, bindParams_evalArgs_nodup {} (allocFresh F).entryParams vs ρEntry hndE hbpEntry]
    rfl
  obtain ⟨ρ₁', hbp1', hext1, _⟩ := bindParams_mono (ρ₁ := {}) (ρ₂ := ρEntry) (fun _ _ h => by simp at h) hbp
  obtain ⟨hbp3, hh0, hhd0, hhl0⟩ := bindParams_three_regs F ρ₁' 0 0 0
  let ρ₂ := ((ρ₁'.insert fr.hasHead 0).insert fr.head 0).insert fr.hole 0
  have hbpFull : bindParams ρEntry (F.params ++ [(allocFresh F).hasHead, (allocFresh F).head, (allocFresh F).hole]) (vs ++ [0, 0, 0]) = some ρ₂ := by
    rw [bindParams_append ρEntry F.params _ vs _ hlen, hbp1']
    exact hbp3
  have hstep0 : semStep (trmcFuncInProgram P fnId)
      ⟨mem, ctx, { fn := fnId, label := 0, pos := 0, env := ρEntry, dsts := [] } :: outer⟩ =
      .next ⟨mem, ctx, { fn := fnId, label := 1, pos := 0, env := ρ₂, dsts := [] } :: outer⟩ false := by
    apply semStep_next.2
    unfold step
    simp only [hQfn, rewriteTrmcFunc_block0, Array.size_empty, Nat.not_lt_zero, ↓reduceDIte]
    unfold takeEdge
    simp only [hev, rewriteTrmcFunc_block1, hbpFull]
    rfl
  have hstep1 := header_step hchk hF (mem := mem) (ctx := ctx) (ρ₂ := ρ₂) (outer := outer)
  refine ⟨ρEntry, ρ₂, hQen, Sem.Star.free hstep0 (Sem.Star.free hstep1 (Sem.Star.refl _)),
    envExtends_insert_three F 0 0 0 hb1 hext1, hh0, ⟨0, hhd0⟩, ⟨0, hhl0⟩⟩

/-- Shifted intra-function `takeEdge` runs in lock step with identical clock charge. -/
theorem shift_takeEdge_sim {F : Func} {fnId : FunId} {mem : X86.Memory} {ctx : Word}
    {fr₁ : Frame} {ρ₁ ρ₂ : Env} {tfs : List TrmcFrameData} {outer : List Frame}
    {e : Edge} {s₁' : State} {b : Bool}
    (hb1 : EnvBelow (maxVRegFunc F) ρ₁) (hext : EnvExtends ρ₁ ρ₂)
    (hdps : DpsRegsOk F ρ₂ tfs)
    (htake : takeEdge F ⟨mem, ctx, fr₁ :: (tfs.map (·.frame) ++ outer)⟩ fr₁ (tfs.map (·.frame) ++ outer) ρ₁ e = .next s₁' b) :
    ∃ ρ₂',
      takeEdge (rewriteTrmcFunc fnId F)
        ⟨applyPatches mem (linkedPatches tfs), ctx, { fr₁ with label := fr₁.label + 2, env := ρ₂ } :: outer⟩
        { fr₁ with label := fr₁.label + 2, env := ρ₂ } outer ρ₂ (shiftEdge e) =
        .next ⟨applyPatches mem (linkedPatches tfs), ctx,
          { fr₁ with label := e.target + 2, pos := 0, env := ρ₂' } :: outer⟩ b ∧
      (∃ ρ₁', s₁' = ⟨mem, ctx, { fr₁ with label := e.target, pos := 0, env := ρ₁' } :: (tfs.map (·.frame) ++ outer)⟩ ∧
        e.target < F.blocks.size ∧ EnvBelow (maxVRegFunc F) ρ₁' ∧ EnvExtends ρ₁' ρ₂' ∧ DpsRegsOk F ρ₂' tfs) := by
  unfold takeEdge at htake ⊢
  cases hva : evalArgs ρ₁ e.args with
  | none => simp [hva] at htake
  | some vals =>
      cases hTB : F.blocks[e.target]? with
      | none => simp [hva, hTB] at htake
      | some TB =>
          simp only [hva, hTB] at htake
          cases hbp : bindParams ρ₁ TB.params vals with
          | none => simp [hbp] at htake
          | some ρ₁' =>
              simp only [hbp, Step.next.injEq] at htake
              obtain ⟨rfl, rfl⟩ := htake
              have hlt : e.target < F.blocks.size := (Array.getElem?_eq_some_iff.1 hTB).1
              have hTB' := rewriteTrmcFunc_block_shift fnId F hTB
              have hTBp : (rewriteBlockAt fnId F.params.length (allocFresh F) e.target (extraBaseOf fnId F e.target) TB).params = TB.params :=
                rewriteBlockAt_params fnId F.params.length (allocFresh F) e.target (extraBaseOf fnId F e.target) TB
              obtain ⟨ρ₂', hbp2, hext', hpres⟩ := bindParams_mono hext hbp
              have hltMax : ∀ x ∈ TB.params, x ≤ maxVRegFunc F := fun x hx => blockParam_le_maxVReg hTB hx
              have hb1' : EnvBelow (maxVRegFunc F) ρ₁' := bindParams_below hb1 hltMax hbp
              have ⟨hf1, hf2, hf3, _, _⟩ := fresh_gt_max F
              have hnot1 : (allocFresh F).hasHead ∉ TB.params := fun hm => Nat.not_le_of_gt hf1 (hltMax _ hm)
              have hnot2 : (allocFresh F).head ∉ TB.params := fun hm => Nat.not_le_of_gt hf2 (hltMax _ hm)
              have hnot3 : (allocFresh F).hole ∉ TB.params := fun hm => Nat.not_le_of_gt hf3 (hltMax _ hm)
              have hdps' := dpsRegsOk_preserve (hpres _ hnot1) (hpres _ hnot2) (hpres _ hnot3) hdps
              refine ⟨ρ₂', ?_, ρ₁', rfl, hlt, hb1', hext', hdps'⟩
              simp only [shiftEdge, evalArgs_mono hext hva, hTB', hTBp, hbp2]
              congr 1
              simp

/-- Target TRMC step at a matched TRMC block (`fr₁.pos = site.prefixLen`): takes
exact clock charge `1` via dedicated split blocks (`firstBlk`/`linkBlk`) to reach
Block `2` with updated `(hasHead, head, hole)` and patched memory. -/
theorem trmc_step_link {P : Program} {fnId : FunId} {F : Func} {B : Block} {site : TrmcSite}
    (hchk : checkTrmcFunc P fnId = true) (hF : P.funcs[fnId]? = some F)
    {mem : X86.Memory} {ctx : Word} {l : Nat} {fr₁ : Frame} {ρ₂ : Env}
    {tfs : List TrmcFrameData} {outer : List Frame} {vs : List Word} {ρCallee : Env} {cellVal : Word}
    (hB : F.blocks[l]? = some B)
    (hsite : matchTrmcBlock fnId F.params.length B = some site)
    (hfrFn : fr₁.fn = fnId) (hfrPos : fr₁.pos = site.prefixLen)
    (hfrDsts : fr₁.dsts = [])
    (hb1 : EnvBelow (maxVRegFunc F) fr₁.env) (hext : EnvExtends fr₁.env ρ₂)
    (hdps : DpsRegsOk F ρ₂ tfs)
    (hvt : ∀ tf ∈ tfs, ValidTrmcFrame F fnId mem tf)
    (hva : evalArgs fr₁.env site.recArgs = some vs)
    (hbp : bindParams {} F.params vs = some ρCallee)
    (hcell : fr₁.env[site.cellReg]? = some cellVal)
    (hdisjPair : HolesPairwiseDisjoint tfs) :
    let tfNew : TrmcFrameData :=
      { frame := { fr₁ with pos := site.prefixLen + 1, dsts := [site.retReg] }
        site := site
        cellVal := cellVal
        holeAddr := cellVal + dispWord site.fieldOff }
    ∃ ρ₂',
      Sem.Star (semStep (trmcFuncInProgram P fnId))
        ⟨applyPatches mem (linkedPatches tfs), ctx, { fr₁ with label := l + 2, env := ρ₂ } :: outer⟩
        1
        ⟨applyPatches mem (linkedPatches (tfNew :: tfs)), ctx,
          { fn := fnId, label := 2, pos := 0, env := ρ₂', dsts := [] } :: outer⟩ ∧
      EnvExtends ρCallee ρ₂' ∧ DpsRegsOk F ρ₂' (tfNew :: tfs) := by
  dsimp only
  let fr := allocFresh F
  let Q := trmcFuncInProgram P fnId
  let eb := extraBaseOf fnId F l
  let nh : VReg := fr.nextHoleBase + l
  let holeNew : Word := cellVal + dispWord site.fieldOff
  have hQfn : Q.funcs[fnId]? = some (rewriteTrmcFunc fnId F) := trmcFunc_get_self hchk hF
  have hB' : (rewriteTrmcFunc fnId F).blocks[l + 2]? =
      some (rewriteBlockAt fnId F.params.length fr l eb B) :=
    rewriteTrmcFunc_block_shift fnId F hB
  have hblk1 : (rewriteTrmcFunc fnId F).blocks[1]? =
      some { params := F.params ++ [fr.hasHead, fr.head, fr.hole], body := #[], term := .jump ⟨2, []⟩ } :=
    rewriteTrmcFunc_block1 fnId F
  have hfirst : (rewriteTrmcFunc fnId F).blocks[eb]? =
      some { params := [], body := #[],
             term := .jump ⟨1, site.recArgs ++ [.imm 1, .v site.cellReg, .v nh]⟩,
             cold := B.cold } :=
    rewriteTrmcFunc_trmc_first fnId F hB hsite
  have hlink : (rewriteTrmcFunc fnId F).blocks[eb + 1]? =
      some { params := [],
             body := #[Stmt.store .w64 { base := some (.v fr.hole), index := none, disp := 0 } (.v site.cellReg)],
             term := .jump ⟨1, site.recArgs ++ [.imm 1, .v fr.head, .v nh]⟩,
             cold := B.cold } :=
    rewriteTrmcFunc_trmc_link fnId F hB hsite
  have hltL : l < F.blocks.size := (Array.getElem?_eq_some_iff.1 hB).1
  have hebGe : 2 + F.blocks.size ≤ eb := by simp only [eb, extraBaseOf]; omega
  have hrwB : rewriteBlockAt fnId F.params.length fr l eb B =
      { B with
        body := (B.body.toList.take site.prefixLen ++
          [Stmt.assign nh (.addr { base := some (.v site.cellReg), index := none, disp := site.fieldOff })]).toArray
        term := .br .eq .w64 (.v fr.hasHead) (.imm 0) ⟨eb, []⟩ ⟨eb + 1, []⟩ } := by
    unfold rewriteBlockAt; rw [hsite]
  have hspec := matchTrmcBlock_spec hsite
  have htakeLen : (B.body.toList.take site.prefixLen).length = site.prefixLen := by
    rw [List.length_take, Array.length_toList]; omega
  have hbodySz : (rewriteBlockAt fnId F.params.length fr l eb B).body.size = site.prefixLen + 1 := by
    rw [hrwB]; simp [htakeLen]
  have hposLt : site.prefixLen < (rewriteBlockAt fnId F.params.length fr l eb B).body.size := by omega
  have hstmtAt : (rewriteBlockAt fnId F.params.length fr l eb B).body[site.prefixLen]'hposLt =
      Stmt.assign nh (.addr { base := some (.v site.cellReg), index := none, disp := site.fieldOff }) := by
    have hget : (rewriteBlockAt fnId F.params.length fr l eb B).body[site.prefixLen]? =
        some (Stmt.assign nh (.addr { base := some (.v site.cellReg), index := none, disp := site.fieldOff })) := by
      rw [hrwB, List.getElem?_toArray, List.getElem?_append_right (by omega), htakeLen, Nat.sub_self]; rfl
    exact Option.some.inj ((Array.getElem?_eq_getElem hposLt).symm.trans hget)
  have hcell2 : ρ₂[site.cellReg]? = some cellVal := hext site.cellReg cellVal hcell
  have haddrEv : Addr.eval ρ₂ ctx { base := some (.v site.cellReg), index := none, disp := site.fieldOff } = some holeNew := by
    simp [Addr.eval, hcell2, holeNew]
  let ρ₂a := ρ₂.insert nh holeNew
  have hstepAssign : semStep Q
      ⟨applyPatches mem (linkedPatches tfs), ctx, { fr₁ with label := l + 2, env := ρ₂ } :: outer⟩ =
      .next ⟨applyPatches mem (linkedPatches tfs), ctx,
        { fr₁ with label := l + 2, pos := site.prefixLen + 1, env := ρ₂a } :: outer⟩ false := by
    apply semStep_next.2; unfold step
    simp only [hfrFn, hQfn, hB', hfrPos, hposLt, ↓reduceDIte, hstmtAt, Stmt.exec, Rhs.eval, haddrEv,
      Option.bind_eq_bind, Option.bind_some]
    rfl
  have ⟨_, _, _, _, hfNh⟩ := fresh_gt_max F
  have ⟨hne1, hne2, hne3⟩ : nh ≠ fr.hasHead ∧ nh ≠ fr.head ∧ nh ≠ fr.hole := allocFresh_nh_distinct F l
  have hextA : EnvExtends fr₁.env ρ₂a := envExtends_insert_fresh hb1 hext (hfNh l)
  have hpresA1 : ρ₂a[fr.hasHead]? = ρ₂[fr.hasHead]? := env_get_insert_ne ρ₂ hne1
  have hpresA2 : ρ₂a[fr.head]? = ρ₂[fr.head]? := env_get_insert_ne ρ₂ hne2
  have hpresA3 : ρ₂a[fr.hole]? = ρ₂[fr.hole]? := env_get_insert_ne ρ₂ hne3
  have hnhA : ρ₂a[nh]? = some holeNew := Std.HashMap.getElem?_insert_self
  have hcellA : ρ₂a[site.cellReg]? = some cellVal := hextA site.cellReg cellVal hcell
  have hlen := bindParams_len hbp
  have hbCallee : EnvBelow (maxVRegFunc F) ρCallee :=
    bindParams_below (envBelow_empty _) (fun x hx => param_le_maxVReg hx) hbp
  cases tfs with
  | nil =>
      have hh0 : ρ₂a[fr.hasHead]? = some 0 := by rw [hpresA1]; exact hdps.1
      have hstepBr : semStep Q
          ⟨applyPatches mem (linkedPatches []), ctx,
            { fr₁ with label := l + 2, pos := site.prefixLen + 1, env := ρ₂a } :: outer⟩ =
          .next ⟨applyPatches mem (linkedPatches []), ctx,
            { fn := fnId, label := eb, pos := 0, env := ρ₂a, dsts := [] } :: outer⟩ false := by
        apply semStep_next.2; unfold step
        have hnotLt : ¬ site.prefixLen + 1 < (rewriteBlockAt fnId F.params.length fr l eb B).body.size := by omega
        simp only [hfrFn, hQfn, hB', hnotLt, ↓reduceDIte]
        simp only [hrwB, Arg.eval, hh0]
        have hcond : Cond.holds .eq .w64 0 0 = true := by decide
        simp only [hcond, ↓reduceIte]
        unfold takeEdge
        simp only [evalArgs, List.mapM_nil, Option.pure_def, hfirst, bindParams]
        have hnotle : decide (eb ≤ l + 2) = false := by simp only [decide_eq_false_iff_not]; omega
        rw [hnotle, hfrDsts]
      have hev1 : evalArgs ρ₂a (site.recArgs ++ [.imm 1, .v site.cellReg, .v nh]) =
          some (vs ++ [1, cellVal, holeNew]) := by
        rw [evalArgs_append, evalArgs_mono hextA hva]
        simp [evalArgs, Arg.eval, hcellA, hnhA]
      obtain ⟨ρmid, hbpMid, hextMid, _⟩ := bindParams_mono (ρ₁ := {}) (ρ₂ := ρ₂a) (fun _ _ h => by simp at h) hbp
      obtain ⟨hbp3, h1, h2, h3⟩ := bindParams_three_regs F ρmid 1 cellVal holeNew
      let ρ₂' := ((ρmid.insert fr.hasHead 1).insert fr.head cellVal).insert fr.hole holeNew
      have hbpFull : bindParams ρ₂a (F.params ++ [fr.hasHead, fr.head, fr.hole]) (vs ++ [1, cellVal, holeNew]) = some ρ₂' := by
        rw [bindParams_append ρ₂a F.params _ vs _ hlen, hbpMid]; exact hbp3
      have hstepJump : semStep Q
          ⟨applyPatches mem (linkedPatches []), ctx,
            { fn := fnId, label := eb, pos := 0, env := ρ₂a, dsts := [] } :: outer⟩ =
          .next ⟨applyPatches mem (linkedPatches []), ctx,
            { fn := fnId, label := 1, pos := 0, env := ρ₂', dsts := [] } :: outer⟩ true := by
        apply semStep_next.2; unfold step
        simp only [hQfn, hfirst, Array.size_empty, Nat.not_lt_zero, ↓reduceDIte]
        unfold takeEdge
        simp only [hev1, hblk1, hbpFull]
        have hle : decide (1 ≤ eb) = true := by simp only [decide_eq_true_eq]; omega
        rw [hle]
      have hstepHdr := header_step hchk hF (mem := applyPatches mem (linkedPatches []))
        (ctx := ctx) (ρ₂ := ρ₂') (outer := outer)
      refine ⟨ρ₂',
        Sem.Star.free hstepAssign (Sem.Star.free hstepBr (Sem.Star.charge hstepJump
          (Sem.Star.free hstepHdr (Sem.Star.refl _)))),
        envExtends_insert_three F 1 cellVal holeNew hbCallee hextMid, h1, h2, h3⟩
  | cons tf rest =>
      obtain ⟨hh1, hhd, hhl⟩ := hdps
      have hh1a : ρ₂a[fr.hasHead]? = some 1 := by rw [hpresA1]; exact hh1
      have hhda : ρ₂a[fr.head]? = some (outerCell (tf :: rest) 0) := by rw [hpresA2]; exact hhd
      have hhla : ρ₂a[fr.hole]? = some tf.holeAddr := by rw [hpresA3]; exact hhl
      have hstepBr : semStep Q
          ⟨applyPatches mem (linkedPatches (tf :: rest)), ctx,
            { fr₁ with label := l + 2, pos := site.prefixLen + 1, env := ρ₂a } :: outer⟩ =
          .next ⟨applyPatches mem (linkedPatches (tf :: rest)), ctx,
            { fn := fnId, label := eb + 1, pos := 0, env := ρ₂a, dsts := [] } :: outer⟩ false := by
        apply semStep_next.2; unfold step
        have hnotLt : ¬ site.prefixLen + 1 < (rewriteBlockAt fnId F.params.length fr l eb B).body.size := by omega
        simp only [hfrFn, hQfn, hB', hnotLt, ↓reduceDIte]
        simp only [hrwB, Arg.eval, hh1a]
        have hcond : Cond.holds .eq .w64 1 0 = false := by decide
        simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        unfold takeEdge
        simp only [evalArgs, List.mapM_nil, Option.pure_def, hlink, bindParams]
        have hnotle : decide (eb + 1 ≤ l + 2) = false := by simp only [decide_eq_false_iff_not]; omega
        rw [hnotle, hfrDsts]
      have htfValid := hvt tf List.mem_cons_self
      have htfW : X86.Memory.rangeAllowed mem.writable tf.holeAddr 8 = true := htfValid.2.2.2.2.2.2.2
      have hwrOk := applyPatches_write64?_ok mem (linkedPatches (tf :: rest)) (v := cellVal) htfW
      have hdisjPatch : ∀ p ∈ linkedPatches (tf :: rest), BytesDisjoint tf.holeAddr 8 p.1 8 := by
        intro p hp
        have hmem := mem_unwindPatches_addr tf.cellVal rest p hp
        rw [List.mem_map] at hmem
        obtain ⟨tf', htf', hp1⟩ := hmem
        rw [← hp1]
        exact hdisjPair.1 tf' htf'
      have hmemEq : (applyPatches mem (linkedPatches (tf :: rest))).write .w64 tf.holeAddr cellVal =
          applyPatches mem (unwindPatches cellVal (tf :: rest)) := by
        rw [applyPatches_write_comm mem (linkedPatches (tf :: rest)) hdisjPatch]; rfl
      have hstepStore : semStep Q
          ⟨applyPatches mem (linkedPatches (tf :: rest)), ctx,
            { fn := fnId, label := eb + 1, pos := 0, env := ρ₂a, dsts := [] } :: outer⟩ =
          .next ⟨applyPatches mem (unwindPatches cellVal (tf :: rest)), ctx,
            { fn := fnId, label := eb + 1, pos := 1, env := ρ₂a, dsts := [] } :: outer⟩ false := by
        apply semStep_next.2; unfold step
        simp only [hQfn, hlink, Array.size_singleton, Nat.zero_lt_one, ↓reduceDIte,
          Array.getElem_singleton, Stmt.exec, Addr.eval, hhla, Arg.eval, hcellA, Option.bind_eq_bind,
          Option.bind_some, dispWord_zero, UInt64.add_zero, hwrOk, hmemEq]
      have hevBack : evalArgs ρ₂a (site.recArgs ++ [.imm 1, .v fr.head, .v nh]) =
          some (vs ++ [1, outerCell (tf :: rest) 0, holeNew]) := by
        rw [evalArgs_append, evalArgs_mono hextA hva]
        simp [evalArgs, Arg.eval, hhda, hnhA]
      obtain ⟨ρmid, hbpMid, hextMid, _⟩ := bindParams_mono (ρ₁ := {}) (ρ₂ := ρ₂a) (fun _ _ h => by simp at h) hbp
      obtain ⟨hbp3, h1, h2, h3⟩ := bindParams_three_regs F ρmid 1 (outerCell (tf :: rest) 0) holeNew
      let ρ₂' := ((ρmid.insert fr.hasHead 1).insert fr.head (outerCell (tf :: rest) 0)).insert fr.hole holeNew
      have hbpFull : bindParams ρ₂a (F.params ++ [fr.hasHead, fr.head, fr.hole])
          (vs ++ [1, outerCell (tf :: rest) 0, holeNew]) = some ρ₂' := by
        rw [bindParams_append ρ₂a F.params _ vs _ hlen, hbpMid]; exact hbp3
      have hstepJump : semStep Q
          ⟨applyPatches mem (unwindPatches cellVal (tf :: rest)), ctx,
            { fn := fnId, label := eb + 1, pos := 1, env := ρ₂a, dsts := [] } :: outer⟩ =
          .next ⟨applyPatches mem (unwindPatches cellVal (tf :: rest)), ctx,
            { fn := fnId, label := 1, pos := 0, env := ρ₂', dsts := [] } :: outer⟩ true := by
        apply semStep_next.2; unfold step
        simp only [hQfn, hlink, Array.size_singleton, Nat.lt_irrefl, ↓reduceDIte]
        unfold takeEdge
        simp only [hevBack, hblk1, hbpFull]
        have hle : decide (1 ≤ eb + 1) = true := by simp only [decide_eq_true_eq]; omega
        rw [hle]
      have hstepHdr := header_step hchk hF (mem := applyPatches mem (unwindPatches cellVal (tf :: rest)))
        (ctx := ctx) (ρ₂ := ρ₂') (outer := outer)
      refine ⟨ρ₂',
        Sem.Star.free hstepAssign (Sem.Star.free hstepBr (Sem.Star.free hstepStore
          (Sem.Star.charge hstepJump (Sem.Star.free hstepHdr (Sem.Star.refl _))))),
        envExtends_insert_three F 1 (outerCell (tf :: rest) 0) holeNew hbCallee hextMid, h1, h2, h3⟩


/-! ## Section 6: Modular `PotentialForward` step lemmas & `trmcFunc_forward` -/

private theorem stmt_exec_assign_eq {ρ : Env} {mem : X86.Memory} {ctx : Word}
    {x : VReg} {r : Rhs} {pm : Env × X86.Memory}
    (hex : Stmt.exec ρ mem ctx (.assign x r) = some pm) :
    pm.2 = mem ∧ ∃ v, r.eval ρ mem ctx = some v ∧ pm.1 = ρ.insert x v := by
  cases pm with | mk ρ' mem' =>
  unfold Stmt.exec at hex
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hex
  obtain ⟨v, hv, h1, h2⟩ := hex
  exact ⟨h2.symm, v, hv, h1.symm⟩

private theorem stmt_exec_limb_eq {ρ : Env} {mem : X86.Memory} {ctx : Word}
    {r1 r2 : VReg} {op : LimbOp} {pm : Env × X86.Memory}
    (hex : Stmt.exec ρ mem ctx (.limb r1 r2 op) = some pm) :
    pm.2 = mem ∧ ∃ v1 v2, op.eval ρ = some (v1, v2) ∧ pm.1 = (ρ.insert r1 v1).insert r2 v2 := by
  cases pm with | mk ρ' mem' =>
  unfold Stmt.exec at hex
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hex
  obtain ⟨⟨v1, v2⟩, hv, h1, h2⟩ := hex
  exact ⟨h2.symm, v1, v2, hv, h1.symm⟩

private theorem stmt_exec_store_eq {ρ : Env} {mem : X86.Memory} {ctx : Word}
    {w : Width} {m : Addr} {a : Arg} {pm : Env × X86.Memory}
    (hex : Stmt.exec ρ mem ctx (.store w m a) = some pm) :
    pm.1 = ρ ∧ pm.2.writable = mem.writable := by
  cases pm with | mk ρ' mem' =>
  unfold Stmt.exec at hex
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hex
  obtain ⟨addr, _, v, _, hw⟩ := hex
  cases hwr : mem.write? w addr v with
  | error _ => rw [hwr] at hw; cases hw
  | ok m' =>
      rw [hwr] at hw
      simp only [Option.some.injEq, Prod.mk.injEq] at hw
      refine ⟨hw.1.symm, ?_⟩
      rw [← hw.2]
      unfold X86.Memory.write? at hwr
      split at hwr
      · cases hwr; simp [X86.Memory.write, X86.Stream.writeLittle_writable]
      · cases hwr

private theorem checkBlockForTrmc_none {fnId paramArity numBlocks : Nat} {B : Block}
    (hchk : checkBlockForTrmc fnId paramArity numBlocks B = true)
    (hmatch : matchTrmcBlock fnId paramArity B = none) :
    (B.body.toList.all fun s => !stmtCallsFn fnId s) = true ∧
    (match B.term with
     | .tail g as => g == fnId && as.length == paramArity
     | .ret as => as.length == 1
     | _ => true) = true := by
  unfold checkBlockForTrmc at hchk
  cases h : (!B.term.edges.all fun e => decide (e.target < numBlocks))
  · simp only [h, Bool.false_eq_true, ↓reduceIte, hmatch, Bool.and_eq_true] at hchk
    exact hchk
  · simp [h] at hchk

private theorem rewriteBlockAt_none_body {fnId : FunId} {paramArity : Nat}
    {fr : FreshRegs} {idx extraBase : Nat} {B : Block} (hmatch : matchTrmcBlock fnId paramArity B = none) :
    (rewriteBlockAt fnId paramArity fr idx extraBase B).body = B.body := by
  unfold rewriteBlockAt; rw [hmatch]; dsimp only
  cases B.term with
  | tail g as => dsimp only; split <;> rfl
  | ret as =>
      cases as with
      | nil => rfl
      | cons a rs => cases rs <;> rfl
  | _ => rfl

private theorem forward_next_outside {P : Program} {fnId : FunId} {F : Func}
    (hchk : checkTrmcFunc P fnId = true) (hF : P.funcs[fnId]? = some F)
    {s s₁' : State} {b : Bool}
    (hout : OuterOk fnId s.stack) (hiso : HoleIsolated P fnId s)
    (hst : semStep P s = .next s₁' b) :
    ∃ c s₂', Sem.Star (semStep (trmcFuncInProgram P fnId)) s c s₂' ∧
      TrmcRel P fnId F s₁' s₂' ∧ b.toNat ≤ c := by
  let Q := trmcFuncInProgram P fnId
  have ⟨_, ⟨b0, hb0, _⟩, _, _, _⟩ := checkTrmcFunc_parts hchk hF
  have hstep := semStep_next.1 hst
  have hiso' := holeIsolated_step hiso hst
  cases s with | mk mem ctx stk =>
  cases stk with
  | nil => simp [step] at hstep
  | cons fr rest =>
      have hfrNe : fr.fn ≠ fnId := hout fr List.mem_cons_self
      have hrestOut : OuterOk fnId rest := fun f hf => hout f (List.mem_cons_of_mem _ hf)
      have hQfr : Q.funcs[fr.fn]? = P.funcs[fr.fn]? := trmcFunc_get_ne hfrNe
      unfold step at hstep
      cases hG : P.funcs[fr.fn]? with
      | none => simp [hG] at hstep
      | some G =>
          simp only [hG] at hstep
          cases hB : G.blocks[fr.label]? with
          | none => simp [hB] at hstep
          | some B =>
              simp only [hB] at hstep
              by_cases hpos : fr.pos < B.body.size
              · simp only [hpos, ↓reduceDIte] at hstep
                cases hs : B.body[fr.pos] with
                | call rs g as =>
                    simp only [hs] at hstep
                    cases hva : evalArgs fr.env as with
                    | none => simp [hva] at hstep
                    | some vs =>
                        cases hen : enter P g vs with
                        | none => simp [hva, hen] at hstep
                        | some callee =>
                            simp only [hva, hen, Option.bind_eq_bind, Option.bind_some, Step.next.injEq] at hstep
                            obtain ⟨rfl, rfl⟩ := hstep
                            by_cases hg : g = fnId
                            · subst g
                              unfold enter at hen
                              simp only [hF, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff,
                                Option.some.injEq] at hen
                              obtain ⟨ρ₁, hbp, rfl⟩ := hen
                              obtain ⟨ρEntry, ρ₂, hQen, htramp, hext, hdps⟩ := trampoline_steps hchk hF
                                (mem := mem) (ctx := ctx) (outer := { fr with pos := fr.pos + 1, dsts := rs } :: rest) hbp
                              have hQen' : enter Q fnId vs = some { fn := fnId, label := 0, pos := 0, env := ρEntry } := hQen
                              have hstepQ : semStep Q ⟨mem, ctx, fr :: rest⟩ =
                                  .next ⟨mem, ctx, { fn := fnId, label := 0, pos := 0, env := ρEntry } ::
                                    { fr with pos := fr.pos + 1, dsts := rs } :: rest⟩ true := by
                                apply semStep_next.2; unfold step
                                simp only [hQfr, hG, hB, hpos, ↓reduceDIte, hs, hva, hQen',
                                  Option.bind_eq_bind, Option.bind_some]
                              have houter' : OuterOk fnId ({ fr with pos := fr.pos + 1, dsts := rs } :: rest) := by
                                intro f hf; rcases List.mem_cons.1 hf with rfl | hf
                                · exact hfrNe
                                · exact hrestOut f hf
                              have hb1 : EnvBelow (maxVRegFunc F) ρ₁ :=
                                bindParams_below (envBelow_empty _) (fun x hx => param_le_maxVReg hx) hbp
                              have hact : ActivePosOk F fnId { fn := fnId, label := 0, pos := 0, env := ρ₁ } :=
                                ⟨rfl, (Array.getElem?_eq_some_iff.1 hb0).1, hb1, (fun _ h => by cases h),
                                  fun _ _ _ _ => Nat.zero_le _⟩
                              refine ⟨1, _, Sem.Star.charge hstepQ htramp, ?_, by simp⟩
                              exact TrmcRel.active (helpers := []) (tfs := [])
                                (fun _ h => by cases h) houter' hact (fun _ => rfl)
                                (fun _ h => by cases h) trivial hext hdps hiso'
                            · have hQen : enter Q g vs = some callee := by
                                unfold enter at hen ⊢; rwa [trmcFunc_get_ne hg]
                              have hstepQ : semStep Q ⟨mem, ctx, fr :: rest⟩ =
                                  .next ⟨mem, ctx, callee :: { fr with pos := fr.pos + 1, dsts := rs } :: rest⟩ true := by
                                apply semStep_next.2; unfold step
                                simp only [hQfr, hG, hB, hpos, ↓reduceDIte, hs, hva, hQen,
                                  Option.bind_eq_bind, Option.bind_some]
                              have hcalFn : callee.fn = g := by
                                unfold enter at hen
                                simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hen
                                obtain ⟨_, _, _, _, rfl⟩ := hen; rfl
                              have hout' : OuterOk fnId (callee :: { fr with pos := fr.pos + 1, dsts := rs } :: rest) := by
                                intro f hf; rcases List.mem_cons.1 hf with rfl | hf
                                · rw [hcalFn]; exact hg
                                · rcases List.mem_cons.1 hf with rfl | hf; exact hfrNe; exact hrestOut f hf
                              exact ⟨1, _, Sem.Star.single hstepQ, TrmcRel.outside hout' hiso', by simp⟩
                | assign x r =>
                    simp only [hs] at hstep
                    cases hex : Stmt.exec fr.env mem ctx (.assign x r) with
                    | none => simp [hex] at hstep
                    | some pm =>
                        simp only [hex, Step.next.injEq] at hstep; obtain ⟨rfl, rfl⟩ := hstep
                        have hstepQ : semStep Q ⟨mem, ctx, fr :: rest⟩ =
                            .next ⟨pm.2, ctx, { fr with pos := fr.pos + 1, env := pm.1 } :: rest⟩ false := by
                          apply semStep_next.2; unfold step
                          simp only [hQfr, hG, hB, hpos, ↓reduceDIte, hs, hex]
                        have hout' : OuterOk fnId ({ fr with pos := fr.pos + 1, env := pm.1 } :: rest) := by
                          intro f hf; rcases List.mem_cons.1 hf with rfl | hf; exact hfrNe; exact hrestOut f hf
                        exact ⟨0, _, Sem.Star.single hstepQ, TrmcRel.outside hout' hiso', by simp⟩
                | limb r1 r2 op =>
                    simp only [hs] at hstep
                    cases hex : Stmt.exec fr.env mem ctx (.limb r1 r2 op) with
                    | none => simp [hex] at hstep
                    | some pm =>
                        simp only [hex, Step.next.injEq] at hstep; obtain ⟨rfl, rfl⟩ := hstep
                        have hstepQ : semStep Q ⟨mem, ctx, fr :: rest⟩ =
                            .next ⟨pm.2, ctx, { fr with pos := fr.pos + 1, env := pm.1 } :: rest⟩ false := by
                          apply semStep_next.2; unfold step
                          simp only [hQfr, hG, hB, hpos, ↓reduceDIte, hs, hex]
                        have hout' : OuterOk fnId ({ fr with pos := fr.pos + 1, env := pm.1 } :: rest) := by
                          intro f hf; rcases List.mem_cons.1 hf with rfl | hf; exact hfrNe; exact hrestOut f hf
                        exact ⟨0, _, Sem.Star.single hstepQ, TrmcRel.outside hout' hiso', by simp⟩
                | store w m a =>
                    simp only [hs] at hstep
                    cases hex : Stmt.exec fr.env mem ctx (.store w m a) with
                    | none => simp [hex] at hstep
                    | some pm =>
                        simp only [hex, Step.next.injEq] at hstep; obtain ⟨rfl, rfl⟩ := hstep
                        have hstepQ : semStep Q ⟨mem, ctx, fr :: rest⟩ =
                            .next ⟨pm.2, ctx, { fr with pos := fr.pos + 1, env := pm.1 } :: rest⟩ false := by
                          apply semStep_next.2; unfold step
                          simp only [hQfr, hG, hB, hpos, ↓reduceDIte, hs, hex]
                        have hout' : OuterOk fnId ({ fr with pos := fr.pos + 1, env := pm.1 } :: rest) := by
                          intro f hf; rcases List.mem_cons.1 hf with rfl | hf; exact hfrNe; exact hrestOut f hf
                        exact ⟨0, _, Sem.Star.single hstepQ, TrmcRel.outside hout' hiso', by simp⟩
              · simp only [hpos, ↓reduceDIte] at hstep
                cases ht : B.term with
                | jump e =>
                    simp only [ht] at hstep
                    have hstepQ : semStep Q ⟨mem, ctx, fr :: rest⟩ = .next s₁' b := by
                      apply semStep_next.2; unfold step
                      simp only [hQfr, hG, hB, hpos, ↓reduceDIte, ht, hstep]
                    have hout' : OuterOk fnId s₁'.stack := by
                      unfold takeEdge at hstep
                      split at hstep
                      · split at hstep
                        · simp only [Step.next.injEq] at hstep; obtain ⟨rfl, _⟩ := hstep
                          intro f hf; rcases List.mem_cons.1 hf with rfl | hf; exact hfrNe; exact hrestOut f hf
                        · cases hstep
                      · cases hstep
                    exact ⟨b.toNat, _, Sem.Star.single hstepQ, TrmcRel.outside hout' hiso', by simp⟩
                | br c w a b' t f =>
                    simp only [ht] at hstep
                    cases ha : a.eval fr.env with
                    | none => simp [ha] at hstep
                    | some va =>
                        cases hb' : b'.eval fr.env with
                        | none => simp [ha, hb'] at hstep
                        | some vb =>
                            simp only [ha, hb'] at hstep
                            have hstepQ : semStep Q ⟨mem, ctx, fr :: rest⟩ = .next s₁' b := by
                              apply semStep_next.2; unfold step
                              simp only [hQfr, hG, hB, hpos, ↓reduceDIte, ht, ha, hb', hstep]
                            have hout' : OuterOk fnId s₁'.stack := by
                              unfold takeEdge at hstep
                              split at hstep
                              · split at hstep
                                · simp only [Step.next.injEq] at hstep; obtain ⟨rfl, _⟩ := hstep
                                  intro f hf; rcases List.mem_cons.1 hf with rfl | hf; exact hfrNe; exact hrestOut f hf
                                · cases hstep
                              · cases hstep
                            exact ⟨b.toNat, _, Sem.Star.single hstepQ, TrmcRel.outside hout' hiso', by simp⟩
                | brOvf o x a b' ok ovf =>
                    simp only [ht] at hstep
                    cases ha : a.eval fr.env with
                    | none => simp [ha] at hstep
                    | some va =>
                        cases hb' : b'.eval fr.env with
                        | none => simp [ha, hb'] at hstep
                        | some vb =>
                            simp only [ha, hb'] at hstep
                            have hstepQ : semStep Q ⟨mem, ctx, fr :: rest⟩ = .next s₁' b := by
                              apply semStep_next.2; unfold step
                              simp only [hQfr, hG, hB, hpos, ↓reduceDIte, ht, ha, hb', hstep]
                            have hout' : OuterOk fnId s₁'.stack := by
                              unfold takeEdge at hstep
                              split at hstep
                              · split at hstep
                                · simp only [Step.next.injEq] at hstep; obtain ⟨rfl, _⟩ := hstep
                                  intro f hf; rcases List.mem_cons.1 hf with rfl | hf; exact hfrNe; exact hrestOut f hf
                                · cases hstep
                              · cases hstep
                            exact ⟨b.toNat, _, Sem.Star.single hstepQ, TrmcRel.outside hout' hiso', by simp⟩
                | ret as =>
                    simp only [ht] at hstep
                    cases hva : evalArgs fr.env as with
                    | none => simp [hva] at hstep
                    | some vals =>
                        simp only [hva] at hstep
                        cases rest with
                        | nil => cases hstep
                        | cons caller rest' =>
                            cases hbp : bindParams caller.env caller.dsts vals with
                            | none => simp [hbp] at hstep
                            | some ρ =>
                                simp only [hbp, Step.next.injEq] at hstep; obtain ⟨rfl, rfl⟩ := hstep
                                have hstepQ : semStep Q ⟨mem, ctx, fr :: caller :: rest'⟩ =
                                    .next ⟨mem, ctx, { caller with env := ρ, dsts := [] } :: rest'⟩ false := by
                                  apply semStep_next.2; unfold step
                                  simp only [hQfr, hG, hB, hpos, ↓reduceDIte, ht, hva, hbp]
                                have hout' : OuterOk fnId ({ caller with env := ρ, dsts := [] } :: rest') := by
                                  intro f hf; rcases List.mem_cons.1 hf with rfl | hf
                                  · exact hrestOut caller List.mem_cons_self
                                  · exact hrestOut f (List.mem_cons_of_mem _ hf)
                                exact ⟨0, _, Sem.Star.single hstepQ, TrmcRel.outside hout' hiso', by simp⟩
                | tail g as =>
                    simp only [ht] at hstep
                    cases hva : evalArgs fr.env as with
                    | none => simp [hva] at hstep
                    | some vs =>
                        cases hen : enter P g vs with
                        | none => simp [hva, hen] at hstep
                        | some callee =>
                            simp only [hva, hen, Option.bind_eq_bind, Option.bind_some, Step.next.injEq] at hstep
                            obtain ⟨rfl, rfl⟩ := hstep
                            by_cases hg : g = fnId
                            · subst g
                              unfold enter at hen
                              simp only [hF, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff,
                                Option.some.injEq] at hen
                              obtain ⟨ρ₁, hbp, rfl⟩ := hen
                              obtain ⟨ρEntry, ρ₂, hQen, htramp, hext, hdps⟩ := trampoline_steps hchk hF
                                (mem := mem) (ctx := ctx) (outer := rest) hbp
                              have hQen' : enter Q fnId vs = some { fn := fnId, label := 0, pos := 0, env := ρEntry } := hQen
                              have hstepQ : semStep Q ⟨mem, ctx, fr :: rest⟩ =
                                  .next ⟨mem, ctx, { fn := fnId, label := 0, pos := 0, env := ρEntry } :: rest⟩ true := by
                                apply semStep_next.2; unfold step
                                simp only [hQfr, hG, hB, hpos, ↓reduceDIte, ht, hva, hQen',
                                  Option.bind_eq_bind, Option.bind_some]
                              have hb1 : EnvBelow (maxVRegFunc F) ρ₁ :=
                                bindParams_below (envBelow_empty _) (fun x hx => param_le_maxVReg hx) hbp
                              have hact : ActivePosOk F fnId { fn := fnId, label := 0, pos := 0, env := ρ₁ } :=
                                ⟨rfl, (Array.getElem?_eq_some_iff.1 hb0).1, hb1, (fun _ h => by cases h),
                                  fun _ _ _ _ => Nat.zero_le _⟩
                              refine ⟨1, _, Sem.Star.charge hstepQ htramp, ?_, by simp⟩
                              exact TrmcRel.active (helpers := []) (tfs := [])
                                (fun _ h => by cases h) hrestOut hact (fun _ => rfl)
                                (fun _ h => by cases h) trivial hext hdps hiso'
                            · have hQen : enter Q g vs = some callee := by
                                unfold enter at hen ⊢; rwa [trmcFunc_get_ne hg]
                              have hstepQ : semStep Q ⟨mem, ctx, fr :: rest⟩ =
                                  .next ⟨mem, ctx, callee :: rest⟩ true := by
                                apply semStep_next.2; unfold step
                                simp only [hQfr, hG, hB, hpos, ↓reduceDIte, ht, hva, hQen,
                                  Option.bind_eq_bind, Option.bind_some]
                              have hcalFn : callee.fn = g := by
                                unfold enter at hen
                                simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hen
                                obtain ⟨_, _, _, _, rfl⟩ := hen; rfl
                              have hout' : OuterOk fnId (callee :: rest) := by
                                intro f hf; rcases List.mem_cons.1 hf with rfl | hf
                                · rw [hcalFn]; exact hg
                                · exact hrestOut f hf
                              exact ⟨1, _, Sem.Star.single hstepQ, TrmcRel.outside hout' hiso', by simp⟩
                | fail _ => simp [ht] at hstep
                | trap => simp [ht] at hstep

private theorem forward_next_active_helper {P : Program} {fnId : FunId} {F : Func}
    (hchk : checkTrmcFunc P fnId = true) (hF : P.funcs[fnId]? = some F)
    {mem : X86.Memory} {ctx : Word} {hfr : Frame} {hrest outer : List Frame}
    {activeFr : Frame} {ρ₂ : Env} {tfs : List TrmcFrameData} {s₁' : State} {b : Bool}
    (hh : HelpersOk P fnId (hfr :: hrest)) (hout : OuterOk fnId outer)
    (hact : ActivePosOk F fnId activeFr)
    (hvt : ∀ tf ∈ tfs, ValidTrmcFrame F fnId mem tf) (hdisj : HolesPairwiseDisjoint tfs)
    (hext : EnvExtends activeFr.env ρ₂) (hdps : DpsRegsOk F ρ₂ tfs)
    (hiso : HoleIsolated P fnId ⟨mem, ctx, (hfr :: hrest) ++ activeFr :: (tfs.map (·.frame) ++ outer)⟩)
    (hst : semStep P ⟨mem, ctx, (hfr :: hrest) ++ activeFr :: (tfs.map (·.frame) ++ outer)⟩ = .next s₁' b) :
    ∃ c s₂', Sem.Star (semStep (trmcFuncInProgram P fnId))
        ⟨applyPatches mem (linkedPatches tfs), ctx,
          (hfr :: hrest) ++ { activeFr with label := activeFr.label + 2, env := ρ₂ } :: outer⟩ c s₂' ∧
      TrmcRel P fnId F s₁' s₂' ∧ b.toNat ≤ c := by
  let Q := trmcFuncInProgram P fnId
  have ⟨_, _, _, _, hnm⟩ := checkTrmcFunc_parts hchk hF
  have hnmS := noMutualRecursion_sound hnm
  have hstep := semStep_next.1 hst
  have hiso' := holeIsolated_step hiso hst
  have hsafe := holeIsolated_here hiso
  rw [pendingHoles_active hnm hF hh hact hvt hout] at hsafe
  have hhIn : (helperSet P fnId).contains hfr.fn = true := hh hfr List.mem_cons_self
  have hhNe : hfr.fn ≠ fnId := helperSet_ne_self hnm hhIn
  have hQhf : Q.funcs[hfr.fn]? = P.funcs[hfr.fn]? := trmcFunc_get_ne hhNe
  have hhRest : HelpersOk P fnId hrest := fun f hf => hh f (List.mem_cons_of_mem _ hf)
  simp only [List.cons_append] at hstep hiso' hsafe ⊢
  unfold step at hstep
  cases hG : P.funcs[hfr.fn]? with
  | none => simp [hG] at hstep
  | some G =>
      simp only [hG] at hstep
      cases hB : G.blocks[hfr.label]? with
      | none => simp [hB] at hstep
      | some B =>
          simp only [hB] at hstep
          by_cases hpos : hfr.pos < B.body.size
          · simp only [hpos, ↓reduceDIte] at hstep
            simp only [HoleStepSafe, hG, hB, hpos, ↓reduceDIte] at hsafe
            obtain ⟨hloadSafe, hstoreSafe, _⟩ := hsafe
            cases hs : B.body[hfr.pos] with
            | call rs g as =>
                simp only [hs] at hstep
                cases hva : evalArgs hfr.env as with
                | none => simp [hva] at hstep
                | some vs =>
                    cases hen : enter P g vs with
                    | none => simp [hva, hen] at hstep
                    | some callee =>
                        simp only [hva, hen, Option.bind_eq_bind, Option.bind_some, Step.next.injEq] at hstep
                        obtain ⟨rfl, rfl⟩ := hstep
                        have hgLt : g < P.funcs.size := by
                          unfold enter at hen
                          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hen
                          obtain ⟨_, hGg, _⟩ := hen; exact (Array.getElem?_eq_some_iff.1 hGg).1
                        have hgCal : g ∈ calleesOf P hfr.fn := by
                          simp only [calleesOf, hG, funcCallees, List.mem_flatMap]
                          refine ⟨B, ?_, ?_⟩
                          · have hlt := (Array.getElem?_eq_some_iff.1 hB).1
                            have heq := (Array.getElem?_eq_some_iff.1 hB).2
                            rw [← heq]; exact Array.getElem_mem_toList hlt
                          · simp only [List.mem_append, List.mem_filterMap]
                            left; exact ⟨B.body[hfr.pos], Array.getElem_mem_toList hpos, by rw [hs]⟩
                        have hgIn : (helperSet P fnId).contains g = true := hnmS.2.2 hfr.fn hhIn g hgCal hgLt
                        have hgNe : g ≠ fnId := helperSet_ne_self hnm hgIn
                        have hQen : enter Q g vs = some callee := by
                          unfold enter at hen ⊢; rwa [trmcFunc_get_ne hgNe]
                        have hstepQ : semStep Q
                            ⟨applyPatches mem (linkedPatches tfs), ctx,
                              hfr :: (hrest ++ { activeFr with label := activeFr.label + 2, env := ρ₂ } :: outer)⟩ =
                            .next ⟨applyPatches mem (linkedPatches tfs), ctx,
                              callee :: ({ hfr with pos := hfr.pos + 1, dsts := rs } ::
                                (hrest ++ { activeFr with label := activeFr.label + 2, env := ρ₂ } :: outer))⟩ true := by
                          apply semStep_next.2; unfold step
                          simp only [hQhf, hG, hB, hpos, ↓reduceDIte, hs, hva, hQen,
                            Option.bind_eq_bind, Option.bind_some]
                        have hcalFn : callee.fn = g := by
                          unfold enter at hen
                          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hen
                          obtain ⟨_, _, _, _, rfl⟩ := hen; rfl
                        have hh' : HelpersOk P fnId (callee :: { hfr with pos := hfr.pos + 1, dsts := rs } :: hrest) := by
                          intro f hf; rcases List.mem_cons.1 hf with rfl | hf
                          · rw [hcalFn]; exact hgIn
                          · rcases List.mem_cons.1 hf with rfl | hf; exact hhIn; exact hhRest f hf
                        refine ⟨1, _, Sem.Star.single hstepQ, ?_, by simp⟩
                        exact TrmcRel.active hh' hout hact (fun h => by cases h) hvt hdisj hext hdps hiso'
            | assign x r =>
                simp only [hs] at hstep
                cases hex : Stmt.exec hfr.env mem ctx (.assign x r) with
                | none => simp [hex] at hstep
                | some pm =>
                    simp only [hex, Step.next.injEq] at hstep; obtain ⟨rfl, rfl⟩ := hstep
                    obtain ⟨hmemEq, v1, hv1, hρ1⟩ := stmt_exec_assign_eq hex
                    have hv1' := rhs_eval_mono_patches (ρ₂ := hfr.env) (ps := linkedPatches tfs) (fun _ _ h => h)
                      (fun w e m a hrm ha p hp => by
                        subst hrm; exact hloadSafe x w e m a hs ha p.1 (mem_linkedPatches_addr tfs p hp)) hv1
                    have hex' : Stmt.exec hfr.env (applyPatches mem (linkedPatches tfs)) ctx (.assign x r) =
                        some (pm.1, applyPatches pm.2 (linkedPatches tfs)) := by
                      unfold Stmt.exec; simp only [hv1', Option.bind_eq_bind, Option.bind_some, hρ1, hmemEq]
                    have hstepQ : semStep Q
                        ⟨applyPatches mem (linkedPatches tfs), ctx,
                          hfr :: (hrest ++ { activeFr with label := activeFr.label + 2, env := ρ₂ } :: outer)⟩ =
                        .next ⟨applyPatches pm.2 (linkedPatches tfs), ctx,
                          { hfr with pos := hfr.pos + 1, env := pm.1 } ::
                            (hrest ++ { activeFr with label := activeFr.label + 2, env := ρ₂ } :: outer)⟩ false := by
                      apply semStep_next.2; unfold step
                      simp only [hQhf, hG, hB, hpos, ↓reduceDIte, hs, hex']
                    have hh' : HelpersOk P fnId ({ hfr with pos := hfr.pos + 1, env := pm.1 } :: hrest) := by
                      intro f hf; rcases List.mem_cons.1 hf with rfl | hf; exact hhIn; exact hhRest f hf
                    refine ⟨0, _, Sem.Star.single hstepQ, ?_, by simp⟩
                    exact TrmcRel.active hh' hout hact (fun h => by cases h)
                      (fun tf htf => validTrmcFrame_mem_writable (by rw [hmemEq]) (hvt tf htf))
                      hdisj hext hdps hiso'
            | limb r1 r2 op =>
                simp only [hs] at hstep
                cases hex : Stmt.exec hfr.env mem ctx (.limb r1 r2 op) with
                | none => simp [hex] at hstep
                | some pm =>
                    simp only [hex, Step.next.injEq] at hstep; obtain ⟨rfl, rfl⟩ := hstep
                    obtain ⟨hmemEq, v1, v2, hv, hρ1⟩ := stmt_exec_limb_eq hex
                    have hex' : Stmt.exec hfr.env (applyPatches mem (linkedPatches tfs)) ctx (.limb r1 r2 op) =
                        some (pm.1, applyPatches pm.2 (linkedPatches tfs)) := by
                      unfold Stmt.exec; simp only [hv, Option.bind_eq_bind, Option.bind_some, hρ1, hmemEq]
                    have hstepQ : semStep Q
                        ⟨applyPatches mem (linkedPatches tfs), ctx,
                          hfr :: (hrest ++ { activeFr with label := activeFr.label + 2, env := ρ₂ } :: outer)⟩ =
                        .next ⟨applyPatches pm.2 (linkedPatches tfs), ctx,
                          { hfr with pos := hfr.pos + 1, env := pm.1 } ::
                            (hrest ++ { activeFr with label := activeFr.label + 2, env := ρ₂ } :: outer)⟩ false := by
                      apply semStep_next.2; unfold step
                      simp only [hQhf, hG, hB, hpos, ↓reduceDIte, hs, hex']
                    have hh' : HelpersOk P fnId ({ hfr with pos := hfr.pos + 1, env := pm.1 } :: hrest) := by
                      intro f hf; rcases List.mem_cons.1 hf with rfl | hf; exact hhIn; exact hhRest f hf
                    refine ⟨0, _, Sem.Star.single hstepQ, ?_, by simp⟩
                    exact TrmcRel.active hh' hout hact (fun h => by cases h)
                      (fun tf htf => validTrmcFrame_mem_writable (by rw [hmemEq]) (hvt tf htf))
                      hdisj hext hdps hiso'
            | store w m a =>
                simp only [hs] at hstep
                cases hex : Stmt.exec hfr.env mem ctx (.store w m a) with
                | none => simp [hex] at hstep
                | some pm =>
                    simp only [hex, Step.next.injEq] at hstep; obtain ⟨rfl, rfl⟩ := hstep
                    obtain ⟨hρ1, hwrPerm⟩ := stmt_exec_store_eq hex
                    have ⟨ρ', hex', _, _⟩ := stmt_exec_mono_patches (ρ₂ := hfr.env) (ps := linkedPatches tfs)
                      (fun _ _ h => h)
                      (fun _ _ _ _ _ heq _ _ _ => by cases heq)
                      (fun w' m' arg' a' heq ha p hp => by
                        cases heq; exact hstoreSafe w m a a' hs ha p.1 (mem_linkedPatches_addr tfs p hp)) hex
                    have hρEq : ρ' = pm.1 := (stmt_exec_store_eq hex').1.trans hρ1.symm
                    subst hρEq
                    have hstepQ : semStep Q
                        ⟨applyPatches mem (linkedPatches tfs), ctx,
                          hfr :: (hrest ++ { activeFr with label := activeFr.label + 2, env := ρ₂ } :: outer)⟩ =
                        .next ⟨applyPatches pm.2 (linkedPatches tfs), ctx,
                          { hfr with pos := hfr.pos + 1, env := pm.1 } ::
                            (hrest ++ { activeFr with label := activeFr.label + 2, env := ρ₂ } :: outer)⟩ false := by
                      apply semStep_next.2; unfold step
                      simp only [hQhf, hG, hB, hpos, ↓reduceDIte, hs, hex']
                    have hh' : HelpersOk P fnId ({ hfr with pos := hfr.pos + 1, env := pm.1 } :: hrest) := by
                      intro f hf; rcases List.mem_cons.1 hf with rfl | hf; exact hhIn; exact hhRest f hf
                    refine ⟨0, _, Sem.Star.single hstepQ, ?_, by simp⟩
                    exact TrmcRel.active hh' hout hact (fun h => by cases h)
                      (fun tf htf => validTrmcFrame_mem_writable hwrPerm (hvt tf htf))
                      hdisj hext hdps hiso'
          · simp only [hpos, ↓reduceDIte] at hstep
            cases ht : B.term with
            | jump e =>
                simp only [ht] at hstep; unfold takeEdge at hstep
                cases hva : evalArgs hfr.env e.args with
                | none => simp [hva] at hstep
                | some vals =>
                    cases hTB : G.blocks[e.target]? with
                    | none => simp [hva, hTB] at hstep
                    | some TB =>
                        simp only [hva, hTB] at hstep
                        cases hbp : bindParams hfr.env TB.params vals with
                        | none => simp [hbp] at hstep
                        | some ρ' =>
                            simp only [hbp, Step.next.injEq] at hstep; obtain ⟨rfl, rfl⟩ := hstep
                            have hstepQ : semStep Q
                                ⟨applyPatches mem (linkedPatches tfs), ctx,
                                  hfr :: (hrest ++ { activeFr with label := activeFr.label + 2, env := ρ₂ } :: outer)⟩ =
                                .next ⟨applyPatches mem (linkedPatches tfs), ctx,
                                  { hfr with label := e.target, pos := 0, env := ρ' } ::
                                    (hrest ++ { activeFr with label := activeFr.label + 2, env := ρ₂ } :: outer)⟩
                                  (decide (e.target ≤ hfr.label)) := by
                              apply semStep_next.2; unfold step
                              simp only [hQhf, hG, hB, hpos, ↓reduceDIte, ht, takeEdge, hva, hTB, hbp]
                            have hh' : HelpersOk P fnId ({ hfr with label := e.target, pos := 0, env := ρ' } :: hrest) := by
                              intro f hf; rcases List.mem_cons.1 hf with rfl | hf; exact hhIn; exact hhRest f hf
                            refine ⟨_, _, Sem.Star.single hstepQ, ?_, by simp⟩
                            exact TrmcRel.active hh' hout hact (fun h => by cases h) hvt hdisj hext hdps hiso'
            | br c w a b' t f =>
                simp only [ht] at hstep
                cases ha : a.eval hfr.env with
                | none => simp [ha] at hstep
                | some va =>
                    cases hb' : b'.eval hfr.env with
                    | none => simp [ha, hb'] at hstep
                    | some vb =>
                        simp only [ha, hb'] at hstep
                        let ed := if c.holds w va vb then t else f
                        change takeEdge G _ _ _ _ ed = _ at hstep
                        unfold takeEdge at hstep
                        cases hva : evalArgs hfr.env ed.args with
                        | none => simp [hva] at hstep
                        | some vals =>
                            cases hTB : G.blocks[ed.target]? with
                            | none => simp [hva, hTB] at hstep
                            | some TB =>
                                simp only [hva, hTB] at hstep
                                cases hbp : bindParams hfr.env TB.params vals with
                                | none => simp [hbp] at hstep
                                | some ρ' =>
                                    simp only [hbp, Step.next.injEq] at hstep; obtain ⟨rfl, rfl⟩ := hstep
                                    have hstepQ : semStep Q
                                        ⟨applyPatches mem (linkedPatches tfs), ctx,
                                          hfr :: (hrest ++ { activeFr with label := activeFr.label + 2, env := ρ₂ } :: outer)⟩ =
                                        .next ⟨applyPatches mem (linkedPatches tfs), ctx,
                                          { hfr with label := ed.target, pos := 0, env := ρ' } ::
                                            (hrest ++ { activeFr with label := activeFr.label + 2, env := ρ₂ } :: outer)⟩
                                          (decide (ed.target ≤ hfr.label)) := by
                                      apply semStep_next.2; unfold step
                                      simp only [hQhf, hG, hB, hpos, ↓reduceDIte, ht, ha, hb']
                                      change takeEdge G _ _ _ _ ed = _
                                      unfold takeEdge
                                      simp only [hva, hTB, hbp]
                                    have hh' : HelpersOk P fnId ({ hfr with label := ed.target, pos := 0, env := ρ' } :: hrest) := by
                                      intro f hf; rcases List.mem_cons.1 hf with rfl | hf; exact hhIn; exact hhRest f hf
                                    refine ⟨_, _, Sem.Star.single hstepQ, ?_, by simp⟩
                                    exact TrmcRel.active hh' hout hact (fun h => by cases h) hvt hdisj hext hdps hiso'
            | brOvf o x a b' ok ovf =>
                simp only [ht] at hstep
                cases ha : a.eval hfr.env with
                | none => simp [ha] at hstep
                | some va =>
                    cases hb' : b'.eval hfr.env with
                    | none => simp [ha, hb'] at hstep
                    | some vb =>
                        simp only [ha, hb'] at hstep
                        let ed := if (o.eval va vb).2 then ovf else ok
                        let ρx := hfr.env.insert x (o.eval va vb).1
                        change takeEdge G _ _ _ ρx ed = _ at hstep
                        unfold takeEdge at hstep
                        cases hva : evalArgs ρx ed.args with
                        | none => simp [hva] at hstep
                        | some vals =>
                            cases hTB : G.blocks[ed.target]? with
                            | none => simp [hva, hTB] at hstep
                            | some TB =>
                                simp only [hva, hTB] at hstep
                                cases hbp : bindParams ρx TB.params vals with
                                | none => simp [hbp] at hstep
                                | some ρ' =>
                                    simp only [hbp, Step.next.injEq] at hstep; obtain ⟨rfl, rfl⟩ := hstep
                                    have hstepQ : semStep Q
                                        ⟨applyPatches mem (linkedPatches tfs), ctx,
                                          hfr :: (hrest ++ { activeFr with label := activeFr.label + 2, env := ρ₂ } :: outer)⟩ =
                                        .next ⟨applyPatches mem (linkedPatches tfs), ctx,
                                          { hfr with label := ed.target, pos := 0, env := ρ' } ::
                                            (hrest ++ { activeFr with label := activeFr.label + 2, env := ρ₂ } :: outer)⟩
                                          (decide (ed.target ≤ hfr.label)) := by
                                      apply semStep_next.2; unfold step
                                      simp only [hQhf, hG, hB, hpos, ↓reduceDIte, ht, ha, hb']
                                      change takeEdge G _ _ _ ρx ed = _
                                      unfold takeEdge
                                      simp only [hva, hTB, hbp]
                                    have hh' : HelpersOk P fnId ({ hfr with label := ed.target, pos := 0, env := ρ' } :: hrest) := by
                                      intro f hf; rcases List.mem_cons.1 hf with rfl | hf; exact hhIn; exact hhRest f hf
                                    refine ⟨_, _, Sem.Star.single hstepQ, ?_, by simp⟩
                                    exact TrmcRel.active hh' hout hact (fun h => by cases h) hvt hdisj hext hdps hiso'
            | ret as =>
                simp only [ht] at hstep
                cases hva : evalArgs hfr.env as with
                | none => simp [hva] at hstep
                | some vals =>
                    simp only [hva] at hstep
                    cases hrest with
                    | nil =>
                        simp only [List.nil_append] at hstep hiso' ⊢
                        cases hbp : bindParams activeFr.env activeFr.dsts vals with
                        | none => simp [hbp] at hstep
                        | some ρ₁' =>
                            simp only [hbp, Step.next.injEq] at hstep; obtain ⟨rfl, rfl⟩ := hstep
                            obtain ⟨ρ₂', hbp2, hext', hpres⟩ := bindParams_mono hext hbp
                            have hstepQ : semStep Q
                                ⟨applyPatches mem (linkedPatches tfs), ctx,
                                  hfr :: { activeFr with label := activeFr.label + 2, env := ρ₂ } :: outer⟩ =
                                .next ⟨applyPatches mem (linkedPatches tfs), ctx,
                                  { activeFr with label := activeFr.label + 2, env := ρ₂', dsts := [] } :: outer⟩ false := by
                              apply semStep_next.2; unfold step
                              simp only [hQhf, hG, hB, hpos, ↓reduceDIte, ht, hva, hbp2]
                            have ⟨hf1, hf2, hf3, _, _⟩ := fresh_gt_max F
                            have hnot1 : (allocFresh F).hasHead ∉ activeFr.dsts := fun hm =>
                              Nat.not_le_of_gt hf1 (hact.2.2.2.1 _ hm)
                            have hnot2 : (allocFresh F).head ∉ activeFr.dsts := fun hm =>
                              Nat.not_le_of_gt hf2 (hact.2.2.2.1 _ hm)
                            have hnot3 : (allocFresh F).hole ∉ activeFr.dsts := fun hm =>
                              Nat.not_le_of_gt hf3 (hact.2.2.2.1 _ hm)
                            have hdps' := dpsRegsOk_preserve (hpres _ hnot1) (hpres _ hnot2) (hpres _ hnot3) hdps
                            have hb1' : EnvBelow (maxVRegFunc F) ρ₁' :=
                              bindParams_below hact.2.2.1 hact.2.2.2.1 hbp
                            have hact' : ActivePosOk F fnId { activeFr with env := ρ₁', dsts := [] } :=
                              ⟨hact.1, hact.2.1, hb1', (fun _ h => by cases h), hact.2.2.2.2⟩
                            refine ⟨0, _, Sem.Star.single hstepQ, ?_, by simp⟩
                            exact TrmcRel.active (helpers := []) (fun _ h => by cases h) hout hact'
                              (fun _ => rfl) hvt hdisj hext' hdps' hiso'
                    | cons hcaller hrest' =>
                        simp only [List.cons_append] at hstep hiso' ⊢
                        cases hbp : bindParams hcaller.env hcaller.dsts vals with
                        | none => simp [hbp] at hstep
                        | some ρ' =>
                            simp only [hbp, Step.next.injEq] at hstep; obtain ⟨rfl, rfl⟩ := hstep
                            have hstepQ : semStep Q
                                ⟨applyPatches mem (linkedPatches tfs), ctx,
                                  hfr :: hcaller :: (hrest' ++ { activeFr with label := activeFr.label + 2, env := ρ₂ } :: outer)⟩ =
                                .next ⟨applyPatches mem (linkedPatches tfs), ctx,
                                  { hcaller with env := ρ', dsts := [] } ::
                                    (hrest' ++ { activeFr with label := activeFr.label + 2, env := ρ₂ } :: outer)⟩ false := by
                              apply semStep_next.2; unfold step
                              simp only [hQhf, hG, hB, hpos, ↓reduceDIte, ht, hva, hbp]
                            have hh' : HelpersOk P fnId ({ hcaller with env := ρ', dsts := [] } :: hrest') := by
                              intro f hf; rcases List.mem_cons.1 hf with rfl | hf
                              · exact hhRest hcaller List.mem_cons_self
                              · exact hhRest f (List.mem_cons_of_mem _ hf)
                            refine ⟨0, _, Sem.Star.single hstepQ, ?_, by simp⟩
                            exact TrmcRel.active hh' hout hact (fun h => by cases h) hvt hdisj hext hdps hiso'
            | tail g as =>
                simp only [ht] at hstep
                cases hva : evalArgs hfr.env as with
                | none => simp [hva] at hstep
                | some vs =>
                    cases hen : enter P g vs with
                    | none => simp [hva, hen] at hstep
                    | some callee =>
                        simp only [hva, hen, Option.bind_eq_bind, Option.bind_some, Step.next.injEq] at hstep
                        obtain ⟨rfl, rfl⟩ := hstep
                        have hgLt : g < P.funcs.size := by
                          unfold enter at hen
                          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hen
                          obtain ⟨_, hGg, _⟩ := hen; exact (Array.getElem?_eq_some_iff.1 hGg).1
                        have hgCal : g ∈ calleesOf P hfr.fn := by
                          simp only [calleesOf, hG, funcCallees, List.mem_flatMap]
                          refine ⟨B, ?_, ?_⟩
                          · have hlt := (Array.getElem?_eq_some_iff.1 hB).1
                            have heq := (Array.getElem?_eq_some_iff.1 hB).2
                            rw [← heq]; exact Array.getElem_mem_toList hlt
                          · simp only [List.mem_append]; right; simp [ht]
                        have hgIn : (helperSet P fnId).contains g = true := hnmS.2.2 hfr.fn hhIn g hgCal hgLt
                        have hgNe : g ≠ fnId := helperSet_ne_self hnm hgIn
                        have hQen : enter Q g vs = some callee := by
                          unfold enter at hen ⊢; rwa [trmcFunc_get_ne hgNe]
                        have hstepQ : semStep Q
                            ⟨applyPatches mem (linkedPatches tfs), ctx,
                              hfr :: (hrest ++ { activeFr with label := activeFr.label + 2, env := ρ₂ } :: outer)⟩ =
                            .next ⟨applyPatches mem (linkedPatches tfs), ctx,
                              callee :: (hrest ++ { activeFr with label := activeFr.label + 2, env := ρ₂ } :: outer)⟩ true := by
                          apply semStep_next.2; unfold step
                          simp only [hQhf, hG, hB, hpos, ↓reduceDIte, ht, hva, hQen,
                            Option.bind_eq_bind, Option.bind_some]
                        have hcalFn : callee.fn = g := by
                          unfold enter at hen
                          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hen
                          obtain ⟨_, _, _, _, rfl⟩ := hen; rfl
                        have hh' : HelpersOk P fnId (callee :: hrest) := by
                          intro f hf; rcases List.mem_cons.1 hf with rfl | hf
                          · rw [hcalFn]; exact hgIn
                          · exact hhRest f hf
                        refine ⟨1, _, Sem.Star.single hstepQ, ?_, by simp⟩
                        exact TrmcRel.active hh' hout hact (fun h => by cases h) hvt hdisj hext hdps hiso'
            | fail _ => simp [ht] at hstep
            | trap => simp [ht] at hstep

private theorem forward_next_active_self_trmc {P : Program} {fnId : FunId} {F : Func} {B : Block} {site : TrmcSite}
    (hchk : checkTrmcFunc P fnId = true) (hF : P.funcs[fnId]? = some F)
    {mem : X86.Memory} {ctx : Word} {outer : List Frame}
    {activeFr : Frame} {ρ₂ : Env} {tfs : List TrmcFrameData} {s₁' : State} {b : Bool}
    (hout : OuterOk fnId outer) (hact : ActivePosOk F fnId activeFr) (hactDsts : activeFr.dsts = [])
    (hvt : ∀ tf ∈ tfs, ValidTrmcFrame F fnId mem tf) (hdisj : HolesPairwiseDisjoint tfs)
    (hext : EnvExtends activeFr.env ρ₂) (hdps : DpsRegsOk F ρ₂ tfs)
    (hB : F.blocks[activeFr.label]? = some B)
    (hmatch : matchTrmcBlock fnId F.params.length B = some site)
    (hiso : HoleIsolated P fnId ⟨mem, ctx, activeFr :: (tfs.map (·.frame) ++ outer)⟩)
    (hst : semStep P ⟨mem, ctx, activeFr :: (tfs.map (·.frame) ++ outer)⟩ = .next s₁' b) :
    ∃ c s₂', Sem.Star (semStep (trmcFuncInProgram P fnId))
        ⟨applyPatches mem (linkedPatches tfs), ctx,
          { activeFr with label := activeFr.label + 2, env := ρ₂ } :: outer⟩ c s₂' ∧
      TrmcRel P fnId F s₁' s₂' ∧ b.toNat ≤ c := by
  let Q := trmcFuncInProgram P fnId
  let fr := allocFresh F
  have ⟨_, ⟨b0, hb0, _⟩, _, _, hnm⟩ := checkTrmcFunc_parts hchk hF
  have hQfn : Q.funcs[fnId]? = some (rewriteTrmcFunc fnId F) := trmcFunc_get_self hchk hF
  have hnmS := noMutualRecursion_sound hnm
  have hstep := semStep_next.1 hst
  have hiso' := holeIsolated_step hiso hst
  have hsafe := holeIsolated_here hiso
  have hpend := pendingHoles_active hnm hF (helpers := []) (fun _ h => by cases h) hact hvt hout
  simp only [List.nil_append] at hpend
  rw [hpend] at hsafe
  have hactFn : activeFr.fn = fnId := hact.1
  have hF' : P.funcs[activeFr.fn]? = some F := by rw [hactFn]; exact hF
  have hQfn' : Q.funcs[activeFr.fn]? = some (rewriteTrmcFunc fnId F) := by rw [hactFn]; exact hQfn
  have hactB1 : EnvBelow (maxVRegFunc F) activeFr.env := hact.2.2.1
  have ⟨hf1, hf2, hf3, _, _⟩ := fresh_gt_max F
  have hB' : (rewriteTrmcFunc fnId F).blocks[activeFr.label + 2]? =
      some (rewriteBlockAt fnId F.params.length fr activeFr.label (extraBaseOf fnId F activeFr.label) B) :=
    rewriteTrmcFunc_block_shift fnId F hB
  have hposLe : activeFr.pos ≤ site.prefixLen := hact.2.2.2.2 B site hB hmatch
  have hspec := matchTrmcBlock_spec hmatch
  have hposLtB : activeFr.pos < B.body.size := by omega
  unfold step at hstep
  simp only [hF', hB, hposLtB, ↓reduceDIte] at hstep
  simp only [HoleStepSafe, hF', hB, hposLtB, ↓reduceDIte] at hsafe
  obtain ⟨hloadSafe, hstoreSafe, htrmcSafe⟩ := hsafe
  by_cases hAtSite : activeFr.pos = site.prefixLen
  · have hcallStmt : B.body[activeFr.pos]'hposLtB = .call [site.retReg] fnId site.recArgs := by
      have hget := hspec.2.2.1
      rw [← hAtSite] at hget
      exact Option.some.inj ((Array.getElem?_eq_getElem hposLtB).symm.trans hget)
    simp only [hcallStmt] at hstep
    cases hva : evalArgs activeFr.env site.recArgs with
    | none => simp [hva] at hstep
    | some vs =>
        cases hen : enter P fnId vs with
        | none => simp [hva, hen] at hstep
        | some callee =>
            simp only [hva, hen, Option.bind_eq_bind, Option.bind_some, Step.next.injEq] at hstep
            obtain ⟨rfl, rfl⟩ := hstep
            unfold enter at hen
            simp only [hF, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff,
              Option.some.injEq] at hen
            obtain ⟨ρCallee, hbp, rfl⟩ := hen
            obtain ⟨cellVal, hcell, hwHole, hdisjHoles⟩ := htrmcSafe site hactFn hmatch hAtSite
            have hdisjNew : ∀ tf ∈ tfs, BytesDisjoint (cellVal + dispWord site.fieldOff) 8 tf.holeAddr 8 :=
              fun tf htf => hdisjHoles tf.holeAddr (List.mem_map_of_mem htf)
            obtain ⟨ρ₂', hstarLink, hext', hdps'⟩ := trmc_step_link hchk hF hB hmatch hactFn
              hAtSite hactDsts hactB1 hext hdps hvt hva hbp hcell hdisj
            let tfNew : TrmcFrameData :=
              { frame := { activeFr with pos := site.prefixLen + 1, dsts := [site.retReg] }
                site := site
                cellVal := cellVal
                holeAddr := cellVal + dispWord site.fieldOff }
            have hvtNew : ValidTrmcFrame F fnId mem tfNew :=
              ⟨hactFn, ⟨B, hB, hmatch⟩, rfl, rfl, hactB1, hcell, rfl, hwHole⟩
            have hvt' : ∀ tf ∈ tfNew :: tfs, ValidTrmcFrame F fnId mem tf := by
              intro tf htf; rcases List.mem_cons.1 htf with rfl | htf
              · exact hvtNew
              · exact hvt tf htf
            have hdisj' : HolesPairwiseDisjoint (tfNew :: tfs) := ⟨hdisjNew, hdisj⟩
            have hbCallee : EnvBelow (maxVRegFunc F) ρCallee :=
              bindParams_below (envBelow_empty _) (fun x hx => param_le_maxVReg hx) hbp
            have hact' : ActivePosOk F fnId { fn := fnId, label := 0, pos := 0, env := ρCallee } :=
              ⟨rfl, (Array.getElem?_eq_some_iff.1 hb0).1, hbCallee, (fun _ h => by cases h),
                fun _ _ _ _ => Nat.zero_le _⟩
            refine ⟨1, _, hstarLink, ?_, by simp⟩
            have hposEq : activeFr.pos + 1 = site.prefixLen + 1 := by omega
            have hstackEq : ({ fn := fnId, label := 0, pos := 0, env := ρCallee } ::
                { activeFr with pos := activeFr.pos + 1, dsts := [site.retReg] } ::
                (tfs.map (·.frame) ++ outer)) =
                [] ++ { fn := fnId, label := 0, pos := 0, env := ρCallee } ::
                  ((tfNew :: tfs).map (·.frame) ++ outer) := by
              simp [tfNew, hposEq]
            rw [hstackEq] at hiso' ⊢
            exact TrmcRel.active (helpers := []) (fun _ h => by cases h) hout hact' (fun _ => rfl)
              hvt' hdisj' hext' hdps' hiso'
  · have hposLtPref : activeFr.pos < site.prefixLen := by omega
    let eb := extraBaseOf fnId F activeFr.label
    let nh : VReg := fr.nextHoleBase + activeFr.label
    have hrwB : rewriteBlockAt fnId F.params.length fr activeFr.label eb B =
        { B with
          body := (B.body.toList.take site.prefixLen ++
            [Stmt.assign nh (.addr { base := some (.v site.cellReg), index := none, disp := site.fieldOff })]).toArray
          term := .br .eq .w64 (.v fr.hasHead) (.imm 0) ⟨eb, []⟩ ⟨eb + 1, []⟩ } := by
      unfold rewriteBlockAt; rw [hmatch]
    have htakeLen : (B.body.toList.take site.prefixLen).length = site.prefixLen := by
      rw [List.length_take, Array.length_toList]; omega
    have hposLtQ : activeFr.pos < (rewriteBlockAt fnId F.params.length fr activeFr.label (extraBaseOf fnId F activeFr.label) B).body.size := by
      rw [hrwB]; simp [htakeLen]; omega
    have hstmtEq : (rewriteBlockAt fnId F.params.length fr activeFr.label (extraBaseOf fnId F activeFr.label) B).body[activeFr.pos]'hposLtQ =
        B.body[activeFr.pos]'hposLtB := by
      have hget : (rewriteBlockAt fnId F.params.length fr activeFr.label (extraBaseOf fnId F activeFr.label) B).body[activeFr.pos]? =
          B.body[activeFr.pos]? := by
        rw [hrwB, List.getElem?_toArray, List.getElem?_append_left (by omega),
          List.getElem?_take_of_lt hposLtPref, Array.getElem?_toList]
      rw [Array.getElem?_eq_getElem hposLtQ, Array.getElem?_eq_getElem hposLtB] at hget
      exact Option.some.inj hget
    have hnotSelfCall : stmtCallsFn fnId (B.body[activeFr.pos]'hposLtB) = false :=
      hspec.2.2.2.2.2.2.2 activeFr.pos hposLtPref _ (Array.getElem?_eq_getElem hposLtB)
    cases hs : B.body[activeFr.pos]'hposLtB with
    | call rs g as =>
        have hgNe : g ≠ fnId := by
          rw [hs] at hnotSelfCall; simpa [stmtCallsFn, beq_eq_false_iff_ne] using hnotSelfCall
        simp only [hs] at hstep
        cases hva : evalArgs activeFr.env as with
        | none => simp [hva] at hstep
        | some vs =>
            cases hen : enter P g vs with
            | none => simp [hva, hen] at hstep
            | some callee =>
                simp only [hva, hen, Option.bind_eq_bind, Option.bind_some, Step.next.injEq] at hstep
                obtain ⟨rfl, rfl⟩ := hstep
                have hgLt : g < P.funcs.size := by
                  unfold enter at hen
                  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hen
                  obtain ⟨_, hGg, _⟩ := hen; exact (Array.getElem?_eq_some_iff.1 hGg).1
                have hgCal : g ∈ calleesOf P fnId := by
                  simp only [calleesOf, hF, funcCallees, List.mem_flatMap]
                  refine ⟨B, ?_, ?_⟩
                  · have hlt := (Array.getElem?_eq_some_iff.1 hB).1
                    have heq := (Array.getElem?_eq_some_iff.1 hB).2
                    rw [← heq]; exact Array.getElem_mem_toList hlt
                  · simp only [List.mem_append, List.mem_filterMap]
                    left; exact ⟨B.body[activeFr.pos], Array.getElem_mem_toList hposLtB, by rw [hs]⟩
                have hgIn : (helperSet P fnId).contains g = true := hnmS.2.1 g hgCal hgNe hgLt
                have hQen : enter Q g vs = some callee := by
                  unfold enter at hen ⊢; rwa [trmcFunc_get_ne hgNe]
                have hstepQ : semStep Q
                    ⟨applyPatches mem (linkedPatches tfs), ctx,
                      { activeFr with label := activeFr.label + 2, env := ρ₂ } :: outer⟩ =
                    .next ⟨applyPatches mem (linkedPatches tfs), ctx,
                      callee :: { activeFr with label := activeFr.label + 2, pos := activeFr.pos + 1, env := ρ₂, dsts := rs } :: outer⟩ true := by
                  apply semStep_next.2; unfold step
                  simp only [hQfn', hB', hposLtQ, ↓reduceDIte, hstmtEq, hs,
                    evalArgs_mono hext hva, hQen, Option.bind_eq_bind, Option.bind_some]
                have hcalFn : callee.fn = g := by
                  unfold enter at hen
                  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hen
                  obtain ⟨_, _, _, _, rfl⟩ := hen; rfl
                have hh' : HelpersOk P fnId [callee] := by
                  intro f hf; rw [List.mem_singleton] at hf; rw [hf, hcalFn]; exact hgIn
                have hrsMax : ∀ x ∈ rs, x ≤ maxVRegFunc F := fun x hx =>
                  stmtDef_le_maxVReg hB hposLtB (by rw [hs]; exact hx)
                have hact' : ActivePosOk F fnId { activeFr with pos := activeFr.pos + 1, dsts := rs } :=
                  ⟨hactFn, hact.2.1, hactB1, hrsMax, fun B' s' hB'' hm' => by
                    dsimp only
                    rw [hB] at hB''; simp only [Option.some.injEq] at hB''; subst hB''
                    rw [hmatch] at hm'; simp only [Option.some.injEq] at hm'; subst hm'; omega⟩
                refine ⟨1, _, Sem.Star.single hstepQ, ?_, by simp⟩
                exact TrmcRel.active (helpers := [callee]) hh' hout hact' (fun h => by cases h)
                  hvt hdisj hext hdps hiso'
    | assign x r =>
        simp only [hs] at hstep
        cases hex : Stmt.exec activeFr.env mem ctx (.assign x r) with
        | none => simp [hex] at hstep
        | some pm =>
            simp only [hex, Step.next.injEq] at hstep; obtain ⟨rfl, rfl⟩ := hstep
            obtain ⟨hmemEq, v1, _, hρ1⟩ := stmt_exec_assign_eq hex
            have ⟨ρ₂', hex', hext', hpres⟩ := stmt_exec_mono_patches (ps := linkedPatches tfs) hext
              (fun x' w e m a heq ha p hp => by
                cases heq; exact hloadSafe x w e m a hs ha p.1 (mem_linkedPatches_addr tfs p hp))
              (fun _ _ _ _ heq _ _ _ => by cases heq) hex
            have hstepQ : semStep Q
                ⟨applyPatches mem (linkedPatches tfs), ctx,
                  { activeFr with label := activeFr.label + 2, env := ρ₂ } :: outer⟩ =
                .next ⟨applyPatches pm.2 (linkedPatches tfs), ctx,
                  { activeFr with label := activeFr.label + 2, pos := activeFr.pos + 1, env := ρ₂' } :: outer⟩ false := by
              apply semStep_next.2; unfold step
              simp only [hQfn', hB', hposLtQ, ↓reduceDIte, hstmtEq, hs, hex']
            have hxLe : x ≤ maxVRegFunc F := stmtDef_le_maxVReg hB hposLtB (by rw [hs]; exact List.mem_cons_self)
            have hb1' : EnvBelow (maxVRegFunc F) pm.1 := by rw [hρ1]; exact envBelow_insert hactB1 hxLe
            have hdps' := dpsRegsOk_preserve
              (hpres _ (by simp only [Stmt.defs, List.mem_singleton]; exact Nat.ne_of_gt (Nat.lt_of_le_of_lt hxLe hf1)))
              (hpres _ (by simp only [Stmt.defs, List.mem_singleton]; exact Nat.ne_of_gt (Nat.lt_of_le_of_lt hxLe hf2)))
              (hpres _ (by simp only [Stmt.defs, List.mem_singleton]; exact Nat.ne_of_gt (Nat.lt_of_le_of_lt hxLe hf3))) hdps
            have hact' : ActivePosOk F fnId { activeFr with pos := activeFr.pos + 1, env := pm.1 } :=
              ⟨hactFn, hact.2.1, hb1', hact.2.2.2.1, fun B' s' hB'' hm' => by
                dsimp only
                rw [hB] at hB''; simp only [Option.some.injEq] at hB''; subst hB''
                rw [hmatch] at hm'; simp only [Option.some.injEq] at hm'; subst hm'; omega⟩
            refine ⟨0, _, Sem.Star.single hstepQ, ?_, by simp⟩
            exact TrmcRel.active (helpers := []) (fun _ h => by cases h) hout hact' (fun _ => hactDsts)
              (fun tf htf => validTrmcFrame_mem_writable (by rw [hmemEq]) (hvt tf htf))
              hdisj hext' hdps' hiso'
    | limb r1 r2 op =>
        simp only [hs] at hstep
        cases hex : Stmt.exec activeFr.env mem ctx (.limb r1 r2 op) with
        | none => simp [hex] at hstep
        | some pm =>
            simp only [hex, Step.next.injEq] at hstep; obtain ⟨rfl, rfl⟩ := hstep
            obtain ⟨hmemEq, v1, v2, _, hρ1⟩ := stmt_exec_limb_eq hex
            have ⟨ρ₂', hex', hext', hpres⟩ := stmt_exec_mono_patches (ps := linkedPatches tfs) hext
              (fun _ _ _ _ _ heq _ _ _ => by cases heq)
              (fun _ _ _ _ heq _ _ _ => by cases heq) hex
            have hstepQ : semStep Q
                ⟨applyPatches mem (linkedPatches tfs), ctx,
                  { activeFr with label := activeFr.label + 2, env := ρ₂ } :: outer⟩ =
                .next ⟨applyPatches pm.2 (linkedPatches tfs), ctx,
                  { activeFr with label := activeFr.label + 2, pos := activeFr.pos + 1, env := ρ₂' } :: outer⟩ false := by
              apply semStep_next.2; unfold step
              simp only [hQfn', hB', hposLtQ, ↓reduceDIte, hstmtEq, hs, hex']
            have hr1Le : r1 ≤ maxVRegFunc F := stmtDef_le_maxVReg hB hposLtB (by rw [hs]; exact List.mem_cons_self)
            have hr2Le : r2 ≤ maxVRegFunc F := stmtDef_le_maxVReg hB hposLtB (by rw [hs]; exact List.mem_cons_of_mem _ List.mem_cons_self)
            have hb1' : EnvBelow (maxVRegFunc F) pm.1 := by
              rw [hρ1]; exact envBelow_insert (envBelow_insert hactB1 hr1Le) hr2Le
            have hdps' := dpsRegsOk_preserve
              (hpres _ (by simp only [Stmt.defs, List.mem_cons, List.not_mem_nil, or_false]; rintro (h | h) <;> exact Nat.ne_of_gt (Nat.lt_of_le_of_lt (by assumption) hf1) h))
              (hpres _ (by simp only [Stmt.defs, List.mem_cons, List.not_mem_nil, or_false]; rintro (h | h) <;> exact Nat.ne_of_gt (Nat.lt_of_le_of_lt (by assumption) hf2) h))
              (hpres _ (by simp only [Stmt.defs, List.mem_cons, List.not_mem_nil, or_false]; rintro (h | h) <;> exact Nat.ne_of_gt (Nat.lt_of_le_of_lt (by assumption) hf3) h)) hdps
            have hact' : ActivePosOk F fnId { activeFr with pos := activeFr.pos + 1, env := pm.1 } :=
              ⟨hactFn, hact.2.1, hb1', hact.2.2.2.1, fun B' s' hB'' hm' => by
                dsimp only
                rw [hB] at hB''; simp only [Option.some.injEq] at hB''; subst hB''
                rw [hmatch] at hm'; simp only [Option.some.injEq] at hm'; subst hm'; omega⟩
            refine ⟨0, _, Sem.Star.single hstepQ, ?_, by simp⟩
            exact TrmcRel.active (helpers := []) (fun _ h => by cases h) hout hact' (fun _ => hactDsts)
              (fun tf htf => validTrmcFrame_mem_writable (by rw [hmemEq]) (hvt tf htf))
              hdisj hext' hdps' hiso'
    | store w m a =>
        simp only [hs] at hstep
        cases hex : Stmt.exec activeFr.env mem ctx (.store w m a) with
        | none => simp [hex] at hstep
        | some pm =>
            simp only [hex, Step.next.injEq] at hstep; obtain ⟨rfl, rfl⟩ := hstep
            obtain ⟨hρ1, hwrPerm⟩ := stmt_exec_store_eq hex
            have ⟨ρ₂', hex', hext', hpres⟩ := stmt_exec_mono_patches (ps := linkedPatches tfs) hext
              (fun _ _ _ _ _ heq _ _ _ => by cases heq)
              (fun w' m' arg' a' heq ha p hp => by
                cases heq; exact hstoreSafe w m a a' hs ha p.1 (mem_linkedPatches_addr tfs p hp)) hex
            have hstepQ : semStep Q
                ⟨applyPatches mem (linkedPatches tfs), ctx,
                  { activeFr with label := activeFr.label + 2, env := ρ₂ } :: outer⟩ =
                .next ⟨applyPatches pm.2 (linkedPatches tfs), ctx,
                  { activeFr with label := activeFr.label + 2, pos := activeFr.pos + 1, env := ρ₂' } :: outer⟩ false := by
              apply semStep_next.2; unfold step
              simp only [hQfn', hB', hposLtQ, ↓reduceDIte, hstmtEq, hs, hex']
            have hb1' : EnvBelow (maxVRegFunc F) pm.1 := by rw [hρ1]; exact hactB1
            have hdps' := dpsRegsOk_preserve
              (hpres _ (by simp [Stmt.defs]))
              (hpres _ (by simp [Stmt.defs]))
              (hpres _ (by simp [Stmt.defs])) hdps
            have hact' : ActivePosOk F fnId { activeFr with pos := activeFr.pos + 1, env := pm.1 } :=
              ⟨hactFn, hact.2.1, hb1', hact.2.2.2.1, fun B' s' hB'' hm' => by
                dsimp only
                rw [hB] at hB''; simp only [Option.some.injEq] at hB''; subst hB''
                rw [hmatch] at hm'; simp only [Option.some.injEq] at hm'; subst hm'; omega⟩
            refine ⟨0, _, Sem.Star.single hstepQ, ?_, by simp⟩
            exact TrmcRel.active (helpers := []) (fun _ h => by cases h) hout hact' (fun _ => hactDsts)
              (fun tf htf => validTrmcFrame_mem_writable hwrPerm (hvt tf htf))
              hdisj hext' hdps' hiso'

private theorem forward_next_active_self_nontrmc_stmt {P : Program} {fnId : FunId} {F : Func} {B : Block}
    (hchk : checkTrmcFunc P fnId = true) (hF : P.funcs[fnId]? = some F)
    {mem : X86.Memory} {ctx : Word} {outer : List Frame}
    {activeFr : Frame} {ρ₂ : Env} {tfs : List TrmcFrameData} {s₁' : State} {b : Bool}
    (hout : OuterOk fnId outer) (hact : ActivePosOk F fnId activeFr) (hactDsts : activeFr.dsts = [])
    (hvt : ∀ tf ∈ tfs, ValidTrmcFrame F fnId mem tf) (hdisj : HolesPairwiseDisjoint tfs)
    (hext : EnvExtends activeFr.env ρ₂) (hdps : DpsRegsOk F ρ₂ tfs)
    (hB : F.blocks[activeFr.label]? = some B)
    (hmatch : matchTrmcBlock fnId F.params.length B = none)
    (hpos : activeFr.pos < B.body.size)
    (hiso : HoleIsolated P fnId ⟨mem, ctx, activeFr :: (tfs.map (·.frame) ++ outer)⟩)
    (hst : semStep P ⟨mem, ctx, activeFr :: (tfs.map (·.frame) ++ outer)⟩ = .next s₁' b) :
    ∃ c s₂', Sem.Star (semStep (trmcFuncInProgram P fnId))
        ⟨applyPatches mem (linkedPatches tfs), ctx,
          { activeFr with label := activeFr.label + 2, env := ρ₂ } :: outer⟩ c s₂' ∧
      TrmcRel P fnId F s₁' s₂' ∧ b.toNat ≤ c := by
  let Q := trmcFuncInProgram P fnId
  let fr := allocFresh F
  have ⟨_, _, _, hblks, hnm⟩ := checkTrmcFunc_parts hchk hF
  have hQfn : Q.funcs[fnId]? = some (rewriteTrmcFunc fnId F) := trmcFunc_get_self hchk hF
  have hnmS := noMutualRecursion_sound hnm
  have hstep := semStep_next.1 hst
  have hiso' := holeIsolated_step hiso hst
  have hsafe := holeIsolated_here hiso
  have hpend := pendingHoles_active hnm hF (helpers := []) (fun _ h => by cases h) hact hvt hout
  simp only [List.nil_append] at hpend
  rw [hpend] at hsafe
  have hactFn : activeFr.fn = fnId := hact.1
  have hF' : P.funcs[activeFr.fn]? = some F := by rw [hactFn]; exact hF
  have hQfn' : Q.funcs[activeFr.fn]? = some (rewriteTrmcFunc fnId F) := by rw [hactFn]; exact hQfn
  have hactB1 : EnvBelow (maxVRegFunc F) activeFr.env := hact.2.2.1
  have ⟨hf1, hf2, hf3, _, _⟩ := fresh_gt_max F
  have hB' : (rewriteTrmcFunc fnId F).blocks[activeFr.label + 2]? =
      some (rewriteBlockAt fnId F.params.length fr activeFr.label (extraBaseOf fnId F activeFr.label) B) :=
    rewriteTrmcFunc_block_shift fnId F hB
  have hbodyEq := rewriteBlockAt_none_body (fr := fr) (idx := activeFr.label) (extraBase := extraBaseOf fnId F activeFr.label) hmatch
  have hposQ : activeFr.pos < (rewriteBlockAt fnId F.params.length fr activeFr.label (extraBaseOf fnId F activeFr.label) B).body.size := by
    rw [hbodyEq]; exact hpos
  have hstmtEq : (rewriteBlockAt fnId F.params.length fr activeFr.label (extraBaseOf fnId F activeFr.label) B).body[activeFr.pos]'hposQ =
      B.body[activeFr.pos]'hpos := by
    have hget : (rewriteBlockAt fnId F.params.length fr activeFr.label (extraBaseOf fnId F activeFr.label) B).body[activeFr.pos]? = B.body[activeFr.pos]? := by
      rw [hbodyEq]
    rw [Array.getElem?_eq_getElem hposQ, Array.getElem?_eq_getElem hpos] at hget
    exact Option.some.inj hget
  have hBchk := hblks activeFr.label B hB
  have hnotSelfCall : stmtCallsFn fnId (B.body[activeFr.pos]'hpos) = false := by
    have hall := List.all_eq_true.1 (checkBlockForTrmc_none hBchk hmatch).1
    simpa [Bool.not_eq_true'] using hall _ (Array.getElem_mem_toList hpos)
  unfold step at hstep
  simp only [hF', hB, hpos, ↓reduceDIte] at hstep
  simp only [HoleStepSafe, hF', hB, hpos, ↓reduceDIte] at hsafe
  obtain ⟨hloadSafe, hstoreSafe, _⟩ := hsafe
  cases hs : B.body[activeFr.pos]'hpos with
  | call rs g as =>
      have hgNe : g ≠ fnId := by
        rw [hs] at hnotSelfCall; simpa [stmtCallsFn, beq_eq_false_iff_ne] using hnotSelfCall
      simp only [hs] at hstep
      cases hva : evalArgs activeFr.env as with
      | none => simp [hva] at hstep
      | some vs =>
          cases hen : enter P g vs with
          | none => simp [hva, hen] at hstep
          | some callee =>
              simp only [hva, hen, Option.bind_eq_bind, Option.bind_some, Step.next.injEq] at hstep
              obtain ⟨rfl, rfl⟩ := hstep
              have hgLt : g < P.funcs.size := by
                unfold enter at hen
                simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hen
                obtain ⟨_, hGg, _⟩ := hen; exact (Array.getElem?_eq_some_iff.1 hGg).1
              have hgCal : g ∈ calleesOf P fnId := by
                simp only [calleesOf, hF, funcCallees, List.mem_flatMap]
                refine ⟨B, ?_, ?_⟩
                · have hlt := (Array.getElem?_eq_some_iff.1 hB).1
                  have heq := (Array.getElem?_eq_some_iff.1 hB).2
                  rw [← heq]; exact Array.getElem_mem_toList hlt
                · simp only [List.mem_append, List.mem_filterMap]
                  left; exact ⟨B.body[activeFr.pos], Array.getElem_mem_toList hpos, by rw [hs]⟩
              have hgIn : (helperSet P fnId).contains g = true := hnmS.2.1 g hgCal hgNe hgLt
              have hQen : enter Q g vs = some callee := by
                unfold enter at hen ⊢; rwa [trmcFunc_get_ne hgNe]
              have hstepQ : semStep Q
                  ⟨applyPatches mem (linkedPatches tfs), ctx,
                    { activeFr with label := activeFr.label + 2, env := ρ₂ } :: outer⟩ =
                  .next ⟨applyPatches mem (linkedPatches tfs), ctx,
                    callee :: { activeFr with label := activeFr.label + 2, pos := activeFr.pos + 1, env := ρ₂, dsts := rs } :: outer⟩ true := by
                apply semStep_next.2; unfold step
                simp only [hQfn', hB', hposQ, ↓reduceDIte, hstmtEq, hs,
                  evalArgs_mono hext hva, hQen, Option.bind_eq_bind, Option.bind_some]
              have hcalFn : callee.fn = g := by
                unfold enter at hen
                simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hen
                obtain ⟨_, _, _, _, rfl⟩ := hen; rfl
              have hh' : HelpersOk P fnId [callee] := by
                intro f hf; rw [List.mem_singleton] at hf; rw [hf, hcalFn]; exact hgIn
              have hrsMax : ∀ x ∈ rs, x ≤ maxVRegFunc F := fun x hx =>
                stmtDef_le_maxVReg hB hpos (by rw [hs]; exact hx)
              have hact' : ActivePosOk F fnId { activeFr with pos := activeFr.pos + 1, dsts := rs } :=
                ⟨hactFn, hact.2.1, hactB1, hrsMax, fun B' s' hB'' hm' => by
                  rw [hB] at hB''; cases hB''; rw [hmatch] at hm'; cases hm'⟩
              refine ⟨1, _, Sem.Star.single hstepQ, ?_, by simp⟩
              exact TrmcRel.active (helpers := [callee]) hh' hout hact' (fun h => by cases h)
                hvt hdisj hext hdps hiso'
  | assign x r =>
      simp only [hs] at hstep
      cases hex : Stmt.exec activeFr.env mem ctx (.assign x r) with
      | none => simp [hex] at hstep
      | some pm =>
          simp only [hex, Step.next.injEq] at hstep; obtain ⟨rfl, rfl⟩ := hstep
          obtain ⟨hmemEq, v1, _, hρ1⟩ := stmt_exec_assign_eq hex
          have ⟨ρ₂', hex', hext', hpres⟩ := stmt_exec_mono_patches (ps := linkedPatches tfs) hext
            (fun x' w e m a heq ha p hp => by
              cases heq; exact hloadSafe x w e m a hs ha p.1 (mem_linkedPatches_addr tfs p hp))
            (fun _ _ _ _ heq _ _ _ => by cases heq) hex
          have hstepQ : semStep Q
              ⟨applyPatches mem (linkedPatches tfs), ctx,
                { activeFr with label := activeFr.label + 2, env := ρ₂ } :: outer⟩ =
              .next ⟨applyPatches pm.2 (linkedPatches tfs), ctx,
                { activeFr with label := activeFr.label + 2, pos := activeFr.pos + 1, env := ρ₂' } :: outer⟩ false := by
            apply semStep_next.2; unfold step
            simp only [hQfn', hB', hposQ, ↓reduceDIte, hstmtEq, hs, hex']
          have hxLe : x ≤ maxVRegFunc F := stmtDef_le_maxVReg hB hpos (by rw [hs]; exact List.mem_cons_self)
          have hb1' : EnvBelow (maxVRegFunc F) pm.1 := by rw [hρ1]; exact envBelow_insert hactB1 hxLe
          have hdps' := dpsRegsOk_preserve
            (hpres _ (by simp only [Stmt.defs, List.mem_singleton]; exact Nat.ne_of_gt (Nat.lt_of_le_of_lt hxLe hf1)))
            (hpres _ (by simp only [Stmt.defs, List.mem_singleton]; exact Nat.ne_of_gt (Nat.lt_of_le_of_lt hxLe hf2)))
            (hpres _ (by simp only [Stmt.defs, List.mem_singleton]; exact Nat.ne_of_gt (Nat.lt_of_le_of_lt hxLe hf3))) hdps
          have hact' : ActivePosOk F fnId { activeFr with pos := activeFr.pos + 1, env := pm.1 } :=
            ⟨hactFn, hact.2.1, hb1', hact.2.2.2.1, fun B' s' hB'' hm' => by
              rw [hB] at hB''; cases hB''; rw [hmatch] at hm'; cases hm'⟩
          refine ⟨0, _, Sem.Star.single hstepQ, ?_, by simp⟩
          exact TrmcRel.active (helpers := []) (fun _ h => by cases h) hout hact' (fun _ => hactDsts)
            (fun tf htf => validTrmcFrame_mem_writable (by rw [hmemEq]) (hvt tf htf))
            hdisj hext' hdps' hiso'
  | limb r1 r2 op =>
      simp only [hs] at hstep
      cases hex : Stmt.exec activeFr.env mem ctx (.limb r1 r2 op) with
      | none => simp [hex] at hstep
      | some pm =>
          simp only [hex, Step.next.injEq] at hstep; obtain ⟨rfl, rfl⟩ := hstep
          obtain ⟨hmemEq, v1, v2, _, hρ1⟩ := stmt_exec_limb_eq hex
          have ⟨ρ₂', hex', hext', hpres⟩ := stmt_exec_mono_patches (ps := linkedPatches tfs) hext
            (fun _ _ _ _ _ heq _ _ _ => by cases heq)
            (fun _ _ _ _ heq _ _ _ => by cases heq) hex
          have hstepQ : semStep Q
              ⟨applyPatches mem (linkedPatches tfs), ctx,
                { activeFr with label := activeFr.label + 2, env := ρ₂ } :: outer⟩ =
              .next ⟨applyPatches pm.2 (linkedPatches tfs), ctx,
                { activeFr with label := activeFr.label + 2, pos := activeFr.pos + 1, env := ρ₂' } :: outer⟩ false := by
            apply semStep_next.2; unfold step
            simp only [hQfn', hB', hposQ, ↓reduceDIte, hstmtEq, hs, hex']
          have hr1Le : r1 ≤ maxVRegFunc F := stmtDef_le_maxVReg hB hpos (by rw [hs]; exact List.mem_cons_self)
          have hr2Le : r2 ≤ maxVRegFunc F := stmtDef_le_maxVReg hB hpos (by rw [hs]; exact List.mem_cons_of_mem _ List.mem_cons_self)
          have hb1' : EnvBelow (maxVRegFunc F) pm.1 := by
            rw [hρ1]; exact envBelow_insert (envBelow_insert hactB1 hr1Le) hr2Le
          have hdps' := dpsRegsOk_preserve
            (hpres _ (by simp only [Stmt.defs, List.mem_cons, List.not_mem_nil, or_false]; rintro (h | h) <;> exact Nat.ne_of_gt (Nat.lt_of_le_of_lt (by assumption) hf1) h))
            (hpres _ (by simp only [Stmt.defs, List.mem_cons, List.not_mem_nil, or_false]; rintro (h | h) <;> exact Nat.ne_of_gt (Nat.lt_of_le_of_lt (by assumption) hf2) h))
            (hpres _ (by simp only [Stmt.defs, List.mem_cons, List.not_mem_nil, or_false]; rintro (h | h) <;> exact Nat.ne_of_gt (Nat.lt_of_le_of_lt (by assumption) hf3) h)) hdps
          have hact' : ActivePosOk F fnId { activeFr with pos := activeFr.pos + 1, env := pm.1 } :=
            ⟨hactFn, hact.2.1, hb1', hact.2.2.2.1, fun B' s' hB'' hm' => by
              rw [hB] at hB''; cases hB''; rw [hmatch] at hm'; cases hm'⟩
          refine ⟨0, _, Sem.Star.single hstepQ, ?_, by simp⟩
          exact TrmcRel.active (helpers := []) (fun _ h => by cases h) hout hact' (fun _ => hactDsts)
            (fun tf htf => validTrmcFrame_mem_writable (by rw [hmemEq]) (hvt tf htf))
            hdisj hext' hdps' hiso'
  | store w m a =>
      simp only [hs] at hstep
      cases hex : Stmt.exec activeFr.env mem ctx (.store w m a) with
      | none => simp [hex] at hstep
      | some pm =>
          simp only [hex, Step.next.injEq] at hstep; obtain ⟨rfl, rfl⟩ := hstep
          obtain ⟨hρ1, hwrPerm⟩ := stmt_exec_store_eq hex
          have ⟨ρ₂', hex', hext', hpres⟩ := stmt_exec_mono_patches (ps := linkedPatches tfs) hext
            (fun _ _ _ _ _ heq _ _ _ => by cases heq)
            (fun w' m' arg' a' heq ha p hp => by
              cases heq; exact hstoreSafe w m a a' hs ha p.1 (mem_linkedPatches_addr tfs p hp)) hex
          have hstepQ : semStep Q
              ⟨applyPatches mem (linkedPatches tfs), ctx,
                { activeFr with label := activeFr.label + 2, env := ρ₂ } :: outer⟩ =
              .next ⟨applyPatches pm.2 (linkedPatches tfs), ctx,
                { activeFr with label := activeFr.label + 2, pos := activeFr.pos + 1, env := ρ₂' } :: outer⟩ false := by
            apply semStep_next.2; unfold step
            simp only [hQfn', hB', hposQ, ↓reduceDIte, hstmtEq, hs, hex']
          have hb1' : EnvBelow (maxVRegFunc F) pm.1 := by rw [hρ1]; exact hactB1
          have hdps' := dpsRegsOk_preserve
            (hpres _ (by simp [Stmt.defs]))
            (hpres _ (by simp [Stmt.defs]))
            (hpres _ (by simp [Stmt.defs])) hdps
          have hact' : ActivePosOk F fnId { activeFr with pos := activeFr.pos + 1, env := pm.1 } :=
            ⟨hactFn, hact.2.1, hb1', hact.2.2.2.1, fun B' s' hB'' hm' => by
              rw [hB] at hB''; cases hB''; rw [hmatch] at hm'; cases hm'⟩
          refine ⟨0, _, Sem.Star.single hstepQ, ?_, by simp⟩
          exact TrmcRel.active (helpers := []) (fun _ h => by cases h) hout hact' (fun _ => hactDsts)
            (fun tf htf => validTrmcFrame_mem_writable hwrPerm (hvt tf htf))
            hdisj hext' hdps' hiso'

private theorem forward_next_active_self_nontrmc_term {P : Program} {fnId : FunId} {F : Func} {B : Block}
    (hchk : checkTrmcFunc P fnId = true) (hF : P.funcs[fnId]? = some F)
    {mem : X86.Memory} {ctx : Word} {outer : List Frame}
    {activeFr : Frame} {ρ₂ : Env} {tfs : List TrmcFrameData} {s₁' : State} {b : Bool}
    (hout : OuterOk fnId outer) (hact : ActivePosOk F fnId activeFr) (hactDsts : activeFr.dsts = [])
    (hvt : ∀ tf ∈ tfs, ValidTrmcFrame F fnId mem tf) (hdisj : HolesPairwiseDisjoint tfs)
    (hext : EnvExtends activeFr.env ρ₂) (hdps : DpsRegsOk F ρ₂ tfs)
    (hB : F.blocks[activeFr.label]? = some B)
    (hmatch : matchTrmcBlock fnId F.params.length B = none)
    (hpos : ¬ activeFr.pos < B.body.size)
    (hiso : HoleIsolated P fnId ⟨mem, ctx, activeFr :: (tfs.map (·.frame) ++ outer)⟩)
    (hst : semStep P ⟨mem, ctx, activeFr :: (tfs.map (·.frame) ++ outer)⟩ = .next s₁' b) :
    ∃ c s₂', Sem.Star (semStep (trmcFuncInProgram P fnId))
        ⟨applyPatches mem (linkedPatches tfs), ctx,
          { activeFr with label := activeFr.label + 2, env := ρ₂ } :: outer⟩ c s₂' ∧
      TrmcRel P fnId F s₁' s₂' ∧ b.toNat ≤ c := by
  let Q := trmcFuncInProgram P fnId
  let fr := allocFresh F
  have ⟨_, ⟨b0, hb0, _⟩, _, hblks, _⟩ := checkTrmcFunc_parts hchk hF
  have hQfn : Q.funcs[fnId]? = some (rewriteTrmcFunc fnId F) := trmcFunc_get_self hchk hF
  have hstep := semStep_next.1 hst
  have hiso' := holeIsolated_step hiso hst
  have hactFn : activeFr.fn = fnId := hact.1
  have hF' : P.funcs[activeFr.fn]? = some F := by rw [hactFn]; exact hF
  have hQfn' : Q.funcs[activeFr.fn]? = some (rewriteTrmcFunc fnId F) := by rw [hactFn]; exact hQfn
  have hactB1 : EnvBelow (maxVRegFunc F) activeFr.env := hact.2.2.1
  have ⟨hf1, hf2, hf3, _, _⟩ := fresh_gt_max F
  let eb := extraBaseOf fnId F activeFr.label
  have hebGe : 2 + F.blocks.size ≤ eb := by simp only [eb, extraBaseOf]; omega
  have hB' : (rewriteTrmcFunc fnId F).blocks[activeFr.label + 2]? =
      some (rewriteBlockAt fnId F.params.length fr activeFr.label eb B) :=
    rewriteTrmcFunc_block_shift fnId F hB
  have hblk1 : (rewriteTrmcFunc fnId F).blocks[1]? =
      some { params := F.params ++ [fr.hasHead, fr.head, fr.hole], body := #[], term := .jump ⟨2, []⟩ } :=
    rewriteTrmcFunc_block1 fnId F
  have hbodyEq := rewriteBlockAt_none_body (fr := fr) (idx := activeFr.label) (extraBase := eb) hmatch
  have hposQ : ¬ activeFr.pos < (rewriteBlockAt fnId F.params.length fr activeFr.label eb B).body.size := by
    rw [hbodyEq]; exact hpos
  have hBchk := hblks activeFr.label B hB
  have htermChk := (checkBlockForTrmc_none hBchk hmatch).2
  unfold step at hstep
  simp only [hF', hB, hpos, ↓reduceDIte] at hstep
  cases ht : B.term with
  | jump e =>
      simp only [ht] at hstep
      obtain ⟨ρ₂', htkQ, ρ₁', rfl, hltT, hb1', hext', hdps'⟩ :=
        shift_takeEdge_sim hactB1 hext hdps hstep
      have hstepQ : semStep Q
          ⟨applyPatches mem (linkedPatches tfs), ctx,
            { activeFr with label := activeFr.label + 2, env := ρ₂ } :: outer⟩ =
          .next ⟨applyPatches mem (linkedPatches tfs), ctx,
            { activeFr with label := e.target + 2, pos := 0, env := ρ₂' } :: outer⟩ b := by
        apply semStep_next.2; unfold step
        simp only [hQfn', hB', hposQ, ↓reduceDIte]
        simp only [rewriteBlockAt, hmatch, ht, shiftTermEdges, Term.edges, List.map_cons, List.map_nil,
          Term.setEdges]
        exact htkQ
      have hact' : ActivePosOk F fnId { activeFr with label := e.target, pos := 0, env := ρ₁' } :=
        ⟨hactFn, hltT, hb1', hact.2.2.2.1, fun _ _ _ _ => Nat.zero_le _⟩
      refine ⟨b.toNat, _, Sem.Star.single hstepQ, ?_, by simp⟩
      exact TrmcRel.active (helpers := []) (fun _ h => by cases h) hout hact' (fun _ => hactDsts)
        hvt hdisj hext' hdps' hiso'
  | br c w a b' t f =>
      simp only [ht] at hstep
      cases ha : a.eval activeFr.env with
      | none => simp [ha] at hstep
      | some va =>
          cases hb' : b'.eval activeFr.env with
          | none => simp [ha, hb'] at hstep
          | some vb =>
              simp only [ha, hb'] at hstep
              let ed := if c.holds w va vb then t else f
              obtain ⟨ρ₂', htkQ, ρ₁', rfl, hltT, hb1', hext', hdps'⟩ :=
                shift_takeEdge_sim hactB1 hext hdps (e := ed) hstep
              have hcondShift : (if c.holds w va vb = true then shiftEdge t else shiftEdge f) = shiftEdge ed := by
                dsimp only [ed]; cases c.holds w va vb <;> rfl
              have hstepQ : semStep Q
                  ⟨applyPatches mem (linkedPatches tfs), ctx,
                    { activeFr with label := activeFr.label + 2, env := ρ₂ } :: outer⟩ =
                  .next ⟨applyPatches mem (linkedPatches tfs), ctx,
                    { activeFr with label := ed.target + 2, pos := 0, env := ρ₂' } :: outer⟩ b := by
                apply semStep_next.2; unfold step
                simp only [hQfn', hB', hposQ, ↓reduceDIte]
                simp only [rewriteBlockAt, hmatch, ht, shiftTermEdges, Term.edges, List.map_cons, List.map_nil,
                  Term.setEdges, arg_eval_mono hext ha, arg_eval_mono hext hb', hcondShift]
                exact htkQ
              have hact' : ActivePosOk F fnId { activeFr with label := ed.target, pos := 0, env := ρ₁' } :=
                ⟨hactFn, hltT, hb1', hact.2.2.2.1, fun _ _ _ _ => Nat.zero_le _⟩
              refine ⟨b.toNat, _, Sem.Star.single hstepQ, ?_, by simp⟩
              exact TrmcRel.active (helpers := []) (fun _ h => by cases h) hout hact' (fun _ => hactDsts)
                hvt hdisj hext' hdps' hiso'
  | brOvf o x a b' ok ovf =>
      simp only [ht] at hstep
      cases ha : a.eval activeFr.env with
      | none => simp [ha] at hstep
      | some va =>
          cases hb' : b'.eval activeFr.env with
          | none => simp [ha, hb'] at hstep
          | some vb =>
              simp only [ha, hb'] at hstep
              let ed := if (o.eval va vb).2 then ovf else ok
              have hxLe : x ≤ maxVRegFunc F := termDef_le_maxVReg hB (by rw [ht]; exact List.mem_cons_self)
              have hb1x : EnvBelow (maxVRegFunc F) (activeFr.env.insert x (o.eval va vb).1) :=
                envBelow_insert hactB1 hxLe
              have hextx : EnvExtends (activeFr.env.insert x (o.eval va vb).1) (ρ₂.insert x (o.eval va vb).1) :=
                envExtends_insert hext
              have hdpsx : DpsRegsOk F (ρ₂.insert x (o.eval va vb).1) tfs :=
                dpsRegsOk_preserve
                  (env_get_insert_ne ρ₂ (Nat.ne_of_lt (Nat.lt_of_le_of_lt hxLe hf1)))
                  (env_get_insert_ne ρ₂ (Nat.ne_of_lt (Nat.lt_of_le_of_lt hxLe hf2)))
                  (env_get_insert_ne ρ₂ (Nat.ne_of_lt (Nat.lt_of_le_of_lt hxLe hf3))) hdps
              obtain ⟨ρ₂', htkQ, ρ₁', rfl, hltT, hb1', hext', hdps'⟩ :=
                shift_takeEdge_sim hb1x hextx hdpsx (e := ed) hstep
              have hcondShift : (if (o.eval va vb).2 = true then shiftEdge ovf else shiftEdge ok) = shiftEdge ed := by
                dsimp only [ed]; cases (o.eval va vb).2 <;> rfl
              have hstepQ : semStep Q
                  ⟨applyPatches mem (linkedPatches tfs), ctx,
                    { activeFr with label := activeFr.label + 2, env := ρ₂ } :: outer⟩ =
                  .next ⟨applyPatches mem (linkedPatches tfs), ctx,
                    { activeFr with label := ed.target + 2, pos := 0, env := ρ₂' } :: outer⟩ b := by
                apply semStep_next.2; unfold step
                simp only [hQfn', hB', hposQ, ↓reduceDIte]
                simp only [rewriteBlockAt, hmatch, ht, shiftTermEdges, Term.edges, List.map_cons, List.map_nil,
                  Term.setEdges, arg_eval_mono hext ha, arg_eval_mono hext hb', hcondShift]
                exact htkQ
              have hact' : ActivePosOk F fnId { activeFr with label := ed.target, pos := 0, env := ρ₁' } :=
                ⟨hactFn, hltT, hb1', hact.2.2.2.1, fun _ _ _ _ => Nat.zero_le _⟩
              refine ⟨b.toNat, _, Sem.Star.single hstepQ, ?_, by simp⟩
              exact TrmcRel.active (helpers := []) (fun _ h => by cases h) hout hact' (fun _ => hactDsts)
                hvt hdisj hext' hdps' hiso'
  | tail g as =>
      simp only [ht] at hstep
      cases hva : evalArgs activeFr.env as with
      | none => simp [hva] at hstep
      | some vs =>
          cases hen : enter P g vs with
          | none => simp [hva, hen] at hstep
          | some callee =>
              simp only [hva, hen, Option.bind_eq_bind, Option.bind_some, Step.next.injEq] at hstep
              obtain ⟨rfl, rfl⟩ := hstep
              have htailEq : g = fnId := by
                rw [ht] at htermChk
                simp only [Bool.and_eq_true, beq_iff_eq] at htermChk
                exact htermChk.1
              subst g
              unfold enter at hen
              simp only [hF, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff,
                Option.some.injEq] at hen
              obtain ⟨ρCallee, hbp, rfl⟩ := hen
              have hlen := bindParams_len hbp
              have hbCallee : EnvBelow (maxVRegFunc F) ρCallee :=
                bindParams_below (envBelow_empty _) (fun x hx => param_le_maxVReg hx) hbp
              obtain ⟨ρmid, hbpMid, hextMid, _⟩ := bindParams_mono (ρ₁ := {}) (ρ₂ := ρ₂) (fun _ _ h => by simp at h) hbp
              cases tfs with
              | nil =>
                  obtain ⟨hh0, ⟨hd0, hhd0⟩, ⟨hl0, hhl0⟩⟩ := hdps
                  have hevT : evalArgs ρ₂ (as ++ [.v fr.hasHead, .v fr.head, .v fr.hole]) =
                      some (vs ++ [0, hd0, hl0]) := by
                    rw [evalArgs_append, evalArgs_mono hext hva]
                    simp [fr, evalArgs, Arg.eval, hh0, hhd0, hhl0]
                  obtain ⟨hbp3, h1, h2, h3⟩ := bindParams_three_regs F ρmid 0 hd0 hl0
                  let ρ₂' := ((ρmid.insert fr.hasHead 0).insert fr.head hd0).insert fr.hole hl0
                  have hbpFull : bindParams ρ₂ (F.params ++ [fr.hasHead, fr.head, fr.hole])
                      (vs ++ [0, hd0, hl0]) = some ρ₂' := by
                    rw [bindParams_append ρ₂ F.params _ vs _ hlen, hbpMid]; exact hbp3
                  have hstepJ : semStep Q
                      ⟨applyPatches mem (linkedPatches []), ctx,
                        { activeFr with label := activeFr.label + 2, env := ρ₂ } :: outer⟩ =
                      .next ⟨applyPatches mem (linkedPatches []), ctx,
                        { fn := fnId, label := 1, pos := 0, env := ρ₂', dsts := [] } :: outer⟩ true := by
                    apply semStep_next.2; unfold step
                    simp only [hQfn', hB', hposQ, ↓reduceDIte]
                    simp only [rewriteBlockAt, hmatch, ht, beq_self_eq_true, ↓reduceIte]
                    unfold takeEdge
                    simp only [hevT, hblk1, hbpFull]
                    have hle : decide (1 ≤ activeFr.label + 2) = true := by simp
                    rw [hle, hactFn, hactDsts]
                  have hstepHdr := header_step hchk hF (mem := applyPatches mem (linkedPatches []))
                    (ctx := ctx) (ρ₂ := ρ₂') (outer := outer)
                  have hact' : ActivePosOk F fnId { fn := fnId, label := 0, pos := 0, env := ρCallee } :=
                    ⟨rfl, (Array.getElem?_eq_some_iff.1 hb0).1, hbCallee, (fun _ h => by cases h),
                      fun _ _ _ _ => Nat.zero_le _⟩
                  refine ⟨1, _, Sem.Star.charge hstepJ (Sem.Star.free hstepHdr (Sem.Star.refl _)), ?_, by simp⟩
                  exact TrmcRel.active (helpers := []) (fun _ h => by cases h) hout hact' (fun _ => rfl)
                    hvt hdisj (envExtends_insert_three F 0 hd0 hl0 hbCallee hextMid)
                    ⟨h1, ⟨hd0, h2⟩, ⟨hl0, h3⟩⟩ hiso'
              | cons tf rest =>
                  obtain ⟨hh1, hhd, hhl⟩ := hdps
                  have hevT : evalArgs ρ₂ (as ++ [.v fr.hasHead, .v fr.head, .v fr.hole]) =
                      some (vs ++ [1, outerCell (tf :: rest) 0, tf.holeAddr]) := by
                    rw [evalArgs_append, evalArgs_mono hext hva]
                    simp [fr, evalArgs, Arg.eval, hh1, hhd, hhl]
                  obtain ⟨hbp3, h1, h2, h3⟩ := bindParams_three_regs F ρmid 1 (outerCell (tf :: rest) 0) tf.holeAddr
                  let ρ₂' := ((ρmid.insert fr.hasHead 1).insert fr.head (outerCell (tf :: rest) 0)).insert fr.hole tf.holeAddr
                  have hbpFull : bindParams ρ₂ (F.params ++ [fr.hasHead, fr.head, fr.hole])
                      (vs ++ [1, outerCell (tf :: rest) 0, tf.holeAddr]) = some ρ₂' := by
                    rw [bindParams_append ρ₂ F.params _ vs _ hlen, hbpMid]; exact hbp3
                  have hstepJ : semStep Q
                      ⟨applyPatches mem (linkedPatches (tf :: rest)), ctx,
                        { activeFr with label := activeFr.label + 2, env := ρ₂ } :: outer⟩ =
                      .next ⟨applyPatches mem (linkedPatches (tf :: rest)), ctx,
                        { fn := fnId, label := 1, pos := 0, env := ρ₂', dsts := [] } :: outer⟩ true := by
                    apply semStep_next.2; unfold step
                    simp only [hQfn', hB', hposQ, ↓reduceDIte]
                    simp only [rewriteBlockAt, hmatch, ht, beq_self_eq_true, ↓reduceIte]
                    unfold takeEdge
                    simp only [hevT, hblk1, hbpFull]
                    have hle : decide (1 ≤ activeFr.label + 2) = true := by simp
                    rw [hle, hactFn, hactDsts]
                  have hstepHdr := header_step hchk hF (mem := applyPatches mem (linkedPatches (tf :: rest)))
                    (ctx := ctx) (ρ₂ := ρ₂') (outer := outer)
                  have hact' : ActivePosOk F fnId { fn := fnId, label := 0, pos := 0, env := ρCallee } :=
                    ⟨rfl, (Array.getElem?_eq_some_iff.1 hb0).1, hbCallee, (fun _ h => by cases h),
                      fun _ _ _ _ => Nat.zero_le _⟩
                  refine ⟨1, _, Sem.Star.charge hstepJ (Sem.Star.free hstepHdr (Sem.Star.refl _)), ?_, by simp⟩
                  exact TrmcRel.active (helpers := []) (fun _ h => by cases h) hout hact' (fun _ => rfl)
                    hvt hdisj (envExtends_insert_three F 1 _ _ hbCallee hextMid) ⟨h1, h2, h3⟩ hiso'
  | ret as =>
      have hlen1 : as.length = 1 := by simpa [ht, beq_iff_eq] using htermChk
      cases as with
      | nil => simp at hlen1
      | cons arg as' =>
          cases as' with
          | cons _ _ => simp at hlen1
          | nil =>
              simp only [ht] at hstep
              cases hva : evalArgs activeFr.env [arg] with
              | none => simp [hva] at hstep
              | some vals =>
                  have ⟨baseVal, hargEv, hvalsEq⟩ : ∃ baseVal, arg.eval activeFr.env = some baseVal ∧ vals = [baseVal] := by
                    simp only [evalArgs, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
                      Option.pure_def, Option.bind_some, Option.bind_eq_some_iff, Option.some.injEq] at hva
                    obtain ⟨v, hv, rfl⟩ := hva; exact ⟨v, hv, rfl⟩
                  subst hvalsEq
                  simp only [hva] at hstep
                  have hretDirect : (rewriteTrmcFunc fnId F).blocks[eb]? =
                      some { params := [], body := #[], term := .ret [arg], cold := B.cold } :=
                    rewriteTrmcFunc_ret_direct fnId F hB hmatch ht
                  have hretPatch : (rewriteTrmcFunc fnId F).blocks[eb + 1]? =
                      some { params := [],
                             body := #[Stmt.store .w64 { base := some (.v fr.hole), index := none, disp := 0 } arg],
                             term := .ret [.v fr.head],
                             cold := B.cold } :=
                    rewriteTrmcFunc_ret_patch fnId F hB hmatch ht
                  have hargEv2 : arg.eval ρ₂ = some baseVal := arg_eval_mono hext hargEv
                  have hevArg : evalArgs ρ₂ [arg] = some [baseVal] := evalArgs_mono hext hva
                  cases tfs with
                  | nil =>
                      simp only [List.map_nil, List.nil_append] at hstep hiso'
                      cases outer with
                      | nil => cases hstep
                      | cons caller restOut =>
                          cases hbp : bindParams caller.env caller.dsts [baseVal] with
                          | none => simp [hbp] at hstep
                          | some ρc =>
                              simp only [hbp, Step.next.injEq] at hstep; obtain ⟨rfl, rfl⟩ := hstep
                              have hh0 : ρ₂[fr.hasHead]? = some 0 := hdps.1
                              have hstepBr : semStep Q
                                  ⟨mem, ctx, { activeFr with label := activeFr.label + 2, env := ρ₂ } :: caller :: restOut⟩ =
                                  .next ⟨mem, ctx,
                                    { fn := fnId, label := eb, pos := 0, env := ρ₂, dsts := [] } :: caller :: restOut⟩ false := by
                                apply semStep_next.2; unfold step
                                simp only [hQfn', hB', hposQ, ↓reduceDIte]
                                simp only [rewriteBlockAt, hmatch, ht, Arg.eval, hh0]
                                have hcond : Cond.holds .eq .w64 0 0 = true := by decide
                                simp only [hcond, ↓reduceIte]
                                unfold takeEdge
                                simp only [evalArgs, List.mapM_nil, Option.pure_def, hretDirect, bindParams]
                                have hnotle : decide (eb ≤ activeFr.label + 2) = false :=
                                  decide_eq_false (Nat.not_le.2 (Nat.lt_of_lt_of_le (Nat.add_comm F.blocks.size 2 ▸ Nat.add_lt_add_right hact.2.1 2) (Nat.le_add_right _ _)))
                                rw [hnotle, hactFn, hactDsts]
                              have hstepRet : semStep Q
                                  ⟨mem, ctx,
                                    { fn := fnId, label := eb, pos := 0, env := ρ₂, dsts := [] } :: caller :: restOut⟩ =
                                  .next ⟨mem, ctx, { caller with env := ρc, dsts := [] } :: restOut⟩ false := by
                                apply semStep_next.2; unfold step
                                simp only [hQfn, hretDirect, Array.size_empty, Nat.not_lt_zero, ↓reduceDIte, hevArg, hbp]
                              have hout' : OuterOk fnId ({ caller with env := ρc, dsts := [] } :: restOut) := by
                                intro f hf; rcases List.mem_cons.1 hf with rfl | hf
                                · exact hout caller List.mem_cons_self
                                · exact hout f (List.mem_cons_of_mem _ hf)
                              exact ⟨0, _, Sem.Star.free hstepBr (Sem.Star.free hstepRet (Sem.Star.refl _)),
                                TrmcRel.outside hout' hiso', by simp⟩
                  | cons tf rest =>
                      obtain ⟨hh1, hhd, hhl⟩ := hdps
                      have hh1' : ρ₂[fr.hasHead]? = some 1 := hh1
                      have hhl' : ρ₂[fr.hole]? = some tf.holeAddr := hhl
                      have htfValid := hvt tf List.mem_cons_self
                      have htfDsts : tf.frame.dsts = [tf.site.retReg] := htfValid.2.2.2.1
                      simp only [List.map_cons, List.cons_append, htfDsts, bindParams, Step.next.injEq] at hstep
                      obtain ⟨rfl, rfl⟩ := hstep
                      have hstepBr : semStep Q
                          ⟨applyPatches mem (linkedPatches (tf :: rest)), ctx,
                            { activeFr with label := activeFr.label + 2, env := ρ₂ } :: outer⟩ =
                          .next ⟨applyPatches mem (linkedPatches (tf :: rest)), ctx,
                            { fn := fnId, label := eb + 1, pos := 0, env := ρ₂, dsts := [] } :: outer⟩ false := by
                        apply semStep_next.2; unfold step
                        simp only [hQfn', hB', hposQ, ↓reduceDIte]
                        simp only [rewriteBlockAt, hmatch, ht, Arg.eval, hh1']
                        have hcond : Cond.holds .eq .w64 1 0 = false := by decide
                        simp only [hcond, Bool.false_eq_true, ↓reduceIte]
                        unfold takeEdge
                        simp only [evalArgs, List.mapM_nil, Option.pure_def, hretPatch, bindParams]
                        have hnotle : decide (eb + 1 ≤ activeFr.label + 2) = false :=
                          decide_eq_false (Nat.not_le.2 (Nat.lt_of_lt_of_le (Nat.add_comm F.blocks.size 2 ▸ Nat.add_lt_add_right hact.2.1 2) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _))))
                        rw [hnotle, hactFn, hactDsts]
                      have htfW : X86.Memory.rangeAllowed mem.writable tf.holeAddr 8 = true :=
                        htfValid.2.2.2.2.2.2.2
                      have hwrOk := applyPatches_write64?_ok mem (linkedPatches (tf :: rest)) (v := baseVal) htfW
                      have hdisjPatch : ∀ p ∈ linkedPatches (tf :: rest), BytesDisjoint tf.holeAddr 8 p.1 8 := by
                        intro p hp
                        have hmem := mem_unwindPatches_addr tf.cellVal rest p hp
                        rw [List.mem_map] at hmem
                        obtain ⟨tf', htf', hp1⟩ := hmem
                        rw [← hp1]
                        exact hdisj.1 tf' htf'
                      have hmemEq : (applyPatches mem (linkedPatches (tf :: rest))).write .w64 tf.holeAddr baseVal =
                          applyPatches mem (unwindPatches baseVal (tf :: rest)) := by
                        rw [applyPatches_write_comm mem (linkedPatches (tf :: rest)) hdisjPatch]; rfl
                      have hstepStore : semStep Q
                          ⟨applyPatches mem (linkedPatches (tf :: rest)), ctx,
                            { fn := fnId, label := eb + 1, pos := 0, env := ρ₂, dsts := [] } :: outer⟩ =
                          .next ⟨applyPatches mem (unwindPatches baseVal (tf :: rest)), ctx,
                            { fn := fnId, label := eb + 1, pos := 1, env := ρ₂, dsts := [] } :: outer⟩ false := by
                        apply semStep_next.2; unfold step
                        simp only [hQfn, hretPatch, Array.size_singleton, Nat.zero_lt_one, ↓reduceDIte,
                          Array.getElem_singleton, Stmt.exec, Addr.eval, hhl', hargEv2,
                          Option.bind_eq_bind, Option.bind_some, dispWord_zero, UInt64.add_zero, hwrOk, hmemEq]
                      have hretBlk : ∃ b, (rewriteTrmcFunc fnId F).blocks[eb + 1]? = some b ∧
                          b.body.size = 1 ∧ b.term = .ret [.v (allocFresh F).head] :=
                        ⟨_, hretPatch, rfl, rfl⟩
                      exact ⟨0, _, Sem.Star.free hstepBr (Sem.Star.free hstepStore (Sem.Star.refl _)),
                        TrmcRel.unwindStore hout hvt hdisj hhd hretBlk hiso', by simp⟩
  | fail _ => simp [ht] at hstep
  | trap => simp [ht] at hstep

private theorem forward_next_unwindStore {P : Program} {fnId : FunId} {F : Func}
    (hF : P.funcs[fnId]? = some F)
    {mem : X86.Memory} {ctx : Word} {outer : List Frame}
    {tf : TrmcFrameData} {rest : List TrmcFrameData} {curVal : Word} {ρ₂ : Env} {retLbl : Label}
    {s₁' : State} {b : Bool}
    (hout : OuterOk fnId outer) (hvt : ∀ t ∈ tf :: rest, ValidTrmcFrame F fnId mem t)
    (hdisj : HolesPairwiseDisjoint (tf :: rest))
    (hhead : ρ₂[(allocFresh F).head]? = some (outerCell (tf :: rest) 0))
    (hretBlk : ∃ blk, (rewriteTrmcFunc fnId F).blocks[retLbl]? = some blk ∧ blk.body.size = 1 ∧ blk.term = .ret [.v (allocFresh F).head])
    (hiso : HoleIsolated P fnId ⟨mem, ctx, { tf.frame with env := tf.frame.env.insert tf.site.retReg curVal, dsts := [] } :: (rest.map (·.frame) ++ outer)⟩)
    (hst : semStep P ⟨mem, ctx, { tf.frame with env := tf.frame.env.insert tf.site.retReg curVal, dsts := [] } :: (rest.map (·.frame) ++ outer)⟩ = .next s₁' b) :
    ∃ c s₂', Sem.Star (semStep (trmcFuncInProgram P fnId))
        ⟨applyPatches mem (unwindPatches curVal (tf :: rest)), ctx,
          { fn := fnId, label := retLbl, pos := 1, env := ρ₂, dsts := [] } :: outer⟩ c s₂' ∧
      TrmcRel P fnId F s₁' s₂' ∧ b.toNat ≤ c := by
  have hstep := semStep_next.1 hst
  have hiso' := holeIsolated_step hiso hst
  obtain ⟨hfn, ⟨B, hB, hmatch⟩, hpos, _, _, hcell, hhole, htfW⟩ := hvt tf List.mem_cons_self
  have hspec := matchTrmcBlock_spec hmatch
  have hposLt : tf.site.prefixLen + 1 < B.body.size := by omega
  have hstoreStmt : B.body[tf.site.prefixLen + 1]'hposLt =
      .store .w64 { base := some (.v tf.site.cellReg), index := none, disp := tf.site.fieldOff } (.v tf.site.retReg) :=
    Option.some.inj ((Array.getElem?_eq_getElem hposLt).symm.trans hspec.2.2.2.1)
  have hneRC : tf.site.retReg ≠ tf.site.cellReg := hspec.2.2.2.2.2.1
  have hcellIns : (tf.frame.env.insert tf.site.retReg curVal)[tf.site.cellReg]? = some tf.cellVal := by
    rw [env_get_insert_ne _ hneRC]; exact hcell
  have hrvIns : (tf.frame.env.insert tf.site.retReg curVal)[tf.site.retReg]? = some curVal :=
    Std.HashMap.getElem?_insert_self
  have hwr : mem.write? .w64 tf.holeAddr curVal = .ok (mem.write .w64 tf.holeAddr curVal) :=
    applyPatches_write64?_ok mem [] htfW
  have hF' : P.funcs[tf.frame.fn]? = some F := by rw [hfn]; exact hF
  unfold step at hstep
  simp only [hF', hB, hpos, hposLt, ↓reduceDIte, hstoreStmt, Stmt.exec, Addr.eval, hcellIns, Arg.eval, hrvIns,
    Option.bind_eq_bind, Option.bind_some, UInt64.add_zero, ← hhole, hwr, Step.next.injEq] at hstep
  obtain ⟨rfl, rfl⟩ := hstep
  have hwrPerm : (mem.write .w64 tf.holeAddr curVal).writable = mem.writable := by
    simp [X86.Memory.write, X86.Stream.writeLittle_writable]
  have hvt' : ∀ t ∈ tf :: rest, ValidTrmcFrame F fnId (mem.write .w64 tf.holeAddr curVal) t :=
    fun t ht => validTrmcFrame_mem_writable hwrPerm (hvt t ht)
  exact ⟨0, _, Sem.Star.refl _, TrmcRel.unwindRet hout hvt' hdisj hhead hretBlk hiso', by simp⟩

private theorem forward_next_unwindRet {P : Program} {fnId : FunId} {F : Func}
    (hchk : checkTrmcFunc P fnId = true) (hF : P.funcs[fnId]? = some F)
    {mem : X86.Memory} {ctx : Word} {outer : List Frame}
    {tf : TrmcFrameData} {rest : List TrmcFrameData} {curVal : Word} {ρ₂ : Env} {retLbl : Label}
    {s₁' : State} {b : Bool}
    (hout : OuterOk fnId outer) (hvt : ∀ t ∈ tf :: rest, ValidTrmcFrame F fnId mem t)
    (hdisj : HolesPairwiseDisjoint (tf :: rest))
    (hhead : ρ₂[(allocFresh F).head]? = some (outerCell (tf :: rest) 0))
    (hretBlk : ∃ blk, (rewriteTrmcFunc fnId F).blocks[retLbl]? = some blk ∧ blk.body.size = 1 ∧ blk.term = .ret [.v (allocFresh F).head])
    (hiso : HoleIsolated P fnId ⟨mem, ctx, { tf.frame with pos := tf.site.prefixLen + 2, env := tf.frame.env.insert tf.site.retReg curVal, dsts := [] } :: (rest.map (·.frame) ++ outer)⟩)
    (hst : semStep P ⟨mem, ctx, { tf.frame with pos := tf.site.prefixLen + 2, env := tf.frame.env.insert tf.site.retReg curVal, dsts := [] } :: (rest.map (·.frame) ++ outer)⟩ = .next s₁' b) :
    ∃ c s₂', Sem.Star (semStep (trmcFuncInProgram P fnId))
        ⟨applyPatches mem (unwindPatches tf.cellVal rest), ctx,
          { fn := fnId, label := retLbl, pos := 1, env := ρ₂, dsts := [] } :: outer⟩ c s₂' ∧
      TrmcRel P fnId F s₁' s₂' ∧ b.toNat ≤ c := by
  let Q := trmcFuncInProgram P fnId
  have hQfn : Q.funcs[fnId]? = some (rewriteTrmcFunc fnId F) := trmcFunc_get_self hchk hF
  have hstep := semStep_next.1 hst
  have hiso' := holeIsolated_step hiso hst
  obtain ⟨hfn, ⟨B, hB, hmatch⟩, _, _, _, hcell, _, _⟩ := hvt tf List.mem_cons_self
  have hspec := matchTrmcBlock_spec hmatch
  have hnotLt : ¬ tf.site.prefixLen + 2 < B.body.size := by omega
  have hneRC : tf.site.retReg ≠ tf.site.cellReg := hspec.2.2.2.2.2.1
  have hcellIns : (tf.frame.env.insert tf.site.retReg curVal)[tf.site.cellReg]? = some tf.cellVal := by
    rw [env_get_insert_ne _ hneRC]; exact hcell
  unfold step at hstep
  simp only [hfn, hF, hB, hnotLt, ↓reduceDIte, hspec.2.2.2.2.1, evalArgs, List.mapM_cons, List.mapM_nil,
    Arg.eval, hcellIns, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at hstep
  cases rest with
  | cons tfNext rest' =>
      have hnextV := hvt tfNext (List.mem_cons_of_mem _ List.mem_cons_self)
      have hnextDsts : tfNext.frame.dsts = [tfNext.site.retReg] := hnextV.2.2.2.1
      simp only [List.map_cons, List.cons_append, hnextDsts, bindParams, Step.next.injEq] at hstep
      obtain ⟨rfl, rfl⟩ := hstep
      have hvt' : ∀ t ∈ tfNext :: rest', ValidTrmcFrame F fnId mem t :=
        fun t ht => hvt t (List.mem_cons_of_mem _ ht)
      exact ⟨0, _, Sem.Star.refl _, TrmcRel.unwindStore hout hvt' hdisj.2 hhead hretBlk hiso', by simp⟩
  | nil =>
      simp only [List.map_nil, List.nil_append] at hstep hiso'
      cases outer with
      | nil => cases hstep
      | cons caller restOut =>
          cases hbp : bindParams caller.env caller.dsts [tf.cellVal] with
          | none => simp [hbp] at hstep
          | some ρc =>
              simp only [hbp, Step.next.injEq] at hstep; obtain ⟨rfl, rfl⟩ := hstep
              obtain ⟨blk, hblk, hsz, hterm⟩ := hretBlk
              have hstepRet : semStep Q
                  ⟨mem, ctx, { fn := fnId, label := retLbl, pos := 1, env := ρ₂, dsts := [] } :: caller :: restOut⟩ =
                  .next ⟨mem, ctx, { caller with env := ρc, dsts := [] } :: restOut⟩ false := by
                apply semStep_next.2; unfold step
                simp only [hQfn, hblk, hsz, Nat.lt_irrefl, ↓reduceDIte, hterm,
                  evalArgs, List.mapM_cons, List.mapM_nil, Arg.eval, hhead, outerCell,
                  Option.bind_eq_bind, Option.bind_some, Option.pure_def, hbp]
              have hout' : OuterOk fnId ({ caller with env := ρc, dsts := [] } :: restOut) := by
                intro f hf; rcases List.mem_cons.1 hf with rfl | hf
                · exact hout caller List.mem_cons_self
                · exact hout f (List.mem_cons_of_mem _ hf)
              exact ⟨0, _, Sem.Star.single hstepRet, TrmcRel.outside hout' hiso', by simp⟩


private theorem takeEdge_not_done {G : Func} {s : State} {fr : Frame} {rest : List Frame}
    {ρ : Env} {e : Edge} {vals : List Word} {m' : X86.Memory} :
    takeEdge G s fr rest ρ e ≠ .done vals m' := by
  unfold takeEdge
  cases evalArgs ρ e.args <;> simp
  cases G.blocks[e.target]? <;> simp
  cases bindParams ρ _ _ <;> simp

private theorem takeEdge_not_fail {G : Func} {s : State} {fr : Frame} {rest : List Frame}
    {ρ : Env} {e : Edge} {res : Sem.Resource} :
    takeEdge G s fr rest ρ e ≠ .fail res := by
  unfold takeEdge
  cases evalArgs ρ e.args <;> simp
  cases G.blocks[e.target]? <;> simp
  cases bindParams ρ _ _ <;> simp

private theorem takeEdge_not_trap {G : Func} {s : State} {fr : Frame} {rest : List Frame}
    {ρ : Env} {e : Edge} :
    takeEdge G s fr rest ρ e ≠ .trap := by
  unfold takeEdge
  cases evalArgs ρ e.args <;> simp
  cases G.blocks[e.target]? <;> simp
  cases bindParams ρ _ _ <;> simp

private theorem step_done_inv {P : Program} {mem : X86.Memory} {ctx : Word} {fr : Frame}
    {rest : List Frame} {vals : List Word} {m' : X86.Memory}
    (hst : step P ⟨mem, ctx, fr :: rest⟩ = .done vals m') :
    ∃ G B as, P.funcs[fr.fn]? = some G ∧ G.blocks[fr.label]? = some B ∧
      ¬ fr.pos < B.body.size ∧ B.term = .ret as ∧ evalArgs fr.env as = some vals ∧
      rest = [] ∧ m' = mem := by
  unfold step at hst
  cases hG : P.funcs[fr.fn]? with
  | none => simp [hG] at hst
  | some G =>
      simp only [hG] at hst
      cases hB : G.blocks[fr.label]? with
      | none => simp [hB] at hst
      | some B =>
          simp only [hB] at hst
          by_cases hpos : fr.pos < B.body.size
          · simp only [hpos, ↓reduceDIte] at hst
            cases hs : B.body[fr.pos] with
            | call rs g as =>
                rw [hs] at hst; cases h : (evalArgs fr.env as >>= enter P g) <;> simp [h] at hst
            | assign x r =>
                rw [hs] at hst; cases h : Stmt.exec fr.env mem ctx (.assign x r) <;> simp [h] at hst
            | limb r1 r2 op =>
                rw [hs] at hst; cases h : Stmt.exec fr.env mem ctx (.limb r1 r2 op) <;> simp [h] at hst
            | store w m a =>
                rw [hs] at hst; cases h : Stmt.exec fr.env mem ctx (.store w m a) <;> simp [h] at hst
          · simp only [hpos, ↓reduceDIte] at hst
            cases ht : B.term with
            | jump e => rw [ht] at hst; exact absurd hst takeEdge_not_done
            | br c w a b' t f =>
                rw [ht] at hst
                cases ha : a.eval fr.env with
                | none => simp [ha] at hst
                | some va =>
                    cases hb' : b'.eval fr.env with
                    | none => simp [ha, hb'] at hst
                    | some vb => simp only [ha, hb'] at hst; exact absurd hst takeEdge_not_done
            | brOvf o x a b' ok ovf =>
                rw [ht] at hst
                cases ha : a.eval fr.env with
                | none => simp [ha] at hst
                | some va =>
                    cases hb' : b'.eval fr.env with
                    | none => simp [ha, hb'] at hst
                    | some vb => simp only [ha, hb'] at hst; exact absurd hst takeEdge_not_done
            | ret as =>
                rw [ht] at hst
                cases hva : evalArgs fr.env as with
                | none => simp [hva] at hst
                | some vs =>
                    simp only [hva] at hst
                    cases rest with
                    | nil =>
                        simp only [Step.done.injEq] at hst
                        obtain ⟨rfl, rfl⟩ := hst
                        exact ⟨G, B, as, rfl, hB, hpos, ht, hva, rfl, rfl⟩
                    | cons caller rest' =>
                        cases h : bindParams caller.env caller.dsts vs <;> simp [h] at hst
            | tail g as => rw [ht] at hst; cases h : (evalArgs fr.env as >>= enter P g) <;> simp [h] at hst
            | fail _ => simp [ht] at hst
            | trap => simp [ht] at hst

private theorem step_fail_inv {P : Program} {mem : X86.Memory} {ctx : Word} {fr : Frame}
    {rest : List Frame} {res : Sem.Resource}
    (hst : step P ⟨mem, ctx, fr :: rest⟩ = .fail res) :
    ∃ G B, P.funcs[fr.fn]? = some G ∧ G.blocks[fr.label]? = some B ∧
      ¬ fr.pos < B.body.size ∧ B.term = .fail res := by
  unfold step at hst
  cases hG : P.funcs[fr.fn]? with
  | none => simp [hG] at hst
  | some G =>
      simp only [hG] at hst
      cases hB : G.blocks[fr.label]? with
      | none => simp [hB] at hst
      | some B =>
          simp only [hB] at hst
          by_cases hpos : fr.pos < B.body.size
          · simp only [hpos, ↓reduceDIte] at hst
            cases hs : B.body[fr.pos] with
            | call rs g as =>
                rw [hs] at hst; cases h : (evalArgs fr.env as >>= enter P g) <;> simp [h] at hst
            | assign x r =>
                rw [hs] at hst; cases h : Stmt.exec fr.env mem ctx (.assign x r) <;> simp [h] at hst
            | limb r1 r2 op =>
                rw [hs] at hst; cases h : Stmt.exec fr.env mem ctx (.limb r1 r2 op) <;> simp [h] at hst
            | store w m a =>
                rw [hs] at hst; cases h : Stmt.exec fr.env mem ctx (.store w m a) <;> simp [h] at hst
          · simp only [hpos, ↓reduceDIte] at hst
            cases ht : B.term with
            | jump e => rw [ht] at hst; exact absurd hst takeEdge_not_fail
            | br c w a b' t f =>
                rw [ht] at hst
                cases ha : a.eval fr.env with
                | none => simp [ha] at hst
                | some va =>
                    cases hb' : b'.eval fr.env with
                    | none => simp [ha, hb'] at hst
                    | some vb => simp only [ha, hb'] at hst; exact absurd hst takeEdge_not_fail
            | brOvf o x a b' ok ovf =>
                rw [ht] at hst
                cases ha : a.eval fr.env with
                | none => simp [ha] at hst
                | some va =>
                    cases hb' : b'.eval fr.env with
                    | none => simp [ha, hb'] at hst
                    | some vb => simp only [ha, hb'] at hst; exact absurd hst takeEdge_not_fail
            | ret as =>
                rw [ht] at hst
                cases h : evalArgs fr.env as with
                | none => simp [h] at hst
                | some vs =>
                    simp only [h] at hst
                    cases rest with
                    | nil => simp at hst
                    | cons caller rest' => cases h2 : bindParams caller.env caller.dsts vs <;> simp [h2] at hst
            | tail g as => rw [ht] at hst; cases h : (evalArgs fr.env as >>= enter P g) <;> simp [h] at hst
            | fail r' => rw [ht] at hst; simp only [Step.fail.injEq] at hst; subst hst; exact ⟨G, B, rfl, hB, hpos, ht⟩
            | trap => simp [ht] at hst

private theorem step_trap_inv {P : Program} {mem : X86.Memory} {ctx : Word} {fr : Frame}
    {rest : List Frame}
    (hst : step P ⟨mem, ctx, fr :: rest⟩ = .trap) :
    ∃ G B, P.funcs[fr.fn]? = some G ∧ G.blocks[fr.label]? = some B ∧
      ¬ fr.pos < B.body.size ∧ B.term = .trap := by
  unfold step at hst
  cases hG : P.funcs[fr.fn]? with
  | none => simp [hG] at hst
  | some G =>
      simp only [hG] at hst
      cases hB : G.blocks[fr.label]? with
      | none => simp [hB] at hst
      | some B =>
          simp only [hB] at hst
          by_cases hpos : fr.pos < B.body.size
          · simp only [hpos, ↓reduceDIte] at hst
            cases hs : B.body[fr.pos] with
            | call rs g as =>
                rw [hs] at hst; cases h : (evalArgs fr.env as >>= enter P g) <;> simp [h] at hst
            | assign x r =>
                rw [hs] at hst; cases h : Stmt.exec fr.env mem ctx (.assign x r) <;> simp [h] at hst
            | limb r1 r2 op =>
                rw [hs] at hst; cases h : Stmt.exec fr.env mem ctx (.limb r1 r2 op) <;> simp [h] at hst
            | store w m a =>
                rw [hs] at hst; cases h : Stmt.exec fr.env mem ctx (.store w m a) <;> simp [h] at hst
          · simp only [hpos, ↓reduceDIte] at hst
            cases ht : B.term with
            | jump e => rw [ht] at hst; exact absurd hst takeEdge_not_trap
            | br c w a b' t f =>
                rw [ht] at hst
                cases ha : a.eval fr.env with
                | none => simp [ha] at hst
                | some va =>
                    cases hb' : b'.eval fr.env with
                    | none => simp [ha, hb'] at hst
                    | some vb => simp only [ha, hb'] at hst; exact absurd hst takeEdge_not_trap
            | brOvf o x a b' ok ovf =>
                rw [ht] at hst
                cases ha : a.eval fr.env with
                | none => simp [ha] at hst
                | some va =>
                    cases hb' : b'.eval fr.env with
                    | none => simp [ha, hb'] at hst
                    | some vb => simp only [ha, hb'] at hst; exact absurd hst takeEdge_not_trap
            | ret as =>
                rw [ht] at hst
                cases h : evalArgs fr.env as with
                | none => simp [h] at hst
                | some vs =>
                    simp only [h] at hst
                    cases rest with
                    | nil => simp at hst
                    | cons caller rest' => cases h2 : bindParams caller.env caller.dsts vs <;> simp [h2] at hst
            | tail g as => rw [ht] at hst; cases h : (evalArgs fr.env as >>= enter P g) <;> simp [h] at hst
            | fail _ => simp [ht] at hst
            | trap => exact ⟨G, B, rfl, hB, hpos, ht⟩

private theorem forward_final_outside {P : Program} {fnId : FunId}
    {s : State} {r : Sem.Result (List Word × X86.Memory)}
    (hout : OuterOk fnId s.stack)
    (hfin : Sem.Final (semStep P s) r) (hne : r ≠ .stuck) :
    ∃ c s₂' r', Sem.Star (semStep (trmcFuncInProgram P fnId)) s c s₂' ∧
      Sem.Final (semStep (trmcFuncInProgram P fnId) s₂') r' ∧
      Sem.Result.Refines Eq r r' := by
  let Q := trmcFuncInProgram P fnId
  cases s with | mk mem ctx stk =>
  cases hst : step P ⟨mem, ctx, stk⟩ with
  | next _ _ => rw [semStep_next.2 hst] at hfin; cases hfin
  | stuck =>
      have h' : semStep P ⟨mem, ctx, stk⟩ = .stuck := by simp [semStep, hst, Step.toSem]
      rw [h'] at hfin; cases hfin; exact absurd rfl hne
  | done vals m' =>
      rw [semStep_done.2 hst] at hfin; cases hfin
      cases stk with
      | nil => simp [step] at hst
      | cons fr rest =>
          obtain ⟨G, B, as, hG, hB, hpos, ht, hva, hnil, hmEq⟩ := step_done_inv hst
          subst hnil; subst m'
          have hQfr : Q.funcs[fr.fn]? = P.funcs[fr.fn]? := trmcFunc_get_ne (hout fr List.mem_cons_self)
          have hQst : step Q ⟨mem, ctx, [fr]⟩ = .done vals mem := by
            unfold step; simp only [hQfr, hG, hB, hpos, ↓reduceDIte, ht, hva]
          exact ⟨0, _, _, Sem.Star.refl _, semStep_done.2 hQst ▸ .done, Sem.Result.Refines.refl (fun _ => rfl)⟩
  | fail res =>
      rw [semStep_fail.2 hst] at hfin; cases hfin
      cases stk with
      | nil => simp [step] at hst
      | cons fr rest =>
          obtain ⟨G, B, hG, hB, hpos, ht⟩ := step_fail_inv hst
          have hQfr : Q.funcs[fr.fn]? = P.funcs[fr.fn]? := trmcFunc_get_ne (hout fr List.mem_cons_self)
          have hQst : step Q ⟨mem, ctx, fr :: rest⟩ = .fail res := by
            unfold step; simp only [hQfr, hG, hB, hpos, ↓reduceDIte, ht]
          exact ⟨0, _, _, Sem.Star.refl _, semStep_fail.2 hQst ▸ .fail, Sem.Result.Refines.refl (fun _ => rfl)⟩
  | trap =>
      rw [semStep_trap.2 hst] at hfin; cases hfin
      cases stk with
      | nil => simp [step] at hst
      | cons fr rest =>
          obtain ⟨G, B, hG, hB, hpos, ht⟩ := step_trap_inv hst
          have hQfr : Q.funcs[fr.fn]? = P.funcs[fr.fn]? := trmcFunc_get_ne (hout fr List.mem_cons_self)
          have hQst : step Q ⟨mem, ctx, fr :: rest⟩ = .trap := by
            unfold step; simp only [hQfr, hG, hB, hpos, ↓reduceDIte, ht]
          exact ⟨0, _, _, Sem.Star.refl _, semStep_trap.2 hQst ▸ .trap, Sem.Result.Refines.refl (fun _ => rfl)⟩

private theorem forward_final_active_helper {P : Program} {fnId : FunId} {F : Func}
    (hchk : checkTrmcFunc P fnId = true) (hF : P.funcs[fnId]? = some F)
    {mem : X86.Memory} {ctx : Word} {hfr : Frame} {hrest outer : List Frame}
    {activeFr : Frame} {ρ₂ : Env} {tfs : List TrmcFrameData}
    {r : Sem.Result (List Word × X86.Memory)}
    (hh : HelpersOk P fnId (hfr :: hrest))
    (hfin : Sem.Final (semStep P ⟨mem, ctx, (hfr :: hrest) ++ activeFr :: (tfs.map (·.frame) ++ outer)⟩) r)
    (hne : r ≠ .stuck) :
    ∃ c s₂' r', Sem.Star (semStep (trmcFuncInProgram P fnId))
        ⟨applyPatches mem (linkedPatches tfs), ctx,
          (hfr :: hrest) ++ { activeFr with label := activeFr.label + 2, env := ρ₂ } :: outer⟩ c s₂' ∧
      Sem.Final (semStep (trmcFuncInProgram P fnId) s₂') r' ∧
      Sem.Result.Refines Eq r r' := by
  let Q := trmcFuncInProgram P fnId
  have ⟨_, _, _, _, hnm⟩ := checkTrmcFunc_parts hchk hF
  have hhNe : hfr.fn ≠ fnId := helperSet_ne_self hnm (hh hfr List.mem_cons_self)
  have hQhf : Q.funcs[hfr.fn]? = P.funcs[hfr.fn]? := trmcFunc_get_ne hhNe
  simp only [List.cons_append] at hfin ⊢
  let sP : State := ⟨mem, ctx, hfr :: (hrest ++ activeFr :: (tfs.map (·.frame) ++ outer))⟩
  cases hst : step P sP with
  | next _ _ => rw [semStep_next.2 hst] at hfin; cases hfin
  | stuck =>
      have h' : semStep P sP = .stuck := by simp [semStep, hst, Step.toSem]
      rw [h'] at hfin; cases hfin; exact absurd rfl hne
  | done vals m' =>
      obtain ⟨_, _, _, _, _, _, _, _, hnil, _⟩ := step_done_inv hst
      cases hrest <;> simp at hnil
  | fail res =>
      rw [semStep_fail.2 hst] at hfin; cases hfin
      obtain ⟨G, B, hG, hB, hpos, ht⟩ := step_fail_inv hst
      have hQst : step Q ⟨applyPatches mem (linkedPatches tfs), ctx,
          hfr :: (hrest ++ { activeFr with label := activeFr.label + 2, env := ρ₂ } :: outer)⟩ = .fail res := by
        unfold step; simp only [hQhf, hG, hB, hpos, ↓reduceDIte, ht]
      exact ⟨0, _, _, Sem.Star.refl _, semStep_fail.2 hQst ▸ .fail, Sem.Result.Refines.refl (fun _ => rfl)⟩
  | trap =>
      rw [semStep_trap.2 hst] at hfin; cases hfin
      obtain ⟨G, B, hG, hB, hpos, ht⟩ := step_trap_inv hst
      have hQst : step Q ⟨applyPatches mem (linkedPatches tfs), ctx,
          hfr :: (hrest ++ { activeFr with label := activeFr.label + 2, env := ρ₂ } :: outer)⟩ = .trap := by
        unfold step; simp only [hQhf, hG, hB, hpos, ↓reduceDIte, ht]
      exact ⟨0, _, _, Sem.Star.refl _, semStep_trap.2 hQst ▸ .trap, Sem.Result.Refines.refl (fun _ => rfl)⟩

private theorem forward_final_active_self {P : Program} {fnId : FunId} {F : Func}
    (hchk : checkTrmcFunc P fnId = true) (hF : P.funcs[fnId]? = some F)
    {mem : X86.Memory} {ctx : Word} {outer : List Frame}
    {activeFr : Frame} {ρ₂ : Env} {tfs : List TrmcFrameData}
    {r : Sem.Result (List Word × X86.Memory)}
    (hact : ActivePosOk F fnId activeFr) (hactDsts : activeFr.dsts = [])
    (hext : EnvExtends activeFr.env ρ₂) (hdps : DpsRegsOk F ρ₂ tfs)
    (hfin : Sem.Final (semStep P ⟨mem, ctx, activeFr :: (tfs.map (·.frame) ++ outer)⟩) r)
    (hne : r ≠ .stuck) :
    ∃ c s₂' r', Sem.Star (semStep (trmcFuncInProgram P fnId))
        ⟨applyPatches mem (linkedPatches tfs), ctx,
          { activeFr with label := activeFr.label + 2, env := ρ₂ } :: outer⟩ c s₂' ∧
      Sem.Final (semStep (trmcFuncInProgram P fnId) s₂') r' ∧
      Sem.Result.Refines Eq r r' := by
  let Q := trmcFuncInProgram P fnId
  let fr := allocFresh F
  have ⟨_, _, _, hblks, _⟩ := checkTrmcFunc_parts hchk hF
  have hQfn : Q.funcs[fnId]? = some (rewriteTrmcFunc fnId F) := trmcFunc_get_self hchk hF
  have hactFn : activeFr.fn = fnId := hact.1
  have hQfn' : Q.funcs[activeFr.fn]? = some (rewriteTrmcFunc fnId F) := by rw [hactFn]; exact hQfn
  let eb := extraBaseOf fnId F activeFr.label
  have hebGe : 2 + F.blocks.size ≤ eb := by simp only [eb, extraBaseOf]; omega
  let sP : State := ⟨mem, ctx, activeFr :: (tfs.map (·.frame) ++ outer)⟩
  cases hst : step P sP with
  | next _ _ => rw [semStep_next.2 hst] at hfin; cases hfin
  | stuck =>
      have h' : semStep P sP = .stuck := by simp [semStep, hst, Step.toSem]
      rw [h'] at hfin; cases hfin; exact absurd rfl hne
  | done vals m' =>
      rw [semStep_done.2 hst] at hfin; cases hfin
      obtain ⟨G, B, as, hG, hB, hpos, ht, hva, hnil, hmEq⟩ := step_done_inv hst
      rw [hactFn, hF] at hG; simp only [Option.some.injEq] at hG; subst G; subst m'
      cases hmatch : matchTrmcBlock fnId F.params.length B with
      | some site =>
          have hposLe := hact.2.2.2.2 B site hB hmatch
          have hspec := matchTrmcBlock_spec hmatch
          omega
      | none =>
          have hBchk := hblks activeFr.label B hB
          have hlen1 : as.length = 1 := by
            have h := (checkBlockForTrmc_none hBchk hmatch).2
            simpa [ht, beq_iff_eq] using h
          cases as with
          | nil => simp at hlen1
          | cons arg as' =>
              cases as' with
              | cons _ _ => simp at hlen1
              | nil =>
                  have ⟨baseVal, hvsEq⟩ : ∃ baseVal, vals = [baseVal] := by
                    simp only [evalArgs, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
                      Option.pure_def, Option.bind_some, Option.bind_eq_some_iff, Option.some.injEq] at hva
                    obtain ⟨v, _, rfl⟩ := hva; exact ⟨v, rfl⟩
                  subst hvsEq
                  cases tfs with
                  | cons _ _ => simp at hnil
                  | nil =>
                      cases outer with
                      | cons _ _ => simp at hnil
                      | nil =>
                          have hB' : (rewriteTrmcFunc fnId F).blocks[activeFr.label + 2]? =
                              some (rewriteBlockAt fnId F.params.length fr activeFr.label eb B) :=
                            rewriteTrmcFunc_block_shift fnId F hB
                          have hretDirect : (rewriteTrmcFunc fnId F).blocks[eb]? =
                              some { params := [], body := #[], term := .ret [arg], cold := B.cold } :=
                            rewriteTrmcFunc_ret_direct fnId F hB hmatch ht
                          have hbodyEq := rewriteBlockAt_none_body (fr := fr) (idx := activeFr.label) (extraBase := eb) hmatch
                          have hposQ : ¬ activeFr.pos < (rewriteBlockAt fnId F.params.length fr activeFr.label eb B).body.size := by
                            rw [hbodyEq]; exact hpos
                          have hh0 : ρ₂[fr.hasHead]? = some 0 := hdps.1
                          have hevArg : evalArgs ρ₂ [arg] = some [baseVal] := evalArgs_mono hext hva
                          have hstepBr : semStep Q
                              ⟨mem, ctx, [{ activeFr with label := activeFr.label + 2, env := ρ₂ }]⟩ =
                              .next ⟨mem, ctx,
                                [{ fn := fnId, label := eb, pos := 0, env := ρ₂, dsts := [] }]⟩ false := by
                            apply semStep_next.2; unfold step
                            simp only [hQfn', hB', hposQ, ↓reduceDIte]
                            simp only [rewriteBlockAt, hmatch, ht, Arg.eval, hh0]
                            have hcond : Cond.holds .eq .w64 0 0 = true := by decide
                            simp only [hcond, ↓reduceIte]
                            unfold takeEdge
                            simp only [evalArgs, List.mapM_nil, Option.pure_def, hretDirect, bindParams]
                            have hnotle : decide (eb ≤ activeFr.label + 2) = false :=
                              decide_eq_false (Nat.not_le.2 (Nat.lt_of_lt_of_le (Nat.add_comm F.blocks.size 2 ▸ Nat.add_lt_add_right hact.2.1 2) (Nat.le_add_right _ _)))
                            rw [hnotle, hactFn, hactDsts]
                          have hQdone : step Q
                              ⟨mem, ctx, [{ fn := fnId, label := eb, pos := 0, env := ρ₂, dsts := [] }]⟩ =
                              .done [baseVal] mem := by
                            unfold step
                            simp only [hQfn, hretDirect, Array.size_empty, Nat.not_lt_zero, ↓reduceDIte, hevArg]
                          exact ⟨0, _, _, Sem.Star.free hstepBr (Sem.Star.refl _),
                            semStep_done.2 hQdone ▸ .done, Sem.Result.Refines.refl (fun _ => rfl)⟩
  | fail res =>
      rw [semStep_fail.2 hst] at hfin; cases hfin
      obtain ⟨G, B, hG, hB, hpos, ht⟩ := step_fail_inv hst
      rw [hactFn, hF] at hG; simp only [Option.some.injEq] at hG; subst G
      cases hmatch : matchTrmcBlock fnId F.params.length B with
      | some site =>
          have hposLe := hact.2.2.2.2 B site hB hmatch
          have hspec := matchTrmcBlock_spec hmatch
          omega
      | none =>
          have hB' : (rewriteTrmcFunc fnId F).blocks[activeFr.label + 2]? =
              some (rewriteBlockAt fnId F.params.length fr activeFr.label eb B) :=
            rewriteTrmcFunc_block_shift fnId F hB
          have hbodyEq := rewriteBlockAt_none_body (fr := fr) (idx := activeFr.label) (extraBase := eb) hmatch
          have hposQ : ¬ activeFr.pos < (rewriteBlockAt fnId F.params.length fr activeFr.label eb B).body.size := by
            rw [hbodyEq]; exact hpos
          have hQst : step Q ⟨applyPatches mem (linkedPatches tfs), ctx,
              { activeFr with label := activeFr.label + 2, env := ρ₂ } :: outer⟩ = .fail res := by
            unfold step
            simp only [hQfn', hB', hposQ, ↓reduceDIte]
            simp only [rewriteBlockAt, hmatch, ht, shiftTermEdges, Term.edges, List.map_nil, Term.setEdges]
          exact ⟨0, _, _, Sem.Star.refl _, semStep_fail.2 hQst ▸ .fail, Sem.Result.Refines.refl (fun _ => rfl)⟩
  | trap =>
      rw [semStep_trap.2 hst] at hfin; cases hfin
      obtain ⟨G, B, hG, hB, hpos, ht⟩ := step_trap_inv hst
      rw [hactFn, hF] at hG; simp only [Option.some.injEq] at hG; subst G
      cases hmatch : matchTrmcBlock fnId F.params.length B with
      | some site =>
          have hposLe := hact.2.2.2.2 B site hB hmatch
          have hspec := matchTrmcBlock_spec hmatch
          omega
      | none =>
          have hB' : (rewriteTrmcFunc fnId F).blocks[activeFr.label + 2]? =
              some (rewriteBlockAt fnId F.params.length fr activeFr.label eb B) :=
            rewriteTrmcFunc_block_shift fnId F hB
          have hbodyEq := rewriteBlockAt_none_body (fr := fr) (idx := activeFr.label) (extraBase := eb) hmatch
          have hposQ : ¬ activeFr.pos < (rewriteBlockAt fnId F.params.length fr activeFr.label eb B).body.size := by
            rw [hbodyEq]; exact hpos
          have hQst : step Q ⟨applyPatches mem (linkedPatches tfs), ctx,
              { activeFr with label := activeFr.label + 2, env := ρ₂ } :: outer⟩ = .trap := by
            unfold step
            simp only [hQfn', hB', hposQ, ↓reduceDIte]
            simp only [rewriteBlockAt, hmatch, ht, shiftTermEdges, Term.edges, List.map_nil, Term.setEdges]
          exact ⟨0, _, _, Sem.Star.refl _, semStep_trap.2 hQst ▸ .trap, Sem.Result.Refines.refl (fun _ => rfl)⟩

private theorem forward_final_unwindStore {P : Program} {fnId : FunId} {F : Func}
    (hF : P.funcs[fnId]? = some F)
    {mem : X86.Memory} {ctx : Word} {outer : List Frame}
    {tf : TrmcFrameData} {rest : List TrmcFrameData} {curVal : Word}
    {r : Sem.Result (List Word × X86.Memory)}
    (hvt : ∀ t ∈ tf :: rest, ValidTrmcFrame F fnId mem t)
    (hfin : Sem.Final (semStep P ⟨mem, ctx, { tf.frame with env := tf.frame.env.insert tf.site.retReg curVal, dsts := [] } :: (rest.map (·.frame) ++ outer)⟩) r) :
    False := by
  obtain ⟨hfn, ⟨B, hB, hmatch⟩, hpos, _, _, hcell, hhole, htfW⟩ := hvt tf List.mem_cons_self
  have hspec := matchTrmcBlock_spec hmatch
  have hposLt : tf.site.prefixLen + 1 < B.body.size := by omega
  have hstoreStmt : B.body[tf.site.prefixLen + 1]'hposLt =
      .store .w64 { base := some (.v tf.site.cellReg), index := none, disp := tf.site.fieldOff } (.v tf.site.retReg) :=
    Option.some.inj ((Array.getElem?_eq_getElem hposLt).symm.trans hspec.2.2.2.1)
  have hneRC : tf.site.retReg ≠ tf.site.cellReg := hspec.2.2.2.2.2.1
  have hcellIns : (tf.frame.env.insert tf.site.retReg curVal)[tf.site.cellReg]? = some tf.cellVal := by
    rw [env_get_insert_ne _ hneRC]; exact hcell
  have hrvIns : (tf.frame.env.insert tf.site.retReg curVal)[tf.site.retReg]? = some curVal :=
    Std.HashMap.getElem?_insert_self
  have hwr : mem.write? .w64 tf.holeAddr curVal = .ok (mem.write .w64 tf.holeAddr curVal) :=
    applyPatches_write64?_ok mem [] htfW
  have hF' : P.funcs[tf.frame.fn]? = some F := by rw [hfn]; exact hF
  have hstNext : step P ⟨mem, ctx,
      { tf.frame with env := tf.frame.env.insert tf.site.retReg curVal, dsts := [] } ::
      (rest.map (·.frame) ++ outer)⟩ =
      .next ⟨mem.write .w64 tf.holeAddr curVal, ctx,
        { tf.frame with pos := tf.site.prefixLen + 2, env := tf.frame.env.insert tf.site.retReg curVal, dsts := [] } ::
        (rest.map (·.frame) ++ outer)⟩ false := by
    unfold step
    simp only [hF', hB, hpos, hposLt, ↓reduceDIte, hstoreStmt, Stmt.exec, Addr.eval, hcellIns, Arg.eval, hrvIns,
      Option.bind_eq_bind, Option.bind_some, UInt64.add_zero, ← hhole, hwr]
  rw [semStep_next.2 hstNext] at hfin
  cases hfin

private theorem forward_final_unwindRet {P : Program} {fnId : FunId} {F : Func}
    (hchk : checkTrmcFunc P fnId = true) (hF : P.funcs[fnId]? = some F)
    {mem : X86.Memory} {ctx : Word} {outer : List Frame}
    {tf : TrmcFrameData} {rest : List TrmcFrameData} {curVal : Word} {ρ₂ : Env} {retLbl : Label}
    {r : Sem.Result (List Word × X86.Memory)}
    (hvt : ∀ t ∈ tf :: rest, ValidTrmcFrame F fnId mem t)
    (hhead : ρ₂[(allocFresh F).head]? = some (outerCell (tf :: rest) 0))
    (hretBlk : ∃ blk, (rewriteTrmcFunc fnId F).blocks[retLbl]? = some blk ∧ blk.body.size = 1 ∧ blk.term = .ret [.v (allocFresh F).head])
    (hfin : Sem.Final (semStep P ⟨mem, ctx, { tf.frame with pos := tf.site.prefixLen + 2, env := tf.frame.env.insert tf.site.retReg curVal, dsts := [] } :: (rest.map (·.frame) ++ outer)⟩) r)
    (hne : r ≠ .stuck) :
    ∃ c s₂' r', Sem.Star (semStep (trmcFuncInProgram P fnId))
        ⟨applyPatches mem (unwindPatches tf.cellVal rest), ctx,
          { fn := fnId, label := retLbl, pos := 1, env := ρ₂, dsts := [] } :: outer⟩ c s₂' ∧
      Sem.Final (semStep (trmcFuncInProgram P fnId) s₂') r' ∧
      Sem.Result.Refines Eq r r' := by
  let Q := trmcFuncInProgram P fnId
  have hQfn : Q.funcs[fnId]? = some (rewriteTrmcFunc fnId F) := trmcFunc_get_self hchk hF
  obtain ⟨hfn, ⟨B, hB, hmatch⟩, _, _, _, hcell, _, _⟩ := hvt tf List.mem_cons_self
  have hspec := matchTrmcBlock_spec hmatch
  have hnotLt : ¬ tf.site.prefixLen + 2 < B.body.size := by omega
  have hneRC : tf.site.retReg ≠ tf.site.cellReg := hspec.2.2.2.2.2.1
  have hcellIns : (tf.frame.env.insert tf.site.retReg curVal)[tf.site.cellReg]? = some tf.cellVal := by
    rw [env_get_insert_ne _ hneRC]; exact hcell
  have hF' : P.funcs[tf.frame.fn]? = some F := by rw [hfn]; exact hF
  let frRet : Frame :=
    { tf.frame with pos := tf.site.prefixLen + 2, env := tf.frame.env.insert tf.site.retReg curVal, dsts := [] }
  cases rest with
  | cons tfNext rest' =>
      have hnextV := hvt tfNext (List.mem_cons_of_mem _ List.mem_cons_self)
      have hnextDsts : tfNext.frame.dsts = [tfNext.site.retReg] := hnextV.2.2.2.1
      have hstNext : step P ⟨mem, ctx, frRet :: ((tfNext :: rest').map (·.frame) ++ outer)⟩ =
          .next ⟨mem, ctx,
            { tfNext.frame with env := tfNext.frame.env.insert tfNext.site.retReg tf.cellVal, dsts := [] } ::
            (rest'.map (·.frame) ++ outer)⟩ false := by
        unfold step
        simp only [frRet, hF', hB, hnotLt, ↓reduceDIte, hspec.2.2.2.2.1, evalArgs, List.mapM_cons, List.mapM_nil,
          Arg.eval, hcellIns, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          List.map_cons, List.cons_append, hnextDsts, bindParams]
      rw [semStep_next.2 hstNext] at hfin; cases hfin
  | nil =>
      simp only [List.map_nil, List.nil_append] at hfin
      cases outer with
      | cons caller restOut =>
          cases hbp : bindParams caller.env caller.dsts [tf.cellVal] with
          | some ρc =>
              have hstNext : step P ⟨mem, ctx, frRet :: caller :: restOut⟩ =
                  .next ⟨mem, ctx, { caller with env := ρc, dsts := [] } :: restOut⟩ false := by
                unfold step
                simp only [frRet, hF', hB, hnotLt, ↓reduceDIte, hspec.2.2.2.2.1, evalArgs, List.mapM_cons, List.mapM_nil,
                  Arg.eval, hcellIns, Option.bind_eq_bind, Option.bind_some, Option.pure_def, hbp]
              rw [semStep_next.2 hstNext] at hfin; cases hfin
          | none =>
              have hstStuck : step P ⟨mem, ctx, frRet :: caller :: restOut⟩ = .stuck := by
                unfold step
                simp only [frRet, hF', hB, hnotLt, ↓reduceDIte, hspec.2.2.2.2.1, evalArgs, List.mapM_cons, List.mapM_nil,
                  Arg.eval, hcellIns, Option.bind_eq_bind, Option.bind_some, Option.pure_def, hbp]
              have h' : semStep P ⟨mem, ctx, frRet :: caller :: restOut⟩ = .stuck := by
                simp [semStep, hstStuck, Step.toSem]
              rw [h'] at hfin; cases hfin; exact absurd rfl hne
      | nil =>
          have hstDone : step P ⟨mem, ctx, [frRet]⟩ = .done [tf.cellVal] mem := by
            unfold step
            simp only [frRet, hF', hB, hnotLt, ↓reduceDIte, hspec.2.2.2.2.1, evalArgs, List.mapM_cons, List.mapM_nil,
              Arg.eval, hcellIns, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
          rw [semStep_done.2 hstDone] at hfin; cases hfin
          obtain ⟨blk, hblk, hsz, hterm⟩ := hretBlk
          have hQdone : step Q ⟨mem, ctx, [{ fn := fnId, label := retLbl, pos := 1, env := ρ₂, dsts := [] }]⟩ =
              .done [tf.cellVal] mem := by
            unfold step
            simp only [hQfn, hblk, hsz, Nat.lt_irrefl, ↓reduceDIte, hterm,
              evalArgs, List.mapM_cons, List.mapM_nil, Arg.eval, hhead, outerCell,
              Option.bind_eq_bind, Option.bind_some, Option.pure_def]
          exact ⟨0, _, _, Sem.Star.refl _, semStep_done.2 hQdone ▸ .done, Sem.Result.Refines.refl (fun _ => rfl)⟩
/-- **Main TRMC `PotentialForward` diagram** (`mult = 1`, `pot = 0`):
every non-stuck step of `P` is matched by `trmcFuncInProgram P fnId` with exact
clock parity (`b.toNat ≤ c`) and exact final value/memory equality (`Eq`). -/
theorem trmcFunc_forward {P : Program} {fnId : FunId} {F : Func}
    (hchk : checkTrmcFunc P fnId = true) (hF : P.funcs[fnId]? = some F) :
    PotentialForward (semStep P) (semStep (trmcFuncInProgram P fnId)) Eq (TrmcRel P fnId F)
      (fun _ _ => 0) 1 := by
  refine ⟨Nat.zero_lt_one, ?_, ?_⟩
  · intro s₁ s₁' s₂ b hrel hst
    left
    cases hrel with
    | outside hout hiso =>
        obtain ⟨c, s₂', hstar, hrel', hc⟩ := forward_next_outside hchk hF hout hiso hst
        exact ⟨c, s₂', hstar, hrel', by omega⟩
    | @active mem ctx helpers outer activeFr ρ₂ tfs hh hout hact hdsts0 hvt hdisj hext hdps hiso =>
        cases helpers with
        | cons hfr hrest =>
            obtain ⟨c, s₂', hstar, hrel', hc⟩ :=
              forward_next_active_helper hchk hF hh hout hact hvt hdisj hext hdps hiso hst
            exact ⟨c, s₂', hstar, hrel', by omega⟩
        | nil =>
            simp only [List.nil_append] at hiso hst ⊢
            cases hB : F.blocks[activeFr.label]? with
            | none =>
                have hstep := semStep_next.1 hst
                unfold step at hstep; simp [hact.1, hF, hB] at hstep
            | some B =>
                cases hmatch : matchTrmcBlock fnId F.params.length B with
                | some site =>
                    obtain ⟨c, s₂', hstar, hrel', hc⟩ :=
                      forward_next_active_self_trmc hchk hF hout hact (hdsts0 rfl) hvt hdisj hext hdps hB hmatch hiso hst
                    exact ⟨c, s₂', hstar, hrel', by omega⟩
                | none =>
                    by_cases hpos : activeFr.pos < B.body.size
                    · obtain ⟨c, s₂', hstar, hrel', hc⟩ :=
                        forward_next_active_self_nontrmc_stmt hchk hF hout hact (hdsts0 rfl) hvt hdisj hext hdps hB hmatch hpos hiso hst
                      exact ⟨c, s₂', hstar, hrel', by omega⟩
                    · obtain ⟨c, s₂', hstar, hrel', hc⟩ :=
                        forward_next_active_self_nontrmc_term hchk hF hout hact (hdsts0 rfl) hvt hdisj hext hdps hB hmatch hpos hiso hst
                      exact ⟨c, s₂', hstar, hrel', by omega⟩
    | unwindStore hout hvt hdisj hhead hretBlk hiso =>
        obtain ⟨c, s₂', hstar, hrel', hc⟩ := forward_next_unwindStore hF hout hvt hdisj hhead hretBlk hiso hst
        exact ⟨c, s₂', hstar, hrel', by omega⟩
    | unwindRet hout hvt hdisj hhead hretBlk hiso =>
        obtain ⟨c, s₂', hstar, hrel', hc⟩ := forward_next_unwindRet hchk hF hout hvt hdisj hhead hretBlk hiso hst
        exact ⟨c, s₂', hstar, hrel', by omega⟩
  · intro s₁ s₂ r hrel hfin hne
    left
    cases hrel with
    | outside hout _ => exact forward_final_outside hout hfin hne
    | @active mem ctx helpers outer activeFr ρ₂ tfs hh _ hact hdsts0 _ _ hext hdps _ =>
        cases helpers with
        | cons hfr hrest => exact forward_final_active_helper hchk hF hh hfin hne
        | nil =>
            simp only [List.nil_append] at hfin ⊢
            exact forward_final_active_self hchk hF hact (hdsts0 rfl) hext hdps hfin hne
    | unwindStore _ hvt _ _ _ _ => exact absurd (forward_final_unwindStore hF hvt hfin) id
    | unwindRet _ hvt _ hhead hretBlk _ => exact forward_final_unwindRet hchk hF hvt hhead hretBlk hfin hne

/-! ## Section 7: End-to-end `trmcFunc_sim` and `trmcProgram_sim` (`Sem.Sim Eq id`) -/

/-- **Single-function certified TRMC simulation (`trmcFunc_sim`)**:
rewriting `fnId` via `trmcFuncInProgram P fnId` simulates `P` with exact value/memory
equality (`Eq`) and zero clock overhead (`id`) whenever `HoleIsolated P fnId` holds
at the initial state. -/
theorem trmcFunc_sim (P : Program) (fnId : FunId) (args : List Word) (mem : X86.Memory) (ctx : Word)
    (hiso : ∀ s₀, State.initial P args mem ctx = some s₀ → HoleIsolated P fnId s₀) :
    Sem.Sim Eq id
      (fun k => Lir.eval P k args mem ctx)
      (fun k => Lir.eval (trmcFuncInProgram P fnId) k args mem ctx) := by
  by_cases hchk : checkTrmcFunc P fnId = true
  · cases hF : P.funcs[fnId]? with
    | none =>
        unfold checkTrmcFunc at hchk; simp [hF] at hchk
    | some F =>
        cases hinit : State.initial P args mem ctx with
        | none =>
            refine ⟨fun k _ => ⟨0, by simp [Lir.eval, hinit]; exact .stuck⟩,
              fun k hk => by simp [Lir.eval, hinit] at hk⟩
        | some s₁ =>
            have hiso0 := hiso s₁ hinit
            have hinit' := hinit
            unfold State.initial at hinit'
            simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hinit'
            obtain ⟨fr₁, hen₁, rfl⟩ := hinit'
            have hQmain : (trmcFuncInProgram P fnId).main = P.main := by
              unfold trmcFuncInProgram; simp only [hchk, ↓reduceIte]; split <;> rfl
            have hfwd := trmcFunc_forward hchk hF
            by_cases hmain : P.main = fnId
            · unfold enter at hen₁
              rw [hmain, hF] at hen₁
              simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.some.injEq] at hen₁
              obtain ⟨ρ₁, hbp, rfl⟩ := hen₁
              obtain ⟨ρEntry, ρ₂, hQen, htramp, hext, hdps⟩ := trampoline_steps hchk hF
                (mem := mem) (ctx := ctx) (outer := []) hbp
              have hinitQ : State.initial (trmcFuncInProgram P fnId) args mem ctx =
                  some ⟨mem, ctx, [{ fn := fnId, label := 0, pos := 0, env := ρEntry, dsts := [] }]⟩ := by
                unfold State.initial
                simp only [hQmain, hmain, hQen, Option.bind_eq_bind, Option.bind_some]
              have ⟨_, ⟨b0, hb0, _⟩, _, _, _⟩ := checkTrmcFunc_parts hchk hF
              have hb1 : EnvBelow (maxVRegFunc F) ρ₁ :=
                bindParams_below (envBelow_empty _) (fun x hx => param_le_maxVReg hx) hbp
              have hact : ActivePosOk F fnId { fn := fnId, label := 0, pos := 0, env := ρ₁ } :=
                ⟨rfl, (Array.getElem?_eq_some_iff.1 hb0).1, hb1, (fun _ h => by cases h),
                  fun _ _ _ _ => Nat.zero_le _⟩
              have hrel : TrmcRel P fnId F
                  ⟨mem, ctx, [{ fn := fnId, label := 0, pos := 0, env := ρ₁, dsts := [] }]⟩
                  ⟨mem, ctx, [{ fn := fnId, label := 2, pos := 0, env := ρ₂, dsts := [] }]⟩ :=
                TrmcRel.active (helpers := []) (tfs := []) (outer := [])
                  (fun _ h => by cases h) (fun _ h => by cases h) hact (fun _ => rfl)
                  (fun _ h => by cases h) trivial hext hdps hiso0
              have hrunsQ : Sem.Runs (semStep (trmcFuncInProgram P fnId))
                  ⟨mem, ctx, [{ fn := fnId, label := 2, pos := 0, env := ρ₂, dsts := [] }]⟩
                  (fun k => Lir.eval (trmcFuncInProgram P fnId) k args mem ctx) :=
                fun k => (runs_eval hinitQ k).of_star htramp
              have hsim := hfwd.sim (initPot := 0) hrel (Nat.le_refl 0) (runs_eval hinit) hrunsQ
              have hfun : (fun k => 1 * k + 0) = id := by funext k; simp
              rwa [hfun] at hsim
            · have hQen : enter (trmcFuncInProgram P fnId) P.main args = some fr₁ := by
                unfold enter at hen₁ ⊢; rwa [trmcFunc_get_ne hmain]
              have hinitQ : State.initial (trmcFuncInProgram P fnId) args mem ctx =
                  some ⟨mem, ctx, [fr₁]⟩ := by
                unfold State.initial; rw [hQmain, hQen]; rfl
              have hfrFn : fr₁.fn = P.main := by
                unfold enter at hen₁
                simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hen₁
                obtain ⟨_, _, _, _, rfl⟩ := hen₁; rfl
              have hout : OuterOk fnId [fr₁] := by
                intro f hf; rw [List.mem_singleton] at hf; rw [hf, hfrFn]; exact hmain
              have hsim := hfwd.sim (initPot := 0) (TrmcRel.outside hout hiso0) (Nat.le_refl 0)
                (runs_eval hinit) (runs_eval hinitQ)
              have hfun : (fun k => 1 * k + 0) = id := by funext k; simp
              rwa [hfun] at hsim
  · have : trmcFuncInProgram P fnId = P := by
      unfold trmcFuncInProgram; simp [hchk]
    rw [this]
    exact sim_eq_refl _

/-- Fold-step `HoleIsolated` obligation for whole-program `trmcProgram`. -/
def ProgramHoleIsolated (P : Program) (args : List Word) (mem : X86.Memory) (ctx : Word) : Prop :=
  ∀ i < P.funcs.size,
    let Pi := (List.range i).foldl trmcFuncInProgram P
    ∀ s₀, State.initial Pi args mem ctx = some s₀ → HoleIsolated Pi i s₀

/-- **Whole-program certified TRMC simulation (`trmcProgram_sim`)**:
`trmcProgram P` simulates `P` with exact value/memory equality (`Eq`) and zero clock
overhead (`id`) whenever `ProgramHoleIsolated P args mem ctx` holds. -/
theorem trmcProgram_sim (P : Program) (args : List Word) (mem : X86.Memory) (ctx : Word)
    (hiso : ProgramHoleIsolated P args mem ctx) :
    Sem.Sim Eq id
      (fun k => Lir.eval P k args mem ctx)
      (fun k => Lir.eval (trmcProgram P) k args mem ctx) := by
  have aux : ∀ n ≤ P.funcs.size,
      Sem.Sim Eq id
        (fun k => Lir.eval P k args mem ctx)
        (fun k => Lir.eval ((List.range n).foldl trmcFuncInProgram P) k args mem ctx) := by
    intro n
    induction n with
    | zero => intro _; exact sim_eq_refl _
    | succ k ih =>
        intro hk
        rw [List.range_succ, List.foldl_append]
        simp only [List.foldl_cons, List.foldl_nil]
        have h1 := ih (by omega)
        have h2 := trmcFunc_sim ((List.range k).foldl trmcFuncInProgram P) k args mem ctx (hiso k (by omega))
        exact sim_eq_comp (eval_mono _ args mem ctx) h1 h2
  exact aux P.funcs.size (Nat.le_refl _)

end IxCC.Lir.Opt.Trmc

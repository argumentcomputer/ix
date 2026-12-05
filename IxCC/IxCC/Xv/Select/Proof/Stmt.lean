import IxCC.Xv.Select.Proof.Shift

/-!
# Statement rules

`StmtOk c st st' s is`: the instructions `is` selected for the Lir statement
`s` (an assignment or a store) at the current site extend the selection
state with folds of the site, and, wherever `s` runs from `ρ` and `mem` to
`ρ'` and `mem'` (with the folded statements' values pending, and the Xv
environment holding the Lir values of the registers the instructions read),
they run from `σ` and `mem` to `mem'`, give each register `s` defines its
Lir value, and change no other register below the first fresh one.

- `selectBin_ok`, `selectAssign_ok`: each assignment rule (`AssignOk`).
- `selectStore_ok`: rule 8's address (folded unless the fold would reach a
  protected context cell) with `mov m, r` or `mov m, imm`; a store writes the
  low `w` bytes of its value, so an immediate with the same low bits is
  exact (`write?_congr`).
- `selectCall_spec`: a call's arguments in registers, immediates
  materialized before it.
-/

namespace IxCC.Xv.Select.Proof

open IxCC.Lir (VReg Word Env)
open IxCC.X86 (Width)
open IxCC.Xv.Select

/-! ## Stores write the low bytes -/


theorem byte_trunc {w : Width} {v v' : Word} (h : w.truncate v = w.truncate v') {k : Nat} (hk : k < w.bytes) :
    (v >>> UInt64.ofNat (8 * k)).toUInt8 = (v' >>> UInt64.ofNat (8 * k)).toUInt8 := by
  have hbits : w.bits = 8 * w.bytes := by cases w <;> rfl
  have hb8 : w.bytes ≤ 8 := by cases w <;> decide
  have hb : ∀ j, j < w.bits → v.toBitVec.getLsbD j = v'.toBitVec.getLsbD j := by
    intro j hj
    have := congrArg (fun z : Word => z.toBitVec.getLsbD j) h
    simp only [X86.Encode.truncate_bits, BitVec.getLsbD_setWidth] at this
    have hj64 : j < 64 := by omega
    simpa [hj, hj64] using this
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hmod : (UInt64.ofNat (8 * k)).toBitVec.toNat % 64 = 8 * k := by
    simp; omega
  simp only [UInt64.toBitVec_toUInt8, BitVec.getLsbD_setWidth, UInt64.toBitVec_shiftRight,
    BitVec.ushiftRight_eq', BitVec.toNat_umod, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
  have e : (UInt64.ofNat (8 * k)).toBitVec.toNat % BitVec.toNat (64 : BitVec 64) = 8 * k := by
    simp; omega
  rw [e]
  exact hb _ (by omega)

theorem writeLittle_congr (mem : X86.Memory) (addr v v' : Word) :
    ∀ n, (∀ k < n, (v >>> UInt64.ofNat (8 * k)).toUInt8 = (v' >>> UInt64.ofNat (8 * k)).toUInt8) →
      mem.writeLittle addr v n = mem.writeLittle addr v' n
  | 0, _ => rfl
  | n + 1, h => by
      simp only [X86.Memory.writeLittle]
      rw [writeLittle_congr mem addr v v' n (fun k hk => h k (by omega)), h n (by omega)]

theorem write?_congr {mem : X86.Memory} {w : Width} {addr v v' : Word} (h : w.truncate v = w.truncate v') :
    mem.write? w addr v = mem.write? w addr v' := by
  unfold X86.Memory.write? X86.Memory.write
  rw [writeLittle_congr mem addr v v' w.bytes (fun k hk => byte_trunc h hk)]

/-! ## Binary operations and assignments -/

theorem selectBin_ok {i : Nat} {x : VReg} {o : Lir.BinOp} {w : Width} {a b : Lir.Arg} {c : Ctx} {st st' : St}
    {is : List (Inst VReg)} (hi : c.pos = i) (h : selectBin i x o w a b c st = .ok (is, st')) :
    AssignOk c st st' x (.bin o w a b) is := by
  unfold selectBin at h
  cases o
  · exact selectAlu_ok (.inl rfl) hi h
  · exact selectAlu_ok (.inr (.inl rfl)) hi h
  · exact selectAlu_ok (.inr (.inr (.inl rfl))) hi h
  · exact selectAlu_ok (.inr (.inr (.inr (.inl rfl)))) hi h
  · exact selectAlu_ok (.inr (.inr (.inr (.inr rfl)))) hi h
  · exact selectMul_ok hi h
  · exact selectShift_ok (.inl rfl) h
  · exact selectShift_ok (.inr (.inl rfl)) h
  · exact selectShift_ok (.inr (.inr rfl)) h
  · exact selectRotate_ok (.inl rfl) h
  · exact selectRotate_ok (.inr rfl) h
  · exact selectDiv_ok (rem := false) hi h
  · exact selectDiv_ok (rem := true) hi h

theorem selectAssign_ok {i : Nat} {x : VReg} {r : Lir.Rhs} {c : Ctx} {st st' : St} {is : List (Inst VReg)}
    (hi : c.pos = i) (h : selectAssign i x r c st = .ok (is, st')) : AssignOk c st st' x r is := by
  unfold selectAssign at h
  cases r with
  | arg a =>
    cases a with
    | v a =>
      sel_simp [Option.some.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact move_ok
    | imm k => exact movImm_ok h
  | bin o w a b => exact selectBin_ok hi h
  | load w e m => exact selectLoad_ok h
  | addr m => exact lea_ok h
  | select cond w a b t f => exact selectSelect_ok hi h
  | test cond w a b => exact selectTest_ok h
  | bsr64 a => exact selectBsr64_ok h

/-! ## Stores -/

/-- The store row once the address is chosen, as in `Select.Rules`. -/
def storeTail (w : X86.Width) (am : Amode VReg) (a : Lir.Arg) : SelM (List (Inst VReg)) :=
  match a with
  | .v y => do
      fire "store.reg"
      return [.op (row .mov w .MR) [] [.m am, .r y]]
  | .imm k =>
      match immFull? w k with
      | some c => do
          fire "store.imm"
          return [.op (row .mov w .MI) [] [.m am, .i c]]
      | none => do
          let (t, pre) ← materialize k
          fire "store.reg"
          return pre ++ [.op (row .mov w .MR) [] [.m am, .r t]]

theorem storeTail_ok {w : Width} {am : Amode VReg} {a : Lir.Arg} {c : Ctx} {st st' : St} {is : List (Inst VReg)}
    (h : storeTail w am a c st = .ok (is, st')) :
    st.next ≤ st'.next ∧ st'.consumed = st.consumed ∧ (∀ u ∈ am.regs, u ∈ readsOf is) ∧
      (∀ u ∈ a.uses, u ∈ readsOf is) ∧
      ∀ σ mem mem' ctx addr va, am.evalV σ ctx = some addr → a.eval σ = some va → (∀ u ∈ am.regs, u < st.next) →
        mem.write? w addr va = .ok mem' →
        ∃ σ', execSeq σ mem ctx is = some (σ', mem') ∧ ∀ u, u < st.next → σ'[u]? = σ[u]? := by
  unfold storeTail at h
  cases a with
  | v y =>
    sel_simp [Option.some.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨by simp, by simp, fun u hu => by simp [Inst.uses, xargsRegs, XArg.regs, hu],
      fun u hu => by simp [uses_v] at hu; simp [Inst.uses, xargsRegs, XArg.regs, hu], ?_⟩
    intro σ mem mem' ctx addr va hm hy _ hw
    exact ⟨σ, by rw [execSeq_singleton]; exact exec_storeR w hm hy hw, fun _ _ => rfl⟩
  | imm k =>
    cases hf : immFull? w k with
    | some c' =>
      sel_simp [hf] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨by simp, by simp, fun u hu => by simp [Inst.uses, xargsRegs, XArg.regs, hu],
        fun u hu => by simp [Lir.Arg.uses, Lir.Arg.vreg?] at hu, ?_⟩
      intro σ mem mem' ctx addr va hm hk _ hw
      simp only [Lir.Arg.eval, Option.some.injEq] at hk
      subst hk
      have hw' : mem.write? w addr c' = .ok mem' := by rw [write?_congr (immFull?_low hf)]; exact hw
      exact ⟨σ, by rw [execSeq_singleton]; exact exec_storeI w c' hm hw', fun _ _ => rfl⟩
    | none =>
      sel_simp [hf] at h
      rw [bind_ok] at h
      obtain ⟨⟨t, pre⟩, st₁, h₁, h⟩ := h
      sel_simp [Option.some.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨rfl, hn₁, hc₁, hr₁, hv₁⟩ := materialize_spec h₁
      refine ⟨by simp [hn₁], by simp [hc₁], fun u hu => by simp [hr₁, Inst.uses, xargsRegs, XArg.regs, hu],
        fun u hu => by simp [Lir.Arg.uses, Lir.Arg.vreg?] at hu, ?_⟩
      intro σ mem mem' ctx addr va hm hk hlow hw
      simp only [Lir.Arg.eval, Option.some.injEq] at hk
      subst hk
      have hm' : am.evalV (σ.insert st.next k) ctx = some addr :=
        evalV_congr (fun u hu v hv => by rw [insert_ne (by have := hlow u hu; vomega)]; exact hv) hm
      refine ⟨σ.insert st.next k, ?_, insert_below (Nat.le_refl _)⟩
      rw [execSeq_append (hv₁ σ mem ctx), execSeq_singleton]
      exact exec_storeR w hm' (by simp) hw


/-- What the instructions selected for a statement other than a call
guarantee. -/
def StmtOk (c : Ctx) (st st' : St) (s : Lir.Stmt) (is : List (Inst VReg)) : Prop :=
  Ext c st st' ∧ ∀ N (ρ σ ρ' : Env) mem mem' ctx, CtxLow c N → N ≤ st.next → (∀ u ∈ s.uses, u < N) →
    (∀ u ∈ s.defs, u < N) → s.exec ρ mem ctx = some (ρ', mem') → Pend c st st' ρ mem ctx →
    Agree N (readsOf is) ρ σ →
    ∃ σ', execSeq σ mem ctx is = some (σ', mem') ∧
      ∀ u, u < st.next → (u ∈ s.defs → σ'[u]? = ρ'[u]?) ∧ (u ∉ s.defs → σ'[u]? = σ[u]?)

theorem AssignOk.stmt {c : Ctx} {st st' : St} {x : VReg} {r : Lir.Rhs} {is : List (Inst VReg)}
    (h : AssignOk c st st' x r is) : StmtOk c st st' (.assign x r) is := by
  refine ⟨h.1, fun N ρ σ ρ' mem mem' ctx hcl hN hu hd hx hp hag => ?_⟩
  simp only [Lir.Stmt.exec, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hx
  obtain ⟨v, hv, rfl, rfl⟩ := hx
  obtain ⟨σ', he, hxv, hu'⟩ := h.2 N ρ σ mem ctx v hcl hN (hd x (by simp [Lir.Stmt.defs]))
    (fun u hu'' => hu u (by simpa [Lir.Stmt.uses] using hu'')) hv hp hag
  refine ⟨σ', he, fun u hlt => ⟨fun hmem => ?_, fun hmem => hu' u hlt (by simpa [Lir.Stmt.defs] using hmem)⟩⟩
  simp only [Lir.Stmt.defs, List.mem_singleton] at hmem
  subst hmem
  simp [hxv]

theorem selectStore_ok {w : Width} {m : Lir.Addr} {a : Lir.Arg} {c : Ctx} {st st' : St} {is : List (Inst VReg)}
    (h : selectStore w m a c st = .ok (is, st')) : StmtOk c st st' (.store w m a) is := by
  have fin : ∀ (am : Amode VReg) (st₂ : St), Ext c st st₂ → st₂.next = st.next →
      (∀ N, CtxLow c N → (∀ u ∈ m.uses, u < N) → ∀ u ∈ am.regs, u < N) →
      (∀ (ρ : Env) mem ctx addr, m.eval ρ ctx = some addr → Pend c st st₂ ρ mem ctx → am.evalV ρ ctx = some addr) →
      storeTail w am a c st₂ = .ok (is, st') → StmtOk c st st' (.store w m a) is := by
    intro am st₂ hext hn hlow hval ht
    obtain ⟨hn₃, hc₃, hram, hra, hv₃⟩ := storeTail_ok ht
    refine ⟨hext.trans (Ext.of_le hn₃ hc₃), fun N ρ σ ρ' mem mem' ctx hcl hN hu hd hx hp hag => ?_⟩
    simp only [Lir.Stmt.exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at hx
    obtain ⟨addr, haddr, va, hva, hx⟩ := hx
    split at hx
    · rename_i mem'' hw
      simp only [Option.some.injEq, Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      have hmu : ∀ u ∈ m.uses, u < N := fun u hu' => hu u (by simp [Lir.Stmt.uses, hu'])
      have hau : ∀ u ∈ a.uses, u < N := fun u hu' => hu u (by simp [Lir.Stmt.uses, hu'])
      have hσm := hag.amode hram (hlow N hcl hmu) (hval ρ mem ctx addr haddr (hp.left (Ext.of_le hn₃ hc₃)))
      have hσa := hag.arg hra hau hva
      obtain ⟨σ', he, hab⟩ := hv₃ σ mem mem'' ctx addr va hσm hσa
        (fun u hu' => by rw [hn]; exact Nat.lt_of_lt_of_le (hlow N hcl hmu u hu') hN) hw
      exact ⟨σ', he, fun u hlt => ⟨fun hmem => by simp [Lir.Stmt.defs] at hmem,
        fun _ => hab u (by rw [hn]; exact hlt)⟩⟩
    · cases hx
  -- the address without folding
  have plain : ∀ {am : Amode VReg}, (Lin.ofAddr m).encode = some am → storeTail w am a c st = .ok (is, st') →
      StmtOk c st st' (.store w m a) is := fun he h =>
    fin _ st (Ext.refl c _) rfl (fun N _ hm => encode_low he (linLow_ofAddr hm))
      (fun ρ mem ctx addr hm _ => encode_val he (by rw [linVal_ofAddr]; exact hm)) h
  unfold selectStore at h
  rw [bind_ok] at h
  obtain ⟨⟨l, used⟩, st₁, h₁, h⟩ := h
  obtain ⟨rfl, hF⟩ := foldLin_spec h₁
  simp only at h
  cases he : l.encode with
  | some am =>
    by_cases hp : am.hitsProtectedCtx w.bytes = true
    · sel_simp [he, hp] at h
      cases he' : (Lin.ofAddr m).encode with
      | some am' =>
        sel_simp [he'] at h
        exact plain he' h
      | none =>
        sel_simp [he'] at h
        rw [bind_ok] at h
        obtain ⟨am', st₂, h₂, -⟩ := h
        exact absurd h₂ unsupported_ne
    · sel_simp [he, hp] at h
      rw [bind_ok] at h
      obtain ⟨u, st₂, h₂, h⟩ := h
      sel_simp [Option.some.injEq] at h
      obtain ⟨hn₂, hc₂⟩ := commitFold_spec h₂
      exact fin am st₂ (hF.ext hn₂ hc₂) hn₂ (fun N hcl hm => encode_low he (hF.low N hcl (linLow_ofAddr hm)))
        (fun ρ mem ctx addr hm hp' => encode_val he (hF.val ρ mem ctx addr (hF.pend hc₂ hp')
          (by rw [linVal_ofAddr]; exact hm))) h
  | none =>
    sel_simp [he] at h
    cases he' : (Lin.ofAddr m).encode with
    | some am' =>
      sel_simp [he'] at h
      exact plain he' h
    | none =>
      sel_simp [he'] at h
      rw [bind_ok] at h
      obtain ⟨am', st₂, h₂, -⟩ := h
      exact absurd h₂ unsupported_ne

/-! ## Multi-result limb primitives -/

private theorem limb_result {n : Nat} {r1 r2 : VReg} {v1 v2 : Word} {ρ σ σ' : Env}
    (h : ∀ u, u < n → σ'[u]? = ((σ.insert r1 v1).insert r2 v2)[u]?) :
    ∀ u, u < n → (u ∈ [r1, r2] → σ'[u]? = ((ρ.insert r1 v1).insert r2 v2)[u]?) ∧
      (u ∉ [r1, r2] → σ'[u]? = σ[u]?) := by
  intro u hlt
  rw [h u hlt]
  constructor
  · intro hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · by_cases h12 : r2 = u
      · subst h12; simp
      · rw [insert_ne h12, insert_ne h12]; simp
    · simp
  · intro hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hmem
    rw [insert_ne (Ne.symm hmem.2), insert_ne (Ne.symm hmem.1)]

private theorem zero_lt_iff_ne (vc : Word) :
    (if (0 : Word) < vc then (1 : Word) else 0) = UInt64.ofNat (if vc == 0 then 0 else 1) := by
  by_cases h : vc = 0
  · subst h; decide
  · have hlt : (0 : Word) < vc := by
      rw [UInt64.lt_iff_toNat_lt]
      have : vc.toNat ≠ 0 := fun h0 => h (UInt64.toNat_inj.mp (by simpa using h0))
      simp; omega
    have hbeq : (vc == 0) = false := beq_false_of_ne h
    simp [hlt, hbeq]

private theorem addCarry_cout (va vb vc : Word) :
    let cin : Nat := if vc == 0 then 0 else 1
    ((0 : Word) + (if va + vb < va then 1 else 0)) +
        (if va + vb + UInt64.ofNat cin < va + vb then 1 else 0) =
      if 2 ^ 64 ≤ va.toNat + vb.toNat + cin then 1 else 0 := by
  intro cin
  have ha := va.toNat_lt_size
  have hb := vb.toNat_lt_size
  have hcin : cin = 0 ∨ cin = 1 := by simp only [cin]; split <;> simp
  simp only [UInt64.size] at ha hb
  rcases hcin with h0 | h1
  · simp only [h0, show UInt64.ofNat 0 = (0 : Word) from rfl]
    simp only [UInt64.zero_add, UInt64.add_zero]
    by_cases hov : 2 ^ 64 ≤ va.toNat + vb.toNat
    · have h1 : va + vb < va := by
        simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_add]; omega
      simp [hov, h1]
    · have h1 : ¬ (va + vb < va) := by
        simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_add]; omega
      simp [hov, h1]
  · simp only [h1, show UInt64.ofNat 1 = (1 : Word) from rfl]
    have h1n : (1 : Word).toNat = 1 := rfl
    by_cases hov1 : 2 ^ 64 ≤ va.toNat + vb.toNat
    · have hlt1 : va + vb < va := by
        simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_add]; omega
      have hlt2 : ¬ (va + vb + (1 : Word) < va + vb) := by
        simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, h1n]; omega
      have hov : 2 ^ 64 ≤ va.toNat + vb.toNat + 1 := by omega
      simp [hlt1, hlt2, hov]
    · have hlt1 : ¬ (va + vb < va) := by
        simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_add]; omega
      by_cases hov2 : 2 ^ 64 ≤ va.toNat + vb.toNat + 1
      · have hlt2 : va + vb + (1 : Word) < va + vb := by
          simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, h1n]; omega
        simp [hlt1, hlt2, hov2]
      · have hlt2 : ¬ (va + vb + (1 : Word) < va + vb) := by
          simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, h1n]; omega
        simp [hlt1, hlt2, hov2]

private theorem subBorrow_bout (va vb vc : Word) :
    let bin : Nat := if vc == 0 then 0 else 1
    ((0 : Word) + (if va < vb then 1 else 0)) +
        (if va - vb < va - vb - UInt64.ofNat bin then 1 else 0) =
      if va.toNat < vb.toNat + bin then 1 else 0 := by
  intro bin
  have ha := va.toNat_lt_size
  have hb := vb.toNat_lt_size
  have hbin : bin = 0 ∨ bin = 1 := by simp only [bin]; split <;> simp
  simp only [UInt64.size] at ha hb
  rcases hbin with h0 | h1
  · simp only [h0, show UInt64.ofNat 0 = (0 : Word) from rfl]
    have hlt2 : ¬ (va - vb < va - vb - (0 : Word)) := by simp
    simp only [hlt2, ↓reduceIte, UInt64.zero_add, UInt64.add_zero]
    by_cases hlt1 : va.toNat < vb.toNat
    · have hlt1' : va < vb := UInt64.lt_iff_toNat_lt.mpr hlt1
      simp [hlt1, hlt1']
    · have hlt1' : ¬ (va < vb) := fun h => hlt1 (UInt64.lt_iff_toNat_lt.mp h)
      simp [hlt1, hlt1']
  · simp only [h1, show UInt64.ofNat 1 = (1 : Word) from rfl]
    have h1n : (1 : Word).toNat = 1 := rfl
    by_cases hlt1 : va.toNat < vb.toNat
    · have hlt1' : va < vb := UInt64.lt_iff_toNat_lt.mpr hlt1
      have hlt2 : ¬ (va - vb < va - vb - (1 : Word)) := by
        simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub, h1n]; omega
      have hbo : va.toNat < vb.toNat + 1 := by omega
      simp [hlt1', hlt2, hbo]
    · have hlt1' : ¬ (va < vb) := fun h => hlt1 (UInt64.lt_iff_toNat_lt.mp h)
      by_cases heq : va.toNat = vb.toNat
      · have hlt2 : va - vb < va - vb - (1 : Word) := by
          simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub, h1n]; omega
        have hbo : va.toNat < vb.toNat + 1 := by omega
        simp [hlt1', hlt2, hbo]
      · have hlt2 : ¬ (va - vb < va - vb - (1 : Word)) := by
          simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub, h1n]; omega
        have hbo : ¬ (va.toNat < vb.toNat + 1) := by omega
        simp [hlt1', hlt2, hbo]

private theorem addCarry_cout_zero (va vb : Word) :
    (if va + vb < va then (1 : Word) else 0) = if 2 ^ 64 ≤ va.toNat + vb.toNat then 1 else 0 := by
  have h := addCarry_cout va vb 0
  simpa using h

private theorem addCarry_cout_one (va vb : Word) :
    (if va + vb + 1 ≤ va then (1 : Word) else 0) = if 2 ^ 64 ≤ va.toNat + vb.toNat + 1 then 1 else 0 := by
  have ha := va.toNat_lt_size
  have hb := vb.toNat_lt_size
  have h1n : (1 : Word).toNat = 1 := rfl
  simp only [UInt64.size] at ha hb
  by_cases hov : 2 ^ 64 ≤ va.toNat + vb.toNat + 1
  · have hle : va + vb + 1 ≤ va := by
      simp only [UInt64.le_iff_toNat_le, UInt64.toNat_add, h1n]; omega
    simp [hov, hle]
  · have hle : ¬ (va + vb + 1 ≤ va) := by
      simp only [UInt64.le_iff_toNat_le, UInt64.toNat_add, h1n]; omega
    simp [hov, hle]

private theorem addCarry_cout_b (va vb vc : Word) :
    let cin : Nat := if vc == 0 then 0 else 1
    ((0 : Word) + (if va + vb < vb then 1 else 0)) +
        (if va + vb + UInt64.ofNat cin < va + vb then 1 else 0) =
      if 2 ^ 64 ≤ va.toNat + vb.toNat + cin then 1 else 0 := by
  have h := addCarry_cout vb va vc
  simpa [UInt64.add_comm vb va, Nat.add_comm vb.toNat va.toNat] using h

private theorem addCarry_cout_bzero (va vc : Word) :
    let cin : Nat := if vc == 0 then 0 else 1
    (0 : Word) + (if va + UInt64.ofNat cin < va then 1 else 0) =
      if 2 ^ 64 ≤ va.toNat + 0 + cin then 1 else 0 := by
  have h := addCarry_cout va 0 vc
  simpa [UInt64.add_zero] using h

private theorem subBorrow_bout_zero (va vb : Word) :
    (if va < vb then (1 : Word) else 0) = if va.toNat < vb.toNat then 1 else 0 := by
  simp only [UInt64.lt_iff_toNat_lt]

private theorem subBorrow_bout_one (va vb : Word) :
    (if va ≤ vb then (1 : Word) else 0) = if va.toNat < vb.toNat + 1 then 1 else 0 := by
  have h : va ≤ vb ↔ va.toNat < vb.toNat + 1 := by
    simp only [UInt64.le_iff_toNat_le]; omega
  simp [h]

private theorem subBorrow_bout_bzero (va vc : Word) :
    let bin : Nat := if vc == 0 then 0 else 1
    (0 : Word) + (if va < va - UInt64.ofNat bin then 1 else 0) =
      if va.toNat < 0 + bin then 1 else 0 := by
  have h := subBorrow_bout va 0 vc
  simpa [UInt64.sub_zero, UInt64.not_lt_zero] using h

private theorem exec_lea_add_disp {ρ : Env} {mem : X86.Memory} {ctx : Word} {x a : VReg} {va vb : Word}
    {d : Int32} (ha : ρ[a]? = some va) (hd : X86.signExtend32 d.toUInt32 = vb) :
    Inst.exec ρ mem ctx (.op leaRow [x] [.m { base := some (.r a), disp := d }]) =
      some (ρ.insert x (va + vb), mem) := by
  have hev : ({ base := some (.r a), disp := d } : Amode VReg).evalV ρ ctx = some (va + vb) := by
    simp [Amode.evalV, ha, hd, UInt64.add_zero]
  exact exec_lea hev

private theorem addCarryImmDisp?_some {b : Lir.Arg} {d : Int32} (h : addCarryImmDisp? b = some d) :
    ∃ kb, b = .imm kb ∧ X86.signExtend32 d.toUInt32 = kb := by
  cases b with
  | v _ => simp [addCarryImmDisp?] at h
  | imm kb =>
      simp only [addCarryImmDisp?] at h
      split at h
      · rename_i hse
        injection h with hd
        subst hd
        exact ⟨kb, rfl, beq_iff_eq.mp hse⟩
      · cases h

private theorem exec_lea_add0 {ρ : Env} {mem : X86.Memory} {ctx : Word} {x a b : VReg} {va vb : Word}
    (ha : ρ[a]? = some va) (hb : ρ[b]? = some vb) :
    Inst.exec ρ mem ctx (.op leaRow [x] [.m { base := some (.r a), index := some (b, .one) }]) =
      some (ρ.insert x (va + vb), mem) := by
  have h0 : X86.signExtend32 (0 : Int32).toUInt32 = 0 := by decide
  have hev : ({ base := some (.r a), index := some (b, .one) } : Amode VReg).evalV ρ ctx = some (va + vb) := by
    simp [Amode.evalV, ha, hb, X86.Scale.word, h0]
  exact exec_lea hev

private theorem exec_lea_add1 {ρ : Env} {mem : X86.Memory} {ctx : Word} {x a b : VReg} {va vb : Word}
    (ha : ρ[a]? = some va) (hb : ρ[b]? = some vb) :
    Inst.exec ρ mem ctx (.op leaRow [x] [.m { base := some (.r a), index := some (b, .one), disp := 1 }]) =
      some (ρ.insert x (va + vb + 1), mem) := by
  have h1 : X86.signExtend32 (1 : Int32).toUInt32 = 1 := by decide
  have hev : ({ base := some (.r a), index := some (b, .one), disp := 1 } : Amode VReg).evalV ρ ctx =
      some (va + vb + 1) := by
    simp [Amode.evalV, ha, hb, X86.Scale.word, h1]
  exact exec_lea hev

private theorem exec_cmp_setb {ρ : Env} {mem : X86.Memory} {ctx : Word} {u v x : VReg} {vu vv : Word}
    (hu : ρ[u]? = some vu) (hv : ρ[v]? = some vv) :
    Inst.exec ρ mem ctx (.fused (row .cmp .w64 .MR) [.r u, .r v] (X86.Op.setccM .unsignedLt) [x] []) =
      some (ρ.insert x (if vu < vv then 1 else 0), mem) := by
  have htest : (Prod.cmp.flags .w64 vu vv).test .unsignedLt = some (decide (vu < vv)) := by
    rw [Prod.flags, X86.ByteEval.compare_flags]; simp [X86.Condition.holds, X86.Encode.truncate64]
  have h := exec_fusedSetcc .cmp (w := .w64) (form := .MR) (.inl rfl) (mem := mem) (ctx := ctx)
    (a₁ := .r u) (a₂ := .r v) (by simpa [XArg.valIn] using hu) (by simpa [XArg.valIn] using hv) htest x
  simpa [row, Prod.mnemonic] using h

private theorem exec_cmp_setbe {ρ : Env} {mem : X86.Memory} {ctx : Word} {u v x : VReg} {vu vv : Word}
    (hu : ρ[u]? = some vu) (hv : ρ[v]? = some vv) :
    Inst.exec ρ mem ctx (.fused (row .cmp .w64 .MR) [.r u, .r v] (X86.Op.setccM .unsignedLe) [x] []) =
      some (ρ.insert x (if vu ≤ vv then 1 else 0), mem) := by
  have htest : (Prod.cmp.flags .w64 vu vv).test .unsignedLe = some (decide (vu ≤ vv)) := by
    rw [Prod.flags, X86.ByteEval.compare_flags]; simp [X86.Condition.holds, X86.Encode.truncate64]
  have h := exec_fusedSetcc .cmp (w := .w64) (form := .MR) (.inl rfl) (mem := mem) (ctx := ctx)
    (a₁ := .r u) (a₂ := .r v) (by simpa [XArg.valIn] using hu) (by simpa [XArg.valIn] using hv) htest x
  simpa [row, Prod.mnemonic] using h

private theorem add_lt_left_iff (x y : Word) :
    (x + y < x) ↔ 2 ^ 64 ≤ x.toNat + y.toNat := by
  have hx : x.toNat < 2 ^ 64 := x.toBitVec.isLt
  have hy : y.toNat < 2 ^ 64 := y.toBitVec.isLt
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add]
  by_cases h : 2 ^ 64 ≤ x.toNat + y.toNat
  · have hmod : (x.toNat + y.toNat) % 2 ^ 64 = x.toNat + y.toNat - 2 ^ 64 := by omega
    rw [hmod]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

private theorem mulAddCarry64_exec_arith (va vb vacc vcarry : Word) :
    let total := va.toNat * vb.toNat + vacc.toNat + vcarry.toNat
    let pLo := va * vb
    let pHi := UInt64.ofNat ((va.toNat * vb.toNat) / 2 ^ 64)
    let s1 := pLo + vacc
    let h1 := pHi + (if s1 < pLo then 1 else 0)
    let lo := s1 + vcarry
    let hi := h1 + (if lo < s1 then 1 else 0)
    lo = UInt64.ofNat total ∧ hi = UInt64.ofNat (total / 2 ^ 64) := by
  intro total pLo pHi s1 h1 lo hi
  have hva : va.toNat < 2 ^ 64 := va.toBitVec.isLt
  have hvb : vb.toNat < 2 ^ 64 := vb.toBitVec.isLt
  have hvacc : vacc.toNat < 2 ^ 64 := vacc.toBitVec.isLt
  have hvcarry : vcarry.toNat < 2 ^ 64 := vcarry.toBitVec.isLt
  have hpLo : pLo.toNat = (va.toNat * vb.toNat) % 2 ^ 64 := by simp [pLo, UInt64.toNat_mul]
  have hpHi_lt : (va.toNat * vb.toNat) / 2 ^ 64 < 2 ^ 64 := by
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 64)]
    have hprod : va.toNat * vb.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have hpHi : pHi.toNat = (va.toNat * vb.toNat) / 2 ^ 64 := by
    simp [pHi, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hpHi_lt]
  have hmul : pLo.toNat + pHi.toNat * 2 ^ 64 = va.toNat * vb.toNat := by
    rw [hpLo, hpHi]; have := Nat.div_add_mod (va.toNat * vb.toNat) (2 ^ 64); omega
  let c1 : Word := if s1 < pLo then 1 else 0
  let c2 : Word := if lo < s1 then 1 else 0
  have hc1_eq : c1 = if 2 ^ 64 ≤ pLo.toNat + vacc.toNat then 1 else 0 := by
    simp only [c1, s1, add_lt_left_iff]
  have hc2_eq : c2 = if 2 ^ 64 ≤ s1.toNat + vcarry.toNat then 1 else 0 := by
    simp only [c2, lo, add_lt_left_iff]
  have hs1_eq : s1.toNat + c1.toNat * 2 ^ 64 = pLo.toNat + vacc.toNat := by
    have hlt : pLo.toNat < 2 ^ 64 := pLo.toBitVec.isLt
    rw [hc1_eq]; simp only [s1, UInt64.toNat_add]
    split <;> rename_i h
    · have hmod : (pLo.toNat + vacc.toNat) % 2 ^ 64 = pLo.toNat + vacc.toNat - 2 ^ 64 := by omega
      simp [hmod]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; simp
  have hlo_eq : lo.toNat + c2.toNat * 2 ^ 64 = s1.toNat + vcarry.toNat := by
    have hlt : s1.toNat < 2 ^ 64 := s1.toBitVec.isLt
    rw [hc2_eq]; simp only [lo, UInt64.toNat_add]
    split <;> rename_i h
    · have hmod : (s1.toNat + vcarry.toNat) % 2 ^ 64 = s1.toNat + vcarry.toNat - 2 ^ 64 := by omega
      simp [hmod]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; simp
  have htot : lo.toNat + (pHi.toNat + c1.toNat + c2.toNat) * 2 ^ 64 = total := by
    have hdist : (pHi.toNat + c1.toNat + c2.toNat) * 2 ^ 64 =
        pHi.toNat * 2 ^ 64 + c1.toNat * 2 ^ 64 + c2.toNat * 2 ^ 64 := by
      rw [Nat.add_mul, Nat.add_mul]
    rw [hdist]
    have h1 : lo.toNat + (pHi.toNat * 2 ^ 64 + c1.toNat * 2 ^ 64 + c2.toNat * 2 ^ 64) =
        (lo.toNat + c2.toNat * 2 ^ 64) + c1.toNat * 2 ^ 64 + pHi.toNat * 2 ^ 64 := by
      rw [Nat.add_comm (pHi.toNat * 2 ^ 64) (c1.toNat * 2 ^ 64),
          Nat.add_assoc (c1.toNat * 2 ^ 64) (pHi.toNat * 2 ^ 64),
          Nat.add_comm (pHi.toNat * 2 ^ 64) (c2.toNat * 2 ^ 64),
          ← Nat.add_assoc (c1.toNat * 2 ^ 64) (c2.toNat * 2 ^ 64),
          Nat.add_comm (c1.toNat * 2 ^ 64) (c2.toNat * 2 ^ 64),
          Nat.add_assoc (c2.toNat * 2 ^ 64) (c1.toNat * 2 ^ 64),
          ← Nat.add_assoc lo.toNat (c2.toNat * 2 ^ 64),
          ← Nat.add_assoc (lo.toNat + c2.toNat * 2 ^ 64)]
    have h2 : (s1.toNat + vcarry.toNat) + c1.toNat * 2 ^ 64 + pHi.toNat * 2 ^ 64 =
        (s1.toNat + c1.toNat * 2 ^ 64) + pHi.toNat * 2 ^ 64 + vcarry.toNat := by
      rw [Nat.add_right_comm s1.toNat vcarry.toNat (c1.toNat * 2 ^ 64),
          Nat.add_right_comm (s1.toNat + c1.toNat * 2 ^ 64) vcarry.toNat (pHi.toNat * 2 ^ 64)]
    have h3 : (pLo.toNat + vacc.toNat) + pHi.toNat * 2 ^ 64 + vcarry.toNat =
        (pLo.toNat + pHi.toNat * 2 ^ 64) + vacc.toNat + vcarry.toNat := by
      rw [Nat.add_right_comm pLo.toNat vacc.toNat (pHi.toNat * 2 ^ 64)]
    rw [h1, hlo_eq, h2, hs1_eq, h3, hmul]
  have hbound : total < 2 ^ 64 * 2 ^ 64 := by
    have hprod : va.toNat * vb.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    change va.toNat * vb.toNat + vacc.toNat + vcarry.toNat < 2 ^ 64 * 2 ^ 64
    omega
  have hhi_lt : pHi.toNat + c1.toNat + c2.toNat < 2 ^ 64 := by
    match Nat.lt_or_ge (pHi.toNat + c1.toNat + c2.toNat) (2 ^ 64) with
    | .inl h => exact h
    | .inr h => have hge := Nat.mul_le_mul_right (2 ^ 64) h; omega
  have hlo_lt : lo.toNat < 2 ^ 64 := lo.toBitVec.isLt
  have hlo_mod : total % 2 ^ 64 = lo.toNat := by
    rw [← htot, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo_lt]
  have hhi_div : total / 2 ^ 64 = pHi.toNat + c1.toNat + c2.toNat := by
    rw [← htot, Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 64), Nat.div_eq_of_lt hlo_lt, Nat.zero_add]
  constructor
  · apply UInt64.toNat_inj.mp; simp [UInt64.toNat_ofNat', hlo_mod]
  · apply UInt64.toNat_inj.mp
    have h1n : (pHi + c1).toNat = pHi.toNat + c1.toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    have h2n : (pHi + c1 + c2).toNat = pHi.toNat + c1.toNat + c2.toNat := by
      rw [UInt64.toNat_add, h1n, Nat.mod_eq_of_lt hhi_lt]
    change (pHi + c1 + c2).toNat = (UInt64.ofNat (total / 2 ^ 64)).toNat
    rw [h2n, hhi_div]
    exact (Nat.mod_eq_of_lt hhi_lt).symm.trans UInt64.toNat_ofNat'.symm

private theorem selectMulWide_ok {i : Nat} {lo hi : VReg} {a b : Lir.Arg} {c : Ctx} {st st' : St}
    {is : List (Inst VReg)} (hiPos : c.pos = i) (h : selectMulWide i lo hi a b c st = .ok (is, st')) :
    Ext c st st' ∧ ∀ N (ρ σ : Env) mem ctx va vb, CtxLow c N → N ≤ st.next →
      (∀ u ∈ a.uses, u < N) → (∀ u ∈ b.uses, u < N) →
      a.eval ρ = some va → b.eval ρ = some vb →
      Pend c st st' ρ mem ctx → Agree N (readsOf is) ρ σ →
      ∃ σ', execSeq σ mem ctx is = some (σ', mem) ∧
        ∀ u, u < st.next →
          σ'[u]? = ((σ.insert lo (va * vb)).insert hi (UInt64.ofNat ((va.toNat * vb.toNat) / 2 ^ 64)))[u]? := by
  have fallback : ∀ (st₀ : St), Ext c st st₀ → st₀.next = st.next →
      (do let (a', preA) ← argReg a; let (b', preB) ← argReg b; fire "limb.mulWide";
          return preA ++ preB ++ [Inst.op (X86.Op.mulM .w64) [lo, hi] [.r b', .r a']] : SelM _) c st₀ =
        .ok (is, st') →
      Ext c st st' ∧ ∀ N (ρ σ : Env) mem ctx va vb, CtxLow c N → N ≤ st.next →
        (∀ u ∈ a.uses, u < N) → (∀ u ∈ b.uses, u < N) →
        a.eval ρ = some va → b.eval ρ = some vb →
        Pend c st st' ρ mem ctx → Agree N (readsOf is) ρ σ →
        ∃ σ', execSeq σ mem ctx is = some (σ', mem) ∧
          ∀ u, u < st.next →
            σ'[u]? = ((σ.insert lo (va * vb)).insert hi (UInt64.ofNat ((va.toNat * vb.toNat) / 2 ^ 64)))[u]? := by
    intro st₀ hext₀ hn₀ hf
    rw [bind_ok] at hf
    obtain ⟨⟨a', preA⟩, st₁, h₁, hf⟩ := hf
    rw [bind_ok] at hf
    obtain ⟨⟨b', preB⟩, st₂, h₂, hf⟩ := hf
    sel_simp [Option.some.injEq] at hf
    obtain ⟨rfl, rfl⟩ := hf
    obtain ⟨hn₁, hc₁, -, hua, hla, hva⟩ := argReg_spec h₁
    obtain ⟨hn₂, hc₂, -, hub, -, hvb⟩ := argReg_spec h₂
    refine ⟨hext₀.trans ((Ext.of_le hn₁ hc₁).trans ((Ext.of_le hn₂ hc₂).trans (Ext.fire c _ _))),
      fun N ρ σ mem ctx va vb _ hN hau hbu ha hb _ hag => ?_⟩
    have haσ : a.eval σ = some va := hag.arg
      (fun u hu' => by
        rw [readsOf_append]; exact List.mem_append_right _ (by simp [Inst.uses, xargsRegs, XArg.regs, hua u hu']))
      hau ha
    obtain ⟨σ₁, he₁, ha₁, hab₁⟩ := hva σ mem ctx va haσ
    have hbσ : b.eval σ₁ = some vb :=
      (hag.mono fun u hu' => by
        rw [readsOf_append]; exact List.mem_append_right _ (by simp [Inst.uses, xargsRegs, XArg.regs, hub u hu'])).above
          hab₁ (by rw [hn₀]; exact hN) |>.arg (fun _ hu' => hu') hbu hb
    obtain ⟨σ₂, he₂, hb₂, hab₂⟩ := hvb σ₁ mem ctx vb hbσ
    have ha₂ : σ₂[a']? = some va := by
      rw [hab₂ a' (hla fun u hu' => by rw [hn₀]; exact Nat.lt_of_lt_of_le (hau u hu') hN)]
      exact ha₁
    have hmul := exec_umul (lo := lo) (hi := hi) (factor := .r b') (mem := mem) (ctx := ctx) hb₂ (by simp) ha₂
    refine ⟨_, by rw [execSeq_append (by rw [execSeq_append he₁, he₂]), execSeq_singleton, hmul], fun u hlt => ?_⟩
    by_cases h2 : hi = u
    · subst h2; simp
    · rw [insert_ne h2, insert_ne h2]
      by_cases h1 : lo = u
      · subst h1; simp
      · rw [insert_ne h1, insert_ne h1, hab₂ u (Nat.lt_of_lt_of_le (by rw [hn₀]; exact hlt) hn₁),
          hab₁ u (by rw [hn₀]; exact hlt)]
  unfold selectMulWide at h
  cases a with
  | imm ka =>
    sel_simp [Option.some.injEq] at h
    exact fallback st (Ext.refl c _) rfl h
  | v a' =>
    cases b with
    | imm kb =>
      sel_simp [Option.some.injEq] at h
      exact fallback st (Ext.refl c _) rfl h
    | v b' =>
      sel_simp [Option.some.injEq] at h
      rw [bind_ok] at h
      obtain ⟨r₁, st₁, h₁, h⟩ := h
      obtain ⟨hext₁, hn₁, hnone₁, hsome₁⟩ := sinkLoad?_spec h₁ hiPos.symm
      cases r₁ with
      | some m =>
        sel_simp [Option.some.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hlow, hval⟩ := hsome₁ m rfl
        refine ⟨hext₁.trans (Ext.fire c _ _), fun N ρ σ mem ctx va vb hcl _ hau _ ha hb hp hag => ?_⟩
        obtain ⟨_, hmN⟩ := hlow N hcl
        obtain ⟨addr, vy, hy, haddr, hread⟩ := hval ρ mem ctx (hp.left (Ext.fire c _ _))
        simp only [Lir.Arg.eval] at ha hb
        rw [hb] at hy; cases hy
        have hm := hag.amode (fun u hu' => by simp [Inst.uses, xargsRegs, XArg.regs, hu']) hmN haddr
        have hmf : (XArg.m m).valIn σ mem ctx .w64 = some vb :=
          valIn_m hm ((hread .w64 (Nat.le_refl _)).trans (by rw [X86.Encode.truncate64]))
        have haσ : σ[a']? = some va :=
          hag.get (by simp [Inst.uses, xargsRegs, XArg.regs]) (hau a' (by simp [uses_v])) ha
        exact ⟨_, by rw [execSeq_singleton]; exact exec_umul hmf (by simp) haσ, fun _ _ => rfl⟩
      | none =>
        obtain rfl := hnone₁ rfl
        sel_simp [Option.some.injEq] at h
        rw [bind_ok] at h
        obtain ⟨r₂, st₂, h₂, h⟩ := h
        obtain ⟨hext₂, hn₂, hnone₂, hsome₂⟩ := sinkLoad?_spec h₂ hiPos.symm
        cases r₂ with
        | some m =>
          sel_simp [Option.some.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hlow, hval⟩ := hsome₂ m rfl
          refine ⟨hext₂.trans (Ext.fire c _ _), fun N ρ σ mem ctx va vb hcl _ _ hbu ha hb hp hag => ?_⟩
          obtain ⟨_, hmN⟩ := hlow N hcl
          obtain ⟨addr, vy, hy, haddr, hread⟩ := hval ρ mem ctx (hp.left (Ext.fire c _ _))
          simp only [Lir.Arg.eval] at ha hb
          rw [ha] at hy; cases hy
          have hm := hag.amode (fun u hu' => by simp [Inst.uses, xargsRegs, XArg.regs, hu']) hmN haddr
          have hmf : (XArg.m m).valIn σ mem ctx .w64 = some va :=
            valIn_m hm ((hread .w64 (Nat.le_refl _)).trans (by rw [X86.Encode.truncate64]))
          have hbσ : σ[b']? = some vb :=
            hag.get (by simp [Inst.uses, xargsRegs, XArg.regs]) (hbu b' (by simp [uses_v])) hb
          have hmul := exec_umul (lo := lo) (hi := hi) hmf (by simp) hbσ
          rw [UInt64.mul_comm vb va, Nat.mul_comm vb.toNat va.toNat] at hmul
          exact ⟨_, by rw [execSeq_singleton]; exact hmul, fun _ _ => rfl⟩
        | none =>
          obtain rfl := hnone₂ rfl
          sel_simp [Option.some.injEq] at h
          exact fallback _ (Ext.refl c _) rfl h

set_option maxHeartbeats 800000 in
theorem selectLimb_ok {i : Nat} {r1 r2 : VReg} {op : Lir.LimbOp} {c : Ctx} {st st' : St}
    {is : List (Inst VReg)} (hi : c.pos = i) (h : selectLimb i r1 r2 op c st = .ok (is, st')) :
    StmtOk c st st' (.limb r1 r2 op) is := by
  cases op with
  | mulWide64 a b =>
    unfold selectLimb at h
    obtain ⟨hext, hmw⟩ := selectMulWide_ok hi h
    refine ⟨hext, fun N ρ σ ρ' mem mem' ctx hcl hN hu _ hx hp hag => ?_⟩
    simp only [Lir.Stmt.exec, Lir.LimbOp.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨_, ⟨va, ha, vb, hb, rfl⟩, rfl, rfl⟩ := hx
    have hau : ∀ u ∈ a.uses, u < N := fun u hu' => hu u (by simp [Lir.Stmt.uses, Lir.LimbOp.uses, hu'])
    have hbu : ∀ u ∈ b.uses, u < N := fun u hu' => hu u (by simp [Lir.Stmt.uses, Lir.LimbOp.uses, hu'])
    obtain ⟨σ', he, hres⟩ := hmw N ρ σ mem ctx va vb hcl hN hau hbu ha hb hp hag
    exact ⟨σ', he, limb_result hres⟩
  | divWide64 hiArg loArg d =>
    unfold selectLimb at h
    rw [bind_ok] at h
    obtain ⟨⟨hi', preHi⟩, st₁, h₁, h⟩ := h
    rw [bind_ok] at h
    obtain ⟨⟨lo', preLo⟩, st₂, h₂, h⟩ := h
    obtain ⟨hn₁, hc₁, -, huhi, hlhi, hvhi⟩ := argReg_spec h₁
    obtain ⟨hn₂, hc₂, -, hulo, hllo, hvlo⟩ := argReg_spec h₂
    have hext₁₂ : Ext c st st₂ := (Ext.of_le hn₁ hc₁).trans (Ext.of_le hn₂ hc₂)
    have tail : ∀ (divisor : XArg VReg) (preD : List (Inst VReg)) (st₃ : St), Ext c st₂ st₃ →
        (∀ N (ρ σ : Env) mem ctx vd, CtxLow c N → N ≤ st.next → (∀ u ∈ d.uses, u < N) → d.eval ρ = some vd →
          Pend c st₂ st₃ ρ mem ctx → Agree N (readsOf preD ++ divisor.regs) ρ σ →
          ∃ σ₃, execSeq σ mem ctx preD = some (σ₃, mem) ∧ (∀ u, u < st₂.next → σ₃[u]? = σ[u]?) ∧
            divisor.valIn σ₃ mem ctx .w64 = some vd) →
        (∀ k, divisor ≠ .i k) →
        is = preHi ++ preLo ++ preD ++ [.op (X86.Op.divM .w64) [r1, r2] [divisor, .r lo', .r hi']] →
        st' = fireSt "limb.divWide" st₃ →
        StmtOk c st st' (.limb r1 r2 (.divWide64 hiArg loArg d)) is := by
      intro divisor preD st₃ hext₃ hD hdi rfl rfl
      refine ⟨hext₁₂.trans (hext₃.trans (Ext.fire c _ _)), fun N ρ σ ρ' mem mem' ctx hcl hN hu hd hx hp hag => ?_⟩
      simp only [Lir.Stmt.exec, Lir.LimbOp.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hx
      obtain ⟨⟨v1, v2⟩, ⟨vhi, hhi, vlo, hlo, vd, hd', hdiv⟩, hx⟩ := hx
      simp only [Option.some.injEq, Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      split at hdiv
      · cases hdiv
      · rename_i hok
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hok
        simp only [Option.some.injEq, Prod.mk.injEq] at hdiv
        obtain ⟨rfl, rfl⟩ := hdiv
        have hhiu : ∀ u ∈ hiArg.uses, u < N := fun u hu' => hu u (by simp [Lir.Stmt.uses, Lir.LimbOp.uses, hu'])
        have hlou : ∀ u ∈ loArg.uses, u < N := fun u hu' => hu u (by simp [Lir.Stmt.uses, Lir.LimbOp.uses, hu'])
        have hdu : ∀ u ∈ d.uses, u < N := fun u hu' => hu u (by simp [Lir.Stmt.uses, Lir.LimbOp.uses, hu'])
        have hreads : ∀ u, u = hi' ∨ u = lo' ∨ u ∈ readsOf preD ∨ u ∈ divisor.regs →
            u ∈ readsOf (preHi ++ preLo ++ preD ++ [.op (X86.Op.divM .w64) [r1, r2] [divisor, .r lo', .r hi']]) := by
          intro u hu'
          rcases hu' with rfl | rfl | hu' | hu'
          · rw [readsOf_append]; exact List.mem_append_right _ (by simp [Inst.uses, xargsRegs, XArg.regs])
          · rw [readsOf_append]; exact List.mem_append_right _ (by simp [Inst.uses, xargsRegs, XArg.regs])
          · rw [readsOf_append]; exact List.mem_append_left _ (by rw [readsOf_append]; exact List.mem_append_right _ hu')
          · rw [readsOf_append]; exact List.mem_append_right _ (by simp [Inst.uses, xargsRegs, hu'])
        have hhiσ : hiArg.eval σ = some vhi :=
          hag.arg (fun u hu' => hreads u (.inl (huhi u hu'))) hhiu hhi
        obtain ⟨σ₁, he₁, hhi₁, hab₁⟩ := hvhi σ mem ctx vhi hhiσ
        have hloσ : loArg.eval σ₁ = some vlo :=
          ((hag.mono fun u hu' => hreads u (.inr (.inl (hulo u hu')))).above hab₁ hN).arg
            (fun _ hu' => hu') hlou hlo
        obtain ⟨σ₂, he₂, hlo₂, hab₂⟩ := hvlo σ₁ mem ctx vlo hloσ
        have hab₁₂ : ∀ u, u < st.next → σ₂[u]? = σ[u]? := above_trans hab₁ hab₂ hn₁
        obtain ⟨σ₃, he₃, hab₃, hvd⟩ := hD N ρ σ₂ mem ctx vd hcl hN hdu hd'
          ((hp.right hext₁₂).left (Ext.fire c _ _))
          ((hag.mono fun u hu' => by
              rcases List.mem_append.1 hu' with hu' | hu'
              · exact hreads u (.inr (.inr (.inl hu')))
              · exact hreads u (.inr (.inr (.inr hu')))).above hab₁₂ hN)
        have hhi₃ : σ₃[hi']? = some vhi := by
          have hlt := hlhi fun u hu' => Nat.lt_of_lt_of_le (hhiu u hu') hN
          rw [hab₃ hi' (Nat.lt_of_lt_of_le hlt hn₂), hab₂ hi' hlt]; exact hhi₁
        have hlo₃ : σ₃[lo']? = some vlo := by
          have hlt := hllo fun u hu' => Nat.lt_of_lt_of_le (hlou u hu') (Nat.le_trans hN hn₁)
          rw [hab₃ lo' hlt]; exact hlo₂
        have hstep := exec_div (w := .w64) (.inr rfl) (q := r1) (r := r2) hvd hdi hlo₃ hhi₃
          (by simpa [X86.Encode.truncate64] using hok.1)
          (by simpa [X86.Encode.truncate64] using (Nat.lt_of_not_ge hok.2))
        simp only [divDividend, X86.Encode.truncate64, X86.Width.bits] at hstep
        refine ⟨_, by rw [execSeq_append (by rw [execSeq_append (by rw [execSeq_append he₁, he₂]), he₃]),
          execSeq_singleton, hstep], limb_result fun u hlt => ?_⟩
        by_cases h2 : r2 = u
        · subst h2; simp
        · rw [insert_ne h2, insert_ne h2]
          by_cases h1 : r1 = u
          · subst h1; simp
          · rw [insert_ne h1, insert_ne h1, hab₃ u (Nat.lt_of_lt_of_le hlt (Nat.le_trans hn₁ hn₂)), hab₁₂ u hlt]
    cases d with
    | v y =>
      sel_simp [Option.some.injEq] at h
      rw [bind_ok] at h
      obtain ⟨r, st₃, h₃, h⟩ := h
      obtain ⟨hext₃, hn₃, hnone₃, hsome₃⟩ := sinkLoad?_spec h₃ hi.symm
      cases r with
      | some m =>
        sel_simp [Option.some.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hlow, hval⟩ := hsome₃ m rfl
        refine tail (.m m) [] (fireSt "limb.divWide.load" st₃) (hext₃.trans (Ext.fire c _ _)) ?_ (by simp) rfl rfl
        intro N ρ σ mem ctx vd hcl hN hdu hd' hp hag
        obtain ⟨_, hmN⟩ := hlow N hcl
        obtain ⟨addr, vy, hy, haddr, hread⟩ := hval ρ mem ctx (hp.left (Ext.fire c _ _))
        simp only [Lir.Arg.eval] at hd'
        rw [hd'] at hy; cases hy
        have hm := hag.amode (fun u hu' => by simp [XArg.regs, hu']) hmN haddr
        exact ⟨σ, rfl, fun _ _ => rfl, valIn_m hm ((hread .w64 (Nat.le_refl _)).trans (by rw [X86.Encode.truncate64]))⟩
      | none =>
        obtain rfl := hnone₃ rfl
        sel_simp [Option.some.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine tail (.r y) [] _ (Ext.refl c _) ?_ (by simp) rfl rfl
        intro N ρ σ mem ctx vd hcl hN hdu hd' hp hag
        exact ⟨σ, rfl, fun _ _ => rfl, hag.get (by simp [XArg.regs]) (hdu y (by simp [uses_v])) hd'⟩
    | imm k =>
      sel_simp [Option.some.injEq] at h
      rw [bind_ok] at h
      obtain ⟨⟨t, preD⟩, st₃, h₃, h⟩ := h
      sel_simp [Option.some.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨rfl, hn₃, hc₃, -, hv₃⟩ := materialize_spec h₃
      refine tail (.r st₂.next) preD st₃ (Ext.of_le (by rw [hn₃]; exact Nat.le_succ _) hc₃) ?_ (by simp) rfl rfl
      intro N ρ σ mem ctx vd hcl hN hdu hd' hp hag
      simp only [Lir.Arg.eval, Option.some.injEq] at hd'
      subst hd'
      exact ⟨_, hv₃ σ mem ctx, insert_below (Nat.le_refl _), by simp [XArg.valIn]⟩
  | addCarry64 a b cinArg =>
    unfold selectLimb at h
    cases cinArg with
    | imm k =>
      simp only at h
      rw [bind_ok] at h
      obtain ⟨⟨a', preA⟩, st₁, h₁, h⟩ := h
      obtain ⟨hn₁, hc₁, -, hua, hla, hva⟩ := argReg_spec h₁
      by_cases hk : k = 0
      · subst hk
        simp only [beq_self_eq_true, ↓reduceIte] at h
        cases hdisp : addCarryImmDisp? b with
        | some d =>
          rw [hdisp] at h
          simp only at h
          obtain ⟨kb, rfl, hse⟩ := addCarryImmDisp?_some hdisp
          by_cases hne : a' != r1
          · simp only [hne, ↓reduceIte] at h
            sel_simp [Option.some.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hne' : a' ≠ r1 := by simpa [bne_iff_ne] using hne
            refine ⟨(Ext.of_le hn₁ hc₁).trans (Ext.fire c _ _),
              fun N ρ σ ρ' mem mem' ctx hcl hN hu hd hx hp hag => ?_⟩
            simp only [Lir.Stmt.exec, Lir.LimbOp.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
              Option.some.injEq, Prod.mk.injEq] at hx
            obtain ⟨_, ⟨va, ha, vb, hb, vc, hc, rfl⟩, rfl, rfl⟩ := hx
            simp only [Lir.Arg.eval, Option.some.injEq] at hb hc; subst hb; subst hc
            have hau : ∀ u ∈ a.uses, u < N := fun u hu' => hu u (by simp [Lir.Stmt.uses, Lir.LimbOp.uses, hu'])
            have hreads : a' ∈ readsOf (preA ++ [
                .op leaRow [r1] [.m { base := some (.r a'), disp := d }],
                .fused (row .cmp .w64 .MR) [.r r1, .r a'] (X86.Op.setccM .unsignedLt) [r2] []]) := by
              rw [readsOf_append]
              exact List.mem_append_right _ (by simp [Inst.uses, xargsRegs, XArg.regs, Amode.regs])
            have haσ : a.eval σ = some va := hag.arg (fun u hu' => (hua u hu') ▸ hreads) hau ha
            obtain ⟨σ₁, he₁, ha₁, hab₁⟩ := hva σ mem ctx va haσ
            let σ₂ := σ₁.insert r1 (va + kb)
            let σ₃ := σ₂.insert r2 (if va + kb < va then 1 else 0)
            have hs2 : Inst.exec σ₁ mem ctx (.op leaRow [r1] [.m { base := some (.r a'), disp := d }]) =
                some (σ₂, mem) := exec_lea_add_disp ha₁ hse
            have hs3 : Inst.exec σ₂ mem ctx (.fused (row .cmp .w64 .MR) [.r r1, .r a'] (X86.Op.setccM .unsignedLt) [r2] []) =
                some (σ₃, mem) := exec_cmp_setb Std.HashMap.getElem?_insert_self (by show σ₂[a']? = some va; rw [insert_ne hne'.symm]; exact ha₁)
            refine ⟨σ₃, ?_, limb_result fun u hlt => ?_⟩
            · rw [execSeq_append he₁]
              simp only [execSeq, hs2, hs3, Option.bind_eq_bind, Option.bind_some]
            · simp only [beq_self_eq_true, ↓reduceIte, Nat.add_zero, show UInt64.ofNat 0 = (0 : Word) from rfl, UInt64.add_zero]
              rw [← addCarry_cout_zero va kb]
              by_cases h2 : r2 = u
              · subst h2; simp [σ₃]
              · rw [insert_ne h2, insert_ne h2]
                by_cases h1 : r1 = u
                · subst h1; simp [σ₂]
                · rw [insert_ne h1, insert_ne h1, hab₁ u hlt]
          · simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
            sel_simp [Option.some.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            refine ⟨(Ext.of_le hn₁ hc₁).trans (Ext.of_le (by simp; vomega) (by simp)),
              fun N ρ σ ρ' mem mem' ctx hcl hN hu hd hx hp hag => ?_⟩
            simp only [Lir.Stmt.exec, Lir.LimbOp.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
              Option.some.injEq, Prod.mk.injEq] at hx
            obtain ⟨_, ⟨va, ha, vb, hb, vc, hc, rfl⟩, rfl, rfl⟩ := hx
            simp only [Lir.Arg.eval, Option.some.injEq] at hb hc; subst hb; subst hc
            have hau : ∀ u ∈ a.uses, u < N := fun u hu' => hu u (by simp [Lir.Stmt.uses, Lir.LimbOp.uses, hu'])
            have hreads : a' ∈ readsOf (preA ++ [
                .op leaRow [st₁.next] [.m { base := some (.r a'), disp := d }],
                .fused (row .cmp .w64 .MR) [.r st₁.next, .r a'] (X86.Op.setccM .unsignedLt) [st₁.next + 1] [],
                .move r1 st₁.next,
                .move r2 (st₁.next + 1)]) := by
              rw [readsOf_append]
              exact List.mem_append_right _ (by simp [Inst.uses, xargsRegs, XArg.regs, Amode.regs])
            have haσ : a.eval σ = some va := hag.arg (fun u hu' => (hua u hu') ▸ hreads) hau ha
            obtain ⟨σ₁, he₁, ha₁, hab₁⟩ := hva σ mem ctx va haσ
            have haLt : a' < st₁.next := hla fun u hu' => Nat.lt_of_lt_of_le (hau u hu') hN
            have hr1Lt : r1 < st₁.next := Nat.lt_of_lt_of_le (hd r1 (by simp [Lir.Stmt.defs])) (Nat.le_trans hN hn₁)
            let s1 := st₁.next
            let c1 := st₁.next + 1
            let σ₂ := σ₁.insert s1 (va + kb)
            let σ₃ := σ₂.insert c1 (if va + kb < va then 1 else 0)
            let σ₄ := σ₃.insert r1 (va + kb)
            let σ₅ := σ₄.insert r2 (if va + kb < va then 1 else 0)
            have hs2 : Inst.exec σ₁ mem ctx (.op leaRow [s1] [.m { base := some (.r a'), disp := d }]) =
                some (σ₂, mem) := exec_lea_add_disp ha₁ hse
            have hs3 : Inst.exec σ₂ mem ctx (.fused (row .cmp .w64 .MR) [.r s1, .r a'] (X86.Op.setccM .unsignedLt) [c1] []) =
                some (σ₃, mem) := exec_cmp_setb Std.HashMap.getElem?_insert_self (by show σ₂[a']? = some va; rw [insert_ne (by vomega)]; exact ha₁)
            have hs4 : Inst.exec σ₃ mem ctx (.move r1 s1) = some (σ₄, mem) :=
              exec_move (by show σ₃[s1]? = some (va + kb); rw [insert_ne (by vomega)]; exact Std.HashMap.getElem?_insert_self)
            have hs5 : Inst.exec σ₄ mem ctx (.move r2 c1) = some (σ₅, mem) :=
              exec_move (by show σ₄[c1]? = some (if va + kb < va then 1 else 0); rw [insert_ne (by vomega)]; exact Std.HashMap.getElem?_insert_self)
            refine ⟨σ₅, ?_, limb_result fun u hlt => ?_⟩
            · rw [execSeq_append he₁]
              change execSeq σ₁ mem ctx [.op leaRow [s1] [.m { base := some (.r a'), disp := d }],
                .fused (row .cmp .w64 .MR) [.r s1, .r a'] (X86.Op.setccM .unsignedLt) [c1] [],
                .move r1 s1, .move r2 c1] = some (σ₅, mem)
              simp only [execSeq, hs2, hs3, hs4, hs5, Option.bind_eq_bind, Option.bind_some]
            · simp only [beq_self_eq_true, ↓reduceIte, Nat.add_zero, show UInt64.ofNat 0 = (0 : Word) from rfl, UInt64.add_zero]
              rw [← addCarry_cout_zero va kb]
              by_cases h2 : r2 = u
              · subst h2; simp [σ₅]
              · rw [insert_ne h2, insert_ne h2]
                by_cases h1 : r1 = u
                · subst h1; simp [σ₄]
                · have huLt : u < st₁.next := Nat.lt_of_lt_of_le hlt hn₁
                  rw [insert_ne h1, insert_ne h1]
                  show σ₃[u]? = σ[u]?
                  rw [insert_ne (by vomega), insert_ne (by vomega), hab₁ u hlt]
        | none =>
          rw [hdisp] at h
          simp only at h
          rw [bind_ok] at h
          obtain ⟨⟨b', preB⟩, st₂, h₂, h⟩ := h
          obtain ⟨hn₂, hc₂, -, hub, hlb, hvb⟩ := argReg_spec h₂
          have hst₁₂ : st.next ≤ st₂.next := Nat.le_trans hn₁ hn₂
          by_cases hne : a' != r1
          · simp only [hne, ↓reduceIte] at h
            sel_simp [Option.some.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hne' : a' ≠ r1 := by simpa [bne_iff_ne] using hne
            refine ⟨(Ext.of_le hn₁ hc₁).trans ((Ext.of_le hn₂ hc₂).trans (Ext.fire c _ _)),
              fun N ρ σ ρ' mem mem' ctx hcl hN hu hd hx hp hag => ?_⟩
            simp only [Lir.Stmt.exec, Lir.LimbOp.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
              Option.some.injEq, Prod.mk.injEq] at hx
            obtain ⟨_, ⟨va, ha, vb, hb, vc, hc, rfl⟩, rfl, rfl⟩ := hx
            simp only [Lir.Arg.eval, Option.some.injEq] at hc; subst hc
            have hau : ∀ u ∈ a.uses, u < N := fun u hu' => hu u (by simp [Lir.Stmt.uses, Lir.LimbOp.uses, hu'])
            have hbu : ∀ u ∈ b.uses, u < N := fun u hu' => hu u (by simp [Lir.Stmt.uses, Lir.LimbOp.uses, hu'])
            have hreads : ∀ u, u = a' ∨ u = b' →
                u ∈ readsOf (preA ++ preB ++ [
                  .op leaRow [r1] [.m { base := some (.r a'), index := some (b', .one) }],
                  .fused (row .cmp .w64 .MR) [.r r1, .r a'] (X86.Op.setccM .unsignedLt) [r2] []]) := by
              intro u hu'
              rw [readsOf_append]
              exact List.mem_append_right _ (by rcases hu' with rfl | rfl <;> simp [Inst.uses, xargsRegs, XArg.regs, Amode.regs])
            have haσ : a.eval σ = some va := hag.arg (fun u hu' => hreads u (.inl (hua u hu'))) hau ha
            obtain ⟨σ₁, he₁, ha₁, hab₁⟩ := hva σ mem ctx va haσ
            have hbσ : b.eval σ₁ = some vb :=
              ((hag.mono fun u hu' => hreads u (.inr (hub u hu'))).above hab₁ hN).arg (fun _ hu' => hu') hbu hb
            obtain ⟨σ₂, he₂, hb₂, hab₂⟩ := hvb σ₁ mem ctx vb hbσ
            have hab₁₂ : ∀ u, u < st.next → σ₂[u]? = σ[u]? := above_trans hab₁ hab₂ hn₁
            have ha₂ : σ₂[a']? = some va := by
              rw [hab₂ a' (hla fun u hu' => Nat.lt_of_lt_of_le (hau u hu') hN)]; exact ha₁
            let σ₃ := σ₂.insert r1 (va + vb)
            let σ₄ := σ₃.insert r2 (if va + vb < va then 1 else 0)
            have hs3 : Inst.exec σ₂ mem ctx (.op leaRow [r1] [.m { base := some (.r a'), index := some (b', .one) }]) =
                some (σ₃, mem) := exec_lea_add0 ha₂ hb₂
            have hs4 : Inst.exec σ₃ mem ctx (.fused (row .cmp .w64 .MR) [.r r1, .r a'] (X86.Op.setccM .unsignedLt) [r2] []) =
                some (σ₄, mem) := exec_cmp_setb Std.HashMap.getElem?_insert_self (by show σ₃[a']? = some va; rw [insert_ne hne'.symm]; exact ha₂)
            refine ⟨σ₄, ?_, limb_result fun u hlt => ?_⟩
            · rw [execSeq_append (by rw [execSeq_append he₁, he₂])]
              simp only [execSeq, hs3, hs4, Option.bind_eq_bind, Option.bind_some]
            · simp only [beq_self_eq_true, ↓reduceIte, Nat.add_zero, show UInt64.ofNat 0 = (0 : Word) from rfl, UInt64.add_zero]
              rw [← addCarry_cout_zero va vb]
              by_cases h2 : r2 = u
              · subst h2; simp [σ₄]
              · rw [insert_ne h2, insert_ne h2]
                by_cases h1 : r1 = u
                · subst h1; simp [σ₃]
                · rw [insert_ne h1, insert_ne h1, hab₁₂ u hlt]
          · simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
            sel_simp [Option.some.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            refine ⟨(Ext.of_le hn₁ hc₁).trans ((Ext.of_le hn₂ hc₂).trans (Ext.of_le (by simp; vomega) (by simp))),
              fun N ρ σ ρ' mem mem' ctx hcl hN hu hd hx hp hag => ?_⟩
            simp only [Lir.Stmt.exec, Lir.LimbOp.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
              Option.some.injEq, Prod.mk.injEq] at hx
            obtain ⟨_, ⟨va, ha, vb, hb, vc, hc, rfl⟩, rfl, rfl⟩ := hx
            simp only [Lir.Arg.eval, Option.some.injEq] at hc; subst hc
            have hau : ∀ u ∈ a.uses, u < N := fun u hu' => hu u (by simp [Lir.Stmt.uses, Lir.LimbOp.uses, hu'])
            have hbu : ∀ u ∈ b.uses, u < N := fun u hu' => hu u (by simp [Lir.Stmt.uses, Lir.LimbOp.uses, hu'])
            have hreads : ∀ u, u = a' ∨ u = b' →
                u ∈ readsOf (preA ++ preB ++ [
                  .op leaRow [st₂.next] [.m { base := some (.r a'), index := some (b', .one) }],
                  .fused (row .cmp .w64 .MR) [.r st₂.next, .r a'] (X86.Op.setccM .unsignedLt) [st₂.next + 1] [],
                  .move r1 st₂.next,
                  .move r2 (st₂.next + 1)]) := by
              intro u hu'
              rw [readsOf_append]
              exact List.mem_append_right _ (by rcases hu' with rfl | rfl <;> simp [Inst.uses, xargsRegs, XArg.regs, Amode.regs])
            have haσ : a.eval σ = some va := hag.arg (fun u hu' => hreads u (.inl (hua u hu'))) hau ha
            obtain ⟨σ₁, he₁, ha₁, hab₁⟩ := hva σ mem ctx va haσ
            have hbσ : b.eval σ₁ = some vb :=
              ((hag.mono fun u hu' => hreads u (.inr (hub u hu'))).above hab₁ hN).arg (fun _ hu' => hu') hbu hb
            obtain ⟨σ₂, he₂, hb₂, hab₂⟩ := hvb σ₁ mem ctx vb hbσ
            have hab₁₂ : ∀ u, u < st.next → σ₂[u]? = σ[u]? := above_trans hab₁ hab₂ hn₁
            have haLt : a' < st₂.next := Nat.lt_of_lt_of_le (hla fun u hu' => Nat.lt_of_lt_of_le (hau u hu') hN) hn₂
            have hr1Lt : r1 < st₂.next := Nat.lt_of_lt_of_le (hd r1 (by simp [Lir.Stmt.defs])) (Nat.le_trans hN hst₁₂)
            have ha₂ : σ₂[a']? = some va := by
              rw [hab₂ a' (hla fun u hu' => Nat.lt_of_lt_of_le (hau u hu') hN)]; exact ha₁
            let s1 := st₂.next
            let c1 := st₂.next + 1
            let σ₃ := σ₂.insert s1 (va + vb)
            let σ₄ := σ₃.insert c1 (if va + vb < va then 1 else 0)
            let σ₅ := σ₄.insert r1 (va + vb)
            let σ₆ := σ₅.insert r2 (if va + vb < va then 1 else 0)
            have hs3 : Inst.exec σ₂ mem ctx (.op leaRow [s1] [.m { base := some (.r a'), index := some (b', .one) }]) =
                some (σ₃, mem) := exec_lea_add0 ha₂ hb₂
            have hs4 : Inst.exec σ₃ mem ctx (.fused (row .cmp .w64 .MR) [.r s1, .r a'] (X86.Op.setccM .unsignedLt) [c1] []) =
                some (σ₄, mem) := exec_cmp_setb Std.HashMap.getElem?_insert_self (by show σ₃[a']? = some va; rw [insert_ne (by vomega)]; exact ha₂)
            have hs5 : Inst.exec σ₄ mem ctx (.move r1 s1) = some (σ₅, mem) :=
              exec_move (by show σ₄[s1]? = some (va + vb); rw [insert_ne (by vomega)]; exact Std.HashMap.getElem?_insert_self)
            have hs6 : Inst.exec σ₅ mem ctx (.move r2 c1) = some (σ₆, mem) :=
              exec_move (by show σ₅[c1]? = some (if va + vb < va then 1 else 0); rw [insert_ne (by vomega)]; exact Std.HashMap.getElem?_insert_self)
            refine ⟨σ₆, ?_, limb_result fun u hlt => ?_⟩
            · rw [execSeq_append (by rw [execSeq_append he₁, he₂])]
              change execSeq σ₂ mem ctx [.op leaRow [s1] [.m { base := some (.r a'), index := some (b', .one) }],
                .fused (row .cmp .w64 .MR) [.r s1, .r a'] (X86.Op.setccM .unsignedLt) [c1] [],
                .move r1 s1, .move r2 c1] = some (σ₆, mem)
              simp only [execSeq, hs3, hs4, hs5, hs6, Option.bind_eq_bind, Option.bind_some]
            · simp only [beq_self_eq_true, ↓reduceIte, Nat.add_zero, show UInt64.ofNat 0 = (0 : Word) from rfl, UInt64.add_zero]
              rw [← addCarry_cout_zero va vb]
              by_cases h2 : r2 = u
              · subst h2; simp [σ₆]
              · rw [insert_ne h2, insert_ne h2]
                by_cases h1 : r1 = u
                · subst h1; simp [σ₅]
                · have huLt : u < st₂.next := Nat.lt_of_lt_of_le hlt hst₁₂
                  rw [insert_ne h1, insert_ne h1]
                  show σ₄[u]? = σ[u]?
                  rw [insert_ne (by vomega), insert_ne (by vomega), hab₁₂ u hlt]
      · have hkBeq : (k == 0) = false := beq_false_of_ne hk
        simp only [hkBeq, Bool.false_eq_true, ↓reduceIte] at h
        rw [bind_ok] at h
        obtain ⟨⟨b', preB⟩, st₂, h₂, h⟩ := h
        obtain ⟨hn₂, hc₂, -, hub, hlb, hvb⟩ := argReg_spec h₂
        have hst₁₂ : st.next ≤ st₂.next := Nat.le_trans hn₁ hn₂
        by_cases hne : a' != r1
        · simp only [hne, ↓reduceIte] at h
          sel_simp [Option.some.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hne' : a' ≠ r1 := by simpa [bne_iff_ne] using hne
          refine ⟨(Ext.of_le hn₁ hc₁).trans ((Ext.of_le hn₂ hc₂).trans (Ext.fire c _ _)),
            fun N ρ σ ρ' mem mem' ctx hcl hN hu hd hx hp hag => ?_⟩
          simp only [Lir.Stmt.exec, Lir.LimbOp.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
            Option.some.injEq, Prod.mk.injEq] at hx
          obtain ⟨_, ⟨va, ha, vb, hb, vc, hc, rfl⟩, rfl, rfl⟩ := hx
          simp only [Lir.Arg.eval, Option.some.injEq] at hc; subst hc
          have hau : ∀ u ∈ a.uses, u < N := fun u hu' => hu u (by simp [Lir.Stmt.uses, Lir.LimbOp.uses, hu'])
          have hbu : ∀ u ∈ b.uses, u < N := fun u hu' => hu u (by simp [Lir.Stmt.uses, Lir.LimbOp.uses, hu'])
          have hreads : ∀ u, u = a' ∨ u = b' →
              u ∈ readsOf (preA ++ preB ++ [
                .op leaRow [r1] [.m { base := some (.r a'), index := some (b', .one), disp := 1 }],
                .fused (row .cmp .w64 .MR) [.r r1, .r a'] (X86.Op.setccM .unsignedLe) [r2] []]) := by
            intro u hu'
            rw [readsOf_append]
            exact List.mem_append_right _ (by rcases hu' with rfl | rfl <;> simp [Inst.uses, xargsRegs, XArg.regs, Amode.regs])
          have haσ : a.eval σ = some va := hag.arg (fun u hu' => hreads u (.inl (hua u hu'))) hau ha
          obtain ⟨σ₁, he₁, ha₁, hab₁⟩ := hva σ mem ctx va haσ
          have hbσ : b.eval σ₁ = some vb :=
            ((hag.mono fun u hu' => hreads u (.inr (hub u hu'))).above hab₁ hN).arg (fun _ hu' => hu') hbu hb
          obtain ⟨σ₂, he₂, hb₂, hab₂⟩ := hvb σ₁ mem ctx vb hbσ
          have hab₁₂ : ∀ u, u < st.next → σ₂[u]? = σ[u]? := above_trans hab₁ hab₂ hn₁
          have ha₂ : σ₂[a']? = some va := by
            rw [hab₂ a' (hla fun u hu' => Nat.lt_of_lt_of_le (hau u hu') hN)]; exact ha₁
          let σ₃ := σ₂.insert r1 (va + vb + 1)
          let σ₄ := σ₃.insert r2 (if va + vb + 1 ≤ va then 1 else 0)
          have hs3 : Inst.exec σ₂ mem ctx (.op leaRow [r1] [.m { base := some (.r a'), index := some (b', .one), disp := 1 }]) =
              some (σ₃, mem) := exec_lea_add1 ha₂ hb₂
          have hs4 : Inst.exec σ₃ mem ctx (.fused (row .cmp .w64 .MR) [.r r1, .r a'] (X86.Op.setccM .unsignedLe) [r2] []) =
              some (σ₄, mem) := exec_cmp_setbe Std.HashMap.getElem?_insert_self (by show σ₃[a']? = some va; rw [insert_ne hne'.symm]; exact ha₂)
          refine ⟨σ₄, ?_, limb_result fun u hlt => ?_⟩
          · rw [execSeq_append (by rw [execSeq_append he₁, he₂])]
            simp only [execSeq, hs3, hs4, Option.bind_eq_bind, Option.bind_some]
          · simp only [hkBeq, Bool.false_eq_true, ↓reduceIte, show UInt64.ofNat 1 = (1 : Word) from rfl]
            rw [← addCarry_cout_one va vb]
            by_cases h2 : r2 = u
            · subst h2; simp [σ₄]
            · rw [insert_ne h2, insert_ne h2]
              by_cases h1 : r1 = u
              · subst h1; simp [σ₃]
              · rw [insert_ne h1, insert_ne h1, hab₁₂ u hlt]
        · simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
          sel_simp [Option.some.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨(Ext.of_le hn₁ hc₁).trans ((Ext.of_le hn₂ hc₂).trans (Ext.of_le (by simp; vomega) (by simp))),
            fun N ρ σ ρ' mem mem' ctx hcl hN hu hd hx hp hag => ?_⟩
          simp only [Lir.Stmt.exec, Lir.LimbOp.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
            Option.some.injEq, Prod.mk.injEq] at hx
          obtain ⟨_, ⟨va, ha, vb, hb, vc, hc, rfl⟩, rfl, rfl⟩ := hx
          simp only [Lir.Arg.eval, Option.some.injEq] at hc; subst hc
          have hau : ∀ u ∈ a.uses, u < N := fun u hu' => hu u (by simp [Lir.Stmt.uses, Lir.LimbOp.uses, hu'])
          have hbu : ∀ u ∈ b.uses, u < N := fun u hu' => hu u (by simp [Lir.Stmt.uses, Lir.LimbOp.uses, hu'])
          have hreads : ∀ u, u = a' ∨ u = b' →
              u ∈ readsOf (preA ++ preB ++ [
                .op leaRow [st₂.next] [.m { base := some (.r a'), index := some (b', .one), disp := 1 }],
                .fused (row .cmp .w64 .MR) [.r st₂.next, .r a'] (X86.Op.setccM .unsignedLe) [st₂.next + 1] [],
                .move r1 st₂.next,
                .move r2 (st₂.next + 1)]) := by
            intro u hu'
            rw [readsOf_append]
            exact List.mem_append_right _ (by rcases hu' with rfl | rfl <;> simp [Inst.uses, xargsRegs, XArg.regs, Amode.regs])
          have haσ : a.eval σ = some va := hag.arg (fun u hu' => hreads u (.inl (hua u hu'))) hau ha
          obtain ⟨σ₁, he₁, ha₁, hab₁⟩ := hva σ mem ctx va haσ
          have hbσ : b.eval σ₁ = some vb :=
            ((hag.mono fun u hu' => hreads u (.inr (hub u hu'))).above hab₁ hN).arg (fun _ hu' => hu') hbu hb
          obtain ⟨σ₂, he₂, hb₂, hab₂⟩ := hvb σ₁ mem ctx vb hbσ
          have hab₁₂ : ∀ u, u < st.next → σ₂[u]? = σ[u]? := above_trans hab₁ hab₂ hn₁
          have haLt : a' < st₂.next := Nat.lt_of_lt_of_le (hla fun u hu' => Nat.lt_of_lt_of_le (hau u hu') hN) hn₂
          have hr1Lt : r1 < st₂.next := Nat.lt_of_lt_of_le (hd r1 (by simp [Lir.Stmt.defs])) (Nat.le_trans hN hst₁₂)
          have ha₂ : σ₂[a']? = some va := by
            rw [hab₂ a' (hla fun u hu' => Nat.lt_of_lt_of_le (hau u hu') hN)]; exact ha₁
          let s1 := st₂.next
          let c1 := st₂.next + 1
          let σ₃ := σ₂.insert s1 (va + vb + 1)
          let σ₄ := σ₃.insert c1 (if va + vb + 1 ≤ va then 1 else 0)
          let σ₅ := σ₄.insert r1 (va + vb + 1)
          let σ₆ := σ₅.insert r2 (if va + vb + 1 ≤ va then 1 else 0)
          have hs3 : Inst.exec σ₂ mem ctx (.op leaRow [s1] [.m { base := some (.r a'), index := some (b', .one), disp := 1 }]) =
              some (σ₃, mem) := exec_lea_add1 ha₂ hb₂
          have hs4 : Inst.exec σ₃ mem ctx (.fused (row .cmp .w64 .MR) [.r s1, .r a'] (X86.Op.setccM .unsignedLe) [c1] []) =
              some (σ₄, mem) := exec_cmp_setbe Std.HashMap.getElem?_insert_self (by show σ₃[a']? = some va; rw [insert_ne (by vomega)]; exact ha₂)
          have hs5 : Inst.exec σ₄ mem ctx (.move r1 s1) = some (σ₅, mem) :=
            exec_move (by show σ₄[s1]? = some (va + vb + 1); rw [insert_ne (by vomega)]; exact Std.HashMap.getElem?_insert_self)
          have hs6 : Inst.exec σ₅ mem ctx (.move r2 c1) = some (σ₆, mem) :=
            exec_move (by show σ₅[c1]? = some (if va + vb + 1 ≤ va then 1 else 0); rw [insert_ne (by vomega)]; exact Std.HashMap.getElem?_insert_self)
          refine ⟨σ₆, ?_, limb_result fun u hlt => ?_⟩
          · rw [execSeq_append (by rw [execSeq_append he₁, he₂])]
            change execSeq σ₂ mem ctx [.op leaRow [s1] [.m { base := some (.r a'), index := some (b', .one), disp := 1 }],
              .fused (row .cmp .w64 .MR) [.r s1, .r a'] (X86.Op.setccM .unsignedLe) [c1] [],
              .move r1 s1, .move r2 c1] = some (σ₆, mem)
            simp only [execSeq, hs3, hs4, hs5, hs6, Option.bind_eq_bind, Option.bind_some]
          · simp only [hkBeq, Bool.false_eq_true, ↓reduceIte, show UInt64.ofNat 1 = (1 : Word) from rfl]
            rw [← addCarry_cout_one va vb]
            by_cases h2 : r2 = u
            · subst h2; simp [σ₆]
            · rw [insert_ne h2, insert_ne h2]
              by_cases h1 : r1 = u
              · subst h1; simp [σ₅]
              · have huLt : u < st₂.next := Nat.lt_of_lt_of_le hlt hst₁₂
                rw [insert_ne h1, insert_ne h1]
                show σ₄[u]? = σ[u]?
                rw [insert_ne (by vomega), insert_ne (by vomega), hab₁₂ u hlt]
    | v c' =>
      have hgen :
          (do let (a', preA) ← argReg a; let (b', preB) ← argReg b
              let z0 ← fresh; let s1 ← fresh; let c1 ← fresh
              fire "limb.addCarry"
              if b' != r1 then
                return preA ++ preB ++ [
                  .zero z0,
                  .op leaRow [s1] [.m { base := some (.r a'), index := some (b', .one) }],
                  .fused (row .cmp .w64 .MR) [.r z0, .r c'] (row .adc .w64 .MR) [r1] [.r a', .r b'],
                  .fused (row .cmp .w64 .MR) [.r s1, .r b'] (row .adc .w64 .MI8) [c1] [.r z0, .i 0],
                  .fused (row .cmp .w64 .MR) [.r r1, .r s1] (row .adc .w64 .MI8) [r2] [.r c1, .i 0]]
              else
                return preA ++ preB ++ [
                  .zero z0,
                  .op leaRow [s1] [.m { base := some (.r a'), index := some (b', .one) }],
                  .fused (row .cmp .w64 .MR) [.r s1, .r a'] (row .adc .w64 .MI8) [c1] [.r z0, .i 0],
                  .fused (row .cmp .w64 .MR) [.r z0, .r c'] (row .adc .w64 .MI8) [r1] [.r s1, .i 0],
                  .fused (row .cmp .w64 .MR) [.r r1, .r s1] (row .adc .w64 .MI8) [r2] [.r c1, .i 0]] : SelM _) c st = .ok (is, st') →
          StmtOk c st st' (.limb r1 r2 (.addCarry64 a b (.v c'))) is := by
        intro hg
        rw [bind_ok] at hg
        obtain ⟨⟨a', preA⟩, st₁, h₁, hg⟩ := hg
        rw [bind_ok] at hg
        obtain ⟨⟨b', preB⟩, st₂, h₂, hg⟩ := hg
        obtain ⟨hn₁, hc₁, -, hua, hla, hva⟩ := argReg_spec h₁
        obtain ⟨hn₂, hc₂, -, hub, hlb, hvb⟩ := argReg_spec h₂
        have hst₁₂ : st.next ≤ st₂.next := Nat.le_trans hn₁ hn₂
        by_cases hne : b' != r1
        · simp only [hne, ↓reduceIte] at hg
          sel_simp [Option.some.injEq] at hg
          obtain ⟨rfl, rfl⟩ := hg
          have hne' : b' ≠ r1 := by simpa [bne_iff_ne] using hne
          refine ⟨(Ext.of_le hn₁ hc₁).trans ((Ext.of_le hn₂ hc₂).trans (Ext.of_le (by simp; vomega) (by simp))),
            fun N ρ σ ρ' mem mem' ctx hcl hN hu hd hx hp hag => ?_⟩
          simp only [Lir.Stmt.exec, Lir.LimbOp.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
            Option.some.injEq, Prod.mk.injEq] at hx
          obtain ⟨_, ⟨va, ha, vb, hb, vc, hc, rfl⟩, rfl, rfl⟩ := hx
          have hau : ∀ u ∈ a.uses, u < N := fun u hu' => hu u (by simp [Lir.Stmt.uses, Lir.LimbOp.uses, hu'])
          have hbu : ∀ u ∈ b.uses, u < N := fun u hu' => hu u (by simp [Lir.Stmt.uses, Lir.LimbOp.uses, hu'])
          have hcu : c' < N := hu c' (by simp [Lir.Stmt.uses, Lir.LimbOp.uses, uses_v])
          have hreads : ∀ u, u = a' ∨ u = b' ∨ u = c' →
              u ∈ readsOf (preA ++ preB ++ [
                .zero st₂.next,
                .op leaRow [st₂.next + 1] [.m { base := some (.r a'), index := some (b', .one) }],
                .fused (row .cmp .w64 .MR) [.r st₂.next, .r c'] (row .adc .w64 .MR) [r1] [.r a', .r b'],
                .fused (row .cmp .w64 .MR) [.r (st₂.next + 1), .r b'] (row .adc .w64 .MI8) [st₂.next + 1 + 1] [.r st₂.next, .i 0],
                .fused (row .cmp .w64 .MR) [.r r1, .r (st₂.next + 1)] (row .adc .w64 .MI8) [r2] [.r (st₂.next + 1 + 1), .i 0]]) := by
            intro u hu'
            rw [readsOf_append]
            exact List.mem_append_right _ (by rcases hu' with rfl | rfl | rfl <;> simp [Inst.uses, xargsRegs, XArg.regs, Amode.regs])
          have haσ : a.eval σ = some va := hag.arg (fun u hu' => hreads u (.inl (hua u hu'))) hau ha
          obtain ⟨σ₁, he₁, ha₁, hab₁⟩ := hva σ mem ctx va haσ
          have hbσ : b.eval σ₁ = some vb :=
            ((hag.mono fun u hu' => hreads u (.inr (.inl (hub u hu')))).above hab₁ hN).arg (fun _ hu' => hu') hbu hb
          obtain ⟨σ₂, he₂, hb₂, hab₂⟩ := hvb σ₁ mem ctx vb hbσ
          have hab₁₂ : ∀ u, u < st.next → σ₂[u]? = σ[u]? := above_trans hab₁ hab₂ hn₁
          have hc₂' : σ₂[c']? = some vc := by
            rw [hab₁₂ c' (Nat.lt_of_lt_of_le hcu hN)]
            exact hag.get (hreads c' (.inr (.inr rfl))) hcu hc
          have haLt : a' < st₂.next := Nat.lt_of_lt_of_le (hla fun u hu' => Nat.lt_of_lt_of_le (hau u hu') hN) hn₂
          have hbLt : b' < st₂.next := hlb fun u hu' => Nat.lt_of_lt_of_le (hbu u hu') (Nat.le_trans hN hn₁)
          have hcLt : c' < st₂.next := Nat.lt_of_lt_of_le hcu (Nat.le_trans hN hst₁₂)
          have hr1Lt : r1 < st₂.next := Nat.lt_of_lt_of_le (hd r1 (by simp [Lir.Stmt.defs])) (Nat.le_trans hN hst₁₂)
          have ha₂ : σ₂[a']? = some va := by
            rw [hab₂ a' (hla fun u hu' => Nat.lt_of_lt_of_le (hau u hu') hN)]; exact ha₁
          let z0 := st₂.next
          let s1 := st₂.next + 1
          let c1 := st₂.next + 1 + 1
          let cin : Nat := if vc == 0 then 0 else 1
          let vsum := va + vb + UInt64.ofNat cin
          let vcout : Word := if 2 ^ 64 ≤ va.toNat + vb.toNat + cin then 1 else 0
          let σ₃ := σ₂.insert z0 0
          let σ₄ := σ₃.insert s1 (va + vb)
          let σ₅ := σ₄.insert r1 vsum
          let σ₆ := σ₅.insert c1 ((0 : Word) + (if va + vb < vb then 1 else 0))
          let σ₇ := σ₆.insert r2 vcout
          have hs3 : Inst.exec σ₂ mem ctx (.zero z0) = some (σ₃, mem) := exec_zero σ₂ mem ctx z0
          have hs4 : Inst.exec σ₃ mem ctx (.op leaRow [s1] [.m { base := some (.r a'), index := some (b', .one) }]) =
              some (σ₄, mem) := exec_lea_add0
            (by show σ₃[a']? = some va; rw [insert_ne (by vomega)]; exact ha₂)
            (by show σ₃[b']? = some vb; rw [insert_ne (by vomega)]; exact hb₂)
          have hs5 : Inst.exec σ₄ mem ctx
              (.fused (row .cmp .w64 .MR) [.r z0, .r c'] (row .adc .w64 .MR) [r1] [.r a', .r b']) = some (σ₅, mem) := by
            have := exec_fusedCarryMR false (u := z0) (v := c') (x := r1) (src := a') (rhs := b') (mem := mem) (ctx := ctx)
              (by show σ₄[z0]? = some 0; rw [insert_ne (by vomega)]; exact Std.HashMap.getElem?_insert_self)
              (by show σ₄[c']? = some vc; rw [insert_ne (by vomega), insert_ne (by vomega)]; exact hc₂')
              (by show σ₄[a']? = some va; rw [insert_ne (by vomega), insert_ne (by vomega)]; exact ha₂)
              (by show σ₄[b']? = some vb; rw [insert_ne (by vomega), insert_ne (by vomega)]; exact hb₂)
            dsimp only [Bool.false_eq_true, ↓reduceIte, row] at this ⊢
            rw [zero_lt_iff_ne] at this
            exact this
          have hs6 : Inst.exec σ₅ mem ctx
              (.fused (row .cmp .w64 .MR) [.r s1, .r b'] (row .adc .w64 .MI8) [c1] [.r z0, .i 0]) = some (σ₆, mem) := by
            have := exec_fusedCarry false (u := s1) (v := b') (x := c1) (src := z0) (mem := mem) (ctx := ctx)
              (by show σ₅[s1]? = some (va + vb); rw [insert_ne (by vomega)]; exact Std.HashMap.getElem?_insert_self)
              (by show σ₅[b']? = some vb; rw [insert_ne hne'.symm, insert_ne (by vomega), insert_ne (by vomega)]; exact hb₂)
              (by show σ₅[z0]? = some 0; rw [insert_ne (by vomega), insert_ne (by vomega)]; exact Std.HashMap.getElem?_insert_self)
            dsimp only [Bool.false_eq_true, ↓reduceIte, row] at this ⊢
            exact this
          have hs7 : Inst.exec σ₆ mem ctx
              (.fused (row .cmp .w64 .MR) [.r r1, .r s1] (row .adc .w64 .MI8) [r2] [.r c1, .i 0]) = some (σ₇, mem) := by
            have := exec_fusedCarry false (u := r1) (v := s1) (x := r2) (src := c1) (mem := mem) (ctx := ctx)
              (by show σ₆[r1]? = some vsum; rw [insert_ne (by vomega)]; exact Std.HashMap.getElem?_insert_self)
              (by show σ₆[s1]? = some (va + vb); rw [insert_ne (by vomega), insert_ne (by vomega)]; exact Std.HashMap.getElem?_insert_self)
              (by show σ₆[c1]? = some ((0 : Word) + (if va + vb < vb then 1 else 0)); exact Std.HashMap.getElem?_insert_self)
            have hvcout := addCarry_cout_b va vb vc
            dsimp only [Bool.false_eq_true, ↓reduceIte, row] at this ⊢
            rw [hvcout] at this
            exact this
          refine ⟨σ₇, ?_, limb_result fun u hlt => ?_⟩
          · rw [execSeq_append (by rw [execSeq_append he₁, he₂])]
            change execSeq σ₂ mem ctx [.zero z0,
              .op leaRow [s1] [.m { base := some (.r a'), index := some (b', .one) }],
              .fused (row .cmp .w64 .MR) [.r z0, .r c'] (row .adc .w64 .MR) [r1] [.r a', .r b'],
              .fused (row .cmp .w64 .MR) [.r s1, .r b'] (row .adc .w64 .MI8) [c1] [.r z0, .i 0],
              .fused (row .cmp .w64 .MR) [.r r1, .r s1] (row .adc .w64 .MI8) [r2] [.r c1, .i 0]] = some (σ₇, mem)
            simp only [execSeq, hs3, hs4, hs5, hs6, hs7, Option.bind_eq_bind, Option.bind_some]
          · by_cases h2 : r2 = u
            · subst h2; exact Std.HashMap.getElem?_insert_self.trans Std.HashMap.getElem?_insert_self.symm
            · rw [insert_ne h2, insert_ne h2]
              have huLt : u < st₂.next := Nat.lt_of_lt_of_le hlt hst₁₂
              show σ₆[u]? = (σ.insert r1 vsum)[u]?
              rw [insert_ne (by vomega)]
              by_cases h1 : r1 = u
              · subst h1; exact Std.HashMap.getElem?_insert_self.trans Std.HashMap.getElem?_insert_self.symm
              · rw [insert_ne h1, insert_ne h1]
                show σ₄[u]? = σ[u]?
                rw [insert_ne (by vomega), insert_ne (by vomega), hab₁₂ u hlt]
        · simp only [hne, Bool.false_eq_true, ↓reduceIte] at hg
          sel_simp [Option.some.injEq] at hg
          obtain ⟨rfl, rfl⟩ := hg
          refine ⟨(Ext.of_le hn₁ hc₁).trans ((Ext.of_le hn₂ hc₂).trans (Ext.of_le (by simp; vomega) (by simp))),
            fun N ρ σ ρ' mem mem' ctx hcl hN hu hd hx hp hag => ?_⟩
          simp only [Lir.Stmt.exec, Lir.LimbOp.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
            Option.some.injEq, Prod.mk.injEq] at hx
          obtain ⟨_, ⟨va, ha, vb, hb, vc, hc, rfl⟩, rfl, rfl⟩ := hx
          have hau : ∀ u ∈ a.uses, u < N := fun u hu' => hu u (by simp [Lir.Stmt.uses, Lir.LimbOp.uses, hu'])
          have hbu : ∀ u ∈ b.uses, u < N := fun u hu' => hu u (by simp [Lir.Stmt.uses, Lir.LimbOp.uses, hu'])
          have hcu : c' < N := hu c' (by simp [Lir.Stmt.uses, Lir.LimbOp.uses, uses_v])
          have hreads : ∀ u, u = a' ∨ u = b' ∨ u = c' →
              u ∈ readsOf (preA ++ preB ++ [
                .zero st₂.next,
                .op leaRow [st₂.next + 1] [.m { base := some (.r a'), index := some (b', .one) }],
                .fused (row .cmp .w64 .MR) [.r (st₂.next + 1), .r a'] (row .adc .w64 .MI8) [st₂.next + 1 + 1] [.r st₂.next, .i 0],
                .fused (row .cmp .w64 .MR) [.r st₂.next, .r c'] (row .adc .w64 .MI8) [r1] [.r (st₂.next + 1), .i 0],
                .fused (row .cmp .w64 .MR) [.r r1, .r (st₂.next + 1)] (row .adc .w64 .MI8) [r2] [.r (st₂.next + 1 + 1), .i 0]]) := by
            intro u hu'
            rw [readsOf_append]
            exact List.mem_append_right _ (by rcases hu' with rfl | rfl | rfl <;> simp [Inst.uses, xargsRegs, XArg.regs, Amode.regs])
          have haσ : a.eval σ = some va := hag.arg (fun u hu' => hreads u (.inl (hua u hu'))) hau ha
          obtain ⟨σ₁, he₁, ha₁, hab₁⟩ := hva σ mem ctx va haσ
          have hbσ : b.eval σ₁ = some vb :=
            ((hag.mono fun u hu' => hreads u (.inr (.inl (hub u hu')))).above hab₁ hN).arg (fun _ hu' => hu') hbu hb
          obtain ⟨σ₂, he₂, hb₂, hab₂⟩ := hvb σ₁ mem ctx vb hbσ
          have hab₁₂ : ∀ u, u < st.next → σ₂[u]? = σ[u]? := above_trans hab₁ hab₂ hn₁
          have hc₂' : σ₂[c']? = some vc := by
            rw [hab₁₂ c' (Nat.lt_of_lt_of_le hcu hN)]
            exact hag.get (hreads c' (.inr (.inr rfl))) hcu hc
          have haLt : a' < st₂.next := Nat.lt_of_lt_of_le (hla fun u hu' => Nat.lt_of_lt_of_le (hau u hu') hN) hn₂
          have hbLt : b' < st₂.next := hlb fun u hu' => Nat.lt_of_lt_of_le (hbu u hu') (Nat.le_trans hN hn₁)
          have hcLt : c' < st₂.next := Nat.lt_of_lt_of_le hcu (Nat.le_trans hN hst₁₂)
          have hr1Lt : r1 < st₂.next := Nat.lt_of_lt_of_le (hd r1 (by simp [Lir.Stmt.defs])) (Nat.le_trans hN hst₁₂)
          have ha₂ : σ₂[a']? = some va := by
            rw [hab₂ a' (hla fun u hu' => Nat.lt_of_lt_of_le (hau u hu') hN)]; exact ha₁
          let z0 := st₂.next
          let s1 := st₂.next + 1
          let c1 := st₂.next + 1 + 1
          let σ₃ := σ₂.insert z0 0
          let σ₄ := σ₃.insert s1 (va + vb)
          let σ₅ := σ₄.insert c1 ((0 : Word) + (if va + vb < va then 1 else 0))
          let cin : Nat := if vc == 0 then 0 else 1
          let vsum := va + vb + UInt64.ofNat cin
          let vcout : Word := if 2 ^ 64 ≤ va.toNat + vb.toNat + cin then 1 else 0
          let σ₆ := σ₅.insert r1 vsum
          let σ₇ := σ₆.insert r2 vcout
          have hs3 : Inst.exec σ₂ mem ctx (.zero z0) = some (σ₃, mem) := exec_zero σ₂ mem ctx z0
          have hs4 : Inst.exec σ₃ mem ctx (.op leaRow [s1] [.m { base := some (.r a'), index := some (b', .one) }]) =
              some (σ₄, mem) := exec_lea_add0
            (by show σ₃[a']? = some va; rw [insert_ne (by vomega)]; exact ha₂)
            (by show σ₃[b']? = some vb; rw [insert_ne (by vomega)]; exact hb₂)
          have hs5 : Inst.exec σ₄ mem ctx
              (.fused (row .cmp .w64 .MR) [.r s1, .r a'] (row .adc .w64 .MI8) [c1] [.r z0, .i 0]) = some (σ₅, mem) := by
            have := exec_fusedCarry false (u := s1) (v := a') (x := c1) (src := z0) (mem := mem) (ctx := ctx)
              (by show σ₄[s1]? = some (va + vb); exact Std.HashMap.getElem?_insert_self)
              (by show σ₄[a']? = some va; rw [insert_ne (by vomega), insert_ne (by vomega)]; exact ha₂)
              (by show σ₄[z0]? = some 0; rw [insert_ne (by vomega)]; exact Std.HashMap.getElem?_insert_self)
            dsimp only [Bool.false_eq_true, ↓reduceIte, row] at this ⊢; exact this
          have hs6 : Inst.exec σ₅ mem ctx
              (.fused (row .cmp .w64 .MR) [.r z0, .r c'] (row .adc .w64 .MI8) [r1] [.r s1, .i 0]) = some (σ₆, mem) := by
            have := exec_fusedCarry false (u := z0) (v := c') (x := r1) (src := s1) (mem := mem) (ctx := ctx)
              (by show σ₅[z0]? = some 0; rw [insert_ne (by vomega), insert_ne (by vomega)]; exact Std.HashMap.getElem?_insert_self)
              (by show σ₅[c']? = some vc; rw [insert_ne (by vomega), insert_ne (by vomega), insert_ne (by vomega)]; exact hc₂')
              (by show σ₅[s1]? = some (va + vb); rw [insert_ne (by vomega)]; exact Std.HashMap.getElem?_insert_self)
            dsimp only [Bool.false_eq_true, ↓reduceIte, row] at this ⊢
            rw [zero_lt_iff_ne] at this; exact this
          have hs7 : Inst.exec σ₆ mem ctx
              (.fused (row .cmp .w64 .MR) [.r r1, .r s1] (row .adc .w64 .MI8) [r2] [.r c1, .i 0]) = some (σ₇, mem) := by
            have := exec_fusedCarry false (u := r1) (v := s1) (x := r2) (src := c1) (mem := mem) (ctx := ctx)
              (by show σ₆[r1]? = some vsum; exact Std.HashMap.getElem?_insert_self)
              (by show σ₆[s1]? = some (va + vb); rw [insert_ne (by vomega), insert_ne (by vomega)]; exact Std.HashMap.getElem?_insert_self)
              (by show σ₆[c1]? = some ((0 : Word) + (if va + vb < va then 1 else 0))
                  rw [insert_ne (by vomega)]; exact Std.HashMap.getElem?_insert_self)
            have hvcout := addCarry_cout va vb vc
            dsimp only [Bool.false_eq_true, ↓reduceIte, row] at this ⊢
            rw [hvcout] at this; exact this
          refine ⟨σ₇, ?_, limb_result fun u hlt => ?_⟩
          · rw [execSeq_append (by rw [execSeq_append he₁, he₂])]
            change execSeq σ₂ mem ctx [.zero z0,
              .op leaRow [s1] [.m { base := some (.r a'), index := some (b', .one) }],
              .fused (row .cmp .w64 .MR) [.r s1, .r a'] (row .adc .w64 .MI8) [c1] [.r z0, .i 0],
              .fused (row .cmp .w64 .MR) [.r z0, .r c'] (row .adc .w64 .MI8) [r1] [.r s1, .i 0],
              .fused (row .cmp .w64 .MR) [.r r1, .r s1] (row .adc .w64 .MI8) [r2] [.r c1, .i 0]] = some (σ₇, mem)
            simp only [execSeq, hs3, hs4, hs5, hs6, hs7, Option.bind_eq_bind, Option.bind_some]
          · by_cases h2 : r2 = u
            · subst h2; exact Std.HashMap.getElem?_insert_self.trans Std.HashMap.getElem?_insert_self.symm
            · rw [insert_ne h2, insert_ne h2]
              by_cases h1 : r1 = u
              · subst h1; exact Std.HashMap.getElem?_insert_self.trans Std.HashMap.getElem?_insert_self.symm
              · have huLt : u < st₂.next := Nat.lt_of_lt_of_le hlt hst₁₂
                rw [insert_ne h1, insert_ne h1]
                show σ₅[u]? = σ[u]?
                rw [insert_ne (by vomega), insert_ne (by vomega), insert_ne (by vomega), hab₁₂ u hlt]
      by_cases hb0 : b == .imm 0
      · simp only [hb0, ↓reduceIte] at h
        have hb0' : b = .imm 0 := by simpa [beq_iff_eq] using hb0
        subst hb0'
        rw [bind_ok] at h
        obtain ⟨⟨a', preA⟩, st₁, h₁, h⟩ := h
        obtain ⟨hn₁, hc₁, -, hua, hla, hva⟩ := argReg_spec h₁
        by_cases hne : a' != r1
        · simp only [hne, ↓reduceIte] at h
          sel_simp [Option.some.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hne' : a' ≠ r1 := by simpa [bne_iff_ne] using hne
          refine ⟨(Ext.of_le hn₁ hc₁).trans (Ext.of_le (by simp) (by simp)),
            fun N ρ σ ρ' mem mem' ctx hcl hN hu hd hx hp hag => ?_⟩
          simp only [Lir.Stmt.exec, Lir.LimbOp.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
            Option.some.injEq, Prod.mk.injEq] at hx
          obtain ⟨_, ⟨va, ha, vb, hb, vc, hc, rfl⟩, rfl, rfl⟩ := hx
          simp only [Lir.Arg.eval, Option.some.injEq] at hb; subst hb
          have hau : ∀ u ∈ a.uses, u < N := fun u hu' => hu u (by simp [Lir.Stmt.uses, Lir.LimbOp.uses, hu'])
          have hcu : c' < N := hu c' (by simp [Lir.Stmt.uses, Lir.LimbOp.uses, uses_v])
          have hreads : ∀ u, u = a' ∨ u = c' →
              u ∈ readsOf (preA ++ [
                .zero st₁.next,
                .fused (row .cmp .w64 .MR) [.r st₁.next, .r c'] (row .adc .w64 .MI8) [r1] [.r a', .i 0],
                .fused (row .cmp .w64 .MR) [.r r1, .r a'] (row .adc .w64 .MI8) [r2] [.r st₁.next, .i 0]]) := by
            intro u hu'
            rw [readsOf_append]
            exact List.mem_append_right _ (by rcases hu' with rfl | rfl <;> simp [Inst.uses, xargsRegs, XArg.regs])
          have haσ : a.eval σ = some va := hag.arg (fun u hu' => hreads u (.inl (hua u hu'))) hau ha
          obtain ⟨σ₁, he₁, ha₁, hab₁⟩ := hva σ mem ctx va haσ
          have hc₁' : σ₁[c']? = some vc := by
            rw [hab₁ c' (Nat.lt_of_lt_of_le hcu hN)]
            exact hag.get (hreads c' (.inr rfl)) hcu hc
          have haLt : a' < st₁.next := hla fun u hu' => Nat.lt_of_lt_of_le (hau u hu') hN
          have hcLt : c' < st₁.next := Nat.lt_of_lt_of_le hcu (Nat.le_trans hN hn₁)
          have hr1Lt : r1 < st₁.next := Nat.lt_of_lt_of_le (hd r1 (by simp [Lir.Stmt.defs])) (Nat.le_trans hN hn₁)
          let z0 := st₁.next
          let cin : Nat := if vc == 0 then 0 else 1
          let vsum := va + UInt64.ofNat cin
          let vcout : Word := if 2 ^ 64 ≤ va.toNat + 0 + cin then 1 else 0
          let σ₂ := σ₁.insert z0 0
          let σ₃ := σ₂.insert r1 vsum
          let σ₄ := σ₃.insert r2 vcout
          have hs2 : Inst.exec σ₁ mem ctx (.zero z0) = some (σ₂, mem) := exec_zero σ₁ mem ctx z0
          have hs3 : Inst.exec σ₂ mem ctx
              (.fused (row .cmp .w64 .MR) [.r z0, .r c'] (row .adc .w64 .MI8) [r1] [.r a', .i 0]) = some (σ₃, mem) := by
            have := exec_fusedCarry false (u := z0) (v := c') (x := r1) (src := a') (mem := mem) (ctx := ctx)
              (by show σ₂[z0]? = some 0; exact Std.HashMap.getElem?_insert_self)
              (by show σ₂[c']? = some vc; rw [insert_ne (by vomega)]; exact hc₁')
              (by show σ₂[a']? = some va; rw [insert_ne (by vomega)]; exact ha₁)
            dsimp only [Bool.false_eq_true, ↓reduceIte, row] at this ⊢
            rw [zero_lt_iff_ne] at this; exact this
          have hs4 : Inst.exec σ₃ mem ctx
              (.fused (row .cmp .w64 .MR) [.r r1, .r a'] (row .adc .w64 .MI8) [r2] [.r z0, .i 0]) = some (σ₄, mem) := by
            have := exec_fusedCarry false (u := r1) (v := a') (x := r2) (src := z0) (mem := mem) (ctx := ctx)
              (by show σ₃[r1]? = some vsum; exact Std.HashMap.getElem?_insert_self)
              (by show σ₃[a']? = some va; rw [insert_ne hne'.symm, insert_ne (by vomega)]; exact ha₁)
              (by show σ₃[z0]? = some 0; rw [insert_ne (by vomega)]; exact Std.HashMap.getElem?_insert_self)
            have hvcout := addCarry_cout_bzero va vc
            dsimp only [Bool.false_eq_true, ↓reduceIte, row] at this ⊢
            rw [hvcout] at this; exact this
          refine ⟨σ₄, ?_, limb_result fun u hlt => ?_⟩
          · rw [execSeq_append he₁]
            change execSeq σ₁ mem ctx [.zero z0,
              .fused (row .cmp .w64 .MR) [.r z0, .r c'] (row .adc .w64 .MI8) [r1] [.r a', .i 0],
              .fused (row .cmp .w64 .MR) [.r r1, .r a'] (row .adc .w64 .MI8) [r2] [.r z0, .i 0]] = some (σ₄, mem)
            simp only [execSeq, hs2, hs3, hs4, Option.bind_eq_bind, Option.bind_some]
          · simp only [UInt64.add_zero, UInt64.toNat_zero]
            by_cases h2 : r2 = u
            · subst h2; exact Std.HashMap.getElem?_insert_self.trans Std.HashMap.getElem?_insert_self.symm
            · rw [insert_ne h2, insert_ne h2]
              by_cases h1 : r1 = u
              · subst h1; exact Std.HashMap.getElem?_insert_self.trans Std.HashMap.getElem?_insert_self.symm
              · have huLt : u < st₁.next := Nat.lt_of_lt_of_le hlt hn₁
                rw [insert_ne h1, insert_ne h1]
                show σ₂[u]? = σ[u]?
                rw [insert_ne (by vomega), hab₁ u hlt]
        · simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
          sel_simp [Option.some.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨(Ext.of_le hn₁ hc₁).trans (Ext.of_le (by simp; vomega) (by simp)),
            fun N ρ σ ρ' mem mem' ctx hcl hN hu hd hx hp hag => ?_⟩
          simp only [Lir.Stmt.exec, Lir.LimbOp.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
            Option.some.injEq, Prod.mk.injEq] at hx
          obtain ⟨_, ⟨va, ha, vb, hb, vc, hc, rfl⟩, rfl, rfl⟩ := hx
          simp only [Lir.Arg.eval, Option.some.injEq] at hb; subst hb
          have hau : ∀ u ∈ a.uses, u < N := fun u hu' => hu u (by simp [Lir.Stmt.uses, Lir.LimbOp.uses, hu'])
          have hcu : c' < N := hu c' (by simp [Lir.Stmt.uses, Lir.LimbOp.uses, uses_v])
          have hreads : ∀ u, u = a' ∨ u = c' →
              u ∈ readsOf (preA ++ [
                .zero st₁.next,
                .fused (row .cmp .w64 .MR) [.r st₁.next, .r c'] (row .adc .w64 .MI8) [st₁.next + 1] [.r a', .i 0],
                .fused (row .cmp .w64 .MR) [.r (st₁.next + 1), .r a'] (row .adc .w64 .MI8) [st₁.next + 1 + 1] [.r st₁.next, .i 0],
                .move r1 (st₁.next + 1),
                .move r2 (st₁.next + 1 + 1)]) := by
            intro u hu'
            rw [readsOf_append]
            exact List.mem_append_right _ (by rcases hu' with rfl | rfl <;> simp [Inst.uses, xargsRegs, XArg.regs])
          have haσ : a.eval σ = some va := hag.arg (fun u hu' => hreads u (.inl (hua u hu'))) hau ha
          obtain ⟨σ₁, he₁, ha₁, hab₁⟩ := hva σ mem ctx va haσ
          have hc₁' : σ₁[c']? = some vc := by
            rw [hab₁ c' (Nat.lt_of_lt_of_le hcu hN)]
            exact hag.get (hreads c' (.inr rfl)) hcu hc
          have haLt : a' < st₁.next := hla fun u hu' => Nat.lt_of_lt_of_le (hau u hu') hN
          have hcLt : c' < st₁.next := Nat.lt_of_lt_of_le hcu (Nat.le_trans hN hn₁)
          have hr1Lt : r1 < st₁.next := Nat.lt_of_lt_of_le (hd r1 (by simp [Lir.Stmt.defs])) (Nat.le_trans hN hn₁)
          let z0 := st₁.next
          let s1 := st₁.next + 1
          let c1 := st₁.next + 1 + 1
          let cin : Nat := if vc == 0 then 0 else 1
          let vsum := va + UInt64.ofNat cin
          let vcout : Word := if 2 ^ 64 ≤ va.toNat + 0 + cin then 1 else 0
          let σ₂ := σ₁.insert z0 0
          let σ₃ := σ₂.insert s1 vsum
          let σ₄ := σ₃.insert c1 vcout
          let σ₅ := σ₄.insert r1 vsum
          let σ₆ := σ₅.insert r2 vcout
          have hs2 : Inst.exec σ₁ mem ctx (.zero z0) = some (σ₂, mem) := exec_zero σ₁ mem ctx z0
          have hs3 : Inst.exec σ₂ mem ctx
              (.fused (row .cmp .w64 .MR) [.r z0, .r c'] (row .adc .w64 .MI8) [s1] [.r a', .i 0]) = some (σ₃, mem) := by
            have := exec_fusedCarry false (u := z0) (v := c') (x := s1) (src := a') (mem := mem) (ctx := ctx)
              (by show σ₂[z0]? = some 0; exact Std.HashMap.getElem?_insert_self)
              (by show σ₂[c']? = some vc; rw [insert_ne (by vomega)]; exact hc₁')
              (by show σ₂[a']? = some va; rw [insert_ne (by vomega)]; exact ha₁)
            dsimp only [Bool.false_eq_true, ↓reduceIte, row] at this ⊢
            rw [zero_lt_iff_ne] at this; exact this
          have hs4 : Inst.exec σ₃ mem ctx
              (.fused (row .cmp .w64 .MR) [.r s1, .r a'] (row .adc .w64 .MI8) [c1] [.r z0, .i 0]) = some (σ₄, mem) := by
            have := exec_fusedCarry false (u := s1) (v := a') (x := c1) (src := z0) (mem := mem) (ctx := ctx)
              (by show σ₃[s1]? = some vsum; exact Std.HashMap.getElem?_insert_self)
              (by show σ₃[a']? = some va; rw [insert_ne (by vomega), insert_ne (by vomega)]; exact ha₁)
              (by show σ₃[z0]? = some 0; rw [insert_ne (by vomega)]; exact Std.HashMap.getElem?_insert_self)
            have hvcout := addCarry_cout_bzero va vc
            dsimp only [Bool.false_eq_true, ↓reduceIte, row] at this ⊢
            rw [hvcout] at this; exact this
          have hs5 : Inst.exec σ₄ mem ctx (.move r1 s1) = some (σ₅, mem) :=
            exec_move (by show σ₄[s1]? = some vsum; rw [insert_ne (by vomega)]; exact Std.HashMap.getElem?_insert_self)
          have hs6 : Inst.exec σ₅ mem ctx (.move r2 c1) = some (σ₆, mem) :=
            exec_move (by show σ₅[c1]? = some vcout; rw [insert_ne (by vomega)]; exact Std.HashMap.getElem?_insert_self)
          refine ⟨σ₆, ?_, limb_result fun u hlt => ?_⟩
          · rw [execSeq_append he₁]
            change execSeq σ₁ mem ctx [.zero z0,
              .fused (row .cmp .w64 .MR) [.r z0, .r c'] (row .adc .w64 .MI8) [s1] [.r a', .i 0],
              .fused (row .cmp .w64 .MR) [.r s1, .r a'] (row .adc .w64 .MI8) [c1] [.r z0, .i 0],
              .move r1 s1, .move r2 c1] = some (σ₆, mem)
            simp only [execSeq, hs2, hs3, hs4, hs5, hs6, Option.bind_eq_bind, Option.bind_some]
          · simp only [UInt64.add_zero, UInt64.toNat_zero]
            by_cases h2 : r2 = u
            · subst h2; exact Std.HashMap.getElem?_insert_self.trans Std.HashMap.getElem?_insert_self.symm
            · rw [insert_ne h2, insert_ne h2]
              by_cases h1 : r1 = u
              · subst h1; exact Std.HashMap.getElem?_insert_self.trans Std.HashMap.getElem?_insert_self.symm
              · have huLt : u < st₁.next := Nat.lt_of_lt_of_le hlt hn₁
                rw [insert_ne h1, insert_ne h1]
                show σ₄[u]? = σ[u]?
                rw [insert_ne (by vomega), insert_ne (by vomega), insert_ne (by vomega), hab₁ u hlt]
      · simp only [hb0, Bool.false_eq_true, ↓reduceIte] at h
        exact hgen h
  | subBorrow64 a b binArg =>
    unfold selectLimb at h
    cases binArg with
    | imm k =>
      simp only at h
      rw [bind_ok] at h
      obtain ⟨⟨a', preA⟩, st₁, h₁, h⟩ := h
      rw [bind_ok] at h
      obtain ⟨⟨b', preB⟩, st₂, h₂, h⟩ := h
      obtain ⟨hn₁, hc₁, -, hua, hla, hva⟩ := argReg_spec h₁
      obtain ⟨hn₂, hc₂, -, hub, hlb, hvb⟩ := argReg_spec h₂
      have hst₁₂ : st.next ≤ st₂.next := Nat.le_trans hn₁ hn₂
      by_cases hk : k = 0
      · subst hk
        simp only [beq_self_eq_true, ↓reduceIte] at h
        by_cases hne : a' != r2 && b' != r2 && r1 != r2
        · simp only [hne, ↓reduceIte] at h
          sel_simp [Option.some.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [Bool.and_eq_true, bne_iff_ne] at hne
          obtain ⟨⟨hneA, hneB⟩, hneR⟩ := hne
          refine ⟨(Ext.of_le hn₁ hc₁).trans ((Ext.of_le hn₂ hc₂).trans (Ext.fire c _ _)),
            fun N ρ σ ρ' mem mem' ctx hcl hN hu hd hx hp hag => ?_⟩
          simp only [Lir.Stmt.exec, Lir.LimbOp.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
            Option.some.injEq, Prod.mk.injEq] at hx
          obtain ⟨_, ⟨va, ha, vb, hb, vc, hc, rfl⟩, rfl, rfl⟩ := hx
          simp only [Lir.Arg.eval, Option.some.injEq] at hc; subst hc
          have hau : ∀ u ∈ a.uses, u < N := fun u hu' => hu u (by simp [Lir.Stmt.uses, Lir.LimbOp.uses, hu'])
          have hbu : ∀ u ∈ b.uses, u < N := fun u hu' => hu u (by simp [Lir.Stmt.uses, Lir.LimbOp.uses, hu'])
          have hreads : ∀ u, u = a' ∨ u = b' →
              u ∈ readsOf (preA ++ preB ++ [
                .fused (row .cmp .w64 .MR) [.r a', .r b'] (X86.Op.setccM .unsignedLt) [r2] [],
                .op (row .sub .w64 .MR) [r1] [.r a', .r b']]) := by
            intro u hu'
            rw [readsOf_append]
            exact List.mem_append_right _ (by rcases hu' with rfl | rfl <;> simp [Inst.uses, xargsRegs, XArg.regs])
          have haσ : a.eval σ = some va := hag.arg (fun u hu' => hreads u (.inl (hua u hu'))) hau ha
          obtain ⟨σ₁, he₁, ha₁, hab₁⟩ := hva σ mem ctx va haσ
          have hbσ : b.eval σ₁ = some vb :=
            ((hag.mono fun u hu' => hreads u (.inr (hub u hu'))).above hab₁ hN).arg (fun _ hu' => hu') hbu hb
          obtain ⟨σ₂, he₂, hb₂, hab₂⟩ := hvb σ₁ mem ctx vb hbσ
          have hab₁₂ : ∀ u, u < st.next → σ₂[u]? = σ[u]? := above_trans hab₁ hab₂ hn₁
          have ha₂ : σ₂[a']? = some va := by
            rw [hab₂ a' (hla fun u hu' => Nat.lt_of_lt_of_le (hau u hu') hN)]; exact ha₁
          let σ₃ := σ₂.insert r2 (if va < vb then 1 else 0)
          let σ₄ := σ₃.insert r1 (va - vb)
          have hs3 : Inst.exec σ₂ mem ctx (.fused (row .cmp .w64 .MR) [.r a', .r b'] (X86.Op.setccM .unsignedLt) [r2] []) =
              some (σ₃, mem) := exec_cmp_setb ha₂ hb₂
          have hs4 : Inst.exec σ₃ mem ctx (.op (row .sub .w64 .MR) [r1] [.r a', .r b']) = some (σ₄, mem) := by
            have := exec_aluR .sub (.inr rfl) (x := r1) (mem := mem) (ctx := ctx)
              (by show σ₃[a']? = some va; rw [insert_ne hneA.symm]; exact ha₂)
              (by show σ₃[b']? = some vb; rw [insert_ne hneB.symm]; exact hb₂)
            simpa [σ₄, X86.Encode.truncate64, X86.AluOp.eval, X86.AluOp.mnemonic, row] using this
          refine ⟨σ₄, ?_, limb_result fun u hlt => ?_⟩
          · rw [execSeq_append (by rw [execSeq_append he₁, he₂])]
            simp only [execSeq, hs3, hs4, Option.bind_eq_bind, Option.bind_some]
          · simp only [beq_self_eq_true, ↓reduceIte, Nat.add_zero, show UInt64.ofNat 0 = (0 : Word) from rfl, UInt64.sub_zero]
            rw [← subBorrow_bout_zero va vb]
            by_cases h1 : r1 = u
            · subst h1
              rw [Std.HashMap.getElem?_insert_self, insert_ne hneR.symm, Std.HashMap.getElem?_insert_self]
            · rw [insert_ne h1]
              by_cases h2 : r2 = u
              · subst h2; simp [σ₃]
              · rw [insert_ne h2, insert_ne h2, insert_ne h1, hab₁₂ u hlt]
        · simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
          sel_simp [Option.some.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨(Ext.of_le hn₁ hc₁).trans ((Ext.of_le hn₂ hc₂).trans (Ext.of_le (by simp; vomega) (by simp))),
            fun N ρ σ ρ' mem mem' ctx hcl hN hu hd hx hp hag => ?_⟩
          simp only [Lir.Stmt.exec, Lir.LimbOp.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
            Option.some.injEq, Prod.mk.injEq] at hx
          obtain ⟨_, ⟨va, ha, vb, hb, vc, hc, rfl⟩, rfl, rfl⟩ := hx
          simp only [Lir.Arg.eval, Option.some.injEq] at hc; subst hc
          have hau : ∀ u ∈ a.uses, u < N := fun u hu' => hu u (by simp [Lir.Stmt.uses, Lir.LimbOp.uses, hu'])
          have hbu : ∀ u ∈ b.uses, u < N := fun u hu' => hu u (by simp [Lir.Stmt.uses, Lir.LimbOp.uses, hu'])
          have hreads : ∀ u, u = a' ∨ u = b' →
              u ∈ readsOf (preA ++ preB ++ [
                .op (row .sub .w64 .MR) [st₂.next] [.r a', .r b'],
                .fused (row .cmp .w64 .MR) [.r a', .r b'] (X86.Op.setccM .unsignedLt) [st₂.next + 1] [],
                .move r1 st₂.next,
                .move r2 (st₂.next + 1)]) := by
            intro u hu'
            rw [readsOf_append]
            exact List.mem_append_right _ (by rcases hu' with rfl | rfl <;> simp [Inst.uses, xargsRegs, XArg.regs])
          have haσ : a.eval σ = some va := hag.arg (fun u hu' => hreads u (.inl (hua u hu'))) hau ha
          obtain ⟨σ₁, he₁, ha₁, hab₁⟩ := hva σ mem ctx va haσ
          have hbσ : b.eval σ₁ = some vb :=
            ((hag.mono fun u hu' => hreads u (.inr (hub u hu'))).above hab₁ hN).arg (fun _ hu' => hu') hbu hb
          obtain ⟨σ₂, he₂, hb₂, hab₂⟩ := hvb σ₁ mem ctx vb hbσ
          have hab₁₂ : ∀ u, u < st.next → σ₂[u]? = σ[u]? := above_trans hab₁ hab₂ hn₁
          have haLt : a' < st₂.next := Nat.lt_of_lt_of_le (hla fun u hu' => Nat.lt_of_lt_of_le (hau u hu') hN) hn₂
          have hbLt : b' < st₂.next := hlb fun u hu' => Nat.lt_of_lt_of_le (hbu u hu') (Nat.le_trans hN hn₁)
          have hr1Lt : r1 < st₂.next := Nat.lt_of_lt_of_le (hd r1 (by simp [Lir.Stmt.defs])) (Nat.le_trans hN hst₁₂)
          have ha₂ : σ₂[a']? = some va := by
            rw [hab₂ a' (hla fun u hu' => Nat.lt_of_lt_of_le (hau u hu') hN)]; exact ha₁
          let d1 := st₂.next
          let b1 := st₂.next + 1
          let σ₃ := σ₂.insert d1 (va - vb)
          let σ₄ := σ₃.insert b1 (if va < vb then 1 else 0)
          let σ₅ := σ₄.insert r1 (va - vb)
          let σ₆ := σ₅.insert r2 (if va < vb then 1 else 0)
          have hs3 : Inst.exec σ₂ mem ctx (.op (row .sub .w64 .MR) [d1] [.r a', .r b']) = some (σ₃, mem) := by
            have := exec_aluR .sub (.inr rfl) (x := d1) (mem := mem) (ctx := ctx) ha₂ hb₂
            simpa [σ₃, X86.Encode.truncate64, X86.AluOp.eval, X86.AluOp.mnemonic, row] using this
          have hs4 : Inst.exec σ₃ mem ctx (.fused (row .cmp .w64 .MR) [.r a', .r b'] (X86.Op.setccM .unsignedLt) [b1] []) =
              some (σ₄, mem) := exec_cmp_setb
            (by show σ₃[a']? = some va; rw [insert_ne (by vomega)]; exact ha₂)
            (by show σ₃[b']? = some vb; rw [insert_ne (by vomega)]; exact hb₂)
          have hs5 : Inst.exec σ₄ mem ctx (.move r1 d1) = some (σ₅, mem) :=
            exec_move (by show σ₄[d1]? = some (va - vb); rw [insert_ne (by vomega)]; exact Std.HashMap.getElem?_insert_self)
          have hs6 : Inst.exec σ₅ mem ctx (.move r2 b1) = some (σ₆, mem) :=
            exec_move (by show σ₅[b1]? = some (if va < vb then 1 else 0); rw [insert_ne (by vomega)]; exact Std.HashMap.getElem?_insert_self)
          refine ⟨σ₆, ?_, limb_result fun u hlt => ?_⟩
          · rw [execSeq_append (by rw [execSeq_append he₁, he₂])]
            change execSeq σ₂ mem ctx [.op (row .sub .w64 .MR) [d1] [.r a', .r b'],
              .fused (row .cmp .w64 .MR) [.r a', .r b'] (X86.Op.setccM .unsignedLt) [b1] [],
              .move r1 d1, .move r2 b1] = some (σ₆, mem)
            simp only [execSeq, hs3, hs4, hs5, hs6, Option.bind_eq_bind, Option.bind_some]
          · simp only [beq_self_eq_true, ↓reduceIte, Nat.add_zero, show UInt64.ofNat 0 = (0 : Word) from rfl, UInt64.sub_zero]
            rw [← subBorrow_bout_zero va vb]
            by_cases h2 : r2 = u
            · subst h2; simp [σ₆]
            · rw [insert_ne h2, insert_ne h2]
              by_cases h1 : r1 = u
              · subst h1; simp [σ₅]
              · have huLt : u < st₂.next := Nat.lt_of_lt_of_le hlt hst₁₂
                rw [insert_ne h1, insert_ne h1]
                show σ₄[u]? = σ[u]?
                rw [insert_ne (by vomega), insert_ne (by vomega), hab₁₂ u hlt]
      · have hkBeq : (k == 0) = false := beq_false_of_ne hk
        simp only [hkBeq, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hne : a' != r2 && b' != r2 && r1 != r2
        · simp only [hne, ↓reduceIte] at h
          sel_simp [Option.some.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [Bool.and_eq_true, bne_iff_ne] at hne
          obtain ⟨⟨hneA, hneB⟩, hneR⟩ := hne
          refine ⟨(Ext.of_le hn₁ hc₁).trans ((Ext.of_le hn₂ hc₂).trans (Ext.of_le (by simp) (by simp))),
            fun N ρ σ ρ' mem mem' ctx hcl hN hu hd hx hp hag => ?_⟩
          simp only [Lir.Stmt.exec, Lir.LimbOp.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
            Option.some.injEq, Prod.mk.injEq] at hx
          obtain ⟨_, ⟨va, ha, vb, hb, vc, hc, rfl⟩, rfl, rfl⟩ := hx
          simp only [Lir.Arg.eval, Option.some.injEq] at hc; subst hc
          have hau : ∀ u ∈ a.uses, u < N := fun u hu' => hu u (by simp [Lir.Stmt.uses, Lir.LimbOp.uses, hu'])
          have hbu : ∀ u ∈ b.uses, u < N := fun u hu' => hu u (by simp [Lir.Stmt.uses, Lir.LimbOp.uses, hu'])
          have hreads : ∀ u, u = a' ∨ u = b' →
              u ∈ readsOf (preA ++ preB ++ [
                .fused (row .cmp .w64 .MR) [.r a', .r b'] (X86.Op.setccM .unsignedLe) [r2] [],
                .op (row .sub .w64 .MR) [st₂.next] [.r a', .r b'],
                .op (row .sub .w64 .MI8) [r1] [.r st₂.next, .i 1]]) := by
            intro u hu'
            rw [readsOf_append]
            exact List.mem_append_right _ (by rcases hu' with rfl | rfl <;> simp [Inst.uses, xargsRegs, XArg.regs])
          have haσ : a.eval σ = some va := hag.arg (fun u hu' => hreads u (.inl (hua u hu'))) hau ha
          obtain ⟨σ₁, he₁, ha₁, hab₁⟩ := hva σ mem ctx va haσ
          have hbσ : b.eval σ₁ = some vb :=
            ((hag.mono fun u hu' => hreads u (.inr (hub u hu'))).above hab₁ hN).arg (fun _ hu' => hu') hbu hb
          obtain ⟨σ₂, he₂, hb₂, hab₂⟩ := hvb σ₁ mem ctx vb hbσ
          have hab₁₂ : ∀ u, u < st.next → σ₂[u]? = σ[u]? := above_trans hab₁ hab₂ hn₁
          have ha₂ : σ₂[a']? = some va := by
            rw [hab₂ a' (hla fun u hu' => Nat.lt_of_lt_of_le (hau u hu') hN)]; exact ha₁
          let s1 := st₂.next
          let σ₃ := σ₂.insert r2 (if va ≤ vb then 1 else 0)
          let σ₄ := σ₃.insert s1 (va - vb)
          let σ₅ := σ₄.insert r1 (va - vb - 1)
          have hs3 : Inst.exec σ₂ mem ctx (.fused (row .cmp .w64 .MR) [.r a', .r b'] (X86.Op.setccM .unsignedLe) [r2] []) =
              some (σ₃, mem) := exec_cmp_setbe ha₂ hb₂
          have hs4 : Inst.exec σ₃ mem ctx (.op (row .sub .w64 .MR) [s1] [.r a', .r b']) = some (σ₄, mem) := by
            have := exec_aluR .sub (.inr rfl) (x := s1) (mem := mem) (ctx := ctx)
              (by show σ₃[a']? = some va; rw [insert_ne hneA.symm]; exact ha₂)
              (by show σ₃[b']? = some vb; rw [insert_ne hneB.symm]; exact hb₂)
            simpa [σ₄, X86.Encode.truncate64, X86.AluOp.eval, X86.AluOp.mnemonic, row] using this
          have hs5 : Inst.exec σ₄ mem ctx (.op (row .sub .w64 .MI8) [r1] [.r s1, .i 1]) = some (σ₅, mem) := by
            have := exec_aluI .sub (.inr rfl) (.inl rfl) (x := r1) (a := s1) (mem := mem) (ctx := ctx) 1
              (by show σ₄[s1]? = some (va - vb); exact Std.HashMap.getElem?_insert_self)
            simpa [σ₅, X86.Encode.truncate64, X86.AluOp.eval, X86.AluOp.mnemonic, row] using this
          refine ⟨σ₅, ?_, limb_result fun u hlt => ?_⟩
          · rw [execSeq_append (by rw [execSeq_append he₁, he₂])]
            change execSeq σ₂ mem ctx [.fused (row .cmp .w64 .MR) [.r a', .r b'] (X86.Op.setccM .unsignedLe) [r2] [],
              .op (row .sub .w64 .MR) [s1] [.r a', .r b'],
              .op (row .sub .w64 .MI8) [r1] [.r s1, .i 1]] = some (σ₅, mem)
            simp only [execSeq, hs3, hs4, hs5, Option.bind_eq_bind, Option.bind_some]
          · simp only [hkBeq, Bool.false_eq_true, ↓reduceIte, show UInt64.ofNat 1 = (1 : Word) from rfl]
            rw [← subBorrow_bout_one va vb]
            have huLt : u < st₂.next := Nat.lt_of_lt_of_le hlt hst₁₂
            by_cases h1 : r1 = u
            · subst h1
              rw [Std.HashMap.getElem?_insert_self, insert_ne hneR.symm, Std.HashMap.getElem?_insert_self]
            · rw [insert_ne h1]
              show σ₄[u]? = ((σ.insert r1 (va - vb - 1)).insert r2 (if va ≤ vb then 1 else 0))[u]?
              rw [insert_ne (by vomega)]
              by_cases h2 : r2 = u
              · subst h2; simp [σ₃]
              · rw [insert_ne h2, insert_ne h2, insert_ne h1, hab₁₂ u hlt]
        · simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
          sel_simp [Option.some.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨(Ext.of_le hn₁ hc₁).trans ((Ext.of_le hn₂ hc₂).trans (Ext.of_le (by simp; vomega) (by simp))),
            fun N ρ σ ρ' mem mem' ctx hcl hN hu hd hx hp hag => ?_⟩
          simp only [Lir.Stmt.exec, Lir.LimbOp.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
            Option.some.injEq, Prod.mk.injEq] at hx
          obtain ⟨_, ⟨va, ha, vb, hb, vc, hc, rfl⟩, rfl, rfl⟩ := hx
          simp only [Lir.Arg.eval, Option.some.injEq] at hc; subst hc
          have hau : ∀ u ∈ a.uses, u < N := fun u hu' => hu u (by simp [Lir.Stmt.uses, Lir.LimbOp.uses, hu'])
          have hbu : ∀ u ∈ b.uses, u < N := fun u hu' => hu u (by simp [Lir.Stmt.uses, Lir.LimbOp.uses, hu'])
          have hreads : ∀ u, u = a' ∨ u = b' →
              u ∈ readsOf (preA ++ preB ++ [
                .op (row .sub .w64 .MR) [st₂.next] [.r a', .r b'],
                .op (row .sub .w64 .MI8) [st₂.next + 1] [.r st₂.next, .i 1],
                .fused (row .cmp .w64 .MR) [.r a', .r b'] (X86.Op.setccM .unsignedLe) [st₂.next + 1 + 1] [],
                .move r1 (st₂.next + 1),
                .move r2 (st₂.next + 1 + 1)]) := by
            intro u hu'
            rw [readsOf_append]
            exact List.mem_append_right _ (by rcases hu' with rfl | rfl <;> simp [Inst.uses, xargsRegs, XArg.regs])
          have haσ : a.eval σ = some va := hag.arg (fun u hu' => hreads u (.inl (hua u hu'))) hau ha
          obtain ⟨σ₁, he₁, ha₁, hab₁⟩ := hva σ mem ctx va haσ
          have hbσ : b.eval σ₁ = some vb :=
            ((hag.mono fun u hu' => hreads u (.inr (hub u hu'))).above hab₁ hN).arg (fun _ hu' => hu') hbu hb
          obtain ⟨σ₂, he₂, hb₂, hab₂⟩ := hvb σ₁ mem ctx vb hbσ
          have hab₁₂ : ∀ u, u < st.next → σ₂[u]? = σ[u]? := above_trans hab₁ hab₂ hn₁
          have haLt : a' < st₂.next := Nat.lt_of_lt_of_le (hla fun u hu' => Nat.lt_of_lt_of_le (hau u hu') hN) hn₂
          have hbLt : b' < st₂.next := hlb fun u hu' => Nat.lt_of_lt_of_le (hbu u hu') (Nat.le_trans hN hn₁)
          have hr1Lt : r1 < st₂.next := Nat.lt_of_lt_of_le (hd r1 (by simp [Lir.Stmt.defs])) (Nat.le_trans hN hst₁₂)
          have ha₂ : σ₂[a']? = some va := by
            rw [hab₂ a' (hla fun u hu' => Nat.lt_of_lt_of_le (hau u hu') hN)]; exact ha₁
          let s1 := st₂.next
          let d1 := st₂.next + 1
          let b1 := st₂.next + 1 + 1
          let σ₃ := σ₂.insert s1 (va - vb)
          let σ₄ := σ₃.insert d1 (va - vb - 1)
          let σ₅ := σ₄.insert b1 (if va ≤ vb then 1 else 0)
          let σ₆ := σ₅.insert r1 (va - vb - 1)
          let σ₇ := σ₆.insert r2 (if va ≤ vb then 1 else 0)
          have hs3 : Inst.exec σ₂ mem ctx (.op (row .sub .w64 .MR) [s1] [.r a', .r b']) = some (σ₃, mem) := by
            have := exec_aluR .sub (.inr rfl) (x := s1) (mem := mem) (ctx := ctx) ha₂ hb₂
            simpa [σ₃, X86.Encode.truncate64, X86.AluOp.eval, X86.AluOp.mnemonic, row] using this
          have hs4 : Inst.exec σ₃ mem ctx (.op (row .sub .w64 .MI8) [d1] [.r s1, .i 1]) = some (σ₄, mem) := by
            have := exec_aluI .sub (.inr rfl) (.inl rfl) (x := d1) (a := s1) (mem := mem) (ctx := ctx) 1
              (by show σ₃[s1]? = some (va - vb); exact Std.HashMap.getElem?_insert_self)
            simpa [σ₄, X86.Encode.truncate64, X86.AluOp.eval, X86.AluOp.mnemonic, row] using this
          have hs5 : Inst.exec σ₄ mem ctx (.fused (row .cmp .w64 .MR) [.r a', .r b'] (X86.Op.setccM .unsignedLe) [b1] []) =
              some (σ₅, mem) := exec_cmp_setbe
            (by show σ₄[a']? = some va; rw [insert_ne (by vomega), insert_ne (by vomega)]; exact ha₂)
            (by show σ₄[b']? = some vb; rw [insert_ne (by vomega), insert_ne (by vomega)]; exact hb₂)
          have hs6 : Inst.exec σ₅ mem ctx (.move r1 d1) = some (σ₆, mem) :=
            exec_move (by show σ₅[d1]? = some (va - vb - 1); rw [insert_ne (by vomega)]; exact Std.HashMap.getElem?_insert_self)
          have hs7 : Inst.exec σ₆ mem ctx (.move r2 b1) = some (σ₇, mem) :=
            exec_move (by show σ₆[b1]? = some (if va ≤ vb then 1 else 0); rw [insert_ne (by vomega)]; exact Std.HashMap.getElem?_insert_self)
          refine ⟨σ₇, ?_, limb_result fun u hlt => ?_⟩
          · rw [execSeq_append (by rw [execSeq_append he₁, he₂])]
            change execSeq σ₂ mem ctx [.op (row .sub .w64 .MR) [s1] [.r a', .r b'],
              .op (row .sub .w64 .MI8) [d1] [.r s1, .i 1],
              .fused (row .cmp .w64 .MR) [.r a', .r b'] (X86.Op.setccM .unsignedLe) [b1] [],
              .move r1 d1, .move r2 b1] = some (σ₇, mem)
            simp only [execSeq, hs3, hs4, hs5, hs6, hs7, Option.bind_eq_bind, Option.bind_some]
          · simp only [hkBeq, Bool.false_eq_true, ↓reduceIte, show UInt64.ofNat 1 = (1 : Word) from rfl]
            rw [← subBorrow_bout_one va vb]
            by_cases h2 : r2 = u
            · subst h2; simp [σ₇]
            · rw [insert_ne h2, insert_ne h2]
              by_cases h1 : r1 = u
              · subst h1; simp [σ₆]
              · have huLt : u < st₂.next := Nat.lt_of_lt_of_le hlt hst₁₂
                rw [insert_ne h1, insert_ne h1]
                show σ₅[u]? = σ[u]?
                rw [insert_ne (by vomega), insert_ne (by vomega), insert_ne (by vomega), hab₁₂ u hlt]
    | v c' =>
      have hgen :
          (do let (a', preA) ← argReg a; let (b', preB) ← argReg b
              let z0 ← fresh; let d1 ← fresh; let b1 ← fresh
              fire "limb.subBorrow"
              if a' != r1 && b' != r1 then
                return preA ++ preB ++ [
                  .zero z0,
                  .op (row .sub .w64 .MR) [d1] [.r a', .r b'],
                  .fused (row .cmp .w64 .MR) [.r z0, .r c'] (row .sbb .w64 .MI8) [r1] [.r d1, .i 0],
                  .fused (row .cmp .w64 .MR) [.r a', .r b'] (row .adc .w64 .MI8) [b1] [.r z0, .i 0],
                  .fused (row .cmp .w64 .MR) [.r d1, .r r1] (row .adc .w64 .MI8) [r2] [.r b1, .i 0]]
              else
                return preA ++ preB ++ [
                  .zero z0,
                  .op (row .sub .w64 .MR) [d1] [.r a', .r b'],
                  .fused (row .cmp .w64 .MR) [.r a', .r b'] (row .adc .w64 .MI8) [b1] [.r z0, .i 0],
                  .fused (row .cmp .w64 .MR) [.r z0, .r c'] (row .sbb .w64 .MI8) [r1] [.r d1, .i 0],
                  .fused (row .cmp .w64 .MR) [.r d1, .r r1] (row .adc .w64 .MI8) [r2] [.r b1, .i 0]] : SelM _) c st = .ok (is, st') →
          StmtOk c st st' (.limb r1 r2 (.subBorrow64 a b (.v c'))) is := by
        intro hg
        rw [bind_ok] at hg
        obtain ⟨⟨a', preA⟩, st₁, h₁, hg⟩ := hg
        rw [bind_ok] at hg
        obtain ⟨⟨b', preB⟩, st₂, h₂, hg⟩ := hg
        obtain ⟨hn₁, hc₁, -, hua, hla, hva⟩ := argReg_spec h₁
        obtain ⟨hn₂, hc₂, -, hub, hlb, hvb⟩ := argReg_spec h₂
        have hst₁₂ : st.next ≤ st₂.next := Nat.le_trans hn₁ hn₂
        by_cases hne : a' != r1 && b' != r1
        · simp only [hne, ↓reduceIte] at hg
          sel_simp [Option.some.injEq] at hg
          obtain ⟨rfl, rfl⟩ := hg
          simp only [Bool.and_eq_true, bne_iff_ne] at hne
          obtain ⟨hneA, hneB⟩ := hne
          refine ⟨(Ext.of_le hn₁ hc₁).trans ((Ext.of_le hn₂ hc₂).trans (Ext.of_le (by simp; vomega) (by simp))),
            fun N ρ σ ρ' mem mem' ctx hcl hN hu hd hx hp hag => ?_⟩
          simp only [Lir.Stmt.exec, Lir.LimbOp.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
            Option.some.injEq, Prod.mk.injEq] at hx
          obtain ⟨_, ⟨va, ha, vb, hb, vc, hc, rfl⟩, rfl, rfl⟩ := hx
          have hau : ∀ u ∈ a.uses, u < N := fun u hu' => hu u (by simp [Lir.Stmt.uses, Lir.LimbOp.uses, hu'])
          have hbu : ∀ u ∈ b.uses, u < N := fun u hu' => hu u (by simp [Lir.Stmt.uses, Lir.LimbOp.uses, hu'])
          have hcu : c' < N := hu c' (by simp [Lir.Stmt.uses, Lir.LimbOp.uses, uses_v])
          have hreads : ∀ u, u = a' ∨ u = b' ∨ u = c' →
              u ∈ readsOf (preA ++ preB ++ [
                .zero st₂.next,
                .op (row .sub .w64 .MR) [st₂.next + 1] [.r a', .r b'],
                .fused (row .cmp .w64 .MR) [.r st₂.next, .r c'] (row .sbb .w64 .MI8) [r1] [.r (st₂.next + 1), .i 0],
                .fused (row .cmp .w64 .MR) [.r a', .r b'] (row .adc .w64 .MI8) [st₂.next + 1 + 1] [.r st₂.next, .i 0],
                .fused (row .cmp .w64 .MR) [.r (st₂.next + 1), .r r1] (row .adc .w64 .MI8) [r2] [.r (st₂.next + 1 + 1), .i 0]]) := by
            intro u hu'
            rw [readsOf_append]
            exact List.mem_append_right _ (by rcases hu' with rfl | rfl | rfl <;> simp [Inst.uses, xargsRegs, XArg.regs])
          have haσ : a.eval σ = some va := hag.arg (fun u hu' => hreads u (.inl (hua u hu'))) hau ha
          obtain ⟨σ₁, he₁, ha₁, hab₁⟩ := hva σ mem ctx va haσ
          have hbσ : b.eval σ₁ = some vb :=
            ((hag.mono fun u hu' => hreads u (.inr (.inl (hub u hu')))).above hab₁ hN).arg (fun _ hu' => hu') hbu hb
          obtain ⟨σ₂, he₂, hb₂, hab₂⟩ := hvb σ₁ mem ctx vb hbσ
          have hab₁₂ : ∀ u, u < st.next → σ₂[u]? = σ[u]? := above_trans hab₁ hab₂ hn₁
          have hc₂' : σ₂[c']? = some vc := by
            rw [hab₁₂ c' (Nat.lt_of_lt_of_le hcu hN)]
            exact hag.get (hreads c' (.inr (.inr rfl))) hcu hc
          have haLt : a' < st₂.next := Nat.lt_of_lt_of_le (hla fun u hu' => Nat.lt_of_lt_of_le (hau u hu') hN) hn₂
          have hbLt : b' < st₂.next := hlb fun u hu' => Nat.lt_of_lt_of_le (hbu u hu') (Nat.le_trans hN hn₁)
          have hcLt : c' < st₂.next := Nat.lt_of_lt_of_le hcu (Nat.le_trans hN hst₁₂)
          have hr1Lt : r1 < st₂.next := Nat.lt_of_lt_of_le (hd r1 (by simp [Lir.Stmt.defs])) (Nat.le_trans hN hst₁₂)
          have ha₂ : σ₂[a']? = some va := by
            rw [hab₂ a' (hla fun u hu' => Nat.lt_of_lt_of_le (hau u hu') hN)]; exact ha₁
          let z0 := st₂.next
          let d1 := st₂.next + 1
          let b1 := st₂.next + 1 + 1
          let bin : Nat := if vc == 0 then 0 else 1
          let vdiff := va - vb - UInt64.ofNat bin
          let vbout : Word := if va.toNat < vb.toNat + bin then 1 else 0
          let σ₃ := σ₂.insert z0 0
          let σ₄ := σ₃.insert d1 (va - vb)
          let σ₅ := σ₄.insert r1 vdiff
          let σ₆ := σ₅.insert b1 ((0 : Word) + (if va < vb then 1 else 0))
          let σ₇ := σ₆.insert r2 vbout
          have hs3 : Inst.exec σ₂ mem ctx (.zero z0) = some (σ₃, mem) := exec_zero σ₂ mem ctx z0
          have hs4 : Inst.exec σ₃ mem ctx (.op (row .sub .w64 .MR) [d1] [.r a', .r b']) = some (σ₄, mem) := by
            have := exec_aluR .sub (.inr rfl) (x := d1) (mem := mem) (ctx := ctx)
              (by show σ₃[a']? = some va; rw [insert_ne (by vomega)]; exact ha₂)
              (by show σ₃[b']? = some vb; rw [insert_ne (by vomega)]; exact hb₂)
            simpa [σ₄, X86.Encode.truncate64, X86.AluOp.eval, X86.AluOp.mnemonic, row] using this
          have hs5 : Inst.exec σ₄ mem ctx
              (.fused (row .cmp .w64 .MR) [.r z0, .r c'] (row .sbb .w64 .MI8) [r1] [.r d1, .i 0]) = some (σ₅, mem) := by
            have := exec_fusedCarry true (u := z0) (v := c') (x := r1) (src := d1) (mem := mem) (ctx := ctx)
              (by show σ₄[z0]? = some 0; rw [insert_ne (by vomega)]; exact Std.HashMap.getElem?_insert_self)
              (by show σ₄[c']? = some vc; rw [insert_ne (by vomega), insert_ne (by vomega)]; exact hc₂')
              (by show σ₄[d1]? = some (va - vb); exact Std.HashMap.getElem?_insert_self)
            dsimp only [↓reduceIte, row] at this ⊢
            rw [zero_lt_iff_ne] at this; exact this
          have hs6 : Inst.exec σ₅ mem ctx
              (.fused (row .cmp .w64 .MR) [.r a', .r b'] (row .adc .w64 .MI8) [b1] [.r z0, .i 0]) = some (σ₆, mem) := by
            have := exec_fusedCarry false (u := a') (v := b') (x := b1) (src := z0) (mem := mem) (ctx := ctx)
              (by show σ₅[a']? = some va; rw [insert_ne hneA.symm, insert_ne (by vomega), insert_ne (by vomega)]; exact ha₂)
              (by show σ₅[b']? = some vb; rw [insert_ne hneB.symm, insert_ne (by vomega), insert_ne (by vomega)]; exact hb₂)
              (by show σ₅[z0]? = some 0; rw [insert_ne (by vomega), insert_ne (by vomega)]; exact Std.HashMap.getElem?_insert_self)
            dsimp only [Bool.false_eq_true, ↓reduceIte, row] at this ⊢; exact this
          have hs7 : Inst.exec σ₆ mem ctx
              (.fused (row .cmp .w64 .MR) [.r d1, .r r1] (row .adc .w64 .MI8) [r2] [.r b1, .i 0]) = some (σ₇, mem) := by
            have := exec_fusedCarry false (u := d1) (v := r1) (x := r2) (src := b1) (mem := mem) (ctx := ctx)
              (by show σ₆[d1]? = some (va - vb); rw [insert_ne (by vomega), insert_ne (by vomega)]; exact Std.HashMap.getElem?_insert_self)
              (by show σ₆[r1]? = some vdiff; rw [insert_ne (by vomega)]; exact Std.HashMap.getElem?_insert_self)
              (by show σ₆[b1]? = some ((0 : Word) + (if va < vb then 1 else 0)); exact Std.HashMap.getElem?_insert_self)
            have hvbout := subBorrow_bout va vb vc
            dsimp only [Bool.false_eq_true, ↓reduceIte, row] at this ⊢
            rw [hvbout] at this; exact this
          refine ⟨σ₇, ?_, limb_result fun u hlt => ?_⟩
          · rw [execSeq_append (by rw [execSeq_append he₁, he₂])]
            change execSeq σ₂ mem ctx [.zero z0,
              .op (row .sub .w64 .MR) [d1] [.r a', .r b'],
              .fused (row .cmp .w64 .MR) [.r z0, .r c'] (row .sbb .w64 .MI8) [r1] [.r d1, .i 0],
              .fused (row .cmp .w64 .MR) [.r a', .r b'] (row .adc .w64 .MI8) [b1] [.r z0, .i 0],
              .fused (row .cmp .w64 .MR) [.r d1, .r r1] (row .adc .w64 .MI8) [r2] [.r b1, .i 0]] = some (σ₇, mem)
            simp only [execSeq, hs3, hs4, hs5, hs6, hs7, Option.bind_eq_bind, Option.bind_some]
          · by_cases h2 : r2 = u
            · subst h2; exact Std.HashMap.getElem?_insert_self.trans Std.HashMap.getElem?_insert_self.symm
            · rw [insert_ne h2, insert_ne h2]
              have huLt : u < st₂.next := Nat.lt_of_lt_of_le hlt hst₁₂
              show σ₆[u]? = (σ.insert r1 vdiff)[u]?
              rw [insert_ne (by vomega)]
              by_cases h1 : r1 = u
              · subst h1; exact Std.HashMap.getElem?_insert_self.trans Std.HashMap.getElem?_insert_self.symm
              · rw [insert_ne h1, insert_ne h1]
                show σ₄[u]? = σ[u]?
                rw [insert_ne (by vomega), insert_ne (by vomega), hab₁₂ u hlt]
        · simp only [hne, Bool.false_eq_true, ↓reduceIte] at hg
          sel_simp [Option.some.injEq] at hg
          obtain ⟨rfl, rfl⟩ := hg
          refine ⟨(Ext.of_le hn₁ hc₁).trans ((Ext.of_le hn₂ hc₂).trans (Ext.of_le (by simp; vomega) (by simp))),
            fun N ρ σ ρ' mem mem' ctx hcl hN hu hd hx hp hag => ?_⟩
          simp only [Lir.Stmt.exec, Lir.LimbOp.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
            Option.some.injEq, Prod.mk.injEq] at hx
          obtain ⟨_, ⟨va, ha, vb, hb, vc, hc, rfl⟩, rfl, rfl⟩ := hx
          have hau : ∀ u ∈ a.uses, u < N := fun u hu' => hu u (by simp [Lir.Stmt.uses, Lir.LimbOp.uses, hu'])
          have hbu : ∀ u ∈ b.uses, u < N := fun u hu' => hu u (by simp [Lir.Stmt.uses, Lir.LimbOp.uses, hu'])
          have hcu : c' < N := hu c' (by simp [Lir.Stmt.uses, Lir.LimbOp.uses, uses_v])
          have hreads : ∀ u, u = a' ∨ u = b' ∨ u = c' →
              u ∈ readsOf (preA ++ preB ++ [
                .zero st₂.next,
                .op (row .sub .w64 .MR) [st₂.next + 1] [.r a', .r b'],
                .fused (row .cmp .w64 .MR) [.r a', .r b'] (row .adc .w64 .MI8) [st₂.next + 1 + 1] [.r st₂.next, .i 0],
                .fused (row .cmp .w64 .MR) [.r st₂.next, .r c'] (row .sbb .w64 .MI8) [r1] [.r (st₂.next + 1), .i 0],
                .fused (row .cmp .w64 .MR) [.r (st₂.next + 1), .r r1] (row .adc .w64 .MI8) [r2] [.r (st₂.next + 1 + 1), .i 0]]) := by
            intro u hu'
            rw [readsOf_append]
            exact List.mem_append_right _ (by rcases hu' with rfl | rfl | rfl <;> simp [Inst.uses, xargsRegs, XArg.regs])
          have haσ : a.eval σ = some va := hag.arg (fun u hu' => hreads u (.inl (hua u hu'))) hau ha
          obtain ⟨σ₁, he₁, ha₁, hab₁⟩ := hva σ mem ctx va haσ
          have hbσ : b.eval σ₁ = some vb :=
            ((hag.mono fun u hu' => hreads u (.inr (.inl (hub u hu')))).above hab₁ hN).arg (fun _ hu' => hu') hbu hb
          obtain ⟨σ₂, he₂, hb₂, hab₂⟩ := hvb σ₁ mem ctx vb hbσ
          have hab₁₂ : ∀ u, u < st.next → σ₂[u]? = σ[u]? := above_trans hab₁ hab₂ hn₁
          have hc₂' : σ₂[c']? = some vc := by
            rw [hab₁₂ c' (Nat.lt_of_lt_of_le hcu hN)]
            exact hag.get (hreads c' (.inr (.inr rfl))) hcu hc
          have haLt : a' < st₂.next := Nat.lt_of_lt_of_le (hla fun u hu' => Nat.lt_of_lt_of_le (hau u hu') hN) hn₂
          have hbLt : b' < st₂.next := hlb fun u hu' => Nat.lt_of_lt_of_le (hbu u hu') (Nat.le_trans hN hn₁)
          have hcLt : c' < st₂.next := Nat.lt_of_lt_of_le hcu (Nat.le_trans hN hst₁₂)
          have hr1Lt : r1 < st₂.next := Nat.lt_of_lt_of_le (hd r1 (by simp [Lir.Stmt.defs])) (Nat.le_trans hN hst₁₂)
          have ha₂ : σ₂[a']? = some va := by
            rw [hab₂ a' (hla fun u hu' => Nat.lt_of_lt_of_le (hau u hu') hN)]; exact ha₁
          let z0 := st₂.next
          let d1 := st₂.next + 1
          let b1 := st₂.next + 1 + 1
          let σ₃ := σ₂.insert z0 0
          let σ₄ := σ₃.insert d1 (va - vb)
          let σ₅ := σ₄.insert b1 ((0 : Word) + (if va < vb then 1 else 0))
          let bin : Nat := if vc == 0 then 0 else 1
          let vdiff := va - vb - UInt64.ofNat bin
          let vbout : Word := if va.toNat < vb.toNat + bin then 1 else 0
          let σ₆ := σ₅.insert r1 vdiff
          let σ₇ := σ₆.insert r2 vbout
          have hs3 : Inst.exec σ₂ mem ctx (.zero z0) = some (σ₃, mem) := exec_zero σ₂ mem ctx z0
          have hs4 : Inst.exec σ₃ mem ctx (.op (row .sub .w64 .MR) [d1] [.r a', .r b']) = some (σ₄, mem) := by
            have := exec_aluR .sub (.inr rfl) (x := d1) (mem := mem) (ctx := ctx)
              (by show σ₃[a']? = some va; rw [insert_ne (by vomega)]; exact ha₂)
              (by show σ₃[b']? = some vb; rw [insert_ne (by vomega)]; exact hb₂)
            simpa [σ₄, X86.Encode.truncate64, X86.AluOp.eval, X86.AluOp.mnemonic, row] using this
          have hs5 : Inst.exec σ₄ mem ctx
              (.fused (row .cmp .w64 .MR) [.r a', .r b'] (row .adc .w64 .MI8) [b1] [.r z0, .i 0]) = some (σ₅, mem) := by
            have := exec_fusedCarry false (u := a') (v := b') (x := b1) (src := z0) (mem := mem) (ctx := ctx)
              (by show σ₄[a']? = some va; rw [insert_ne (by vomega), insert_ne (by vomega)]; exact ha₂)
              (by show σ₄[b']? = some vb; rw [insert_ne (by vomega), insert_ne (by vomega)]; exact hb₂)
              (by show σ₄[z0]? = some 0; rw [insert_ne (by vomega)]; exact Std.HashMap.getElem?_insert_self)
            dsimp only [Bool.false_eq_true, ↓reduceIte, row] at this ⊢; exact this
          have hs6 : Inst.exec σ₅ mem ctx
              (.fused (row .cmp .w64 .MR) [.r z0, .r c'] (row .sbb .w64 .MI8) [r1] [.r d1, .i 0]) = some (σ₆, mem) := by
            have := exec_fusedCarry true (u := z0) (v := c') (x := r1) (src := d1) (mem := mem) (ctx := ctx)
              (by show σ₅[z0]? = some 0; rw [insert_ne (by vomega), insert_ne (by vomega)]; exact Std.HashMap.getElem?_insert_self)
              (by show σ₅[c']? = some vc; rw [insert_ne (by vomega), insert_ne (by vomega), insert_ne (by vomega)]; exact hc₂')
              (by show σ₅[d1]? = some (va - vb); rw [insert_ne (by vomega)]; exact Std.HashMap.getElem?_insert_self)
            dsimp only [↓reduceIte, row] at this ⊢
            rw [zero_lt_iff_ne] at this; exact this
          have hs7 : Inst.exec σ₆ mem ctx
              (.fused (row .cmp .w64 .MR) [.r d1, .r r1] (row .adc .w64 .MI8) [r2] [.r b1, .i 0]) = some (σ₇, mem) := by
            have := exec_fusedCarry false (u := d1) (v := r1) (x := r2) (src := b1) (mem := mem) (ctx := ctx)
              (by show σ₆[d1]? = some (va - vb); rw [insert_ne (by vomega), insert_ne (by vomega)]; exact Std.HashMap.getElem?_insert_self)
              (by show σ₆[r1]? = some vdiff; exact Std.HashMap.getElem?_insert_self)
              (by show σ₆[b1]? = some ((0 : Word) + (if va < vb then 1 else 0))
                  rw [insert_ne (by vomega)]; exact Std.HashMap.getElem?_insert_self)
            have hvbout := subBorrow_bout va vb vc
            dsimp only [Bool.false_eq_true, ↓reduceIte, row] at this ⊢
            rw [hvbout] at this; exact this
          refine ⟨σ₇, ?_, limb_result fun u hlt => ?_⟩
          · rw [execSeq_append (by rw [execSeq_append he₁, he₂])]
            change execSeq σ₂ mem ctx [.zero z0,
              .op (row .sub .w64 .MR) [d1] [.r a', .r b'],
              .fused (row .cmp .w64 .MR) [.r a', .r b'] (row .adc .w64 .MI8) [b1] [.r z0, .i 0],
              .fused (row .cmp .w64 .MR) [.r z0, .r c'] (row .sbb .w64 .MI8) [r1] [.r d1, .i 0],
              .fused (row .cmp .w64 .MR) [.r d1, .r r1] (row .adc .w64 .MI8) [r2] [.r b1, .i 0]] = some (σ₇, mem)
            simp only [execSeq, hs3, hs4, hs5, hs6, hs7, Option.bind_eq_bind, Option.bind_some]
          · by_cases h2 : r2 = u
            · subst h2; exact Std.HashMap.getElem?_insert_self.trans Std.HashMap.getElem?_insert_self.symm
            · rw [insert_ne h2, insert_ne h2]
              by_cases h1 : r1 = u
              · subst h1; exact Std.HashMap.getElem?_insert_self.trans Std.HashMap.getElem?_insert_self.symm
              · have huLt : u < st₂.next := Nat.lt_of_lt_of_le hlt hst₁₂
                rw [insert_ne h1, insert_ne h1]
                show σ₅[u]? = σ[u]?
                rw [insert_ne (by vomega), insert_ne (by vomega), insert_ne (by vomega), hab₁₂ u hlt]
      by_cases hb0 : b == .imm 0
      · simp only [hb0, ↓reduceIte] at h
        have hb0' : b = .imm 0 := by simpa [beq_iff_eq] using hb0
        subst hb0'
        rw [bind_ok] at h
        obtain ⟨⟨a', preA⟩, st₁, h₁, h⟩ := h
        obtain ⟨hn₁, hc₁, -, hua, hla, hva⟩ := argReg_spec h₁
        by_cases hne : a' != r1
        · simp only [hne, ↓reduceIte] at h
          sel_simp [Option.some.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hne' : a' ≠ r1 := by simpa [bne_iff_ne] using hne
          refine ⟨(Ext.of_le hn₁ hc₁).trans (Ext.of_le (by simp) (by simp)),
            fun N ρ σ ρ' mem mem' ctx hcl hN hu hd hx hp hag => ?_⟩
          simp only [Lir.Stmt.exec, Lir.LimbOp.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
            Option.some.injEq, Prod.mk.injEq] at hx
          obtain ⟨_, ⟨va, ha, vb, hb, vc, hc, rfl⟩, rfl, rfl⟩ := hx
          simp only [Lir.Arg.eval, Option.some.injEq] at hb; subst hb
          have hau : ∀ u ∈ a.uses, u < N := fun u hu' => hu u (by simp [Lir.Stmt.uses, Lir.LimbOp.uses, hu'])
          have hcu : c' < N := hu c' (by simp [Lir.Stmt.uses, Lir.LimbOp.uses, uses_v])
          have hreads : ∀ u, u = a' ∨ u = c' →
              u ∈ readsOf (preA ++ [
                .zero st₁.next,
                .fused (row .cmp .w64 .MR) [.r st₁.next, .r c'] (row .sbb .w64 .MI8) [r1] [.r a', .i 0],
                .fused (row .cmp .w64 .MR) [.r a', .r r1] (row .adc .w64 .MI8) [r2] [.r st₁.next, .i 0]]) := by
            intro u hu'
            rw [readsOf_append]
            exact List.mem_append_right _ (by rcases hu' with rfl | rfl <;> simp [Inst.uses, xargsRegs, XArg.regs])
          have haσ : a.eval σ = some va := hag.arg (fun u hu' => hreads u (.inl (hua u hu'))) hau ha
          obtain ⟨σ₁, he₁, ha₁, hab₁⟩ := hva σ mem ctx va haσ
          have hc₁' : σ₁[c']? = some vc := by
            rw [hab₁ c' (Nat.lt_of_lt_of_le hcu hN)]
            exact hag.get (hreads c' (.inr rfl)) hcu hc
          have haLt : a' < st₁.next := hla fun u hu' => Nat.lt_of_lt_of_le (hau u hu') hN
          have hcLt : c' < st₁.next := Nat.lt_of_lt_of_le hcu (Nat.le_trans hN hn₁)
          have hr1Lt : r1 < st₁.next := Nat.lt_of_lt_of_le (hd r1 (by simp [Lir.Stmt.defs])) (Nat.le_trans hN hn₁)
          let z0 := st₁.next
          let bin : Nat := if vc == 0 then 0 else 1
          let vdiff := va - UInt64.ofNat bin
          let vbout : Word := if va.toNat < 0 + bin then 1 else 0
          let σ₂ := σ₁.insert z0 0
          let σ₃ := σ₂.insert r1 vdiff
          let σ₄ := σ₃.insert r2 vbout
          have hs2 : Inst.exec σ₁ mem ctx (.zero z0) = some (σ₂, mem) := exec_zero σ₁ mem ctx z0
          have hs3 : Inst.exec σ₂ mem ctx
              (.fused (row .cmp .w64 .MR) [.r z0, .r c'] (row .sbb .w64 .MI8) [r1] [.r a', .i 0]) = some (σ₃, mem) := by
            have := exec_fusedCarry true (u := z0) (v := c') (x := r1) (src := a') (mem := mem) (ctx := ctx)
              (by show σ₂[z0]? = some 0; exact Std.HashMap.getElem?_insert_self)
              (by show σ₂[c']? = some vc; rw [insert_ne (by vomega)]; exact hc₁')
              (by show σ₂[a']? = some va; rw [insert_ne (by vomega)]; exact ha₁)
            dsimp only [↓reduceIte, row] at this ⊢
            rw [zero_lt_iff_ne] at this; exact this
          have hs4 : Inst.exec σ₃ mem ctx
              (.fused (row .cmp .w64 .MR) [.r a', .r r1] (row .adc .w64 .MI8) [r2] [.r z0, .i 0]) = some (σ₄, mem) := by
            have := exec_fusedCarry false (u := a') (v := r1) (x := r2) (src := z0) (mem := mem) (ctx := ctx)
              (by show σ₃[a']? = some va; rw [insert_ne hne'.symm, insert_ne (by vomega)]; exact ha₁)
              (by show σ₃[r1]? = some vdiff; exact Std.HashMap.getElem?_insert_self)
              (by show σ₃[z0]? = some 0; rw [insert_ne (by vomega)]; exact Std.HashMap.getElem?_insert_self)
            have hvbout := subBorrow_bout_bzero va vc
            dsimp only [Bool.false_eq_true, ↓reduceIte, row] at this ⊢
            rw [hvbout] at this; exact this
          refine ⟨σ₄, ?_, limb_result fun u hlt => ?_⟩
          · rw [execSeq_append he₁]
            change execSeq σ₁ mem ctx [.zero z0,
              .fused (row .cmp .w64 .MR) [.r z0, .r c'] (row .sbb .w64 .MI8) [r1] [.r a', .i 0],
              .fused (row .cmp .w64 .MR) [.r a', .r r1] (row .adc .w64 .MI8) [r2] [.r z0, .i 0]] = some (σ₄, mem)
            simp only [execSeq, hs2, hs3, hs4, Option.bind_eq_bind, Option.bind_some]
          · simp only [UInt64.sub_zero, UInt64.toNat_zero]
            by_cases h2 : r2 = u
            · subst h2; exact Std.HashMap.getElem?_insert_self.trans Std.HashMap.getElem?_insert_self.symm
            · rw [insert_ne h2, insert_ne h2]
              by_cases h1 : r1 = u
              · subst h1; exact Std.HashMap.getElem?_insert_self.trans Std.HashMap.getElem?_insert_self.symm
              · have huLt : u < st₁.next := Nat.lt_of_lt_of_le hlt hn₁
                rw [insert_ne h1, insert_ne h1]
                show σ₂[u]? = σ[u]?
                rw [insert_ne (by vomega), hab₁ u hlt]
        · simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
          sel_simp [Option.some.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨(Ext.of_le hn₁ hc₁).trans (Ext.of_le (by simp; vomega) (by simp)),
            fun N ρ σ ρ' mem mem' ctx hcl hN hu hd hx hp hag => ?_⟩
          simp only [Lir.Stmt.exec, Lir.LimbOp.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
            Option.some.injEq, Prod.mk.injEq] at hx
          obtain ⟨_, ⟨va, ha, vb, hb, vc, hc, rfl⟩, rfl, rfl⟩ := hx
          simp only [Lir.Arg.eval, Option.some.injEq] at hb; subst hb
          have hau : ∀ u ∈ a.uses, u < N := fun u hu' => hu u (by simp [Lir.Stmt.uses, Lir.LimbOp.uses, hu'])
          have hcu : c' < N := hu c' (by simp [Lir.Stmt.uses, Lir.LimbOp.uses, uses_v])
          have hreads : ∀ u, u = a' ∨ u = c' →
              u ∈ readsOf (preA ++ [
                .zero st₁.next,
                .fused (row .cmp .w64 .MR) [.r st₁.next, .r c'] (row .sbb .w64 .MI8) [st₁.next + 1] [.r a', .i 0],
                .fused (row .cmp .w64 .MR) [.r a', .r (st₁.next + 1)] (row .adc .w64 .MI8) [st₁.next + 1 + 1] [.r st₁.next, .i 0],
                .move r1 (st₁.next + 1),
                .move r2 (st₁.next + 1 + 1)]) := by
            intro u hu'
            rw [readsOf_append]
            exact List.mem_append_right _ (by rcases hu' with rfl | rfl <;> simp [Inst.uses, xargsRegs, XArg.regs])
          have haσ : a.eval σ = some va := hag.arg (fun u hu' => hreads u (.inl (hua u hu'))) hau ha
          obtain ⟨σ₁, he₁, ha₁, hab₁⟩ := hva σ mem ctx va haσ
          have hc₁' : σ₁[c']? = some vc := by
            rw [hab₁ c' (Nat.lt_of_lt_of_le hcu hN)]
            exact hag.get (hreads c' (.inr rfl)) hcu hc
          have haLt : a' < st₁.next := hla fun u hu' => Nat.lt_of_lt_of_le (hau u hu') hN
          have hcLt : c' < st₁.next := Nat.lt_of_lt_of_le hcu (Nat.le_trans hN hn₁)
          have hr1Lt : r1 < st₁.next := Nat.lt_of_lt_of_le (hd r1 (by simp [Lir.Stmt.defs])) (Nat.le_trans hN hn₁)
          let z0 := st₁.next
          let d1 := st₁.next + 1
          let b1 := st₁.next + 1 + 1
          let bin : Nat := if vc == 0 then 0 else 1
          let vdiff := va - UInt64.ofNat bin
          let vbout : Word := if va.toNat < 0 + bin then 1 else 0
          let σ₂ := σ₁.insert z0 0
          let σ₃ := σ₂.insert d1 vdiff
          let σ₄ := σ₃.insert b1 vbout
          let σ₅ := σ₄.insert r1 vdiff
          let σ₆ := σ₅.insert r2 vbout
          have hs2 : Inst.exec σ₁ mem ctx (.zero z0) = some (σ₂, mem) := exec_zero σ₁ mem ctx z0
          have hs3 : Inst.exec σ₂ mem ctx
              (.fused (row .cmp .w64 .MR) [.r z0, .r c'] (row .sbb .w64 .MI8) [d1] [.r a', .i 0]) = some (σ₃, mem) := by
            have := exec_fusedCarry true (u := z0) (v := c') (x := d1) (src := a') (mem := mem) (ctx := ctx)
              (by show σ₂[z0]? = some 0; exact Std.HashMap.getElem?_insert_self)
              (by show σ₂[c']? = some vc; rw [insert_ne (by vomega)]; exact hc₁')
              (by show σ₂[a']? = some va; rw [insert_ne (by vomega)]; exact ha₁)
            dsimp only [↓reduceIte, row] at this ⊢
            rw [zero_lt_iff_ne] at this; exact this
          have hs4 : Inst.exec σ₃ mem ctx
              (.fused (row .cmp .w64 .MR) [.r a', .r d1] (row .adc .w64 .MI8) [b1] [.r z0, .i 0]) = some (σ₄, mem) := by
            have := exec_fusedCarry false (u := a') (v := d1) (x := b1) (src := z0) (mem := mem) (ctx := ctx)
              (by show σ₃[a']? = some va; rw [insert_ne (by vomega), insert_ne (by vomega)]; exact ha₁)
              (by show σ₃[d1]? = some vdiff; exact Std.HashMap.getElem?_insert_self)
              (by show σ₃[z0]? = some 0; rw [insert_ne (by vomega)]; exact Std.HashMap.getElem?_insert_self)
            have hvbout := subBorrow_bout_bzero va vc
            dsimp only [Bool.false_eq_true, ↓reduceIte, row] at this ⊢
            rw [hvbout] at this; exact this
          have hs5 : Inst.exec σ₄ mem ctx (.move r1 d1) = some (σ₅, mem) :=
            exec_move (by show σ₄[d1]? = some vdiff; rw [insert_ne (by vomega)]; exact Std.HashMap.getElem?_insert_self)
          have hs6 : Inst.exec σ₅ mem ctx (.move r2 b1) = some (σ₆, mem) :=
            exec_move (by show σ₅[b1]? = some vbout; rw [insert_ne (by vomega)]; exact Std.HashMap.getElem?_insert_self)
          refine ⟨σ₆, ?_, limb_result fun u hlt => ?_⟩
          · rw [execSeq_append he₁]
            change execSeq σ₁ mem ctx [.zero z0,
              .fused (row .cmp .w64 .MR) [.r z0, .r c'] (row .sbb .w64 .MI8) [d1] [.r a', .i 0],
              .fused (row .cmp .w64 .MR) [.r a', .r d1] (row .adc .w64 .MI8) [b1] [.r z0, .i 0],
              .move r1 d1, .move r2 b1] = some (σ₆, mem)
            simp only [execSeq, hs2, hs3, hs4, hs5, hs6, Option.bind_eq_bind, Option.bind_some]
          · simp only [UInt64.sub_zero, UInt64.toNat_zero]
            by_cases h2 : r2 = u
            · subst h2; exact Std.HashMap.getElem?_insert_self.trans Std.HashMap.getElem?_insert_self.symm
            · rw [insert_ne h2, insert_ne h2]
              by_cases h1 : r1 = u
              · subst h1; exact Std.HashMap.getElem?_insert_self.trans Std.HashMap.getElem?_insert_self.symm
              · have huLt : u < st₁.next := Nat.lt_of_lt_of_le hlt hn₁
                rw [insert_ne h1, insert_ne h1]
                show σ₄[u]? = σ[u]?
                rw [insert_ne (by vomega), insert_ne (by vomega), insert_ne (by vomega), hab₁ u hlt]
      · simp only [hb0, Bool.false_eq_true, ↓reduceIte] at h
        exact hgen h
  | mulAddCarry64 a b acc carry =>
    unfold selectLimb at h
    by_cases h0 : (acc == .imm 0 && carry == .imm 0) = true
    · simp only [h0, ↓reduceIte] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h0
      obtain ⟨rfl, rfl⟩ := h0
      rw [fire_bind] at h
      obtain ⟨hext, hmw⟩ := selectMulWide_ok hi h
      refine ⟨(Ext.fire c _ _).trans hext, fun N ρ σ ρ' mem mem' ctx hcl hN hu _ hx hp hag => ?_⟩
      simp only [Lir.Stmt.exec, Lir.LimbOp.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.some.injEq, Prod.mk.injEq] at hx
      obtain ⟨_, ⟨va, ha, vb, hb, vacc, hacc, vc, hc, rfl⟩, rfl, rfl⟩ := hx
      simp only [Lir.Arg.eval, Option.some.injEq] at hacc hc
      subst hacc; subst hc
      have hau : ∀ u ∈ a.uses, u < N := fun u hu' => hu u (by simp [Lir.Stmt.uses, Lir.LimbOp.uses, hu'])
      have hbu : ∀ u ∈ b.uses, u < N := fun u hu' => hu u (by simp [Lir.Stmt.uses, Lir.LimbOp.uses, hu'])
      obtain ⟨σ', he, hres⟩ := hmw N ρ σ mem ctx va vb hcl
        (by unfold fireSt; split <;> exact hN) hau hbu ha hb (hp.right (Ext.fire c _ _)) hag
      have hloEq : UInt64.ofNat (va.toNat * vb.toNat + (0 : Word).toNat + (0 : Word).toNat) = va * vb := by
        apply UInt64.toNat_inj.mp; simp [UInt64.toNat_mul]
      have hhiEq : UInt64.ofNat ((va.toNat * vb.toNat + (0 : Word).toNat + (0 : Word).toNat) / 2 ^ 64) =
          UInt64.ofNat ((va.toNat * vb.toNat) / 2 ^ 64) := by simp
      refine ⟨σ', he, limb_result fun u hlt => ?_⟩
      rw [hloEq, hhiEq]; exact hres u (by unfold fireSt; split <;> exact hlt)
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h1 : (acc == .imm 0 || carry == .imm 0) = true
      · simp only [h1, ↓reduceIte] at h
        let addend := if carry == .imm 0 then acc else carry
        rw [bind_ok] at h
        obtain ⟨⟨x', preX⟩, st₁, h₁, h⟩ := h
        rw [fresh_bind, fresh_bind, bind_ok] at h
        obtain ⟨mulIs, st₄, h₄, h⟩ := h
        sel_simp [Option.some.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hn₁, hc₁, -, hux, hlx, hvx⟩ := argReg_spec h₁
        obtain ⟨hext₄, hmw⟩ := selectMulWide_ok hi h₄
        let st₂ : St := { st₁ with next := st₁.next + 1 }
        let st₃ : St := { st₂ with next := st₂.next + 1 }
        have hextPre : Ext c st st₃ :=
          (Ext.of_le hn₁ hc₁).trans (Ext.of_le (by simp [st₃, st₂]; vomega) (by simp [st₃, st₂]))
        have hextAll : Ext c st (fireSt "limb.mulAddCarry.one" st₄) :=
          hextPre.trans (hext₄.trans (Ext.fire c _ _))
        refine ⟨hextAll, fun N ρ σ ρ' mem mem' ctx hcl hN hu hd hx hp hag => ?_⟩
        simp only [Lir.Stmt.exec, Lir.LimbOp.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
          Option.some.injEq, Prod.mk.injEq] at hx
        obtain ⟨_, ⟨va, ha, vb, hb, vacc, hacc, vc, hc, rfl⟩, rfl, rfl⟩ := hx
        have hau : ∀ u ∈ a.uses, u < N := fun u hu' => hu u (by simp [Lir.Stmt.uses, Lir.LimbOp.uses, hu'])
        have hbu : ∀ u ∈ b.uses, u < N := fun u hu' => hu u (by simp [Lir.Stmt.uses, Lir.LimbOp.uses, hu'])
        have hxu : ∀ u ∈ addend.uses, u < N := by
          intro u hu'; simp only [addend] at hu'
          split at hu'
          · exact hu u (by simp [Lir.Stmt.uses, Lir.LimbOp.uses, hu'])
          · exact hu u (by simp [Lir.Stmt.uses, Lir.LimbOp.uses, hu'])
        have hxEval : ∃ vx, addend.eval ρ = some vx ∧
            va.toNat * vb.toNat + vacc.toNat + vc.toNat = va.toNat * vb.toNat + vx.toNat + (0 : Word).toNat := by
          simp only [Bool.or_eq_true, beq_iff_eq] at h1
          rcases h1 with rfl | rfl
          · by_cases hc0 : carry == .imm 0
            · have hceq : carry = .imm 0 := by simpa [beq_iff_eq] using hc0
              subst hceq
              simp only [Lir.Arg.eval, Option.some.injEq] at hacc hc; subst hacc; subst hc
              exact ⟨0, by simp [addend, hc0, Lir.Arg.eval], by simp⟩
            · simp only [Lir.Arg.eval, Option.some.injEq] at hacc; subst hacc
              exact ⟨vc, by simp [addend, hc0, hc], by simp⟩
          · simp only [Lir.Arg.eval, Option.some.injEq] at hc; subst hc
            exact ⟨vacc, by simp [addend, hacc], by simp⟩
        obtain ⟨vx, haddEv, htotEq⟩ := hxEval
        have hreadsTail : x' ∈ readsOf (preX ++ mulIs ++ [
            .op leaRow [r1] [.m { base := some (.r st₁.next), index := some (x', .one) }],
            .fused (row .cmp .w64 .MR) [.r r1, .r st₁.next] (row .adc .w64 .MI8) [r2] [.r (st₁.next + 1), .i 0]]) := by
          rw [readsOf_append]; exact List.mem_append_right _ (by simp [Inst.uses, xargsRegs, XArg.regs, Amode.regs])
        have hxσ : addend.eval σ = some vx :=
          hag.arg (fun u hu' => by
            have := hux u hu'; rw [this]; exact hreadsTail) hxu haddEv
        obtain ⟨σ₁, he₁, hx₁, hab₁⟩ := hvx σ mem ctx vx hxσ
        have hagMul : Agree N (readsOf mulIs) ρ σ₁ := by
          refine (hag.mono fun u hu' => ?_).above hab₁ hN
          rw [readsOf_append, readsOf_append]
          exact List.mem_append_left _ (List.mem_append_right _ hu')
        have hpMul : Pend c st₃ st₄ ρ mem ctx := (hp.right hextPre).left (Ext.fire c _ _)
        have hN3 : N ≤ st₃.next := by simp [st₃, st₂]; vomega
        obtain ⟨σ₂, he₂, hres₂⟩ := hmw N ρ σ₁ mem ctx va vb hcl hN3 hau hbu ha hb hpMul hagMul
        have hxLt : x' < st₁.next := hlx fun u hu' => Nat.lt_of_lt_of_le (hxu u hu') hN
        have hr1Lt : r1 < st₁.next := Nat.lt_of_lt_of_le (hd r1 (by simp [Lir.Stmt.defs])) (Nat.le_trans hN hn₁)
        have hpLo : σ₂[st₁.next]? = some (va * vb) := by
          rw [hres₂ st₁.next (by vomega), insert_ne (by vomega), Std.HashMap.getElem?_insert_self]
        have hpHi : σ₂[st₁.next + 1]? = some (UInt64.ofNat ((va.toNat * vb.toNat) / 2 ^ 64)) := by
          rw [hres₂ (st₁.next + 1) (by vomega), Std.HashMap.getElem?_insert_self]
        have hx₂ : σ₂[x']? = some vx := by
          rw [hres₂ x' (by vomega), insert_ne (by vomega), insert_ne (by vomega)]; exact hx₁
        let pLoV := va * vb
        let pHiV := UInt64.ofNat ((va.toNat * vb.toNat) / 2 ^ 64)
        let vLo := pLoV + vx
        let vHi := pHiV + (if vLo < pLoV then 1 else 0)
        have hlea : Inst.exec σ₂ mem ctx
            (.op leaRow [r1] [.m { base := some (.r st₁.next), index := some (x', .one) }]) =
            some (σ₂.insert r1 vLo, mem) := exec_lea_add0 hpLo hx₂
        have hadc : Inst.exec (σ₂.insert r1 vLo) mem ctx
            (.fused (row .cmp .w64 .MR) [.r r1, .r st₁.next] (row .adc .w64 .MI8) [r2] [.r (st₁.next + 1), .i 0]) =
            some ((σ₂.insert r1 vLo).insert r2 vHi, mem) := by
          have := exec_fusedCarry false (u := r1) (v := st₁.next) (x := r2) (src := st₁.next + 1)
            (mem := mem) (ctx := ctx)
            (by show (σ₂.insert r1 vLo)[r1]? = some vLo; exact Std.HashMap.getElem?_insert_self)
            (by show (σ₂.insert r1 vLo)[st₁.next]? = some pLoV; rw [insert_ne (by vomega)]; exact hpLo)
            (by show (σ₂.insert r1 vLo)[st₁.next + 1]? = some pHiV; rw [insert_ne (by vomega)]; exact hpHi)
          dsimp only [Bool.false_eq_true, ↓reduceIte, row] at this ⊢; exact this
        have ⟨hloA, hhiA⟩ := mulAddCarry64_exec_arith va vb vx 0
        have hloEq : vLo = UInt64.ofNat (va.toNat * vb.toNat + vacc.toNat + vc.toNat) := by
          rw [htotEq]; simpa [vLo, pLoV, UInt64.add_zero] using hloA
        have hhiEq : vHi = UInt64.ofNat ((va.toNat * vb.toNat + vacc.toNat + vc.toNat) / 2 ^ 64) := by
          rw [htotEq]
          have hnz : ¬ (vLo + 0 < vLo) := by simp
          simpa [vHi, vLo, pHiV, pLoV, UInt64.add_zero, hnz] using hhiA
        refine ⟨(σ₂.insert r1 vLo).insert r2 vHi, ?_, limb_result fun u hlt => ?_⟩
        · rw [execSeq_append (by rw [execSeq_append he₁, he₂])]
          simp only [execSeq, hlea, hadc, Option.bind_eq_bind, Option.bind_some]
        · rw [← hloEq, ← hhiEq]
          by_cases h2' : r2 = u
          · subst h2'; simp
          · rw [insert_ne h2', insert_ne h2']
            by_cases h1' : r1 = u
            · subst h1'; simp
            · rw [insert_ne h1', insert_ne h1']
              have hu1 : u < st₁.next := Nat.lt_of_lt_of_le hlt hn₁
              rw [hres₂ u (by vomega), insert_ne (by vomega), insert_ne (by vomega), hab₁ u hlt]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
        rw [bind_ok] at h
        obtain ⟨⟨acc', preAcc⟩, st₁, h₁, h⟩ := h
        rw [bind_ok] at h
        obtain ⟨⟨c', preC⟩, st₂, h₂, h⟩ := h
        rw [fresh_bind, fresh_bind, fresh_bind, fresh_bind, bind_ok] at h
        obtain ⟨mulIs, st₇, h₇, h⟩ := h
        sel_simp [Option.some.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hn₁, hc₁, -, huacc, hlacc, hvacc⟩ := argReg_spec h₁
        obtain ⟨hn₂, hc₂, -, huc, hlc, hvc⟩ := argReg_spec h₂
        obtain ⟨hext₇, hmw⟩ := selectMulWide_ok hi h₇
        let st₃ : St := { st₂ with next := st₂.next + 1 }
        let st₄ : St := { st₃ with next := st₃.next + 1 }
        let st₅ : St := { st₄ with next := st₄.next + 1 }
        let st₆ : St := { st₅ with next := st₅.next + 1 }
        have hst₁₂ : st.next ≤ st₂.next := Nat.le_trans hn₁ hn₂
        have hextPre : Ext c st st₆ :=
          (Ext.of_le hn₁ hc₁).trans ((Ext.of_le hn₂ hc₂).trans (Ext.of_le (by simp [st₆, st₅, st₄, st₃]; vomega) (by simp [st₆, st₅, st₄, st₃])))
        have hextAll : Ext c st (fireSt "limb.mulAddCarry" st₇) :=
          hextPre.trans (hext₇.trans (Ext.fire c _ _))
        refine ⟨hextAll, fun N ρ σ ρ' mem mem' ctx hcl hN hu hd hx hp hag => ?_⟩
        simp only [Lir.Stmt.exec, Lir.LimbOp.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
          Option.some.injEq, Prod.mk.injEq] at hx
        obtain ⟨_, ⟨va, ha, vb, hb, vacc, hacc, vc, hc, rfl⟩, rfl, rfl⟩ := hx
        have hau : ∀ u ∈ a.uses, u < N := fun u hu' => hu u (by simp [Lir.Stmt.uses, Lir.LimbOp.uses, hu'])
        have hbu : ∀ u ∈ b.uses, u < N := fun u hu' => hu u (by simp [Lir.Stmt.uses, Lir.LimbOp.uses, hu'])
        have haccu : ∀ u ∈ acc.uses, u < N := fun u hu' => hu u (by simp [Lir.Stmt.uses, Lir.LimbOp.uses, hu'])
        have hcu : ∀ u ∈ carry.uses, u < N := fun u hu' => hu u (by simp [Lir.Stmt.uses, Lir.LimbOp.uses, hu'])
        let tailIs : List (Inst VReg) := [
          .op leaRow [st₂.next + 1 + 1] [.m { base := some (.r st₂.next), index := some (acc', .one) }],
          .fused (row .cmp .w64 .MR) [.r (st₂.next + 1 + 1), .r st₂.next] (row .adc .w64 .MI8) [st₂.next + 1 + 1 + 1] [.r (st₂.next + 1), .i 0],
          .op leaRow [r1] [.m { base := some (.r (st₂.next + 1 + 1)), index := some (c', .one) }],
          .fused (row .cmp .w64 .MR) [.r r1, .r (st₂.next + 1 + 1)] (row .adc .w64 .MI8) [r2] [.r (st₂.next + 1 + 1 + 1), .i 0]]
        have hreadsAcc : acc' ∈ readsOf (preAcc ++ preC ++ mulIs ++ tailIs) := by
          rw [readsOf_append]; exact List.mem_append_right _ (by simp [tailIs, Inst.uses, xargsRegs, XArg.regs, Amode.regs])
        have hreadsC : c' ∈ readsOf (preAcc ++ preC ++ mulIs ++ tailIs) := by
          rw [readsOf_append]; exact List.mem_append_right _ (by simp [tailIs, Inst.uses, xargsRegs, XArg.regs, Amode.regs])
        have haccσ : acc.eval σ = some vacc :=
          hag.arg (fun u hu' => by rw [huacc u hu']; exact hreadsAcc) haccu hacc
        obtain ⟨σ₁, he₁, hacc₁, hab₁⟩ := hvacc σ mem ctx vacc haccσ
        have hcσ : carry.eval σ₁ = some vc :=
          ((hag.mono fun u hu' => by rw [huc u hu']; exact hreadsC).above hab₁ hN).arg (fun _ hu' => hu') hcu hc
        obtain ⟨σ₂, he₂, hc₂', hab₂⟩ := hvc σ₁ mem ctx vc hcσ
        have hab₁₂ : ∀ u, u < st.next → σ₂[u]? = σ[u]? := above_trans hab₁ hab₂ hn₁
        have hagMul : Agree N (readsOf mulIs) ρ σ₂ := by
          refine (hag.mono fun u hu' => ?_).above hab₁₂ hN
          rw [readsOf_append, readsOf_append]
          exact List.mem_append_left _ (List.mem_append_right _ hu')
        have hpMul : Pend c st₆ st₇ ρ mem ctx := (hp.right hextPre).left (Ext.fire c _ _)
        have hN6 : N ≤ st₆.next := by simp [st₆, st₅, st₄, st₃]; vomega
        obtain ⟨σ₃, he₃, hres₃⟩ := hmw N ρ σ₂ mem ctx va vb hcl hN6 hau hbu ha hb hpMul hagMul
        have haccLt : acc' < st₂.next := Nat.lt_of_lt_of_le (hlacc fun u hu' => Nat.lt_of_lt_of_le (haccu u hu') hN) hn₂
        have hcLt : c' < st₂.next := hlc fun u hu' => Nat.lt_of_lt_of_le (hcu u hu') (Nat.le_trans hN hn₁)
        have hr1Lt : r1 < st₂.next := Nat.lt_of_lt_of_le (hd r1 (by simp [Lir.Stmt.defs])) (Nat.le_trans hN hst₁₂)
        have hacc₂ : σ₂[acc']? = some vacc := by
          rw [hab₂ acc' (hlacc fun u hu' => Nat.lt_of_lt_of_le (haccu u hu') hN)]; exact hacc₁
        let pLoR := st₂.next
        let pHiR := st₂.next + 1
        let s1R := st₂.next + 1 + 1
        let h1R := st₂.next + 1 + 1 + 1
        have hpLo : σ₃[pLoR]? = some (va * vb) := by
          rw [hres₃ pLoR (by dsimp [pLoR]; vomega), insert_ne (by dsimp [pLoR]; vomega), Std.HashMap.getElem?_insert_self]
        have hpHi : σ₃[pHiR]? = some (UInt64.ofNat ((va.toNat * vb.toNat) / 2 ^ 64)) := by
          rw [hres₃ pHiR (by dsimp [pHiR]; vomega), Std.HashMap.getElem?_insert_self]
        have hacc₃ : σ₃[acc']? = some vacc := by
          rw [hres₃ acc' (by vomega), insert_ne (by vomega), insert_ne (by vomega)]; exact hacc₂
        have hc₃ : σ₃[c']? = some vc := by
          rw [hres₃ c' (by vomega), insert_ne (by vomega), insert_ne (by vomega)]; exact hc₂'
        let pLoV := va * vb
        let pHiV := UInt64.ofNat ((va.toNat * vb.toNat) / 2 ^ 64)
        let s1V := pLoV + vacc
        let h1V := pHiV + (if s1V < pLoV then 1 else 0)
        let vLo := s1V + vc
        let vHi := h1V + (if vLo < s1V then 1 else 0)
        let σ₄ := σ₃.insert s1R s1V
        let σ₅ := σ₄.insert h1R h1V
        let σ₆ := σ₅.insert r1 vLo
        let σ₇ := σ₆.insert r2 vHi
        have hs4 : Inst.exec σ₃ mem ctx
            (.op leaRow [s1R] [.m { base := some (.r pLoR), index := some (acc', .one) }]) = some (σ₄, mem) :=
          exec_lea_add0 hpLo hacc₃
        have hs5 : Inst.exec σ₄ mem ctx
            (.fused (row .cmp .w64 .MR) [.r s1R, .r pLoR] (row .adc .w64 .MI8) [h1R] [.r pHiR, .i 0]) =
            some (σ₅, mem) := by
          have := exec_fusedCarry false (u := s1R) (v := pLoR) (x := h1R) (src := pHiR) (mem := mem) (ctx := ctx)
            (by show σ₄[s1R]? = some s1V; exact Std.HashMap.getElem?_insert_self)
            (by show σ₄[pLoR]? = some pLoV; rw [insert_ne (by dsimp [s1R, pLoR]; vomega)]; exact hpLo)
            (by show σ₄[pHiR]? = some pHiV; rw [insert_ne (by dsimp [s1R, pHiR]; vomega)]; exact hpHi)
          dsimp only [Bool.false_eq_true, ↓reduceIte, row] at this ⊢; exact this
        have hs6 : Inst.exec σ₅ mem ctx
            (.op leaRow [r1] [.m { base := some (.r s1R), index := some (c', .one) }]) = some (σ₆, mem) :=
          exec_lea_add0
            (by show σ₅[s1R]? = some s1V; rw [insert_ne (by dsimp [h1R, s1R]; vomega)]; exact Std.HashMap.getElem?_insert_self)
            (by show σ₅[c']? = some vc; rw [insert_ne (by dsimp [h1R]; vomega), insert_ne (by dsimp [s1R]; vomega)]; exact hc₃)
        have hs7 : Inst.exec σ₆ mem ctx
            (.fused (row .cmp .w64 .MR) [.r r1, .r s1R] (row .adc .w64 .MI8) [r2] [.r h1R, .i 0]) =
            some (σ₇, mem) := by
          have := exec_fusedCarry false (u := r1) (v := s1R) (x := r2) (src := h1R) (mem := mem) (ctx := ctx)
            (by show σ₆[r1]? = some vLo; exact Std.HashMap.getElem?_insert_self)
            (by show σ₆[s1R]? = some s1V; rw [insert_ne (by dsimp [s1R]; vomega), insert_ne (by dsimp [h1R, s1R]; vomega)]; exact Std.HashMap.getElem?_insert_self)
            (by show σ₆[h1R]? = some h1V; rw [insert_ne (by dsimp [h1R]; vomega)]; exact Std.HashMap.getElem?_insert_self)
          dsimp only [Bool.false_eq_true, ↓reduceIte, row] at this ⊢; exact this
        have ⟨hloA, hhiA⟩ := mulAddCarry64_exec_arith va vb vacc vc
        refine ⟨σ₇, ?_, limb_result fun u hlt => ?_⟩
        · rw [execSeq_append (by rw [execSeq_append (by rw [execSeq_append he₁, he₂]), he₃])]
          change execSeq σ₃ mem ctx [
            .op leaRow [s1R] [.m { base := some (.r pLoR), index := some (acc', .one) }],
            .fused (row .cmp .w64 .MR) [.r s1R, .r pLoR] (row .adc .w64 .MI8) [h1R] [.r pHiR, .i 0],
            .op leaRow [r1] [.m { base := some (.r s1R), index := some (c', .one) }],
            .fused (row .cmp .w64 .MR) [.r r1, .r s1R] (row .adc .w64 .MI8) [r2] [.r h1R, .i 0]] = some (σ₇, mem)
          simp only [execSeq, hs4, hs5, hs6, hs7, Option.bind_eq_bind, Option.bind_some]
        · rw [← hloA, ← hhiA]
          by_cases h2' : r2 = u
          · subst h2'; exact Std.HashMap.getElem?_insert_self.trans Std.HashMap.getElem?_insert_self.symm
          · rw [insert_ne h2', insert_ne h2']
            by_cases h1' : r1 = u
            · subst h1'; exact Std.HashMap.getElem?_insert_self.trans Std.HashMap.getElem?_insert_self.symm
            · rw [insert_ne h1', insert_ne h1']
              have hu2 : u < st₂.next := Nat.lt_of_lt_of_le hlt hst₁₂
              show σ₅[u]? = σ[u]?
              rw [insert_ne (by dsimp [h1R]; vomega), insert_ne (by dsimp [s1R]; vomega),
                hres₃ u (by vomega),
                insert_ne (by vomega), insert_ne (by vomega), hab₁₂ u hlt]

/-! ## Statements -/

theorem selectStmt_ok {i : Nat} {s : Lir.Stmt} {c : Ctx} {st st' : St} {is : List (Inst VReg)} (hi : c.pos = i)
    (hs : s.isCall = false) (h : selectStmt i s c st = .ok (is, st')) : StmtOk c st st' s is := by
  cases s with
  | assign x r => exact (selectAssign_ok hi h).stmt
  | limb r1 r2 op => exact selectLimb_ok hi h
  | store w m a => exact selectStore_ok h
  | call rs f as => simp [Lir.Stmt.isCall] at hs

/-- A call's arguments in registers, immediates materialized before it. -/
theorem selectCall_spec {i : Nat} {rs : List VReg} {f : Lir.FunId} {as : List Lir.Arg} {c : Ctx} {st st' : St}
    {is : List (Inst VReg)} (h : selectStmt i (.call rs f as) c st = .ok (is, st')) :
    ∃ vs pre, is = pre ++ [.call f vs rs] ∧ st.next ≤ st'.next ∧ st'.consumed = st.consumed ∧ readsOf pre = [] ∧
      (∀ u ∈ Lir.argsUses as, u ∈ vs) ∧
      ∀ σ mem ctx vals, (∀ u ∈ Lir.argsUses as, u < st.next) → Lir.evalArgs σ as = some vals →
        ∃ σ', execSeq σ mem ctx pre = some (σ', mem) ∧ readAll σ' vs = some vals ∧ ∀ u, u < st.next → σ'[u]? = σ[u]? := by
  simp only [selectStmt] at h
  rw [bind_ok] at h
  obtain ⟨⟨vs, pre⟩, st₁, h₁, h⟩ := h
  sel_simp [Option.some.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨hn, hc, hr, hu, -, hv⟩ := argRegs_spec h₁
  exact ⟨vs, pre, rfl, by simp [hn], by simp [hc], hr, hu, hv⟩

end IxCC.Xv.Select.Proof

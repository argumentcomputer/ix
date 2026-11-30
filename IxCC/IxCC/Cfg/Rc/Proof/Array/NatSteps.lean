import IxCC.Cfg.Rc.Proof.Array.NatActivation
import IxCC.Cfg.Rc.Proof.Array.BasicSteps

/-! # Unified BigNat RC Physical Step Lemmas (`IxCC.Cfg.Rc.Proof.Array.NatSteps`)

Proves all non-control-flow `ArrNatPhysicalCode` step lemmas over `ArrNatProgramOk` +
`UnifiedAllocatorReady` + `ArrNatHeapCtorOk` (covering user constructors, arrays, AND natural
leaf cells `Own.natBody n`):

* **O5 (`inc` / `dec` / `dropSlot`)**: `arrNat_physical_inc`, `arrNat_physical_dec`,
  `arrNat_physical_dropSlot` via `UnifiedAllocatorReady.inc_or_fails` and
  `decArr_release_unified` (with `ArrNatHeapCtorOk.changeCount` / `.dropAll`), plus rejected
  `reset`/`reuse` (`arrNat_physical_reset`, `arrNat_physical_reuse`).
* **Pure tagged bindings (`arg`, fieldless `ctor`)**: `arrNat_argument_result`,
  `arrNat_fieldless_result` directly via `Rt.Proof.straight_star` (no `slow = none` required).
* **Constructor allocation (`ctor.arity > 0`)**: `arrNat_allocation_result` via
  `arr_alloc_ctor_wrapper_step` + `ArrNatHeapCtorOk.alloc`.
* **O9 (`proj`)**: `arrNat_projection_result` via `arrNat_projection_step` + `noSuccProj_block`.
* **O6 + O8 + O10 (`prim` for all 16 `Nat` ops)**: `arrNat_prim_result` via
  `arrNat_prim_cursor_step` + `ownedState_slowHeapStep` + `ArrNatHeapCtorOk.slowHeapStep`. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC.Rt IxCC.Rt.Proof IxCC.Rt.Lower IxCC.Rt.Rc IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array
open IxCC.Own IxCC.Own.Rc
open IxCC.Own.Plain (Ctx JCtx checkCode)

/-! ## Section 1: Private Helpers -/

private theorem nat_envRoots_perm {ρ : Own.Env} :
    ∀ {xs ys : List Nat} {vs₁ : List RVal}, xs.Perm ys →
      Own.Plain.EnvRoots ρ xs vs₁ →
      ∃ vs₂, Own.Plain.EnvRoots ρ ys vs₂ ∧ Own.Plain.SameRefs vs₁ vs₂
  | [], [], vs₁, .nil, h1 => by
    rw [Own.Plain.EnvRoots.nil_inv h1]
    exact ⟨[], Own.Plain.EnvRoots.nil ρ, Own.Plain.SameRefs.refl []⟩
  | a :: xs, _ :: ys, vs₁, .cons _ hp, h1 => by
    obtain ⟨v, vs₁', ha, hr1, rfl⟩ := Own.Plain.EnvRoots.cons_iff.mp h1
    obtain ⟨vs₂', hr2, hs⟩ := nat_envRoots_perm hp hr1
    exact ⟨v :: vs₂', Own.Plain.EnvRoots.cons ha hr2, fun l => by
      have := hs l; simp only [refsIn]; omega⟩
  | b :: a :: xs, _ :: _ :: _, vs₁, .swap _ _ _, h1 => by
    obtain ⟨vb, rest₁, hb, hr1, rfl⟩ := Own.Plain.EnvRoots.cons_iff.mp h1
    obtain ⟨va, tail₁, ha, hr1', rfl⟩ := Own.Plain.EnvRoots.cons_iff.mp hr1
    exact ⟨va :: vb :: tail₁, Own.Plain.EnvRoots.cons ha (Own.Plain.EnvRoots.cons hb hr1'),
      fun l => by simp only [refsIn]; omega⟩
  | _, _, _, .trans hp1 hp2, h1 => by
    obtain ⟨vm, hm, hs1⟩ := nat_envRoots_perm hp1 h1
    obtain ⟨v2, h2, hs2⟩ := nat_envRoots_perm hp2 hm
    exact ⟨v2, h2, fun l => (hs1 l).trans (hs2 l)⟩

private theorem nat_slotVals_erase_sameRefs {Γ Γ' : Ctx} {rslots : Src.NatMap RVal}
    {slotVals slotVals' : List RVal} {s : Nat} {sv : RVal}
    (hs1 : ∃ keys, Own.Plain.Ctx.SlotKeys Γ keys ∧ Own.Plain.EnvRoots rslots keys slotVals)
    (hs2 : ∃ keys', Own.Plain.Ctx.SlotKeys Γ' keys' ∧ Own.Plain.EnvRoots (rslots.erase s) keys' slotVals')
    (hsv : rslots.get? s = some sv) (hscont : Γ.rset.contains s = true)
    (hrset : Γ'.rset = Γ.rset.erase s) :
    Own.Plain.SameRefs slotVals (sv :: slotVals') := by
  obtain ⟨skeys, hsk, hsroots⟩ := hs1
  obtain ⟨skeys', hsk', hsroots'⟩ := hs2
  obtain ⟨hsmem, hsk₁⟩ := hsk.erase hscont (Γ' := Γ') hrset
  obtain ⟨slotVals₁, hsroots₁_old, hssame⟩ := Own.Plain.EnvRoots.erase hsv hsroots hsmem
  have hsroots₁ : Own.Plain.EnvRoots (rslots.erase s) (skeys.erase s) slotVals₁ :=
    hsroots₁_old.congr (fun s' hs' => by
      have hne : s' ≠ s := (hsk.nodup.mem_erase_iff.mp hs').1
      simp [Src.NatMap.get?_erase, hne])
  have hperm : (skeys.erase s).Perm skeys' :=
    (List.perm_ext_iff_of_nodup hsk₁.nodup hsk'.nodup).mpr (fun s' => by
      rw [hsk₁.mem s', hsk'.mem s'])
  obtain ⟨slotVals₂, hsroots₂, hsr⟩ := nat_envRoots_perm hperm hsroots₁
  have heq : slotVals₂ = slotVals' := Option.some.inj (hsroots₂.symm.trans hsroots')
  subst heq
  intro l; have h1 := hssame l; have h2 := hsr l; simp only [refsIn] at h1 ⊢; omega

private theorem nat_bindParams_range_aux : ∀ (n off : Nat) (env : Lir.Env) (ws : List Lir.Word)
    (_hlen : ws.length = n),
    ∃ env', Lir.bindParams env ((List.range n).map (off + ·)) ws = some env' ∧
      (∀ r < off, env'[r]? = env[r]?) ∧
      (∀ j (hj : j < n), env'[off + j]? = some (ws[j]'(by omega)))
  | 0, _, env, [], _ => ⟨env, rfl, fun _ _ => rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | n + 1, off, env, w :: ws, hlen => by
    have hmap : (List.range (n + 1)).map (off + ·) = off :: (List.range n).map ((off + 1) + ·) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1; apply List.map_congr_left; intro x _; simp only [Function.comp_apply]; omega
    obtain ⟨env', hbp, hlo, hhi⟩ := nat_bindParams_range_aux n (off + 1) (env.insert off w) ws (by simpa using hlen)
    refine ⟨env', by rw [hmap]; simpa [Lir.bindParams] using hbp, fun r hr => ?_, fun j hj => ?_⟩
    · rw [hlo r (by omega), Lir.env_insert_ne _ _ (by omega)]
    · cases j with
      | zero => simpa using (hlo off (by omega)).trans (by simp)
      | succ j' =>
        have := hhi j' (by omega)
        simpa [show off + (j' + 1) = off + 1 + j' by omega] using this

private theorem nat_bindParams_range (n : Nat) (ws : List Lir.Word) (hlen : ws.length = n) :
    ∃ env', Lir.bindParams {} (List.range n) ws = some env' ∧
      ∀ j (hj : j < n), env'[j]? = some (ws[j]'(by omega)) := by
  obtain ⟨env', hbp, _, hset⟩ := nat_bindParams_range_aux n 0 {} ws hlen
  refine ⟨env', ?_, fun j hj => by simpa using hset j hj⟩
  simpa using hbp

private theorem nat_alloc_takeArgs_noPriv {Γ Γ₁ : Ctx} {ρo : Own.Env} {priv : Nat → Prop}
    (hpriv : ∀ l, priv l → ∀ x, Γ.avail x = true → ρo.get? x ≠ some (.loc l))
    {args : List Fir.Arg} {vs : List RVal}
    (hev : Own.evalArgs ρo args = some vs) (ht : Γ.takeArgs args = .ok Γ₁) :
    ∀ l, priv l → refsIn l vs = 0 := by
  intro l hl
  by_cases hnz : refsIn l vs = 0
  · exact hnz
  · exfalso
    have hmem : RVal.loc l ∈ vs := Own.Plain.mem_of_refsIn_pos (by omega)
    have hfind : ∀ (as' : List Fir.Arg) (vs' : List RVal) (Γa Γb : Ctx),
        Own.evalArgs ρo as' = some vs' → Γa.takeArgs as' = .ok Γb → Own.Plain.Ctx.Weaker Γa Γ →
        RVal.loc l ∈ vs' → False := by
      intro as'
      induction as' with
      | nil => intro vs' _ _ hev' _ _ hm'; simp [Own.evalArgs] at hev'; subst hev'; cases hm'
      | cons a as'' ih =>
        intro vs' Γa Γb hev' hta' hwa hm'
        cases ha : Own.evalArg ρo a with
        | none => simp [Own.evalArgs, ha] at hev'
        | some v0 =>
          cases has : Own.evalArgs ρo as'' with
          | none => simp [Own.evalArgs, ha, has] at hev'
          | some vs'' =>
            have : v0 :: vs'' = vs' := by simpa [Own.evalArgs, ha, has] using hev'
            subst this
            simp only [Own.Plain.Ctx.takeArgs] at hta'
            cases hta0 : Γa.takeArg a with
            | error _ => rw [hta0] at hta'; cases hta'
            | ok Γm =>
              rw [hta0] at hta'
              rcases List.mem_cons.mp hm' with hEq | hm''
              · subst hEq
                cases a with
                | lit _ | erased => simp [Own.evalArg] at ha
                | var y =>
                  have havy : Γa.avail y = true := by
                    rcases Own.Plain.Ctx.take_ok hta0 with ⟨hi', _⟩ | ⟨_, n, hn, _⟩
                    · simp [Own.Plain.Ctx.avail_eq, hi']
                    · simp [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.tokens_eq, hn]
                  exact hpriv l hl y (hwa.avail havy) ha
              · exact ih vs'' Γm Γb has hta' ((Own.Plain.Ctx.takeArg_weaker hta0).trans hwa) hm''
    exact hfind args vs Γ Γ₁ hev ht (Own.Plain.Ctx.Weaker.refl Γ) hmem

private theorem nat_entryOf_of_onlyNat {op : Lam.Prim} (E : NatLower.Entries)
    (hpa : op.isArr = false) (hpw : op.isWord = false) :
    ∃ s, NatLower.entryOf E op = some s := by
  cases op with
  | arr _ => simp [Lam.Prim.isArr] at hpa
  | word _ _ => simp [Lam.Prim.isWord] at hpw
  | _ => exact ⟨_, rfl⟩

/-! ## Section 2: Unified `inc`, `dec`, `dropSlot`, and Rejected `reset` / `reuse` (O5) -/

theorem arrNat_inc_marker_step
    {P : Program} {pairs : List (Nat × Cfg.Fun)} {E : NatLower.Entries} {lp : Lir.Program}
    (hwrap : lp.funcs[(layoutOf P).incWrapper]? = some (incrementWrapper (layoutOf P).incProc))
    (hproc : lp.funcs[(layoutOf P).incProc]? = some Rt.Rc.Procs.inc)
    {source : Cfg.Frame} {target : Lir.Frame}
    (cursor : ArrNatConsumedCursor P pairs E lp source target)
    {dummy x : Nat} {tail : List Cfg.Instr}
    (head : source.rest = marker P.base.size dummy (.inc x 1) :: tail)
    {function : Cfg.Fun}
    {H : Heap} {external : Nat → Nat} {value : RVal}
    (frameLookup : source.env.get? x = some value) (permission : CanDup H value)
    {addresses : AddressMap} {mem : X86.Memory} {context base bump limit : Lir.Word}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (ready : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    {bound : Nat}
    (registers : FusedWords addresses (Rt.Proof.Fused (arrNatTablesOf P pairs E) function) bound
      source.env target.env)
    (absent : source.env.get? dummy = none) (running : target.dsts = []) (callers : List Lir.Frame) :
    (∃ H' mem',
      Own.Rc.inc H value 1 = some H' ∧
      UnifiedAllocatorReady H' addresses mem' (fun k => external k + refsIn k [value])
        context base bump limit slots lists ∧
      Sem.Star (Lir.semStep lp)
        { mem, ctx := context, stack := target :: callers } 2
        { mem := mem', ctx := context,
          stack := { target with pos := target.pos + 1, env := target.env.insert dummy 1, dsts := [] } :: callers } ∧
      ArrNatConsumedCursor P pairs E lp { source with rest := tail }
        { target with pos := target.pos + 1, env := target.env.insert dummy 1, dsts := [] } ∧
      FusedWords addresses (Rt.Proof.Fused (arrNatTablesOf P pairs E) function) bound
        source.env (target.env.insert dummy 1)) ∨
    Sem.Fails (Lir.semStep lp)
      { mem, ctx := context, stack := target :: callers } := by
  have hcons : ArrayNative.consume P (layoutOf P) (marker P.base.size dummy (.inc x 1)) =
      .ok (.bind dummy (.fir (.call P.base.size [.var x, .lit (.nat 1)]))) :=
    arrConsume_inc P (layoutOf P) dummy x
  obtain ⟨word, hvw, hreg⟩ := registers.word frameLookup (arrNat_fused_false P pairs E function x)
  rcases cursor.call head hcons mem context callers with success | failure
  · obtain ⟨operands, fnObj, block, hop, hfn, hblk, hpos, hstmt, cont⟩ := success
    have hopEq : Rt.Lower.operands source.fn [.var x, .lit (.nat 1)] = .ok (some [.v x, .imm 3]) := rfl
    rw [hopEq] at hop; cases hop
    have hevalArgs : Lir.evalArgs target.env [.v x, .imm 3] = some [word, 3] := by
      simp [Lir.evalArgs, Lir.Arg.eval, hreg]
    have hwrapId : (layoutOf P).incWrapper = P.base.size := rfl
    rw [hwrapId] at hwrap
    let wEnv : Lir.Env := (({} : Lir.Env).insert 0 word).insert 1 3
    have henterWrap : Lir.enter lp P.base.size [word, 3] =
        some { fn := P.base.size, label := 0, pos := 0, env := wEnv } := by
      simp [Lir.enter, hwrap, incrementWrapper, Lir.bindParams, wEnv]
    have hcall1 : Lir.step lp { mem, ctx := context, stack := target :: callers } =
        .next
          { mem, ctx := context,
            stack := { fn := P.base.size, label := 0, pos := 0, env := wEnv } ::
              { target with pos := target.pos + 1, dsts := [dummy] } :: callers }
          true := by
      have hst := Lir.step_call (mem := mem) (ctx := context) (rest := callers)
        hfn hblk hpos hstmt hevalArgs henterWrap
      have hteq : Lir.Frame.mk target.fn target.label target.pos target.env [] = target := by
        cases target; simp_all
      simpa [hteq] using hst
    have henterProc : Lir.enter lp (layoutOf P).incProc [word] =
        some { fn := (layoutOf P).incProc, label := 0, pos := 0, env := Rt.Rc.Procs.incEnv word } := by
      simp [Lir.enter, hproc, Rt.Rc.Procs.inc, Lir.bindParams, Rt.Rc.Procs.incEnv]
    have hw0 : wEnv[0]? = some word := by
      show ((({} : Lir.Env).insert 0 word).insert 1 3)[0]? = some word
      rw [Lir.env_insert_ne _ _ (by omega), Lir.env_insert_self]
    have hcall2 := increment_wrapper_call (p := lp) (mem := mem) (ctx := context)
      (rest := { target with pos := target.pos + 1, dsts := [dummy] } :: callers)
      hwrap hw0 henterProc
    rcases ready.inc_or_fails hproc hvw permission with
      ⟨H', mem', hincH, _, hready', _, hret0⟩ | hfail
    · have hprocStar := hret0 { fn := P.base.size, label := 0, pos := 1, env := wEnv, dsts := [] }
        ({ target with pos := target.pos + 1, dsts := [dummy] } :: callers) rfl
      have hretWrap := marker_return (p := lp) (g := P.base.size) (callee := (layoutOf P).incProc)
        (dummy := dummy) (env := wEnv)
        (caller := { target with pos := target.pos + 1, dsts := [dummy] }) (rest := callers)
        (mem := mem') (ctx := context) hwrap rfl rfl
      have hstar : Sem.Star (Lir.semStep lp)
          { mem, ctx := context, stack := target :: callers } 2
          { mem := mem', ctx := context,
            stack := { target with pos := target.pos + 1, env := target.env.insert dummy 1, dsts := [] } :: callers } := by
        have h12 := (Sem.Star.single (Lir.semStep_next.mpr hcall1)).trans
          (Sem.Star.single (Lir.semStep_next.mpr hcall2))
        have h34 := hprocStar.trans (Sem.Star.single (Lir.semStep_next.mpr hretWrap))
        simpa using h12.trans h34
      refine .inl ⟨H', mem', hincH, hready', hstar,
        cont.withEnvs source.env (target.env.insert dummy 1) [],
        arr_fusedWords_insertAbsent registers absent 1⟩
    · refine .inr ?_
      have h12 := (Sem.Star.single (Lir.semStep_next.mpr hcall1)).trans
        (Sem.Star.single (Lir.semStep_next.mpr hcall2))
      exact reaches_resource_fails (Sem.Reaches.star h12 (hfail _ 0))
  · exact .inr (by rw [arr_state_eq running]; exact failure)

theorem arrNat_dec_marker_step
    {P : Program} {pairs : List (Nat × Cfg.Fun)} {E : NatLower.Entries} {lp : Lir.Program}
    (hwrap : lp.funcs[(layoutOf P).decWrapper]? = some (decrementWrapper (layoutOf P).decProc))
    (hproc : lp.funcs[(layoutOf P).decProc]? = some Rt.Rc.Gen.decArr)
    {source : Cfg.Frame} {target : Lir.Frame}
    (cursor : ArrNatConsumedCursor P pairs E lp source target)
    {dummy x : Nat} {tail : List Cfg.Instr}
    (head : source.rest = marker P.base.size dummy (.dec x) :: tail)
    {function : Cfg.Fun}
    {H : Heap} {external : Nat → Nat} {value : RVal}
    (frameLookup : source.env.get? x = some value)
    {addresses : AddressMap} {mem : X86.Memory} {context base bump limit : Lir.Word}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (ready : UnifiedAllocatorReady H addresses mem
      (fun k => external k + refsIn k [value]) context base bump limit slots lists)
    {bound : Nat}
    (registers : FusedWords addresses (Rt.Proof.Fused (arrNatTablesOf P pairs E) function) bound
      source.env target.env)
    (absent : source.env.get? dummy = none) (running : target.dsts = []) (callers : List Lir.Frame) :
    (∃ H' mem' slots' lists' charges,
      Own.Rc.dropAll H [value] = some H' ∧
      UnifiedAllocatorReady H' addresses mem' external context base bump limit slots' lists' ∧
      Sem.Star (Lir.semStep lp)
        { mem, ctx := context, stack := target :: callers } (2 + charges)
        { mem := mem', ctx := context,
          stack := { target with pos := target.pos + 1, env := target.env.insert dummy 1, dsts := [] } :: callers } ∧
      ArrNatConsumedCursor P pairs E lp { source with rest := tail }
        { target with pos := target.pos + 1, env := target.env.insert dummy 1, dsts := [] } ∧
      FusedWords addresses (Rt.Proof.Fused (arrNatTablesOf P pairs E) function) bound
        source.env (target.env.insert dummy 1)) ∨
    Sem.Fails (Lir.semStep lp)
      { mem, ctx := context, stack := target :: callers } := by
  have hcons : ArrayNative.consume P (layoutOf P) (marker P.base.size dummy (.dec x)) =
      .ok (.bind dummy (.fir (.call (P.base.size + 1) [.var x]))) :=
    arrConsume_dec P (layoutOf P) dummy x
  obtain ⟨word, hvw, hreg⟩ := registers.word frameLookup (arrNat_fused_false P pairs E function x)
  rcases cursor.call head hcons mem context callers with success | failure
  · obtain ⟨operands, fnObj, block, hop, hfn, hblk, hpos, hstmt, cont⟩ := success
    have hopEq : Rt.Lower.operands source.fn [.var x] = .ok (some [.v x]) := rfl
    rw [hopEq] at hop; cases hop
    have hevalArgs : Lir.evalArgs target.env [.v x] = some [word] := by
      simp [Lir.evalArgs, Lir.Arg.eval, hreg]
    have hwrapId : (layoutOf P).decWrapper = P.base.size + 1 := rfl
    rw [hwrapId] at hwrap
    let wEnv : Lir.Env := ({} : Lir.Env).insert 0 word
    have henterWrap : Lir.enter lp (P.base.size + 1) [word] =
        some { fn := P.base.size + 1, label := 0, pos := 0, env := wEnv } := by
      simp [Lir.enter, hwrap, decrementWrapper, Lir.bindParams, wEnv]
    have hcall1 : Lir.step lp { mem, ctx := context, stack := target :: callers } =
        .next
          { mem, ctx := context,
            stack := { fn := P.base.size + 1, label := 0, pos := 0, env := wEnv } ::
              { target with pos := target.pos + 1, dsts := [dummy] } :: callers }
          true := by
      have hst := Lir.step_call (mem := mem) (ctx := context) (rest := callers)
        hfn hblk hpos hstmt hevalArgs henterWrap
      have hteq : Lir.Frame.mk target.fn target.label target.pos target.env [] = target := by
        cases target; simp_all
      simpa [hteq] using hst
    have henterProc : Lir.enter lp (layoutOf P).decProc [word] =
        some { fn := (layoutOf P).decProc, label := 0, pos := 0, env := decArrEnv word } := by
      simp [Lir.enter, hproc, Rt.Rc.Gen.decArr, Lir.bindParams, decArrEnv]
    have hw0 : wEnv[0]? = some word := by simp [wEnv]
    have hcall2 := decrement_wrapper_call (p := lp) (mem := mem) (ctx := context)
      (rest := { target with pos := target.pos + 1, dsts := [dummy] } :: callers)
      hwrap hw0 henterProc
    obtain ⟨H', mem', slots', lists', charges, hdrop, hready', _, hret0⟩ :=
      decArr_release_unified hproc ready hvw
    have hprocStar := hret0 { fn := P.base.size + 1, label := 0, pos := 1, env := wEnv, dsts := [] }
      ({ target with pos := target.pos + 1, dsts := [dummy] } :: callers) rfl
    have hretWrap := marker_return (p := lp) (g := P.base.size + 1)
      (callee := (layoutOf P).decProc) (dummy := dummy) (env := wEnv)
      (caller := { target with pos := target.pos + 1, dsts := [dummy] }) (rest := callers)
      (mem := mem') (ctx := context) hwrap rfl rfl
    have hstar : Sem.Star (Lir.semStep lp)
        { mem, ctx := context, stack := target :: callers } (2 + charges)
        { mem := mem', ctx := context,
          stack := { target with pos := target.pos + 1, env := target.env.insert dummy 1, dsts := [] } :: callers } := by
      have h12 := (Sem.Star.single (Lir.semStep_next.mpr hcall1)).trans
        (Sem.Star.single (Lir.semStep_next.mpr hcall2))
      have h34 := hprocStar.trans (Sem.Star.single (Lir.semStep_next.mpr hretWrap))
      have hcomp := h12.trans h34
      simpa [Bool.toNat, show 1 + 1 + (charges + 0) = 2 + charges by omega] using hcomp
    exact .inl ⟨H', mem', slots', lists', charges, hdrop, hready', hstar,
      cont.withEnvs source.env (target.env.insert dummy 1) [],
      arr_fusedWords_insertAbsent registers absent 1⟩
  · exact .inr (by rw [arr_state_eq running]; exact failure)

section Actions
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {pairs : List (Nat × Cfg.Fun)} {E : NatLower.Entries} {lp : Lir.Program}
  {clock : Nat} {sourceJoins : List Fir.JEntry}
  {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}

theorem arrNat_physical_inc
    (admission : ArrNatCodeAdmission F bodies P pairs E lp borrows uniqs)
    {x n : Nat} {k : Own.Plain.Code}
    (next : ArrNatPhysicalCode F P pairs E lp clock sourceJoins k borrows bodies uniqs) :
    ArrNatPhysicalCode F P pairs E lp clock sourceJoins (.act (.inc x n) k) borrows bodies uniqs := by
  intro H addresses external retUniq priv rslots slotVals live Γ Δ sourceEnv ownedEnv roots lex
    ownedJoins sourceFunction function source target memory context base bump limit regionBytes
    slots lists callers sourceLookup before heap
  obtain ⟨Γ', hinc, typed⟩ := Own.Plain.checkCode_inc before.typed
  obtain ⟨value, H', owned', rfl, ownLookup, permission, ownAction, state, _, hreach, refs, hpriv⟩ :=
    Own.Plain.inc_step_refs before.owned hinc
  have frameLookup : source.env.get? x = some value := before.lexical.1 x value ownLookup
  have layout : At F P source ownedEnv ownedJoins (Own.Plain.actionPrefix [.inc x 1] k) rslots :=
    before.layout
  obtain ⟨first, tail, head, after, absent⟩ :=
    checked_prefix_cursor admission.scopedProgram layout sourceLookup before.frame.words
  have head' : source.rest = marker P.base.size first (.inc x 1) :: tail := by
    simpa [encodePrefix] using head
  rcases arrNat_inc_marker_step admission.programOk.incWrap admission.programOk.incProc
      before.frame.cursor head' frameLookup permission heap.ready before.frame.words
      (absent first (Nat.le_refl _)) before.running callers with stepped | failed
  · obtain ⟨H₂, mem', hincH, ready', trace, cursor', words'⟩ := stepped
    have heq : H' = H₂ := by
      simp only [Own.Plain.evalAction, ownLookup, hincH, Sem.Result.ofOption, Sem.Result.ok.injEq] at ownAction
      exact ownAction.symm
    subst heq
    have hsingle : Own.Plain.evalActions ownedEnv H [.inc x 1] = .ok H' := by
      simp [Own.Plain.evalActions, ownAction, Sem.Result.bind]
    have hsize : H'.size = H.size := actions_size hsingle
    have refsAll : Own.Plain.SameRefs (owned' ++ slotVals) (value :: (roots ++ slotVals)) := by
      intro l; have h1 := refs l; simp only [refsIn_append, refsIn] at h1 ⊢; omega
    have hready'' : UnifiedAllocatorReady H' addresses mem' (holdRoots external (owned' ++ slotVals))
        context base bump limit slots lists := by
      refine ready'.congr_external ?_
      funext l; have h1 := refsAll l; simp only [holdRoots, refsIn] at h1 ⊢; omega
    have heap' : ArrNatHeapState P pairs E H' addresses mem' external (owned' ++ slotVals)
        context base bump limit regionBytes slots lists :=
      ⟨hready'', actions_heapOk heap.ordered hsingle, heap.compatible.changeCount hincH, heap.extent⟩
    have activation : ArrNatActivation F P pairs E lp H' addresses external live Γ' Δ sourceEnv
        ownedEnv owned' lex sourceJoins ownedJoins k (funcFirst bodies source.fn sourceFunction)
        function { source with rest := tail }
        { target with pos := target.pos + 1, env := target.env.insert first 1, dsts := [] }
        borrows uniqs retUniq priv rslots slotVals :=
      ⟨state, typed, after,
        ⟨before.frame.lookup, cursor', words', by rw [hsize]; exact before.frame.bounded,
          before.frame.compatible⟩,
        before.scope, rfl, before.onlyNatPrims, before.joinsOnlyNatPrims⟩
    exact ArrNatResultAt.prefix trace hreach hpriv ⟨by omega, fun _ _ => rfl⟩ (by omega)
      (next H' addresses external retUniq priv rslots slotVals live Γ' Δ sourceEnv ownedEnv owned'
        lex ownedJoins sourceFunction function { source with rest := tail }
        { target with pos := target.pos + 1, env := target.env.insert first 1, dsts := [] } mem'
        context base bump limit regionBytes slots lists callers sourceLookup activation heap')
  · exact ArrNatResultAt.of_fails failed

theorem arrNat_physical_dec
    (admission : ArrNatCodeAdmission F bodies P pairs E lp borrows uniqs)
    {x : Nat} {k : Own.Plain.Code}
    (next : ArrNatPhysicalCode F P pairs E lp clock sourceJoins k borrows bodies uniqs) :
    ArrNatPhysicalCode F P pairs E lp clock sourceJoins (.act (.dec x) k) borrows bodies uniqs := by
  intro H addresses external retUniq priv rslots slotVals live Γ Δ sourceEnv ownedEnv roots lex
    ownedJoins sourceFunction function source target memory context base bump limit regionBytes
    slots lists callers sourceLookup before heap
  obtain ⟨Γ', hdec, typed⟩ := Own.Plain.checkCode_dec before.typed
  obtain ⟨value, H', owned', ownLookup, refs, ownAction, state, _, hreach, hpriv⟩ :=
    Own.Plain.dec_step_refs before.owned hdec
  have frameLookup : source.env.get? x = some value := before.lexical.1 x value ownLookup
  have layout : At F P source ownedEnv ownedJoins (Own.Plain.actionPrefix [.dec x] k) rslots :=
    before.layout
  obtain ⟨first, tail, head, after, absent⟩ :=
    checked_prefix_cursor admission.scopedProgram layout sourceLookup before.frame.words
  have head' : source.rest = marker P.base.size first (.dec x) :: tail := by
    simpa [encodePrefix] using head
  have hreadySplit : UnifiedAllocatorReady H addresses memory
      (fun l => holdRoots external (owned' ++ slotVals) l + refsIn l [value])
      context base bump limit slots lists := by
    refine heap.ready.congr_external ?_
    funext l; have h1 := refs l; simp only [holdRoots, refsIn_append, refsIn] at h1 ⊢; omega
  rcases arrNat_dec_marker_step admission.programOk.decWrap admission.programOk.decProc
      before.frame.cursor head' frameLookup hreadySplit before.frame.words
      (absent first (Nat.le_refl _)) before.running callers with stepped | failed
  · obtain ⟨H₂, mem', slots', lists', charges, hdrop, ready', trace, cursor', words'⟩ := stepped
    have heq : H' = H₂ := by
      simp only [Own.Plain.evalAction, ownLookup, hdrop, Sem.Result.ofOption, Sem.Result.ok.injEq] at ownAction
      exact ownAction.symm
    subst heq
    have hsingle : Own.Plain.evalActions ownedEnv H [.dec x] = .ok H' := by
      simp [Own.Plain.evalActions, ownAction, Sem.Result.bind]
    have hsize : H'.size = H.size := actions_size hsingle
    have heap' : ArrNatHeapState P pairs E H' addresses mem' external (owned' ++ slotVals)
        context base bump limit regionBytes slots' lists' :=
      ⟨ready', actions_heapOk heap.ordered hsingle, heap.compatible.dropAll H [value] hdrop,
        heap.extent⟩
    have activation : ArrNatActivation F P pairs E lp H' addresses external live Γ' Δ sourceEnv
        ownedEnv owned' lex sourceJoins ownedJoins k (funcFirst bodies source.fn sourceFunction)
        function { source with rest := tail }
        { target with pos := target.pos + 1, env := target.env.insert first 1, dsts := [] }
        borrows uniqs retUniq priv rslots slotVals :=
      ⟨state, typed, after,
        ⟨before.frame.lookup, cursor', words', by rw [hsize]; exact before.frame.bounded,
          before.frame.compatible⟩,
        before.scope, rfl, before.onlyNatPrims, before.joinsOnlyNatPrims⟩
    exact ArrNatResultAt.prefix trace hreach hpriv ⟨by omega, fun _ _ => rfl⟩ (by omega)
      (next H' addresses external retUniq priv rslots slotVals live Γ' Δ sourceEnv ownedEnv owned'
        lex ownedJoins sourceFunction function { source with rest := tail }
        { target with pos := target.pos + 1, env := target.env.insert first 1, dsts := [] } mem'
        context base bump limit regionBytes slots' lists' callers sourceLookup activation heap')
  · exact ArrNatResultAt.of_fails failed

theorem arrNat_physical_dropSlot
    (admission : ArrNatCodeAdmission F bodies P pairs E lp borrows uniqs)
    {s : Nat} {k : Own.Plain.Code}
    (next : ArrNatPhysicalCode F P pairs E lp clock sourceJoins k borrows bodies uniqs) :
    ArrNatPhysicalCode F P pairs E lp clock sourceJoins (.dropSlot s k) borrows bodies uniqs := by
  intro H addresses external retUniq priv rslots slotVals live Γ Δ sourceEnv ownedEnv roots lex
    ownedJoins sourceFunction function source target memory context base bump limit regionBytes
    slots lists callers sourceLookup before heap
  obtain ⟨Γ', hdrop, typed⟩ := Own.Plain.checkCode_dropSlot before.typed
  have hdropInv : Γ.rset.contains s = true ∧ Γ'.rset = Γ.rset.erase s := by
    unfold Own.Plain.Ctx.dropSlot at hdrop
    cases hc : Γ.rset.contains s with
    | false => simp [hc, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hdrop
    | true =>
      simp only [hc, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hdrop
      subst hdrop; exact ⟨rfl, rfl⟩
  obtain ⟨hscont, hΓ'rset⟩ := hdropInv
  obtain ⟨sv, H', slotVals', hsv, hev, state, hreach, hpriv⟩ :=
    Own.Plain.dropSlot_step before.owned hdrop
  obtain ⟨fd, scope, params, acc, nextB, first, lo, slotBase, lookup, range, layout, cursor,
    sub, below, loSlot, slotSub, scopedNames, vb, rc, joins⟩ := before.layout
  have head : source.rest = marker P.base.size first (.dec (slotBase + s)) ::
      Cfg.Proof.spine (skeleton P.base.size (first + 1) k F.ctors slotBase) := by
    simpa only [skeleton, Cfg.Proof.spine, markerRhs_eq] using cursor
  obtain ⟨_, blockLookup⟩ := Cfg.Proof.impl_head layout
  have member : marker P.base.size first (.dec (slotBase + s)) ∈
      (acc.reverse ++ Cfg.Proof.spine (skeleton P.base.size first (.dropSlot s k) F.ctors slotBase)) := by
    simp [skeleton, Cfg.Proof.spine, markerRhs_eq]
  have markerBound : funcFirst bodies source.fn sourceFunction ≤ first :=
    (checked_marker_bounds admission.scopedProgram range sourceLookup lookup blockLookup
      member (reserved_marker P.base.size first (.dec (slotBase + s)))
      (decode_marker P.base.size first (.dec (slotBase + s)))).1
  have frameLookup : source.env.get? (slotBase + s) = some sv := slotSub s sv hsv
  have hdropH : Own.Rc.dropAll H [sv] = some H' := by
    unfold Own.Plain.evalDropVal at hev
    cases hd : Own.Rc.dropAll H [sv] with
    | none => simp [hd, Sem.Result.ofOption] at hev
    | some H₂ => simp only [hd, Sem.Result.ofOption, Sem.Result.ok.injEq] at hev; subst hev; rfl
  have hsrSlots := nat_slotVals_erase_sameRefs before.owned.slotRoots state.slotRoots hsv hscont hΓ'rset
  have hsrAll : Own.Plain.SameRefs (roots ++ slotVals) (sv :: (roots ++ slotVals')) := by
    intro l; have h1 := hsrSlots l; simp only [refsIn_append, refsIn] at h1 ⊢; omega
  have hreadySplit : UnifiedAllocatorReady H addresses memory
      (fun l => holdRoots external (roots ++ slotVals') l + refsIn l [sv])
      context base bump limit slots lists := by
    refine heap.ready.congr_external ?_
    funext l; have h1 := hsrAll l; simp only [holdRoots, refsIn] at h1 ⊢; omega
  rcases arrNat_dec_marker_step admission.programOk.decWrap admission.programOk.decProc
      before.frame.cursor head frameLookup hreadySplit before.frame.words
      (before.frame.words.reserved_absent markerBound) before.running callers with stepped | failed
  · obtain ⟨H₂, mem', slots', lists', charges, hdrop2, ready', trace, cursor', words'⟩ := stepped
    rw [hdropH] at hdrop2; cases hdrop2
    have hdropSize : H'.size = H.size := dropAll_size H [sv] hdropH
    have hbalSplit : Balance H (holdRoots external (roots ++ slotVals')) [sv] :=
      balance_hold.mp (hsrAll.balance before.owned.counts)
    have hdropOk : Own.Rc.HeapOk H' := by
      obtain ⟨H₃, hda₃, _, hok₃⟩ := dropAll_heapOk H [sv] hbalSplit heap.ordered
      rw [hdropH] at hda₃; cases hda₃; exact hok₃
    have heap' : ArrNatHeapState P pairs E H' addresses mem' external (roots ++ slotVals')
        context base bump limit regionBytes slots' lists' :=
      ⟨ready', hdropOk, heap.compatible.dropAll H [sv] hdropH, heap.extent⟩
    have afterLayout : At F P
        { source with rest := Cfg.Proof.spine (skeleton P.base.size (first + 1) k F.ctors slotBase) }
        ownedEnv ownedJoins k (rslots.erase s) :=
      ⟨fd, scope, params, marker P.base.size first (.dec (slotBase + s)) :: acc,
        nextB, first + 1, lo, slotBase, lookup, range, impl_after_dropSlot layout, rfl,
        sub, below, loSlot, slotSub.erase s, scopedNames, vb, rc, joins⟩
    have activation : ArrNatActivation F P pairs E lp H' addresses external live Γ' Δ sourceEnv
        ownedEnv roots lex sourceJoins ownedJoins k (funcFirst bodies source.fn sourceFunction)
        function { source with rest := Cfg.Proof.spine (skeleton P.base.size (first + 1) k F.ctors slotBase) }
        { target with pos := target.pos + 1, env := target.env.insert first 1, dsts := [] }
        borrows uniqs retUniq priv (rslots.erase s) slotVals' :=
      ⟨state, typed, afterLayout,
        ⟨before.frame.lookup, cursor', words', by rw [hdropSize]; exact before.frame.bounded,
          before.frame.compatible⟩,
        before.scope, rfl, before.onlyNatPrims, before.joinsOnlyNatPrims⟩
    exact ArrNatResultAt.prefix trace hreach hpriv ⟨by omega, fun _ _ => rfl⟩ (by omega)
      (next H' addresses external retUniq priv (rslots.erase s) slotVals' live Γ' Δ sourceEnv
        ownedEnv roots lex ownedJoins sourceFunction function
        { source with rest := Cfg.Proof.spine (skeleton P.base.size (first + 1) k F.ctors slotBase) }
        { target with pos := target.pos + 1, env := target.env.insert first 1, dsts := [] } mem'
        context base bump limit regionBytes slots' lists' callers sourceLookup activation heap')
  · exact ArrNatResultAt.of_fails failed

theorem arrNat_physical_reset
    {s x : Nat} {ctor : Fir.CtorInfo} {fields : List (Option Fir.Var)} {uniq : Bool}
    {k : Own.Plain.Code} :
    ArrNatPhysicalCode F P pairs E lp clock sourceJoins (.reset s x ctor fields uniq k)
      borrows bodies uniqs := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ before _
  exfalso
  obtain ⟨_, _, _, _, _, first, _, slotBase, _, _, _, cursor, _, _, _, _, _, _, _, _⟩ := before.layout
  have hhead : _ = resetMarker P.base.size (slotBase + s) x
      (heapCtorIndex F.ctors ctor.key) (Own.Plain.fieldsMask fields) uniq ::
      Cfg.Proof.spine (skeleton P.base.size first k F.ctors slotBase) := cursor
  obtain ⟨_, _, hcons, _, _⟩ := before.frame.cursor.next hhead
  exact arrConsume_not_reuse hcons (isReuseOp_resetMarker ..)

theorem arrNat_physical_reuse
    {x s : Nat} {ctor : Fir.CtorInfo} {args : List Fir.Arg} {uniq : Bool} {k : Own.Plain.Code} :
    ArrNatPhysicalCode F P pairs E lp clock sourceJoins (.reuse x s ctor args uniq k)
      borrows bodies uniqs := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ before _
  exfalso
  obtain ⟨_, _, _, _, _, first, _, slotBase, _, _, _, cursor, _, _, _, _, _, _, _, _⟩ := before.layout
  have hhead : _ = reuseMarker P.base.size x (slotBase + s)
      (heapCtorIndex F.ctors ctor.key) uniq args ::
      Cfg.Proof.spine (skeleton P.base.size first k F.ctors slotBase) := cursor
  obtain ⟨_, _, hcons, _, _⟩ := before.frame.cursor.next hhead
  exact arrConsume_not_reuse hcons (isReuseOp_reuseMarker ..)

end Actions

/-! ## Section 3: Pure Tagged Bindings (`arg` and Fieldless `ctor`) -/

private theorem arrNat_arg_cursor_step
    {T : RTables} {E : NatLower.Entries} {P : Cfg.Program} {lp : Lir.Program}
    (hslowTab : T.natSlow = NatLower.slowOf E)
    (hnoRaw : ∀ f x, T.rawVar f x = false)
    {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun}
    (lookup : P.fun? source.fn = some fd)
    (cursor : Cursor T P lp source target)
    {addresses : AddressMap} {bound size : Nat}
    (words : FusedWords addresses (Rt.Proof.Fused T fd) bound source.env target.env)
    (hbound : Own.Plain.EnvBounded size source.env)
    (hctors : ArrFusedCtorOk T (Rt.Proof.Fused T fd) source.env)
    {x : Nat} {arg : Fir.Arg} {tail : List Cfg.Instr}
    (head : source.rest = .bind x (.fir (.arg arg)) :: tail)
    (hreal : x < bound) {value : Own.RVal}
    (heval : Own.evalArg source.env arg = some value)
    (hrunning : target.dsts = []) (mem : X86.Memory) (context : Lir.Word)
    (callers : List Lir.Frame) :
    (∃ after, after.dsts = [] ∧
      Sem.Star (Lir.semStep lp)
        { mem, ctx := context, stack := target :: callers } 0
        { mem, ctx := context, stack := after :: callers } ∧
      Cursor T P lp { source with rest := tail, env := source.env.insert x value } after ∧
      FusedWords addresses (Rt.Proof.Fused T fd) bound (source.env.insert x value) after.env ∧
      Own.Plain.EnvBounded size (source.env.insert x value) ∧
      ArrFusedCtorOk T (Rt.Proof.Fused T fd) (source.env.insert x value)) ∨
    Sem.Fails (Lir.semStep lp) { mem, ctx := context, stack := target :: callers } := by
  obtain ⟨fd', block, fnObj, starts, off, C, st, stF, hfd, hblk, hF, hlay, hstart, hH, hlow, hC,
    hl, ho, hsup, ⟨pre, hbody⟩, hfn, hlbl, hpos⟩ := cursor
  rw [lookup] at hfd; cases hfd
  rw [head] at hlow hbody
  have hnotFused : (Rt.Lower.fusable T (Rt.Lower.useCounts fd) block).isSome = true → tail ≠ [] := by
    intro hf; rw [fusable_slowOf_none hslowTab] at hf; cases hf
  obtain ⟨continues, next, lowered, ⟨rfl, restLow⟩ | ⟨rfl, rfl⟩⟩ := rest_cons hlow hnotFused
  · obtain ⟨grows, hl', ho'⟩ := instr_mono lowered hl ho
    have nextExt : Ext C next := (rest_grows restLow hl' ho').ext hC
    rcases Rt.Proof.withOperandsAt_run lowered with ⟨las, hops, -, hk⟩ | ⟨-, himp, -⟩
    · have hops' : Rt.Lower.operands source.fn [arg] = .ok (some las) := by
        rw [show Rt.Lower.operandsAt source.fn [T.rawVar source.fn x] [arg] =
          Rt.Lower.operands source.fn [arg] from Rt.Proof.operandsAt_tagged (by simp [hnoRaw])] at hops
        exact hops
      obtain ⟨la, rfl, _⟩ := Rt.Proof.operands_one hops'
      simp only [Rt.Proof.assign_run, Except.ok.injEq, Prod.mk.injEq, true_and] at hk
      subst hk
      have hliveArg : Rt.Proof.LiveArg (Rt.Proof.Fused T fd) arg :=
        fun y _ => fused_slowOf_false hslowTab fd y
      have hevalList : Own.evalArgs source.env [arg] = some [value] := by
        simp [Own.evalArgs, heval]
      obtain ⟨ws, hwsEval, hwsRel, _⟩ :=
        fused_operands_words words hops' (fun a ha => by simp at ha; subst ha; exact hliveArg)
          hevalList
      obtain ⟨w, hvw, rfl⟩ : ∃ w, valueWord addresses value = some w ∧ ws = [w] := by
        cases hwsRel with
        | cons h1 h2 =>
          cases h2 with
          | nil => exact ⟨_, h1, rfl⟩
      have hlaEval : la.eval target.env = some w := by
        cases h1 : la.eval target.env with
        | none => simp [Lir.evalArgs, h1] at hwsEval
        | some w' =>
          simp [Lir.evalArgs, h1] at hwsEval
          rw [hwsEval]
      have nextExt' : Ext C
          { st with acc := [Lir.Stmt.assign x (.arg la)].reverse ++ st.acc, fresh := st.fresh } := by
        simpa using nextExt
      have hstar := Rt.Proof.straight_star (ρl := target.env) (ρl' := target.env.insert x w)
        (mem := mem) (ctx := context) (rest := callers) hF hH nextExt' ho (by simp [Lir.Stmt.isCall])
        (by simp [Lir.execList, Lir.Stmt.exec, Lir.Rhs.eval, hlaEval])
      let after : Lir.Frame :=
        { fn := source.fn, label := off + st.cur,
          pos := ([Lir.Stmt.assign x (.arg la)].reverse ++ st.acc).length,
          env := target.env.insert x w, dsts := [] }
      have hinit := arr_state_eq (mem := mem) (context := context) (callers := callers) hrunning
      have hvalCtor : ArrValueCtorOk T value := by
        cases arg with
        | var y => exact hctors y value heval (fused_slowOf_false hslowTab fd y)
        | lit _ | erased => cases heval; trivial
      have hvalBound : Own.Plain.Bounded size value := hbound.arg heval
      refine .inl ⟨after, rfl, ?_, ?_, words.bind hreal hvw, hbound.insert x hvalBound,
        hctors.bind x hvalCtor⟩
      · rw [hinit, hfn, hlbl, hpos]; exact hstar
      · exact ⟨fd, block, fnObj, starts, off, C, _, stF, lookup, hblk, hF, hlay, hstart, hH,
          restLow, hC, hl', ho', Nat.le_trans hsup grows.fresh,
          ⟨pre ++ [.bind x (.fir (.arg arg))], by simpa using hbody⟩, rfl, rfl, rfl⟩
    · cases himp
  · right
    rw [arr_state_eq hrunning, hfn, hlbl, hpos]
    exact Rt.Proof.instr_fails hF hH lowered hC ho mem target.env callers

private theorem arrNat_fieldless_cursor_step
    {T : RTables} {E : NatLower.Entries} {P : Cfg.Program} {lp : Lir.Program}
    (hslowTab : T.natSlow = NatLower.slowOf E)
    {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun}
    (lookup : P.fun? source.fn = some fd)
    (cursor : Cursor T P lp source target)
    {addresses : AddressMap} {bound size : Nat}
    (words : FusedWords addresses (Rt.Proof.Fused T fd) bound source.env target.env)
    (hbound : Own.Plain.EnvBounded size source.env)
    (hctors : ArrFusedCtorOk T (Rt.Proof.Fused T fd) source.env)
    {x : Nat} {ctor : Fir.CtorInfo} {tail : List Cfg.Instr}
    (fieldless : ctor.fieldless = true)
    (head : source.rest = .bind x (.alloc ctor [] .shared) :: tail)
    (hreal : x < bound)
    (hrunning : target.dsts = []) (mem : X86.Memory) (context : Lir.Word)
    (callers : List Lir.Frame) :
    (∃ after, after.dsts = [] ∧
      Sem.Star (Lir.semStep lp)
        { mem, ctx := context, stack := target :: callers } 0
        { mem, ctx := context, stack := after :: callers } ∧
      Cursor T P lp { source with rest := tail, env := source.env.insert x (.ctor0 ctor) } after ∧
      FusedWords addresses (Rt.Proof.Fused T fd) bound (source.env.insert x (.ctor0 ctor)) after.env ∧
      Own.Plain.EnvBounded size (source.env.insert x (.ctor0 ctor)) ∧
      ArrFusedCtorOk T (Rt.Proof.Fused T fd) (source.env.insert x (.ctor0 ctor))) ∨
    Sem.Fails (Lir.semStep lp) { mem, ctx := context, stack := target :: callers } := by
  obtain ⟨fd', block, fnObj, starts, off, C, st, stF, hfd, hblk, hF, hlay, hstart, hH, hlow, hC,
    hl, ho, hsup, ⟨pre, hbody⟩, hfn, hlbl, hpos⟩ := cursor
  rw [lookup] at hfd; cases hfd
  rw [head] at hlow hbody
  have hnotFused : (Rt.Lower.fusable T (Rt.Lower.useCounts fd) block).isSome = true → tail ≠ [] := by
    intro hf; rw [fusable_slowOf_none hslowTab] at hf; cases hf
  obtain ⟨continues, next, lowered, ⟨rfl, restLow⟩ | ⟨rfl, rfl⟩⟩ := rest_cons hlow hnotFused
  · obtain ⟨grows, hl', ho'⟩ := instr_mono lowered hl ho
    have nextExt : Ext C next := (rest_grows restLow hl' ho').ext hC
    rcases Rt.Proof.withOperands_run lowered with ⟨las, hops, -, halloc⟩ | ⟨-, himp, -⟩
    · obtain ⟨hnat, _, hkey, _, htag, hcase⟩ := Rt.Proof.alloc_run halloc
      rcases hcase with ⟨_, rfl⟩ | ⟨hflF, _, _⟩
      · have hok : CtorOk T ctor := ⟨hkey, hnat, htag⟩
        have har0 : ctor.arity = 0 := by simpa [Fir.CtorInfo.fieldless] using fieldless
        have hvw : valueWord addresses (.ctor0 ctor) = some (Rt.ctor0Word ctor.tag) := by
          simp [valueWord, har0, htag]
        have nextExt' : Ext C { st with
            acc := [Lir.Stmt.assign x (.arg (.imm (Rt.ctor0Word ctor.tag)))].reverse ++ st.acc,
            fresh := st.fresh } := by
          simpa using nextExt
        have hstar := Rt.Proof.straight_star (ρl := target.env)
          (ρl' := target.env.insert x (Rt.ctor0Word ctor.tag))
          (mem := mem) (ctx := context) (rest := callers) hF hH nextExt' ho (by simp [Lir.Stmt.isCall])
          (by simp [Lir.execList, Lir.Stmt.exec, Lir.Rhs.eval, Lir.Arg.eval])
        let after : Lir.Frame :=
          { fn := source.fn, label := off + st.cur,
            pos := ([Lir.Stmt.assign x (.arg (.imm (Rt.ctor0Word ctor.tag)))].reverse ++ st.acc).length,
            env := target.env.insert x (Rt.ctor0Word ctor.tag), dsts := [] }
        have hinit := arr_state_eq (mem := mem) (context := context) (callers := callers) hrunning
        refine .inl ⟨after, rfl, ?_, ?_, words.bind hreal hvw, hbound.insert x trivial,
          hctors.bind x (Or.inl ⟨hok, fieldless⟩)⟩
        · rw [hinit, hfn, hlbl, hpos]; exact hstar
        · exact ⟨fd, block, fnObj, starts, off, C, _, stF, lookup, hblk, hF, hlay, hstart, hH,
            restLow, hC, hl', ho', Nat.le_trans hsup grows.fresh,
            ⟨pre ++ [.bind x (.alloc ctor [] .shared)], by simpa using hbody⟩, rfl, rfl, rfl⟩
      · rw [fieldless] at hflF; cases hflF
    · cases himp
  · right
    rw [arr_state_eq hrunning, hfn, hlbl, hpos]
    exact Rt.Proof.instr_fails hF hH lowered hC ho mem target.env callers

section PureSteps
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {pairs : List (Nat × Cfg.Fun)} {E : NatLower.Entries} {lp : Lir.Program}
  {clock : Nat} {sourceJoins : List Fir.JEntry}
  {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}

theorem arrNat_argument_result
    (admission : ArrNatCodeAdmission F bodies P pairs E lp borrows uniqs)
    {x : Fir.Var} (arg : Fir.Arg) {k : Own.Plain.Code}
    (next : ArrNatPhysicalCode F P pairs E lp clock sourceJoins k borrows bodies uniqs) :
    ArrNatPhysicalCode F P pairs E lp clock sourceJoins (.bind x (.arg arg) k)
      borrows bodies uniqs := by
  intro H addresses external retUniq priv rslots slotVals live Γ Δ sourceEnv ownedEnv roots lex
    ownedJoins sourceFunction function source target memory context base bump limit regionBytes
    slots lists callers sourceLookup before heap
  show ArrNatResultAt _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (Fir.eval F clock sourceEnv sourceJoins (.bind x (.arg arg) (Own.Plain.eraseCode k)))
    F.ctors retUniq priv
  rw [Fir.eval_bind_arg]
  rcases Own.Plain.fir_rhs_pure F sourceEnv (.arg arg) with stuck | ⟨logical, evaluation⟩
  · rw [stuck]; trivial
  · rw [evaluation, Sem.Result.bind_ok]
    have scope : x ∉ live ∧ Own.Plain.scopeOk (Own.Plain.signatures F) (live ++ [x])
        (Own.Plain.stackArities sourceJoins) (Own.Plain.eraseCode k) = true := by
      have h := before.scope
      simp only [Own.Plain.eraseCode, Own.Plain.scopeOk, Bool.and_eq_true, and_assoc] at h
      exact ⟨by simpa using h.1, h.2.2⟩
    obtain ⟨fresh, bodyScope⟩ := scope
    obtain ⟨Γ', hbind, typed⟩ := Own.Plain.checkCode_bind before.typed
    have sourceArg : arg.eval sourceEnv = some logical :=
      Own.Plain.Result.ofOption_ok (by simpa only [Fir.evalRhs] using evaluation)
    obtain ⟨value, owned', ownValue, state, refs⟩ :=
      Own.Plain.arg_step_refs before.owned fresh hbind sourceArg
    have refsAll : Own.Plain.SameRefs (owned' ++ slotVals) (roots ++ slotVals) :=
      Own.Plain.SameRefs.append refs (Own.Plain.SameRefs.refl slotVals)
    have frameValue : Own.evalArg source.env arg = some value :=
      Cfg.Proof.evalArg_sub before.lexical.1 ownValue
    obtain ⟨tail, head, continuation⟩ := before.layout.bind_continuation
    obtain ⟨_, real⟩ := arrChecked_binding_bounds admission.scopedProgram admission.consuming
      sourceLookup before.frame.lookup before.layout trivial
    obtain ⟨actual, rest, hcons, hrestOk, pos⟩ := before.frame.cursor.next head
    dsimp only [Own.immRhs] at hcons
    rw [arrConsume_arg] at hcons; cases hcons
    rcases arrNat_arg_cursor_step (source := { source with rest := .bind x (.fir (.arg arg)) :: rest })
        (arrNatTablesOf_natSlow P pairs E) (arrNatTablesOf_rawVar P pairs E) before.frame.lookup pos
        before.frame.words before.frame.bounded before.frame.compatible
        rfl real frameValue before.running memory context callers with stepped | failed
    · obtain ⟨after, running, trace, cursor', words', bounded', compat'⟩ := stepped
      have frame' : ArrNatFrameState P pairs E lp addresses H.size
          (funcFirst bodies source.fn sourceFunction) function
          { source with rest := tail, env := source.env.insert x value } after :=
        ⟨before.frame.lookup, ⟨rest, hrestOk, cursor'⟩, words', bounded', compat'⟩
      have activation : ArrNatActivation F P pairs E lp H addresses external (live ++ [x]) Γ' Δ
          (sourceEnv.insert x logical) (ownedEnv.insert x value) owned' lex sourceJoins ownedJoins k
          (funcFirst bodies source.fn sourceFunction) function
          { source with rest := tail, env := source.env.insert x value } after
          borrows uniqs retUniq priv rslots slotVals :=
        ⟨state, typed, continuation value, frame', bodyScope, running,
          (codeHasNonNatPrim_bind before.onlyNatPrims).2, before.joinsOnlyNatPrims⟩
      have heap' : ArrNatHeapState P pairs E H addresses memory external (owned' ++ slotVals)
          context base bump limit regionBytes slots lists :=
        ⟨by rw [holdRoots_sameRefs refsAll]; exact heap.ready, heap.ordered, heap.compatible,
          heap.extent⟩
      exact ArrNatResultAt.prefix trace (Own.Plain.ReachablePreserved.refl H external)
        (Own.Plain.PrivPreserved.refl before.owned.privNoEdge)
        (HeapHistory.refl _ _) (by omega)
        (next H addresses external retUniq priv rslots slotVals (live ++ [x]) Γ' Δ
          (sourceEnv.insert x logical) (ownedEnv.insert x value) owned' lex ownedJoins
          sourceFunction function { source with rest := tail, env := source.env.insert x value }
          after memory context base bump limit regionBytes slots lists callers sourceLookup
          activation heap')
    · exact ArrNatResultAt.of_fails failed

theorem arrNat_fieldless_result
    (admission : ArrNatCodeAdmission F bodies P pairs E lp borrows uniqs)
    {x : Fir.Var} (ctor : Fir.CtorInfo) (args : List Fir.Arg) (zero : ctor.arity = 0)
    {k : Own.Plain.Code}
    (next : ArrNatPhysicalCode F P pairs E lp clock sourceJoins k borrows bodies uniqs) :
    ArrNatPhysicalCode F P pairs E lp clock sourceJoins (.bind x (.ctor ctor args) k)
      borrows bodies uniqs := by
  intro H addresses external retUniq priv rslots slotVals live Γ Δ sourceEnv ownedEnv roots lex
    ownedJoins sourceFunction function source target memory context base bump limit regionBytes
    slots lists callers sourceLookup before heap
  show ArrNatResultAt _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (Fir.eval F clock sourceEnv sourceJoins (.bind x (.ctor ctor args) (Own.Plain.eraseCode k)))
    F.ctors retUniq priv
  rw [Fir.eval_bind_ctor]
  rcases Own.Plain.fir_rhs_pure F sourceEnv (.ctor ctor args) with stuck | ⟨logical, evaluation⟩
  · rw [stuck]; trivial
  · rw [evaluation, Sem.Result.bind_ok]
    have scope : x ∉ live ∧ Own.Plain.rhsIn (Own.Plain.signatures F) live (.ctor ctor args) = true ∧
        Own.Plain.scopeOk (Own.Plain.signatures F) (live ++ [x])
          (Own.Plain.stackArities sourceJoins) (Own.Plain.eraseCode k) = true := by
      simpa [Own.Plain.eraseCode, Own.Plain.scopeOk, Bool.and_eq_true, and_assoc] using before.scope
    obtain ⟨fresh, rhsScope, bodyScope⟩ := scope
    have arity : args.length = ctor.arity := by
      simp only [Own.Plain.rhsIn, Bool.and_eq_true, decide_eq_true_eq] at rhsScope
      exact rhsScope.1.1.1.1
    have empty : args = [] := List.length_eq_zero_iff.mp (arity.trans zero)
    subst args
    have logicalEqual : Fir.Val.ctor ctor [] = logical := by
      simpa [Fir.evalRhs, Fir.evalArgs, zero] using evaluation
    subst logical
    obtain ⟨Γ', hbind, typed⟩ := Own.Plain.checkCode_bind before.typed
    have hΓ : (if Own.Plain.ctor0Valid F.ctors ctor then Γ.setImmUniq x else Γ.setImm x) = Γ' := by
      simpa [Own.Plain.bindCtx, zero] using hbind
    subst hΓ
    have state : Own.Plain.OwnedState (Own.Plain.signatures F) H external (live ++ [x])
        (if Own.Plain.ctor0Valid F.ctors ctor then Γ.setImmUniq x else Γ.setImm x)
        (sourceEnv.insert x (.ctor ctor [])) (ownedEnv.insert x (.ctor0 ctor)) roots lex Δ
        sourceJoins ownedJoins borrows uniqs retUniq F.ctors F.known priv rslots slotVals := by
      cases hcv : Own.Plain.ctor0Valid F.ctors ctor with
      | true =>
        simp only [↓reduceIte]
        exact before.owned.pre.bindImmUniq fresh (Own.Proof.den_ctor0 H ctor)
          ⟨(fun _ h => by cases h), Own.Plain.ctor0Valid_ok hcv⟩ before.owned.counts
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact before.owned.pre.bindImm fresh (Own.Proof.den_ctor0 H ctor)
          (fun _ h => by cases h) before.owned.counts
    have fieldless : ctor.fieldless = true := by simp [Fir.CtorInfo.fieldless, zero]
    obtain ⟨tail, head, continuation⟩ := before.layout.bind_continuation
    have pureRhs : Scalar.PureRhs (Own.immRhs (.ctor ctor [])) := fieldless
    obtain ⟨_, real⟩ := arrChecked_binding_bounds admission.scopedProgram admission.consuming
      sourceLookup before.frame.lookup before.layout pureRhs
    obtain ⟨actual, rest, hcons, hrestOk, pos⟩ := before.frame.cursor.next head
    dsimp only [Own.immRhs] at hcons
    obtain ⟨_, _, _, _, _, _, _, _, _, hcase⟩ := arrConsume_alloc hcons
    have hactEq : actual = .bind x (.alloc ctor [] .shared) := by
      rcases hcase with ⟨_, hEq⟩ | ⟨hflF, _⟩
      · exact hEq
      · rw [fieldless] at hflF; cases hflF
    subst hactEq
    rcases arrNat_fieldless_cursor_step
        (source := { source with rest := .bind x (.alloc ctor [] .shared) :: rest })
        (arrNatTablesOf_natSlow P pairs E) before.frame.lookup pos
        before.frame.words before.frame.bounded before.frame.compatible fieldless
        rfl real before.running memory context callers with stepped | failed
    · obtain ⟨after, running, trace, cursor', words', bounded', compat'⟩ := stepped
      have frame' : ArrNatFrameState P pairs E lp addresses H.size
          (funcFirst bodies source.fn sourceFunction) function
          { source with rest := tail, env := source.env.insert x (.ctor0 ctor) } after :=
        ⟨before.frame.lookup, ⟨rest, hrestOk, cursor'⟩, words', bounded', compat'⟩
      have activation : ArrNatActivation F P pairs E lp H addresses external (live ++ [x])
          (if Own.Plain.ctor0Valid F.ctors ctor then Γ.setImmUniq x else Γ.setImm x) Δ
          (sourceEnv.insert x (.ctor ctor [])) (ownedEnv.insert x (.ctor0 ctor)) roots lex
          sourceJoins ownedJoins k (funcFirst bodies source.fn sourceFunction) function
          { source with rest := tail, env := source.env.insert x (.ctor0 ctor) } after
          borrows uniqs retUniq priv rslots slotVals :=
        ⟨state, typed, continuation (.ctor0 ctor), frame', bodyScope, running,
          (codeHasNonNatPrim_bind before.onlyNatPrims).2, before.joinsOnlyNatPrims⟩
      exact ArrNatResultAt.prefix trace (Own.Plain.ReachablePreserved.refl H external)
        (Own.Plain.PrivPreserved.refl before.owned.privNoEdge)
        (HeapHistory.refl _ _) (by omega)
        (next H addresses external retUniq priv rslots slotVals (live ++ [x])
          (if Own.Plain.ctor0Valid F.ctors ctor then Γ.setImmUniq x else Γ.setImm x) Δ
          (sourceEnv.insert x (.ctor ctor [])) (ownedEnv.insert x (.ctor0 ctor)) roots lex
          ownedJoins sourceFunction function
          { source with rest := tail, env := source.env.insert x (.ctor0 ctor) } after memory context
          base bump limit regionBytes slots lists callers sourceLookup activation heap)
    · exact ArrNatResultAt.of_fails failed

end PureSteps

/-! ## Section 4: Constructor Allocation (`ctor.arity > 0`) on `UnifiedAllocatorReady` -/

section AllocStep
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {pairs : List (Nat × Cfg.Fun)} {E : NatLower.Entries} {lp : Lir.Program}
  {clock : Nat} {sourceJoins : List Fir.JEntry}
  {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}

theorem arrNat_allocation_result
    (admission : ArrNatCodeAdmission F bodies P pairs E lp borrows uniqs)
    {x : Fir.Var} {ctor : Fir.CtorInfo} {args : List Fir.Arg} (positive : 0 < ctor.arity)
    {k : Own.Plain.Code}
    (next : ArrNatPhysicalCode F P pairs E lp clock sourceJoins k borrows bodies uniqs) :
    ArrNatPhysicalCode F P pairs E lp clock sourceJoins (.bind x (.ctor ctor args) k)
      borrows bodies uniqs := by
  intro H addresses external retUniq priv rslots slotVals live Γ Δ sourceEnv ownedEnv roots lex
    ownedJoins sourceFunction function source target memory context base bump limit regionBytes
    slots lists callers sourceLookup before heap
  show ArrNatResultAt _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (Fir.eval F clock sourceEnv sourceJoins (.bind x (.ctor ctor args) (Own.Plain.eraseCode k)))
    F.ctors retUniq priv
  have scopeFacts := before.scope
  simp only [Own.Plain.eraseCode, Own.Plain.scopeOk, Bool.and_eq_true, and_assoc] at scopeFacts
  obtain ⟨freshBool, rhsScope, bodyScope⟩ := scopeFacts
  have fresh : x ∉ live := by simpa using freshBool
  have argsArity : args.length = ctor.arity := by
    simp only [Own.Plain.rhsIn, Bool.and_eq_true, decide_eq_true_eq] at rhsScope
    exact rhsScope.1.1.1.1
  obtain ⟨Γ', hbind, typed⟩ := Own.Plain.checkCode_bind before.typed
  have nonzero : (ctor.arity == 0) = false := by simp; omega
  simp only [Own.Plain.bindCtx, nonzero, Bool.false_eq_true, ↓reduceIte] at hbind
  obtain ⟨Γ₁, taken, hΓ⟩ := Own.Plain.except_bind_ok hbind
  have hΓ := Own.Plain.except_pure_ok hΓ
  subst hΓ
  obtain ⟨fields, logical, owned₁, ownArgs, sourceArgs, den, inv₁, refs, weaker⟩ :=
    Own.Plain.takeArgs_sem before.owned.takeInv taken
  have arity : fields.length = ctor.arity := (Own.evalArgs_length ownedEnv ownArgs).trans argsArity
  have logicalArity : logical.length = ctor.arity := den.length.symm.trans arity
  rw [Fir.eval_bind_ctor, Fir.evalRhs_ctor, sourceArgs]
  simp only [Sem.Result.ofOption, Sem.Result.bind_ok, ite_eq_left logicalArity]
  have refsAll : Own.Plain.SameRefs (roots ++ slotVals) (fields ++ (owned₁ ++ slotVals)) := by
    intro l; have h1 := refs l; simp only [refsIn_append] at h1 ⊢; omega
  have frameArgs : Own.evalArgs source.env args = some fields :=
    Cfg.Proof.evalArgs_sub before.lexical.1 ownArgs
  obtain ⟨tail, bindingHead, _⟩ := bind_layout before.layout .erased
  have head : source.rest = .bind x (.alloc ctor args .shared) :: tail := bindingHead
  have real := checked_binding_real admission.scopedProgram before.layout sourceLookup
    (by simp [Own.immRhs, reserved]) (by simp [Own.immRhs, isReuseOp])
  obtain ⟨actual, _, hcons, _, _⟩ := before.frame.cursor.next head
  obtain ⟨_, hflen, hall, _, hof, hneArr, htag, hnz, hns, hcase⟩ := arrConsume_alloc hcons
  have hflF : ctor.fieldless = false := by simp [Fir.CtorInfo.fieldless]; omega
  rcases hcase with ⟨hflT, _⟩ | ⟨_, _, hsmall, idx, hci, hshape⟩
  · rw [hflF] at hflT; cases hflT
  rw [hshape] at hcons
  have hliveArgs : ∀ a ∈ args, Rt.Proof.LiveArg (Rt.Proof.Fused (arrNatTablesOf P pairs E) function) a :=
    fun _ _ y _ => arrNat_fused_false P pairs E function y
  have hreadySplit : UnifiedAllocatorReady H addresses memory
      (fun l => holdRoots external (owned₁ ++ slotVals) l + refsIn l fields)
      context base bump limit slots lists := by
    refine heap.ready.congr_external ?_
    funext l; have := refsAll l; simp only [holdRoots, refsIn_append] at this ⊢; omega
  obtain ⟨lamC, hlamC, hlamTag, hlamAr, hshared⟩ := ctorIndex_binding hof positive hci
  have hnobj : ctor.nobj = ctor.arity := by
    unfold Fir.CtorInfo.ofKey at hof
    cases hf : P.base.ctors.find? (·.key == ctor.key) with
    | none => simp [hf] at hof
    | some c' => simp only [hf, Option.map_some, Option.some.injEq] at hof; rw [← hof]; rfl
  have hnsc : ctor.nscalar = 0 := by
    unfold Fir.CtorInfo.ofKey at hof
    cases hf : P.base.ctors.find? (·.key == ctor.key) with
    | none => simp [hf] at hof
    | some c' => simp only [hf, Option.map_some, Option.some.injEq] at hof; rw [← hof]
  rcases before.frame.cursor.call head hcons memory context callers with success | failure
  · obtain ⟨operands, fnObj, block, hop, hfn, hblk, hpos, hstmt, cont⟩ := success
    obtain ⟨argWords, hevalArgs, hrelWords, _⟩ :=
      fused_operands_words before.frame.words hop hliveArgs frameArgs
    have hlenWords : argWords.length = ctor.arity := hrelWords.length_eq.symm.trans arity
    have hwrap : lp.funcs[(layoutOf P).allocWrapper idx]? =
        some (allocationWrapper ((layoutOf P).allocProc idx) ctor.arity) := by
      simpa [hlamAr] using admission.programOk.allocWrap idx lamC hlamC
    have hproc : lp.funcs[(layoutOf P).allocProc idx]? =
        some (Rt.Rc.Gen.alloc (CellLayout.ofFields ctor.arity ctor.tag)) := by
      simpa [hlamAr, hlamTag] using admission.programOk.allocProc idx lamC hlamC
    obtain ⟨wEnv, hbindW, henvW⟩ := nat_bindParams_range ctor.arity argWords hlenWords
    have henterW : Lir.enter lp ((layoutOf P).allocWrapper idx) argWords =
        some { fn := (layoutOf P).allocWrapper idx, label := 0, pos := 0, env := wEnv } := by
      simp [Lir.enter, hwrap, allocationWrapper, hbindW]
    have hcall1 : Lir.step lp { mem := memory, ctx := context, stack := target :: callers } =
        .next
          { mem := memory, ctx := context,
            stack := { fn := (layoutOf P).allocWrapper idx, label := 0, pos := 0, env := wEnv } ::
              { target with pos := target.pos + 1, dsts := [x] } :: callers }
          true := by
      have hst := Lir.step_call (mem := memory) (ctx := context) (rest := callers)
        hfn hblk hpos hstmt hevalArgs henterW
      have hrun := before.running
      have hteq : Lir.Frame.mk target.fn target.label target.pos target.env [] = target := by
        cases target; simp_all
      simpa [hteq] using hst
    let wordsFn : Nat → Lir.Word := fun i => argWords.getD i 0
    have henvFn : ∀ i < ctor.arity, wEnv[i]? = some (wordsFn i) := fun i hi => by
      have hgi := henvW i hi
      simp only [wordsFn, List.getD_eq_getElem?_getD]
      have hlt : i < argWords.length := by omega
      simp [List.getElem?_eq_getElem hlt, hgi]
    have hvalsFn : ∀ j v, fields[j]? = some v → valueWord addresses v = some (wordsFn j) := by
      intro j v hj
      obtain ⟨w, hgetW, hvw⟩ := hrelWords.get hj
      simp only [wordsFn, List.getD_eq_getElem?_getD, hgetW, Option.getD_some]
      exact hvw
    rcases arr_alloc_ctor_wrapper_step heap.ordered hreadySplit positive hsmall htag hneArr arity
        hnobj hnsc hshared hwrap hproc henvFn hvalsFn
        { target with pos := target.pos + 1, dsts := [x] } callers rfl with
        ⟨address, bump', mem', slots', lists', hready', hwrapStar⟩ | hfail
    · let allocated := H.alloc .rc { ctor, fields }
      obtain ⟨actualTail, actualHead, actualLayout⟩ := bind_layout before.layout allocated.1
      have tailEq : actualTail = tail := (List.cons.inj (actualHead.symm.trans bindingHead)).2
      subst actualTail
      have htrans := frame_allocation_transport (H := H) (body := { ctor, fields }) rfl
        before.frame.words before.frame.bounded real address
      have hpfEq : Native.placeFresh addresses H.size address = placeAddr addresses H.size address := by
        funext l; simp [Native.placeFresh, placeAddr]
      have hwords' : FusedWords (placeAddr addresses H.size address)
          (Rt.Proof.Fused (arrNatTablesOf P pairs E) function) (funcFirst bodies source.fn sourceFunction)
          (source.env.insert x allocated.1) (target.env.insert x address) := by
        rw [← hpfEq]; exact htrans.1
      have hbound' : Own.Plain.EnvBounded allocated.2.size (source.env.insert x allocated.1) :=
        htrans.2
      have hframe' : ArrNatFrameState P pairs E lp (placeAddr addresses H.size address) allocated.2.size
          (funcFirst bodies source.fn sourceFunction) function
          { source with rest := tail, env := source.env.insert x allocated.1 }
          { target with pos := target.pos + 1, env := target.env.insert x address, dsts := [] } :=
        ⟨before.frame.lookup,
          cont.withEnvs (source.env.insert x allocated.1) (target.env.insert x address) [],
          hwords', hbound', before.frame.compatible.bind x trivial⟩
      have hreach := Own.Plain.ReachablePreserved.alloc H external { ctor, fields }
      have hle : ∀ l, refsIn l owned₁ ≤ refsIn l roots := fun l => by
        have := refs l; rw [refsIn_append] at this; omega
      have pre₁ := before.owned.pre.weaker weaker inv₁.roots hle
      have hpriv_vs := nat_alloc_takeArgs_noPriv before.owned.privNoVar ownArgs taken
      have hloc_vs : ∀ l, pre₁.localPriv l → refsIn l fields = 0 := by
        intro l hl
        rcases hl with hpr | ⟨s, cls, u, hrs, hsl⟩ | ⟨z, huz, hiz, hz⟩
        · exact hpriv_vs l hpr
        · obtain ⟨sv, hsv, hrc⟩ := pre₁.rsetOk s cls u hrs
          have : sv = .loc l := Option.some.inj (hsv.symm.trans hsl); subst this
          rcases hrc with ⟨hc0, _⟩ | ⟨l', _, hEq', _, _, _, _, _, hrefs⟩
          · cases hc0
          · cases hEq'
            have hrefs0 : refsIn l (roots ++ slotVals) = 1 := by
              obtain ⟨sv', hsv', hrc'⟩ := before.owned.rsetOk s cls u (by rw [← weaker.rset]; exact hrs)
              have : sv' = .loc l := Option.some.inj (hsv'.symm.trans hsl); subst this
              rcases hrc' with ⟨hc0, _⟩ | ⟨l'', _, hEq'', _, _, _, _, _, hr0⟩
              · cases hc0
              · cases hEq''; exact hr0
            rw [refsIn_append, refs l, refsIn_append] at hrefs0; rw [refsIn_append] at hrefs; omega
        · obtain ⟨_, u', hu', hvu⟩ := pre₁.uniqOk z huz
          have : u' = .loc l := Option.some.inj (hu'.symm.trans hz); subst this
          obtain ⟨_, _, _, _, hrefs⟩ := hvu
          have hrefs0 : refsIn l (roots ++ slotVals) = 1 := by
            obtain ⟨_, u'', hu'', hvu0⟩ := before.owned.uniqOk z (weaker.isUniq z huz)
            have : u'' = .loc l := Option.some.inj (hu''.symm.trans hz); subst this
            obtain ⟨_, _, _, _, hr0⟩ := hvu0; exact hr0
          rw [refsIn_append, refs l, refsIn_append] at hrefs0; rw [refsIn_append] at hrefs; omega
      have hprivLoc : Own.Plain.PrivPreserved H allocated.2 pre₁.localPriv :=
        Own.Plain.PrivPreserved.alloc (fun l hl => (pre₁.localPriv_facts hl).1)
          (fun l hl => (pre₁.localPriv_facts hl).2) hloc_vs
      have hpresDen : ∀ v w, Own.Proof.Den H v w → Own.Proof.Den allocated.2 v w :=
        fun _ _ hd => hd.ext (Own.Proof.Ext.alloc .rc H { ctor, fields })
      have pre₂ := pre₁.transport hpresDen (fun v hv => hv.alloc _) hreach
        (fun _ _ _ _ _ _ hac => Own.Plain.asCtor_alloc hac) hprivLoc
      have hbal' : Balance allocated.2 external ((allocated.1 :: owned₁) ++ slotVals) := by
        have hba := Own.Rc.balance_alloc (b := { ctor, fields })
          (Own.Rc.balance_hold.mp (refsAll.balance before.owned.counts))
        have hr' := Own.Plain.balance_resume hba
        refine Own.Plain.SameRefs.balance ?_ hr'
        intro l; dsimp only [allocated]; simp only [List.cons_append, refsIn_append, refsIn]; omega
      have hfresh0 := before.owned.counts H.size
      rw [Own.Rc.dynCount_fresh, refsIn_append] at hfresh0
      have hcell' : allocated.2.cell? H.size = some (.live 1 .dyn { ctor, fields }) := by
        simpa [allocated, Own.AllocPol.mode] using Own.Proof.alloc_cell .rc H { ctor, fields }
      have hedge' : Own.Rc.edgeCount allocated.2 H.size = 0 := by
        dsimp only [allocated]
        rw [Own.Rc.edgeCount_alloc]
        show Own.Rc.edgeCount H H.size + refsIn H.size fields = 0
        have hfe : Own.Rc.edgeCount H H.size = 0 := by omega
        have hfr : refsIn H.size fields = 0 := by
          have := refsAll H.size; simp only [refsIn_append] at this; omega
        omega
      have hown0 : refsIn H.size (owned₁ ++ slotVals) = 0 := by
        have := refsAll H.size; simp only [refsIn_append] at this ⊢; omega
      have hdenNew : Own.Proof.Den allocated.2 allocated.1 (.ctor ctor logical) :=
        Own.Proof.den_alloc .rc H ctor den (Own.natCell?_of_ctor_ne (Own.ne_natInfo_of_nscalar hnsc))
      have huniqNew : Own.Plain.UniqVal F.ctors allocated.2 external ((allocated.1 :: owned₁) ++ slotVals) allocated.1 := by
        rw [Own.Proof.alloc_fst]
        exact ⟨{ ctor, fields }, hcell', by omega, hedge', by simp [refsIn, hown0]⟩
      have hnoPrivNew : ∀ l, pre₂.localPriv l → allocated.1 ≠ .loc l := fun l hl hEq => by
        rw [Own.Proof.alloc_fst] at hEq; cases hEq
        have := (pre₁.localPriv_facts hl).1; omega
      have state : Own.Plain.OwnedState (Own.Plain.signatures F) allocated.2 external (live ++ [x])
          (Γ₁.addUniqOwn x) (sourceEnv.insert x (.ctor ctor logical))
          (ownedEnv.insert x allocated.1) (allocated.1 :: owned₁) lex Δ sourceJoins ownedJoins
          borrows uniqs retUniq F.ctors F.known priv rslots slotVals :=
        pre₂.bindUniqOwned fresh hdenNew hbal' huniqNew hnoPrivNew
      have hfieldsOk : ∀ v ∈ fields, ArrValueCtorOk (arrNatTablesOf P pairs E) v :=
        before.frame.compatible.args hliveArgs frameArgs
      have hnotNat : Rt.Lower.isNatKey (arrNatTablesOf P pairs E) ctor.key = false := by
        simp [Rt.Lower.isNatKey, arrNatTablesOf_known, beq_false_of_ne hnz, beq_false_of_ne hns]
      have hbodyOk : ArrNatBodyCtorOk (arrNatTablesOf P pairs E) { ctor, fields } :=
        Or.inl ⟨Or.inl ⟨⟨hof, hnotNat, htag⟩, hflF⟩, hfieldsOk⟩
      have hreadyRoot : UnifiedAllocatorReady allocated.2 (placeAddr addresses H.size address) mem'
          (holdRoots external ((allocated.1 :: owned₁) ++ slotVals))
          context base bump' limit slots' lists' := by
        refine hready'.congr_external ?_
        funext l; dsimp only [allocated]; simp only [holdRoots, List.cons_append, refsIn_append, refsIn]; omega
      have hbodyOrd : Own.Rc.BodyOk H.size { ctor, fields } :=
        ⟨arity, positive, fun loc hmem => arr_evalArgs_bounded before.frame.bounded frameArgs (.loc loc) hmem⟩
      have heap' : ArrNatHeapState P pairs E allocated.2 (placeAddr addresses H.size address) mem'
          external ((allocated.1 :: owned₁) ++ slotVals) context base bump' limit regionBytes
          slots' lists' :=
        ⟨hreadyRoot, Own.Rc.heapOk_alloc heap.ordered hbodyOrd, heap.compatible.alloc hbodyOk,
          heap.extent⟩
      have activation : ArrNatActivation F P pairs E lp allocated.2
          (placeAddr addresses H.size address) external (live ++ [x]) (Γ₁.addUniqOwn x) Δ
          (sourceEnv.insert x (.ctor ctor logical)) (ownedEnv.insert x allocated.1)
          (allocated.1 :: owned₁) lex sourceJoins ownedJoins k
          (funcFirst bodies source.fn sourceFunction) function
          { source with rest := tail, env := source.env.insert x allocated.1 }
          { target with pos := target.pos + 1, env := target.env.insert x address, dsts := [] }
          borrows uniqs retUniq priv rslots slotVals :=
        ⟨state, typed, actualLayout, hframe', bodyScope, rfl,
          (codeHasNonNatPrim_bind before.onlyNatPrims).2, before.joinsOnlyNatPrims⟩
      have htrace : Sem.Star (Lir.semStep lp)
          { mem := memory, ctx := context, stack := target :: callers } 2
          { mem := mem', ctx := context,
            stack := { target with pos := target.pos + 1, env := target.env.insert x address, dsts := [] } :: callers } :=
        (Sem.Star.single (Lir.semStep_next.mpr hcall1)).trans hwrapStar
      have hhist : HeapHistory H.size addresses allocated.2.size (placeAddr addresses H.size address) :=
        ⟨by rw [Own.Proof.alloc_size]; omega, fun l hl => by simp [placeAddr, Nat.ne_of_lt hl]⟩
      exact ArrNatResultAt.prefix htrace hreach (hprivLoc.mono (fun _ h => Or.inl h)) hhist
        (by omega)
        (next allocated.2 (placeAddr addresses H.size address) external retUniq priv rslots slotVals
          (live ++ [x]) (Γ₁.addUniqOwn x) Δ (sourceEnv.insert x (.ctor ctor logical))
          (ownedEnv.insert x allocated.1) (allocated.1 :: owned₁) lex ownedJoins sourceFunction
          function { source with rest := tail, env := source.env.insert x allocated.1 }
          { target with pos := target.pos + 1, env := target.env.insert x address, dsts := [] }
          mem' context base bump' limit regionBytes slots' lists' callers sourceLookup activation
          heap')
    · exact ArrNatResultAt.of_fails
        (reaches_resource_fails (Sem.Reaches.star (Sem.Star.single (Lir.semStep_next.mpr hcall1)) hfail))
  · exact ArrNatResultAt.of_fails (by rw [arr_state_eq before.running]; exact failure)

end AllocStep

/-! ## Section 5: Obligation O9 — Projection Step (`arrNat_projection_result`) -/

private theorem nat_proj_asCtor_field_immUniq {ctors : List Lam.CtorInfo} {H : Own.Heap} {K : Lam.Known}
    {parent v : Own.RVal} {key : Key.CtorKey} {fields : List Own.RVal}
    (himm : Own.Plain.ImmVal parent) (hc : parent.asCtor K H = some (key, fields)) (hm : v ∈ fields) :
    Own.Plain.ImmUniq ctors v := by
  cases parent with
  | loc l => exact absurd rfl (himm l)
  | erased => simp [Own.RVal.asCtor] at hc
  | ctor0 c =>
    have he : c.key = key ∧ [] = fields := by simpa [Own.RVal.asCtor] using hc
    rw [← he.2] at hm; simp at hm
  | lit lit =>
    cases lit with
    | str _ => simp [Own.RVal.asCtor] at hc
    | nat n =>
      cases n with
      | zero =>
        cases hk : K.natZero <;> simp [Own.RVal.asCtor, hk] at hc
        obtain ⟨rfl, rfl⟩ := hc; simp at hm
      | succ n =>
        cases hk : K.natSucc <;> simp [Own.RVal.asCtor, hk] at hc
        obtain ⟨rfl, rfl⟩ := hc
        have : v = .lit (.nat n) := by simpa using hm
        subst this; exact ⟨(fun _ h => by cases h), trivial⟩

private theorem nat_proj_asCtor_field_noPriv {H : Own.Heap} {K : Lam.Known} {priv : Nat → Prop}
    (he : ∀ l, priv l → Own.Rc.edgeCount H l = 0) {parent v : Own.RVal} {key : Key.CtorKey}
    {fields : List Own.RVal} (hc : parent.asCtor K H = some (key, fields)) (hm : v ∈ fields) :
    ∀ l, priv l → v ≠ .loc l := by
  intro l hl hEq; subst hEq
  cases parent with
  | loc k =>
    cases hk : H.cell? k with
    | none => simp [Own.RVal.asCtor, hk] at hc
    | some cell =>
      cases cell with
      | dead => simp [Own.RVal.asCtor, hk] at hc
      | live rc m b =>
        rcases Own.Proof.asCtor_live_inv hk hc with ⟨n, -, hpeel⟩ | ⟨-, -, hbf⟩
        · obtain ⟨_, hv⟩ := Own.Proof.natPeel_fields hpeel _ hm
          cases hv
        rw [← hbf] at hm
        exact Own.Rc.fields_avoid (he l hl) hk hm
  | lit lit =>
    cases lit with
    | str _ => simp [Own.RVal.asCtor] at hc
    | nat n =>
      cases n with
      | zero =>
        cases hk : K.natZero <;> simp [Own.RVal.asCtor, hk] at hc
        obtain ⟨rfl, rfl⟩ := hc; simp at hm
      | succ n =>
        cases hk : K.natSucc <;> simp [Own.RVal.asCtor, hk] at hc
        obtain ⟨rfl, rfl⟩ := hc; simp at hm
  | ctor0 c =>
    have hbf : [] = fields := (Prod.mk.inj (Option.some.inj (by simpa [Own.RVal.asCtor] using hc))).2
    rw [← hbf] at hm; simp at hm
  | erased => simp [Own.RVal.asCtor] at hc

section ProjStep
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {pairs : List (Nat × Cfg.Fun)} {E : NatLower.Entries} {lp : Lir.Program}
  {clock : Nat} {sourceJoins : List Fir.JEntry}
  {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}

theorem arrNat_projection_result
    (admission : ArrNatCodeAdmission F bodies P pairs E lp borrows uniqs)
    {x : Fir.Var} (y : Fir.Var) (key : Key.CtorKey) (i : Nat) {k : Own.Plain.Code}
    (next : ArrNatPhysicalCode F P pairs E lp clock sourceJoins k borrows bodies uniqs) :
    ArrNatPhysicalCode F P pairs E lp clock sourceJoins (.bind x (.proj y key i) k)
      borrows bodies uniqs := by
  intro H addresses external retUniq priv rslots slotVals live Γ Δ sourceEnv ownedEnv roots lex
    ownedJoins sourceFunction function source target memory context base bump limit regionBytes
    slots lists callers sourceLookup before heap
  show ArrNatResultAt _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (Fir.eval F clock sourceEnv sourceJoins (.bind x (.proj y key i) (Own.Plain.eraseCode k)))
    F.ctors retUniq priv
  rw [Fir.eval_bind_proj]
  rcases Own.Plain.fir_rhs_pure F sourceEnv (.proj y key i) with stuck | ⟨logical, evaluation⟩
  · rw [stuck]; trivial
  · rw [evaluation, Sem.Result.bind_ok]
    have scope : x ∉ live ∧ y ∈ live ∧
        Own.Plain.scopeOk (Own.Plain.signatures F) (live ++ [x])
          (Own.Plain.stackArities sourceJoins) (Own.Plain.eraseCode k) = true := by
      simpa [Own.Plain.eraseCode, Own.Plain.scopeOk, Own.Plain.rhsIn, Bool.and_eq_true,
        and_assoc] using before.scope
    obtain ⟨fresh, hyLive, bodyScope⟩ := scope
    have hyx : y ≠ x := fun h => fresh (h ▸ hyLive)
    obtain ⟨Γ', hbind, typed⟩ := Own.Plain.checkCode_bind before.typed
    obtain ⟨u, hneed, hΓ⟩ := Own.Plain.except_bind_ok hbind
    have hΓ := Own.Plain.except_pure_ok hΓ
    subst hΓ
    have available : Γ.avail y = true := Own.Plain.Ctx.need_avail hneed
    obtain ⟨vy, wy, hvy, hwy, hdy⟩ := before.owned.den y available
    have evF := evaluation
    simp only [Fir.evalRhs, hwy] at evF
    cases hcw : wy.asCtor F.known with
    | none => rw [hcw] at evF; cases evF
    | some p =>
      obtain ⟨key', ffields⟩ := p
      rw [hcw] at evF
      by_cases hk : key' = key
      · subst hk
        simp only [↓reduceIte] at evF
        have hi : ffields[i]? = some logical := Own.Plain.Result.ofOption_ok evF
        obtain ⟨vs, hview, hfields⟩ := (Own.Plain.Values.asCtor_den F.known hdy).1 key' ffields hcw
        obtain ⟨value, hget, den⟩ := hfields.get' hi
        have hm : value ∈ vs := List.mem_of_getElem? hget
        have sourceEffect : Own.evalRhs .rc ({ ctors := F.ctors, known := F.known } : Own.Tables)
            ownedEnv H (.proj y key' i) = .ok (value, H) := by
          simp [Own.evalRhs, hvy, hview, hget, Sem.Result.ofOption, Sem.Result.map]
        have fullEffect : Own.evalRhs .rc P.base.tables source.env H (.proj y key' i) = .ok (value, H) := by
          rw [generate_tables (checkProgram_parts (checkScopedProgram_parts admission.scopedProgram).1).2]
          exact Cfg.Proof.evalRhs_sub_ok before.lexical.1 sourceEffect
        obtain ⟨tail, head, continuation⟩ := before.layout.bind_continuation
        have real := checked_bind_real admission.scopedProgram before.layout sourceLookup (by rfl) (by rfl)
        have hxlive : x ∈ live ++ [x] := List.mem_append_right _ (List.mem_singleton_self _)
        have hylive' : y ∈ live ++ [x] := List.mem_append_left _ hyLive
        have hvy' : (ownedEnv.insert x value).get? y = some vy := by
          rw [Src.NatMap.get?_insert_ne _ _ hyx]; exact hvy
        have hvx' : (ownedEnv.insert x value).get? x = some value := Src.NatMap.get?_insert_self ..
        let Γnext : Ctx :=
          (if Γ.isImm y then Γ.setImmUniq x else if Γ.isPbrw y then Γ.setPbrw x else Γ.setBorrow x).setProj x y key' i
        have state : Own.Plain.OwnedState (Own.Plain.signatures F) H external (live ++ [x]) Γnext
            (sourceEnv.insert x logical) (ownedEnv.insert x value) roots lex Δ sourceJoins ownedJoins
            borrows uniqs retUniq F.ctors F.known priv rslots slotVals := by
          dsimp only [Γnext]
          cases immediateY : Γ.isImm y with
          | true =>
            simp only [↓reduceIte]
            obtain ⟨parent, parentLookup, parentImmediate⟩ := before.owned.immOk y immediateY
            have : parent = vy := Option.some.inj (parentLookup.symm.trans hvy); subst this
            exact (before.owned.pre.bindImmUniq fresh den
              (nat_proj_asCtor_field_immUniq parentImmediate hview hm) before.owned.counts).setProj
              hxlive hylive' hvy' hview hget hvx'
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases pbrwY : Γ.isPbrw y with
            | true =>
              simp only [↓reduceIte]
              obtain ⟨parent, parentLookup, hreach⟩ := before.owned.pbrwOk y pbrwY
              have : parent = vy := Option.some.inj (parentLookup.symm.trans hvy); subst this
              exact (before.owned.pre.bindPbrw fresh den (hreach.asCtor_field hview hm)
                before.owned.counts (nat_proj_asCtor_field_noPriv before.owned.privNoEdge hview hm)).setProj
                hxlive hylive' hvy' hview hget hvx'
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact (before.owned.pre.bindBorrow fresh den (Own.Plain.BorrowVal.asCtor_field hview hm)
                before.owned.counts).setProj hxlive hylive' hvy' hview hget hvx'
        obtain ⟨actual, rest, hcons, hrestOk, pos⟩ := before.frame.cursor.next head
        dsimp only [Own.immRhs] at hcons
        rw [arrConsume_proj] at hcons; cases hcons
        have hnoSucc : (arrNatTablesOf P pairs E).known.natSucc ≠ some key' := by
          obtain ⟨fd', block, _, _, _, _, _, _, hfd', hblk', _, _, _, _, _, _, _, _, _, ⟨pre, hbody⟩, _⟩ := pos
          have hrange : source.fn < (consumed P pairs).size :=
            arrConsumeAll_lookup_lt admission.consuming before.frame.lookup
          have hmem : Cfg.Instr.bind x (.proj y key' i) ∈ block.body := by
            rw [← hbody]; simp
          exact noSuccProj_block admission.noSuccProj hrange hfd' hblk' hmem
        obtain ⟨after, running, trace, cursor', words', bounded', compat', _⟩ :=
          arrNat_projection_step (P := consumed P pairs)
            (source := { source with rest := .bind x (.proj y key' i) :: rest })
            rfl rfl admission.noArrCtor before.frame.lookup pos
            heap.ready heap.ordered heap.compatible before.frame.words before.frame.bounded
            before.frame.compatible rfl hnoSucc real fullEffect before.running callers
        have frame' : ArrNatFrameState P pairs E lp addresses H.size
            (funcFirst bodies source.fn sourceFunction) function
            { source with rest := tail, env := source.env.insert x value } after :=
          ⟨before.frame.lookup, ⟨rest, hrestOk, cursor'⟩, words', bounded', compat'⟩
        have activation : ArrNatActivation F P pairs E lp H addresses external (live ++ [x]) Γnext Δ
            (sourceEnv.insert x logical) (ownedEnv.insert x value) roots lex sourceJoins ownedJoins k
            (funcFirst bodies source.fn sourceFunction) function
            { source with rest := tail, env := source.env.insert x value } after
            borrows uniqs retUniq priv rslots slotVals :=
          ⟨state, typed, continuation value, frame', bodyScope, running,
            (codeHasNonNatPrim_bind before.onlyNatPrims).2, before.joinsOnlyNatPrims⟩
        exact ArrNatResultAt.prefix trace (Own.Plain.ReachablePreserved.refl H external)
          (Own.Plain.PrivPreserved.refl before.owned.privNoEdge)
          (HeapHistory.refl _ _) (by omega)
          (next H addresses external retUniq priv rslots slotVals (live ++ [x]) Γnext Δ
            (sourceEnv.insert x logical) (ownedEnv.insert x value) roots lex ownedJoins
            sourceFunction function { source with rest := tail, env := source.env.insert x value }
            after memory context base bump limit regionBytes slots lists callers sourceLookup
            activation heap)
      · simp [hk] at evF

end ProjStep

/-! ## Section 6: Obligations O6, O8, O10 — All 16 Arbitrary-Precision `Nat` Primitives -/

section NatPrimStep
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {pairs : List (Nat × Cfg.Fun)} {E : NatLower.Entries} {lp : Lir.Program}
  {clock : Nat} {sourceJoins : List Fir.JEntry}
  {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}

private theorem natArgsIn_of_den {H : Own.Heap} :
    ∀ {vs : List RVal} {ws : List Fir.Val} {ns : List Nat},
      Sem.Forall2 (Own.Proof.Den H) vs ws →
      Fir.natArgs ws = some ns →
      Own.Plain.natArgsIn H vs = some ns
  | [], [], ns, .nil, h => by simp [Fir.natArgs] at h; subst h; rfl
  | v :: vs, w :: ws, ns, .cons hd hrest, h => by
    unfold Fir.natArgs at h
    cases w with
    | lit l =>
      cases l with
      | str _ => simp at h
      | nat n =>
        cases hns : Fir.natArgs ws with
        | none => simp [hns] at h
        | some ns' =>
          simp only [hns, Option.map_some, Option.some.injEq] at h
          subst ns
          have hvn : v.natIn H = some n := (Own.Proof.natIn_den hd).trans rfl
          have hih := natArgsIn_of_den hrest hns
          simp [Own.Plain.natArgsIn, hvn, hih]
    | ctor _ _ | erased => simp at h

/-- **Obligation O6 + O8 + O10**: executes `.bind x (.prim op args) k` for ANY of the 16
arbitrary-precision `Nat` primitives (`natAdd`..`natBlt`), transporting `ArrNatActivation` and
`ArrNatHeapState` across `SlowHeapStep` via `arrNat_prim_cursor_step` and
`ownedState_slowHeapStep`. -/
theorem arrNat_prim_result
    (admission : ArrNatCodeAdmission F bodies P pairs E lp borrows uniqs)
    {x : Fir.Var} (op : Lam.Prim) (args : List Fir.Arg) {k : Own.Plain.Code}
    (next : ArrNatPhysicalCode F P pairs E lp clock sourceJoins k borrows bodies uniqs) :
    ArrNatPhysicalCode F P pairs E lp clock sourceJoins (.bind x (.prim op args) k)
      borrows bodies uniqs := by
  intro H addresses external retUniq priv rslots slotVals live Γ Δ sourceEnv ownedEnv roots lex
    ownedJoins sourceFunction function source target memory context base bump limit regionBytes
    slots lists callers sourceLookup before heap
  show ArrNatResultAt _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (Fir.eval F clock sourceEnv sourceJoins (.bind x (.prim op args) (Own.Plain.eraseCode k)))
    F.ctors retUniq priv
  rw [Fir.eval_bind_prim]
  obtain ⟨hrhsNP, hkNP⟩ := codeHasNonNatPrim_bind before.onlyNatPrims
  obtain ⟨hpa, hpw⟩ := rhsHasNonNatPrim_prim_isNat hrhsNP
  rcases Own.Plain.fir_rhs_pure F sourceEnv (.prim op args) hpa with stuck | ⟨logical, evaluation⟩
  · rw [stuck]; trivial
  · rw [evaluation, Sem.Result.bind_ok]
    have scope : x ∉ live ∧ Own.Plain.scopeOk (Own.Plain.signatures F) (live ++ [x])
        (Own.Plain.stackArities sourceJoins) (Own.Plain.eraseCode k) = true := by
      have h := before.scope
      simp only [Own.Plain.eraseCode, Own.Plain.scopeOk, Bool.and_eq_true, and_assoc] at h
      exact ⟨by simpa using h.1, h.2.2⟩
    obtain ⟨fresh, bodyScope⟩ := scope
    have hpins := Own.Plain.checkBoolPins_sound
      (checkScopedProgram_ownedParts admission.scopedProgram).2.1
    obtain ⟨Γ', hbs, typed⟩ := Own.Plain.checkCode_bindStep before.typed
    have hprim := Own.Plain.bindStep_prim_scalar hpa hbs
    obtain ⟨_, hneed, _, _, _⟩ := Own.Plain.primStep_ok hprim
    have havail := Own.Plain.Ctx.needArgs_avail hneed
    obtain ⟨vs, ws, ownArgs, sourceArgs, denArgs⟩ :=
      Own.Plain.needArgs_sem before.owned.den havail
    have hprimRes : Fir.primResult F op ws = .ok logical := by
      simpa only [Fir.evalRhs, sourceArgs] using evaluation
    -- Unpack `Fir.natArgs ws = some ns` and `op.sem ns = some r`
    have hsemEx : ∃ ns r, Fir.natArgs ws = some ns ∧ op.sem ns = some r := by
      unfold Fir.primResult at hprimRes
      rw [Fir.arrResult_of_not_arr hpa] at hprimRes
      cases hna : Fir.natArgs ws with
      | none => simp [hna] at hprimRes
      | some ns0 =>
        cases hs : op.sem ns0 with
        | none => simp [hna, hs] at hprimRes
        | some r0 => exact ⟨ns0, r0, rfl, hs⟩
    obtain ⟨ns, r, hnatsW, hsem⟩ := hsemEx
    have hnatsO : Own.Plain.natArgsIn H vs = some ns := natArgsIn_of_den denArgs hnatsW
    have frameArgs : Own.evalArgs source.env args = some vs :=
      Cfg.Proof.evalArgs_sub before.lexical.1 ownArgs
    obtain ⟨tail, head, continuation⟩ := before.layout.bind_continuation
    obtain ⟨supply, real⟩ := arrChecked_binding_bounds admission.scopedProgram admission.consuming
      sourceLookup before.frame.lookup before.layout trivial
    obtain ⟨actual, rest, hcons, hrestOk, pos⟩ := before.frame.cursor.next head
    dsimp only [Own.immRhs] at hcons
    rw [arrConsume_prim_nonArr P (layoutOf P) x (fun a heq => by subst heq; cases hpa)] at hcons
    cases hcons
    obtain ⟨s, hentry⟩ := nat_entryOf_of_onlyNat E hpa hpw
    have htables := generate_tables (checkProgram_parts (checkScopedProgram_parts admission.scopedProgram).1).2
    have hctors : (arrNatTablesOf P pairs E).ctors = F.ctors := by
      have := congrArg Own.Tables.ctors htables; simpa [Cfg.Program.tables] using this
    have hknown : (arrNatTablesOf P pairs E).known = F.known := by
      have := congrArg Own.Tables.known htables; simpa [Cfg.Program.tables] using this
    have hbok : BoolValOk (arrNatTablesOf P pairs E) (boolValOf (arrNatTablesOf P pairs E)) :=
      boolValOf_ok hctors hknown (arrNatTablesOf_boolsOk P pairs E) hpins
    rcases arrNat_prim_cursor_step
        (source := { source with rest := .bind x (.fir (.prim op args)) :: rest })
        (arrNatTablesOf_natSlow P pairs E)
        admission.programOk.natPowProc admission.programOk.natGcdProc hbok
        admission.programOk.slowEntries before.frame.lookup pos heap.ordered heap.ready
        heap.compatible before.frame.words before.frame.bounded before.frame.compatible
        supply hentry rfl real frameArgs hnatsO hsem before.running callers with stepped | failed
    · obtain ⟨charge, after, H', addresses', mem', bump', slots', lists', v,
        running, trace, hstep, hHok', hres, hhist, hready', hcompat', cursor',
        words', bounded', compat'⟩ := stepped
      obtain ⟨owned', state', hholdEq, hreach, hpriv⟩ :=
        ownedState_slowHeapStep hctors hknown hpins hbok before.owned fresh hpa hpw hprim
          sourceArgs hnatsW hsem evaluation hstep hres
      have frame' : ArrNatFrameState P pairs E lp addresses' H'.size
          (funcFirst bodies source.fn sourceFunction) function
          { source with rest := tail, env := source.env.insert x v } after :=
        ⟨before.frame.lookup, ⟨rest, hrestOk, cursor'⟩, words', bounded', compat'⟩
      have activation : ArrNatActivation F P pairs E lp H' addresses' external (live ++ [x]) Γ' Δ
          (sourceEnv.insert x logical) (ownedEnv.insert x v) owned' lex sourceJoins ownedJoins k
          (funcFirst bodies source.fn sourceFunction) function
          { source with rest := tail, env := source.env.insert x v } after
          borrows uniqs retUniq priv rslots slotVals :=
        ⟨state', typed, continuation v, frame', bodyScope, running, hkNP, before.joinsOnlyNatPrims⟩
      have heap' : ArrNatHeapState P pairs E H' addresses' mem' external (owned' ++ slotVals)
          context base bump' limit regionBytes slots' lists' :=
        ⟨by rw [hholdEq]; exact hready', hHok', hcompat', heap.extent⟩
      exact ArrNatResultAt.prefix trace hreach hpriv hhist (by omega)
        (next H' addresses' external retUniq priv rslots slotVals (live ++ [x]) Γ' Δ
          (sourceEnv.insert x logical) (ownedEnv.insert x v) owned' lex ownedJoins
          sourceFunction function { source with rest := tail, env := source.env.insert x v }
          after mem' context base bump' limit regionBytes slots' lists' callers sourceLookup
          activation heap')
    · exact ArrNatResultAt.of_fails failed

end NatPrimStep

end IxCC.Cfg.Rc.Proof.Array

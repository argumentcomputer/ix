import IxCC.Cfg.Rc.Proof.Array.CellsPrimTagged
import IxCC.Cfg.Rc.Proof.Array.CellsHeapRel

/-! # Tagged operands of a `Nat` primitive (`IxCC.Cfg.Rc.Proof.Array.Cells`)

`Rt.NatCells.toTagged` and `coerceArgs` at tagged positions, for operands that need no static
cell: a tagged register is read as it is, a raw register is retagged (at 64 bits through
`checked64`, whose overflow edge a value below `2^63` never takes), and a literal below `2^63` is
its immediate. Each coerced operand is a slow-edge argument of its value (`SlowArg`) at clock 0,
and every register below the starting `fresh` keeps its word.

`slowArg_natRep` gives the word of a natural operand on a `SlowHeap` state. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Rt IxCC.Rt.Proof
open IxCC.Cfg.Rc.Proof.Physical.Bridge IxCC.Cfg.Rc.Proof.Physical.Bridge.RawW
open IxCC.Rt.Rc.Procs (AddressMap valueWord Slot)
open IxCC.Lir (Word VReg)
open IxCC.X86 (Memory)
open IxCC.Rt.Lower
open IxCC.Src (NatMap)

theorem mono_toTagged_cells (f : Fir.FunId) (R : Rt.NatCells.CellTables) (a : Fir.Arg) :
    Mono (Rt.NatCells.toTagged f R a) := by
  cases a with
  | lit l =>
    cases l with
    | nat n =>
      simp only [Rt.NatCells.toTagged, Rt.NatCells.natLitCells]
      split
      · exact Mono.pure' _
      · exact Mono.bind' Mono.freshReg' fun _ =>
          Mono.bind' (Mono.forM' (fun s => Mono.emit' s) _) fun _ => Mono.pure' _
      · exact Mono.pure' _
    | str _ => simp only [Rt.NatCells.toTagged]; exact mono_toTagged f R.toRawTables _
  | var y => simp only [Rt.NatCells.toTagged]; exact mono_toTagged f R.toRawTables _
  | erased => simp only [Rt.NatCells.toTagged]; exact mono_toTagged f R.toRawTables _

theorem mono_coerceArgs_cells (f : Fir.FunId) (R : Rt.NatCells.CellTables) :
    ∀ (ws : List (Option Src.Width)) (as : List Fir.Arg), Mono (Rt.NatCells.coerceArgs f R ws as)
  | _, [] => Mono.pure' _
  | ws, a :: as => by
    simp only [Rt.NatCells.coerceArgs]
    refine Mono.bind' ?_ fun o => ?_
    · cases ws.headD none with
      | none => exact mono_toTagged_cells f R a
      | some _ => exact mono_toRaw_cells f R a
    · cases o with
      | none => exact Mono.pure' _
      | some la =>
        exact Mono.bind' (mono_coerceArgs_cells f R ws.tail as) fun o' => by
          cases o' with
          | none => exact Mono.pure' _
          | some _ => exact Mono.pure' _

/-- `CellWords` reads only the registers below its bound. -/
theorem CellWords.agree {addresses : AddressMap} {S : StaticSet} {D : Nat → Prop} {bound : Nat}
    {source : Own.Env} {target target' : Lir.Env}
    (h : CellWords addresses S D bound source target)
    (hag : ∀ y, y < bound → target'[y]? = target[y]?) :
    CellWords addresses S D bound source target' where
  dom := h.dom
  word := fun hx hD =>
    let ⟨w, hw, ht⟩ := h.word hx hD
    ⟨w, hw, (hag _ (h.dom hx)).trans ht⟩

/-- **One operand coerced to a tagged word**, when it needs no static cell. -/
theorem toTaggedCells_star {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {R : Rt.NatCells.CellTables} {st st' : St} {a : Fir.Arg} {la : Lir.Arg}
    (hrun : (Rt.NatCells.toTagged f R a).run st = .ok (some la, st'))
    (hC : Ext C st') (hl : Labels st) (ho : Open st) {bound : Nat} (hsup : bound ≤ st.fresh)
    {addresses : AddressMap} {S : StaticSet} {Fp : Nat → Prop} {ρ : Own.Env} {ρl : Lir.Env}
    {mem : Memory} {rest : List Lir.Frame} {H : Own.Heap true} {v : Own.RVal} {n : Nat}
    (words : CellWords addresses S (OmitW (R.varWidth f) Fp) bound ρ ρl)
    (raws : RawWordsW (R.varWidth f) ρ ρl) (hlive : LiveArg Fp a)
    (heval : Own.evalArg ρ a = some v) (hn : v.natIn H = some n)
    (hsmall : ∀ k, a = .lit (.nat k) → k < 2 ^ 63)
    (h64 : ∀ y, a = .var y → R.varWidth f y = some .w64 → n < 2 ^ 63) :
    ∃ ρl', Sem.Star (Lir.semStep lp)
        (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) 0
        (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      (∀ y, y < st.fresh → ρl'[y]? = ρl[y]?) ∧ SlowArg ρl' addresses S la v ∧
      ArgReads st'.fresh la := by
  cases a with
  | var y =>
    change (LowerRaw.toTagged f R.toRawTables (.var y)).run st = .ok (some la, st') at hrun
    cases hw : R.varWidth f y with
    | none =>
      simp only [LowerRaw.toTagged] at hrun
      rw [show R.toRawTables.varWidth f y = R.varWidth f y from rfl, hw] at hrun
      simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq,
        Option.some.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      have hnotOm : ¬ OmitW (R.varWidth f) Fp y := by
        rintro (hf | hr)
        · exact hlive y rfl hf
        · simp [hw] at hr
      obtain ⟨w, hcw, hreg⟩ := words.word heval hnotOm
      refine ⟨ρl, .refl _, fun _ _ => rfl, ⟨w, hreg, hcw⟩, ?_⟩
      intro y' eq; cases eq; exact Nat.lt_of_lt_of_le (words.dom heval) hsup
    | some sw =>
      obtain ⟨word, hreg, hraw⟩ := raws.word heval hw
      obtain ⟨k, rfl, lt, rfl⟩ := hraw.lit
      simp only [Own.RVal.natIn, Option.some.injEq] at hn
      subst hn
      cases sw with
      | w64 =>
        simp only [LowerRaw.toTagged] at hrun
        rw [show R.toRawTables.varWidth f y = R.varWidth f y from rfl, hw] at hrun
        obtain ⟨t, st₁, hfr, hrest⟩ := run_bind hrun
        have hfr' : freshReg.run st = .ok (st.fresh, { st with fresh := st.fresh + 1 }) := rfl
        rw [hfr'] at hfr
        simp only [Except.ok.injEq, Prod.mk.injEq] at hfr
        obtain ⟨rfl, rfl⟩ := hfr
        obtain ⟨⟨⟩, st₂, hchk, hpure⟩ := run_bind hrest
        simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq,
          Option.some.injEq] at hpure
        obtain ⟨rfl, rfl⟩ := hpure
        have htoNat : (UInt64.ofNat k).toNat = k := toNat_ofNat_lt lt
        have hl₁ : Labels { st with fresh := st.fresh + 1 } := labels_acc [] _ hl
        have ho₁ : Open { st with fresh := st.fresh + 1 } := open_acc [] _ ho
        rcases checked64_star hF hH hchk hC hl₁ ho₁ (r := .v y) (ρl := ρl) (mem := mem)
            (rest := rest) hreg htoNat with ⟨ρl', w, hstar, hnat, hρt, hkeep⟩ | ⟨hge, _⟩
        · have hgrow := (Mono.checked64' st.fresh (.v y) hchk hl₁ ho₁).1.fresh
          refine ⟨ρl', hstar, fun z hz => hkeep z (Nat.ne_of_lt hz), ⟨w, hρt, .inl hnat⟩, ?_⟩
          intro z eq; cases eq
          exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hgrow
        · exact absurd (h64 y rfl hw) (Nat.not_lt.mpr hge)
      | w8 | w16 | w32 =>
        all_goals
          simp only [LowerRaw.toTagged] at hrun
          rw [show R.toRawTables.varWidth f y = R.varWidth f y from rfl, hw] at hrun
          have hstep : (do pure (some (← temp (retag (.v y)))) : M (Option Lir.Arg)).run st =
              .ok (some (.v st.fresh),
                { st with
                  fresh := st.fresh + 1
                  acc := Lir.Stmt.assign st.fresh (retag (.v y)) :: st.acc }) := rfl
          rw [hstep] at hrun
          simp only [Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at hrun
          obtain ⟨rfl, rfl⟩ := hrun
          have hretag := hraw.retag_add_lt64 (addresses := addresses) (by decide)
          have hexec : Lir.execList ρl mem ctx [.assign st.fresh (retag (.v y))] =
              some (ρl.insert st.fresh (UInt64.ofNat k + UInt64.ofNat k + 1), mem) := by
            simp [Lir.execList, Lir.Stmt.exec, retag_eval (r := .v y) hreg]
          have hstar := straight_star (rest := rest) (ss := [.assign st.fresh (retag (.v y))])
            (f' := st.fresh + 1) hF hH hC ho (by simp [Lir.Stmt.isCall]) hexec
          refine ⟨ρl.insert st.fresh (UInt64.ofNat k + UInt64.ofNat k + 1), hstar,
            fun z hz => Lir.env_insert_ne _ _ (Nat.ne_of_gt hz),
            ⟨_, Lir.env_insert_self .., .inl hretag.1⟩, ?_⟩
          intro z eq; cases eq; exact Nat.lt_succ_self _
  | lit l =>
    simp only [Own.evalArg, Option.some.injEq] at heval
    subst heval
    cases l with
    | nat k =>
      have hk := hsmall k rfl
      simp only [Rt.NatCells.toTagged, Rt.NatCells.natLitCells, natWord_of_lt hk, StateT.run,
        pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq,
        Option.some.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      exact ⟨ρl, .refl _, fun _ _ => rfl,
        ⟨⟨k, rfl⟩, .inl (by simp [valueWord, natWord_of_lt hk])⟩, ArgReads.imm _ _⟩
    | str s => simp [Own.RVal.natIn] at hn
  | erased =>
    simp only [Own.evalArg, Option.some.injEq] at heval
    subst heval
    simp [Own.RVal.natIn] at hn

/-- **Operands coerced to tagged words**, when none needs a static cell. -/
theorem coerceTagged_star {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {R : Rt.NatCells.CellTables} {bound : Nat}
    {addresses : AddressMap} {S : StaticSet} {Fp : Nat → Prop} {ρ : Own.Env}
    {mem : Memory} {rest : List Lir.Frame} {H : Own.Heap true} :
    ∀ {ws : List (Option Src.Width)} {as : List Fir.Arg} {las : List Lir.Arg}
      {vs : List Own.RVal} {ns : List Nat} {st st' : St} {ρl : Lir.Env},
      (∀ w ∈ ws, w = none) →
      (Rt.NatCells.coerceArgs f R ws as).run st = .ok (some las, st') →
      Ext C st' → Labels st → Open st → bound ≤ st.fresh →
      CellWords addresses S (OmitW (R.varWidth f) Fp) bound ρ ρl →
      RawWordsW (R.varWidth f) ρ ρl → (∀ a ∈ as, LiveArg Fp a) →
      Own.evalArgs ρ as = some vs → Own.Plain.natArgsIn H vs = some ns →
      (∀ k, .lit (.nat k) ∈ as → k < 2 ^ 63) →
      (∀ y u, .var y ∈ as → R.varWidth f y = some .w64 → ρ.get? y = some u →
        ∀ k, u.natIn H = some k → k < 2 ^ 63) →
      ∃ ρl', Sem.Star (Lir.semStep lp)
          (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) 0
          (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
        (∀ y, y < st.fresh → ρl'[y]? = ρl[y]?) ∧ ListRel (SlowArg ρl' addresses S) las vs ∧
        ∀ a ∈ las, ArgReads st'.fresh a
  | _, [], las, vs, ns, st, st', ρl, _, hrun, _, _, _, _, _, _, _, hvs, _, _, _ => by
    simp only [Rt.NatCells.coerceArgs, StateT.run, pure, StateT.pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    simp only [Own.evalArgs, Option.some.injEq] at hvs
    subst hvs
    exact ⟨ρl, .refl _, fun _ _ => rfl, .nil, fun _ h => by cases h⟩
  | ws, a :: as, las, vs, ns, st, st', ρl, hws, hrun, hC, hl, ho, hsup, words, raws, hlive, hvs,
    hns, hsmall, h64 => by
    simp only [Rt.NatCells.coerceArgs] at hrun
    obtain ⟨oa, s1, h1, h2⟩ := run_bind hrun
    cases oa with
    | none =>
      simp [StateT.run, pure, StateT.pure, Except.pure] at h2
    | some la =>
      obtain ⟨ob, s2, h3, h4⟩ := run_bind h2
      cases ob with
      | none => simp [StateT.run, pure, StateT.pure, Except.pure] at h4
      | some las' =>
        simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq,
          Option.some.injEq] at h4
        obtain ⟨rfl, rfl⟩ := h4
        have hhead : ws.headD none = none := by
          cases ws with
          | nil => rfl
          | cons w ws => exact hws w List.mem_cons_self
        rw [hhead] at h1
        change (Rt.NatCells.toTagged f R a).run st = .ok (some la, s1) at h1
        have hws' : ∀ w ∈ ws.tail, w = none := by
          cases ws with
          | nil => intro w h; cases h
          | cons w ws => exact fun w' h => hws w' (List.mem_cons_of_mem _ h)
        cases hva : Own.evalArg ρ a with
        | none => simp [Own.evalArgs, hva] at hvs
        | some v =>
          cases hvas : Own.evalArgs ρ as with
          | none => simp [Own.evalArgs, hva, hvas] at hvs
          | some vs' =>
            simp only [Own.evalArgs, hva, hvas, Option.some.injEq] at hvs
            subst hvs
            cases hn : v.natIn H with
            | none => simp [Own.Plain.natArgsIn, hn] at hns
            | some n =>
              cases hns' : Own.Plain.natArgsIn H vs' with
              | none => simp [Own.Plain.natArgsIn, hn, hns'] at hns
              | some ns' =>
                obtain ⟨hg1, hl1, ho1⟩ := mono_toTagged_cells f R a h1 hl ho
                obtain ⟨hg2, -, -⟩ := mono_coerceArgs_cells f R ws.tail as h3 hl1 ho1
                have hC1 : Ext C s1 := hg2.ext hC
                obtain ⟨ρ1, hstar1, hkeep1, hsa, hra⟩ := toTaggedCells_star hF hH h1 hC1 hl ho
                  hsup (rest := rest) words raws (hlive a List.mem_cons_self) hva hn
                  (fun k hk => hsmall k (hk ▸ List.mem_cons_self))
                  (fun y hy hw => by
                    subst hy
                    exact h64 y v List.mem_cons_self hw hva n hn)
                have hag1 : ∀ y, y < bound → ρ1[y]? = ρl[y]? :=
                  fun y hy => hkeep1 y (Nat.lt_of_lt_of_le hy hsup)
                obtain ⟨ρ2, hstar2, hkeep2, hrel, hrd⟩ := coerceTagged_star hF hH hws' h3 hC hl1
                  ho1 (Nat.le_trans hsup hg1.fresh) (words.agree hag1)
                  (raws.agree fun lookup _ => hag1 _ (words.dom lookup))
                  (fun b hb => hlive b (List.mem_cons_of_mem _ hb)) hvas hns'
                  (fun k hk => hsmall k (List.mem_cons_of_mem _ hk))
                  (fun y u hy => h64 y u (List.mem_cons_of_mem _ hy))
                refine ⟨ρ2, hstar1.trans hstar2, fun y hy => (hkeep2 y
                  (Nat.lt_of_lt_of_le hy hg1.fresh)).trans (hkeep1 y hy), ?_, ?_⟩
                · refine .cons ?_ hrel
                  cases la with
                  | v z =>
                    obtain ⟨w, hz, hcw⟩ := hsa
                    exact ⟨w, (hkeep2 z (hra z rfl)).trans hz, hcw⟩
                  | imm w => exact hsa
                · intro b hb
                  rcases List.mem_cons.mp hb with rfl | hb
                  · intro z hz
                    exact Nat.lt_of_lt_of_le (hra z hz) hg2.fresh
                  · exact hrd b hb

/-- **A natural operand's word on a `SlowHeap` state** is the word of its natural. -/
theorem slowArg_natRep {ok : Own.Body → Prop} {H : Own.Heap true} {addresses : AddressMap}
    {mem : Memory} {ext : Nat → Nat} {ctx base bump limit : Word} {regionBytes : Nat}
    {slots : List Slot} {lists : Nat → List Word} {S : StaticSet}
    (inv : SlowHeap ok H addresses mem ext ctx base bump limit regionBytes slots lists S)
    {ρl : Lir.Env} :
    ∀ {las : List Lir.Arg} {vs : List Own.RVal} {ns : List Nat},
      ListRel (SlowArg ρl addresses S) las vs → Own.Plain.natArgsIn H vs = some ns →
      RepArgs ρl mem las ns
  | [], [], ns, .nil, hns => by
    simp only [Own.Plain.natArgsIn, Option.some.injEq] at hns
    subst hns; exact .nil
  | la :: las, v :: vs, ns, .cons hsa hr, hns => by
    cases hn : v.natIn H with
    | none => simp [Own.Plain.natArgsIn, hn] at hns
    | some n =>
      cases hns' : Own.Plain.natArgsIn H vs with
      | none => simp [Own.Plain.natArgsIn, hn, hns'] at hns
      | some ns' =>
        simp only [Own.Plain.natArgsIn, hn, hns', Option.some.injEq] at hns
        subst hns
        have hword : ∀ w, CellWord addresses S v w → NatRep mem n w := by
          intro w hcw
          rcases hcw with hvw | ⟨k, rfl, hge, hs⟩
          · rcases Rt.Rc.Array.natIn_word inv.ready hvw hn with hsmall |
                ⟨l, refs, slot, cap, limbs, -, -, -, -, -, hwq, hleaf⟩
            · exact .inl hsmall
            · have hge := hleaf.ge
              unfold Own.natCellMin at hge
              exact .inr ⟨hge, limbs, hwq ▸ NatLeafCell.view hleaf⟩
          · simp only [Own.RVal.natIn, Option.some.injEq] at hn
            subst hn
            obtain ⟨limbs, hc⟩ := inv.statics w k hs
            unfold Own.natCellMin at hge
            exact .inr ⟨hge, limbs, hc.view⟩
        refine .cons ?_ (slowArg_natRep inv hr hns')
        cases la with
        | v z =>
          obtain ⟨w, hz, hcw⟩ := hsa
          exact ⟨w, by simp [Lir.Arg.eval, hz], hword w hcw⟩
        | imm w => exact ⟨w, rfl, hword w hsa.2⟩

end IxCC.Cfg.Rc.Proof.Array.Cells

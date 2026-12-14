import IxCC.Cfg.Rc.Proof.Array.CellsCtlSwitch
import IxCC.Cfg.Rc.Proof.Array.ControlSteps

/-! # The tagged dispatch of a switch at `Heap true` (`IxCC.Cfg.Rc.Proof.Array.Cells`)

`Lower.switch` lowers a switch on a tagged register: a `Nat` switch compares the word with the
immediate of `0`; any other switch tests the low bit, then field-less constructors' words or the
loaded tag of a cell. At `Heap true` a natural has three words (`CellWord`): its immediate, the
address of a counted leaf cell, or the address of a static leaf cell. Both cells' addresses are
even and their naturals are at least `natCellMin` (`natCell?_eq_some`, `StaticNatCell.ge`), so
the comparison with the immediate of `0` fails and the successor edge is taken, which is the edge
`Cfg` selects for a nonzero natural.

`cells_switch_dispatch` is the premise `dispatch` of `CellsCursor.switch_step`;
`CellsCursor.switch_step_cells` is that step with it discharged. The switch check (`switchOk`,
`pinsApart`) leaves no default and makes all keys `Nat` keys exactly when the selected one is, so
a natural never reaches the tag tests. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC.Rt IxCC.Rt.Proof IxCC.Rt.Lower IxCC.Rt.Rc IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array
open IxCC.Lir (Word)
open IxCC.Src (NatMap)

private theorem dispatch_ne_one_of_even {w : Word} (h : w &&& 1 = 0) : w ≠ 1 := by
  rintro rfl
  exact absurd h (by decide)

private theorem dispatch_asCtor_natLit (K : Lam.Known) (H : Own.Heap true) (n : Nat) :
    (Own.RVal.lit (.nat n)).asCtor K H = Own.natPeel K n := by
  cases n <;> rfl

/-- A switch on a natural: the word is the immediate of `0` exactly for the zero key. -/
private theorem dispatch_natural {T : Rt.Lower.Tables} {f : Fir.FunId} {lp : Lir.Program}
    {fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {src x : Nat} {alts : List (Key.CtorKey × Cfg.Edge)} {d : Option Cfg.Edge} {st st' : St}
    (hrun : (Lower.switch f T src x alts d).run st = .ok ((), st')) (hl : Labels st)
    (ho : Open st) (hC : Ext C st') {mem : X86.Memory} {ctx : Word} {rest : List Lir.Frame}
    {ρl : Lir.Env} {w : Word} (hx : ρl[x]? = some w) {c : Key.CtorKey}
    (hkey : (T.known.natZero = some c ∧ w = 1) ∨
      (T.known.natZero ≠ some c ∧ T.known.natSucc = some c ∧ w ≠ 1))
    (hdNone : d = none) {e : Cfg.Edge} (hsel : Cfg.selectEdge c alts d = some e) :
    ∃ pe le, EdgeOk C f T e pe ∧ e.back = decide (e.target ≤ src) ∧
      resolveEdge f off starts pe = .ok le ∧
      ReachesEdge lp fn F mem ctx rest (off + st.cur)
        (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) le ρl := by
  unfold Lower.switch at hrun
  obtain ⟨es, st₁, h₁, h₂⟩ := run_bind hrun
  obtain ⟨dd, st₂, h₃, h₄⟩ := run_bind h₂
  obtain ⟨hg₁, hl₁, hc₁, ha₁, -, -, ho₁, hrel₁⟩ := alts_run (mapM_run h₁) hl
  obtain ⟨hg₂, hl₂, hc₂, ha₂, -, -, ho₂, hdd⟩ := dflt_run h₃ hl₁
  have ho₂' := ho₂ (ho₁ ho)
  have hcur : st₂.cur = st.cur := hc₂.trans hc₁
  have hacc : st₂.acc = st.acc := ha₂.trans ha₁
  rw [← hcur, ← hacc]
  have hR : ∀ p q, AltIn C f T src alts es p q →
      EdgeOk C f T p.2 q.2 ∧ p.2.back = decide (p.2.target ≤ src) :=
    fun p q h => ⟨h.1.2.1, h.1.2.2⟩
  have hkeyNat : keyKind T c = some .zero ∨ keyKind T c = some .succ := by
    rcases hkey with ⟨h0, -⟩ | ⟨h0, h1, -⟩
    · exact .inl (keyKind_of_zero h0)
    · exact .inr (keyKind_succ_of h0 h1)
  dsimp only at h₄
  split at h₄
  · obtain ⟨-, h₆⟩ : ((es.filter (·.1.isNat)).length == es.length) = true ∧
        (natSwitch x es dd).run st₂ = .ok ((), st') := by
      split at h₄
      · exact ⟨by assumption, h₄⟩
      · exfalso
        obtain ⟨_, s, h₅, -⟩ := run_bind h₄
        exact throw_not_ok _ _ (by rw [h₅]; rfl)
    obtain ⟨t, rfl⟩ := natSwitch_grows h₆
    have hgF : Grows st₁ (closeSt st₂ t) := hg₂.trans (grows_close ho₂' t)
    have hrelM : ListRel (AltIn C f T src alts es) alts es := ListRel.with_mem (hrel₁ hgF hC)
    have hddF := hdd (grows_close ho₂' t) hC
    rcases hkey with ⟨hc, hw1⟩ | ⟨h0, hc, hw1⟩
    · have hlink := link_find (P := isZero) (c := c) (R := AltIn C f T src alts es)
        (fun p q hpq => by
          obtain ⟨k, e'⟩ := q
          have hk : keyKind T p.1 = some k := hpq.1.1
          constructor
          · intro hz
            cases k <;> simp [isZero] at hz
            exact Option.some.inj ((keyKind_zero.1 hk).symm.trans hc)
          · intro hpc
            rw [hpc, keyKind_of_zero hc] at hk
            cases hk
            rfl) hrelM
      obtain ⟨pe, hpick, hok, hb⟩ := pick_nat hR hlink hddF hsel (other := succEdge es)
      obtain ⟨le, hle, hr⟩ := natSwitch_reaches (mem := mem) (ctx := ctx) (rest := rest) hF hH h₆
        (Grows.refl _) hC hx (pe := pe) (by simp only [natPick, hw1, ↓reduceIte]; exact hpick)
      exact ⟨pe, le, hok, hb, hle, hr⟩
    · have hlink := link_find (P := isSucc) (c := c) (R := AltIn C f T src alts es)
        (fun p q hpq => by
          obtain ⟨k, e'⟩ := q
          have hk : keyKind T p.1 = some k := hpq.1.1
          constructor
          · intro hs
            cases k <;> simp [isSucc] at hs
            exact Option.some.inj ((keyKind_succ hk).2.symm.trans hc)
          · intro hpc
            rw [hpc, keyKind_succ_of h0 hc] at hk
            cases hk
            rfl) hrelM
      obtain ⟨pe, hpick, hok, hb⟩ := pick_nat hR hlink hddF hsel (other := zeroEdge es)
      obtain ⟨le, hle, hr⟩ := natSwitch_reaches (mem := mem) (ctx := ctx) (rest := rest) hF hH h₆
        (Grows.refl _) hC hx (pe := pe) (by simp only [natPick, hw1, ↓reduceIte]; exact hpick)
      exact ⟨pe, le, hok, hb, hle, hr⟩
  · rename_i hnats
    exfalso
    subst hdNone
    obtain ⟨p, hp, hpc⟩ := selectEdge_key hsel
    have hgF : Grows st₁ st' := hg₂.trans (tagSwitch_grows h₄ hl₂ ho₂')
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hp
    obtain ⟨⟨k, e'⟩, hq, hpq⟩ := (hrel₁ hgF hC).get hi
    apply hnats
    simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff]
    refine List.ne_nil_of_mem (List.mem_filter.2 ⟨List.mem_of_getElem? hq, ?_⟩)
    have hk : keyKind T p.1 = some k := hpq.1
    rw [hpc] at hk
    rcases hkeyNat with h | h <;> rw [h] at hk <;> cases hk <;> rfl

/-- A switch on a field-less constructor: an odd word, tested against the alternatives' words. -/
private theorem dispatch_odd {T : Rt.Lower.Tables} {f : Fir.FunId} {lp : Lir.Program}
    {fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {src x : Nat} {alts : List (Key.CtorKey × Cfg.Edge)} {d : Option Cfg.Edge} {st st' : St}
    (hrun : (Lower.switch f T src x alts d).run st = .ok ((), st')) (hl : Labels st)
    (ho : Open st) (hC : Ext C st') {mem : X86.Memory} {ctx : Word} {rest : List Lir.Frame}
    {ρl : Lir.Env} {w : Word} (hx : ρl[x]? = some w) {Hd : Own.Heap} {v : Own.RVal}
    (hvw : valWord v = some w) (hodd : w.toNat % 2 = 1) (hnl : ∀ n, v ≠ .lit (.nat n))
    {c : Key.CtorKey} {fs : List Own.RVal} (hac : v.asCtor T.known Hd = some (c, fs))
    {e : Cfg.Edge} (hsel : Cfg.selectEdge c alts d = some e) (hdis : Dispatches T Hd v alts) :
    ∃ pe le, EdgeOk C f T e pe ∧ e.back = decide (e.target ≤ src) ∧
      resolveEdge f off starts pe = .ok le ∧
      ReachesEdge lp fn F mem ctx rest (off + st.cur)
        (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) le ρl := by
  unfold Lower.switch at hrun
  obtain ⟨es, st₁, h₁, h₂⟩ := run_bind hrun
  obtain ⟨dd, st₂, h₃, h₄⟩ := run_bind h₂
  obtain ⟨hg₁, hl₁, hc₁, ha₁, -, -, ho₁, hrel₁⟩ := alts_run (mapM_run h₁) hl
  obtain ⟨hg₂, hl₂, hc₂, ha₂, -, -, ho₂, hdd⟩ := dflt_run h₃ hl₁
  have ho₂' := ho₂ (ho₁ ho)
  have hcur : st₂.cur = st.cur := hc₂.trans hc₁
  have hacc : st₂.acc = st.acc := ha₂.trans ha₁
  rw [← hcur, ← hacc]
  have hR : ∀ p q, AltIn C f T src alts es p q →
      EdgeOk C f T p.2 q.2 ∧ p.2.back = decide (p.2.target ≤ src) :=
    fun p q h => ⟨h.1.2.1, h.1.2.2⟩
  dsimp only at h₄
  split at h₄
  · rename_i hnats
    exfalso
    obtain ⟨hall, h₆⟩ : ((es.filter (·.1.isNat)).length == es.length) = true ∧
        (natSwitch x es dd).run st₂ = .ok ((), st') := by
      split at h₄
      · exact ⟨by assumption, h₄⟩
      · exfalso
        obtain ⟨_, s, h₅, -⟩ := run_bind h₄
        exact throw_not_ok _ _ (by rw [h₅]; rfl)
    obtain ⟨t, rfl⟩ := natSwitch_grows h₆
    have hgF : Grows st₁ (closeSt st₂ t) := hg₂.trans (grows_close ho₂' t)
    have hallNat : ∀ q ∈ es, q.1.isNat = true := by
      have h' : ∀ (a : KeyKind) (b : PEdge), (a, b) ∈ es → a.isNat = true := by simpa using hall
      intro q hq
      exact h' q.1 q.2 hq
    obtain ⟨q₀, hq₀⟩ : ∃ q, q ∈ es := by
      cases es with
      | nil => simp at hnats
      | cons q _ => exact ⟨q, by simp⟩
    obtain ⟨p₀, hp₀, hpq₀⟩ := (hrel₁ hgF hC).exists_left hq₀
    obtain ⟨n, hn⟩ := hdis.1 p₀ hp₀ (by rw [hpq₀.1]; simp [hallNat q₀ hq₀])
    exact hnl n hn
  · rename_i hnats
    have hnone : ∀ q ∈ es, q.1.isNat = false := by
      intro q hq
      cases hqn : q.1.isNat
      · rfl
      · exfalso
        apply hnats
        simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff]
        exact List.ne_nil_of_mem (List.mem_filter.2 ⟨hq, hqn⟩)
    have hg₂F : Grows st₂ st' := tagSwitch_grows h₄ hl₂ ho₂'
    have hgF : Grows st₁ st' := hg₂.trans hg₂F
    have hrelM : ListRel (AltIn C f T src alts es) alts es := ListRel.with_mem (hrel₁ hgF hC)
    have hddF := hdd hg₂F hC
    have hodd' : w &&& 1 ≠ 0 := odd_and hodd
    have hiff : ∀ p ∈ alts, ∀ q, AltRel C f T src p q → q ∈ es →
        ((∃ a pe, immTest q = some (a, pe) ∧ immOf a = some w) ↔ p.1 = c) := by
      intro p hp q hpq hq
      rw [← hdis.2 p hp c fs hac]
      obtain ⟨k, e'⟩ := q
      have hk := hpq.1
      simp only at hk
      cases k with
      | imm w' =>
        simp only [Accepts, hk, hvw, Option.some.injEq]
        constructor
        · rintro ⟨a, pe, hga, ha⟩
          obtain ⟨w'', hw', rfl, -⟩ := immTest_some.1 hga
          cases hw'
          exact (by simpa [immOf] using ha : _ = w).symm
        · intro h
          subst h
          exact ⟨_, _, rfl, rfl⟩
      | cell t =>
        simp only [Accepts, hk]
        constructor
        · rintro ⟨a, pe, hga, -⟩
          simp [immTest] at hga
        · rintro ⟨ℓ, -, -, -, h, -⟩
          rw [h] at hvw
          cases hvw
      | zero => exact absurd (hnone _ hq) (by simp [KeyKind.isNat])
      | succ => exact absurd (hnone _ hq) (by simp [KeyKind.isNat])
    obtain ⟨pe, hpick, hok, hb⟩ := pick_tests hR (link_tests (g := immTest)
      (fun _ _ _ h => immTest_snd h) (fun p q hpq => hiff p hpq.2.1 q hpq.1 hpq.2.2) hrelM)
      hddF hsel
    have hshape : cellTests es = [] ∨ immTests es ≠ [] ∨ dd ≠ none := by
      by_cases hce : cellTests es = []
      · exact .inl hce
      · by_cases hie : immTests es = []
        · right; right
          intro hddn
          subst hddn
          rcases hddF with ⟨rfl, -⟩ | ⟨_, _, _, h, -⟩
          · have hsel' := hsel
            rw [selectEdge_dflt] at hsel'
            rw [selectEdge_none (fun p hp hpc => ?_)] at hsel'
            · cases hsel'
            · obtain ⟨q, hq, hpq⟩ : ∃ q ∈ es, AltRel C f T src p q := by
                obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hp
                obtain ⟨q, hq, hpq⟩ := (hrel₁ hgF hC).get hi
                exact ⟨q, List.mem_of_getElem? hq, hpq⟩
              obtain ⟨a, pe', hga, -⟩ := (hiff p hp q hpq hq).2 hpc
              have hnoImm : ∀ q ∈ es, immTest q = none := List.filterMap_eq_nil_iff.1 hie
              rw [hnoImm q hq] at hga
              cases hga
          · cases h
        · exact .inr (.inl hie)
    obtain ⟨le, hle, hr⟩ := tagSwitch_odd (mem := mem) (ctx := ctx) (rest := rest) hF hH h₄ hl₂
      ho₂' (Grows.refl _) hC hx hodd' hshape hpick
    exact ⟨pe, le, hok, hb, hle, hr⟩

/-- A switch on a constructor's cell at `Heap true` (not a natural's leaf cell): its even
address, then its tag. -/
private theorem dispatch_ctorCell {T : Rt.Lower.Tables} {f : Fir.FunId} {lp : Lir.Program}
    {fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {src x : Nat} {alts : List (Key.CtorKey × Cfg.Edge)} {d : Option Cfg.Edge} {st st' : St}
    (hrun : (Lower.switch f T src x alts d).run st = .ok ((), st')) (hl : Labels st)
    (ho : Open st) (hC : Ext C st')
    {addresses : AddressMap} {H : Own.Heap true} {ctx base bump limit : Word} {mem : X86.Memory}
    {external : Nat → Nat} {slots : List Slot} {lists : Nat → List Word}
    {rest : List Lir.Frame} {bound : Nat} {ρl : Lir.Env}
    (hready : UnifiedAllocatorReady H addresses mem external ctx base bump limit slots lists)
    (hsup : bound ≤ st.fresh) {ℓ : Nat} {w : Word} (haddr : addresses ℓ = some w)
    (hx : ρl[x]? = some w) {rc : Nat} {m : Own.OMode} {b : Own.Body}
    (hcell : H.cells[ℓ]? = some (.live rc m b)) (hnc : Own.natCell? m b = none)
    {e : Cfg.Edge} (hsel : Cfg.selectEdge b.ctor.key alts d = some e)
    (hdis : Dispatches T ({ cells := H.cells } : Own.Heap) (.loc ℓ) alts)
    (hneArr : b.ctor.key ≠ .arr) :
    ∃ pe le ρl', EdgeOk C f T e pe ∧ e.back = decide (e.target ≤ src) ∧
      resolveEdge f off starts pe = .ok le ∧
      ReachesEdge lp fn F mem ctx rest (off + st.cur)
        (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) le ρl' ∧
      ∀ y < bound, ρl'[y]? = ρl[y]? := by
  have hacD : (Own.RVal.loc ℓ).asCtor T.known ({ cells := H.cells } : Own.Heap) =
      some (b.ctor.key, b.fields) := by
    simp [Own.RVal.asCtor, Own.Heap.cell?, hcell]
  unfold Lower.switch at hrun
  obtain ⟨es, st₁, h₁, h₂⟩ := run_bind hrun
  obtain ⟨dd, st₂, h₃, h₄⟩ := run_bind h₂
  obtain ⟨hg₁, hl₁, hc₁, ha₁, -, hf₁, ho₁, hrel₁⟩ := alts_run (mapM_run h₁) hl
  obtain ⟨hg₂, hl₂, hc₂, ha₂, -, hf₂, ho₂, hdd⟩ := dflt_run h₃ hl₁
  have ho₂' := ho₂ (ho₁ ho)
  have hcur : st₂.cur = st.cur := hc₂.trans hc₁
  have hacc : st₂.acc = st.acc := ha₂.trans ha₁
  have hfresh : st₂.fresh = st.fresh := hf₂.trans hf₁
  rw [← hcur, ← hacc]
  have hR : ∀ p q, AltIn C f T src alts es p q →
      EdgeOk C f T p.2 q.2 ∧ p.2.back = decide (p.2.target ≤ src) :=
    fun p q h => ⟨h.1.2.1, h.1.2.2⟩
  dsimp only at h₄
  split at h₄
  · rename_i hnats
    exfalso
    obtain ⟨hall, h₆⟩ : ((es.filter (·.1.isNat)).length == es.length) = true ∧
        (natSwitch x es dd).run st₂ = .ok ((), st') := by
      split at h₄
      · exact ⟨by assumption, h₄⟩
      · exfalso
        obtain ⟨_, s, h₅, -⟩ := run_bind h₄
        exact throw_not_ok _ _ (by rw [h₅]; rfl)
    obtain ⟨t, rfl⟩ := natSwitch_grows h₆
    have hgF : Grows st₁ (closeSt st₂ t) := hg₂.trans (grows_close ho₂' t)
    have hallNat : ∀ q ∈ es, q.1.isNat = true := by
      have h' : ∀ (a : KeyKind) (b : PEdge), (a, b) ∈ es → a.isNat = true := by simpa using hall
      intro q hq
      exact h' q.1 q.2 hq
    obtain ⟨q₀, hq₀⟩ : ∃ q, q ∈ es := by
      cases es with
      | nil => simp at hnats
      | cons q _ => exact ⟨q, by simp⟩
    obtain ⟨p₀, hp₀, hpq₀⟩ := (hrel₁ hgF hC).exists_left hq₀
    obtain ⟨n, impossible⟩ := hdis.1 p₀ hp₀ (by rw [hpq₀.1]; simp [hallNat q₀ hq₀])
    cases impossible
  · rename_i hnats
    have hnone : ∀ q ∈ es, q.1.isNat = false := by
      intro q hq
      cases hqn : q.1.isNat
      · rfl
      · exfalso; apply hnats
        simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff]
        exact List.ne_nil_of_mem (List.mem_filter.2 ⟨hq, hqn⟩)
    have hg₂F : Grows st₂ st' := tagSwitch_grows h₄ hl₂ ho₂'
    have hgF : Grows st₁ st' := hg₂.trans hg₂F
    have hrelM : ListRel (AltIn C f T src alts es) alts es := ListRel.with_mem (hrel₁ hgF hC)
    have hddF := hdd hg₂F hC
    have hcell' : H.cell? ℓ = some (.live rc m b) := hcell
    obtain ⟨rfl, _⟩ := hready.idle.placed ℓ rc m b hcell'
    obtain ⟨_, slot, _, _, placed, hlc⟩ := hready.idle.live_slot hcell'
    have equal : slot.address = w := Option.some.inj (placed.symm.trans haddr)
    cases hlc with
    | nat n hbody _ _ hleaf _ =>
      exfalso
      subst hbody
      rw [Own.natCell?_natBody hleaf.ge] at hnc
      cases hnc
    | arr hctorArr _ _ _ _ _ =>
      exfalso; exact hneArr (by rw [hctorArr]; rfl)
    | ctor _ _ hcellAt =>
      rw [equal] at hcellAt
      have heven := live_pointer_even hcellAt
      have htag := live_tag_read hcellAt
      obtain ⟨pe, hpick, hok, hb⟩ : ∃ pe, (if cellTests es = [] then chainOrPick w (immTests es) dd
          else chainOrPick (UInt64.ofNat b.ctor.tag) (cellTests es) dd) = some pe ∧
          EdgeOk C f T e pe ∧ e.back = decide (e.target ≤ src) := by
        by_cases hce : cellTests es = []
        · simp only [hce, ↓reduceIte]
          have hnoCell : ∀ q ∈ es, cellTest q = none := List.filterMap_eq_nil_iff.1 hce
          refine pick_tests hR (link_tests (g := immTest) (fun _ _ _ h => immTest_snd h)
            (fun p q hpq => ?_) hrelM) hddF hsel
          obtain ⟨⟨hk, -, -⟩, hp, hq⟩ := hpq
          constructor
          · rintro ⟨a, pe, hga, ha⟩
            obtain ⟨w', hw, rfl, -⟩ := immTest_some.1 hga
            simp only [immOf, Option.some.injEq] at ha
            subst ha; rw [hw] at hk
            obtain ⟨t, rfl⟩ := keyKind_imm hk
            have := ctor0Word_odd t
            have h0 := and_one_toNat (ctor0Word t)
            rw [heven] at h0; simp at h0; omega
          · intro hpc
            have hAcc := (hdis.2 p hp b.ctor.key b.fields hacD).2 hpc
            obtain ⟨k, e'⟩ := q
            cases k with
            | imm w' => simp only at hk; simp only [Accepts, hk, valWord] at hAcc; cases hAcc
            | cell t => exact absurd (hnoCell _ hq) (by simp [cellTest])
            | zero => exact absurd (hnone _ hq) (by simp [KeyKind.isNat])
            | succ => exact absurd (hnone _ hq) (by simp [KeyKind.isNat])
        · simp only [hce, ↓reduceIte]
          refine pick_tests hR (link_tests (g := cellTest) (fun _ _ _ h => cellTest_snd h)
            (fun p q hpq => ?_) hrelM) hddF hsel
          obtain ⟨⟨hk, -, -⟩, hp, hq⟩ := hpq
          have hiff := hdis.2 p hp b.ctor.key b.fields hacD
          rw [← hiff]
          obtain ⟨k, e'⟩ := q
          simp only at hk
          cases k with
          | cell t =>
            simp only [Accepts, hk]
            constructor
            · rintro ⟨a, pe, hga, ha⟩
              obtain ⟨t', ht', rfl, -⟩ := cellTest_some.1 hga
              cases ht'; simp only [immOf, Option.some.injEq] at ha
              exact ⟨ℓ, rc, .dyn, b, rfl, hcell, ha.symm⟩
            · rintro ⟨ℓ', rc', mode', b', hℓ, hcell'', htag'⟩
              cases hℓ
              have hcell''' : H.cells[ℓ]? = some (.live rc' mode' b') := hcell''
              rw [hcell] at hcell'''; cases hcell'''
              exact ⟨_, _, rfl, by simp [immOf, htag']⟩
          | imm w' =>
            simp only [Accepts, hk, valWord]
            constructor
            · rintro ⟨a, pe, hga, -⟩; simp [cellTest] at hga
            · intro h; cases h
          | zero => exact absurd (hnone _ hq) (by simp [KeyKind.isNat])
          | succ => exact absurd (hnone _ hq) (by simp [KeyKind.isNat])
      obtain ⟨le, ρl', hle, hρl', hr⟩ := tagSwitch_even (mem := mem) (ctx := ctx) (rest := rest)
        hF hH h₄ hl₂ ho₂' (Grows.refl _) hC hx heven htag hpick
      refine ⟨pe, le, ρl', hok, hb, hle, hr, ?_⟩
      rcases hρl' with rfl | rfl
      · exact fun _ _ => rfl
      · exact fun y hy =>
          Lir.env_insert_ne _ _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le hy (hfresh ▸ hsup)))

/-- **The tagged dispatch of a switch at `Heap true`** (the premise `dispatch` of
`CellsCursor.switch_step`). The scrutinee `v` has the cell word `w` in `x`; the heap is ready
(`UnifiedAllocatorReady`) with its static cells (`StaticNatCells`); the switch passed the switch
check (`pinsApart`, `switchOk`); the scrutinee and the heap are admitted (`ArrValueCtorOk`,
`ArrHeapCtorOk`), and the selected key is not the array key. The lowered code reaches the lowered
edge of the alternative `Cfg` selects, keeping every register below `bound`. -/
theorem cells_switch_dispatch {T : Rt.Lower.Tables} {f : Fir.FunId} {lp : Lir.Program}
    {fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {src x : Nat} {alts : List (Key.CtorKey × Cfg.Edge)} {d : Option Cfg.Edge} {st st' : St}
    (hrun : (Lower.switch f T src x alts d).run st = .ok ((), st')) (hl : Labels st)
    (ho : Open st) (hC : Ext C st')
    {addresses : AddressMap} {S : StaticSet} {H : Own.Heap true} {ctx base bump limit : Word}
    {mem : X86.Memory} {external : Nat → Nat} {slots : List Slot} {lists : Nat → List Word}
    {rest : List Lir.Frame} {bound : Nat} {ρl : Lir.Env}
    (hready : UnifiedAllocatorReady H addresses mem external ctx base bump limit slots lists)
    (hstatic : StaticNatCells mem S) (hsup : bound ≤ st.fresh)
    {v : Own.RVal} {w : Word} (hword : CellWord addresses S v w) (hx : ρl[x]? = some w)
    {c : Key.CtorKey} {fs : List Own.RVal} (hac : v.asCtor T.known H = some (c, fs))
    {e : Cfg.Edge} (hsel : Cfg.selectEdge c alts d = some e)
    (hpins : pinsApart T.known = true) (hok : switchOk T alts d = true)
    (hv : ArrValueCtorOk T v) (hheap : ArrHeapCtorOk T H) (hneArr : c ≠ .arr) :
    ∃ pe le ρl', EdgeOk C f T e pe ∧ e.back = decide (e.target ≤ src) ∧
      resolveEdge f off starts pe = .ok le ∧
      ReachesEdge lp fn F mem ctx rest (off + st.cur)
        (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) le ρl' ∧
      ∀ y < bound, ρl'[y]? = ρl[y]? := by
  have hd : d = none := by
    simp only [switchOk, Bool.and_eq_true, Option.isNone_iff_eq_none] at hok
    exact hok.1.1
  have hpins' : ∀ k, T.known.natZero = some k → T.known.natSucc ≠ some k := by
    intro k h0 h1
    simp [pinsApart, h0, h1] at hpins
  have hkeyOf : ∀ n, Own.natPeel T.known n = some (c, fs) → (n = 0 → w = 1) →
      (n ≠ 0 → w ≠ 1) →
      (T.known.natZero = some c ∧ w = 1) ∨
        (T.known.natZero ≠ some c ∧ T.known.natSucc = some c ∧ w ≠ 1) := by
    intro n hp hz hs
    cases n with
    | zero =>
      simp only [Own.natPeel, Option.map_eq_some_iff, Prod.mk.injEq] at hp
      obtain ⟨k, hk, rfl, -⟩ := hp
      exact .inl ⟨hk, hz rfl⟩
    | succ m =>
      simp only [Own.natPeel, Option.map_eq_some_iff, Prod.mk.injEq] at hp
      obtain ⟨k, hk, rfl, -⟩ := hp
      exact .inr ⟨fun h0 => hpins' k h0 hk, hk, hs (Nat.succ_ne_zero m)⟩
  have hHd : ArrHeapCtorOk T ({ cells := H.cells } : Own.Heap) :=
    fun l rc m b h => hheap l rc m b h
  rcases hword with hvw | ⟨n, rfl, hge, hS⟩
  · cases v with
    | loc ℓ =>
      have haddr : addresses ℓ = some w := hvw
      have hac' := hac
      simp only [Own.RVal.asCtor, Own.Heap.cell?] at hac'
      split at hac'
      · rename_i rc m b hcell
        cases hn : Own.natCell? m b with
        | some n =>
          rw [hn] at hac'
          have hgeN := (Own.natCell?_eq_some hn).2
          obtain ⟨_, slot, _, _, placed, hlc⟩ := hready.idle.live_slot (show H.cell? ℓ = _ from hcell)
          have equal : slot.address = w := Option.some.inj (placed.symm.trans haddr)
          have heven : w &&& 1 = 0 := equal ▸ even_of_aligned hlc.aligned
          have hkey := hkeyOf n hac'
            (fun h0 => by subst h0; unfold Own.natCellMin at hgeN; omega)
            (fun _ => dispatch_ne_one_of_even heven)
          obtain ⟨pe, le, h1, h2, h3, h4⟩ :=
            dispatch_natural (mem := mem) (ctx := ctx) (rest := rest) hF hH hrun hl ho hC hx hkey
              hd hsel
          exact ⟨pe, le, ρl, h1, h2, h3, h4, fun _ _ => rfl⟩
        | none =>
          rw [hn] at hac'
          simp only [Option.some.injEq, Prod.mk.injEq] at hac'
          obtain ⟨rfl, rfl⟩ := hac'
          have hacD : (Own.RVal.loc ℓ).asCtor T.known ({ cells := H.cells } : Own.Heap) =
              some (b.ctor.key, b.fields) := by
            simp [Own.RVal.asCtor, Own.Heap.cell?, hcell]
          exact dispatch_ctorCell (rest := rest) hF hH hrun hl ho hC hready hsup haddr hx hcell hn
            hsel (arr_compatible_dispatches hpins hok hv hHd hacD hsel hneArr) hneArr
      · cases hac'
    | lit l =>
      cases l with
      | str s => cases hvw
      | nat n =>
        have hw := natWord_toNat hvw
        rw [dispatch_asCtor_natLit] at hac
        have hkey := hkeyOf n hac
          (fun h0 => UInt64.toNat_inj.mp (by rw [hw, h0]; rfl))
          (fun hn h1 => by
            subst h1
            have h1' : (1 : Word).toNat = 1 := rfl
            omega)
        obtain ⟨pe, le, h1, h2, h3, h4⟩ :=
          dispatch_natural (mem := mem) (ctx := ctx) (rest := rest) hF hH hrun hl ho hC hx hkey
            hd hsel
        exact ⟨pe, le, ρl, h1, h2, h3, h4, fun _ _ => rfl⟩
    | ctor0 c0 =>
      have hw : ctor0Word c0.tag = w := by
        simp only [valueWord] at hvw
        split at hvw
        · exact Option.some.inj hvw
        · cases hvw
      subst hw
      have hacD : (Own.RVal.ctor0 c0).asCtor T.known ({ cells := H.cells } : Own.Heap) =
          some (c, fs) := by
        simp only [Own.RVal.asCtor] at hac ⊢
        exact hac
      obtain ⟨pe, le, h1, h2, h3, h4⟩ :=
        dispatch_odd (mem := mem) (ctx := ctx) (rest := rest) hF hH hrun hl ho hC hx
          (v := .ctor0 c0) rfl (ctor0Word_odd _) (fun _ h => by cases h) hacD hsel
          (arr_compatible_dispatches hpins hok hv hHd hacD hsel hneArr)
      exact ⟨pe, le, ρl, h1, h2, h3, h4, fun _ _ => rfl⟩
    | erased => simp [Own.RVal.asCtor] at hac
  · obtain ⟨limbs, hcellS⟩ := hstatic w n hS
    have heven : w &&& 1 = 0 := (StaticNatCell.view hcellS).even
    rw [dispatch_asCtor_natLit] at hac
    have hkey := hkeyOf n hac
      (fun h0 => by subst h0; unfold Own.natCellMin at hge; omega)
      (fun _ => dispatch_ne_one_of_even heven)
    obtain ⟨pe, le, h1, h2, h3, h4⟩ :=
      dispatch_natural (mem := mem) (ctx := ctx) (rest := rest) hF hH hrun hl ho hC hx hkey
        hd hsel
    exact ⟨pe, le, ρl, h1, h2, h3, h4, fun _ _ => rfl⟩

/-- **The switch step of the cell lowering, comparison not fused, dispatch discharged**:
`CellsCursor.switch_step` with its premise `dispatch` given by `cells_switch_dispatch`. -/
theorem CellsCursor.switch_step_cells {R : Rt.NatCells.CellTables} {P : Cfg.Program}
    {lp : Lir.Program} {W : WordDefs.WordDefs}
    {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun} {block targetBlock : Cfg.Block}
    (lookup : P.fun? source.fn = some fd) (blockLookup : fd.blocks[source.blk]? = some block)
    (cursor : CellsCursor R P lp source target)
    (empty : source.rest = [])
    {x : Nat} {alts : List (Key.CtorKey × Cfg.Edge)} {d : Option Cfg.Edge}
    (hterm : block.term = .switch x alts d)
    (hxOk : R.varWidth source.fn x = none ∨
      (R.base.known.natZero ≠ R.base.known.natSucc ∧ alts ≠ [] ∧
        ∀ ke ∈ alts, R.base.known.natZero = some ke.1 ∨ R.base.known.natSucc = some ke.1))
    (haltsNil : ∀ ke ∈ alts, ke.2.args = []) (hdNil : ∀ e, d = some e → e.args = [])
    (unfused : ∀ init c a a', fusable R.base (useCounts fd) block = some (init, c, a, a') →
      (Rt.NatCells.fusedTested source.fn R c a a' &&
        (R.slow.entry (Rt.NatCells.compareOp c)).isSome) = true)
    {addresses : AddressMap} {S : StaticSet} {bound : Nat}
    (env : CellsEnvRel R W fd addresses S bound source target.env)
    (tested : TestedWord R fd block addresses S source target.env)
    (supply : bound ≤ supOf fd)
    {H : Own.Heap true} {v : Own.RVal} {key : Key.CtorKey} {fields : List Own.RVal}
    {e : Cfg.Edge}
    (hval : source.env.get? x = some v)
    (hctor : v.asCtor R.base.known H = some (key, fields))
    (hsel : Cfg.selectEdge key alts d = some e)
    (targetBlockLookup : fd.blocks[e.target]? = some targetBlock)
    (htpNil : targetBlock.params = [])
    (running : target.dsts = []) (mem : X86.Memory) (context : Word) (callers : List Lir.Frame)
    {base bump limit : Word} {external : Nat → Nat} {slots : List Slot} {lists : Nat → List Word}
    (ready : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (statics : StaticNatCells mem S)
    (pins : pinsApart R.base.known = true) (accepted : switchOk R.base alts d = true)
    (compatible : ArrValueCtorOk R.base v) (compatibleHeap : ArrHeapCtorOk R.base H)
    (hneArr : key ≠ .arr) :
    ∃ cost targetEnv offset,
      e.back.toNat ≤ cost ∧
      Sem.Star (Lir.semStep lp) { mem, ctx := context, stack := target :: callers } cost
        (Lir.atState mem context source.fn offset 0 targetEnv callers) ∧
      CellsCursor R P lp
        { fn := source.fn, blk := e.target, rest := targetBlock.body, env := source.env }
        { fn := source.fn, label := offset, pos := 0, env := targetEnv } ∧
      CellsEnvRel R W fd addresses S bound
        { fn := source.fn, blk := e.target, rest := targetBlock.body, env := source.env }
        targetEnv :=
  CellsCursor.switch_step lookup blockLookup cursor empty hterm hxOk haltsNil hdNil unfused env
    tested supply hval hctor hsel targetBlockLookup htpNil running mem context callers
    (fun hF held hrun hl ho hC hfresh hword _ =>
      let ⟨_, hw, hx⟩ := hword
      cells_switch_dispatch hF held hrun hl ho hC ready statics hfresh hw hx hctor hsel pins
        accepted compatible compatibleHeap hneArr)

end IxCC.Cfg.Rc.Proof.Array.Cells

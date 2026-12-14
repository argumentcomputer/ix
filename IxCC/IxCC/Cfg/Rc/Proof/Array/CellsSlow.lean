import IxCC.Cfg.Rc.Proof.Array.CellsCode
import IxCC.Rt.Rc.Array.Proof.UnifiedBasic
import IxCC.Rt.Rc.Array.Proof.Call
import IxCC.Cfg.Rc.Layout
import IxCC.Cfg.Rc.ArrayUniq
import IxCC.Rt.Rc.Array.Proof.Exec
import IxCC.BigNat.Proof.NatEntry
import IxCC.Rt.Rc.Array.Proof.UnifiedOpsHelpers

/-! # The slow edge of a `Nat` primitive in the cell layout (`IxCC.Cfg.Rc.Proof.Array.Cells`)

A slow edge (`Rt.NatCells.slowBlock`) increments every register operand once per occurrence
(`incOperands`, a call of the increment wrapper on each), calls the primitive's library entry,
and passes the result through the packed `w64` `ensureUnique` wrapper.

Static leaf cells live outside the owned heap. Their bytes must be apart from every byte an
increment, release or allocation of the owned heap writes. `StaticHome` is the form of that
fact an allocator invariant can keep: each static cell occupies a `.reserved` arena slot of its
own (a slot that is neither live, pending nor free, so that no release recycles it and no
allocation hands it out), large enough for the cell. Byte-disjointness from every counted cell
follows from the slot partition (`StaticHome.apart`). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Rt IxCC.Rt.Proof
open IxCC.Rt.Rc.Procs (AddressMap valueWord Slot SlotKind)
open IxCC.Rt.Rc.Array (UnifiedReleaseInvariant UnifiedAllocatorReady UnifiedCursorFrame
  MemFrame IncStep IncAll CountWords Returns1 ArrKindsPreserved)
open IxCC.Rt.Rc (classBytes)
open IxCC.Lir (Word VReg)
open IxCC.X86 (Memory)

/-! ## Where static cells live -/

/-- The limbs of a static leaf cell are the canonical limbs of its natural. -/
theorem StaticNatCell.limbs_eq {mem : Memory} {a : Word} {limbs : List Word} {n : Nat}
    (h : StaticNatCell mem a limbs n) : limbs = (IxCC.NatRep.limbsOf n).map UInt64.ofNat := by
  have ht := IxCC.BigNat.NatEntry.toLimbs_toNat h.wf
  rw [h.val] at ht
  rw [← IxCC.NatRep.toList_toLimbs, ht]

/-- The bytes of a static leaf cell of `n`: header, size, capacity and canonical limbs. -/
def staticExtent (n : Nat) : Nat :=
  Rc.Array.arrayPayloadOffset + 8 * (IxCC.NatRep.limbsOf n).length

/-- **Each static cell has a `.reserved` arena slot of its own**, at its address and large enough
for its bytes. -/
def StaticHome (slots : List Slot) (S : StaticSet) : Prop :=
  ∀ a n, S a n → ∃ slot ∈ slots, slot.kind = .reserved ∧ slot.address = a ∧
    staticExtent n ≤ classBytes slot.cls

theorem StaticHome.insert {slots : List Slot} {S : StaticSet} (h : StaticHome slots S)
    {slot : Slot} (hs : slot ∈ slots) (hk : slot.kind = .reserved) {n : Nat}
    (hb : staticExtent n ≤ classBytes slot.cls) : StaticHome slots (S.insert slot.address n) := by
  rintro a m (⟨rfl, rfl⟩ | hS)
  · exact ⟨slot, hs, hk, rfl, hb⟩
  · exact h a m hS

theorem StaticHome.mono {slots slots' : List Slot} {S : StaticSet} (h : StaticHome slots S)
    (hsub : ∀ slot ∈ slots, slot.kind = .reserved → slot ∈ slots') : StaticHome slots' S := by
  intro a n hS
  obtain ⟨slot, hs, hk, ha, hb⟩ := h a n hS
  exact ⟨slot, hsub slot hs hk, hk, ha, hb⟩

/-- A live cell of the owned heap sits in a live slot at its address. -/
theorem live_slot {nc : Bool} {heap : Own.Heap nc} {addresses : AddressMap} {mem : Memory}
    {external : Nat → Nat} {current : Option Own.RVal} {frames : List UnifiedCursorFrame}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (inv : UnifiedReleaseInvariant heap addresses mem external current frames context base bump
      limit slots lists)
    {l refs : Nat} {mode : Own.OMode} {body : Own.Body}
    (hc : heap.cell? l = some (.live refs mode body)) :
    ∃ slot ∈ slots, slot.kind = .live l ∧ addresses l = some slot.address := by
  obtain ⟨_, slot, hs, hk⟩ := inv.placed l refs mode body hc
  obtain ⟨_, _, _, ha, _⟩ := inv.slot_live slot hs l hk
  exact ⟨slot, hs, hk, ha⟩

/-- **Static cells are apart from the owned heap**: no byte of a static cell lies in the slot of
a live cell. -/
theorem StaticHome.apart {nc : Bool} {heap : Own.Heap nc} {addresses : AddressMap} {mem : Memory}
    {external : Nat → Nat} {current : Option Own.RVal} {frames : List UnifiedCursorFrame}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (inv : UnifiedReleaseInvariant heap addresses mem external current frames context base bump
      limit slots lists)
    {S : StaticSet} (home : StaticHome slots S) {a : Word} {n : Nat} (hS : S a n)
    {slot : Slot} (hs : slot ∈ slots) {l : Nat} (hk : slot.kind = .live l) :
    a.toNat + staticExtent n ≤ slot.address.toNat ∨
      slot.address.toNat + classBytes slot.cls ≤ a.toNat := by
  obtain ⟨sr, hsr, hkr, rfl, hb⟩ := home a n hS
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hsr
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hs
  have hij : i ≠ j := by
    rintro rfl
    rw [hi] at hj
    cases hj
    rw [hkr] at hk
    cases hk
  rcases inv.slot_disjoint i j sr slot hi hj hij with h | h
  · exact .inl (by omega)
  · exact .inr h

/-- The address of a live cell of a ready heap ends below `2^63`. -/
theorem live_slot_fit {nc : Bool} {heap : Own.Heap nc} {addresses : AddressMap} {mem : Memory}
    {external : Nat → Nat} {current : Option Own.RVal} {frames : List UnifiedCursorFrame}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (inv : UnifiedReleaseInvariant heap addresses mem external current frames context base bump
      limit slots lists)
    {slot : Slot} (hs : slot ∈ slots) : slot.address.toNat + classBytes slot.cls < 2 ^ 63 := by
  have h1 := (inv.slot_valid slot hs).2.2.2.2.2
  have h2 := inv.bounds
  omega

/-- **An increment keeps every static cell**: the increment of a value's word writes at most the
count word of a live cell, which no static cell overlaps. -/
theorem StaticNatCells.of_incStep {nc : Bool} {heap : Own.Heap nc} {addresses : AddressMap}
    {mem mem' : Memory} {external : Nat → Nat} {current : Option Own.RVal}
    {frames : List UnifiedCursorFrame} {context base bump limit : Word} {slots : List Slot}
    {lists : Nat → List Word}
    (inv : UnifiedReleaseInvariant heap addresses mem external current frames context base bump
      limit slots lists)
    {S : StaticSet} (hS : StaticNatCells mem S) (home : StaticHome slots S)
    {v : Own.RVal} {x : Word} (hv : valueWord addresses v = some x)
    (hlive : ∀ l, v = .loc l → ∃ refs mode body, heap.cell? l = some (.live refs mode body))
    (hstep : IncStep mem x mem') : StaticNatCells mem' S := by
  have hptr : Lir.Cond.holds .tnz .w64 x 1 = false → ∃ slot ∈ slots, ∃ l,
      slot.kind = .live l ∧ slot.address = x := by
    intro hev
    by_cases hnl : ∀ l, v ≠ .loc l
    · rw [Rt.Rc.Array.valueWord_nonloc_odd hv hnl] at hev; cases hev
    · obtain ⟨l, rfl⟩ : ∃ l, v = .loc l := by
        cases v with
        | loc l => exact ⟨l, rfl⟩
        | _ => exact absurd (fun _ h => by cases h) hnl
      obtain ⟨refs, mode, body, hc⟩ := hlive l rfl
      obtain ⟨slot, hs, hk, ha⟩ := live_slot inv hc
      have hx : addresses l = some x := hv
      rw [ha] at hx
      exact ⟨slot, hs, l, hk, Option.some.inj hx⟩
  have hf := (IncAll.cons hstep (.nil mem')).frame (fun y hy hev => by
    rw [List.mem_singleton] at hy
    subst hy
    obtain ⟨slot, hs, _, _, rfl⟩ := hptr hev
    have := live_slot_fit inv hs
    omega)
  refine hS.frame hf ?_
  intro a n limbs hSa hc k hk1 hk2 ⟨y, hy, hev, hy1, hy2⟩
  rw [List.mem_singleton] at hy
  subst hy
  obtain ⟨slot, hs, l, hk, rfl⟩ := hptr hev
  have hb := inv.slot_bytes_pos hs
  have hlen : staticExtent n = Rc.Array.arrayPayloadOffset + 8 * limbs.length := by
    rw [staticExtent, hc.limbs_eq, List.length_map]
  rcases home.apart inv hSa hs hk with h | h <;> omega

/-! ## The increments of a slow edge -/

theorem canDup_inc_keep {nc : Bool} {H H' : Own.Heap nc} {u v : Own.RVal}
    (hv : Own.Rc.CanDup H v) (hi : Own.Rc.inc H u 1 = some H') : Own.Rc.CanDup H' v := by
  cases u with
  | loc l =>
    cases hc : H.cell? l with
    | none => simp [Own.Rc.inc, Own.Rc.changeCount, hc] at hi
    | some c =>
      cases c with
      | dead => simp [Own.Rc.inc, Own.Rc.changeCount, hc] at hi
      | live rc m b =>
        cases m with
        | static =>
          simp only [Own.Rc.inc, Own.Rc.changeCount, hc, Option.some.injEq] at hi
          subst hi; exact hv
        | dyn =>
          by_cases hz : rc = 0
          · simp [Own.Rc.inc, Own.Rc.changeCount, hc, hz] at hi
          · have hp : 0 < rc := by omega
            rw [Own.Rc.inc_dyn hc hp 1] at hi
            cases hi
            have hl : l < H.size := (Array.getElem?_eq_some_iff.mp hc).1
            cases v with
            | loc k =>
              change 0 < Own.Rc.dynCount (Own.Rc.setCell H l (.live (rc + 1) .dyn b)) k
              change 0 < Own.Rc.dynCount H k at hv
              by_cases hk : l = k
              · subst hk
                simp [Own.Rc.dynCount, Own.Rc.setCell_cell H l _ hl]
              · simp only [Own.Rc.dynCount, Own.Rc.setCell_cell H l _ hl, hk, ↓reduceIte]
                exact hv
            | lit _ | ctor0 _ | erased => trivial
  | lit _ | ctor0 _ | erased =>
    simp only [Own.Rc.inc, Own.Rc.changeCount, Option.some.injEq] at hi
    subst hi; exact hv

theorem canDup_live {nc : Bool} {H : Own.Heap nc} {l : Nat} (h : Own.Rc.CanDup H (.loc l)) :
    ∃ refs mode body, H.cell? l = some (.live refs mode body) := by
  change 0 < Own.Rc.dynCount H l at h
  unfold Own.Rc.dynCount at h
  split at h
  · next refs body hc => exact ⟨refs, .dyn, body, hc⟩
  · cases h

/-- An increment keeps the heap's size, and every cell live after it was live before it with the
same mode and body. -/
theorem inc_live_back {nc : Bool} {H H1 : Own.Heap nc} {v : Own.RVal}
    (hi : Own.Rc.inc H v 1 = some H1) :
    H1.size = H.size ∧ ∀ l r m b, H1.cell? l = some (.live r m b) →
      ∃ r0, H.cell? l = some (.live r0 m b) := by
  cases v with
  | loc l0 =>
    cases hc : H.cell? l0 with
    | none => simp [Own.Rc.inc, Own.Rc.changeCount, hc] at hi
    | some c =>
      cases c with
      | dead => simp [Own.Rc.inc, Own.Rc.changeCount, hc] at hi
      | live rc m0 b0 =>
        cases m0 with
        | static =>
          simp only [Own.Rc.inc, Own.Rc.changeCount, hc, Option.some.injEq] at hi
          subst hi; exact ⟨rfl, fun _ r _ _ h => ⟨r, h⟩⟩
        | dyn =>
          by_cases hz : rc = 0
          · simp [Own.Rc.inc, Own.Rc.changeCount, hc, hz] at hi
          · rw [Own.Rc.inc_dyn hc (by omega) 1] at hi
            cases hi
            have hl : l0 < H.size := (Array.getElem?_eq_some_iff.mp hc).1
            refine ⟨Own.Rc.setCell_size _ _ _, fun l r m b h => ?_⟩
            rw [Own.Rc.setCell_cell H l0 _ hl] at h
            by_cases hk : l0 = l
            · subst hk
              simp only [↓reduceIte, Option.some.injEq] at h
              cases h
              exact ⟨rc, hc⟩
            · simp only [hk, ↓reduceIte] at h
              exact ⟨r, h⟩
  | lit _ | ctor0 _ | erased =>
    simp only [Own.Rc.inc, Own.Rc.changeCount, Option.some.injEq] at hi
    subst hi; exact ⟨rfl, fun _ r _ _ h => ⟨r, h⟩⟩

/-- `incList` keeps the heap's size, and every cell live after it was live before it with the
same mode and body. -/
theorem incList_live_back {nc : Bool} :
    ∀ {vs : List Own.RVal} {H H' : Own.Heap nc}, Own.Plain.incList H vs = some H' →
      H'.size = H.size ∧ ∀ l r m b, H'.cell? l = some (.live r m b) →
        ∃ r0, H.cell? l = some (.live r0 m b)
  | [], H, H', h => by
    simp only [Own.Plain.incList, Option.some.injEq] at h
    subst h; exact ⟨rfl, fun _ r _ _ h => ⟨r, h⟩⟩
  | v :: vs, H, H', h => by
    simp only [Own.Plain.incList, Option.bind_eq_bind] at h
    cases hi : Own.Rc.inc H v 1 with
    | none => simp [hi] at h
    | some H1 =>
      simp only [hi, Option.bind_some] at h
      obtain ⟨hs1, hb1⟩ := inc_live_back hi
      obtain ⟨hs2, hb2⟩ := incList_live_back h
      refine ⟨hs2.trans hs1, fun l r m b hc => ?_⟩
      obtain ⟨r1, hc1⟩ := hb2 l r m b hc
      exact hb1 l r1 m b hc1

/-- **An increment keeps every recorded array kind**: it writes at most the count word of the
cell of its argument, which misses the header tag of every live cell. -/
theorem inc_arrKinds {nc : Bool} {H H1 : Own.Heap nc} {addresses : AddressMap}
    {mem mem1 : Memory} {ext : Nat → Nat} {context base bump limit : Word} {slots : List Slot}
    {lists : Nat → List Word}
    (ready : UnifiedAllocatorReady H addresses mem ext context base bump limit slots lists)
    {v : Own.RVal} {x : Word} (hv : valueWord addresses v = some x)
    (hlive : ∀ l, v = .loc l → ∃ refs mode body, H.cell? l = some (.live refs mode body))
    (hi : Own.Rc.inc H v 1 = some H1) (hstep : IncStep mem x mem1) :
    ArrKindsPreserved H H1 addresses addresses mem mem1 := by
  have hptr : Lir.Cond.holds .tnz .w64 x 1 = false → ∃ slot ∈ slots, ∃ l,
      slot.kind = .live l ∧ slot.address = x := by
    intro hev
    by_cases hnl : ∀ l, v ≠ .loc l
    · rw [Rt.Rc.Array.valueWord_nonloc_odd hv hnl] at hev; cases hev
    · obtain ⟨l, rfl⟩ : ∃ l, v = .loc l := by
        cases v with
        | loc l => exact ⟨l, rfl⟩
        | _ => exact absurd (fun _ h => by cases h) hnl
      obtain ⟨refs, mode, body, hc⟩ := hlive l rfl
      obtain ⟨slot, hs, hk, ha⟩ := live_slot ready.idle hc
      have hx : addresses l = some x := hv
      rw [ha] at hx
      exact ⟨slot, hs, l, hk, Option.some.inj hx⟩
  have hf := (IncAll.cons hstep (.nil mem1)).frame (fun y hy hev => by
    rw [List.mem_singleton] at hy
    subst hy
    obtain ⟨slot, hs, _, _, rfl⟩ := hptr hev
    have := live_slot_fit ready.idle hs
    omega)
  refine Rt.Rc.Array.memFrame_arrKindsPreserved_of_live ready (fun _ _ => rfl) hf
    (fun l refs mode body _ hc =>
      let ⟨r0, h0⟩ := (inc_live_back hi).2 l refs mode body hc
      ⟨r0, mode, body, h0⟩) ?_
  intro slot l hs _ _ k hk1 hk2 ⟨y, hy, hev, hy1, hy2⟩
  rw [List.mem_singleton] at hy
  subst hy
  obtain ⟨slot', hs', _, _, hsa'⟩ := hptr hev
  by_cases hsame : slot'.address = slot.address
  · rw [← hsa', hsame] at hy1
    omega
  · have h8 := ready.idle.slot_bytes_pos hs
    have h8' := ready.idle.slot_bytes_pos hs'
    rw [← hsa'] at hy1 hy2
    rcases ready.idle.slot_disjoint_of_ne hs' hs hsame with hd | hd <;> omega



/-- The increment wrapper (`incrementWrapper p`) on a word `x`: the increment `IncStep`
describes, then the result `1`, in one charge. -/
theorem incWrapper_returns {P : Lir.Program} {g p : Nat}
    (hg : P.funcs[g]? = some (Cfg.Rc.Native.incrementWrapper p))
    (hp : P.funcs[p]? = some Rt.Rc.Procs.inc) {mem mem' : Memory} {ctx x y : Word}
    (h : IncStep mem x mem') :
    Returns1 P g ((({} : Lir.Env).insert 0 x).insert 1 y) mem ctx 1 1 mem' := by
  have hargs : Lir.evalArgs ((({} : Lir.Env).insert 0 x).insert 1 y) [.v 0] = some [x] := by
    eval_args
  have hbind : Lir.bindParams {} Rt.Rc.Procs.inc.params [x] = some (Rt.Rc.Array.incEnv x) := by
    first | rfl | simp [Rt.Rc.Procs.inc, Lir.bindParams, Rt.Rc.Array.incEnv]; rfl
  refine Rt.Rc.Array.returns1_of_star (blk := { body := #[.call [] p [.v 0]], term := .ret [.imm 1] })
    (lbl := 0) (a := .imm 1) (env' := (({} : Lir.Env).insert 0 x).insert 1 y) hg rfl rfl rfl
    (fun rest => ?_)
  exact Rt.Rc.Array.star_call0 (c := 0) (c' := 0) hg rfl (by simp [Cfg.Rc.Native.incrementWrapper]) rfl
    hargs hp hbind
    (Rt.Rc.Array.inc_returns hp h) (.refl _)

/-- The wrapper's call of `Procs.inc` is entered after two steps from the caller's call. -/
theorem incCall_enter {lp : Lir.Program} {fn lbl pos : Nat} {F : Lir.Func} {blk : Lir.Block}
    {inc p : Nat} (hF : lp.funcs[fn]? = some F) (hb : F.blocks[lbl]? = some blk)
    (hwrap : lp.funcs[inc]? = some (Cfg.Rc.Native.incrementWrapper p))
    (hp : lp.funcs[p]? = some Rt.Rc.Procs.inc) {d x : VReg} (hpos : pos < blk.body.size)
    (hst : blk.body[pos]'hpos = .call [d] inc [.v x, .imm 3]) {ρ : Lir.Env} {w : Word}
    (hx : ρ[x]? = some w) (mem : Memory) (ctx : Word) (rest : List Lir.Frame) :
    Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn lbl pos ρ rest) 2
      { mem, ctx, stack := { fn := p, label := 0, pos := 0, env := Rt.Rc.Array.incEnv w } ::
          { fn := inc, label := 0, pos := 1, env := (({} : Lir.Env).insert 0 w).insert 1 3 } ::
          { fn, label := lbl, pos := pos + 1, env := ρ, dsts := [d] } :: rest } := by
  have ha1 : Lir.evalArgs ρ [.v x, .imm 3] = some [w, 3] := by
    simp [Lir.evalArgs, Lir.Arg.eval, hx]
  have hb1 : Lir.bindParams {} (Cfg.Rc.Native.incrementWrapper p).params [w, 3] =
      some ((({} : Lir.Env).insert 0 w).insert 1 3) := by
    simp [Cfg.Rc.Native.incrementWrapper, Lir.bindParams]
  have h1 := Rt.Rc.Array.step_call (mem := mem) (context := ctx) (rest := rest) hF hb hpos hst
    ha1 hwrap hb1
  have ha2 : Lir.evalArgs ((({} : Lir.Env).insert 0 w).insert 1 3) [.v 0] = some [w] := by
    eval_args
  have hb2 : Lir.bindParams {} Rt.Rc.Procs.inc.params [w] = some (Rt.Rc.Array.incEnv w) := by
    first | rfl | simp [Rt.Rc.Procs.inc, Lir.bindParams, Rt.Rc.Array.incEnv]; rfl
  have h2 := Rt.Rc.Array.step_call (mem := mem) (context := ctx)
    (rest := { fn, label := lbl, pos := pos + 1, env := ρ, dsts := [d] } :: rest)
    (blk := { body := #[.call [] p [.v 0]], term := .ret [.imm 1] }) (lbl := 0) (pos := 0)
    hwrap rfl (by simp) rfl ha2 hp hb2
  exact (Sem.Star.single h1).trans (Sem.Star.single h2)

/-- The register operands of a slow edge, in order, once per occurrence. -/
def regOperands : List Lir.Arg → List VReg
  | [] => []
  | .v x :: as => x :: regOperands as
  | .imm _ :: as => regOperands as

/-- The increment calls of the registers `xs`, their dummy results in `d, d + 1, …`. -/
def incCalls (inc : Nat) (d : VReg) : List VReg → List Lir.Stmt
  | [] => []
  | x :: xs => .call [d] inc [.v x, .imm 3] :: incCalls inc (d + 1) xs

section run

open IxCC.Rt.Lower

theorem incLoop_run (inc : Nat) (f : Lir.Arg → M (Option Lir.Stmt))
    (hf : ∀ (a : Lir.Arg) (st : St), (f a).run st =
      match a with
      | .v x => .ok (some (.call [st.fresh] inc [.v x, .imm 3]), { st with fresh := st.fresh + 1 })
      | .imm _ => .ok (none, st)) :
    ∀ (as : List Lir.Arg) (bs : List Lir.Stmt) (st : St),
      (List.filterMapM.loop f as bs).run st =
        .ok (bs.reverse ++ incCalls inc st.fresh (regOperands as),
          { st with fresh := st.fresh + (regOperands as).length })
  | [], bs, st => by
    simp [List.filterMapM.loop, incCalls, regOperands, StateT.run, pure, StateT.pure, Except.pure]
  | .v x :: as, bs, st => by
    simp only [List.filterMapM.loop]
    refine run_bind_of (hf (.v x) st) ?_
    simp only
    rw [incLoop_run inc f hf as]
    simp [incCalls, regOperands, Nat.add_assoc, Nat.add_comm 1]
  | .imm w :: as, bs, st => by
    simp only [List.filterMapM.loop]
    refine run_bind_of (hf (.imm w) st) ?_
    simp only
    rw [incLoop_run inc f hf as]
    simp [regOperands]

/-- **What `incOperands` emits**: one increment call per register operand occurrence, their
dummy results in fresh registers. -/
theorem incOperands_run (inc : Nat) (as : List Lir.Arg) (st : St) :
    (Rt.NatCells.incOperands inc as).run st =
      .ok (incCalls inc st.fresh (regOperands as),
        { st with fresh := st.fresh + (regOperands as).length }) := by
  unfold Rt.NatCells.incOperands List.filterMapM
  rw [incLoop_run inc _ (fun a st => by cases a <;> rfl) as [] st]
  simp

end run

theorem listRel_insert_above {addresses : AddressMap} {S : StaticSet} {d : VReg} {u : Word} :
    ∀ {xs : List VReg} {vs : List Own.RVal} {ρ : Lir.Env}, (∀ x ∈ xs, x < d) →
      ListRel (fun x v => ∃ w, ρ[x]? = some w ∧ CellWord addresses S v w) xs vs →
      ListRel (fun x v => ∃ w, (ρ.insert d u)[x]? = some w ∧ CellWord addresses S v w) xs vs
  | [], _, _, _, .nil => .nil
  | x :: _, _ :: _, ρ, hlt, .cons ⟨w, hx, hc⟩ hr =>
    .cons ⟨w, by rw [Lir.env_insert_ne _ _ (Nat.ne_of_gt (hlt x List.mem_cons_self))]; exact hx, hc⟩
      (listRel_insert_above (fun y hy => hlt y (List.mem_cons_of_mem _ hy)) hr)

/-- **The increments of a slow edge** (`incCalls` at `pos` of a block). Each register operand
holds the word of a value (`CellWord`): an immediate and a static cell are left alone, a counted
cell's count goes up by one. The owned heap moves to `Own.Plain.incList H vs` under the same
allocator invariant, the external counts gaining each value's reference, every static cell is
kept, and the registers below the dummies' `d` are kept. Otherwise the run stops with `.heap`,
which happens only when a count is saturated. -/
theorem incCalls_spec {nc : Bool} {lp : Lir.Program} {fn lbl : Nat} {F : Lir.Func}
    {blk : Lir.Block} {inc p : Nat} (hF : lp.funcs[fn]? = some F) (hb : F.blocks[lbl]? = some blk)
    (hwrap : lp.funcs[inc]? = some (Cfg.Rc.Native.incrementWrapper p))
    (hp : lp.funcs[p]? = some Rt.Rc.Procs.inc) {ctx : Word} {addresses : AddressMap}
    {S : StaticSet} {slots : List Slot} {base bump limit : Word} {lists : Nat → List Word} :
    ∀ (xs : List VReg) (vs : List Own.RVal) (d pos : Nat) (ρ : Lir.Env) (H : Own.Heap nc)
      (mem : Memory) (ext : Nat → Nat),
      (∀ i (hi : i < xs.length), blk.body[pos + i]? = some (.call [d + i] inc [.v xs[i], .imm 3])) →
      (∀ x ∈ xs, x < d) →
      ListRel (fun x v => ∃ w, ρ[x]? = some w ∧ CellWord addresses S v w) xs vs →
      (∀ v ∈ vs, Own.Rc.CanDup H v) →
      UnifiedAllocatorReady H addresses mem ext ctx base bump limit slots lists →
      StaticNatCells mem S → StaticHome slots S →
      (∃ H' mem' ρ' c, Own.Plain.incList H vs = some H' ∧
        UnifiedAllocatorReady H' addresses mem' (fun l => ext l + Own.Rc.refsIn l vs) ctx base bump
          limit slots lists ∧
        StaticNatCells mem' S ∧ ArrKindsPreserved H H' addresses addresses mem mem' ∧
        (∀ y, y < d → ρ'[y]? = ρ[y]?) ∧
        ∀ rest, Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn lbl pos ρ rest) c
          (Lir.atState mem' ctx fn lbl (pos + xs.length) ρ' rest)) ∨
      ∀ rest, ∃ c, ∀ clock, Sem.Reaches (Lir.semStep lp) (Lir.atState mem ctx fn lbl pos ρ rest)
        (clock + c) (.resource .heap)
  | [], vs, _, pos, ρ, H, mem, ext, _, _, hvals, _, ready, hS, _ => by
    cases hvals
    have he : (fun l => ext l + Own.Rc.refsIn l []) = ext := funext fun l => by
      simp [Own.Rc.refsIn]
    refine .inl ⟨H, mem, ρ, 0, rfl, he ▸ ready, hS, Rt.Rc.Array.ArrKindsPreserved.refl _ _ _, fun _ _ => rfl, fun rest => ?_⟩
    exact .refl _
  | x :: xs, vs, d, pos, ρ, H, mem, ext, hbody, hfresh, hvals, hdup, ready, hS, home => by
    obtain ⟨v, vs', hxv, hrest, rfl⟩ : ∃ v vs', (∃ w, ρ[x]? = some w ∧ CellWord addresses S v w) ∧
        ListRel (fun x v => ∃ w, ρ[x]? = some w ∧ CellWord addresses S v w) xs vs' ∧
        vs = v :: vs' := by
      cases hvals with
      | cons h1 h2 => exact ⟨_, _, h1, h2, rfl⟩
    obtain ⟨w, hx, hcw⟩ := hxv
    have h0 := hbody 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at h0
    obtain ⟨hpos, hst⟩ := Array.getElem?_eq_some_iff.mp h0
    have hdv : Own.Rc.CanDup H v := hdup v List.mem_cons_self
    have cont : ∀ (H1 : Own.Heap nc) (mem1 : Memory), IncStep mem w mem1 →
        Own.Rc.inc H v 1 = some H1 →
        UnifiedAllocatorReady H1 addresses mem1 (fun l => ext l + Own.Rc.refsIn l [v]) ctx base
          bump limit slots lists →
        StaticNatCells mem1 S → ArrKindsPreserved H H1 addresses addresses mem mem1 →
        (∃ H' mem' ρ' c, Own.Plain.incList H (v :: vs') = some H' ∧
          UnifiedAllocatorReady H' addresses mem' (fun l => ext l + Own.Rc.refsIn l (v :: vs')) ctx
            base bump limit slots lists ∧
          StaticNatCells mem' S ∧ ArrKindsPreserved H H' addresses addresses mem mem' ∧
          (∀ y, y < d → ρ'[y]? = ρ[y]?) ∧
          ∀ rest, Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn lbl pos ρ rest) c
            (Lir.atState mem' ctx fn lbl (pos + (x :: xs).length) ρ' rest)) ∨
        ∀ rest, ∃ c, ∀ clock, Sem.Reaches (Lir.semStep lp)
          (Lir.atState mem ctx fn lbl pos ρ rest) (clock + c) (.resource .heap) := by
      intro H1 mem1 hstep hinc ready1 hS1 hk1
      have ha1 : Lir.evalArgs ρ [.v x, .imm 3] = some [w, 3] := by
        simp [Lir.evalArgs, Lir.Arg.eval, hx]
      have hb1 : Lir.bindParams {} (Cfg.Rc.Native.incrementWrapper p).params [w, 3] =
          some ((({} : Lir.Env).insert 0 w).insert 1 3) := by
        simp [Cfg.Rc.Native.incrementWrapper, Lir.bindParams]
      have hstar1 : ∀ rest, Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn lbl pos ρ rest)
          (1 + 0 + 1) (Lir.atState mem1 ctx fn lbl (pos + 1) (ρ.insert d 1) rest) := fun rest =>
        Rt.Rc.Array.star_call1 hF hb hpos hst ha1 hwrap hb1 (incWrapper_returns hwrap hp hstep)
          (.refl _)
      have hbody' : ∀ i (hi : i < xs.length), blk.body[pos + 1 + i]? =
          some (.call [d + 1 + i] inc [.v xs[i], .imm 3]) := by
        intro i hi
        have := hbody (i + 1) (by simp; omega)
        rw [show pos + 1 + i = pos + (i + 1) by omega, show d + 1 + i = d + (i + 1) by omega]
        simpa using this
      rcases incCalls_spec hF hb hwrap hp xs vs' (d + 1) (pos + 1) (ρ.insert d 1) H1 mem1
          (fun l => ext l + Own.Rc.refsIn l [v]) hbody'
          (fun y hy => Nat.lt_succ_of_lt (hfresh y (List.mem_cons_of_mem _ hy)))
          (listRel_insert_above (fun y hy => hfresh y (List.mem_cons_of_mem _ hy)) hrest)
          (fun u hu => canDup_inc_keep (hdup u (List.mem_cons_of_mem _ hu)) hinc) ready1 hS1 home
        with ⟨H', mem', ρ', c, hlist, ready', hS', hk', hkeep, hstar⟩ | hfail
      · have he : (fun l => (fun l => ext l + Own.Rc.refsIn l [v]) l + Own.Rc.refsIn l vs') =
            (fun l => ext l + Own.Rc.refsIn l (v :: vs')) := funext fun l => by
          simp only [Own.Rc.refsIn]; omega
        refine .inl ⟨H', mem', ρ', 1 + 0 + 1 + c, ?_, he ▸ ready', hS', ?_, fun y hy => ?_,
          fun rest => ?_⟩
        · simp [Own.Plain.incList, hinc, hlist]
        · intro l refs mode body k hl hc hk
          obtain ⟨hs1, -⟩ := inc_live_back hinc
          obtain ⟨r1, hc1⟩ := (incList_live_back hlist).2 l refs mode body hc
          exact hk' l refs mode body k (by rw [hs1]; exact hl) hc (hk1 l r1 mode body k hl hc1 hk)
        · rw [hkeep y (Nat.lt_succ_of_lt hy)]
          exact Lir.env_insert_ne _ _ (Nat.ne_of_gt hy)
        · have hp' : pos + 1 + xs.length = pos + (x :: xs).length := by simp; omega
          rw [← hp']
          exact (hstar1 rest).trans (hstar rest)
      · refine .inr fun rest => ?_
        obtain ⟨c2, h2⟩ := hfail rest
        exact ⟨c2 + (1 + 0 + 1), fun clock => by
          rw [← Nat.add_assoc]; exact Sem.Reaches.star (hstar1 rest) (h2 clock)⟩
    rcases hcw with hvw | ⟨n, rfl, hge, hSw⟩
    · rcases ready.inc_or_fails hp hvw hdv with ⟨H1, mem1, hinc, hstep, ready1, _, _⟩ | hfail
      · exact cont H1 mem1 hstep hinc ready1 (StaticNatCells.of_incStep ready.idle hS home hvw
          (fun l hl => canDup_live (hl ▸ hdv)) hstep)
          (inc_arrKinds ready hvw (fun l hl => canDup_live (hl ▸ hdv)) hinc hstep)
      · exact .inr fun rest => ⟨2, fun clock => Sem.Reaches.star
          (incCall_enter hF hb hwrap hp hpos hst hx mem ctx rest) (hfail _ clock)⟩
    · obtain ⟨limbs, hc⟩ := hS w n hSw
      have hev : Lir.Cond.holds .tnz .w64 w 1 = false := by
        simp [Lir.Cond.holds, hc.view.even]
      have hload : Lir.loadWord mem .w32 .zero (w + 4) = some (UInt64.ofNat Rt.immortalRc) :=
        hc.count.load (by decide)
      have hstep : IncStep mem w mem :=
        .inr (.inl ⟨_, hev, hload, by decide, rfl⟩)
      have hinc : Own.Rc.inc H (.lit (.nat n)) 1 = some H := by
        simp [Own.Rc.inc, Own.Rc.changeCount]
      have he : ext = (fun l => ext l + Own.Rc.refsIn l [.lit (.nat n)]) := funext fun l => by
        simp [Own.Rc.refsIn]
      exact cont H mem hstep hinc (he ▸ ready) hS (Rt.Rc.Array.ArrKindsPreserved.refl _ _ _)

/-! ## `ensureUnique` on a natural's word -/

section ensure

open IxCC.Rt.Rc.Array IxCC.Lir

/-- **`ensureUnique` keeps an immediate or a leaf cell of one reference** (`wrapEnsureUniqFunc`,
blocks 0 and 1): the word comes back unchanged, the memory untouched, with no charge. -/
theorem ensureUniq_keep {P : Lir.Program} {t : ArrStaticFns} {k : ElemKind} {fn : Nat}
    (hfn : P.funcs[fn]? = some (Cfg.Rc.ArrayUniq.wrapEnsureUniqFunc t k)) {mem : Memory}
    {ctx w : Word} {n : Nat} (hrep : NatRep mem n w)
    (hone : 2 ^ 63 ≤ n → ∃ cls cap limbs, IxCC.Rt.BigNat.NatLeafCell mem w 1 cls cap limbs n) :
    Returns1 P fn (({} : Lir.Env).insert 0 w) mem ctx 0 w mem := by
  rcases hrep with ⟨hlt, rfl⟩ | ⟨hge, _⟩
  · have hodd : Lir.Cond.holds .tnz .w64 (UInt64.ofNat (2 * n + 1)) 1 = true := by
      have h1 := IxCC.Rt.BigNat.natWord_low_bit (natWord_of_lt hlt)
      simp only [Lir.Cond.holds, IxCC.Rt.Proof.truncate_w64, h1]
      decide
    exact returns1_of_star (lbl := 3)
      (env' := (({} : Lir.Env).insert 0 (UInt64.ofNat (2 * n + 1))).insert 4
        (UInt64.ofNat (2 * n + 1))) hfn rfl rfl (by arg_eval) fun rest =>
      star_br_true_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hodd
        (evalArgs1 (by arg_eval)) rfl rfl (.refl _)
  · obtain ⟨cls, cap, limbs, hc⟩ := hone hge
    have heven : Lir.Cond.holds .tnz .w64 w 1 = false := hc.cell.shell.pointer_branch
    refine returns1_of_star (lbl := 3)
      (env' := ((({} : Lir.Env).insert 0 w).insert 1 0).insert 4 w) hfn rfl rfl (by arg_eval)
      fun rest => ?_
    refine star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) heven rfl rfl rfl ?_
    refine star_assign hfn rfl (by body_pos) rfl
      (rhs_load_eval (cellAddr_eval_4 (by env_lookup)) hc.cell.shell.count_load) ?_
    exact star_br_true_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) (by decide)
      (evalArgs1 (by arg_eval)) rfl rfl (.refl _)

end ensure

end IxCC.Cfg.Rc.Proof.Array.Cells

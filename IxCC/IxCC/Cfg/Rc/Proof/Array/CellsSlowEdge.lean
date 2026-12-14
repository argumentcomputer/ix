import IxCC.Cfg.Rc.Proof.Array.CellsUniq
import IxCC.Cfg.Rc.Proof.Array.CellsSlowHeap
import IxCC.Cfg.Rc.Proof.Physical.ReuseWrappers

/-! # The slow block of a `Nat` primitive in the cell layout (`IxCC.Cfg.Rc.Proof.Array.Cells`)

The cold block `Rt.NatCells.slowBlock` emits for a `Nat` primitive whose operands may be cells:
the increments of its register operands (`incCalls`), the call of the primitive's library entry,
the call of the packed `w64` `ensureUnique` wrapper on the entry's result, and the jump to the
join with the unique result.

The library entry is a premise (`EntryOk`): what it does to the owned heap is stated as heap
equations (`EntryHeap`), discharged per entry. With it the block computes the model's placement
of the primitive's natural (`Own.Plain.placeNat`) on the heap before the increments: every
operand is back at its count, and the result is an immediate below `2^63` or a fresh leaf cell of
one reference. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Rt IxCC.Rt.Proof
open IxCC.Rt.Rc.Procs (AddressMap valueWord Slot SlotKind)
open IxCC.Rt.Rc.Array
open IxCC.Lir (Word VReg)
open IxCC.X86 (Memory)

/-! ## Heap facts -/

/-- `Array.getElem?_push` without classical reasoning. -/
theorem getElem?_push_cases {α : Type} (xs : Array α) (x : α) (i : Nat) :
    (xs.push x)[i]? = if i = xs.size then some x else xs[i]? := by
  rcases Nat.lt_trichotomy i xs.size with h | rfl | h
  · rw [Array.getElem?_push_lt h]
    simp only [Nat.ne_of_lt h, ↓reduceIte, Array.getElem?_eq_getElem h]
  · rw [Array.getElem?_push_size]
    simp only [↓reduceIte]
  · have hne : i ≠ xs.size := by omega
    rw [Array.getElem?_eq_none (by rw [Array.size_push]; omega), Array.getElem?_eq_none (by omega)]
    simp only [hne, ↓reduceIte]

/-- Raising a cell's count, allocating, then restoring the cell is the allocation alone. -/
theorem setCell_alloc_setCell {nc : Bool} {H : Own.Heap nc} {l : Nat} {c c' : Own.Cell}
    (hc : H.cell? l = some c) (pol : Own.AllocPol) (b : Own.Body) :
    Own.Rc.setCell ((Own.Rc.setCell H l c').alloc pol b).2 l c = (H.alloc pol b).2 := by
  have hl := Own.Proof.cell?_some hc
  rcases H with ⟨cells⟩
  simp only [Own.Heap.cell?] at hc
  simp only [Own.Heap.size] at hl
  simp only [Own.Rc.setCell, Own.Heap.alloc, Own.Heap.mk.injEq]
  apply Array.ext_getElem?
  intro i
  simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, getElem?_push_cases,
    Array.size_setIfInBounds, Array.size_push]
  by_cases hi : l = i
  · subst hi
    rw [Array.getElem?_eq_getElem hl] at hc
    simp only [↓reduceIte, show l < cells.size + 1 by omega,
      Nat.ne_of_lt hl, Array.getElem?_eq_getElem hl]
    exact congrArg some (Option.some.inj hc).symm
  · simp only [hi, ↓reduceIte]

/-- A literal's increment leaves the heap. -/
theorem incList_lit {nc : Bool} (H : Own.Heap nc) (k : Nat) (vs : List Own.RVal) :
    Own.Plain.incList H (.lit (.nat k) :: vs) = Own.Plain.incList H vs := by
  simp [Own.Plain.incList, Own.Rc.inc, Own.Rc.changeCount]


theorem placeNat_small {nc : Bool} (H : Own.Heap nc) {n : Nat} (h : n < 2 ^ 63) :
    Own.Plain.placeNat H n = (.lit (.nat n), H) := by
  simp [Own.Plain.placeNat, Own.natCellMin, h]

theorem placeNat_big {nc : Bool} (H : Own.Heap nc) {n : Nat} (h : 2 ^ 63 ≤ n) :
    Own.Plain.placeNat H n = (.loc H.size, (H.alloc .rc (Own.natBody n)).2) := by
  simp only [Own.Plain.placeNat, Own.natCellMin, Nat.not_lt.mpr h, ↓reduceIte]
  rfl

/-- `incList` on an ordered heap keeps every live cell live, with its mode and body. -/
theorem incList_live_fwd {nc : Bool} {H H1 : Own.Heap nc} {vs : List Own.RVal}
    (hok : Own.Rc.HeapOk H) (h : Own.Plain.incList H vs = some H1) {l r : Nat} {m : Own.OMode}
    {b : Own.Body} (hc : H.cell? l = some (.live r m b)) :
    ∃ r1, H1.cell? l = some (.live r1 m b) := by
  have h1 := (incList_cell_exact h hok).2 l
  rw [hc] at h1
  cases m with
  | dyn => exact ⟨_, h1⟩
  | static => exact ⟨_, h1⟩

/-- The model's placement of a natural keeps the heap's cells and adds at most a leaf cell. -/
theorem placeNat_cells {nc : Bool} {H H'' : Own.Heap nc} {n : Nat} {r : Own.RVal}
    (h : Own.Plain.placeNat H n = (r, H'')) :
    H.size ≤ H''.size ∧ (∀ l, l < H.size → H''.cell? l = H.cell? l) ∧
    ∀ l rc m b, H''.cell? l = some (.live rc m b) → H.size ≤ l → b = Own.natBody n := by
  by_cases hn : n < 2 ^ 63
  · rw [placeNat_small H hn] at h
    cases h
    exact ⟨Nat.le_refl _, fun _ _ => rfl, fun l _ _ _ hc hl =>
      absurd (Own.Proof.cell?_some hc) (Nat.not_lt.mpr hl)⟩
  · rw [placeNat_big H (Nat.le_of_not_lt hn)] at h
    cases h
    have hs := Own.Proof.alloc_size .rc H (Own.natBody n)
    refine ⟨by omega, (Own.Proof.Ext.alloc .rc H _).2, fun l rc m b hc hl => ?_⟩
    have hlt := Own.Proof.cell?_some hc
    have hl' : l = H.size := by omega
    subst hl'
    rw [Own.Proof.alloc_cell] at hc
    cases hc
    rfl

/-! ## The library entry -/

/-- **What a library entry does to the owned heap**, from `H0`, the heap before the slow edge's
increments, to `H'`, given that it releases every argument's extra reference: its result `rv`
(word `rw`, natural `n`) is in canonical form, and is one of

* an immediate below `2^63`, the heap `H0`;
* a fresh leaf cell of one reference at the fresh location, the heap `H0` with it allocated;
* an existing counted leaf cell of `n` (an argument returned), its count one above its count in
  `H0`;
* from `2^63` on, a static leaf cell of `n` in `S`, the heap `H0`.

A natural below `2^63` is never a cell and a cell never holds one: the entry's result is
normalised. -/
def EntryHeap (H0 : Own.Heap true) (S : StaticSet) (addresses' : AddressMap) (n : Nat)
    (rv : Own.RVal) (rw : Word) (H' : Own.Heap true) : Prop :=
  (n < 2 ^ 63 ∧ rv = .lit (.nat n) ∧ rw = UInt64.ofNat (2 * n + 1) ∧ H' = H0) ∨
  (2 ^ 63 ≤ n ∧ rv = .loc H0.size ∧ addresses' H0.size = some rw ∧
    H' = (H0.alloc .rc (Own.natBody n)).2) ∨
  (∃ l rc, H0.cell? l = some (.live rc .dyn (Own.natBody n)) ∧ rv = .loc l ∧
    addresses' l = some rw ∧ H' = Own.Rc.setCell H0 l (.live (rc + 1) .dyn (Own.natBody n))) ∨
  (2 ^ 63 ≤ n ∧ rv = .lit (.nat n) ∧ S rw n ∧ H' = H0)

/-- `EntryHeap`'s outcomes keep every live cell of `H0` live, with its mode and body. -/
theorem EntryHeap.live_fwd {H0 H' : Own.Heap true} {S : StaticSet} {addresses' : AddressMap}
    {n : Nat} {rv : Own.RVal} {rw : Word} (heh : EntryHeap H0 S addresses' n rv rw H')
    {l r : Nat} {m : Own.OMode} {b : Own.Body} (hc : H0.cell? l = some (.live r m b)) :
    H0.size ≤ H'.size ∧ ∃ r', H'.cell? l = some (.live r' m b) := by
  have hl := Own.Proof.cell?_some hc
  rcases heh with ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩ | ⟨l0, rc, hc0, -, -, rfl⟩ | ⟨-, -, -, rfl⟩
  · exact ⟨Nat.le_refl _, r, hc⟩
  · refine ⟨by have := Own.Proof.alloc_size .rc H0 (Own.natBody n); omega, r, ?_⟩
    rw [(Own.Proof.Ext.alloc .rc H0 _).2 l hl]; exact hc
  · have hl0 := Own.Proof.cell?_some hc0
    refine ⟨Nat.le_of_eq (Own.Rc.setCell_size H0 l0 _).symm, ?_⟩
    rw [Own.Rc.setCell_cell H0 l0 _ hl0]
    by_cases hk : l0 = l
    · subst hk
      rw [hc] at hc0
      cases hc0
      exact ⟨r + 1, by simp⟩
    · simp only [hk, ↓reduceIte]; exact ⟨r, hc⟩
  · exact ⟨Nat.le_refl _, r, hc⟩

/-- **The premise on the library entry `g` of `op`.** Called on the words `ws` of argument values
`vs` holding the naturals `ns`, each value's reference owned by the entry (the owned heap is
`incList H0 vs` and the external counts carry `vs`), from a heap state of the slow edge
(`SlowHeap`): `g` binds its parameters and either returns the word `rw` of a value `rv` holding
`op`'s natural `n`, owned by the caller, after which the heap is one of `EntryHeap`'s four
outcomes on `H0` and the run is a `SlowStep` from the entry's start (the heap state again, every
live cell at its address and with its array kind, the static set grown at most); or it stops with
`.heap`.

It assumes that the entry's results are canonical (`EntryHeap`): an immediate below `2^63`, a
cell only from `2^63` on. -/
def EntryOk (P : Lir.Program) (g : Nat) (op : Lam.Prim) (ok : Own.Body → Prop) : Prop :=
  ∀ (H0 H1 : Own.Heap true) (addresses : AddressMap) (mem : Memory) (ext : Nat → Nat)
    (ctx base bump limit : Word) (regionBytes : Nat) (slots : List Slot)
    (lists : Nat → List Word) (S : StaticSet)
    (vs : List Own.RVal) (ws : List Word) (ns : List Nat) (n : Nat),
    ListRel (CellWord addresses S) vs ws →
    Own.Plain.natArgsIn H0 vs = some ns → op.sem ns = some (.nat n) →
    Own.Rc.HeapOk H0 → Own.Plain.incList H0 vs = some H1 →
    SlowHeap ok H1 addresses mem (fun k => ext k + Own.Rc.refsIn k vs) ctx base bump limit
      regionBytes slots lists S →
    ∃ gF env, P.funcs[g]? = some gF ∧ Lir.bindParams {} gF.params ws = some env ∧
      ((∃ rw mem' H' addresses' rv bump' slots' lists' S' c,
        Returns1 P g env mem ctx c rw mem' ∧
        SlowStep ok H1 addresses mem S H' addresses' mem' (fun k => ext k + Own.Rc.refsIn k [rv])
          ctx base bump' limit regionBytes slots' lists' S' ∧
        EntryHeap H0 S' addresses' n rv rw H') ∨
      ∀ rest, ∃ c, ∀ clock, Sem.Reaches (Lir.semStep P)
        (Lir.State.mk mem ctx ({ fn := g, label := 0, pos := 0, env } :: rest)) (clock + c)
        (.resource .heap))

/-! ## The entry's result made unique -/

/-- **`ensureUnique` on an entry's result** (`wrapEnsureUniqFunc t (.packed .w64)`): from any of
`EntryHeap`'s outcomes it returns the word `uw` of the model's placement of `n` on `H0`
(`Own.Plain.placeNat`): the immediate below `2^63`, a fresh leaf cell of one reference at
`H0.size` from `2^63` on. An argument the entry returned is copied and its count goes back to its
count in `H0`; a static cell is copied. Addresses below `H0.size` are kept, and so are the
static cells, each still in its reserved slot. Or the run stops with `.heap`. -/
theorem entryResult_unique {P : Lir.Program} {t : ArrStaticFns}
    {wrapId : ElemKind → Src.ArrOp → Option Lir.FunId} {ll : ListLayout}
    (hok : ArrWrapperOk P t wrapId ll) {fn : Nat}
    (hfn : P.funcs[fn]? = some (Cfg.Rc.ArrayUniq.wrapEnsureUniqFunc t (.packed .w64)))
    {H0 H' : Own.Heap true} {addresses' : AddressMap} {mem' : Memory} {ext : Nat → Nat}
    {ctx base bump limit : Word} {slots : List Slot} {lists : Nat → List Word} {S : StaticSet}
    {n : Nat} {rv : Own.RVal} {rw : Word}
    (h : UnifiedAllocatorReady H' addresses' mem' (fun k => ext k + Own.Rc.refsIn k [rv]) ctx base
      bump limit slots lists)
    (hHok : Own.Rc.HeapOk H0) (hS : StaticNatCells mem' S) (home : StaticHome slots S)
    (heh : EntryHeap H0 S addresses' n rv rw H') :
    (∃ uw mem'' r H'' addresses'' bump'' slots'' lists'' c,
      Returns1 P fn (({} : Lir.Env).insert 0 rw) mem' ctx c uw mem'' ∧
      Own.Plain.placeNat H0 n = (r, H'') ∧
      UnifiedAllocatorReady H'' addresses'' mem'' (fun k => ext k + Own.Rc.refsIn k [r]) ctx base
        bump'' limit slots'' lists'' ∧
      valueWord addresses'' r = some uw ∧
      (∀ l, l < H0.size → addresses'' l = addresses' l) ∧
      NatRep mem'' n uw ∧
      ((n < 2 ^ 63 ∧ uw = UInt64.ofNat (2 * n + 1)) ∨
        ∃ cls cap limbs, BigNat.NatLeafCell mem'' uw 1 cls cap limbs n) ∧
      StaticNatCells mem'' S ∧ StaticHome slots'' S ∧
      ArrKindsPreserved H' H'' addresses' addresses'' mem' mem'') ∨
    ∀ rest, ∃ c, ∀ clock, Sem.Reaches (Lir.semStep P)
      (Lir.State.mk mem' ctx ({ fn, label := 0, pos := 0, env := ({} : Lir.Env).insert 0 rw } ::
        rest)) (clock + c) (.resource .heap) := by
  rcases heh with ⟨hlt, rfl, rfl, rfl⟩ | ⟨hge, rfl, haddr, rfl⟩ |
      ⟨l, rc, hc0, rfl, haddr, rfl⟩ | ⟨hge, rfl, hSw, rfl⟩
  · exact .inl ⟨_, mem', .lit (.nat n), H', addresses', bump, slots, lists, 0,
      ensureUniq_keep hfn (.inl ⟨hlt, rfl⟩) (fun hge => absurd hge (by omega)),
      placeNat_small H' hlt, h, by simp [valueWord, natWord_of_lt hlt], fun _ _ => rfl,
      .inl ⟨hlt, rfl⟩, .inl ⟨hlt, rfl⟩, hS, home, ArrKindsPreserved.refl _ _ _⟩
  · have hcell : (H0.alloc .rc (Own.natBody n)).2.cell? H0.size =
        some (.live 1 .dyn (Own.natBody n)) := Own.Proof.alloc_cell .rc H0 _
    have hn : (Own.RVal.loc H0.size).natIn (H0.alloc .rc (Own.natBody n)).2 = some n := by
      simp only [Own.RVal.natIn, hcell]
      exact Own.natCell?_natBody hge
    rcases natIn_word h (show valueWord addresses' (.loc H0.size) = some rw from haddr) hn with
        ⟨hlt, _⟩ |
        ⟨l, refs, slot, cap, limbs, hv, hc, -, -, -, hwq, hleaf⟩
    · omega
    · cases hv
      rw [hcell] at hc
      cases hc
      subst hwq
      exact .inl ⟨_, mem', .loc H0.size, _, addresses', bump, slots, lists, 0,
        ensureUniq_keep hfn (.inr ⟨hge, _, NatLeafCell.view hleaf⟩) (fun _ => ⟨_, _, _, hleaf⟩),
        placeNat_big H0 hge, h, haddr, fun _ _ => rfl, .inr ⟨hge, _, NatLeafCell.view hleaf⟩,
        .inr ⟨_, _, _, hleaf⟩, hS, home, ArrKindsPreserved.refl _ _ _⟩
  · have hl := Own.Proof.cell?_some hc0
    have hrc : 0 < rc := (hHok l rc .dyn _ hc0).2.1
    have hcell : (Own.Rc.setCell H0 l (.live (rc + 1) .dyn (Own.natBody n))).cell? l =
        some (.live (rc + 1) .dyn (Own.natBody n)) := by
      rw [Own.Rc.setCell_cell H0 l _ hl l]; simp
    have hsz : (Own.Rc.setCell H0 l (.live (rc + 1) .dyn (Own.natBody n))).size = H0.size :=
      Own.Rc.setCell_size H0 l _
    rcases ensureUniq_shared hok hfn h (Own.Rc.heapOk_set_count hHok hc0 (by omega)) hS home hcell
        (by omega) haddr with
      ⟨u, mem'', bump'', slots'', lists'', c, -, hret, hready, ⟨cls, cap, limbs, hleaf⟩, hS'', hH'',
        hkinds⟩ |
        hfail
    · have hge : 2 ^ 63 ≤ n := hleaf.ge
      rw [Nat.add_sub_cancel, setCell_alloc_setCell hc0, hsz] at hready hkinds
      refine .inl ⟨u, mem'', .loc H0.size, _, _, bump'', slots'', lists'', c, hret,
        placeNat_big H0 hge, hready, placeAddr_new _ _ _, fun k hk => ?_,
        .inr ⟨hge, _, NatLeafCell.view hleaf⟩, .inr ⟨_, _, _, hleaf⟩, hS'', hH'', hkinds⟩
      simp [placeAddr, Nat.ne_of_lt hk]
    · exact .inr hfail
  · have hext : (fun k => ext k + Own.Rc.refsIn k [.lit (.nat n)]) = ext := funext fun k => by
      simp [Own.Rc.refsIn]
    rcases ensureUniq_static hok hfn (h.congr_external hext) hHok hS home hSw with
      ⟨u, mem'', bump'', slots'', lists'', c, hret, hready, ⟨cls, cap, limbs, hleaf⟩, hS'', hH'',
        hkinds⟩ | hfail
    · refine .inl ⟨u, mem'', .loc H'.size, _, _, bump'', slots'', lists'', c, hret,
        placeNat_big H' hge, hready, placeAddr_new _ _ _, fun k hk => ?_,
        .inr ⟨hge, _, NatLeafCell.view hleaf⟩, .inr ⟨_, _, _, hleaf⟩, hS'', hH'', hkinds⟩
      simp [placeAddr, Nat.ne_of_lt hk]
    · exact .inr hfail

/-! ## The block -/

/-- An operand of a slow edge and the value it holds: a register holding the value's word, or an
immediate operand holding a literal's word. -/
def SlowArg (ρ : Lir.Env) (addresses : AddressMap) (S : StaticSet) : Lir.Arg → Own.RVal → Prop
  | .v x, v => ∃ w, ρ[x]? = some w ∧ CellWord addresses S v w
  | .imm w, v => (∃ k, v = .lit (.nat k)) ∧ CellWord addresses S v w

/-- The operands' words and the values of the register operands: increments of the register
operands' values are the increments of all the values. -/
theorem slowArgs_split {ρ : Lir.Env} {addresses : AddressMap} {S : StaticSet} :
    ∀ {as : List Lir.Arg} {vs : List Own.RVal}, ListRel (SlowArg ρ addresses S) as vs →
      ∃ ws rvs, Lir.evalArgs ρ as = some ws ∧ ListRel (CellWord addresses S) vs ws ∧
        ListRel (fun x v => ∃ w, ρ[x]? = some w ∧ CellWord addresses S v w) (regOperands as) rvs ∧
        (∀ v ∈ rvs, v ∈ vs) ∧
        (∀ H : Own.Heap true, Own.Plain.incList H vs = Own.Plain.incList H rvs) ∧
        ∀ l, Own.Rc.refsIn l vs = Own.Rc.refsIn l rvs
  | [], [], .nil => ⟨[], [], rfl, .nil, .nil, by simp, fun _ => rfl, fun _ => rfl⟩
  | .v x :: _, v :: _, .cons ⟨w, hx, hc⟩ hr => by
    obtain ⟨ws, rvs, he, hw, hreg, hsub, hinc, hrefs⟩ := slowArgs_split hr
    refine ⟨w :: ws, v :: rvs, ?_, .cons hc hw, .cons ⟨w, hx, hc⟩ hreg, ?_, ?_, ?_⟩
    · simp only [Lir.evalArgs] at he ⊢
      simp [Lir.Arg.eval, hx, he]
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hsub u hu)
    · intro H
      cases h : Own.Rc.inc H v 1 <;> simp [Own.Plain.incList, h, hinc]
    · intro l
      simp [Own.Rc.refsIn, hrefs]
  | .imm w :: _, v :: _, .cons ⟨⟨k, hk⟩, hc⟩ hr => by
    subst hk
    obtain ⟨ws, rvs, he, hw, hreg, hsub, hinc, hrefs⟩ := slowArgs_split hr
    refine ⟨w :: ws, rvs, ?_, .cons hc hw, hreg, fun u hu => List.mem_cons_of_mem _ (hsub u hu),
      fun H => by rw [incList_lit, hinc], fun l => by simp [Own.Rc.refsIn, hrefs]⟩
    simp only [Lir.evalArgs] at he ⊢
    simp [Lir.Arg.eval, he]

theorem mem_regOperands {x : VReg} : ∀ {as : List Lir.Arg}, x ∈ regOperands as → .v x ∈ as
  | [], h => by simp [regOperands] at h
  | .v y :: as, h => by
    simp only [regOperands, List.mem_cons] at h
    rcases h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_regOperands h)
  | .imm _ :: as, h => List.mem_cons_of_mem _ (mem_regOperands (as := as) h)

theorem incCalls_length (inc d : Nat) : ∀ xs : List VReg, (incCalls inc d xs).length = xs.length
  | [] => rfl
  | _ :: xs => by simp [incCalls, incCalls_length inc (d + 1) xs]

theorem incCalls_getElem (inc : Nat) : ∀ (xs : List VReg) (d i : Nat) (hi : i < xs.length),
    (incCalls inc d xs)[i]? = some (.call [d + i] inc [.v xs[i], .imm 3])
  | _ :: _, _, 0, _ => by simp [incCalls]
  | _ :: xs, d, i + 1, hi => by
    simp only [incCalls, List.getElem?_cons_succ, List.getElem_cons_succ]
    rw [incCalls_getElem inc xs (d + 1) i (by simpa using hi), Nat.add_right_comm, Nat.add_assoc]

/-- Operands reading registers below `sup` evaluate alike in environments agreeing below it. -/
theorem evalArgs_agree {sup : Nat} {ρ ρ' : Lir.Env} (hag : ∀ y, y < sup → ρ'[y]? = ρ[y]?) :
    ∀ {as : List Lir.Arg}, (∀ a ∈ as, ArgReads sup a) → Lir.evalArgs ρ' as = Lir.evalArgs ρ as
  | [], _ => rfl
  | a :: as, h => by
    have ih := evalArgs_agree hag (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp only [Lir.evalArgs] at ih ⊢
    have ha : a.eval ρ' = a.eval ρ := by
      cases a with
      | v y => exact hag y (h _ List.mem_cons_self y rfl)
      | imm _ => rfl
    simp [List.mapM_cons, ha, ih]

section run

open IxCC.Rt.Lower

/-- The lowering state after a slow block with an entry, an increment and a `unique` wrapper. -/
def slowSt (st : St) (inc g uq : Nat) (as : List Lir.Arg) (join : Nat) : St :=
  { st with
    done := st.done.insert st.next
      { body := incCalls inc st.fresh (regOperands as) ++
          [.call [st.fresh + (regOperands as).length] g as,
           .call [st.fresh + (regOperands as).length + 1] uq
             [.v (st.fresh + (regOperands as).length)]]
        term := .jump ⟨.loc join, [.v (st.fresh + (regOperands as).length + 1)]⟩, cold := true }
    next := st.next + 1
    fresh := st.fresh + (regOperands as).length + 2 }

theorem slowBlock_run (Sl : Rt.NatCells.NatSlow) (op : Lam.Prim) (as : List Lir.Arg) (join : Nat)
    {g inc uq : Nat} (hg : Sl.entry op = some g) (hi : Sl.inc = some inc)
    (hu : Sl.unique = some uq) (st : St) :
    (Rt.NatCells.slowBlock Sl op as join).run st = .ok (st.next, slowSt st inc g uq as join) := by
  simp only [Rt.NatCells.slowBlock, hg, hi, hu]
  refine run_bind_of (incOperands_run inc as st) ?_
  iterate 4 (refine run_bind_of (by rfl) ?_; try dsimp only)
  rfl

end run

section block

open IxCC.Rt.Lower
open IxCC.Src (NatMap)

/-- **The slow block of a `Nat` primitive with a natural result** (`Rt.NatCells.slowBlock`, with an
entry `g` satisfying `EntryOk`, the increment wrapper and the packed `w64` `ensureUnique`
wrapper). From its first statement, with the operands `as` holding the values `vs` (naturals
`ns`) of the heap `H0`, the run reaches the join with a word `uw` of `op`'s natural `n` in its
parameter: the heap is the model's placement of `n` on `H0` (`Own.Plain.placeNat`), so every
operand is back at its count; `uw` is the immediate below `2^63` or a fresh leaf cell of one
reference owned by the caller; addresses of `H0`'s live cells, registers below the block's first
fresh register other than the join's parameter, and the static cells are kept,
each still in its reserved slot. Or the run stops with `.heap`: a saturated count, or the entry or
the copy stopping with `.heap`. -/
theorem slowBlock_spec {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat} {F : Lir.Func}
    {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {Sl : Rt.NatCells.NatSlow} {op : Lam.Prim} {as : List Lir.Arg} {join : Nat} {st st' : St}
    {l : Nat} (hrun : (Rt.NatCells.slowBlock Sl op as join).run st = .ok (l, st'))
    (hC : Ext C st')
    {g inc uq p : Nat} (hg : Sl.entry op = some g) (hi : Sl.inc = some inc)
    (hu : Sl.unique = some uq)
    (hwrap : lp.funcs[inc]? = some (Cfg.Rc.Native.incrementWrapper p))
    (hp : lp.funcs[p]? = some Rt.Rc.Procs.inc) {t : ArrStaticFns}
    {wrapId : ElemKind → Src.ArrOp → Option Lir.FunId} {ll : ListLayout}
    (hok : ArrWrapperOk lp t wrapId ll)
    (huq : lp.funcs[uq]? = some (Cfg.Rc.ArrayUniq.wrapEnsureUniqFunc t (.packed .w64)))
    {ok : Own.Body → Prop} (hnat : ∀ m, ok (Own.natBody m))
    (hentry : EntryOk lp g op ok) {jb : Lir.Block} {x : VReg}
    (hjb : F.blocks[off + join]? = some jb) (hjp : jb.params = [x])
    {ρ : Lir.Env} {H0 : Own.Heap true} {addresses : AddressMap} {mem : Memory} {ext : Nat → Nat}
    {base bump limit : Word} {regionBytes : Nat} {slots : List Slot} {lists : Nat → List Word}
    {S : StaticSet} {vs : List Own.RVal} {ns : List Nat} {n : Nat}
    (hargs : ListRel (SlowArg ρ addresses S) as vs) (hreads : ∀ a ∈ as, ArgReads st.fresh a)
    (hdup : ∀ v ∈ vs, Own.Rc.CanDup H0 v) (hns : Own.Plain.natArgsIn H0 vs = some ns)
    (hsem : op.sem ns = some (.nat n))
    (inv : SlowHeap ok H0 addresses mem ext ctx base bump limit regionBytes slots lists S)
    (rest : List Lir.Frame) :
    (∃ uw mem'' r H'' addresses'' bump'' slots'' lists'' S'' ρj c,
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + l) 0 ρ rest) c
        (Lir.atState mem'' ctx fn (off + join) 0 ρj rest) ∧
      ρj[x]? = some uw ∧ (∀ y, y < st.fresh → y ≠ x → ρj[y]? = ρ[y]?) ∧
      Own.Plain.placeNat H0 n = (r, H'') ∧
      SlowStep ok H0 addresses mem S H'' addresses'' mem'' (fun k => ext k + Own.Rc.refsIn k [r])
        ctx base bump'' limit regionBytes slots'' lists'' S'' ∧
      valueWord addresses'' r = some uw ∧
      NatRep mem'' n uw ∧
      ((n < 2 ^ 63 ∧ uw = UInt64.ofNat (2 * n + 1)) ∨
        ∃ cls cap limbs, BigNat.NatLeafCell mem'' uw 1 cls cap limbs n)) ∨
    ∃ c, ∀ clock, Sem.Reaches (Lir.semStep lp) (Lir.atState mem ctx fn (off + l) 0 ρ rest)
      (clock + c) (.resource .heap) := by
  rw [slowBlock_run Sl op as join hg hi hu st] at hrun
  simp only [Except.ok.injEq, Prod.mk.injEq] at hrun
  obtain ⟨rfl, rfl⟩ := hrun
  obtain ⟨lb, hlb, -, hbody, hterm⟩ := blockAt hH (hC.done (j := st.next) (by
    simp only [slowSt, NatMap.get?_insert, ↓reduceIte]; rfl))
  dsimp only at hbody
  simp only [resolveTerm, resolveEdge, resolveTgt, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at hterm
  obtain ⟨ws, rvs, hev, hws, hreg, hsub, hinc, hrefs⟩ := slowArgs_split hargs
  have hbody0 : ∀ i (hi : i < (regOperands as).length), lb.body[0 + i]? =
      some (.call [st.fresh + i] inc [.v (regOperands as)[i], .imm 3]) := by
    intro i hi
    rw [Nat.zero_add, ← Array.getElem?_toList, hbody,
      List.getElem?_append_left (by rw [incCalls_length]; exact hi)]
    exact incCalls_getElem inc _ _ _ hi
  have hfresh : ∀ y ∈ regOperands as, y < st.fresh := fun y hy =>
    hreads _ (mem_regOperands hy) y rfl
  have hHok := inv.ordered
  have ready := inv.ready
  rcases incCalls_spec hF hlb hwrap hp (regOperands as) rvs st.fresh 0 ρ H0 mem ext hbody0 hfresh
      hreg (fun v hv => hdup v (hsub v hv)) ready inv.statics inv.home with
    ⟨H1, mem1, ρ1, c1, hlist, ready1, hS1, hk01, hkeep, hstar1⟩ | hfail
  rotate_left
  · exact .inr (hfail rest)
  rw [← hinc] at hlist
  have hext1 : (fun l => ext l + Own.Rc.refsIn l rvs) = (fun l => ext l + Own.Rc.refsIn l vs) :=
    funext fun l => by rw [hrefs]
  rw [hext1] at ready1
  have hev1 : Lir.evalArgs ρ1 as = some ws := by rw [evalArgs_agree hkeep hreads, hev]
  have hb1 := incList_live_back hlist
  have inv1 : SlowHeap ok H1 addresses mem1 (fun l => ext l + Own.Rc.refsIn l vs) ctx base bump
      limit regionBytes slots lists S :=
    { ready := ready1
      ordered := Cfg.Rc.Native.heapOk_incList hHok hlist
      balance := balance_of_ready ready1
      bodies := fun ℓ rc m b hc =>
        let ⟨r0, h0⟩ := hb1.2 ℓ rc m b hc
        inv.bodies ℓ r0 m b h0
      extent := inv.extent
      statics := hS1
      home := inv.home
      packed := inv.packed.transfer ready hk01 fun ℓ rc m b hc _ =>
        let ⟨r0, h0⟩ := hb1.2 ℓ rc m b hc
        ⟨r0, m, h0⟩ }
  obtain ⟨gF, env, hgF, hbind, hres⟩ := hentry H0 H1 addresses mem1 ext ctx base bump limit
    regionBytes slots lists S vs ws ns n hws hns hsem hHok hlist inv1
  have hsize : lb.body.size = (regOperands as).length + 2 := by
    rw [← Array.length_toList, hbody]; simp [incCalls_length]
  have hgetg : lb.body[0 + (regOperands as).length]? =
      some (.call [st.fresh + (regOperands as).length] g as) := by
    rw [Nat.zero_add, ← Array.getElem?_toList, hbody,
      List.getElem?_append_right (by simp [incCalls_length])]
    simp [incCalls_length]
  obtain ⟨hposg, hstg⟩ := Array.getElem?_eq_some_iff.mp hgetg
  have hgetu : lb.body[0 + (regOperands as).length + 1]? =
      some (.call [st.fresh + (regOperands as).length + 1] uq
        [.v (st.fresh + (regOperands as).length)]) := by
    rw [Nat.zero_add, ← Array.getElem?_toList, hbody,
      List.getElem?_append_right (by rw [incCalls_length]; omega)]
    simp [incCalls_length]
  obtain ⟨hposu, hstu⟩ := Array.getElem?_eq_some_iff.mp hgetu
  rcases hres with ⟨rw, mem', H', addresses', rv, bump', slots', lists', S', c2, hret, st1, heh⟩ |
    hfailg
  rotate_left
  · obtain ⟨c, hc⟩ := hfailg (⟨fn, off + st.next, 0 + (regOperands as).length + 1, ρ1,
      [st.fresh + (regOperands as).length]⟩ :: rest)
    refine .inr ⟨c + 1 + c1, fun clock => ?_⟩
    rw [show clock + (c + 1 + c1) = clock + c + 1 + c1 by omega]
    exact Sem.Reaches.star (hstar1 rest)
      (reaches_call (context := ctx) hF hlb hposg hstg hev1 hgF hbind (hc clock))
  let ρ2 := ρ1.insert (st.fresh + (regOperands as).length) rw
  have hevu : Lir.evalArgs ρ2 [.v (st.fresh + (regOperands as).length)] = some [rw] := by
    simp [ρ2, Lir.evalArgs, Lir.Arg.eval]
  have hbindu : Lir.bindParams {} (Cfg.Rc.ArrayUniq.wrapEnsureUniqFunc t (.packed .w64)).params
      [rw] = some (({} : Lir.Env).insert 0 rw) := by
    simp [Cfg.Rc.ArrayUniq.wrapEnsureUniqFunc, Cfg.Rc.ArrayUniq.wrapEnsureUniq, Lir.bindParams]
  have hstarg : ∀ {c' : Nat} {s : Lir.State},
      Sem.Star (Lir.semStep lp) (Lir.atState mem' ctx fn (off + st.next)
        (0 + (regOperands as).length + 1) ρ2 rest) c' s →
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.next) 0 ρ rest)
        (c1 + (c2 + c' + 1)) s := fun hk =>
    (hstar1 rest).trans (star_call1 hF hlb hposg hstg hev1 hgF hbind hret hk)
  rcases entryResult_unique hok huq st1.inv.ready hHok st1.inv.statics st1.inv.home heh with
    ⟨uw, mem'', r, H'', addresses'', bump'', slots'', lists'', c3, hret2, hplace, ready3, hvw,
      haddr2, hrep, hshape, hS3, hH3, hk3⟩ | hfailu
  rotate_left
  · obtain ⟨c, hc⟩ := hfailu (⟨fn, off + st.next, 0 + (regOperands as).length + 1 + 1, ρ2,
      [st.fresh + (regOperands as).length + 1]⟩ :: rest)
    refine .inr ⟨c + 1 + (c1 + (c2 + 0 + 1)), fun clock => ?_⟩
    rw [show clock + (c + 1 + (c1 + (c2 + 0 + 1))) = clock + c + 1 + (c1 + (c2 + 0 + 1)) by omega]
    exact Sem.Reaches.star (hstarg (.refl _))
      (reaches_call (context := ctx) hF hlb hposu hstu hevu huq hbindu (hc clock))
  let ρ3 := ρ2.insert (st.fresh + (regOperands as).length + 1) uw
  have hjump := Lir.jump_at (p := lp) (mem := mem'') (ctx := ctx) (rest := rest) (ρ := ρ3)
    (ρ' := ρ3.insert x uw) (vals := [uw]) (pos := 0 + (regOperands as).length + 1 + 1) hF hlb
    (by rw [hsize]; omega) hterm.symm
    (by simp [ρ3, Lir.evalArgs, Lir.Arg.eval]) hjb (by simp [hjp, Lir.bindParams])
  have hpc := placeNat_cells hplace
  have hback : ∀ ℓ rc m b, H''.cell? ℓ = some (.live rc m b) → ℓ < H0.size →
      H0.cell? ℓ = some (.live rc m b) := fun ℓ rc m b hc hl => by
    rw [← hpc.2.1 ℓ hl]; exact hc
  have hkinds : ArrKindsPreserved H0 H'' addresses addresses'' mem mem'' := by
    intro l rc m b k hl hc hk
    have hc0 := hback l rc m b hc hl
    obtain ⟨r1, hc1⟩ := incList_live_fwd hHok hlist hc0
    obtain ⟨hsz', r2, hc2⟩ := heh.live_fwd hc0
    have k1 := hk01 l r1 m b k hl hc1 hk
    have k2 := st1.kinds l r2 m b k (by rw [hb1.1]; exact hl) hc2 k1
    exact hk3 l rc m b k (Nat.lt_of_lt_of_le hl hsz') hc k2
  have hstep : SlowStep ok H0 addresses mem S H'' addresses'' mem''
      (fun k => ext k + Own.Rc.refsIn k [r]) ctx base bump'' limit regionBytes slots'' lists''
      S' :=
    { inv :=
        { ready := ready3
          ordered := by
            by_cases hn : n < 2 ^ 63
            · rw [placeNat_small H0 hn] at hplace
              cases hplace
              exact hHok
            · rw [placeNat_big H0 (Nat.le_of_not_lt hn)] at hplace
              cases hplace
              refine Own.Rc.heapOk_alloc hHok ⟨?_, ?_, ?_⟩ <;>
                simp [Own.natBody, Own.natInfo, Fir.CtorInfo.arity]
          balance := balance_of_ready ready3
          bodies := fun ℓ rc m b hc => by
            by_cases hl : ℓ < H0.size
            · exact inv.bodies ℓ rc m b (hback ℓ rc m b hc hl)
            · rw [hpc.2.2 ℓ rc m b hc (Nat.le_of_not_lt hl)]; exact hnat n
          extent := inv.extent
          statics := hS3
          home := hH3
          packed := inv.packed.transfer ready hkinds fun ℓ rc m b hc harr => by
            by_cases hl : ℓ < H0.size
            · exact ⟨rc, m, hback ℓ rc m b hc hl⟩
            · have hb := hpc.2.2 ℓ rc m b hc (Nat.le_of_not_lt hl)
              subst hb
              simp [Own.natBody, Own.natInfo, Fir.arrInfo] at harr }
      addrs := fun l rc m b hc => by
        obtain ⟨r1, hc1⟩ := incList_live_fwd hHok hlist hc
        exact (haddr2 l (Own.Proof.cell?_some hc)).trans (st1.addrs l r1 m b hc1)
      kinds := hkinds
      statics := st1.statics }
  refine .inl ⟨uw, mem'', r, H'', addresses'', bump'', slots'', lists'', S', ρ3.insert x uw, _,
    hstarg (star_call1 hF hlb hposu hstu hevu huq hbindu hret2 (Lir.star_of_step hjump)),
    by simp, fun y hy hyx => ?_, hplace, hstep, hvw, hrep, hshape⟩
  simp only [ρ3, ρ2]
  rw [Lir.env_insert_ne _ _ (Ne.symm hyx),
    Lir.env_insert_ne _ _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le hy (Nat.le_add_right_of_le (Nat.le_add_right _ _)))),
    Lir.env_insert_ne _ _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le hy (Nat.le_add_right _ _))), hkeep y hy]

/-- **The premise on the library entry `g` of a decision `op`** (`natBeq`, `natBle`, `natBlt`)
under the tables `T`: called as in `EntryOk` on argument values `vs` whose decision is the
constructor value `r` (`Own.Plain.evalPrim`, the heap `H0` unchanged), `g` either returns the word
of `r`, the owned heap `H0` again (every argument's extra reference released), the run a
`SlowStep` from the entry's start; or it stops with `.heap`. -/
def EntryDecOk (P : Lir.Program) (g : Nat) (op : Lam.Prim) (T : Own.Tables)
    (ok : Own.Body → Prop) : Prop :=
  ∀ (H0 H1 : Own.Heap true) (addresses : AddressMap) (mem : Memory) (ext : Nat → Nat)
    (ctx base bump limit : Word) (regionBytes : Nat) (slots : List Slot)
    (lists : Nat → List Word) (S : StaticSet)
    (vs : List Own.RVal) (ws : List Word) (r : Own.RVal),
    ListRel (CellWord addresses S) vs ws →
    Own.Plain.evalPrim T H0 op vs = .ok (r, H0) → (∃ c, r = .ctor0 c) →
    Own.Rc.HeapOk H0 → Own.Plain.incList H0 vs = some H1 →
    SlowHeap ok H1 addresses mem (fun k => ext k + Own.Rc.refsIn k vs) ctx base bump limit
      regionBytes slots lists S →
    ∃ gF env, P.funcs[g]? = some gF ∧ Lir.bindParams {} gF.params ws = some env ∧
      ((∃ rw mem' addresses' bump' slots' lists' S' c,
        Returns1 P g env mem ctx c rw mem' ∧
        SlowStep ok H1 addresses mem S H0 addresses' mem' ext ctx base bump' limit regionBytes
          slots' lists' S' ∧
        valueWord addresses' r = some rw) ∨
      ∀ rest, ∃ c, ∀ clock, Sem.Reaches (Lir.semStep P)
        (Lir.State.mk mem ctx ({ fn := g, label := 0, pos := 0, env } :: rest)) (clock + c)
        (.resource .heap))

/-- The word of a constant constructor is an odd immediate below `2^64`. -/
theorem valueWord_ctor0 {addresses : AddressMap} {c : Fir.CtorInfo} {w : Word}
    (h : valueWord addresses (.ctor0 c) = some w) :
    w = UInt64.ofNat (2 * c.tag + 1) ∧ c.tag < 2 ^ 63 := by
  simp only [valueWord] at h
  split at h
  · next hc =>
    refine ⟨(Option.some.inj h).symm, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have := hc.2
    unfold maxTag at this
    omega
  · cases h

/-- **The slow block of a decision** (`Rt.NatCells.slowBlock` for `op` with an entry `g`
satisfying `EntryDecOk`): from its first statement, with the operands `as` holding the values `vs`
of the heap `H0`, the run reaches the join with the word of the model's decision `r` in its
parameter (`ensureUnique` returns the immediate as it is); the owned heap is `H0` again, so every
operand is back at its count, under the allocator invariant, with the addresses of `H0`'s live
cells, the registers below the block's first fresh register other than the join's parameter, and
the static cells kept, each still in its reserved slot. Or the run stops with `.heap`. -/
theorem slowBlock_dec_spec {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {Sl : Rt.NatCells.NatSlow} {op : Lam.Prim} {as : List Lir.Arg} {join : Nat} {st st' : St}
    {l : Nat} (hrun : (Rt.NatCells.slowBlock Sl op as join).run st = .ok (l, st'))
    (hC : Ext C st')
    {g inc uq p : Nat} (hg : Sl.entry op = some g) (hi : Sl.inc = some inc)
    (hu : Sl.unique = some uq)
    (hwrap : lp.funcs[inc]? = some (Cfg.Rc.Native.incrementWrapper p))
    (hp : lp.funcs[p]? = some Rt.Rc.Procs.inc) {t : ArrStaticFns}
    (huq : lp.funcs[uq]? = some (Cfg.Rc.ArrayUniq.wrapEnsureUniqFunc t (.packed .w64)))
    {T : Own.Tables} {ok : Own.Body → Prop} (hentry : EntryDecOk lp g op T ok) {jb : Lir.Block}
    {x : VReg} (hjb : F.blocks[off + join]? = some jb) (hjp : jb.params = [x])
    {ρ : Lir.Env} {H0 : Own.Heap true} {addresses : AddressMap} {mem : Memory} {ext : Nat → Nat}
    {base bump limit : Word} {regionBytes : Nat} {slots : List Slot} {lists : Nat → List Word}
    {S : StaticSet} {vs : List Own.RVal} {r : Own.RVal}
    (hargs : ListRel (SlowArg ρ addresses S) as vs) (hreads : ∀ a ∈ as, ArgReads st.fresh a)
    (hdup : ∀ v ∈ vs, Own.Rc.CanDup H0 v)
    (heval : Own.Plain.evalPrim T H0 op vs = .ok (r, H0)) (hctor : ∃ c, r = .ctor0 c)
    (inv : SlowHeap ok H0 addresses mem ext ctx base bump limit regionBytes slots lists S)
    (rest : List Lir.Frame) :
    (∃ uw mem' addresses' bump' slots' lists' S' ρj c,
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + l) 0 ρ rest) c
        (Lir.atState mem' ctx fn (off + join) 0 ρj rest) ∧
      ρj[x]? = some uw ∧ (∀ y, y < st.fresh → y ≠ x → ρj[y]? = ρ[y]?) ∧
      SlowStep ok H0 addresses mem S H0 addresses' mem' ext ctx base bump' limit regionBytes
        slots' lists' S' ∧
      valueWord addresses' r = some uw) ∨
    ∃ c, ∀ clock, Sem.Reaches (Lir.semStep lp) (Lir.atState mem ctx fn (off + l) 0 ρ rest)
      (clock + c) (.resource .heap) := by
  rw [slowBlock_run Sl op as join hg hi hu st] at hrun
  simp only [Except.ok.injEq, Prod.mk.injEq] at hrun
  obtain ⟨rfl, rfl⟩ := hrun
  obtain ⟨lb, hlb, -, hbody, hterm⟩ := blockAt hH (hC.done (j := st.next) (by
    simp only [slowSt, NatMap.get?_insert, ↓reduceIte]; rfl))
  dsimp only at hbody
  simp only [resolveTerm, resolveEdge, resolveTgt, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at hterm
  obtain ⟨ws, rvs, hev, hws, hreg, hsub, hinc, hrefs⟩ := slowArgs_split hargs
  have hbody0 : ∀ i (hi : i < (regOperands as).length), lb.body[0 + i]? =
      some (.call [st.fresh + i] inc [.v (regOperands as)[i], .imm 3]) := by
    intro i hi
    rw [Nat.zero_add, ← Array.getElem?_toList, hbody,
      List.getElem?_append_left (by rw [incCalls_length]; exact hi)]
    exact incCalls_getElem inc _ _ _ hi
  have hfresh : ∀ y ∈ regOperands as, y < st.fresh := fun y hy =>
    hreads _ (mem_regOperands hy) y rfl
  have hHok := inv.ordered
  have ready := inv.ready
  rcases incCalls_spec hF hlb hwrap hp (regOperands as) rvs st.fresh 0 ρ H0 mem ext hbody0 hfresh
      hreg (fun v hv => hdup v (hsub v hv)) ready inv.statics inv.home with
    ⟨H1, mem1, ρ1, c1, hlist, ready1, hS1, hk01, hkeep, hstar1⟩ | hfail
  rotate_left
  · exact .inr (hfail rest)
  rw [← hinc] at hlist
  have hext1 : (fun l => ext l + Own.Rc.refsIn l rvs) = (fun l => ext l + Own.Rc.refsIn l vs) :=
    funext fun l => by rw [hrefs]
  rw [hext1] at ready1
  have hev1 : Lir.evalArgs ρ1 as = some ws := by rw [evalArgs_agree hkeep hreads, hev]
  have hb1 := incList_live_back hlist
  have inv1 : SlowHeap ok H1 addresses mem1 (fun l => ext l + Own.Rc.refsIn l vs) ctx base bump
      limit regionBytes slots lists S :=
    { ready := ready1
      ordered := Cfg.Rc.Native.heapOk_incList hHok hlist
      balance := balance_of_ready ready1
      bodies := fun ℓ rc m b hc =>
        let ⟨r0, h0⟩ := hb1.2 ℓ rc m b hc
        inv.bodies ℓ r0 m b h0
      extent := inv.extent
      statics := hS1
      home := inv.home
      packed := inv.packed.transfer ready hk01 fun ℓ rc m b hc _ =>
        let ⟨r0, h0⟩ := hb1.2 ℓ rc m b hc
        ⟨r0, m, h0⟩ }
  obtain ⟨gF, env, hgF, hbind, hres⟩ := hentry H0 H1 addresses mem1 ext ctx base bump limit
    regionBytes slots lists S vs ws r hws heval hctor hHok hlist inv1
  have hsize : lb.body.size = (regOperands as).length + 2 := by
    rw [← Array.length_toList, hbody]; simp [incCalls_length]
  have hgetg : lb.body[0 + (regOperands as).length]? =
      some (.call [st.fresh + (regOperands as).length] g as) := by
    rw [Nat.zero_add, ← Array.getElem?_toList, hbody,
      List.getElem?_append_right (by simp [incCalls_length])]
    simp [incCalls_length]
  obtain ⟨hposg, hstg⟩ := Array.getElem?_eq_some_iff.mp hgetg
  have hgetu : lb.body[0 + (regOperands as).length + 1]? =
      some (.call [st.fresh + (regOperands as).length + 1] uq
        [.v (st.fresh + (regOperands as).length)]) := by
    rw [Nat.zero_add, ← Array.getElem?_toList, hbody,
      List.getElem?_append_right (by rw [incCalls_length]; omega)]
    simp [incCalls_length]
  obtain ⟨hposu, hstu⟩ := Array.getElem?_eq_some_iff.mp hgetu
  rcases hres with ⟨rw, mem', addresses', bump', slots', lists', S', c2, hret, st1, hvw⟩ | hfailg
  rotate_left
  · obtain ⟨c, hc⟩ := hfailg (⟨fn, off + st.next, 0 + (regOperands as).length + 1, ρ1,
      [st.fresh + (regOperands as).length]⟩ :: rest)
    refine .inr ⟨c + 1 + c1, fun clock => ?_⟩
    rw [show clock + (c + 1 + c1) = clock + c + 1 + c1 by omega]
    exact Sem.Reaches.star (hstar1 rest)
      (reaches_call (context := ctx) hF hlb hposg hstg hev1 hgF hbind (hc clock))
  obtain ⟨c, rfl⟩ := hctor
  obtain ⟨hrw, htag⟩ := valueWord_ctor0 hvw
  have hret2 : Returns1 lp uq (({} : Lir.Env).insert 0 rw) mem' ctx 0 rw mem' :=
    ensureUniq_keep huq (n := c.tag) (.inl ⟨htag, hrw⟩) (fun h => absurd h (by omega))
  let ρ2 := ρ1.insert (st.fresh + (regOperands as).length) rw
  have hevu : Lir.evalArgs ρ2 [.v (st.fresh + (regOperands as).length)] = some [rw] := by
    simp [ρ2, Lir.evalArgs, Lir.Arg.eval]
  have hbindu : Lir.bindParams {} (Cfg.Rc.ArrayUniq.wrapEnsureUniqFunc t (.packed .w64)).params
      [rw] = some (({} : Lir.Env).insert 0 rw) := by
    simp [Cfg.Rc.ArrayUniq.wrapEnsureUniqFunc, Cfg.Rc.ArrayUniq.wrapEnsureUniq, Lir.bindParams]
  let ρ3 := ρ2.insert (st.fresh + (regOperands as).length + 1) rw
  have hjump := Lir.jump_at (p := lp) (mem := mem') (ctx := ctx) (rest := rest) (ρ := ρ3)
    (ρ' := ρ3.insert x rw) (vals := [rw]) (pos := 0 + (regOperands as).length + 1 + 1) hF hlb
    (by rw [hsize]; omega) hterm.symm
    (by simp [ρ3, Lir.evalArgs, Lir.Arg.eval]) hjb (by simp [hjp, Lir.bindParams])
  have hstep : SlowStep ok H0 addresses mem S H0 addresses' mem' ext ctx base bump' limit
      regionBytes slots' lists' S' :=
    { inv := st1.inv
      addrs := fun l rc m b hc => by
        obtain ⟨r1, hc1⟩ := incList_live_fwd hHok hlist hc
        exact st1.addrs l r1 m b hc1
      kinds := fun l rc m b k hl hc hk => by
        obtain ⟨r1, hc1⟩ := incList_live_fwd hHok hlist hc
        exact st1.kinds l rc m b k (by rw [hb1.1]; exact hl) hc (hk01 l r1 m b k hl hc1 hk)
      statics := st1.statics }
  refine .inl ⟨rw, mem', addresses', bump', slots', lists', S', ρ3.insert x rw, _,
    (hstar1 rest).trans (star_call1 hF hlb hposg hstg hev1 hgF hbind hret
      (star_call1 hF hlb hposu hstu hevu huq hbindu hret2 (Lir.star_of_step hjump))),
    by simp, fun y hy hyx => ?_, hstep, hvw⟩
  simp only [ρ3, ρ2]
  rw [Lir.env_insert_ne _ _ (Ne.symm hyx),
    Lir.env_insert_ne _ _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le hy (Nat.le_add_right_of_le
      (Nat.le_add_right _ _)))),
    Lir.env_insert_ne _ _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le hy (Nat.le_add_right _ _))), hkeep y hy]

end block

end IxCC.Cfg.Rc.Proof.Array.Cells

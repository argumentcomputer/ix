import IxCC.Rt.Rc.Array.Proof.UnifiedOpsHelpers
import IxCC.Rt.Rc.Array.Proof.OpsListBoxed
import IxCC.Rt.Rc.Gen.Proof.Rewrite

/-! # Unified Counted-Heap Specifications for `wrapOfList` and `wrapToList`

Proves the complete non-vacuous unified-heap specifications for both boxed list conversion
wrappers over `UnifiedAllocatorReady`:
* `wrapOfList_boxed_unified`: converts any finite boxed linked list `ListInHeap H nilCtor consCtor`
  into the empty array immediate `1` (when empty) or a fresh non-empty boxed `ArrCell` matching
  `(H₁.alloc .rc (Own.Plain.arrBody vs)).2` (where `Own.Plain.incList H vs = some H₁`), or halts
  with `.resource .heap` on capacity overflow, arena OOM, or refcount saturation.
* `wrapToList_boxed_unified`: converts any boxed array `a.asArr H = some vs` into `ll.nilWord`
  (when empty) or a fresh boxed linked list matching `allocList nilCtor consCtor H vs` and
  `ListInHeap H' nilCtor consCtor resVal vs locs` (with every `cons` cell installed as a live
  2-field class-3 `Gen.LiveCell` scannable by `Gen.decArr`), or halts with `.resource .heap`
  on arena OOM or refcount saturation.
* `wrapOfList_spec`: bridges `wrapOfList` directly into `arr_wrapper_spec` against
  `Own.Plain.evalArr`. -/

set_option autoImplicit false

namespace IxCC.Rt.Rc.Array

variable {nc : Bool}

open Lir
open IxCC.Own (RVal Heap Body OMode Cell)
open IxCC.Own.Rc (Balance refsIn dynCount setCell dropAll releaseOne CanDup HeapOk BodyOk
  edgeCount reuseCell)
open IxCC.Rt.Proof (WordAt ListRel addr_toNat write?_ok read?_ok wordAt_write64)
open IxCC.Rt.Rc (maxClass classBytes classWords maxCount)
open IxCC.Rt.Rc.Gen (ProtectedFrame)
open IxCC.Rt.Rc.Procs (AddressMap valueWord v i to cellAddr storeCount Slot SlotKind)
open IxCC.X86 (Memory)
open Ops

/-! ## Section 1: `ListLayout` & Constructor Layout Lemmas -/

theorem ListLayout.ok_bounds {ll : ListLayout} (h : ll.ok = true) :
    ll.nilTag ≤ Rt.maxTag ∧ ll.consTag ≤ Rt.maxTag := by
  simpa [ListLayout.ok] using h

theorem ListLayout.nilWord_odd {ll : ListLayout} (h : ll.ok = true) :
    Cond.holds .tnz .w64 ll.nilWord 1 = true := by
  have htag := (ListLayout.ok_bounds h).1
  unfold Rt.maxTag at htag
  have hbit : ll.nilWord &&& 1 = 1 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and, show (UInt64.toNat 1) = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, ListLayout.nilWord, Rt.ctor0Word,
      u64_toNat_ofNat_lt (by omega)]
    omega
  simp [Cond.holds, X86.Width.truncate, X86.Width.mask, hbit]
  decide

theorem ListLayout.consCls_bounds :
    minArrayClass ≤ ListLayout.consCls ∧ ListLayout.consCls ≤ maxClass := by
  decide

theorem ListLayout.consCls_bytes : classBytes ListLayout.consCls = 24 := rfl

theorem ListLayout.cons_layout_ok {ll : ListLayout} {consCtor : Fir.CtorInfo}
    (hll : ll.ok = true)
    (hcons : consCtor.nobj = 2 ∧ consCtor.nscalar = 0 ∧ consCtor.tag = ll.consTag) :
    (Gen.layoutOf consCtor).ok = true ∧
      Gen.classOf consCtor = ListLayout.consCls ∧
      Gen.cellBytesOf consCtor = 24 := by
  have htag := (ListLayout.ok_bounds hll).2
  have hlay : Gen.layoutOf consCtor = Rt.Rc.CellLayout.ofFields 2 ll.consTag := by
    simp [Gen.layoutOf, Rt.Rc.CellLayout.ofFields, hcons.1, hcons.2.1, hcons.2.2]
  have hok : (Gen.layoutOf consCtor).ok = true := by
    rw [hlay]; exact Rt.Rc.CellLayout.ofFields_ok (by omega) (by omega) htag
  have hcls : Gen.classOf consCtor = ListLayout.consCls := by
    unfold Gen.classOf
    rw [hlay, Rt.Rc.CellLayout.ofFields_cls (by omega)]
    rfl
  refine ⟨hok, hcls, ?_⟩
  simp [Gen.cellBytesOf, hcls, ListLayout.consCls, classWords]

theorem valueWord_nilCtor (addresses : AddressMap) {ll : ListLayout} {nilCtor : Fir.CtorInfo}
    (hll : ll.ok = true)
    (hnil : nilCtor.nobj = 0 ∧ nilCtor.nscalar = 0 ∧ nilCtor.tag = ll.nilTag) :
    valueWord addresses (.ctor0 nilCtor) = some ll.nilWord := by
  have htag := (ListLayout.ok_bounds hll).1
  simp [valueWord, Fir.CtorInfo.arity, hnil.1, hnil.2.1, hnil.2.2, htag, ListLayout.nilWord]

/-! ## Section 2: Abstract Lists in `Own.Heap` (`ListInHeap` & `allocList`) -/

/-- A finite boxed linked list rooted at `v` in `Own.Heap`, with elements `vs` stored in
dynamic live `consCtor` cells at heap locations `locs`. -/
inductive ListInHeap (H : Heap nc) (nilCtor consCtor : Fir.CtorInfo) :
    RVal → List RVal → List Nat → Prop where
  | nil : ListInHeap H nilCtor consCtor (.ctor0 nilCtor) [] []
  | cons {loc refs : Nat} {hd tl : RVal} {vs : List RVal} {locs : List Nat}
      (hcell : H.cell? loc = some (.live refs .dyn { ctor := consCtor, fields := [hd, tl] }))
      (hrest : ListInHeap H nilCtor consCtor tl vs locs) :
      ListInHeap H nilCtor consCtor (.loc loc) (hd :: vs) (loc :: locs)

theorem ListInHeap.length_eq {H : Heap nc} {nilCtor consCtor : Fir.CtorInfo}
    {v : RVal} {vs : List RVal} {locs : List Nat}
    (h : ListInHeap H nilCtor consCtor v vs locs) : locs.length = vs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem ListInHeap.inc1 {H H' : Heap nc} {nilCtor consCtor : Fir.CtorInfo} {x : RVal}
    (hHok : HeapOk H) (hinc : Own.Rc.inc H x 1 = some H')
    {v : RVal} {vs : List RVal} {locs : List Nat}
    (hl : ListInHeap H nilCtor consCtor v vs locs) :
    ListInHeap H' nilCtor consCtor v vs locs := by
  obtain ⟨_, hcells⟩ := inc1_cell_exact hinc hHok
  induction hl with
  | nil => exact .nil
  | @cons loc refs hd tl vs locs hcell _ ih =>
    have hc' : H'.cell? loc = some (.live (refs + refsIn loc [x]) .dyn
        { ctor := consCtor, fields := [hd, tl] }) := by
      rw [hcells loc, hcell]
    exact .cons hc' ih

theorem ListInHeap.alloc {H : Heap nc} {nilCtor consCtor : Fir.CtorInfo} {b : Body}
    {v : RVal} {vs : List RVal} {locs : List Nat}
    (hl : ListInHeap H nilCtor consCtor v vs locs) :
    ListInHeap (H.alloc .rc b).2 nilCtor consCtor v vs locs := by
  induction hl with
  | nil => exact .nil
  | @cons loc refs hd tl vs locs hcell _ ih =>
    have hlt : loc < H.size := Own.Proof.cell?_some hcell
    have hc' : (H.alloc .rc b).2.cell? loc =
        some (.live refs .dyn { ctor := consCtor, fields := [hd, tl] }) := by
      rw [(Own.Proof.Ext.alloc .rc H b).2 loc hlt]; exact hcell
    exact .cons hc' ih

/-- Abstract boxed list allocation matching `Ops.toList .boxed`: walks elements in reverse order,
incrementing each element by 1 and allocating a fresh `consCtor` cell `[x, acc]`.
Aliased directly to `Own.Plain.allocListStep` for definitional equality with `Own.Plain.evalArr`. -/
abbrev allocListStep {nc : Bool} := @Own.Plain.allocListStep nc

/-- Allocate a fresh boxed linked list representing `xs` in `H` (`nil` when `xs = []`, else
`allocListStep` over `xs.reverse`). Aliased directly to `Own.Plain.allocList`. -/
abbrev allocList {nc : Bool} := @Own.Plain.allocList nc

/-- Compatibility predicate between the pinned `(nilC, consC)` constructors and `ListLayout`. -/
def ListCtorsMatch (ll : ListLayout) (lc : Option (Fir.CtorInfo × Fir.CtorInfo)) : Prop :=
  ∀ nilC consC, lc = some (nilC, consC) →
    nilC.nobj = 0 ∧ nilC.nscalar = 0 ∧ nilC.tag = ll.nilTag ∧
    consC.key ≠ .arr ∧ consC.nobj = 2 ∧ consC.nscalar = 0 ∧
    consC.tag = ll.consTag ∧ consC.fieldKinds = [.shared, .shared]

/-- Under `HeapOk H`, `RVal.asListAux` always corresponds to a dynamic `ListInHeap`. -/
theorem listInHeap_of_asListAux {H : Heap nc} (hHok : HeapOk H) {nilC consC : Fir.CtorInfo} :
    ∀ (fuel : Nat) {v : RVal} {vs : List RVal},
      RVal.asListAux nilC consC H fuel v = some vs →
      ∃ locs, ListInHeap H nilC consC v vs locs
  | _, .ctor0 c, vs, h => by
    simp only [RVal.asListAux] at h
    split at h
    · rename_i hc; simp only [Option.some.injEq] at h; subst hc; subst h; exact ⟨[], .nil⟩
    · cases h
  | _, .lit _, _, h => by simp [RVal.asListAux] at h
  | _, .erased, _, h => by simp [RVal.asListAux] at h
  | 0, .loc _, _, h => by simp [RVal.asListAux] at h
  | fuel + 1, .loc l, vs, h => by
    simp only [RVal.asListAux] at h
    cases hc : H.cell? l with
    | none => simp [hc] at h
    | some cell =>
      cases cell with
      | dead => simp [hc] at h
      | live rc m b =>
        simp only [hc] at h
        have hok := hHok l rc m b hc
        have hneEmpty : b.fields.isEmpty = false := by
          cases hbf : b.fields with
          | nil =>
            have h1 := hok.2.2.1; have h2 := hok.2.2.2.1
            rw [hbf] at h1; simp at h1; omega
          | cons _ _ => rfl
        simp only [hneEmpty, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h
        split at h
        · rename_i hct
          cases hbf : b.fields with
          | nil => simp [hbf] at h
          | cons hd tl0 =>
            cases tl0 with
            | nil => simp [hbf] at h
            | cons tl rest =>
              cases rest with
              | cons _ _ => simp [hbf] at h
              | nil =>
                simp only [hbf, Option.map_eq_some_iff] at h
                obtain ⟨vs', hvs', rfl⟩ := h
                obtain ⟨locs', hrest⟩ := listInHeap_of_asListAux hHok fuel hvs'
                have hbEq : b = { ctor := consC, fields := [hd, tl] } := by
                  cases b; simp only at hct hbf; subst hct; subst hbf; rfl
                have hmEq : m = .dyn := hok.1
                subst hmEq; subst hbEq
                exact ⟨l :: locs', .cons hc hrest⟩
        · cases h

theorem listInHeap_of_asList {H : Heap nc} (hHok : HeapOk H) {nilC consC : Fir.CtorInfo}
    {v : RVal} {vs : List RVal} (h : v.asList nilC consC H = some vs) :
    ∃ locs, ListInHeap H nilC consC v vs locs :=
  listInHeap_of_asListAux hHok (H.size + 1) h

/-- Extracting all physical `OpsListBoxed.ofList_boxed` invariants from `ListInHeap` inside a
`UnifiedAllocatorReady` heap. -/
theorem listInHeap_extract
    {H : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H) {ll : ListLayout} (hll : ll.ok = true)
    {nilCtor consCtor : Fir.CtorInfo}
    (hnil : nilCtor.nobj = 0 ∧ nilCtor.nscalar = 0 ∧ nilCtor.tag = ll.nilTag)
    (hcons : consCtor.key ≠ .arr ∧ consCtor.nobj = 2 ∧ consCtor.nscalar = 0 ∧
      consCtor.tag = ll.consTag ∧ consCtor.fieldKinds = [.shared, .shared]) :
    ∀ {listVal : RVal} {vs : List RVal} {locs : List Nat} {wL : Word},
      ListInHeap H nilCtor consCtor listVal vs locs →
      valueWord addresses listVal = some wL →
      ∃ xs cells,
        ListRel (fun v w => valueWord addresses v = some w) vs xs ∧
        ListAt mem wL xs cells ∧
        (∀ c ∈ cells, ∃ s ∈ slots, s.address = c ∧ s.cls = ListLayout.consCls ∧ s.kind ≠ .free) ∧
        (∀ v ∈ vs, CanDup H v) ∧
        (∀ v ∈ vs, Own.Plain.Bounded H.size v) ∧
        (∀ child, .loc child ∈ vs → ∃ cr cb, H.cell? child = some (.live cr .dyn cb)) := by
  have ⟨_, hconsCls, _⟩ := ListLayout.cons_layout_ok hll ⟨hcons.2.1, hcons.2.2.1, hcons.2.2.2.1⟩
  intro listVal vs locs wL hlist
  induction hlist generalizing wL with
  | nil =>
    intro hwL
    have hnilW := valueWord_nilCtor addresses hll hnil
    have hwEq : wL = ll.nilWord := Option.some.inj (hwL.symm.trans hnilW)
    subst hwEq
    exact ⟨[], [], .nil, .nil (ListLayout.nilWord_odd hll),
      (fun _ hm => by cases hm), (fun _ hm => by cases hm),
      (fun _ hm => by cases hm), (fun _ hm => by cases hm)⟩
  | @cons loc refs hd tl vs locs hcell hrest ih =>
    intro hwL
    obtain ⟨_, slot, hsm, hsk, ha, hclsEq, hgc⟩ := h.idle.live_ctor hcell hcons.1
    have hweq : wL = slot.address := Option.some.inj (hwL.symm.trans ha)
    subst hweq
    have hslotCls : slot.cls = ListLayout.consCls := by rw [hclsEq, hconsCls]
    have hfit24 : slot.address.toNat + 24 < 2 ^ 63 := by
      have hf := hgc.fit
      have hb : Gen.cellBytesOf consCtor = 24 := (ListLayout.cons_layout_ok hll ⟨hcons.2.1, hcons.2.2.1, hcons.2.2.2.1⟩).2.2
      simpa [hb] using hf
    obtain ⟨wHd, hfwHd, hatHd⟩ := hgc.fields 0 hd rfl
    obtain ⟨wTl, hfwTl, hatTl⟩ := hgc.fields 1 tl rfl
    have hvwHd : valueWord addresses hd = some wHd := by
      simpa [Gen.fieldWord, hcons.2.1] using hfwHd
    have hvwTl : valueWord addresses tl = some wTl := by
      simpa [Gen.fieldWord, hcons.2.1] using hfwTl
    obtain ⟨xs', cells', hrel', hlat', hslots', hdup', hbnd', hfl'⟩ := ih hvwTl
    have heven : Cond.holds .tnz .w64 slot.address 1 = false := tnz_of_aligned hgc.aligned
    have hlat : ListAt mem slot.address (wHd :: xs') (slot.address :: cells') :=
      .cons heven hfit24 (by simpa using hatHd) (by simpa using hatTl) hlat'
    have hhdDup : CanDup H hd := by
      cases hd with
      | lit _ | ctor0 _ | erased => trivial
      | loc ch =>
        obtain ⟨cr, cb, hch⟩ := h.idle.fields_live loc refs _ ch hcell List.mem_cons_self
        simp [CanDup, dynCount, hch]; exact (hHok ch cr .dyn cb hch).2.1
    have hhdBnd : Own.Plain.Bounded H.size hd := by
      have hlLt := Own.Proof.cell?_some hcell
      cases hd with
      | lit _ | ctor0 _ | erased => trivial
      | loc ch =>
        have hlt := (hHok loc refs .dyn _ hcell).2.2.2.2 ch List.mem_cons_self
        show ch < H.size; omega
    have hhdFl : ∀ child, hd = .loc child → ∃ cr cb, H.cell? child = some (.live cr .dyn cb) := by
      intro child heq; subst heq
      exact h.idle.fields_live loc refs _ child hcell List.mem_cons_self
    refine ⟨wHd :: xs', slot.address :: cells', .cons hvwHd hrel', hlat, ?_, ?_, ?_, ?_⟩
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact ⟨slot, hsm, rfl, hslotCls, by rw [hsk]; intro hk; cases hk⟩
      · exact hslots' c hc'
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact hhdDup
      · exact hdup' v hv'
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact hhdBnd
      · exact hbnd' v hv'
    · intro child hc
      rcases List.mem_cons.mp hc with heq | hc'
      · exact hhdFl child heq.symm
      · exact hfl' child hc'

/-! ## Section 3: Saturation-Witnessing Increment List Helper -/

private theorem inc_step_fail_of_load {P : Program} {fn : FunId} (hfn : P.funcs[fn]? = some Procs.inc)
    {mem : Memory} {ctx w : Word}
    (hptr : Cond.holds .tnz .w64 w 1 = false)
    (hcnt : loadWord mem .w32 .zero (w + 4) = some (UInt64.ofNat (maxCount - 1)))
    (rest : List Frame) (clock : Nat) :
    Sem.Reaches (semStep P)
      (State.mk mem ctx ({ fn, label := 0, pos := 0, env := incEnv w } :: rest))
      clock (.resource .heap) := by
  have hpos : Cond.holds .slt .w32 (UInt64.ofNat (maxCount - 1)) 0 = false := by decide
  have heq : Cond.holds .eq .w32 (UInt64.ofNat (maxCount - 1)) (UInt64.ofNat (maxCount - 1)) = true := by
    simp [Cond.holds]
  have hrun : Sem.Star (semStep P)
      (State.mk mem ctx ({ fn, label := 0, pos := 0, env := incEnv w } :: rest)) 0
      (State.mk mem ctx (Frame.mk fn 4 0 ((incEnv w).insert 1 (UInt64.ofNat (maxCount - 1))) [] :: rest)) := by
    unfold incEnv
    refine star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hptr
      (evalArgs_nil _) rfl rfl ?_
    refine star_assign hfn rfl (by decide) rfl
      (rhs_load_eval (cellAddr_eval_4 (by env_lookup)) hcnt) ?_
    refine star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hpos
      (evalArgs_nil _) rfl rfl ?_
    refine star_br_true_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) heq
      (evalArgs_nil _) rfl rfl (.refl _)
  exact Sem.Reaches.star hrun (reaches_fail (lbl := 4) (pos := 0) hfn rfl rfl rfl)

/-- Variant of `UnifiedAllocatorReady.incList_or_fails` that exposes the explicit saturation
witness (`loadWord mem1 .w32 .zero (z + 4) = some (maxCount - 1)`) so it can be transported
across any `MemFrame` disjoint from `CountWords [z]` (needed by `ofList`, which allocates
before incrementing). -/
theorem UnifiedAllocatorReady.incList_or_sat {P : Program} {incFn : FunId}
    (hinc : P.funcs[incFn]? = some Procs.inc) :
    ∀ (vs : List RVal) (ys : List Word)
      {heap : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
      {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word},
      UnifiedAllocatorReady heap addresses mem external context base bump limit slots lists →
      ListRel (fun v w => valueWord addresses v = some w) vs ys →
      (∀ v ∈ vs, CanDup heap v) →
      (∃ heap' mem',
        Own.Plain.incList heap vs = some heap' ∧
        IncAll mem ys mem' ∧
        UnifiedAllocatorReady heap' addresses mem' (fun l => external l + refsIn l vs)
          context base bump limit slots lists ∧
        ProtectedFrame mem mem' context base bump) ∨
      (∃ pre z suf mem1,
        ys = pre ++ z :: suf ∧
        IncAll mem pre mem1 ∧
        Cond.holds .tnz .w64 z 1 = false ∧
        z.toNat + 8 ≤ 2 ^ 64 ∧
        loadWord mem1 .w32 .zero (z + 4) = some (UInt64.ofNat (maxCount - 1))) := by
  intro vs
  induction vs with
  | nil =>
    intro ys _ _ mem external _ _ _ _ _ _ h hrel _
    cases hrel
    exact Or.inl ⟨_, mem, rfl, .nil mem,
      h.congr_external (by funext l; simp [refsIn]),
      ProtectedFrame.refl mem _ _ _⟩
  | cons v vs ih =>
    intro ys heap addresses mem external context base bump limit slots lists h hrel hdup
    cases hrel with
    | cons hv hrest =>
    rename_i y ys'
    -- Check if `v` is saturated or increments cleanly
    by_cases hnl : ∀ l, v ≠ RVal.loc l
    · -- Immediate/non-location: always succeeds
      rcases h.inc_or_fails hinc hv (hdup v List.mem_cons_self) with
        ⟨heap1, mem1, hinc1, hstep1, h1, hprot1, _⟩ | hfail1
      · have hsame : heap1 = heap := by
          cases v with
          | loc l => exact absurd rfl (hnl l)
          | lit _ | ctor0 _ | erased => cases hinc1; rfl
        subst hsame
        rcases ih ys' h1 hrest (fun u hu => hdup u (List.mem_cons_of_mem _ hu)) with
          ⟨heap2, mem2, hinc2, hall2, h2, hprot2⟩ |
          ⟨pre, z, suf, memF, hsplit, hpre, hptrZ, hfitZ, hcntZ⟩
        · exact Or.inl ⟨heap2, mem2, by simp [Own.Plain.incList, hinc1, hinc2],
            .cons hstep1 hall2, h2.congr_external (by funext l; simp [refsIn]; omega),
            hprot1.trans hprot2⟩
        · exact Or.inr ⟨y :: pre, z, suf, memF, by simp [hsplit], .cons hstep1 hpre,
            hptrZ, hfitZ, hcntZ⟩
      · exfalso
        -- `v` is non-location, so `Procs.inc` returns in 0 charges, contradicting `hfail1`
        have hodd := valueWord_nonloc_odd hv hnl
        have hdone : Sem.Reaches (semStep P)
            (State.mk mem context ({ fn := incFn, label := 0, pos := 0, env := incEnv y } :: []))
            0 (.ok ([], mem)) := by
          have h1 : Sem.Star (semStep P)
              (State.mk mem context ({ fn := incFn, label := 0, pos := 0, env := incEnv y } :: [])) 0
              (State.mk mem context ({ fn := incFn, label := 5, pos := 0, env := incEnv y } :: [])) :=
            star_br_true_fwd hinc rfl rfl rfl rfl (by unfold incEnv; arg_eval) (by arg_eval) hodd
              (evalArgs_nil _) rfl rfl (.refl _)
          have hstep : Lir.step P
              (State.mk mem context ({ fn := incFn, label := 5, pos := 0, env := incEnv y } :: [])) =
              .done [] mem :=
            Lir.step_ret_done hinc rfl rfl rfl (evalArgs_nil _)
          exact Sem.Reaches.of_final h1 (Lir.semStep_done.mpr hstep ▸ .done) (Nat.le_refl _)
        have heq := Sem.Reaches.det hdone (hfail1 [] 0)
        cases heq
    · have hloc : ∃ l, v = RVal.loc l := by
        cases v with
        | loc l => exact ⟨l, rfl⟩
        | lit _ => exact absurd (fun _ hc => by cases hc) hnl
        | ctor0 _ => exact absurd (fun _ hc => by cases hc) hnl
        | erased => exact absurd (fun _ hc => by cases hc) hnl
      obtain ⟨l, rfl⟩ := hloc
      have hdy : 0 < dynCount heap l := hdup (.loc l) List.mem_cons_self
      cases hc : heap.cell? l with
      | none => simp [dynCount, hc] at hdy
      | some c =>
        cases c with
        | dead => simp [dynCount, hc] at hdy
        | live rc mode body =>
          cases mode with
          | static => simp [dynCount, hc] at hdy
          | dyn =>
            obtain ⟨_, slot, hsm, hsk, ha, hcell⟩ := h.idle.live_slot hc
            have hweq : y = slot.address := Option.some.inj (hv.symm.trans ha)
            subst hweq
            by_cases hsat : rc = maxCount
            · subst hsat
              have hfit := hcell.fit
              have h16 := hcell.classBytes_ge_16
              exact Or.inr ⟨[], slot.address, ys', mem, rfl, .nil mem,
                hcell.pointer_branch, by omega, hcell.count_load⟩
            · -- `rc < maxCount`, so `inc_or_fails` MUST succeed!
              rcases h.inc_or_fails hinc hv (hdup (.loc l) List.mem_cons_self) with
                ⟨heap1, mem1, hinc1, hstep1, h1, hprot1, _⟩ | hfail1
              · have hdup1 : ∀ u ∈ vs, CanDup heap1 u := by
                  intro u hu
                  have hd0 := hdup u (List.mem_cons_of_mem _ hu)
                  cases u with
                  | lit _ | ctor0 _ | erased => trivial
                  | loc k =>
                    have hsb := Own.Rc.changeCount_sameBodies hinc1
                    cases hc0 : heap.cell? k with
                    | none => simp [CanDup, dynCount, hc0] at hd0
                    | some c0 =>
                      cases c0 with
                      | dead => simp [CanDup, dynCount, hc0] at hd0
                      | live rc0 m0 b0 =>
                        cases m0 with
                        | static => simp [CanDup, dynCount, hc0] at hd0
                        | dyn =>
                          cases hc1 : heap1.cell? k with
                          | none => have h2 := hsb.2 k; simp [hc0, hc1, Own.Rc.body?] at h2
                          | some c1 =>
                            cases c1 with
                            | dead => have h2 := hsb.2 k; simp [hc0, hc1, Own.Rc.body?] at h2
                            | live rc1 m1 b1 =>
                              obtain ⟨rfl, _, _, _, _, hcell1⟩ := h1.idle.live_slot hc1
                              simp [CanDup, dynCount, hc1]; exact hcell1.positive
                rcases ih ys' h1 hrest hdup1 with
                  ⟨heap2, mem2, hinc2, hall2, h2, hprot2⟩ |
                  ⟨pre, z, suf, memF, hsplit, hpre, hptrZ, hfitZ, hcntZ⟩
                · exact Or.inl ⟨heap2, mem2, by simp [Own.Plain.incList, hinc1, hinc2],
                    .cons hstep1 hall2, h2.congr_external (by funext k; simp [refsIn]; omega),
                    hprot1.trans hprot2⟩
                · exact Or.inr ⟨slot.address :: pre, z, suf, memF, by simp [hsplit],
                    .cons hstep1 hpre, hptrZ, hfitZ, hcntZ⟩
              · exfalso
                -- `rc < maxCount`, so `Procs.inc` succeeds cleanly, contradicting `hfail1`
                have hpos := hcell.positive
                have hmax := hcell.bounded
                have hlt : rc < maxCount := by omega
                have h16 := hcell.classBytes_ge_16
                have hfit := hcell.fit
                have hb32 : (2 : Nat) ^ X86.Width.w32.bits = 2 ^ 32 := rfl
                have hne : Cond.holds .eq .w32 (UInt64.ofNat (rc - 1)) (UInt64.ofNat (maxCount - 1)) = false := by
                  rw [cond_eq_ofNat .w32 (by unfold maxCount at hlt; rw [hb32]; omega)
                    (by unfold maxCount; rw [hb32]; omega)]
                  simp; omega
                have hadd : BinOp.eval .add .w32 (UInt64.ofNat (rc - 1)) 1 = some (UInt64.ofNat rc) := by
                  rw [show (1 : Word) = UInt64.ofNat 1 from rfl,
                    binOp_add_ofNat .w32 (by unfold maxCount at hlt; rw [hb32]; omega)]
                  congr 2; omega
                have hwr : mem.write? .w32 (slot.address + 4) (UInt64.ofNat rc) =
                    .ok (storeCount mem slot.address (UInt64.ofNat rc)) :=
                  write?_ok (fun j hj => by
                    have hj4 : j < 4 := by simp [X86.Width.bytes] at hj; omega
                    rw [IxCC.Rt.Rc.Procs.cell_offset4]; exact (hcell.access (4 + j) (by omega)).2)
                have hincStep : IncStep mem slot.address (storeCount mem slot.address (UInt64.ofNat rc)) :=
                  Or.inr (Or.inr ⟨UInt64.ofNat (rc - 1), UInt64.ofNat rc, hcell.pointer_branch,
                    hcell.count_load, hcell.rc_not_slt_zero, hne, hadd, hwr⟩)
                have hret := inc_returns (ctx := context) hinc hincStep
                let retFrame : Frame := { fn := incFn, label := 5, pos := 0, env := {}, dsts := [] }
                have hstar := hret retFrame [] rfl
                have hdone : Lir.step P
                    (State.mk (storeCount mem slot.address (UInt64.ofNat rc)) context [retFrame]) =
                    .done [] (storeCount mem slot.address (UInt64.ofNat rc)) :=
                  Lir.step_ret_done hinc rfl rfl rfl (evalArgs_nil _)
                have hok : Sem.Reaches (semStep P)
                    (State.mk mem context ({ fn := incFn, label := 0, pos := 0, env := incEnv slot.address } :: [retFrame]))
                    0 (.ok ([], storeCount mem slot.address (UInt64.ofNat rc))) :=
                  Sem.Reaches.of_final hstar (Lir.semStep_done.mpr hdone ▸ Sem.Final.done) (Nat.le_refl _)
                have heq := Sem.Reaches.det hok (hfail1 [retFrame] 0)
                cases heq

/-! ## Section 4: Static-Kind `wrapOfList` Specifications (`.boxed` & `.packed w`) -/

/-- **Non-vacuous unified-heap specification of static-kind `wrapOfList (t.forKind k)`** on any
finite boxed linked list `ListInHeap H nilCtor consCtor listVal vs locs` in `UnifiedAllocatorReady`:
* Empty list (`vs = []`): returns `1` (the empty array immediate `.ctor0 (Fir.arrInfo 0)`) in 0
  charges, leaving `H`, `mem`, and `external` unchanged.
* Non-empty list (`0 < vs.length`): calls `Ops.ofList` at static kind `k` (`.boxed` or any
  `.packed pw`, requiring `hkElems` for packed elements) and returns a fresh non-empty `ArrCell`
  of kind `k` matching `(H₁.alloc .rc (Own.Plain.arrBody vs)).2` with `ArrKindsPreserved` and
  `LiveArrKind`, OR halts with `.resource .heap`. -/
theorem wrapOfList_boxed_unified
    {P : Program} {t : ArrStaticFns} {wrapId : ElemKind → Src.ArrOp → Option FunId} {ll : ListLayout}
    (hok : ArrWrapperOk P t wrapId ll) (hll : ll.ok = true)
    {k : ElemKind} {fn : FunId} (hfn : P.funcs[fn]? = some (wrapOfList (t.forKind k)))
    {H : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H)
    {nilCtor consCtor : Fir.CtorInfo}
    (hnil : nilCtor.nobj = 0 ∧ nilCtor.nscalar = 0 ∧ nilCtor.tag = ll.nilTag)
    (hcons : consCtor.key ≠ .arr ∧ consCtor.nobj = 2 ∧ consCtor.nscalar = 0 ∧
      consCtor.tag = ll.consTag ∧ consCtor.fieldKinds = [.shared, .shared])
    {listVal : RVal} {vs : List RVal} {locs : List Nat} {wL : Word}
    (hlist : ListInHeap H nilCtor consCtor listVal vs locs)
    (hwL : valueWord addresses listVal = some wL)
    (hkElems : ∀ pw, k = .packed pw → ∀ v ∈ vs, ∃ n, v = .lit (.nat n) ∧ n < 2 ^ pw.bits) :
    (vs = [] ∧
      Returns1 P fn (env1 wL) mem context 0 1 mem ∧
      valueWord addresses (.ctor0 (Fir.arrInfo 0)) = some 1) ∨
    (0 < vs.length ∧
      ((∃ (H₁ : Heap nc) (b : Word) (mem' : Memory) (bump' : Word) (slots' : List Slot)
          (lists' : Nat → List Word) (charges : Nat),
        Own.Plain.incList H vs = some H₁ ∧
        H₁.size = H.size ∧
        Returns1 P fn (env1 wL) mem context charges b mem' ∧
        UnifiedAllocatorReady (H₁.alloc .rc (Own.Plain.arrBody vs)).2
          (placeAddr addresses H.size b) mem'
          (fun k => external k + refsIn k [.loc H.size])
          context base bump' limit slots' lists' ∧
          ReservedKept slots slots' ∧
        ArrKindsPreserved H (H₁.alloc .rc (Own.Plain.arrBody vs)).2 addresses
          (placeAddr addresses H.size b) mem mem' ∧
        LiveArrKind (placeAddr addresses H.size b) mem' H.size k ∧
        valueWord (placeAddr addresses H.size b) (.loc H.size) = some b ∧
        HeapOk (H₁.alloc .rc (Own.Plain.arrBody vs)).2 ∧
        (∀ l, l < H.size → placeAddr addresses H.size b l = addresses l) ∧
        mem'.readable = mem.readable ∧
        mem'.writable = mem.writable) ∨
      (∀ rest : List Frame, ∃ c : Nat, ∀ clock : Nat,
        Sem.Reaches (semStep P)
          (State.mk mem context ({ fn, label := 0, pos := 0, env := env1 wL } :: rest))
          (clock + c) (.resource .heap)))) := by
  cases hlist with
  | nil =>
    have hnilW := valueWord_nilCtor addresses hll hnil
    have hwEq : wL = ll.nilWord := Option.some.inj (hwL.symm.trans hnilW)
    subst hwEq
    refine Or.inl ⟨rfl, ?_, valueWord_emptyArr addresses⟩
    refine returns1_of_star (lbl := 1) (env' := env1 ll.nilWord) hfn rfl rfl (by arg_eval)
      (fun rest => ?_)
    exact star_br_true_fwd hfn rfl rfl rfl rfl (by unfold env1; arg_eval) (by arg_eval)
      (ListLayout.nilWord_odd hll) (evalArgs_nil _) rfl rfl (.refl _)
  | @cons loc0 refs0 hd0 tl0 vs' locs' hcell0 hrest0 =>
    refine Or.inr ⟨Nat.zero_lt_succ _, ?_⟩
    have hlist' : ListInHeap H nilCtor consCtor (.loc loc0) (hd0 :: vs') (loc0 :: locs') :=
      .cons hcell0 hrest0
    obtain ⟨xs, cells, hrel, hlat, hslots, hdup, hbnd, hfl⟩ :=
      listInHeap_extract h hHok hll hnil hcons hlist' hwL
    have hlenEq : xs.length = (hd0 :: vs').length := (listRel_len hrel).symm
    have heven : Cond.holds .tnz .w64 wL 1 = false := by
      cases hlat with
      | nil => simp at hlenEq
      | cons hw _ _ _ _ => exact hw
    have hptr : ∀ y ∈ xs, Cond.holds .tnz .w64 y 1 = false → y.toNat + 8 ≤ 2 ^ 64 :=
      h.listRel_hptr hrel hdup
    have hhd : ∀ y ∈ xs, Cond.holds .tnz .w64 y 1 = false →
        SrcApart context base bump limit lists (y + 4) 4 := by
      intro y hy hp
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
      have hjv : j < (hd0 :: vs').length := by rw [listRel_len hrel]; exact hj
      have hvw := listRel_get hrel j hjv hj
      obtain ⟨_, _, _, slot, _, _, hsm, hsk, hsa, hcell⟩ :=
        h.val_word_ptr_fit hvw (hdup _ (List.getElem_mem hjv)) hp
      have halloc := h.idle.slot_allocated hsm (by rw [hsk]; intro hk; cases hk)
      have h16 := hcell.classBytes_ge_16
      have hfit := hcell.fit
      rw [← hsa]
      exact (halloc.srcApart h.toArrayAllocator).countWord (by omega) (by rw [hsa]; omega)
    have hap : ∀ c ∈ cells, SrcApart context base bump limit lists c 24 := by
      intro c hc
      obtain ⟨s, hsm, rfl, hcls, hnf⟩ := hslots c hc
      have halloc := h.idle.slot_allocated hsm hnf
      rw [hcls, ListLayout.consCls_bytes] at halloc
      exact halloc.srcApart h.toArrayAllocator
    have hcl : ∀ x, CountWords xs x → ∀ c ∈ cells, ¬ (c.toNat + 8 ≤ x ∧ x < c.toNat + 24) := by
      intro x hx c hc
      obtain ⟨s, hsm, rfl, hcls, _⟩ := hslots c hc
      have hap8 := h.listRel_countWords_apart_plus8 hrel hdup hsm x hx
      rw [hcls, ListLayout.consCls_bytes] at hap8
      exact hap8
    have hto2 : ∀ rest : List Frame, Sem.Star (semStep P)
        (State.mk mem context ({ fn, label := 0, pos := 0, env := env1 wL } :: rest)) 0
        (State.mk mem context ({ fn, label := 2, pos := 0, env := env1 wL } :: rest)) := fun rest =>
      star_br_false_fwd hfn rfl rfl rfl rfl (by unfold env1; arg_eval) (by arg_eval)
        heven (evalArgs_nil _) rfl rfl (.refl _)
    have hlen64 : xs.length < 2 ^ 64 := by
      have hlt_all : ∀ {H0 : Heap nc} {v0 : RVal} {vs0 : List RVal} {ls0 : List Nat},
          HeapOk H0 → ListInHeap H0 nilCtor consCtor v0 vs0 ls0 →
          (∀ l ∈ ls0, l < H0.size) ∧ ls0.Pairwise (· > ·) := by
        intro H0 v0 vs0 ls0 hok0 hl0
        induction hl0 with
        | nil => exact ⟨(fun _ hm => by cases hm), List.Pairwise.nil⟩
        | @cons l r hd tl vs0 ls0 hc hr ih =>
          have hltL : l < H0.size := Own.Proof.cell?_some hc
          have hgt : ∀ k ∈ ls0, l > k := by
            intro k hk
            cases hr with
            | nil => cases hk
            | @cons l2 r2 hd2 tl2 vs2 ls2 hc2 hr2 =>
              have hl2 : l2 < l := (hok0 l r .dyn _ hc).2.2.2.2 l2 (by simp)
              rcases List.mem_cons.mp hk with rfl | hk'
              · exact hl2
              · have hgt2 := List.rel_of_pairwise_cons ih.2 hk'; omega
          exact ⟨fun k hk => by rcases List.mem_cons.mp hk with rfl | hk'; exact hltL; exact ih.1 k hk',
            List.pairwise_cons.mpr ⟨hgt, ih.2⟩⟩
      have hpw := (hlt_all hHok hlist').2
      have hnd : (loc0 :: locs').Nodup := hpw.imp (fun {a b} h => Nat.ne_of_gt h)
      have hcardSub : ∀ {as bs : List Nat}, as.Nodup → (∀ a ∈ as, a ∈ bs) → as.length ≤ bs.length := by
        intro as
        induction as with
        | nil => intro _ _ _; simp
        | cons a as ih =>
          intro bs hnd' hsub'
          obtain ⟨hna, hnd''⟩ := List.nodup_cons.mp hnd'
          have ha : a ∈ bs := hsub' a List.mem_cons_self
          have hle' := ih (bs := bs.erase a) hnd'' (fun x hx => by
            have hne : x ≠ a := fun e => hna (e ▸ hx)
            exact (List.mem_erase_of_ne hne).mpr (hsub' x (List.mem_cons_of_mem _ hx)))
          have hlenE : (bs.erase a).length + 1 = bs.length := by
            rw [List.length_erase_of_mem ha]
            have hpos : 0 < bs.length := List.length_pos_of_mem ha; omega
          simp; omega
      have hsub : (loc0 :: locs').length ≤ slots.length := by
        let keys := slots.filterMap fun s => match s.kind with | .live k => some k | _ => none
        have hsubK : ∀ l ∈ loc0 :: locs', l ∈ keys := by
          intro l hl
          have hlive : ∀ {v0 : RVal} {vs0 : List RVal} {ls0 : List Nat},
              ListInHeap H nilCtor consCtor v0 vs0 ls0 → ∀ k ∈ ls0,
                ∃ r hd tl, H.cell? k = some (.live r .dyn { ctor := consCtor, fields := [hd, tl] }) := by
            intro v0 vs0 ls0 h0
            induction h0 with
            | nil => intro _ hm; cases hm
            | @cons l1 r1 hd1 tl1 vs1 ls1 hc1 _ ih1 =>
              intro k hk
              rcases List.mem_cons.mp hk with rfl | hk'
              · exact ⟨r1, hd1, tl1, hc1⟩
              · exact ih1 k hk'
          obtain ⟨r, hd, tl, hcl'⟩ := hlive hlist' l hl
          obtain ⟨_, s, hsm, hsk, _, _, _⟩ := h.idle.live_ctor hcl' hcons.1
          exact List.mem_filterMap.mpr ⟨s, hsm, by simp [hsk]⟩
        exact Nat.le_trans (hcardSub hnd hsubK) (List.length_filterMap_le _ _)
      have hslotsLt : slots.length < 2 ^ 63 := by
        have hnod : (slots.map (fun s => s.address.toNat)).Nodup := by
          rw [List.Nodup, List.pairwise_iff_getElem]
          intro i j hi hj hij heq
          have hi' : i < slots.length := by simpa using hi
          have hj' : j < slots.length := by simpa using hj
          simp only [List.getElem_map] at heq
          have hd := h.idle.slot_disjoint i j slots[i] slots[j]
            (List.getElem?_eq_getElem hi') (List.getElem?_eq_getElem hj') (Nat.ne_of_lt hij)
          have h8i := h.idle.slot_bytes_pos (List.getElem_mem hi')
          have h8j := h.idle.slot_bytes_pos (List.getElem_mem hj')
          omega
        have hmemR : ∀ a ∈ slots.map (fun s => s.address.toNat), a ∈ List.range bump.toNat := by
          intro a ha
          obtain ⟨s, hsm, rfl⟩ := List.mem_map.mp ha
          have hv := h.idle.slot_valid s hsm
          have h8 := h.idle.slot_bytes_pos hsm
          exact List.mem_range.mpr (by omega)
        have hbl := h.idle.bounds
        have := hcardSub hnod hmemR
        simp only [List.length_map, List.length_range] at this; omega
      have hlenL := hlist'.length_eq
      omega
    cases k with
    | packed pw =>
      have hofFn : P.funcs[(t.forKind (.packed pw)).ofList]? =
          some (Ops.ofList (t.packed pw).ops (.packed pw)) := hok.packedOfList pw
      have hfP : FnsOk P (t.packed pw).ops (.packed pw) := hok.packedFns pw
      let rawXs := xs.map (fun x : Word => x >>> 1)
      have hrawLen : rawXs.length = xs.length := List.length_map _
      have hrelP_and_box :
          ListRel (arrElemRel addresses (.packed pw)) (hd0 :: vs') rawXs ∧
          rawXs.map boxImm = xs ∧
          ∀ y ∈ rawXs, y.toNat < 2 ^ 63 := by
        have haux : ∀ {vs0 : List RVal} {xs0 : List Word},
            ListRel (fun v u => valueWord addresses v = some u) vs0 xs0 →
            (∀ v ∈ vs0, ∃ n, v = .lit (.nat n) ∧ n < 2 ^ pw.bits) →
            ListRel (arrElemRel addresses (.packed pw)) vs0 (xs0.map (fun x : Word => x >>> 1)) ∧
            (xs0.map (fun x : Word => x >>> 1)).map boxImm = xs0 ∧
            ∀ y ∈ xs0.map (fun x : Word => x >>> 1), y.toNat < 2 ^ 63 := by
          intro vs0 xs0 hr hel
          induction hr with
          | nil => exact ⟨.nil, rfl, fun _ hm => by cases hm⟩
          | @cons v0 x0 vs1 xs1 hv0 _ ih =>
            obtain ⟨n, rfl, hnLt⟩ := hel v0 List.mem_cons_self
            have hlt63 : n < 2 ^ 63 ∧ x0 = UInt64.ofNat (2 * n + 1) := by
              simp only [valueWord, Rt.natWord, Rt.natLimit] at hv0
              by_cases h63 : n < 2 ^ 63
              · simp only [h63, ↓reduceIte, Option.some.injEq] at hv0; exact ⟨h63, hv0.symm⟩
              · simp [h63] at hv0
            obtain ⟨hn63, hx0⟩ := hlt63
            have hshr : x0 >>> 1 = UInt64.ofNat n := by
              apply UInt64.toNat_inj.mp
              rw [hx0, UInt64.toNat_shiftRight, show (1 : Word).toNat % 64 = 1 from rfl,
                Nat.shiftRight_eq_div_pow, u64_toNat_ofNat_lt (by omega),
                u64_toNat_ofNat_lt (by omega)]
              omega
            have hy63 : (x0 >>> 1).toNat < 2 ^ 63 := by
              rw [hshr, u64_toNat_ofNat_lt (by omega)]; exact hn63
            have hbox1 : boxImm (x0 >>> 1) = x0 := by
              rw [boxImm, hshr, u64_toNat_ofNat_lt (by omega), ← hx0]
            obtain ⟨ih1, ih2, ih3⟩ := ih (fun u hu => hel u (List.mem_cons_of_mem _ hu))
            refine ⟨.cons ⟨n, rfl, hnLt, hshr⟩ ih1, by simp [hbox1, ih2], fun y hy => ?_⟩
            rcases List.mem_cons.mp hy with rfl | hy'
            · exact hy63
            · exact ih3 y hy'
        exact haux hrel (hkElems pw rfl)
      obtain ⟨hrelP, hboxEq, h63P⟩ := hrelP_and_box
      have hlatP : ListAt mem wL (rawXs.map boxImm) cells := by rwa [hboxEq]
      have hfitsP : ∀ y ∈ rawXs, (ElemKind.packed pw).Fits y := by
        intro y hy
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
        have hjv : j < (hd0 :: vs').length := by rw [listRel_len hrelP]; exact hj
        exact arrElemRel_packed_fits (listRel_get hrelP j hjv hj)
      by_cases hcan : rawXs.length ≤ (ElemKind.packed pw).maxCap ∧
          AllocRoom bump limit lists (.packed pw) rawXs.length
      · obtain ⟨hmaxCap, hroom⟩ := hcan
        obtain ⟨b, mem', bump', lists', hret, hac, halloc', _, _, hpost, hstep⟩ :=
          ofList_packed_step hofFn hfP h.toArrayAllocator hlatP hap hfitsP h63P hmaxCap hroom
        have hinc0 : Own.Plain.incList H (hd0 :: vs') = some H :=
          listRel_arrElemRel_packed_incList hrelP
        have hnlP := listRel_arrElemRel_packed_nonloc hrelP
        have hbal2 : Balance (H.alloc .rc (Own.Plain.arrBody (hd0 :: vs'))).2
            (fun k => external k + refsIn k [.loc H.size]) [] := by
          intro k
          have hb0 := h.idle.balance k
          simp only [Option.toList_none, List.nil_append, unifiedCursorTokens, List.map_nil,
            List.flatten_nil, refsIn, Nat.add_zero] at hb0 ⊢
          rw [Own.Rc.dynCount_alloc, Own.Rc.edgeCount_alloc]
          have hru := listRel_arrElemRel_packed_refsIn hrelP k
          by_cases hk' : k = H.size
          · subst hk'; rw [Own.Rc.dynCount_fresh H] at hb0; simp [Own.Plain.arrBody, hru]; omega
          · have hne' : ¬ RVal.loc H.size = RVal.loc k := fun e => by cases e; exact hk' rfl
            simp [hk', hne', Own.Plain.arrBody, hru]; omega
        obtain ⟨slots', hkept', hready'⟩ := h.install_fresh_arr_kept hHok trivial (show 0 < (hd0 :: vs').length by simp)
          hstep halloc' hac hrelP hbnd hpost (fun ch hm => absurd rfl (hnlP _ hm ch)) hbal2
        have hakAll : ArrKindsPreserved H (H.alloc .rc (Own.Plain.arrBody (hd0 :: vs'))).2 addresses
            (placeAddr addresses H.size b) mem mem' :=
          h.allocStep_arrKindsPreserved hstep hpost (fun l' r' m' b' hl' hc' => by
            rw [(Own.Proof.Ext.alloc .rc H _).2 l' hl'] at hc'; exact ⟨r', m', b', hc'⟩)
        have hnewKind : LiveArrKind (placeAddr addresses H.size b) mem' H.size (.packed pw) :=
          LiveArrKind.of_arrCell (placeAddr_new addresses H.size b) hac
        have hHok2 : HeapOk (H.alloc .rc (Own.Plain.arrBody (hd0 :: vs'))).2 :=
          Own.Rc.heapOk_alloc hHok ⟨by simp [Own.Plain.arrBody, Own.Plain.arrInfo_arity],
            by simp [Own.Plain.arrBody, Own.Plain.arrInfo_arity],
            fun ch hm => absurd rfl (hnlP _ hm ch)⟩
        refine Or.inl ⟨H, b, mem', bump', slots', lists', 2 * rawXs.length + 3 + 1,
          hinc0, rfl, ?_, hready', hkept', hakAll, hnewKind, placeAddr_new addresses H.size b, hHok2,
          fun l hl => by simp [placeAddr, Nat.ne_of_lt hl], hpost.readable, hpost.writable⟩
        refine returns1_of_star (lbl := 2) (env' := (env1 wL).insert 1 b) hfn rfl rfl (by arg_eval)
          (fun rest => ?_)
        refine star_cast ((hto2 rest).trans (c' := 2 * rawXs.length + 3 + 1) ?_) (by omega)
        exact star_call1_wrap (c' := 0) hfn rfl (by body_pos) rfl (evalArgs1 (by unfold env1; arg_eval))
          hofFn rfl hret (.refl _) (by omega)
      · have href : Refused bump limit lists (.packed pw) xs.length := by
          unfold Refused
          by_cases hcap : (ElemKind.packed pw).maxCap < xs.length
          · exact Or.inl hcap
          · right; refine ⟨by omega, ?_⟩
            have hnoRoom : ¬ AllocRoom bump limit lists (.packed pw) xs.length :=
              fun hr => hcan ⟨by omega, by rwa [hrawLen]⟩
            unfold AllocRoom at hnoRoom
            cases hl : lists (allocClass (.packed pw) xs.length) with
            | nil => exact ⟨rfl, Nat.lt_of_not_ge (fun hle => hnoRoom (Or.inr hle))⟩
            | cons a as => exact absurd (Or.inl (by simp [hl])) hnoRoom
        refine Or.inr (fun rest => ⟨xs.length + 4, fun clock => ?_⟩)
        have hcall := reaches_call (lbl := 2) (pos := 0) (env := env1 wL) (rest := rest)
          (k := clock + xs.length + 3) hfn rfl (by body_pos) rfl (evalArgs1 (by unfold env1; arg_eval))
          hofFn rfl (ofList_refuses hofFn hfP h.toArrayAllocator hlat hlen64 href _ clock)
        have hcomb := Sem.Reaches.star (hto2 rest) hcall
        rwa [show clock + xs.length + 3 + 1 + 0 = clock + (xs.length + 4) by omega] at hcomb
    | boxed =>
      by_cases hcan : xs.length ≤ ElemKind.boxed.maxCap ∧ AllocRoom bump limit lists .boxed xs.length
      · obtain ⟨hmaxCap, hroom⟩ := hcan
        rcases h.incList_or_sat hok.fns.inc (hd0 :: vs') xs hrel hdup with
          ⟨H₁, memI, hinc, hall, h1, hprotI⟩ |
          ⟨pre, z, suf, memF, hsplit, hpre, hptrZ, hfitZ, hcntZ⟩
        · obtain ⟨b, mem', bump', lists', hret, hac, halloc', _, _, hpost, _, hstep⟩ :=
            ofList_boxed_step hok.ofList hok.fns h.toArrayAllocator hlat hap hmaxCap hroom
              hall hptr hhd hcl
          obtain ⟨hsz1, hc1⟩ := incList_cell_exact hinc hHok
          have hHok1 : HeapOk H₁ := (Own.Plain.incList_shape hHok hinc).1
          have hvb1 : ∀ u ∈ hd0 :: vs', Own.Plain.Bounded H₁.size u := by
            intro u hu; rw [hsz1]; exact hbnd u hu
          have hfl1 : ∀ child, .loc child ∈ hd0 :: vs' →
              ∃ cr cb, H₁.cell? child = some (.live cr .dyn cb) := by
            intro child hm
            obtain ⟨cr, cb, hch⟩ := hfl child hm
            exact ⟨cr + refsIn child (hd0 :: vs'), cb, by rw [hc1 child, hch]⟩
          have hbal2 : Balance (H₁.alloc .rc (Own.Plain.arrBody (hd0 :: vs'))).2
              (fun k => external k + refsIn k [.loc H₁.size]) [] := by
            intro k
            have hb1 := h1.idle.balance k
            simp only [Option.toList_none, List.nil_append, unifiedCursorTokens, List.map_nil,
              List.flatten_nil, refsIn, Nat.add_zero] at hb1 ⊢
            rw [Own.Rc.dynCount_alloc, Own.Rc.edgeCount_alloc]
            by_cases hk : k = H₁.size
            · subst hk
              have hdz := Own.Rc.dynCount_fresh H₁
              rw [hdz] at hb1
              have hru : refsIn H₁.size (hd0 :: vs') = 0 := by
                apply Own.Plain.refsIn_zero_of_avoid
                intro u hu heq; subst heq; have : H₁.size < H₁.size := hvb1 _ hu; omega
              simp [Own.Plain.arrBody, hru]; omega
            · have hne' : ¬ RVal.loc H₁.size = RVal.loc k := fun e => by cases e; exact hk rfl
              simp only [hk, ↓reduceIte, hne', Own.Plain.arrBody, refsIn] at hb1 ⊢; omega
          obtain ⟨slots', hkept', hready'⟩ := h1.install_fresh_arr_kept hHok1 trivial
            (show 0 < (hd0 :: vs').length by simp) hstep halloc' hac hrel hvb1 hpost hfl1 hbal2
          have htagI := h.incAll_liveTagPreserved hrel hdup hall hHok hinc
          have hak1 : ArrKindsPreserved H₁ (H₁.alloc .rc (Own.Plain.arrBody (hd0 :: vs'))).2 addresses
              (placeAddr addresses H₁.size b) memI mem' :=
            h1.allocStep_arrKindsPreserved hstep hpost (fun l' r' m' b' hl' hc' => by
              rw [(Own.Proof.Ext.alloc .rc H₁ _).2 l' hl'] at hc'; exact ⟨r', m', b', hc'⟩)
          have hakAll : ArrKindsPreserved H (H₁.alloc .rc (Own.Plain.arrBody (hd0 :: vs'))).2 addresses
              (placeAddr addresses H.size b) mem mem' := by
            intro l' r' m' b' k' hl' hc' hk'
            have hl1' : l' < H₁.size := by omega
            have hc1' : H₁.cell? l' = some (.live r' m' b') := by
              rwa [(Own.Proof.Ext.alloc .rc H₁ _).2 l' hl1'] at hc'
            have hkI : LiveArrKind addresses memI l' k' := by
              obtain ⟨addr, ha, hload⟩ := hk'
              exact ⟨addr, ha, (htagI l' r' m' b' addr hc1' ha).trans hload⟩
            rw [← hsz1]
            exact hak1 l' r' m' b' k' hl1' hc' hkI
          have hnewKind : LiveArrKind (placeAddr addresses H.size b) mem' H.size .boxed :=
            LiveArrKind.of_arrCell (placeAddr_new addresses H.size b) hac
          rw [hsz1] at hready'
          have hHok2 : HeapOk (H₁.alloc .rc (Own.Plain.arrBody (hd0 :: vs'))).2 :=
            Own.Rc.heapOk_alloc hHok1 ⟨by simp [Own.Plain.arrBody, Own.Plain.arrInfo_arity],
              by simp [Own.Plain.arrBody, Own.Plain.arrInfo_arity],
              fun k hk => hvb1 (.loc k) hk⟩
          refine Or.inl ⟨H₁, b, mem', bump', slots', lists', 3 * xs.length + 4, hinc, hsz1, ?_,
            hready', hkept', hakAll, hnewKind, placeAddr_new addresses H.size b, hHok2,
            fun l hl => by simp [placeAddr, Nat.ne_of_lt hl],
            hpost.readable.trans hprotI.readable, hpost.writable.trans hprotI.writable⟩
          refine returns1_of_star (lbl := 2) (env' := (env1 wL).insert 1 b) hfn rfl rfl
            (by arg_eval) (fun rest => ?_)
          refine star_cast ((hto2 rest).trans (c' := 3 * xs.length + 4) ?_) (by omega)
          exact star_call1_wrap (c' := 0) hfn rfl (by body_pos) rfl
            (evalArgs1 (by unfold env1; arg_eval)) hok.ofList rfl hret (.refl _) (by omega)
        · refine Or.inr (fun rest => ⟨xs.length + 2 * pre.length + 5, fun clock => ?_⟩)
          have hfailTransport : ∀ (m' : Memory) (b : Word) (cls : Nat),
              MemFrame memF m' (fun y => AllocBytes context lists y ∨ CellBytes b cls y) →
              (∀ x, CountWords [z] x → ¬ (AllocBytes context lists x ∨ CellBytes b cls x)) →
              ∀ rest' clock', Sem.Reaches (semStep P)
                (State.mk m' context ({ fn := t.boxed.ops.inc, label := 0, pos := 0, env := incEnv z } :: rest'))
                clock' (.resource .heap) := by
            intro m' b cls hmf hczT rest' clock'
            have h4 : (z + 4).toNat = z.toNat + 4 := IxCC.Rt.Rc.Procs.countAddress hfitZ
            have hcnt' : loadWord m' .w32 .zero (z + 4) = some (UInt64.ofNat (maxCount - 1)) :=
              hmf.load hcntZ (by rw [h4]; simp [X86.Width.bytes]; omega)
                (fun k h1 h2 => hczT k ⟨z, List.mem_cons_self, hptrZ, by rw [h4] at h1; omega,
                  by rw [h4] at h2; simp [X86.Width.bytes] at h2; omega⟩)
            exact inc_step_fail_of_load hok.fns.inc hptrZ hcnt' rest' clock'
          have hcall := reaches_call (lbl := 2) (pos := 0) (env := env1 wL) (rest := rest)
            (k := clock + xs.length + 2 * pre.length + 4) hfn rfl (by body_pos) rfl
            (evalArgs1 (by unfold env1; arg_eval)) hok.ofList rfl
            (ofList_boxed_inc_fails hok.ofList hok.fns h.toArrayAllocator hlat hap hmaxCap hroom
              hsplit hpre hptr hhd hcl hfailTransport _ clock)
          have hcomb := Sem.Reaches.star (hto2 rest) hcall
          rwa [show clock + xs.length + 2 * pre.length + 4 + 1 + 0 =
            clock + (xs.length + 2 * pre.length + 5) by omega] at hcomb
      · have href : Refused bump limit lists .boxed xs.length := by
          unfold Refused
          by_cases hcap : ElemKind.boxed.maxCap < xs.length
          · exact Or.inl hcap
          · right; refine ⟨by omega, ?_⟩
            have hnoRoom : ¬ AllocRoom bump limit lists .boxed xs.length := fun hr => hcan ⟨by omega, hr⟩
            unfold AllocRoom at hnoRoom
            cases hl : lists (allocClass .boxed xs.length) with
            | nil => exact ⟨rfl, Nat.lt_of_not_ge (fun hle => hnoRoom (Or.inr hle))⟩
            | cons a as => exact absurd (Or.inl (by simp [hl])) hnoRoom
        refine Or.inr (fun rest => ⟨xs.length + 4, fun clock => ?_⟩)
        have hcall := reaches_call (lbl := 2) (pos := 0) (env := env1 wL) (rest := rest)
          (k := clock + xs.length + 3) hfn rfl (by body_pos) rfl
          (evalArgs1 (by unfold env1; arg_eval)) hok.ofList rfl
          (ofList_refuses hok.ofList hok.fns h.toArrayAllocator hlat hlen64 href _ clock)
        have hcomb := Sem.Reaches.star (hto2 rest) hcall
        rwa [show clock + xs.length + 3 + 1 + 0 = clock + (xs.length + 4) by omega] at hcomb

/-- `Own.Plain.evalArr H .ofList vs` is always `.stuck` because `Own.pmodel` sets `asList _ := none`.
This immediately integrates `wrapOfList` into `arr_wrapper_spec` (while `wrapOfList_boxed_unified`
provides the full non-vacuous unified-heap specification over `ListInHeap`). -/
theorem wrapOfList_spec_stuck {H : Heap nc} {vs : List RVal} :
    Own.Plain.evalArr H .ofList vs = .stuck := by
  match vs with
  | [l] => rfl
  | [] | _ :: _ :: _ => rfl

/-! ## Section 5: `wrapToList` Specification (`toList_loop_unified` & `wrapToList_boxed_unified`) -/

/-- Build a `Gen.LiveCell` for a freshly allocated 2-field `List.cons` cell with header
`ll.consHeader`, head word `hdW` at `c + 8`, and tail word `tlW` at `c + 16`. -/
private theorem cons_liveCell_of_cellDone
    {ll : ListLayout} (hll : ll.ok = true)
    {consCtor : Fir.CtorInfo}
    (hcons : consCtor.key ≠ .arr ∧ consCtor.nobj = 2 ∧ consCtor.nscalar = 0 ∧
      consCtor.tag = ll.consTag ∧ consCtor.fieldKinds = [.shared, .shared])
    {mem m1 : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    {c bump' : Word} {lists' : Nat → List Word}
    (hD : CellDone mem m1 ctx base bump limit lists ListLayout.consCls ll.consHeader c bump' lists')
    {addresses : AddressMap} {hd tl : RVal} {hdW tlW : Word}
    (hhdW : valueWord addresses hd = some hdW)
    (htlW : valueWord addresses tl = some tlW) :
    let m2 := m1.write .w64 (c + 8) hdW
    let m3 := m2.write .w64 (c + 16) tlW
    m1.write? .w64 (c + 8) hdW = .ok m2 ∧
    m2.write? .w64 (c + 16) tlW = .ok m3 ∧
    MemFrame m1 m3 (CellBytes c ListLayout.consCls) ∧
    ArrayAllocator m3 ctx base bump' limit lists' ∧
    Gen.LiveCell addresses m3 c 1 { ctor := consCtor, fields := [hd, tl] } := by
  have ⟨hlayOk, hconsCls, hconsBytes⟩ :=
    ListLayout.cons_layout_ok hll ⟨hcons.2.1, hcons.2.2.1, hcons.2.2.2.1⟩
  have hcb24 : classBytes ListLayout.consCls = 24 := rfl
  have hcfit := hD.fit
  rw [hcb24] at hcfit
  have h8 : (c + 8).toNat = c.toNat + 8 := addr_toNat (a := c) (i := 8) (by omega)
  have h16 : (c + 16).toNat = c.toNat + 16 := addr_toNat (a := c) (i := 16) (by omega)
  have hoff8 : ∀ k, k < 8 → c + 8 + UInt64.ofNat k = c + UInt64.ofNat (8 + k) := by
    intro k hk
    apply UInt64.toNat_inj.mp
    rw [addr_toNat (by rw [h8]; omega), h8, addr_toNat (by omega)]; omega
  have hoff16 : ∀ k, k < 8 → c + 16 + UInt64.ofNat k = c + UInt64.ofNat (16 + k) := by
    intro k hk
    apply UInt64.toNat_inj.mp
    rw [addr_toNat (by rw [h16]; omega), h16, addr_toNat (by omega)]; omega
  have hw1 : m1.write? .w64 (c + 8) hdW = .ok (m1.write .w64 (c + 8) hdW) :=
    write?_ok (fun j hj => by
      have hj8 : j < 8 := by simp [X86.Width.bytes] at hj; omega
      rw [hoff8 j hj8]; exact (hD.access (8 + j) (by rw [hcb24]; omega)).2)
  let m2 := m1.write .w64 (c + 8) hdW
  have hw2 : m2.write? .w64 (c + 16) tlW = .ok (m2.write .w64 (c + 16) tlW) :=
    write?_ok (fun j hj => by
      have hj8 : j < 8 := by simp [X86.Width.bytes] at hj; omega
      rw [hoff16 j hj8]
      simpa [m2, Memory.write] using (hD.access (16 + j) (by rw [hcb24]; omega)).2)
  let m3 := m2.write .w64 (c + 16) tlW
  have f2 := MemFrame.write m1 .w64 (c + 8) hdW (by rw [h8]; simp [X86.Width.bytes]; omega)
  have f3 := MemFrame.write m2 .w64 (c + 16) tlW (by rw [h16]; simp [X86.Width.bytes]; omega)
  have hG2 : MemFrame m1 m3 (fun x => c.toNat + 8 ≤ x ∧ x < c.toNat + 24) :=
    (f2.mono (fun x hx => by unfold Span at hx; rw [h8] at hx; simp [X86.Width.bytes] at hx; omega)).trans
      (f3.mono (fun x hx => by unfold Span at hx; rw [h16] at hx; simp [X86.Width.bytes] at hx; omega))
  have hG : MemFrame m1 m3 (CellBytes c ListLayout.consCls) :=
    hG2.mono (fun x hx => by unfold CellBytes; rw [hcb24]; omega)
  have hal3 : ArrayAllocator m3 ctx base bump' limit lists' :=
    hD.alloc.frame hG (fun x hx => hD.allocated.not_allocBytes hD.alloc x hx.1 hx.2)
  have hhdr3 : WordAt m3 c ll.consHeader :=
    hG2.wordAt hD.header (by omega) (fun x x1 x2 hx => by omega)
  have htagLt : ll.consTag < 65536 := by
    have := (ListLayout.ok_bounds hll).2; unfold Rt.maxTag at this; omega
  have hreads := Gen.dynamicHeader_reads (by omega) (by decide) htagLt hhdr3
  have hhead3 : WordAt m3 (c + 8) hdW :=
    f3.wordAt (wordAt_write64 (fun k hk => by
      have hk8 : k < 8 := by simpa using hk
      rw [hoff8 k hk8]; exact (hD.access (8 + k) (by rw [hcb24]; omega)).1))
      (by rw [h8]; omega)
      (fun x x1 x2 hx => by
        unfold Span at hx; rw [h16] at hx; rw [h8] at x1 x2
        simp [X86.Width.bytes] at hx; omega)
  have htail3 : WordAt m3 (c + 16) tlW :=
    wordAt_write64 (fun k hk => by
      have hk8 : k < 8 := by simpa using hk
      rw [hoff16 k hk8]
      simpa [m2, Memory.write] using (hD.access (16 + k) (by rw [hcb24]; omega)).1)
  refine ⟨hw1, hw2, hG, hal3, ?_⟩
  refine {
    positive := by omega
    bounded := by unfold maxCount; omega
    layout := hlayOk
    arity := by simp [hcons.2.1, hcons.2.2.1]
    shared := by simpa [hcons.2.1] using hcons.2.2.2.2
    nonzero := hD.nonzero
    aligned := hD.aligned
    fit := by rw [hconsBytes]; exact hcfit
    readable := fun j hj => by
      rw [hG.readable]; exact (hD.access j (by rw [hconsBytes] at hj; rw [hcb24]; exact hj)).1
    writable := fun j hj => by
      rw [hG.writable]; exact (hD.access j (by rw [hconsBytes] at hj; rw [hcb24]; exact hj)).2
    header := by
      simpa [hcons.2.1, hconsCls, hcons.2.2.2.1] using hreads.1
    count := hreads.2
    fields := fun j val hj => by
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj; subst hj
        exact ⟨hdW, by simp [Gen.fieldWord, hcons.2.1, hhdW], by simpa using hhead3⟩
      | succ j' =>
        cases j' with
        | zero =>
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hj
          subst hj
          exact ⟨tlW, by simp [Gen.fieldWord, hcons.2.1, htlW], by simpa using htail3⟩
        | succ _ => simp at hj
  }

/-- Loop induction for `Ops.toList .boxed` directly over `UnifiedAllocatorReady`:
processes `j` remaining elements from index `j - 1` down to `0`, handling success, OOM
(`allocCell_refuses`), and refcount saturation (`inc_or_fails`) in one unified proof! -/
private theorem toList_loop_unified
    {P : Program} {t : ArrStaticFns} {wrapId : ElemKind → Src.ArrOp → Option FunId} {ll : ListLayout}
    (hok : ArrWrapperOk P t wrapId ll) (hll : ll.ok = true)
    {nilCtor consCtor : Fir.CtorInfo}
    (hcons : consCtor.key ≠ .arr ∧ consCtor.nobj = 2 ∧ consCtor.nscalar = 0 ∧
      consCtor.tag = ll.consTag ∧ consCtor.fieldKinds = [.shared, .shared])
    {lA : Nat} {bodyA : Body} {a : Word} {context base limit : Word}
    {external : Nat → Nat}
    (hctorA : bodyA.ctor = Fir.arrInfo bodyA.fields.length) :
    ∀ (j : Nat) (_hj : j ≤ bodyA.fields.length)
      {H : Heap nc} {addresses : AddressMap} {mem : Memory} {bump : Word}
      {slots : List Slot} {lists : Nat → List Word}
      {accVal : RVal} {accW : Word} {locs : List Nat} {e : Env},
      UnifiedAllocatorReady H addresses mem (fun k => external k + refsIn k [accVal])
        context base bump limit slots lists →
      HeapOk H →
      (∃ refsA, H.cell? lA = some (.live refsA .dyn bodyA)) →
      addresses lA = some a →
      loadWord mem .w16 .zero (a + 2) = some (UInt64.ofNat ElemKind.boxed.tag) →
      ListInHeap H nilCtor consCtor accVal (bodyA.fields.drop j) locs →
      valueWord addresses accVal = some accW →
      Own.Plain.Bounded H.size accVal →
      (∀ child, accVal = .loc child → ∃ cr cb, H.cell? child = some (.live cr .dyn cb)) →
      e[0]? = some a →
      e[2]? = some (UInt64.ofNat j) →
      e[3]? = some accW →
      (∃ (resVal : RVal) (H' : Heap nc) (locs' : List Nat) (resW : Word) (mem' : Memory)
          (bump' : Word) (addresses' : AddressMap) (slots' : List Slot)
          (lists' : Nat → List Word) (e' : Env),
        allocListStep consCtor H accVal (bodyA.fields.take j).reverse = some (resVal, H') ∧
        ListInHeap H' nilCtor consCtor resVal bodyA.fields locs' ∧
        UnifiedAllocatorReady H' addresses' mem' (fun k => external k + refsIn k [resVal])
          context base bump' limit slots' lists' ∧
          ReservedKept slots slots' ∧
        (∀ l r m b, l < H.size → H'.cell? l = some (.live r m b) →
          ∃ r0, H.cell? l = some (.live r0 m b)) ∧
        ArrKindsPreserved H H' addresses addresses' mem mem' ∧
        valueWord addresses' resVal = some resW ∧
        HeapOk H' ∧
        H.size + j = H'.size ∧
        (∀ l, l < H.size → addresses' l = addresses l) ∧
        mem'.readable = mem.readable ∧
        mem'.writable = mem.writable ∧
        e'[3]? = some resW ∧
        ∀ rest : List Frame, Sem.Star (semStep P)
          (State.mk mem context ({ fn := t.boxed.toList, label := 1, pos := 0, env := e } :: rest))
          (3 * j)
          (State.mk mem' context ({ fn := t.boxed.toList, label := 3, pos := 0, env := e' } :: rest))) ∨
      (∀ rest : List Frame, ∃ c : Nat, ∀ clock : Nat,
        Sem.Reaches (semStep P)
          (State.mk mem context ({ fn := t.boxed.toList, label := 1, pos := 0, env := e } :: rest))
          (clock + c) (.resource .heap)) := by
  intro j
  induction j with
  | zero =>
    intro _ H addresses mem bump slots lists accVal accW locs e h hHok _ _ _ hlist haccW _ _ _ h2 h3
    refine Or.inl ⟨accVal, H, locs, accW, mem, bump, addresses, slots, lists, e,
      rfl, by simpa using hlist, h, ReservedKept.refl slots, fun _ r _ _ _ hc => ⟨r, hc⟩, ArrKindsPreserved.refl H addresses mem,
      haccW, hHok, by omega, fun _ _ => rfl, rfl, rfl, h3, fun rest => ?_⟩
    exact star_br_true_fwd hok.toList rfl rfl rfl rfl (by arg_eval) (by arg_eval) (by decide)
      (evalArgs_nil _) rfl rfl (.refl _)
  | succ j ih =>
    intro hj H addresses mem bump slots lists accVal accW locs e
      h hHok ⟨refsA, hcA⟩ haA haTag hlist haccW haccBnd haccLive h0 h2 h3
    have hjx : j < bodyA.fields.length := by omega
    obtain ⟨_, slotA, hsmA, hskA, haA', _, _, k0, capA, xs, hk0, hacA, hrelA⟩ :=
      h.idle.live_arr hcA hctorA
    have haEq : a = slotA.address := Option.some.inj (haA.symm.trans haA')
    subst haEq
    have hkBox : k0 = .boxed := LiveArrKind.eq_of_arrCell haA' hacA ⟨slotA.address, haA', haTag⟩
    subst hkBox
    have hlenEq : bodyA.fields.length = xs.length := listRel_len hrelA
    have hjX : j < xs.length := by omega
    have hmaxCap := hacA.len_le_maxCap
    have hmc := ElemKind.boxed.maxCap_lt
    have hne0 : Cond.holds .eq .w64 (UInt64.ofNat (j + 1)) (UInt64.ofNat 0) = false := by
      rw [cond_eq_w64]
      exact beq_false_of_ne (fun hq => by
        have := congrArg UInt64.toNat hq
        rw [u64_toNat_ofNat_lt (by omega), u64_toNat_ofNat_lt (by decide)] at this; omega)
    have hsub1 : BinOp.eval .sub .w64 (UInt64.ofNat (j + 1)) (UInt64.ofNat 1) =
        some (UInt64.ofNat j) := by
      rw [binOp_sub64 _ _ (by omega) (by omega), Nat.add_sub_cancel]
    have hload : loadWord mem .w64 .zero (elemAddr slotA.address .boxed j) = some xs[j] :=
      (hacA.elems j hjX).load (ElemKind.boxed_fits _)
    have h24j : 24 + 8 * j < 2 ^ 64 := by
      have hpl := hacA.shell.payload_le; have hft := hacA.shell.fit; have hsl := hacA.shell.size_le
      have h8 := Nat.mul_le_mul_left 8 (show j ≤ capA by omega)
      unfold arrayPayloadOffset at hpl; simp only [ElemKind.boxed_bytes] at hpl; omega
    have hvjMem : bodyA.fields[j] ∈ bodyA.fields := List.getElem_mem hjx
    have hvwJ : valueWord addresses bodyA.fields[j] = some xs[j] := listRel_get hrelA j hjx hjX
    have hdupJ : CanDup H bodyA.fields[j] := by
      cases hv : bodyA.fields[j] with
      | lit _ | ctor0 _ | erased => trivial
      | loc ch =>
        obtain ⟨cr, cb, hch⟩ := h.idle.fields_live lA refsA bodyA ch hcA (hv ▸ hvjMem)
        simp [CanDup, dynCount, hch]; exact (hHok ch cr .dyn cb hch).2.1
    have hpreLoad : ∀ rest : List Frame, Sem.Star (semStep P)
        (State.mk mem context ({ fn := t.boxed.toList, label := 1, pos := 0, env := e } :: rest)) 0
        (State.mk mem context (Frame.mk t.boxed.toList 2 2
          ((e.insert 4 (UInt64.ofNat j)).insert 5 xs[j]) [] :: rest)) := by
      intro rest
      refine star_br_false_fwd hok.toList rfl rfl rfl rfl (by arg_eval) (by arg_eval) hne0
        (evalArgs_nil _) rfl rfl ?_
      refine star_assign hok.toList rfl (by body_pos) rfl
        (rhs_bin_eval (by arg_eval) (by arg_eval) hsub1) ?_
      exact star_assign hok.toList rfl (by body_pos) rfl
        (rhs_load_eval (elemAt_eval (by env_lookup) (by env_lookup) h24j) hload) (.refl _)
    -- Step 1: increment `bodyA.fields[j]` via `Procs.inc`
    rcases h.inc_or_fails hok.fns.inc hvwJ hdupJ with
      ⟨H₁, mem1, hinc1, hincStep, h1, hprot1, hincRet⟩ | hincFail
    · obtain ⟨hsz1, hc1⟩ := inc1_cell_exact hinc1 hHok
      have hHok1 : HeapOk H₁ := by
        intro loc r m bd hcl
        rw [hc1 loc] at hcl
        cases hc0 : H.cell? loc with
        | none => simp [hc0] at hcl
        | some c0 =>
          cases c0 with
          | dead => simp [hc0] at hcl
          | live r0 m0 b0 =>
            cases m0 with
            | static =>
              simp [hc0] at hcl; rcases hcl with ⟨rfl, rfl, rfl⟩
              exact hHok loc r0 .static b0 hc0
            | dyn =>
              simp [hc0] at hcl; rcases hcl with ⟨rfl, rfl, rfl⟩
              have := hHok loc r0 .dyn b0 hc0
              exact ⟨rfl, by omega, this.2.2⟩
      have hpreAlloc : ∀ rest : List Frame, Sem.Star (semStep P)
          (State.mk mem context ({ fn := t.boxed.toList, label := 1, pos := 0, env := e } :: rest)) 1
          (State.mk mem1 context (Frame.mk t.boxed.toList 2 4
            (((e.insert 4 (UInt64.ofNat j)).insert 5 xs[j]).insert 7 xs[j]) [] :: rest)) := by
        intro rest
        refine (hpreLoad rest).trans (c' := 1) ?_
        refine star_call0_eq (c' := 0) hok.toList rfl (by body_pos) rfl
          (evalArgs1 (by arg_eval)) hok.fns.inc rfl hincRet ?_ (by omega)
        exact star_assign hok.toList rfl (by body_pos) rfl (rhs_arg_eval (by arg_eval)) (.refl _)
      -- Step 2: allocate fresh `cons` cell via `allocCell 3 ll.consHeader`
      by_cases hav : 0 < cellAvail lists bump limit ListLayout.consCls
      · obtain ⟨c, mA, bump1, lists1, hcellRet, hD⟩ :=
          allocCell_returns hok.consCell h1.toArrayAllocator
            ListLayout.consCls_bounds.1 ListLayout.consCls_bounds.2 hav
        let consBody : Body := { ctor := consCtor, fields := [bodyA.fields[j], accVal] }
        let H₂ := (H₁.alloc .rc consBody).2
        let addrs₂ := placeAddr addresses H₁.size c
        have hjBnd : Own.Plain.Bounded H₁.size bodyA.fields[j] := by
          rw [hsz1]
          have hlLt := Own.Proof.cell?_some hcA
          cases hv : bodyA.fields[j] with
          | lit _ | ctor0 _ | erased => trivial
          | loc ch =>
            have := (hHok lA refsA .dyn bodyA hcA).2.2.2.2 ch (hv ▸ hvjMem)
            show ch < H.size; omega
        have haccBnd1 : Own.Plain.Bounded H₁.size accVal := by rw [hsz1]; exact haccBnd
        have hvwJ₂ : valueWord addrs₂ bodyA.fields[j] = some xs[j] := by
          rw [placeAddr_old hjBnd]; exact hvwJ
        have hvwAcc₂ : valueWord addrs₂ accVal = some accW := by
          rw [placeAddr_old haccBnd1]; exact haccW
        obtain ⟨hw1, hw2, hG, hal3, hliveCons⟩ :=
          cons_liveCell_of_cellDone hll hcons hD hvwJ₂ hvwAcc₂
        have hcb24 : classBytes ListLayout.consCls = 24 := rfl
        have hfrCell : MemFrame mem1 ((mA.write .w64 (c + 8) xs[j]).write .w64 (c + 16) accW)
            (fun y => AllocBytes context lists y ∨ CellBytes c ListLayout.consCls y) :=
          (hD.frame.mono (fun y hy => by
            rcases hy with hy | hy
            · exact Or.inl hy
            · exact Or.inr (by unfold CellBytes; rw [hcb24]; omega))).trans
            (hG.mono (fun y hy => Or.inr hy))
        have hflCons : ∀ child, .loc child ∈ consBody.fields →
            ∃ cr cb, H₁.cell? child = some (.live cr .dyn cb) := by
          intro child hm
          simp only [consBody, List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with heq | heq
          · obtain ⟨cr, cb, hch⟩ := h.idle.fields_live lA refsA bodyA child hcA (heq ▸ hvjMem)
            exact ⟨cr + refsIn child [bodyA.fields[j]], cb, by rw [hc1 child, hch]⟩
          · obtain ⟨cr, cb, hch⟩ := haccLive child heq.symm
            exact ⟨cr + refsIn child [bodyA.fields[j]], cb, by rw [hc1 child, hch]⟩
        have hbal₂ : Balance H₂ (fun k => external k + refsIn k [.loc H₁.size]) [] := by
          intro k
          have hb1 := h1.idle.balance k
          simp only [Option.toList_none, List.nil_append, unifiedCursorTokens, List.map_nil,
            List.flatten_nil, refsIn, Nat.add_zero] at hb1 ⊢
          rw [Own.Rc.dynCount_alloc, Own.Rc.edgeCount_alloc]
          by_cases hk : k = H₁.size
          · subst hk
            have hdz := Own.Rc.dynCount_fresh H₁
            rw [hdz] at hb1
            have hr1 : refsIn H₁.size [bodyA.fields[j]] = 0 := by
              apply Own.Plain.refsIn_zero_of_avoid
              intro u hu heq; simp only [List.mem_singleton] at hu; rw [hu] at heq
              have := hjBnd; rw [heq] at this; exact Nat.lt_irrefl _ this
            have hr2 : refsIn H₁.size [accVal] = 0 := by
              apply Own.Plain.refsIn_zero_of_avoid
              intro u hu heq; simp only [List.mem_singleton] at hu; rw [hu] at heq
              have := haccBnd1; rw [heq] at this; exact Nat.lt_irrefl _ this
            have hrC : refsIn H₁.size consBody.fields = 0 := by
              simp only [consBody, refsIn] at hr1 hr2 ⊢; omega
            simp [hrC]; omega
          · have hne' : ¬ RVal.loc H₁.size = RVal.loc k := fun e => by cases e; exact hk rfl
            have hrC : refsIn k consBody.fields = refsIn k [bodyA.fields[j]] + refsIn k [accVal] := by
              simp [consBody, refsIn]
            simp only [hk, ↓reduceIte, hne', hrC, refsIn, Nat.add_zero] at hb1 ⊢; omega
        have hclsEq := (ListLayout.cons_layout_ok hll ⟨hcons.2.1, hcons.2.2.1, hcons.2.2.2.1⟩).2.1
        have hucell : UnifiedLiveCell (nc := nc) addrs₂ ((mA.write .w64 (c + 8) xs[j]).write .w64 (c + 16) accW)
            c 1 ListLayout.consCls consBody :=
          .ctor hcons.1 hclsEq.symm hliveCons
        obtain ⟨slots2, hkept2, hready2⟩ := h1.install_fresh_cell_kept hHok1 hD.step
          (by decide) (by decide) hal3 hucell hfrCell hflCons hbal₂
        have hHok2 : HeapOk H₂ :=
          Own.Rc.heapOk_alloc hHok1 ⟨by simp [consBody, Fir.CtorInfo.arity, hcons.2.1, hcons.2.2.1],
            by simp [consBody, Fir.CtorInfo.arity, hcons.2.1, hcons.2.2.1],
            fun k hk => by
              simp only [consBody, List.mem_cons, List.not_mem_nil, or_false] at hk
              rcases hk with heq | heq
              · have := hjBnd; rw [← heq] at this; exact this
              · have := haccBnd1; rw [← heq] at this; exact this⟩
        have hcA₂ : ∃ refsA', H₂.cell? lA = some (.live refsA' .dyn bodyA) := by
          have hlLt : lA < H.size := Own.Proof.cell?_some hcA
          refine ⟨refsA + refsIn lA [bodyA.fields[j]], ?_⟩
          rw [(Own.Proof.Ext.alloc .rc H₁ consBody).2 lA (by omega), hc1 lA, hcA]
        have haA₂ : addrs₂ lA = some slotA.address := by
          have hlLt : lA < H.size := Own.Proof.cell?_some hcA
          simp [addrs₂, placeAddr, show lA ≠ H₁.size by omega, haA']
        have haTag₂ : loadWord ((mA.write .w64 (c + 8) xs[j]).write .w64 (c + 16) accW)
            .w16 .zero (slotA.address + 2) = some (UInt64.ofNat ElemKind.boxed.tag) := by
          have hfitA := hacA.shell.fit; have h24A := hacA.shell.classBytes_ge_24
          have ha2 : (slotA.address + 2).toNat = slotA.address.toNat + 2 := by
            simpa using addr_toNat (a := slotA.address) (i := 2) (by omega)
          have htag1 : loadWord mem1 .w16 .zero (slotA.address + 2) = some (UInt64.ofNat ElemKind.boxed.tag) := by
            rcases hincStep with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, v', hptr, _, _, _, _, hwr⟩
            · exact haTag
            · exact haTag
            · obtain ⟨ch, cr, cb, slotCh, _, _, hsmCh, _, haCh, hcellCh⟩ :=
                h.val_word_ptr_fit hvwJ hdupJ hptr
              have hmem1Eq : mem1 = storeCount mem slotCh.address v' := by
                have hwr' := hwr; rw [← haCh] at hwr'
                unfold Memory.write? at hwr'
                split at hwr'
                · cases hwr'; rfl
                · cases hwr'
              rw [hmem1Eq]
              have hfitCh := hcellCh.fit; have h16Ch := hcellCh.classBytes_ge_16
              rw [← haCh] at hfitCh
              have hfrCh := Procs.storeCount_frame mem slotCh.address v' (by omega)
              have hmfCh : MemFrame mem (storeCount mem slotCh.address v') (Span (slotCh.address.toNat + 4) 4) :=
                ⟨hfrCh.readable, hfrCh.writable, fun x hx => hfrCh.outside x (by unfold Span at hx; omega)⟩
              exact hmfCh.load haTag (by rw [ha2]; simp [X86.Width.bytes]; omega) (fun x hx1 hx2 hsp => by
                rw [ha2] at hx1 hx2; simp [X86.Width.bytes] at hx2; unfold Span at hsp
                by_cases hsame : slotCh.address = slotA.address
                · rw [hsame] at hsp; omega
                · rcases h.idle.slot_disjoint_of_ne hsmCh hsmA hsame with hd | hd <;> omega)
          have hallocA := h1.idle.slot_allocated hsmA (by rw [hskA]; intro hc; cases hc)
          have hsepCA := (hD.keeps slotA.address (classBytes slotA.cls) hallocA).2
          exact hfrCell.load htag1 (by rw [ha2]; simp [X86.Width.bytes]; omega) (fun x hx1 hx2 ht => by
            rw [ha2] at hx1 hx2; simp [X86.Width.bytes] at hx2
            rcases ht with hal | hcb
            · exact hallocA.not_allocBytes h1.toArrayAllocator x (by omega) (by omega) hal
            · unfold CellBytes at hcb; rw [hcb24] at hcb; rcases hsepCA with hs | hs <;> omega)
        have hlist₂ : ListInHeap H₂ nilCtor consCtor (.loc H₁.size)
            (bodyA.fields.drop j) (H₁.size :: locs) := by
          rw [List.drop_eq_getElem_cons hjx]
          refine .cons (refs := 1) ?_ ((hlist.inc1 hHok hinc1).alloc)
          simpa [H₂, consBody, Own.AllocPol.mode] using Own.Proof.alloc_cell .rc H₁ consBody
        have hsz2 : H₂.size = H.size + 1 := by rw [Own.Proof.alloc_size, hsz1]
        have hstepOne : ∀ rest : List Frame, Sem.Star (semStep P)
            (State.mk mem context ({ fn := t.boxed.toList, label := 1, pos := 0, env := e } :: rest)) 3
            (State.mk ((mA.write .w64 (c + 8) xs[j]).write .w64 (c + 16) accW) context
              ({ fn := t.boxed.toList, label := 1, pos := 0,
                 env := ((((((e.insert 4 (UInt64.ofNat j)).insert 5 xs[j]).insert 7 xs[j]).insert 8 c).insert 2
                   (UInt64.ofNat j)).insert 3 c) } :: rest)) := by
          intro rest
          refine star_cast ((hpreAlloc rest).trans (c' := 2) ?_) (by omega)
          refine star_call1_eq (c' := 1) hok.toList rfl (by body_pos) rfl (evalArgs_nil _)
            hok.consCell rfl hcellRet ?_ (by omega)
          refine star_store hok.toList rfl (by body_pos) rfl (cellAddr_eval_8 (by env_lookup))
            (by arg_eval) hw1 ?_
          refine star_store hok.toList rfl (by body_pos) rfl (cellAddr_eval_16 (by env_lookup))
            (by arg_eval) hw2 ?_
          exact star_jump_back hok.toList rfl rfl rfl rfl (evalArgs2 (by arg_eval) (by arg_eval))
            rfl rfl (.refl _)
        have hrevStep : (bodyA.fields.take (j + 1)).reverse =
            bodyA.fields[j] :: (bodyA.fields.take j).reverse := by
          rw [List.take_add_one, List.getElem?_eq_getElem hjx]; simp
        have hlive12 : ∀ l r m b, l < H.size → H₂.cell? l = some (.live r m b) →
            ∃ r0, H.cell? l = some (.live r0 m b) := by
          intro l r m b hl hc2
          rw [(Own.Proof.Ext.alloc .rc H₁ consBody).2 l (by omega), hc1 l] at hc2
          cases hc0 : H.cell? l with
          | none => simp [hc0] at hc2
          | some c0 =>
            cases c0 with
            | dead => simp [hc0] at hc2
            | live r0 m0 b0 =>
              cases m0 <;> simp [hc0] at hc2 <;> obtain ⟨_, rfl, rfl⟩ := hc2 <;> exact ⟨r0, rfl⟩
        have htagStep1 : LiveTagPreserved H₁ addresses mem mem1 := by
          intro l r m b addr hc1' ha'
          have hlLive : ∃ r0, H.cell? l = some (.live r0 m b) := by
            have hcl := hc1 l; rw [hc1'] at hcl
            cases hc0 : H.cell? l with
            | none => simp [hc0] at hcl
            | some c0 =>
              cases c0 with
              | dead => simp [hc0] at hcl
              | live r0 m0 b0 =>
                cases m0 <;> simp [hc0] at hcl <;> obtain ⟨_, rfl, rfl⟩ := hcl <;> exact ⟨r0, rfl⟩
          obtain ⟨r0, hc0⟩ := hlLive
          obtain ⟨_, slotL, hsmL, _, hsaL, hlcL⟩ := h.idle.live_slot hc0
          rw [hsaL] at ha'; cases ha'
          have hfitL : slotL.address.toNat + 4 ≤ 2 ^ 64 := by
            have := hlcL.fit; have := hlcL.classBytes_ge_16; omega
          rcases hincStep with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, v', hptr, _, _, _, _, hwr⟩
          · rfl
          · rfl
          · obtain ⟨ch, cr, cb, slotCh, _, _, hsmCh, _, haCh, hcellCh⟩ :=
              h.val_word_ptr_fit hvwJ hdupJ hptr
            have hmem1Eq : mem1 = storeCount mem slotCh.address v' := by
              have hwr' := hwr; rw [← haCh] at hwr'
              unfold Memory.write? at hwr'; split at hwr' <;> cases hwr'; rfl
            rw [hmem1Eq]
            have hfitCh := hcellCh.fit; have h16Ch := hcellCh.classBytes_ge_16
            rw [← haCh] at hfitCh
            have hfrCh := Procs.storeCount_frame mem slotCh.address v' (by omega)
            have hmfCh : MemFrame mem (storeCount mem slotCh.address v') (Span (slotCh.address.toNat + 4) 4) :=
              ⟨hfrCh.readable, hfrCh.writable, fun x hx => hfrCh.outside x (by unfold Span at hx; omega)⟩
            refine memFrame_loadTag_eq hmfCh hfitL (fun x hx1 hx2 hsp => ?_)
            unfold Span at hsp
            by_cases hsame : slotCh.address = slotL.address
            · rw [hsame] at hsp; omega
            · have h16L := hlcL.classBytes_ge_16
              rcases h.idle.slot_disjoint_of_ne hsmCh hsmL hsame with hd | hd <;> omega
        have hakStep2 : ArrKindsPreserved H₁ H₂ addresses addrs₂ mem1
            ((mA.write .w64 (c + 8) xs[j]).write .w64 (c + 16) accW) :=
          h1.allocStep_arrKindsPreserved hD.step hfrCell (fun l' r' m' b' hl' hc' => by
            rw [(Own.Proof.Ext.alloc .rc H₁ consBody).2 l' hl'] at hc'; exact ⟨r', m', b', hc'⟩)
        rcases ih (by omega) (H := H₂) (addresses := addrs₂)
            (mem := (mA.write .w64 (c + 8) xs[j]).write .w64 (c + 16) accW)
            (bump := bump1) (slots := slots2) (lists := lists1)
            (accVal := .loc H₁.size) (accW := c) (locs := H₁.size :: locs)
            (e := ((((((e.insert 4 (UInt64.ofNat j)).insert 5 xs[j]).insert 7 xs[j]).insert 8 c).insert 2
              (UInt64.ofNat j)).insert 3 c))
            hready2 hHok2 hcA₂ haA₂ haTag₂ hlist₂ (placeAddr_new addresses H₁.size c)
            (show H₁.size < H₂.size by omega)
            (fun ch hch => by
              cases hch
              exact ⟨1, consBody, by simpa [H₂, Own.AllocPol.mode] using Own.Proof.alloc_cell .rc H₁ consBody⟩)
            (by env_lookup) (by env_lookup) (by env_lookup) with
          ⟨resVal, H', locs', resW, mem', bump', addrs', slots', lists', e',
            hstepTail, hlist', hready', hkept', hliveTail, hakTail, hresW, hHok', hszTail, holdAddr', hrd', hwr', he3', hrunTail⟩ | hfailTail
        · refine Or.inl ⟨resVal, H', locs', resW, mem', bump', addrs', slots', lists', e',
            ?_, hlist', hready', hkept2.trans hkept', ?_, ?_, hresW, hHok', by omega, ?_,
            hrd'.trans (hfrCell.readable.trans hprot1.readable),
            hwr'.trans (hfrCell.writable.trans hprot1.writable),
            he3', fun rest => star_cast ((hstepOne rest).trans (hrunTail rest)) (by omega)⟩
          · rw [hrevStep]
            simp only [Own.Plain.allocListStep, hinc1, bind, Option.bind]
            exact hstepTail
          · intro l r m b hl hc'
            obtain ⟨r2, hc2⟩ := hliveTail l r m b (by omega) hc'
            exact hlive12 l r2 m b hl hc2
          · intro l r m b k hl hc' hk
            obtain ⟨r2, hc2⟩ := hliveTail l r m b (by omega) hc'
            have hl1' : l < H₁.size := by omega
            have hc1' : H₁.cell? l = some (.live r2 m b) := by
              rwa [(Own.Proof.Ext.alloc .rc H₁ consBody).2 l hl1'] at hc2
            have hk1 : LiveArrKind addresses mem1 l k := by
              obtain ⟨addr, ha, hload⟩ := hk
              exact ⟨addr, ha, (htagStep1 l r2 m b addr hc1' ha).trans hload⟩
            have hk2 := hakStep2 l r2 m b k hl1' hc2 hk1
            exact hakTail l r m b k (by omega) hc' hk2
          · intro l hl
            rw [holdAddr' l (by omega)]
            simp [addrs₂, placeAddr, show l ≠ H₁.size by omega]
        · refine Or.inr (fun rest => ?_)
          obtain ⟨cTail, hTail⟩ := hfailTail rest
          refine ⟨3 + cTail, fun clock => ?_⟩
          have hcomb := Sem.Reaches.star (hstepOne rest) (hTail clock)
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcomb
      · -- Arena OOM: `cellAvail = 0` → `allocCell_refuses`!
        have hav0 : cellAvail lists bump limit ListLayout.consCls = 0 := by omega
        refine Or.inr (fun rest => ⟨2, fun clock => ?_⟩)
        have hcall := reaches_call (lbl := 2) (pos := 4)
          (env := ((e.insert 4 (UInt64.ofNat j)).insert 5 xs[j]).insert 7 xs[j]) (rest := rest)
          (k := clock) hok.toList rfl (by body_pos) rfl (evalArgs_nil _) hok.consCell rfl
          (allocCell_refuses hok.consCell h1.toArrayAllocator
            ListLayout.consCls_bounds.1 ListLayout.consCls_bounds.2 hav0 _ clock)
        have hcomb := Sem.Reaches.star (hpreAlloc rest) hcall
        simpa [Nat.add_assoc] using hcomb
    · -- Refcount saturation on `bodyA.fields[j]`!
      refine Or.inr (fun rest => ⟨1, fun clock => ?_⟩)
      have hcall := reaches_call (lbl := 2) (pos := 2)
        (env := (e.insert 4 (UInt64.ofNat j)).insert 5 xs[j]) (rest := rest)
        (k := clock) hok.toList rfl (by body_pos) rfl (evalArgs1 (by arg_eval))
        hok.fns.inc rfl (hincFail _ clock)
      have hcomb := Sem.Reaches.star (hpreLoad rest) hcall
      simpa [Nat.add_assoc] using hcomb

/-- Loop induction for `Ops.toList (.packed pw)` (any `pw : X86.Width`) directly over
`UnifiedAllocatorReady`: zero `Procs.inc` calls, retags `(x <<< 1) + 1 = (x <<< 1) ||| 1`
when `x < 2^63` (or halts with `.resource .natOverflow` when `x ≥ 2^63`), allocates `cons`
cells via `allocCell`, and preserves `ArrKindsPreserved`. -/
private theorem toList_packed_loop_unified
    {P : Program} {t : ArrStaticFns} {wrapId : ElemKind → Src.ArrOp → Option FunId} {ll : ListLayout}
    (hok : ArrWrapperOk P t wrapId ll) (hll : ll.ok = true)
    {pw : X86.Width} {toListFn : FunId} {opsT : Fns}
    (htoList : P.funcs[toListFn]? = some (Ops.toList opsT (.packed pw) t.boxed.consCell ll.nilWord))
    {nilCtor consCtor : Fir.CtorInfo}
    (hcons : consCtor.key ≠ .arr ∧ consCtor.nobj = 2 ∧ consCtor.nscalar = 0 ∧
      consCtor.tag = ll.consTag ∧ consCtor.fieldKinds = [.shared, .shared])
    {lA : Nat} {bodyA : Body} {a : Word} {context base limit : Word}
    {external : Nat → Nat}
    (hctorA : bodyA.ctor = Fir.arrInfo bodyA.fields.length) :
    ∀ (j : Nat) (_hj : j ≤ bodyA.fields.length)
      {H : Heap nc} {addresses : AddressMap} {mem : Memory} {bump : Word}
      {slots : List Slot} {lists : Nat → List Word}
      {accVal : RVal} {accW : Word} {locs : List Nat} {e : Env},
      UnifiedAllocatorReady H addresses mem (fun k => external k + refsIn k [accVal])
        context base bump limit slots lists →
      HeapOk H →
      (∃ refsA, H.cell? lA = some (.live refsA .dyn bodyA)) →
      addresses lA = some a →
      loadWord mem .w16 .zero (a + 2) = some (UInt64.ofNat (ElemKind.packed pw).tag) →
      ListInHeap H nilCtor consCtor accVal (bodyA.fields.drop j) locs →
      valueWord addresses accVal = some accW →
      Own.Plain.Bounded H.size accVal →
      (∀ child, accVal = .loc child → ∃ cr cb, H.cell? child = some (.live cr .dyn cb)) →
      e[0]? = some a →
      e[2]? = some (UInt64.ofNat j) →
      e[3]? = some accW →
      (∃ (resVal : RVal) (H' : Heap nc) (locs' : List Nat) (resW : Word) (mem' : Memory)
          (bump' : Word) (addresses' : AddressMap) (slots' : List Slot)
          (lists' : Nat → List Word) (e' : Env),
        allocListStep consCtor H accVal (bodyA.fields.take j).reverse = some (resVal, H') ∧
        ListInHeap H' nilCtor consCtor resVal bodyA.fields locs' ∧
        UnifiedAllocatorReady H' addresses' mem' (fun k => external k + refsIn k [resVal])
          context base bump' limit slots' lists' ∧
          ReservedKept slots slots' ∧
        (∀ l r m b, l < H.size → H'.cell? l = some (.live r m b) →
          ∃ r0, H.cell? l = some (.live r0 m b)) ∧
        ArrKindsPreserved H H' addresses addresses' mem mem' ∧
        valueWord addresses' resVal = some resW ∧
        HeapOk H' ∧
        H.size + j = H'.size ∧
        (∀ l, l < H.size → addresses' l = addresses l) ∧
        mem'.readable = mem.readable ∧
        mem'.writable = mem.writable ∧
        e'[3]? = some resW ∧
        ∀ rest : List Frame, Sem.Star (semStep P)
          (State.mk mem context ({ fn := toListFn, label := 1, pos := 0, env := e } :: rest))
          (2 * j)
          (State.mk mem' context ({ fn := toListFn, label := 3, pos := 0, env := e' } :: rest))) ∨
      (∃ r : Sem.Resource, (r = .heap ∨ (r = .natOverflow ∧ pw = .w64 ∧
          ∃ n, RVal.lit (.nat n) ∈ bodyA.fields ∧ 2 ^ 63 ≤ n)) ∧
        ∀ rest : List Frame, ∃ c : Nat, ∀ clock : Nat,
          Sem.Reaches (semStep P)
            (State.mk mem context ({ fn := toListFn, label := 1, pos := 0, env := e } :: rest))
            (clock + c) (.resource r)) := by
  intro j
  induction j with
  | zero =>
    intro _ H addresses mem bump slots lists accVal accW locs e h hHok _ _ _ hlist haccW _ _ _ h2 h3
    refine Or.inl ⟨accVal, H, locs, accW, mem, bump, addresses, slots, lists, e,
      rfl, by simpa using hlist, h, ReservedKept.refl slots, fun _ r _ _ _ hc => ⟨r, hc⟩, ArrKindsPreserved.refl H addresses mem,
      haccW, hHok, by omega, fun _ _ => rfl, rfl, rfl, h3, fun rest => ?_⟩
    exact star_br_true_fwd htoList rfl (by simp [Ops.toList, ElemKind.isBoxed]) rfl rfl
      (by arg_eval) (by arg_eval) (by decide) (evalArgs_nil _) rfl rfl (.refl _)
  | succ j ih =>
    intro hj H addresses mem bump slots lists accVal accW locs e
      h hHok ⟨refsA, hcA⟩ haA haTag hlist haccW haccBnd haccLive h0 h2 h3
    have hjx : j < bodyA.fields.length := by omega
    obtain ⟨_, slotA, hsmA, hskA, haA', _, _, k0, capA, xs, _, hacA, hrelA⟩ :=
      h.idle.live_arr hcA hctorA
    have haEq : a = slotA.address := Option.some.inj (haA.symm.trans haA')
    subst haEq
    have hkEq : k0 = .packed pw := LiveArrKind.eq_of_arrCell haA' hacA ⟨slotA.address, haA', haTag⟩
    subst hkEq
    have hlenEq : bodyA.fields.length = xs.length := listRel_len hrelA
    have hjX : j < xs.length := by omega
    have hmaxCap := hacA.len_le_maxCap
    have hmc := (ElemKind.packed pw).maxCap_lt
    have hne0 : Cond.holds .eq .w64 (UInt64.ofNat (j + 1)) (UInt64.ofNat 0) = false := by
      rw [cond_eq_w64]
      exact beq_false_of_ne (fun hq => by
        have := congrArg UInt64.toNat hq
        rw [u64_toNat_ofNat_lt (by omega), u64_toNat_ofNat_lt (by decide)] at this; omega)
    have hsub1 : BinOp.eval .sub .w64 (UInt64.ofNat (j + 1)) (UInt64.ofNat 1) =
        some (UInt64.ofNat j) := by
      rw [binOp_sub64 _ _ (by omega) (by omega), Nat.add_sub_cancel]
    have hrelJ := listRel_get hrelA j hjx hjX
    have hload : loadWord mem pw .zero (elemAddr slotA.address (.packed pw) j) = some xs[j] :=
      (hacA.elems j hjX).load (arrElemRel_packed_fits hrelJ)
    have h24j : arrayPayloadOffset + (ElemKind.packed pw).bytes * j < 2 ^ 64 := by
      have hpl := hacA.shell.payload_le; have hft := hacA.shell.fit; have hsl := hacA.shell.size_le
      have hm := Nat.mul_le_mul_left (ElemKind.packed pw).bytes (show j ≤ capA by omega)
      omega
    have hpreBr : ∀ rest : List Frame, Sem.Star (semStep P)
        (State.mk mem context ({ fn := toListFn, label := 1, pos := 0, env := e } :: rest)) 0
        (State.mk mem context (Frame.mk toListFn 2 2
          ((e.insert 4 (UInt64.ofNat j)).insert 5 xs[j]) [] :: rest)) := fun rest => by
      refine star_br_false_fwd htoList rfl (by simp [Ops.toList, ElemKind.isBoxed]) rfl rfl
        (by arg_eval) (by arg_eval) hne0 (evalArgs_nil _) rfl rfl ?_
      refine star_assign htoList rfl (by simp [Ops.toList, ElemKind.isBoxed, to]) rfl
        (rhs_bin_eval (by arg_eval) (by arg_eval) hsub1) ?_
      exact star_assign htoList rfl (by simp [Ops.toList, ElemKind.isBoxed, to]) rfl
        (rhs_load_eval (elemAt_eval (by env_lookup) (by env_lookup) h24j) hload) (.refl _)
    have hu64Mask : ∀ u : Word, u &&& 18446744073709551615 = u := fun u => by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_and, show (18446744073709551615 : Word).toNat = 2 ^ 64 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt u.toNat_lt]
    by_cases h63 : xs[j].toNat < 2 ^ 63
    · have hnotOvf : Cond.holds .ugt .w64 xs[j] Ops.maxImm = false := by
        have hle : xs[j].toNat ≤ Ops.maxImm.toNat := by rw [maxImm_toNat]; omega
        simp only [Cond.holds, X86.Width.truncate, X86.Width.mask, hu64Mask]
        exact decide_eq_false (fun hgt => absurd (UInt64.lt_iff_toNat_lt.mp hgt) (by omega))
      let wTag := (xs[j] <<< 1) ||| 1
      have haddEq : (xs[j] <<< 1) + (1 : Word) = wTag := arrElemRel_packed_add_retag h63 hrelJ
      have hvwJ : valueWord addresses bodyA.fields[j] = some wTag := arrElemRel_packed_word_lt hrelJ h63
      have hnlJ : ∀ l, bodyA.fields[j] ≠ .loc l := arrElemRel_packed_not_loc hrelJ
      have hinc1 : Own.Rc.inc H bodyA.fields[j] 1 = some H := by
        cases hv : bodyA.fields[j] with
        | loc l => exact absurd hv (hnlJ l)
        | lit _ | ctor0 _ | erased => rfl
      have hpreAlloc : ∀ rest : List Frame, Sem.Star (semStep P)
          (State.mk mem context ({ fn := toListFn, label := 1, pos := 0, env := e } :: rest)) 0
          (State.mk mem context (Frame.mk toListFn 4 2
            ((((e.insert 4 (UInt64.ofNat j)).insert 5 xs[j]).insert 6 (xs[j] <<< 1)).insert 7 wTag) [] :: rest)) := by
        intro rest
        refine star_trans0 (hpreBr rest) ?_
        refine star_br_false_fwd htoList rfl (by simp [Ops.toList, ElemKind.isBoxed, to]) rfl rfl
          (by arg_eval) (by arg_eval) hnotOvf (evalArgs_nil _) rfl rfl ?_
        refine star_assign (val := xs[j] <<< 1) htoList rfl (by simp [Ops.toList, ElemKind.isBoxed, to]) rfl
          (rhs_bin_eval (by arg_eval) (by arg_eval)
            (by simp [BinOp.eval, shiftMask, show ((1 : Word) &&& 63) = 1 from rfl])) ?_
        exact star_assign (val := wTag) htoList rfl (by simp [Ops.toList, ElemKind.isBoxed, to]) rfl
          (rhs_bin_eval (by arg_eval) (by arg_eval) (by simp [BinOp.eval, haddEq])) (.refl _)
      by_cases hav : 0 < cellAvail lists bump limit ListLayout.consCls
      · obtain ⟨c, mA, bump1, lists1, hcellRet, hD⟩ :=
          allocCell_returns hok.consCell h.toArrayAllocator
            ListLayout.consCls_bounds.1 ListLayout.consCls_bounds.2 hav
        let consBody : Body := { ctor := consCtor, fields := [bodyA.fields[j], accVal] }
        let H₂ := (H.alloc .rc consBody).2
        let addrs₂ := placeAddr addresses H.size c
        have hjBnd : Own.Plain.Bounded H.size bodyA.fields[j] := by
          cases hv : bodyA.fields[j] with
          | loc ch => exact absurd hv (hnlJ ch)
          | lit _ | ctor0 _ | erased => trivial
        have hvwJ₂ : valueWord addrs₂ bodyA.fields[j] = some wTag := by
          rw [placeAddr_old hjBnd]; exact hvwJ
        have hvwAcc₂ : valueWord addrs₂ accVal = some accW := by
          rw [placeAddr_old haccBnd]; exact haccW
        obtain ⟨hw1, hw2, hG, hal3, hliveCons⟩ :=
          cons_liveCell_of_cellDone hll hcons hD hvwJ₂ hvwAcc₂
        have hcb24 : classBytes ListLayout.consCls = 24 := rfl
        have hfrCell : MemFrame mem ((mA.write .w64 (c + 8) wTag).write .w64 (c + 16) accW)
            (fun y => AllocBytes context lists y ∨ CellBytes c ListLayout.consCls y) :=
          (hD.frame.mono (fun y hy => by
            rcases hy with hy | hy
            · exact Or.inl hy
            · exact Or.inr (by unfold CellBytes; rw [hcb24]; omega))).trans
            (hG.mono (fun y hy => Or.inr hy))
        have hflCons : ∀ child, .loc child ∈ consBody.fields →
            ∃ cr cb, H.cell? child = some (.live cr .dyn cb) := by
          intro child hm
          simp only [consBody, List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with heq | heq
          · exact absurd heq.symm (hnlJ child)
          · exact haccLive child heq.symm
        have hbal₂ : Balance H₂ (fun k => external k + refsIn k [.loc H.size]) [] := by
          intro k
          have hb0 := h.idle.balance k
          simp only [Option.toList_none, List.nil_append, unifiedCursorTokens, List.map_nil,
            List.flatten_nil, refsIn, Nat.add_zero] at hb0 ⊢
          rw [Own.Rc.dynCount_alloc, Own.Rc.edgeCount_alloc]
          have hrJ : refsIn k [bodyA.fields[j]] = 0 := by
            cases hv : bodyA.fields[j] with
            | loc ch => exact absurd hv (hnlJ ch)
            | lit _ | ctor0 _ | erased => simp [refsIn]
          by_cases hk : k = H.size
          · subst hk
            rw [Own.Rc.dynCount_fresh H] at hb0
            have hr2 : refsIn H.size [accVal] = 0 := by
              apply Own.Plain.refsIn_zero_of_avoid
              intro u hu heq; simp only [List.mem_singleton] at hu; rw [hu] at heq
              have := haccBnd; rw [heq] at this; exact Nat.lt_irrefl _ this
            have hrC : refsIn H.size consBody.fields = 0 := by
              simp only [consBody, refsIn] at hrJ hr2 ⊢; omega
            simp [hrC]; omega
          · have hne' : ¬ RVal.loc H.size = RVal.loc k := fun e => by cases e; exact hk rfl
            have hrC : refsIn k consBody.fields = refsIn k [accVal] := by
              simp only [consBody, refsIn] at hrJ ⊢; omega
            simp only [hk, ↓reduceIte, hne', hrC, refsIn, Nat.add_zero] at hb0 ⊢; omega
        have hclsEq := (ListLayout.cons_layout_ok hll ⟨hcons.2.1, hcons.2.2.1, hcons.2.2.2.1⟩).2.1
        have hucell : UnifiedLiveCell (nc := nc) addrs₂ ((mA.write .w64 (c + 8) wTag).write .w64 (c + 16) accW)
            c 1 ListLayout.consCls consBody :=
          .ctor hcons.1 hclsEq.symm hliveCons
        obtain ⟨slots2, hkept2, hready2⟩ := h.install_fresh_cell_kept hHok hD.step
          (by decide) (by decide) hal3 hucell hfrCell hflCons hbal₂
        have hHok2 : HeapOk H₂ :=
          Own.Rc.heapOk_alloc hHok ⟨by simp [consBody, Fir.CtorInfo.arity, hcons.2.1, hcons.2.2.1],
            by simp [consBody, Fir.CtorInfo.arity, hcons.2.1, hcons.2.2.1],
            fun k hk => by
              simp only [consBody, List.mem_cons, List.not_mem_nil, or_false] at hk
              rcases hk with heq | heq
              · exact absurd heq.symm (hnlJ k)
              · have := haccBnd; rw [← heq] at this; exact this⟩
        have hcA₂ : ∃ refsA', H₂.cell? lA = some (.live refsA' .dyn bodyA) := by
          have hlLt : lA < H.size := Own.Proof.cell?_some hcA
          exact ⟨refsA, by rw [(Own.Proof.Ext.alloc .rc H consBody).2 lA hlLt]; exact hcA⟩
        have haA₂ : addrs₂ lA = some slotA.address := by
          have hlLt : lA < H.size := Own.Proof.cell?_some hcA
          simp [addrs₂, placeAddr, Nat.ne_of_lt hlLt, haA']
        have hakStep : ArrKindsPreserved H H₂ addresses addrs₂ mem
            ((mA.write .w64 (c + 8) wTag).write .w64 (c + 16) accW) :=
          h.allocStep_arrKindsPreserved hD.step hfrCell (fun l' r' m' b' hl' hc' => by
            rw [(Own.Proof.Ext.alloc .rc H consBody).2 l' hl'] at hc'; exact ⟨r', m', b', hc'⟩)
        have haTag₂ : loadWord ((mA.write .w64 (c + 8) wTag).write .w64 (c + 16) accW)
            .w16 .zero (slotA.address + 2) = some (UInt64.ofNat (ElemKind.packed pw).tag) := by
          have hlLt : lA < H.size := Own.Proof.cell?_some hcA
          obtain ⟨r', hcA2⟩ := hcA₂
          obtain ⟨addr2, ha2, hload2⟩ := hakStep lA r' .dyn bodyA (.packed pw) hlLt hcA2 ⟨slotA.address, haA', haTag⟩
          rw [haA₂] at ha2; cases ha2; exact hload2
        have hlist₂ : ListInHeap H₂ nilCtor consCtor (.loc H.size)
            (bodyA.fields.drop j) (H.size :: locs) := by
          rw [List.drop_eq_getElem_cons hjx]
          refine .cons (refs := 1) ?_ hlist.alloc
          simpa [H₂, consBody, Own.AllocPol.mode] using Own.Proof.alloc_cell .rc H consBody
        have hsz2 : H₂.size = H.size + 1 := Own.Proof.alloc_size .rc H consBody
        have hstepOne : ∀ rest : List Frame, Sem.Star (semStep P)
            (State.mk mem context ({ fn := toListFn, label := 1, pos := 0, env := e } :: rest)) 2
            (State.mk ((mA.write .w64 (c + 8) wTag).write .w64 (c + 16) accW) context
              ({ fn := toListFn, label := 1, pos := 0,
                 env := (((((((e.insert 4 (UInt64.ofNat j)).insert 5 xs[j]).insert 6 (xs[j] <<< 1)).insert 7 wTag).insert 8 c).insert 2
                   (UInt64.ofNat j)).insert 3 c) } :: rest)) := by
          intro rest
          refine star_cast ((hpreAlloc rest).trans (c' := 2) ?_) (by omega)
          refine star_call1_eq (c' := 1) htoList rfl (by simp [Ops.toList, ElemKind.isBoxed]) rfl (evalArgs_nil _)
            hok.consCell rfl hcellRet ?_ (by omega)
          refine star_store htoList rfl (by simp [Ops.toList, ElemKind.isBoxed]) rfl (cellAddr_eval_8 (by env_lookup))
            (by arg_eval) hw1 ?_
          refine star_store htoList rfl (by simp [Ops.toList, ElemKind.isBoxed]) rfl (cellAddr_eval_16 (by env_lookup))
            (by arg_eval) hw2 ?_
          exact star_jump_back htoList rfl (by simp [Ops.toList, ElemKind.isBoxed]) rfl rfl
            (evalArgs2 (by arg_eval) (by arg_eval)) rfl rfl (.refl _)
        have hrevStep : (bodyA.fields.take (j + 1)).reverse =
            bodyA.fields[j] :: (bodyA.fields.take j).reverse := by
          rw [List.take_add_one, List.getElem?_eq_getElem hjx]; simp
        rcases ih (by omega) (H := H₂) (addresses := addrs₂)
            (mem := (mA.write .w64 (c + 8) wTag).write .w64 (c + 16) accW)
            (bump := bump1) (slots := slots2) (lists := lists1)
            (accVal := .loc H.size) (accW := c) (locs := H.size :: locs)
            (e := (((((((e.insert 4 (UInt64.ofNat j)).insert 5 xs[j]).insert 6 (xs[j] <<< 1)).insert 7 wTag).insert 8 c).insert 2
              (UInt64.ofNat j)).insert 3 c))
            hready2 hHok2 hcA₂ haA₂ haTag₂ hlist₂ (placeAddr_new addresses H.size c)
            (show H.size < H₂.size by omega)
            (fun ch hch => by
              cases hch
              exact ⟨1, consBody, by simpa [H₂, Own.AllocPol.mode] using Own.Proof.alloc_cell .rc H consBody⟩)
            (by env_lookup) (by env_lookup) (by env_lookup) with
          ⟨resVal, H', locs', resW, mem', bump', addrs', slots', lists', e',
            hstepTail, hlist', hready', hkept', hliveTail, hakTail, hresW, hHok', hszTail, holdAddr', hrd', hwr', he3', hrunTail⟩ |
          ⟨r, hrTail, hfailTail⟩
        · refine Or.inl ⟨resVal, H', locs', resW, mem', bump', addrs', slots', lists', e',
            ?_, hlist', hready', hkept2.trans hkept', ?_, ?_, hresW, hHok', by omega, ?_,
            hrd'.trans hfrCell.readable, hwr'.trans hfrCell.writable,
            he3', fun rest => star_cast ((hstepOne rest).trans (hrunTail rest)) (by omega)⟩
          · rw [hrevStep]
            simp only [Own.Plain.allocListStep, hinc1, bind, Option.bind]
            exact hstepTail
          · intro l r m b hl hc'
            obtain ⟨r2, hc2⟩ := hliveTail l r m b (by omega) hc'
            rw [(Own.Proof.Ext.alloc .rc H consBody).2 l hl] at hc2
            exact ⟨r2, hc2⟩
          · intro l r m b k hl hc' hk
            obtain ⟨r2, hc2⟩ := hliveTail l r m b (by omega) hc'
            exact hakTail l r m b k (by omega) hc' (hakStep l r2 m b k hl hc2 hk)
          · intro l hl
            rw [holdAddr' l (by omega)]
            simp [addrs₂, placeAddr, show l ≠ H.size by omega]
        · refine Or.inr ⟨r, hrTail, fun rest => ?_⟩
          obtain ⟨cTail, hTail⟩ := hfailTail rest
          refine ⟨2 + cTail, fun clock => ?_⟩
          have hcomb := Sem.Reaches.star (hstepOne rest) (hTail clock)
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcomb
      · have hav0 : cellAvail lists bump limit ListLayout.consCls = 0 := by omega
        refine Or.inr ⟨.heap, .inl rfl, fun rest => ⟨1, fun clock => ?_⟩⟩
        have hcall := reaches_call (lbl := 4) (pos := 2)
          (env := (((e.insert 4 (UInt64.ofNat j)).insert 5 xs[j]).insert 6 (xs[j] <<< 1)).insert 7 wTag) (rest := rest)
          (k := clock) htoList rfl (by simp [Ops.toList, ElemKind.isBoxed]) rfl (evalArgs_nil _) hok.consCell rfl
          (allocCell_refuses hok.consCell h.toArrayAllocator
            ListLayout.consCls_bounds.1 ListLayout.consCls_bounds.2 hav0 _ clock)
        have hcomb := Sem.Reaches.star (hpreAlloc rest) hcall
        simpa [Nat.add_assoc] using hcomb
    · -- Overflow: `xs[j].toNat ≥ 2^63` → block 5 `.fail .natOverflow`!
      have hovf : Cond.holds .ugt .w64 xs[j] Ops.maxImm = true := by
        have hgt : Ops.maxImm.toNat < xs[j].toNat := by rw [maxImm_toNat]; omega
        simp only [Cond.holds, X86.Width.truncate, X86.Width.mask, hu64Mask]
        exact decide_eq_true (UInt64.lt_iff_toNat_lt.mpr hgt)
      have hbig : pw = .w64 ∧ ∃ n, RVal.lit (.nat n) ∈ bodyA.fields ∧ 2 ^ 63 ≤ n := by
        obtain ⟨n, hv, hlt, hw⟩ := hrelJ
        have hbits : 2 ^ pw.bits ≤ 2 ^ 64 :=
          Nat.pow_le_pow_right (by decide) (by cases pw <;> decide)
        have hn : xs[j].toNat = n := by rw [hw]; exact u64_toNat_ofNat_lt (by omega)
        refine ⟨?_, n, by rw [← hv]; exact List.getElem_mem hjx, by omega⟩
        cases pw with
        | w64 => rfl
        | w8 | w16 | w32 => simp only [X86.Width.bits] at hlt; omega
      refine Or.inr ⟨.natOverflow, .inr ⟨rfl, hbig⟩, fun rest => ⟨0, fun clock => ?_⟩⟩
      have hto5 : Sem.Star (semStep P)
          (State.mk mem context ({ fn := toListFn, label := 1, pos := 0, env := e } :: rest)) 0
          (State.mk mem context (Frame.mk toListFn 5 0
            ((e.insert 4 (UInt64.ofNat j)).insert 5 xs[j]) [] :: rest)) := by
        refine star_trans0 (hpreBr rest) ?_
        exact star_br_true_fwd htoList rfl (by simp [Ops.toList, ElemKind.isBoxed, to]) rfl rfl
          (by arg_eval) (by arg_eval) hovf (evalArgs_nil _) rfl rfl (.refl _)
      exact Sem.Reaches.star hto5
        (reaches_fail htoList rfl (by simp [Ops.toList, ElemKind.isBoxed]) rfl)

/-- **Non-vacuous unified-heap specification of static-kind `wrapToList (t.forKind k) ll`** on
any array `a.asArr H = some vs` of static kind `k` in `UnifiedAllocatorReady`:
* Empty array (`vs = []`): returns `ll.nilWord` in 0 charges, leaving `H`, `mem`, and `external`
  unchanged.
* Non-empty array (`0 < vs.length`): calls `Ops.toList` at static kind `k` (ZERO tag load, ZERO
  3-way dispatch) and either returns a fresh boxed linked list matching `allocList` + `ListInHeap`
  with `ArrKindsPreserved`, OR halts with `.resource .heap`, or with `.resource .natOverflow` only
  at `.packed .w64` with an element from `2^63` on. -/
theorem wrapToList_boxed_unified
    {P : Program} {t : ArrStaticFns} {wrapId : ElemKind → Src.ArrOp → Option FunId} {ll : ListLayout}
    (hok : ArrWrapperOk P t wrapId ll) (hll : ll.ok = true)
    {k : ElemKind} {fn : FunId} (hfn : P.funcs[fn]? = some (wrapToList (t.forKind k) ll))
    {H : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H)
    {nilCtor consCtor : Fir.CtorInfo}
    (hnil : nilCtor.nobj = 0 ∧ nilCtor.nscalar = 0 ∧ nilCtor.tag = ll.nilTag)
    (hcons : consCtor.key ≠ .arr ∧ consCtor.nobj = 2 ∧ consCtor.nscalar = 0 ∧
      consCtor.tag = ll.consTag ∧ consCtor.fieldKinds = [.shared, .shared])
    {a : RVal} {wA : Word} {vs : List RVal}
    (hc0 : ∀ c, a = .ctor0 c → c.key = .arr → c = Fir.arrInfo 0)
    (hwA : valueWord addresses a = some wA)
    (has : a.asArr H = some vs)
    (hkCell : ∀ l, a = .loc l → LiveArrKind addresses mem l k) :
    (∃ (resVal : RVal) (H' : Heap nc) (locs : List Nat) (resW : Word) (mem' : Memory)
        (bump' : Word) (addresses' : AddressMap) (slots' : List Slot)
        (lists' : Nat → List Word) (charges : Nat),
      allocList nilCtor consCtor H vs = some (resVal, H') ∧
      ListInHeap H' nilCtor consCtor resVal vs locs ∧
      Returns1 P fn (env1 wA) mem context charges resW mem' ∧
      UnifiedAllocatorReady H' addresses' mem'
        (fun k => external k + refsIn k [resVal])
        context base bump' limit slots' lists' ∧
        ReservedKept slots slots' ∧
      ArrKindsPreserved H H' addresses addresses' mem mem' ∧
      valueWord addresses' resVal = some resW ∧
      HeapOk H' ∧
      H.size + vs.length = H'.size ∧
      (∀ l, l < H.size → addresses' l = addresses l) ∧
      mem'.readable = mem.readable ∧
      mem'.writable = mem.writable) ∨
    (∃ r : Sem.Resource, (r = .heap ∨ (r = .natOverflow ∧ k = .packed .w64 ∧
        ∃ n, RVal.lit (.nat n) ∈ vs ∧ 2 ^ 63 ≤ n)) ∧
      ∀ rest : List Frame, ∃ c : Nat, ∀ clock : Nat,
        Sem.Reaches (semStep P)
          (State.mk mem context ({ fn, label := 0, pos := 0, env := env1 wA } :: rest))
          (clock + c) (.resource r)) := by
  rcases arrCell_of_asArr h hHok hc0 hwA has with
    ⟨rfl, rfl, rfl, hodd⟩ |
    ⟨l, refs, cap, k0, bodyA, slotA, xs, _, rfl, hcA, hctorA, rfl, hneA, hsmA, hskA, haA, rfl, heven, hacA, hrelA⟩
  · have hnilW := valueWord_nilCtor addresses hll hnil
    refine Or.inl ⟨.ctor0 nilCtor, H, [], ll.nilWord, mem, bump, addresses, slots, lists, 0,
      rfl, .nil, ?_, h.congr_external (by funext k; simp [refsIn]), ReservedKept.refl slots,
      ArrKindsPreserved.refl H addresses mem, hnilW, hHok, by simp,
      fun _ _ => rfl, rfl, rfl⟩
    refine returns1_of_star (lbl := 1) (env' := env1 1) hfn rfl rfl (by arg_eval) (fun rest => ?_)
    exact star_br_true_fwd hfn rfl rfl rfl rfl (by unfold env1; arg_eval) (by arg_eval)
      hodd (evalArgs_nil _) rfl rfl (.refl _)
  · have hkEq : k0 = k := LiveArrKind.eq_of_arrCell haA hacA (hkCell l rfl)
    subst hkEq
    have hlenEq : bodyA.fields.length = xs.length := listRel_len hrelA
    have hszLoad : loadWord mem .w64 .zero (slotA.address + 8) = some (UInt64.ofNat xs.length) :=
      wordAt_load64 hacA.shell.size_word
    have htagLoad := arrShell_tag_load hacA.shell
    let eInit : Env :=
      (((toListEnv slotA.address).insert 1 (UInt64.ofNat xs.length)).insert 2
        (UInt64.ofNat xs.length)).insert 3 ll.nilWord
    have hready0 : UnifiedAllocatorReady H addresses mem
        (fun k => external k + refsIn k [.ctor0 nilCtor]) context base bump limit slots lists :=
      h.congr_external (by funext k; simp [refsIn])
    have htoBlk2 : ∀ rest : List Frame, Sem.Star (semStep P)
        (State.mk mem context ({ fn, label := 0, pos := 0, env := env1 slotA.address } :: rest)) 0
        (State.mk mem context (Frame.mk fn 2 0 (env1 slotA.address) [] :: rest)) := fun rest =>
      star_br_false_fwd hfn rfl rfl rfl rfl (by unfold env1; arg_eval) (by arg_eval)
        heven (evalArgs_nil _) rfl rfl (.refl _)
    cases k0 with
    | boxed =>
      have htoListEntry : ∀ rest : List Frame, Sem.Star (semStep P)
          (State.mk mem context ({ fn := t.boxed.toList, label := 0, pos := 0, env := toListEnv slotA.address } :: rest)) 0
          (State.mk mem context ({ fn := t.boxed.toList, label := 1, pos := 0, env := eInit } :: rest)) := by
        intro rest
        unfold toListEnv
        refine star_assign hok.toList rfl (by body_pos) rfl
          (rhs_load_eval (cellAddr_eval_8 (by env_lookup)) hszLoad) ?_
        exact star_jump_fwd hok.toList rfl rfl rfl rfl (evalArgs2 (by arg_eval) (by arg_eval))
          rfl rfl (.refl _)
      rcases toList_loop_unified hok hll hcons hctorA
          bodyA.fields.length (Nat.le_refl _)
          (accVal := .ctor0 nilCtor) (accW := ll.nilWord) (locs := []) (e := eInit)
          hready0 hHok ⟨refs, hcA⟩ haA htagLoad (by rw [List.drop_length]; exact .nil)
          (valueWord_nilCtor addresses hll hnil) trivial (fun _ hc => by cases hc)
          (by unfold eInit toListEnv; env_lookup)
          (by rw [hlenEq]; unfold eInit toListEnv; env_lookup)
          (by unfold eInit toListEnv; env_lookup) with
        ⟨resVal, H', locs', resW, mem', bump', addrs', slots', lists', e',
          hallocL, hlist', hready', hkept', _, hak', hresW, hHok', hsz', holdAddr', hrd', hwr', he3', hrunLoop⟩ | hfailLoop
      · rw [List.take_length] at hallocL
        have htoListRet : Returns1 P t.boxed.toList (toListEnv slotA.address) mem context
            (3 * bodyA.fields.length) resW mem' :=
          returns1_of_star (lbl := 3) (env' := e') hok.toList rfl rfl (by arg_eval)
            (fun rest => star_cast ((htoListEntry rest).trans (hrunLoop rest)) (by omega))
        refine Or.inl ⟨resVal, H', locs', resW, mem', bump', addrs', slots', lists',
          3 * bodyA.fields.length + 1, hallocL, hlist', ?_, hready', hkept', hak', hresW, hHok', hsz',
          holdAddr', hrd', hwr'⟩
        refine returns1_of_star (lbl := 2) (env' := (env1 slotA.address).insert 1 resW)
          hfn rfl rfl (by arg_eval) (fun rest => ?_)
        refine star_cast ((htoBlk2 rest).trans (c' := 3 * bodyA.fields.length + 1) ?_) (by omega)
        exact star_call1_wrap (c' := 0) hfn rfl (by body_pos) rfl
          (evalArgs1 (by unfold env1; arg_eval)) hok.toList rfl htoListRet (.refl _) (by omega)
      · refine Or.inr ⟨.heap, .inl rfl, fun rest => ?_⟩
        obtain ⟨cLoop, hLoop⟩ := hfailLoop
          ({ fn, label := 2, pos := 1, env := env1 slotA.address, dsts := [1] } :: rest)
        refine ⟨cLoop + 1, fun clock => ?_⟩
        have htoListFail : Sem.Reaches (semStep P)
            (State.mk mem context
              ({ fn := t.boxed.toList, label := 0, pos := 0, env := toListEnv slotA.address } ::
                { fn, label := 2, pos := 1, env := env1 slotA.address, dsts := [1] } :: rest))
            (clock + cLoop) (.resource .heap) := by
          have hcomb := Sem.Reaches.star (c := 0) (k := clock + cLoop) (htoListEntry _) (hLoop clock)
          simpa using hcomb
        have hcall := reaches_call (lbl := 2) (pos := 0) (env := env1 slotA.address) (rest := rest)
          (k := clock + cLoop) hfn rfl (by body_pos) rfl
          (evalArgs1 (by unfold env1; arg_eval)) hok.toList rfl htoListFail
        have hcomb := Sem.Reaches.star (htoBlk2 rest) hcall
        simpa [Nat.add_assoc] using hcomb
    | packed pw =>
      have htoListFn : P.funcs[(t.forKind (.packed pw)).toList]? =
          some (Ops.toList (t.packed pw).ops (.packed pw) t.boxed.consCell ll.nilWord) :=
        hok.packedToList pw
      have htoListEntry : ∀ rest : List Frame, Sem.Star (semStep P)
          (State.mk mem context ({ fn := (t.forKind (.packed pw)).toList, label := 0, pos := 0, env := toListEnv slotA.address } :: rest)) 0
          (State.mk mem context ({ fn := (t.forKind (.packed pw)).toList, label := 1, pos := 0, env := eInit } :: rest)) := by
        intro rest
        unfold toListEnv
        refine star_assign htoListFn rfl (by body_pos) rfl
          (rhs_load_eval (cellAddr_eval_8 (by env_lookup)) hszLoad) ?_
        exact star_jump_fwd htoListFn rfl rfl rfl rfl (evalArgs2 (by arg_eval) (by arg_eval))
          rfl rfl (.refl _)
      rcases toList_packed_loop_unified hok hll htoListFn hcons hctorA
          bodyA.fields.length (Nat.le_refl _)
          (accVal := .ctor0 nilCtor) (accW := ll.nilWord) (locs := []) (e := eInit)
          hready0 hHok ⟨refs, hcA⟩ haA htagLoad (by rw [List.drop_length]; exact .nil)
          (valueWord_nilCtor addresses hll hnil) trivial (fun _ hc => by cases hc)
          (by unfold eInit toListEnv; env_lookup)
          (by rw [hlenEq]; unfold eInit toListEnv; env_lookup)
          (by unfold eInit toListEnv; env_lookup) with
        ⟨resVal, H', locs', resW, mem', bump', addrs', slots', lists', e',
          hallocL, hlist', hready', hkept', _, hak', hresW, hHok', hsz', holdAddr', hrd', hwr', he3', hrunLoop⟩ |
        ⟨r, hrLoop, hfailLoop⟩
      · rw [List.take_length] at hallocL
        have htoListRet : Returns1 P (t.forKind (.packed pw)).toList (toListEnv slotA.address) mem context
            (2 * bodyA.fields.length) resW mem' :=
          returns1_of_star (lbl := 3) (env' := e') htoListFn rfl rfl (by arg_eval)
            (fun rest => star_cast ((htoListEntry rest).trans (hrunLoop rest)) (by omega))
        refine Or.inl ⟨resVal, H', locs', resW, mem', bump', addrs', slots', lists',
          2 * bodyA.fields.length + 1, hallocL, hlist', ?_, hready', hkept', hak', hresW, hHok', hsz',
          holdAddr', hrd', hwr'⟩
        refine returns1_of_star (lbl := 2) (env' := (env1 slotA.address).insert 1 resW)
          hfn rfl rfl (by arg_eval) (fun rest => ?_)
        refine star_cast ((htoBlk2 rest).trans (c' := 2 * bodyA.fields.length + 1) ?_) (by omega)
        exact star_call1_wrap (c' := 0) hfn rfl (by body_pos) rfl
          (evalArgs1 (by unfold env1; arg_eval)) htoListFn rfl htoListRet (.refl _) (by omega)
      · refine Or.inr ⟨r, hrLoop.imp_right fun ⟨h1, h2, h3⟩ => ⟨h1, h2 ▸ rfl, h3⟩,
          fun rest => ?_⟩
        obtain ⟨cLoop, hLoop⟩ := hfailLoop
          ({ fn, label := 2, pos := 1, env := env1 slotA.address, dsts := [1] } :: rest)
        refine ⟨cLoop + 1, fun clock => ?_⟩
        have htoListFail : Sem.Reaches (semStep P)
            (State.mk mem context
              ({ fn := (t.forKind (.packed pw)).toList, label := 0, pos := 0, env := toListEnv slotA.address } ::
                { fn, label := 2, pos := 1, env := env1 slotA.address, dsts := [1] } :: rest))
            (clock + cLoop) (.resource r) := by
          have hcomb := Sem.Reaches.star (c := 0) (k := clock + cLoop) (htoListEntry _) (hLoop clock)
          simpa using hcomb
        have hcall := reaches_call (lbl := 2) (pos := 0) (env := env1 slotA.address) (rest := rest)
          (k := clock + cLoop) hfn rfl (by body_pos) rfl
          (evalArgs1 (by unfold env1; arg_eval)) htoListFn rfl htoListFail
        have hcomb := Sem.Reaches.star (htoBlk2 rest) hcall
        simpa [Nat.add_assoc] using hcomb

/-! ## Section 6: `Own.Plain.evalArr` Bridges (`wrapOfList_spec`, `wrapToList_spec`) -/

/-- Unified `ArrCallOutcomeK` bridge for static-kind `wrapOfList (t.forKind k)` against
`Own.Plain.evalArr H .ofList vs lc`. -/
theorem wrapOfList_spec
    {P : Program} {t : ArrStaticFns} {wrapId : ElemKind → Src.ArrOp → Option FunId} {ll : ListLayout}
    (hok : ArrWrapperOk P t wrapId ll) (hll : ll.ok = true)
    {k : ElemKind} {fn : FunId} (hfn : P.funcs[fn]? = some (wrapOfList (t.forKind k)))
    {lc : Option (Fir.CtorInfo × Fir.CtorInfo)} (hlc : ListCtorsMatch ll lc)
    {H H' : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H) {vs : List RVal} {ws : List Word} {res : RVal}
    (hrel : ListRel (fun v u => valueWord addresses v = some u) vs ws)
    (heval : Own.Plain.evalArr H .ofList vs lc = .ok (res, H'))
    (hkElems : ∀ pw, k = .packed pw →
      ∀ vL, vs = [vL] → ∀ (fs : List RVal), (Own.pmodel H lc).asList (.val vL) = some (fs.map .val) →
      ∀ v ∈ fs, ∃ n, v = .lit (.nat n) ∧ n < 2 ^ pw.bits) :
    ∃ w0, ws = [w0] ∧
      ArrCallOutcomeK P fn (env1 w0) k .ofList H H' res addresses mem
        (arrNextExternal external .ofList vs res) context base bump limit slots vs := by
  cases hlcEq : lc with
  | none =>
    subst hlcEq; rw [wrapOfList_spec_stuck] at heval; cases heval
  | some nc =>
    obtain ⟨nilC, consC⟩ := nc
    subst hlcEq
    obtain ⟨hn1, hn2, hn3, hc1, hc2, hc3, hc4, hc5⟩ := hlc nilC consC rfl
    match vs, heval with
    | [vL], heval =>
      cases hrel with
      | cons hw0 ht =>
        cases ht
        rename_i w0
        simp only [Own.Plain.evalArr, List.map, Src.ArrOp.eval] at heval
        cases hasP : (Own.pmodel H (some (nilC, consC))).asList (.val vL) with
        | none => simp [hasP] at heval
        | some ps =>
          obtain ⟨_, _, fs, hEq, has, rfl⟩ := Own.Plain.pmodel_asList_val hasP
          cases hEq
          rw [hasP] at heval
          simp only [Own.pmodel, Own.Plain.pvals_map] at heval
          obtain ⟨locs, hlist⟩ := listInHeap_of_asList hHok has
          rcases wrapOfList_boxed_unified hok hll hfn h hHok ⟨hn1, hn2, hn3⟩
              ⟨hc1, hc2, hc3, hc4, hc5⟩ hlist hw0
              (fun pw hkEq => hkElems pw hkEq vL rfl fs hasP) with
            ⟨rfl, hret0, hvw0⟩ |
            ⟨hpos, ⟨H₁, b, mem', bump', slots', lists', charges, hinc, hsz1, hret1,
              hready', hkept', hak', hnewKind, hvw', _, holdAddr, hrd', hwr'⟩ | hfail⟩
          · simp only [Own.Plain.placeArr, Own.Plain.consumedVals, Own.Plain.arrSig, dropAll,
              Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at heval
            obtain ⟨rfl, rfl⟩ := heval
            have hext : arrNextExternal external .ofList [vL] (.ctor0 (Fir.arrInfo 0)) = external := by
              funext k'; simp [arrNextExternal, Own.Plain.consumedVals, Own.Plain.arrSig,
                arrResTokens, refsIn]
            exact ⟨w0, rfl, Or.inl ⟨1, mem, bump, addresses, slots, lists, 0, hret0,
              h.congr_external hext.symm, ReservedKept.refl slots, by simpa [ArrResRel, arrOpRetWidth] using hvw0,
              fun _ _ => rfl, ArrKindsPreserved.refl H addresses mem, trivial, rfl, rfl⟩⟩
          · obtain ⟨u0, us', husEq⟩ := List.exists_cons_of_ne_nil (l := fs)
              (by intro e; rw [e] at hpos; simp at hpos)
            have hplace : Own.Plain.placeCopy H .ofList [vL] fs = .ok (res, H') := by
              have h1 : Own.Plain.placeArr H .ofList [vL] fs = .ok (res, H') := heval
              rw [husEq] at h1
              simpa [Own.Plain.placeArr, ← husEq, Own.Plain.inPlace] using h1
            unfold Own.Plain.placeCopy at hplace
            simp only [hinc, Own.Plain.consumedVals, Own.Plain.arrSig, dropAll, Option.map_some,
              Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at hplace
            obtain ⟨rfl, rfl⟩ := hplace
            have hresEq : (H₁.alloc .rc (Own.Plain.arrBody fs)).1 = .loc H.size := by
              simp only [Own.Heap.alloc, RVal.loc.injEq]; exact hsz1
            rw [hresEq]
            have hext : (fun k' => external k' + refsIn k' [.loc H.size]) =
                arrNextExternal external .ofList [vL] (.loc H.size) := by
              funext k'; simp [arrNextExternal, Own.Plain.consumedVals, Own.Plain.arrSig,
                arrResTokens, refsIn]
            exact ⟨w0, rfl, Or.inl ⟨b, mem', bump', placeAddr addresses H.size b, slots', lists',
              charges, hret1, hready'.congr_external hext, hkept',
              by simpa [ArrResRel, arrOpRetWidth] using hvw', holdAddr, hak', hnewKind, hrd', hwr'⟩⟩
          · exact ⟨w0, rfl, Or.inr ⟨.heap, .inl rfl, hfail⟩⟩
    | [], heval | _ :: _ :: _, heval => simp [Own.Plain.evalArr, Src.ArrOp.eval] at heval

/-- Unified `ArrCallOutcomeK` bridge for static-kind `wrapToList (t.forKind k) ll` against
`Own.Plain.evalArr H .toList vs (some (nilC, consC))`. -/
theorem wrapToList_spec
    {P : Program} {t : ArrStaticFns} {wrapId : ElemKind → Src.ArrOp → Option FunId} {ll : ListLayout}
    (hok : ArrWrapperOk P t wrapId ll) (hll : ll.ok = true)
    {k : ElemKind} {fn : FunId} (hfn : P.funcs[fn]? = some (wrapToList (t.forKind k) ll))
    {nilC consC : Fir.CtorInfo} (hlc : ListCtorsMatch ll (some (nilC, consC)))
    {H H' : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H) {vs : List RVal} {ws : List Word} {res : RVal}
    (hc0 : ∀ v ∈ vs, ∀ c, v = .ctor0 c → c.key = .arr → c = Fir.arrInfo 0)
    (hrel : ListRel (fun v u => valueWord addresses v = some u) vs ws)
    (heval : Own.Plain.evalArr H .toList vs (some (nilC, consC)) = .ok (res, H'))
    (hkCell : ∀ a, vs = [a] → ∀ l, a = .loc l → LiveArrKind addresses mem l k) :
    ∃ w0, ws = [w0] ∧
      ArrCallOutcomeK P fn (env1 w0) k .toList H H' res addresses mem
        (arrNextExternal external .toList vs res) context base bump limit slots vs := by
  obtain ⟨hn1, hn2, hn3, hc1, hc2, hc3, hc4, hc5⟩ := hlc nilC consC rfl
  match vs, heval with
  | [a], heval =>
    cases hrel with
    | cons hw0 ht =>
      cases ht
      rename_i w0
      simp only [Own.Plain.evalArr, List.map, Src.ArrOp.eval] at heval
      cases hasP : (Own.pmodel H (some (nilC, consC))).asArr (.val a) with
      | none => simp [hasP] at heval
      | some ps =>
        obtain ⟨fs, has, rfl⟩ := Own.Plain.pmodel_asArr_val hasP
        rw [hasP] at heval
        simp only [Own.pmodel, Own.Plain.pvals_map] at heval
        cases hal : allocList nilC consC H fs with
        | none => simp [hal] at heval
        | some pr =>
          simp only [hal, Own.Plain.consumedVals, Own.Plain.arrSig, dropAll, Option.map_some,
            Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at heval
          obtain ⟨rfl, rfl⟩ := heval
          rcases wrapToList_boxed_unified hok hll hfn h hHok ⟨hn1, hn2, hn3⟩
              ⟨hc1, hc2, hc3, hc4, hc5⟩ (hc0 a List.mem_cons_self) hw0 has (hkCell a rfl) with
            ⟨resVal, H₁, _, resW, mem', bump', addrs', slots', lists', charges,
              hal', _, hret1, hready', hkept', hak', hresW, _, _, holdAddr, hrd', hwr'⟩ |
              ⟨r, hrOk, hfail⟩
          · have hpr : (resVal, H₁) = pr := Option.some.inj (hal'.symm.trans hal)
            cases hpr
            have hext : (fun k' => external k' + refsIn k' [resVal]) =
                arrNextExternal external .toList [a] resVal := by
              funext k'; simp [arrNextExternal, Own.Plain.consumedVals, Own.Plain.arrSig,
                arrResTokens, refsIn]
            exact ⟨w0, rfl, Or.inl ⟨resW, mem', bump', addrs', slots', lists', charges,
              hret1, hready'.congr_external hext, hkept',
              by simpa [ArrResRel, arrOpRetWidth] using hresW, holdAddr, hak',
              by unfold ArrResKindOk; trivial, hrd', hwr'⟩⟩
          · refine ⟨w0, rfl, Or.inr ⟨r, ?_, hfail⟩⟩
            unfold ArrStopOk
            rcases hrOk with hr | ⟨hr, hk, n, hmem, hn⟩
            · exact .inl hr
            · exact .inr ⟨hr, rfl, hk, a, fs, n, rfl, has, hmem, hn⟩
  | [], heval | _ :: _ :: _, heval => simp [Own.Plain.evalArr, Src.ArrOp.eval] at heval

end IxCC.Rt.Rc.Array

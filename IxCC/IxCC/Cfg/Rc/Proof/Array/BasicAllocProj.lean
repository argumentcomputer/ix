import IxCC.Cfg.Rc.Proof.Array.BasicHelpers

/-! # Certified RC Array Allocation & Projection Steps (`IxCC.Cfg.Rc.Proof.Array.BasicAllocProj`) -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array

variable {nc : Bool}

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC.Cfg.Rc.Proof.Physical.Bridge.RawW
open IxCC.Rt IxCC.Rt.Proof IxCC.Rt.Lower IxCC.Rt.Rc IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array
open IxCC.Own IxCC.Own.Rc
open IxCC.Own.Plain (Ctx JCtx checkCode)

/-! ## Section 4: Constructor Allocation (`ctor.arity > 0`) on `UnifiedAllocatorReady` -/

private theorem publishFields_memFrame {mem : X86.Memory} {a : Lir.Word} {words : Nat → Lir.Word}
    {count cls : Nat} (hfit : a.toNat + classBytes cls < 2 ^ 63)
    (hbytes : 8 * (count + 1) ≤ classBytes cls) :
    MemFrame mem (publishFields mem a words (List.range count)) (CellBytes a cls) := by
  have hgen : ∀ (idxs : List Nat) (m : X86.Memory),
      (∀ i ∈ idxs, i < count) →
      MemFrame m (publishFields m a words idxs) (CellBytes a cls) := by
    intro idxs
    induction idxs with
    | nil => intro m _; exact MemFrame.refl m (CellBytes a cls)
    | cons i rest ih =>
      intro m hi
      have hlt : i < count := hi i List.mem_cons_self
      have hfa : (fieldAddress a i).toNat = a.toNat + 8 * (i + 1) :=
        fieldAddress_nat (by omega) hlt
      have h1 : MemFrame m (m.write .w64 (fieldAddress a i) (words i)) (CellBytes a cls) := by
        refine (MemFrame.write m .w64 (fieldAddress a i) (words i) (by simp only [X86.Width.bytes]; rw [hfa]; omega)).mono ?_
        intro y hy; unfold Span at hy; rw [hfa] at hy; simp [X86.Width.bytes] at hy
        exact ⟨by omega, by omega⟩
      exact h1.trans (ih _ (fun j hj => hi j (List.mem_cons_of_mem _ hj)))
  exact hgen (List.range count) mem (fun i hi => List.mem_range.mp hi)

private theorem arrayAllocator_frame_cell {mem mem' : X86.Memory} {context base bump limit a : Lir.Word}
    {lists : Nat → List Lir.Word} {cls : Nat}
    (ha : ArrayAllocator mem context base bump limit lists)
    (hfr : MemFrame mem mem' (CellBytes a cls))
    (halloc : Allocated base bump lists a (classBytes cls)) :
    ArrayAllocator mem' context base bump limit lists :=
  ha.frame hfr (fun k hk => Allocated.not_allocBytes ha halloc k hk.1 hk.2)

private theorem arr_freeChain_write64_frame {mem : X86.Memory} {wa val : Lir.Word} {chain : List Lir.Word}
    (hchain : FreeChain mem chain) (hwa : wa.toNat + 8 ≤ 2 ^ 64)
    (hfit : ∀ a ∈ chain, a.toNat + 8 ≤ 2 ^ 64)
    (hsep : ∀ a ∈ chain, a.toNat + 8 ≤ wa.toNat ∨ wa.toNat + 8 ≤ a.toNat) :
    FreeChain (mem.write .w64 wa val) chain := by
  induction chain with
  | nil => trivial
  | cons a tail ih =>
    obtain ⟨hw, ht⟩ := hchain
    exact ⟨wordAt_write64_disjoint hw hwa (hfit a (by simp)) (hsep a (by simp)),
      ih ht (fun b hb => hfit b (by simp [hb])) (fun b hb => hsep b (by simp [hb]))⟩

private theorem arr_pop_free_head_ge1 {mem : X86.Memory} {context base bump limit : Lir.Word}
    {freeLists : Nat → List Lir.Word}
    (h : ArrayAllocator mem context base bump limit freeLists)
    {cls : Nat} {addr : Lir.Word} {tail : List Lir.Word}
    (hlo : 1 ≤ cls) (hhi : cls ≤ maxClass) (hlist : freeLists cls = addr :: tail) :
    let headAddr := freeHeadAddress context (UInt64.ofNat cls)
    let mem1 := mem.write .w64 headAddr (tail.headD 0)
    ArrayAllocator mem1 context base bump limit (Rt.Rc.Gen.popFree freeLists cls) := by
  intro headAddr mem1
  have hcl := h.context_lower
  have hcf := h.context_fit
  have hcb := h.context_before
  have hlim := h.limit_fit
  have hbn := h.bump_toNat
  have hln := h.limit_toNat
  have hhn : headAddr.toNat = context.toNat + 8 * cls := h.freeHead_toNat hhi
  have hmem_old : ∀ c a, a ∈ Rt.Rc.Gen.popFree freeLists cls c → a ∈ freeLists c := by
    intro c a ha
    by_cases hce : c = cls
    · subst hce; rw [hlist]; exact List.mem_cons_of_mem _ (by simpa [Rt.Rc.Gen.popFree, hlist] using ha)
    · simpa [Rt.Rc.Gen.popFree, hce] using ha
  refine ⟨h.context_lower, h.context_fit, h.context_before, h.base_le_bump, h.bump_le_limit,
    h.limit_fit, h.bump_aligned, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact wordAt_write64_disjoint h.bump_word (by omega) (by rw [hbn]; omega) (Or.inl (by rw [hbn]; omega))
  · exact wordAt_write64_disjoint h.limit_word (by omega) (by rw [hln]; omega) (Or.inl (by rw [hln]; omega))
  · intro j hj; simpa [mem1, X86.Memory.write] using h.bump_writable j hj
  · intro a ha1 ha2; simpa [mem1, X86.Memory.write] using h.arena_access a ha1 ha2
  · intro c hc1 hc2
    by_cases hce : c = cls
    · subst hce
      simpa [Rt.Rc.Gen.popFree, hlist, mem1] using wordAt_write64 (v := tail.headD 0) (h.free_heads c hc1 hc2).readable
    · have hhn_c := h.freeHead_toNat hc2
      have hsep : (freeHeadAddress context (UInt64.ofNat c)).toNat + 8 ≤ headAddr.toNat ∨
          headAddr.toNat + 8 ≤ (freeHeadAddress context (UInt64.ofNat c)).toNat := by omega
      simpa [Rt.Rc.Gen.popFree, hce] using wordAt_write64_disjoint (h.free_heads c hc1 hc2) (by omega) (by omega) hsep
  · intro c hc1 hc2 j hj; simpa [mem1, X86.Memory.write] using h.head_writable c hc1 hc2 j hj
  · intro c
    have hch_old : FreeChain mem (Rt.Rc.Gen.popFree freeLists cls c) := by
      by_cases hce : c = cls
      · subst hce; have hc := h.free_chains c; rw [hlist] at hc; simpa [Rt.Rc.Gen.popFree, hlist] using hc.2
      · simpa [Rt.Rc.Gen.popFree, hce] using h.free_chains c
    exact arr_freeChain_write64_frame hch_old (by omega)
      (fun a ha => by
        have hpos := h.free_cls_pos c a (hmem_old c a ha)
        have h8 : 8 ≤ classBytes c := by have := classWords_pos hpos.1; unfold classBytes; omega
        have hin := h.free_in_arena c a (hmem_old c a ha)
        have hbl := h.bump_le_limit
        omega)
      (fun a ha => Or.inr (by have := h.free_in_arena c a (hmem_old c a ha); omega))
  · intro c
    by_cases hce : c = cls
    · subst hce; have hnd := h.free_distinct c; rw [hlist, List.nodup_cons] at hnd
      simpa [Rt.Rc.Gen.popFree, hlist] using hnd.2
    · simpa [Rt.Rc.Gen.popFree, hce] using h.free_distinct c
  · intro c a ha; exact h.free_cls_pos c a (hmem_old c a ha)
  · intro c a ha; exact h.free_in_arena c a (hmem_old c a ha)
  · intro c₁ c₂ a₁ a₂ ha₁ ha₂; exact h.free_disjoint c₁ c₂ a₁ a₂ (hmem_old c₁ a₁ ha₁) (hmem_old c₂ a₂ ha₂)

/-- Execute a non-fieldless constructor allocation wrapper (`allocationWrapper`) on
`UnifiedAllocatorReady`, in either heap mode, also preserving `ArrKindsPreserved` across all prior
live cells `< H.size`. The allocation step taken, the bytes it writes (the allocator's own and the
fresh cell's) and the reserved slots it keeps are exposed for invariants of the untouched memory. -/
theorem arr_alloc_ctor_wrapper_step'
    {lp : Lir.Program} {wrapper procedure destination : Nat} {env : Lir.Env}
    {H : Heap nc} {addresses : AddressMap} {mem : X86.Memory} {external : Nat → Nat}
    {ctor : Fir.CtorInfo} {fields : List RVal} {words : Nat → Lir.Word}
    {context base bump limit : Lir.Word} {slots : List Slot} {lists : Nat → List Lir.Word}
    (hHok : HeapOk H)
    (hready : UnifiedAllocatorReady H addresses mem (fun k => external k + refsIn k fields)
      context base bump limit slots lists)
    (hpos : 0 < ctor.arity) (hsmall : ctor.arity ≤ Rt.maxFields) (htag : ctor.tag ≤ Rt.maxTag)
    (hneArr : ctor.key ≠ .arr) (hlen : fields.length = ctor.arity)
    (hnobj : ctor.nobj = ctor.arity) (hnsc : ctor.nscalar = 0)
    (hshared : ctor.fieldKinds = List.replicate ctor.arity .shared)
    (hwrap : lp.funcs[wrapper]? = some (allocationWrapper procedure ctor.arity))
    (hproc : lp.funcs[procedure]? = some (Rt.Rc.Gen.alloc (CellLayout.ofFields ctor.arity ctor.tag)))
    (henv : ∀ i < ctor.arity, env[i]? = some (words i))
    (hvals : ∀ j v, fields[j]? = some v → valueWord addresses v = some (words j))
    (caller : Lir.Frame) (callers : List Lir.Frame) (hdest : caller.dsts = [destination]) :
    (∃ address bump' mem' slots' lists' cls,
      AllocStep bump lists cls address bump' lists' ∧
      MemFrame mem mem' (fun y => AllocBytes context lists y ∨ CellBytes address cls y) ∧
      ReservedKept slots slots' ∧
      UnifiedAllocatorReady (H.alloc .rc { ctor, fields }).2 (placeAddr addresses H.size address)
        mem' (fun k => external k + refsIn k [(H.alloc .rc { ctor, fields }).1])
        context base bump' limit slots' lists' ∧
      ArrKindsPreserved H (H.alloc .rc { ctor, fields }).2 addresses (placeAddr addresses H.size address)
        mem mem' ∧
      Sem.Star (Lir.semStep lp)
        { mem, ctx := context, stack := { fn := wrapper, label := 0, pos := 0, env } :: caller :: callers } 1
        { mem := mem', ctx := context,
          stack := { caller with env := caller.env.insert destination address, dsts := [] } :: callers }) ∨
    Sem.Reaches (Lir.semStep lp)
      { mem, ctx := context, stack := { fn := wrapper, label := 0, pos := 0, env } :: caller :: callers }
      1 (.resource .heap) := by
  let cls := Rt.Rc.Gen.fieldsClass ctor.arity
  let L := CellLayout.ofFields ctor.arity ctor.tag
  let body : Body := { ctor, fields }
  have hLok : L.ok = true := (Rt.Rc.Gen.ofFields_layout hpos hsmall htag).1
  have hLcls : L.cls? = some cls := (Rt.Rc.Gen.ofFields_layout (tag := ctor.tag) hpos hsmall htag).2
  obtain ⟨hcls2, hclsMax, hcb16, hcbMax, hwordsLe⟩ := Rt.Rc.Gen.layout_class hLok hLcls
  have hcls1 : 1 ≤ cls := by omega
  have hclassOf : Rt.Rc.Gen.classOf ctor = cls := by
    rw [Rt.Rc.Gen.classOf_fields hnsc (by omega), hnobj]
  have h8le : 8 * (ctor.arity + 1) ≤ classBytes cls := by
    have h1 : 8 * (1 + ctor.arity) ≤ classBytes cls := by
      simpa [L, CellLayout.ofFields, CellLayout.words] using hwordsLe
    omega
  have hbalFields : Balance H external fields := by
    intro k
    have hb := hready.idle.balance k
    simp only [unifiedCursorTokens, List.map_nil, List.flatten_nil, List.append_nil,
      Option.toList_none, refsIn, Nat.add_zero] at hb
    omega
  have hfieldsLive : ∀ child, .loc child ∈ body.fields → ∃ cr cb, H.cell? child = some (.live cr .dyn cb) := by
    intro child hmem
    have hposR : 0 < refsIn child fields := Own.Rc.refsIn_pos hmem
    have hbk := hbalFields child
    have hdy : 0 < dynCount H child := by omega
    cases hc : H.cell? child with
    | none => simp [dynCount, hc] at hdy
    | some c =>
      cases c with
      | dead => simp [dynCount, hc] at hdy
      | live cr m cb =>
        cases m with
        | static => simp [dynCount, hc] at hdy
        | dyn => exact ⟨cr, cb, rfl⟩
  have hfieldsBnd : ∀ v ∈ fields, Own.Plain.Bounded H.size v := by
    intro v hv
    cases v with
    | lit _ | ctor0 _ | erased => trivial
    | loc ch =>
      obtain ⟨_, _, hch⟩ := hfieldsLive ch hv
      exact Own.Proof.cell?_some hch
  have hbalAlloc : Balance (H.alloc .rc body).2
      (fun k => external k + refsIn k [(H.alloc .rc body).1]) [] := by
    have ha := Own.Rc.balance_alloc (b := body) hbalFields
    intro k; have := ha k; simp only [refsIn, Nat.add_zero] at this ⊢; omega
  have hliveBack : ∀ l r m b, l < H.size → (H.alloc .rc body).2.cell? l = some (.live r m b) →
      ∃ r0 m0 b0, H.cell? l = some (.live r0 m0 b0) := fun l r m b hl hc' =>
    let ⟨r0, h0⟩ := (LiveBack.of_alloc H .rc body).2 l r m b hl hc'
    ⟨r0, m, b, h0⟩
  have hcb := hready.idle.context_before
  have hcl := hready.idle.context_lower
  have hcf := hready.idle.context_fit
  have hbounds := hready.idle.bounds
  have hheadEq : Rt.Rc.Gen.headAddress context cls = freeHeadAddress context (UInt64.ofNat cls) :=
    Rt.Rc.Gen.headAddress_eq context cls
  have hheadNat : (Rt.Rc.Gen.headAddress context cls).toNat = context.toNat + 8 * cls := by
    rw [hheadEq]; exact Rt.Rc.Gen.freeHead_toNat hcf hclsMax
  have hwh := hready.idle.free_heads cls hcls1 hclsMax
  cases hlist : lists cls with
  | cons a tail =>
    obtain ⟨s, hsMem, haEq, hclsEq, hsFree⟩ := hready.idle.free_placed cls a (by rw [hlist]; exact List.mem_cons_self)
    subst haEq
    have hclsS : s.cls = cls := hclsEq
    have hsv := hready.idle.slot_valid s hsMem
    rw [hclsS] at hsv
    have hfc := hready.idle.free_chains cls
    rw [hlist] at hfc hwh
    obtain ⟨hlinkWord, hlinkTail⟩ := hfc
    have hnz : s.address ≠ 0 := hsv.2.2.2.1
    have hheadLoad : Lir.loadWord mem .w64 .zero (Rt.Rc.Gen.headAddress context cls) = some s.address := by
      rw [hheadEq]; simp [Lir.loadWord, hwh.read64]
    have hlinkLoad : Lir.loadWord mem .w64 .zero s.address = some (tail.headD 0) := by
      simp [Lir.loadWord, hlinkWord.read64]
    have hwHead : ∀ j < 8, mem.writable (Rt.Rc.Gen.headAddress context cls + UInt64.ofNat j) = true := by
      intro j hj; rw [hheadEq]; exact hready.idle.head_writable cls hcls1 hclsMax j hj
    have hsAcc : ∀ j < classBytes cls,
        mem.readable (s.address + UInt64.ofNat j) = true ∧
        mem.writable (s.address + UInt64.ofNat j) = true := by
      intro j hj
      have hjNat : (s.address + UInt64.ofNat j).toNat = s.address.toNat + j := addr_toNat (by omega)
      exact hready.arena_access (s.address + UInt64.ofNat j) (by rw [hjNat]; omega) (by rw [hjNat]; omega)
    have hwHdr : ∀ j < 8, mem.writable (s.address + UInt64.ofNat j) = true :=
      fun j hj => (hsAcc j (by omega)).2
    have hwPay : ∀ i < ctor.arity, ∀ j < 8,
        mem.writable (fieldAddress s.address i + UInt64.ofNat j) = true := by
      intro i hi j hj
      rw [fieldAddress_byte]
      exact (hsAcc (8 * (i + 1) + j) (by omega)).2
    have hstar := allocation_free_wrapper hpos hsmall htag hnz hheadLoad hlinkLoad hwHead hwHdr
      hwrap hproc henv hwPay caller callers hdest
    let resMem := Rt.Rc.Gen.reserveFree mem context s.address (tail.headD 0) L cls
    let mem' := publishFields resMem s.address words (List.range ctor.arity)
    have hfr1 : MemFrame mem (mem.write .w64 (Rt.Rc.Gen.headAddress context cls) (tail.headD 0))
        (fun y => AllocBytes context lists y ∨ CellBytes s.address cls y) := by
      refine (MemFrame.write mem .w64 (Rt.Rc.Gen.headAddress context cls) (tail.headD 0)
        (by simp only [X86.Width.bytes]; rw [hheadNat]; omega)).mono ?_
      intro y hy; left; unfold Span at hy; rw [hheadNat] at hy; simp [X86.Width.bytes] at hy
      unfold AllocBytes; left; exact ⟨by omega, by omega⟩
    have hfr2 : MemFrame (mem.write .w64 (Rt.Rc.Gen.headAddress context cls) (tail.headD 0)) resMem
        (fun y => AllocBytes context lists y ∨ CellBytes s.address cls y) := by
      refine (MemFrame.write _ .w64 s.address _ (by simp only [X86.Width.bytes]; omega)).mono ?_
      intro y hy; right; unfold Span at hy; simp [X86.Width.bytes] at hy
      unfold CellBytes; exact ⟨by omega, by omega⟩
    have hfr3 : MemFrame resMem mem'
        (fun y => AllocBytes context lists y ∨ CellBytes s.address cls y) :=
      (publishFields_memFrame (by omega) h8le).mono (fun _ hy => Or.inr hy)
    have hfrAll := hfr1.trans (hfr2.trans hfr3)
    have halPop : ArrayAllocator (mem.write .w64 (Rt.Rc.Gen.headAddress context cls) (tail.headD 0))
        context base bump limit (Rt.Rc.Gen.popFree lists cls) := by
      rw [hheadEq]
      exact arr_pop_free_head_ge1 hready.toArrayAllocator hcls1 hclsMax hlist
    have hfrCell : MemFrame (mem.write .w64 (Rt.Rc.Gen.headAddress context cls) (tail.headD 0)) mem'
        (CellBytes s.address cls) :=
      ((MemFrame.write _ .w64 s.address _ (by simp only [X86.Width.bytes]; omega)).mono (fun y hy => by
        unfold Span at hy; simp [X86.Width.bytes] at hy; exact ⟨by omega, by omega⟩)).trans
        (publishFields_memFrame (by omega) h8le)
    have hAllocFree : Allocated base bump (Rt.Rc.Gen.popFree lists cls) s.address (classBytes cls) := by
      refine ⟨hsv.2.2.2.2.1, hsv.2.2.2.2.2, fun c a ha => ?_⟩
      have hOld : a ∈ lists c := by
        by_cases hce : c = cls
        · subst hce; rw [hlist]; exact List.mem_cons_of_mem _ (by simpa [Rt.Rc.Gen.popFree, hlist] using ha)
        · simpa [Rt.Rc.Gen.popFree, hce] using ha
      have hne : c ≠ cls ∨ a ≠ s.address := by
        by_cases hce : c = cls
        · subst hce
          have hnd := hready.toArrayAllocator.free_distinct cls
          rw [hlist, List.nodup_cons] at hnd
          have haTail : a ∈ tail := by simpa [Rt.Rc.Gen.popFree, hlist] using ha
          exact Or.inr (fun heq => hnd.1 (heq ▸ haTail))
        · exact Or.inl hce
      rcases hready.toArrayAllocator.free_disjoint c cls a s.address hOld (by rw [hlist]; exact List.mem_cons_self) with
        ⟨rfl, rfl⟩ | h1 | h2
      · exfalso; rcases hne with hne1 | hne2
        · exact hne1 rfl
        · exact hne2 rfl
      · exact Or.inl h1
      · exact Or.inr h2
    have hal' := arrayAllocator_frame_cell halPop hfrCell hAllocFree
    have hdrWord : WordAt resMem s.address (dynamicHeader ctor.arity cls ctor.tag 1) :=
      wordAt_write64 (fun j hj => by simpa [X86.Memory.write] using (hsAcc j (by omega)).1)
    obtain ⟨hhdr, hcnt⟩ := unique_header_reads hsmall htag hdrWord
    have hresCell : ReservedCell resMem s.address body := {
      fields_positive := by rw [hlen]; exact hpos
      fields_small := by rw [hlen]; exact hsmall
      tag := htag
      nobj := by rw [hlen]; exact hnobj
      nscalar := hnsc
      shared := by rw [hlen]; exact hshared
      nonzero := hnz
      aligned := hsv.2.2.1
      fit := by rw [hlen]; show s.address.toNat + classBytes cls < 2 ^ 63; omega
      readable := fun j hj => by rw [hlen] at hj; simpa [resMem, Rt.Rc.Gen.reserveFree, X86.Memory.write] using (hsAcc j hj).1
      writable := fun j hj => by rw [hlen] at hj; simpa [resMem, Rt.Rc.Gen.reserveFree, X86.Memory.write] using (hsAcc j hj).2
      header := by rw [hlen]; exact hhdr
      count := hcnt
    }
    have hliveCtor : Gen.LiveCell (placeAddr addresses H.size s.address) mem' s.address 1 body := by
      have hp := hresCell.publish (placeAddr addresses H.size s.address) words (fun j v hj => by
        have hbv := hfieldsBnd v (List.mem_of_getElem? hj)
        have hval := hvals j v hj
        cases v with
        | lit l => cases l <;> exact hval
        | ctor0 _ | erased => exact hval
        | loc l => simpa [valueWord, placeAddr, Nat.ne_of_lt hbv] using hval)
      simpa only [mem', body, hlen] using hp
    have hstep : AllocStep bump lists cls s.address bump (Rt.Rc.Gen.popFree lists cls) :=
      Or.inl ⟨by simp [Rt.Rc.Gen.popFree, hlist], fun c hc => by simp [Rt.Rc.Gen.popFree, hc], rfl⟩
    obtain ⟨slots', hkept, hready'⟩ := hready.install_fresh_cell_kept hHok hstep hcls1 hclsMax hal'
      (.ctor hneArr hclassOf.symm hliveCtor) hfrAll hfieldsLive hbalAlloc
    have hak := hready.allocStep_arrKindsPreserved hstep hfrAll hliveBack
    exact .inl ⟨s.address, bump, mem', slots', Rt.Rc.Gen.popFree lists cls, cls, hstep, hfrAll,
      hkept, hready', hak, hstar⟩
  | nil =>
    have hheadLoad : Lir.loadWord mem .w64 .zero (Rt.Rc.Gen.headAddress context cls) = some 0 := by
      rw [hheadEq]; rw [hlist] at hwh; simp [Lir.loadWord, hwh.read64]
    have hbumpLoad : Lir.loadWord mem .w64 .zero (bumpAddress context) = some bump := by
      simp [Lir.loadWord, hready.bump_word.read64]
    have hlimLoad : Lir.loadWord mem .w64 .zero (limitAddress context) = some limit := by
      simp [Lir.loadWord, hready.limit_word.read64]
    have hnextNat : (bump + UInt64.ofNat (classBytes cls)).toNat = bump.toNat + classBytes cls :=
      addr_toNat (by omega)
    have hcarry : ¬ bump + UInt64.ofNat (classBytes cls) < bump := by
      rw [UInt64.lt_iff_toNat_lt, hnextNat]; omega
    by_cases hspace : bump.toNat + classBytes cls ≤ limit.toNat
    · have hfitCond : Lir.Cond.holds .ule .w64 (bump + UInt64.ofNat (classBytes cls)) limit = true := by
        simp only [Lir.Cond.holds, truncate_w64, decide_eq_true_eq, UInt64.le_iff_toNat_le, hnextNat]
        exact hspace
      have hbAcc : ∀ j < classBytes cls,
          mem.readable (bump + UInt64.ofNat j) = true ∧ mem.writable (bump + UInt64.ofNat j) = true := by
        intro j hj
        have hjNat : (bump + UInt64.ofNat j).toNat = bump.toNat + j := addr_toNat (by omega)
        exact hready.arena_access (bump + UInt64.ofNat j) (by rw [hjNat]; omega) (by rw [hjNat]; omega)
      have hevalBump := Rt.Rc.Gen.alloc_bump mem context bump limit L cls 0 hLok hLcls
        hheadLoad hbumpLoad hlimLoad hcarry hfitCond hready.bump_writable
        (fun j hj => (hbAcc j (by omega)).2)
      let next := bump + UInt64.ofNat (classBytes cls)
      let resMem := Rt.Rc.Gen.reserveBump mem context bump next L cls
      let mem' := publishFields resMem bump words (List.range ctor.arity)
      have hwPay : ∀ i < ctor.arity, ∀ j < 8,
          resMem.writable (fieldAddress bump i + UInt64.ofNat j) = true := by
        intro i hi j hj
        rw [fieldAddress_byte]
        simpa [resMem, Rt.Rc.Gen.reserveBump, X86.Memory.write] using (hbAcc (8 * (i + 1) + j) (by omega)).2
      have hstar := allocation_wrapper_success hpos hsmall htag hevalBump hwrap hproc henv hwPay
        caller callers hdest
      have ha0 := hready.toArrayAllocator
      have hbmNat : (bumpAddress context).toNat = context.toNat - 40 := by
        simpa [bumpAddress] using ha0.bump_toNat
      have hfr1 : MemFrame mem (mem.write .w64 (bumpAddress context) next)
          (fun y => AllocBytes context lists y ∨ CellBytes bump cls y) := by
        refine (MemFrame.write mem .w64 (bumpAddress context) next
          (by simp only [X86.Width.bytes]; rw [hbmNat]; omega)).mono ?_
        intro y hy; left; unfold Span at hy; rw [hbmNat] at hy; simp [X86.Width.bytes] at hy
        unfold AllocBytes; left; exact ⟨by omega, by omega⟩
      have hfr2 : MemFrame (mem.write .w64 (bumpAddress context) next) resMem
          (fun y => AllocBytes context lists y ∨ CellBytes bump cls y) := by
        refine (MemFrame.write _ .w64 bump _ (by simp only [X86.Width.bytes]; omega)).mono ?_
        intro y hy; right; unfold Span at hy; simp [X86.Width.bytes] at hy
        unfold CellBytes; exact ⟨by omega, by omega⟩
      have hfr3 : MemFrame resMem mem'
          (fun y => AllocBytes context lists y ∨ CellBytes bump cls y) :=
        (publishFields_memFrame (by omega) h8le).mono (fun _ hy => Or.inr hy)
      have hfrAll := hfr1.trans (hfr2.trans hfr3)
      have halBump : ArrayAllocator (mem.write .w64 (bumpAddress context) next)
          context base next limit lists :=
        (ha0.advance_bump hspace).2.1
      have hfrCell : MemFrame (mem.write .w64 (bumpAddress context) next) mem' (CellBytes bump cls) :=
        ((MemFrame.write _ .w64 bump _ (by simp only [X86.Width.bytes]; omega)).mono (fun y hy => by
          unfold Span at hy; simp [X86.Width.bytes] at hy; exact ⟨by omega, by omega⟩)).trans
          (publishFields_memFrame (by omega) h8le)
      have hAllocBump : Allocated base next lists bump (classBytes cls) :=
        ⟨hbounds.1, by rw [hnextNat]; omega, fun c a ha => Or.inl (hready.toArrayAllocator.free_in_arena c a ha).2.1⟩
      have hal' := arrayAllocator_frame_cell halBump hfrCell hAllocBump
      have hdrWord : WordAt resMem bump (dynamicHeader ctor.arity cls ctor.tag 1) :=
        wordAt_write64 (fun j hj => by simpa [X86.Memory.write] using (hbAcc j (by omega)).1)
      obtain ⟨hhdr, hcnt⟩ := unique_header_reads hsmall htag hdrWord
      have hbnz : bump ≠ 0 := fun hz => by
        rw [hz] at hbounds; simp only [UInt64.toNat_zero] at hbounds; unfold maxClass at hcb; omega
      have hresCell : ReservedCell resMem bump body := {
        fields_positive := by rw [hlen]; exact hpos
        fields_small := by rw [hlen]; exact hsmall
        tag := htag
        nobj := by rw [hlen]; exact hnobj
        nscalar := hnsc
        shared := by rw [hlen]; exact hshared
        nonzero := hbnz
        aligned := hready.bump_aligned
        fit := by rw [hlen]; show bump.toNat + classBytes cls < 2 ^ 63; omega
        readable := fun j hj => by rw [hlen] at hj; simpa [resMem, Rt.Rc.Gen.reserveBump, X86.Memory.write] using (hbAcc j hj).1
        writable := fun j hj => by rw [hlen] at hj; simpa [resMem, Rt.Rc.Gen.reserveBump, X86.Memory.write] using (hbAcc j hj).2
        header := by rw [hlen]; exact hhdr
        count := hcnt
      }
      have hliveCtor : Gen.LiveCell (placeAddr addresses H.size bump) mem' bump 1 body := by
        have hp := hresCell.publish (placeAddr addresses H.size bump) words (fun j v hj => by
          have hbv := hfieldsBnd v (List.mem_of_getElem? hj)
          have hval := hvals j v hj
          cases v with
          | lit l => cases l <;> exact hval
          | ctor0 _ | erased => exact hval
          | loc l => simpa [valueWord, placeAddr, Nat.ne_of_lt hbv] using hval)
        simpa only [mem', body, hlen] using hp
      have hstep : AllocStep bump lists cls bump next lists := Or.inr ⟨hlist, rfl, rfl, rfl⟩
      obtain ⟨slots', hkept, hready'⟩ := hready.install_fresh_cell_kept hHok hstep hcls1 hclsMax
        hal' (.ctor hneArr hclassOf.symm hliveCtor) hfrAll hfieldsLive hbalAlloc
      have hak := hready.allocStep_arrKindsPreserved hstep hfrAll hliveBack
      exact .inl ⟨bump, next, mem', slots', lists, cls, hstep, hfrAll, hkept, hready', hak, hstar⟩
    · have hfitFalse : Lir.Cond.holds .ule .w64 (bump + UInt64.ofNat (classBytes cls)) limit = false := by
        simp only [Lir.Cond.holds, truncate_w64, decide_eq_false_iff_not, UInt64.le_iff_toNat_le, hnextNat]
        omega
      have hshort := Rt.Rc.Gen.alloc_short mem context bump limit L cls 0 hLok hLcls
        hheadLoad hbumpLoad hlimLoad hcarry hfitFalse
      exact .inr (allocation_wrapper_failure hpos hsmall htag hshort hwrap hproc (caller :: callers))

/-- Execute a non-fieldless constructor allocation wrapper (`allocationWrapper`) on
`UnifiedAllocatorReady`, also preserving `ArrKindsPreserved` across all prior live cells `< H.size`. -/
theorem arr_alloc_ctor_wrapper_step
    {lp : Lir.Program} {wrapper procedure destination : Nat} {env : Lir.Env}
    {H : Heap} {addresses : AddressMap} {mem : X86.Memory} {external : Nat → Nat}
    {ctor : Fir.CtorInfo} {fields : List RVal} {words : Nat → Lir.Word}
    {context base bump limit : Lir.Word} {slots : List Slot} {lists : Nat → List Lir.Word}
    (hHok : HeapOk H)
    (hready : UnifiedAllocatorReady H addresses mem (fun k => external k + refsIn k fields)
      context base bump limit slots lists)
    (hpos : 0 < ctor.arity) (hsmall : ctor.arity ≤ Rt.maxFields) (htag : ctor.tag ≤ Rt.maxTag)
    (hneArr : ctor.key ≠ .arr) (hlen : fields.length = ctor.arity)
    (hnobj : ctor.nobj = ctor.arity) (hnsc : ctor.nscalar = 0)
    (hshared : ctor.fieldKinds = List.replicate ctor.arity .shared)
    (hwrap : lp.funcs[wrapper]? = some (allocationWrapper procedure ctor.arity))
    (hproc : lp.funcs[procedure]? = some (Rt.Rc.Gen.alloc (CellLayout.ofFields ctor.arity ctor.tag)))
    (henv : ∀ i < ctor.arity, env[i]? = some (words i))
    (hvals : ∀ j v, fields[j]? = some v → valueWord addresses v = some (words j))
    (caller : Lir.Frame) (callers : List Lir.Frame) (hdest : caller.dsts = [destination]) :
    (∃ address bump' mem' slots' lists',
      UnifiedAllocatorReady (H.alloc .rc { ctor, fields }).2 (placeAddr addresses H.size address)
        mem' (fun k => external k + refsIn k [(H.alloc .rc { ctor, fields }).1])
        context base bump' limit slots' lists' ∧
      ArrKindsPreserved H (H.alloc .rc { ctor, fields }).2 addresses (placeAddr addresses H.size address)
        mem mem' ∧
      Sem.Star (Lir.semStep lp)
        { mem, ctx := context, stack := { fn := wrapper, label := 0, pos := 0, env } :: caller :: callers } 1
        { mem := mem', ctx := context,
          stack := { caller with env := caller.env.insert destination address, dsts := [] } :: callers }) ∨
    Sem.Reaches (Lir.semStep lp)
      { mem, ctx := context, stack := { fn := wrapper, label := 0, pos := 0, env } :: caller :: callers }
      1 (.resource .heap) := by
  rcases arr_alloc_ctor_wrapper_step' hHok hready hpos hsmall htag hneArr hlen hnobj hnsc hshared
      hwrap hproc henv hvals caller callers hdest with
    ⟨address, bump', mem', slots', lists', _, _, _, _, hready', hak, hstar⟩ | hfail
  · exact .inl ⟨address, bump', mem', slots', lists', hready', hak, hstar⟩
  · exact .inr hfail

private theorem arr_alloc_takeArgs_noPriv {Γ Γ₁ : Ctx} {ρo : Own.Env} {priv : Nat → Prop}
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

private theorem takeArgs_avail {Γ Γ₁ : Ctx} :
    ∀ {args : List Fir.Arg}, Γ.takeArgs args = .ok Γ₁ →
      ∀ y, Fir.Arg.var y ∈ args → Γ.avail y = true
  | [], _, _, hm => nomatch hm
  | a :: as, ht, y, hm => by
    simp only [Own.Plain.Ctx.takeArgs] at ht
    cases hta : Γ.takeArg a with
    | error _ => rw [hta] at ht; cases ht
    | ok Γm =>
      rw [hta] at ht
      rcases List.mem_cons.mp hm with hEq | hm'
      · subst hEq
        rcases Own.Plain.Ctx.take_ok hta with ⟨hi', _⟩ | ⟨_, n, hn, _⟩
        · simp [Own.Plain.Ctx.avail_eq, hi']
        · simp [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.tokens_eq, hn]
      · exact (Own.Plain.Ctx.takeArg_weaker hta).avail (takeArgs_avail ht y hm')

private theorem args_valRepOk_of_flow {cert : Fir.Shape.ShapeCert} {rep : RepModel Own.RVal}
    {fs fs0 : Fir.Shape.FunShapes} {ρ : Own.Env} {tbl : Array Bool}
    (href : FsRefines fs fs0)
    (htbl : Fir.ShapeInfer.allBoxedTableOk cert tbl = true) :
    ∀ {as : List Fir.Arg} {σs : List Shape.Shape} {vs : List Own.RVal},
      Fir.Shape.ArgsOk fs as σs →
      Fir.ShapeInfer.argsFlowData tbl fs0 as σs = true →
      Own.evalArgs ρ as = some vs →
      (∀ a v, a ∈ as → Own.evalArg ρ a = some v → ValRepOk cert rep (Fir.Shape.argShape fs0 a) v) →
      ValsRepOk cert rep σs vs
  | [], [], [], .nil, _, _, _ => .nil
  | [], [], _ :: _, .nil, _, hev, _ => by simp [Own.evalArgs] at hev
  | a :: as, σ :: σs, vs, .cons ha hrest, hflow, hev, hrep => by
    simp only [Own.evalArgs] at hev
    cases hav : Own.evalArg ρ a with
    | none => simp [hav] at hev
    | some v0 =>
      cases hvas : Own.evalArgs ρ as with
      | none => simp [hav, hvas] at hev
      | some vs' =>
        simp only [hav, hvas, Option.some.injEq] at hev; subst hev
        simp only [Fir.ShapeInfer.argsFlowData, Bool.and_eq_true] at hflow
        have hle : (Fir.Shape.argShape fs a).le σ = true := by
          cases ha with | var h => exact h | nat h => exact h | str => rfl | erased h => exact h
        exact .cons
          (href.flowOkRep_sound_rep htbl (ShapeLeRep.of_le hle) hflow.1 (hrep a v0 List.mem_cons_self hav))
          (args_valRepOk_of_flow href htbl hrest hflow.2 hvas
            (fun b u hb hu => hrep b u (List.mem_cons_of_mem _ hb) hu))

private theorem args_allBoxed_of_flow_any {cert : Fir.Shape.ShapeCert} {rep : RepModel Own.RVal}
    {fs : Fir.Shape.FunShapes} {ρ : Own.Env} {tbl : Array Bool}
    (htbl : Fir.ShapeInfer.allBoxedTableOk cert tbl = true) :
    ∀ {as : List Fir.Arg} {vs : List Own.RVal},
      Fir.ShapeInfer.argsFlowData tbl fs as (List.replicate as.length .any) = true →
      Own.evalArgs ρ as = some vs →
      (∀ a v, a ∈ as → Own.evalArg ρ a = some v → ValRepOk cert rep (Fir.Shape.argShape fs a) v) →
      ∀ v ∈ vs, AllBoxed rep v
  | [], [], _, _, _, _, hm => nomatch hm
  | [], _ :: _, _, hev, _, _, _ => by simp [Own.evalArgs] at hev
  | a :: as, vs, hflow, hev, hrep, v, hv => by
    simp only [Own.evalArgs] at hev
    cases hav : Own.evalArg ρ a with
    | none => simp [hav] at hev
    | some v0 =>
      cases hvas : Own.evalArgs ρ as with
      | none => simp [hav, hvas] at hev
      | some vs' =>
        simp only [hav, hvas, Option.some.injEq] at hev; subst hev
        simp only [List.length_cons, List.replicate_succ, Fir.ShapeInfer.argsFlowData,
          Bool.and_eq_true] at hflow
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact valRepOk_allBoxed_of_flow htbl hflow.1 rfl (hrep a v List.mem_cons_self hav)
        · exact args_allBoxed_of_flow_any htbl hflow.2 hvas
            (fun b u hb hu => hrep b u (List.mem_cons_of_mem _ hb) hu) v hv'

section AllocStep
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {config : Rt.Config} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
  {main clock : Nat} {sourceJoins : List Fir.JEntry} {borrows : Own.Plain.BorrowSigs}
  {uniqs : Own.Plain.UniqSigs} {ll : ListLayout} {duns : Own.Plain.DunSigs}

/-- **`.bind x (.ctor ctor args) k`** with `0 < ctor.arity` on the certified RC array route
(via `CursorRaw.step_call` + `arr_alloc_ctor_wrapper_step`). -/
theorem arr_allocation_result
    (admission : ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll)
    {x : Fir.Var} {ctor : Fir.CtorInfo} {args : List Fir.Arg} (positive : 0 < ctor.arity)
    {k : Own.Plain.Code}
    (next : ArrPhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs ll (duns := duns)) :
    ArrPhysicalCode F P config pairs main clock sourceJoins (.bind x (.ctor ctor args) k)
      borrows bodies uniqs ll (duns := duns) := by
  intro H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns uniqVars live Γ Δ sourceEnv ownedEnv
    roots lex ownedJoins sourceFunction function source target memory context base bump limit
    regionBytes slots lists callers sourceLookup before heap
  show ArrResultAt _ _ _ _ _ _ _ _ _ _ _ _ _
    (Fir.eval F clock sourceEnv sourceJoins (.bind x (.ctor ctor args) (Own.Plain.eraseCode k)))
    F.ctors retUniq priv _ _ _ _ _
  have scopeFacts := before.scope
  simp only [Own.Plain.eraseCode, Own.Plain.scopeOk, Bool.and_eq_true, and_assoc] at scopeFacts
  obtain ⟨freshBool, rhsScope, bodyScope⟩ := scopeFacts
  have fresh : x ∉ live := by simpa using freshBool
  have argsArity : args.length = ctor.arity := by
    simp only [Own.Plain.rhsIn, Bool.and_eq_true, decide_eq_true_eq] at rhsScope
    exact rhsScope.1.1.1.1
  obtain ⟨Γ', hbind, typed⟩ := arr_checkCode_bind before.typed
  have hbindOrig : Own.Plain.bindStep Γ x (.ctor ctor args) borrows uniqs F.ctors = .ok Γ' := hbind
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
  obtain ⟨_, _, _, _, _, _, _, _, _, range, _⟩ := before.layout
  have supply := arrChecked_sup_of_lookup admission.scopedProgram admission.consuming range
    sourceLookup before.frame.lookup
  obtain ⟨actual, rest, hcons, hrem, pos⟩ := before.frame.cursor.next head
  obtain ⟨_, hflen, hall, _, hof, hneArr, htag, hnz, hns, hcase⟩ := arrConsume_alloc hcons
  have hflF : ctor.fieldless = false := by simp [Fir.CtorInfo.fieldless]; omega
  rcases hcase with ⟨hflT, _⟩ | ⟨_, _, hsmall, idx, hci, hshapeEq⟩
  · rw [hflF] at hflT; cases hflT
  subst hshapeEq
  have hliveArgs := arrConsumed_call_live before.frame.cursor head hcons before.frame.lookup
  have hreadySplit : UnifiedAllocatorReady H addresses memory
      (fun l => holdRoots external (owned₁ ++ slotVals) l + refsIn l fields)
      context base bump limit slots lists := by
    refine heap.ready.congr_external ?_
    funext l; have := refsAll l; simp only [holdRoots, refsIn_append] at this ⊢; omega
  obtain ⟨lamC, hlamC, hlamTag, hlamAr, hshared⟩ := ctorIndex_binding hof positive hci
  have hidxLt : idx < (layoutOf P).ctors.length := (List.getElem?_eq_some_iff.mp hlamC).1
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
  let lp := arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll
  have habi := arrRawTablesOf_alloc_abi F P pairs hidxLt
  have hfits : WantsFit ((arrRawTablesOf F P pairs).paramWidths ((layoutOf P).allocWrapper idx) 0) fields := by
    rw [habi.1]; exact WantsFit.of_tagged (fun _ h => nomatch h)
  have hinit := arr_state_eq (mem := memory) (context := context) (callers := callers) before.running
  rcases CursorRaw.step_call
      (source := { source with rest := .bind x (.fir (.call ((layoutOf P).allocWrapper idx) args)) :: rest })
      before.frame.lookup pos before.frame.words before.frame.raws supply rfl real
      frameArgs hfits memory context callers with
    ⟨lbl, ppos, dst, las, argWords, ρl₁, fnObj, blk, hppos, hpreStar, hfnObj, hblk, hstmt,
      hevalArgs, hslots, hkeep1, hresume⟩ | failure
  · have hrelWords : ListRel (fun v w => valueWord addresses v = some w) fields argWords :=
      SlotsRelW.to_tagged (by rw [habi.1]; intro _ h; cases h) hslots
    have hlenWords : argWords.length = ctor.arity := hrelWords.length_eq.symm.trans arity
    have hlenSpan := arr_source_stage_len P (arrPtrEqSource config F P borrows pairs)
    have hwrap : lp.funcs[(layoutOf P).allocWrapper idx]? =
        some (allocationWrapper ((layoutOf P).allocProc idx) ctor.arity) := by
      simpa [lp, arrSourceStage, hlamAr] using arrRaw_alloc_wrapper hlenSpan main idx hlamC ll
    have hproc : lp.funcs[(layoutOf P).allocProc idx]? =
        some (Rt.Rc.Gen.alloc (CellLayout.ofFields ctor.arity ctor.tag)) := by
      simpa [lp, arrSourceStage, hlamAr, hlamTag] using arrRaw_alloc_proc hlenSpan main idx hlamC ll
    obtain ⟨wEnv, hbindW, henvW⟩ := arr_bindParams_range ctor.arity argWords hlenWords
    have henterW : Lir.enter lp ((layoutOf P).allocWrapper idx) argWords =
        some { fn := (layoutOf P).allocWrapper idx, label := 0, pos := 0, env := wEnv } := by
      simp [Lir.enter, hwrap, allocationWrapper, hbindW]
    have hcall1 : Lir.step lp (Lir.atState memory context target.fn lbl ppos ρl₁ callers) =
        .next
          { mem := memory, ctx := context,
            stack := { fn := (layoutOf P).allocWrapper idx, label := 0, pos := 0, env := wEnv } ::
              { fn := target.fn, label := lbl, pos := ppos + 1, env := ρl₁, dsts := [dst] } :: callers }
          true :=
      Lir.step_call (mem := memory) (ctx := context) (rest := callers)
        hfnObj hblk hppos hstmt hevalArgs henterW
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
        { fn := target.fn, label := lbl, pos := ppos + 1, env := ρl₁, dsts := [dst] } callers rfl with
      ⟨address, bump', mem', slots', lists', hready', hak, hwrapStar⟩ | hfail
    · let allocated := H.alloc .rc { ctor, fields }
      obtain ⟨actualTail, actualHead, actualLayout⟩ := bind_layout before.layout allocated.1
      have tailEq : actualTail = tail := (List.cons.inj (actualHead.symm.trans bindingHead)).2
      subst actualTail
      have hparts := admission.arrLayoutParts
      obtain ⟨fs, href, hco0, henvFs⟩ := before.shape.codeOk
      have hcodeOk := hco0.of_nonCase (fun _ _ _ h => by simp [Own.Plain.eraseCode] at h)
      cases hcodeOk with | bind hrhsOk hkOk =>
      have hvalOkFs : Fir.Shape.ValOk (arrLayoutOf F).cert Fir.Shape.arrEnc
          (fs.var x) (.ctor ctor logical) :=
        Fir.Proof.Shape.rhsSound hparts.checked.wf henvFs hrhsOk
          (by rw [Fir.evalRhs_ctor, sourceArgs]; simp [Sem.Result.ofOption, logicalArity])
      have hvalOk : Fir.Shape.ValOk (arrLayoutOf F).cert Fir.Shape.arrEnc
          (((arrLayoutOf F).cert.fn source.fn).var x) (.ctor ctor logical) :=
        Fir.Proof.Shape.leSound Fir.Shape.arrEnc (arrLayoutOf F).cert _ _ _ (href.var_le x) hvalOkFs
      have hdenNew : Own.Proof.Den allocated.2 allocated.1 (.ctor ctor logical) :=
        Own.Proof.den_alloc .rc H ctor den
      have hxTagged : (arrLayoutOf F).varWidth source.fn x = none := by
        cases hvw : (arrLayoutOf F).varWidth source.fn x with
        | none => rfl
        | some sw =>
          exfalso
          obtain ⟨_, hlit, _⟩ := ValOk_of_den_natFit hdenNew hvalOk (hparts.varsOk sourceLookup hvw).2
          rw [Own.Proof.alloc_fst] at hlit; cases hlit
      have hfitRes : WantFit ((arrLayoutOf F).varWidth source.fn x) allocated.1 := by
        rw [hxTagged]; trivial
      have hslotRet : SlotValW (placeAddr addresses H.size address)
          ((arrRawTablesOf F P pairs).retWidth ((layoutOf P).allocWrapper idx)) allocated.1 address := by
        rw [habi.2]
        show valueWord (placeAddr addresses H.size address) (.loc H.size) = some address
        simp [valueWord, placeAddr]
      have hW1 : FusedWords (placeAddr addresses H.size address)
          (OmitW ((arrLayoutOf F).varWidth source.fn) (Rt.Proof.Fused (arrTablesOf P pairs) function))
          (funcFirst bodies source.fn sourceFunction) source.env ρl₁ :=
        (before.frame.words.agree fun hy _ => hkeep1 _ (before.frame.words.dom hy)).placeFresh
          before.frame.bounded address
      have hR1 : RawWordsW ((arrLayoutOf F).varWidth source.fn) source.env ρl₁ :=
        before.frame.raws.agree fun hy _ => hkeep1 _ (before.frame.words.dom hy)
      rcases hresume (addresses' := placeAddr addresses H.size address) (mem' := mem') (callers' := callers)
          hslotRet hfitRes hW1 hR1 with
        ⟨after, afterRun, hpostStar, hcurAfter, hWafter, hRafter⟩ | hfailPost
      · have hbound' : Own.Plain.EnvBounded allocated.2.size (source.env.insert x allocated.1) := by
          intro y v hy
          rw [Src.NatMap.get?_insert] at hy
          split at hy
          · cases hy; show H.size < allocated.2.size; rw [Own.Proof.alloc_size]; omega
          · exact (before.frame.bounded y v hy).mono (by rw [Own.Proof.alloc_size]; omega)
        have hframe' : ArrFrameState F P pairs lp (placeAddr addresses H.size address) allocated.2.size
            (funcFirst bodies source.fn sourceFunction) function
            { source with rest := tail, env := source.env.insert x allocated.1 } after
            (arrUniqSetsOf F bodies borrows uniqs) :=
          ⟨before.frame.lookup, ⟨rest, hrem, hcurAfter⟩, hWafter, hRafter, hbound',
            before.frame.compatible.bind x trivial⟩
        have hfused' := arrConsumed_call_done before.frame.lookup before.frame.cursor head hcons
          (source.env.insert x allocated.1)
        have hreach := Own.Plain.ReachablePreserved.alloc H external { ctor, fields }
        have hle : ∀ l, refsIn l owned₁ ≤ refsIn l roots := fun l => by
          have := refs l; rw [refsIn_append] at this; omega
        have pre₁ := before.owned.pre.weaker weaker inv₁.roots hle
        have hpriv_vs := arr_alloc_takeArgs_noPriv before.owned.privNoVar ownArgs taken
        have hloc_vs : ∀ l, pre₁.localPriv l → refsIn l fields = 0 :=
          Own.Plain.taken_avoids_localPriv before.owned weaker inv₁.roots refs hpriv_vs
        have hprivLoc : Own.Plain.PrivPreserved H allocated.2 pre₁.localPriv :=
          Own.Plain.PrivPreserved.alloc pre₁.localPriv_closed hloc_vs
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
        have huniqNew : Own.Plain.UniqVal F.ctors allocated.2 external ((allocated.1 :: owned₁) ++ slotVals)
            allocated.1 (!Own.Plain.mapHasEnsureUnique bodies) := by
          rw [Own.Proof.alloc_fst]
          exact ⟨{ ctor, fields }, hcell', by omega, hedge', by simp [refsIn, hown0]⟩
        have hnoPrivNew : ∀ l, pre₂.localPriv l → allocated.1 ≠ .loc l := fun l hl hEq => by
          rw [Own.Proof.alloc_fst] at hEq; cases hEq
          have := (pre₁.localPriv_closed.1 _ (pre₁.localPrivK_of_privPreserved pre₂ hprivLoc hl)); omega
        have state : Own.Plain.OwnedState (Own.Plain.signatures F) allocated.2 external (live ++ [x])
            ((Γ₁.addUniqOwn x).markDun x (Γ.allDun args)) (sourceEnv.insert x (.ctor ctor logical))
            (ownedEnv.insert x allocated.1) (allocated.1 :: owned₁) lex Δ sourceJoins ownedJoins
            borrows uniqs retUniq F.ctors F.known priv rslots slotVals
            jUniqs (!Own.Plain.mapHasEnsureUnique bodies) duns retDun jDuns :=
          (pre₂.bindUniqOwned fresh hdenNew hbal' huniqNew hnoPrivNew).markDun (fun hd =>
            ⟨by simp [Own.Plain.Ctx.isUniq_addUniqOwn], _, Src.NatMap.get?_insert_self ..,
              Own.Plain.DunVal.of_alloc_fields hbal' huniqNew
                (before.owned.pre.allDun_fields ownArgs hd)⟩)
        -- Build `ValRepOk` for the freshly allocated constructor cell
        have hlb := LiveBack.of_alloc H .rc { ctor, fields }
        have hliveFwd : ∀ l' r0 m b, l' < H.size → H.cell? l' = some (.live r0 m b) →
            ∃ r, allocated.2.cell? l' = some (.live r m b) := fun l' r0 m b hl' hc0 =>
          ⟨r0, by rw [(Own.Proof.Ext.alloc .rc H { ctor, fields }).2 l' hl']; exact hc0⟩
        have hargRep' : ∀ a v, a ∈ args → Own.evalArg ownedEnv a = some v →
            ValRepOk (arrLayoutOf F).cert
              (arrRepModel allocated.2 (placeAddr addresses H.size address) mem')
              (Fir.Shape.argShape ((arrLayoutOf F).cert.fn source.fn) a) v := fun a v ha hv => by
          have h0 := arrShape_arg_valRepOk before.shape hv (fun y hy => by
            subst hy; exact takeArgs_avail taken y ha)
          have hbv : Own.Plain.Bounded H.size v := by
            cases a with
            | var y => exact before.lexical.2.2.2.1 y v hv
            | lit _ | erased => cases hv; trivial
          exact ValRepOk_preserve_live heap.ready heap.ordered hak hliveFwd hlb.2 h0 hbv
        have hnoArrNew : (arrRepModel allocated.2 (placeAddr addresses H.size address) mem').asArr
            allocated.1 = none := by
          have hne : ctor ≠ Fir.arrInfo fields.length := fun heq => hneArr (by rw [heq]; rfl)
          simp [allocated, Own.Proof.alloc_fst, arrRepModel, hcell', hne]
        have hctorNew : (arrRepModel allocated.2 (placeAddr addresses H.size address) mem').asCtor
            allocated.1 = some (ctor.key, fields) := by
          have hne : ctor ≠ Fir.arrInfo fields.length := fun heq => hneArr (by rw [heq]; rfl)
          simp [allocated, Own.Proof.alloc_fst, arrRepModel, hcell', hne]
        have hflows := before.shape.codeFlows
        simp only [Own.Plain.eraseCode, Fir.ShapeInfer.codeFlowsData, Fir.ShapeInfer.rhsFlowsData,
          Bool.and_eq_true] at hflows
        have hresRep : ValRepOk (arrLayoutOf F).cert
            (arrRepModel allocated.2 (placeAddr addresses H.size address) mem')
            (((arrLayoutOf F).cert.fn source.fn).var x) allocated.1 := by
          -- Case split on the target shape `((arrLayoutOf F).cert.fn source.fn).var x`
          have hflRhs := hflows.1
          -- Extract what `RhsOk` tells us about `.ctor ctor args`
          have hctorShape : ∀ {r τ},
              Fir.Shape.RhsOk F (arrLayoutOf F).cert fs r τ →
              r = .ctor ctor args →
              τ = .any ∨
              (∃ d D fl, τ = .data d ∧ (arrLayoutOf F).cert.data? d = some D ∧
                (ctor.key, fl) ∈ D.ctors ∧
                Fir.Shape.ArgsOk fs args fl) ∨
              (∃ σ₁ σ₂, τ = .fn σ₁ σ₂) := by
            intro r τ hr hEq
            induction hr with
            | ctorData hD hmem hargs => cases hEq; exact .inr (.inl ⟨_, _, _, rfl, hD, hmem, hargs⟩)
            | ctorEnum _ _ => cases hEq; simp at argsArity; omega
            | ctorFn _ => cases hEq; exact .inr (.inr ⟨_, _, rfl⟩)
            | ctorAny => cases hEq; exact .inl rfl
            | @weaken _ _ τ' _ hle ih =>
              rcases ih hEq with rfl | ⟨d, D, fl, rfl, hD, hmem, hargs⟩ | ⟨σ₁, σ₂, rfl⟩
              · cases τ' <;> simp [Shape.Shape.le] at hle; exact .inl rfl
              · cases τ' with
                | any => exact .inl rfl
                | data d' =>
                  have : d = d' := by simpa [Shape.Shape.le] using hle
                  subst this; exact .inr (.inl ⟨d, D, fl, rfl, hD, hmem, hargs⟩)
                | _ => simp [Shape.Shape.le] at hle
              · cases τ' with
                | any => exact .inl rfl
                | fn a b => exact .inr (.inr ⟨a, b, rfl⟩)
                | _ => simp [Shape.Shape.le] at hle
            | _ => cases hEq
          rcases hctorShape hrhsOk rfl with hAny | ⟨d, D, fl, hData, hD, hmem, hargsOk⟩ | ⟨σ₁, σ₂, hFn⟩
          · have hAny0 : ((arrLayoutOf F).cert.fn source.fn).var x = .any :=
              (href.var_eq_of_not_natLt x (fun _ h => by rw [hAny] at h; cases h)).symm.trans hAny
            rw [hAny0] at hflRhs ⊢
            exact .any (.ctor hnoArrNew hctorNew
              (args_allBoxed_of_flow_any hparts.allBoxedOk hflRhs ownArgs hargRep'))
          · have hData0 : ((arrLayoutOf F).cert.fn source.fn).var x = .data d :=
              (href.var_eq_of_not_natLt x (fun _ h => by rw [hData] at h; cases h)).symm.trans hData
            rw [hData0] at hflRhs ⊢
            have hcf : Fir.Shape.ctorFields D ctor.key = some fl := by
              unfold Fir.Shape.ctorFields
              cases hf : D.ctors.find? (·.1 == ctor.key) with
              | none =>
                exfalso
                have hnone := List.find?_eq_none.mp hf (ctor.key, fl) hmem
                simp at hnone
              | some pair =>
                have hm2 := List.mem_of_find?_eq_some hf
                have hk2 : pair.1 = ctor.key := beq_iff_eq.mp (List.find?_some (p := fun (x : Key.CtorKey × List Shape.Shape) => x.1 == ctor.key) hf)
                have heqFl : pair.2 = fl := hparts.checked.wf d D hD ctor.key pair.2 fl (hk2 ▸ hm2) hmem
                simp [heqFl]
            simp only [hD, Option.bind_some, hcf] at hflRhs
            exact .data hD hmem hnoArrNew hctorNew
              (args_valRepOk_of_flow href hparts.allBoxedOk hargsOk hflRhs ownArgs hargRep')
          · have hFn0 : ((arrLayoutOf F).cert.fn source.fn).var x = .fn σ₁ σ₂ :=
              (href.var_eq_of_not_natLt x (fun _ h => by rw [hFn] at h; cases h)).symm.trans hFn
            rw [hFn0] at hflRhs ⊢
            exact .fn (.ctor hnoArrNew hctorNew
              (args_allBoxed_of_flow_any hparts.allBoxedOk hflRhs ownArgs hargRep'))
        have havailSub : ∀ z, z ≠ x → (Γ₁.addUniqOwn x).avail z = true → Γ.avail z = true :=
          fun z hne hz => weaker.avail (ctx_addUniqOwn_avail_ne hne hz)
        have hshape' : ArrShapeState F allocated.2 (placeAddr addresses H.size address) mem'
            source.fn ((Γ₁.addUniqOwn x).markDun x (Γ.allDun args)) (sourceEnv.insert x (.ctor ctor logical))
            (ownedEnv.insert x allocated.1) sourceJoins ownedJoins k :=
          arrShape_bind_update before.shape heap.ready heap.ordered hak hlb before.lexical.2.2.2.1
            ⟨fs, href, .inl hkOk, Fir.Proof.Shape.envOk_insert henvFs hvalOkFs⟩
            hvalOk hresRep havailSub (fun z v hne ha hz => by
              obtain ⟨v', w', hv', _, hdw⟩ := state.den z ha
              rw [Src.NatMap.get?_insert_ne _ _ hne] at hv'
              have : v' = v := Option.some.inj (hv'.symm.trans hz); subst this
              exact ⟨w', hdw⟩)
        have hfieldsOk : ∀ v ∈ fields, ArrValueCtorOk (arrTablesOf P pairs) v :=
          before.frame.compatible.args hliveArgs frameArgs
        have hnotNat : Rt.Lower.isNatKey (arrTablesOf P pairs) ctor.key = false := by
          simp [Rt.Lower.isNatKey, arrTablesOf_known, beq_false_of_ne hnz, beq_false_of_ne hns]
        have hbodyOk : ArrBodyCtorOk (arrTablesOf P pairs) { ctor, fields } :=
          ⟨Or.inl ⟨⟨hof, hnotNat, htag⟩, hflF⟩, hfieldsOk⟩
        have hready'' : UnifiedAllocatorReady allocated.2 (placeAddr addresses H.size address)
            mem' (holdRoots external ((allocated.1 :: owned₁) ++ slotVals))
            context base bump' limit slots' lists' := by
          refine hready'.congr_external ?_
          funext l; dsimp only [allocated]; simp only [holdRoots, List.cons_append, refsIn_append, refsIn]; omega
        have hbodyOrd : Own.Rc.BodyOk H.size { ctor, fields } :=
          ⟨arity, positive, fun loc hmem => arr_evalArgs_bounded before.frame.bounded frameArgs (.loc loc) hmem⟩
        have heap' : ArrHeapState P pairs allocated.2 (placeAddr addresses H.size address) mem'
            external ((allocated.1 :: owned₁) ++ slotVals) context base bump' limit regionBytes
            slots' lists' :=
          ⟨hready'', Own.Rc.heapOk_alloc heap.ordered hbodyOrd,
            heap.compatible.alloc hbodyOk, heap.extent⟩
        have huok' : ArrayUniq.UOk ((Γ₁.addUniqOwn x).markDun x (Γ.allDun args))
            (ArrayUniq.stepUniqBind uniqVars x (.ctor ctor args) uniqs F.ctors) :=
          before.uok.bindStep hbindOrig (fun y hu hi => (before.owned.uniqOk y hu).1 hi)
        have activation : ArrActivation F P pairs lp allocated.2 (placeAddr addresses H.size address)
            mem' external (live ++ [x]) ((Γ₁.addUniqOwn x).markDun x (Γ.allDun args)) Δ
            (sourceEnv.insert x (.ctor ctor logical)) (ownedEnv.insert x allocated.1)
            (allocated.1 :: owned₁) lex sourceJoins ownedJoins k
            (funcFirst bodies source.fn sourceFunction) function
            { source with rest := tail, env := source.env.insert x allocated.1 } after
            borrows uniqs retUniq priv rslots slotVals jUniqs (arrUniqSetsOf F bodies borrows uniqs)
            (ArrayUniq.stepUniqBind uniqVars x (.ctor ctor args) uniqs F.ctors)
            (!Own.Plain.mapHasEnsureUnique bodies) duns retDun jDuns :=
          ⟨state, typed, actualLayout, hframe', hshape', bodyScope, afterRun, hfused',
            fun hno => (code_hasToList_bind (before.noToList hno)).2, before.joinsNoToList,
            huok', before.uniqSetsOk.2, before.joinsUniqOk, before.uniqDecsOk.bind, before.joinsDecsOk,
            before.projNotIn.of_bindStep (projOf_none_of_fresh before.owned fresh).1
              hbindOrig,
            before.slotsNonArr.of_liveBack_owned before.owned hlb (fun s hs => by
              rw [rset_bindStep hbindOrig] at hs; exact hs)⟩
        have htrace : Sem.Star (Lir.semStep lp)
            { mem := memory, ctx := context, stack := target :: callers } (0 + (1 + 1) + 0)
            { mem := mem', ctx := context, stack := after :: callers } := by
          rw [hinit, arr_state_eq (mem := mem') (context := context) (callers := callers) afterRun]
          have hmid := (Sem.Star.single (Lir.semStep_next.mpr hcall1)).trans hwrapStar
          exact (hpreStar.trans hmid).trans hpostStar
        have hhist : HeapHistory H.size addresses allocated.2.size (placeAddr addresses H.size address) :=
          ⟨by rw [Own.Proof.alloc_size]; omega, fun l hl => by simp [placeAddr, Nat.ne_of_lt hl]⟩
        exact ArrResultAt.prefix htrace hreach (hprivLoc.mono (fun _ h => Or.inl h)) hhist hlb
          ⟨mem', rfl, hak⟩ (by omega)
          (next allocated.2 (placeAddr addresses H.size address) external retUniq priv rslots slotVals
            jUniqs retDun jDuns (ArrayUniq.stepUniqBind uniqVars x (.ctor ctor args) uniqs F.ctors)
            (live ++ [x]) ((Γ₁.addUniqOwn x).markDun x (Γ.allDun args)) Δ (sourceEnv.insert x (.ctor ctor logical))
            (ownedEnv.insert x allocated.1) (allocated.1 :: owned₁) lex ownedJoins sourceFunction
            function { source with rest := tail, env := source.env.insert x allocated.1 } after
            mem' context base bump' limit regionBytes slots' lists' callers sourceLookup
            activation heap')
      · refine ArrResultAt.of_fails ?_
        rw [hinit]
        have hmid := (Sem.Star.single (Lir.semStep_next.mpr hcall1)).trans hwrapStar
        exact fails_prefix (hpreStar.trans hmid) hfailPost
    · exact ArrResultAt.of_fails (by
        rw [hinit]
        exact reaches_resource_fails
          (Sem.Reaches.star (hpreStar.trans (Sem.Star.single (Lir.semStep_next.mpr hcall1))) hfail))
  · exact ArrResultAt.of_fails (by rw [hinit]; exact failure)

end AllocStep

/-! ## Section 5: Projection (`.proj y key i`) via `CursorRaw.step_proj` -/

private theorem arr_proj_asCtor_field_immUniq {ctors : List Lam.CtorInfo} {H : Own.Heap nc} {K : Lam.Known}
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

theorem valsRepOk_get {cert : Fir.Shape.ShapeCert} {rep : RepModel Own.RVal} :
    ∀ {fl : List Shape.Shape} {fs : List Own.RVal},
      ValsRepOk cert rep fl fs →
      ∀ {i : Nat} {σ : Shape.Shape} {v : Own.RVal},
        fl[i]? = some σ → fs[i]? = some v → ValRepOk cert rep σ v
  | [], _, .nil, _, _, _, hσ, _ => by simp at hσ
  | _ :: _, _ :: _, .cons h1 hrest, 0, _, _, hσ, hv => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hσ hv
    subst hσ; subst hv; exact h1
  | _ :: _, _ :: _, .cons _ hrest, i + 1, _, _, hσ, hv =>
    valsRepOk_get hrest hσ hv

section ProjStep
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {config : Rt.Config} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
  {main clock : Nat} {sourceJoins : List Fir.JEntry} {borrows : Own.Plain.BorrowSigs}
  {uniqs : Own.Plain.UniqSigs} {ll : ListLayout} {duns : Own.Plain.DunSigs}

/-- **`.bind x (.proj y key i) k`** on the certified RC array route (via `CursorRaw.step_proj`). -/
theorem arr_projection_result
    (admission : ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll)
    {x : Fir.Var} (y : Fir.Var) (key : Key.CtorKey) (i : Nat) {k : Own.Plain.Code}
    (next : ArrPhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs ll (duns := duns)) :
    ArrPhysicalCode F P config pairs main clock sourceJoins (.bind x (.proj y key i) k)
      borrows bodies uniqs ll (duns := duns) := by
  intro H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns uniqVars live Γ Δ sourceEnv ownedEnv
    roots lex ownedJoins sourceFunction function source target memory context base bump limit
    regionBytes slots lists callers sourceLookup before heap
  show ArrResultAt _ _ _ _ _ _ _ _ _ _ _ _ _
    (Fir.eval F clock sourceEnv sourceJoins (.bind x (.proj y key i) (Own.Plain.eraseCode k)))
    F.ctors retUniq priv _ _ _ _ _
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
    obtain ⟨Γ', hbind, typed⟩ := arr_checkCode_bind before.typed
    have hbindOrig : Own.Plain.bindStep Γ x (.proj y key i) borrows uniqs F.ctors = .ok Γ' := hbind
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
        have htables := generate_tables (checkProgram_parts (checkScopedProgram_parts admission.scopedProgram).1).2
        have hknownEq : P.base.known = F.known := congrArg Own.Tables.known htables
        have hctorsEq : P.base.ctors = F.ctors := congrArg Own.Tables.ctors htables
        obtain ⟨tail, head, continuation⟩ := before.layout.bind_continuation
        have real := checked_bind_real admission.scopedProgram before.layout sourceLookup (by rfl) (by rfl)
        obtain ⟨_, _, _, _, _, _, _, _, _, range, _⟩ := before.layout
        have supply := arrChecked_sup_of_lookup admission.scopedProgram admission.consuming range
          sourceLookup before.frame.lookup
        have hxlive : x ∈ live ++ [x] := List.mem_append_right _ (List.mem_singleton_self _)
        have hylive' : y ∈ live ++ [x] := List.mem_append_left _ hyLive
        have hvy' : (ownedEnv.insert x value).get? y = some vy := by
          rw [Src.NatMap.get?_insert_ne _ _ hyx]; exact hvy
        have hvx' : (ownedEnv.insert x value).get? x = some value := Src.NatMap.get?_insert_self ..
        let Γnext : Ctx :=
          (if Γ.isImm y then Γ.setImmUniq x else if Γ.isPbrw y then Γ.setPbrw x else Γ.setBorrow x).setProj x y key' i
        have state : Own.Plain.OwnedState (Own.Plain.signatures F) H external (live ++ [x]) Γnext
            (sourceEnv.insert x logical) (ownedEnv.insert x value) roots lex Δ sourceJoins ownedJoins
            borrows uniqs retUniq F.ctors F.known priv rslots slotVals
            jUniqs (!Own.Plain.mapHasEnsureUnique bodies) duns retDun jDuns := by
          dsimp only [Γnext]
          cases immediateY : Γ.isImm y with
          | true =>
            simp only [↓reduceIte]
            obtain ⟨parent, parentLookup, parentImmediate⟩ := before.owned.immOk y immediateY
            have : parent = vy := Option.some.inj (parentLookup.symm.trans hvy); subst this
            have hprojIU : Own.Plain.ImmUniq F.ctors value (!Own.Plain.mapHasEnsureUnique bodies) :=
              have h0 := arr_proj_asCtor_field_immUniq (ctors := F.ctors) parentImmediate hview hm
              ⟨h0.1, by cases value <;> first | trivial | exact fun _ => h0.2 rfl⟩
            exact (before.owned.pre.bindImmUniq fresh den hprojIU before.owned.counts).setProj
              hxlive hylive' hvy' hview hget hvx'
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases pbrwY : Γ.isPbrw y with
            | true =>
              simp only [↓reduceIte]
              obtain ⟨parent, parentLookup, hreach⟩ := before.owned.pbrwOk y pbrwY
              have : parent = vy := Option.some.inj (parentLookup.symm.trans hvy); subst this
              exact (before.owned.pre.bindPbrw fresh den (hreach.asCtor_field hview hm)
                before.owned.counts (Own.Plain.asCtor_field_noPriv before.owned.privClosed hview hm
                  (fun l hl h => before.owned.privNoVar l hl y available (h ▸ hvy)))).setProj
                hxlive hylive' hvy' hview hget hvx'
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact (before.owned.pre.bindBorrow fresh den (Own.Plain.BorrowVal.asCtor_field hview hm)
                (Own.Plain.asCtor_field_noPriv before.owned.privClosed hview hm
                  (fun l hl h => before.owned.privNoVar l hl y available (h ▸ hvy)))
                before.owned.counts).setProj hxlive hylive' hvy' hview hget hvx'
        -- Prove `hfitRes`, `hvalOk`, `hresRep`, and the two-branch `hproj` for `CursorRaw.step_proj`!
        have hparts := admission.arrLayoutParts
        obtain ⟨fs, href, hco0, henvFs⟩ := before.shape.codeOk
        have hcodeOk := hco0.of_nonCase (fun _ _ _ h => by simp [Own.Plain.eraseCode] at h)
        cases hcodeOk with | bind hrhsOk hkOk =>
        have hvalOkFs : Fir.Shape.ValOk (arrLayoutOf F).cert Fir.Shape.arrEnc
            (fs.var x) logical :=
          Fir.Proof.Shape.rhsSound hparts.checked.wf henvFs hrhsOk evaluation
        have hvalOk : Fir.Shape.ValOk (arrLayoutOf F).cert Fir.Shape.arrEnc
            (((arrLayoutOf F).cert.fn source.fn).var x) logical :=
          Fir.Proof.Shape.leSound Fir.Shape.arrEnc (arrLayoutOf F).cert _ _ _ (href.var_le x) hvalOkFs
        have hfitRes := arrShape_wantFit_var hparts sourceLookup den hvalOk
        have hcons : ArrayNative.consume P (layoutOf P) (arrLayoutOf F) source.fn
            (.bind x (.proj y key' i)) (arrUniqSetsOf F bodies borrows uniqs) =
            .ok (.bind x (.proj y key' i)) :=
          arrConsume_proj P (layoutOf P) (arrLayoutOf F) source.fn x y i key'
            (arrUniqSetsOf F bodies borrows uniqs)
        obtain ⟨actual, rest, hcons', hrem, pos⟩ := before.frame.cursor.next head
        simp only [Own.immRhs] at hcons'
        rw [hcons] at hcons'; cases hcons'
        have hyNotFused : ¬ Rt.Proof.Fused (arrTablesOf P pairs) function y := by
          obtain ⟨fd', blk', _, _, _, _, _, _, hfd', hblk', _, _, _, _, _, _, _, _, _, ⟨pre, hbody⟩, _, _, _⟩ := pos
          rw [before.frame.lookup] at hfd'; cases hfd'
          exact Rt.Proof.instr_live hblk' hbody y (by simp [Cfg.Check.rhsVars])
        have hvySrc : source.env.get? y = some vy := before.lexical.1 y vy hvy
        -- Build `hproj`, `hvalCtor`, `hvalBnd`, and `hresRep`
        have hprojAndProps :
            (((arrRawTablesOf F P pairs).base.known.natSucc = some key' ∧ i = 0 ∧
                ∃ n, source.env.get? y = some (.lit (.nat (n + 1))) ∧ value = .lit (.nat n)) ∨
              ((arrRawTablesOf F P pairs).base.known.natSucc ≠ some key' ∧
                ∃ addr fieldW, target.env[y]? = some addr ∧
                  Lir.loadWord memory .w64 .zero (addr + UInt64.ofNat (8 + 8 * i)) = some fieldW ∧
                  valueWord addresses value = some fieldW)) ∧
            ArrValueCtorOk (arrTablesOf P pairs) value ∧
            Own.Plain.Bounded H.size value ∧
            RawW.ValRepOk (arrLayoutOf F).cert (arrRepModel H addresses memory)
              (((arrLayoutOf F).cert.fn source.fn).var x) value := by
          by_cases hns : F.known.natSucc = some key'
          · have hvyNat : ∃ n, vy = .lit (.nat (n + 1)) ∧ value = .lit (.nat n) ∧ i = 0 := by
              cases vy with
              | lit l =>
                cases l with
                | nat n =>
                  cases n with
                  | zero =>
                    simp only [Own.RVal.asCtor, Option.map_eq_some_iff, Prod.mk.injEq] at hview
                    obtain ⟨_, -, -, rfl⟩ := hview; simp at hget
                  | succ n =>
                    simp only [Own.RVal.asCtor, Option.map_eq_some_iff, Prod.mk.injEq] at hview
                    obtain ⟨_, -, -, rfl⟩ := hview
                    cases i with
                    | zero =>
                      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
                      exact ⟨n, rfl, hget.symm, rfl⟩
                    | succ j => simp at hget
                | str _ => simp [Own.RVal.asCtor] at hview
              | ctor0 _ =>
                simp only [Own.RVal.asCtor, Option.some.injEq, Prod.mk.injEq] at hview
                obtain ⟨-, rfl⟩ := hview; simp at hget
              | erased => simp [Own.RVal.asCtor] at hview
              | loc ℓ =>
                simp only [Own.RVal.asCtor] at hview
                cases hcl : H.cell? ℓ with
                | none => simp [hcl] at hview
                | some c =>
                  cases c with
                  | dead => simp [hcl] at hview
                  | live rc m bd =>
                    simp only [hcl, Option.some.injEq, Prod.mk.injEq] at hview
                    obtain ⟨rfl, _⟩ := hview
                    rcases (heap.compatible ℓ rc m bd hcl).1 with ⟨hcok, _⟩ | ⟨harrBd, _⟩ | ⟨nb, hnatBd, _⟩
                    · have hnn := hcok.notNat
                      simp [Rt.Lower.isNatKey, arrTablesOf_known, hknownEq, hns] at hnn
                    · rw [harrBd] at hns
                      exact absurd ((congrArg Lam.Known.natSucc hknownEq).trans hns) admission.noArrNatSucc
                    · rw [hnatBd] at hns
                      exact absurd ((congrArg Lam.Known.natSucc hknownEq).trans hns) admission.noArrNatSucc
            obtain ⟨n, rfl, rfl, rfl⟩ := hvyNat
            have hlogNat : logical = .lit (.nat n) :=
              (by simpa [Own.Proof.Den, Own.Heap.value?, Own.toFir] using den : Fir.Val.lit (.nat n) = logical).symm
            subst hlogNat
            refine ⟨.inl ⟨by rw [arrRawTablesOf_base, arrTablesOf_known, hknownEq]; exact hns, rfl,
              n, hvySrc, rfl⟩, trivial, trivial, valRepOk_of_lit_valOk hvalOk⟩
          · -- Dynamic heap constructor cell projection (`vy = .loc ℓ`, `bd.ctor.key = key' ≠ .arr`)
            have hyTagged : (arrLayoutOf F).varWidth source.fn y = none := by
              cases hvw : (arrLayoutOf F).varWidth source.fn y with
              | none => rfl
              | some sw =>
                exfalso
                obtain ⟨n, rfl, _⟩ := ValOk_of_den_natFit hdy (before.shape.envOk y wy hwy)
                  (hparts.varsOk sourceLookup hvw).2
                cases n with
                | zero =>
                  simp only [Own.RVal.asCtor, Option.map_eq_some_iff, Prod.mk.injEq] at hview
                  obtain ⟨_, -, -, rfl⟩ := hview; simp at hget
                | succ n =>
                  simp only [Own.RVal.asCtor, Option.map_eq_some_iff, Prod.mk.injEq] at hview
                  obtain ⟨_, hns', rfl, _⟩ := hview
                  exact hns hns'
            have hyNotOm : ¬ OmitW ((arrLayoutOf F).varWidth source.fn)
                (Rt.Proof.Fused (arrTablesOf P pairs) function) y := by
              rintro (hf | hr)
              · exact hyNotFused hf
              · simp [hyTagged] at hr
            obtain ⟨wyW, hvwY, hρy⟩ := before.frame.words.word hvySrc hyNotOm
            have hkeyNeArr : key' ≠ .arr := by
              intro heq; subst heq
              -- Wait: `Lower.proj` checks `ofKey T.ctors .arr`, which is `none` by `admission.noArrCtor`;
              -- extract `vy = .loc ℓ` first and check `LowerRaw.instrRaw`!
              obtain ⟨fd', blk', _, _, _, _, state', _, hfd', hblk', _, _, _, _, hlow', _, _, _, _, ⟨pre', hbody'⟩, _, _, _⟩ := pos
              rw [before.frame.lookup] at hfd'; cases hfd'
              have hnotFusedLast : (fusable (arrRawTablesOf F P pairs).base (useCounts function) blk').isSome = true → rest ≠ [] := by
                intro hfs hempty; subst hempty
                obtain ⟨⟨_, _, _, _⟩, hf'⟩ := Option.isSome_iff_exists.1 hfs
                obtain ⟨_, _, _, _, himp, _⟩ := fused_last hf' hbody'
                simp only [Cfg.Instr.bind.injEq] at himp; cases himp.2
              obtain ⟨_, _, hinst, _⟩ := restRaw_cons hlow' hnotFusedLast
              dsimp only [LowerRaw.instrRaw] at hinst
              have hnotRawSucc : ((arrRawTablesOf F P pairs).base.known.natSucc == some Key.CtorKey.arr &&
                  ((arrRawTablesOf F P pairs).varWidth source.fn y).isSome) = false := by
                have hno : (arrRawTablesOf F P pairs).base.known.natSucc ≠ some Key.CtorKey.arr := by
                  rw [arrRawTablesOf_base, arrTablesOf_known]; exact admission.noArrNatSucc
                cases hb : (arrRawTablesOf F P pairs).base.known.natSucc == some Key.CtorKey.arr with
                | false => rfl
                | true => exact absurd (beq_iff_eq.mp hb) hno
              rw [hnotRawSucc] at hinst
              simp only [Bool.false_eq_true, ↓reduceIte] at hinst
              have hprojOk : ∃ rDst stA stB, (Rt.Lower.proj source.fn (arrTablesOf P pairs)
                  rDst y .arr i).run stA = .ok ((), stB) := by
                split at hinst
                · obtain ⟨r, stA, hrA, h1⟩ := run_bind hinst
                  obtain ⟨⟨⟩, stB, hpB, _⟩ := run_bind h1
                  rw [arrRawTablesOf_base] at hpB
                  exact ⟨r, stA, stB, hpB⟩
                · obtain ⟨⟨⟩, stB, hpB, _⟩ := run_bind hinst
                  rw [arrRawTablesOf_base] at hpB
                  exact ⟨x, state', stB, hpB⟩
              obtain ⟨_, _, _, hpRun⟩ := hprojOk
              rcases Rt.Proof.proj_run hpRun with ⟨hs', _, _⟩ | ⟨_, _, _, hk', _, _⟩
              · rw [arrTablesOf_known, hknownEq] at hs'; exact hns hs'
              · rw [arrTablesOf_ctors] at hk'
                unfold Fir.CtorInfo.ofKey at hk'
                cases hf : P.base.ctors.find? (·.key == .arr) with
                | none => simp [hf] at hk'
                | some c' =>
                  have hany : P.base.ctors.any (·.key == .arr) = true :=
                    List.any_eq_true.mpr ⟨c', List.mem_of_find?_eq_some hf,
                      List.find?_some (p := fun (z : Lam.CtorInfo) => z.key == .arr) hf⟩
                  have hna := admission.noArrCtor; simp [hany] at hna
            have hcell : ∃ ℓ rc m b, vy = .loc ℓ ∧ H.cell? ℓ = some (.live rc m b) ∧
                b.ctor.key = key' ∧ vs = b.fields := by
              cases vy with
              | lit l =>
                cases l with
                | nat n =>
                  cases n with
                  | zero =>
                    simp only [Own.RVal.asCtor, Option.map_eq_some_iff, Prod.mk.injEq] at hview
                    obtain ⟨_, -, -, rfl⟩ := hview; simp at hget
                  | succ n =>
                    simp only [Own.RVal.asCtor, Option.map_eq_some_iff, Prod.mk.injEq] at hview
                    obtain ⟨_, hs', rfl, _⟩ := hview; exact absurd hs' hns
                | str _ => simp [Own.RVal.asCtor] at hview
              | ctor0 _ =>
                simp only [Own.RVal.asCtor, Option.some.injEq, Prod.mk.injEq] at hview
                obtain ⟨-, rfl⟩ := hview; simp at hget
              | erased => simp [Own.RVal.asCtor] at hview
              | loc ℓ =>
                simp only [Own.RVal.asCtor] at hview
                cases hcl : H.cell? ℓ with
                | none => simp [hcl] at hview
                | some c =>
                  cases c with
                  | dead => simp [hcl] at hview
                  | live rc m bd =>
                    simp only [hcl, Option.some.injEq, Prod.mk.injEq] at hview
                    exact ⟨ℓ, rc, m, bd, rfl, hcl, hview.1, hview.2.symm⟩
            obtain ⟨ℓ, rc, m, bd, rfl, hcl, hkeyBd, rfl⟩ := hcell
            obtain ⟨rfl, _⟩ := heap.ready.idle.placed ℓ rc m bd hcl
            obtain ⟨_, slot, _, _, ha, hlc⟩ := heap.ready.idle.live_slot hcl
            have heqW : wyW = slot.address := Option.some.inj (hvwY.symm.trans ha)
            subst heqW
            cases hlc with
            | nat _ _ _ _ _ hnc => cases hnc
            | arr hctorArr _ _ _ _ _ =>
              exfalso; apply hkeyNeArr; rw [← hkeyBd, hctorArr]; rfl
            | ctor _ _ hliveCtor =>
              have hsc : i < bd.ctor.nobj := by
                have := hliveCtor.arity
                have := (List.getElem?_eq_some_iff.mp hget).1
                have hsc0 : bd.ctor.nscalar = 0 := by
                  rcases (heap.compatible ℓ rc .dyn bd hcl).1 with ⟨hcok, _⟩ | ⟨harrBd, _⟩ | ⟨nb, hnatBd, _⟩
                  · have hofBd := hcok.table
                    rw [arrTablesOf_ctors] at hofBd
                    unfold Fir.CtorInfo.ofKey at hofBd
                    cases hf : P.base.ctors.find? (·.key == bd.ctor.key) with
                    | none => simp [hf] at hofBd
                    | some c' => simp only [hf, Option.map_some, Option.some.injEq] at hofBd; rw [← hofBd]
                  · exact absurd (by rw [← hkeyBd, harrBd]; rfl) hkeyNeArr
                  · exact absurd (by rw [← hkeyBd, hnatBd]; rfl) hkeyNeArr
                omega
              obtain ⟨w', hrep', hbytes⟩ := hliveCtor.scanned hget hsc
              have hload : Lir.loadWord memory .w64 .zero (slot.address + UInt64.ofNat (8 + 8 * i)) = some w' := by
                simp only [Lir.loadWord, hbytes.read64]
              have hvalBnd : Own.Plain.Bounded H.size value := by
                have hlt := Own.Proof.cell?_some hcl
                cases value with
                | lit _ | ctor0 _ | erased => trivial
                | loc ch =>
                  have := (heap.ordered ℓ rc .dyn bd hcl).2.2.2.2 ch (List.mem_of_getElem? hget)
                  show ch < H.size; omega
              -- Build `ValRepOk` for the projected field `value`!
              have hvyRep : ValRepOk (arrLayoutOf F).cert (arrRepModel H addresses memory)
                  (((arrLayoutOf F).cert.fn source.fn).var y) (.loc ℓ) :=
                before.shape.envRepOk y (.loc ℓ) available hvy
              have hneArrBd : bd.ctor ≠ Fir.arrInfo bd.fields.length := fun heq =>
                hkeyNeArr (by rw [← hkeyBd, heq]; rfl)
              have hctorLoc : (arrRepModel H addresses memory).asCtor (.loc ℓ) = some (key', bd.fields) := by
                simp [arrRepModel, hcl, hneArrBd, hkeyBd]
              have hnoArrLoc : (arrRepModel H addresses memory).asArr (.loc ℓ) = none := by
                simp [arrRepModel, hcl, hneArrBd]
              have hflows := before.shape.codeFlows
              simp only [Own.Plain.eraseCode, Fir.ShapeInfer.codeFlowsData, Fir.ShapeInfer.rhsFlowsData,
                Bool.and_eq_true] at hflows
              have hflRhs := hflows.1
              have hresRep : ValRepOk (arrLayoutOf F).cert (arrRepModel H addresses memory)
                  (((arrLayoutOf F).cert.fn source.fn).var x) value := by
                -- Extract `projData` / `projAny` from `hrhsOk`
                have hprojRule : ∀ {r τ},
                    Fir.Shape.RhsOk F (arrLayoutOf F).cert fs r τ →
                    r = .proj y key' i →
                    τ = .any ∨
                    (∃ d D fl σ, fs.var y = .data d ∧
                      (arrLayoutOf F).cert.data? d = some D ∧ (key', fl) ∈ D.ctors ∧
                      fl[i]? = some σ ∧ ShapeLeRep σ τ) := by
                  intro r τ hr hEq
                  induction hr with
                  | projData hyD hD hmem hi' =>
                    cases hEq; exact .inr ⟨_, _, _, _, hyD, hD, hmem, hi', ShapeLeRep.refl _⟩
                  | projNatLt hs' _ => cases hEq; exact absurd hs' hns
                  | projNat hs' _ => cases hEq; exact absurd hs' hns
                  | projAny => cases hEq; exact .inl rfl
                  | @weaken _ _ τ' _ hle ih =>
                    rcases ih hEq with rfl | ⟨d, D, fl, σ, hyD, hD, hmem, hi', hle'⟩
                    · cases τ' <;> simp [Shape.Shape.le] at hle; exact .inl rfl
                    · exact .inr ⟨d, D, fl, σ, hyD, hD, hmem, hi', ShapeLeRep.trans hle' (ShapeLeRep.of_le hle)⟩
                  | _ => cases hEq
                rcases hprojRule hrhsOk rfl with hAny | ⟨d, D, fl, σ, hyD, hD, hmem, hi', hle⟩
                · -- `fs.var x = .any`: either `projShape = some σ` (via data `d`) or `projShape = none` (allBoxed)!
                  have hAny0 : ((arrLayoutOf F).cert.fn source.fn).var x = .any :=
                    (href.var_eq_of_not_natLt x (fun _ h => by rw [hAny] at h; cases h)).symm.trans hAny
                  rw [hAny0] at hflRhs ⊢
                  cases hps : Fir.Shape.projShape F (arrLayoutOf F).cert ((arrLayoutOf F).cert.fn source.fn) y key' i with
                  | none =>
                    rw [hps] at hflRhs
                    simp only [Bool.and_eq_true] at hflRhs
                    have hboxY := valRepOk_allBoxed hparts.allBoxedOk hvyRep hflRhs.1
                    cases hboxY with
                    | arr hA _ _ => rw [hnoArrLoc] at hA; cases hA
                    | atom _ hC => rw [hctorLoc] at hC; cases hC
                    | ctor _ hC hfsBox =>
                      rw [hctorLoc] at hC; cases hC
                      exact .any (hfsBox value (List.mem_of_getElem? hget))
                  | some σ =>
                    rw [hps] at hflRhs
                    -- Since `F.known.natSucc ≠ some key'`, `projShape = some σ` MUST come from `.data d`!
                    unfold Fir.Shape.projShape at hps
                    cases hvyS : ((arrLayoutOf F).cert.fn source.fn).var y with
                    | data d =>
                      rw [hvyS] at hps hvyRep
                      cases hD' : (arrLayoutOf F).cert.data? d with
                      | none => simp [hD'] at hps
                      | some D' =>
                        dsimp only at hps
                        rw [hD'] at hps
                        dsimp only at hps
                        cases hcf : Fir.Shape.ctorFields D' key' with
                        | none => simp [hcf] at hps
                        | some fl' =>
                          rw [hcf] at hps
                          cases hvyRep with
                          | data hD2 hmem2 _ hC2 hfs2 =>
                            rw [hD'] at hD2; cases hD2
                            rw [hctorLoc] at hC2; cases hC2
                            unfold Fir.Shape.ctorFields at hcf
                            cases hf : D'.ctors.find? (·.1 == key') with
                            | none => simp [hf] at hcf
                            | some pr =>
                              simp only [hf, Option.map_some, Option.some.injEq] at hcf; subst hcf
                              have hmPr := List.mem_of_find?_eq_some hf
                              have hkPr : pr.1 = key' := beq_iff_eq.mp (List.find?_some (p := fun (x : Key.CtorKey × List Shape.Shape) => x.1 == key') hf)
                              have hflEq := hparts.checked.wf d D' hD' key' pr.2 _ (hkPr ▸ hmPr) hmem2
                              subst hflEq
                              exact flowOkRep_sound_rep hparts.allBoxedOk (ShapeLeRep.to_any σ) hflRhs
                                (valsRepOk_get hfs2 hps hget)
                    | natLt _ | word _ => simp [hvyS, beq_false_of_ne hns] at hps
                    | any | irr | nat | enum _ | fn _ _ | arr _ _ | inter _ _ =>
                      simp [hvyS, beq_false_of_ne hns] at hps
                · -- `projData`: `fs.var y = .data d`, `projShape = some σ`!
                  have hyD0 : ((arrLayoutOf F).cert.fn source.fn).var y = .data d :=
                    (href.var_eq_of_not_natLt y (fun _ h => by rw [hyD] at h; cases h)).symm.trans hyD
                  have hcf : Fir.Shape.ctorFields D key' = some fl := by
                    unfold Fir.Shape.ctorFields
                    cases hf : D.ctors.find? (·.1 == key') with
                    | none =>
                      exfalso; have := List.find?_eq_none.mp hf (key', fl) hmem; simp at this
                    | some pr =>
                      have hmPr := List.mem_of_find?_eq_some hf
                      have hkPr : pr.1 = key' := beq_iff_eq.mp (List.find?_some (p := fun (x : Key.CtorKey × List Shape.Shape) => x.1 == key') hf)
                      have hEq := hparts.checked.wf d D hD key' pr.2 fl (hkPr ▸ hmPr) hmem
                      simp [hEq]
                  have hps : Fir.Shape.projShape F (arrLayoutOf F).cert
                      ((arrLayoutOf F).cert.fn source.fn) y key' i = some σ := by
                    simp [Fir.Shape.projShape, hyD0, hD, hcf, hi']
                  rw [hps] at hflRhs
                  rw [hyD0] at hvyRep
                  cases hvyRep with
                  | data hD2 hmem2 _ hC2 hfs2 =>
                    rw [hD] at hD2; cases hD2
                    rw [hctorLoc] at hC2; cases hC2
                    have hflEq := hparts.checked.wf d D hD key' _ fl hmem2 hmem
                    subst hflEq
                    exact flowOkRep_sound_rep hparts.allBoxedOk
                      (ShapeLeRep.trans hle (ShapeLeRep.of_le (href.var_le x))) hflRhs
                      (valsRepOk_get hfs2 hi' hget)
              refine ⟨.inr ⟨by rw [arrRawTablesOf_base, arrTablesOf_known, hknownEq]; exact hns,
                slot.address, w', hρy, hload, hrep'⟩,
                (heap.compatible ℓ rc .dyn bd hcl).2 value (List.mem_of_getElem? hget),
                hvalBnd, hresRep⟩
        obtain ⟨hprojBranch, hvalCtor, hvalBnd, hresRep⟩ := hprojAndProps
        have hinit := arr_state_eq (mem := memory) (context := context) (callers := callers) before.running
        rcases CursorRaw.step_proj (source := { source with rest := .bind x (.proj y key' i) :: rest })
            before.frame.lookup pos before.frame.words before.frame.raws supply rfl
            real hfitRes hprojBranch with
          ⟨after, afterRun, trace, hcurAfter, hWafter, hRafter⟩ | failed
        · have hbound' : Own.Plain.EnvBounded H.size (source.env.insert x value) := by
            intro z v hz
            by_cases hzx : z = x
            · subst hzx; rw [Src.NatMap.get?_insert_self] at hz; cases hz; exact hvalBnd
            · rw [Src.NatMap.get?_insert_ne _ _ hzx] at hz; exact before.frame.bounded z v hz
          have frame' : ArrFrameState F P pairs
              (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll) addresses H.size
              (funcFirst bodies source.fn sourceFunction) function
              { source with rest := tail, env := source.env.insert x value } after
              (arrUniqSetsOf F bodies borrows uniqs) :=
            ⟨before.frame.lookup, ⟨rest, hrem, hcurAfter⟩, hWafter, hRafter, hbound',
              before.frame.compatible.bind x hvalCtor⟩
          have havailSub : ∀ z, z ≠ x → Γnext.avail z = true → Γ.avail z = true := fun z hne hz => by
            dsimp only [Γnext] at hz
            have hz1 : (if Γ.isImm y then Γ.setImmUniq x else if Γ.isPbrw y then Γ.setPbrw x else Γ.setBorrow x).avail z = true := by
              simp only [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.setProj, Own.Plain.Ctx.isImm,
                Own.Plain.Ctx.tokens, Own.Plain.Ctx.borrowed, Own.Plain.Ctx.isPbrw] at hz ⊢
              exact hz
            split at hz1
            · exact ctx_setImmUniq_avail_ne hne hz1
            · split at hz1
              · exact ctx_setPbrw_avail_ne hne hz1
              · exact ctx_setBorrow_avail_ne hne hz1
          have hshape' := arrShape_bind_update_sameHeap before.shape
            ⟨fs, href, .inl hkOk, Fir.Proof.Shape.envOk_insert henvFs hvalOkFs⟩ hvalOk hresRep havailSub
          have fused' := arrConsumed_nonCmp_done before.frame.lookup before.frame.cursor head
            (by simpa [Own.immRhs] using hcons) (fun _ _ h => by cases h) (source.env.insert x value)
          have huok' : ArrayUniq.UOk Γnext
              (ArrayUniq.stepUniqBind uniqVars x (.proj y key' i) uniqs F.ctors) :=
            before.uok.bindStep hbindOrig (fun z hu hi => (before.owned.uniqOk z hu).1 hi)
          have activation : ArrActivation F P pairs
              (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll) H addresses memory external
              (live ++ [x]) Γnext Δ (sourceEnv.insert x logical) (ownedEnv.insert x value) roots
              lex sourceJoins ownedJoins k (funcFirst bodies source.fn sourceFunction) function
              { source with rest := tail, env := source.env.insert x value } after
              borrows uniqs retUniq priv rslots slotVals jUniqs (arrUniqSetsOf F bodies borrows uniqs)
              (ArrayUniq.stepUniqBind uniqVars x (.proj y key' i) uniqs F.ctors)
              (!Own.Plain.mapHasEnsureUnique bodies) duns retDun jDuns :=
            ⟨state, typed, continuation value, frame', hshape', bodyScope, afterRun, fused',
              fun hno => (code_hasToList_bind (before.noToList hno)).2, before.joinsNoToList,
              huok', before.uniqSetsOk.2, before.joinsUniqOk, before.uniqDecsOk.bind, before.joinsDecsOk,
              before.projNotIn.of_bindStep (projOf_none_of_fresh before.owned fresh).1
                hbindOrig,
              before.slotsNonArr.of_rset_sub (fun s hs => by
                rw [rset_bindStep hbindOrig] at hs; exact hs)⟩
          exact ArrResultAt.prefix
            (by rw [hinit, arr_state_eq (mem := memory) (context := context) (callers := callers) afterRun]; exact trace)
            (Own.Plain.ReachablePreserved.refl H external)
            (Own.Plain.PrivPreserved.refl)
            (HeapHistory.refl _ _) (LiveBack.refl H) ⟨memory, rfl, ArrKindsPreserved.refl H addresses memory⟩
            (by omega)
            (next H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns
              (ArrayUniq.stepUniqBind uniqVars x (.proj y key' i) uniqs F.ctors) (live ++ [x]) Γnext Δ
              (sourceEnv.insert x logical) (ownedEnv.insert x value) roots lex ownedJoins
              sourceFunction function { source with rest := tail, env := source.env.insert x value }
              after memory context base bump limit regionBytes slots lists callers sourceLookup
              activation heap)
        · exact ArrResultAt.of_fails (by rw [hinit]; exact failed)
      · simp [hk] at evF

end ProjStep


end IxCC.Cfg.Rc.Proof.Array

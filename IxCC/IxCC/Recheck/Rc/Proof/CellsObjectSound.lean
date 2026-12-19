import IxCC.Cfg.Rc.Proof.Array.CellsSound
import IxCC.Recheck.Rc.Proof.UnifiedSoundBig
import IxCC.Recheck.OptReplay
import IxCC.Recheck.NatCells

/-! # End-to-End `LinkedAt.callBig` Object Soundness for Counted Cells

Lifts the counted-cells lowering (`Cfg.Rc.ArrayInline.lowerPublic ... (natCells := true) slow`)
and `Backend.emit` — both direct (`Backend.call_sim_exportFor`) and through validated LIR
optimisation + export compaction (`OptReplay.optStage` + `Lir.Gc.compactExports`) — to
`X86.LinkedAt.callBig` simulation and behavioural refinement for arbitrary-size `Nat` arguments:

* `cells_init_ready`: `cx_init` under any `X86.Driver.Ok` leaves `CellsHeapState` on the empty
  heap `{}`.
* `CellsBigObsRel`: `Rt.readbackBig` observation relation for `LinkedAt.callBig`, agreeing with
  every `Readback.SourceTree` (including both `ArrVR`-retained values and direct `.nat` / enum
  values).
* `cells_linkedAt_callBig_sim`, `cells_linkedAt_callBig_refines` (and `_of_none` corollaries):
  for any `ns : List Nat` (including `≥ 2^63`), `Fir.run F clock root (Fir.litArgs ns)` is
  simulated and refined by `L.callBig r ns clock`.
* `cells_opt_linkedAt_callBig_sim`, `cells_opt_linkedAt_callBig_refines` (and `_of_none`):
  the same theorems through `OptReplay.optStage` + `Lir.Gc.compactExports`. -/

set_option autoImplicit false

namespace IxCC.Recheck.RcReplay

open IxCC.Sem (Obs Result Sim ClockMono)
open IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Array IxCC.Cfg.Rc.Proof.Array.Cells
open IxCC.Rt.Proof (ownTables)
open IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array
open IxCC.X86 (Driver)
open IxCC.X86.ObjectEval (Lifted call call_mono)
open IxCC.Xv.Stacking.Proof (EntryInv EntryBase mainReps wrapperArgs ArgsFit)

/-! ## Section 1: Big-`Nat` Readback Congruence & Observation Relation -/

/-- `Rt.readbackBig` depends only on the readable bytes of memory. -/
theorem readbackBig_congr {m₁ m₂ : X86.Memory} (h : Rt.SameReadable m₁ m₂) (sig : Rt.Sig)
    (fuel : Nat) (ty : Rt.FoTy) (w : X86.Word) :
    Rt.readbackBig sig fuel m₁ ty w = Rt.readbackBig sig fuel m₂ ty w :=
  Rt.readbackBig_congr_read64 (fun a => h.read? .w64 a) sig
    (fun f t v => Rt.readback_congr h sig f (.arr t) v) fuel ty w

/-- Big-`Nat` observation relation for `LinkedAt.callBig`: every source value with a
`Readback.SourceTree` at the root's readback type is observed identically through
`Rt.readbackBig`; a root with no readback type (`ty = none`) always observes `none`. -/
def CellsBigObsRel (ty : Option (Rt.Sig × Rt.FoTy))
    (logical : Fir.Val) (observed : Option Obs) : Prop :=
  match ty with
  | none => observed = none
  | some (sig, t) =>
    ∀ {table : List Lam.CtorInfo} {source target : Obs},
      Readback.SourceTree table sig t logical source target →
      observed = some target

/-- A `CellsObservedOutput` reads back through `Rt.readbackBig` as the target of any
`Readback.SourceTree` for its logical value. -/
theorem cellsObservedOutput_observeBig {P : Cfg.Rc.Program} {pairs : List (Nat × Cfg.Fun)}
    {context base limit : Lir.Word} {regionBytes : Nat} {logical : Fir.Val}
    {word : Lir.Word} {mem : X86.Memory}
    (hObs : CellsObservedOutput P pairs context base limit regionBytes logical ([word], mem))
    {table : List Lam.CtorInfo} {sig : Rt.Sig} {ty : Rt.FoTy} {source target : Obs}
    (tree : Readback.SourceTree table sig ty logical source target) :
    Rt.readbackBig sig (regionBytes / 8) mem ty word = some target := by
  obtain ⟨H, addresses, mem', external, bump, slots, lists, value, word', hEq, hden, hvw,
    hheap⟩ := hObs
  simp only [Prod.mk.injEq, List.cons.injEq, and_true] at hEq
  obtain ⟨rfl, rfl⟩ := hEq
  have small := liveBefore_capacity_unified_nc hheap.arr.ready hheap.arr.extent
  have exactValue : Own.toFir H (regionBytes / 8) value = some logical :=
    Own.Proof.toFir_ext (Own.Proof.Ext.refl H) small
      (Readback.toFir_totalLive hheap.arr.ordered hden)
  rw [Cells.readbackBig_toFir_cells hheap.arr.ready
    (scannedCtors_of_arrHeapCtorOk hheap.arr.compatible)
    (regionBytes / 8) exactValue tree hvw, exactValue]
  exact tree.observations.2

/-- Transfer `CellsObservedOutput` across `Lifted Backend.StackFinal` and `Lir.SamePerms` into
`X86.Linked.observeBig`. -/
theorem cellsObservedOutput_linkedObserveBig {P : Cfg.Rc.Program} {pairs : List (Nat × Cfg.Fun)}
    {L : X86.Linked} {r : X86.Linked.Root} {D : Driver} (hLD : L.driver = D)
    {base limit : Lir.Word} {logical : Fir.Val} {lirOut : List Lir.Word × X86.Memory}
    {w : X86.Word} {m : X86.Memory}
    (hObs : CellsObservedOutput P pairs D.ctx base limit D.size.toNat logical lirOut)
    (hlift : Lifted Backend.StackFinal lirOut (w, m))
    (hperm : Lir.SamePerms D.lirMem lirOut.2) :
    CellsBigObsRel r.ty logical (L.observeBig r w m) := by
  obtain ⟨vals, xm⟩ := lirOut
  obtain ⟨hv, hbytes⟩ := Recheck.lifted_final hlift
  subst hv hLD
  have hsame : Rt.SameReadable xm (L.driver.lirView m) := by
    refine ⟨?_, fun a ha => (hbytes a (.inl ha)).symm⟩
    rw [hperm.1]
    rfl
  unfold CellsBigObsRel X86.Linked.observeBig
  cases hty : r.ty with
  | none => rfl
  | some st =>
    obtain ⟨sig, ty⟩ := st
    intro table source target tree
    dsimp only
    rw [← readbackBig_congr hsame sig (L.driver.size.toNat / 8) ty w]
    exact cellsObservedOutput_observeBig hObs tree

/-! ## Section 2: Word-Passing Wrapper Invariants (Arity `≤ 5`) -/

/-- A SysV export whose parameters all have `.word` representation passes up to 5 words verbatim
from `rsi`..`r9`. -/
theorem wrapperArgs_words_replicate {D : Driver} {ws : List X86.Word} (hlen : ws.length ≤ 5)
    (bytes : X86.Word → UInt8) :
    wrapperArgs (List.replicate ws.length .word) (D.core ws bytes) = ws := by
  match ws, hlen with
  | [], _ => rfl
  | [_], _ => rfl
  | [_, _], _ => rfl
  | [_, _, _], _ => rfl
  | [_, _, _, _], _ => rfl
  | [_, _, _, _, _], _ => rfl

/-- Any list of `.word` argument representations satisfies `ArgsFit` unconditionally. -/
theorem argsFit_words_replicate (k : Nat) (core : X86.Core) :
    ArgsFit (List.replicate k .word) core := by
  intro r rep hmem hnat
  have hrep : rep ∈ List.replicate k Xv.Stacking.ArgRep.word := (List.of_mem_zip hmem).2
  have heq := List.eq_of_mem_replicate hrep
  rw [heq] at hnat
  cases hnat

/-! ## Section 3: `X86.placeArgs` / `Rt.placeNatArgs` Congruence & Budget Preservation -/

section PlaceCongr

private theorem writeLittle_perms (m : X86.Memory) (a v : X86.Word) :
    ∀ n, (m.writeLittle a v n).readable = m.readable ∧ (m.writeLittle a v n).writable = m.writable
  | 0 => ⟨rfl, rfl⟩
  | n + 1 => writeLittle_perms m a v n

private theorem storeWordsFrom_perms (base : X86.Word) :
    ∀ (m : X86.Memory) (k : Nat) (ws : List X86.Word),
      (Rt.storeWordsFrom m base k ws).readable = m.readable ∧
      (Rt.storeWordsFrom m base k ws).writable = m.writable
  | _, _, [] => ⟨rfl, rfl⟩
  | m, k, w :: ws => by
    have h1 := storeWordsFrom_perms base (m.write .w64 (base + UInt64.ofNat (8 * k)) w) (k + 1) ws
    have h2 := writeLittle_perms m (base + UInt64.ofNat (8 * k)) w 8
    exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

private theorem writeLittle_bytes_congr {m₁ m₂ : X86.Memory} {P : X86.Word → Bool}
    (h : ∀ a, P a = true → m₁.bytes a = m₂.bytes a) (addr v : X86.Word) :
    ∀ (n : Nat) (a : X86.Word), P a = true →
      (m₁.writeLittle addr v n).bytes a = (m₂.writeLittle addr v n).bytes a
  | 0, a, ha => h a ha
  | n + 1, a, ha => by
    simp only [X86.Memory.writeLittle, X86.Memory.writeByte]
    split
    · rfl
    · exact writeLittle_bytes_congr h addr v n a ha

private theorem storeWordsFrom_bytes_congr (base : X86.Word) {P : X86.Word → Bool} :
    ∀ {m₁ m₂ : X86.Memory} (k : Nat) (ws : List X86.Word),
      (∀ a, P a = true → m₁.bytes a = m₂.bytes a) →
      ∀ a, P a = true →
        (Rt.storeWordsFrom m₁ base k ws).bytes a = (Rt.storeWordsFrom m₂ base k ws).bytes a
  | _, _, _, [], h, a, ha => h a ha
  | _, _, k, w :: ws, h, a, ha =>
    storeWordsFrom_bytes_congr base (k + 1) ws
      (fun x hx => writeLittle_bytes_congr h (base + UInt64.ofNat (8 * k)) w 8 x hx) a ha

private theorem readLittle_congr_bytes {m₁ m₂ : X86.Memory} (addr : X86.Word) :
    ∀ (n : Nat),
      (∀ i < n, m₁.bytes (addr + UInt64.ofNat i) = m₂.bytes (addr + UInt64.ofNat i)) →
      m₁.readLittle addr n = m₂.readLittle addr n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [X86.Memory.readLittle]
    rw [h n (Nat.lt_succ_self n),
      readLittle_congr_bytes addr n (fun i hi => h i (Nat.lt_succ_of_lt hi))]

private theorem driver_bump_inLir {D : Driver} {n : Nat} (hD : D.Ok n) {i : Nat} (hi : i < 8) :
    D.inLir (bumpAddress D.ctx + UInt64.ofNat i) = true := by
  have hctx := hD.ctx_toNat
  have hmin := hD.minSize
  have hbel := hD.below
  have hba : (bumpAddress D.ctx).toNat = D.region.toNat + 24 := by
    rw [Rt.Rc.Procs.bumpAddress_eq,
      Rt.Proof.sub_toNat_of_le (by rw [hctx]; show 40 ≤ _; omega), hctx]
    show D.region.toNat + 64 - 40 = _
    omega
  have hai : (bumpAddress D.ctx + UInt64.ofNat i).toNat = D.region.toNat + 24 + i := by
    rw [Rt.Proof.addr_toNat (by rw [hba]; omega), hba]
  simp only [Driver.inLir, hai, decide_eq_true_eq, Bool.and_eq_true]
  omega

private theorem driver_limit_inLir {D : Driver} {n : Nat} (hD : D.Ok n) {i : Nat} (hi : i < 8) :
    D.inLir (limitAddress D.ctx + UInt64.ofNat i) = true := by
  have hctx := hD.ctx_toNat
  have hmin := hD.minSize
  have hbel := hD.below
  have hla : (limitAddress D.ctx).toNat = D.region.toNat + 32 := by
    rw [Rt.Rc.Procs.limitAddress_eq,
      Rt.Proof.sub_toNat_of_le (by rw [hctx]; show 32 ≤ _; omega), hctx]
    show D.region.toNat + 64 - 32 = _
    omega
  have hai : (limitAddress D.ctx + UInt64.ofNat i).toNat = D.region.toNat + 32 + i := by
    rw [Rt.Proof.addr_toNat (by rw [hla]; omega), hla]
  simp only [Driver.inLir, hai, decide_eq_true_eq, Bool.and_eq_true]
  omega

private theorem placeLeaf_bytes_congr {D : Driver} {textSize : Nat} (hD : D.Ok textSize)
    {m₁ m₂ m₁' : X86.Memory} {n : Nat} {w : X86.Word}
    (hagree : ∀ a, D.inLir a = true → m₁.bytes a = m₂.bytes a)
    (hp : Rt.placeLeaf D.ctx m₁ n = some (w, m₁')) :
    ∃ m₂', Rt.placeLeaf D.ctx m₂ n = some (w, m₂') ∧
      m₂'.readable = m₂.readable ∧ m₂'.writable = m₂.writable ∧
      (∀ a, D.inLir a = true → m₁'.bytes a = m₂'.bytes a) := by
  unfold Rt.placeLeaf at hp ⊢
  cases hcls : Rt.leafClass (Rt.natLimbs n).length with
  | none => simp [hcls] at hp
  | some cls =>
    have hbump : m₁.read .w64 (bumpAddress D.ctx) = m₂.read .w64 (bumpAddress D.ctx) :=
      readLittle_congr_bytes (bumpAddress D.ctx) 8 fun i hi => hagree _ (driver_bump_inLir hD hi)
    have hlimit : m₁.read .w64 (limitAddress D.ctx) = m₂.read .w64 (limitAddress D.ctx) :=
      readLittle_congr_bytes (limitAddress D.ctx) 8 fun i hi => hagree _ (driver_limit_inLir hD hi)
    simp only [hcls, hbump, hlimit] at hp ⊢
    split at hp
    · next hroom =>
      simp only [hroom, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hp ⊢
      obtain ⟨rfl, rfl⟩ := hp
      refine ⟨_, ⟨rfl, rfl⟩,
        (storeWordsFrom_perms _ _ _ _).1.trans (writeLittle_perms _ _ _ 8).1,
        (storeWordsFrom_perms _ _ _ _).2.trans (writeLittle_perms _ _ _ 8).2,
        fun a ha => ?_⟩
      exact storeWordsFrom_bytes_congr _ 0 _
        (fun x hx => writeLittle_bytes_congr hagree (bumpAddress D.ctx) _ 8 x hx) a ha
    · cases hp

/-- Placing `ns` on two memories agreeing on `D.inLir` yields the same argument words and
post-memories that still agree on `D.inLir`, preserving permissions of the second memory. -/
theorem placeNatArgs_bytes_congr {D : Driver} {textSize : Nat} (hD : D.Ok textSize) :
    ∀ {ns : List Nat} {m₁ m₂ m₁' : X86.Memory} {ws : List X86.Word},
      (∀ a, D.inLir a = true → m₁.bytes a = m₂.bytes a) →
      Rt.placeNatArgs D.ctx m₁ ns = some (ws, m₁') →
      ∃ m₂', Rt.placeNatArgs D.ctx m₂ ns = some (ws, m₂') ∧
        m₂'.readable = m₂.readable ∧ m₂'.writable = m₂.writable ∧
        (∀ a, D.inLir a = true → m₁'.bytes a = m₂'.bytes a)
  | [], _, m₂, _, _, hagree, hp => by
    simp only [Rt.placeNatArgs, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    exact ⟨m₂, rfl, rfl, rfl, hagree⟩
  | n :: ns, m₁, m₂, m₁', ws, hagree, hp => by
    unfold Rt.placeNatArgs at hp ⊢
    cases h1 : Rt.placeNatArg D.ctx m₁ n with
    | none => simp [h1] at hp
    | some p =>
      obtain ⟨w, m1a⟩ := p
      simp only [h1] at hp
      cases h2 : Rt.placeNatArgs D.ctx m1a ns with
      | none => simp [h2] at hp
      | some q =>
        obtain ⟨ws', m1b⟩ := q
        simp only [h2, Option.some.injEq, Prod.mk.injEq] at hp
        obtain ⟨rfl, rfl⟩ := hp
        unfold Rt.placeNatArg at h1 ⊢
        cases hw : Rt.natWord n with
        | some w0 =>
          simp only [hw, Option.some.injEq, Prod.mk.injEq] at h1 ⊢
          obtain ⟨rfl, rfl⟩ := h1
          obtain ⟨m2b, hp2, hr2, hw2, hag2⟩ := placeNatArgs_bytes_congr hD hagree h2
          exact ⟨m2b, by simp [hp2], hr2, hw2, hag2⟩
        | none =>
          simp only [hw] at h1 ⊢
          obtain ⟨m2a, hp1, hr1, hw1, hag1⟩ := placeLeaf_bytes_congr hD hagree h1
          obtain ⟨m2b, hp2, hr2, hw2, hag2⟩ := placeNatArgs_bytes_congr hD hag1 h2
          exact ⟨m2b, by simp [hp1, hp2], hr2.trans hr1, hw2.trans hw1, hag2⟩

private theorem placeLeaf_budget {D : Driver} {textSize : Nat} (hD : D.Ok textSize)
    {H : Own.Heap true} {addresses : AddressMap} {mem mem' : X86.Memory}
    {ext : Nat → Nat} {base bump limit : X86.Word} {slots : List Slot}
    {lists : Nat → List X86.Word}
    (ready : UnifiedAllocatorReady H addresses mem ext D.ctx base bump limit slots lists)
    {n : Nat} {w : X86.Word} (hp : Rt.placeLeaf D.ctx mem n = some (w, mem'))
    {i : Nat} (hi : i < 8) :
    mem'.bytes (D.ctx - 48 + UInt64.ofNat i) = mem.bytes (D.ctx - 48 + UInt64.ofNat i) := by
  have hctx := hD.ctx_toNat
  have hbel := hD.below
  have hba : (bumpAddress D.ctx).toNat = D.region.toNat + 24 := by
    rw [Rt.Rc.Procs.bumpAddress_eq,
      Rt.Proof.sub_toNat_of_le (by rw [hctx]; show 40 ≤ _; omega), hctx]
    show D.region.toNat + 64 - 40 = _
    omega
  have hbudAddr : (D.ctx - 48 + UInt64.ofNat i).toNat = D.region.toNat + 16 + i := hD.ctx48_addr hi
  have hbnd := ready.idle.bounds
  have hcb := ready.idle.context_before
  unfold Rt.placeLeaf at hp
  cases hcls : Rt.leafClass (Rt.natLimbs n).length with
  | none => simp [hcls] at hp
  | some cls =>
    have hbr : mem.read .w64 (bumpAddress D.ctx) = bump := by
      have hr := ready.bump_word.read64
      rw [Rt.Proof.read?_ok (fun j hj =>
        ready.bump_word.readable j (by simpa [X86.Width.bytes] using hj))] at hr
      exact Except.ok.inj hr
    have hlr : mem.read .w64 (limitAddress D.ctx) = limit := by
      have hr := ready.limit_word.read64
      rw [Rt.Proof.read?_ok (fun j hj =>
        ready.limit_word.readable j (by simpa [X86.Width.bytes] using hj))] at hr
      exact Except.ok.inj hr
    simp only [hcls, hbr, hlr] at hp
    split at hp
    · next hroom =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      have hfitCls : 8 * (Rt.leafCellWords cls (Rt.natLimbs n)).length ≤ Rt.Rc.classBytes cls := by
        have hspec := Rt.Rc.classFor_spec hcls
        simp only [Rt.leafCellWords, List.length_cons, Rt.Rc.Array.wordArrayWords,
          Rt.Rc.Array.arrayHeaderWords, Rt.Rc.classBytes] at hspec ⊢
        omega
      have hf1 := MemFrame.write mem .w64 (bumpAddress D.ctx)
        (bump + UInt64.ofNat (Rt.Rc.classBytes cls))
        (by rw [hba]; simp only [X86.Width.bytes]; omega)
      have hf2 := Rt.storeWordsFrom_frame bump
        (mem.write .w64 (bumpAddress D.ctx) (bump + UInt64.ofNat (Rt.Rc.classBytes cls))) 0
        (Rt.leafCellWords cls (Rt.natLimbs n)) (by omega)
      have heq2 : (Rt.storeWordsFrom
          (mem.write .w64 (bumpAddress D.ctx) (bump + UInt64.ofNat (Rt.Rc.classBytes cls)))
          bump 0 (Rt.leafCellWords cls (Rt.natLimbs n))).bytes (D.ctx - 48 + UInt64.ofNat i) =
          (mem.write .w64 (bumpAddress D.ctx) (bump + UInt64.ofNat (Rt.Rc.classBytes cls))).bytes
            (D.ctx - 48 + UInt64.ofNat i) :=
        hf2.bytes _ (by rw [hbudAddr]; omega)
      have heq1 : (mem.write .w64 (bumpAddress D.ctx)
          (bump + UInt64.ofNat (Rt.Rc.classBytes cls))).bytes (D.ctx - 48 + UInt64.ofNat i) =
          mem.bytes (D.ctx - 48 + UInt64.ofNat i) :=
        hf1.bytes _ (by unfold Span; rw [hba, hbudAddr]; simp only [X86.Width.bytes]; omega)
      exact heq2.trans heq1
    · cases hp

/-- Placing `ns` on a ready big-`Nat` heap under `D.Ok` preserves the stack-budget word at
`D.ctx - 48`. -/
theorem placeNatArgs_budget {D : Driver} {textSize : Nat} (hD : D.Ok textSize)
    {base limit : X86.Word} {lists : Nat → List X86.Word} (hempty : ∀ c, lists c = []) :
    ∀ {ns : List Nat} {H : Own.Heap true} {addresses : AddressMap} {mem mem' : X86.Memory}
      {ext : Nat → Nat} {bump : X86.Word} {slots : List Slot} {ws : List X86.Word},
      UnifiedAllocatorReady H addresses mem ext D.ctx base bump limit slots lists →
      Own.Rc.HeapOk H →
      Rt.placeNatArgs D.ctx mem ns = some (ws, mem') →
      ∀ i < 8, mem'.bytes (D.ctx - 48 + UInt64.ofNat i) = mem.bytes (D.ctx - 48 + UInt64.ofNat i)
  | [], _, _, _, _, _, _, _, _, _, _, hp, _, _ => by
    simp only [Rt.placeNatArgs, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨_, rfl⟩ := hp
    rfl
  | n :: ns, H, addresses, mem, mem', ext, bump, slots, ws, ready, hHok, hp, i, hi => by
    unfold Rt.placeNatArgs at hp
    cases h1 : Rt.placeNatArg D.ctx mem n with
    | none => simp [h1] at hp
    | some p =>
      obtain ⟨w, m1⟩ := p
      simp only [h1] at hp
      cases h2 : Rt.placeNatArgs D.ctx m1 ns with
      | none => simp [h2] at hp
      | some q =>
        obtain ⟨ws', m2⟩ := q
        simp only [h2, Option.some.injEq, Prod.mk.injEq] at hp
        obtain ⟨rfl, rfl⟩ := hp
        unfold Rt.placeNatArg at h1
        cases hw : Rt.natWord n with
        | some w0 =>
          simp only [hw, Option.some.injEq, Prod.mk.injEq] at h1
          obtain ⟨rfl, rfl⟩ := h1
          exact placeNatArgs_budget hD hempty ready hHok h2 i hi
        | none =>
          simp only [hw] at h1
          have hge : Own.natCellMin ≤ n := Nat.le_of_not_lt fun hlt => by
            rw [Rt.Proof.natWord_of_lt hlt] at hw; cases hw
          obtain ⟨cls, -, rfl, -, slots1, ready1⟩ := Rt.placeLeaf_ready ready hHok hempty hge h1
          have hHok1 := Rt.heapOk_alloc_natBody hHok n
          have hb2 := placeNatArgs_budget hD hempty ready1 hHok1 h2 i hi
          have hb1 := placeLeaf_budget hD ready h1 hi
          exact hb2.trans hb1

end PlaceCongr

/-! ## Section 4: Initial Heap, Export Lookup, and `cellsReps` -/

section CellsSetup

variable {config : Rt.Config} {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
  {P : Cfg.Rc.Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
  {ll : ListLayout} {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
  {functions : List Lir.Func} {lowered : Cfg.Rc.Public.Lowered}

/-- **`cx_init` under `Driver.Ok`** leaves `CellsHeapState` on the empty heap `{}` and `InitPost`
for `D.lirMem`. -/
theorem cells_init_ready
    (accepted : Cfg.Rc.ArrayInline.lowerPublic config F bodies P borrows uniqs ll true slow =
      .ok lowered)
    (pairs : List (Nat × Cfg.Fun))
    {D : Driver} {textSize : Nat} (hD : D.Ok textSize) :
    ∃ left initialized base limit,
      (∀ clock, Lir.eval { lowered.runtime.program with main := lowered.runtime.init }
        clock [D.size, D.budget] D.lirMem D.ctx = .ok ([left], initialized)) ∧
      Rt.Proof.InitPost D.ctx D.budget D.lirMem initialized ∧
      CellsHeapState P pairs ({} : Own.Heap true) (fun _ => none) initialized (fun _ => 0) []
        D.ctx base base limit D.size.toNat [] (fun _ => []) :=
  CellsHeapState.init accepted pairs (X86.Driver.regionOk hD) (X86.Driver.lirRegion hD)

/-- Lookup of `cx_init` and its index bound in an accepted cells `lowerPublic`. -/
theorem cells_lowerPublic_init
    (accepted : Cfg.Rc.ArrayInline.lowerPublic config F bodies P borrows uniqs ll true slow =
      .ok lowered) :
    lowered.runtime.program.funcs[lowered.runtime.init]? = some Rt.Procs.cxInit ∧
      lowered.runtime.init < lowered.runtime.program.funcs.size := by
  have h := cells_accepted_init accepted
  exact ⟨h, (Array.getElem?_eq_some_iff.mp h).1⟩

/-- Lookup of the `i`-th `placedExport` in `lowered.runtime.program`. -/
theorem cells_lowerPublic_placedExport
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (accepted : Cfg.Rc.ArrayInline.lowerPublic config F bodies P borrows uniqs ll true slow =
      .ok lowered)
    {i : Nat} {root : Fir.FunId} {sym : String}
    (hi : (Cfg.Rc.ArrayInline.cellsUserRoots slow (Spec.rootsOf config P))[i]? = some (root, sym))
    {sourceFunction : Fir.Fun} (sourceLookup : F.fun? root = some sourceFunction) :
    let rs := Cfg.Rc.ArrayInline.cellsUserRoots slow (Spec.rootsOf config P)
    let pfn := (cellsBase P functions main ll).funcs.size + rs.length + i
    lowered.runtime.program.funcs[pfn]? =
      some (Cfg.Rc.NatCells.placedExport root sourceFunction.params.length sym) ∧
    pfn < lowered.runtime.program.funcs.size := by
  dsimp only
  obtain ⟨hprog, -, -, -, -⟩ := cells_lowerPublic_exact adm accepted
  have hszInst := cellsBase_inst_size F P borrows slow functions main ll
  obtain ⟨cfd, _, hcfd, -, -, hparamsEq, -⟩ := adm.consumed_source sourceLookup
  have harityEq : rootArity (consumed P pairs) root = sourceFunction.params.length := by
    simp [rootArity, hcfd, hparamsEq]
  have hlt : i < (Cfg.Rc.ArrayInline.cellsUserRoots slow (Spec.rootsOf config P)).length :=
    (List.getElem?_eq_some_iff.mp hi).1
  have hget : lowered.runtime.program.funcs[(cellsBase P functions main ll).funcs.size +
      (Cfg.Rc.ArrayInline.cellsUserRoots slow (Spec.rootsOf config P)).length + i]? =
      some (Cfg.Rc.NatCells.placedExport root sourceFunction.params.length sym) := by
    rw [hprog, Array.getElem?_append_right (by rw [hszInst]; omega), hszInst, List.getElem?_toArray]
    have hidx :
        (cellsBase P functions main ll).funcs.size +
          (Cfg.Rc.ArrayInline.cellsUserRoots slow (Spec.rootsOf config P)).length + i -
          (cellsBase P functions main ll).funcs.size =
        (Cfg.Rc.ArrayInline.cellsUserRoots slow (Spec.rootsOf config P)).length + i := by omega
    rw [hidx, List.getElem?_append_left (by rw [cellsRootFuncs_length]; omega)]
    simp only [cellsRootFuncs, Cfg.Rc.NatCells.wrapRoots, Array.empty_append, Array.toList_append]
    rw [List.getElem?_append_right (by rw [List.length_map]; exact Nat.le_add_right _ _)]
    simp only [List.length_map, Nat.add_sub_cancel_left, List.getElem?_map, hi, Option.map_some]
    exact congrArg (fun n => some (Cfg.Rc.NatCells.placedExport root n sym)) harityEq
  exact ⟨hget, (Array.getElem?_eq_some_iff.mp hget).1⟩

/-- `Recheck.NatCells.cellsReps` assigns `[.word, .word]` to `cx_init`. -/
theorem cellsObj_cellsReps_init
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (accepted : Cfg.Rc.ArrayInline.lowerPublic config F bodies P borrows uniqs ll true slow =
      .ok lowered) :
    Recheck.NatCells.cellsReps lowered lowered.runtime.init = some [.word, .word] := by
  obtain ⟨-, -, hroots, hinit, hdrop⟩ := cells_lowerPublic_exact adm accepted
  have hlen : functions.length = (layoutOf P).sourceCount := adm.lowered.2
  have hltBase : (layoutOf P).init < (cellsBase P functions main ll).funcs.size := by
    simp only [cellsBase, Lir.Program.splitCriticalEdges_eq, Array.size_map,
      Cfg.Rc.ArrayInline.finishProgram_funcs_size, Cfg.Rc.ArrayNative.rawProgram,
      List.size_toArray, List.length_append, List.length_cons, List.length_nil,
      arrWrappers_length, arrProcedures_length, Layout.init, Layout.incProc, hlen]
    omega
  have hnoRoot : lowered.runtime.roots.any (·.1 ≤ lowered.runtime.init) = false := by
    rw [hroots, hinit, List.any_eq_false]
    intro p hp
    simp only [Cfg.Rc.NatCells.wrappedRoots, List.mem_map] at hp
    obtain ⟨⟨_, j⟩, _, rfl⟩ := hp
    simp only [decide_eq_true_eq]
    intro hle
    exact Nat.lt_irrefl _
      (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hltBase (Nat.le_add_right _ _)) hle)
  have hneDrop : (lowered.runtime.init == lowered.drop) = false := by
    rw [beq_eq_false_iff_ne, hinit, hdrop]
    exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hltBase (Nat.le_add_right _ _))
  unfold Recheck.NatCells.cellsReps
  rw [hnoRoot]
  simp only [Bool.false_eq_true, ↓reduceIte, Cfg.Rc.Public.Lowered.reps, Rt.Lowered.reps,
    hneDrop, beq_self_eq_true, ↓reduceIte]

/-- `Recheck.NatCells.cellsReps` assigns `List.replicate arity .word` to the `i`-th
`placedExport`. -/
theorem cellsObj_cellsReps_placedExport
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (accepted : Cfg.Rc.ArrayInline.lowerPublic config F bodies P borrows uniqs ll true slow =
      .ok lowered)
    {i : Nat} {root : Fir.FunId} {sym : String}
    (hi : (Cfg.Rc.ArrayInline.cellsUserRoots slow (Spec.rootsOf config P))[i]? = some (root, sym))
    {sourceFunction : Fir.Fun} (sourceLookup : F.fun? root = some sourceFunction) :
    let rs := Cfg.Rc.ArrayInline.cellsUserRoots slow (Spec.rootsOf config P)
    let pfn := (cellsBase P functions main ll).funcs.size + rs.length + i
    Recheck.NatCells.cellsReps lowered pfn =
      some (List.replicate sourceFunction.params.length .word) := by
  dsimp only
  obtain ⟨-, -, hroots, -, -⟩ := cells_lowerPublic_exact adm accepted
  obtain ⟨hget, -⟩ := cells_lowerPublic_placedExport adm accepted hi sourceLookup
  let rs := Cfg.Rc.ArrayInline.cellsUserRoots slow (Spec.rootsOf config P)
  let base := (cellsBase P functions main ll).funcs.size
  have hlt : i < rs.length := (List.getElem?_eq_some_iff.mp hi).1
  have hne : rs ≠ [] := fun h => by rw [h] at hlt; simp at hlt
  obtain ⟨r0, rs', hrs⟩ : ∃ r0 rs', rs = r0 :: rs' := by
    cases hrs0 : rs with
    | nil => exact absurd hrs0 hne
    | cons r0 rs' => exact ⟨r0, rs', rfl⟩
  have hany : lowered.runtime.roots.any (·.1 ≤ base + rs.length + i) = true := by
    rw [List.any_eq_true]
    refine ⟨(base, r0.2), ?_, by
      simp only [decide_eq_true_eq]
      exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)⟩
    rw [hroots]
    change (base, r0.2) ∈ Cfg.Rc.NatCells.wrappedRoots base rs
    rw [hrs]
    simp [Cfg.Rc.NatCells.wrappedRoots]
  unfold Recheck.NatCells.cellsReps
  rw [hany]
  simp only [↓reduceIte, hget, Option.map_some, Cfg.Rc.NatCells.placedExport, List.map_const',
    List.length_range]

end CellsSetup

/-! ## Section 5: Master `LinkedAt.callBig` Simulation & Refinement -/

/-- Heterogeneous-clock version of `Sem.Sim.bind_const`: `hab` may use a different clock map than
`hcd` because `a` is constant across all clocks. -/
private theorem sim_bind_const_any {α β γ δ : Type} {R : α → β → Prop} {R' : γ → δ → Prop}
    {f₁ f₂ : Nat → Nat} {a : Nat → Result α} {v₀ : α} (ha : ∀ k, a k = .ok v₀)
    {b : Nat → Result β} (hb : ClockMono b) (hab : Sim R f₁ a b)
    {c : Nat → Result γ} {d : β → Nat → Result δ}
    (hd : ∀ w, ClockMono (d w)) (hcd : ∀ w, R v₀ w → Sim R' f₂ c (d w)) :
    Sim R' f₂ c (fun k => (b k).bind fun w => d w k) where
  forward k hk := by
    obtain ⟨k₀, hr⟩ := hab.forward 0 (by rw [ha]; simp)
    rw [ha] at hr
    generalize hb₀ : b k₀ = t at hr
    cases hr with
    | resource fl => exact ⟨k₀, by rw [hb₀]; exact .resource fl⟩
    | ok hR =>
      rename_i w
      obtain ⟨k₁, hr₁⟩ := (hcd w hR).forward k hk
      by_cases hd₁ : d w k₁ = .timeout
      · rw [hd₁] at hr₁
        rcases hr₁.of_timeout with h | h
        · exact absurd h hk
        · exact ⟨0, by rw [h]; exact .stuck⟩
      · refine ⟨max k₀ k₁, ?_⟩
        have hbK : b (max k₀ k₁) = .ok w := by
          rw [hb (Nat.le_max_left _ _) (by rw [hb₀]; simp), hb₀]
        rw [hbK, Result.bind_ok, hd w (Nat.le_max_right _ _) hd₁]
        exact hr₁
  timeout k hk := by
    obtain ⟨k₀, hr⟩ := hab.forward 0 (by rw [ha]; simp)
    rw [ha] at hr
    by_cases hbk : b k = .timeout
    · exact .inl (by rw [hbk]; rfl)
    · generalize hb₀ : b k₀ = t at hr
      have hne : t ≠ .timeout := by cases hr <;> simp
      have heq : b k = t := hb₀ ▸ hb.eq_of_ne_timeout hbk (hb₀ ▸ hne)
      cases hr with
      | resource fl => exact .inr ⟨fl, by rw [heq]; rfl⟩
      | ok hR =>
        rename_i w
        rw [heq, Result.bind_ok]
        exact (hcd w hR).timeout k hk

section MasterCallBig

variable {config : Rt.Config} {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
  {P : Cfg.Rc.Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
  {ll : ListLayout} {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
  {functions : List Lir.Func} {lowered : Cfg.Rc.Public.Lowered}

/-- **Master `LinkedAt.callBig` simulation**, parameterized by the backend simulations of
`cx_init` and the root's `placedExport` (instantiated below for both direct `Backend.emit` and
`OptReplay.optStage` + `Lir.Gc.compactExports`). -/
theorem cells_linkedAt_callBig_sim_of_eval
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (accepted : Cfg.Rc.ArrayInline.lowerPublic config F bodies P borrows uniqs ll true slow =
      .ok lowered)
    {i : Nat} {root : Fir.FunId} {sym : String}
    (hi : (Cfg.Rc.ArrayInline.cellsUserRoots slow (Spec.rootsOf config P))[i]? = some (root, sym))
    {sourceFunction : Fir.Fun}
    (entries : EntriesCover (cellsTablesOf F P pairs slow).slow
      (cellsPtrEqStage F P pairs borrows slow
        (Cfg.Rc.ArrayInline.cellsUserRoots slow (Spec.rootsOf config P))
        ((cellsBase P functions main ll).funcs.size +
          (Cfg.Rc.ArrayInline.cellsUserRoots slow (Spec.rootsOf config P)).length + i) ll)
      (ownTables (cellsTablesOf F P pairs slow).base) (ArrBodyCtorOk (arrTablesOf P pairs)))
    (exported : root ∈ F.exports) (huser : (Cfg.Rc.NatCells.userSet F slow).contains root = true)
    (sourceLookup : F.fun? root = some sourceFunction)
    {L : X86.LinkedAt} {r : X86.Linked.Root} {textSize : Nat}
    (hD : L.linked.driver.Ok textSize)
    (hsite : L.rootDriver.Ok textSize)
    {ns : List Nat} (arity : ns.length = sourceFunction.params.length)
    {backClock : Nat → Nat}
    (hsimInit : Sim (Lifted Backend.StackFinal) backClock
      (fun clock => Lir.eval { lowered.runtime.program with main := lowered.runtime.init }
        clock [L.linked.driver.size, L.linked.driver.budget] L.linked.driver.lirMem
        L.linked.driver.ctx)
      L.linked.initCall)
    (hsimPlaced : ∀ (ws : List X86.Word) (mem' : X86.Memory) (mBytes : X86.Word → UInt8),
      ws.length = sourceFunction.params.length →
      EntryBase (L.rootDriver.core ws mBytes) L.rootDriver.ret mem' L.rootDriver.ctx →
      Sim (Lifted Backend.StackFinal) backClock
        (fun clock => Lir.eval
          { lowered.runtime.program with
            main := (cellsBase P functions main ll).funcs.size +
              (Cfg.Rc.ArrayInline.cellsUserRoots slow (Spec.rootsOf config P)).length + i }
          clock ws mem' L.linked.driver.ctx)
        (L.rootCallWords r ws mBytes)) :
    Sim (CellsBigObsRel r.ty)
      (fun k => cellsPtrEqEntryClock F L.linked.driver.size.toNat lowered.runtime.program
        (backClock k))
      (fun clock => Fir.run F clock root (Fir.litArgs ns))
      (L.callBig r ns) := by
  let D := L.linked.driver
  obtain ⟨left, initialized, base, limit, hinit, hpost, heap0⟩ :=
    cells_init_ready accepted pairs hD
  have hmono : ∀ v : X86.Word × X86.Memory, ClockMono (fun k =>
      match X86.placeArgs D v.2.bytes ns with
      | none => .resource .heap
      | some (ws, m) => (L.rootCallWords r ws m.bytes k).map fun v' =>
          L.linked.observeBig r v'.1 v'.2) := by
    intro v
    cases X86.placeArgs D v.2.bytes ns with
    | none => exact ClockMono.const _
    | some p => exact ClockMono.bind (call_mono _ _ _ _ _) fun _ => ClockMono.const _
  refine sim_bind_const_any hinit (call_mono _ _ _ _ _) hsimInit hmono fun ⟨wv, mInit⟩ hl => ?_
  cases hpa : X86.placeArgs D mInit.bytes ns with
  | none => exact Sim.to_resource .heap
  | some p =>
    obtain ⟨ws, mPlaced⟩ := p
    unfold X86.placeArgs at hpa
    dsimp only at hpa
    split at hpa
    case isFalse => cases hpa
    case isTrue hguard =>
      obtain ⟨-, hbytesInit⟩ := Recheck.lifted_final hl
      let mFull : X86.Memory :=
        { bytes := mInit.bytes, readable := fun _ => true, writable := fun _ => true }
      have hagreeInit : ∀ a, D.inLir a = true → mFull.bytes a = initialized.bytes a := by
        intro a ha
        have hr : initialized.readable a = true := by rw [hpost.readable]; exact ha
        exact hbytesInit a (.inl hr)
      obtain ⟨mem', hplace', hrMem', hwMem', hagreePlaced⟩ :=
        placeNatArgs_bytes_congr hD hagreeInit hpa
      have hwsLen : ws.length = sourceFunction.params.length := by
        obtain ⟨vs, H', addresses', bump', slots', hpn, hwords, -⟩ := heap0.place hplace'
        have hlenVs : vs.length = sourceFunction.params.length := by
          have := placeNats_length ({} : Own.Heap true) ns
          rw [hpn] at this; exact this.trans arity
        exact hwords.length_eq.symm.trans hlenVs
      have hbudPlaced : ∀ j < 8,
          mPlaced.bytes (L.rootDriver.ctx - 48 + UInt64.ofNat j) =
            (L.rootDriver.budget >>> UInt64.ofNat (8 * j)).toUInt8 := by
        intro j hj
        have hctxEq : L.rootDriver.ctx = D.ctx := rfl
        have hbudEq : L.rootDriver.budget = D.budget := rfl
        rw [hctxEq, hbudEq]
        have h48 : D.inLir (D.ctx - 48 + UInt64.ofNat j) = true := by
          dsimp only [D]
          have haddr := hD.ctx48_addr hj
          have hmin := hD.minSize
          simp only [Driver.inLir, haddr, decide_eq_true_eq, Bool.and_eq_true]
          omega
        rw [hagreePlaced _ h48,
          placeNatArgs_budget hD (fun _ => rfl) heap0.arr.ready heap0.arr.ordered hplace' j hj]
        exact hpost.budget.bytes j hj
      have hbase : EntryBase (L.rootDriver.core ws mPlaced.bytes) L.rootDriver.ret mem'
          L.rootDriver.ctx := by
        have hr' : mem'.readable = L.rootDriver.inLir := hrMem'.trans hpost.readable
        have hw' : mem'.writable = L.rootDriver.inLir := hwMem'.trans hpost.writable
        exact X86.Driver.entryBase hsite ws hbudPlaced hr' hw'
          (fun x hx => (hagreePlaced x hx).symm)
      have hfront := cells_placedExport_public_sim adm accepted hi entries exported huser
        sourceLookup arity heap0 hplace'
      have hback := (hsimPlaced ws mem' mPlaced.bytes hwsLen hbase).and_source
        (P := fun v => Lir.SamePerms mem' v.2) fun k v hk => Lir.eval_perms hk
      have hcomp := Sem.Sim.comp (call_mono _ _ _ _ _) hfront hback
      have hmap := hcomp.map_right fun v' => L.linked.observeBig r v'.1 v'.2
      refine hmap.mono ?_
      rintro logical observed ⟨⟨w, m⟩, ⟨lirOut, hObs, hlift, hperm⟩, rfl⟩
      have hperm' : Lir.SamePerms D.lirMem lirOut.2 :=
        ⟨hperm.1.trans (hrMem'.trans hpost.readable),
         hperm.2.trans (hwMem'.trans hpost.writable)⟩
      exact cellsObservedOutput_linkedObserveBig (D := D) rfl hObs hlift hperm'

end MasterCallBig

/-! ## Section 6: Direct & Optimized+GC Backend Instantiations -/

section DirectAndOpt

variable {config : Rt.Config} {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
  {P : Cfg.Rc.Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
  {ll : ListLayout} {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
  {functions : List Lir.Func} {lowered : Cfg.Rc.Public.Lowered}

/-- **Direct backend `LinkedAt.callBig` simulation**: for an accepted cells `lowerPublic` emitted
through `Xv.Select.selectFor` + `Xv.Validate.run` + `Backend.emit` with `NatCells.cellsReps`,
`L.callBig r ns` simulates `Fir.run F clock root (Fir.litArgs ns)` for arbitrary-size `ns`
(with `ns.length ≤ 5`). -/
theorem cells_linkedAt_callBig_sim
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (accepted : Cfg.Rc.ArrayInline.lowerPublic config F bodies P borrows uniqs ll true slow =
      .ok lowered)
    {i : Nat} {root : Fir.FunId} {sym : String}
    (hi : (Cfg.Rc.ArrayInline.cellsUserRoots slow (Spec.rootsOf config P))[i]? = some (root, sym))
    {sourceFunction : Fir.Fun}
    (entries : EntriesCover (cellsTablesOf F P pairs slow).slow
      (cellsPtrEqStage F P pairs borrows slow
        (Cfg.Rc.ArrayInline.cellsUserRoots slow (Spec.rootsOf config P))
        ((cellsBase P functions main ll).funcs.size +
          (Cfg.Rc.ArrayInline.cellsUserRoots slow (Spec.rootsOf config P)).length + i) ll)
      (ownTables (cellsTablesOf F P pairs slow).base) (ArrBodyCtorOk (arrTablesOf P pairs)))
    (exported : root ∈ F.exports) (huser : (Cfg.Rc.NatCells.userSet F slow).contains root = true)
    (sourceLookup : F.fun? root = some sourceFunction)
    (hle5 : sourceFunction.params.length ≤ 5)
    {isa : Option Xv.Select.IsaTarget} {xv : Xv.VProgram} {outs : List Xv.Alloc.Output}
    {xl : Xv.LProgram} {bcfg : Backend.Config} {art : Backend.Artifact}
    (hs : Xv.Select.selectFor isa lowered.runtime.program = .ok xv)
    (hv : Xv.Validate.run bcfg.env xv outs = .ok xl)
    (he : Backend.emit xl bcfg = .ok art)
    (hapart : Backend.SymbolsApart art)
    (hreps : bcfg.reps = Recheck.NatCells.cellsReps lowered)
    {L : X86.LinkedAt} {r : X86.Linked.Root}
    (hobj : L.linked.object = art.object)
    (hinitSym : L.linked.init = Rt.Procs.initSymbol)
    (hrSym : r.symbol = Cfg.Rc.NatCells.placedSymbol sym)
    (hD : L.linked.driver.Ok art.encoded.text.size)
    (hsite : L.rootDriver.Ok art.encoded.text.size)
    {ns : List Nat} (arity : ns.length = sourceFunction.params.length) :
    Sim (CellsBigObsRel r.ty)
      (fun k => cellsPtrEqEntryClock F L.linked.driver.size.toNat lowered.runtime.program
        ((art.stacked.program.blocks.size + 1) * (2 * k + 1)))
      (fun clock => Fir.run F clock root (Fir.litArgs ns))
      (L.callBig r ns) := by
  let D := L.linked.driver
  obtain ⟨hinitF, -⟩ := cells_lowerPublic_init accepted
  obtain ⟨hpfnF, -⟩ := cells_lowerPublic_placedExport adm accepted hi sourceLookup
  obtain ⟨xi, hxi, hxic, -⟩ := Backend.xl_funcFor hs hv hinitF
  obtain ⟨xf, hxf, hxfc, -⟩ := Backend.xl_funcFor hs hv hpfnF
  have hinitReps : bcfg.reps lowered.runtime.init = some [.word, .word] := by
    rw [hreps]; exact cellsObj_cellsReps_init adm accepted
  have hpfnReps : bcfg.reps ((cellsBase P functions main ll).funcs.size +
      (Cfg.Rc.ArrayInline.cellsUserRoots slow (Spec.rootsOf config P)).length + i) =
      some (List.replicate sourceFunction.params.length .word) := by
    rw [hreps]; exact cellsObj_cellsReps_placedExport adm accepted hi sourceLookup
  have hsimInit : Sim (Lifted Backend.StackFinal)
      (fun k => (art.stacked.program.blocks.size + 1) * (2 * k + 1))
      (fun clock => Lir.eval { lowered.runtime.program with main := lowered.runtime.init }
        clock [D.size, D.budget] D.lirMem D.ctx)
      L.linked.initCall := by
    have hinv₀ : EntryInv { xl with main := lowered.runtime.init } bcfg.reps
        (D.core [D.size, D.budget] D.initBytes) D.ret [D.size, D.budget] D.lirMem D.ctx :=
      { toEntryBase := X86.Driver.entryBase_init hD _
        args := by
          show _ = wrapperArgs (mainReps { xl with main := lowered.runtime.init } bcfg.reps) _
          simp only [mainReps, hxi, Xv.Stacking.exportReps, hinitReps, Option.getD_some]
          rfl
        fit := by
          show ArgsFit (mainReps { xl with main := lowered.runtime.init } bcfg.reps) _
          simp only [mainReps, hxi, Xv.Stacking.exportReps, hinitReps, Option.getD_some]
          exact X86.Driver.argsFit_words _ }
    have h := Backend.call_sim_exportFor hs hv he hapart hxi hxic [D.size, D.budget] D.lirMem D.ctx
      (D.core [D.size, D.budget] D.initBytes) D.base D.ret D.flags hinv₀ hD.retOut
    show Sim _ _ _ (fun k => L.linked.initCall k)
    simpa only [X86.Linked.initCall, hobj, hinitSym] using h
  refine cells_linkedAt_callBig_sim_of_eval adm accepted hi entries exported huser sourceLookup
    hD hsite arity hsimInit fun ws mem' mBytes hwsLen hbase => ?_
  have hinv : EntryInv
      { xl with main := (cellsBase P functions main ll).funcs.size +
          (Cfg.Rc.ArrayInline.cellsUserRoots slow (Spec.rootsOf config P)).length + i }
      bcfg.reps (L.rootDriver.core ws mBytes) L.rootDriver.ret ws mem' L.rootDriver.ctx :=
    { toEntryBase := hbase
      args := by
        show ws = wrapperArgs (mainReps _ bcfg.reps) (L.rootDriver.core ws mBytes)
        simp only [mainReps, hxf, Xv.Stacking.exportReps, hpfnReps, Option.getD_some]
        rw [← hwsLen, wrapperArgs_words_replicate (by omega)]
      fit := by
        show ArgsFit (mainReps _ bcfg.reps) (L.rootDriver.core ws mBytes)
        simp only [mainReps, hxf, Xv.Stacking.exportReps, hpfnReps, Option.getD_some]
        exact argsFit_words_replicate _ _ }
  have h := Backend.call_sim_exportFor hs hv he hapart hxf hxfc ws mem' L.rootDriver.ctx
    (L.rootDriver.core ws mBytes) L.rootDriver.base L.rootDriver.ret L.rootDriver.flags
    hinv hsite.retOut
  show Sim _ _ (fun k => Lir.eval _ k ws mem' L.rootDriver.ctx)
    (fun k => L.rootCallWords r ws mBytes k)
  simpa only [X86.LinkedAt.rootCallWords, hobj, hrSym] using h

/-- **Direct backend `LinkedAt.callBig` behavioural refinement**. -/
theorem cells_linkedAt_callBig_refines
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (accepted : Cfg.Rc.ArrayInline.lowerPublic config F bodies P borrows uniqs ll true slow =
      .ok lowered)
    {i : Nat} {root : Fir.FunId} {sym : String}
    (hi : (Cfg.Rc.ArrayInline.cellsUserRoots slow (Spec.rootsOf config P))[i]? = some (root, sym))
    {sourceFunction : Fir.Fun}
    (entries : EntriesCover (cellsTablesOf F P pairs slow).slow
      (cellsPtrEqStage F P pairs borrows slow
        (Cfg.Rc.ArrayInline.cellsUserRoots slow (Spec.rootsOf config P))
        ((cellsBase P functions main ll).funcs.size +
          (Cfg.Rc.ArrayInline.cellsUserRoots slow (Spec.rootsOf config P)).length + i) ll)
      (ownTables (cellsTablesOf F P pairs slow).base) (ArrBodyCtorOk (arrTablesOf P pairs)))
    (exported : root ∈ F.exports) (huser : (Cfg.Rc.NatCells.userSet F slow).contains root = true)
    (sourceLookup : F.fun? root = some sourceFunction)
    (hle5 : sourceFunction.params.length ≤ 5)
    {isa : Option Xv.Select.IsaTarget} {xv : Xv.VProgram} {outs : List Xv.Alloc.Output}
    {xl : Xv.LProgram} {bcfg : Backend.Config} {art : Backend.Artifact}
    (hs : Xv.Select.selectFor isa lowered.runtime.program = .ok xv)
    (hv : Xv.Validate.run bcfg.env xv outs = .ok xl)
    (he : Backend.emit xl bcfg = .ok art)
    (hapart : Backend.SymbolsApart art)
    (hreps : bcfg.reps = Recheck.NatCells.cellsReps lowered)
    {L : X86.LinkedAt} {r : X86.Linked.Root}
    (hobj : L.linked.object = art.object)
    (hinitSym : L.linked.init = Rt.Procs.initSymbol)
    (hrSym : r.symbol = Cfg.Rc.NatCells.placedSymbol sym)
    (hD : L.linked.driver.Ok art.encoded.text.size)
    (hsite : L.rootDriver.Ok art.encoded.text.size)
    {ns : List Nat} (arity : ns.length = sourceFunction.params.length) :
    Sem.Behaviour.Refines (CellsBigObsRel r.ty)
      (Sem.behaviour fun clock => Fir.run F clock root (Fir.litArgs ns))
      (Sem.behaviour (L.callBig r ns)) :=
  (cells_linkedAt_callBig_sim adm accepted hi entries exported huser sourceLookup hle5
    hs hv he hapart hreps hobj hinitSym hrSym hD hsite arity).refines
    (Fir.run_mono F root (Fir.litArgs ns)) (L.callBig_mono r ns)

/-- **Optimized + GC backend `LinkedAt.callBig` simulation**: composes `OptReplay.optStage` and
`Lir.Gc.compactExports` with `Xv.Select.selectFor`, `Xv.Validate.run`, and `Backend.emit` using
`Lir.Gc.remapReps gcMap (Recheck.NatCells.cellsReps lowered)`. -/
theorem cells_opt_linkedAt_callBig_sim
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (accepted : Cfg.Rc.ArrayInline.lowerPublic config F bodies P borrows uniqs ll true slow =
      .ok lowered)
    {i : Nat} {root : Fir.FunId} {sym : String}
    (hi : (Cfg.Rc.ArrayInline.cellsUserRoots slow (Spec.rootsOf config P))[i]? = some (root, sym))
    {sourceFunction : Fir.Fun}
    (entries : EntriesCover (cellsTablesOf F P pairs slow).slow
      (cellsPtrEqStage F P pairs borrows slow
        (Cfg.Rc.ArrayInline.cellsUserRoots slow (Spec.rootsOf config P))
        ((cellsBase P functions main ll).funcs.size +
          (Cfg.Rc.ArrayInline.cellsUserRoots slow (Spec.rootsOf config P)).length + i) ll)
      (ownTables (cellsTablesOf F P pairs slow).base) (ArrBodyCtorOk (arrTablesOf P pairs)))
    (exported : root ∈ F.exports) (huser : (Cfg.Rc.NatCells.userSet F slow).contains root = true)
    (sourceLookup : F.fun? root = some sourceFunction)
    (hle5 : sourceFunction.params.length ≤ 5)
    {deny : Lir.Opt.CopyDeny} {optLir : Lir.Program} {trace : Lir.Opt.Trace}
    (ho : OptReplay.optStage deny (Recheck.NatCells.stubCellsProgram lowered.runtime.program)
      trace = .ok optLir)
    {isa : Option Xv.Select.IsaTarget} {xv : Xv.VProgram} {outs : List Xv.Alloc.Output}
    {xl : Xv.LProgram} {bcfg : Backend.Config} {art : Backend.Artifact}
    (hs : Xv.Select.selectFor isa (Lir.Gc.compactExports optLir).1 = .ok xv)
    (hv : Xv.Validate.run bcfg.env xv outs = .ok xl)
    (he : Backend.emit xl bcfg = .ok art)
    (hapart : Backend.SymbolsApart art)
    (hreps : bcfg.reps =
      Lir.Gc.remapReps (Lir.Gc.compactExports optLir).2 (Recheck.NatCells.cellsReps lowered))
    {L : X86.LinkedAt} {r : X86.Linked.Root}
    (hobj : L.linked.object = art.object)
    (hinitSym : L.linked.init = Rt.Procs.initSymbol)
    (hrSym : r.symbol = Cfg.Rc.NatCells.placedSymbol sym)
    (hD : L.linked.driver.Ok art.encoded.text.size)
    (hsite : L.rootDriver.Ok art.encoded.text.size)
    {ns : List Nat} (arity : ns.length = sourceFunction.params.length) :
    Sim (CellsBigObsRel r.ty)
      (fun k => cellsPtrEqEntryClock F L.linked.driver.size.toNat lowered.runtime.program
        (Lir.Opt.traceClock trace ((art.stacked.program.blocks.size + 1) * (2 * k + 1))))
      (fun clock => Fir.run F clock root (Fir.litArgs ns))
      (L.callBig r ns) := by
  let D := L.linked.driver
  let pfn := (cellsBase P functions main ll).funcs.size +
    (Cfg.Rc.ArrayInline.cellsUserRoots slow (Spec.rootsOf config P)).length + i
  obtain ⟨hinitF, hinitLt⟩ := cells_lowerPublic_init accepted
  obtain ⟨hpfnF, hpfnLt⟩ := cells_lowerPublic_placedExport adm accepted hi sourceLookup
  have hinitReach :
      (Lir.Gc.reachable (Lir.Gc.exportRoots lowered.runtime.program)
        lowered.runtime.program).contains lowered.runtime.init = true :=
    (Lir.Gc.reachable_spec _ _).2.1 _ (Lir.Gc.mem_exportRoots_of_sysvExport hinitF rfl) hinitLt
  have hpfnReach :
      (Lir.Gc.reachable (Lir.Gc.exportRoots lowered.runtime.program)
        lowered.runtime.program).contains pfn = true :=
    (Lir.Gc.reachable_spec _ _).2.1 _ (Lir.Gc.mem_exportRoots_of_sysvExport hpfnF rfl) hpfnLt
  have hinitF' :
      (Recheck.NatCells.stubCellsProgram lowered.runtime.program).funcs[lowered.runtime.init]? =
        some Rt.Procs.cxInit := by
    rw [Recheck.NatCells.stubCellsProgram, Lir.Gc.stubUnreachable_get_of_reached hinitReach, hinitF]
  have hpfnF' := hpfnF
  rw [← Lir.Gc.stubUnreachable_get_of_reached hpfnReach] at hpfnF'
  have hpfnF' : (Recheck.NatCells.stubCellsProgram lowered.runtime.program).funcs[pfn]? = _ :=
    hpfnF'
  have hinitLt' :
      lowered.runtime.init <
        (Recheck.NatCells.stubCellsProgram lowered.runtime.program).funcs.size := by
    rw [Recheck.NatCells.stubCellsProgram, Lir.Gc.stubUnreachable_size]
    exact hinitLt
  have hpfnLt' :
      pfn < (Recheck.NatCells.stubCellsProgram lowered.runtime.program).funcs.size := by
    rw [Recheck.NatCells.stubCellsProgram, Lir.Gc.stubUnreachable_size]
    exact hpfnLt
  obtain ⟨Gi, hGi, hGiconv, -⟩ := OptReplay.optStage_func ho hinitF'
  obtain ⟨Gp, hGp, hGpconv, -⟩ := OptReplay.optStage_func ho hpfnF'
  obtain ⟨init', Gi', hmapInit, hGi', hGi'conv, -⟩ :=
    Lir.Gc.compactExports_preserves_sysvExport hGi hGiconv
  obtain ⟨pfn', Gp', hmapPfn, hGp', hGp'conv, -⟩ :=
    Lir.Gc.compactExports_preserves_sysvExport hGp hGpconv
  obtain ⟨xi, hxi, hxic, -⟩ := Backend.xl_funcFor hs hv hGi'
  obtain ⟨xf, hxf, hxfc, -⟩ := Backend.xl_funcFor hs hv hGp'
  have hxiConv : xi.conv = .sysvExport Rt.Procs.initSymbol := hxic.trans hGi'conv
  have hxfConv : xf.conv = .sysvExport (Cfg.Rc.NatCells.placedSymbol sym) := hxfc.trans hGp'conv
  have hinitReps : bcfg.reps init' = some [.word, .word] := by
    rw [hreps]
    dsimp only [Lir.Gc.compactExports]
    rw [Lir.Gc.remapReps_at hmapInit]
    exact cellsObj_cellsReps_init adm accepted
  have hpfnReps : bcfg.reps pfn' = some (List.replicate sourceFunction.params.length .word) := by
    rw [hreps]
    dsimp only [Lir.Gc.compactExports]
    rw [Lir.Gc.remapReps_at hmapPfn]
    exact cellsObj_cellsReps_placedExport adm accepted hi sourceLookup
  have hsimInit : Sim (Lifted Backend.StackFinal)
      (fun k => Lir.Opt.traceClock trace ((art.stacked.program.blocks.size + 1) * (2 * k + 1)))
      (fun clock => Lir.eval { lowered.runtime.program with main := lowered.runtime.init }
        clock [D.size, D.budget] D.lirMem D.ctx)
      L.linked.initCall := by
    have hinv₀ : EntryInv { xl with main := init' } bcfg.reps
        (D.core [D.size, D.budget] D.initBytes) D.ret [D.size, D.budget] D.lirMem D.ctx :=
      { toEntryBase := X86.Driver.entryBase_init hD _
        args := by
          show _ = wrapperArgs (mainReps { xl with main := init' } bcfg.reps) _
          simp only [mainReps, hxi, Xv.Stacking.exportReps, hinitReps, Option.getD_some]
          rfl
        fit := by
          show ArgsFit (mainReps { xl with main := init' } bcfg.reps) _
          simp only [mainReps, hxi, Xv.Stacking.exportReps, hinitReps, Option.getD_some]
          exact X86.Driver.argsFit_words _ }
    have h := OptReplay.call_sim_export_optStage_gc ho hinitLt' hGi hGiconv hmapInit hs hv he hapart
      hxi hxiConv [D.size, D.budget] D.lirMem D.ctx (D.core [D.size, D.budget] D.initBytes)
      D.base D.ret D.flags hinv₀ hD.retOut
    have hev : ∀ clock,
        Lir.eval { Recheck.NatCells.stubCellsProgram lowered.runtime.program with
          main := lowered.runtime.init } clock [D.size, D.budget] D.lirMem D.ctx =
        Lir.eval { lowered.runtime.program with main := lowered.runtime.init }
          clock [D.size, D.budget] D.lirMem D.ctx :=
      fun clock => Lir.Gc.eval_stubUnreachable (fun _ => hinitReach) clock _ _ _
    show Sim _ _ _ (fun k => L.linked.initCall k)
    simpa only [X86.Linked.initCall, hobj, hinitSym, hev] using h
  refine cells_linkedAt_callBig_sim_of_eval adm accepted hi entries exported huser sourceLookup
    hD hsite arity hsimInit fun ws mem' mBytes hwsLen hbase => ?_
  have hinv : EntryInv { xl with main := pfn' } bcfg.reps (L.rootDriver.core ws mBytes)
      L.rootDriver.ret ws mem' L.rootDriver.ctx :=
    { toEntryBase := hbase
      args := by
        show ws = wrapperArgs (mainReps _ bcfg.reps) (L.rootDriver.core ws mBytes)
        simp only [mainReps, hxf, Xv.Stacking.exportReps, hpfnReps, Option.getD_some]
        rw [← hwsLen, wrapperArgs_words_replicate (by omega)]
      fit := by
        show ArgsFit (mainReps _ bcfg.reps) (L.rootDriver.core ws mBytes)
        simp only [mainReps, hxf, Xv.Stacking.exportReps, hpfnReps, Option.getD_some]
        exact argsFit_words_replicate _ _ }
  have h := OptReplay.call_sim_export_optStage_gc ho hpfnLt' hGp hGpconv hmapPfn hs hv he hapart
    hxf hxfConv ws mem' L.rootDriver.ctx (L.rootDriver.core ws mBytes) L.rootDriver.base
    L.rootDriver.ret L.rootDriver.flags hinv hsite.retOut
  have hev : ∀ clock,
      Lir.eval { Recheck.NatCells.stubCellsProgram lowered.runtime.program with main := pfn }
        clock ws mem' L.rootDriver.ctx =
      Lir.eval { lowered.runtime.program with main := pfn }
        clock ws mem' L.rootDriver.ctx :=
    fun clock => Lir.Gc.eval_stubUnreachable (fun _ => hpfnReach) clock _ _ _
  show Sim _ _ (fun k => Lir.eval _ k ws mem' L.rootDriver.ctx)
    (fun k => L.rootCallWords r ws mBytes k)
  simpa only [X86.LinkedAt.rootCallWords, hobj, hrSym, hev] using h

/-- **Optimized + GC backend `LinkedAt.callBig` behavioural refinement**. -/
theorem cells_opt_linkedAt_callBig_refines
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (accepted : Cfg.Rc.ArrayInline.lowerPublic config F bodies P borrows uniqs ll true slow =
      .ok lowered)
    {i : Nat} {root : Fir.FunId} {sym : String}
    (hi : (Cfg.Rc.ArrayInline.cellsUserRoots slow (Spec.rootsOf config P))[i]? = some (root, sym))
    {sourceFunction : Fir.Fun}
    (entries : EntriesCover (cellsTablesOf F P pairs slow).slow
      (cellsPtrEqStage F P pairs borrows slow
        (Cfg.Rc.ArrayInline.cellsUserRoots slow (Spec.rootsOf config P))
        ((cellsBase P functions main ll).funcs.size +
          (Cfg.Rc.ArrayInline.cellsUserRoots slow (Spec.rootsOf config P)).length + i) ll)
      (ownTables (cellsTablesOf F P pairs slow).base) (ArrBodyCtorOk (arrTablesOf P pairs)))
    (exported : root ∈ F.exports) (huser : (Cfg.Rc.NatCells.userSet F slow).contains root = true)
    (sourceLookup : F.fun? root = some sourceFunction)
    (hle5 : sourceFunction.params.length ≤ 5)
    {deny : Lir.Opt.CopyDeny} {optLir : Lir.Program} {trace : Lir.Opt.Trace}
    (ho : OptReplay.optStage deny (Recheck.NatCells.stubCellsProgram lowered.runtime.program)
      trace = .ok optLir)
    {isa : Option Xv.Select.IsaTarget} {xv : Xv.VProgram} {outs : List Xv.Alloc.Output}
    {xl : Xv.LProgram} {bcfg : Backend.Config} {art : Backend.Artifact}
    (hs : Xv.Select.selectFor isa (Lir.Gc.compactExports optLir).1 = .ok xv)
    (hv : Xv.Validate.run bcfg.env xv outs = .ok xl)
    (he : Backend.emit xl bcfg = .ok art)
    (hapart : Backend.SymbolsApart art)
    (hreps : bcfg.reps =
      Lir.Gc.remapReps (Lir.Gc.compactExports optLir).2 (Recheck.NatCells.cellsReps lowered))
    {L : X86.LinkedAt} {r : X86.Linked.Root}
    (hobj : L.linked.object = art.object)
    (hinitSym : L.linked.init = Rt.Procs.initSymbol)
    (hrSym : r.symbol = Cfg.Rc.NatCells.placedSymbol sym)
    (hD : L.linked.driver.Ok art.encoded.text.size)
    (hsite : L.rootDriver.Ok art.encoded.text.size)
    {ns : List Nat} (arity : ns.length = sourceFunction.params.length) :
    Sem.Behaviour.Refines (CellsBigObsRel r.ty)
      (Sem.behaviour fun clock => Fir.run F clock root (Fir.litArgs ns))
      (Sem.behaviour (L.callBig r ns)) :=
  (cells_opt_linkedAt_callBig_sim adm accepted hi entries exported huser sourceLookup hle5
    ho hs hv he hapart hreps hobj hinitSym hrSym hD hsite arity).refines
    (Fir.run_mono F root (Fir.litArgs ns)) (L.callBig_mono r ns)

/-! ### Unconditional `_of_none` Corollaries (`∀ op, slow.entry op = none`) -/

theorem cells_linkedAt_callBig_sim_of_none
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (accepted : Cfg.Rc.ArrayInline.lowerPublic config F bodies P borrows uniqs ll true slow =
      .ok lowered)
    (hnone : ∀ op, slow.entry op = none)
    {i : Nat} {root : Fir.FunId} {sym : String}
    (hi : (Cfg.Rc.ArrayInline.cellsUserRoots slow (Spec.rootsOf config P))[i]? = some (root, sym))
    {sourceFunction : Fir.Fun} (exported : root ∈ F.exports)
    (sourceLookup : F.fun? root = some sourceFunction)
    (hle5 : sourceFunction.params.length ≤ 5)
    {isa : Option Xv.Select.IsaTarget} {xv : Xv.VProgram} {outs : List Xv.Alloc.Output}
    {xl : Xv.LProgram} {bcfg : Backend.Config} {art : Backend.Artifact}
    (hs : Xv.Select.selectFor isa lowered.runtime.program = .ok xv)
    (hv : Xv.Validate.run bcfg.env xv outs = .ok xl)
    (he : Backend.emit xl bcfg = .ok art)
    (hapart : Backend.SymbolsApart art)
    (hreps : bcfg.reps = Recheck.NatCells.cellsReps lowered)
    {L : X86.LinkedAt} {r : X86.Linked.Root}
    (hobj : L.linked.object = art.object)
    (hinitSym : L.linked.init = Rt.Procs.initSymbol)
    (hrSym : r.symbol = Cfg.Rc.NatCells.placedSymbol sym)
    (hD : L.linked.driver.Ok art.encoded.text.size)
    (hsite : L.rootDriver.Ok art.encoded.text.size)
    {ns : List Nat} (arity : ns.length = sourceFunction.params.length) :
    Sim (CellsBigObsRel r.ty)
      (fun k => cellsPtrEqEntryClock F L.linked.driver.size.toNat lowered.runtime.program
        ((art.stacked.program.blocks.size + 1) * (2 * k + 1)))
      (fun clock => Fir.run F clock root (Fir.litArgs ns))
      (L.callBig r ns) :=
  cells_linkedAt_callBig_sim adm accepted hi (cellsEntriesCover_of_none hnone) exported
    (userSet_of_export exported fun op _ h => by rw [hnone op] at h; cases h)
    sourceLookup hle5 hs hv he hapart hreps hobj hinitSym hrSym hD hsite arity

theorem cells_linkedAt_callBig_refines_of_none
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (accepted : Cfg.Rc.ArrayInline.lowerPublic config F bodies P borrows uniqs ll true slow =
      .ok lowered)
    (hnone : ∀ op, slow.entry op = none)
    {i : Nat} {root : Fir.FunId} {sym : String}
    (hi : (Cfg.Rc.ArrayInline.cellsUserRoots slow (Spec.rootsOf config P))[i]? = some (root, sym))
    {sourceFunction : Fir.Fun} (exported : root ∈ F.exports)
    (sourceLookup : F.fun? root = some sourceFunction)
    (hle5 : sourceFunction.params.length ≤ 5)
    {isa : Option Xv.Select.IsaTarget} {xv : Xv.VProgram} {outs : List Xv.Alloc.Output}
    {xl : Xv.LProgram} {bcfg : Backend.Config} {art : Backend.Artifact}
    (hs : Xv.Select.selectFor isa lowered.runtime.program = .ok xv)
    (hv : Xv.Validate.run bcfg.env xv outs = .ok xl)
    (he : Backend.emit xl bcfg = .ok art)
    (hapart : Backend.SymbolsApart art)
    (hreps : bcfg.reps = Recheck.NatCells.cellsReps lowered)
    {L : X86.LinkedAt} {r : X86.Linked.Root}
    (hobj : L.linked.object = art.object)
    (hinitSym : L.linked.init = Rt.Procs.initSymbol)
    (hrSym : r.symbol = Cfg.Rc.NatCells.placedSymbol sym)
    (hD : L.linked.driver.Ok art.encoded.text.size)
    (hsite : L.rootDriver.Ok art.encoded.text.size)
    {ns : List Nat} (arity : ns.length = sourceFunction.params.length) :
    Sem.Behaviour.Refines (CellsBigObsRel r.ty)
      (Sem.behaviour fun clock => Fir.run F clock root (Fir.litArgs ns))
      (Sem.behaviour (L.callBig r ns)) :=
  cells_linkedAt_callBig_refines adm accepted hi (cellsEntriesCover_of_none hnone) exported
    (userSet_of_export exported fun op _ h => by rw [hnone op] at h; cases h)
    sourceLookup hle5 hs hv he hapart hreps hobj hinitSym hrSym hD hsite arity

theorem cells_opt_linkedAt_callBig_sim_of_none
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (accepted : Cfg.Rc.ArrayInline.lowerPublic config F bodies P borrows uniqs ll true slow =
      .ok lowered)
    (hnone : ∀ op, slow.entry op = none)
    {i : Nat} {root : Fir.FunId} {sym : String}
    (hi : (Cfg.Rc.ArrayInline.cellsUserRoots slow (Spec.rootsOf config P))[i]? = some (root, sym))
    {sourceFunction : Fir.Fun} (exported : root ∈ F.exports)
    (sourceLookup : F.fun? root = some sourceFunction)
    (hle5 : sourceFunction.params.length ≤ 5)
    {deny : Lir.Opt.CopyDeny} {optLir : Lir.Program} {trace : Lir.Opt.Trace}
    (ho : OptReplay.optStage deny (Recheck.NatCells.stubCellsProgram lowered.runtime.program)
      trace = .ok optLir)
    {isa : Option Xv.Select.IsaTarget} {xv : Xv.VProgram} {outs : List Xv.Alloc.Output}
    {xl : Xv.LProgram} {bcfg : Backend.Config} {art : Backend.Artifact}
    (hs : Xv.Select.selectFor isa (Lir.Gc.compactExports optLir).1 = .ok xv)
    (hv : Xv.Validate.run bcfg.env xv outs = .ok xl)
    (he : Backend.emit xl bcfg = .ok art)
    (hapart : Backend.SymbolsApart art)
    (hreps : bcfg.reps =
      Lir.Gc.remapReps (Lir.Gc.compactExports optLir).2 (Recheck.NatCells.cellsReps lowered))
    {L : X86.LinkedAt} {r : X86.Linked.Root}
    (hobj : L.linked.object = art.object)
    (hinitSym : L.linked.init = Rt.Procs.initSymbol)
    (hrSym : r.symbol = Cfg.Rc.NatCells.placedSymbol sym)
    (hD : L.linked.driver.Ok art.encoded.text.size)
    (hsite : L.rootDriver.Ok art.encoded.text.size)
    {ns : List Nat} (arity : ns.length = sourceFunction.params.length) :
    Sim (CellsBigObsRel r.ty)
      (fun k => cellsPtrEqEntryClock F L.linked.driver.size.toNat lowered.runtime.program
        (Lir.Opt.traceClock trace ((art.stacked.program.blocks.size + 1) * (2 * k + 1))))
      (fun clock => Fir.run F clock root (Fir.litArgs ns))
      (L.callBig r ns) :=
  cells_opt_linkedAt_callBig_sim adm accepted hi (cellsEntriesCover_of_none hnone) exported
    (userSet_of_export exported fun op _ h => by rw [hnone op] at h; cases h)
    sourceLookup hle5 ho hs hv he hapart hreps hobj hinitSym hrSym hD hsite arity

theorem cells_opt_linkedAt_callBig_refines_of_none
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (accepted : Cfg.Rc.ArrayInline.lowerPublic config F bodies P borrows uniqs ll true slow =
      .ok lowered)
    (hnone : ∀ op, slow.entry op = none)
    {i : Nat} {root : Fir.FunId} {sym : String}
    (hi : (Cfg.Rc.ArrayInline.cellsUserRoots slow (Spec.rootsOf config P))[i]? = some (root, sym))
    {sourceFunction : Fir.Fun} (exported : root ∈ F.exports)
    (sourceLookup : F.fun? root = some sourceFunction)
    (hle5 : sourceFunction.params.length ≤ 5)
    {deny : Lir.Opt.CopyDeny} {optLir : Lir.Program} {trace : Lir.Opt.Trace}
    (ho : OptReplay.optStage deny (Recheck.NatCells.stubCellsProgram lowered.runtime.program)
      trace = .ok optLir)
    {isa : Option Xv.Select.IsaTarget} {xv : Xv.VProgram} {outs : List Xv.Alloc.Output}
    {xl : Xv.LProgram} {bcfg : Backend.Config} {art : Backend.Artifact}
    (hs : Xv.Select.selectFor isa (Lir.Gc.compactExports optLir).1 = .ok xv)
    (hv : Xv.Validate.run bcfg.env xv outs = .ok xl)
    (he : Backend.emit xl bcfg = .ok art)
    (hapart : Backend.SymbolsApart art)
    (hreps : bcfg.reps =
      Lir.Gc.remapReps (Lir.Gc.compactExports optLir).2 (Recheck.NatCells.cellsReps lowered))
    {L : X86.LinkedAt} {r : X86.Linked.Root}
    (hobj : L.linked.object = art.object)
    (hinitSym : L.linked.init = Rt.Procs.initSymbol)
    (hrSym : r.symbol = Cfg.Rc.NatCells.placedSymbol sym)
    (hD : L.linked.driver.Ok art.encoded.text.size)
    (hsite : L.rootDriver.Ok art.encoded.text.size)
    {ns : List Nat} (arity : ns.length = sourceFunction.params.length) :
    Sem.Behaviour.Refines (CellsBigObsRel r.ty)
      (Sem.behaviour fun clock => Fir.run F clock root (Fir.litArgs ns))
      (Sem.behaviour (L.callBig r ns)) :=
  cells_opt_linkedAt_callBig_refines adm accepted hi (cellsEntriesCover_of_none hnone) exported
    (userSet_of_export exported fun op _ h => by rw [hnone op] at h; cases h)
    sourceLookup hle5 ho hs hv he hapart hreps hobj hinitSym hrSym hD hsite arity

end DirectAndOpt

end IxCC.Recheck.RcReplay

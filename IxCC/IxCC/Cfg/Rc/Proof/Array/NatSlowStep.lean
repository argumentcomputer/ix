import IxCC.Cfg.Rc.Proof.Array.BasicSteps
import IxCC.Cfg.Rc.Proof.Physical.Bridge.NatSlow
import IxCC.Own.Plain.Proof.Owned.Array

/-! # Unified-Heap Arbitrary-Precision `Nat` Primitive Step (Obligations O6 & O8 of lane `nat-rc`)

Proves the reference-counted arbitrary-precision `Nat` primitive binding step (O6) and unfused
comparison lemmas (O8) on the **unified (array) heap** (`UnifiedAllocatorReady`, `NatCell`),
keeping `Cfg/Rc/Proof/Physical/Bridge/ScalarSem.lean` (`RhsSim`) and `ScalarOutcomes.lean`
completely untouched for EP1 L5 compatibility:

* **Section 1 (`SlowCallRc` interface & `SlowPathForm`)**: field-for-field compatible with
  `IxCC.Link.SlowCallRc` (`0184c2bb3`), plus fast-path `RcPost.of_small`/`RcPost.of_bool`,
  `rcPost_slowPathForm` (proving `SlowCallRc.SlowPathForm` via `UnifiedAllocatorReady.natVal_of_natIn`),
  and `BoolValOk` linking `Rt.Proof.BoolsOk` + `Own.Plain.BoolPinsOk` to `boolVal`.
* **Section 2 (`ArrNatHeapCtorOk`)**: three-case unified heap compatibility admitting table
  constructors, boxed arrays, and dynamic natural leaf cells `Own.natBody n` (`n ≥ 2^63`), closed
  under every RC heap operation and `SlowHeapStep`.
* **Section 3 (Obligation O8)**: under `T.natSlow = Cfg.Rc.NatLower.slowOf E`, `fusedCompare`
  is identically `none`, `fusable` is identically `none`, `Fused` is empty, and `FusedDone` holds
  vacuously.
* **Section 4 (`OwnedState.slowHeapStep`)**: heap extension, zero-edge-delta (`edgeCount_eq`),
  exact count delta (`dynCount_eq`), `Balance`, `ReachablePreserved`, `PrivPreserved`, `Den`,
  `UniqVal`, and `OwnedState` transport across `SlowHeapStep` + `SlowResult` for all 16 `Nat`
  primitives under `Own.Plain.lamSig` (`PrimSig.bigNat`).
* **Section 5 (Obligation O6, `arrNat_prim_cursor_step`)**: executes `Cursor T P lp` on
  `.bind x (.fir (.prim op args)) :: tail` for all 16 `Nat` primitives via `primCode_nat_exec`
  and `SlowEntriesRc`, delivering updated `UnifiedAllocatorReady`, `ArrNatHeapCtorOk`, `FusedWords`,
  `EnvBounded`, `ArrFusedCtorOk`, and `HeapHistory`, with `FailsNoOvf` (zero `.natOverflow`) when
  all operand literals fit in tagged words (and `Sem.Fails` on literals `≥ 2^63` pending O13). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC.Rt IxCC.Rt.Proof IxCC.Rt.Lower IxCC.Rt.Rc IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array
open IxCC.Rt.BigNat (ProcSpec FailsNoOvf NatVal BoolVal)
open IxCC.Own IxCC.Own.Rc
open IxCC.Own.Plain (Ctx JCtx)

/-! ## Section 1: N3-Compatible `SlowCallRc` Interface & `SlowPathForm` -/

/-- **The heap after a slow call** (field-for-field match with `IxCC.Link.SlowHeapStep`):
`H'` is `H` with cells appended; every old cell is unchanged; every appended cell is dead except
the result's, which is appended (a fresh location). -/
structure SlowHeapStep (H H' : Own.Heap) (v : Own.RVal) : Prop where
  grow : H.size ≤ H'.size
  old : ∀ l, l < H.size → H'.cell? l = H.cell? l
  new : ∀ l, H.size ≤ l → l < H'.size → v = .loc l ∨ H'.cell? l = some .dead
  fresh : ∀ l, v = .loc l → H.size ≤ l

/-- **The result of a slow call** (exact match with `IxCC.Link.SlowResult`). -/
def SlowResult (H' : Own.Heap) (boolVal : Bool → Own.RVal) : Src.PrimResult → Own.RVal → Prop
  | .nat n, v =>
    Own.RVal.natIn H' v = some n ∧
      (n < Own.natCellMin → v = .lit (.nat n)) ∧
      (Own.natCellMin ≤ n → ∃ l, v = .loc l ∧ H'.cell? l = some (.live 1 .dyn (Own.natBody n)))
  | .bool b, v => v = boolVal b

/-- **The post-condition of a slow call** (exact match with `IxCC.Link.RcPost`). -/
def RcPost (H : Own.Heap) (addresses : AddressMap) (external : Nat → Nat)
    (context base limit : Lir.Word) (boolVal : Bool → Own.RVal) (r : Src.PrimResult)
    (mem' : X86.Memory) (w : Lir.Word) : Prop :=
  ∃ (H' : Own.Heap) (addresses' : AddressMap) (bump' : Lir.Word) (slots' : List Slot)
    (lists' : Nat → List Lir.Word) (v : Own.RVal),
    SlowHeapStep H H' v ∧ Own.Rc.HeapOk H' ∧
    (∀ l, l < H.size → addresses' l = addresses l) ∧
    UnifiedAllocatorReady H' addresses' mem' (fun k => external k + refsIn k [v])
      context base bump' limit slots' lists' ∧
    SlowResult H' boolVal r v ∧ valueWord addresses' v = some w

/-- **The pre-condition of a slow call** (exact match with `IxCC.Link.RcPre`). -/
structure RcPre (H : Own.Heap) (addresses : AddressMap) (mem : X86.Memory) (external : Nat → Nat)
    (context base bump limit : Lir.Word) (slots : List Slot) (lists : Nat → List Lir.Word)
    (args : List Own.RVal) (ns : List Nat) (ws : List Lir.Word) : Prop where
  ok : Own.Rc.HeapOk H
  ready : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists
  nats : Sem.Forall2 (fun v n => Own.RVal.natIn H v = some n) args ns
  words : Sem.Forall2 (fun v w => valueWord addresses v = some w) args ws

/-- **The slow call's contract on the reference-counted route** (exact match with
`IxCC.Link.SlowCallRc`). -/
def SlowCallRc (lp : Lir.Program) (g : Lir.FunId) (op : Lam.Prim) (boolVal : Bool → Own.RVal) :
    Prop :=
  ∀ (H : Own.Heap) (addresses : AddressMap) (mem : X86.Memory) (external : Nat → Nat)
    (context base bump limit : Lir.Word) (slots : List Slot) (lists : Nat → List Lir.Word)
    (args : List Own.RVal) (ns : List Nat) (ws : List Lir.Word) (r : Src.PrimResult),
    RcPre H addresses mem external context base bump limit slots lists args ns ws →
    op.sem ns = some r →
    ProcSpec lp g context ws mem (RcPost H addresses external context base limit boolVal r)

/-- Linked slow-call contracts for all 16 `Nat` primitive entries in `E`. -/
def SlowEntriesRc (lp : Lir.Program) (E : Cfg.Rc.NatLower.Entries) (boolVal : Bool → Own.RVal) :
    Prop :=
  ∀ op s, Cfg.Rc.NatLower.entryOf E op = some s → SlowCallRc lp s op boolVal

theorem SlowHeapStep.refl (H : Own.Heap) {v : Own.RVal} (himm : Own.Plain.ImmVal v) :
    SlowHeapStep H H v where
  grow := Nat.le_refl _
  old _ _ := rfl
  new _ h1 h2 := absurd h1 (by omega)
  fresh l h := absurd h (himm l)

theorem valueWord_of_immVal (addresses addresses' : AddressMap) {v : Own.RVal}
    (himm : Own.Plain.ImmVal v) : valueWord addresses' v = valueWord addresses v := by
  cases v with
  | loc l => exact absurd rfl (himm l)
  | lit l => cases l <;> rfl
  | ctor0 _ | erased => rfl

theorem refsIn_singleton_imm (k : Nat) {v : Own.RVal} (himm : Own.Plain.ImmVal v) :
    refsIn k [v] = 0 := by
  simp [refsIn, himm k]

/-- Fast-path `RcPost` for a small `Nat` immediate (`natWord n = some w`). -/
theorem RcPost.of_small {H : Own.Heap} {addresses : AddressMap} {mem : X86.Memory}
    {external : Nat → Nat} {context base bump limit : Lir.Word}
    {slots : List Slot} {lists : Nat → List Lir.Word} {boolVal : Bool → Own.RVal}
    (hok : Own.Rc.HeapOk H)
    (hready : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    {n : Nat} {w : Lir.Word} (hw : Rt.natWord n = some w) :
    RcPost H addresses external context base limit boolVal (.nat n) mem w := by
  have hlt : n < Own.natCellMin := by
    have := Rt.Proof.natWord_lt hw
    simpa [Own.natCellMin] using this
  have himm : Own.Plain.ImmVal (.lit (.nat n)) := fun _ h => by cases h
  refine ⟨H, addresses, bump, slots, lists, .lit (.nat n), SlowHeapStep.refl H himm, hok,
    fun _ _ => rfl, ?_, ?_, hw⟩
  · refine hready.congr_external ?_
    funext k; simp [refsIn]
  · exact ⟨rfl, fun _ => rfl, fun hge => absurd hlt (by omega)⟩

/-- Fast-path `RcPost` for a `Bool` immediate (`BoolVal tWord fWord b w`). -/
theorem RcPost.of_bool {H : Own.Heap} {addresses : AddressMap} {mem : X86.Memory}
    {external : Nat → Nat} {context base bump limit tWord fWord : Lir.Word}
    {slots : List Slot} {lists : Nat → List Lir.Word} {boolVal : Bool → Own.RVal}
    (hok : Own.Rc.HeapOk H)
    (hready : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (himm : ∀ b, Own.Plain.ImmVal (boolVal b))
    (hbword : ∀ b, valueWord addresses (boolVal b) = some (if b then tWord else fWord))
    {b : Bool} {w : Lir.Word} (hw : BoolVal tWord fWord b w) :
    RcPost H addresses external context base limit boolVal (.bool b) mem w := by
  refine ⟨H, addresses, bump, slots, lists, boolVal b, SlowHeapStep.refl H (himm b), hok,
    fun _ _ => rfl, ?_, rfl, ?_⟩
  · refine hready.congr_external ?_
    funext k; simp [refsIn_singleton_imm k (himm b)]
  · rw [hbword b]; exact congrArg some hw.symm

/-- **`RcPost` yields the slow path's `NatVal`/`BoolVal` form** (proves the content of
`IxCC.Link.SlowCallRc.SlowPathForm` via `UnifiedAllocatorReady.natVal_of_natIn`). -/
theorem rcPost_slowPathForm {H : Own.Heap} {addresses : AddressMap} {external : Nat → Nat}
    {context base limit tWord fWord : Lir.Word} {boolVal : Bool → Own.RVal}
    {r : Src.PrimResult} {mem' : X86.Memory} {w : Lir.Word}
    (himm : ∀ b, Own.Plain.ImmVal (boolVal b))
    (hbword : ∀ b, valueWord addresses (boolVal b) = some (if b then tWord else fWord))
    (hpost : RcPost H addresses external context base limit boolVal r mem' w) :
    match r with
    | .nat n => NatVal mem' n w
    | .bool b => BoolVal tWord fWord b w := by
  obtain ⟨H', addresses', bump', slots', lists', v, _, _, _, hready', hres, hvw⟩ := hpost
  cases r with
  | nat n => exact hready'.natVal_of_natIn hres.1 hvw
  | bool b =>
    subst hres
    rw [valueWord_of_immVal addresses addresses' (himm b), hbword b, Option.some.injEq] at hvw
    exact hvw.symm

/-- Canonical `Bool` value table compatibility: `boolVal b` is the fieldless constructor pinned
by `T.known.boolTrue`/`T.known.boolFalse`, held as `tWord`/`fWord` when `T.bools = some (tWord, fWord)`. -/
structure BoolValOk (T : Rt.Lower.Tables) (boolVal : Bool → Own.RVal) : Prop where
  imm : ∀ b, Own.Plain.ImmVal (boolVal b)
  ctor : ∀ b key info,
    (if b then T.known.boolTrue else T.known.boolFalse) = some key →
    Fir.CtorInfo.ofKey T.ctors key = some info →
    info.arity = 0 →
    boolVal b = .ctor0 info
  word : ∀ tWord fWord, T.bools = some (tWord, fWord) →
    ∀ addresses b, valueWord addresses (boolVal b) = some (if b then tWord else fWord)
  ctorOk : ∀ tWord fWord, T.bools = some (tWord, fWord) →
    ∀ b, ArrValueCtorOk T (boolVal b)

/-- Canonical `Bool` value function determined by lowering tables `T`. -/
def boolValOf (T : Rt.Lower.Tables) (b : Bool) : Own.RVal :=
  match (if b then T.known.boolTrue else T.known.boolFalse).bind (Fir.CtorInfo.ofKey T.ctors) with
  | some info => .ctor0 info
  | none => .erased

theorem boolValOf_imm (T : Rt.Lower.Tables) (b : Bool) : Own.Plain.ImmVal (boolValOf T b) := by
  unfold boolValOf
  cases (if b then T.known.boolTrue else T.known.boolFalse).bind (Fir.CtorInfo.ofKey T.ctors) <;>
    exact fun _ h => by cases h

theorem boolValOf_ok {F : Fir.Program} {T : Rt.Lower.Tables}
    (hctors : T.ctors = F.ctors) (hknown : T.known = F.known)
    (hbools : Rt.Proof.BoolsOk T) (hpins : Own.Plain.BoolPinsOk F) :
    BoolValOk T (boolValOf T) where
  imm := boolValOf_imm T
  ctor b key info hpin hinfo _ := by
    simp [boolValOf, hpin, hinfo]
  word tWord fWord htb addresses b := by
    obtain ⟨⟨kt, ct, hkt, hct, _, htt, rfl⟩, ⟨kf, cf, hkf, hcf, _, htf, rfl⟩⟩ := hbools tWord fWord htb
    cases b with
    | true =>
      have har : ct.arity = 0 := hpins true kt ct (hknown ▸ hkt) (hctors ▸ hct)
      simp [boolValOf, hkt, hct, valueWord, har, htt]
    | false =>
      have har : cf.arity = 0 := hpins false kf cf (hknown ▸ hkf) (hctors ▸ hcf)
      simp [boolValOf, hkf, hcf, valueWord, har, htf]
  ctorOk tWord fWord htb b := by
    obtain ⟨⟨kt, ct, hkt, hct, hnt, htt, _⟩, ⟨kf, cf, hkf, hcf, hnf, htf, _⟩⟩ := hbools tWord fWord htb
    cases b with
    | true =>
      have har : ct.arity = 0 := hpins true kt ct (hknown ▸ hkt) (hctors ▸ hct)
      have hkey : ct.key = kt := Rt.Proof.ofKey_key hct
      simp only [boolValOf, ↓reduceIte, hkt, Option.bind_some, hct, ArrValueCtorOk]
      exact Or.inl ⟨⟨by rw [hkey]; exact hct, by rw [hkey]; exact hnt, htt⟩,
        by simp [Fir.CtorInfo.fieldless, har]⟩
    | false =>
      have har : cf.arity = 0 := hpins false kf cf (hknown ▸ hkf) (hctors ▸ hcf)
      have hkey : cf.key = kf := Rt.Proof.ofKey_key hcf
      simp only [boolValOf, Bool.false_eq_true, ↓reduceIte, hkf, Option.bind_some, hcf, ArrValueCtorOk]
      exact Or.inl ⟨⟨by rw [hkey]; exact hcf, by rw [hkey]; exact hnf, htf⟩,
        by simp [Fir.CtorInfo.fieldless, har]⟩

/-! ## Section 2: Three-Case Unified Heap Compatibility (`ArrNatHeapCtorOk`) -/

/-- Three-case cell body compatibility on the unified arbitrary-precision `Nat` route:
a table-bound non-fieldless constructor, a non-empty boxed array, or a natural leaf cell
`Own.natBody n` (`n ≥ 2^63`). -/
def ArrNatBodyCtorOk (tables : RTables) (body : Own.Body) : Prop :=
  ArrBodyCtorOk tables body ∨ (∃ n, Own.natCellMin ≤ n ∧ body = Own.natBody n)

/-- Three-case heap compatibility for the unified arbitrary-precision `Nat` route. -/
def ArrNatHeapCtorOk (tables : RTables) (heap : Own.Heap) : Prop :=
  ∀ location refs mode body, heap.cell? location = some (.live refs mode body) →
    ArrNatBodyCtorOk tables body

theorem ArrNatHeapCtorOk.of_arrHeapCtorOk {tables : RTables} {heap : Own.Heap}
    (h : ArrHeapCtorOk tables heap) : ArrNatHeapCtorOk tables heap :=
  fun l rc m b hc => Or.inl (h l rc m b hc)

theorem arrNatHeapCtorOk_empty (tables : RTables) : ArrNatHeapCtorOk tables {} :=
  fun _ _ _ _ hc => by simp [Own.Heap.cell?] at hc

theorem ArrNatHeapCtorOk.sameBodies {tables : RTables} {H H' : Own.Heap}
    (before : ArrNatHeapCtorOk tables H) (same : Own.Rc.SameBodies H H') :
    ArrNatHeapCtorOk tables H' := by
  intro l rc m b cell
  have equal := same.2 l
  rw [cell] at equal
  cases old : H.cell? l with
  | none => simp [old, Own.Rc.body?] at equal
  | some c =>
    cases c with
    | dead => simp [old, Own.Rc.body?] at equal
    | live refs mode body =>
      simp only [old, Option.bind_some, Own.Rc.body?, Option.some.injEq] at equal
      subst body
      exact before l refs mode b old

theorem ArrNatHeapCtorOk.changeCount {tables : RTables} {H H' : Own.Heap}
    (before : ArrNatHeapCtorOk tables H) {f : Nat → Option Nat} {value : Own.RVal}
    (effect : Own.Rc.changeCount f H value = some H') : ArrNatHeapCtorOk tables H' :=
  before.sameBodies (Own.Rc.changeCount_sameBodies effect)

theorem ArrNatHeapCtorOk.free {tables : RTables} {H : Own.Heap}
    (before : ArrNatHeapCtorOk tables H) {l : Nat} (bound : l < H.size) :
    ArrNatHeapCtorOk tables (Own.Rc.setCell H l .dead) := by
  intro k refs mode body cell
  rw [Own.Rc.setCell_cell H l _ bound k] at cell
  by_cases equal : l = k
  · simp [equal] at cell
  · rw [ite_eq_right equal] at cell
    exact before k refs mode body cell

theorem ArrNatHeapCtorOk.alloc {tables : RTables} {H : Own.Heap} {body : Own.Body}
    (before : ArrNatHeapCtorOk tables H) (compatible : ArrNatBodyCtorOk tables body) :
    ArrNatHeapCtorOk tables (H.alloc .rc body).2 := by
  intro l refs mode b cell
  have bound := Own.Proof.cell?_some cell
  have size := Own.Proof.alloc_size .rc H body
  by_cases old : l < H.size
  · rw [(Own.Proof.Ext.alloc .rc H body).2 l old] at cell
    exact before l refs mode b cell
  · have equal : l = H.size := by omega
    subst l
    rw [Own.Proof.alloc_cell] at cell
    simp only [Own.AllocPol.mode, Option.some.injEq, Own.Cell.live.injEq] at cell
    rcases cell with ⟨rfl, rfl, rfl⟩
    exact compatible

theorem ArrNatHeapCtorOk.releaseOne {tables : RTables} {H H' : Own.Heap}
    {value : Own.RVal} {pending pending' : List Own.RVal} (before : ArrNatHeapCtorOk tables H)
    (effect : Own.Rc.releaseOne H value pending = some (H', pending')) :
    ArrNatHeapCtorOk tables H' := by
  cases value with
  | loc l =>
    cases cell : H.cell? l with
    | none => simp [Own.Rc.releaseOne, cell] at effect
    | some c =>
      cases c with
      | dead => simp [Own.Rc.releaseOne, cell] at effect
      | live refs mode body =>
        cases mode with
        | static =>
          simp only [Own.Rc.releaseOne, cell, Option.some.injEq, Prod.mk.injEq] at effect
          rcases effect with ⟨rfl, rfl⟩; exact before
        | dyn =>
          cases refs with
          | zero => simp [Own.Rc.releaseOne, cell] at effect
          | succ refs =>
            cases refs with
            | zero =>
              simp only [Own.Rc.releaseOne, cell, Option.some.injEq, Prod.mk.injEq] at effect
              rcases effect with ⟨rfl, rfl⟩
              exact before.free (Own.Proof.cell?_some cell)
            | succ refs =>
              simp only [Own.Rc.releaseOne, cell, Option.some.injEq, Prod.mk.injEq] at effect
              rcases effect with ⟨rfl, rfl⟩
              exact before.sameBodies (Own.Rc.sameBodies_set cell)
  | lit _ | ctor0 _ | erased =>
    simp only [Own.Rc.releaseOne, Option.some.injEq, Prod.mk.injEq] at effect
    rcases effect with ⟨rfl, rfl⟩; exact before

theorem ArrNatHeapCtorOk.dropAll {tables : RTables} (H : Own.Heap) (pending : List Own.RVal)
    {H' : Own.Heap} (before : ArrNatHeapCtorOk tables H)
    (hd : Own.Rc.dropAll H pending = some H') : ArrNatHeapCtorOk tables H' := by
  match pending with
  | [] => simp [Own.Rc.dropAll] at hd; subst hd; exact before
  | v :: ps =>
    rw [Own.Rc.dropAll] at hd
    cases hr : Own.Rc.releaseOne H v ps with
    | none => rw [hr] at hd; cases hd
    | some p =>
      rw [hr] at hd
      exact ArrNatHeapCtorOk.dropAll p.1 p.2 (before.releaseOne hr) hd
termination_by (Own.Rc.mass H, pending.length)
decreasing_by exact Own.Rc.releaseOne_decreases hr

/-- `ArrNatHeapCtorOk` is preserved across any `SlowHeapStep` + `SlowResult`: old cells are
unchanged, dead appended cells are skipped, and a fresh live result cell is `Own.natBody n`
with `Own.natCellMin ≤ n`. -/
theorem ArrNatHeapCtorOk.slowHeapStep {tables : RTables} {H H' : Own.Heap}
    {boolVal : Bool → Own.RVal} {r : Src.PrimResult} {v : Own.RVal}
    (before : ArrNatHeapCtorOk tables H)
    (hboolImm : ∀ b, Own.Plain.ImmVal (boolVal b))
    (step : SlowHeapStep H H' v)
    (hres : SlowResult H' boolVal r v) :
    ArrNatHeapCtorOk tables H' := by
  intro l rc m b hc
  by_cases hlt : l < H.size
  · rw [step.old l hlt] at hc
    exact before l rc m b hc
  · have hbound : l < H'.size := Own.Proof.cell?_some hc
    rcases step.new l (by omega) hbound with rfl | hdead
    · cases r with
      | bool b' =>
        exact absurd hres.symm (hboolImm b' l)
      | nat n =>
        by_cases hsmall : n < Own.natCellMin
        · have heq := hres.2.1 hsmall; cases heq
        · obtain ⟨l', hl', hc'⟩ := hres.2.2 (by omega)
          cases hl'
          rw [hc'] at hc
          simp only [Option.some.injEq, Own.Cell.live.injEq] at hc
          obtain ⟨-, -, rfl⟩ := hc
          exact Or.inr ⟨n, by omega, rfl⟩
    · rw [hdead] at hc; cases hc

/-! ## Section 3: Unfused Comparisons Under a Slow Path (Obligation O8) -/

/-- Under `T.natSlow = Cfg.Rc.NatLower.slowOf E`, no primitive is fused with a `Bool` switch. -/
theorem fusedCompare_slowOf_none {T : RTables} {E : Cfg.Rc.NatLower.Entries}
    (hslow : T.natSlow = Cfg.Rc.NatLower.slowOf E) (op : Lam.Prim) :
    Rt.Lower.fusedCompare T op = none := by
  cases op <;> simp [Rt.Lower.fusedCompare, hslow, Cfg.Rc.NatLower.slowOf, Rt.Lower.compareOf]

/-- Under `T.natSlow = Cfg.Rc.NatLower.slowOf E`, no block is fusable. -/
theorem fusable_slowOf_none {T : RTables} {E : Cfg.Rc.NatLower.Entries}
    (hslow : T.natSlow = Cfg.Rc.NatLower.slowOf E) (uses : Src.NatMap Nat) (b : Cfg.Block) :
    Rt.Lower.fusable T uses b = none := by
  unfold Rt.Lower.fusable
  split
  · simp [fusedCompare_slowOf_none hslow]
  · rfl

/-- Under `T.natSlow = Cfg.Rc.NatLower.slowOf E`, no variable is omitted as a fused comparison. -/
theorem fused_slowOf_false {T : RTables} {E : Cfg.Rc.NatLower.Entries}
    (hslow : T.natSlow = Cfg.Rc.NatLower.slowOf E) (fd : Cfg.Fun) (x : Nat) :
    ¬ Rt.Proof.Fused T fd x := by
  rintro ⟨_, _, _, _, _, _, _, _, _, hf, _⟩
  rw [fusable_slowOf_none hslow] at hf
  cases hf

/-- Under `T.natSlow = Cfg.Rc.NatLower.slowOf E`, `FusedDone` holds vacuously for every frame. -/
theorem fusedDone_slowOf {T : RTables} {E : Cfg.Rc.NatLower.Entries}
    (hslow : T.natSlow = Cfg.Rc.NatLower.slowOf E) (fd : Cfg.Fun) (b : Cfg.Block)
    (fr : Cfg.Frame) : Rt.Proof.FusedDone T fd b fr := by
  intro _ _ _ _ hf _
  rw [fusable_slowOf_none hslow] at hf
  cases hf

/-! ## Section 4: `SlowHeapStep` Ownership, Count, and `OwnedState` Transport -/

private theorem total_prefix_zero (f : Own.Cell → Nat) :
    ∀ (xs ys : List Own.Cell),
      xs.length ≤ ys.length →
      (∀ i, i < xs.length → ys[i]? = xs[i]?) →
      (∀ i, xs.length ≤ i → i < ys.length → ∀ c, ys[i]? = some c → f c = 0) →
      Own.Rc.total f ys = Own.Rc.total f xs
  | [], ys, _, _, htail => by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      have h0 : f y = 0 := htail 0 (Nat.zero_le _) (by simp) y rfl
      have hrest : Own.Rc.total f ys = 0 := ih (Nat.zero_le _) (fun i hi => by simp at hi)
        (fun i _ hi c hc =>
          htail (i + 1) (Nat.zero_le _) (by simpa using Nat.succ_lt_succ hi) c (by simpa using hc))
      simp [Own.Rc.total, h0, hrest]
  | x :: xs, [], hle, _, _ => by simp at hle
  | x :: xs, y :: ys, hle, hpre, htail => by
    have hxy : y = x := Option.some.inj (hpre 0 (by simp))
    subst hxy
    have ih := total_prefix_zero f xs ys (by simpa using hle)
      (fun i hi => by simpa using hpre (i + 1) (Nat.succ_lt_succ hi))
      (fun i hlo hhi c hc => htail (i + 1) (by simpa using Nat.succ_le_succ hlo)
        (by simpa using Nat.succ_lt_succ hhi) c (by simpa using hc))
    simp [Own.Rc.total, ih]

theorem SlowHeapStep.ext {H H' : Own.Heap} {v : Own.RVal} (step : SlowHeapStep H H' v) :
    Own.Proof.Ext H H' :=
  ⟨step.grow, step.old⟩

theorem SlowHeapStep.reachablePreserved {H H' : Own.Heap} {v : Own.RVal}
    (step : SlowHeapStep H H' v) (external : Nat → Nat) :
    Own.Plain.ReachablePreserved H H' external :=
  ⟨step.grow, fun l rc _ _ _ hc => ⟨rc, (step.old l (Own.Proof.cell?_some hc)).trans hc⟩⟩

theorem SlowHeapStep.loc_cell {H' : Own.Heap} {boolVal : Bool → Own.RVal}
    {r : Src.PrimResult} {l : Nat}
    (hboolImm : ∀ b, Own.Plain.ImmVal (boolVal b))
    (hres : SlowResult H' boolVal r (.loc l)) :
    ∃ n, r = .nat n ∧ Own.natCellMin ≤ n ∧ H'.cell? l = some (.live 1 .dyn (Own.natBody n)) := by
  cases r with
  | bool b => exact absurd hres.symm (hboolImm b l)
  | nat n =>
    by_cases hlt : n < Own.natCellMin
    · have := hres.2.1 hlt; cases this
    · obtain ⟨l', hl', hc'⟩ := hres.2.2 (by omega)
      cases hl'
      exact ⟨n, rfl, by omega, hc'⟩

/-- Appended cells in a `SlowHeapStep` are either dead or a natural leaf cell `Own.natBody n`,
so every heap edge count `edgeCount` is strictly unchanged. -/
theorem SlowHeapStep.edgeCount_eq {H H' : Own.Heap} {boolVal : Bool → Own.RVal}
    {r : Src.PrimResult} {v : Own.RVal}
    (hboolImm : ∀ b, Own.Plain.ImmVal (boolVal b))
    (step : SlowHeapStep H H' v) (hres : SlowResult H' boolVal r v) (k : Nat) :
    Own.Rc.edgeCount H' k = Own.Rc.edgeCount H k := by
  unfold Own.Rc.edgeCount
  refine total_prefix_zero (Own.Rc.fieldRefs k) H.cells.toList H'.cells.toList
    (by simpa [Own.Heap.size] using step.grow)
    (fun i hi => by
      have := step.old i (by simpa [Own.Heap.size] using hi)
      simpa [Own.Heap.cell?] using this)
    (fun i hlo hhi c hc => ?_)
  have hc' : H'.cell? i = some c := by simpa [Own.Heap.cell?] using hc
  rcases step.new i (by simpa [Own.Heap.size] using hlo) (by simpa [Own.Heap.size] using hhi) with
    rfl | hdead
  · obtain ⟨n, -, -, hlive⟩ := SlowHeapStep.loc_cell hboolImm hres
    rw [hlive] at hc'; cases hc'
    simp [Own.Rc.fieldRefs, Own.natBody, refsIn]
  · rw [hdead] at hc'; cases hc'
    rfl

/-- Dynamic reference counts increase by `refsIn k [v]` (i.e., `+1` at a fresh natural cell
location, `0` everywhere else). -/
theorem SlowHeapStep.dynCount_eq {H H' : Own.Heap} {boolVal : Bool → Own.RVal}
    {r : Src.PrimResult} {v : Own.RVal}
    (hboolImm : ∀ b, Own.Plain.ImmVal (boolVal b))
    (step : SlowHeapStep H H' v) (hres : SlowResult H' boolVal r v) (k : Nat) :
    Own.Rc.dynCount H' k = Own.Rc.dynCount H k + refsIn k [v] := by
  by_cases hlt : k < H.size
  · have hne : v ≠ .loc k := fun h => by have := step.fresh k h; omega
    simp only [Own.Rc.dynCount, step.old k hlt, refsIn, hne, ↓reduceIte, Nat.add_zero]
  · have hnone : H.cell? k = none := by
      simp [Own.Heap.cell?, Array.getElem?_eq_none (show H.cells.size ≤ k by
        simpa [Own.Heap.size] using Nat.le_of_not_lt hlt)]
    by_cases hlt' : k < H'.size
    · rcases step.new k (by omega) hlt' with rfl | hdead
      · obtain ⟨n, -, -, hlive⟩ := SlowHeapStep.loc_cell hboolImm hres
        simp [Own.Rc.dynCount, hnone, hlive, refsIn]
      · have hne : v ≠ .loc k := by
          intro h; subst h
          obtain ⟨_, -, -, hlive⟩ := SlowHeapStep.loc_cell hboolImm hres
          rw [hdead] at hlive; cases hlive
        simp [Own.Rc.dynCount, hnone, hdead, refsIn, hne]
    · have hnone' : H'.cell? k = none := by
        simp [Own.Heap.cell?, Array.getElem?_eq_none (show H'.cells.size ≤ k by
          simpa [Own.Heap.size] using Nat.le_of_not_lt hlt')]
      have hne : v ≠ .loc k := by
        intro h; subst h
        obtain ⟨_, -, -, hlive⟩ := SlowHeapStep.loc_cell hboolImm hres
        rw [hnone'] at hlive; cases hlive
      simp [Own.Rc.dynCount, hnone, hnone', refsIn, hne]

theorem SlowHeapStep.balance {H H' : Own.Heap} {boolVal : Bool → Own.RVal}
    {r : Src.PrimResult} {v : Own.RVal} {external : Nat → Nat} {pending : List Own.RVal}
    (hboolImm : ∀ b, Own.Plain.ImmVal (boolVal b))
    (step : SlowHeapStep H H' v) (hres : SlowResult H' boolVal r v)
    (hbal : Balance H external pending) :
    Balance H' external (v :: pending) := by
  intro k
  have hd := step.dynCount_eq hboolImm hres k
  have he := step.edgeCount_eq hboolImm hres k
  have hb := hbal k
  simp only [refsIn] at hd ⊢
  omega

theorem SlowHeapStep.privPreserved {H H' : Own.Heap} {boolVal : Bool → Own.RVal}
    {r : Src.PrimResult} {v : Own.RVal} {P : Nat → Prop}
    (hboolImm : ∀ b, Own.Plain.ImmVal (boolVal b))
    (step : SlowHeapStep H H' v) (hres : SlowResult H' boolVal r v)
    (hfacts : ∀ l, P l → l < H.size ∧ Own.Rc.edgeCount H l = 0) :
    Own.Plain.PrivPreserved H H' P :=
  fun l hl => ⟨step.old l (hfacts l hl).1, (step.edgeCount_eq hboolImm hres l).trans (hfacts l hl).2⟩

theorem SlowHeapStep.borrowVal {H H' : Own.Heap} {boolVal : Bool → Own.RVal}
    {r : Src.PrimResult} {v u : Own.RVal}
    (hboolImm : ∀ b, Own.Plain.ImmVal (boolVal b))
    (step : SlowHeapStep H H' v) (hres : SlowResult H' boolVal r v)
    (hb : Own.Plain.BorrowVal H u) : Own.Plain.BorrowVal H' u := by
  cases u with
  | loc k =>
    show 0 < Own.Rc.edgeCount H' k
    rw [step.edgeCount_eq hboolImm hres k]
    exact hb
  | lit _ | ctor0 _ | erased => trivial

theorem SlowHeapStep.asCtor {H H' : Own.Heap} {v u : Own.RVal} {K : Lam.Known}
    {key : Key.CtorKey} {fields : List Own.RVal}
    (step : SlowHeapStep H H' v) (hac : u.asCtor K H = some (key, fields)) :
    u.asCtor K H' = some (key, fields) := by
  cases u with
  | lit l =>
    rcases l with n | s
    · cases n <;> exact hac
    · exact hac
  | ctor0 _ | erased => exact hac
  | loc l =>
    cases hcl : H.cell? l with
    | none => simp [Own.RVal.asCtor, hcl] at hac
    | some c =>
      have hcl' : H'.cell? l = some c := (step.old l (Own.Proof.cell?_some hcl)).trans hcl
      simpa [Own.RVal.asCtor, hcl, hcl'] using hac

theorem SlowHeapStep.bounded_result {H' : Own.Heap} {boolVal : Bool → Own.RVal}
    {r : Src.PrimResult} {v : Own.RVal}
    (hboolImm : ∀ b, Own.Plain.ImmVal (boolVal b))
    (hres : SlowResult H' boolVal r v) : Own.Plain.Bounded H'.size v := by
  cases v with
  | lit _ | ctor0 _ | erased => trivial
  | loc l =>
    obtain ⟨_, -, -, hlive⟩ := SlowHeapStep.loc_cell hboolImm hres
    exact Own.Proof.cell?_some hlive

theorem SlowHeapStep.ctorOk_result {T : RTables} {H' : Own.Heap} {boolVal : Bool → Own.RVal}
    {r : Src.PrimResult} {v : Own.RVal}
    (hbok : ∀ b, r = .bool b → ArrValueCtorOk T (boolVal b))
    (hres : SlowResult H' boolVal r v) : ArrValueCtorOk T v := by
  cases r with
  | nat n =>
    by_cases hlt : n < Own.natCellMin
    · rw [hres.2.1 hlt]; trivial
    · obtain ⟨l, rfl, _⟩ := hres.2.2 (by omega); trivial
  | bool b =>
    rw [hres]; exact hbok b rfl

/-- **`OwnedState` transport across a `Nat` primitive `SlowHeapStep` + `SlowResult`**:
handles all 16 `Nat` primitives (both `Nat`-returning `addUniqOwn` and `Bool`-returning
`setImmUniq`), producing the updated `OwnedState`, the exact `holdRoots` relation matching
`RcPost`, and `ReachablePreserved`/`PrivPreserved`. -/
theorem ownedState_slowHeapStep {F : Fir.Program} {T : RTables}
    {functions : Own.Plain.Signatures} {H H' : Own.Heap} {external : Nat → Nat}
    {live : List Fir.Var} {Γ Γ' : Ctx} {ρf : Fir.Env} {ρo : Own.Env} {owned : List Own.RVal}
    {lex : Own.Plain.Joins} {Δ : JCtx} {Jf : List Fir.JEntry} {Jo : List Own.Plain.JEntry}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {retUniq : Bool}
    {priv : Nat → Prop} {slots : Src.NatMap Own.RVal} {slotVals : List Own.RVal}
    {boolVal : Bool → Own.RVal}
    (hctors : T.ctors = F.ctors) (hknown : T.known = F.known)
    (hpins : Own.Plain.BoolPinsOk F) (hbok : BoolValOk T boolVal)
    (st : Own.Plain.OwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs retUniq F.ctors F.known priv slots slotVals)
    {x : Fir.Var} (hx : x ∉ live)
    {op : Lam.Prim} {args : List Fir.Arg}
    (hpa : op.isArr = false) (hpw : op.isWord = false)
    (hc : Own.Plain.primStep Γ (Own.Plain.lamSig op args.length) x args = .ok Γ')
    {ns : List Nat} {ws : List Fir.Val} {r : Src.PrimResult} {logical : Fir.Val}
    (hws : Fir.evalArgs ρf args = some ws)
    (hnats : Fir.natArgs ws = some ns)
    (hsem : op.sem ns = some r)
    (heval : Fir.evalRhs F ρf (.prim op args) = .ok logical)
    {v : Own.RVal}
    (step : SlowHeapStep H H' v) (hres : SlowResult H' boolVal r v) :
    ∃ owned',
      Own.Plain.OwnedState functions H' external (live ++ [x]) Γ'
        (ρf.insert x logical) (ρo.insert x v) owned' lex Δ Jf Jo
        borrows uniqs retUniq F.ctors F.known priv slots slotVals ∧
      holdRoots external (owned' ++ slotVals) =
        (fun k => holdRoots external (owned ++ slotVals) k + refsIn k [v]) ∧
      Own.Plain.ReachablePreserved H H' external ∧
      Own.Plain.PrivPreserved H H' priv := by
  obtain ⟨Γ₁, _, htake, _, hΓ'⟩ := Own.Plain.primStep_ok hc
  have htakeEq : Γ₁ = Γ := by
    have hno : ∀ u ∈ (Own.Plain.lamSig op args.length).args, u ≠ .consume := fun u hu => by
      simp only [Own.Plain.lamSig, Own.Plain.PrimSig.bigNat] at hu
      rw [List.eq_of_mem_replicate hu]; exact fun h => by cases h
    rw [Own.Plain.takeConsumed_noConsume Γ args hno] at htake
    exact (Except.ok.inj htake).symm
  subst Γ₁
  have hmarkEq : Own.Plain.markImm Γ (Own.Plain.lamSig op args.length).args args = Γ :=
    Own.Plain.markImm_noImm Γ args (by simp [Own.Plain.lamSig, Own.Plain.PrimSig.bigNat])
  have hreach := step.reachablePreserved external
  have hprivLoc : Own.Plain.PrivPreserved H H' st.pre.localPriv :=
    step.privPreserved hbok.imm hres (fun l hl => st.pre.localPriv_facts hl)
  have pre' := st.pre.transport (fun _ _ hd => hd.ext step.ext)
    (fun _ hb => step.borrowVal hbok.imm hres hb) hreach
    (fun _ _ _ _ _ _ hac => step.asCtor hac) hprivLoc
  cases r with
  | nat n =>
    have hsi : Own.Plain.scalarImmResult op = false := Own.Plain.scalarImmResult_of_nat hsem hpw
    have hΓeq : Γ' = Γ.addUniqOwn x := by
      rw [hΓ', hmarkEq]
      simp [Own.Plain.lamSig, Own.Plain.PrimSig.bigNat, hsi, Own.Plain.bindResult]
    subst hΓeq
    have hlog : logical = .lit (.nat n) := by
      simp only [Fir.evalRhs, hws, Fir.primResult, hnats, hsem,
        Sem.Result.ok.injEq] at heval
      exact heval.symm
    subst hlog
    have hdenV : Own.Proof.Den H' v (.lit (.nat n)) := by
      by_cases hlt : n < Own.natCellMin
      · rw [hres.2.1 hlt]; exact Own.Proof.den_lit H' (.nat n)
      · obtain ⟨l, rfl, hlive⟩ := hres.2.2 (by omega)
        exact Own.Proof.den_natCell hlive (Own.natCell?_natBody n)
    have hbal' : Balance H' external ((v :: owned) ++ slotVals) :=
      step.balance hbok.imm hres st.counts
    have huniqV : Own.Plain.UniqVal F.ctors H' external ((v :: owned) ++ slotVals) v := by
      by_cases hlt : n < Own.natCellMin
      · rw [hres.2.1 hlt]; trivial
      · obtain ⟨l, rfl, hlive⟩ := hres.2.2 (by omega)
        have hge : H.size ≤ l := step.fresh l rfl
        have hcnt0 := st.counts l
        have hnoneH : H.cell? l = none := by
          simp [Own.Heap.cell?, Array.getElem?_eq_none (show H.cells.size ≤ l by
            simpa [Own.Heap.size] using hge)]
        have hdyn0 : Own.Rc.dynCount H l = 0 := by simp [Own.Rc.dynCount, hnoneH]
        rw [hdyn0] at hcnt0
        have hext0 : external l = 0 := by omega
        have hedge0 : Own.Rc.edgeCount H' l = 0 := by
          rw [step.edgeCount_eq hbok.imm hres l]; omega
        have hrefs0 : refsIn l (owned ++ slotVals) = 0 := by omega
        exact ⟨Own.natBody n, hlive, hext0, hedge0, by simp [refsIn, hrefs0]⟩
    have hnoPrivV : ∀ l, pre'.localPriv l → v ≠ .loc l := fun l hl hEq => by
      have hlt : l < H.size := (st.pre.localPriv_facts hl).1
      have hge : H.size ≤ l := step.fresh l hEq
      omega
    refine ⟨v :: owned, pre'.bindUniqOwned hx hdenV hbal' huniqV hnoPrivV, ?_, hreach,
      hprivLoc.mono (fun _ h => Or.inl h)⟩
    funext k; simp only [holdRoots, List.cons_append, refsIn_append, refsIn]; omega
  | bool b =>
    have hsi : Own.Plain.scalarImmResult op = true := by
      cases op with
      | natBeq | natBle | natBlt => rfl
      | word _ _ => simp [Lam.Prim.isWord] at hpw
      | arr _ => simp [Lam.Prim.isArr] at hpa
      | natAdd | natSub | natMul | natDiv | natMod | natLand | natLor | natXor
      | natPred | natPow | natGcd | natShl | natShr =>
        exact absurd hsem (Rt.Proof.sem_not_bool _ (by decide) ns b)
    have hΓeq : Γ' = Γ.setImmUniq x := by
      rw [hΓ', hmarkEq]
      simp [Own.Plain.lamSig, Own.Plain.PrimSig.bigNat, hsi, Own.Plain.bindResult]
    subst hΓeq
    have hprim : Fir.boolVal F b = some logical := by
      have h1 : Sem.Result.ofOption (Fir.boolVal F b) = .ok logical := by
        simpa [Fir.evalRhs, hws, Fir.primResult, Fir.arrResult_of_not_arr hpa, hnats, hsem] using heval
      exact Own.Plain.Result.ofOption_ok h1
    cases hpin : (if b then F.known.boolTrue else F.known.boolFalse) with
    | none => simp [Fir.boolVal, hpin] at hprim
    | some key =>
      simp only [Fir.boolVal, hpin, Fir.Program.ctorInfo?] at hprim
      cases hi : Fir.CtorInfo.ofKey F.ctors key with
      | none => simp [hi] at hprim
      | some info =>
        have har : info.arity = 0 := hpins b key info hpin hi
        simp only [hi, Option.map_some, Option.some.injEq] at hprim
        subst logical
        have hvEq : v = .ctor0 info :=
          hres.trans (hbok.ctor b key info (by rw [hknown]; exact hpin) (by rw [hctors]; exact hi) har)
        have himmV : Own.Plain.ImmVal v := hvEq ▸ (fun _ h => by cases h)
        have himmUniqV : Own.Plain.ImmUniq F.ctors v := by
          rw [hvEq]
          refine ⟨(fun _ h => by cases h), fun info' hi' => ?_⟩
          rw [Rt.Proof.ofKey_key hi] at hi'
          rw [hi] at hi'
          cases hi'; exact har
        have hdenV : Own.Proof.Den H' v (.ctor info []) := hvEq ▸ Own.Proof.den_ctor0 H' info
        have hbal' : Balance H' external (owned ++ slotVals) := by
          have hb := step.balance hbok.imm hres st.counts
          intro k
          have := hb k
          simp only [refsIn, himmV k, ↓reduceIte, Nat.zero_add] at this
          exact this
        refine ⟨owned, pre'.bindImmUniq hx hdenV himmUniqV hbal', ?_, hreach,
          hprivLoc.mono (fun _ h => Or.inl h)⟩
        funext k; simp [holdRoots, refsIn_singleton_imm k himmV]

/-! ## Section 5: O6 Unified Primitive Frame Step (`arrNat_prim_cursor_step`) -/

private theorem forall2_natIn_of_natArgsIn {H : Own.Heap} :
    ∀ {vs : List Own.RVal} {ns : List Nat},
      Own.Plain.natArgsIn H vs = some ns →
      Sem.Forall2 (fun v n => Own.RVal.natIn H v = some n) vs ns
  | [], ns, h => by simp [Own.Plain.natArgsIn] at h; subst h; exact .nil
  | v :: vs, ns, h => by
    unfold Own.Plain.natArgsIn at h
    cases hv : v.natIn H with
    | none => simp [hv] at h
    | some n =>
      cases hns : Own.Plain.natArgsIn H vs with
      | none => simp [hv, hns] at h
      | some ns' =>
        simp only [hv, hns, Option.some.injEq] at h
        subst ns
        exact .cons hv (forall2_natIn_of_natArgsIn hns)

private theorem listRel_to_forall2 {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, ListRel R xs ys → Sem.Forall2 R xs ys
  | _, _, .nil => .nil
  | _, _, .cons h hr => .cons h (listRel_to_forall2 hr)

private theorem listRel_natVal_of_pre {H : Own.Heap} {addresses : AddressMap} {mem : X86.Memory}
    {external : Nat → Nat} {context base bump limit : Lir.Word}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (hready : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists) :
    ∀ {vs : List Own.RVal} {ns : List Nat} {ws : List Lir.Word},
      Sem.Forall2 (fun v n => Own.RVal.natIn H v = some n) vs ns →
      ListRel (fun v w => valueWord addresses v = some w) vs ws →
      ListRel (NatVal mem) ns ws
  | [], [], [], .nil, .nil => .nil
  | _ :: _, _ :: _, _ :: _, .cons hn hns, .cons hw hws =>
    .cons (hready.natVal_of_natIn hn hw) (listRel_natVal_of_pre hready hns hws)

private theorem fusedWords_of_slowStep {addresses addresses' : AddressMap} {D : Nat → Prop}
    {bound sup size x : Nat} {source : Own.Env} {target target' : Lir.Env}
    {v : Own.RVal} {w : Lir.Word}
    (before : FusedWords addresses D bound source target)
    (hbound : Own.Plain.EnvBounded size source)
    (haddr : ∀ l, l < size → addresses' l = addresses l)
    (hsup : bound ≤ sup) (hreal : x < bound)
    (hvw : valueWord addresses' v = some w)
    (hx : target'[x]? = some w)
    (hframe : ∀ y, y < sup → y ≠ x → target'[y]? = target[y]?) :
    FusedWords addresses' D bound (source.insert x v) target' where
  dom {y u} hy := by
    rw [Src.NatMap.get?_insert] at hy
    split at hy
    · omega
    · exact before.dom hy
  word {y u} hy hnd := by
    by_cases hyx : y = x
    · subst hyx
      rw [Src.NatMap.get?_insert_self] at hy
      cases hy
      exact ⟨w, hvw, hx⟩
    · rw [Src.NatMap.get?_insert_ne _ _ hyx] at hy
      obtain ⟨wy, hvy, hreg⟩ := before.word hy hnd
      have hlt : y < bound := before.dom hy
      refine ⟨wy, ?_, (hframe y (by omega) hyx).trans hreg⟩
      have hbu := hbound y u hy
      cases u with
      | lit l => cases l <;> exact hvy
      | ctor0 _ | erased => exact hvy
      | loc l =>
        show addresses' l = some wy
        rw [haddr l hbu]
        exact hvy

private theorem natSlowCode_bools_irrel {f : Fir.FunId} {T : RTables} {s : Lir.FunId}
    {x : Nat} {op : Lam.Prim} {las : List Lir.Arg} {st st' : Rt.Lower.St}
    (hnone : T.bools = none)
    (hrun : (Rt.Lower.natSlowCode f T s x op las).run st = .ok ((), st')) :
    (Rt.Lower.natSlowCode f { T with bools := some (0, 0) } s x op las).run st = .ok ((), st') := by
  cases op <;> (rcases las with _ | ⟨la, _ | ⟨lb, _ | ⟨lc, las⟩⟩⟩) <;>
    try exact hrun
  all_goals
    simp [Rt.Lower.natSlowCode, hnone, throw, throwThe, MonadExceptOf.throw, StateT.lift,
      StateT.run, Functor.map, Except.map] at hrun

private theorem primitive_nat_bools_irrel {f : Fir.FunId} {T : RTables}
    {x : Nat} {op : Lam.Prim} {las : List Lir.Arg} {st st' : Rt.Lower.St}
    (hop : op = .natPow ∨ op = .natGcd)
    (hrun : (Rt.Lower.primitive f T x op las).run st = .ok ((), st')) :
    (Rt.Lower.primitive f { T with bools := some (0, 0) } x op las).run st = .ok ((), st') := by
  rcases hop with rfl | rfl <;> (rcases las with _ | ⟨la, _ | ⟨lb, _ | ⟨lc, las⟩⟩⟩) <;>
    exact hrun

private theorem primCode_nat_bools_irrel {f : Fir.FunId} {T : RTables} {E : Cfg.Rc.NatLower.Entries}
    (hslowTab : T.natSlow = Cfg.Rc.NatLower.slowOf E) (hnone : T.bools = none)
    {x : Nat} {op : Lam.Prim} {s : Lir.FunId} {las : List Lir.Arg} {st st' : Rt.Lower.St}
    (hentry : Cfg.Rc.NatLower.entryOf E op = some s)
    (hrun : (Rt.Lower.primCode f T x op las).run st = .ok ((), st')) :
    (Rt.Lower.primCode f { T with bools := some (0, 0) } x op las).run st = .ok ((), st') := by
  cases hso : Cfg.Rc.NatLower.slowOf E op with
  | some s' =>
    have h1 : (Rt.Lower.natSlowCode f T s' x op las).run st = .ok ((), st') := by
      simpa [Rt.Lower.primCode, hslowTab, hso] using hrun
    have h2 := natSlowCode_bools_irrel hnone h1
    simpa [Rt.Lower.primCode, hslowTab, hso] using h2
  | none =>
    have h1 : (Rt.Lower.primitive f T x op las).run st = .ok ((), st') := by
      simpa [Rt.Lower.primCode, hslowTab, hso] using hrun
    have hop : op = .natPow ∨ op = .natGcd := by
      cases op <;> simp [Cfg.Rc.NatLower.slowOf, Cfg.Rc.NatLower.entryOf] at hso hentry
      · exact Or.inl rfl
      · exact Or.inr rfl
    have h2 := primitive_nat_bools_irrel hop h1
    simpa [Rt.Lower.primCode, hslowTab, hso] using h2

private theorem entryOf_not_cmp_of_bools_none {f : Fir.FunId} {T : RTables}
    {E : Cfg.Rc.NatLower.Entries}
    (hslowTab : T.natSlow = Cfg.Rc.NatLower.slowOf E) (hnone : T.bools = none)
    {x : Nat} {op : Lam.Prim} {s : Lir.FunId} {las : List Lir.Arg} {st st' : Rt.Lower.St}
    (hentry : Cfg.Rc.NatLower.entryOf E op = some s)
    (hrun : (Rt.Lower.primCode f T x op las).run st = .ok ((), st'))
    {ns : List Nat} {b : Bool} (hsem : op.sem ns = some (.bool b)) : False := by
  cases op with
  | natBeq | natBle | natBlt =>
    simp only [Rt.Lower.primCode, hslowTab, Cfg.Rc.NatLower.slowOf] at hrun
    rcases las with _ | ⟨la, _ | ⟨lb, _ | ⟨lc, las⟩⟩⟩ <;>
      simp [Rt.Lower.natSlowCode, hnone, throw, throwThe, MonadExceptOf.throw, StateT.lift,
        StateT.run, Functor.map, Except.map] at hrun
  | word _ _ | arr _ =>
    simp [Cfg.Rc.NatLower.entryOf, Cfg.Rc.NatLower.slowOf] at hentry
  | natAdd | natSub | natMul | natDiv | natMod | natLand | natLor | natXor
  | natPred | natPow | natGcd | natShl | natShr =>
    exact Rt.Proof.sem_not_bool _ (by decide) ns b hsem

/-- **Obligation O6 (Unified-Heap `Nat` Primitive Cursor Step)**:
executes any of the 16 arbitrary-precision `Nat` primitives (`entryOf E op = some s`) from a
unified allocator-ready state (`UnifiedAllocatorReady` + `ArrNatHeapCtorOk`) through `primCode`
(inline fast/slow shapes via `natSlowCode`, plus `rt_nat_pow_big`/`rt_nat_gcd_big`) using
`SlowEntriesRc`.

On a literal operand `≥ 2^63` (`Rt.Lower.operands` returns `none`), `withOperands` fails cleanly
(`Sem.Fails`, pending O13); otherwise execution either completes with an updated `RcPost` state
or fails strictly with `FailsNoOvf` (zero `.natOverflow`). -/
theorem arrNat_prim_cursor_step
    {T : RTables} {E : Cfg.Rc.NatLower.Entries} {P : Cfg.Program} {lp : Lir.Program}
    {boolVal : Bool → Own.RVal}
    (hslowTab : T.natSlow = Cfg.Rc.NatLower.slowOf E)
    (hpow : lp.funcs[T.natPow]? = some (Rt.Procs.natPowBig E.pow))
    (hgcd : lp.funcs[T.natGcd]? = some (Rt.Procs.natGcdBig E.gcd))
    (hbok : BoolValOk T boolVal)
    (hslowAll : SlowEntriesRc lp E boolVal)
    {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun}
    (lookup : P.fun? source.fn = some fd)
    (cursor : Cursor T P lp source target)
    {H : Own.Heap} {addresses : AddressMap} {mem : X86.Memory} {external : Nat → Nat}
    {context base bump limit : Lir.Word} {slots : List Slot} {lists : Nat → List Lir.Word}
    (hHok : Own.Rc.HeapOk H)
    (hready : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hcompat : ArrNatHeapCtorOk T H)
    {bound : Nat}
    (words : FusedWords addresses (Rt.Proof.Fused T fd) bound source.env target.env)
    (hbound : Own.Plain.EnvBounded H.size source.env)
    (hctors : ArrFusedCtorOk T (Rt.Proof.Fused T fd) source.env)
    (hsupply : bound ≤ Rt.Proof.supOf fd)
    {x : Nat} {op : Lam.Prim} {s : Lir.FunId} {args : List Fir.Arg} {tail : List Cfg.Instr}
    (hentry : Cfg.Rc.NatLower.entryOf E op = some s)
    (head : source.rest = .bind x (.fir (.prim op args)) :: tail)
    (hreal : x < bound)
    {vs : List Own.RVal} {ns : List Nat} {r : Src.PrimResult}
    (hargs : Own.evalArgs source.env args = some vs)
    (hnats : Own.Plain.natArgsIn H vs = some ns)
    (hsem : op.sem ns = some r)
    (hrunning : target.dsts = []) (callers : List Lir.Frame) :
    (∃ charge after H' addresses' mem' bump' slots' lists' v,
        after.dsts = [] ∧
        Sem.Star (Lir.semStep lp)
          { mem, ctx := context, stack := target :: callers } charge
          { mem := mem', ctx := context, stack := after :: callers } ∧
        SlowHeapStep H H' v ∧ Own.Rc.HeapOk H' ∧ SlowResult H' boolVal r v ∧
        HeapHistory H.size addresses H'.size addresses' ∧
        UnifiedAllocatorReady H' addresses' mem' (fun k => external k + refsIn k [v])
          context base bump' limit slots' lists' ∧
        ArrNatHeapCtorOk T H' ∧
        Cursor T P lp { source with rest := tail, env := source.env.insert x v } after ∧
        FusedWords addresses' (Rt.Proof.Fused T fd) bound (source.env.insert x v) after.env ∧
        Own.Plain.EnvBounded H'.size (source.env.insert x v) ∧
        ArrFusedCtorOk T (Rt.Proof.Fused T fd) (source.env.insert x v)) ∨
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
    have hrawF : Rt.Lower.rawPrim T source.fn x op args = false := by
      cases op <;> simp [Rt.Lower.rawPrim, Cfg.Rc.NatLower.entryOf, Cfg.Rc.NatLower.slowOf] at hentry ⊢
    have hwo : (Rt.Lower.withOperands source.fn args (Rt.Lower.primCode source.fn T x op)).run st =
        .ok (true, next) := by
      simpa [Rt.Lower.instr, hrawF] using lowered
    rcases Rt.Proof.withOperands_run hwo with ⟨las, hop, -, hprimRun⟩ | ⟨-, hfalse, -⟩
    · have hlive : ∀ a ∈ args, Rt.Proof.LiveArg (Rt.Proof.Fused T fd) a :=
        fun a _ y _ => fused_slowOf_false hslowTab fd y
      obtain ⟨ws, hws, hvwList, hreads⟩ := fused_operands_words words hop hlive hargs
      have hnats2 := forall2_natIn_of_natArgsIn hnats
      have hnatVals := listRel_natVal_of_pre hready hnats2 hvwList
      have hpre : RcPre H addresses mem external context base bump limit slots lists vs ns ws :=
        ⟨hHok, hready, hnats2, listRel_to_forall2 hvwList⟩
      have hslowSpec : ProcSpec lp s context ws mem
          (RcPost H addresses external context base limit boolVal r) :=
        hslowAll op s hentry H addresses mem external context base bump limit slots lists
          vs ns ws r hpre hsem
      have hsupAll : bound ≤ st.fresh := Nat.le_trans hsupply hsup
      have hinit := arr_state_eq (mem := mem) (context := context) (callers := callers) hrunning
      have hexec : (∃ c ρl' mem' w,
          Sem.Star (Lir.semStep lp)
            (Lir.atState mem context source.fn (off + st.cur) st.acc.length target.env callers) c
            (Lir.atState mem' context source.fn (off + next.cur) next.acc.length ρl' callers) ∧
          RcPost H addresses external context base limit boolVal r mem' w ∧
          ρl'[x]? = some w ∧
          ∀ y, y < bound → y ≠ x → ρl'[y]? = target.env[y]?) ∨
        FailsNoOvf lp
          (Lir.atState mem context source.fn (off + st.cur) st.acc.length target.env callers) := by
        cases htb : T.bools with
        | some p =>
          obtain ⟨tWord, fWord⟩ := p
          refine primCode_nat_exec hF hH htb hslowTab hpow hgcd hentry hprimRun nextExt hl ho
            hsupAll hws hnatVals hreads hsem ?_ hslowSpec
          cases r with
          | nat n => exact fun _ hw => RcPost.of_small hHok hready hw
          | bool b => exact fun _ hw =>
              RcPost.of_bool hHok hready hbok.imm (hbok.word tWord fWord htb addresses) hw
        | none =>
          have hprimRun' := primCode_nat_bools_irrel hslowTab htb hentry hprimRun
          have hH' : Rt.Proof.Holds source.fn fnObj off starts C := hH
          refine primCode_nat_exec (T := { T with bools := some (0, 0) })
            hF hH' rfl hslowTab hpow hgcd hentry hprimRun' nextExt hl ho
            hsupAll hws hnatVals hreads hsem ?_ hslowSpec
          cases r with
          | nat n => exact fun _ hw => RcPost.of_small hHok hready hw
          | bool b => exact False.elim (entryOf_not_cmp_of_bools_none hslowTab htb hentry hprimRun hsem)
      rcases hexec with ⟨charge, ρl', mem', w, hstar, hpost, hrx, hframe⟩ | hfail
      · obtain ⟨H', addresses', bump', slots', lists', v,
          hstep, hHok', haddrOld, hready', hres, hvw⟩ := hpost
        let after : Lir.Frame :=
          { fn := source.fn, label := off + next.cur, pos := next.acc.length, env := ρl', dsts := [] }
        have hcompat' : ArrNatHeapCtorOk T H' :=
          hcompat.slowHeapStep hbok.imm hstep hres
        have hwords' : FusedWords addresses' (Rt.Proof.Fused T fd) bound
            (source.env.insert x v) ρl' :=
          fusedWords_of_slowStep words hbound haddrOld (Nat.le_refl _) hreal hvw hrx hframe
        have hbound' : Own.Plain.EnvBounded H'.size (source.env.insert x v) :=
          (hbound.mono hstep.grow).insert x (SlowHeapStep.bounded_result hbok.imm hres)
        have hctors' : ArrFusedCtorOk T (Rt.Proof.Fused T fd) (source.env.insert x v) := by
          refine hctors.bind x (SlowHeapStep.ctorOk_result (fun b hr => ?_) hres)
          cases htb : T.bools with
          | some p => exact hbok.ctorOk p.1 p.2 htb b
          | none => exact False.elim (entryOf_not_cmp_of_bools_none hslowTab htb hentry hprimRun (hr ▸ hsem))
        have hcursor' : Cursor T P lp { source with rest := tail, env := source.env.insert x v } after :=
          ⟨fd, block, fnObj, starts, off, C, next, stF,
            lookup, hblk, hF, hlay, hstart, hH, restLow, hC, hl', ho',
            Nat.le_trans hsup grows.fresh,
            ⟨pre ++ [.bind x (.fir (.prim op args))], by simpa using hbody⟩, rfl, rfl, rfl⟩
        have hstar' : Sem.Star (Lir.semStep lp)
            { mem, ctx := context, stack := target :: callers } charge
            { mem := mem', ctx := context, stack := after :: callers } := by
          rw [hinit, hfn, hlbl, hpos]
          exact hstar
        exact .inl ⟨charge, after, H', addresses', mem', bump', slots', lists', v,
          rfl, hstar', hstep, hHok', hres, ⟨hstep.grow, haddrOld⟩, hready', hcompat',
          hcursor', hwords', hbound', hctors'⟩
      · right
        rw [hinit, hfn, hlbl, hpos]
        exact hfail.toSemFails
    · cases hfalse
  · right
    rw [arr_state_eq hrunning, hfn, hlbl, hpos]
    exact instr_fails hF hH lowered hC ho mem target.env callers

end IxCC.Cfg.Rc.Proof.Array

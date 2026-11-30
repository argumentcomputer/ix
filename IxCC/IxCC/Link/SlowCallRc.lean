import IxCC.Link.InstrSim
import IxCC.Rt.BigNat.Proof
import IxCC.Rt.Rc.Array.Proof.NatCell
import IxCC.Rt.Rc.Array.Proof.UnifiedHeap
import IxCC.Own.Rc.Proof.Shape
import IxCC.Own.Plain.Proof.Environment

/-! # The slow call's contract on the reference-counted route (`IxCC.Link.SlowCallRc`)

Published for lane nat-rc's O6 (`primitive_result`: a primitive binding may allocate) as
"Interface: SlowCallRc" in `notes/nat-link.md`, and proved against lane nat-rc's O4 part 2 / O5
(`UnifiedAllocatorReady.natVal_of_natIn`) and `linkFir_instrLinked`.

A `Nat` primitive's slow path is a `Lir` call `.call [x] g ws` of the linked program's function
`g = slowFn base L op` (or the `natPowBig`/`natGcdBig` wrapper whose slow function it is). On the
reference-counted route a natural at or above `2^63` is a counted leaf cell `Own.natBody n` of the
**unified** (array-route) heap, held natively as a `NatCell` (a packed 64-bit limb array cell), so
the contract is stated over the unified heap's allocator-ready state, `UnifiedAllocatorReady`, and
`valueWord`:

* **`SlowCallRc lp g op boolVal`**: from any unified heap state (`Own.Rc.HeapOk H`,
  `UnifiedAllocatorReady H addresses mem external …`) with operand values `args` denoting naturals
  `ns` (`Own.RVal.natIn H`: literals or live natural cells) and held as the words `ws`
  (`valueWord addresses`), where the primitive is defined (`op.sem ns = some r`), entering `g` on
  `ws` is a `Rt.BigNat.ProcSpec` whose post is `RcPost`: it returns to any caller with `x` bound to
  a word `w`, or fails for a resource other than `natOverflow` (`FailsNoOvf`). No divergence: the
  contract is total, which is what `NatLib.TotalBig` pays for (D-N3-1).
* **`RcPost`**: the heap after (`SlowHeapStep`) is the old one with cells appended, every old cell
  unchanged (so the operands, which the callee only borrows, keep their counts) and every appended
  cell dead except the result's; the state is allocator-ready again with the caller holding one
  more reference, to the result (`external k + refsIn k [v]`); the address map is unchanged on old
  locations; and the result value `v` is the primitive's (`SlowResult`: a natural below `2^63` is
  the immediate literal, one at or above is a fresh natural cell with one reference; a `Bool` is the
  program's `Bool` value `boolVal b`), held as `w` (`valueWord`).

**Proved here:**
* **`SlowCallRc.fromUnit` / `SlowCallRc.fromLinkFir`**: derives `SlowCallsRc` for every entry from
  `linkFir` (`linkFir_instrLinked` + `boolVal_unit`), `CalleeRefinesRc`, `NatLib.Spec` (through
  `NatLib.spec_instr`), `NatLib.TotalBig`, and distinct pinned `Bool` keys.
* **`SlowCallRc.slowPathForm`**: `RcPost` yields `Rt.BigNat.NatVal mem' n w` (via
  `UnifiedAllocatorReady.natVal_of_natIn`) or `BoolVal tWord fWord b w` (when `boolVal` returns
  immediate values).
-/

set_option autoImplicit false

namespace IxCC.Link

open IxCC.Rt.Rc.Procs (AddressMap valueWord Slot)
open IxCC.Rt.Rc.Array (UnifiedAllocatorReady NatCell)
open IxCC.Rt.BigNat (ProcSpec FailsNoOvf NatVal BoolVal)
open IxCC.Own.Rc (refsIn)

/-- **The heap after a slow call**: `H'` is `H` with cells appended; every old cell is unchanged
(the borrowed operands keep their counts); every appended cell is dead, except the result's, which
is appended (a fresh location). -/
structure SlowHeapStep (H H' : Own.Heap) (v : Own.RVal) : Prop where
  grow : H.size ≤ H'.size
  old : ∀ l, l < H.size → H'.cell? l = H.cell? l
  new : ∀ l, H.size ≤ l → l < H'.size → v = .loc l ∨ H'.cell? l = some .dead
  fresh : ∀ l, v = .loc l → H.size ≤ l

/-- **The result of a slow call** for the primitive result `r`: a natural below `2^63` is the
immediate literal; one at or above is a natural cell with one reference (the caller's), holding
it; a `Bool` is the program's `Bool` value. -/
def SlowResult (H' : Own.Heap) (boolVal : Bool → Own.RVal) : Src.PrimResult → Own.RVal → Prop
  | .nat n, v =>
    Own.RVal.natIn H' v = some n ∧
      (n < Own.natCellMin → v = .lit (.nat n)) ∧
      (Own.natCellMin ≤ n → ∃ l, v = .loc l ∧ H'.cell? l = some (.live 1 .dyn (Own.natBody n)))
  | .bool b, v => v = boolVal b

/-- **The post-condition of a slow call** from the unified heap state `(H, addresses, external,
context, base, limit)`: a new state on the memory `mem'`, with the result `v` held as `w`. -/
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

/-- The pre-condition of a slow call: a unified heap state, and operands denoting naturals. -/
structure RcPre (H : Own.Heap) (addresses : AddressMap) (mem : X86.Memory) (external : Nat → Nat)
    (context base bump limit : Lir.Word) (slots : List Slot) (lists : Nat → List Lir.Word)
    (args : List Own.RVal) (ns : List Nat) (ws : List Lir.Word) : Prop where
  ok : Own.Rc.HeapOk H
  ready : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists
  nats : Sem.Forall2 (fun v n => Own.RVal.natIn H v = some n) args ns
  words : Sem.Forall2 (fun v w => valueWord addresses v = some w) args ws

/-- **The slow call's contract on the reference-counted route** (see the module note). -/
def SlowCallRc (lp : Lir.Program) (g : Lir.FunId) (op : Lam.Prim) (boolVal : Bool → Own.RVal) :
    Prop :=
  ∀ (H : Own.Heap) (addresses : AddressMap) (mem : X86.Memory) (external : Nat → Nat)
    (context base bump limit : Lir.Word) (slots : List Slot) (lists : Nat → List Lir.Word)
    (args : List Own.RVal) (ns : List Nat) (ws : List Lir.Word) (r : Src.PrimResult),
    RcPre H addresses mem external context base bump limit slots lists args ns ws →
    op.sem ns = some r →
    ProcSpec lp g context ws mem (RcPost H addresses external context base limit boolVal r)

/-- The contract for every slow-path function of the linked program (`slowFn base L`). -/
def SlowCallsRc (lp : Lir.Program) (base : Nat) (L : NatLib) (boolVal : Bool → Own.RVal) : Prop :=
  ∀ op e, L.entry op = some e → SlowCallRc lp (base + e) op boolVal

/-! ## Where it comes from -/

/-- The Own value a `Fir` value of a primitive result is held as on the RC route. -/
def FirResultRel (H' : Own.Heap) (boolVal : Bool → Own.RVal) (Q : Fir.Program) (vF : Fir.Val)
    (v : Own.RVal) : Prop :=
  ∃ r, primVal Q r = some vF ∧ SlowResult H' boolVal r v

/-- **The per-function refinement the whole-program theorems give** (lanes nat-own and nat-rc;
statement): for the `Lir` function `g` of the linked program, called on naturals from a unified
heap state, whenever `Q`'s function `g` answers under the instrumented semantics (`hook`, where a
big `Nat` primitive is a call), the call returns to the caller under `RcPost`'s heap discipline with
the value held as the answer, or fails for a resource other than `natOverflow`. -/
def CalleeRefinesRc (lp : Lir.Program) (g : Lir.FunId) (Q : Fir.Program) (hook : Instr.Hook)
    (boolVal : Bool → Own.RVal) : Prop :=
  ∀ (H : Own.Heap) (addresses : AddressMap) (mem : X86.Memory) (external : Nat → Nat)
    (context base bump limit : Lir.Word) (slots : List Slot) (lists : Nat → List Lir.Word)
    (args : List Own.RVal) (ns : List Nat) (ws : List Lir.Word) (k : Nat) (vF : Fir.Val),
    RcPre H addresses mem external context base bump limit slots lists args ns ws →
    Instr.run hook Q k g (natArgsOf ns) = .ok vF →
    ProcSpec lp g context ws mem fun mem' w =>
      ∃ (H' : Own.Heap) (addresses' : AddressMap) (bump' : Lir.Word) (slots' : List Slot)
        (lists' : Nat → List Lir.Word) (v : Own.RVal),
        SlowHeapStep H H' v ∧ Own.Rc.HeapOk H' ∧
        (∀ l, l < H.size → addresses' l = addresses l) ∧
        UnifiedAllocatorReady H' addresses' mem' (fun k => external k + refsIn k [v])
          context base bump' limit slots' lists' ∧
        FirResultRel H' boolVal Q vF v ∧ valueWord addresses' v = some w

/-- **`SlowCallRc` follows from the unit**: the linked route's per-function refinement for the
unit's entries, the instrumented link, `Bool` value preservation across renaming, distinct pinned
`Bool` keys in `Q`, `NatLib.Spec` (through `NatLib.spec_instr`) and `NatLib.TotalBig` give the
contract for every slow-path function. -/
def SlowCallRc.FromUnit : Prop :=
  ∀ (lp : Lir.Program) (P Q : Fir.Program) (L : NatLib) (κ : Key.CtorKey → Key.CtorKey)
    (boolVal : Bool → Own.RVal),
    FirLinked P L.prog Q κ → InstrLinked L Q P.size κ →
    (∀ b v, Fir.boolVal L.prog b = some v → Fir.boolVal Q b = some (v.relabel κ)) →
    Q.known.boolTrue ≠ Q.known.boolFalse →
    (∀ op e, L.entry op = some e → CalleeRefinesRc lp (P.size + e) Q (slowHookAt P.size L) boolVal) →
    L.Spec → L.TotalBig → SlowCallsRc lp P.size L boolVal

private theorem natArgsOf_relabel (κ : Key.CtorKey → Key.CtorKey) :
    ∀ ns : List Nat, (natArgsOf ns).map (Fir.Val.relabel κ) = natArgsOf ns
  | [] => rfl
  | _ :: ns => congrArg (Fir.Val.lit (.nat _) :: ·) (natArgsOf_relabel κ ns)

private theorem ctorInfo?_key {Q : Fir.Program} {c : Key.CtorKey} {ci : Fir.CtorInfo}
    (h : Q.ctorInfo? c = some ci) : ci.key = c := by
  unfold Fir.Program.ctorInfo? Fir.CtorInfo.ofKey at h
  cases hf : Q.ctors.find? (·.key == c) with
  | none => rw [hf] at h; cases h
  | some r =>
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    rfl

private theorem boolVal_ne_lit {Q : Fir.Program} {b : Bool} {l : Lam.Lit}
    (h : Fir.boolVal Q b = some (.lit l)) : False := by
  unfold Fir.boolVal at h
  cases hk : (if b then Q.known.boolTrue else Q.known.boolFalse) with
  | none => rw [hk] at h; cases h
  | some c =>
    rw [hk] at h
    simp only at h
    cases hc : Q.ctorInfo? c with
    | none => rw [hc] at h; cases h
    | some ci => rw [hc] at h; cases h

private theorem boolVal_inj {Q : Fir.Program} (hd : Q.known.boolTrue ≠ Q.known.boolFalse)
    {b₁ b₂ : Bool} {v : Fir.Val} (h₁ : Fir.boolVal Q b₁ = some v)
    (h₂ : Fir.boolVal Q b₂ = some v) : b₁ = b₂ := by
  have keyOf : ∀ b, Fir.boolVal Q b = some v →
      ∃ ci, v = .ctor ci [] ∧ (if b then Q.known.boolTrue else Q.known.boolFalse) = some ci.key := by
    intro b hb
    unfold Fir.boolVal at hb
    cases hk : (if b then Q.known.boolTrue else Q.known.boolFalse) with
    | none => rw [hk] at hb; cases hb
    | some c =>
      rw [hk] at hb
      simp only at hb
      cases hc : Q.ctorInfo? c with
      | none => rw [hc] at hb; cases hb
      | some ci =>
        rw [hc] at hb
        simp only [Option.map_some, Option.some.injEq] at hb
        exact ⟨ci, hb.symm, by rw [ctorInfo?_key hc]⟩
  obtain ⟨ci₁, hv₁, hk₁⟩ := keyOf b₁ h₁
  obtain ⟨ci₂, hv₂, hk₂⟩ := keyOf b₂ h₂
  have hci : ci₁ = ci₂ := by
    rw [hv₁] at hv₂
    injection hv₂
  subst hci
  cases b₁ <;> cases b₂
  · rfl
  · simp only [Bool.false_eq_true, ↓reduceIte] at hk₁
    simp only [↓reduceIte] at hk₂
    exact absurd (hk₂.trans hk₁.symm) hd
  · simp only [↓reduceIte] at hk₁
    simp only [Bool.false_eq_true, ↓reduceIte] at hk₂
    exact absurd (hk₁.trans hk₂.symm) hd
  · rfl

private theorem primVal_inj {Q : Fir.Program} (hd : Q.known.boolTrue ≠ Q.known.boolFalse)
    {r₁ r₂ : Src.PrimResult} {v : Fir.Val} (h₁ : primVal Q r₁ = some v)
    (h₂ : primVal Q r₂ = some v) : r₁ = r₂ := by
  cases r₁ with
  | nat n₁ =>
    simp only [primVal, Option.some.injEq] at h₁
    subst h₁
    cases r₂ with
    | nat n₂ =>
      simp only [primVal, Option.some.injEq, Fir.Val.lit.injEq, Lam.Lit.nat.injEq] at h₂
      exact congrArg Src.PrimResult.nat h₂.symm
    | bool b₂ => exact (boolVal_ne_lit h₂).elim
  | bool b₁ =>
    cases r₂ with
    | nat n₂ =>
      simp only [primVal, Option.some.injEq] at h₂
      subst h₂
      exact (boolVal_ne_lit h₁).elim
    | bool b₂ => exact congrArg Src.PrimResult.bool (boolVal_inj hd h₁ h₂)

private theorem primVal_relabel {U Q : Fir.Program} {κ : Key.CtorKey → Key.CtorKey}
    (hbools : ∀ b v, Fir.boolVal U b = some v → Fir.boolVal Q b = some (v.relabel κ))
    {r : Src.PrimResult} {v : Fir.Val} (h : primVal U r = some v) :
    primVal Q r = some (v.relabel κ) := by
  cases r with
  | nat n =>
    simp only [primVal, Option.some.injEq] at h
    subst h
    rfl
  | bool b => exact hbools b v h

/-- **Proof of `SlowCallRc.FromUnit`.** -/
theorem SlowCallRc.fromUnit : SlowCallRc.FromUnit := by
  intro lp P Q L κ boolVal _ hinstr hbools hdist href hspec htot op e he
  intro H addresses mem external context base bump limit slots lists args ns ws r hpre hsem
  obtain ⟨k, vU, hrunU, hpvU⟩ := NatLib.total_instr hspec htot op e ns r he hsem
  have hrefU := hinstr k e (natArgsOf ns)
  rw [hrunU, natArgsOf_relabel] at hrefU
  have hrunQ : Instr.run (slowHookAt P.size L) Q k (P.size + e) (natArgsOf ns) =
      .ok (vU.relabel κ) := by
    cases hq : Instr.run (slowHookAt P.size L) Q k (P.size + e) (natArgsOf ns) with
    | ok w =>
      rw [hq] at hrefU
      cases hrefU with
      | ok hr => exact congrArg Sem.Result.ok hr
    | resource f => exact absurd hq (Instr.run_ne_resource _ _ _ _ _ f)
    | timeout => rw [hq] at hrefU; cases hrefU
    | stuck => rw [hq] at hrefU; cases hrefU
    | trap => rw [hq] at hrefU; cases hrefU
  have hpvQ : primVal Q r = some (vU.relabel κ) := primVal_relabel hbools hpvU
  refine Rt.BigNat.ProcSpec.mono (href op e he H addresses mem external context base bump limit
      slots lists args ns ws k (vU.relabel κ) hpre hrunQ) ?_
  intro mem' w ⟨H', addresses', bump', slots', lists', v, hstep, hok', had, hready', hrel, hvw⟩
  obtain ⟨r', hpvQ', hres'⟩ := hrel
  have hr : r' = r := primVal_inj hdist hpvQ' hpvQ
  subst hr
  exact ⟨H', addresses', bump', slots', lists', v, hstep, hok', had, hready', hres', hvw⟩

/-- **`SlowCallsRc` directly from `linkFir`**: discharges `FirLinked`, `InstrLinked`, and `Bool`
preservation automatically from `linkFir P L.prog = .ok linked`. -/
theorem SlowCallRc.fromLinkFir {lp : Lir.Program} {P : Fir.Program} {L : NatLib}
    {linked : Linked} {boolVal : Bool → Own.RVal}
    (hlink : linkFir P L.prog = .ok linked)
    (hdist : P.known.boolTrue ≠ P.known.boolFalse)
    (href : ∀ op e, L.entry op = some e →
      CalleeRefinesRc lp (P.size + e) linked.prog (slowHookAt P.size L) boolVal)
    (hspec : L.Spec) (htot : L.TotalBig) :
    SlowCallsRc lp P.size L boolVal := by
  obtain ⟨_, _, _, hknown, hbool, _, _, _, hk, _, _⟩ := linkFir_parts hlink
  exact SlowCallRc.fromUnit lp P linked.prog L linked.key boolVal
    (linkFir_linked hlink) (linkFir_instrLinked hlink)
    (fun _ _ hv => boolVal_unit hk hknown hbool hv)
    (by rw [hk]; exact hdist) href hspec htot

/-! ## To `SlowPathEnv`'s form -/

private theorem valueWord_of_immVal (addresses addresses' : AddressMap) {v : Own.RVal}
    (himm : Own.Plain.ImmVal v) : valueWord addresses' v = valueWord addresses v := by
  cases v with
  | loc l => exact absurd rfl (himm l)
  | lit l => cases l <;> rfl
  | ctor0 _ | erased => rfl

/-- **`RcPost` gives the slow path's value form**: the result word is a `Rt.BigNat.NatVal` of the
natural (via `UnifiedAllocatorReady.natVal_of_natIn`, from lane nat-rc's O4 part 2), or the
program's immediate `Bool` word. -/
def SlowCallRc.SlowPathForm : Prop :=
  ∀ (H : Own.Heap) (addresses : AddressMap) (external : Nat → Nat) (context base limit : Lir.Word)
    (boolVal : Bool → Own.RVal) (r : Src.PrimResult) (mem' : X86.Memory) (w : Lir.Word)
    (tWord fWord : Lir.Word),
    (∀ b, Own.Plain.ImmVal (boolVal b)) →
    (∀ b, valueWord addresses (boolVal b) = some (if b then tWord else fWord)) →
    RcPost H addresses external context base limit boolVal r mem' w →
    match r with
    | .nat n => NatVal mem' n w
    | .bool b => BoolVal tWord fWord b w

/-- **Proof of `SlowCallRc.SlowPathForm`.** -/
theorem SlowCallRc.slowPathForm : SlowCallRc.SlowPathForm := by
  intro H addresses external context base limit boolVal r mem' w tWord fWord himm hbword hpost
  obtain ⟨H', addresses', bump', slots', lists', v, _, _, _, hready', hres, hvw⟩ := hpost
  cases r with
  | nat n => exact hready'.natVal_of_natIn hres.1 hvw
  | bool b =>
    subst hres
    rw [valueWord_of_immVal addresses addresses' (himm b), hbword b, Option.some.injEq] at hvw
    exact hvw.symm

end IxCC.Link

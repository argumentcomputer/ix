import IxCC.Link.Instr
import IxCC.Link.Fir
import IxCC.Rt.BigNat.Proof
import IxCC.Rt.Rc.Array.Proof.NatCell
import IxCC.Rt.Rc.Array.Proof.UnifiedHeap
import IxCC.Own.Rc.Proof.Shape

/-! # The slow call's contract on the reference-counted route (`IxCC.Link.SlowCallRc`)

**Definitions and statements only; nothing here is proved.** Published for lane nat-rc's O6
(`primitive_result`: a primitive binding may allocate) as "Interface: SlowCallRc" in
`notes/nat-link.md`.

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

**How it follows** (`SlowCallRc.FromUnit`, a statement): `CalleeRefinesRc` is the per-function form
of the linked route's whole-program simulation (lanes nat-own and nat-rc; for a function of the
linked program, called on naturals: whenever its instrumented `Fir` run answers, the `Lir` call
returns its value under `RcPost`'s heap discipline, or fails for a resource). `InstrLinked` is
`FirLinked.unit` for the instrumented semantics (to prove here). With `NatLib.spec_instr` (the value
is `Lam.Prim.sem`'s; proved) and `NatLib.TotalBig` (the run answers), `SlowCallRc` follows for each
entry. **To `SlowPathEnv`** (`SlowCallRc.SlowPathForm`, a statement): `RcPost` gives
`Rt.BigNat.NatVal mem' n w` (by `NatCell.natVal` for a cell, `NatVal.small` for an immediate) and
`BoolVal`, i.e. the form `Rt.BigNat.SlowPathEnv`'s fields speak of, at the memory of the call. It does
not give `SlowPathEnv` itself: `SlowPathEnv` quantifies over every memory, the RC contract only over
allocator-ready ones, so lane nat-rc's O3 shape lemmas are to be used with the contract at the call
(`call_procSpec` takes any `ProcSpec`), not with a global `SlowPathEnv`.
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

/-- The linked program's hook: the unit's slow hook with its entries moved to `base`. -/
def slowHookAt (base : Nat) (L : NatLib) : Instr.Hook := fun op vs =>
  (slowHook L op vs).map (base + ·)

/-- **`FirLinked.unit` for the instrumented semantics** (statement; to prove in this lane, as
`linkFir_linked` is for the plain one): the unit's functions run in the linked program `Q`, with the
linked program's hook, as in the unit with its own. -/
def InstrLinked (L : NatLib) (Q : Fir.Program) (base : Nat) (κ : Key.CtorKey → Key.CtorKey) : Prop :=
  ∀ (k : Nat) (g : Fir.FunId) (vs : List Fir.Val),
    Sem.Result.Refines (fun v w => w = v.relabel κ) (Instr.run (slowHook L) L.prog k g vs)
      (Instr.run (slowHookAt base L) Q k (base + g) (vs.map (Fir.Val.relabel κ)))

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

/-- **`SlowCallRc` follows from the unit** (statement): the linked route's per-function refinement
for the unit's entries, the instrumented link, `NatLib.Spec` (through `NatLib.spec_instr`) and
`NatLib.TotalBig` give the contract for every slow-path function. -/
def SlowCallRc.FromUnit : Prop :=
  ∀ (lp : Lir.Program) (P Q : Fir.Program) (L : NatLib) (κ : Key.CtorKey → Key.CtorKey)
    (boolVal : Bool → Own.RVal),
    FirLinked P L.prog Q κ → InstrLinked L Q P.size κ →
    (∀ op e, L.entry op = some e → CalleeRefinesRc lp (P.size + e) Q (slowHookAt P.size L) boolVal) →
    L.Spec → L.TotalBig → SlowCallsRc lp P.size L boolVal

/-! ## To `SlowPathEnv`'s form -/

/-- **`RcPost` gives the slow path's value form** (statement): the result word is a
`Rt.BigNat.NatVal` of the natural (a natural cell by `NatCell.natVal`, which needs the unified
heap's natural-cell case, lane nat-rc's O4 part 2), or the `Bool` word. -/
def SlowCallRc.SlowPathForm : Prop :=
  ∀ (H : Own.Heap) (addresses : AddressMap) (external : Nat → Nat) (context base limit : Lir.Word)
    (boolVal : Bool → Own.RVal) (r : Src.PrimResult) (mem' : X86.Memory) (w : Lir.Word)
    (tWord fWord : Lir.Word),
    (∀ b, valueWord addresses (boolVal b) = some (if b then tWord else fWord)) →
    RcPost H addresses external context base limit boolVal r mem' w →
    match r with
    | .nat n => NatVal mem' n w
    | .bool b => BoolVal tWord fWord b w

end IxCC.Link

import IxCC.Cfg.Rc.Proof.Array.CellsActivation

/-! # Composing results of the cell lowering (`IxCC.Cfg.Rc.Proof.Array.Cells`)

The cells versions of `ArrReturned.preheap` and `ArrResultAt.prefix`: a run that reaches an
activation's state and then has that activation's `CellsResultAt` has its own `CellsResultAt`,
measured against the heap, the address map and the memory at its start (`CellsResultAt.prefix`).
Heap exhaustion is kept along a prefix (`FailsHeap.prefix`), and a timeout
or heap stop (`CellsTimeoutOrHeap`) survives a prefix (`CellsTimeoutOrHeap.star`) and a smaller
clock (`CellsTimeoutOrHeap.down`). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC.Rt IxCC.Rt.Proof IxCC.Rt.Rc IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array

/-! ## Heap exhaustion and timeouts -/

/-- Heap exhaustion after a prefix is heap exhaustion of the whole run. -/
theorem FailsHeap.prefix {lp : Lir.Program} {s s' : Lir.State} {c : Nat}
    (trace : Sem.Star (Lir.semStep lp) s c s') (h : FailsHeap lp s') : FailsHeap lp s :=
  let ⟨c', t, ht, hf⟩ := h
  ⟨c + c', t, trace.trans ht, hf⟩

/-- A run that reaches heap exhaustion times out or stops with `.heap` at every clock. -/
theorem CellsTimeoutOrHeap.of_failsHeap {lp : Lir.Program} {s : Lir.State}
    (h : FailsHeap lp s) (k : Nat) : CellsTimeoutOrHeap lp s k := by
  obtain ⟨c, t, ht, hf⟩ := h
  by_cases hk : k < c
  · exact .inl (Sem.Reaches.timeout_of_star ht hk)
  · exact .inr (.of_final ht (hf ▸ .fail) (Nat.le_of_not_lt hk))

/-- A smaller clock keeps a timeout or a heap stop. -/
theorem CellsTimeoutOrHeap.down {lp : Lir.Program} {s : Lir.State} {k j : Nat}
    (h : CellsTimeoutOrHeap lp s k) (hj : j ≤ k) : CellsTimeoutOrHeap lp s j := by
  rcases h with h | h
  · exact .inl (h.timeout_le hj)
  · exact (h.down hj).elim .inr .inl

/-- A timeout or heap stop after a prefix of cost `c`, at the clock left over. -/
theorem CellsTimeoutOrHeap.star {lp : Lir.Program} {s s' : Lir.State} {c k : Nat}
    (hst : Sem.Star (Lir.semStep lp) s c s')
    (h : c ≤ k → CellsTimeoutOrHeap lp s' (k - c)) : CellsTimeoutOrHeap lp s k := by
  by_cases hk : k < c
  · exact .inl (Sem.Reaches.timeout_of_star hst hk)
  · have e := Nat.sub_add_cancel (Nat.le_of_not_lt hk)
    rcases h (by omega) with h | h
    · exact .inl (e ▸ h.star hst)
    · exact .inr (e ▸ h.star hst)

/-! ## Slow steps -/

/-- A slow step to a heap at least as large is a heap history: every location of the first
heap's range keeps its address (`SlowStep.retained`). -/
theorem SlowStep.history {ok : Own.Body → Prop} {H0 H' : Own.Heap true}
    {addresses addresses' : AddressMap} {mem mem' : X86.Memory} {ext' : Nat → Nat}
    {ctx base bump' limit : Lir.Word} {regionBytes : Nat} {slots' : List Slot}
    {lists' : Nat → List Lir.Word}
    (step : SlowStep ok H0 addresses mem H' addresses' mem' ext' ctx base bump' limit regionBytes
      slots' lists')
    (growth : H0.size ≤ H'.size) :
    HeapHistory H0.size addresses H'.size addresses' :=
  ⟨growth, step.retained⟩

/-! ## Results -/

/-- A returned activation measured from an earlier heap, address map and memory. -/
def CellsReturned.preheap {P : Program} {pairs : List (Nat × Cfg.Fun)} {lp : Lir.Program}
    {H₀ H₁ : Own.Heap true} {addresses₀ addresses₁ : AddressMap} {mem₀ mem₁ : X86.Memory}
    {external : Nat → Nat} {context base limit : Lir.Word}
    {regionBytes : Nat} {logical : Fir.Val} {ctors : List Lam.CtorInfo} {retUniq : Bool}
    {priv : Nat → Prop} {retW : Option Src.Width} {retWord : Bool}
    {retShape : Fir.Shape.ShapeCert × Shape.Shape} {strictCtor0 retDun : Bool}
    (after : CellsReturned P pairs lp H₁ addresses₁ mem₁ external context base limit
      regionBytes logical ctors retUniq priv retW retWord retShape strictCtor0 retDun)
    (reachable : Own.Plain.ReachablePreserved H₀ H₁ external)
    (hpriv : Own.Plain.PrivPreserved H₀ H₁ priv)
    (history : HeapHistory H₀.size addresses₀ H₁.size addresses₁)
    (hlb : LiveBack H₀ H₁)
    (hak : ArrKindsPreserved H₀ H₁ addresses₀ addresses₁ mem₀ mem₁) :
    CellsReturned P pairs lp H₀ addresses₀ mem₀ external context base limit regionBytes
      logical ctors retUniq priv retW retWord retShape strictCtor0 retDun := {
  heap := after.heap, addresses := after.addresses, memory := after.memory
  bump := after.bump, slots := after.slots, lists := after.lists
  frame := after.frame, value := after.value, word := after.word, den := after.den
  balance := after.balance, state := after.state
  terminator := after.terminator, represented := after.represented
  wordRet := after.wordRet, bounded := after.bounded, compatible := after.compatible
  preserved := (reachable.trans after.reachable).externalPreserved
  reachable := reachable.trans after.reachable
  history := history.trans after.history
  privPreserved := hpriv.trans after.privPreserved
  retNoPriv := after.retNoPriv
  uniqRet := after.uniqRet
  dunRet := after.dunRet
  liveBack := hlb.trans after.liveBack
  arrKinds := arrKindsPreserved_trans hak after.arrKinds hlb after.liveBack
  retValOk := after.retValOk
  retRepOk := after.retRepOk }

/-- Heap exhaustion is a `CellsResultAt` of every source result. -/
theorem CellsResultAt.of_failsHeap {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {lp : Lir.Program} {H : Own.Heap true} {addresses : AddressMap} {mem : X86.Memory}
    {external : Nat → Nat} {context base limit : Lir.Word}
    {regionBytes clock : Nat} {initial : Lir.State} {callers : List Lir.Frame}
    {result : Sem.Result Fir.Val} {ctors : List Lam.CtorInfo} {retUniq : Bool}
    {priv : Nat → Prop} {retW : Option Src.Width} {retWord : Bool}
    {retShape : Fir.Shape.ShapeCert × Shape.Shape} {strictCtor0 retDun : Bool}
    (failed : FailsHeap lp initial) :
    CellsResultAt P pairs lp H addresses mem external context base limit regionBytes clock
      initial callers result ctors retUniq priv retW retWord retShape strictCtor0 retDun := by
  cases result with
  | ok _ | trap => exact .inr failed
  | timeout => exact CellsTimeoutOrHeap.of_failsHeap failed clock
  | resource _ => exact failed
  | stuck => trivial

/-- **A prefix of a run**: from `initial` the run reaches `middle` at cost `cost`, and from
`middle` it has its `CellsResultAt` against a later heap state at a clock `clock₁` with
`clock₀ ≤ clock₁ + cost`; then from `initial` it has its `CellsResultAt` at `clock₀` against
the earlier state. -/
theorem CellsResultAt.prefix {P : Program} {pairs : List (Nat × Cfg.Fun)} {lp : Lir.Program}
    {H₀ H₁ : Own.Heap true} {addresses₀ addresses₁ : AddressMap} {mem₀ mem₁ : X86.Memory}
    {external : Nat → Nat} {context base limit : Lir.Word}
    {regionBytes clock₀ clock₁ cost : Nat} {initial middle : Lir.State}
    {callers : List Lir.Frame} {result : Sem.Result Fir.Val} {ctors : List Lam.CtorInfo}
    {retUniq : Bool} {priv : Nat → Prop} {retW : Option Src.Width} {retWord : Bool}
    {retShape : Fir.Shape.ShapeCert × Shape.Shape} {strictCtor0 retDun : Bool}
    (trace : Sem.Star (Lir.semStep lp) initial cost middle)
    (reachable : Own.Plain.ReachablePreserved H₀ H₁ external)
    (hpriv : Own.Plain.PrivPreserved H₀ H₁ priv)
    (history : HeapHistory H₀.size addresses₀ H₁.size addresses₁)
    (hlb : LiveBack H₀ H₁)
    (hak : ArrKindsPreserved H₀ H₁ addresses₀ addresses₁ mem₀ mem₁)
    (clockBound : clock₀ ≤ clock₁ + cost)
    (execution : CellsResultAt P pairs lp H₁ addresses₁ mem₁ external context base limit
      regionBytes clock₁ middle callers result ctors retUniq priv retW retWord retShape
      strictCtor0 retDun) :
    CellsResultAt P pairs lp H₀ addresses₀ mem₀ external context base limit regionBytes
      clock₀ initial callers result ctors retUniq priv retW retWord retShape strictCtor0
      retDun := by
  cases result with
  | ok logical =>
    rcases execution with ⟨after, more, rest⟩ | failed
    · exact .inl ⟨after.preheap reachable hpriv history hlb hak, cost + more,
        trace.trans rest⟩
    · exact .inr (failed.prefix trace)
  | trap =>
    rcases execution with ⟨more, final, rest, trapped⟩ | failed
    · exact .inl ⟨cost + more, final, trace.trans rest, trapped⟩
    · exact .inr (failed.prefix trace)
  | timeout =>
    exact CellsTimeoutOrHeap.star trace fun _ => execution.down (by omega)
  | resource _ => exact FailsHeap.prefix trace execution
  | stuck => trivial

end IxCC.Cfg.Rc.Proof.Array.Cells

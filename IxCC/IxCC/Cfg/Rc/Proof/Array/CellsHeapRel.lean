import IxCC.Cfg.Rc.Proof.Array.Activation
import IxCC.Cfg.Rc.Proof.Array.CellsSlowHeap

/-! # The heap and register relation of the counted-cells lowering (`CellsHeapRel`)

What the simulation of `ArrayInline.lowerNative … (natCells := true)` keeps between the owned
model at `Own.Heap true` and the machine:

* the layout the compile uses: `cellsArrL` (`verifiedArrLayoutCells`), the checked word-defined
  registers `cellsW`, and the raw registers `cellsL` (`NatCells.cellsLayout`);
* the heap half, `CellsHeapState`: the plain-RC heap relation (`ArrHeapState`, which is stated
  for either mode) at `Heap true`, the static leaf cells of program literals (`StaticNatCells`),
  each in a reserved arena slot (`StaticHome`), and the packed-literal clause `PackedLitsAt`: the
  body of every live array whose header records a packed kind of width `w` holds literals below
  `2 ^ w.bits`;
* the register half of one activation, `CellsEnvRel`: every tagged register holds the word of
  its value, where a literal from `2^63` on may be a static cell (`CellWords`), every raw
  register its raw word (`RawWordsW`), every register the lowering treats as an immediate an
  immediate (`ImmEnv`), and every word-defined register a word (`FrameWL`);
* `FailsHeap`: the only failure the cells simulation allows the target is heap exhaustion. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC.Rt.Rc.Procs (AddressMap valueWord Slot)
open IxCC.Rt.Rc.Array (ElemKind)

/-! ## The layout of the compile -/

/-- The verified array layout of the cells lowering. -/
def cellsArrL (F : Fir.Program) : Raw.ArrLayout :=
  ArrayNative.verifiedArrLayoutCells F

/-- The checked word-defined registers of the consumed candidate `P` under `cellsArrL F`. -/
def cellsW (F : Fir.Program) (P : Program) : WordDefs.WordDefs :=
  WordDefs.checkedWordDefs P.base (layoutOf P) (cellsArrL F)

/-- The raw registers and returns the cells lowering keeps. -/
def cellsL (F : Fir.Program) (P : Program) : Raw.ArrLayout :=
  NatCells.cellsLayout (cellsW F P) (cellsArrL F)

/-! ## The heap half -/

/-- **The heap relation of the cells route**: the plain-RC relation at `Heap true`, the static leaf
cells `S` of program literals, each in a reserved slot, and the packed-literal clause. -/
structure CellsHeapState (P : Program) (pairs : List (Nat × Cfg.Fun)) (H : Own.Heap true)
    (addresses : AddressMap) (mem : X86.Memory) (external : Nat → Nat) (roots : List Own.RVal)
    (context base bump limit : Lir.Word) (regionBytes : Nat) (slots : List Slot)
    (lists : Nat → List Lir.Word) (S : StaticSet) : Prop where
  arr : ArrHeapState P pairs H addresses mem external roots context base bump limit regionBytes
    slots lists
  statics : StaticNatCells mem S
  home : StaticHome slots S
  packed : PackedLitsAt H addresses mem

/-- With no static cell, the cells relation is the plain-RC one and the packed-literal clause. -/
theorem CellsHeapState.of_arr {P : Program} {pairs : List (Nat × Cfg.Fun)} {H : Own.Heap true}
    {addresses : AddressMap} {mem : X86.Memory} {external : Nat → Nat} {roots : List Own.RVal}
    {context base bump limit : Lir.Word} {regionBytes : Nat} {slots : List Slot}
    {lists : Nat → List Lir.Word}
    (arr : ArrHeapState P pairs H addresses mem external roots context base bump limit regionBytes
      slots lists)
    (packed : PackedLitsAt H addresses mem) :
    CellsHeapState P pairs H addresses mem external roots context base bump limit regionBytes
      slots lists (fun _ _ => False) :=
  ⟨arr, fun _ _ h => h.elim, fun _ _ h => h.elim, packed⟩

/-- **The cells relation at a library entry's boundary.** With the frames' references `roots`
balanced, the cells relation is the slow edge's heap state, every frame's reference counted as
held outside the heap. -/
theorem CellsHeapState.slowHeap {P : Program} {pairs : List (Nat × Cfg.Fun)} {H : Own.Heap true}
    {addresses : AddressMap} {mem : X86.Memory} {external : Nat → Nat} {roots : List Own.RVal}
    {context base bump limit : Lir.Word} {regionBytes : Nat} {slots : List Slot}
    {lists : Nat → List Lir.Word} {S : StaticSet}
    (h : CellsHeapState P pairs H addresses mem external roots context base bump limit
      regionBytes slots lists S)
    (balance : Own.Rc.Balance H external roots) :
    SlowHeap (ArrBodyCtorOk (arrTablesOf P pairs)) H addresses mem
      (Own.Rc.holdRoots external roots) context base bump limit regionBytes slots lists S where
  ready := h.arr.ready
  ordered := h.arr.ordered
  balance := (Own.Rc.balance_hold (active := []) (held := roots)).mp balance
  bodies := h.arr.compatible
  extent := h.arr.extent
  statics := h.statics
  home := h.home
  packed := h.packed

/-- The converse: a slow edge's heap state with the frames' references held outside is the cells
relation, and the frames' references are balanced. -/
theorem CellsHeapState.of_slowHeap {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {H : Own.Heap true} {addresses : AddressMap} {mem : X86.Memory} {external : Nat → Nat}
    {roots : List Own.RVal} {context base bump limit : Lir.Word} {regionBytes : Nat}
    {slots : List Slot} {lists : Nat → List Lir.Word} {S : StaticSet}
    (h : SlowHeap (ArrBodyCtorOk (arrTablesOf P pairs)) H addresses mem
      (Own.Rc.holdRoots external roots) context base bump limit regionBytes slots lists S) :
    CellsHeapState P pairs H addresses mem external roots context base bump limit regionBytes
      slots lists S ∧ Own.Rc.Balance H external roots :=
  ⟨⟨⟨h.ready, h.ordered, h.bodies, h.extent⟩, h.statics, h.home, h.packed⟩,
    (Own.Rc.balance_hold (active := []) (held := roots)).mpr h.balance⟩

/-! ## The register half -/

/-- `FusedWords` in the cell layout: every register outside `D` holds a word of its value, where a
literal from `2^63` on may be the address of a static cell of `S` (`CellWord`). -/
structure CellWords (addresses : AddressMap) (S : StaticSet) (D : Nat → Prop) (bound : Nat)
    (source : Own.Env) (target : Lir.Env) : Prop where
  dom : ∀ {x value}, source.get? x = some value → x < bound
  word : ∀ {x value}, source.get? x = some value → ¬ D x →
    ∃ actual, CellWord addresses S value actual ∧ target[x]? = some actual

/-- Every `FusedWords` relation is a `CellWords` relation, for any static set. -/
theorem CellWords.of_fusedWords {addresses : AddressMap} {S : StaticSet} {D : Nat → Prop}
    {bound : Nat} {source : Own.Env} {target : Lir.Env}
    (h : FusedWords addresses D bound source target) :
    CellWords addresses S D bound source target where
  dom := h.dom
  word := fun hx hD =>
    let ⟨actual, hw, ht⟩ := h.word hx hD
    ⟨actual, .inl hw, ht⟩

/-- A larger static set keeps every `CellWords` relation. -/
theorem CellWords.mono {addresses : AddressMap} {S S' : StaticSet} {D : Nat → Prop}
    {bound : Nat} {source : Own.Env} {target : Lir.Env} (hS : ∀ a n, S a n → S' a n)
    (h : CellWords addresses S D bound source target) :
    CellWords addresses S' D bound source target where
  dom := h.dom
  word := fun hx hD =>
    let ⟨actual, hw, ht⟩ := h.word hx hD
    ⟨actual, hw.mono hS, ht⟩

/-- **The register relation of one activation of `f`** (body `fd`) under the cell tables `R` and
the word-defined registers `W`: tagged registers outside the fused ones hold their values' cell
words, raw registers their raw words, the registers `R` treats as immediates immediates, and the
word-defined registers words. -/
structure CellsEnvRel (R : Rt.NatCells.CellTables) (W : WordDefs.WordDefs) (fd : Cfg.Fun)
    (addresses : AddressMap) (S : StaticSet) (bound : Nat) (fr : Cfg.Frame) (target : Lir.Env) :
    Prop where
  words : CellWords addresses S (RawW.OmitW (R.varWidth fr.fn) (Rt.Proof.Fused R.base fd)) bound
    fr.env target
  raws : RawW.RawWordsW (R.varWidth fr.fn) fr.env target
  imm : ImmEnv (Rt.NatCells.immVarsOf (R.varWidth fr.fn) fd) fr.env
  wl : NatCells.WordLits.FrameWL W fr

/-! ## Failures -/

/-- The run from `s` reaches a step that fails with heap exhaustion. -/
def FailsHeap (lp : Lir.Program) (s : Lir.State) : Prop :=
  ∃ c s', Sem.Star (Lir.semStep lp) s c s' ∧ Lir.semStep lp s' = .fail .heap

theorem FailsHeap.fails {lp : Lir.Program} {s : Lir.State} (h : FailsHeap lp s) :
    Sem.Fails (Lir.semStep lp) s :=
  let ⟨c, s', hs, hf⟩ := h
  ⟨c, s', .heap, hs, hf⟩

end IxCC.Cfg.Rc.Proof.Array.Cells

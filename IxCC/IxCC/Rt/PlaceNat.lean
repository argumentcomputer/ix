import IxCC.Rt.Rc.Context
import IxCC.Rt.Rc.Classes
import IxCC.Rt.Rc.Array.Kind
import IxCC.Nat.Basic

/-!
# Placing `Nat` inputs of any size in the region (`Rt.placeNatArgs`)

A caller that passes a natural to a root of a program lowered with counted cells passes its
tagged word below `2^63` and, from `2^63` on, a leaf cell it writes itself on the region's heap:
a `.packed .w64` array cell of the natural's canonical limbs, with one reference, in the least
size class that holds them, bump-allocated from the context block's bump pointer up to its limit.
`placeNatArgs` is that placement over a memory's bytes; both the Lir-level harness
(`Rt.Loaded.callBig`) and the executable shell's model (`X86.placeArgs`) use it.
-/

set_option autoImplicit false

namespace IxCC.Rt

open IxCC.Lir (Word)
open IxCC.Rt.Rc (classFor classBytes)
open IxCC.Rt.Rc.Array (ElemKind wordArrayWords)
open IxCC.Rt.Rc.Procs (bumpAddress limitAddress)

/-- The words `ws`, stored as consecutive 64-bit words from `base + 8 * k`. -/
def storeWordsFrom (m : X86.Memory) (base : Word) : Nat → List Word → X86.Memory
  | _, [] => m
  | k, w :: ws => storeWordsFrom (m.write .w64 (base + UInt64.ofNat (8 * k)) w) base (k + 1) ws

/-- The canonical limbs of a natural. -/
def natLimbs (n : Nat) : List Word := (IxCC.NatLib.ofNat n).toList

/-- The size class of a leaf cell of `k` limbs: the least class holding its header, size and
capacity words and the limbs. -/
def leafClass (k : Nat) : Option Nat := classFor (wordArrayWords k)

/-- The words of a leaf cell in class `cls` holding `limbs`, with one reference: the dynamic header
of a `.packed .w64` array cell, the size, the class's capacity, then the limbs. -/
def leafCellWords (cls : Nat) (limbs : List Word) : List Word :=
  (ElemKind.packed .w64).header cls 1 :: UInt64.ofNat limbs.length ::
    UInt64.ofNat ((ElemKind.packed .w64).capOfClass cls) :: limbs

/-- The leaf cell of `n`, placed at the bump pointer of the region whose context word is `ctx`:
its address and the memory with the cell written and the bump pointer advanced by the class's
bytes. `none` when no class holds the limbs or the region has no room below its limit. -/
def placeLeaf (ctx : Word) (m : X86.Memory) (n : Nat) : Option (Word × X86.Memory) :=
  let limbs := natLimbs n
  match leafClass limbs.length with
  | none => none
  | some cls =>
    let bump := m.read .w64 (bumpAddress ctx)
    let limit := m.read .w64 (limitAddress ctx)
    if bump.toNat + classBytes cls ≤ limit.toNat then
      some (bump, storeWordsFrom
        (m.write .w64 (bumpAddress ctx) (bump + UInt64.ofNat (classBytes cls))) bump 0
        (leafCellWords cls limbs))
    else none

/-- An input's word: its tagged word below `2^63` (memory unchanged), its placed leaf cell above. -/
def placeNatArg (ctx : Word) (m : X86.Memory) (n : Nat) : Option (Word × X86.Memory) :=
  match natWord n with
  | some w => some (w, m)
  | none => placeLeaf ctx m n

/-- The inputs' words, placed left to right. -/
def placeNatArgs (ctx : Word) : X86.Memory → List Nat → Option (List Word × X86.Memory)
  | m, [] => some ([], m)
  | m, n :: ns =>
    match placeNatArg ctx m n with
    | none => none
    | some (w, m') =>
      match placeNatArgs ctx m' ns with
      | none => none
      | some (ws, m'') => some (w :: ws, m'')

end IxCC.Rt

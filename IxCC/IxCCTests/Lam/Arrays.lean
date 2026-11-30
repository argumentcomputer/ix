import IxCCTests.Lam.Support
import IxCCTests.Src.ArrayRules

/-! Erasure of the array primitives (lane `erase-prims`, decision D1 of `plans/ONE-PIPELINE.md`)
on Lean 4.34.1's own `Array`/`ByteArray` code (`fixtures/ixon-v4/src-arrays`,
`IxCCTests/Fixtures/SrcArrays.lean`):

* with arrays on (`Table.Config.arrays`, the `arr` table entries of lane `src-prims`), erasure
  accepts every root and the erased program holds array primitives (`Lam.Prim.arr`): `get` and
  `set` for `Array.get!`/`set!`, `push`, `size`, …;
* each root run in Lam returns the root's own value computed natively by Lean, on every input;
* with arrays off, erasure is as before (no array primitive). -/

namespace IxCCTests.Lam.Arrays

open IxCC IxCC.Src IxCCTests.Src
open IxCCTests.Src.ArrayRules (load roots inputs)

/-- The array primitives a Lam term holds. -/
partial def arrOps : IxCC.Lam.Term → List Src.ArrOp
  | .prim (.arr op) args => op :: args.flatMap arrOps
  | .prim _ args | .con _ args => args.flatMap arrOps
  | .lam _ _ b | .tick b | .proj _ _ b => arrOps b
  | .app f a _ | .letE _ f a => arrOps f ++ arrOps a
  | .case s alts d =>
    arrOps s ++ alts.flatMap (fun | .mk _ _ b => arrOps b) ++ (d.map arrOps).getD []
  | _ => []

def programOps (L : IxCC.Lam.Program) : List Src.ArrOp :=
  L.globalList.flatMap fun (_, gl) => arrOps gl.body

def run (a : Assert) : IO (List String) := do
  let mut lines : List String := []
  let on ← load true
  let off ← load false
  match IxCC.Lam.erase off.program off.checked with
  | .ok (L, _) => expect a (programOps L).isEmpty "arrays off: no array primitive"
  | .error e => expect a false s!"arrays off: erasure declined: {e}"
  match IxCC.Lam.erase on.program on.checked with
  | .error e => expect a false s!"arrays on: erasure declined: {e}"
  | .ok (L, st) =>
    let ops := programOps L
    for op in [Src.ArrOp.get, .set, .push, .size] do
      expect a (ops.contains op) s!"arrays on: the erased program holds {op.name}"
    lines := lines ++ [s!"arrays on: {st.globals} globals, array primitives " ++
      s!"{(ops.eraseDups.map Src.ArrOp.name)}"]
    for (root, native) in roots do
      let c ← rootNamed on root
      let some i := on.program.roots.findIdx? (·.2 == c)
        | expect a false s!"{root}: not a root"
      let some g := L.roots[i]? | expect a false s!"{root}: no Lam root"
      for n in inputs do
        let r ← runLam L 1000000 g [n]
        let got : Option Nat := match r with
          | .ok (.lit (.nat m)) => some m
          | _ => none
        expectEq a got (some (native n)) s!"{root} {n} in Lam, arrays on"
  return lines

end IxCCTests.Lam.Arrays

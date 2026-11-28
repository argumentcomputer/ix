/-! # A merge sort every kernel can evaluate (`Src.msort`)

`Array.qsort` and `List.mergeSort` recurse well-foundedly on a non-structural measure, and the
accessibility proof `WellFounded.fix` needs sits behind the opaque `Lean.opaqueId`: neither Lean's
kernel nor IxVM's reducer can evaluate them (`IxCCTests.EvalCert.KernelProbe` on
`AutoHints.discover`). `msort` is a bottom-up merge sort whose every recursion is structural:
on the lists, or on a bound that is never reached (a merge of `xs` and `ys` takes at most
`xs.length + ys.length` steps; a sort of `n` elements at most `n` rounds of pairwise merges).
It is stable (on a tie the element of the earlier run comes first) and tail-recursive
(accumulators), so the compiled code runs in constant stack. On a strict total order (no two
elements tie) its result is the unique sorted permutation, which is also what `qsort` returns. -/

set_option autoImplicit false

namespace IxCC.Src

variable {α : Type}

/-- Merge two runs sorted by `lt` onto the reversed accumulator `acc`; the earlier run's
element first on a tie. `fuel` (`xs.length + ys.length` suffices) is never reached. -/
def mergeRuns (lt : α → α → Bool) : Nat → List α → List α → List α → List α
  | 0, xs, ys, acc => acc.reverseAux (xs ++ ys)
  | _ + 1, [], ys, acc => acc.reverseAux ys
  | _ + 1, xs, [], acc => acc.reverseAux xs
  | n + 1, x :: xs, y :: ys, acc =>
    if lt y x then mergeRuns lt n (x :: xs) ys (y :: acc)
    else mergeRuns lt n xs (y :: ys) (x :: acc)

/-- One round: neighbouring runs merged in pairs, in order. -/
def mergePairs (lt : α → α → Bool) (acc : List (List α)) : List (List α) → List (List α)
  | a :: b :: rest => mergePairs lt (mergeRuns lt (a.length + b.length) a b [] :: acc) rest
  | [a] => (a :: acc).reverse
  | [] => acc.reverse

/-- Rounds of `mergePairs` until one run is left (`fuel`, never reached: each round halves
the runs). -/
def mergeRounds (lt : α → α → Bool) : Nat → List (List α) → List α
  | _, [] => []
  | _, [l] => l
  | 0, ls => ls.flatten
  | n + 1, ls => mergeRounds lt n (mergePairs lt [] ls)

/-- `xs` sorted by `lt` (stable). -/
def msort (lt : α → α → Bool) (xs : List α) : List α :=
  mergeRounds lt xs.length (xs.map fun x => [x])

end IxCC.Src

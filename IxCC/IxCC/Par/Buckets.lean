/-!
# Shared LPT Bucket Partitioning (`IxCC.Par.Buckets`)

Single shared longest-processing-time-first (LPT) work-partitioning helper used by all
deterministic parallel stages (`Own.Plain.Par`, `Lir.Opt.ParSpec`, `Xv.Select.Par`,
`Xv.Alloc.Par`, `Xv.Stacking.Par`, `Backend.Par`, and `Incremental.PerFunc`).

Zero imports beyond Lean's `Init`, zero `partial`, zero `unsafe`.
-/

set_option autoImplicit false

namespace IxCC.Par

/-- Longest-processing-time-first (LPT) assignment of indices `0 .. n - 1` into
`w` worker buckets ordered by descending `weight` (ties broken by ascending index).
Every index `i < n` is placed into one bucket so heavy items launch first across
distinct workers to minimize makespan. -/
def balanceBuckets (w n : Nat) (weight : Nat → Nat) : Array (Array Nat) :=
  let ordered : Array (Nat × Nat) :=
    ((List.range n).toArray.map fun i => (i, weight i)).qsort fun a b =>
      if a.2 != b.2 then a.2 > b.2 else a.1 < b.1
  let initBuckets : Array (Array Nat) := Array.replicate w #[]
  let initLoads : Array Nat := Array.replicate w 0
  let (buckets, _) := ordered.foldl (init := (initBuckets, initLoads)) fun (bs, loads) (idx, wt) =>
    let best := (List.range w).foldl (init := 0) fun b j =>
      if loads[j]?.getD 0 < loads[b]?.getD 0 then j else b
    let bs' := bs.modify best (·.push idx)
    let loads' := loads.set! best (loads[best]?.getD 0 + wt)
    (bs', loads')
  buckets

end IxCC.Par

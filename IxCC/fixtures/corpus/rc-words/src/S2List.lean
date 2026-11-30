/-!
Raw 64-bit registers in a function that allocates (lane L5, step S2 of
`docs/raw-words-design.md`). `S2List.build` carries a `UInt64` whose top bit is set on most
iterations in raw 64-bit registers while it allocates a list cell on every iteration; the word is
live across each allocation. On the reference-counted route the allocation is a call of the
constructor's wrapper, which reads and writes tagged registers only, and the raw registers keep
their words across it. Before step S2 a function with a raw register held no heap construct, so
`build`'s words were demoted to tagged registers and failed with `natOverflow`. The list's
elements are below `2³¹`, and the root's result, their sum, below `2⁶³`.
-/

namespace S2List

def mix (a : UInt64) : UInt64 := (a * (0x9E3779B97F4A7C15 : UInt64)) ^^^ (a >>> (29 : UInt64))

def build : Nat → UInt64 → List Nat → List Nat
  | 0, _, acc => acc
  | n+1, a, acc =>
    let w := mix a
    build n (w + 1) ((w >>> (33 : UInt64)).toNat :: acc)

def total : List Nat → Nat → Nat
  | [], s => s
  | x :: xs, s => total xs (s + x)

def s2 (n : Nat) : Nat := total (build n 7 []) 0

end S2List

/-- The corpus oracle driver: each stdin line `ROOT ARG…` prints one value. -/
def main : IO Unit := do
  let input ← (← IO.getStdin).readToEnd
  for line in input.splitOn "\n" do
    match (line.splitOn " ").filter (· != "") with
    | [] => pure ()
    | root :: args =>
      let a := args.map String.toNat!
      IO.println <| match root, a with
        | "S2List.s2", [x] => toString (S2List.s2 x)
        | _, _ => s!"unknown root {root} {args}"

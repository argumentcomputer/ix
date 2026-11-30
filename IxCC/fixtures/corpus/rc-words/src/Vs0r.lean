/-!
Raw 64-bit results on the reference-counted route (lane L5, step S1 of
`docs/raw-words-design.md`). `Vs0r.iter` is non-tail recursive and returns a `UInt64` whose top
bit is set on most levels, so its result comes back through a return at every level of the
recursion; `Vs0r.twist` is tail recursive and returns a `UInt64` from its loop; both take a
`UInt64` parameter across real calls. On the reference-counted route each holds the word in raw
64-bit registers and returns it raw (`Cfg.Rc.Raw`, `RawLayout.rets`). Before raw results, a
`UInt64` at or above `2⁶³` at a function's result had no tagged word and failed with
`natOverflow`. The root's result `… >>> 1` is below `2⁶³`.
-/

namespace Vs0r

def mix (a : UInt64) : UInt64 := (a * (0x9E3779B97F4A7C15 : UInt64)) ^^^ (a >>> (29 : UInt64))

def iter : Nat → UInt64 → UInt64
  | 0, a => a
  | n+1, a => mix (iter n a) + n.toUInt64

def twist : Nat → UInt64 → UInt64
  | 0, a => a
  | n+1, a => twist n (mix a + 1)

def vs0r (n : Nat) : Nat := ((iter n n.toUInt64 ^^^ twist n 7) >>> (1 : UInt64)).toNat

end Vs0r

/-- The corpus oracle driver: each stdin line `ROOT ARG…` prints one value. -/
def main : IO Unit := do
  let input ← (← IO.getStdin).readToEnd
  for line in input.splitOn "\n" do
    match (line.splitOn " ").filter (· != "") with
    | [] => pure ()
    | root :: args =>
      let a := args.map String.toNat!
      IO.println <| match root, a with
        | "Vs0r.vs0r", [x] => toString (Vs0r.vs0r x)
        | _, _ => s!"unknown root {root} {args}"

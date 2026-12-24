/-!
# Pure Lean IxOS `.monadicStep` Programs (`LeanStepApps.lean`)

Compiled **directly from Lean to native x86-64 `.ixsip`** with ZERO C compiler:
  `LeanStepApps.lean`
    ──► `ix compile` (Lean → content-addressed Ixon v5 `.ixe`)
    ──► `ixcc compile` (Ixon → certified native x86-64 ELF64 `.o`, grounded)
    ──► `ixos-compile pack` (`.o` → validated `.ixsip`)
    ──► `ixosd` (loaded and executed live across worker cores!)

Both roots follow `IxOS.RtM.StepReq` / `IxCC.Exe.Machine`'s packed numeric `StepMachine` ABI
(`step : Nat → Nat → Nat`, returning `nextState * 2048 + req`), using fixed-width `UInt64`
word arithmetic and `Nat.casesOn` / `Bool.casesOn` branching so `ixcc` compiles them directly
with grounded certification and zero external runtime dependencies.

- `LeanStepApps.fibStep`: reads decimal `n` (`0..66`), computes `fib(n)` in pure Lean, yields
  cooperatively (`StepReq.yield = 5`), prints `lean-fib = <result>\n`, and exits `0`.
- `LeanStepApps.echoStep`: reads all spawn arguments via `StepReq.arg`, prints `lean-echo: `
  followed by every argument uppercased, yields between arguments, and exits `0`.
-/

namespace LeanStepApps

private def pack (nextState req : UInt64) : UInt64 :=
  (nextState <<< (11 : UInt64)) ||| (req &&& (2047 : UInt64))

private def reqArg : UInt64 := 0
private def reqWrite1 (b : UInt64) : UInt64 :=
  (1 : UInt64) ||| ((b &&& (255 : UInt64)) <<< (3 : UInt64))
private def reqExit (c : UInt64) : UInt64 :=
  (3 : UInt64) ||| ((c &&& (255 : UInt64)) <<< (3 : UInt64))
private def reqYield : UInt64 := 5

private def mkState (phase idx val : UInt64) : UInt64 :=
  (phase &&& (7 : UInt64)) ||| ((idx &&& (15 : UInt64)) <<< (3 : UInt64)) ||| (val <<< (7 : UInt64))

private def isZero64 (x : UInt64) : Bool :=
  match x.toNat with
  | 0 => true
  | _ + 1 => false

private def eq64 (a b : UInt64) : Bool :=
  isZero64 (a ^^^ b)

/-- Unsigned `<` for values `< 2^63` using pure `UInt64` subtraction and sign-bit shift. -/
private def lt63 (a b : UInt64) : Bool :=
  match ((a - b) >>> (63 : UInt64)).toNat with
  | 0 => false
  | _ + 1 => true

/-- Unsigned `≤` for values `< 2^63`. -/
private def le63 (a b : UInt64) : Bool :=
  match ((b - a) >>> (63 : UInt64)).toNat with
  | 0 => true
  | _ + 1 => false

/-- Exact O(log n) fast-doubling Fibonacci in `UInt64` for `0 ≤ n ≤ 66` (zero `Nat` recursion). -/
private def fibBit (bit : UInt64) (p : UInt64 × UInt64) : UInt64 × UInt64 :=
  let f0 := p.1
  let f1 := p.2
  let d0 := f0 * ((2 : UInt64) * f1 - f0)
  let d1 := f0 * f0 + f1 * f1
  bif isZero64 bit then (d0, d1) else (d1, d0 + d1)

private def fibFast66 (n : UInt64) : UInt64 :=
  let p0 : UInt64 × UInt64 := (0, 1)
  let p1 := fibBit ((n >>> (6 : UInt64)) &&& (1 : UInt64)) p0
  let p2 := fibBit ((n >>> (5 : UInt64)) &&& (1 : UInt64)) p1
  let p3 := fibBit ((n >>> (4 : UInt64)) &&& (1 : UInt64)) p2
  let p4 := fibBit ((n >>> (3 : UInt64)) &&& (1 : UInt64)) p3
  let p5 := fibBit ((n >>> (2 : UInt64)) &&& (1 : UInt64)) p4
  let p6 := fibBit ((n >>> (1 : UInt64)) &&& (1 : UInt64)) p5
  let p7 := fibBit (n &&& (1 : UInt64)) p6
  p7.1

private def fibCharAt (idx : UInt64) : UInt64 :=
  bif eq64 idx 0 then 108      -- 'l'
  else bif eq64 idx 1 then 101 -- 'e'
  else bif eq64 idx 2 then 97  -- 'a'
  else bif eq64 idx 3 then 110 -- 'n'
  else bif eq64 idx 4 then 45  -- '-'
  else bif eq64 idx 5 then 102 -- 'f'
  else bif eq64 idx 6 then 105 -- 'i'
  else bif eq64 idx 7 then 98  -- 'b'
  else bif eq64 idx 8 then 32  -- ' '
  else bif eq64 idx 9 then 61  -- '='
  else 32                      -- ' '

private def numDigits (v : UInt64) : UInt64 :=
  bif lt63 v 10 then 1
  else bif lt63 v 100 then 2
  else bif lt63 v 1000 then 3
  else bif lt63 v 10000 then 4
  else bif lt63 v 100000 then 5
  else bif lt63 v 1000000 then 6
  else bif lt63 v 10000000 then 7
  else bif lt63 v 100000000 then 8
  else bif lt63 v 1000000000 then 9
  else bif lt63 v 10000000000 then 10
  else bif lt63 v 100000000000 then 11
  else bif lt63 v 1000000000000 then 12
  else bif lt63 v 10000000000000 then 13
  else 14

private def pow10 (k : UInt64) : UInt64 :=
  bif eq64 k 0 then 1
  else bif eq64 k 1 then 10
  else bif eq64 k 2 then 100
  else bif eq64 k 3 then 1000
  else bif eq64 k 4 then 10000
  else bif eq64 k 5 then 100000
  else bif eq64 k 6 then 1000000
  else bif eq64 k 7 then 10000000
  else bif eq64 k 8 then 100000000
  else bif eq64 k 9 then 1000000000
  else bif eq64 k 10 then 10000000000
  else bif eq64 k 11 then 100000000000
  else bif eq64 k 12 then 1000000000000
  else 10000000000000

private def fibStepU64 (s ev : UInt64) : UInt64 :=
  let phase := s &&& (7 : UInt64)
  let idx := (s >>> (3 : UInt64)) &&& (15 : UInt64)
  let val := s >>> (7 : UInt64)
  bif eq64 phase 0 then
    -- Start: request first argument byte
    pack (mkState 1 0 0) reqArg
  else bif eq64 phase 1 then
    -- Accumulate decimal digits of arg 0 ('0'..'9' = 48..57)
    bif le63 (48 : UInt64) ev then
      bif le63 ev (57 : UInt64) then
        let acc' := val * (10 : UInt64) + (ev - (48 : UInt64))
        pack (mkState 1 0 acc') reqArg
      else
        let nClamped := bif lt63 (66 : UInt64) val then (66 : UInt64) else val
        let res := fibFast66 nClamped
        pack (mkState 2 0 res) reqYield
    else
      let nClamped := bif lt63 (66 : UInt64) val then (66 : UInt64) else val
      let res := fibFast66 nClamped
      pack (mkState 2 0 res) reqYield
  else bif eq64 phase 2 then
    -- Emit prefix "lean-fib = " (11 bytes, idx 0..10)
    let ch := fibCharAt idx
    bif lt63 idx (10 : UInt64) then
      pack (mkState 2 (idx + (1 : UInt64)) val) (reqWrite1 ch)
    else
      pack (mkState 3 0 val) (reqWrite1 ch)
  else bif eq64 phase 3 then
    -- Emit decimal digits of `val` most-significant first
    let nd := numDigits val
    let p := pow10 (nd - (1 : UInt64) - idx)
    let digit := ((val / p) % (10 : UInt64)) + (48 : UInt64)
    bif lt63 (idx + (1 : UInt64)) nd then
      pack (mkState 3 (idx + (1 : UInt64)) val) (reqWrite1 digit)
    else
      pack (mkState 4 0 0) (reqWrite1 digit)
  else bif eq64 phase 4 then
    -- Emit trailing newline
    pack (mkState 5 0 0) (reqWrite1 10)
  else
    -- Clean exit 0
    pack 0 (reqExit 0)

/-- Compiled Lean `.monadicStep` root computing `fib(n)` from spawn arg 0. -/
def fibStep (state event : Nat) : Nat :=
  (fibStepU64 state.toUInt64 event.toUInt64).toNat

private def echoCharAt (idx : UInt64) : UInt64 :=
  bif eq64 idx 0 then 108      -- 'l'
  else bif eq64 idx 1 then 101 -- 'e'
  else bif eq64 idx 2 then 97  -- 'a'
  else bif eq64 idx 3 then 110 -- 'n'
  else bif eq64 idx 4 then 45  -- '-'
  else bif eq64 idx 5 then 101 -- 'e'
  else bif eq64 idx 6 then 99  -- 'c'
  else bif eq64 idx 7 then 104 -- 'h'
  else bif eq64 idx 8 then 111 -- 'o'
  else bif eq64 idx 9 then 58  -- ':'
  else 32                      -- ' '

private def echoStepU64 (s ev : UInt64) : UInt64 :=
  let phase := s &&& (7 : UInt64)
  let idx := (s >>> (3 : UInt64)) &&& (15 : UInt64)
  bif eq64 phase 0 then
    -- Emit prefix "lean-echo: " (11 bytes, idx 0..10)
    let ch := echoCharAt idx
    bif lt63 idx (10 : UInt64) then
      pack (mkState 0 (idx + (1 : UInt64)) 0) (reqWrite1 ch)
    else
      pack (mkState 2 0 0) (reqWrite1 ch)
  else bif eq64 phase 2 then
    -- Request next argument byte
    pack (mkState 1 0 0) reqArg
  else bif eq64 phase 1 then
    bif eq64 ev (257 : UInt64) then
      -- End of all arguments -> emit newline and exit
      pack (mkState 4 0 0) (reqWrite1 10)
    else bif eq64 ev (256 : UInt64) then
      -- End of one argument -> emit space, then yield cooperatively before next arg
      pack (mkState 3 0 0) (reqWrite1 32)
    else
      -- Uppercase ASCII a..z (97..122) and write byte
      let out :=
        bif le63 (97 : UInt64) ev then
          bif le63 ev (122 : UInt64) then ev - (32 : UInt64) else ev
        else ev
      pack (mkState 2 0 0) (reqWrite1 out)
  else bif eq64 phase 3 then
    -- Cooperative yield between arguments
    pack (mkState 2 0 0) reqYield
  else
    -- Clean exit 0
    pack 0 (reqExit 0)

/-- Compiled Lean `.monadicStep` root echoing all spawn arguments uppercased. -/
def echoStep (state event : Nat) : Nat :=
  (echoStepU64 state.toUInt64 event.toUInt64).toNat

end LeanStepApps

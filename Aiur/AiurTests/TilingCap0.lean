import Aiur.Tiling.PeriodicMixed
import Aiur.Tiling.Tile2

/-!
Capacity and in-system chunked receivers.

One circuit whose lookup 0 receives a 20-element payload on channel `(1, 5)`,
lowered at width 16, so its receive is chunked. As a template of capacity 1 it
is an in-system receiver of `(1, 5)`, and a wide chunked receive on that
channel is rejected by `WLook.check`. At capacity 0 it has no instance, the
channel is not in `System.receivers`, and the same wide receive is accepted.
A wide chunked send on the channel is accepted in both cases.
-/

open Aiur.Tiling Aiur.Tiling.Periodic
open Aiur.Scalar.Circuit (ArithExpr)

namespace TilingCap0

abbrev P : Nat := 7919
local instance : Fact (Nat.Prime P) := ⟨by norm_num⟩
abbrev Fq := ZMod P
local instance : Hashable Fq := ⟨fun x => hash x.val⟩

def W : Nat := 16

def recvCircuit : Circuit Fq where
  width := 21
  constraints := []
  lookups := [⟨.var 20, .const 1 :: .const 5 :: (List.range 20).map (.var ·)⟩]

def lowered : Option (Template2 Fq × Circuit Fq) :=
  match lowerCircuit W recvCircuit none with
  | .ok (T, C, _) => some (T, C)
  | .error _ => none

def look (recv : Bool) : WLook Fq where
  tag := 1
  sub := 5
  payload := (List.range 20).map (.var ·)
  mult := .var 20
  recv := recv
  key := .var 21

def buses : Buses Fq :=
  ((look true).rowKeysS W).zipIdx.map fun ((k, _), i) => (k, (4 * i + 1, false))

def sharded (cap : Nat) : Sharded Fq :=
  match lowered with
  | some (T, C) => ⟨W, [⟨[C], [T], [cap]⟩], buses⟩
  | none => ⟨W, [], buses⟩

#guard lowered.isSome
#guard ((look true).chunkExprs W).length ≥ 2
#guard (sharded 1).system.receivers.contains (1, 5)
#guard !(sharded 0).system.receivers.contains (1, 5)
#guard !(look true).check (sharded 1)
#guard (look true).check (sharded 0)
#guard (look false).check (sharded 1)
#guard (look false).check (sharded 0)

end TilingCap0

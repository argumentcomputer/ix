/-! # Inputs of the general certified-build gate test (`IxCCAiur/tests/general-certified-gate.sh`)

Not a module of any library: `ix compile` reads this file and writes the `.ixe` closures and
equation sidecars next to it (commands in `README.md`).

* `natCase`: a `case` on a `Nat`; the general certified build must accept it.
* `wordCase64`, `wordCase32`: a `case` on `(UInt64.ofNat n).toNat` / `(UInt32.ofNat n).toNat`,
  whose shape `natLt 2^64` / `natLt 2^32` `TypedRep.repOf` represents as `.w64` / `.w32`; their
  `case` arms (`TypedLower.tCaseE`, `BigNatLower.tCaseBigE`) are covered by no theorem, and
  `bigCoreProgram` (a hypothesis of the `BigNatClaim` headlines) excludes those representations.
* `wordId64`, `wordCase64b`: word operations without a `Nat` `case` on the word.

The general certified build must refuse all four word programs. Today the root shape check
refuses them before the gate; the gate's `bigCoreProgram` check refuses them on its own. -/

def natCase (n : Nat) : Nat :=
  match n with
  | 0 => 1
  | _ + 1 => 0

def wordCase64 (n : Nat) : Nat :=
  match (UInt64.ofNat n).toNat with
  | 0 => 1
  | _ + 1 => 0

def wordCase32 (n : Nat) : Nat :=
  match (UInt32.ofNat n).toNat with
  | 0 => 1
  | _ + 1 => 0

def wordId64 (n : Nat) : Nat := (UInt64.ofNat n).toNat

def wordCase64b (n : Nat) : Nat :=
  if (UInt64.ofNat n).toNat = 0 then 1 else 0

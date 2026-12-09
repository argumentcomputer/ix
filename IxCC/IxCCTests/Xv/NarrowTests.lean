import IxCC.Xv.Select.Driver
import IxCC.Xv.Alloc.Driver
import IxCC.Xv.Validate.Check
import IxCC.Xv.Stacking.Run
import IxCCTests.Lir.Region

/-!
# Known-zero upper bits in selection (`IxCCTests.Xv.NarrowTests`)

A narrow (`w8`) `and`/`or`/`xor` or shift is re-extended with `movzx r32, r8`
unless `Select.argFits` shows its operands already fit the width. Each case
counts the register-source `movzx` rows `Select.select` emits, lowers the
program through allocation, validation and stacking, and compares `Xv.eval`
with `Lir.eval` on inputs whose upper bits are set wherever a register is not
known to fit (so a wrongly dropped extension would change the result):

1. byte loads, `xor`/`and`/`shl`/`xor`-immediate chains and a `select` of two
   fitting values: no `movzx`;
2. parameters (nothing known about them): every result is extended;
3. `add` of two fitting bytes carries into bit 8, and a 64-bit load does not
   fit a byte: both extended;
4. a byte load across a store is not relied on (its window is not pure), and a
   16-bit load does not fit a byte: both extended.
-/

namespace IxCCTests.Xv.NarrowTests

open IxCC IxCC.Lir IxCC.Xv IxCC.Xv.Select IxCCTests.Lir

private def regMovzx (p : VProgram) : Nat :=
  p.funcs.toList.foldl (init := 0) fun acc f =>
    f.blocks.toList.foldl (init := acc) fun acc b =>
      b.body.toList.foldl (init := acc) fun acc inst =>
        match inst with
        | .op o _ args =>
            acc + (if o.mn == .movzx && args.all (fun a => match a with | .r _ => true | _ => false)
              then 1 else 0)
        | _ => acc

private def lowers (p : VProgram) (nParams : Nat) : Bool :=
  match Alloc.run {} p with
  | .error _ => false
  | .ok res =>
      match Validate.run {} p res.outs with
      | .error _ => false
      | .ok lp =>
          let reps : FunId → Option (List Stacking.ArgRep) := fun g =>
            if g == p.main then some (List.replicate nParams .word) else none
          match Stacking.run lp (Stacking.produce lp) reps {} with
          | .error _ => false
          | .ok st => (st.program.checkK).isOk

private def memFromWords (words : List Word) : X86.Memory :=
  let m := Region.initial 7
  words.zipIdx.foldl (init := m) fun acc (w, i) =>
    match acc.write? .w64 (Region.heap + UInt64.ofNat (i * 8)) w with
    | .ok acc' => acc'
    | .error _ => acc

private def sameDone : Lir.Outcome → Lir.Outcome → Bool
  | .ok (v1, _), .ok (v2, _) => v1 == v2
  | _, _ => false

/-- `n` register-source `movzx` rows, lowering, and `Xv.eval = Lir.eval` on every input. -/
private def check (p : Lir.Program) (n : Nat) (inputs : List (List Word × X86.Memory)) : Bool :=
  match Select.select p with
  | .error _ => false
  | .ok vp =>
      regMovzx vp == n &&
      inputs.all (fun (args, mem) =>
        lowers vp args.length &&
        sameDone (Xv.eval vp 100 args mem Region.ctx) (Lir.eval p 100 args mem Region.ctx))

private def one (body : Array Lir.Stmt) (res : VReg) (params : List VReg) : Lir.Program :=
  let b0 : Lir.Block := { body := body, term := .ret [.v res] }
  { funcs := #[{ name := "narrow", conv := .sysvExport "narrow", params := params, results := 1,
                 blocks := #[b0] }], main := 0 }

private def at8 (d : Int) : Lir.Addr := { base := some (.v 0), disp := d }

/-- Byte memory whose bytes all have their top bit set or clear in turn. -/
private def bytesMem : X86.Memory :=
  memFromWords [0xff80_7f01_c3a5_5aff, 0x0123_4567_89ab_cdef, 0x8899_aabb_ccdd_eeff, 0xfedc_ba98_7654_3210]

/-! ## 1. Everything fits: no extension -/

/-- `xtime(a ^ b)` from two byte loads, its `select` with a byte, and a final `xor`. -/
private def fitsProg : Lir.Program :=
  one #[
    .assign 1 (.load .w8 .zero (at8 0)),
    .assign 2 (.load .w8 .zero (at8 1)),
    .assign 3 (.bin .xor .w8 (.v 1) (.v 2)),
    .assign 4 (.bin .shl .w8 (.v 3) (.imm 1)),
    .assign 5 (.bin .and .w8 (.v 3) (.imm 128)),
    .assign 6 (.bin .xor .w8 (.v 4) (.imm 27)),
    .assign 7 (.select .eq .w64 (.v 5) (.imm 0) (.v 4) (.v 6)),
    .assign 8 (.bin .xor .w8 (.v 7) (.v 1)),
    .assign 9 (.bin .shr .w8 (.v 8) (.imm 3)),
    .assign 10 (.bin .or .w8 (.v 9) (.v 2)),
    .assign 11 (.bin .add .w64 (.v 10) (.v 7))
  ] 11 [0]

#guard check fitsProg 0
  [([Region.heap], bytesMem), ([Region.heap + 1], bytesMem), ([Region.heap + 5], bytesMem),
   ([Region.heap + 9], bytesMem)]

/-- The narrow path reduces in the kernel, as `Recheck.run` needs (D17). -/
example : (match Select.run (one #[
    .assign 1 (.load .w8 .zero (at8 0)),
    .assign 2 (.bin .xor .w8 (.v 1) (.imm 27)),
    .assign 3 (.bin .shl .w8 (.v 0) (.imm 1))
  ] 3 [0]) with
    | .ok (q, _) => regMovzx q
    | .error _ => 9) = 1 := by decide +kernel

/-! ## 2. Parameters carry no fact: every result extended -/

/-- `xor`, `shl` and `or` of parameters; `and` with a byte immediate fits. -/
private def paramProg : Lir.Program :=
  one #[
    .assign 3 (.bin .xor .w8 (.v 1) (.v 2)),
    .assign 4 (.bin .shl .w8 (.v 1) (.imm 1)),
    .assign 5 (.bin .or .w8 (.v 4) (.v 2)),
    .assign 6 (.bin .and .w8 (.v 2) (.imm 0x7f)),
    .assign 7 (.bin .add .w64 (.v 3) (.v 5)),
    .assign 8 (.bin .add .w64 (.v 7) (.v 6))
  ] 8 [0, 1, 2]

#guard check paramProg 3
  [([0, 0x1234_5678_9abc_def0, 0xffff_ffff_ffff_ff81], Region.initial 7),
   ([0, 0xff, 0x100], Region.initial 7)]

/-! ## 3. Carries and wide values: extended -/

/-- `add.8` of two fitting bytes leaves bit 8 set on `0xff + 0xff`; an `and.8` of a
64-bit load fits nothing. -/
private def carryProg : Lir.Program :=
  one #[
    .assign 1 (.load .w8 .zero (at8 0)),
    .assign 2 (.bin .add .w8 (.v 1) (.v 1)),
    .assign 3 (.load .w64 .zero (at8 8)),
    .assign 4 (.bin .and .w8 (.v 3) (.v 3)),
    .assign 5 (.bin .add .w64 (.v 2) (.v 4))
  ] 5 [0]

#guard check carryProg 2 [([Region.heap], bytesMem), ([Region.heap + 7], bytesMem)]

/-! ## 4. Side conditions: a store in the window, a wider load -/

/-- `v1` is loaded before a store, so its value at the `xor` is not taken from the
load; `v3` is a 16-bit load, which does not fit a byte. -/
private def sideProg : Lir.Program :=
  one #[
    .assign 1 (.load .w8 .zero (at8 0)),
    .store .w8 (at8 2) (.imm 0x55),
    .assign 2 (.bin .xor .w8 (.v 1) (.imm 3)),
    .assign 3 (.load .w16 .zero (at8 4)),
    .assign 4 (.bin .or .w8 (.v 3) (.imm 1)),
    .assign 5 (.bin .add .w64 (.v 2) (.v 4))
  ] 5 [0]

#guard check sideProg 2 [([Region.heap], bytesMem), ([Region.heap + 8], bytesMem)]

end IxCCTests.Xv.NarrowTests

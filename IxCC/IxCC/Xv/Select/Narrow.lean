import IxCC.Xv.Select.Basic

/-!
# Known-zero upper bits

Lir zero-extends every result to its width, and the narrow (`w8`, `w16`) rules
compute at width 32 (or in a narrow row that keeps the destination's upper
bits), so they re-extend with `movzx`. The extension is the identity when the
operands' upper bits are already zero: `and` with one such operand, `or`/`xor`
with two, a narrow shift of one.

`argFits c bits fuel a` decides that the Lir value of `a` at the current site is
below `2 ^ bits`: an immediate below it, or a register assigned in this block
before the site by a statement whose window up to the site is stable (as for a
fold, `stableFrom`; a load also with no store or call in between), so that the
register holds the statement's value there, and whose value is below it:

- a `bin` at a width of at most `bits` (Lir truncates each result to its width),
  or an `and` of an operand that fits;
- a zero-extending load of at most `bits`;
- a `test` (0 or 1), a copy of a fitting argument, a `select` of two.

It reads only the context, recurses structurally on `fuel` and looks registers
up in `Ctx.defs` (a `NatMap`), so selection stays kernel-evaluable.
-/

namespace IxCC.Xv.Select

open IxCC.Lir (VReg Word)

/-- How far `argFits` follows copies, `select` arms and `and` operands. -/
def narrowFuel : Nat := 4

/-- The Lir value of `a` at the current site is below `2 ^ bits`. -/
def argFits (c : Ctx) (bits : Nat) : Nat → Lir.Arg → Bool
  | _, .imm k => decide (k.toNat < 2 ^ bits)
  | 0, .v _ => false
  | fuel + 1, .v y =>
      match c.defs[y]? with
      | none => false
      | some (j, r) =>
          decide (j < c.site.getD c.size) &&
            stableFrom y r ((c.body.drop j).take (c.site.getD c.size - j)) &&
            match r with
            | .arg a => argFits c bits fuel a
            | .bin .and w a b => decide (w.bits ≤ bits) || argFits c bits fuel a || argFits c bits fuel b
            | .bin _ w _ _ => decide (w.bits ≤ bits)
            | .load w .zero _ =>
                decide (w.bits ≤ bits) && c.effects.all fun p => p ≤ j || c.site.getD c.size ≤ p
            | .test .. => decide (1 ≤ bits)
            | .select _ _ _ _ t f => argFits c bits fuel t && argFits c bits fuel f
            | _ => false

/-- A narrow `x := a o b` (`and`, `or`, `xor`) is already zero-extended at width 32. -/
def aluFits (c : Ctx) (o : Lir.BinOp) (w : X86.Width) (a b : Lir.Arg) : Bool :=
  match o with
  | .and => argFits c w.bits narrowFuel a || argFits c w.bits narrowFuel b
  | .or | .xor => argFits c w.bits narrowFuel a && argFits c w.bits narrowFuel b
  | _ => false

end IxCC.Xv.Select

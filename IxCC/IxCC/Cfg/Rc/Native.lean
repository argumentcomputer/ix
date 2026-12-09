import IxCC.Cfg.Rc.Check
import IxCC.Cfg.Rc.Raw
import IxCC.Cfg.Rc.Inline
import IxCC.Cfg.Rc.Prune
import IxCC.Cfg.Rc.InlineWrappers
import IxCC.Cfg.Rc.FastDec
import IxCC.Rt.Lower
import IxCC.Rt.Switches
import IxCC.Lir.WellFormed

set_option autoImplicit false
namespace IxCC.Cfg.Rc.Native

def consume (P : Program) (l : Layout) (i : Instr) : Except String Instr := do
  if reserved P.base.size i then
    match decode P.base.size i with
    | some (_, .inc _ 1) | some (_, .dec _) => return i
    | _ => throw "native RC accepts only well-formed inc1/dec markers"
  if isReuseOp P.base.size i then
    match decodeReset P.base.size i, decodeReuse P.base.size i with
    | some (slotReg, x, ci, mask, uniq), none =>
      let some c := l.ctors[ci]? | throw "reset references unknown constructor index"
      if c.tag > Rt.maxTag then throw "reset constructor tag exceeds physical header"
      if c.arity > Rt.maxFields then throw "reset constructor exceeds scanned fields"
      let callee := if uniq then l.resetUWrapper ci else l.resetWrapper ci
      return .bind slotReg (.fir (.call callee [.var x, .lit (.nat mask)]))
    | none, some (dst, slotReg, ci, uniq, args) =>
      let some c := l.ctors[ci]? | throw "reuse references unknown constructor index"
      if args.length != c.arity then throw "reuse argument count mismatch"
      if c.tag > Rt.maxTag then throw "reuse constructor tag exceeds physical header"
      if c.arity > Rt.maxFields then throw "reuse constructor exceeds scanned fields"
      if args.contains (.var dst) || dst == slotReg then
        throw "reuse overwrites an input register"
      let callee := if uniq then l.reuseUWrapper ci else l.reuseWrapper ci
      return .bind dst (.fir (.call callee (.var slotReg :: args)))
    | _, _ => throw "native RC accepts only well-formed reset/reuse markers"
  if isEnsureUniqOp P.base.size i then
    throw "ensureUnique markers require the certified RC array lowering"
  match i with
  | .bind x (.alloc c args kind) =>
    unless kind == .shared && c.fieldKinds.length == c.nobj &&
        c.fieldKinds.all (· == .shared) && args.length == c.arity &&
        Fir.CtorInfo.ofKey P.base.ctors c.key == some c do
      throw "allocation is not a table-bound shared constructor"
    if c.tag > Rt.maxTag then throw "constructor tag exceeds physical header"
    if P.base.known.natZero == some c.key || P.base.known.natSucc == some c.key then
      throw "Nat constructor allocation is not admitted"
    if c.fieldless then return i
    if args.contains (.var x) then throw "allocation overwrites an input field"
    if c.arity > Rt.maxFields then throw "constructor exceeds the counted heap's scanned fields"
    let some index := ctorIndex l c.key | throw "missing allocation wrapper"
    return .bind x (.fir (.call (l.allocWrapper index) args))
  | .bind _ (.fir (.prim (.arr _) _)) =>
    throw "array primitives require the certified RC array lowering"
  | _ => return i

def consumeFunction (P : Program) (l : Layout) (fd : Cfg.Fun) : Except String Cfg.Fun := do
  let blocks ← fd.blocks.mapM fun b => do
    let body ← b.body.mapM (consume P l)
    pure { b with body }
  return { fd with blocks }

end IxCC.Cfg.Rc.Native

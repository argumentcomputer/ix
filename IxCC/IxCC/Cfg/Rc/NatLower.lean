import IxCC.Cfg.Rc.Public
import IxCC.Rt.BigNat.Dispatch

/-! # The reference-counted route with arbitrary-precision `Nat` (`Cfg.Rc.NatLower`)

Design `ONE-PIPELINE.md` §4.1–4.2. Once the arbitrary-precision library is linked, a `Nat` at or
above `2^63` is a limb cell (`Rt.BigNat.NatVal`: an even, 8-aligned address of a canonical
little-endian limb array), and every `Nat` primitive lowers to its fixnum fast path inline plus a
cold call of the library's entry for the primitive (`Rt.Lower.natSlowCode`, chosen by
`Rt.Lower.Tables.natSlow`). The entry borrows its operands and returns an owned result.

`lower … none` is today's route (`Native.lower`): every `Nat` a tagged immediate, the overflow
edge `fail natOverflow` (design §4.7). `lower … (some E)` is the linked route:

* each `Nat` primitive but `natPow`/`natGcd` has the slow path `slowOf E op`;
* `natPow` and `natGcd` call the runtime procedures `rt_nat_pow_big`/`rt_nat_gcd_big`
  (`Rt.Procs.natPowBig E.pow`, `natGcdBig E.gcd`, at the same function ids as `rt_nat_pow` and
  `rt_nat_gcd`), which keep the fixnum fast paths and tail call the entry otherwise;
* no `Bool` switch is fused with a `Nat` comparison (`Rt.Lower.fusedCompare`);
* a `Nat.succ` projection is declined: for a limb cell the predecessor is a fresh value, not a
  borrowed field, so the front end peels with `natPred` instead (design §4.2);
* increments and decrements need no new code: `rt_rc_inc`/`rt_rc_dec` and their inlined fast
  paths already skip an odd (tagged) word and a static cell, and `rt_rc_dec` recycles a cell
  without scanned fields (a limb cell) at once.

Not yet handled: a literal at or above `2^63` at a tagged position still ends its block with
`fail natOverflow` (`Rt.Lower.withOperands`); design §4.1's `.rodata` cell has no counterpart on
the certified object (notes `nat-rc.md`, "Design gap"). No theorem covers `some E` yet; the
obligations are listed in the notes. -/

set_option autoImplicit false
namespace IxCC.Cfg.Rc.NatLower

/-- **The linked library's entries** (lane nat-link's interface, `notes/nat-link.md` "Interface:
slow path" v1): for each `Nat` primitive, the function its slow path calls, the unit's entry in
the linked program (`Link.slowProcs`). Each borrows its operands and returns an owned result. Here
`pow` and `gcd` are the unit's entries too; the route reaches them through the runtime procedures
`rt_nat_pow_big`/`rt_nat_gcd_big` (`powProc`, `gcdProc`). -/
abbrev Entries := Rt.BigNat.BigNatProcs

/-- The slow path of each primitive's inline code. `natPow` and `natGcd` have none here: their
code is a call of a runtime procedure, which reaches the entry itself (`powProc`, `gcdProc`). -/
def slowOf (E : Entries) : Lam.Prim → Option Lir.FunId
  | .natAdd => some E.add
  | .natSub => some E.sub
  | .natPred => some E.pred
  | .natMul => some E.mul
  | .natDiv => some E.div
  | .natMod => some E.mod
  | .natBeq => some E.beq
  | .natBle => some E.ble
  | .natBlt => some E.blt
  | .natLand => some E.land
  | .natLor => some E.lor
  | .natXor => some E.xor
  | .natShl => some E.shl
  | .natShr => some E.shr
  | _ => none

/-- The slow-path library entry for any of the 16 arbitrary-precision `Nat` primitives:
`slowOf E` for the 14 inline shapes, `E.pow` for `natPow`, and `E.gcd` for `natGcd`. -/
def entryOf (E : Entries) : Lam.Prim → Option Lir.FunId
  | .natPow => some E.pow
  | .natGcd => some E.gcd
  | op => slowOf E op

/-- The lowering tables of the route: unchanged without a library, else with its slow paths. -/
def tablesWith (E : Option Entries) (T : Rt.Lower.Tables) : Rt.Lower.Tables :=
  match E with
  | none => T
  | some E => { T with natSlow := slowOf E }

/-- The procedure at `natPow`'s id: `rt_nat_pow`, or with a library `rt_nat_pow_big`. -/
def powProc : Option Entries → Lir.Func
  | none => Rt.Procs.natPow
  | some E => Rt.Procs.natPowBig E.pow

/-- The procedure at `natGcd`'s id: `rt_nat_gcd`, or with a library `rt_nat_gcd_big`. -/
def gcdProc : Option Entries → Lir.Func
  | none => Rt.Procs.natGcd
  | some E => Rt.Procs.natGcdBig E.gcd

/-- Whether an instruction projects a `Nat` successor's field. -/
def succProj (P : Cfg.Program) : Cfg.Instr → Bool
  | .bind _ (.proj _ c _) => P.known.natSucc == some c
  | _ => false

/-- No instruction of the program projects a `Nat` successor's field. -/
def noSuccProj (P : Cfg.Program) : Bool :=
  (List.range P.size).all fun f =>
    match P.fun? f with
    | some fd => fd.blocks.all fun b => !(b.body.any (succProj P))
    | none => true

/-- **The native lowering of the reference-counted route, with the library's entries `E` when it
is linked.** `Native.lower`'s steps, with the tables `tablesWith E`, the runtime procedures
`powProc E`/`gcdProc E`, and, with a library, no `Nat` successor projection. -/
def lower (config : Rt.Config) (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code)
    (P : Program) (E : Option Entries) (borrows : Own.Plain.BorrowSigs := .leaf)
    (uniqs : Own.Plain.UniqSigs := .leaf) : Except String Rt.Lowered := do
  unless checkProgram F bodies P borrows uniqs do throw "unchecked RC Cfg candidate"
  (Rt.checkSwitches P.base).mapError (·.render)
  let some main := P.base.exports.head? | throw "no exports"
  let l : Native.Layout := ⟨P.base.size, P.base.ctors.filter (fun c => c.arity > 0)⟩
  unless l.ctors.all (fun c => (Rt.Rc.CellLayout.ofFields c.arity c.tag).ok) do
    throw "constructor table has a layout the counted heap does not allocate"
  let pairs ← (List.range P.base.size).mapM fun f => do
    let some fd := P.base.fun? f | throw "missing admitted source function"
    let lowered ← Native.consumeFunction P l fd
    pure (f, lowered)
  let consumed : Cfg.Program := { P.base with funs := Src.NatMap.ofList pairs }
  unless Raw.rawOk P.raw consumed do
    throw "the raw word layout fails the native flow check"
  if E.isSome && !noSuccProj consumed then
    throw "a Nat successor projection on the arbitrary-precision route (the front end peels with natPred)"
  let named := P.base.exports.zipIdx.map fun (f, i) =>
    (f, Rt.Lower.symbolOf ((config.names[i]?).getD s!"root{i}"))
  let roots := named.map fun (f, symbol) => (f, (named.lookup f).getD symbol)
  let tables := tablesWith E (Raw.rawTables P.raw consumed
    { Rt.Lower.tables consumed with natPow := l.init + 1, natGcd := l.init + 2 })
  let funcs ← (Rt.Lower.functions tables consumed roots (List.range P.base.size)).mapError Rt.Error.render
  let wrappers := [Native.incrementWrapper l.incProc, Native.decrementWrapper l.decProc] ++
    l.ctors.zipIdx.map (fun (c, i) => Native.allocationWrapper (l.allocProc i) c.arity)
  let procedures := [Rt.Rc.Procs.inc, Rt.Rc.Gen.dec] ++
    l.ctors.map (fun c => Rt.Rc.Gen.alloc (Rt.Rc.CellLayout.ofFields c.arity c.tag))
  let resetWrappers := l.ctors.map fun c =>
    let lay := Rt.Rc.CellLayout.ofFields c.arity c.tag
    Native.mkResetWrapper l.isUniqueProc l.incProc l.decProc lay (lay.cls?.getD 0)
  let resetUWrappers := l.ctors.map fun c =>
    let lay := Rt.Rc.CellLayout.ofFields c.arity c.tag
    Native.mkResetUWrapper l.decProc lay (lay.cls?.getD 0)
  let reuseWrappers := l.ctors.zipIdx.map fun (c, i) =>
    let lay := Rt.Rc.CellLayout.ofFields c.arity c.tag
    Native.mkReuseWrapper (l.allocProc i) lay (lay.cls?.getD 0)
  let reuseUWrappers := l.ctors.map fun c =>
    let lay := Rt.Rc.CellLayout.ofFields c.arity c.tag
    Native.mkReuseUWrapper lay (lay.cls?.getD 0)
  let reuseProcs := [Rt.Rc.Gen.isUnique] ++ resetWrappers ++ resetUWrappers ++
    reuseWrappers ++ reuseUWrappers
  let raw : Lir.Program := { funcs := (funcs ++ wrappers ++ procedures ++
    [Rt.Procs.cxInit, powProc E, gcdProc E] ++ reuseProcs).toArray, main }
  let program : Lir.Program :=
    (Prune.pruneDeadRuntime l (FastDec.install l (InlineWrappers.inlineProgram l
      (Prune.pruneUnusedReuse l (Inline.inlineProgram l raw))))).splitCriticalEdges
  program.check
  return {
    program
    init := l.init
    natPow := l.init + 1
    natGcd := l.init + 2
    roots }

/-- `Public.lower` over `lower … E`: the release entry `cx_drop` appended. -/
def lowerPublic (config : Rt.Config) (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code)
    (P : Program) (E : Option Entries) (borrows : Own.Plain.BorrowSigs := .leaf)
    (uniqs : Own.Plain.UniqSigs := .leaf) : Except String Public.Lowered := do
  let original ← lower config F bodies P E borrows uniqs
  let layout : Native.Layout := ⟨P.base.size, P.base.ctors.filter (fun c => c.arity > 0)⟩
  let drop := original.program.funcs.size
  let program : Lir.Program :=
    { original.program with funcs := original.program.funcs.push (Public.dropWrapper layout.decProc) }
  program.check
  return { runtime := { original with program }, drop }

end IxCC.Cfg.Rc.NatLower

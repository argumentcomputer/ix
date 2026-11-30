import IxCC.Recheck.Rc.Replay
import IxCC.Link.Fir
import IxCC.Link.NatLib
import IxCC.Link.UnitId

/-! # The reference-counted route with the `Nat` unit linked (`IxCC.Link.Route`)

Design note: `plans/ONE-PIPELINE.md`, section 4.4, decision D5(a). `runLinked id L` is
`RcReplay.run` with one step added after `Fir.lower`: the program's `Fir` is linked with the unit's
image (`linkFir`), and the back half (sinking, ownership admission, `Cfg.Rc`, the native lowering,
the back end) runs over the linked program. Before anything else the image's bytes must have the
identity's digest (`UnitId.check`); otherwise the route refuses (`fir.unit`).

Today the native lowering is still the transitional one: a `Nat` primitive's overflow edge is
`fail natOverflow`, and no function of the program calls the unit. Lane N2's lowering, which sends
the slow path of primitive `op` to `slowFn P.size L op`, is what `LinkStatement`
(`IxCC.Link.Statement`) is about; it replaces the lowering call below when it lands, and the
statement does not change.
-/

set_option autoImplicit false

namespace IxCC.Link

open IxCC.Recheck (Config Err)

/-! ## Sources of `natOverflow` the linked route declines

`LinkedSound`'s second clause (no `natOverflow` on inputs the ABI passes) must hold of every program
`runLinked` accepts. Besides the `Nat` primitives' overflow edges (lane N2's lowering replaces them
by slow-path calls), the native lowering (`Rt.Lower`) reports `natOverflow` in two more places, and
`runLinked` declines a program that has one, by a decidable check on the `Cfg.Rc` candidate (with its
raw-word layout) before the back half. Each check is lifted when its fix lands.

* **O13, a literal the lowering cannot place**: a `Nat` literal at or above `2^63` at a tagged
  operand position (`Rt.Lower.withOperands`, an edge argument, a fused comparison), or at or above
  `2^64` at a raw one (`Rt.Lower.rawOperand`). Raw positions counted: the operands of a 64-bit word
  primitive on the raw path (`Rt.Lower.rawPrim`); every other position is counted tagged, which may
  decline a literal a raw parameter would have taken. Fix: the region literal pool (lead's option B,
  after lane N2's O4/O5).
* **O14, a 64-bit word result at a tagged position**: a 64-bit word primitive whose result can reach
  `2^63` (every one but the decisions, `clz64` and the carry/borrow bits; `convert` only to 64 bits)
  bound to a variable the raw layout does not hold raw goes through `Rt.Lower.checked64`. Fix: EP1
  L5's raw words, or a slow path for `toNat` (`NatEntry.ofWord64`).

The third source on lane N2's list, **O12** (a result at or above `2^63` read back), is not a
`natOverflow`: a limb-cell result reads back as no observation. It is excluded in `LinkedSound` by an
input predicate (`Link.ResultsBelow`), a seam named there. -/

/-- A literal at or above `lim`. -/
def bigLit (lim : Nat) : Fir.Arg → Bool
  | .lit (.nat n) => decide (lim ≤ n)
  | _ => false

/-- A 64-bit word operation whose result can reach `2^63`. -/
def wordResultBig : Src.WordOp → Bool
  | .decEq | .decLt | .decLe | .clz64 | .addCarryOut | .subBorrowOut => false
  | .convert to => to == .w64
  | _ => true

/-- A place where the native lowering would report `natOverflow` (outside a `Nat` primitive). -/
inductive OverflowSite where
  /-- O13: function `f`, the place, the literal. -/
  | literal (f : Nat) (place : String) (n : Nat)
  /-- O14: function `f`, the variable, the operation. -/
  | word (f : Nat) (x : Nat) (op : Src.WordOp)

def OverflowSite.render : OverflowSite → String
  | .literal f place n => s!"O13: function {f}, {place}: literal {n}"
  | .word f x op => s!"O14: function {f}, v{x} := {repr op} (64-bit) at a tagged position"

def litSites (f : Nat) (place : String) (lim : Nat) (as : List Fir.Arg) : List OverflowSite :=
  as.filterMap fun
    | .lit (.nat n) => if lim ≤ n then some (.literal f place n) else none
    | _ => none

def firRhsArgs : Fir.Rhs → List Fir.Arg
  | .arg a => [a]
  | .ctor _ as => as
  | .proj .. => []
  | .prim _ as => as
  | .call _ as => as

def instrSites (L : Cfg.Rc.RawLayout) (f : Nat) : Cfg.Instr → List OverflowSite
  | .bind x (.fir (.prim (.word .w64 op) as)) =>
    let rawPath := L.isRaw f x || as.any fun
      | .var y => L.isRaw f y
      | _ => false
    litSites f s!"v{x}" (if rawPath then 2 ^ 64 else natImmLimit) as ++
      (if wordResultBig op && !L.isRaw f x then [.word f x op] else [])
  | .bind x (.fir r) => litSites f s!"v{x}" natImmLimit (firRhsArgs r)
  | .bind x (.alloc _ as _) => litSites f s!"v{x}" natImmLimit as
  | .bind _ (.proj ..) => []

def termSites (f : Nat) : Cfg.Term → List OverflowSite
  | .jump e => litSites f "edge" natImmLimit e.args
  | .switch _ alts d =>
    alts.flatMap (fun a => litSites f "edge" natImmLimit a.2.args) ++
      (d.map fun e => litSites f "edge" natImmLimit e.args).getD []
  | .ret a => litSites f "ret" natImmLimit [a]
  | .tcall _ as => litSites f "tail call" natImmLimit as
  | .trap => []

/-- **Every O13 and O14 site of a candidate.** Empty: the native lowering reports `natOverflow`
only in a `Nat` primitive. -/
def natOverflowSites (P : Cfg.Rc.Program) : List OverflowSite :=
  (List.range P.base.size).flatMap fun f =>
    match P.base.fun? f with
    | some fd => fd.blocks.flatMap fun b => b.body.flatMap (instrSites P.raw f) ++ termSites f b.term
    | none => []

/-- The front half of the linked route: `RcReplay.runFront` with the unit linked at `Fir`. -/
def runFrontLinked (id : UnitId) (L : NatLib) (cfg : Config) (P : Src.Program) (c : Recheck.RcReplay.Cert) :
    Except Err Recheck.RcReplay.Front := do
  unless id.check L.bytes do
    throw { stage := .fir, code := "fir.unit", message := "the Nat unit's image does not have the pinned digest" }
  let (src, checked) ← Recheck.front cfg P c.base
  let (lam, _) ← (Lam.erase src checked).mapError Err.ofErase
  let anf ← Recheck.anfOf c.base src lam
  let rawFir ← (Fir.lower anf).mapError Err.ofFir
  let linked ← (linkFir rawFir L.prog).mapError fun message =>
    { stage := .fir, code := "fir.link", message }
  let fir := Own.Plain.Sink.run linked.prog
  let own ← (Own.Plain.Certificate.admit fir c.own).mapError fun message =>
    { stage := .cert, code := "own.plain", message }
  let some candidate₀ := Cfg.Rc.generate fir own.bodies |
    throw { stage := .rt, code := "rc.cfg", message := "ownership candidate lowering declined" }
  let candidate := Cfg.Rc.Raw.withLayout fir candidate₀
  unless Cfg.Rc.checkScopedProgram fir own.bodies candidate own.borrows own.uniqs do
    throw { stage := .rt, code := "rc.scope", message := "scoped dense-source RC gate refused" }
  match natOverflowSites candidate with
  | [] => pure ()
  | s :: rest =>
    throw { stage := .rt, code := "link.natOverflow"
            message := s!"{s.render} (and {rest.length} more): the linked route declines it" }
  Recheck.checkParams cfg candidate.base (candidate.base.exports.zipIdx.map fun (f, i) => (i, f))
  let lowered ← (Cfg.Rc.Public.lower { names := cfg.names } fir own.bodies candidate own.borrows own.uniqs).mapError fun message =>
    { stage := .rt, code := "rc.lower", message }
  return {
    src, checked, lam, anf, fir, own, cfg := candidate
    lowered := lowered.runtime, drop := lowered.drop }

/-- **The linked route**: `RcReplay.run` over `runFrontLinked`. -/
def runLinked (id : UnitId) (L : NatLib) (cfg : Config) (P : Src.Program) (c : Recheck.RcReplay.Cert) :
    Except Err Recheck.RcReplay.Artifact := do
  let f ← runFrontLinked id L cfg P c
  let root := (f.src.roots.head?.map (·.1)).getD default
  let provenance := cfg.provenance.getD (.ixir1Policy root 3 1)
  let cfg := { cfg with provenance := some provenance }
  let (_, xl, stacked, program, exports) ← Recheck.RcReplay.backTyped cfg f root c.base
  Recheck.checkSymbols stacked.exports
  let backend ← (Backend.finish xl.main stacked program exports provenance).mapError Err.ofBackend
  let rows := (List.range f.src.roots.length).zip
    (f.src.roots.zip (f.cfg.base.exports.zip f.lowered.roots))
  return { front := f, backend, roots := Recheck.rootsOf cfg f.src f.cfg.base f.lowered rows }

end IxCC.Link

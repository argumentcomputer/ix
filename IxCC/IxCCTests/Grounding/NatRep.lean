import IxCC.Recheck.Rc.Produce
import IxCC.Src.AutoHints
import IxCC.Ground.Pipeline
import IxCC.Shape.Src.ProduceT

/-! # `tests-grounding natrep CLOSURE EQUATIONS`: the representation primitives ground

A root calling a limb-library entry (`IxCC.BigNat.NatEntry.add`, `mul`, `div`) reaches
`IxCC.NatRep.toLimbs` and `IxCC.NatRep.ofLimbs`. On a closure that carries their four canonical
equations (`IxCC.NatRep.toLimbs_zero_eqn`, `toLimbs_succ_eqn`, `ofLimbs_nil_eqn`,
`ofLimbs_cons_eqn`) and a sidecar proposing them, each root is read as the RC front reads it
(`RcReplay.produceFir`), and:

* the table resolves both primitives by a theorem (`Src.Table.checkNatRepOp`), not by the
  theorem-free entry;
* the array grounding (`IxCC.Correct.groundCheckA`) accepts;
* the trap-allowing shape check (`SrcShape.certOkT`, `SrcShape.natRootOk`) accepts the produced
  certificate.

Negative controls, each refused by name: the successor equation's proposal dropped (the entry
falls back to the theorem-free one, which `natRepB` refuses); a second closure, the same roots
without `toLimbs_zero_eqn` (the grounding finds no zero equation; a sidecar cannot remove it from
the first closure, where proposal discovery reads it); the successor proposal naming
`ofLimbs_cons_eqn` (the
table refuses its statement); the four stored statements read under swapped keys
(`natRepStoredB`); and `toLimbs`/`ofLimbs` instances at a wrong argument or result shape, or at
levels `[0]` (`SrcShape.entryOkT`).

The closures are passed on the command line: they are scratch artifacts, not committed fixtures. -/

namespace IxCCTests.Grounding.NatRep

open IxCC IxCC.Src IxCC.Grounding IxCC.Correct
open IxCC.Shape (Shape arrows)

/-- A root read as the RC front reads it. -/
structure Read where
  front : Recheck.RcReplay.ProducedFir
  kernel : Src.KernelFront.Kernel
  root : CId
  addr : Ixon.Address

def read (bytes : ByteArray) (json : Lean.Json) (root : String) : IO Read := do
  let env ← IO.ofExcept (Ixon.V3.decodeAnonymousEnv bytes)
  let (json, _) ← IO.ofExcept (Src.AutoHints.normalizeEquationsJson env json [root])
  let inp ← match Recheck.ingress bytes json [root] with
    | .ok i => pure i
    | .error e => throw (IO.userError s!"ingress: {e.message}")
  let front ← match Recheck.RcReplay.produceFir (Recheck.Config.forInput {} inp) inp with
    | .ok f => pure f
    | .error e => throw (IO.userError s!"produceFir: {e.code} {e.message}")
  let some (addr, r) := front.src.roots.head? | throw (IO.userError "no root")
  pure { front, kernel := inp.kernel, root := r, addr }

def Read.src (l : Read) : Program := l.front.src

def Read.closure (l : Read) : List CId := slWithArraysP l.src (closureOf l.src l.root)

def Read.ground (l : Read) : Except String Abi :=
  let view : View := fun o =>
    match o with
    | some (.nat n) => some (some (.nat n))
    | _ => none
  groundCheckA l.kernel l.src l.front.checked l.front.relevance view l.addr

/-- `true` when the entry of `op` in the root's closure is resolved by a theorem of the program. -/
def byTheorem (l : Read) (op : ArrayOp) : Bool :=
  match natRepEntryP l.src l.closure op with
  | some (c, thm) => thm != c && (l.src.decl? thm matches some (.defn .thm ..))
  | none => false

/-- `true` when the entry of `op` is the theorem-free one. -/
def theoremFree (l : Read) (op : ArrayOp) : Bool :=
  match natRepEntryP l.src l.closure op with
  | some (c, thm) => thm == c
  | none => false

def mentions (s part : String) : Bool := (s.splitOn part).length ≥ 2

def mapTheorems (json : Lean.Json) (f : Array Lean.Json → Array Lean.Json) : Lean.Json :=
  match json.getObjValD "theorems" with
  | .arr xs => json.setObjVal! "theorems" (.arr (f xs))
  | _ => json

def theoremOf (x : Lean.Json) : String :=
  match x.getObjValAs? String "theorem" with
  | .ok s => s
  | .error _ => ""

def dropTheorem (json : Lean.Json) (thm : String) : Lean.Json :=
  mapTheorems json fun xs => xs.filter fun x => theoremOf x != thm

def retarget (json : Lean.Json) (thm thm' : String) : Lean.Json :=
  mapTheorems json fun xs => xs.map fun x =>
    if theoremOf x == thm then x.setObjVal! "theorem" (.str thm') else x

def run (closure eqs noZero : String) : IO Bool := do
  let failures ← IO.mkRef (0 : Nat)
  let check := fun (ok : Bool) (msg : String) => do
    if ok then IO.println s!"natrep ok: {msg}"
    else
      IO.eprintln s!"natrep FAIL: {msg}"
      failures.modify (· + 1)
  let bytes ← IO.FS.readBinFile closure
  let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile eqs))
  for root in ["IxCC.BigNat.NatEntry.add", "IxCC.BigNat.NatEntry.mul",
      "IxCC.BigNat.NatEntry.div"] do
    let l ← read bytes json root
    check (byTheorem l .toLimbs && byTheorem l .ofLimbs)
      s!"{root}: toLimbs and ofLimbs resolve by their theorems"
    match l.ground with
    | .ok _ => check true s!"{root}: groundCheckA accepts"
    | .error e => check false s!"{root}: groundCheckA refuses: {e}"
    let sc := SrcShape.Produce.produceAllT l.src [l.root]
    let n := arityOf l.src l.root
    check (SrcShape.certOkT l.src sc && SrcShape.natRootOk l.src sc 0 n)
      s!"{root}: certOkT {SrcShape.certOkT l.src sc}, natRootOk {SrcShape.natRootOk l.src sc 0 n}"
  let add := "IxCC.BigNat.NatEntry.add"
  -- the successor equation's proposal dropped: the theorem-free entry, refused by name
  let l ← read bytes (dropTheorem json "IxCC.NatRep.toLimbs_succ_eqn") add
  match l.ground with
  | .ok _ => check false "without toLimbs_succ_eqn: groundCheckA accepts"
  | .error e =>
    check (theoremFree l .toLimbs && mentions e "array")
      s!"without toLimbs_succ_eqn: theorem-free toLimbs entry refused ({e})"
  -- a closure without the zero equation (the search `natRepKeysP` finds none): refused by name
  let l ← read (← IO.FS.readBinFile noZero) (dropTheorem json "IxCC.NatRep.toLimbs_zero_eqn") add
  match l.ground with
  | .ok _ => check false "closure without toLimbs_zero_eqn: groundCheckA accepts"
  | .error e =>
    check (byTheorem l .toLimbs && mentions e "array")
      s!"closure without toLimbs_zero_eqn: refused ({e})"
  -- the successor proposal naming another statement: the table refuses it by name
  let l ← read bytes (retarget json "IxCC.NatRep.toLimbs_succ_eqn" "IxCC.NatRep.ofLimbs_cons_eqn")
    add
  let diag := l.front.tableDiags.any fun d => mentions d.message "canonical equation"
  match l.ground with
  | .ok _ => check false "tampered toLimbs statement: groundCheckA accepts"
  | .error e =>
    check (diag && theoremFree l .toLimbs && mentions e "array")
      s!"tampered toLimbs statement: table diagnostic {diag}, refused ({e})"
  -- the stored statements under swapped keys
  let l ← read bytes json add
  let env := l.kernel.acc.env
  let κ := keyMap l.kernel.rd
  let cx := l.kernel.acc.ctx
  let key : Ixon.Address → Option KKey := fun a => (cx.keyAt (Src.KernelFront.kaddr a)).toOption
  match towKeys? l.src κ .w64, arrayAuxOfEnv? env key with
  | some tk, some aux =>
    match natRepKeysP l.src env κ l.closure tk aux.ak with
    | some nk =>
      check (natRepStoredB env tk aux.ak nk) "natRepStoredB accepts the found keys"
      check (!natRepStoredB env tk aux.ak { nk with thmToSucc := nk.thmOfCons } &&
          !natRepStoredB env tk aux.ak { nk with thmToZero := nk.thmOfNil } &&
          !natRepStoredB env tk aux.ak { nk with toLimbs := nk.ofLimbs, ofLimbs := nk.toLimbs })
        "natRepStoredB refuses swapped statements and swapped primitives"
    | none => check false "natRepKeysP finds no keys"
  | _, _ => check false "no UInt64 tower keys or array keys"
  -- shape instances at wrong shapes
  match natRepEntryP l.src l.closure .toLimbs, natRepEntryP l.src l.closure .ofLimbs with
  | some (cT, _), some (cO, _) =>
    let wrong : List (CId × Levels × Shape) :=
      [(cT, [], arrows [.nat] .nat), (cT, [], arrows [.arr (.word .w64) none] (.arr (.word .w64) none)),
       (cT, [0], arrows [.nat] (.arr (.word .w64) none)),
       (cO, [], arrows [.nat] .nat), (cO, [], arrows [.arr .nat none] .nat),
       (cO, [0], arrows [.arr (.word .w64) none] .nat)]
    for (c, ls, σ) in wrong do
      let cert : SrcShape.Cert := { insts := [(c, ls, σ)], enums := [], datas := [] }
      check (!SrcShape.entryOkT l.src cert c ls σ && !SrcShape.certOkT l.src cert)
        s!"shape: instance of c{c} at {ls} refused (entryOkT, certOkT)"
  | _, _ => check false "no toLimbs/ofLimbs entries"
  let n ← failures.get
  IO.println s!"natrep: {n} failure(s)"
  return n == 0

end IxCCTests.Grounding.NatRep

import IxCC.Ground.LetTyped
import IxCCTests.Grounding.LetWit

/-! # `tests-grounding`: Route M (`LetTyped`) `let`-under-binder checks

Verifies that Route M (`IxCC.Ground.LetTyped` / `IxCCGrounding.LetTyped`) strictly widens
`corrStrSPB` / `headRegimeSB`:
1. On `fib`'s root, planting `let x := v; (λ (_ : Nat → Nat). x) (λ n : Nat. n)` (a `let`
   whose copy sits under a non-closed function domain, where `subAt0B`, `cloSite?`, and `witSite?`
   all return `none`):
   - the landed decider (`corrSB` / `failing`) refuses it at `valueCorr`;
   - Route M (`corrLetSB` / `valueCorrLetB` / `letTypedCheckB` / `headRegimeSBL`) accepts it
     and SrcEval still reads back `55` (`Zeta.fibOut`).
2. Negative controls:
   - a copy containing a `.const` with mismatched universe-level arity is refused by
     `letTypedCheckB`;
   - an ill-typed application in the `let`-bound value (`0 0`) is refused by `letTypedCheckB`. -/

namespace IxCCTests.Grounding.LetTyped

open IxCC IxCC.Grounding IxCCTests.Grounding
open IxCC.Src (Term)
open IxCCTests.Src (Assert expect)

def run : IO Bool := do
  let a : Assert ← IO.mkRef 0
  try
    let some fs := subjects.head? | throw (IO.userError "no subject")
    let (fi, _) ← load fs
    let some (.defn _ _ _ _ v) := fi.src.decl? fi.rootId | throw (IO.userError "fib: no root value")
    let some (.defnInfo _ val _) := fi.env.find? (fi.κ fi.rootId)
      | throw (IO.userError "fib: no stored root value")
    let some natC := fi.src.known.nat | throw (IO.userError "fib: no Nat")
    let natT : Term := .const natC []
    let natK : KExpr := .const Ix.Kernel.natName []
    let lt (x b : Term) : Term := .letE false (.value .many) default (.sort .zero) x b
    let app (f x : Term) : Term := .app f x default default
    let lam (d b : Term) : Term := .lam default d b
    let fnT : Term := .pi default natT natT
    let fnK : KExpr := .forallE natK natK bmN
    let idT : Term := lam natT (.var 0)
    let idK : KExpr := .lam natK (.bvar 0) bmN
    -- Positive Route M plant: `let x := v; (λ (_ : Nat → Nat). x) (λ (n : Nat). n)`
    let some plant := Zeta.setRoot fi
        (lt v (app (lam fnT (.var 1)) idT))
        (some (.app (.lam fnK val bmN) idK))
        | throw (IO.userError "fib: route M plant")
    expect a (failing plant == ["valueCorr"])
      s!"letTyped: landed decider should refuse non-const domain at [valueCorr], got {failing plant}"
    expect a (plant.Sl.all (valueCorrLetB plant.src plant.env plant.κ plant.lpsOf))
      s!"letTyped: valueCorrLetB should accept Route M plant"
    expect a (plant.Sl.all (eqnCorrLetB plant.src plant.env plant.κ plant.lpsOf))
      s!"letTyped: eqnCorrLetB should accept Route M plant"
    expect a (letTypedCheckB plant.src plant.env plant.κ plant.lpsOf plant.ann plant.Sl)
      s!"letTyped: letTypedCheckB should accept Route M plant"
    expect a (headRegimeSBL plant.src plant.env plant.κ plant.lpsOf plant.ann plant.Sl)
      s!"letTyped: headRegimeSBL should accept Route M plant"
    expect a (Zeta.fibOut plant == some (.nat 55))
      s!"letTyped: Route M plant should read back 55, got {repr (Zeta.fibOut plant)}"
    -- Negative control 1: bad universe level arity on `Nat` in `let`-bound value
    let badConstT : Term := .const natC [.zero]
    let badConstK : KExpr := .const Ix.Kernel.natName [.zero]
    let some badConst := Zeta.setRoot fi
        (lt badConstT (app (lam fnT (.var 1)) idT))
        (some (.app (.lam fnK badConstK bmN) idK))
        | throw (IO.userError "fib: badConst plant")
    expect a (!letTypedCheckB badConst.src badConst.env badConst.κ badConst.lpsOf badConst.ann badConst.Sl)
      s!"letTyped: negative control (mismatched level count) must be refused by letTypedCheckB"
    -- Negative control 2: ill-typed application `0 0` in `let`-bound value (relevant)
    let badAppT : Term := app (.natLit 0) (.natLit 0)
    let badAppK : KExpr := .app (litE 0) (litE 0)
    let some badApp := Zeta.setRoot fi
        (lt badAppT (app (lam fnT (.var 1)) idT))
        (some (.app (.lam fnK badAppK bmN) idK))
        | throw (IO.userError "fib: badApp plant")
    expect a (!letTypedCheckB badApp.src badApp.env badApp.κ badApp.lpsOf badApp.ann badApp.Sl)
      s!"letTyped: negative control (ill-typed application 0 0) must be refused by letTypedCheckB"
    IO.println s!"letTyped: Route M accepts non-const domain plant on fib (55) refused by landed \
      valueCorr; negative controls (bad level count, ill-typed app) refused"
    IO.println s!"tests-grounding (letTyped): {← a.get} assertions passed"
    return true
  catch error =>
    IO.eprintln s!"FAIL: grounding (letTyped): {error}"
    return false

end IxCCTests.Grounding.LetTyped

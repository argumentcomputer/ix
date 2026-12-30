import IxCC.Ground.LetTyped
import IxCC.Ground.StrictCheck
import IxCCTests.Grounding.LetWit

/-! # `tests-grounding`: Route M (`LetTyped`) `let`-under-binder checks

Verifies that Route M (`IxCC.Ground.LetTyped` / `IxCCGrounding.LetTyped`) strictly widens
`corrSB` / `headRegimeSB`:
1. On `fib`'s root, planting `let x := v; (λ (_ : Nat → Nat). x) (λ n : Nat. n)` (a `let`
   whose copy sits under a non-closed function domain, where `subAt0B`, `cloSite?`, and `witSite?`
   all return `none`):
   - the landed decider (`corrSB` / `failing`) refuses it at `valueCorr`;
   - Route M (`corrLetSB` / `valueCorrLetB` / `letTypedCheckB` / `headRegimeSBL`) accepts it
     and SrcEval still reads back `55` (`Zeta.fibOut`).
2. Negative controls:
   - a copy containing a `.const` with mismatched universe-level arity is refused by
     `letTypedCheckB`;
   - an ill-typed application in the `let`-bound value (`0 0`) is refused by `letTypedCheckB`.
3. Decider unit tests on built terms (`#guard`), at the `let` correspondence `corrLetSB`:
   - a `let` whose use sits under a binder only one side has is refused (an extra kernel binder,
     an extra Src binder);
   - a kernel copy that mentions a variable bound between the `let` and the use is refused, where
     the copy naming the `let`'s own context is accepted;
   - a copy under an application's function binder, at none of the syntactic placements, is
     accepted by `corrLetSB` and refused by `corrSB`.
4. On `selEnv`, the extended-ABI decision's grounding conjuncts (`groundCheckWPL`, `noCanonAB`,
   `litDefsB`, `headRegimeSBL`) accept both `fib`'s root and the plant. -/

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
    -- The extended-ABI decision's grounding conjuncts, on `selEnv` as `groundOkExtProdB` reads
    -- them: the unplanted root and the plant are both accepted.
    let extOk (i : Input) : Bool :=
      let e := selEnv i.src i.env i.κ i.Sl
      groundCheckWPL i.src e i.κ i.lpsOf i.ann i.Sl && noCanonAB i.src e i.κ i.Sl && litDefsB e &&
        headRegimeSBL i.src e i.κ i.lpsOf i.ann i.Sl
    expect a (extOk fi) s!"letTyped: the Ext-path conjuncts should accept fib's root"
    expect a (extOk plant) s!"letTyped: the Ext-path conjuncts should accept the Route M plant"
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
    -- Dead `let` strict check (`strictLetsLB` / `deadSiteOkB`) positive & negative controls:
    let some succC := fi.src.known.natSucc | throw (IO.userError "fib: no Nat.succ")
    let succAppT : Term := app (.const succC []) (.natLit 0)
    expect a (!deadInertB succAppT)
      s!"letTyped: Nat.succ 0 should not be syntactically deadInertB"
    -- Positive 1: relevant dead `let` with well-typed, graded, graph-regime non-inert RHS `Nat.succ 0`
    let some deadOk := Zeta.setRoot fi (lt succAppT v) none
      | throw (IO.userError "fib: deadOk plant")
    expect a (deadOk.Sl.all (strictLetsLB deadOk.src deadOk.env deadOk.κ))
      s!"letTyped: strictLetsLB should accept well-typed non-inert dead let (Nat.succ 0)"
    expect a (Zeta.fibOut deadOk == some (.nat 55))
      s!"letTyped: deadOk plant should read back 55, got {repr (Zeta.fibOut deadOk)}"
    -- Positive 2: relevant dead `let` under a λ binder using the bound variable (`λ n. let _d := Nat.succ n; ...`)
    let deadUnderLamT : Term := app (lam natT (lt (app (.const succC []) (.var 0)) v)) (.natLit 0)
    let deadUnderLamK : KExpr := .app (.lam natK val bmN) (litE 0)
    let some deadLam := Zeta.setRoot fi deadUnderLamT (some deadUnderLamK)
      | throw (IO.userError "fib: deadLam plant")
    expect a (deadLam.Sl.all (strictLetsLB deadLam.src deadLam.env deadLam.κ))
      s!"letTyped: strictLetsLB should accept non-inert dead let under λ binder"
    -- Negative 1: relevant dead `let` with ill-typed application `0 0`
    let some deadBadApp := Zeta.setRoot fi (lt badAppT v) none
      | throw (IO.userError "fib: deadBadApp plant")
    expect a (!deadBadApp.Sl.all (strictLetsLB deadBadApp.src deadBadApp.env deadBadApp.κ))
      s!"letTyped: strictLetsLB must refuse ill-typed dead let (0 0)"
    -- Negative 2: relevant dead `let` with mismatched level arity
    let some deadBadLvl := Zeta.setRoot fi (lt badConstT v) none
      | throw (IO.userError "fib: deadBadLvl plant")
    expect a (!deadBadLvl.Sl.all (strictLetsLB deadBadLvl.src deadBadLvl.env deadBadLvl.κ))
      s!"letTyped: strictLetsLB must refuse mismatched level arity dead let"
    -- Negative 3: relevant dead `let` whose RHS contains a nested `letE`
    let some deadNested := Zeta.setRoot fi (lt (lt (.natLit 0) (.var 0)) v) none
      | throw (IO.userError "fib: deadNested plant")
    expect a (!deadNested.Sl.all (strictLetsLB deadNested.src deadNested.env deadNested.κ))
      s!"letTyped: strictLetsLB must refuse dead let with nested letE"
    -- Negative 4: relevant dead `let` whose RHS references an out-of-scope variable
    let some deadOob := Zeta.setRoot fi (lt (.var 99) v) none
      | throw (IO.userError "fib: deadOob plant")
    expect a (!deadOob.Sl.all (strictLetsLB deadOob.src deadOob.env deadOob.κ))
      s!"letTyped: strictLetsLB must refuse dead let with out-of-scope var"
    IO.println s!"letTyped: Route M accepts non-const domain plant on fib (55) refused by landed \
      valueCorr; negative controls (bad level count, ill-typed app) refused; strictLetsLB accepts \
      well-typed non-inert dead lets (top-level and under λ) and refuses ill-typed/bad-level/nested/oob dead lets"
    IO.println s!"tests-grounding (letTyped): {← a.get} assertions passed"
    return true
  catch error =>
    IO.eprintln s!"FAIL: grounding (letTyped): {error}"
    return false

section Guards

private def sS : Term := .sort .zero
private def sK : KExpr := .sort .zero
private def ltS (x b : Term) : Term := .letE false (.value .many) default sS x b
private def lamS (b : Term) : Term := .lam default sS b
private def lamK (b : KExpr) : KExpr := .lam sK b bmN
private def appS (f x : Term) : Term := .app f x default default
private def κ0 : CId → KKey := fun _ => Ix.Kernel.natName

/- `let x := 1; λ z. x` against `λ z. 1`: the copy sits under a binder both sides share. -/
#guard corrLetSB κ0 [] [] (ltS (.natLit 1) (lamS (.var 1))) (lamK (litE 1))
/- An extra kernel binder above the use. -/
#guard !corrLetSB κ0 [] [] (ltS (.natLit 1) (lamS (.var 1))) (lamK (lamK (litE 1)))
/- An extra Src binder above the use. -/
#guard !corrLetSB κ0 [] [] (ltS (.natLit 1) (lamS (lamS (.var 2)))) (lamK (litE 1))
/- `λ y. let x := y; λ z. x` against `λ y. λ z. y`: the copy names the `let`'s context. -/
#guard corrLetSB κ0 [] [] (lamS (ltS (.var 0) (lamS (.var 1)))) (lamK (lamK (.bvar 1)))
/- Against `λ y. λ z. z`: the copy names `z`, bound between the `let` and the use. -/
#guard !corrLetSB κ0 [] [] (lamS (ltS (.var 0) (lamS (.var 1)))) (lamK (lamK (.bvar 0)))
/- `let x := 1; (λ z. x) 0` against `(λ z. 1) 0`: the typed-let placement only. -/
#guard corrLetSB κ0 [] [] (ltS (.natLit 1) (appS (lamS (.var 1)) (.natLit 0)))
  (.app (lamK (litE 1)) (litE 0))
#guard !corrSB κ0 [] [] (ltS (.natLit 1) (appS (lamS (.var 1)) (.natLit 0)))
  (.app (lamK (litE 1)) (litE 0))

end Guards

section DeadLetControls

private def idKey : KKey := Ix.Kernel.eqName
private def miniκ : IxCC.Src.CId → KKey
  | 0 => Ix.Kernel.natName
  | 1 => Ix.Kernel.natZeroName
  | 2 => Ix.Kernel.natSuccName
  | 3 => idKey
  | _ => Ix.Kernel.natName

private def miniEnv : KEnv :=
  { consts := [
      .indInfo ⟨Ix.Kernel.natName, [], .sort (.succ .zero)⟩ {},
      .ctorInfo ⟨Ix.Kernel.natZeroName, [], .const Ix.Kernel.natName []⟩ 0 0,
      .ctorInfo ⟨Ix.Kernel.natSuccName, [],
        .forallE (.const Ix.Kernel.natName []) (.const Ix.Kernel.natName []) bmN⟩ 0 1,
      .defnInfo ⟨idKey, [0],
        .forallE (.sort (.param 0)) (.forallE (.bvar 0) (.bvar 1) bmZ) bmZ⟩
        (.lam (.sort (.param 0)) (.lam (.bvar 0) (.bvar 0) bmZ) bmZ) .abbrev
    ] }

private def natT0 : Term := .const 0 []
private def natK0 : KExpr := .const Ix.Kernel.natName []
private def appTyS (f x : Term) : Term := .app f x default .type
private def lamNatS (b : Term) : Term := .lam default natT0 b
private def lamNatK (b : KExpr) : KExpr := .lam natK0 b bmN

/-- Pure unit & adversarial negative-control suite for `strictPairLB` / `deadSiteOkB` (works
without v4 `.ixe` fixtures). -/
def runDeadLetUnit : IO Bool := do
  let a : Assert ← IO.mkRef 0
  try
    -- Non-inert `Nat.succ 0` is refused by `deadInertB` alone, but accepted by `strictPairLB`.
    expect a (!deadInertB (appS (.const 2 []) (.natLit 0)))
      "deadLet: Nat.succ 0 must not be deadInertB"
    expect a (strictPairLB miniEnv miniκ [] (ltS (appS (.const 2 []) (.natLit 0)) (.natLit 42)) (litE 42))
      "deadLet: well-typed Nat.succ 0 dead let must be accepted"
    -- Polymorphic `@id.{1} Nat 0` (the exact `nsieve` dead-let shape) accepted at graph regime u = 1.
    expect a (strictPairLB miniEnv miniκ []
      (ltS (appS (appTyS (.const 3 [.succ .zero]) natT0) (.natLit 0)) (.natLit 42)) (litE 42))
      "deadLet: @id.{1} Nat 0 dead let must be accepted"
    -- Non-inert dead `let` under a λ binder mentioning the bound variable is accepted.
    expect a (strictPairLB miniEnv miniκ []
      (lamNatS (ltS (appS (.const 2 []) (.var 0)) (.var 1))) (lamNatK (.bvar 0)))
      "deadLet: non-inert dead let under λ binder must be accepted"
    -- Negative 1: ill-typed application `0 0` in dead `let` is refused.
    expect a (!strictPairLB miniEnv miniκ [] (ltS (appS (.natLit 0) (.natLit 0)) (.natLit 42)) (litE 42))
      "deadLet: ill-typed application (0 0) must be refused"
    -- Negative 2: mismatched universe level arity in dead `let` is refused.
    expect a (!strictPairLB miniEnv miniκ [] (ltS (.const 0 [.zero]) (.natLit 42)) (litE 42))
      "deadLet: mismatched universe level arity must be refused"
    -- Negative 3: nested `letE` in dead `let` value is refused.
    expect a (!strictPairLB miniEnv miniκ [] (ltS (ltS (.natLit 0) (.var 0)) (.natLit 42)) (litE 42))
      "deadLet: nested letE in dead let value must be refused"
    -- Negative 4: out-of-scope variable in dead `let` value is refused.
    expect a (!strictPairLB miniEnv miniκ [] (ltS (.var 99) (.natLit 42)) (litE 42))
      "deadLet: out-of-scope variable in dead let value must be refused"
    -- Negative 5: `@id.{0}` at `Prop` regime (`u = 0`) is refused (not graph regime).
    expect a (!strictPairLB miniEnv miniκ []
      (ltS (appS (appTyS (.const 3 [.zero]) natT0) (.natLit 0)) (.natLit 42)) (litE 42))
      "deadLet: @id.{0} at Prop regime (u = 0) must be refused"
    IO.println s!"tests-grounding (dead-let unit): {← a.get} assertions passed"
    return true
  catch error =>
    IO.eprintln s!"FAIL: grounding (dead-let unit): {error}"
    return false

end DeadLetControls

end IxCCTests.Grounding.LetTyped

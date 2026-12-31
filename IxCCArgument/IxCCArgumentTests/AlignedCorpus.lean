import IxCCArgument.AlignedRead
import IxCCArgumentTests.Corpus
import IxCC.Recheck.Produce
import IxCC.Recheck.Proof.Front
import IxCCCorrect.GroundCheck

/-!
# Corpus measurement for the aligned reading (`IxCCArgumentTests.AlignedCorpus`)

Compiled measurement binary (`argument-aligned`) over all 63 committed `.ixe` closures and all
committed corpus roots:

1. **Reading census (all 63 `.ixe` closures)**:
   - `readEnv` vs `readAligned` (strict native-only scope) vs `readAlignedWithModeled`
     (`allowModeled = true`), confirming exact acceptance/refusal counts (native-only vs modeled
     blocks vs `sorry.ixe`), plus `readClosedAlignedB` on every reading.
2. **Binder `pw`, recursor `sumRules` / `compareParams`, capabilities, and projection tables
   (all 62 read closures)**:
   - Compares every constant of `readAlignedWithModeled` (and native-only `readAligned`) against
     `readEnv`:
     - Binder-by-binder `PropWhen` (`pw`) comparison on all structurally-matching types, definition
       values, and recursor rule RHSs (separating raw unannotated theorem values and structurally
       different generated-vs-declared recursors).
     - Recursor rule `fire` (`.plain` / `.nested` / `.inert`), `paramsBlind`, `compareParams`, `k`,
       and `eta` bits (`sumRules` on declared recursors vs IxCK's generated recursors).
     - Inductive capabilities (`IndCaps`) and projection tables (`ProjTable`).
3. **Grounding check (`groundCheck`) across all committed corpus roots**:
   - Runs `groundCheck` on `readEnv`, `readAligned` (native-only), and `readAlignedWithModeled`
     for every root of every committed closure with a sidecar, reporting exact acceptance counts,
     any acceptance/refusal diffs, refusal histograms, and `declOk` / `compareParams` diagnostics.
-/

set_option autoImplicit false

namespace IxCC.Argument.Tests

open Ix.Kernel
open IxCC IxCC.Src IxCC.Correct IxCC.Grounding
open IxCC.Argument

/-! ## Binder `pw` and constant-by-constant comparison -/

structure PwStats where
  bindersTotal : Nat := 0
  bindersMatch : Nat := 0
  bindersMismatch : Nat := 0
  structDiff : Nat := 0
  examples : Array String := #[]
  deriving Inhabited

def PwStats.merge (a b : PwStats) : PwStats :=
  let ex :=
    if a.examples.size ≥ 15 then a.examples
    else a.examples ++ b.examples.extract 0 (15 - a.examples.size)
  { bindersTotal := a.bindersTotal + b.bindersTotal
    bindersMatch := a.bindersMatch + b.bindersMatch
    bindersMismatch := a.bindersMismatch + b.bindersMismatch
    structDiff := a.structDiff + b.structDiff
    examples := ex }

def compareExprPwGo (ctxLabel : String) :
    Expr .anon → Expr .anon → PwStats → Std.HashSet (Expr .anon × Expr .anon) →
      PwStats × Std.HashSet (Expr .anon × Expr .anon)
  | .bvar i, .bvar j, st, seen =>
    (if i == j then st else { st with structDiff := st.structDiff + 1 }, seen)
  | .sort l₁, .sort l₂, st, seen =>
    (if l₁ == l₂ then st else { st with structDiff := st.structDiff + 1 }, seen)
  | .const k₁ us₁, .const k₂ us₂, st, seen =>
    (if k₁ == k₂ && us₁ == us₂ then st else { st with structDiff := st.structDiff + 1 }, seen)
  | .lit l₁, .lit l₂, st, seen =>
    (if l₁ == l₂ then st else { st with structDiff := st.structDiff + 1 }, seen)
  | e₁@(.fvar i ty₁), e₂@(.fvar j ty₂), st, seen =>
    if seen.contains (e₁, e₂) then (st, seen)
    else
      let seen := seen.insert (e₁, e₂)
      if i == j then compareExprPwGo ctxLabel ty₁ ty₂ st seen
      else ({ st with structDiff := st.structDiff + 1 }, seen)
  | e₁@(.app f₁ a₁), e₂@(.app f₂ a₂), st, seen =>
    if seen.contains (e₁, e₂) then (st, seen)
    else
      let seen := seen.insert (e₁, e₂)
      let (st, seen) := compareExprPwGo ctxLabel f₁ f₂ st seen
      compareExprPwGo ctxLabel a₁ a₂ st seen
  | e₁@(.lam ty₁ b₁ m₁), e₂@(.lam ty₂ b₂ m₂), st, seen =>
    if seen.contains (e₁, e₂) then (st, seen)
    else
      let seen := seen.insert (e₁, e₂)
      let eq := m₁.pw == m₂.pw
      let ex :=
        if !eq && st.examples.size < 15 then
          st.examples.push s!"{ctxLabel} [lam]: aligned={repr m₁.pw} vs readEnv={repr m₂.pw}"
        else st.examples
      let st : PwStats :=
        { st with
          bindersTotal := st.bindersTotal + 1
          bindersMatch := st.bindersMatch + (if eq then 1 else 0)
          bindersMismatch := st.bindersMismatch + (if eq then 0 else 1)
          examples := ex }
      let (st, seen) := compareExprPwGo ctxLabel ty₁ ty₂ st seen
      compareExprPwGo ctxLabel b₁ b₂ st seen
  | e₁@(.forallE ty₁ b₁ m₁), e₂@(.forallE ty₂ b₂ m₂), st, seen =>
    if seen.contains (e₁, e₂) then (st, seen)
    else
      let seen := seen.insert (e₁, e₂)
      let eq := m₁.pw == m₂.pw
      let ex :=
        if !eq && st.examples.size < 15 then
          st.examples.push s!"{ctxLabel} [forallE]: aligned={repr m₁.pw} vs readEnv={repr m₂.pw}"
        else st.examples
      let st : PwStats :=
        { st with
          bindersTotal := st.bindersTotal + 1
          bindersMatch := st.bindersMatch + (if eq then 1 else 0)
          bindersMismatch := st.bindersMismatch + (if eq then 0 else 1)
          examples := ex }
      let (st, seen) := compareExprPwGo ctxLabel ty₁ ty₂ st seen
      compareExprPwGo ctxLabel b₁ b₂ st seen
  | e₁@(.letE ty₁ v₁ b₁ _), e₂@(.letE ty₂ v₂ b₂ _), st, seen =>
    if seen.contains (e₁, e₂) then (st, seen)
    else
      let seen := seen.insert (e₁, e₂)
      let (st, seen) := compareExprPwGo ctxLabel ty₁ ty₂ st seen
      let (st, seen) := compareExprPwGo ctxLabel v₁ v₂ st seen
      compareExprPwGo ctxLabel b₁ b₂ st seen
  | e₁@(.proj s₁ i₁ sub₁), e₂@(.proj s₂ i₂ sub₂), st, seen =>
    if seen.contains (e₁, e₂) then (st, seen)
    else
      let seen := seen.insert (e₁, e₂)
      if s₁ == s₂ && i₁ == i₂ then compareExprPwGo ctxLabel sub₁ sub₂ st seen
      else ({ st with structDiff := st.structDiff + 1 }, seen)
  | _, _, st, seen => ({ st with structDiff := st.structDiff + 1 }, seen)

def compareExprPw (ctxLabel : String) (e₁ e₂ : Expr .anon) (st : PwStats) : PwStats :=
  (compareExprPwGo ctxLabel e₁ e₂ st {}).1

structure RecStats where
  recursorsTotal : Nat := 0
  rulesTotal : Nat := 0
  alignedPlain : Nat := 0
  alignedNested : Nat := 0
  alignedInert : Nat := 0
  alignedCmpFalse : Nat := 0
  alignedCmpTrue : Nat := 0
  readEnvPlain : Nat := 0
  readEnvNested : Nat := 0
  readEnvInert : Nat := 0
  readEnvCmpFalse : Nat := 0
  readEnvCmpTrue : Nat := 0
  /-- Rules where `readEnv` had `compareParams = false` (`plain` + `paramsBlind = true`)
  while `readAligned` has `compareParams = true` (or `.inert`). -/
  regressedToCmpTrue : Nat := 0
  regressedToInert : Nat := 0
  rhsDiff : Nat := 0
  typeDiff : Nat := 0
  kEtaDiff : Nat := 0
  examples : Array String := #[]
  deriving Inhabited

def fireWord : RecRuleFire .anon → String
  | .plain => "plain"
  | .nested .. => "nested"
  | .inert => "inert"

def RecStats.merge (a b : RecStats) : RecStats :=
  let ex :=
    if a.examples.size ≥ 15 then a.examples
    else a.examples ++ b.examples.extract 0 (15 - a.examples.size)
  { recursorsTotal := a.recursorsTotal + b.recursorsTotal
    rulesTotal := a.rulesTotal + b.rulesTotal
    alignedPlain := a.alignedPlain + b.alignedPlain
    alignedNested := a.alignedNested + b.alignedNested
    alignedInert := a.alignedInert + b.alignedInert
    alignedCmpFalse := a.alignedCmpFalse + b.alignedCmpFalse
    alignedCmpTrue := a.alignedCmpTrue + b.alignedCmpTrue
    readEnvPlain := a.readEnvPlain + b.readEnvPlain
    readEnvNested := a.readEnvNested + b.readEnvNested
    readEnvInert := a.readEnvInert + b.readEnvInert
    readEnvCmpFalse := a.readEnvCmpFalse + b.readEnvCmpFalse
    readEnvCmpTrue := a.readEnvCmpTrue + b.readEnvCmpTrue
    regressedToCmpTrue := a.regressedToCmpTrue + b.regressedToCmpTrue
    regressedToInert := a.regressedToInert + b.regressedToInert
    rhsDiff := a.rhsDiff + b.rhsDiff
    typeDiff := a.typeDiff + b.typeDiff
    kEtaDiff := a.kEtaDiff + b.kEtaDiff
    examples := ex }

structure EnvCompareStats where
  constsCompared : Nat := 0
  missingInReadEnv : Nat := 0
  kindMismatch : Nat := 0
  /-- `pw` stats across all types, defn values, and rec rule RHSs (excluding raw thm values). -/
  pwCore : PwStats := {}
  /-- `pw` stats specifically on `thmInfo` values (expected diffs since `readEnv` stores raw). -/
  pwThmVal : PwStats := {}
  recStats : RecStats := {}
  indCapsTotal : Nat := 0
  indCapsExact : Nat := 0
  indCapsDiff : Nat := 0
  projTablesTotal : Nat := 0
  projTablesCoreMatch : Nat := 0
  projTablesDiff : Nat := 0
  deriving Inhabited

def EnvCompareStats.merge (a b : EnvCompareStats) : EnvCompareStats :=
  { constsCompared := a.constsCompared + b.constsCompared
    missingInReadEnv := a.missingInReadEnv + b.missingInReadEnv
    kindMismatch := a.kindMismatch + b.kindMismatch
    pwCore := a.pwCore.merge b.pwCore
    pwThmVal := a.pwThmVal.merge b.pwThmVal
    recStats := a.recStats.merge b.recStats
    indCapsTotal := a.indCapsTotal + b.indCapsTotal
    indCapsExact := a.indCapsExact + b.indCapsExact
    indCapsDiff := a.indCapsDiff + b.indCapsDiff
    projTablesTotal := a.projTablesTotal + b.projTablesTotal
    projTablesCoreMatch := a.projTablesCoreMatch + b.projTablesCoreMatch
    projTablesDiff := a.projTablesDiff + b.projTablesDiff }

def compareEnvs (label : String) (alignedEnv readEnvEnv : Env .anon) : EnvCompareStats := Id.run do
  let feE := mkFEnv readEnvEnv
  let mut st : EnvCompareStats := {}
  for ciA in alignedEnv.consts do
    st := { st with constsCompared := st.constsCompared + 1 }
    match feE.find? ciA.name with
    | none =>
      st := { st with missingInReadEnv := st.missingInReadEnv + 1 }
    | some ciE =>
      let ctxTy := s!"{label}:{repr ciA.name}({kindOf ciA}/type)"
      st := { st with pwCore := compareExprPw ctxTy ciA.toConstantVal.type ciE.toConstantVal.type st.pwCore }
      match ciA, ciE with
      | .axiomInfo _, .axiomInfo _ => pure ()
      | .defnInfo _ vA _, .defnInfo _ vE _ =>
        let ctxV := s!"{label}:{repr ciA.name}(defn/val)"
        st := { st with pwCore := compareExprPw ctxV vA vE st.pwCore }
      | .thmInfo _ vA, .thmInfo _ vE =>
        let ctxV := s!"{label}:{repr ciA.name}(thm/val)"
        st := { st with pwThmVal := compareExprPw ctxV vA vE st.pwThmVal }
      | .indInfo _ capsA, .indInfo _ capsE =>
        st := { st with indCapsTotal := st.indCapsTotal + 1 }
        if decide (capsA = capsE) then
          st := { st with indCapsExact := st.indCapsExact + 1 }
        else
          st := { st with indCapsDiff := st.indCapsDiff + 1 }
      | .ctorInfo _ _ _, .ctorInfo _ _ _ => pure ()
      | .recInfo cvA _ _ rsA, .recInfo cvE _ _ rsE =>
        let mut rs := st.recStats
        rs := { rs with recursorsTotal := rs.recursorsTotal + 1 }
        if !(decide (cvA.type = cvE.type)) then
          rs := { rs with typeDiff := rs.typeDiff + 1 }
        let mut pwC := st.pwCore
        for ((rlA, rlE), j) in (rsA.zip rsE).zipIdx do
          rs := { rs with rulesTotal := rs.rulesTotal + 1 }
          match rlA.fire with
          | .plain => rs := { rs with alignedPlain := rs.alignedPlain + 1 }
          | .nested .. => rs := { rs with alignedNested := rs.alignedNested + 1 }
          | .inert => rs := { rs with alignedInert := rs.alignedInert + 1 }
          if rlA.compareParams then rs := { rs with alignedCmpTrue := rs.alignedCmpTrue + 1 }
          else rs := { rs with alignedCmpFalse := rs.alignedCmpFalse + 1 }
          match rlE.fire with
          | .plain => rs := { rs with readEnvPlain := rs.readEnvPlain + 1 }
          | .nested .. => rs := { rs with readEnvNested := rs.readEnvNested + 1 }
          | .inert => rs := { rs with readEnvInert := rs.readEnvInert + 1 }
          if rlE.compareParams then rs := { rs with readEnvCmpTrue := rs.readEnvCmpTrue + 1 }
          else rs := { rs with readEnvCmpFalse := rs.readEnvCmpFalse + 1 }
          if !rlE.compareParams && rlA.compareParams then
            rs := { rs with regressedToCmpTrue := rs.regressedToCmpTrue + 1 }
          let aInert := rlA.fire matches .inert
          let ePlain := rlE.fire matches .plain
          if ePlain && aInert then
            rs := { rs with regressedToInert := rs.regressedToInert + 1 }
            if rs.examples.size < 15 then
              let msg := s!"{label}:{repr cvA.name}[rule {j}]: readEnv={fireWord rlE.fire}/cmp={rlE.compareParams} -> aligned={fireWord rlA.fire}/cmp={rlA.compareParams}"
              rs := { rs with examples := rs.examples.push msg }
          if rlA.k != rlE.k || rlA.eta != rlE.eta then
            rs := { rs with kEtaDiff := rs.kEtaDiff + 1 }
          if !(decide (rlA.rhs = rlE.rhs)) then
            rs := { rs with rhsDiff := rs.rhsDiff + 1 }
          let ctxR := s!"{label}:{repr cvA.name}(rec/rhs[{j}])"
          pwC := compareExprPw ctxR rlA.rhs rlE.rhs pwC
        st := { st with recStats := rs, pwCore := pwC }
      | .projInfo tblA, .projInfo tblE =>
        st := { st with projTablesTotal := st.projTablesTotal + 1 }
        let coreEq :=
          decide (tblA.structName = tblE.structName) &&
          decide (tblA.levelParams = tblE.levelParams) &&
          tblA.numParams == tblE.numParams &&
          decide (tblA.ctor = tblE.ctor) &&
          tblA.numFields == tblE.numFields &&
          decide (tblA.structSort = tblE.structSort) &&
          decide (tblA.bodies = tblE.bodies) &&
          tblA.off == tblE.off
        if coreEq then
          st := { st with projTablesCoreMatch := st.projTablesCoreMatch + 1 }
        else
          st := { st with projTablesDiff := st.projTablesDiff + 1 }
      | _, _ =>
        st := { st with kindMismatch := st.kindMismatch + 1 }
  return st

/-! ## `groundCheck` on an arbitrary `EnvReading` (`readAligned` vs `readEnv`) -/

/-- Run `IxCC.Correct.groundCheck`'s exact decision (`groundOkB` / `groundRefusal`) against an
arbitrary `EnvReading` (replacing `k.acc.env` and `k.acc.ctx.keyAt` by `r.kenv` and `r.keyAt`). -/
def groundCheckReading (r : EnvReading) (rd : Src.KernelFront.Reading) (src : Program)
    (checked : Src.Relevance.Checked) (ann : Src.Relevance.Ann) (view : IxCC.Correct.View)
    (target : IxCC.Ixon.Address) : Except String IxCC.Correct.Abi :=
  match src.roots.head? with
  | none => .error "noRoot"
  | some (addr, root) =>
    match IxCC.Correct.resTy src root with
    | none => .error "resultType: the root's declared type does not end in a constant"
    | some res =>
      let κ := IxCC.Correct.keyMap rd
      let Sl := IxCC.Correct.closureOf src root
      if IxCC.Correct.budgetB src r.kenv κ Sl then
        let lpsOf := IxCC.Correct.lpsMap r.kenv κ
        let env' := IxCC.Grounding.selEnv src r.kenv κ Sl
        let walk := IxCC.Grounding.instWalk src [root] IxCC.Correct.instFuel
        let Inst := walk.getD []
        let I := IxCC.Lam.Erase.Input.ofProgram src checked
        if IxCC.Correct.groundOkB src ann I view r.keyAt target addr root res κ lpsOf Sl env' Inst then
          .ok (IxCC.Correct.abiOf src I view root res)
        else
          .error (IxCC.Correct.groundRefusal src ann I view r.keyAt target addr root res κ lpsOf Sl
            env' Inst walk.isSome)
      else
        .error "budget: the kernel's stored terms of the root's closure exceed 2^24 tree nodes"

/-- Diagnostic for a `declOk` refusal on `env`: lists every recursor in `Sl` whose class is not
admitted, with its parameter count, class, and rule `fire`/`compareParams` bits. -/
def declOkDiagOn (env : KEnv) (rd : Src.KernelFront.Reading) (src : Program) (root : CId) :
    String :=
  let κ := IxCC.Correct.keyMap rd
  let Sl := IxCC.Correct.closureOf src root
  let env' := IxCC.Grounding.selEnv src env κ Sl
  let bad := Sl.filter fun c => !IxCC.Grounding.declOkB src env' κ IxCC.Grounding.admittedClasses c
  let show1 := fun (c : CId) =>
    let np := match src.decl? c with
      | some (.recr _ _ _ np _ _ _ _ _ _) => s!"{np}"
      | some (.quot ..) => "quot"
      | _ => "?"
    let cls := match IxCC.Grounding.recClassB src env' κ c with
      | some cl => s!"{repr cl}"
      | none => "none"
    let rules : List String := match env'.find? (κ c) with
      | some (.recInfo _ _ _ rs) => rs.map fun (rl : Ix.Kernel.RecRule .anon) =>
          s!"{fireWord rl.fire}/pb={rl.paramsBlind}/cmp={rl.compareParams}"
      | _ => []
    s!"{c} np={np} class={cls} rules={rules}"
  ", ".intercalate (bad.map show1)

/-- Root `(name, address)` tables for anonymous non-corpus fixtures without `corpus.json`. -/
private def anonFixtureRootsAligned : List (String × List (String × String)) := [
  ("fixtures/fold/anonymous.ixe", [
    ("IxCCTests.Fold.powIn", "5fd6a2bf0855678f81ac32972ecba3db1c5b0c00b31d52dc5284dbe54d7b7709e7234c41f22a70d4eaf864300887dbc17acbf1892925564cffa9d5cb86ac3ff3"),
    ("IxCCTests.Fold.powOut", "12e343f2481120ef14cdf08cf4f29611a3cf66dc63c367cc156a5ca4cf7a27c09cb0f8d06f8b2a8c86765493236eb4cff60ba17f792b04ceb414ce710b218415"),
    ("IxCCTests.Fold.powOneIn", "3daf4b513fdf8452d4bcad379732bdbd403cca1259b31e690521deca7266dde1094c0261d9eb982f2f29f24534cc78f4f84a2ae67e8a9f699c4f27dcb246b8f8"),
    ("IxCCTests.Fold.powOneOut", "d91c1ea86c9ebf3ef74891eb4e932f0e8da5a96970734d3c397d86794d3e4cb140a9784ef504d12b696da1772ddf15f5e14c3320ca2516c485c4ea5fd36ce2e8"),
    ("IxCCTests.Fold.shlIn", "cc608adeaa87db87aa1fb2ada133d25cb5c31bacf9c6b965f3ee3a906856fe3a58211f15cf222cfa5fa210a93f4ae373b2f24b07abcc28b409ecabf4d5d9165d"),
    ("IxCCTests.Fold.shlOut", "36892d011909957bbba4f8d57282ec8c8963bea00936ed79303eb45badbbd75bbce93463b08e6f32d3b9ee130b5b44ffb0a05b685753841cba09728f454cc4b4"),
    ("IxCCTests.Fold.powMod100", "e526b18b04ff93c989b94dabe1237ff67b52d225995b2bb95bc7f30ccce9c7b21506c3475ff2f61499cdd6a85b5995d356a132844092330046e3faa6a4581a56"),
    ("IxCCTests.Fold.pow0At", "79fc41e2c6df17450eca0520f36b407b9220cd1a5da7544f00d3cee2c2c7cf57e6e8de8ad9d368a769e8ee30c8bab82621a05a61f2203118dfcdc1e55477ab3c"),
    ("IxCCTests.Fold.pow0Past", "74506b255b0514e11155bede4be0a8663017ae8c107c5bd02e5c91c8623600195a33686f15f453f30282717b8c30ec2781c1e5eae1c639d6428b6482da088011"),
    ("IxCCTests.Fold.pow1At", "c021aa3fb0fad2d488ee7dc921fafeb3e386ad39b880d4f8d62b5d393f74760668be21c85132b712f458f65c6fc833aabbd92f0d0db6e4bf479e1dd1b44e85f7"),
    ("IxCCTests.Fold.pow1Past", "d1ea2ab2b422e6c051f2cfc8b35d3f3e4421af7aa567d18b4425953c74cdddde975cd6aebd06525b1e6539643b390a99e931cca935e78fef7634915d9cd06d6f"),
    ("IxCCTests.Fold.pow2At", "b94ecc84e34e3c2f2bac5c0e5aa75b45fda350bf44018485ee2a02d2940341c2e565c68ea36dc221a25debe6fa378e7818f3710be8b4dee5b2ce8bc931d95895"),
    ("IxCCTests.Fold.pow2Past", "a624cddd29c120afbac3295e674fa7ca21f6f1e2d796419e62fb77fa482b66f07ddfe6d887ac5fca14c977c3dc00130ba851d65796f9937eeaae88721c77aa61"),
    ("IxCCTests.Fold.pow1Far", "dceb52ff3880cfb73cba4fdcd7caecbd9f55d94688158b3f0856f722fbbbd5aaef1704faeae9fdf157fccaebef37896fa477eb0b6dab0f40c876b1eda1b0ae73"),
    ("IxCCTests.Fold.shl0Past", "989ea55c779376ec2242dc9eb4e8babe24a83ee2eeab335af814052776825c1f5b9ad481c4c555e3f709a55b3e59a14c89ebac0adfa95597044e02d776547687"),
    ("IxCCTests.Fold.shl1At", "27c4a1f6b39e35db792aa0b2b3f07643284e2b09481e4a26ceb1d5b817a5e778024f4fe16e5a25b5ae1204dbec4aadd04d2d11de5af964c325ac4205de1ffebb"),
    ("IxCCTests.Fold.shl1Past", "219aa8007ea00e0c78830b3b9159b9ee01108c5d67748d8c7350dbab72c43492ccb89b2e34f20aad786357528f0db7879f52e868d5022b090dba5cb6c66499cf"),
    ("IxCCTests.Fold.shl2Past", "db3111340eac7567e06850102548edcfa92682cc5b61b92a6b63bd14b785190ef4a8580cf43a4249e2508f8f78f5860494122963b055b27de7781df5a73b01c3"),
    ("IxCCTests.Fold.mulChain32", "f44315783e83afeb8ce0788ade3779fee4d89443f0a5ec00bd261b0133ecb90688c6f567d617b75e346353303e52b92c79ca4787708aab11cb9f9be69e6af245"),
    ("IxCCTests.Fold.litIn", "6c27686e2a492463a734026d2a54d13a9930bfb7939ae29e7e569a77e80b7b9e24d8a11741ceb35b6b10d650993693b45928465222f0579316bdbff81356fc50"),
    ("IxCCTests.Fold.litOut", "5785a5d861c7773d012b6a2b679e84cc9d14de6f3b3291d94d05f9642080f51ce326be690d09e9affcc8af64541e28cff6c3f4c53c477478dd19c8d6b0badc10")
  ]),
  ("fixtures/rc/budget/anonymous.ixe", [
    ("IxCCTests.Own.Budget.fanUnder", "627117adbbd1ee9ec8ad09efb635e65b35007555e295278e34a9c9b3f788e821a0d8e55e305990e67e0876dfb6a3d2bf3eb3b6f0cdb420590a52ad7342c9adc3"),
    ("IxCCTests.Own.Budget.fanOver", "eb361b82cd2db9d877b6c8a9b45dc6ee3194eb97cf35d073083a49b5267935983e92a445a4fafed2646e7b07ca5a5fa0d1a3cb27e945bcd85aec74a9fc9a8507")
  ]),
  ("fixtures/rc/deep/anonymous.ixe", [
    ("IxCCTests.Cert.Deep.deep240", "53b146ce5a3892b94330eedb33a32d8fb24ee74c97cc4bd641cacacb95338e2ead04f4d8437055c96cc529ccc0bdca7f16eeb23dd9af1ea5070d1d89197f31e4"),
    ("IxCCTests.Cert.Deep.deep168", "ad43cc5dfd3ed301705b283e9756ee6e1e3712328f7e7456b8f36a7fd4b11733a047ffdd0be335a860f26b8bc96301e6cf4a06354a3bd3cce2809eb43f692da6")
  ]),
  ("fixtures/rc/real-source/anonymous.ixe", [
    ("IxCCTests.Own.H0.reverseList", "76f0566187a0196666afd54e67467ee542b3fc38d9be0d01e39a73b875adb798ce6ed99f7b13c1d54af246f5b3aceefcebd704e7ec9556ac853b33d536fea35d"),
    ("IxCCTests.Own.H0.reverseRepeated", "4c3f24ca75d8b4c4aa6faccf00977cb8a45f5ca0a0398af64b422fff90f4fe25b3db9635f6119ba2cdc71472529830c1108d5fc9a8b8778792df6057f6b7523a"),
    ("IxCCTests.Own.H0.sharedReverse", "80f607165cf1a3d3f8d9934617f335ea1046f638fca5153826aae78060b9fe8e1baa95a62eabe2ab80915db7536b3e47e96b0263b86ca94ae4ce9bcb03591a4f")
  ]),
  ("fixtures/ixon-v4/erased-blocks/blocks.ixe", [
    ("ErasedBlocks.mainB", "0459a5951396b0363eaf46521221d1e4b92f082e861925f23dd051fdb35a40542f351d4702869b882106ebd4d74b4f07d444c0d764150f15a1393c1fc5ff653e"),
    ("ErasedBlocks.mainM2", "ad6db960968f8410981e9c67996cd9d1c62699b90cd889ab9799a3ad2580c7a77ed0b85bc252e22b40a0c5c9651b100e16541e82ae844d5de363051bd9a0ca43"),
    ("ErasedBlocks.mainN", "e38ef2da2ae8dd59bc409460190747c9de72d50a4c4460653764d36c41f4a0ffcfa94c35d632ca3dc7e187317e68f32c8f9a8a4f3e311a349751f6117c54fb64"),
    ("ErasedBlocks.mainN1", "22fcea16afc666a3191ecafc7a4a9a381f6b19ea96875d6322ae5518fc9ded59b6287ac23ef8713bc85b3ae0a1958d7c164df23eaeb1502ca9a5b34b3b601391"),
    ("ErasedBlocks.mainR", "85f3176606cc7e3a37b9a1fbe65979c3ee9e8bbb091993327dd2209ab2d9cea4eec30a322ca0013ef145d31519cb26122e1ae94fa362df7a86dabf9c259e9e5f"),
    ("ErasedBlocks.r0", "a7b406097726d6af894a9f926d718a024e8ec3ed31d1a58b8322da9e5074dfa89d71d8e16f8a1dd9f823f7179925aca0503ff5ed8159f6790c9fb8235ee61b69"),
    ("ErasedBlocks.r1", "270c6cb89661f8efe7c8623e52dcffc2df14b1e23962cd5964978ac54f79e0c22a05b3489a9023e136fd1c4473ea918cc6b602d0226b3000b9ffc19179a547fa"),
    ("ErasedBlocks.r2", "8d62b74df727c4c54f8c7185043abd482afea656fea9ef9f2fab377b9c25884412901aec45eb1bf95f8456c8c4f8a45bfc6107705183e840b16a56b3aa3c3892")
  ]),
  ("fixtures/ixon-v4/kernel-hints/hints.ixe", [
    ("KernelHints.root", "4afc3ae971581e002d035336e8f1a5b10c1f5b7992fe2af5b0d7c3f15c1267b86d2fc6625400bf56e98723264152b7de3ad6d68e3bd68638d7dd314d28fe172e")
  ]),
  ("fixtures/ixon-v4/src-diag/diag.ixe", [
    ("SrcDiag.rootPartial", "b8ce217f134da30449c1a0f58c389b5a2ebb6830581ac2fd413619bcc67484ea6689b9abea31edd0a639612876330b7236d72b3bf54fea70bfd24413b602eb42"),
    ("SrcDiag.rootMixHash", "a6da38e5b1da37e32a5b083915fccbaeba2d99ac81e61de29c4a53dbd9a1255013f041d597129414581fdec4c8e52e34fb8943abb75dd7187501c0a692c29d12"),
    ("SrcDiag.rootFloat", "c874a3ed385d2c1b7f4c3f8a233df41ab73f7c0d2675113a2fcd117dc87c1965d17521a3de6fa10ebeec2a8a593f05611a9871df97562590cee7d8b4b1f3875a"),
    ("SrcDiag.rootClassical", "0becdbc08a5b067c5ade29b7b90d675d399a01a2b8cc4fa6240a108c90b38a32c52f23118b26efaaa7eaf334bfe8f50d5a11ab92d4a82cf704610c9ad21ce2b4"),
    ("SrcDiag.rootOpaqueId", "6f361782f0805153dc3670f202556d8b1f430b3ef4a7718f25d51613cfa4749532bef9ce1e23a26de496a59698b8f53110c29615f18a348e66e03a022010b4fe")
  ]),
  -- Synthetic negative only. The strict producer refuses this source.
  ("fixtures/ixon-v4/src-diag/sorry.ixe", [
    ("SrcDiag.rootSorry", "1e792c70dfe248a7a9ff595ea467adf5ee6845070e8519788fc8ee6a51c57b1b16d5233645d26a642c57dbdec3eb990b7694e728d714669f11e1e7f21c890a81")
  ]),
  ("fixtures/ixon-v4/src-sortpoly/sortpoly.ixe", [
    ("SortPoly.comp", "6e2bafd8f5a059ccc73670238593ff96b81114931bd30e0158bc303a1e34ef289b99edfcb15cff04b850013b74c2848cda6b8ab88861afb63f8ccfd00845fb64"),
    ("SortPoly.throughRoot", "cd0a1dccdbaa683dd99e6b502b09ea9c25cc2ca7cab21471079596474d8a88a6b7e8bb59787f216ea006c7b4b42f3f0df56a9a07b441835e32a6aba89f1c580b"),
    ("SortPoly.punitCases", "272fdfc6ca736280f383298115e34bed9e9178d6d991f3ff06bed3cab82b5105ebb6768b7ca72cd06fe70c9663cb5dc8b6ff8c6ce6ccb26298ea4ddb3d83e284"),
    ("SortPoly.punitCasesType", "b7be98c99ccff79d2fd7c3b226484eb006d7c570ce31104b0bd904d03d3f882a4e64165065cde3de59e0178b96a9ab7fd00b364676a92119322b09e5689cc00b"),
    ("SortPoly.punitRec", "10361b271a897340f53ecddbf85aa8548b76c90c1e9336510f2bb3b915c16c02bf981e65170cf32d16babf4b24ae93d306c174959db0209f0d80178be04bba41"),
    ("SortPoly.unitBoth", "d42e63d9885107981e7d90709cda094b1000841669629ba12975f1b38d4406081118a77fe8bf2cba4e4e8ac8ea49f3502ea01abb951e2ce9f37a17f16e87f5b0"),
    ("SortPoly.sigmaRoot", "e63417e5cf11941ef3a8ad96906579981086e81ccab023f0bd4b6aa077c2eebeca0396ce8854d0da7a3f4d7e97953e6b472f7f044ebb2ee9b3a44c51c3e6d541"),
    ("SortPoly.typeArg", "7275688257a978770cda54958352c36fb74ddbd7240d686671e67a81ca66a74d6579abbee961acde5a6566cf95103bdc0b27797c3d4e3d9705b37a450ef990c6")
  ]),
  ("fixtures/ixon-v4/src-words/words.ixe", [
    ("Words.u8", "0f77e764e24e5af2d23c98b95f782a1078c8c6bff4072a836e917b088690e08fc4c5b9ef9b256cf83a6939723b7f11bc9f956f62cae13cece8d7fca025f0dba5"),
    ("Words.u16", "4bd0f9287a5ebed7a9e72e43d683e3d4302cf9a4a19889947e41e90db8b72853dc60b732cf912357fbfda4beaa5a65475f3f6fa37851f0a340b0597827593a90"),
    ("Words.u32", "1d22eeae650742c9f8d71b4c894c39169cb6cb1ddd3cc823fd3dee61df8afae391e1e7d50e6496cf147518b59b0c721cce96581eb524450df2614de211e18b08"),
    ("Words.u64", "79b36f29b21e06616ddb88d11178c59af0ef8baab60913c41b63c55be7a4ff7b334a9da698d1eaad1839de4d9d9f425ca733b7dcecc14ac34e975b7a0fc7ab6a")
  ]),
  ("fixtures/stdin/xor.ixe", [
    ("entry", "ef13f5a0c837e6e2c201f9b3351f5cc7e362cc01ec581eee3f38ae16c4bf9626d9243412001230abc53c41108346a9fbb89c43442d6d1129f63836146839bb57")
  ])
]

/-- Resolve the root specifications for a committed `.ixe` fixture from `corpus.json` or
`anonFixtureRootsAligned`, or `[]` for a named `.ixe` closure. -/
def rootSpecsForAligned (ixe : System.FilePath) : IO (List String) := do
  let dir := ixe.parent.getD "."
  let corpus := dir / "corpus.json"
  if let some fname := ixe.fileName then
    if ← corpus.pathExists then
      let j ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile corpus))
      if let .ok fxs := (j.getObjVal? "fixtures") >>= (·.getArr?) then
        for fx in fxs do
          let closPath := ((fx.getObjVal? "closure") >>= (·.getObjValAs? String "path")).toOption
          if closPath == some fname then
            if let .ok rs := (fx.getObjVal? "roots") >>= (·.getArr?) then
              let specs := rs.toList.filterMap fun r =>
                match r.getObjValAs? String "name", r.getObjValAs? String "address" with
                | .ok nm, .ok addr => if addr.isEmpty then none else some s!"{nm}={addr}"
                | _, _ => none
              if !specs.isEmpty then return specs
  let norm := ixe.toString
  if let some (_, pairs) := anonFixtureRootsAligned.find? fun (sfx, _) => norm.endsWith sfx then
    return pairs.map fun (n, h) => s!"{n}={h}"
  if norm.endsWith "natlib/natlib-ground.ixe" then
    return ["IxCC.NatLib.Bootstrap.limbSmoke"]
  if norm.endsWith "strings05/strings05.ixe" then
    return ["Strings.lit", "Strings.app", "Strings.len", "Strings.size", "Strings.eq",
      "Strings.push", "Strings.repr", "Strings.stringLength"]
  if norm.endsWith "src-statement-words/statement-words.ixe" then
    return ["StatementWords.entry"]
  return []

/-- Stand-in view for closures where the compiler declines a root (matches `Grounding.Pipeline`). -/
def standInViewAligned (p : Program) : IxCC.Correct.View := fun o =>
  match o with
  | some (.nat n) => some (some (.nat n))
  | some (.ctor cid []) => some (some (.ctor (IxCC.Grounding.readTag p cid) []))
  | _ => none

structure LoadedClosure where
  kernel : Src.KernelFront.Kernel
  names : List String
  src : Program
  checked : Src.Relevance.Checked
  ann : Src.Relevance.Ann
  view : Nat → IxCC.Correct.View
  mode : String

def loadClosureForGround (bytes : ByteArray) (specs : List String) : IO LoadedClosure := do
  let k ← match Recheck.ingressAuto bytes specs with
    | .ok k => pure k
    | .error e => throw (IO.userError s!"ingress: {e.render}")
  match Recheck.compileInputRetry {} k with
  | .ok (c, a) =>
    return { kernel := k.kernel, names := k.names, src := a.src, checked := a.checked,
             ann := c.relevance, view := fun i => a.front.view i, mode := "compiled" }
  | .error e =>
    let cfg : Recheck.Config := {}
    let cfg := cfg.forInput k
    let P := k.program
    let (table, _, _) := Src.Table.build cfg.table P k.hints.proposals
    let p0 := { P with table }
    let ann ← IO.ofExcept (k.kernel.annotateChecked p0)
    match Src.Recheck.annotation p0 ann with
    | .ok (src, checked) =>
      return { kernel := k.kernel, names := k.names, src, checked, ann,
               view := fun _ => standInViewAligned src,
               mode := s!"source-only ({e.code})" }
    | .error _ => throw (IO.userError "annotation refused")

def bumpHist (key : String) (m : Std.HashMap String Nat) : Std.HashMap String Nat :=
  m.insert key (m.getD key 0 + 1)

def printHist (title : String) (m : Std.HashMap String Nat) : IO Unit := do
  IO.println title
  let rows := m.toList.mergeSort fun a b => a.2 ≥ b.2
  for (k, n) in rows do
    IO.println s!"  {n}  {k}"

/-! ## Main driver (`alignedCorpusRun`) -/

def alignedCorpusRun : IO UInt32 := do
  let out ← IO.getStdout
  let files ← allClosures
  let limits := Src.KernelFront.defaultLimits
  IO.println s!"=== Bridge V3 Aligned Reading & Grounding Corpus Measurement ({files.size} .ixe closures) ==="
  out.flush

  -- Part 1 & 2: Read census + binder/recursor/caps/table comparison over all 63 closures
  let mut nDecoded := 0
  let mut nReadEnvOk := 0
  let mut nReadAlignedOk := 0
  let mut nReadAlignedModeledRefuse := 0
  let mut nReadAlignedOtherRefuse := 0
  let mut nReadAlignedClosed := 0
  let mut nReadAlignedWithModeledOk := 0
  let mut nReadAlignedWithModeledClosed := 0
  let mut nReadAlignedWithModeledFail := 0
  let mut otherRefusals : Array String := #[]
  let mut modeledRefusals : Array String := #[]
  let mut withModeledFails : Array String := #[]
  let mut cmpNative : EnvCompareStats := {}
  let mut cmpAll : EnvCompareStats := {}

  -- Store readings for Part 3 (groundCheck)
  let mut alignedMap : Std.HashMap String (Option EnvReading × Option EnvReading) := {}

  for (p, idx) in files.toList.zipIdx do
    let rel := p.toString
    let t0 ← IO.monoMsNow
    let bytes ← IO.FS.readBinFile p
    let .ok env := IxCC.Ixon.V3.decodeAnonymousEnv bytes
      | IO.println s!"  [DECODE FAIL] {rel}"; continue
    nDecoded := nDecoded + 1
    let rEnv? := IxCC.Correct.readEnv env limits
    match rEnv? with
    | .ok _ => nReadEnvOk := nReadEnvOk + 1
    | .error e => IO.println s!"  [readEnv REFUSE] {rel}: {e.stage.word}: {e.message}"
    let t1 ← IO.monoMsNow

    let rAl? := readAligned env limits
    let mut rAlOpt : Option EnvReading := none
    match rAl? with
    | .ok rAl =>
      nReadAlignedOk := nReadAlignedOk + 1
      if readClosedAlignedB rAl.kenv then nReadAlignedClosed := nReadAlignedClosed + 1
      rAlOpt := some rAl
    | .error e =>
      if e.message.contains "modeled block" then
        nReadAlignedModeledRefuse := nReadAlignedModeledRefuse + 1
        modeledRefusals := modeledRefusals.push rel
      else
        nReadAlignedOtherRefuse := nReadAlignedOtherRefuse + 1
        otherRefusals := otherRefusals.push s!"{rel}: {e.stage.word}: {e.message}"
    let t2 ← IO.monoMsNow

    let rMod? := readAlignedWithModeled env limits
    let mut rModOpt : Option EnvReading := none
    match rMod? with
    | .ok rMod =>
      nReadAlignedWithModeledOk := nReadAlignedWithModeledOk + 1
      if readClosedAlignedB rMod.kenv then nReadAlignedWithModeledClosed := nReadAlignedWithModeledClosed + 1
      rModOpt := some rMod
    | .error e =>
      nReadAlignedWithModeledFail := nReadAlignedWithModeledFail + 1
      withModeledFails := withModeledFails.push s!"{rel}: {e.stage.word}: {e.message}"
    let t3 ← IO.monoMsNow

    alignedMap := alignedMap.insert rel (rAlOpt, rModOpt)

    -- Compare against readEnv
    match rEnv?, rAlOpt with
    | .ok rEnv, some rAl =>
      cmpNative := cmpNative.merge (compareEnvs rel rAl.kenv rEnv.kenv)
    | _, _ => pure ()
    match rEnv?, rModOpt with
    | .ok rEnv, some rMod =>
      cmpAll := cmpAll.merge (compareEnvs rel rMod.kenv rEnv.kenv)
    | _, _ => pure ()
    let t4 ← IO.monoMsNow
    IO.println s!"  [{idx + 1}/{files.size}] {rel}: readEnv={t1 - t0}ms readAligned={t2 - t1}ms withModeled={t3 - t2}ms cmp={t4 - t3}ms (al={rAl?.isOk} mod={rMod?.isOk})"
    out.flush

  IO.println ""
  IO.println "--- PART 1: Reading Census (all 63 .ixe closures) ---"
  IO.println s!"  total .ixe files:                    {files.size}"
  IO.println s!"  decoded:                             {nDecoded}"
  IO.println s!"  readEnv ok:                          {nReadEnvOk}"
  IO.println s!"  readAligned (native-only) ok:        {nReadAlignedOk} (ReadClosed: {nReadAlignedClosed}/{nReadAlignedOk})"
  IO.println s!"  readAligned refused (modeled block): {nReadAlignedModeledRefuse}"
  IO.println s!"  readAligned refused (other):         {nReadAlignedOtherRefuse}"
  for s in otherRefusals do IO.println s!"    other refusal: {s}"
  IO.println s!"  readAlignedWithModeled ok:           {nReadAlignedWithModeledOk} (ReadClosed: {nReadAlignedWithModeledClosed}/{nReadAlignedWithModeledOk})"
  IO.println s!"  readAlignedWithModeled refused:      {nReadAlignedWithModeledFail}"
  for s in withModeledFails do IO.println s!"    withModeled refusal: {s}"

  let printCmp (tag : String) (st : EnvCompareStats) : IO Unit := do
    IO.println ""
    IO.println s!"--- PART 2 ({tag}): Constant-by-Constant Comparison vs readEnv ---"
    IO.println s!"  constants compared:     {st.constsCompared} (missing in readEnv: {st.missingInReadEnv}, kind mismatch: {st.kindMismatch})"
    IO.println s!"  core binders (types, defn vals, rec rhss):"
    IO.println s!"    total compared:       {st.pwCore.bindersTotal}"
    IO.println s!"    pw EXACT match:       {st.pwCore.bindersMatch}"
    IO.println s!"    pw MISMATCH:          {st.pwCore.bindersMismatch}"
    IO.println s!"    structural diffs:     {st.pwCore.structDiff} (subterms differing in skeleton, e.g. generated vs declared rec)"
    for ex in st.pwCore.examples do IO.println s!"    pw mismatch example:  {ex}"
    IO.println s!"  theorem values (readEnv stores raw unannotated):"
    IO.println s!"    binders total/match/mismatch: {st.pwThmVal.bindersTotal} / {st.pwThmVal.bindersMatch} / {st.pwThmVal.bindersMismatch} (structDiff: {st.pwThmVal.structDiff})"
    let rs := st.recStats
    IO.println s!"  recursors & sumRules / compareParams:"
    IO.println s!"    recursors compared:   {rs.recursorsTotal} (typeDiff: {rs.typeDiff})"
    IO.println s!"    rules compared:       {rs.rulesTotal} (rhsDiff: {rs.rhsDiff}, k/eta diff: {rs.kEtaDiff})"
    IO.println s!"    readEnv rules:        plain={rs.readEnvPlain} nested={rs.readEnvNested} inert={rs.readEnvInert} | cmpFalse={rs.readEnvCmpFalse} cmpTrue={rs.readEnvCmpTrue}"
    IO.println s!"    aligned rules:        plain={rs.alignedPlain} nested={rs.alignedNested} inert={rs.alignedInert} | cmpFalse={rs.alignedCmpFalse} cmpTrue={rs.alignedCmpTrue}"
    IO.println s!"    regressed plain->inert: {rs.regressedToInert} | regressed cmpFalse->cmpTrue: {rs.regressedToCmpTrue}"
    for ex in rs.examples do IO.println s!"    rec regression:       {ex}"
    IO.println s!"  IndCaps:                total={st.indCapsTotal} exact={st.indCapsExact} diff={st.indCapsDiff}"
    IO.println s!"  ProjTables (core flds): total={st.projTablesTotal} match={st.projTablesCoreMatch} diff={st.projTablesDiff}"

  printCmp "native-only 50 closures" cmpNative
  printCmp "all 62 closures (readAlignedWithModeled)" cmpAll
  out.flush

  -- Part 3: groundCheck across ALL committed closures and roots
  IO.println ""
  IO.println "--- PART 3: groundCheck across ALL committed corpus roots (readEnv vs readAligned) ---"
  out.flush

  let mut closuresLoaded := 0
  let mut closuresSkipped := 0
  let mut totalRoots := 0
  let mut totalRootsNative := 0
  let mut totalRootsModeled := 0

  let mut accReadEnv := 0
  let mut accReadEnvNative := 0
  let mut accReadEnvModeled := 0

  let mut accAlignedNative := 0
  let mut accAlignedModAll := 0
  let mut accAlignedModOnNative := 0
  let mut accAlignedModOnModeled := 0

  let mut diffEnvAccAlRefuse : Array String := #[]
  let mut diffEnvRefuseAlAcc : Array String := #[]
  let mut histEnv : Std.HashMap String Nat := {}
  let mut histAligned : Std.HashMap String Nat := {}
  let mut declOkDiffs : Array String := #[]

  for p in files do
    let rel := p.toString
    let specs ← rootSpecsForAligned p
    let bytes ← IO.FS.readBinFile p
    let loaded ← try
      let ld ← loadClosureForGround bytes specs
      pure (some ld)
    catch e =>
      IO.println s!"  [SKIP load] {rel}: {(toString e).take 160}"
      closuresSkipped := closuresSkipped + 1
      pure none
    let some ld := loaded | continue
    closuresLoaded := closuresLoaded + 1
    let (rAlOpt, rModOpt) := alignedMap.getD rel (none, none)
    let isNative := rAlOpt.isSome

    for (name, i) in ld.names.zipIdx do
      let some r := ld.src.roots[i]? | continue
      totalRoots := totalRoots + 1
      if isNative then totalRootsNative := totalRootsNative + 1
      else totalRootsModeled := totalRootsModeled + 1
      let srcI := { ld.src with roots := [r] }
      let resEnv := IxCC.Correct.groundCheck ld.kernel srcI ld.checked ld.ann (ld.view i) r.1
      let okEnv := resEnv.isOk
      match resEnv with
      | .ok _ =>
        accReadEnv := accReadEnv + 1
        if isNative then accReadEnvNative := accReadEnvNative + 1
        else accReadEnvModeled := accReadEnvModeled + 1
      | .error why =>
        histEnv := bumpHist why histEnv

      -- Strict native-only readAligned
      if let some rAl := rAlOpt then
        match groundCheckReading rAl ld.kernel.rd srcI ld.checked ld.ann (ld.view i) r.1 with
        | .ok _ => accAlignedNative := accAlignedNative + 1
        | .error _ => pure ()

      -- All-62 readAlignedWithModeled
      if let some rMod := rModOpt then
        let resMod := groundCheckReading rMod ld.kernel.rd srcI ld.checked ld.ann (ld.view i) r.1
        match resMod with
        | .ok _ =>
          accAlignedModAll := accAlignedModAll + 1
          if isNative then accAlignedModOnNative := accAlignedModOnNative + 1
          else accAlignedModOnModeled := accAlignedModOnModeled + 1
          if !okEnv then
            let envWhy := match resEnv with | .error w => w | .ok _ => ""
            diffEnvRefuseAlAcc := diffEnvRefuseAlAcc.push
              s!"{rel} :: {name} (native={isNative}): readEnv REFUSED ({envWhy}) -> aligned ACCEPTED"
        | .error why =>
          histAligned := bumpHist why histAligned
          if okEnv then
            diffEnvAccAlRefuse := diffEnvAccAlRefuse.push
              s!"{rel} :: {name} (native={isNative}): readEnv ACCEPTED -> aligned REFUSED ({why})"
            if why.startsWith "check: declOk" then
              let dE := declOkDiagOn ld.kernel.acc.env ld.kernel.rd srcI r.2
              let dA := declOkDiagOn rMod.kenv ld.kernel.rd srcI r.2
              declOkDiffs := declOkDiffs.push
                s!"  {rel} :: {name}\n    readEnv declOk: {dE}\n    aligned declOk: {dA}"

  IO.println s!"  closures loaded / skipped:           {closuresLoaded} / {closuresSkipped}"
  IO.println s!"  total corpus roots:                  {totalRoots} (native-only: {totalRootsNative}, modeled-block: {totalRootsModeled})"
  IO.println s!"  groundCheck on readEnv (all):        {accReadEnv} / {totalRoots} (native-only: {accReadEnvNative}/{totalRootsNative}, modeled-block: {accReadEnvModeled}/{totalRootsModeled})"
  IO.println s!"  groundCheck on readAligned (native): {accAlignedNative} / {totalRootsNative}"
  IO.println s!"  groundCheck on readAlignedWithModeled (all): {accAlignedModAll} / {totalRoots} (native-only: {accAlignedModOnNative}/{totalRootsNative}, modeled-block: {accAlignedModOnModeled}/{totalRootsModeled})"
  IO.println s!"  regressions (readEnv accept -> aligned refuse): {diffEnvAccAlRefuse.size}"
  for s in diffEnvAccAlRefuse do IO.println s!"    REGRESSION: {s}"
  for s in declOkDiffs do IO.println s
  IO.println s!"  gains (readEnv refuse -> aligned accept):       {diffEnvRefuseAlAcc.size}"
  for s in diffEnvRefuseAlAcc do IO.println s!"    GAIN:       {s}"
  printHist "  readEnv refusal histogram:" histEnv
  printHist "  aligned refusal histogram:" histAligned
  out.flush
  return 0

end IxCC.Argument.Tests

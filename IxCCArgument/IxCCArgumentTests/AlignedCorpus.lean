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

/-- Find the `.equations.json` sidecar accompanying a `.ixe` file, if any. -/
def findSidecar (ixe : System.FilePath) : IO (Option System.FilePath) := do
  let some dir := ixe.parent | return none
  let some fname := ixe.fileName | return none
  let stem := fname.replace ".ixe" ""
  for cand in [dir / s!"{stem}.equations.json", dir / "consumer.equations.json",
      dir / "equations.json"] do
    if ← cand.pathExists then return some cand
  return none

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

def loadClosureForGround (bytes : ByteArray) (eqs : System.FilePath) : IO LoadedClosure := do
  let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile eqs))
  let k ← match Recheck.ingress bytes json [] with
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
    let some eqs ← findSidecar p
      | closuresSkipped := closuresSkipped + 1; continue
    let bytes ← IO.FS.readBinFile p
    let loaded ← try
      let ld ← loadClosureForGround bytes eqs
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

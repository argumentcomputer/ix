import IxCC.Compile.WordArgs
import IxCC.Exe.Cert.CellsGrounded

/-! # Grounded Direct-Object Gates on Counted-Cells Artifacts (`IxCC.Compile.CellsDirect`)

Pure, total, D17-compliant (zero `Lean.Json`, zero proof/grounding-model imports) shape and
grounding gates for direct-object (`-o`) compilation on the counted-cells (`natCells := true`)
pipeline (`Recheck.RcReplay.CellsArtifact`, covering both `runCells` and `runOptCells`):

* **Readback & data-root shape checks**: `cellsTys`, `cellsDataRootOk`, `cellsDataRootOkW`, and
  `paramKindsOfCells`.
* **HOOK (a) shape + `NatLib` gates**:
  * `checkShapeCellsExt`: enforces unconditional trap-freedom (`SrcShape.certOk`),
    `cellsDataRootOk`, root-0 arity (`≤ maxParams`), and all five `NatLib` entry gates
    (`cellsBoolEnumOkB`, `cellsEntriesDeclaredArityB`, `cellsEntriesShapeOkB`,
    `cellsEntriesRootsOkB`, `cellsNotLib0B`).
  * `checkShapeCellsAExt`: array/string-aware shape gate (`SrcShape.certOkT`) with
    `cellsDataRootOk` and all five `NatLib` gates (paired with `trapFreeKernel` +
    `groundCheckAExtResRTB` / `groundCheckAStrResRTB` + `groundNatEntriesT` for unconditional
    trap-freedom).
  * `checkShapeCellsExtW`: mixed arbitrary-precision `Nat` + fixed-width word parameter shape
    gate (`SrcShape.certOk`, `cellsDataRootOkW`, and all five `NatLib` gates).
* **HOOK (b) grounding + certificate hygiene gates**:
  * `checkCellsReplayHygiene`: enforces `CompileClaim.checkSeedClosure` (`KF-4`),
    `Recheck.checkCanonicalRelevance`, and `Exe.Cert.checkCellsGroundedAsserts` (`DefAsserts`).
  * `checkGroundReplayCellsExt`: scalar/no-trap `ExtRes` gate (`groundCheckExtResR` +
    `groundNatEntries` + hygiene).
  * `checkGroundReplayCellsAExt`: array-route `ExtRes` gate (`trapFreeKernel` +
    `groundCheckAExtResRTB` + `groundNatEntries` + `groundNatEntriesT` + hygiene).
  * `checkGroundReplayCellsAStr`: `String`-result gate (`trapFreeKernel` +
    `groundCheckAStrResRTB` + `groundNatEntries` + `groundNatEntriesT` + hygiene).
  * `checkGroundReplayCellsExtW`: mixed `Nat` + word-parameter `ExtRes` gate
    (`groundCheckExtResRW` + `groundNatEntries` + hygiene). -/

set_option autoImplicit false

namespace IxCC.Compile

open IxCC.Recheck
open IxCC.Recheck.RcReplay
open IxCC.Src (Width Levels)
open IxCC.Shape (arrows)
open IxCC.Sem (Lang)
open IxCC.Lam.Erase.Proof (CheckedProgram)
open IxCC.Exe.Cert
  (CellsGroundedCert cellsBoolEnumOkB cellsEntriesDeclaredArityB cellsEntriesShapeOkB
   cellsEntriesRootsOkB cellsNotLib0B checkCellsGroundedAsserts)

/-! ## Section 1: Readback Types & Data-Root Shape Decisions on `CellsArtifact` -/

/-- Readback signature and first-order type of root `r` of a counted-cells artifact. -/
def cellsTys (a : CellsArtifact) (r : Nat) : Option (Rt.Sig × Rt.FoTy) :=
  (a.src.roots[r]?).bind fun entry => Recheck.rootTy a.src a.cfg.base entry.2

/-- Enumeration root check on a counted-cells artifact at parameter shapes `shapes`. -/
def cellsEnumRootOkOf (a : CellsArtifact) (sc : SrcShape.Cert) (r : Nat)
    (shapes : List IxCC.Shape.Shape) : Bool :=
  match a.src.roots[r]? with
  | some (_, c) =>
    sc.enums.any fun e =>
      decide (SrcShape.lookupEnum sc.enums e.1 = some e.2) &&
      decide ((c, ([] : Levels), arrows shapes (.enum e.1)) ∈ sc.insts) &&
      e.2.all fun c' =>
        decide ((Lam.Erase.Input.ofProgram a.src a.checked).lvls c' = 0) &&
        (treeViewOf a.anf.ctors (cellsTys a) r (Lang.obs (S := CheckedProgram)
          ((Lam.Erase.Input.ofProgram a.src a.checked, Src.Value.con c' [] [] []) :
            Lang.Val CheckedProgram))).isSome
  | none => false

/-- First-order data-root check (`Nat`, enumeration, or constructor/array/string tree) on a
counted-cells artifact at parameter shapes `shapes`. -/
def cellsDataRootOkOf (a : CellsArtifact) (sc : SrcShape.Cert) (r : Nat)
    (shapes : List IxCC.Shape.Shape) : Bool :=
  (match a.src.roots[r]? with
   | some (_, c) =>
     decide ((c, ([] : Levels), arrows shapes .nat) ∈ sc.insts) &&
       decide (Recheck.resultTy a.src c = some .nat)
   | none => false) ||
  cellsEnumRootOkOf a sc r shapes ||
  (match a.src.roots[r]?, cellsTys a r with
   | some (_, c), some (G, ty) =>
     let m := SrcShape.treeMapOn a.src a.checked a.anf.ctors (cellsTys a) sc r shapes.length
     sc.insts.any fun e =>
       decide (e.1 = c) && decide (e.2.1 = ([] : Levels)) &&
       decide (e.2.2 = arrows shapes (SrcShape.resAfter shapes.length e.2.2)) &&
       SrcShape.readsOk a.src (Lam.Erase.Input.ofProgram a.src a.checked) sc.datas m
         (SrcShape.resAfter shapes.length e.2.2) ty &&
       SrcShape.mapReads a.src (Lam.Erase.Input.ofProgram a.src a.checked) a.anf.ctors G sc.datas m
   | _, _ => false)

/-- Enumeration root check on a counted-cells artifact at `n` `Nat` parameters. -/
def cellsEnumRootOk (a : CellsArtifact) (sc : SrcShape.Cert) (r n : Nat) : Bool :=
  cellsEnumRootOkOf a sc r (List.replicate n .nat)

/-- First-order data-root check (`Nat`, enumeration, or constructor/array/string tree) on a
counted-cells artifact at `n` `Nat` parameters. -/
def cellsDataRootOk (a : CellsArtifact) (sc : SrcShape.Cert) (r n : Nat) : Bool :=
  cellsDataRootOkOf a sc r (List.replicate n .nat)

/-- Enumeration root check on a counted-cells artifact at word-or-`Nat` parameter kinds `ts`. -/
def cellsEnumRootOkW (a : CellsArtifact) (sc : SrcShape.Cert) (r : Nat)
    (ts : List (Option Width)) : Bool :=
  cellsEnumRootOkOf a sc r (SrcShape.paramShapes ts)

/-- First-order data-root check on a counted-cells artifact at word-or-`Nat` parameter kinds `ts`
(`none` for arbitrary-precision `Nat`, `some w` for a fixed-width word of width `w`). -/
def cellsDataRootOkW (a : CellsArtifact) (sc : SrcShape.Cert) (r : Nat)
    (ts : List (Option Width)) : Bool :=
  SrcShape.wordsOkB sc ts && cellsDataRootOkOf a sc r (SrcShape.paramShapes ts)

/-- Root 0's declared parameter kinds (`none` for `Nat`, `some w` for word width `w`) read off
a counted-cells artifact's source declarations. -/
def paramKindsOfCells (a : CellsArtifact) : Except Err (List (Option Width)) :=
  match a.src.roots.head? with
  | some (_, root) =>
    (IxCC.Correct.paramKindsOf? a.src root).mapError
      fun msg => { stage := .cert, code := "ground.args", message := msg }
  | none => .error { stage := .cert, code := "ground.args", message := "noRoot" }

/-! ## Section 2: Shared `NatLib` & Replay Hygiene Gates -/

/-- Check root-0 existence and SysV parameter count (`≤ maxParams`) together with all five
`NatLib` shape, arity, `Bool`-enumeration, root-index, and non-library-root-0 gates. -/
def checkCellsNatLibGates (a : CellsArtifact) (sc : SrcShape.Cert)
    (E : List NatLib.Entry) (nUser arity : Nat) : Except Err Unit := do
  let root0 ← orRefuse (shapeErr "shape.root" "counted-cells artifact has no root") a.roots.head?
  let () ← require (root0.params == arity && decide (arity ≤ Recheck.maxParams))
    (shapeErr "shape.arity"
      s!"root 0 has {root0.params} parameters (expected {arity}, at most {Recheck.maxParams})")
  let () ← require (cellsBoolEnumOkB a.src sc)
    (shapeErr "shape.bool" "shape certificate Bool enumeration check failed")
  let () ← require (cellsEntriesDeclaredArityB a.src E)
    (shapeErr "natlib.arity" "Nat library entry declared arity mismatch")
  let () ← require (cellsEntriesShapeOkB a.src sc E)
    (shapeErr "shape.natlib" "shape certificate does not cover every Nat library entry")
  let () ← require (cellsEntriesRootsOkB a.src nUser E)
    (shapeErr "natlib.roots" "Nat library entries do not align with source roots")
  let () ← require (cellsNotLib0B a.fir a.slow)
    (shapeErr "natlib.root0" "user root 0 aliases a slow Nat library entry")
  pure ()

/-- Check seed-closure admission (`KF-4`), canonical relevance, and Ixon v5 `Definition.asserts` +
written ownership contracts on a counted-cells replay certificate and artifact. -/
def checkCellsReplayHygiene (inp : Recheck.Input) (cfg : Recheck.Config)
    (cert : CellsGroundedCert) (a : CellsArtifact) (target : Ixon.Address)
    (limits : Ix.Kernel.Admission.Limits := Src.KernelFront.defaultLimits)
    (ll : Rt.Rc.Array.ListLayout := {}) : Except Err Unit := do
  let _ ← (CompileClaim.checkSeedClosure inp target cert.base.table limits).mapError fun e =>
    { stage := .cert, code := "ground.kf4", message := e }
  let () ← require (Recheck.checkCanonicalRelevance cfg inp cert.base.table cert.base.relevance)
    relevanceErr
  checkCellsGroundedAsserts inp.kernel.rd cert a ll

/-! ## Section 3: HOOK (a) Shape Gates (`checkShapeCellsExt`, `checkShapeCellsAExt`, `checkShapeCellsExtW`) -/

/-- **HOOK (a) for scalar/no-trap data-result direct objects on `CellsArtifact`** at `n`
arbitrary-size `Nat` parameters: enforces unconditional trap-freedom (`SrcShape.certOk`),
`cellsDataRootOk`, root-0 arity (`≤ maxParams`), and all five `NatLib` gates. -/
def checkShapeCellsExt (a : CellsArtifact) (E : List NatLib.Entry) (nUser n : Nat) :
    Except Err SrcShape.Cert := do
  let sc := shapeCertOf a.src
  let () ← require (decide (sc.insts.length ≤ maxShapeInsts))
    (shapeErr "shape.large"
      s!"the shape producer proposed {sc.insts.length} instances (at most {maxShapeInsts})")
  let () ← require (SrcShape.certOk a.src sc)
    (shapeErr "shape.cert" "the shape certificate does not check")
  let () ← require (cellsDataRootOk a sc 0 n)
    (rootShapeErr a.src
      s!"root 0 is not a Nat or first-order data root of the counted-cells shape certificate \
        at {n} parameters: {SrcShape.natRootMiss a.src sc 0 n}")
  let () ← checkCellsNatLibGates a sc E nUser n
  pure sc

/-- **HOOK (a) for array- and `String`-result direct objects on `CellsArtifact`** at `n`
arbitrary-size `Nat` parameters: checks `SrcShape.certOkT`, `cellsDataRootOk`, root-0 arity
(`≤ maxParams`), and all five `NatLib` gates. Paired with `checkGroundReplayCellsAExt` or
`checkGroundReplayCellsAStr` for unconditional trap-freedom. -/
def checkShapeCellsAExt (a : CellsArtifact) (E : List NatLib.Entry) (nUser n : Nat) :
    Except Err SrcShape.Cert := do
  let sc := shapeCertTOf a.src
  let () ← require (decide (sc.insts.length ≤ maxShapeInsts))
    (shapeErr "shape.large"
      s!"the shape producer proposed {sc.insts.length} instances (at most {maxShapeInsts})")
  let () ← require (SrcShape.certOkT a.src sc)
    (shapeErr "shape.cert" "the trap-allowing shape certificate does not check")
  let () ← require (cellsDataRootOk a sc 0 n)
    (rootShapeErr a.src
      s!"root 0 is not a Nat or first-order data root of the counted-cells trap-allowing \
        shape certificate at {n} parameters: {SrcShape.natRootMiss a.src sc 0 n}")
  let () ← checkCellsNatLibGates a sc E nUser n
  pure sc

/-- **HOOK (a) for data-result direct objects at mixed arbitrary-size `Nat` and fixed-width word
parameters `ts` on `CellsArtifact`**: enforces unconditional trap-freedom (`SrcShape.certOk`),
`cellsDataRootOkW`, root-0 arity (`≤ maxParams`), and all five `NatLib` gates. -/
def checkShapeCellsExtW (a : CellsArtifact) (E : List NatLib.Entry) (nUser : Nat)
    (ts : List (Option Width)) : Except Err SrcShape.Cert := do
  let sc := shapeCertOf a.src
  let () ← require (decide (sc.insts.length ≤ maxShapeInsts))
    (shapeErr "shape.large"
      s!"the shape producer proposed {sc.insts.length} instances (at most {maxShapeInsts})")
  let () ← require (SrcShape.certOk a.src sc)
    (shapeErr "shape.cert" "the shape certificate does not check")
  let () ← require (cellsDataRootOkW a sc 0 ts)
    (shapeErr "shape.root"
      s!"root 0 is not a Nat or first-order data root of the counted-cells shape certificate at \
        its word-or-Nat parameters {reprStr ts} (tower entries for every width: \
        {SrcShape.wordsOkB sc ts}; root 0's instances: {rootInstsOf a.src sc}; readback type: \
        {reprStr ((cellsTys a 0).map (·.2))})")
  let () ← checkCellsNatLibGates a sc E nUser ts.length
  pure sc

/-! ## Section 4: HOOK (b) Grounding Gates -/

/-- **HOOK (b) for scalar/no-trap data-result direct objects on `CellsArtifact`** at `n`
arbitrary-size `Nat` parameters: enforces seed closure, canonical relevance, `DefAsserts`,
`groundCheckExtResR` on root 0, and `groundNatEntries` on `E`. -/
def checkGroundReplayCellsExt (inp : Recheck.Input) (cfg : Recheck.Config)
    (cert : CellsGroundedCert) (a : CellsArtifact) (E : List NatLib.Entry) (n : Nat)
    (target : Ixon.Address)
    (limits : Ix.Kernel.Admission.Limits := Src.KernelFront.defaultLimits)
    (ll : Rt.Rc.Array.ListLayout := {}) :
    Except Err (List IxCC.Correct.FoTyExtP × IxCC.Correct.FoTyExtP) := do
  let () ← checkCellsReplayHygiene inp cfg cert a target limits ll
  let sig ← (IxCC.Correct.groundCheckExtResR inp.kernel a.src cert.base.relevance n target
      (Lam.Erase.Input.ofProgram a.src a.checked) a.anf.ctors (cellsTys a 0)).mapError
    fun msg => { stage := .cert, code := "ground.ext", message := msg }
  let () ← (IxCC.Correct.groundNatEntries inp.kernel a.src cert.base.relevance
      (E.map fun e => (e.op, e.entry, e.thm))).mapError fun msg =>
    { stage := .cert, code := "ground.natlib", message := msg }
  pure sig

/-- **HOOK (b) for array-route data-result direct objects on `CellsArtifact`** at `n`
arbitrary-size `Nat` parameters: enforces seed closure, canonical relevance, `DefAsserts`,
extended trap-free kernel admission (`trapFreeKernel`), `groundCheckAExtResRTB` on root 0, and
both `groundNatEntries` and `groundNatEntriesT` on `E`. -/
def checkGroundReplayCellsAExt (inp : Recheck.Input) (cfg : Recheck.Config)
    (cert : CellsGroundedCert) (a : CellsArtifact) (E : List NatLib.Entry) (n : Nat)
    (target : Ixon.Address)
    (limits : Ix.Kernel.Admission.Limits := Src.KernelFront.defaultLimits)
    (ll : Rt.Rc.Array.ListLayout := {}) : Except Err IxCC.Correct.FoTyExtP := do
  let () ← checkCellsReplayHygiene inp cfg cert a target limits ll
  let k' ← (IxCC.Correct.trapFreeKernel inp.env inp.program
      (IxCC.Correct.arrayLtRecordFor inp.program) limits).mapError fun msg =>
    { stage := .cert, code := "ground.trapFree", message := msg }
  let res ← (IxCC.Correct.groundCheckAExtResRTB inp.kernel k' a.src cert.base.relevance n target
      (Lam.Erase.Input.ofProgram a.src a.checked) a.anf.ctors (cellsTys a 0)
      (IxCC.Correct.arrayLtThmFor inp.program)).mapError fun msg =>
    { stage := .cert, code := "ground.ext", message := msg }
  let () ← (IxCC.Correct.groundNatEntries inp.kernel a.src cert.base.relevance
      (E.map fun e => (e.op, e.entry, e.thm))).mapError fun msg =>
    { stage := .cert, code := "ground.natlib", message := msg }
  let () ← (IxCC.Correct.groundNatEntriesT k' a.src cert.base.relevance
      (E.map fun e => (e.op, e.entry, e.thm))
      (IxCC.Correct.ltKeysOf a.src (IxCC.Correct.arrayLtThmFor inp.program))).mapError fun msg =>
    { stage := .cert, code := "ground.natlib.trapFree", message := msg }
  pure res

/-- **HOOK (b) for `String`-result direct objects on `CellsArtifact`** at `n` arbitrary-size `Nat`
parameters: enforces seed closure, canonical relevance, `DefAsserts`, extended trap-free kernel
admission (`trapFreeKernel`), `groundCheckAStrResRTB` on root 0 (byte-field grounding + `strReadOkB`
+ root-0 trap-freedom), and both `groundNatEntries` and `groundNatEntriesT` on `E`. -/
def checkGroundReplayCellsAStr (inp : Recheck.Input) (cfg : Recheck.Config)
    (cert : CellsGroundedCert) (a : CellsArtifact) (E : List NatLib.Entry) (n : Nat)
    (target : Ixon.Address)
    (limits : Ix.Kernel.Admission.Limits := Src.KernelFront.defaultLimits)
    (ll : Rt.Rc.Array.ListLayout := {}) : Except Err Unit := do
  let () ← checkCellsReplayHygiene inp cfg cert a target limits ll
  let k' ← (IxCC.Correct.trapFreeKernel inp.env inp.program
      (IxCC.Correct.arrayLtRecordFor inp.program) limits).mapError fun msg =>
    { stage := .cert, code := "ground.trapFree", message := msg }
  let () ← (IxCC.Correct.groundCheckAStrResRTB inp.kernel k' a.src cert.base.relevance n target
      (Lam.Erase.Input.ofProgram a.src a.checked) a.anf.ctors (cellsTys a 0)
      (IxCC.Correct.arrayLtThmFor inp.program)).mapError fun msg =>
    { stage := .cert, code := "ground.strResult", message := msg }
  let () ← (IxCC.Correct.groundNatEntries inp.kernel a.src cert.base.relevance
      (E.map fun e => (e.op, e.entry, e.thm))).mapError fun msg =>
    { stage := .cert, code := "ground.natlib", message := msg }
  let () ← (IxCC.Correct.groundNatEntriesT k' a.src cert.base.relevance
      (E.map fun e => (e.op, e.entry, e.thm))
      (IxCC.Correct.ltKeysOf a.src (IxCC.Correct.arrayLtThmFor inp.program))).mapError fun msg =>
    { stage := .cert, code := "ground.natlib.trapFree", message := msg }
  pure ()

/-- **HOOK (b) for data-result direct objects at mixed arbitrary-size `Nat` and fixed-width word
parameters `ts` on `CellsArtifact`**: enforces seed closure, canonical relevance, `DefAsserts`,
`groundCheckExtResRW` on root 0, and `groundNatEntries` on `E`. -/
def checkGroundReplayCellsExtW (inp : Recheck.Input) (cfg : Recheck.Config)
    (cert : CellsGroundedCert) (a : CellsArtifact) (E : List NatLib.Entry)
    (ts : List (Option Width)) (target : Ixon.Address)
    (limits : Ix.Kernel.Admission.Limits := Src.KernelFront.defaultLimits)
    (ll : Rt.Rc.Array.ListLayout := {}) :
    Except Err (List IxCC.Correct.FoTyExtP × IxCC.Correct.FoTyExtP) := do
  let () ← checkCellsReplayHygiene inp cfg cert a target limits ll
  let sig ← (IxCC.Correct.groundCheckExtResRW inp.kernel a.src cert.base.relevance ts target
      (Lam.Erase.Input.ofProgram a.src a.checked) a.anf.ctors (cellsTys a 0)).mapError
    fun msg => { stage := .cert, code := "ground.ext", message := msg }
  let () ← (IxCC.Correct.groundNatEntries inp.kernel a.src cert.base.relevance
      (E.map fun e => (e.op, e.entry, e.thm))).mapError fun msg =>
    { stage := .cert, code := "ground.natlib", message := msg }
  pure sig

/-! ## Section 5: Structural Unpacking Lemmas -/

private theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem require_ok {cond : Bool} {e : Err} {u : Unit}
    (h : require cond e = .ok u) : cond = true := by
  unfold require at h
  cases cond with
  | false => cases h
  | true => rfl

private theorem orRefuse_ok {α : Type} {e : Err} {o : Option α} {a : α}
    (h : orRefuse e o = .ok a) : o = some a := by
  unfold orRefuse at h
  cases o with
  | none => cases h
  | some x => cases h; rfl

private theorem mapError_ok {ε₁ ε₂ α : Type} {f : ε₁ → ε₂} {x : Except ε₁ α} {a : α}
    (h : x.mapError f = .ok a) : x = .ok a := by
  cases x with
  | error _ => cases h
  | ok _ => cases h; rfl

theorem checkCellsNatLibGates_ok {a : CellsArtifact} {sc : SrcShape.Cert}
    {E : List NatLib.Entry} {nUser arity : Nat} {u : Unit}
    (h : checkCellsNatLibGates a sc E nUser arity = .ok u) :
    (∃ r0, a.roots.head? = some r0 ∧ r0.params = arity ∧ arity ≤ 5) ∧
    cellsBoolEnumOkB a.src sc = true ∧
    cellsEntriesDeclaredArityB a.src E = true ∧
    cellsEntriesShapeOkB a.src sc E = true ∧
    cellsEntriesRootsOkB a.src nUser E = true ∧
    cellsNotLib0B a.fir a.slow = true := by
  unfold checkCellsNatLibGates at h
  obtain ⟨r0, hr0, h⟩ := bind_ok h
  obtain ⟨_, har, h⟩ := bind_ok h
  obtain ⟨_, hbool, h⟩ := bind_ok h
  obtain ⟨_, harity, h⟩ := bind_ok h
  obtain ⟨_, hshape, h⟩ := bind_ok h
  obtain ⟨_, hroots, h⟩ := bind_ok h
  obtain ⟨_, hnot0, _⟩ := bind_ok h
  have har' := require_ok har
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at har'
  exact ⟨⟨r0, orRefuse_ok hr0, har'.1, har'.2⟩, require_ok hbool, require_ok harity,
    require_ok hshape, require_ok hroots, require_ok hnot0⟩

theorem checkShapeCellsExt_checks {a : CellsArtifact} {E : List NatLib.Entry}
    {nUser n : Nat} {sc : SrcShape.Cert}
    (h : checkShapeCellsExt a E nUser n = .ok sc) :
    SrcShape.certOk a.src sc = true ∧
    cellsDataRootOk a sc 0 n = true ∧
    (∃ r0, a.roots.head? = some r0 ∧ r0.params = n ∧ n ≤ 5) ∧
    cellsBoolEnumOkB a.src sc = true ∧
    cellsEntriesDeclaredArityB a.src E = true ∧
    cellsEntriesShapeOkB a.src sc E = true ∧
    cellsEntriesRootsOkB a.src nUser E = true ∧
    cellsNotLib0B a.fir a.slow = true := by
  unfold checkShapeCellsExt at h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, hc, h⟩ := bind_ok h
  obtain ⟨_, hroot, h⟩ := bind_ok h
  obtain ⟨_, hlib, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  obtain ⟨hr0, hbool, harity, hshape, hroots, hnot0⟩ := checkCellsNatLibGates_ok hlib
  exact ⟨require_ok hc, require_ok hroot, hr0, hbool, harity, hshape, hroots, hnot0⟩

theorem checkShapeCellsAExt_checks {a : CellsArtifact} {E : List NatLib.Entry}
    {nUser n : Nat} {sc : SrcShape.Cert}
    (h : checkShapeCellsAExt a E nUser n = .ok sc) :
    SrcShape.certOkT a.src sc = true ∧
    cellsDataRootOk a sc 0 n = true ∧
    (∃ r0, a.roots.head? = some r0 ∧ r0.params = n ∧ n ≤ 5) ∧
    cellsBoolEnumOkB a.src sc = true ∧
    cellsEntriesDeclaredArityB a.src E = true ∧
    cellsEntriesShapeOkB a.src sc E = true ∧
    cellsEntriesRootsOkB a.src nUser E = true ∧
    cellsNotLib0B a.fir a.slow = true := by
  unfold checkShapeCellsAExt at h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, hc, h⟩ := bind_ok h
  obtain ⟨_, hroot, h⟩ := bind_ok h
  obtain ⟨_, hlib, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  obtain ⟨hr0, hbool, harity, hshape, hroots, hnot0⟩ := checkCellsNatLibGates_ok hlib
  exact ⟨require_ok hc, require_ok hroot, hr0, hbool, harity, hshape, hroots, hnot0⟩

theorem checkShapeCellsExtW_checks {a : CellsArtifact} {E : List NatLib.Entry}
    {nUser : Nat} {ts : List (Option Width)} {sc : SrcShape.Cert}
    (h : checkShapeCellsExtW a E nUser ts = .ok sc) :
    SrcShape.certOk a.src sc = true ∧
    cellsDataRootOkW a sc 0 ts = true ∧
    (∃ r0, a.roots.head? = some r0 ∧ r0.params = ts.length ∧ ts.length ≤ 5) ∧
    cellsBoolEnumOkB a.src sc = true ∧
    cellsEntriesDeclaredArityB a.src E = true ∧
    cellsEntriesShapeOkB a.src sc E = true ∧
    cellsEntriesRootsOkB a.src nUser E = true ∧
    cellsNotLib0B a.fir a.slow = true := by
  unfold checkShapeCellsExtW at h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, hc, h⟩ := bind_ok h
  obtain ⟨_, hroot, h⟩ := bind_ok h
  obtain ⟨_, hlib, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  obtain ⟨hr0, hbool, harity, hshape, hroots, hnot0⟩ := checkCellsNatLibGates_ok hlib
  exact ⟨require_ok hc, require_ok hroot, hr0, hbool, harity, hshape, hroots, hnot0⟩

theorem checkGroundReplayCellsExt_ok {inp : Recheck.Input} {cfg : Recheck.Config}
    {cert : CellsGroundedCert} {a : CellsArtifact} {E : List NatLib.Entry} {n : Nat}
    {target : Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {ll : Rt.Rc.Array.ListLayout} {sig : List IxCC.Correct.FoTyExtP × IxCC.Correct.FoTyExtP}
    (h : checkGroundReplayCellsExt inp cfg cert a E n target limits ll = .ok sig) :
    IxCC.Correct.groundCheckExtResR inp.kernel a.src cert.base.relevance n target
      (Lam.Erase.Input.ofProgram a.src a.checked) a.anf.ctors (cellsTys a 0) = .ok sig ∧
    IxCC.Correct.groundNatEntries inp.kernel a.src cert.base.relevance
      (E.map fun e => (e.op, e.entry, e.thm)) = .ok () := by
  unfold checkGroundReplayCellsExt at h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨sig', hsig, h⟩ := bind_ok h
  obtain ⟨_, hnat, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  exact ⟨mapError_ok hsig, mapError_ok hnat⟩

theorem checkGroundReplayCellsAExt_ok {inp : Recheck.Input} {cfg : Recheck.Config}
    {cert : CellsGroundedCert} {a : CellsArtifact} {E : List NatLib.Entry} {n : Nat}
    {target : Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {ll : Rt.Rc.Array.ListLayout} {res : IxCC.Correct.FoTyExtP}
    (h : checkGroundReplayCellsAExt inp cfg cert a E n target limits ll = .ok res) :
    ∃ k',
      IxCC.Correct.groundCheckAExtResR inp.kernel a.src cert.base.relevance n target
        (Lam.Erase.Input.ofProgram a.src a.checked) a.anf.ctors (cellsTys a 0) = .ok res ∧
      (∃ res', IxCC.Correct.groundCheckAExtResT k' a.src cert.base.relevance n target
        (IxCC.Correct.ltKeysOf a.src (IxCC.Correct.arrayLtThmFor inp.program)) = .ok res') ∧
      IxCC.Correct.groundNatEntries inp.kernel a.src cert.base.relevance
        (E.map fun e => (e.op, e.entry, e.thm)) = .ok () ∧
      IxCC.Correct.groundNatEntriesT k' a.src cert.base.relevance
        (E.map fun e => (e.op, e.entry, e.thm))
        (IxCC.Correct.ltKeysOf a.src (IxCC.Correct.arrayLtThmFor inp.program)) = .ok () := by
  unfold checkGroundReplayCellsAExt at h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨k', _, h⟩ := bind_ok h
  obtain ⟨res', hrtb, h⟩ := bind_ok h
  obtain ⟨_, hnat, h⟩ := bind_ok h
  obtain ⟨_, hnatT, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hrtb' := mapError_ok hrtb
  unfold IxCC.Correct.groundCheckAExtResRTB at hrtb'
  cases hR : IxCC.Correct.groundCheckAExtResR inp.kernel a.src cert.base.relevance n target
      (Lam.Erase.Input.ofProgram a.src a.checked) a.anf.ctors (cellsTys a 0) with
  | error _ => rw [hR] at hrtb'; cases hrtb'
  | ok r1 =>
    rw [hR] at hrtb'
    dsimp only at hrtb'
    cases hT : IxCC.Correct.groundCheckAExtResT k' a.src cert.base.relevance n target
        (IxCC.Correct.ltKeysOf a.src (IxCC.Correct.arrayLtThmFor inp.program)) with
    | error _ => rw [hT] at hrtb'; cases hrtb'
    | ok r2 =>
      rw [hT] at hrtb'
      cases hrtb'
      exact ⟨k', rfl, ⟨r2, hT⟩, mapError_ok hnat, mapError_ok hnatT⟩

theorem checkGroundReplayCellsAStr_ok {inp : Recheck.Input} {cfg : Recheck.Config}
    {cert : CellsGroundedCert} {a : CellsArtifact} {E : List NatLib.Entry} {n : Nat}
    {target : Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {ll : Rt.Rc.Array.ListLayout} {u : Unit}
    (h : checkGroundReplayCellsAStr inp cfg cert a E n target limits ll = .ok u) :
    ∃ k',
      IxCC.Correct.groundCheckAStrResR inp.kernel a.src cert.base.relevance n target
        (Lam.Erase.Input.ofProgram a.src a.checked) a.anf.ctors (cellsTys a 0) = .ok () ∧
      IxCC.Correct.groundCheckAStrResT k' a.src cert.base.relevance n target
        (IxCC.Correct.ltKeysOf a.src (IxCC.Correct.arrayLtThmFor inp.program)) = .ok () ∧
      IxCC.Correct.groundNatEntries inp.kernel a.src cert.base.relevance
        (E.map fun e => (e.op, e.entry, e.thm)) = .ok () ∧
      IxCC.Correct.groundNatEntriesT k' a.src cert.base.relevance
        (E.map fun e => (e.op, e.entry, e.thm))
        (IxCC.Correct.ltKeysOf a.src (IxCC.Correct.arrayLtThmFor inp.program)) = .ok () := by
  unfold checkGroundReplayCellsAStr at h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨k', _, h⟩ := bind_ok h
  obtain ⟨_, hrtb, h⟩ := bind_ok h
  obtain ⟨_, hnat, h⟩ := bind_ok h
  obtain ⟨_, hnatT, _⟩ := bind_ok h
  have hrtb' := mapError_ok hrtb
  unfold IxCC.Correct.groundCheckAStrResRTB at hrtb'
  cases hR : IxCC.Correct.groundCheckAStrResR inp.kernel a.src cert.base.relevance n target
      (Lam.Erase.Input.ofProgram a.src a.checked) a.anf.ctors (cellsTys a 0) with
  | error _ => rw [hR] at hrtb'; cases hrtb'
  | ok u1 =>
    cases u1
    rw [hR] at hrtb'
    dsimp only at hrtb'
    exact ⟨k', rfl, hrtb', mapError_ok hnat, mapError_ok hnatT⟩

theorem checkGroundReplayCellsExtW_ok {inp : Recheck.Input} {cfg : Recheck.Config}
    {cert : CellsGroundedCert} {a : CellsArtifact} {E : List NatLib.Entry}
    {ts : List (Option Width)} {target : Ixon.Address}
    {limits : Ix.Kernel.Admission.Limits} {ll : Rt.Rc.Array.ListLayout}
    {sig : List IxCC.Correct.FoTyExtP × IxCC.Correct.FoTyExtP}
    (h : checkGroundReplayCellsExtW inp cfg cert a E ts target limits ll = .ok sig) :
    IxCC.Correct.groundCheckExtResRW inp.kernel a.src cert.base.relevance ts target
      (Lam.Erase.Input.ofProgram a.src a.checked) a.anf.ctors (cellsTys a 0) = .ok sig ∧
    IxCC.Correct.groundNatEntries inp.kernel a.src cert.base.relevance
      (E.map fun e => (e.op, e.entry, e.thm)) = .ok () := by
  unfold checkGroundReplayCellsExtW at h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨sig', hsig, h⟩ := bind_ok h
  obtain ⟨_, hnat, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  exact ⟨mapError_ok hsig, mapError_ok hnat⟩

end IxCC.Compile

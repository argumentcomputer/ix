import Ix.Address
import IxDE.PreIxon.Core
import IxDE.Store.Core
import IxDE.Elab.PreIxonBridge
import IxDE.Elab.ProofOps
import IxDE.Console.Ixsy
import IxDE.Server.Fronts

/-!
# `IxDE.Server.SpecAudit` — WYSIWYS Audit-First `Ixsy` + Elaborated `IxON v6` Spec Navigator (Phase 2)

Closes the human-comprehension / `IxSpec` gap directly from live code in `IxDE.Store`:
1. **Rule R1 (`Value ≠ Rendering`) `Ixsy` View:**
   - Renders the stored `PreDecl` (`E9 1D`, `64 B` `B2M16` `declHash`) through `IxDE.Console.Ixsy.renderIxsy`
     with an explicit `RenderContext` bound to the workspace's `commitId` & `treeHash`.
2. **WYSIWYS Elaborated `IxON v6` Spec & Axiom Audit (Defeats Surface/Elaborator Phishing):**
   - Exports the topological dependency closure of `declName` (`topoSortPreDecls`), lowers via
     `PreIxonBridge.preModuleToSurfaceSource`, and runs BOTH `ProofOps.inspectContext` AND
     `ProofOps.verifyDecl` (`VerifyElabV2`, `noSorry := true`, `noNewAxioms := true`, `noUnsafe := true`)!
   - Surfaces the **kernel-elaborated `IxON v6` type signature**, **exact `64 B` `B2M16` `IxON v6`
     constant address**, **`ElabClaimV2` digest (`E8 0B 00 07 03`)**, **axiom list**, and explicit
     `standardAxiomsOnly` / `sorryStatus` verdict alongside the `PreIxon` and surface Lean forms.
3. **Bi-Directional Dependency Graph Navigation:**
   - Computes both direct dependencies (`extractPreDeclDeps`) and reverse dependents
     (`IxDE.Store.dependentsOf`) so developers and auditors jump across definitions & proofs
     directly in the TUI or strict-CSP web UI without a separate `IxSpec` repository.

Zero JSON, zero `sorry`, zero `partial`, zero `unsafe`, standard axioms only.
-/

set_option autoImplicit false

namespace IxDE.Server.SpecAudit

open _root_.Ix
open _root_.Ix.Frontend.Elab.ImportBridge
open IxDE.PreIxon
open IxDE.Store
open IxDE.Elab.PreIxonBridge
open IxDE.Elab.ProofOps
open IxDE.Console.Ixsy
open IxDE.Server.Fronts

/-! ## Section 1: Structured `SpecAuditReport` -/

/-- Complete WYSIWYS formal audit report for one declaration in an `IxDE.Store` workspace. -/
structure SpecAuditReport where
  workspace          : String
  declName           : String
  commitId           : Address
  treeHash           : Address
  declHash           : Address
  declKind           : String
  inConflict         : Bool := false
  conflictSides      : List Address := []
  dependencies       : List String := []
  dependents         : List String := []
  renderContextDig   : Address
  ixsyPreDeclText    : String
  surfaceLeanText    : String := ""
  elabOk             : Bool := false
  elabError          : String := ""
  elaboratedKind     : String := ""
  elaboratedType     : String := ""
  ixonConstAddr?     : Option Address := none
  elabClaimDigest?   : Option Address := none
  axioms             : List String := []
  sorryStatus        : String := "unknown"
  standardAxiomsOnly : Bool := false
  policyFailures     : List String := []
  deriving BEq, Repr, Inhabited

def isStandardAxiomName (nm : String) : Bool :=
  nm == "propext" || nm == "Classical.choice" || nm == "Quot.sound"

def allAxiomsStandard (axs : List String) : Bool :=
  axs.all isStandardAxiomName

private def preDeclKindLabel : PreDecl → String
  | .defn .defn _ _ _ _ _ _     => "def"
  | .defn .abbrev _ _ _ _ _ _   => "abbrev"
  | .defn .theorem _ _ _ _ _ _  => "theorem"
  | .defn .opaque _ _ _ _ _ _   => "opaque"
  | .defn .instance _ _ _ _ _ _ => "instance"
  | .axio _ _ _ _ _             => "axiom"
  | .induct .inductive _ _ _ _ _ _ => "inductive"
  | .induct .structure _ _ _ _ _ _ => "structure"
  | .induct .class _ _ _ _ _ _  => "class"
  | .mutual _                   => "mutual"

/-- Build a canonical Rule R1 `RenderContext` bound to `(commitId, treeHash)` for a workspace. -/
def workspaceRenderContext (commitId treeHash : Address) : RenderContext :=
  { printerVersion := "ixsy-0.7.0"
    envRoot := commitId
    ixnsRoot := Address.zero
    metadataDigest := treeHash }

/-- Compute the topological transitive dependency closure of `targetName` inside `entries`
    (pure, total, fuel-bounded). -/
def collectDepClosureDecls (repo : IxStoreRepo) (entries : List SemTreeEntry)
    (targetName : String) : List PreDecl :=
  let rec visit : Nat → List String → Std.HashSet String → List PreDecl → List PreDecl
    | 0, _, _, acc => acc
    | _, [], _, acc => acc
    | fuel + 1, nm :: rest, seen, acc =>
      if seen.contains nm then
        visit fuel rest seen acc
      else
        let seen' := seen.insert nm
        match treeLookup entries nm with
        | some (.resolved h) =>
          match findDecl repo h with
          | some d =>
            let deps := extractPreDeclDeps d
            visit fuel (deps ++ rest) seen' (d :: acc)
          | none => visit fuel rest seen' acc
        | _ => visit fuel rest seen' acc
  let raw := visit (entries.length * 4 + 16) [targetName] {} []
  topoSortPreDecls raw

/-! ## Section 2: Pure WYSIWYS Audit Function (`auditWorkspaceDecl`) -/

/-- Perform a full WYSIWYS formal audit of `declName` in `IxStoreRepo` workspace `wsName`:
    1. Resolves `declName` (handling first-class semantic conflicts explicitly).
    2. Computes bi-directional `dependencies` and `dependents`.
    3. Renders Rule R1 `Ixsy` view (`renderIxsy ctx (.preDecl d)`).
    4. Materializes the topological dependency closure into Lean surface syntax and runs
       `VerifyElabV2` (`ProofOps.inspectContext` + `ProofOps.verifyDecl`), surfacing the
       trusted elaborated `IxON v6` type, 64 B `B2M16` `ixonConstAddr`, `ElabClaimV2` digest,
       and standard-axiom fence verdict! -/
def auditWorkspaceDecl (repo : IxStoreRepo) (wsName declName : String)
    (loaded? : Option LoadedImportEnv := none) : Except String SpecAuditReport := do
  let some cid := findWorkspace repo wsName
    | throw s!"specAudit: unknown store workspace '{wsName}'"
  let some commit := findCommit repo cid
    | throw s!"specAudit: commit missing for workspace '{wsName}'"
  let entries := treeOfCommitId repo cid
  let ctx := workspaceRenderContext cid commit.treeHash
  let dependents := dependentsOf repo cid declName
  match treeLookup entries declName with
  | none =>
    throw s!"specAudit: declaration '{declName}' not found in workspace '{wsName}'"
  | some (.conflict _ sides) =>
    return {
      workspace := wsName
      declName
      commitId := cid
      treeHash := commit.treeHash
      declHash := Address.zero
      declKind := "CONFLICT"
      inConflict := true
      conflictSides := sides
      dependencies := []
      dependents
      renderContextDig := ctx.digest
      ixsyPreDeclText := ctx.formatHeader ++
        s!"-- CONFLICT on '{declName}': {sides.length} divergent 64B B2M16 sides\n"
      elabOk := false
      elabError := s!"unresolved semantic conflict ({sides.length} sides)"
      sorryStatus := "conflict"
      standardAxiomsOnly := false
      policyFailures := ["unresolved_conflict"]
    }
  | some (.resolved dh) =>
    let some decl := findDecl repo dh
      | throw s!"specAudit: declaration payload missing for '{declName}'"
    let deps := extractPreDeclDeps decl
    let ixsyRendered ← renderIxsy ctx (.preDecl decl)
    let closureDecls := collectDepClosureDecls repo entries declName
    let closureMod : PreModule := { imports := [], decls := closureDecls }
    let surfRes := preModuleToSurfaceSource closureMod []
    match surfRes with
    | .error surfErr =>
      return {
        workspace := wsName
        declName
        commitId := cid
        treeHash := commit.treeHash
        declHash := dh
        declKind := preDeclKindLabel decl
        dependencies := deps
        dependents
        renderContextDig := ixsyRendered.contextDigest
        ixsyPreDeclText := ixsyRendered.text
        elabOk := false
        elabError := surfErr
        sorryStatus := "elab_error"
        standardAxiomsOnly := false
        policyFailures := ["surface_lowering_failed"]
      }
    | .ok surfSrc =>
      let ctxRes := inspectContext surfSrc declName loaded? true
      let vOpts : VerifyOptions := {
        noSorry := true
        noNewAxioms := true
        noUnsafe := true
        affected := false
        emitElabClaimV2 := true
        seedPrelude := true
      }
      let vRep := verifyDecl surfSrc declName vOpts loaded? none none #[]
      match ctxRes with
      | .ok dctx =>
        let axs := if vRep.axioms.isEmpty then dctx.axioms else vRep.axioms.toList
        let stdOnly := allAxiomsStandard axs && vRep.sorryStatus == .none
        return {
          workspace := wsName
          declName
          commitId := cid
          treeHash := commit.treeHash
          declHash := dh
          declKind := preDeclKindLabel decl
          dependencies := deps
          dependents
          renderContextDig := ixsyRendered.contextDigest
          ixsyPreDeclText := ixsyRendered.text
          surfaceLeanText := surfSrc
          elabOk := true
          elaboratedKind := dctx.kind
          elaboratedType := dctx.fullType
          ixonConstAddr? := dctx.constAddr?
          elabClaimDigest? := vRep.elabClaimDigest?
          axioms := axs
          sorryStatus := vRep.sorryStatus.render
          standardAxiomsOnly := stdOnly
          policyFailures := vRep.policyFailures.toList
        }
      | .error elabErr =>
        return {
          workspace := wsName
          declName
          commitId := cid
          treeHash := commit.treeHash
          declHash := dh
          declKind := preDeclKindLabel decl
          dependencies := deps
          dependents
          renderContextDig := ixsyRendered.contextDigest
          ixsyPreDeclText := ixsyRendered.text
          surfaceLeanText := surfSrc
          elabOk := false
          elabError := elabErr
          sorryStatus := "elab_error"
          standardAxiomsOnly := false
          policyFailures := ["elaboration_failed"]
        }

/-! ## Section 3: Machine-Checked Audit Soundness Lemmas (Standard Axioms Only) -/

/-- `sorryAx` is NEVER classified as a standard logical axiom! -/
theorem allAxiomsStandard_rejects_sorryAx (axs : List String) (h : "sorryAx" ∈ axs) :
    allAxiomsStandard axs = false := by
  unfold allAxiomsStandard
  cases hAll : axs.all isStandardAxiomName with
  | false => rfl
  | true =>
    have hmem := (List.all_eq_true.mp hAll) "sorryAx" h
    simp [isStandardAxiomName] at hmem

/-- Any custom non-standard axiom is rejected by `allAxiomsStandard`. -/
theorem allAxiomsStandard_rejects_custom (ax : String)
    (h1 : ax ≠ "propext") (h2 : ax ≠ "Classical.choice") (h3 : ax ≠ "Quot.sound") :
    allAxiomsStandard [ax] = false := by
  unfold allAxiomsStandard isStandardAxiomName
  simp [beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3]

/-- Pure standard logical axioms `[propext, Classical.choice, Quot.sound]` pass `allAxiomsStandard`. -/
theorem allAxiomsStandard_standard_set :
    allAxiomsStandard ["propext", "Classical.choice", "Quot.sound"] = true := by
  decide

end IxDE.Server.SpecAudit

import IxCCCorrect.CellsEndToEnd
import IxCCCorrect.Trailer
import IxCC.Exe.Cert.Proof.CellsCheck
import IxCC.Exe.Cells.Kept

/-!
# Verified-Bytes & Shipped `.ix.cert` Soundness for Counted Cells (`IxCCCorrect.CellsShipped`)

Composes the standalone counted-cells certified-ELF verifiers (`IxCC.Exe.Cert.CellsCheck`) with
`IxCCCorrect.CellsEndToEnd`, `IxCCCorrect.Trailer`, and `IxCCCorrect.VerifySoundShipped`:

1. **Structural ELF & safety lemmas for counted cells**:
   * `layoutIs_cells_checked`, `layoutIs_cells_trailer`: `LayoutIs claim` on both the checked
     cells core and any `.ix.cert`-trailed shipped file.
   * `sysAllowed_of_outcomeBig`, `not_unspecified_of_outcomeBig`: every syscall in an escape-free
     `PlainExeOutcomeBig` trace satisfies `SysAllowed`, and no reachable state is `Unspecified`.
   * `CellsCoreSafety` (`SysAllowed ∧ ¬ Unspecified` over `LoadedFile`/`FileTrace`/`FileRun`) and
     `CellsFileTier1` (`CellsTier1StdoutAt ∧ CellsTier1ExitAt` over `LoadedFile`/`FileTrace`).
2. **Verified-core soundness (`verifyCellsExeBytes`, `verifyCellsOptExeBytes`)**:
   * `verifyCellsExeBytes_core_sound_of_{entriesOk,shape,shapeT}`
   * `verifyCellsOptExeBytes_core_sound_of_{entriesOk,shape,shapeT}`
   Delivers `LayoutIs claim exeBytes`, `CellsCoreSafety claim exeBytes`, and `CellsFileTier1`
   directly over `LoadedFile exeBytes`, `FileTrace exeBytes`, and `FileRun exeBytes`.
3. **Hardened `.ix.cert` trailed-image soundness (`verifyCellsTrailedExeBytes`,
   `verifyCellsOptTrailedExeBytes`)**:
   * `verifyCellsTrailedExeBytes_sound_of_{entriesOk,shape,shapeT}`
   * `verifyCellsOptTrailedExeBytes_sound_of_{entriesOk,shape,shapeT}`
   Delivers `LayoutIs claim shipped`, `CoreElfHeaderOk core`, `coreOf shipped = some core`,
   `coreHashOf shipped = some (BLAKE3 core)`, `Claim.Binds shipped`, `ExecAgree core
   (execImage shipped)`, and full core `CellsFileTier1` + `CellsCoreSafety`.
4. **Parametric shipped-file `FileTrace` & full `Tier2` combinators**:
   * `cells_shipped_tier1_of_trailer_transfer` and `cells_shipped_tier2_of_trailer_kept`:
     lift any `ExecAgree` + `HeaderEquiv` cells-shell transfer and `OutsideSegments` preservation
     proof directly to `CellsFileTier1` and full `Tier2 claim shipped` (`SysAllowed ∧
     ¬ Unspecified ∧ Kept`).
5. **Unconditional shipped-file soundness & full `Tier2`**:
   * `verifyCellsTrailedExeBytes_shipped_sound_of_{entriesOk,shape,shapeT}`
   * `verifyCellsOptTrailedExeBytes_shipped_sound_of_{entriesOk,shape,shapeT}`
   Discharges both trailer transfer and `OutsideSegments` preservation unconditionally via
   `IxCC.Exe.Cells.Kept`, delivering `LayoutIs`, `CellsTrailedFacts`, `CellsCoreSafety`,
   `CellsFileTier1`, and full `Tier2 claim shipped` directly on the shipped `.ix.cert` image. -/

set_option autoImplicit false

namespace IxCC.Correct

open Ix.Kernel
open Ix.Kernel.SetTheory
open Ix.Kernel.SetModel
open IxCC.Grounding
open IxCC.Sem (Obs Result Lang Sim Behaviour)
open IxCC.Lam.Erase.Proof (CheckedProgram)
open IxCC.Cfg.Rc.Proof.Array.Cells (NatLibEqns)
open IxCC.Recheck.RcReplay (CellsCert CellsOptCert CellsFront CellsArtifact
  PlainExeOutcomeBig resultObsBig SrcCellsEval SrcCellsGoesWrong treeViewOf
  cellsArtifact_exeInput_parts)
open IxCC.Exe.Cert (CellsVerified CellsOptVerified verifyCellsExeBytes verifyCellsOptExeBytes
  verifyCellsTrailedExeBytes verifyCellsOptTrailedExeBytes verifyCellsExeBytes_parts
  verifyCellsOptExeBytes_parts verifyCellsTrailedExeBytes_parts
  verifyCellsOptTrailedExeBytes_parts)
open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.Process
open IxCC.X86.Exe.Plain
open IxCC.X86.Exe.Cert

universe u

/-! ## Section 1: Structural ELF, `LayoutIs`, `SysAllowed`, and `¬ Unspecified` -/

/-- Any checked standalone executable core satisfies `CoreElfHeaderOk`, enabling
`X86.Exe.Cert.extractTrailer_of_coreElfHeaderOk` and `coreHashOf_of_checkTrailer`. -/
theorem coreElfHeaderOk_of_checked {f : Frame} {object : ByteArray} (c : Checked f object) :
    CoreElfHeaderOk c.bytes := by
  obtain ⟨parts, -, -, hf⟩ := c.valid
  obtain ⟨view, hp, hhdr, hprogs⟩ := hf.header
  have hpo : 64 ≤ view.header.programOffset := by
    rw [congrArg X86.ELFRead.Header.programOffset hhdr]; exact Nat.le_refl 64
  refine ⟨view, hp, hpo, ⟨1, 5, 0, fileBase, fileBase, c.bytes.size, c.bytes.size, 0x1000⟩,
    ?_, rfl, rfl, rfl, rfl⟩
  rw [hprogs, hf.size]
  unfold expectedProgramsFor programHeadersFor
  rfl

private theorem cellsChecked_fileSize_pos {f : Frame} {object : ByteArray} (c : Checked f object) :
    0 < c.plan.placement.fileSize := by
  have h64 := (checked_offsets_ge64 c).2.2
  have hfs : c.plan.placement.fileSize =
      c.plan.placement.shellOffset + c.plan.placement.shellSize := rfl
  omega

/-- `LayoutIs` for a checked counted-cells executable core. -/
theorem layoutIs_cells_checked {claim : Claim} {inp : X86.Exe.Input}
    (hlay : inp.layout = claim.layout) (ce : X86.Exe.Cells.Certified inp) :
    LayoutIs claim ce.checked.bytes := by
  obtain ⟨parts, -, -, hf⟩ := ce.checked.valid
  obtain ⟨view, hparse, -, hprog⟩ := hf.header
  have hpos := cellsChecked_fileSize_pos ce.checked
  refine ⟨by rw [← hlay]; exact ce.layoutOk, view, hparse, ?_⟩
  rw [hprog, X86.Exe.programHeadersFor_zeroFilled_filter hpos]
  show inp.layout.segments = claim.layout.segments
  rw [hlay]

/-- `LayoutIs` transfers identically to any `.ix.cert`-trailed counted-cells executable. -/
theorem layoutIs_cells_trailer {claim : Claim} {inp : X86.Exe.Input}
    (hlay : inp.layout = claim.layout) (ce : X86.Exe.Cells.Certified inp)
    {payload shipped : ByteArray}
    (hchk : checkTrailer ce.checked.bytes payload shipped = true) :
    LayoutIs claim shipped := by
  obtain ⟨parts, -, -, hf⟩ := ce.checked.valid
  obtain ⟨view, hparse, hhdr, hprog⟩ := hf.header
  have hpoff : 64 ≤ view.header.programOffset := by
    rw [congrArg ELFRead.Header.programOffset hhdr]; exact Nat.le_refl 64
  obtain ⟨view', hparse', -, hprog', -, -, -, -⟩ := read_parse_trailer hchk hparse hpoff
  have hpos := cellsChecked_fileSize_pos ce.checked
  refine ⟨by rw [← hlay]; exact ce.layoutOk, view', hparse', ?_⟩
  rw [hprog', hprog, X86.Exe.programHeadersFor_zeroFilled_filter hpos]
  show inp.layout.segments = claim.layout.segments
  rw [hlay]

private theorem cells_sysAllowed_writeSeq {fd : Word} (hfd : fd = 1 ∨ fd = 2) {status : Nat} :
    ∀ {m : List UInt8} {ok : Bool} {ρ : List Sys}, WriteSeq fd status m ok ρ →
      ∀ e ∈ ρ, SysAllowed e
  | _, _, _, .done, e, hm => by
    simp only [List.mem_singleton] at hm; subst hm; trivial
  | _, _, _, .step _ _ _ hrest, e, hm => by
    rcases List.mem_cons.mp hm with rfl | h2
    · exact hfd
    · exact cells_sysAllowed_writeSeq hfd hrest e h2
  | _, _, _, .refused _ _, e, hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact hfd
    · trivial

private theorem cells_sysAllowed_prefix {p q : List Sys} (hp : p <+: q)
    (hq : ∀ e ∈ q, SysAllowed e) : ∀ e ∈ p, SysAllowed e := by
  obtain ⟨t, rfl⟩ := hp
  intro e hm
  exact hq e (List.mem_append_left t hm)

private theorem cells_sysAllowed_reportsMsg {arity : Nat} {m : Message} {ρ : List Sys}
    (h : ReportsMsg arity m ρ) : ∀ e ∈ ρ, SysAllowed e := by
  obtain ⟨ok, full, hw, hp⟩ := h
  exact cells_sysAllowed_prefix hp (cells_sysAllowed_writeSeq (.inr rfl) hw)

private theorem cells_sysAllowed_started {D : Nat} : ∀ e ∈ started D, SysAllowed e := by
  intro e hm
  simp only [started, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- Every system call in an escape-free `PlainExeOutcomeBig` trace satisfies `SysAllowed`. -/
theorem sysAllowed_of_outcomeBig {srcEval : List Nat → Option Obs → Prop} {arity : Nat}
    {result : ResultKind} {D : Nat} {args : List (List Nat)} {σ : List Sys}
    (h : PlainExeOutcomeBig srcEval (fun _ => False) arity result D args σ) :
    ∀ e ∈ σ, SysAllowed e := by
  rcases h with href | hpre | ⟨ρ, rfl, hbody⟩
  · rcases href with ⟨r, ρ, -, hrep, hp⟩ | ⟨r, ρ, -, hrep, hp⟩
    · refine cells_sysAllowed_prefix hp fun e hm => ?_
      rcases List.mem_cons.mp hm with rfl | h2
      · exact ⟨rfl, rfl⟩
      · exact cells_sysAllowed_reportsMsg hrep e h2
    · refine cells_sysAllowed_prefix hp fun e hm => ?_
      rcases List.mem_cons.mp hm with rfl | h2
      · exact ⟨rfl, rfl⟩
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact ⟨rfl, rfl⟩
        · exact cells_sysAllowed_reportsMsg hrep e h3
  · exact cells_sysAllowed_prefix hpre cells_sysAllowed_started
  · intro e hm
    rcases List.mem_append.mp hm with h1 | h2
    · exact cells_sysAllowed_started e h1
    · rcases hbody with ⟨-, hrep⟩ | ⟨-, hparse⟩
      · exact cells_sysAllowed_reportsMsg hrep e h2
      · cases hp : parseArgsListBig args with
        | bad => rw [hp] at hparse; exact cells_sysAllowed_reportsMsg hparse e h2
        | ok ns =>
          rw [hp] at hparse
          rcases hparse with
            ⟨v, _, _, ⟨ok, full, hw, hpr⟩ | ⟨-, hrep⟩⟩ | ⟨_, _, _, hrep⟩ | ⟨_, _, hrep⟩ |
            rfl | hfalse
          · exact cells_sysAllowed_prefix hpr (cells_sysAllowed_writeSeq (.inl rfl) hw) e h2
          · exact cells_sysAllowed_reportsMsg hrep e h2
          · exact cells_sysAllowed_reportsMsg hrep e h2
          · exact cells_sysAllowed_reportsMsg hrep e h2
          · cases h2
          · exact hfalse.elim

/-- Any state reachable in a `Run` whose traces satisfy escape-free `PlainExeOutcomeBig` is not
`Unspecified`. -/
theorem not_unspecified_of_outcomeBig {img : ByteArray}
    {srcEval : List Nat → Option Obs → Prop} {arity : Nat} {result : ResultKind} {D : Nat}
    {args : List (List Nat)} {s₀ s : ByteEval.State} {σ : List Sys}
    (hTrace : ∀ τ, Trace img s₀ τ →
      PlainExeOutcomeBig srcEval (fun _ => False) arity result D args τ)
    (hr : Run img s₀ σ s) : ¬ Unspecified img s := by
  intro hu
  have hall := sysAllowed_of_outcomeBig (hTrace _ (Run.other_of_unspecified hr hu 0))
  exact hall (.other 0) (List.mem_append_right σ (List.mem_singleton.mpr rfl))

/-- Core safety envelope (the `SysAllowed` and `¬ Unspecified` clauses of `Tier2`) directly over
`LoadedFile`, `FileTrace`, and `FileRun`. -/
def CellsCoreSafety (claim : Claim) (exe : ByteArray) : Prop :=
  ∀ args, ArgsOk args → ∀ s₀, LoadedFile exe args s₀ →
    (∀ σ, FileTrace exe s₀ σ → ∀ e ∈ σ, claim.abi.sysAllowed e) ∧
    (∀ σ s, FileRun exe s₀ σ s → ¬ Unspecified (execImage exe) s)

/-- Arbitrary-size `Tier1` stdout and `exit 0` kernel agreement directly over `LoadedFile` and
`FileTrace` of `exe`. -/
def CellsFileTier1.{w} (claim : Claim) (acc : Src.KernelFront.Accepted) (D : Nat)
    (exe : ByteArray) : Prop :=
  ∀ args, ArgsOk args → ∀ s₀, LoadedFile exe args s₀ → ∀ σ, FileTrace exe s₀ σ →
    CellsTier1StdoutAt.{w} claim acc D args σ ∧ CellsTier1ExitAt.{w} claim acc D args σ

/-- Structural `.ix.cert` trailer invariants for a shipped counted-cells executable `shipped`
built from `v_input`. -/
def CellsTrailedFacts (claim : Claim) (v_input : X86.Exe.Input) (shipped : ByteArray) : Prop :=
  LayoutIs claim shipped ∧
  ∃ (coreSz : Nat) (certBytes : ByteArray) (ce : X86.Exe.Cells.Certified v_input),
    X86.Exe.Cert.extractTrailer shipped = .ok (coreSz, certBytes) ∧
    X86.Exe.Cells.writeChecked v_input = .ok ce ∧
    X86.Exe.Cert.checkTrailer ce.checked.bytes certBytes shipped = true ∧
    CoreElfHeaderOk ce.checked.bytes ∧
    coreOf shipped = some ce.checked.bytes ∧
    coreHashOf shipped = some (Ixon.Address.blake3Pure ce.checked.bytes) ∧
    execImage shipped = shipped.extract 0 (alignUp ce.checked.bytes.size certPageSize) ∧
    ExecAgree ce.checked.bytes (execImage shipped) ∧
    (Ixon.Address.blake3Pure ce.checked.bytes = claim.exeCore → claim.Binds shipped)

/-! ## Section 2: Core `LoadedFile`/`FileTrace` Soundness of `verifyCells{,Opt}ExeBytes` -/

private theorem cells_core_tier1_safety_of_outcomeBig {claim : Claim}
    {acc : Src.KernelFront.Accepted} {src : Src.Program} {checked : Src.Relevance.Checked}
    {ctors : List Lam.CtorInfo} {ty : Option (Rt.Sig × Rt.FoTy)}
    {inp : X86.Exe.Input} (ce : X86.Exe.Cells.Certified inp)
    (hok : GroundOk acc src (Lam.Erase.Input.ofProgram src checked)
      (treeViewOf ctors (fun _ => ty) 0) claim.target claim.abi)
    (harity : claim.abi.arity = inp.arity)
    (hcanon : ∀ ns : List Nat, ns.length = inp.arity → ReturnsCanon src ns)
    (hOut : ∀ args, ArgsOk args → ∀ s₀, Loaded ce.checked args s₀ →
      ∀ σ, Trace ce.checked.bytes s₀ σ →
        PlainExeOutcomeBig (SrcCellsEval src checked ctors ty) (fun _ => False)
          inp.arity inp.result (fileBase + ce.checked.plan.placement.dataOffset) args σ) :
    CellsCoreSafety claim ce.checked.bytes ∧
    CellsFileTier1.{u} claim acc (fileBase + ce.checked.plan.placement.dataOffset)
      ce.checked.bytes := by
  have himg : execImage ce.checked.bytes = ce.checked.bytes := execImage_checked ce.checked
  refine ⟨fun args hargs s₀ hload => ?_, fun args hargs s₀ hload σ hσ => ?_⟩
  · have hcoreLoad := LoadedFile.toLoaded ce.checked hload
    have hTr : ∀ τ, Trace ce.checked.bytes s₀ τ →
        PlainExeOutcomeBig (SrcCellsEval src checked ctors ty) (fun _ => False)
          inp.arity inp.result (fileBase + ce.checked.plan.placement.dataOffset) args τ :=
      hOut args hargs s₀ hcoreLoad
    refine ⟨fun σ hσ e he => ?_, fun σ s hr => ?_⟩
    · have hσ' : Trace ce.checked.bytes s₀ σ := by unfold FileTrace at hσ; rwa [himg] at hσ
      exact claim.abi.sysAllowed_of_sysAllowed (sysAllowed_of_outcomeBig (hTr σ hσ') e he)
    · have hr' : Run ce.checked.bytes s₀ σ s := by unfold FileRun at hr; rwa [himg] at hr
      rw [himg]
      exact not_unspecified_of_outcomeBig hTr hr'
  · have hcoreLoad := LoadedFile.toLoaded ce.checked hload
    have hσ' : Trace ce.checked.bytes s₀ σ := by unfold FileTrace at hσ; rwa [himg] at hσ
    have hout := hOut args hargs s₀ hcoreLoad σ hσ'
    exact ⟨cellsTier1Stdout_of_outcomeBig.{u} hok harity hcanon hout,
      cellsTier1Exit_of_outcomeBig.{u} hok harity hcanon hout⟩

/-- **Verified-core soundness for `verifyCellsExeBytes`** (arbitrary `NatLibEntriesOk`): delivers
`LayoutIs`, `CellsCoreSafety`, and `CellsFileTier1` directly on `exeBytes`. -/
theorem verifyCellsExeBytes_core_sound_of_entriesOk {V : Type u} [Ix.Kernel.SetTheory V]
    {k : Src.KernelFront.Kernel} {cfg : Recheck.Config} {P : Src.Program}
    {E : List Recheck.NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {certBytes exeBytes : ByteArray} {ll : Rt.Rc.Array.ListLayout} {v : CellsVerified}
    {ann : Src.Relevance.Ann} {claim : Claim}
    (h : verifyCellsExeBytes cfg P E nUser diags claim.layout certBytes exeBytes ll = .ok v)
    (M : Model V k.acc.env)
    (hroots : ∀ j ent, E[j]? = some ent →
      ∃ addr, v.art.src.roots[nUser + j]? = some (addr, ent.entry))
    (hground : groundNatEntries k v.art.src ann (E.map fun e => (e.op, e.entry, e.thm)) = .ok ())
    (hOk : NatLibEntriesOk v.art.src E)
    (hnotLib0 : ∀ root, v.art.fir.exports[0]? = some root →
      ∀ op ∈ Rt.NatCells.natPrims, v.art.slow.entry op ≠ some root)
    (hcov : ∀ ns, ns.length = v.input.arity → v.art.front.Covered v.cert (0, ns))
    (harity : claim.abi.arity = v.input.arity)
    (hcanon : ∀ ns : List Nat, ns.length = v.input.arity → ReturnsCanon v.art.src ns)
    (hrootOk : ∀ r : Recheck.Root, v.art.roots.head? = some r →
      GroundOk k.acc v.art.src (Lam.Erase.Input.ofProgram v.art.src v.art.checked)
        (treeViewOf v.art.anf.ctors (fun _ => r.ty) 0) claim.target claim.abi ∧
      ∀ ns : List Nat, ns.length = v.input.arity →
        ¬ SrcCellsGoesWrong v.art.src v.art.checked v.art.anf.ctors r.ty ns) :
    LayoutIs claim exeBytes ∧
    CellsCoreSafety claim exeBytes ∧
    ∃ ce : X86.Exe.Cells.Certified v.input,
      X86.Exe.Cells.writeChecked v.input = .ok ce ∧
      ce.checked.bytes = exeBytes ∧
      CellsFileTier1.{u} claim k.acc (fileBase + ce.checked.plan.placement.dataOffset)
        exeBytes := by
  obtain ⟨-, -, hrun, hinp, ce, hce, hbytes⟩ := verifyCellsExeBytes_parts h
  obtain ⟨r, hhead, -, -, -, hlay, -, -⟩ := cellsArtifact_exeInput_parts hinp
  obtain ⟨hok, hsafe⟩ := hrootOk r hhead
  have hOut : ∀ args, ArgsOk args → ∀ s₀, Loaded ce.checked args s₀ →
      ∀ σ, Trace ce.checked.bytes s₀ σ →
        PlainExeOutcomeBig (SrcCellsEval v.art.src v.art.checked v.art.anf.ctors r.ty)
          (fun _ => False) v.input.arity v.input.result
          (fileBase + ce.checked.plan.placement.dataOffset) args σ := by
    intro args hargs s₀ hload σ hσ
    obtain ⟨r', hhead', -, hout⟩ :=
      cells_endToEnd_showsBig_of_front_ground hrun hinp ce M hroots hground hOk
        hnotLib0 hcov hargs hload hσ
    have hrEq : r' = r := Option.some.inj (hhead'.symm.trans hhead)
    subst hrEq
    exact plainExeOutcomeBig_noWrong hout hsafe
  obtain ⟨hsaf, ht1⟩ := cells_core_tier1_safety_of_outcomeBig.{u} ce hok harity hcanon hOut
  have hLay : LayoutIs claim ce.checked.bytes := layoutIs_cells_checked hlay ce
  rw [hbytes] at hLay hsaf ht1
  exact ⟨hLay, hsaf, ce, hce, hbytes, ht1⟩

/-- **Verified-core soundness for `verifyCellsOptExeBytes`** (arbitrary `NatLibEntriesOk`):
delivers `LayoutIs`, `CellsCoreSafety`, and `CellsFileTier1` directly on `exeBytes`. -/
theorem verifyCellsOptExeBytes_core_sound_of_entriesOk {V : Type u} [Ix.Kernel.SetTheory V]
    {k : Src.KernelFront.Kernel} {cfg : Recheck.Config} {P : Src.Program}
    {E : List Recheck.NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {certBytes exeBytes : ByteArray} {ll : Rt.Rc.Array.ListLayout} {v : CellsOptVerified}
    {ann : Src.Relevance.Ann} {claim : Claim}
    (h : verifyCellsOptExeBytes cfg P E nUser diags claim.layout certBytes exeBytes ll = .ok v)
    (M : Model V k.acc.env)
    (hroots : ∀ j ent, E[j]? = some ent →
      ∃ addr, v.art.src.roots[nUser + j]? = some (addr, ent.entry))
    (hground : groundNatEntries k v.art.src ann (E.map fun e => (e.op, e.entry, e.thm)) = .ok ())
    (hOk : NatLibEntriesOk v.art.src E)
    (hnotLib0 : ∀ root, v.art.fir.exports[0]? = some root →
      ∀ op ∈ Rt.NatCells.natPrims, v.art.slow.entry op ≠ some root)
    (hcov : ∀ ns, ns.length = v.input.arity → v.art.front.Covered v.cert.cells (0, ns))
    (harity : claim.abi.arity = v.input.arity)
    (hcanon : ∀ ns : List Nat, ns.length = v.input.arity → ReturnsCanon v.art.src ns)
    (hrootOk : ∀ r : Recheck.Root, v.art.roots.head? = some r →
      GroundOk k.acc v.art.src (Lam.Erase.Input.ofProgram v.art.src v.art.checked)
        (treeViewOf v.art.anf.ctors (fun _ => r.ty) 0) claim.target claim.abi ∧
      ∀ ns : List Nat, ns.length = v.input.arity →
        ¬ SrcCellsGoesWrong v.art.src v.art.checked v.art.anf.ctors r.ty ns) :
    LayoutIs claim exeBytes ∧
    CellsCoreSafety claim exeBytes ∧
    ∃ ce : X86.Exe.Cells.Certified v.input,
      X86.Exe.Cells.writeChecked v.input = .ok ce ∧
      ce.checked.bytes = exeBytes ∧
      CellsFileTier1.{u} claim k.acc (fileBase + ce.checked.plan.placement.dataOffset)
        exeBytes := by
  obtain ⟨-, -, hrun, hinp, ce, hce, hbytes⟩ := verifyCellsOptExeBytes_parts h
  obtain ⟨r, hhead, -, -, -, hlay, -, -⟩ := cellsArtifact_exeInput_parts hinp
  obtain ⟨hok, hsafe⟩ := hrootOk r hhead
  have hOut : ∀ args, ArgsOk args → ∀ s₀, Loaded ce.checked args s₀ →
      ∀ σ, Trace ce.checked.bytes s₀ σ →
        PlainExeOutcomeBig (SrcCellsEval v.art.src v.art.checked v.art.anf.ctors r.ty)
          (fun _ => False) v.input.arity v.input.result
          (fileBase + ce.checked.plan.placement.dataOffset) args σ := by
    intro args hargs s₀ hload σ hσ
    obtain ⟨r', hhead', -, hout⟩ :=
      cells_opt_endToEnd_showsBig_of_front_ground hrun hinp ce M hroots hground hOk
        hnotLib0 hcov hargs hload hσ
    have hrEq : r' = r := Option.some.inj (hhead'.symm.trans hhead)
    subst hrEq
    exact plainExeOutcomeBig_noWrong hout hsafe
  obtain ⟨hsaf, ht1⟩ := cells_core_tier1_safety_of_outcomeBig.{u} ce hok harity hcanon hOut
  have hLay : LayoutIs claim ce.checked.bytes := layoutIs_cells_checked hlay ce
  rw [hbytes] at hLay hsaf ht1
  exact ⟨hLay, hsaf, ce, hce, hbytes, ht1⟩

/-- Verified-core soundness for `verifyCellsExeBytes` under scalar `SrcShape.certOk`. -/
theorem verifyCellsExeBytes_core_sound_of_shape {V : Type u} [Ix.Kernel.SetTheory V]
    {k : Src.KernelFront.Kernel} {cfg : Recheck.Config} {P : Src.Program}
    {E : List Recheck.NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {certBytes exeBytes : ByteArray} {ll : Rt.Rc.Array.ListLayout} {v : CellsVerified}
    {ann : Src.Relevance.Ann} {sc : SrcShape.Cert} {claim : Claim}
    (h : verifyCellsExeBytes cfg P E nUser diags claim.layout certBytes exeBytes ll = .ok v)
    (M : Model V k.acc.env)
    (hroots : ∀ j ent, E[j]? = some ent →
      ∃ addr, v.art.src.roots[nUser + j]? = some (addr, ent.entry))
    (hground : groundNatEntries k v.art.src ann (E.map fun e => (e.op, e.entry, e.thm)) = .ok ())
    (hc : SrcShape.certOk v.art.src sc = true) (hbool : boolEnumOkB v.art.src sc = true)
    (harityE : entriesDeclaredArityB v.art.src E = true)
    (hshape : ∀ ent ∈ E, ent.op ∈ Rt.NatCells.natPrims →
      ∃ res, natEntryResTy v.art.src ent.op = some res ∧
        shapeRootB v.art.src sc ent.entry ent.op.arity res = true)
    (hnotLib0 : ∀ root, v.art.fir.exports[0]? = some root →
      ∀ op ∈ Rt.NatCells.natPrims, v.art.slow.entry op ≠ some root)
    (hcov : ∀ ns, ns.length = v.input.arity → v.art.front.Covered v.cert (0, ns))
    (harity : claim.abi.arity = v.input.arity)
    (hcanon : ∀ ns : List Nat, ns.length = v.input.arity → ReturnsCanon v.art.src ns)
    (hrootOk : ∀ r : Recheck.Root, v.art.roots.head? = some r →
      GroundOk k.acc v.art.src (Lam.Erase.Input.ofProgram v.art.src v.art.checked)
        (treeViewOf v.art.anf.ctors (fun _ => r.ty) 0) claim.target claim.abi ∧
      ∀ ns : List Nat, ns.length = v.input.arity →
        ¬ SrcCellsGoesWrong v.art.src v.art.checked v.art.anf.ctors r.ty ns) :
    LayoutIs claim exeBytes ∧
    CellsCoreSafety claim exeBytes ∧
    ∃ ce : X86.Exe.Cells.Certified v.input,
      X86.Exe.Cells.writeChecked v.input = .ok ce ∧
      ce.checked.bytes = exeBytes ∧
      CellsFileTier1.{u} claim k.acc (fileBase + ce.checked.plan.placement.dataOffset)
        exeBytes :=
  verifyCellsExeBytes_core_sound_of_entriesOk h M hroots hground
    (natLibEntriesOk_of_shape hc hbool harityE hshape) hnotLib0 hcov harity hcanon hrootOk

/-- Verified-core soundness for `verifyCellsOptExeBytes` under scalar `SrcShape.certOk`. -/
theorem verifyCellsOptExeBytes_core_sound_of_shape {V : Type u} [Ix.Kernel.SetTheory V]
    {k : Src.KernelFront.Kernel} {cfg : Recheck.Config} {P : Src.Program}
    {E : List Recheck.NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {certBytes exeBytes : ByteArray} {ll : Rt.Rc.Array.ListLayout} {v : CellsOptVerified}
    {ann : Src.Relevance.Ann} {sc : SrcShape.Cert} {claim : Claim}
    (h : verifyCellsOptExeBytes cfg P E nUser diags claim.layout certBytes exeBytes ll = .ok v)
    (M : Model V k.acc.env)
    (hroots : ∀ j ent, E[j]? = some ent →
      ∃ addr, v.art.src.roots[nUser + j]? = some (addr, ent.entry))
    (hground : groundNatEntries k v.art.src ann (E.map fun e => (e.op, e.entry, e.thm)) = .ok ())
    (hc : SrcShape.certOk v.art.src sc = true) (hbool : boolEnumOkB v.art.src sc = true)
    (harityE : entriesDeclaredArityB v.art.src E = true)
    (hshape : ∀ ent ∈ E, ent.op ∈ Rt.NatCells.natPrims →
      ∃ res, natEntryResTy v.art.src ent.op = some res ∧
        shapeRootB v.art.src sc ent.entry ent.op.arity res = true)
    (hnotLib0 : ∀ root, v.art.fir.exports[0]? = some root →
      ∀ op ∈ Rt.NatCells.natPrims, v.art.slow.entry op ≠ some root)
    (hcov : ∀ ns, ns.length = v.input.arity → v.art.front.Covered v.cert.cells (0, ns))
    (harity : claim.abi.arity = v.input.arity)
    (hcanon : ∀ ns : List Nat, ns.length = v.input.arity → ReturnsCanon v.art.src ns)
    (hrootOk : ∀ r : Recheck.Root, v.art.roots.head? = some r →
      GroundOk k.acc v.art.src (Lam.Erase.Input.ofProgram v.art.src v.art.checked)
        (treeViewOf v.art.anf.ctors (fun _ => r.ty) 0) claim.target claim.abi ∧
      ∀ ns : List Nat, ns.length = v.input.arity →
        ¬ SrcCellsGoesWrong v.art.src v.art.checked v.art.anf.ctors r.ty ns) :
    LayoutIs claim exeBytes ∧
    CellsCoreSafety claim exeBytes ∧
    ∃ ce : X86.Exe.Cells.Certified v.input,
      X86.Exe.Cells.writeChecked v.input = .ok ce ∧
      ce.checked.bytes = exeBytes ∧
      CellsFileTier1.{u} claim k.acc (fileBase + ce.checked.plan.placement.dataOffset)
        exeBytes :=
  verifyCellsOptExeBytes_core_sound_of_entriesOk h M hroots hground
    (natLibEntriesOk_of_shape hc hbool harityE hshape) hnotLib0 hcov harity hcanon hrootOk

/-- Verified-core soundness for `verifyCellsOptExeBytes` under `SrcShape.certOkT` + per-entry
`noTrap`. -/
theorem verifyCellsOptExeBytes_core_sound_of_shapeT {V : Type u} [Ix.Kernel.SetTheory V]
    {k : Src.KernelFront.Kernel} {cfg : Recheck.Config} {P : Src.Program}
    {E : List Recheck.NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {certBytes exeBytes : ByteArray} {ll : Rt.Rc.Array.ListLayout} {v : CellsOptVerified}
    {ann : Src.Relevance.Ann} {sc : SrcShape.Cert} {claim : Claim}
    (h : verifyCellsOptExeBytes cfg P E nUser diags claim.layout certBytes exeBytes ll = .ok v)
    (M : Model V k.acc.env)
    (hroots : ∀ j ent, E[j]? = some ent →
      ∃ addr, v.art.src.roots[nUser + j]? = some (addr, ent.entry))
    (hground : groundNatEntries k v.art.src ann (E.map fun e => (e.op, e.entry, e.thm)) = .ok ())
    (hc : SrcShape.certOkT v.art.src sc = true) (hbool : boolEnumOkB v.art.src sc = true)
    (harityE : entriesDeclaredArityB v.art.src E = true)
    (hshape : ∀ ent ∈ E, ent.op ∈ Rt.NatCells.natPrims →
      ∃ res, natEntryResTy v.art.src ent.op = some res ∧
        shapeRootB v.art.src sc ent.entry ent.op.arity res = true)
    (hnoTrap : ∀ ent ∈ E, ent.op ∈ Rt.NatCells.natPrims →
      ∀ ns : List Nat, ns.length = ent.op.arity →
        ∀ fuel, IxCC.Src.run v.art.src fuel ent.entry (ns.map Src.Value.lit) ≠ .trap)
    (hnotLib0 : ∀ root, v.art.fir.exports[0]? = some root →
      ∀ op ∈ Rt.NatCells.natPrims, v.art.slow.entry op ≠ some root)
    (hcov : ∀ ns, ns.length = v.input.arity → v.art.front.Covered v.cert.cells (0, ns))
    (harity : claim.abi.arity = v.input.arity)
    (hcanon : ∀ ns : List Nat, ns.length = v.input.arity → ReturnsCanon v.art.src ns)
    (hrootOk : ∀ r : Recheck.Root, v.art.roots.head? = some r →
      GroundOk k.acc v.art.src (Lam.Erase.Input.ofProgram v.art.src v.art.checked)
        (treeViewOf v.art.anf.ctors (fun _ => r.ty) 0) claim.target claim.abi ∧
      ∀ ns : List Nat, ns.length = v.input.arity →
        ¬ SrcCellsGoesWrong v.art.src v.art.checked v.art.anf.ctors r.ty ns) :
    LayoutIs claim exeBytes ∧
    CellsCoreSafety claim exeBytes ∧
    ∃ ce : X86.Exe.Cells.Certified v.input,
      X86.Exe.Cells.writeChecked v.input = .ok ce ∧
      ce.checked.bytes = exeBytes ∧
      CellsFileTier1.{u} claim k.acc (fileBase + ce.checked.plan.placement.dataOffset)
        exeBytes :=
  verifyCellsOptExeBytes_core_sound_of_entriesOk h M hroots hground
    (natLibEntriesOk_of_shapeT hc hbool harityE hshape hnoTrap) hnotLib0 hcov harity hcanon hrootOk

/-! ## Section 3: `.ix.cert` Trailered-Image Soundness (`verifyCells{,Opt}TrailedExeBytes`) -/

private theorem cellsTrailedFacts_of_parts {claim : Claim} {inp : X86.Exe.Input}
    {coreSz : Nat} {certBytes shipped : ByteArray} (ce : X86.Exe.Cells.Certified inp)
    (hlay : inp.layout = claim.layout)
    (hext : X86.Exe.Cert.extractTrailer shipped = .ok (coreSz, certBytes))
    (hce : X86.Exe.Cells.writeChecked inp = .ok ce)
    (hchk : checkTrailer ce.checked.bytes certBytes shipped = true) :
    CellsTrailedFacts claim inp shipped := by
  have hcoreOk : CoreElfHeaderOk ce.checked.bytes := coreElfHeaderOk_of_checked ce.checked
  have himg := execImage_trailer ce.checked hchk
  have hag : ExecAgree ce.checked.bytes (execImage shipped) := by
    rw [himg]; exact execAgree_trailer hchk
  exact ⟨layoutIs_cells_trailer hlay ce hchk, coreSz, certBytes, ce, hext, hce, hchk, hcoreOk,
    coreOf_of_checkTrailer ce.checked hchk,
    coreHashOf_of_checkTrailer hcoreOk hchk,
    himg, hag, fun hhash => binds_of_checkTrailer ce.checked hchk hhash⟩

/-- **Trailered-image soundness for `verifyCellsTrailedExeBytes`** (arbitrary `NatLibEntriesOk`):
delivers full `CellsTrailedFacts` on `shipped` together with `LayoutIs`, `CellsCoreSafety`, and
`CellsFileTier1` on the extracted checked core. -/
theorem verifyCellsTrailedExeBytes_sound_of_entriesOk {V : Type u} [Ix.Kernel.SetTheory V]
    {k : Src.KernelFront.Kernel} {cfg : Recheck.Config} {P : Src.Program}
    {E : List Recheck.NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {shipped : ByteArray} {ll : Rt.Rc.Array.ListLayout} {v : CellsVerified}
    {ann : Src.Relevance.Ann} {claim : Claim}
    (h : verifyCellsTrailedExeBytes cfg P E nUser diags claim.layout shipped ll = .ok v)
    (M : Model V k.acc.env)
    (hroots : ∀ j ent, E[j]? = some ent →
      ∃ addr, v.art.src.roots[nUser + j]? = some (addr, ent.entry))
    (hground : groundNatEntries k v.art.src ann (E.map fun e => (e.op, e.entry, e.thm)) = .ok ())
    (hOk : NatLibEntriesOk v.art.src E)
    (hnotLib0 : ∀ root, v.art.fir.exports[0]? = some root →
      ∀ op ∈ Rt.NatCells.natPrims, v.art.slow.entry op ≠ some root)
    (hcov : ∀ ns, ns.length = v.input.arity → v.art.front.Covered v.cert (0, ns))
    (harity : claim.abi.arity = v.input.arity)
    (hcanon : ∀ ns : List Nat, ns.length = v.input.arity → ReturnsCanon v.art.src ns)
    (hrootOk : ∀ r : Recheck.Root, v.art.roots.head? = some r →
      GroundOk k.acc v.art.src (Lam.Erase.Input.ofProgram v.art.src v.art.checked)
        (treeViewOf v.art.anf.ctors (fun _ => r.ty) 0) claim.target claim.abi ∧
      ∀ ns : List Nat, ns.length = v.input.arity →
        ¬ SrcCellsGoesWrong v.art.src v.art.checked v.art.anf.ctors r.ty ns) :
    CellsTrailedFacts claim v.input shipped ∧
    ∃ ce : X86.Exe.Cells.Certified v.input,
      X86.Exe.Cells.writeChecked v.input = .ok ce ∧
      coreOf shipped = some ce.checked.bytes ∧
      LayoutIs claim ce.checked.bytes ∧
      CellsCoreSafety claim ce.checked.bytes ∧
      CellsFileTier1.{u} claim k.acc (fileBase + ce.checked.plan.placement.dataOffset)
        ce.checked.bytes := by
  obtain ⟨coreSz, certBytes, hext, -, -, hrun, hinp, ce, hce, hchk⟩ :=
    verifyCellsTrailedExeBytes_parts h
  obtain ⟨r, hhead, -, -, -, hlay, -, -⟩ := cellsArtifact_exeInput_parts hinp
  obtain ⟨hok, hsafe⟩ := hrootOk r hhead
  have hOut : ∀ args, ArgsOk args → ∀ s₀, Loaded ce.checked args s₀ →
      ∀ σ, Trace ce.checked.bytes s₀ σ →
        PlainExeOutcomeBig (SrcCellsEval v.art.src v.art.checked v.art.anf.ctors r.ty)
          (fun _ => False) v.input.arity v.input.result
          (fileBase + ce.checked.plan.placement.dataOffset) args σ := by
    intro args hargs s₀ hload σ hσ
    obtain ⟨r', hhead', -, hout⟩ :=
      cells_endToEnd_showsBig_of_front_ground hrun hinp ce M hroots hground hOk
        hnotLib0 hcov hargs hload hσ
    have hrEq : r' = r := Option.some.inj (hhead'.symm.trans hhead)
    subst hrEq
    exact plainExeOutcomeBig_noWrong hout hsafe
  obtain ⟨hsaf, ht1⟩ := cells_core_tier1_safety_of_outcomeBig.{u} ce hok harity hcanon hOut
  exact ⟨cellsTrailedFacts_of_parts ce hlay hext hce hchk, ce, hce,
    coreOf_of_checkTrailer ce.checked hchk, layoutIs_cells_checked hlay ce, hsaf, ht1⟩

/-- **Trailered-image soundness for `verifyCellsOptTrailedExeBytes`** (arbitrary
`NatLibEntriesOk`): delivers full `CellsTrailedFacts` on `shipped` together with `LayoutIs`,
`CellsCoreSafety`, and `CellsFileTier1` on the extracted checked core. -/
theorem verifyCellsOptTrailedExeBytes_sound_of_entriesOk {V : Type u} [Ix.Kernel.SetTheory V]
    {k : Src.KernelFront.Kernel} {cfg : Recheck.Config} {P : Src.Program}
    {E : List Recheck.NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {shipped : ByteArray} {ll : Rt.Rc.Array.ListLayout} {v : CellsOptVerified}
    {ann : Src.Relevance.Ann} {claim : Claim}
    (h : verifyCellsOptTrailedExeBytes cfg P E nUser diags claim.layout shipped ll = .ok v)
    (M : Model V k.acc.env)
    (hroots : ∀ j ent, E[j]? = some ent →
      ∃ addr, v.art.src.roots[nUser + j]? = some (addr, ent.entry))
    (hground : groundNatEntries k v.art.src ann (E.map fun e => (e.op, e.entry, e.thm)) = .ok ())
    (hOk : NatLibEntriesOk v.art.src E)
    (hnotLib0 : ∀ root, v.art.fir.exports[0]? = some root →
      ∀ op ∈ Rt.NatCells.natPrims, v.art.slow.entry op ≠ some root)
    (hcov : ∀ ns, ns.length = v.input.arity → v.art.front.Covered v.cert.cells (0, ns))
    (harity : claim.abi.arity = v.input.arity)
    (hcanon : ∀ ns : List Nat, ns.length = v.input.arity → ReturnsCanon v.art.src ns)
    (hrootOk : ∀ r : Recheck.Root, v.art.roots.head? = some r →
      GroundOk k.acc v.art.src (Lam.Erase.Input.ofProgram v.art.src v.art.checked)
        (treeViewOf v.art.anf.ctors (fun _ => r.ty) 0) claim.target claim.abi ∧
      ∀ ns : List Nat, ns.length = v.input.arity →
        ¬ SrcCellsGoesWrong v.art.src v.art.checked v.art.anf.ctors r.ty ns) :
    CellsTrailedFacts claim v.input shipped ∧
    ∃ ce : X86.Exe.Cells.Certified v.input,
      X86.Exe.Cells.writeChecked v.input = .ok ce ∧
      coreOf shipped = some ce.checked.bytes ∧
      LayoutIs claim ce.checked.bytes ∧
      CellsCoreSafety claim ce.checked.bytes ∧
      CellsFileTier1.{u} claim k.acc (fileBase + ce.checked.plan.placement.dataOffset)
        ce.checked.bytes := by
  obtain ⟨coreSz, certBytes, hext, -, -, hrun, hinp, ce, hce, hchk⟩ :=
    verifyCellsOptTrailedExeBytes_parts h
  obtain ⟨r, hhead, -, -, -, hlay, -, -⟩ := cellsArtifact_exeInput_parts hinp
  obtain ⟨hok, hsafe⟩ := hrootOk r hhead
  have hOut : ∀ args, ArgsOk args → ∀ s₀, Loaded ce.checked args s₀ →
      ∀ σ, Trace ce.checked.bytes s₀ σ →
        PlainExeOutcomeBig (SrcCellsEval v.art.src v.art.checked v.art.anf.ctors r.ty)
          (fun _ => False) v.input.arity v.input.result
          (fileBase + ce.checked.plan.placement.dataOffset) args σ := by
    intro args hargs s₀ hload σ hσ
    obtain ⟨r', hhead', -, hout⟩ :=
      cells_opt_endToEnd_showsBig_of_front_ground hrun hinp ce M hroots hground hOk
        hnotLib0 hcov hargs hload hσ
    have hrEq : r' = r := Option.some.inj (hhead'.symm.trans hhead)
    subst hrEq
    exact plainExeOutcomeBig_noWrong hout hsafe
  obtain ⟨hsaf, ht1⟩ := cells_core_tier1_safety_of_outcomeBig.{u} ce hok harity hcanon hOut
  exact ⟨cellsTrailedFacts_of_parts ce hlay hext hce hchk, ce, hce,
    coreOf_of_checkTrailer ce.checked hchk, layoutIs_cells_checked hlay ce, hsaf, ht1⟩

/-- Trailered-image soundness for `verifyCellsOptTrailedExeBytes` under scalar `SrcShape.certOk`. -/
theorem verifyCellsOptTrailedExeBytes_sound_of_shape {V : Type u} [Ix.Kernel.SetTheory V]
    {k : Src.KernelFront.Kernel} {cfg : Recheck.Config} {P : Src.Program}
    {E : List Recheck.NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {shipped : ByteArray} {ll : Rt.Rc.Array.ListLayout} {v : CellsOptVerified}
    {ann : Src.Relevance.Ann} {sc : SrcShape.Cert} {claim : Claim}
    (h : verifyCellsOptTrailedExeBytes cfg P E nUser diags claim.layout shipped ll = .ok v)
    (M : Model V k.acc.env)
    (hroots : ∀ j ent, E[j]? = some ent →
      ∃ addr, v.art.src.roots[nUser + j]? = some (addr, ent.entry))
    (hground : groundNatEntries k v.art.src ann (E.map fun e => (e.op, e.entry, e.thm)) = .ok ())
    (hc : SrcShape.certOk v.art.src sc = true) (hbool : boolEnumOkB v.art.src sc = true)
    (harityE : entriesDeclaredArityB v.art.src E = true)
    (hshape : ∀ ent ∈ E, ent.op ∈ Rt.NatCells.natPrims →
      ∃ res, natEntryResTy v.art.src ent.op = some res ∧
        shapeRootB v.art.src sc ent.entry ent.op.arity res = true)
    (hnotLib0 : ∀ root, v.art.fir.exports[0]? = some root →
      ∀ op ∈ Rt.NatCells.natPrims, v.art.slow.entry op ≠ some root)
    (hcov : ∀ ns, ns.length = v.input.arity → v.art.front.Covered v.cert.cells (0, ns))
    (harity : claim.abi.arity = v.input.arity)
    (hcanon : ∀ ns : List Nat, ns.length = v.input.arity → ReturnsCanon v.art.src ns)
    (hrootOk : ∀ r : Recheck.Root, v.art.roots.head? = some r →
      GroundOk k.acc v.art.src (Lam.Erase.Input.ofProgram v.art.src v.art.checked)
        (treeViewOf v.art.anf.ctors (fun _ => r.ty) 0) claim.target claim.abi ∧
      ∀ ns : List Nat, ns.length = v.input.arity →
        ¬ SrcCellsGoesWrong v.art.src v.art.checked v.art.anf.ctors r.ty ns) :
    CellsTrailedFacts claim v.input shipped ∧
    ∃ ce : X86.Exe.Cells.Certified v.input,
      X86.Exe.Cells.writeChecked v.input = .ok ce ∧
      coreOf shipped = some ce.checked.bytes ∧
      LayoutIs claim ce.checked.bytes ∧
      CellsCoreSafety claim ce.checked.bytes ∧
      CellsFileTier1.{u} claim k.acc (fileBase + ce.checked.plan.placement.dataOffset)
        ce.checked.bytes :=
  verifyCellsOptTrailedExeBytes_sound_of_entriesOk h M hroots hground
    (natLibEntriesOk_of_shape hc hbool harityE hshape) hnotLib0 hcov harity hcanon hrootOk

/-- Trailered-image soundness for `verifyCellsOptTrailedExeBytes` under `SrcShape.certOkT` +
per-entry `noTrap`. -/
theorem verifyCellsOptTrailedExeBytes_sound_of_shapeT {V : Type u} [Ix.Kernel.SetTheory V]
    {k : Src.KernelFront.Kernel} {cfg : Recheck.Config} {P : Src.Program}
    {E : List Recheck.NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {shipped : ByteArray} {ll : Rt.Rc.Array.ListLayout} {v : CellsOptVerified}
    {ann : Src.Relevance.Ann} {sc : SrcShape.Cert} {claim : Claim}
    (h : verifyCellsOptTrailedExeBytes cfg P E nUser diags claim.layout shipped ll = .ok v)
    (M : Model V k.acc.env)
    (hroots : ∀ j ent, E[j]? = some ent →
      ∃ addr, v.art.src.roots[nUser + j]? = some (addr, ent.entry))
    (hground : groundNatEntries k v.art.src ann (E.map fun e => (e.op, e.entry, e.thm)) = .ok ())
    (hc : SrcShape.certOkT v.art.src sc = true) (hbool : boolEnumOkB v.art.src sc = true)
    (harityE : entriesDeclaredArityB v.art.src E = true)
    (hshape : ∀ ent ∈ E, ent.op ∈ Rt.NatCells.natPrims →
      ∃ res, natEntryResTy v.art.src ent.op = some res ∧
        shapeRootB v.art.src sc ent.entry ent.op.arity res = true)
    (hnoTrap : ∀ ent ∈ E, ent.op ∈ Rt.NatCells.natPrims →
      ∀ ns : List Nat, ns.length = ent.op.arity →
        ∀ fuel, IxCC.Src.run v.art.src fuel ent.entry (ns.map Src.Value.lit) ≠ .trap)
    (hnotLib0 : ∀ root, v.art.fir.exports[0]? = some root →
      ∀ op ∈ Rt.NatCells.natPrims, v.art.slow.entry op ≠ some root)
    (hcov : ∀ ns, ns.length = v.input.arity → v.art.front.Covered v.cert.cells (0, ns))
    (harity : claim.abi.arity = v.input.arity)
    (hcanon : ∀ ns : List Nat, ns.length = v.input.arity → ReturnsCanon v.art.src ns)
    (hrootOk : ∀ r : Recheck.Root, v.art.roots.head? = some r →
      GroundOk k.acc v.art.src (Lam.Erase.Input.ofProgram v.art.src v.art.checked)
        (treeViewOf v.art.anf.ctors (fun _ => r.ty) 0) claim.target claim.abi ∧
      ∀ ns : List Nat, ns.length = v.input.arity →
        ¬ SrcCellsGoesWrong v.art.src v.art.checked v.art.anf.ctors r.ty ns) :
    CellsTrailedFacts claim v.input shipped ∧
    ∃ ce : X86.Exe.Cells.Certified v.input,
      X86.Exe.Cells.writeChecked v.input = .ok ce ∧
      coreOf shipped = some ce.checked.bytes ∧
      LayoutIs claim ce.checked.bytes ∧
      CellsCoreSafety claim ce.checked.bytes ∧
      CellsFileTier1.{u} claim k.acc (fileBase + ce.checked.plan.placement.dataOffset)
        ce.checked.bytes :=
  verifyCellsOptTrailedExeBytes_sound_of_entriesOk h M hroots hground
    (natLibEntriesOk_of_shapeT hc hbool harityE hshape hnoTrap) hnotLib0 hcov harity hcanon hrootOk

/-! ## Section 4: Parametric Shipped-File `FileTrace` & Full `Tier2` Combinators -/

/-- Lift any `ExecAgree` + `HeaderEquiv` cells-shell `PlainExeOutcomeBig` transfer directly to
`CellsFileTier1` and `CellsCoreSafety` on the shipped `.ix.cert` trailered file `shipped`. -/
theorem cells_shipped_tier1_of_trailer_transfer {claim : Claim}
    {acc : Src.KernelFront.Accepted} {src : Src.Program} {checked : Src.Relevance.Checked}
    {ctors : List Lam.CtorInfo} {ty : Option (Rt.Sig × Rt.FoTy)}
    {inp : X86.Exe.Input} (ce : X86.Exe.Cells.Certified inp)
    {payload shipped : ByteArray}
    (hchk : checkTrailer ce.checked.bytes payload shipped = true)
    (hok : GroundOk acc src (Lam.Erase.Input.ofProgram src checked)
      (treeViewOf ctors (fun _ => ty) 0) claim.target claim.abi)
    (harity : claim.abi.arity = inp.arity)
    (hcanon : ∀ ns : List Nat, ns.length = inp.arity → ReturnsCanon src ns)
    (hTransfer : ∀ {img : ByteArray}, ExecAgree ce.checked.bytes img →
      ∀ {args : List (List Nat)}, ArgsOk args →
      ∀ {s_core s_img : ByteEval.State},
        Loaded ce.checked args s_core →
        ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
          (fun a => OutsideSegments (X86.Exe.Cells.frame inp).segments a ∧
            CanonicalUser a ∧ ¬ HeaderAddr a) →
        HeaderEquiv s_core s_img →
        ∀ {σ : List Sys}, Trace img s_img σ →
          PlainExeOutcomeBig (SrcCellsEval src checked ctors ty) (fun _ => False)
            inp.arity inp.result (fileBase + ce.checked.plan.placement.dataOffset) args σ) :
    CellsFileTier1.{u} claim acc (fileBase + ce.checked.plan.placement.dataOffset) shipped ∧
    CellsCoreSafety claim shipped := by
  have himg := execImage_trailer ce.checked hchk
  have hag : ExecAgree ce.checked.bytes (execImage shipped) := by
    rw [himg]; exact execAgree_trailer hchk
  refine ⟨fun args hargs s₀ hload σ hσ => ?_, fun args hargs s₀ hload => ?_⟩
  · obtain ⟨hcoreLoad, hargCore, heq⟩ := loadedFile_trailer_to_core ce.checked hchk hload
    have hout := hTransfer hag hargs hcoreLoad hargCore heq hσ
    exact ⟨cellsTier1Stdout_of_outcomeBig.{u} hok harity hcanon hout,
      cellsTier1Exit_of_outcomeBig.{u} hok harity hcanon hout⟩
  · obtain ⟨hcoreLoad, hargCore, heq⟩ := loadedFile_trailer_to_core ce.checked hchk hload
    have hTr : ∀ τ, Trace (execImage shipped) s₀ τ →
        PlainExeOutcomeBig (SrcCellsEval src checked ctors ty) (fun _ => False)
          inp.arity inp.result (fileBase + ce.checked.plan.placement.dataOffset) args τ :=
      fun τ hτ => hTransfer hag hargs hcoreLoad hargCore heq hτ
    refine ⟨fun σ hσ e he => ?_, fun σ s hr => ?_⟩
    · exact claim.abi.sysAllowed_of_sysAllowed (sysAllowed_of_outcomeBig (hTr σ hσ) e he)
    · exact not_unspecified_of_outcomeBig hTr hr

/-- `cells_shipped_tier1_of_trailer_transfer` over the `GroundOkS` interface (covers both scalar
`GroundOk` and array `GroundOkRAL`). -/
theorem cells_shipped_tier1_of_trailer_transferS {claim : Claim} {acc : Src.KernelFront.Accepted}
    {src : Src.Program} {checked : Src.Relevance.Checked} {ctors : List Lam.CtorInfo}
    {ty : Option (Rt.Sig × Rt.FoTy)} {inp : X86.Exe.Input}
    (ce : X86.Exe.Cells.Certified inp) {payload shipped : ByteArray}
    (hchk : checkTrailer ce.checked.bytes payload shipped = true)
    (hok : GroundOkS.{u} acc src (Lam.Erase.Input.ofProgram src checked)
      (treeViewOf ctors (fun _ => ty) 0) claim.target claim.abi)
    (harity : claim.abi.arity = inp.arity)
    (hcanon : ∀ ns : List Nat, ns.length = inp.arity → ReturnsCanon src ns)
    (hTransfer : ∀ {img : ByteArray}, ExecAgree ce.checked.bytes img →
      ∀ {args : List (List Nat)}, ArgsOk args →
      ∀ {s_core s_img : ByteEval.State},
        Loaded ce.checked args s_core →
        ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
          (fun a => OutsideSegments (X86.Exe.Cells.frame inp).segments a ∧
            CanonicalUser a ∧ ¬ HeaderAddr a) →
        HeaderEquiv s_core s_img →
        ∀ {σ : List Sys}, Trace img s_img σ →
          PlainExeOutcomeBig (SrcCellsEval src checked ctors ty) (fun _ => False)
            inp.arity inp.result (fileBase + ce.checked.plan.placement.dataOffset) args σ) :
    CellsFileTier1.{u} claim acc (fileBase + ce.checked.plan.placement.dataOffset) shipped ∧
    CellsCoreSafety claim shipped := by
  have himg := execImage_trailer ce.checked hchk
  have hag : ExecAgree ce.checked.bytes (execImage shipped) := by
    rw [himg]; exact execAgree_trailer hchk
  refine ⟨fun args hargs s₀ hload σ hσ => ?_, fun args hargs s₀ hload => ?_⟩
  · obtain ⟨hcoreLoad, hargCore, heq⟩ := loadedFile_trailer_to_core ce.checked hchk hload
    have hout := hTransfer hag hargs hcoreLoad hargCore heq hσ
    exact ⟨cellsTier1Stdout_of_outcomeBigS.{u} hok harity hcanon hout,
      cellsTier1Exit_of_outcomeBigS.{u} hok harity hcanon hout⟩
  · obtain ⟨hcoreLoad, hargCore, heq⟩ := loadedFile_trailer_to_core ce.checked hchk hload
    have hTr : ∀ τ, Trace (execImage shipped) s₀ τ →
        PlainExeOutcomeBig (SrcCellsEval src checked ctors ty) (fun _ => False)
          inp.arity inp.result (fileBase + ce.checked.plan.placement.dataOffset) args τ :=
      fun τ hτ => hTransfer hag hargs hcoreLoad hargCore heq hτ
    refine ⟨fun σ hσ e he => ?_, fun σ s hr => ?_⟩
    · exact claim.abi.sysAllowed_of_sysAllowed (sysAllowed_of_outcomeBig (hTr σ hσ) e he)
    · exact not_unspecified_of_outcomeBig hTr hr

/-- Lift an `ExecAgree` + `HeaderEquiv` cells-shell `PlainExeOutcomeBig` transfer together with
`OutsideSegments` byte preservation directly to full `Tier2 claim shipped` (`SysAllowed ∧
¬ Unspecified ∧ Kept`) on the shipped `.ix.cert` trailered file `shipped`. -/
theorem cells_shipped_tier2_of_trailer_kept {claim : Claim}
    {srcEval : List Nat → Option Obs → Prop}
    {inp : X86.Exe.Input} (ce : X86.Exe.Cells.Certified inp)
    {payload shipped : ByteArray}
    (hchk : checkTrailer ce.checked.bytes payload shipped = true)
    (hTransfer : ∀ {img : ByteArray}, ExecAgree ce.checked.bytes img →
      ∀ {args : List (List Nat)}, ArgsOk args →
      ∀ {s_core s_img : ByteEval.State},
        Loaded ce.checked args s_core →
        ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
          (fun a => OutsideSegments (X86.Exe.Cells.frame inp).segments a ∧
            CanonicalUser a ∧ ¬ HeaderAddr a) →
        HeaderEquiv s_core s_img →
        ∀ {σ : List Sys}, Trace img s_img σ →
          PlainExeOutcomeBig srcEval (fun _ => False)
            inp.arity inp.result (fileBase + ce.checked.plan.placement.dataOffset) args σ)
    (hKept : ∀ {img : ByteArray}, ExecAgree ce.checked.bytes img →
      ∀ {args : List (List Nat)}, ArgsOk args →
      ∀ {s_core s_img : ByteEval.State},
        Loaded ce.checked args s_core →
        ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
          (fun a => OutsideSegments (X86.Exe.Cells.frame inp).segments a ∧
            CanonicalUser a ∧ ¬ HeaderAddr a) →
        HeaderEquiv s_core s_img →
        ∀ {σ : List Sys} {t_img : ByteEval.State}, Run img s_img σ t_img →
          ∀ a : Word, OutsideSegments (X86.Exe.Cells.frame inp).segments a →
            t_img.core.memory.bytes a = s_img.core.memory.bytes a) :
    Tier2 claim shipped := by
  have himg := execImage_trailer ce.checked hchk
  have hag : ExecAgree ce.checked.bytes (execImage shipped) := by
    rw [himg]; exact execAgree_trailer hchk
  intro args hargs s₀ hload
  obtain ⟨hcoreLoad, hargCore, heq⟩ := loadedFile_trailer_to_core ce.checked hchk hload
  have hTr : ∀ τ, Trace (execImage shipped) s₀ τ →
      PlainExeOutcomeBig srcEval (fun _ => False)
        inp.arity inp.result (fileBase + ce.checked.plan.placement.dataOffset) args τ :=
    fun τ hτ => hTransfer hag hargs hcoreLoad hargCore heq hτ
  refine ⟨fun σ hσ e he => ?_, fun σ s hr => ?_⟩
  · exact claim.abi.sysAllowed_of_sysAllowed (sysAllowed_of_outcomeBig (hTr σ hσ) e he)
  · refine ⟨not_unspecified_of_outcomeBig hTr hr, fun addr hnw => ?_⟩
    exact hKept hag hargs hcoreLoad hargCore heq hr addr
      ((writable_trailer_iff ce.checked hchk addr).mp hnw)

/-! ## Section 5: Unconditional Shipped-File Soundness & Full `Tier2` -/

/-- Discharges both the escape-free `PlainExeOutcomeBig` transfer and `OutsideSegments`
preservation on any `ExecAgree` image from a `runCells`/`runOptCells` trailer-kept theorem and
source safety `hsafe`. -/
theorem cells_shipped_transfer_kept_of_trailer {a : CellsArtifact} {r : Recheck.Root}
    {inp : X86.Exe.Input} (ce : X86.Exe.Cells.Certified inp)
    (hhead : a.roots.head? = some r)
    (hsafe : ∀ ns : List Nat, ns.length = inp.arity →
      ¬ SrcCellsGoesWrong a.src a.checked a.anf.ctors r.ty ns)
    (hkept : ∀ {img : ByteArray}, ExecAgree ce.checked.bytes img →
      ∃ r' : Recheck.Root, a.roots.head? = some r' ∧
        ∀ {args : List (List Nat)}, ArgsOk args →
          ∀ {s_core s_img : ByteEval.State},
            Loaded ce.checked args s_core →
            ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
              (fun addr => OutsideSegments (IxCC.Exe.Cells.cSegs inp) addr ∧
                CanonicalUser addr ∧ ¬ HeaderAddr addr) →
            HeaderEquiv s_core s_img →
            (∀ {σ : List Sys}, Trace img s_img σ →
              PlainShowsBig
                (linkedOf inp.object [{ symbol := inp.root, params := inp.arity, ty := r'.ty }])
                ce.checked.plan.placement.textSize inp.arity inp.result
                (fileBase + ce.checked.plan.placement.dataOffset) args σ ∧
              PlainExeOutcomeBig (SrcCellsEval a.src a.checked a.anf.ctors r'.ty)
                (SrcCellsGoesWrong a.src a.checked a.anf.ctors r'.ty)
                inp.arity inp.result (fileBase + ce.checked.plan.placement.dataOffset) args σ) ∧
            (∀ {σ : List Sys} {t_img : ByteEval.State}, Run img s_img σ t_img →
              ((∀ addr, OutsideSegments (IxCC.Exe.Cells.cSegs inp) addr →
                  t_img.core.memory.bytes addr = s_img.core.memory.bytes addr) ∧
                ¬ Unspecified img t_img) ∨
              (args.length = inp.arity ∧
                ∃ ns, parseArgsListBig args = .ok ns ∧
                  SrcCellsGoesWrong a.src a.checked a.anf.ctors r'.ty ns ∧
                  started (fileBase + ce.checked.plan.placement.dataOffset) <+: σ))) :
    (∀ {img : ByteArray}, ExecAgree ce.checked.bytes img →
      ∀ {args : List (List Nat)}, ArgsOk args →
      ∀ {s_core s_img : ByteEval.State},
        Loaded ce.checked args s_core →
        ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
          (fun a => OutsideSegments (X86.Exe.Cells.frame inp).segments a ∧
            CanonicalUser a ∧ ¬ HeaderAddr a) →
        HeaderEquiv s_core s_img →
        ∀ {σ : List Sys}, Trace img s_img σ →
          PlainExeOutcomeBig (SrcCellsEval a.src a.checked a.anf.ctors r.ty) (fun _ => False)
            inp.arity inp.result (fileBase + ce.checked.plan.placement.dataOffset) args σ) ∧
    (∀ {img : ByteArray}, ExecAgree ce.checked.bytes img →
      ∀ {args : List (List Nat)}, ArgsOk args →
      ∀ {s_core s_img : ByteEval.State},
        Loaded ce.checked args s_core →
        ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
          (fun a => OutsideSegments (X86.Exe.Cells.frame inp).segments a ∧
            CanonicalUser a ∧ ¬ HeaderAddr a) →
        HeaderEquiv s_core s_img →
        ∀ {σ : List Sys} {t_img : ByteEval.State}, Run img s_img σ t_img →
          ∀ a : Word, OutsideSegments (X86.Exe.Cells.frame inp).segments a →
            t_img.core.memory.bytes a = s_img.core.memory.bytes a) := by
  refine ⟨fun {img} hag {args} hargs {s_core s_img} hload hab heq {σ} hσ => ?_,
    fun {img} hag {args} hargs {s_core s_img} hload hab heq {σ t_img} hr addr hout => ?_⟩
  · obtain ⟨r', hhead', hall⟩ := hkept hag
    have hrEq : r' = r := Option.some.inj (hhead'.symm.trans hhead)
    subst hrEq
    exact plainExeOutcomeBig_noWrong ((hall hargs hload hab heq).1 hσ).2 hsafe
  · obtain ⟨r', hhead', hall⟩ := hkept hag
    have hrEq : r' = r := Option.some.inj (hhead'.symm.trans hhead)
    subst hrEq
    rcases (hall hargs hload hab heq).2 hr with ⟨hmem, -⟩ | ⟨hlen, ns, hpa, hwrong, -⟩
    · exact hmem addr hout
    · exact False.elim (hsafe ns ((parseArgsListBig_ok_length hpa).trans hlen) hwrong)

/-- **Unconditional shipped-file soundness for `verifyCellsTrailedExeBytes`** (arbitrary
`NatLibEntriesOk`): delivers `LayoutIs`, `CellsTrailedFacts`, `CellsCoreSafety`, `CellsFileTier1`,
and full `Tier2 claim shipped` directly on the shipped `.ix.cert` image. -/
theorem verifyCellsTrailedExeBytes_shipped_sound_of_entriesOk {V : Type u} [Ix.Kernel.SetTheory V]
    {k : Src.KernelFront.Kernel} {cfg : Recheck.Config} {P : Src.Program}
    {E : List Recheck.NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {shipped : ByteArray} {ll : Rt.Rc.Array.ListLayout} {v : CellsVerified}
    {ann : Src.Relevance.Ann} {claim : Claim}
    (h : verifyCellsTrailedExeBytes cfg P E nUser diags claim.layout shipped ll = .ok v)
    (M : Model V k.acc.env)
    (hroots : ∀ j ent, E[j]? = some ent →
      ∃ addr, v.art.src.roots[nUser + j]? = some (addr, ent.entry))
    (hground : groundNatEntries k v.art.src ann (E.map fun e => (e.op, e.entry, e.thm)) = .ok ())
    (hOk : NatLibEntriesOk v.art.src E)
    (hnotLib0 : ∀ root, v.art.fir.exports[0]? = some root →
      ∀ op ∈ Rt.NatCells.natPrims, v.art.slow.entry op ≠ some root)
    (hcov : ∀ ns, ns.length = v.input.arity → v.art.front.Covered v.cert (0, ns))
    (harity : claim.abi.arity = v.input.arity)
    (hcanon : ∀ ns : List Nat, ns.length = v.input.arity → ReturnsCanon v.art.src ns)
    (hrootOk : ∀ r : Recheck.Root, v.art.roots.head? = some r →
      GroundOk k.acc v.art.src (Lam.Erase.Input.ofProgram v.art.src v.art.checked)
        (treeViewOf v.art.anf.ctors (fun _ => r.ty) 0) claim.target claim.abi ∧
      ∀ ns : List Nat, ns.length = v.input.arity →
        ¬ SrcCellsGoesWrong v.art.src v.art.checked v.art.anf.ctors r.ty ns) :
    ∃ ce : X86.Exe.Cells.Certified v.input,
      X86.Exe.Cells.writeChecked v.input = .ok ce ∧
      coreOf shipped = some ce.checked.bytes ∧
      LayoutIs claim shipped ∧
      CellsTrailedFacts claim v.input shipped ∧
      CellsCoreSafety claim shipped ∧
      CellsFileTier1.{u} claim k.acc (fileBase + ce.checked.plan.placement.dataOffset) shipped ∧
      Tier2 claim shipped := by
  obtain ⟨coreSz, certBytes, hext, -, -, hrun, hinp, ce, hce, hchk⟩ :=
    verifyCellsTrailedExeBytes_parts h
  obtain ⟨r, hhead, -, -, -, hlay, -, -⟩ := cellsArtifact_exeInput_parts hinp
  obtain ⟨hok, hsafe⟩ := hrootOk r hhead
  have heqLib : NatLibEqns v.art.fir v.art.slow :=
    cellsFront_natLibEqns_of_front_ground (Recheck.RcReplay.runCells_parts hrun).frontOk M hroots
      hground hOk
  obtain ⟨hTransfer, hKept⟩ := cells_shipped_transfer_kept_of_trailer ce hhead hsafe (fun hag =>
    IxCC.Exe.Cells.runCells_exeInput_trailer_kept hrun hinp ce
      (cellsReplayEntriesCover_of_natLibEqns heqLib) hnotLib0 hcov hag)
  obtain ⟨hTier1, hSafety⟩ :=
    cells_shipped_tier1_of_trailer_transfer.{u} ce hchk hok harity hcanon hTransfer
  have hTier2 : Tier2 claim shipped :=
    cells_shipped_tier2_of_trailer_kept ce hchk hTransfer hKept
  exact ⟨ce, hce, coreOf_of_checkTrailer ce.checked hchk, layoutIs_cells_trailer hlay ce hchk,
    cellsTrailedFacts_of_parts ce hlay hext hce hchk, hSafety, hTier1, hTier2⟩

/-- Unconditional shipped-file soundness for `verifyCellsTrailedExeBytes` under scalar
`SrcShape.certOk`. -/
theorem verifyCellsTrailedExeBytes_shipped_sound_of_shape {V : Type u} [Ix.Kernel.SetTheory V]
    {k : Src.KernelFront.Kernel} {cfg : Recheck.Config} {P : Src.Program}
    {E : List Recheck.NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {shipped : ByteArray} {ll : Rt.Rc.Array.ListLayout} {v : CellsVerified}
    {ann : Src.Relevance.Ann} {sc : SrcShape.Cert} {claim : Claim}
    (h : verifyCellsTrailedExeBytes cfg P E nUser diags claim.layout shipped ll = .ok v)
    (M : Model V k.acc.env)
    (hroots : ∀ j ent, E[j]? = some ent →
      ∃ addr, v.art.src.roots[nUser + j]? = some (addr, ent.entry))
    (hground : groundNatEntries k v.art.src ann (E.map fun e => (e.op, e.entry, e.thm)) = .ok ())
    (hc : SrcShape.certOk v.art.src sc = true) (hbool : boolEnumOkB v.art.src sc = true)
    (harityE : entriesDeclaredArityB v.art.src E = true)
    (hshape : ∀ ent ∈ E, ent.op ∈ Rt.NatCells.natPrims →
      ∃ res, natEntryResTy v.art.src ent.op = some res ∧
        shapeRootB v.art.src sc ent.entry ent.op.arity res = true)
    (hnotLib0 : ∀ root, v.art.fir.exports[0]? = some root →
      ∀ op ∈ Rt.NatCells.natPrims, v.art.slow.entry op ≠ some root)
    (hcov : ∀ ns, ns.length = v.input.arity → v.art.front.Covered v.cert (0, ns))
    (harity : claim.abi.arity = v.input.arity)
    (hcanon : ∀ ns : List Nat, ns.length = v.input.arity → ReturnsCanon v.art.src ns)
    (hrootOk : ∀ r : Recheck.Root, v.art.roots.head? = some r →
      GroundOk k.acc v.art.src (Lam.Erase.Input.ofProgram v.art.src v.art.checked)
        (treeViewOf v.art.anf.ctors (fun _ => r.ty) 0) claim.target claim.abi ∧
      ∀ ns : List Nat, ns.length = v.input.arity →
        ¬ SrcCellsGoesWrong v.art.src v.art.checked v.art.anf.ctors r.ty ns) :
    ∃ ce : X86.Exe.Cells.Certified v.input,
      X86.Exe.Cells.writeChecked v.input = .ok ce ∧
      coreOf shipped = some ce.checked.bytes ∧
      LayoutIs claim shipped ∧
      CellsTrailedFacts claim v.input shipped ∧
      CellsCoreSafety claim shipped ∧
      CellsFileTier1.{u} claim k.acc (fileBase + ce.checked.plan.placement.dataOffset) shipped ∧
      Tier2 claim shipped :=
  verifyCellsTrailedExeBytes_shipped_sound_of_entriesOk h M hroots hground
    (natLibEntriesOk_of_shape hc hbool harityE hshape) hnotLib0 hcov harity hcanon hrootOk

/-- Unconditional shipped-file soundness for `verifyCellsTrailedExeBytes` under `SrcShape.certOkT`
+ per-entry `noTrap`. -/
theorem verifyCellsTrailedExeBytes_shipped_sound_of_shapeT {V : Type u} [Ix.Kernel.SetTheory V]
    {k : Src.KernelFront.Kernel} {cfg : Recheck.Config} {P : Src.Program}
    {E : List Recheck.NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {shipped : ByteArray} {ll : Rt.Rc.Array.ListLayout} {v : CellsVerified}
    {ann : Src.Relevance.Ann} {sc : SrcShape.Cert} {claim : Claim}
    (h : verifyCellsTrailedExeBytes cfg P E nUser diags claim.layout shipped ll = .ok v)
    (M : Model V k.acc.env)
    (hroots : ∀ j ent, E[j]? = some ent →
      ∃ addr, v.art.src.roots[nUser + j]? = some (addr, ent.entry))
    (hground : groundNatEntries k v.art.src ann (E.map fun e => (e.op, e.entry, e.thm)) = .ok ())
    (hc : SrcShape.certOkT v.art.src sc = true) (hbool : boolEnumOkB v.art.src sc = true)
    (harityE : entriesDeclaredArityB v.art.src E = true)
    (hshape : ∀ ent ∈ E, ent.op ∈ Rt.NatCells.natPrims →
      ∃ res, natEntryResTy v.art.src ent.op = some res ∧
        shapeRootB v.art.src sc ent.entry ent.op.arity res = true)
    (hnoTrap : ∀ ent ∈ E, ent.op ∈ Rt.NatCells.natPrims →
      ∀ ns : List Nat, ns.length = ent.op.arity →
        ∀ fuel, IxCC.Src.run v.art.src fuel ent.entry (ns.map Src.Value.lit) ≠ .trap)
    (hnotLib0 : ∀ root, v.art.fir.exports[0]? = some root →
      ∀ op ∈ Rt.NatCells.natPrims, v.art.slow.entry op ≠ some root)
    (hcov : ∀ ns, ns.length = v.input.arity → v.art.front.Covered v.cert (0, ns))
    (harity : claim.abi.arity = v.input.arity)
    (hcanon : ∀ ns : List Nat, ns.length = v.input.arity → ReturnsCanon v.art.src ns)
    (hrootOk : ∀ r : Recheck.Root, v.art.roots.head? = some r →
      GroundOk k.acc v.art.src (Lam.Erase.Input.ofProgram v.art.src v.art.checked)
        (treeViewOf v.art.anf.ctors (fun _ => r.ty) 0) claim.target claim.abi ∧
      ∀ ns : List Nat, ns.length = v.input.arity →
        ¬ SrcCellsGoesWrong v.art.src v.art.checked v.art.anf.ctors r.ty ns) :
    ∃ ce : X86.Exe.Cells.Certified v.input,
      X86.Exe.Cells.writeChecked v.input = .ok ce ∧
      coreOf shipped = some ce.checked.bytes ∧
      LayoutIs claim shipped ∧
      CellsTrailedFacts claim v.input shipped ∧
      CellsCoreSafety claim shipped ∧
      CellsFileTier1.{u} claim k.acc (fileBase + ce.checked.plan.placement.dataOffset) shipped ∧
      Tier2 claim shipped :=
  verifyCellsTrailedExeBytes_shipped_sound_of_entriesOk h M hroots hground
    (natLibEntriesOk_of_shapeT hc hbool harityE hshape hnoTrap) hnotLib0 hcov harity hcanon hrootOk

/-- **Unconditional shipped-file soundness for `verifyCellsOptTrailedExeBytes`** (arbitrary
`NatLibEntriesOk`): delivers `LayoutIs`, `CellsTrailedFacts`, `CellsCoreSafety`, `CellsFileTier1`,
and full `Tier2 claim shipped` directly on the shipped `.ix.cert` image. -/
theorem verifyCellsOptTrailedExeBytes_shipped_sound_of_entriesOk {V : Type u}
    [Ix.Kernel.SetTheory V]
    {k : Src.KernelFront.Kernel} {cfg : Recheck.Config} {P : Src.Program}
    {E : List Recheck.NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {shipped : ByteArray} {ll : Rt.Rc.Array.ListLayout} {v : CellsOptVerified}
    {ann : Src.Relevance.Ann} {claim : Claim}
    (h : verifyCellsOptTrailedExeBytes cfg P E nUser diags claim.layout shipped ll = .ok v)
    (M : Model V k.acc.env)
    (hroots : ∀ j ent, E[j]? = some ent →
      ∃ addr, v.art.src.roots[nUser + j]? = some (addr, ent.entry))
    (hground : groundNatEntries k v.art.src ann (E.map fun e => (e.op, e.entry, e.thm)) = .ok ())
    (hOk : NatLibEntriesOk v.art.src E)
    (hnotLib0 : ∀ root, v.art.fir.exports[0]? = some root →
      ∀ op ∈ Rt.NatCells.natPrims, v.art.slow.entry op ≠ some root)
    (hcov : ∀ ns, ns.length = v.input.arity → v.art.front.Covered v.cert.cells (0, ns))
    (harity : claim.abi.arity = v.input.arity)
    (hcanon : ∀ ns : List Nat, ns.length = v.input.arity → ReturnsCanon v.art.src ns)
    (hrootOk : ∀ r : Recheck.Root, v.art.roots.head? = some r →
      GroundOk k.acc v.art.src (Lam.Erase.Input.ofProgram v.art.src v.art.checked)
        (treeViewOf v.art.anf.ctors (fun _ => r.ty) 0) claim.target claim.abi ∧
      ∀ ns : List Nat, ns.length = v.input.arity →
        ¬ SrcCellsGoesWrong v.art.src v.art.checked v.art.anf.ctors r.ty ns) :
    ∃ ce : X86.Exe.Cells.Certified v.input,
      X86.Exe.Cells.writeChecked v.input = .ok ce ∧
      coreOf shipped = some ce.checked.bytes ∧
      LayoutIs claim shipped ∧
      CellsTrailedFacts claim v.input shipped ∧
      CellsCoreSafety claim shipped ∧
      CellsFileTier1.{u} claim k.acc (fileBase + ce.checked.plan.placement.dataOffset) shipped ∧
      Tier2 claim shipped := by
  obtain ⟨coreSz, certBytes, hext, -, -, hrun, hinp, ce, hce, hchk⟩ :=
    verifyCellsOptTrailedExeBytes_parts h
  obtain ⟨r, hhead, -, -, -, hlay, -, -⟩ := cellsArtifact_exeInput_parts hinp
  obtain ⟨hok, hsafe⟩ := hrootOk r hhead
  have heqLib : NatLibEqns v.art.fir v.art.slow :=
    cellsFront_natLibEqns_of_front_ground (Recheck.RcReplay.runOptCells_parts hrun).frontOk M hroots
      hground hOk
  obtain ⟨hTransfer, hKept⟩ := cells_shipped_transfer_kept_of_trailer ce hhead hsafe (fun hag =>
    IxCC.Exe.Cells.runOptCells_exeInput_trailer_kept hrun hinp ce
      (cellsReplayEntriesCover_of_natLibEqns heqLib) hnotLib0 hcov hag)
  obtain ⟨hTier1, hSafety⟩ :=
    cells_shipped_tier1_of_trailer_transfer.{u} ce hchk hok harity hcanon hTransfer
  have hTier2 : Tier2 claim shipped :=
    cells_shipped_tier2_of_trailer_kept ce hchk hTransfer hKept
  exact ⟨ce, hce, coreOf_of_checkTrailer ce.checked hchk, layoutIs_cells_trailer hlay ce hchk,
    cellsTrailedFacts_of_parts ce hlay hext hce hchk, hSafety, hTier1, hTier2⟩

/-- Unconditional shipped-file soundness for `verifyCellsOptTrailedExeBytes` under scalar
`SrcShape.certOk`. -/
theorem verifyCellsOptTrailedExeBytes_shipped_sound_of_shape {V : Type u} [Ix.Kernel.SetTheory V]
    {k : Src.KernelFront.Kernel} {cfg : Recheck.Config} {P : Src.Program}
    {E : List Recheck.NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {shipped : ByteArray} {ll : Rt.Rc.Array.ListLayout} {v : CellsOptVerified}
    {ann : Src.Relevance.Ann} {sc : SrcShape.Cert} {claim : Claim}
    (h : verifyCellsOptTrailedExeBytes cfg P E nUser diags claim.layout shipped ll = .ok v)
    (M : Model V k.acc.env)
    (hroots : ∀ j ent, E[j]? = some ent →
      ∃ addr, v.art.src.roots[nUser + j]? = some (addr, ent.entry))
    (hground : groundNatEntries k v.art.src ann (E.map fun e => (e.op, e.entry, e.thm)) = .ok ())
    (hc : SrcShape.certOk v.art.src sc = true) (hbool : boolEnumOkB v.art.src sc = true)
    (harityE : entriesDeclaredArityB v.art.src E = true)
    (hshape : ∀ ent ∈ E, ent.op ∈ Rt.NatCells.natPrims →
      ∃ res, natEntryResTy v.art.src ent.op = some res ∧
        shapeRootB v.art.src sc ent.entry ent.op.arity res = true)
    (hnotLib0 : ∀ root, v.art.fir.exports[0]? = some root →
      ∀ op ∈ Rt.NatCells.natPrims, v.art.slow.entry op ≠ some root)
    (hcov : ∀ ns, ns.length = v.input.arity → v.art.front.Covered v.cert.cells (0, ns))
    (harity : claim.abi.arity = v.input.arity)
    (hcanon : ∀ ns : List Nat, ns.length = v.input.arity → ReturnsCanon v.art.src ns)
    (hrootOk : ∀ r : Recheck.Root, v.art.roots.head? = some r →
      GroundOk k.acc v.art.src (Lam.Erase.Input.ofProgram v.art.src v.art.checked)
        (treeViewOf v.art.anf.ctors (fun _ => r.ty) 0) claim.target claim.abi ∧
      ∀ ns : List Nat, ns.length = v.input.arity →
        ¬ SrcCellsGoesWrong v.art.src v.art.checked v.art.anf.ctors r.ty ns) :
    ∃ ce : X86.Exe.Cells.Certified v.input,
      X86.Exe.Cells.writeChecked v.input = .ok ce ∧
      coreOf shipped = some ce.checked.bytes ∧
      LayoutIs claim shipped ∧
      CellsTrailedFacts claim v.input shipped ∧
      CellsCoreSafety claim shipped ∧
      CellsFileTier1.{u} claim k.acc (fileBase + ce.checked.plan.placement.dataOffset) shipped ∧
      Tier2 claim shipped :=
  verifyCellsOptTrailedExeBytes_shipped_sound_of_entriesOk h M hroots hground
    (natLibEntriesOk_of_shape hc hbool harityE hshape) hnotLib0 hcov harity hcanon hrootOk

/-- Unconditional shipped-file soundness for `verifyCellsOptTrailedExeBytes` under
`SrcShape.certOkT` + per-entry `noTrap`. -/
theorem verifyCellsOptTrailedExeBytes_shipped_sound_of_shapeT {V : Type u} [Ix.Kernel.SetTheory V]
    {k : Src.KernelFront.Kernel} {cfg : Recheck.Config} {P : Src.Program}
    {E : List Recheck.NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {shipped : ByteArray} {ll : Rt.Rc.Array.ListLayout} {v : CellsOptVerified}
    {ann : Src.Relevance.Ann} {sc : SrcShape.Cert} {claim : Claim}
    (h : verifyCellsOptTrailedExeBytes cfg P E nUser diags claim.layout shipped ll = .ok v)
    (M : Model V k.acc.env)
    (hroots : ∀ j ent, E[j]? = some ent →
      ∃ addr, v.art.src.roots[nUser + j]? = some (addr, ent.entry))
    (hground : groundNatEntries k v.art.src ann (E.map fun e => (e.op, e.entry, e.thm)) = .ok ())
    (hc : SrcShape.certOkT v.art.src sc = true) (hbool : boolEnumOkB v.art.src sc = true)
    (harityE : entriesDeclaredArityB v.art.src E = true)
    (hshape : ∀ ent ∈ E, ent.op ∈ Rt.NatCells.natPrims →
      ∃ res, natEntryResTy v.art.src ent.op = some res ∧
        shapeRootB v.art.src sc ent.entry ent.op.arity res = true)
    (hnoTrap : ∀ ent ∈ E, ent.op ∈ Rt.NatCells.natPrims →
      ∀ ns : List Nat, ns.length = ent.op.arity →
        ∀ fuel, IxCC.Src.run v.art.src fuel ent.entry (ns.map Src.Value.lit) ≠ .trap)
    (hnotLib0 : ∀ root, v.art.fir.exports[0]? = some root →
      ∀ op ∈ Rt.NatCells.natPrims, v.art.slow.entry op ≠ some root)
    (hcov : ∀ ns, ns.length = v.input.arity → v.art.front.Covered v.cert.cells (0, ns))
    (harity : claim.abi.arity = v.input.arity)
    (hcanon : ∀ ns : List Nat, ns.length = v.input.arity → ReturnsCanon v.art.src ns)
    (hrootOk : ∀ r : Recheck.Root, v.art.roots.head? = some r →
      GroundOk k.acc v.art.src (Lam.Erase.Input.ofProgram v.art.src v.art.checked)
        (treeViewOf v.art.anf.ctors (fun _ => r.ty) 0) claim.target claim.abi ∧
      ∀ ns : List Nat, ns.length = v.input.arity →
        ¬ SrcCellsGoesWrong v.art.src v.art.checked v.art.anf.ctors r.ty ns) :
    ∃ ce : X86.Exe.Cells.Certified v.input,
      X86.Exe.Cells.writeChecked v.input = .ok ce ∧
      coreOf shipped = some ce.checked.bytes ∧
      LayoutIs claim shipped ∧
      CellsTrailedFacts claim v.input shipped ∧
      CellsCoreSafety claim shipped ∧
      CellsFileTier1.{u} claim k.acc (fileBase + ce.checked.plan.placement.dataOffset) shipped ∧
      Tier2 claim shipped :=
  verifyCellsOptTrailedExeBytes_shipped_sound_of_entriesOk h M hroots hground
    (natLibEntriesOk_of_shapeT hc hbool harityE hshape hnoTrap) hnotLib0 hcov harity hcanon hrootOk

end IxCC.Correct

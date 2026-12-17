import IxCC.Exe.Cert.CellsGrounded
import IxCC.Exe.Bytes.CellsKept
import IxCCCorrect.CellsGroundedSound
import IxCCCorrect.VerifySoundStdinA
import IxCCCorrect.GroundArrayL
import IxCCCorrect.GroundExt

/-!
# End-to-End Soundness of `--stdin` Counted-Cells Mode `0x03` (`IxCCCorrect.CellsBytesSound`)

Composes the self-contained Mode `0x03` `.ix.cert` standard-input counted-cells verifier
(`IxCC.Exe.Cert.verifyCellsExeBytesGroundedBytes`) with `IxCC.Exe.Bytes.CellsKept`,
`IxCCCorrect.CellsGroundedSound`, `IxCCCorrect.TrapFreeB`, `IxCCCorrect.VerifySoundStdinA`, and
`IxCCCorrect.VerifySoundShipped`:

1. `cellsBytesGroundedClaim`: reconstructs the public `Claim` (including `roleTable` and
   `kernelLimits`) from `VerifiedCellsBytesExeGrounded`.
2. `cellsBytesGrounded_shipped_sound_reading`: unconditionally (zero `hnoTrap` / `hscalar`
   hypotheses) establishes `ReadsClaim claim envBytes r`, `LayoutIs claim exe`,
   `Tier1Stdin.{u} claim addrs envBytes exe` (for both arbitrary-size `Nat` and `Enum`), and
   `Tier2 claim exe` (`SysAllowedStdin ∧ ¬ Unspecified ∧ Kept`) on the shipped `.ix.cert` file
   `exe`, pinning `envBytes` to `ext` whenever `extEnv? = some ext`.
3. `cellsBytesGrounded_shipped_sound`: `Admits`-form corollary.
-/

set_option autoImplicit false

namespace IxCC.Correct

open IxCC.Sem (Obs Result)
open IxCC.Src (Program CId Value Slot Levels)
open IxCC.Grounding
open IxCC.Recheck.RcReplay (CellsArtifact CellsCert CellsOptCert treeViewOf resultObsBig
  runCellsBytes_parts runOptCellsBytes_parts runCellsBytes_roots_eq runOptCellsBytes_roots_eq
  cellsArtifact_exeBytesInput_parts cellsReplayBytesEntriesCover_of_natLibEqns)
open IxCC.Exe.Cert (VerifiedCellsBytesExeGrounded verifyCellsExeBytesGroundedBytes
  verifyCellsExeBytesGroundedBytes_parts resolveCellsEnvBytes_some
  cellsEntriesShapeOkB cellsEntriesRootsOkB cellsNotLib0B)
open IxCC.Exe.CellsBytes (SrcCellsBytesEval SrcCellsBytesGoesWrong CellsBytesExeOutcome
  runCellsBytes_exeBytesInput_trailer_kept runOptCellsBytes_exeBytesInput_trailer_kept)
open IxCC.X86 (Word)
open IxCC.X86.Exe (ResultKind fileBase alignUp)
open IxCC.X86.Exe.Process (Sys ArgsOk Loaded Trace Run
  Unspecified ArgBlock OutsideSegments CanonicalUser)
open IxCC.X86.Exe.Cert (HeaderEquiv HeaderAddr checkTrailer certPageSize read_parse_trailer
  execAgree_trailer)
open IxCC.X86.Exe.Plain (WriteSeq PrintsResult PlainCallMatchesBig renderPlain)
open IxCC.X86.Exe.Bytes (ReportsMsg startedB ReadsTo)
open Ix.Kernel.SetTheory

universe u

/-- Public `Claim` reconstructed by `verifyCellsExeBytesGroundedBytes`. -/
def cellsBytesGroundedClaim (vg : VerifiedCellsBytesExeGrounded) (roleTable : Ixon.Address)
    (limits : Ix.Kernel.Admission.Limits) : Claim := {
  env := vg.claim.env
  roleTable
  target := vg.claim.target
  exeCore := Ixon.Address.replicate 0
  platform := .x86_64Linux
  abi := vg.abi
  policy := vg.claim.policy
  resources := {
    stack := vg.layout.stack
    region := vg.layout.region
    stackBound := none
    heapBound := none
  }
  kernelLimits := limits
  checker := Ixon.Address.replicate 0
  tiers := { functional := true, safety := true, total := false }
}

private theorem cb_entriesShapeOk_spec {src : Program} {sc : SrcShape.Cert}
    {E : List Recheck.NatLib.Entry} (h : cellsEntriesShapeOkB src sc E = true) :
    ∀ ent ∈ E, ent.op ∈ Rt.NatCells.natPrims →
      ∃ res, natEntryResTy src ent.op = some res ∧
        shapeRootB src sc ent.entry ent.op.arity res = true := by
  intro ent hmem hop
  have hall := List.all_eq_true.mp h ent hmem
  have hcont : Rt.NatCells.natPrims.contains ent.op = true := List.contains_iff_mem.mpr hop
  simp only [hcont, ↓reduceIte] at hall
  cases hres : natEntryResTy src ent.op with
  | none => rw [hres] at hall; cases hall
  | some res => rw [hres] at hall; exact ⟨res, rfl, hall⟩

private theorem cb_entriesRootsOk_spec {src : Program} {nUser : Nat}
    {E : List Recheck.NatLib.Entry} (h : cellsEntriesRootsOkB src nUser E = true) :
    ∀ j ent, E[j]? = some ent → ∃ addr, src.roots[nUser + j]? = some (addr, ent.entry) := by
  intro j ent hE
  have hlt : j < E.length := (List.getElem?_eq_some_iff.mp hE).1
  have hall := List.all_eq_true.mp h j (List.mem_range.mpr hlt)
  rw [hE] at hall
  cases hsr : src.roots[nUser + j]? with
  | none => rw [hsr] at hall; cases hall
  | some ar => obtain ⟨addr, c⟩ := ar; rw [hsr] at hall; exact ⟨addr, by rw [beq_iff_eq.mp hall]⟩

private theorem cb_notLib0_spec {F : Fir.Program} {slow : Rt.NatCells.NatSlow}
    (h : cellsNotLib0B F slow = true) :
    ∀ root, F.exports[0]? = some root →
      ∀ op ∈ Rt.NatCells.natPrims, slow.entry op ≠ some root := by
  intro root h0 op hop
  unfold cellsNotLib0B at h
  rw [h0] at h
  exact bne_iff_ne.mp (List.all_eq_true.mp h op hop)

private theorem layoutIs_trailer_cellsBytes {claim : Claim} {inp : X86.Exe.Input}
    (hlay : inp.layout = claim.layout) (ce : X86.Exe.CellsBytes.Certified inp)
    {payload shipped : ByteArray} (hchk : checkTrailer ce.checked.bytes payload shipped = true) :
    LayoutIs claim shipped := by
  obtain ⟨_, -, -, hf⟩ := ce.checked.valid
  obtain ⟨view, hparse, hhdr, hprog⟩ := hf.header
  have hpoff : 64 ≤ view.header.programOffset := by
    rw [congrArg X86.ELFRead.Header.programOffset hhdr]; exact Nat.le_refl 64
  obtain ⟨view', hparse', -, hprog', -, -, -, -⟩ := read_parse_trailer hchk hparse hpoff
  have hpos : 0 < ce.checked.plan.placement.fileSize := by
    have h64 := (X86.Exe.Cert.checked_offsets_ge64 ce.checked).2.2
    have hfs : ce.checked.plan.placement.fileSize =
        ce.checked.plan.placement.shellOffset + ce.checked.plan.placement.shellSize := rfl
    omega
  refine ⟨by rw [← hlay]; exact ce.layoutOk, view', hparse', ?_⟩
  rw [hprog', hprog, X86.Exe.programHeadersFor_zeroFilled_filter hpos]
  show inp.layout.segments = claim.layout.segments
  rw [hlay]

/-! ## `CellsBytesExeOutcome` → `Tier1Stdin` and `SysAllowedStdin` -/

private theorem cb_render_eq_of_obsBig {claim : Claim} {addrs : BytesAddrs} {r : EnvReading}
    {src : Program} {I : Lam.Erase.Input} {view : View} {ids : Exe.ByteArrayIds}
    (hok : GroundOkStdinRA r src I view ids claim.target addrs claim.abi)
    {bs : List UInt8} {answer : Answer}
    (hag : AgreesStdin.{u} claim addrs r bs answer) {result : ResultKind} {v : Nat}
    (hobs : resultObsBig result v = abiObs claim.abi answer) :
    claim.abi.render answer = renderPlain result v := by
  obtain ⟨_, _, _, -, -, hterm, -⟩ := hag
  cases hr : claim.abi.result with
  | word bits a => exact absurd hr (hok.result_not_word bits a)
  | data ty => exact absurd hr (hok.result_not_data ty)
  | nat =>
    cases answer with
    | node _ _ => simp [answerTerm, hr] at hterm
    | nat n =>
      cases result with
      | nat =>
        simp only [resultObsBig, abiObs, Obs.nat.injEq] at hobs
        subst hobs
        simp [Abi.render, Abi.resultKind, hr]
      | enum _ => simp [resultObsBig, abiObs] at hobs
  | enum _ =>
    cases answer with
    | nat _ => simp [answerTerm, hr] at hterm
    | node _ _ =>
      cases result with
      | nat => simp [resultObsBig, abiObs] at hobs
      | enum _ =>
        simp only [resultObsBig, abiObs, Obs.ctor.injEq, and_true] at hobs
        subst hobs
        simp [Abi.render, Abi.resultKind, hr, renderPlain]

private theorem cb_reportsMsg_exit_ne0 {m : X86.Exe.Bytes.Message} {ρ : List Sys}
    (h : ReportsMsg m ρ) : exitStatus ρ ≠ some 0 := by
  intro hex
  obtain ⟨ok, full, hw, hp⟩ := h
  obtain ⟨rfl, hm⟩ := writeSeq_prefix_exit hw hp hex
  cases ok
  · simp [X86.Exe.writeFailed] at hm
  · cases m <;> simp [X86.Exe.Bytes.Message.status] at hm

private theorem cb_byteRefused_exit_ne0 {D : Nat} {σ : List Sys}
    (h : X86.Exe.Bytes.ByteRefused D σ) : exitStatus σ ≠ some 0 := by
  have hcons : ∀ {a : Sys} {τ : List Sys}, (∀ c, a ≠ .exit c) →
      (∀ τ', τ' <+: τ → exitStatus τ' ≠ some 0) →
      ∀ s, s <+: a :: τ → exitStatus s ≠ some 0 := by
    intro a τ ha hτ s hs
    cases s with
    | nil => simp [exitStatus]
    | cons x s' =>
      obtain ⟨rfl, hs'⟩ := List.cons_prefix_cons.mp hs
      cases s' with
      | nil =>
        cases x with
        | exit c => exact absurd rfl (ha c)
        | _ => simp [exitStatus]
      | cons y s'' =>
        rw [exitStatus_cons_cons]
        exact hτ (y :: s'') hs'
  have hrepPre : ∀ {m : X86.Exe.Bytes.Message} {ρ τ' : List Sys},
      ReportsMsg m ρ → τ' <+: ρ → exitStatus τ' ≠ some 0 :=
    fun ⟨ok, full, hw, hpf⟩ hp => cb_reportsMsg_exit_ne0 ⟨ok, full, hw, hp.trans hpf⟩
  rcases h with ⟨_, ρ, -, hrep, hp⟩ | ⟨_, ρ, -, hrep, hp⟩
  · exact hcons (by simp) (fun _ => hrepPre hrep) σ hp
  · exact hcons (by simp) (hcons (by simp) (fun _ => hrepPre hrep)) σ hp

private theorem cb_notExit_readsTo {cap : Nat} : ∀ {acc : List UInt8}
    {out : X86.Exe.Bytes.ReadEnd} {ρ : List Sys}, ReadsTo cap acc out ρ →
    ∀ x ∈ ρ, ∀ c, x ≠ .exit c
  | _, _, _, .eof _, _, hx, _ => by simp at hx; subst hx; simp
  | _, _, _, .more _ _ _ _ rest, _, hx, c => by
    rcases List.mem_cons.mp hx with rfl | h
    · simp
    · exact cb_notExit_readsTo rest _ h c
  | _, _, _, .full _, _, hx, _ => by cases hx
  | _, _, _, .error _ _, _, hx, _ => by simp at hx; subst hx; simp

private theorem cb_exit_readsTo_none {cap : Nat} {acc : List UInt8}
    {out : X86.Exe.Bytes.ReadEnd} {ρ : List Sys} (h : ReadsTo cap acc out ρ) :
    exitStatus ρ = none := by
  cases hl : ρ.getLast? with
  | none => simp [exitStatus, hl]
  | some e =>
    cases e with
    | exit c => exact absurd rfl (cb_notExit_readsTo h _ (List.mem_of_getLast? hl) c)
    | _ => simp [exitStatus, hl]

private theorem cb_tier1Stdin_of_outcome {claim : Claim} {addrs : BytesAddrs} {r : EnvReading}
    {src : Program} {checked : Src.Relevance.Checked}
    {view : Nat → Option Obs → Option (Option Obs)}
    {ids : Exe.ByteArrayIds} {sch : ExtSchema}
    {κ : CId → KKey} {lpsOf : CId → List Nat} {ann : Src.Relevance.Ann}
    {Sl : List CId} {Inst : List (CId × Levels)} {aux : ArrayAuxKeys} {root : CId} {res : FoTy}
    (hroot : src.roots.head? = some (claim.target, root))
    (hres : resTy src root = some res)
    (hkey : r.keyAt claim.target = some (κ root))
    (hAddrs : BytesAddrsMatch addrs r.keyAt sch κ)
    (hIds : IdsMatchSchema ids sch)
    (hG : GroundedByteA src r.kenv sch κ lpsOf ann Sl Inst aux root res)
    (hRes : ResultOk src (Lam.Erase.Input.ofProgram src checked) (view 0)
      r.keyAt κ res claim.abi.result)
    (hnat : ViewNat (view 0))
    (hcanon : ∀ bs : List UInt8, ReturnsCanonByte src ids (u8TypeSlot sch) (u8TypeSlot sch) bs)
    {result : ResultKind} {D cap : Nat} {args : List (List Nat)} {σ : List Sys}
    (h : CellsBytesExeOutcome
      (IxCC.Exe.Bytes.srcByteEvalF src checked view ids (u8TypeSlot sch) (u8TypeSlot sch))
      (fun _ => False) result D cap args σ) :
    (stdout σ = [] ∨
      ∃ answer, args = [] ∧ EndOfInput σ ∧
        stdout σ <+: claim.abi.render answer ∧ AgreesStdin.{u} claim addrs r (stdin σ) answer) ∧
    (exitStatus σ = some 0 →
      ∃ answer, args = [] ∧ EndOfInput σ ∧
        stdout σ = claim.abi.render answer ∧ AgreesStdin.{u} claim addrs r (stdin σ) answer) := by
  have hok : GroundOkStdinRA r src (Lam.Erase.Input.ofProgram src checked) (view 0)
      ids claim.target addrs claim.abi :=
    ⟨sch, κ, lpsOf, ann, Sl, Inst, aux, root, res, hroot, hres, hkey, hAddrs, hIds, hG, hRes⟩
  rcases h with href | hpre | ⟨ρ, rfl, hbody⟩
  · exact ⟨.inl (stdout_byteRefused href), fun hex => absurd hex (cb_byteRefused_exit_ne0 href)⟩
  · have hnil : stdout σ = [] := by
      have h1 := written_prefix (fd := 1) hpre
      exact List.prefix_nil.mp (by simpa [stdout, X86.Exe.Bytes.startedB, written] using h1)
    refine ⟨.inl hnil, fun hex => absurd hex ?_⟩
    intro h0
    obtain ⟨t, ht⟩ := hpre
    cases σ with
    | nil => simp [exitStatus] at h0
    | cons a σ' =>
      cases σ' with
      | nil => simp [X86.Exe.Bytes.startedB] at ht; rw [ht.1] at h0; simp [exitStatus] at h0
      | cons b σ'' =>
        cases σ'' with
        | nil =>
          simp [X86.Exe.Bytes.startedB] at ht; rw [ht.2.1] at h0; simp [exitStatus] at h0
        | cons _ _ => simp [X86.Exe.Bytes.startedB] at ht
  · have hstOut : ∀ τ : List Sys, stdout (startedB D ++ τ) = stdout τ := fun τ => by
      simp [stdout, X86.Exe.Bytes.startedB, written]
    have hstEx : ∀ τ : List Sys, exitStatus (startedB D ++ τ) = exitStatus τ := fun τ => by
      cases τ with
      | nil => simp [X86.Exe.Bytes.startedB, exitStatus]
      | cons _ _ => simp [X86.Exe.Bytes.startedB, exitStatus]
    rcases hbody with hcnt | ⟨hargs, hread⟩
    · exact ⟨.inl (by rw [hstOut, stdout_bytesReportsMsg hcnt]),
        fun hex => absurd (hstEx ρ ▸ hex) (cb_reportsMsg_exit_ne0 hcnt)⟩
    · rcases hread with ⟨_, ρr, hrd, hp⟩ | ⟨out, ρr, ρ', hrd, rfl, hrest⟩
      · have hnil : stdout ρ = [] := by
          have h1 := written_prefix (fd := 1) hp
          rw [written1_readsTo hrd] at h1
          exact List.prefix_nil.mp h1
        refine ⟨.inl (by rw [hstOut, hnil]), fun hex => ?_⟩
        rw [hstEx] at hex
        have hne : exitStatus ρ = none := by
          obtain ⟨t, ht⟩ := hp
          cases hlast : ρ.getLast? with
          | none => simp [exitStatus, hlast]
          | some e =>
            have hmem : e ∈ ρr := ht ▸ List.mem_append_left t (List.mem_of_getLast? hlast)
            cases e with
            | exit c => exact absurd rfl (cb_notExit_readsTo hrd _ hmem c)
            | _ => simp [exitStatus, hlast]
        rw [hne] at hex; cases hex
      · have hpreOut : ∀ τ, stdout (startedB D ++ (ρr ++ τ)) = stdout τ := fun τ => by
          rw [hstOut]; simp [stdout, written_append, written1_readsTo hrd]
        cases out with
        | full | error =>
          refine ⟨.inl (by rw [hpreOut, stdout_bytesReportsMsg hrest]), fun hex => ?_⟩
          rw [hstEx] at hex
          cases ρ' with
          | nil => rw [List.append_nil, cb_exit_readsTo_none hrd] at hex; cases hex
          | cons _ _ =>
            rw [exitStatus_append (by simp)] at hex
            exact absurd hex (cb_reportsMsg_exit_ne0 hrest)
        | eof bs =>
          rcases hrest with ⟨v, _, hsrc, ⟨hpr, hlen⟩ | ⟨_, hrep⟩⟩ | ⟨_, _, _, hrep⟩ |
              ⟨_, _, hrep⟩ | rfl | hfalse
          · rcases hlen with rfl | hlen
            · refine ⟨.inl (by rw [hpreOut]; rfl), fun hex => ?_⟩
              rw [hstEx, List.append_nil, cb_exit_readsTo_none hrd] at hex; cases hex
            · obtain ⟨answer, hobs, hag⟩ :=
                agreesStdin_of_srcByteEvalRA.{u} hroot hres hkey hAddrs hIds hG hRes hnat
                  (hcanon bs) hsrc
              have hre := cb_render_eq_of_obsBig.{u} hok hag hobs
              constructor
              · obtain ⟨ok, full, hw, hpf⟩ := hpr
                have hno : ∀ fd' b r', Sys.read fd' b r' ∉ ρ' :=
                  noRead_of_prefix hpf (noRead_of_writeSeq hw)
                obtain ⟨hstdin, heof⟩ := stdin_and_eof_after_reads (D := D) hrd hno
                refine .inr ⟨answer, hargs, heof, ?_, by rwa [hstdin]⟩
                rw [hpreOut, hre]
                exact stdout_printsResult ⟨ok, full, hw, hpf⟩ hlen
              · intro hex
                rw [hstEx] at hex
                cases hρ' : ρ' with
                | nil => rw [hρ', List.append_nil, cb_exit_readsTo_none hrd] at hex; cases hex
                | cons _ _ =>
                  rw [hρ', exitStatus_append (by simp), ← hρ'] at hex
                  obtain ⟨ok, full, hw, hpf⟩ := hpr
                  obtain ⟨rfl, hok_eq⟩ := writeSeq_prefix_exit hw hpf hex
                  have hokT : ok = true := by
                    cases ok
                    · simp [X86.Exe.writeFailed] at hok_eq
                    · rfl
                  subst hokT
                  have hno : ∀ fd' b r', Sys.read fd' b r' ∉ ρ' := noRead_of_writeSeq hw
                  obtain ⟨hstdin, heof⟩ := stdin_and_eof_after_reads (D := D) hrd hno
                  refine ⟨answer, hargs, by rwa [← hρ'], ?_, by rwa [← hρ', hstdin]⟩
                  rw [← hρ', hpreOut, hre]
                  exact writeSeq_written_full hw hlen
          · refine ⟨.inl (by rw [hpreOut, stdout_bytesReportsMsg hrep]), fun hex => ?_⟩
            rw [hstEx] at hex
            cases ρ' with
            | nil => rw [List.append_nil, cb_exit_readsTo_none hrd] at hex; cases hex
            | cons _ _ => rw [exitStatus_append (by simp)] at hex; exact absurd hex (cb_reportsMsg_exit_ne0 hrep)
          · refine ⟨.inl (by rw [hpreOut, stdout_bytesReportsMsg hrep]), fun hex => ?_⟩
            rw [hstEx] at hex
            cases ρ' with
            | nil => rw [List.append_nil, cb_exit_readsTo_none hrd] at hex; cases hex
            | cons _ _ => rw [exitStatus_append (by simp)] at hex; exact absurd hex (cb_reportsMsg_exit_ne0 hrep)
          · refine ⟨.inl (by rw [hpreOut, stdout_bytesReportsMsg hrep]), fun hex => ?_⟩
            rw [hstEx] at hex
            cases ρ' with
            | nil => rw [List.append_nil, cb_exit_readsTo_none hrd] at hex; cases hex
            | cons _ _ => rw [exitStatus_append (by simp)] at hex; exact absurd hex (cb_reportsMsg_exit_ne0 hrep)
          · refine ⟨.inl (by rw [hpreOut]; rfl), fun hex => ?_⟩
            rw [hstEx, List.append_nil, cb_exit_readsTo_none hrd] at hex; cases hex
          · exact hfalse.elim

private theorem cb_sysAllowed_of_outcome {srcEval : List UInt8 → Option Obs → Prop}
    {result : ResultKind} {D cap : Nat} {args : List (List Nat)} {σ : List Sys}
    (h : CellsBytesExeOutcome srcEval (fun _ => False) result D cap args σ) :
    ∀ e ∈ σ, SysAllowedStdin e := by
  have hpref : ∀ {p q : List Sys}, p <+: q → (∀ e ∈ q, SysAllowedStdin e) →
      ∀ e ∈ p, SysAllowedStdin e := fun ⟨t, ht⟩ hq e hm => hq e (ht ▸ List.mem_append_left t hm)
  have hws : ∀ {fd : Word} (_ : fd = 1 ∨ fd = 2) {st : Nat} {bs : List UInt8} {ok : Bool}
      {τ : List Sys}, WriteSeq fd st bs ok τ → ∀ e ∈ τ, SysAllowedStdin e := by
    intro fd hfd st bs ok τ hw
    induction hw with
    | done => intro e hm; simp at hm; subst hm; exact .inl trivial
    | step _ _ _ _ ih =>
      intro e hm; rcases List.mem_cons.mp hm with rfl | hr; exact .inl hfd; exact ih e hr
    | refused _ _ =>
      intro e hm; rcases List.mem_cons.mp hm with rfl | hr
      · exact .inl hfd
      · simp at hr; subst hr; exact .inl trivial
  have hrep : ∀ {m : X86.Exe.Bytes.Message} {τ}, ReportsMsg m τ → ∀ e ∈ τ, SysAllowedStdin e :=
    fun ⟨_, _, hw, hp⟩ => hpref hp (hws (.inr rfl) hw)
  have hst : ∀ e ∈ startedB D, SysAllowedStdin e := by
    intro e hm; simp [startedB] at hm; rcases hm with rfl | rfl <;> exact .inl ⟨rfl, rfl⟩
  have hrd : ∀ {acc out τ}, ReadsTo cap acc out τ → ∀ e ∈ τ, SysAllowedStdin e := by
    intro acc out τ hr
    induction hr with
    | eof _ => intro e hm; simp at hm; subst hm; exact .inr ⟨[], 0, rfl⟩
    | more _ _ _ _ _ ih =>
      intro e hm; rcases List.mem_cons.mp hm with rfl | hr; exact .inr ⟨_, _, rfl⟩; exact ih e hr
    | full _ => intro e hm; cases hm
    | error _ _ => intro e hm; simp at hm; subst hm; exact .inr ⟨[], _, rfl⟩
  rcases h with href | hpre | ⟨ρ, rfl, hbody⟩
  · rcases href with ⟨_, _, -, hr, hp⟩ | ⟨_, _, -, hr, hp⟩
    · refine hpref hp fun e hm => ?_
      rcases List.mem_cons.mp hm with rfl | h2; exact .inl ⟨rfl, rfl⟩; exact hrep hr e h2
    · refine hpref hp fun e hm => ?_
      rcases List.mem_cons.mp hm with rfl | h2
      · exact .inl ⟨rfl, rfl⟩
      · rcases List.mem_cons.mp h2 with rfl | h3; exact .inl ⟨rfl, rfl⟩; exact hrep hr e h3
  · exact hpref hpre hst
  · intro e hm
    rcases List.mem_append.mp hm with h1 | h2
    · exact hst e h1
    · rcases hbody with hc | ⟨-, hread⟩
      · exact hrep hc e h2
      · rcases hread with ⟨_, _, hr, hp⟩ | ⟨out, _, _, hr, rfl, hrest⟩
        · exact hpref hp (hrd hr) e h2
        · rcases List.mem_append.mp h2 with h3 | h4
          · exact hrd hr e h3
          · cases out with
            | full | error => exact hrep hrest e h4
            | eof _ =>
              rcases hrest with ⟨_, _, _, ⟨⟨_, _, hw, hp⟩, _⟩ | ⟨_, hr'⟩⟩ | ⟨_, _, _, hr'⟩ |
                  ⟨_, _, hr'⟩ | rfl | hf
              · exact hpref hp (hws (.inl rfl) hw) e h4
              · exact hrep hr' e h4
              · exact hrep hr' e h4
              · exact hrep hr' e h4
              · cases h4
              · exact hf.elim

/-! ## Grounding Witness with `UInt8` Type-Slot Equation -/

private theorem cb_groundShapeCheckStdinA_sound {k : Src.KernelFront.Kernel} {src : Program}
    {checked : Src.Relevance.Checked} {ann : Src.Relevance.Ann} {view : View}
    {ids : Exe.ByteArrayIds} {sc : SrcShape.Cert} {target : Ixon.Address} {abi : Abi}
    (h : groundShapeCheckStdinA k src checked ann view ids sc target = .ok abi) :
    ∃ (addrs : BytesAddrs) (dBa : Nat) (root : CId) (res : FoTy)
      (sch : ExtSchema) (κ : CId → KKey) (lpsOf : CId → List Nat)
      (Sl : List CId) (Inst : List (CId × Levels)) (aux : ArrayAuxKeys),
      abi.convention = .stdinBytes addrs ∧
      SrcShape.certOkT src sc = true ∧
      src.roots.head? = some (target, root) ∧
      resTy src root = some res ∧
      shapeByteRootBT src sc ids root dBa res = true ∧
      (EnvReading.ofAccepted k.acc).keyAt target = some (κ root) ∧
      BytesAddrsMatch addrs (EnvReading.ofAccepted k.acc).keyAt sch κ ∧
      IdsMatchSchema ids sch ∧
      u8TypeSlot sch = .val (.irr (some (.const ids.u8Ind [])) [] []) ∧
      GroundedByteA src k.acc.env sch κ lpsOf ann Sl Inst aux root res ∧
      ResultOk src (Lam.Erase.Input.ofProgram src checked) view
        (EnvReading.ofAccepted k.acc).keyAt κ res abi.result := by
  unfold groundShapeCheckStdinA at h
  cases hr : src.roots.head? with
  | none => rw [hr] at h; cases h
  | some ar =>
    obtain ⟨addr, root⟩ := ar
    rw [hr] at h; dsimp only at h
    cases hres : resTy src root with
    | none => rw [hres] at h; cases h
    | some res =>
      rw [hres] at h; dsimp only at h
      cases hc : SrcShape.certOkT src sc with
      | false => simp [hc] at h
      | true =>
        simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        have hite : ∀ {b : Bool} {e : String} {x : Except String Abi},
            (if (!b) = true then Except.error e else x) = .ok abi → b = true ∧ x = .ok abi := by
          intro b e x h'
          cases b
          · simp at h'
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h'; exact ⟨rfl, h'⟩
        obtain ⟨hsb, h⟩ := hite h
        obtain ⟨dBa, hshape⟩ : ∃ dBa, shapeByteRootBT src sc ids root dBa res = true := by
          cases res with
          | nat =>
            simp only [Bool.and_eq_true] at hsb
            obtain ⟨dBa, hdBa⟩ := Option.isSome_iff_exists.1 hsb.1
            exact ⟨dBa, by simp [shapeByteRootBT, SrcShape.findByteRootShapeT?_some hdBa, hsb.2]⟩
          | enum D =>
            simp only [Bool.and_eq_true] at hsb
            obtain ⟨dBa, hdBa⟩ := Option.isSome_iff_exists.1 hsb.1
            exact ⟨dBa, by simp [shapeByteRootBT, SrcShape.findByteRootShapeT?_some hdBa, hsb.2]⟩
        unfold groundCheckStdinA at h
        rw [hr] at h; dsimp only at h
        rw [hres] at h; dsimp only at h
        cases hsch : byteSchemaOf? src ids with
        | none => rw [hsch] at h; cases h
        | some sch =>
          rw [hsch] at h; dsimp only at h
          split at h
          · split at h
            · rename_i _ hok
              simp only [Except.ok.injEq] at h
              subst h
              unfold groundOkStdinProdBA at hok
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
              obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hRext, hCtors⟩, hArrL⟩, hNC⟩, hLD⟩, hInst⟩, hHR⟩, hArrOk⟩,
                haddr⟩, hkey⟩, hAddrs⟩, hResOk⟩ := hok
              subst haddr
              rw [rootCheckExtPB_eq] at hRext
              have hResToExt : (FoTy.toExtP res).toGrounding = res.toExt := by
                cases res <;> rfl
              rw [hResToExt] at hRext
              obtain ⟨hids, hslot⟩ := byteSchemaOf?_facts hsch
              dsimp only [EnvReading.ofAccepted]
              rw [keyOf_eq]
              exact ⟨bytesAddrsOfSchema src sch, dBa, root, res, sch.toGrounding,
                keyMap k.rd, lpsMap k.acc.env (keyMap k.rd),
                closureOfStdin src root ids,
                instOfStdin src ids ((instWalk src [root] instFuel).getD []),
                (arrayAuxOfEnv? k.acc.env
                  (fun a => (k.acc.ctx.keyAt (Src.KernelFront.kaddr a)).toOption)).getD arrayAuxDummy,
                rfl, rfl, rfl, hres, hshape, hkey,
                bytesAddrsMatch_of_check hAddrs, hids, hslot,
                ⟨hArrL, hNC, hLD, hInst, hHR, hArrOk,
                  rootFactsExt_of_check hRext, byteArrayCtorsCtor_of_check hCtors⟩,
                resultOk_sound hResOk⟩
            · cases h
          · cases h

/-! ## Headline End-to-End Shipped Soundness Theorems -/

/-- **Unconditional Mode `0x03` `--stdin` shipped-ELF soundness (recording the closure bytes and
their kernel reading `r`)**: directly from
`verifyCellsExeBytesGroundedBytes exe extEnv? extEq? limits ll = .ok vg` and
`vg.claim.roleTable = some roleTable`, delivers `ReadsClaim`, `LayoutIs claim exe`,
`Tier1Stdin.{u} claim addrs envBytes exe` (for arbitrary-size `Nat` and `Enum`), and full
`Tier2 claim exe` (`SysAllowedStdin ∧ ¬ Unspecified ∧ Kept`) on the shipped `.ix.cert` file `exe`,
pinning `envBytes` to `ext` whenever `extEnv? = some ext`. -/
theorem cellsBytesGrounded_shipped_sound_reading (V : Type u) [Ix.Kernel.SetTheory V]
    {exe : ByteArray}
    {extEnv? extEq? : Option ByteArray} {limits : Ix.Kernel.Admission.Limits}
    {ll : Rt.Rc.Array.ListLayout} {vg : VerifiedCellsBytesExeGrounded} {roleTable : Ixon.Address}
    (h : verifyCellsExeBytesGroundedBytes exe extEnv? extEq? limits ll = .ok vg)
    (hroleSome : vg.claim.roleTable = some roleTable) :
    ∃ (envBytes : ByteArray) (addrs : BytesAddrs) (r : EnvReading),
      (∀ ext, extEnv? = some ext → envBytes = ext) ∧
      vg.abi.convention = .stdinBytes addrs ∧
      let claim := cellsBytesGroundedClaim vg roleTable limits
      ReadsClaim claim envBytes r ∧ LayoutIs claim exe ∧
      Tier1Stdin.{u} claim addrs envBytes exe ∧ Tier2 claim exe := by
  obtain ⟨w⟩ := verifyCellsExeBytesGroundedBytes_parts h
  obtain ⟨ce, -, hchk⟩ := w.rep.writeChecked
  obtain ⟨hgs, rootT, hrootT, hnoTrapR⟩ := groundShapeCheckStdinATB_sound w.grd.groundStdin V
  obtain ⟨addrs, dBa, root, res, sch, κ, lpsOf, Sl, Inst, aux,
    hconv, hcertOk, hroot, hres, hshape, hkey', hAddrs', hIds', hslotEq, hG', hRes'⟩ :=
    cb_groundShapeCheckStdinA_sound hgs
  have hok0 : GroundOkStdinRA (EnvReading.ofAccepted w.d.lib.input.kernel.acc) vg.art.src
      (Lam.Erase.Input.ofProgram vg.art.src vg.art.checked)
      (treeViewOf vg.art.anf.ctors (fun _ => w.d.root0.ty) 0)
      vg.ids vg.claim.target addrs vg.abi :=
    ⟨sch, κ, lpsOf, vg.cert.base.relevance, Sl, Inst, aux, root, res,
      hroot, hres, hkey', hAddrs', hIds', hG', hRes'⟩
  let claim := cellsBytesGroundedClaim vg roleTable limits
  obtain ⟨r1, ids1, hhead1, hids1, -, -, -, -, hlayIn, -, -⟩ :=
    cellsArtifact_exeBytesInput_parts w.rep.exeInput
  have hr1Eq : r1 = w.d.root0 := Option.some.inj (hhead1.symm.trans w.rep.rootHead)
  subst hr1Eq
  have hids1Eq : ids1 = vg.ids := Option.some.inj (hids1.symm.trans w.rep.rootIds)
  subst hids1Eq
  have hrootsEq : vg.art.roots = Recheck.rootsOf w.d.cfg vg.art.src vg.art.cfg.base
      vg.art.lowered.runtime ((List.range vg.art.src.roots.length).zip
        (vg.art.src.roots.zip (vg.art.cfg.base.exports.zip vg.art.lowered.runtime.roots))) := by
    rcases w.rep.replay with ⟨-, _, -, -, -, hrun⟩ | ⟨-, _, -, -, -, hrun⟩
    · exact runCellsBytes_roots_eq hrun
    · exact runOptCellsBytes_roots_eq hrun
  have hheadRows : (Recheck.rootsOf w.d.cfg vg.art.src vg.art.cfg.base vg.art.lowered.runtime
      ((List.range vg.art.src.roots.length).zip
        (vg.art.src.roots.zip (vg.art.cfg.base.exports.zip vg.art.lowered.runtime.roots))))[0]? =
      some w.d.root0 := by
    rw [← hrootsEq, ← List.head?_eq_getElem?]; exact w.rep.rootHead
  obtain ⟨j, addr', fx, fn, sym, hrow, hrty⟩ := Recheck.rootsOf_get_const hheadRows
  simp only [List.getElem?_zip_eq_some] at hrow
  have hsrcHead0 : vg.art.src.roots.head? = some (addr', w.d.root0.const) := by
    rw [List.head?_eq_getElem?]; exact hrow.2.1
  have hrr := Prod.mk.inj (Option.some.inj (hsrcHead0.symm.trans hroot))
  have hrcEq : w.d.root0.const = root := hrr.2
  have hrtEq : rootT = root := (Prod.mk.inj (Option.some.inj (hrootT.symm.trans hroot))).2
  subst rootT
  have hroot0 : vg.art.src.roots[0]? = some (claim.target, root) := by
    rw [← List.head?_eq_getElem?]; exact hroot
  have haccEq : w.d.lib.input.kernel.acc = w.d.inp0.kernel.acc := natLib_prepare_acc w.rep.prepare
  have hroleEq : w.d.inp0.env.bindingAddress = some claim.roleTable := by
    dsimp only [claim, cellsBytesGroundedClaim]; rw [w.rep.roleTable, hroleSome]
  have hadm : Admits.{u} claim w.d.envBytes w.d.lib.input.kernel.acc := by
    rw [haccEq]
    exact admits_of_ingressHints.{u} w.rep.ingress w.rep.envRoot hroleEq
      (by rw [← haccEq]; exact hok0.target_key)
  have hread : ReadsClaim claim w.d.envBytes w.d.lib.input.kernel.acc := by
    obtain ⟨env, hd, hr, hb, hrE, -⟩ := hadm
    exact ⟨env, hd, hr, hb, hrE⟩
  have hlay : vg.input.layout = claim.layout := by rw [hlayIn]; rfl
  have hlayShipped : LayoutIs claim exe := layoutIs_trailer_cellsBytes hlay ce hchk
  have hpin : ∀ ext, extEnv? = some ext → w.d.envBytes = ext := fun ext hext =>
    resolveCellsEnvBytes_some
      (Eq.mp (congrArg (fun o => Exe.Cert.resolveCellsEnvBytes w.d.payload o = .ok w.d.envBytes) hext)
        w.rep.resolveEnv)
  have hsysConv : claim.abi.sysAllowed = SysAllowedStdin := by
    unfold Abi.sysAllowed; dsimp only [claim, cellsBytesGroundedClaim]; rw [hconv]
  have hcanon : ∀ bs : List UInt8,
      ReturnsCanonByte vg.art.src vg.ids (u8TypeSlot sch) (u8TypeSlot sch) bs :=
    fun bs => returnsCanonByte_of_shapeT hcertOk hroot hres hshape
      (u8TypeSlot sch) (u8TypeSlot sch) bs
  have hviewNat : Recheck.resultTy vg.art.src root = some .nat →
      ∀ n : Nat, treeViewOf vg.art.anf.ctors (fun _ => w.d.root0.ty) 0 (some (.nat n)) ≠ none :=
    fun hrt => view_nat_ne_none_of_treeViewOf
      (by show w.d.root0.ty = some ({}, .nat); rw [hrty, hrcEq, Recheck.rootTy, hrt])
  have hnoStuck := byteNotStuck_of_groundShapeRA hok0 hcertOk hroot hres hshape hviewNat
    (u8TypeSlot sch) (u8TypeSlot sch)
  have hnoWrong : ∀ bs : List UInt8,
      ¬ SrcCellsBytesGoesWrong vg.art.src vg.art.checked vg.art.anf.ctors w.d.root0.ty
        vg.ids w.d.root0.const (u8TypeSlot sch) (u8TypeSlot sch) bs := by
    intro bs ⟨vBa, k, hvBa, hgw⟩
    rw [hrcEq] at hgw
    cases hrun : Src.run vg.art.src k root [vBa] with
    | ok v =>
      rw [hrun, Result.bind_ok] at hgw
      cases hv : treeViewOf vg.art.anf.ctors (fun _ => w.d.root0.ty) 0
          (IxCC.Exe.Bytes.srcObsOf vg.art.src vg.art.checked v) with
      | none =>
        exact hnoStuck bs ⟨root, vBa, k, by rw [hroot0]; rfl, hvBa, by
          simp only [hrun, Result.bind_ok, Sem.viewResult, hv]⟩
      | some o =>
        change (Sem.viewResult (treeViewOf vg.art.anf.ctors (fun _ => w.d.root0.ty)) 0
          (IxCC.Exe.Bytes.srcObsOf vg.art.src vg.art.checked v)).GoesWrong at hgw
        simp only [Sem.viewResult, hv] at hgw; exact hgw
    | trap =>
      rw [hslotEq] at hvBa
      exact hnoTrapR bs vBa hvBa k hrun
    | stuck =>
      exact hnoStuck bs ⟨root, vBa, k, by rw [hroot0]; rfl, hvBa, by rw [hrun]; rfl⟩
    | timeout | resource _ =>
      rw [hrun] at hgw; exact hgw
  obtain ⟨M⟩ := acceptedEnv_model V w.d.lib.input.kernel.acc
  have hnoTrapLib : ∀ ent ∈ w.d.lib.entries, ent.op ∈ Rt.NatCells.natPrims →
      ∀ ns : List Nat, ns.length = ent.op.arity →
        ∀ fuel, Src.run vg.art.src fuel ent.entry (ns.map Value.lit) ≠ .trap :=
    fun ent hmem _ ns hns =>
      groundNatEntriesT_noTrap V w.grd.groundNatT (List.mem_map.mpr ⟨ent, hmem, rfl⟩) hns
  have hOk : NatLibEntriesOk vg.art.src w.d.lib.entries :=
    natLibEntriesOk_of_shapeT w.grd.shapeOkT w.grd.boolEnumOk w.grd.entriesArityOk
      (cb_entriesShapeOk_spec w.grd.entriesShapeOk) hnoTrapLib
  have himg := execImage_trailer ce.checked hchk
  have hag := execAgree_trailer hchk
  have hAll : ∀ {args : List (List Nat)} {s_core s_img : X86.ByteEval.State},
      Loaded ce.checked args s_core →
      ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
        (fun addr => OutsideSegments vg.input.layout.segments addr ∧ CanonicalUser addr ∧ ¬ HeaderAddr addr) →
      HeaderEquiv s_core s_img →
      (∀ {σ : List Sys}, Trace (exe.extract 0 (alignUp ce.checked.bytes.size certPageSize)) s_img σ →
        CellsBytesExeOutcome
          (SrcCellsBytesEval vg.art.src vg.art.checked vg.art.anf.ctors w.d.root0.ty
            vg.ids w.d.root0.const (u8TypeSlot sch) (u8TypeSlot sch))
          (SrcCellsBytesGoesWrong vg.art.src vg.art.checked vg.art.anf.ctors w.d.root0.ty
            vg.ids w.d.root0.const (u8TypeSlot sch) (u8TypeSlot sch))
          vg.input.result (fileBase + ce.checked.plan.placement.dataOffset)
          (X86.Exe.Bytes.inputCap vg.input.layout) args σ) ∧
      (∀ {σ : List Sys} {t_img : X86.ByteEval.State},
        Run (exe.extract 0 (alignUp ce.checked.bytes.size certPageSize)) s_img σ t_img →
        ((∀ addr, OutsideSegments vg.input.layout.segments addr →
            t_img.core.memory.bytes addr = s_img.core.memory.bytes addr) ∧
          ¬ Unspecified (exe.extract 0 (alignUp ce.checked.bytes.size certPageSize)) t_img) ∨
        (args = [] ∧ ∃ bs ρr, ReadsTo (X86.Exe.Bytes.inputCap vg.input.layout) [] (.eof bs) ρr ∧
          SrcCellsBytesGoesWrong vg.art.src vg.art.checked vg.art.anf.ctors w.d.root0.ty
            vg.ids w.d.root0.const (u8TypeSlot sch) (u8TypeSlot sch) bs ∧
          startedB (fileBase + ce.checked.plan.placement.dataOffset) ++ ρr <+: σ)) := by
    rcases w.rep.replay with ⟨-, c, hcertEq, -, -, hrun⟩ | ⟨-, c, hcertEq, -, -, hrun⟩
    · obtain ⟨_, _, hp⟩ := runCellsBytes_parts hrun
      have hgn := w.grd.groundNat; rw [hcertEq] at hgn
      have heqLib := cellsFront_natLibEqns_of_front_ground hp.frontOk M
        (cb_entriesRootsOk_spec w.grd.entriesRootsOk) hgn hOk
      obtain ⟨r', ids', hh', hi', hres'⟩ := runCellsBytes_exeBytesInput_trailer_kept hrun
        w.rep.exeInput ce (cb_notLib0_spec w.grd.notLib0)
        (fun _ _ => cellsReplayBytesEntriesCover_of_natLibEqns heqLib)
        (u8TypeSlot sch) (u8TypeSlot sch) hag
      have hr' := Option.some.inj (hh'.symm.trans w.rep.rootHead); subst hr'
      have hi'' := Option.some.inj (hi'.symm.trans w.rep.rootIds); subst hi''
      intro args s_core s_img hload hab heq
      obtain ⟨hT, hR⟩ := hres' hload hab heq
      exact ⟨fun hσ => (hT hσ).2, hR⟩
    · obtain ⟨_, _, hp⟩ := runOptCellsBytes_parts hrun
      have hgn := w.grd.groundNat; rw [hcertEq] at hgn
      have heqLib := cellsFront_natLibEqns_of_front_ground hp.frontOk M
        (cb_entriesRootsOk_spec w.grd.entriesRootsOk) hgn hOk
      obtain ⟨r', ids', hh', hi', hres'⟩ := runOptCellsBytes_exeBytesInput_trailer_kept hrun
        w.rep.exeInput ce (cb_notLib0_spec w.grd.notLib0)
        (fun _ _ => cellsReplayBytesEntriesCover_of_natLibEqns heqLib)
        (u8TypeSlot sch) (u8TypeSlot sch) hag
      have hr' := Option.some.inj (hh'.symm.trans w.rep.rootHead); subst hr'
      have hi'' := Option.some.inj (hi'.symm.trans w.rep.rootIds); subst hi''
      intro args s_core s_img hload hab heq
      obtain ⟨hT, hR⟩ := hres' hload hab heq
      exact ⟨fun hσ => (hT hσ).2, hR⟩
  have hDropWrong : ∀ {args D' cap' σ},
      CellsBytesExeOutcome
        (SrcCellsBytesEval vg.art.src vg.art.checked vg.art.anf.ctors w.d.root0.ty
          vg.ids w.d.root0.const (u8TypeSlot sch) (u8TypeSlot sch))
        (SrcCellsBytesGoesWrong vg.art.src vg.art.checked vg.art.anf.ctors w.d.root0.ty
          vg.ids w.d.root0.const (u8TypeSlot sch) (u8TypeSlot sch))
        vg.input.result D' cap' args σ →
      CellsBytesExeOutcome
        (IxCC.Exe.Bytes.srcByteEvalF vg.art.src vg.art.checked
          (treeViewOf vg.art.anf.ctors (fun _ => w.d.root0.ty)) vg.ids
          (u8TypeSlot sch) (u8TypeSlot sch))
        (fun _ => False) vg.input.result D' cap' args σ := by
    intro args D' cap' σ ho
    rcases ho with href | hpre | ⟨ρ, rfl, hbody⟩
    · exact .inl href
    · exact .inr (.inl hpre)
    · refine .inr (.inr ⟨ρ, rfl, ?_⟩)
      rcases hbody with hc | ⟨hargs, hread⟩
      · exact .inl hc
      · refine .inr ⟨hargs, ?_⟩
        rcases hread with hm | ⟨out, ρr, ρ', hrd, rfl, hrest⟩
        · exact .inl hm
        · refine .inr ⟨out, ρr, ρ', hrd, rfl, ?_⟩
          cases out with
          | full | error => exact hrest
          | eof bs =>
            rcases hrest with ⟨v, hcm, ⟨vBa, k, v', hvBa, hrun, hv⟩, hpr⟩ |
                ⟨o, hcm, ⟨vBa, k, v', hvBa, hrun, hv⟩, hrep⟩ | hfail | rfl | hgw
            · have hv' : treeViewOf vg.art.anf.ctors (fun _ => w.d.root0.ty) 0
                  (IxCC.Exe.Bytes.srcObsOf vg.art.src vg.art.checked v') =
                  some (some (resultObsBig vg.input.result v)) := by
                change Sem.viewResult (treeViewOf vg.art.anf.ctors (fun _ => w.d.root0.ty)) 0
                  (IxCC.Exe.Bytes.srcObsOf vg.art.src vg.art.checked v') =
                  .ok (some (resultObsBig vg.input.result v)) at hv
                cases htv : treeViewOf vg.art.anf.ctors (fun _ => w.d.root0.ty) 0
                    (IxCC.Exe.Bytes.srcObsOf vg.art.src vg.art.checked v') with
                | none => simp only [Sem.viewResult, htv] at hv; cases hv
                | some o => simp only [Sem.viewResult, htv, Result.ok.injEq] at hv; exact congrArg some hv
              exact .inl ⟨v, hcm, ⟨root, vBa, k, v', by rw [hroot0]; rfl, hvBa, hrcEq ▸ hrun, hv'⟩, hpr⟩
            · have hv' : treeViewOf vg.art.anf.ctors (fun _ => w.d.root0.ty) 0
                  (IxCC.Exe.Bytes.srcObsOf vg.art.src vg.art.checked v') = some o := by
                change Sem.viewResult (treeViewOf vg.art.anf.ctors (fun _ => w.d.root0.ty)) 0
                  (IxCC.Exe.Bytes.srcObsOf vg.art.src vg.art.checked v') = .ok o at hv
                cases htv : treeViewOf vg.art.anf.ctors (fun _ => w.d.root0.ty) 0
                    (IxCC.Exe.Bytes.srcObsOf vg.art.src vg.art.checked v') with
                | none => simp only [Sem.viewResult, htv] at hv; cases hv
                | some o' => simp only [Sem.viewResult, htv, Result.ok.injEq] at hv; exact congrArg some hv
              exact .inr (.inl ⟨o, hcm, ⟨root, vBa, k, v', by rw [hroot0]; rfl, hvBa, hrcEq ▸ hrun, hv'⟩, hrep⟩)
            · exact .inr (.inr (.inl hfail))
            · exact .inr (.inr (.inr (.inl rfl)))
            · exact (hnoWrong bs hgw).elim
  refine ⟨w.d.envBytes, addrs, w.d.lib.input.kernel.acc, hpin, hconv, hread, hlayShipped, ?_, ?_⟩
  · refine ⟨w.d.lib.input.kernel.acc, hadm, fun args _ s₀ hload σ hσ => ?_⟩
    obtain ⟨hcoreLoad, hargCore, heq⟩ := loadedFile_trailer_to_core ce.checked hchk hload
    have hσ' : Trace (exe.extract 0 (alignUp ce.checked.bytes.size certPageSize)) s₀ σ := by
      unfold FileTrace at hσ; rwa [himg] at hσ
    exact cb_tier1Stdin_of_outcome.{u} hroot hres hkey' hAddrs' hIds' hG' hRes'
      (viewNat_treeViewOf _ _ 0) hcanon (hDropWrong ((hAll hcoreLoad hargCore heq).1 hσ'))
  · intro args _ s₀ hload
    obtain ⟨hcoreLoad, hargCore, heq⟩ := loadedFile_trailer_to_core ce.checked hchk hload
    obtain ⟨hT, hR⟩ := hAll hcoreLoad hargCore heq
    refine ⟨fun σ hσ => ?_, fun σ s hr => ?_⟩
    · have hσ' : Trace (exe.extract 0 (alignUp ce.checked.bytes.size certPageSize)) s₀ σ := by
        unfold FileTrace at hσ; rwa [himg] at hσ
      rw [hsysConv]
      exact cb_sysAllowed_of_outcome (hDropWrong (hT hσ'))
    · have hr' : Run (exe.extract 0 (alignUp ce.checked.bytes.size certPageSize)) s₀ σ s := by
        unfold FileRun at hr; rwa [himg] at hr
      rcases hR hr' with ⟨hkept, hnu⟩ | ⟨-, bs, -, -, hgw, -⟩
      · exact ⟨by rwa [himg], fun addr hnw =>
          hkept addr ((writable_trailer_iff ce.checked hchk addr).mp hnw)⟩
      · exact (hnoWrong bs hgw).elim

/-- **Unconditional Mode `0x03` `--stdin` shipped-ELF soundness (`Admits` form)**. -/
theorem cellsBytesGrounded_shipped_sound (V : Type u) [Ix.Kernel.SetTheory V]
    {exe : ByteArray}
    {extEnv? extEq? : Option ByteArray} {limits : Ix.Kernel.Admission.Limits}
    {ll : Rt.Rc.Array.ListLayout} {vg : VerifiedCellsBytesExeGrounded} {roleTable : Ixon.Address}
    (h : verifyCellsExeBytesGroundedBytes exe extEnv? extEq? limits ll = .ok vg)
    (hroleSome : vg.claim.roleTable = some roleTable) :
    ∃ (envBytes : ByteArray) (addrs : BytesAddrs),
      (∀ ext, extEnv? = some ext → envBytes = ext) ∧
      vg.abi.convention = .stdinBytes addrs ∧
      let claim := cellsBytesGroundedClaim vg roleTable limits
      (∃ acc, Admits.{u} claim envBytes acc) ∧ LayoutIs claim exe ∧
      Tier1Stdin.{u} claim addrs envBytes exe ∧ Tier2 claim exe := by
  obtain ⟨envBytes, addrs, _, hpin, hconv, _, hlay, h1, h2⟩ :=
    cellsBytesGrounded_shipped_sound_reading.{u} V h hroleSome
  obtain ⟨acc, hadm, hrest⟩ := h1
  exact ⟨envBytes, addrs, hpin, hconv, ⟨acc, hadm⟩, hlay, ⟨acc, hadm, hrest⟩, h2⟩

/-- info: 'IxCC.Correct.cellsBytesGrounded_shipped_sound_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.cellsBytesGrounded_shipped_sound_reading

/-- info: 'IxCC.Correct.cellsBytesGrounded_shipped_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.cellsBytesGrounded_shipped_sound

end IxCC.Correct

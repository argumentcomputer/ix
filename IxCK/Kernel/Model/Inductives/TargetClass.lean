module

public import IxCK.Kernel.Model.Cover
public import IxCK.Kernel.Verify.Inductives.RecCheckRun
import IxCK.Kernel.Verify.EnvBound

public section

/-!
# The recursor's classes at a nested block

At a nested block every recursor's major is a CLASS of the recursor
model (`graphRecPre_core`): a member of the block (the block's own
record), or an outside container at an instantiation.  An outside
class is presented by ONE recorded clause — the model uses nothing
from an inductive but its lfp clause — the recorded block
holding the major's inductive as a member, found by the carrier's
coverage (`LfpCover.cover`), whose constructors are the major's
(`LfpCover.own`: the environment's constructor entries of a recorded
member are the ones `targetCtorsOf` read).

* `targetCtorsOf_mkFEnv` — the target check's constructor reading is
  coverage's (`nestContainer` at `envCtx`);
* `targetOutsideInst_find` — an outside major's inductive is stored;
* `TgtOutCls` — an outside class's record: the recorded block `D`, the
  member `mm` that is the major's inductive (its level parameters
  distinct), its constructors the major's, one for one;
* `tgtOutCls_of` — the record, from the entry's `TargetMajorRun.outside`
  and coverage.
-/

namespace Ix.Kernel.Model

variable {md : Mode}
open Ix.Kernel.Semantics
open Ix.Kernel.Verify
open Ix.Kernel (Env Expr Name Level ConstantInfo ConstantVal FEnv BlockShape TargetMajor RecShape
  CheckMode)

universe w

variable {V : Type w} [SetTheory V] {μ : CheckMode}

/-- **The target check's constructor reading is coverage's.** -/
theorem targetCtorsOf_mkFEnv (env : (Env md)) (I : Key md) :
    Ix.Kernel.targetCtorsOf (mkFEnv env) I = Ix.Kernel.nestContainer (envCtx env) I := by
  have hf : (mkFEnv env).find? = env.find? := funext (mkFEnv_find? env)
  simp only [Ix.Kernel.targetCtorsOf, envCtx, hf]

/-- **An outside major's inductive is stored** (`targetOutsideInst`,
inverted at its first step). -/
theorem targetOutsideInst_find {fe : (FEnv md)} {I : Key md} {us : List Level} {ds : List (Expr md)}
    {r : Nat × Level}
    (h : Ix.Kernel.targetOutsideInst (m := (Ix.Kernel.CheckM md)) fe I us ds = .ok r) :
    ∃ cvI caps, fe.find? I = some (.indInfo cvI caps) := by
  unfold Ix.Kernel.targetOutsideInst at h
  split at h
  · next cvI caps hf => exact ⟨cvI, caps, hf⟩
  · exact absurd h (by simp [throw, throwThe, MonadExceptOf.throw])

theorem targetOutsideInst_hasInstSort {fe : (FEnv md)} {I : Key md} {us : List Level}
    {ds : List (Expr md)} {r : Nat × Level}
    (h : Ix.Kernel.targetOutsideInst (m := (Ix.Kernel.CheckM md)) fe I us ds = .ok r) :
    ∃ cvI caps, fe.find? I = some (.indInfo cvI caps) ∧ cvI.HasInstSort := by
  unfold Ix.Kernel.targetOutsideInst at h
  split at h
  · next cvI caps hf =>
    split at h
    · next ty hty =>
      simp only [pure, Except.pure] at h
      split at h
      · next s hs => exact ⟨cvI, caps, hf, us, ds, ty, s, hty, hs⟩
      · exact absurd h (by simp [throw, throwThe, MonadExceptOf.throw])
    · exact absurd h (by simp [throw, throwThe, MonadExceptOf.throw])
  · exact absurd h (by simp [throw, throwThe, MonadExceptOf.throw])

/-- **An outside class's record**: the recursor's
major `M` is member `mm` of the recorded block `D`, the inductive stored
as `cvI`; `D`'s member `mm` has the major's constructors, one for one,
at the major's parameter count. -/
structure TgtOutCls {env : (Env md)} (mp : EnvModelM V μ env) (M : (TargetMajor md)) (D : LfpDatum md V)
    (mm : Nat) (cvI : (ConstantVal md)) : Prop where
  hD : D ∈ mp.lfpBlocks
  hmm : mm < D.k
  hmem : D.member mm = M.ind
  hfind : ∃ caps, env.find? M.ind = some (.indInfo cvI caps)
  /-- the inductive's level parameters are distinct (`LfpOwn.lvlNodup`) -/
  hnd : cvI.levelParams.Nodup
  hnN : D.names.Nodup
  hkN : D.names.length = D.k
  hlen : M.ctors.length = D.nctors mm
  hctor : ∀ j (hj : j < M.ctors.length),
    env.find? (D.ctorName mm j) = some (.ctorInfo M.ctors[j].1 M.nPc M.ctors[j].2)


/-- An outside class's `i`-th constructor, read off the lfp clause: below
`D`'s constructor count, stored at the major's parameter count, at the
class's level parameters (every member's). -/
theorem TgtOutCls.ctor_at {env : (Env md)} {mp : EnvModelM V μ env} {M : (TargetMajor md)}
    {D : LfpDatum md V} {mm : Nat} {cvI : (ConstantVal md)} (hcl : TgtOutCls mp M D mm cvI) {i : Nat}
    {cA : (ConstantVal md) × Nat} (hcA : M.ctors[i]? = some cA) :
    i < D.nctors mm ∧ env.find? (D.ctorName mm i) = some (.ctorInfo cA.1 M.nPc cA.2) ∧
    cvI.levelParams = cA.1.levelParams ∧
    ∀ mm', mm' < D.k → ∃ cv caps, env.find? (D.member mm') = some (.indInfo cv caps) ∧
      cv.levelParams = cA.1.levelParams := by
  obtain ⟨hiL, hcAi⟩ := List.getElem?_eq_some_iff.mp hcA
  have hiD : i < D.nctors mm := by rw [← hcl.hlen]; exact hiL
  have hfc0 := hcl.hctor i hiL
  rw [hcAi] at hfc0
  obtain ⟨-, -, -, hcrd⟩ := mp.lfp_ok D hcl.hD
  obtain ⟨cv', nPc', nF', hf', -, hlpsC, -⟩ := hcrd.2 mm hcl.hmm i hiD
  rw [hfc0] at hf'
  obtain ⟨rfl, rfl, rfl⟩ : cA.1 = cv' ∧ M.nPc = nPc' ∧ cA.2 = nF' := by
    injection hf' with h; injection h with h1 h2 h3; exact ⟨h1, h2, h3⟩
  refine ⟨hiD, hfc0, ?_, hlpsC⟩
  obtain ⟨caps, hfI⟩ := hcl.hfind
  obtain ⟨cvm, capsm, hfm, hlm⟩ := hlpsC mm hcl.hmm
  rw [hcl.hmem, hfI] at hfm
  injection hfm with h; injection h with h1 _
  rw [h1, hlm]

/-! ## The recorded block holding a name, canonically

Coverage records every stored inductive in SOME block, and nothing
makes the recorded blocks unique.  The class → node tie compares data,
so an outside class and the positivity walk's node for it must read the
SAME recorded block: `lfpSel` picks one block per MEMBERS' LIST, and
the list of a covered inductive is its stored `IndCaps.all`
(`LfpCover.all`) — so two members of one block select the same one
(`lfpSel_eq_of_mem`). -/

section Sel

variable {env : (Env md)} (mp : EnvModelM V μ env)

/-- The members' list of a recorded block holding `n` (`[]` if none). -/
@[expose] noncomputable def lfpNamesOf (n : Key md) : List (Key md) :=
  open Classical in
  if h : ∃ D ∈ mp.lfpBlocks, n ∈ D.names then (Classical.choose h).names else []

/-- **The recorded block holding `n`, canonically**: one block per
members' list (`D0` if none). -/
@[expose] noncomputable def lfpSel (D0 : LfpDatum md V) (n : Key md) : LfpDatum md V :=
  open Classical in
  if h : ∃ D ∈ mp.lfpBlocks, D.names = lfpNamesOf mp n then Classical.choose h else D0

variable {mp}

/-- A recorded block's names are its members. -/
theorem lfp_mem_names {ex : List (Key md)} (hcov : LfpCover mp ex) {D : LfpDatum md V}
    (hD : D ∈ mp.lfpBlocks) {n : Key md} (hn : n ∈ D.names) :
    ∃ mm, mm < D.k ∧ D.member mm = n := by
  obtain ⟨mm, hmm, rfl⟩ := List.getElem_of_mem hn
  refine ⟨mm, by rw [← hcov.len D hD]; exact hmm, ?_⟩
  unfold LfpDatum.member
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmm, Option.getD_some]

/-- A recorded block's names, read at any of its members: the stored
`IndCaps.all`. -/
theorem lfp_names_all {ex : List (Key md)} (hcov : LfpCover mp ex) {D : LfpDatum md V}
    (hD : D ∈ mp.lfpBlocks) {n : Key md} (hn : n ∈ D.names) {cv : (ConstantVal md)}
    {caps : (Ix.Kernel.IndCaps md)} (hf : env.find? n = some (.indInfo cv caps)) :
    D.names = caps.all := by
  obtain ⟨mm, hmm, rfl⟩ := lfp_mem_names hcov hD hn
  exact (hcov.all D hD mm hmm cv caps hf).symm

/-- The members' list of an inductive some recorded block holds is its
stored `all`. -/
theorem lfpNamesOf_of_mem {ex : List (Key md)} (hcov : LfpCover mp ex) {D : LfpDatum md V}
    (hD : D ∈ mp.lfpBlocks) {n : Key md} (hnD : n ∈ D.names) {cv : (ConstantVal md)}
    {caps : (Ix.Kernel.IndCaps md)} (hf : env.find? n = some (.indInfo cv caps)) :
    lfpNamesOf mp n = caps.all := by
  classical
  have hex : ∃ D ∈ mp.lfpBlocks, n ∈ D.names := ⟨D, hD, hnD⟩
  unfold lfpNamesOf
  rw [dif_pos hex]
  obtain ⟨hD', hn'⟩ := Classical.choose_spec hex
  exact lfp_names_all hcov hD' hn' hf

/-- A covered inductive is held by a recorded block. -/
theorem lfp_cover_mem {ex : List (Key md)} (hcov : LfpCover mp ex) {n : Key md} {cv : (ConstantVal md)}
    {caps : (Ix.Kernel.IndCaps md)} (hf : env.find? n = some (.indInfo cv caps))
    (hs : cv.HasInstSort) (hn : n ∉ ex)
    (hq : n ≠ Ix.Kernel.quotName) : ∃ D ∈ mp.lfpBlocks, n ∈ D.names := by
  obtain ⟨D, hD, mm, hmm, hmem⟩ := hcov.cover n cv caps hf hs hn hq
  refine ⟨D, hD, ?_⟩
  rw [← hmem]; unfold LfpDatum.member
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hcov.len D hD]; exact hmm),
    Option.getD_some]
  exact List.getElem_mem _

/-- **The selected block** of an inductive some recorded block holds:
recorded, its names the stored `all` (so it holds `n`). -/
theorem lfpSel_spec {ex : List (Key md)} (hcov : LfpCover mp ex) (D0 : LfpDatum md V) {D : LfpDatum md V}
    (hD : D ∈ mp.lfpBlocks) {n : Key md} (hnD : n ∈ D.names) {cv : (ConstantVal md)}
    {caps : (Ix.Kernel.IndCaps md)} (hf : env.find? n = some (.indInfo cv caps)) :
    lfpSel mp D0 n ∈ mp.lfpBlocks ∧ (lfpSel mp D0 n).names = caps.all ∧
      n ∈ (lfpSel mp D0 n).names := by
  classical
  have hDn : D.names = caps.all := lfp_names_all hcov hD hnD hf
  have hex : ∃ D ∈ mp.lfpBlocks, D.names = lfpNamesOf mp n :=
    ⟨D, hD, by rw [lfpNamesOf_of_mem hcov hD hnD hf, hDn]⟩
  unfold lfpSel
  rw [dif_pos hex]
  obtain ⟨hD', hnm⟩ := Classical.choose_spec hex
  have hnm : (Classical.choose hex).names = caps.all := hnm.trans (lfpNamesOf_of_mem hcov hD hnD hf)
  exact ⟨hD', hnm, by rw [hnm, ← hDn]; exact hnD⟩

/-- **Two members of one recorded block select the same block.** -/
theorem lfpSel_eq_of_mem {ex : List (Key md)} (hcov : LfpCover mp ex) (D0 : LfpDatum md V)
    {D : LfpDatum md V} (hD : D ∈ mp.lfpBlocks) {n n' : Key md} (hnD : n ∈ D.names)
    (hnD' : n' ∈ D.names) : lfpSel mp D0 n' = lfpSel mp D0 n := by
  obtain ⟨mm, hmm, rfl⟩ := lfp_mem_names hcov hD hnD
  obtain ⟨mm', hmm', rfl⟩ := lfp_mem_names hcov hD hnD'
  obtain ⟨cv, caps, hf⟩ := LfpCover.member_find hD hmm
  obtain ⟨cv', caps', hf'⟩ := LfpCover.member_find hD hmm'
  have h1 := lfpNamesOf_of_mem hcov hD hnD hf
  have h2 := lfpNamesOf_of_mem hcov hD hnD' hf'
  rw [← lfp_names_all hcov hD hnD hf] at h1
  rw [← lfp_names_all hcov hD hnD' hf'] at h2
  unfold lfpSel
  rw [h1, h2]

end Sel

/-- **The outside class at a given recorded block**, from the major's
run (`TargetMajorRun.outside`) and coverage: the major's inductive is
stored and not the block's, and the block owns its constructors — the
ones `targetMajorOf` read. -/
theorem tgtOutCls_atR {env : (Env md)} {mp : EnvModelM V μ env} (hcov : LfpCover mp [])
    {p : (BlockShape md)} {ctorsAs : List (List ((ConstantVal md) × Nat))} {pfvs fvs : List (Expr md)}
    {mty : (Expr md)} {M : (TargetMajor md)}
    (Rm : Ix.Kernel.TargetMajorRun (mkFEnv env) p ctorsAs pfvs fvs mty M)
    (hM : M.member = none) {D : LfpDatum md V} (hD : D ∈ mp.lfpBlocks) {mm : Nat} (hmm : mm < D.k)
    (hmem : D.member mm = M.ind) :
    ∃ cvI, TgtOutCls mp M D mm cvI := by
  obtain ⟨sI, -, -, hnq, hct, -, -, -, hinst, -⟩ := Rm.outside_facts hM
  obtain ⟨cvI, caps, hf⟩ := targetOutsideInst_find hinst
  rw [mkFEnv_find?] at hf
  obtain ⟨nP', L, hL, hlen, hj⟩ := (hcov.own D hD).ctors mm hmm
  rw [hmem, ← targetCtorsOf_mkFEnv, hct] at hL
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hL)
  obtain ⟨cv', caps', hf', hnd⟩ := (hcov.own D hD).lvlNodup mm hmm
  rw [hmem, hf] at hf'
  obtain ⟨rfl, rfl⟩ : cvI = cv' ∧ caps = caps' := by simpa using hf'
  exact ⟨cvI, hD, hmm, hmem, ⟨caps, hf⟩, hnd, hcov.nodup D hD, hcov.len D hD, hlen, hj⟩

/-- **The outside class, from the major's run and coverage**: the
carrier's coverage records the major's (stored, not the block's)
inductive as a member of some block, which owns its constructors. -/
theorem tgtOutCls_ofR {env : (Env md)} {mp : EnvModelM V μ env} (hcov : LfpCover mp [])
    {p : (BlockShape md)} {ctorsAs : List (List ((ConstantVal md) × Nat))} {pfvs fvs : List (Expr md)}
    {mty : (Expr md)} {M : (TargetMajor md)}
    (Rm : Ix.Kernel.TargetMajorRun (mkFEnv env) p ctorsAs pfvs fvs mty M)
    (hM : M.member = none) :
    ∃ D mm cvI, TgtOutCls mp M D mm cvI := by
  obtain ⟨sI, -, -, hnq, -, -, -, -, hinst, -⟩ := Rm.outside_facts hM
  obtain ⟨cvI, caps, hf, hs⟩ := targetOutsideInst_hasInstSort hinst
  rw [mkFEnv_find?] at hf
  obtain ⟨D, hD, mm, hmm, hmem⟩ := hcov.cover M.ind cvI caps hf hs
    (by simp) hnq
  obtain ⟨cv, h⟩ := tgtOutCls_atR hcov Rm hM hD hmm hmem
  exact ⟨D, mm, cv, h⟩

/-- **The outside class at the SELECTED block** (`lfpSel`), from the
major's run. -/
theorem tgtOutCls_selR {env : (Env md)} {mp : EnvModelM V μ env} (hcov : LfpCover mp [])
    (D0 : LfpDatum md V) {p : (BlockShape md)} {ctorsAs : List (List ((ConstantVal md) × Nat))}
    {pfvs fvs : List (Expr md)} {mty : (Expr md)} {M : (TargetMajor md)}
    (Rm : Ix.Kernel.TargetMajorRun (mkFEnv env) p ctorsAs pfvs fvs mty M)
    (hM : M.member = none) :
    ∃ mm cvI, TgtOutCls mp M (lfpSel mp D0 M.ind) mm cvI := by
  obtain ⟨sI, -, -, hnq, -, -, -, -, hinst, -⟩ := Rm.outside_facts hM
  obtain ⟨cvI, caps, hf, hs⟩ := targetOutsideInst_hasInstSort hinst
  rw [mkFEnv_find?] at hf
  obtain ⟨D, hD, hnD⟩ := lfp_cover_mem hcov hf hs (by simp) hnq
  obtain ⟨hS, -, hnS⟩ := lfpSel_spec hcov D0 hD hnD hf
  obtain ⟨mm, hmm, hmem⟩ := lfp_mem_names hcov hS hnS
  obtain ⟨cv, h⟩ := tgtOutCls_atR hcov Rm hM hS hmm hmem
  exact ⟨mm, cv, h⟩

end Ix.Kernel.Model

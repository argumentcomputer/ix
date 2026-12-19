import IxCC.Exe.Bytes.Kept
import IxCC.Recheck.Rc.Proof.CellsBytesSound

/-! # Trailered Standard-Input (`--stdin`) Executable Soundness & `Kept` for Counted Cells

Composes `Exe.Bytes.Kept` (`byte_shell_trailer_sound`, `byte_shell_kept`,
`byte_shell_trailer_unspecified`) with `Recheck.RcReplay.soundCellsBytes_at` and
`Recheck.RcReplay.soundOptCellsBytes_at`, yielding the complete trailered executable triple
(`ByteExeOutcomeT`, `Kept`, and `¬ Unspecified` modulo stuck source) for BOTH unoptimized
(`runCellsBytes`) and `--opt` + GC (`runOptCellsBytes`) counted-cells standard-input executables,
with zero duplication of the stdin shell proof. -/

set_option autoImplicit false

namespace IxCC.Exe.Bytes.Cells

open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.Process
open IxCC.X86.Exe.Bytes
open IxCC.X86.Exe.Cert (ExecAgree HeaderEquiv HeaderAddr)
open IxCC.Sem (Result Behaviour ClockMono Obs behaviour)
open IxCC.Recheck.RcReplay

/-- Unpack `CellsArtifact.exeInputBytes` into the first root, its `ByteArray` ids, the
counted-cells byte layout check, the field-less enum result kind, and the resulting `X86.Exe.Input`. -/
theorem exeInputBytes_spec {a : CellsArtifact} {layout : Layout} {inp : X86.Exe.Input}
    (h : a.exeInputBytes layout = .ok inp) :
    ∃ r ids sig idx ctors,
      a.roots.head? = some r ∧
      Exe.rootByteArrayIds? a.src r = some ids ∧
      byteLayoutOkCells a ids = true ∧
      r.ty = some (sig, .ind idx) ∧
      sig.inds[idx]? = some ctors ∧
      ctors.all List.isEmpty = true ∧
      inp = { object := a.backend.object, root := bytesSymbol r.symbol, arity := 1,
              result := .enum ctors.length, layout } := by
  unfold CellsArtifact.exeInputBytes at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  cases hr : a.roots.head? with
  | none => simp [hr] at h
  | some root =>
    simp only [hr] at h
    cases hids : Exe.rootByteArrayIds? a.src root with
    | none => simp [hids] at h
    | some ids =>
      simp only [hids] at h
      cases hlay : byteLayoutOkCells a ids with
      | false => simp [hlay] at h
      | true =>
        simp only [hlay, ↓reduceIte] at h
        cases hty : root.ty with
        | none => simp [hty] at h
        | some st =>
          rcases st with ⟨sig, ty⟩
          cases ty with
          | nat => simp [hty] at h
          | arr _ => simp [hty] at h
          | ind idx =>
            simp only [hty] at h
            cases himm : CompileClaim.isImmortalViewType sig (.ind idx) with
            | false => simp [himm] at h
            | true =>
              simp only [himm, ↓reduceIte] at h
              cases hchk : layout.check with
              | false => simp [hchk] at h
              | true =>
                simp only [hchk, ↓reduceIte, Except.ok.injEq] at h
                unfold CompileClaim.isImmortalViewType at himm
                cases hind : sig.inds[idx]? with
                | none => simp [hind] at himm
                | some ctors =>
                  simp only [hind, Bool.and_eq_true] at himm
                  rw [hind] at h
                  simp only [Option.map_some, Option.getD_some] at h
                  exact ⟨root, ids, sig, idx, ctors, rfl, hids, hlay, hty, hind, himm.2, h.symm⟩

/-- Unpack `buildCellsBytesExe` into `exeInputBytes` and `X86.Exe.Bytes.writeChecked`. -/
theorem buildCellsBytesExe_spec {a : CellsArtifact} {layout : Layout}
    {inp : X86.Exe.Input} {ce : X86.Exe.Bytes.Certified inp}
    (hb : buildCellsBytesExe a layout = .ok ⟨inp, ce⟩) :
    a.exeInputBytes layout = .ok inp ∧
    X86.Exe.Bytes.writeChecked inp = .ok ce := by
  unfold buildCellsBytesExe at hb
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hb
  cases hi : a.exeInputBytes layout with
  | error e => simp [hi] at hb
  | ok i =>
    simp only [hi] at hb
    cases hw : X86.Exe.Bytes.writeChecked i with
    | error e => simp [hw] at hb
    | ok c =>
      simp only [hw, Except.ok.injEq, Sigma.mk.injEq] at hb
      obtain ⟨rfl, hc⟩ := hb
      have hc' : c = ce := eq_of_heq hc
      subst hc'
      exact ⟨rfl, hw⟩

private theorem behaviour_ne_diverges_invC {α : Type} {c : Nat → Result α} (hc : ClockMono c)
    {b : Behaviour α} (hb : behaviour c = b) (hne : b ≠ .diverges) :
    ∃ k, c k ≠ .timeout ∧ (c k).toBehaviour = b := by
  have hex : ∃ k, c k ≠ .timeout := Classical.byContradiction fun h => by
    have hall : ∀ k, c k = .timeout := fun k => Classical.byContradiction fun hk => h ⟨k, hk⟩
    rw [Sem.behaviour_of_forall_timeout hall] at hb
    exact hne hb.symm
  obtain ⟨k, hk⟩ := hex
  refine ⟨k, hk, ?_⟩
  rw [← Sem.behaviour_of_ne_timeout hc hk, hb]

private theorem refines_backward_tripleC
    {c₁ c₂ : Nat → Result (Option Obs)} (h₁ : ClockMono c₁) (h₂ : ClockMono c₂)
    (href : Behaviour.Refines Eq (behaviour c₁) (behaviour c₂)) :
    (∀ k o, c₂ k = .ok o → (∃ k', c₁ k' = .ok o) ∨ (∃ k', c₁ k' = .stuck)) ∧
    (∀ k, c₂ k = .stuck → ∃ k', c₁ k' = .stuck) ∧
    (∀ k, c₂ k = .trap → (∃ k', c₁ k' = .trap) ∨ (∃ k', c₁ k' = .stuck)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k o hk
    have hb₂ : behaviour c₂ = .terminates o := by
      rw [Sem.behaviour_of_ne_timeout h₂ (k := k) (by rw [hk]; simp), hk]; rfl
    rw [hb₂] at href
    cases h₁b : behaviour c₁ with
    | terminates o' =>
      rw [h₁b] at href
      cases href with
      | terminates heq =>
        subst heq
        obtain ⟨k', -, hk'⟩ := behaviour_ne_diverges_invC h₁ h₁b (by simp)
        cases hck : c₁ k' with
        | ok o'' => rw [hck] at hk'; cases hk'; exact .inl ⟨k', hck⟩
        | _ => rw [hck] at hk'; cases hk'
    | stuck =>
      obtain ⟨k', -, hk'⟩ := behaviour_ne_diverges_invC h₁ h₁b (by simp)
      cases hck : c₁ k' with
      | stuck => exact .inr ⟨k', hck⟩
      | _ => rw [hck] at hk'; cases hk'
    | diverges | trap | resource _ => rw [h₁b] at href; cases href
  · intro k hk
    have hb₂ : behaviour c₂ = .stuck := by
      rw [Sem.behaviour_of_ne_timeout h₂ (k := k) (by rw [hk]; simp), hk]; rfl
    rw [hb₂] at href
    cases h₁b : behaviour c₁ with
    | stuck =>
      obtain ⟨k', -, hk'⟩ := behaviour_ne_diverges_invC h₁ h₁b (by simp)
      cases hck : c₁ k' with
      | stuck => exact ⟨k', hck⟩
      | _ => rw [hck] at hk'; cases hk'
    | terminates _ | diverges | trap | resource _ => rw [h₁b] at href; cases href
  · intro k hk
    have hb₂ : behaviour c₂ = .trap := by
      rw [Sem.behaviour_of_ne_timeout h₂ (k := k) (by rw [hk]; simp), hk]; rfl
    rw [hb₂] at href
    cases h₁b : behaviour c₁ with
    | trap =>
      obtain ⟨k', -, hk'⟩ := behaviour_ne_diverges_invC h₁ h₁b (by simp)
      cases hck : c₁ k' with
      | trap => exact .inl ⟨k', hck⟩
      | _ => rw [hck] at hk'; cases hk'
    | stuck =>
      obtain ⟨k', -, hk'⟩ := behaviour_ne_diverges_invC h₁ h₁b (by simp)
      cases hck : c₁ k' with
      | stuck => exact .inr ⟨k', hck⟩
      | _ => rw [hck] at hk'; cases hk'
    | terminates _ | diverges | resource _ => rw [h₁b] at href; cases href

private theorem callBytes_mono_linkedC (obj : ByteArray) (roots : List Linked.Root)
    (D : Driver) (site : Driver.Site) (r0 : Linked.Root) (bs : List UInt8) :
    ClockMono (callBytes (linkedOf obj roots D site) r0 bs) := by
  refine ClockMono.bind (X86.ObjectEval.call_mono _ _ _ _ _) fun v₀ => ?_
  cases layList (linkedOf obj roots D site).linked.driver v₀.2.bytes bs with
  | none => exact ClockMono.const _
  | some _ => exact ClockMono.bind (X86.ObjectEval.call_mono _ _ _ _ _) fun _ => ClockMono.const _

private theorem cells_byte_trailer_allT_of_ref
    {src : Src.Program} {checked : Src.Relevance.Checked}
    {view : Nat → Option Obs → Option (Option Obs)}
    {obj : ByteArray} {r0 : Linked.Root} {textSize : Nat}
    {ids : Exe.ByteArrayIds} {pArr pList : Src.Slot}
    {inp : X86.Exe.Input} {ce : X86.Exe.Bytes.Certified inp}
    (hobj : inp.object = obj)
    (hts : ce.checked.plan.placement.textSize = textSize)
    (hrm : Plain.PlainRootMatches inp r0)
    (hRef : ∀ (bs : List UInt8) (D : Driver) (site : Driver.Site),
      D.Ok textSize → (D.withSite site).Ok textSize →
      ∃ root vBa,
        (src.roots[0]?.map Prod.snd) = some root ∧
        Recheck.srcByteArray? src ids pArr pList bs = some vBa ∧
        Behaviour.Refines Eq
          (behaviour fun k => (Src.run src k root [vBa]).bind fun v =>
            Sem.viewResult view 0 (srcObsOf src checked v))
          (behaviour fun k => callBytes (linkedOf obj [r0] D site) r0 bs k))
    {img : ByteArray} (hag : ExecAgree ce.bytes img)
    {args : List (List Nat)} {s_core s_img : ByteEval.State}
    (hload : Loaded ce.checked args s_core)
    (habNH : ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
      (fun a => OutsideSegments inp.layout.segments a ∧ CanonicalUser a ∧ ¬ HeaderAddr a))
    (heq : HeaderEquiv s_core s_img) :
    (∀ {σ : List Sys}, Trace img s_img σ →
      ByteExeOutcomeT (srcByteEvalF src checked view ids pArr pList)
        (ByteSourceTraps src checked view ids pArr pList)
        (ByteSourceStuck src checked view ids pArr pList)
        inp.result (fileBase + ce.checked.plan.placement.dataOffset) (inputCap inp.layout) args σ) ∧
    (∀ {σ : List Sys} {t_img : ByteEval.State}, Run img s_img σ t_img →
      (∀ addr, OutsideSegments inp.layout.segments addr →
        t_img.core.memory.bytes addr = s_img.core.memory.bytes addr) ∨
      (args = [] ∧ ∃ bs ρr, ReadsTo (inputCap inp.layout) [] (.eof bs) ρr ∧
        ByteSourceStuck src checked view ids pArr pList bs ∧
        startedB (fileBase + ce.checked.plan.placement.dataOffset) ++ ρr <+: σ)) ∧
    (∀ {σ : List Sys} {t_img : ByteEval.State}, Run img s_img σ t_img → Unspecified img t_img →
      args = [] ∧ ∃ bs ρr, ReadsTo (inputCap inp.layout) [] (.eof bs) ρr ∧
        ByteSourceStuck src checked view ids pArr pList bs ∧
        startedB (fileBase + ce.checked.plan.placement.dataOffset) ++ ρr <+: σ) := by
  have hroot0 : ([r0] : List Linked.Root)[0]? = some r0 := rfl
  have hStuckBack : ∀ {bs : List UInt8},
      objByteCall (linkedOf inp.object [r0]) ce.plan.placement.textSize inp.result bs .stuck →
      ByteSourceStuck src checked view ids pArr pList bs := by
    intro bs hst
    rw [hobj, hts] at hst
    obtain ⟨D, site, r', k, hr0, hD, hR, hcm⟩ := hst
    have hrEq : r' = r0 := (Option.some.inj hr0).symm
    subst r'
    obtain ⟨root, vBa, hroot, hvBa, href⟩ := hRef bs D site hD hR
    have hm1 : ClockMono fun k => (Src.run src k root [vBa]).bind fun v =>
        Sem.viewResult view 0 (srcObsOf src checked v) :=
      ClockMono.bind (Src.run_mono src root [vBa]) fun _ => ClockMono.const _
    obtain ⟨k', hstS⟩ := (refines_backward_tripleC hm1 (callBytes_mono_linkedC obj [r0] D site r0 bs) href).2.1 k hcm
    exact ⟨root, vBa, k', hroot, hvBa, hstS⟩
  refine ⟨?_, ?_, ?_⟩
  · intro σ hσ
    have hs := byte_shell_trailer_sound ce hroot0 hrm hag hload habNH heq hσ
    rw [hobj, hts] at hs
    refine ByteShows.refines_exeT hroot0 ?_ ?_ ?_ hs
    · intro bs D site k o hD hR hcall
      obtain ⟨root, vBa, hroot, hvBa, href⟩ := hRef bs D site hD hR
      have hm1 : ClockMono fun k => (Src.run src k root [vBa]).bind fun v =>
          Sem.viewResult view 0 (srcObsOf src checked v) :=
        ClockMono.bind (Src.run_mono src root [vBa]) fun _ => ClockMono.const _
      rcases (refines_backward_tripleC hm1 (callBytes_mono_linkedC obj [r0] D site r0 bs) href).1
          k o hcall with ⟨k', hk'⟩ | ⟨k', hst⟩
      · left
        cases hr : Src.run src k' root [vBa] with
        | ok v =>
          rw [hr, Result.bind_ok] at hk'
          exact ⟨root, vBa, k', v, hroot, hvBa, hr, Sem.viewResult_eq_ok.1 hk'⟩
        | timeout | stuck | trap | resource _ => rw [hr] at hk'; cases hk'
      · right; exact ⟨root, vBa, k', hroot, hvBa, hst⟩
    · intro bs D site k hD hR hstC
      obtain ⟨root, vBa, hroot, hvBa, href⟩ := hRef bs D site hD hR
      have hm1 : ClockMono fun k => (Src.run src k root [vBa]).bind fun v =>
          Sem.viewResult view 0 (srcObsOf src checked v) :=
        ClockMono.bind (Src.run_mono src root [vBa]) fun _ => ClockMono.const _
      obtain ⟨k', hst⟩ := (refines_backward_tripleC hm1 (callBytes_mono_linkedC obj [r0] D site r0 bs) href).2.1 k hstC
      exact ⟨root, vBa, k', hroot, hvBa, hst⟩
    · intro bs D site k hD hR htrC
      obtain ⟨root, vBa, hroot, hvBa, href⟩ := hRef bs D site hD hR
      have hm1 : ClockMono fun k => (Src.run src k root [vBa]).bind fun v =>
          Sem.viewResult view 0 (srcObsOf src checked v) :=
        ClockMono.bind (Src.run_mono src root [vBa]) fun _ => ClockMono.const _
      rcases (refines_backward_tripleC hm1 (callBytes_mono_linkedC obj [r0] D site r0 bs) href).2.2
          k htrC with ⟨k', htr⟩ | ⟨k', hst⟩
      · exact .inl ⟨root, vBa, k', hroot, hvBa, htr⟩
      · exact .inr ⟨root, vBa, k', hroot, hvBa, hst⟩
  · intro σ t_img hr
    rcases byte_shell_kept ce hroot0 hrm hag hload habNH heq hr with hkept | ⟨hargs, bs, ρr, hrd, hst, hpre⟩
    · exact .inl hkept
    · exact .inr ⟨hargs, bs, ρr, hrd, hStuckBack hst, hpre⟩
  · intro σ t_img hr hu
    obtain ⟨hargs, bs, ρr, hrd, hst, hpre⟩ := byte_shell_trailer_unspecified ce hroot0 hrm hag hload habNH heq hr hu
    exact ⟨hargs, bs, ρr, hrd, hStuckBack hst, hpre⟩

private theorem bytes_textSize_of_emit {xl : Xv.LProgram} {bcfg : Backend.Config}
    {art : Backend.Artifact} (hemit : Backend.emit xl bcfg = .ok art)
    {inp : X86.Exe.Input} (hobj : inp.object = art.object)
    (ce : X86.Exe.Bytes.Certified inp) :
    ce.checked.plan.placement.textSize = art.encoded.text.size :=
  IxCC.Exe.Bytes.byte_textSize_of_emit hemit hobj ce

/-- **Unoptimized counted-cells `--stdin` trailer transfer & `Kept`**. -/
theorem byte_exe_trailer_allT {cfg : Recheck.Config} {P : Src.Program} {c : CellsCert}
    {E : List Recheck.NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : Rt.Rc.Array.ListLayout} {a : CellsArtifact}
    (h : runCellsBytes cfg P c E nUser diags ll = .ok a)
    (hcov : CellsReplayBytesEntriesCover cfg ll a)
    {layout : Layout} {inp : X86.Exe.Input} {ce : X86.Exe.Bytes.Certified inp}
    (hinp : a.exeInputBytes layout = .ok inp)
    (_hw : X86.Exe.Bytes.writeChecked inp = .ok ce)
    {r : Recheck.Root} {ids : Exe.ByteArrayIds}
    (hhead : a.roots.head? = some r)
    (hids : Exe.rootByteArrayIds? a.src r = some ids)
    (pArr pList : Src.Slot)
    {img : ByteArray} (hag : ExecAgree ce.bytes img)
    {args : List (List Nat)} {s_core s_img : ByteEval.State}
    (hload : Loaded ce.checked args s_core)
    (habNH : ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
      (fun a => OutsideSegments inp.layout.segments a ∧ CanonicalUser a ∧ ¬ HeaderAddr a))
    (heq : HeaderEquiv s_core s_img) :
    let view := treeViewOf a.anf.ctors (fun _ => r.ty)
    (∀ {σ : List Sys}, Trace img s_img σ →
      ByteExeOutcomeT (srcByteEvalF a.src a.checked view ids pArr pList)
        (ByteSourceTraps a.src a.checked view ids pArr pList)
        (ByteSourceStuck a.src a.checked view ids pArr pList)
        inp.result (fileBase + ce.checked.plan.placement.dataOffset) (inputCap inp.layout) args σ) ∧
    (∀ {σ : List Sys} {t_img : ByteEval.State}, Run img s_img σ t_img →
      (∀ addr, OutsideSegments inp.layout.segments addr →
        t_img.core.memory.bytes addr = s_img.core.memory.bytes addr) ∨
      (args = [] ∧ ∃ bs ρr, ReadsTo (inputCap inp.layout) [] (.eof bs) ρr ∧
        ByteSourceStuck a.src a.checked view ids pArr pList bs ∧
        startedB (fileBase + ce.checked.plan.placement.dataOffset) ++ ρr <+: σ)) ∧
    (∀ {σ : List Sys} {t_img : ByteEval.State}, Run img s_img σ t_img → Unspecified img t_img →
      args = [] ∧ ∃ bs ρr, ReadsTo (inputCap inp.layout) [] (.eof bs) ρr ∧
        ByteSourceStuck a.src a.checked view ids pArr pList bs ∧
        startedB (fileBase + ce.checked.plan.placement.dataOffset) ++ ρr <+: σ) := by
  intro view
  obtain ⟨r', ids', sig, idx, ctors, hhead', hids', hlay, hrty, hind, hfl, hinpEq⟩ :=
    exeInputBytes_spec hinp
  have hrEq : r' = r := Option.some.inj (hhead'.symm.trans hhead); subst r'
  have hidsEq : ids' = ids := Option.some.inj (hids'.symm.trans hids); subst ids'
  obtain ⟨_, _, hp⟩ := runCellsBytes_parts h
  let r0 : Linked.Root := { symbol := bytesSymbol r.symbol, params := 1, ty := r.ty }
  have hrm : Plain.PlainRootMatches inp r0 := by
    refine ⟨by rw [hinpEq], by rw [hinpEq], ?_⟩
    rw [hinpEq]
    exact ⟨sig, idx, ctors, hrty, hind, rfl, hfl⟩
  have hts := bytes_textSize_of_emit hp.emit (by rw [hinpEq]) ce
  exact cells_byte_trailer_allT_of_ref (r0 := r0) (view := view) (by rw [hinpEq]) hts hrm
    (fun bs D site hD hR => by
      obtain ⟨vBa, hsrc0, hvBa, href⟩ := soundCellsBytes_at h hcov hhead hids hlay hrty hind hfl
        (L := linkedOf a.backend.object [r0] D site) (rL := r0) rfl rfl rfl rfl hD hR pArr pList bs
      exact ⟨r.const, vBa, by simp [hsrc0], hvBa, href⟩)
    hag hload habNH heq

/-- **Optimized + GC counted-cells `--stdin` trailer transfer & `Kept`**. -/
theorem byte_exe_opt_trailer_allT {cfg : Recheck.Config} {P : Src.Program} {c : CellsOptCert}
    {E : List Recheck.NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : Rt.Rc.Array.ListLayout} {a : CellsArtifact}
    (h : runOptCellsBytes cfg P c E nUser diags ll = .ok a)
    (hcov : CellsReplayBytesEntriesCover cfg ll a)
    {layout : Layout} {inp : X86.Exe.Input} {ce : X86.Exe.Bytes.Certified inp}
    (hinp : a.exeInputBytes layout = .ok inp)
    (_hw : X86.Exe.Bytes.writeChecked inp = .ok ce)
    {r : Recheck.Root} {ids : Exe.ByteArrayIds}
    (hhead : a.roots.head? = some r)
    (hids : Exe.rootByteArrayIds? a.src r = some ids)
    (pArr pList : Src.Slot)
    {img : ByteArray} (hag : ExecAgree ce.bytes img)
    {args : List (List Nat)} {s_core s_img : ByteEval.State}
    (hload : Loaded ce.checked args s_core)
    (habNH : ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
      (fun a => OutsideSegments inp.layout.segments a ∧ CanonicalUser a ∧ ¬ HeaderAddr a))
    (heq : HeaderEquiv s_core s_img) :
    let view := treeViewOf a.anf.ctors (fun _ => r.ty)
    (∀ {σ : List Sys}, Trace img s_img σ →
      ByteExeOutcomeT (srcByteEvalF a.src a.checked view ids pArr pList)
        (ByteSourceTraps a.src a.checked view ids pArr pList)
        (ByteSourceStuck a.src a.checked view ids pArr pList)
        inp.result (fileBase + ce.checked.plan.placement.dataOffset) (inputCap inp.layout) args σ) ∧
    (∀ {σ : List Sys} {t_img : ByteEval.State}, Run img s_img σ t_img →
      (∀ addr, OutsideSegments inp.layout.segments addr →
        t_img.core.memory.bytes addr = s_img.core.memory.bytes addr) ∨
      (args = [] ∧ ∃ bs ρr, ReadsTo (inputCap inp.layout) [] (.eof bs) ρr ∧
        ByteSourceStuck a.src a.checked view ids pArr pList bs ∧
        startedB (fileBase + ce.checked.plan.placement.dataOffset) ++ ρr <+: σ)) ∧
    (∀ {σ : List Sys} {t_img : ByteEval.State}, Run img s_img σ t_img → Unspecified img t_img →
      args = [] ∧ ∃ bs ρr, ReadsTo (inputCap inp.layout) [] (.eof bs) ρr ∧
        ByteSourceStuck a.src a.checked view ids pArr pList bs ∧
        startedB (fileBase + ce.checked.plan.placement.dataOffset) ++ ρr <+: σ) := by
  intro view
  obtain ⟨r', ids', sig, idx, ctors, hhead', hids', hlay, hrty, hind, hfl, hinpEq⟩ :=
    exeInputBytes_spec hinp
  have hrEq : r' = r := Option.some.inj (hhead'.symm.trans hhead); subst r'
  have hidsEq : ids' = ids := Option.some.inj (hids'.symm.trans hids); subst ids'
  obtain ⟨_, _, _, hp⟩ := runOptCellsBytes_parts h
  let r0 : Linked.Root := { symbol := bytesSymbol r.symbol, params := 1, ty := r.ty }
  have hrm : Plain.PlainRootMatches inp r0 := by
    refine ⟨by rw [hinpEq], by rw [hinpEq], ?_⟩
    rw [hinpEq]
    exact ⟨sig, idx, ctors, hrty, hind, rfl, hfl⟩
  have hts := bytes_textSize_of_emit hp.emit (by rw [hinpEq]) ce
  exact cells_byte_trailer_allT_of_ref (r0 := r0) (view := view) (by rw [hinpEq]) hts hrm
    (fun bs D site hD hR => by
      obtain ⟨vBa, hsrc0, hvBa, href⟩ := soundOptCellsBytes_at h hcov hhead hids hlay hrty hind hfl
        (L := linkedOf a.backend.object [r0] D site) (rL := r0) rfl rfl rfl rfl hD hR pArr pList bs
      exact ⟨r.const, vBa, by simp [hsrc0], hvBa, href⟩)
    hag hload habNH heq

end IxCC.Exe.Bytes.Cells

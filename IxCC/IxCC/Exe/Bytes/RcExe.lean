import IxCC.Exe.Bytes.Exe
import IxCC.Recheck.Rc.Proof.ByteSound

/-! # Trap-Reporting Standard-Input Executables for Zero-RC, Plain-RC, and `--opt` (`IxCC.Exe.Bytes.RcExe`)

Mirrors `IxCC.Exe.Plain.Trap` for standard-input (`--stdin`) executables across ALL four
certified replay paths:

1. `Exe.Bytes.byte_exe_soundT`: zero-RC / immortal (`Recheck.runBytes` + `Exe.buildBytes`)
2. `Exe.Bytes.Rc.byte_exe_soundT`: plain-RC (`RcReplay.runUnifiedBytes` + `Exe.buildBytes` / `Exe.buildBytesArr`)
3. `Exe.Bytes.Opt.byte_exe_soundT`: zero-RC `--opt` (`OptReplay.runOptBytes` + `Exe.buildBytes`)
4. `Exe.Bytes.RcOpt.byte_exe_soundT`: plain-RC `--opt` (`OptReplay.runOptRcBytes` + `Exe.buildBytes` / `Exe.buildBytesArr`)

Every theorem establishes `ByteExeOutcomeT`: traps are reported (`ByteTrapReported`) via the shell's
`trap` message rather than escaping, so the ONLY escape is a stuck viewed source (`ByteSourceStuck`). -/

set_option autoImplicit false

namespace IxCC.Exe.Bytes

open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.Process
open IxCC.X86.Exe.Bytes
open IxCC.Sem (Result Behaviour ClockMono Obs behaviour)

/-! ## Array-backed stdin fragment & builder specs (`Exe.fragmentBytesArr`, `Exe.buildBytesArr`) -/

/-- What `Exe.fragmentBytesArr` ensures about the first root, its native-array `ByteArray`
layout, and its result kind. -/
theorem fragmentBytesArr_spec {a : Recheck.Artifact} {r : Recheck.Root} {result : ResultKind}
    (hf : Exe.fragmentBytesArr a = .ok (r, result)) :
    a.roots.head? = some r ∧
    (∃ ids, Exe.rootByteArrayIds? a.src r = some ids ∧ Exe.byteArrLayoutOk a ids = true) ∧
    match (generalizing := false) result with
    | .nat => ∃ sig, r.ty = some (sig, .nat)
    | .enum n => ∃ sig idx ctors, r.ty = some (sig, .ind idx) ∧
        sig.inds[idx]? = some ctors ∧ ctors.length = n ∧ ctors.all List.isEmpty = true := by
  unfold Exe.fragmentBytesArr at hf
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hf
  cases hr : a.roots.head? with
  | none => simp [hr] at hf
  | some root =>
    simp only [hr] at hf
    cases hids : Exe.rootByteArrayIds? a.src root with
    | none => simp [hids] at hf
    | some ids =>
      simp only [hids] at hf
      cases hlay : Exe.byteArrLayoutOk a ids with
      | false => simp [hlay] at hf
      | true =>
        simp only [hlay, ↓reduceIte] at hf
        cases hty : root.ty with
        | none => simp [hty] at hf
        | some st =>
          rcases st with ⟨sig, ty⟩
          cases ty with
          | arr _ => simp [hty] at hf
          | nat =>
            simp only [hty, Except.ok.injEq, Prod.mk.injEq] at hf
            rcases hf with ⟨rfl, rfl⟩
            exact ⟨rfl, ⟨ids, hids, hlay⟩, sig, hty⟩
          | ind idx =>
            simp only [hty] at hf
            split at hf
            · rename_i himm
              simp only [Except.ok.injEq, Prod.mk.injEq] at hf
              rcases hf with ⟨rfl, rfl⟩
              unfold CompileClaim.isImmortalViewType at himm
              cases hind : sig.inds[idx]? with
              | none => simp [hind] at himm
              | some ctors =>
                simp only [hind, Bool.and_eq_true] at himm
                exact ⟨rfl, ⟨ids, hids, hlay⟩, sig, idx, ctors, hty, hind, by simp, himm.2⟩
            · cases hf

/-- What `Exe.buildBytesArr` ensures about `inp` and `ce`. -/
theorem buildBytesArr_spec {a : Recheck.Artifact} {layout : Layout}
    {inp : X86.Exe.Input} {ce : X86.Exe.Bytes.Certified inp}
    (hb : Exe.buildBytesArr a layout = .ok ⟨inp, ce⟩) :
    ∃ r, Exe.fragmentBytesArr a = .ok (r, inp.result) ∧
      inp = { object := a.object, root := r.symbol, arity := 1, result := inp.result, layout } := by
  unfold Exe.buildBytesArr at hb
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hb
  cases hf : Exe.fragmentBytesArr a with
  | error e => simp [hf] at hb
  | ok pair =>
    rcases pair with ⟨r, res⟩
    simp only [hf] at hb
    cases hchk : layout.check with
    | false => simp [hchk] at hb
    | true =>
      simp only [hchk, ↓reduceIte] at hb
      split at hb
      · simp only [Except.ok.injEq, Sigma.mk.injEq] at hb
        rcases hb with ⟨h1, _⟩
        subst h1
        exact ⟨r, rfl, rfl⟩
      · cases hb

/-! ## Trap-reporting standard-input outcome (`ByteExeOutcomeT`) -/

/-- **The source trapped on `bs` and the stdin executable reported it**: `args = []`, stdin read
`bs`, `traps bs` holds, and the trace is confinement + stdin reads + a prefix of the shell's
`trap` report. -/
def ByteTrapReported (traps : List UInt8 → Prop) (D cap : Nat)
    (args : List (List Nat)) (σ : List Sys) : Prop :=
  ∃ ρ ρr ρ' bs, σ = startedB D ++ ρ ∧ args = [] ∧
    ReadsTo cap [] (.eof bs) ρr ∧ ρ = ρr ++ ρ' ∧
    traps bs ∧ ReportsMsg (ofPlain .trap) ρ'

/-- **Trap-reporting observable outcome for a standard-input executable**:
`ByteExeOutcome` (whose escape is `goesWrong`, instantiated with stuck-only `ByteSourceStuck`)
or `ByteTrapReported`. -/
def ByteExeOutcomeT (srcEval : List UInt8 → Option Obs → Prop)
    (traps goesWrong : List UInt8 → Prop) (result : ResultKind)
    (D cap : Nat) (args : List (List Nat)) (σ : List Sys) : Prop :=
  ByteExeOutcome srcEval goesWrong result D cap args σ ∨ ByteTrapReported traps D cap args σ

/-- Source observation through erasure on `(src, checked)` directly. -/
def srcObsOf (src : Src.Program) (checked : Src.Relevance.Checked) (v : Src.Value) : Option Obs :=
  (Lam.Erase.eraseVal (Lam.Erase.Input.ofProgram src checked) v).bind Lam.Erase.Proof.obsV

/-- Source evaluation of root 0 on `bs` viewed through `view 0`. -/
def srcByteEvalF (src : Src.Program) (checked : Src.Relevance.Checked)
    (view : Nat → Option Obs → Option (Option Obs))
    (ids : Exe.ByteArrayIds) (pArr pList : Src.Slot)
    (bs : List UInt8) (o : Option Obs) : Prop :=
  ∃ root vBa k v,
    (src.roots[0]?.map Prod.snd) = some root ∧
    Recheck.srcByteArray? src ids pArr pList bs = some vBa ∧
    Src.run src k root [vBa] = .ok v ∧
    view 0 (srcObsOf src checked v) = some o

/-- The viewed source traps on `bs` at some clock. -/
def ByteSourceTraps (src : Src.Program) (checked : Src.Relevance.Checked)
    (view : Nat → Option Obs → Option (Option Obs))
    (ids : Exe.ByteArrayIds) (pArr pList : Src.Slot) (bs : List UInt8) : Prop :=
  ∃ root vBa k,
    (src.roots[0]?.map Prod.snd) = some root ∧
    Recheck.srcByteArray? src ids pArr pList bs = some vBa ∧
    ((Src.run src k root [vBa]).bind fun v => Sem.viewResult view 0 (srcObsOf src checked v)) = .trap

/-- The viewed source is stuck on `bs` at some clock (no trap in it; a result `view 0` rejects is
stuck in the viewed source). -/
def ByteSourceStuck (src : Src.Program) (checked : Src.Relevance.Checked)
    (view : Nat → Option Obs → Option (Option Obs))
    (ids : Exe.ByteArrayIds) (pArr pList : Src.Slot) (bs : List UInt8) : Prop :=
  ∃ root vBa k,
    (src.roots[0]?.map Prod.snd) = some root ∧
    Recheck.srcByteArray? src ids pArr pList bs = some vBa ∧
    ((Src.run src k root [vBa]).bind fun v => Sem.viewResult view 0 (srcObsOf src checked v)) = .stuck

/-! ## Backward extraction from `Behaviour.Refines Eq` & `ByteShows.refines_exeT` -/

private theorem behaviour_ne_diverges_invT {α : Type} {c : Nat → Result α} (hc : ClockMono c)
    {b : Behaviour α} (hb : behaviour c = b) (hne : b ≠ .diverges) :
    ∃ k, c k ≠ .timeout ∧ (c k).toBehaviour = b := by
  have hex : ∃ k, c k ≠ .timeout := Classical.byContradiction fun h => by
    have hall : ∀ k, c k = .timeout := fun k => Classical.byContradiction fun hk => h ⟨k, hk⟩
    rw [Sem.behaviour_of_forall_timeout hall] at hb
    exact hne hb.symm
  obtain ⟨k, hk⟩ := hex
  refine ⟨k, hk, ?_⟩
  rw [← Sem.behaviour_of_ne_timeout hc hk, hb]

/-- The three backward facts from `Behaviour.Refines Eq`:
1. Target `.ok o` → source `.ok o` or source `.stuck` (never `.trap`);
2. Target `.stuck` → source `.stuck`;
3. Target `.trap` → source `.trap` or source `.stuck`. -/
private theorem refines_backward_triple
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
        obtain ⟨k', -, hk'⟩ := behaviour_ne_diverges_invT h₁ h₁b (by simp)
        cases hck : c₁ k' with
        | ok o'' => rw [hck] at hk'; cases hk'; exact .inl ⟨k', hck⟩
        | _ => rw [hck] at hk'; cases hk'
    | stuck =>
      obtain ⟨k', -, hk'⟩ := behaviour_ne_diverges_invT h₁ h₁b (by simp)
      cases hck : c₁ k' with
      | stuck => exact .inr ⟨k', hck⟩
      | _ => rw [hck] at hk'; cases hk'
    | diverges => rw [h₁b] at href; cases href
    | trap => rw [h₁b] at href; cases href
    | resource _ => rw [h₁b] at href; cases href
  · intro k hk
    have hb₂ : behaviour c₂ = .stuck := by
      rw [Sem.behaviour_of_ne_timeout h₂ (k := k) (by rw [hk]; simp), hk]; rfl
    rw [hb₂] at href
    cases h₁b : behaviour c₁ with
    | stuck =>
      obtain ⟨k', -, hk'⟩ := behaviour_ne_diverges_invT h₁ h₁b (by simp)
      cases hck : c₁ k' with
      | stuck => exact ⟨k', hck⟩
      | _ => rw [hck] at hk'; cases hk'
    | terminates _ => rw [h₁b] at href; cases href
    | diverges => rw [h₁b] at href; cases href
    | trap => rw [h₁b] at href; cases href
    | resource _ => rw [h₁b] at href; cases href
  · intro k hk
    have hb₂ : behaviour c₂ = .trap := by
      rw [Sem.behaviour_of_ne_timeout h₂ (k := k) (by rw [hk]; simp), hk]; rfl
    rw [hb₂] at href
    cases h₁b : behaviour c₁ with
    | trap =>
      obtain ⟨k', -, hk'⟩ := behaviour_ne_diverges_invT h₁ h₁b (by simp)
      cases hck : c₁ k' with
      | trap => exact .inl ⟨k', hck⟩
      | _ => rw [hck] at hk'; cases hk'
    | stuck =>
      obtain ⟨k', -, hk'⟩ := behaviour_ne_diverges_invT h₁ h₁b (by simp)
      cases hck : c₁ k' with
      | stuck => exact .inr ⟨k', hck⟩
      | _ => rw [hck] at hk'; cases hk'
    | terminates _ => rw [h₁b] at href; cases href
    | diverges => rw [h₁b] at href; cases href
    | resource _ => rw [h₁b] at href; cases href

/-- Lift `ByteShows` over `objByteCall` to trap-reporting `ByteExeOutcomeT` via the three
backward facts at root 0. -/
theorem ByteShows.refines_exeT
    {obj : ByteArray} {roots : List Linked.Root} {r0 : Linked.Root}
    {textSize : Nat} {result : ResultKind} {D cap : Nat}
    {args : List (List Nat)} {σ : List Sys}
    {srcEval : List UInt8 → Option Obs → Prop} {traps goesWrong : List UInt8 → Prop}
    (hroot0 : roots[0]? = some r0)
    (hRefOk : ∀ (bs : List UInt8) (Drv : Driver) (site : Driver.Site) (k : Nat) (o : Option Obs),
      Drv.Ok textSize → (Drv.withSite site).Ok textSize →
      callBytes (linkedOf obj roots Drv site) r0 bs k = .ok o →
      srcEval bs o ∨ goesWrong bs)
    (hRefStuck : ∀ (bs : List UInt8) (Drv : Driver) (site : Driver.Site) (k : Nat),
      Drv.Ok textSize → (Drv.withSite site).Ok textSize →
      callBytes (linkedOf obj roots Drv site) r0 bs k = .stuck →
      goesWrong bs)
    (hRefTrap : ∀ (bs : List UInt8) (Drv : Driver) (site : Driver.Site) (k : Nat),
      Drv.Ok textSize → (Drv.withSite site).Ok textSize →
      callBytes (linkedOf obj roots Drv site) r0 bs k = .trap →
      traps bs ∨ goesWrong bs)
    (hs : ByteShows (linkedOf obj roots) textSize result D cap args σ) :
    ByteExeOutcomeT srcEval traps goesWrong result D cap args σ := by
  have rootEq : ∀ {Drv : Driver} {site : Driver.Site} {r : Linked.Root},
      (linkedOf obj roots Drv site).linked.roots[0]? = some r → r = r0 := fun hr =>
    Option.some.inj (hr.symm.trans hroot0)
  rcases hs with href | hpre | ⟨ρ, heq, hbody⟩
  · exact .inl (.inl href)
  · exact .inl (.inr (.inl hpre))
  · rcases hbody with hcnt | ⟨hargs, hread⟩
    · exact .inl (.inr (.inr ⟨ρ, heq, .inl hcnt⟩))
    · rcases hread with hpreR | ⟨out, ρr, ρ', hrd, hρ, hrest⟩
      · exact .inl (.inr (.inr ⟨ρ, heq, .inr ⟨hargs, .inl hpreR⟩⟩))
      · cases out with
        | full => exact .inl (.inr (.inr ⟨ρ, heq, .inr ⟨hargs, .inr ⟨.full, ρr, ρ', hrd, hρ, hrest⟩⟩⟩))
        | error => exact .inl (.inr (.inr ⟨ρ, heq, .inr ⟨hargs, .inr ⟨.error, ρr, ρ', hrd, hρ, hrest⟩⟩⟩))
        | eof bs =>
          have wrapBody : ((∃ v, CallMatches result (.ok (some (Plain.resultObs result v))) (.value v) ∧
                srcEval bs (some (Plain.resultObs result v)) ∧ Plain.PrintsResult result v ρ') ∨
              (∃ o, CallMatches result (.ok o) .notValue ∧ srcEval bs o ∧ ReportsMsg .notValue ρ') ∨
              (∃ m, (m = .heap ∨ m = .stack ∨ m = .natOverflow) ∧ ReportsMsg (ofPlain m) ρ') ∨
              ρ' = [] ∨ goesWrong bs) →
              ByteExeOutcomeT srcEval traps goesWrong result D cap args σ := fun hx =>
            .inl (.inr (.inr ⟨ρ, heq, .inr ⟨hargs, .inr ⟨.eof bs, ρr, ρ', hrd, hρ, hx⟩⟩⟩))
          rcases hrest with ⟨v, hobj, hpr⟩ | ⟨hobj, hrep⟩ | ⟨m, hobj, hrep⟩ | ⟨_, hnil⟩ | hstuck
          · obtain ⟨Drv, site, r, k, hr0, hD, hR, hcm⟩ := hobj
            have hre := rootEq hr0; subst hre
            refine wrapBody ?_
            cases result with
            | nat =>
              obtain ⟨hres, hlt⟩ := hcm
              rcases hRefOk bs Drv site k (some (.nat v)) hD hR hres with hse | hgw
              · exact .inl ⟨v, ⟨rfl, hlt⟩, hse, hpr⟩
              · exact .inr (.inr (.inr (.inr hgw)))
            | enum n =>
              obtain ⟨hres, hlt⟩ := hcm
              rcases hRefOk bs Drv site k (some (.ctor v [])) hD hR hres with hse | hgw
              · exact .inl ⟨v, ⟨rfl, hlt⟩, hse, hpr⟩
              · exact .inr (.inr (.inr (.inr hgw)))
          · obtain ⟨Drv, site, r, k, hr0, hD, hR, hcm⟩ := hobj
            have hre := rootEq hr0; subst hre
            refine wrapBody ?_
            cases result with
            | nat =>
              rcases hcm with hres | ⟨o, hres, hne⟩
              · rcases hRefOk bs Drv site k none hD hR hres with hse | hgw
                · exact .inr (.inl ⟨none, .inl rfl, hse, hrep⟩)
                · exact .inr (.inr (.inr (.inr hgw)))
              · rcases hRefOk bs Drv site k (some o) hD hR hres with hse | hgw
                · exact .inr (.inl ⟨some o, .inr ⟨o, rfl, hne⟩, hse, hrep⟩)
                · exact .inr (.inr (.inr (.inr hgw)))
            | enum n =>
              rcases hcm with hres | ⟨o, hres, hne⟩
              · rcases hRefOk bs Drv site k none hD hR hres with hse | hgw
                · exact .inr (.inl ⟨none, .inl rfl, hse, hrep⟩)
                · exact .inr (.inr (.inr (.inr hgw)))
              · rcases hRefOk bs Drv site k (some o) hD hR hres with hse | hgw
                · exact .inr (.inl ⟨some o, .inr ⟨o, rfl, hne⟩, hse, hrep⟩)
                · exact .inr (.inr (.inr (.inr hgw)))
          · obtain ⟨Drv, site, r, k, hr0, hD, hR, hcm⟩ := hobj
            have hre := rootEq hr0; subst hre
            cases m with
            | heap => exact wrapBody (.inr (.inr (.inl ⟨.heap, .inl rfl, hrep⟩)))
            | stack => exact wrapBody (.inr (.inr (.inl ⟨.stack, .inr (.inl rfl), hrep⟩)))
            | natOverflow => exact wrapBody (.inr (.inr (.inl ⟨.natOverflow, .inr (.inr rfl), hrep⟩)))
            | trap =>
              rcases hRefTrap bs Drv site k hD hR hcm with htr | hgw
              · exact .inr ⟨ρ, ρr, ρ', bs, heq, hargs, hrd, hρ, htr, hrep⟩
              · exact wrapBody (.inr (.inr (.inr (.inr hgw))))
            | _ => cases hcm
          · exact wrapBody (.inr (.inr (.inr (.inl hnil))))
          · obtain ⟨Drv, site, r, k, hr0, hD, hR, hcm⟩ := hstuck
            have hre := rootEq hr0; subst hre
            exact wrapBody (.inr (.inr (.inr (.inr (hRefStuck bs Drv site k hD hR hcm)))))

private theorem callBytes_mono_linked (obj : ByteArray) (roots : List Linked.Root)
    (D : Driver) (site : Driver.Site) (r0 : Linked.Root) (bs : List UInt8) :
    ClockMono (callBytes (linkedOf obj roots D site) r0 bs) := by
  refine ClockMono.bind (X86.ObjectEval.call_mono _ _ _ _ _) fun v₀ => ?_
  cases X86.Exe.Bytes.layList (linkedOf obj roots D site).linked.driver v₀.2.bytes bs with
  | none => exact ClockMono.const _
  | some _ => exact ClockMono.bind (X86.ObjectEval.call_mono _ _ _ _ _) fun _ => ClockMono.const _

/-- Shared driver turning any per-call `Behaviour.Refines Eq` into `ByteExeOutcomeT`. -/
private theorem byte_exe_soundT_of_ref
    {src : Src.Program} {checked : Src.Relevance.Checked}
    {view : Nat → Option Obs → Option (Option Obs)}
    {obj : ByteArray} {roots : List Linked.Root} {r0 : Linked.Root}
    {textSize : Nat} {ids : Exe.ByteArrayIds} {pArr pList : Src.Slot}
    {inp : X86.Exe.Input} {ce : X86.Exe.Bytes.Certified inp}
    (hobj : inp.object = obj)
    (hts : ce.checked.plan.placement.textSize = textSize)
    (hroot0 : roots[0]? = some r0)
    (hrm : Plain.PlainRootMatches inp r0)
    (hRef : ∀ (bs : List UInt8) (D : Driver) (site : Driver.Site),
      D.Ok textSize → (D.withSite site).Ok textSize →
      ∃ root vBa,
        (src.roots[0]?.map Prod.snd) = some root ∧
        Recheck.srcByteArray? src ids pArr pList bs = some vBa ∧
        Behaviour.Refines Eq
          (behaviour fun k => (Src.run src k root [vBa]).bind fun v =>
            Sem.viewResult view 0 (srcObsOf src checked v))
          (behaviour fun k => callBytes (linkedOf obj roots D site) r0 bs k))
    {args : List (List Nat)} {s₀ : ByteEval.State} (hload : Loaded ce.checked args s₀)
    {σ : List Sys} (hσ : Trace ce.checked.bytes s₀ σ) :
    ByteExeOutcomeT (srcByteEvalF src checked view ids pArr pList)
      (ByteSourceTraps src checked view ids pArr pList)
      (ByteSourceStuck src checked view ids pArr pList)
      inp.result (fileBase + ce.checked.plan.placement.dataOffset) (inputCap inp.layout) args σ := by
  have hs := byte_shell_sound ce hroot0 hrm hload hσ
  rw [hobj, hts] at hs
  refine ByteShows.refines_exeT hroot0 ?_ ?_ ?_ hs
  · intro bs D site k o hD hR hcall
    obtain ⟨root, vBa, hroot, hvBa, href⟩ := hRef bs D site hD hR
    have hm1 : ClockMono fun k => (Src.run src k root [vBa]).bind fun v =>
        Sem.viewResult view 0 (srcObsOf src checked v) :=
      ClockMono.bind (Src.run_mono src root [vBa]) fun _ => ClockMono.const _
    rcases (refines_backward_triple hm1 (callBytes_mono_linked obj roots D site r0 bs) href).1
        k o hcall with ⟨k', hk'⟩ | ⟨k', hst⟩
    · left
      cases hr : Src.run src k' root [vBa] with
      | ok v =>
        rw [hr, Result.bind_ok] at hk'
        exact ⟨root, vBa, k', v, hroot, hvBa, hr, Sem.viewResult_eq_ok.1 hk'⟩
      | timeout | stuck | trap | resource _ => rw [hr] at hk'; cases hk'
    · right
      exact ⟨root, vBa, k', hroot, hvBa, hst⟩
  · intro bs D site k hD hR hstC
    obtain ⟨root, vBa, hroot, hvBa, href⟩ := hRef bs D site hD hR
    have hm1 : ClockMono fun k => (Src.run src k root [vBa]).bind fun v =>
        Sem.viewResult view 0 (srcObsOf src checked v) :=
      ClockMono.bind (Src.run_mono src root [vBa]) fun _ => ClockMono.const _
    obtain ⟨k', hst⟩ := (refines_backward_triple hm1 (callBytes_mono_linked obj roots D site r0 bs) href).2.1
      k hstC
    exact ⟨root, vBa, k', hroot, hvBa, hst⟩
  · intro bs D site k hD hR htrC
    obtain ⟨root, vBa, hroot, hvBa, href⟩ := hRef bs D site hD hR
    have hm1 : ClockMono fun k => (Src.run src k root [vBa]).bind fun v =>
        Sem.viewResult view 0 (srcObsOf src checked v) :=
      ClockMono.bind (Src.run_mono src root [vBa]) fun _ => ClockMono.const _
    rcases (refines_backward_triple hm1 (callBytes_mono_linked obj roots D site r0 bs) href).2.2
        k htrC with ⟨k', htr⟩ | ⟨k', hst⟩
    · exact .inl ⟨root, vBa, k', hroot, hvBa, htr⟩
    · exact .inr ⟨root, vBa, k', hroot, hvBa, hst⟩

private theorem head_root_ty_eq {cfg : Recheck.Config} {src : Src.Program}
    {cfgP : Cfg.Program} {lowered : Rt.Lowered} {roots : List Recheck.Root} {r : Recheck.Root}
    (hroots : roots = Recheck.rootsOf cfg src cfgP lowered
      ((List.range src.roots.length).zip (src.roots.zip (cfgP.exports.zip lowered.roots))))
    (hhead : roots.head? = some r) :
    (src.roots[0]?).bind (fun p => Recheck.rootTy src cfgP p.2) = r.ty := by
  rw [hroots, List.head?_eq_getElem?] at hhead
  cases hsrL : src.roots with
  | nil => simp [hsrL, Recheck.rootsOf] at hhead
  | cons x xs =>
    cases hceL : cfgP.exports with
    | nil => simp [hsrL, hceL, Recheck.rootsOf] at hhead
    | cons e es =>
      cases hlrL : lowered.roots with
      | nil => simp [hsrL, hceL, hlrL, Recheck.rootsOf] at hhead
      | cons y ys =>
        simp only [hsrL, hceL, hlrL, List.length_cons, List.range_succ_eq_map,
          List.zip_cons_cons, Recheck.rootsOf, List.getElem?_cons_zero, Option.some.injEq] at hhead
        rw [← hhead]; rfl

/-! ## 1. Zero-RC / Immortal `--stdin` (traps reported) -/

theorem byte_exe_soundT {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {a : Recheck.Artifact} (h : Recheck.runBytes cfg P c = .ok a)
    {layout : Layout} {inp : X86.Exe.Input} {ce : X86.Exe.Bytes.Certified inp}
    (hb : Exe.buildBytes a layout = .ok ⟨inp, ce⟩)
    {r : Recheck.Root} {ids : Exe.ByteArrayIds}
    (hhead : a.roots.head? = some r)
    (hids : Exe.rootByteArrayIds? a.src r = some ids)
    (pArr pList : Src.Slot)
    {args : List (List Nat)} {s₀ : ByteEval.State} (hload : Loaded ce.checked args s₀)
    {σ : List Sys} (hσ : Trace ce.checked.bytes s₀ σ) :
    ByteExeOutcomeT (srcByteEvalF a.src a.checked a.front.view ids pArr pList)
      (ByteSourceTraps a.src a.checked a.front.view ids pArr pList)
      (ByteSourceStuck a.src a.checked a.front.view ids pArr pList)
      inp.result (fileBase + ce.checked.plan.placement.dataOffset) (inputCap inp.layout) args σ := by
  obtain ⟨r', hf, hinp⟩ := buildBytes_spec hb
  obtain ⟨hhead', ⟨ids', hids', hlay'⟩, htySpec⟩ := fragmentBytes_spec hf
  have hrEq : r' = r := Option.some.inj (hhead'.symm.trans hhead); subst r'
  have hidsEq : ids' = ids := Option.some.inj (hids'.symm.trans hids); subst ids'
  obtain ⟨fn, sym, -, -, -, -, -, hparams, hsym, hlinked0⟩ := Recheck.runBytes_head_root h hhead
  obtain ⟨hrp1, -⟩ := Recheck.rootByteArrayIds?_spec hids
  obtain ⟨f, -, hsrcF, -, -, -, -, -, hcfgF, hlowF, hroots⟩ := Recheck.runBytes_runLir h
  obtain ⟨-, -, -, -, hemit, -⟩ := Recheck.runBytes_parts h
  have htyEq : (Recheck.rootOf a 0 fn sym).ty = r.ty := by
    show (a.front.src.roots[0]?).bind (fun p => Recheck.rootTy a.front.src a.front.cfg p.2) = r.ty
    rw [show a.front.src = a.src from rfl, show a.front.cfg = a.cfg from rfl, hsrcF, hcfgF]
    exact head_root_ty_eq hroots hhead
  have hrm : Plain.PlainRootMatches inp (Recheck.rootOf a 0 fn sym) :=
    ⟨by show sym = inp.root; rw [← hsym, hinp],
     by show Recheck.cfgParams a.cfg fn = inp.arity; rw [← hparams, hrp1, hinp],
     by rw [htyEq]; exact htySpec⟩
  have hts := byte_textSize_of_emit hemit (by rw [hinp]; rfl) ce
  exact byte_exe_soundT_of_ref (by rw [hinp]) hts hlinked0 hrm
    (fun bs D site hD hR => by
      obtain ⟨fn', sym', vBa, hsrc0', hvBa, -, hlinked0', href⟩ :=
        Recheck.sound_bytes_at h hhead hids hlay' hD hR pArr pList bs
      have hreq : Recheck.rootOf a 0 fn' sym' = Recheck.rootOf a 0 fn sym :=
        Option.some.inj (hlinked0'.symm.trans hlinked0)
      rw [hreq] at href
      exact ⟨r.const, vBa, by simp [hsrc0'], hvBa, href⟩)
    hload hσ

/-! ## 2. Plain-RC `--stdin` (both array-using and array-free, traps reported) -/

namespace Rc

theorem byte_exe_soundT {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.RcReplay.Cert} {ll : Rt.Rc.Array.ListLayout}
    {a : Recheck.RcReplay.Artifact} (h : Recheck.RcReplay.runUnifiedBytes cfg P c ll = .ok a)
    {art : Recheck.Artifact}
    (hsrcEq : art.src = a.front.src) (hchEq : art.checked = a.front.checked)
    (hcfgEq : art.cfg = a.front.cfg.base) (hrootsEq : art.roots = a.roots)
    (hobjEq : art.object = a.backend.object)
    {layout : Layout} {inp : X86.Exe.Input} {ce : X86.Exe.Bytes.Certified inp}
    (hb : (if a.front.fir.hasArrPrim then Exe.buildBytesArr art layout
      else Exe.buildBytes art layout) = .ok ⟨inp, ce⟩)
    {r : Recheck.Root} {ids : Exe.ByteArrayIds}
    (hhead : a.roots.head? = some r)
    (hids : Exe.rootByteArrayIds? a.front.src r = some ids)
    (pArr pList : Src.Slot)
    {args : List (List Nat)} {s₀ : ByteEval.State} (hload : Loaded ce.checked args s₀)
    {σ : List Sys} (hσ : Trace ce.checked.bytes s₀ σ) :
    ByteExeOutcomeT (srcByteEvalF a.front.src a.front.checked a.front.view ids pArr pList)
      (ByteSourceTraps a.front.src a.front.checked a.front.view ids pArr pList)
      (ByteSourceStuck a.front.src a.front.checked a.front.view ids pArr pList)
      inp.result (fileBase + ce.checked.plan.placement.dataOffset) (inputCap inp.layout) args σ := by
  have ⟨hinp, hlay', htySpec⟩ :
      inp = { object := art.object, root := r.symbol, arity := 1, result := inp.result, layout } ∧
      (if a.front.fir.hasArrPrim then Exe.byteArrLayoutOk art ids else Exe.byteListLayoutOk art ids) = true ∧
      match (generalizing := false) inp.result with
      | .nat => ∃ sig, r.ty = some (sig, .nat)
      | .enum n => ∃ sig idx ctors, r.ty = some (sig, .ind idx) ∧
          sig.inds[idx]? = some ctors ∧ ctors.length = n ∧ ctors.all List.isEmpty = true := by
    cases harr : a.front.fir.hasArrPrim with
    | true =>
      simp only [harr, ↓reduceIte] at hb ⊢
      obtain ⟨r', hf, hinp⟩ := buildBytesArr_spec hb
      obtain ⟨hhead', ⟨ids', hids', hlay'⟩, htySpec⟩ := fragmentBytesArr_spec hf
      rw [hrootsEq] at hhead'
      have hrEq : r' = r := Option.some.inj (hhead'.symm.trans hhead); subst r'
      rw [hsrcEq] at hids'
      have hidsEq : ids' = ids := Option.some.inj (hids'.symm.trans hids); subst ids'
      exact ⟨hinp, hlay', htySpec⟩
    | false =>
      simp only [harr, Bool.false_eq_true, ↓reduceIte] at hb ⊢
      obtain ⟨r', hf, hinp⟩ := buildBytes_spec hb
      obtain ⟨hhead', ⟨ids', hids', hlay'⟩, htySpec⟩ := fragmentBytes_spec hf
      rw [hrootsEq] at hhead'
      have hrEq : r' = r := Option.some.inj (hhead'.symm.trans hhead); subst r'
      rw [hsrcEq] at hids'
      have hidsEq : ids' = ids := Option.some.inj (hids'.symm.trans hids); subst ids'
      exact ⟨hinp, hlay', htySpec⟩
  obtain ⟨fn, sym, -, -, -, -, -, hparams, hsym, hlinked0⟩ := Recheck.RcReplay.runUnifiedBytes_head_root h hhead
  obtain ⟨hrp1, -⟩ := Recheck.rootByteArrayIds?_spec hids
  obtain ⟨-, _, _, _, _, -, -, -, hemit, -⟩ := Recheck.RcReplay.runUnifiedBytes_parts h
  have htyEq : (Recheck.RcReplay.rootOf a 0 fn sym).ty = r.ty :=
    head_root_ty_eq (Recheck.RcReplay.runUnifiedBytes_roots h) hhead
  have hrm : Plain.PlainRootMatches inp (Recheck.RcReplay.rootOf a 0 fn sym) :=
    ⟨by show sym = inp.root; rw [← hsym, hinp],
     by show Recheck.cfgParams a.front.cfg.base fn = inp.arity; rw [← hparams, hrp1, hinp],
     by rw [htyEq]; exact htySpec⟩
  have hts := byte_textSize_of_emit hemit (by rw [hinp, hobjEq]) ce
  exact byte_exe_soundT_of_ref (by rw [hinp, hobjEq]) hts hlinked0 hrm
    (fun bs D site hD hR => by
      obtain ⟨fn', sym', vBa, hsrc0', hvBa, -, hlinked0', href⟩ :=
        Recheck.RcReplay.soundUnified_bytes_at h hhead hids hsrcEq hchEq hcfgEq hlay' hD hR pArr pList bs
      have hreq : Recheck.RcReplay.rootOf a 0 fn' sym' = Recheck.RcReplay.rootOf a 0 fn sym :=
        Option.some.inj (hlinked0'.symm.trans hlinked0)
      rw [hreq] at href
      exact ⟨r.const, vBa, by simp [hsrc0'], hvBa, href⟩)
    hload hσ

end Rc

/-! ## 3. Zero-RC / Immortal `--opt --stdin` (traps reported) -/

namespace Opt

theorem byte_exe_soundT {cfg : Recheck.Config} {P : Src.Program}
    {cert : Recheck.OptReplay.OptReplayCert} {a : Recheck.OptReplay.OptArtifact}
    (h : Recheck.OptReplay.runOptBytes cfg P cert = .ok a)
    {layout : Layout} {inp : X86.Exe.Input} {ce : X86.Exe.Bytes.Certified inp}
    (hb : Exe.buildBytes a.toRecheckArtifact layout = .ok ⟨inp, ce⟩)
    {r : Recheck.Root} {ids : Exe.ByteArrayIds}
    (hhead : a.roots.head? = some r)
    (hids : Exe.rootByteArrayIds? a.front.src r = some ids)
    (pArr pList : Src.Slot)
    {args : List (List Nat)} {s₀ : ByteEval.State} (hload : Loaded ce.checked args s₀)
    {σ : List Sys} (hσ : Trace ce.checked.bytes s₀ σ) :
    ByteExeOutcomeT (srcByteEvalF a.front.src a.front.checked a.front.view ids pArr pList)
      (ByteSourceTraps a.front.src a.front.checked a.front.view ids pArr pList)
      (ByteSourceStuck a.front.src a.front.checked a.front.view ids pArr pList)
      inp.result (fileBase + ce.checked.plan.placement.dataOffset) (inputCap inp.layout) args σ := by
  obtain ⟨r', hf, hinp⟩ := buildBytes_spec hb
  obtain ⟨hhead', ⟨ids', hids', hlay'⟩, htySpec⟩ := fragmentBytes_spec hf
  have hrEq : r' = r := Option.some.inj (hhead'.symm.trans hhead); subst r'
  have hidsEq : ids' = ids := Option.some.inj (hids'.symm.trans hids); subst ids'
  obtain ⟨fn, sym, -, -, -, -, -, hparams, hsym, hlinked0⟩ := Recheck.OptReplay.runOptBytes_head_root h hhead
  obtain ⟨hrp1, -⟩ := Recheck.rootByteArrayIds?_spec hids
  obtain ⟨-, -, -, -, hemit, -, hroots⟩ := Recheck.OptReplay.runOptBytes_parts h
  have htyEq : (Recheck.OptReplay.optBytesRootOf a 0 fn sym).ty = r.ty :=
    head_root_ty_eq hroots hhead
  have hrm : Plain.PlainRootMatches inp (Recheck.OptReplay.optBytesRootOf a 0 fn sym) :=
    ⟨by show sym = inp.root; rw [← hsym, hinp],
     by show Recheck.cfgParams a.front.cfg fn = inp.arity; rw [← hparams, hrp1, hinp],
     by rw [htyEq]; exact htySpec⟩
  have hts := byte_textSize_of_emit hemit (by rw [hinp]; rfl) ce
  exact byte_exe_soundT_of_ref (by rw [hinp]) hts hlinked0 hrm
    (fun bs D site hD hR => by
      obtain ⟨fn', sym', vBa, hsrc0', hvBa, -, hlinked0', href⟩ :=
        Recheck.OptReplay.soundOpt_bytes_at h hhead hids hlay' hD hR pArr pList bs
      have hreq : Recheck.OptReplay.optBytesRootOf a 0 fn' sym' =
          Recheck.OptReplay.optBytesRootOf a 0 fn sym :=
        Option.some.inj (hlinked0'.symm.trans hlinked0)
      rw [hreq] at href
      exact ⟨r.const, vBa, by simp [hsrc0'], hvBa, href⟩)
    hload hσ

end Opt

/-! ## 4. Plain-RC `--opt --stdin` (both array-using and array-free, traps reported) -/

namespace RcOpt

theorem byte_exe_soundT {cfg : Recheck.Config} {P : Src.Program}
    {cert : Recheck.OptReplay.RcOptReplayCert} {a : Recheck.OptReplay.RcOptArtifact}
    (h : Recheck.OptReplay.runOptRcBytes cfg P cert = .ok a)
    {layout : Layout} {inp : X86.Exe.Input} {ce : X86.Exe.Bytes.Certified inp}
    (hb : (if a.front.fir.hasArrPrim then Exe.buildBytesArr a.toRecheckArtifact layout
      else Exe.buildBytes a.toRecheckArtifact layout) = .ok ⟨inp, ce⟩)
    {r : Recheck.Root} {ids : Exe.ByteArrayIds}
    (hhead : a.roots.head? = some r)
    (hids : Exe.rootByteArrayIds? a.front.src r = some ids)
    (pArr pList : Src.Slot)
    {args : List (List Nat)} {s₀ : ByteEval.State} (hload : Loaded ce.checked args s₀)
    {σ : List Sys} (hσ : Trace ce.checked.bytes s₀ σ) :
    ByteExeOutcomeT (srcByteEvalF a.front.src a.front.checked a.front.view ids pArr pList)
      (ByteSourceTraps a.front.src a.front.checked a.front.view ids pArr pList)
      (ByteSourceStuck a.front.src a.front.checked a.front.view ids pArr pList)
      inp.result (fileBase + ce.checked.plan.placement.dataOffset) (inputCap inp.layout) args σ := by
  have ⟨hinp, hlay', htySpec⟩ :
      inp = { object := a.backend.object, root := r.symbol, arity := 1, result := inp.result, layout } ∧
      (if a.front.fir.hasArrPrim then Exe.byteArrLayoutOk a.toRecheckArtifact ids
        else Exe.byteListLayoutOk a.toRecheckArtifact ids) = true ∧
      match (generalizing := false) inp.result with
      | .nat => ∃ sig, r.ty = some (sig, .nat)
      | .enum n => ∃ sig idx ctors, r.ty = some (sig, .ind idx) ∧
          sig.inds[idx]? = some ctors ∧ ctors.length = n ∧ ctors.all List.isEmpty = true := by
    cases harr : a.front.fir.hasArrPrim with
    | true =>
      simp only [harr, ↓reduceIte] at hb ⊢
      obtain ⟨r', hf, hinp⟩ := buildBytesArr_spec hb
      obtain ⟨hhead', ⟨ids', hids', hlay'⟩, htySpec⟩ := fragmentBytesArr_spec hf
      have hrEq : r' = r := Option.some.inj (hhead'.symm.trans hhead); subst r'
      have hidsEq : ids' = ids := Option.some.inj (hids'.symm.trans hids); subst ids'
      exact ⟨hinp, hlay', htySpec⟩
    | false =>
      simp only [harr, Bool.false_eq_true, ↓reduceIte] at hb ⊢
      obtain ⟨r', hf, hinp⟩ := buildBytes_spec hb
      obtain ⟨hhead', ⟨ids', hids', hlay'⟩, htySpec⟩ := fragmentBytes_spec hf
      have hrEq : r' = r := Option.some.inj (hhead'.symm.trans hhead); subst r'
      have hidsEq : ids' = ids := Option.some.inj (hids'.symm.trans hids); subst ids'
      exact ⟨hinp, hlay', htySpec⟩
  obtain ⟨fn, sym, -, -, -, -, -, hparams, hsym, hlinked0⟩ := Recheck.OptReplay.runOptRcBytes_head_root h hhead
  obtain ⟨hrp1, -⟩ := Recheck.rootByteArrayIds?_spec hids
  obtain ⟨-, _, _, -, -, -, -, hemit, -, hroots⟩ := Recheck.OptReplay.runOptRcBytes_parts h
  have htyEq : (Recheck.OptReplay.rcOptBytesRootOf a 0 fn sym).ty = r.ty :=
    head_root_ty_eq hroots hhead
  have hrm : Plain.PlainRootMatches inp (Recheck.OptReplay.rcOptBytesRootOf a 0 fn sym) :=
    ⟨by show sym = inp.root; rw [← hsym, hinp],
     by show Recheck.cfgParams a.front.cfg.base fn = inp.arity; rw [← hparams, hrp1, hinp],
     by rw [htyEq]; exact htySpec⟩
  have hts := byte_textSize_of_emit hemit (by rw [hinp]) ce
  exact byte_exe_soundT_of_ref (by rw [hinp]) hts hlinked0 hrm
    (fun bs D site hD hR => by
      obtain ⟨fn', sym', vBa, hsrc0', hvBa, -, hlinked0', href⟩ :=
        Recheck.OptReplay.soundOptRc_bytes_at h hhead hids hlay' hD hR pArr pList bs
      have hreq : Recheck.OptReplay.rcOptBytesRootOf a 0 fn' sym' =
          Recheck.OptReplay.rcOptBytesRootOf a 0 fn sym :=
        Option.some.inj (hlinked0'.symm.trans hlinked0)
      rw [hreq] at href
      exact ⟨r.const, vBa, by simp [hsrc0'], hvBa, href⟩)
    hload hσ

end RcOpt

/-! ## 5. End-to-End Certified Standard-Input Executable Theorem (All 4 Replay Paths) -/

private theorem toRecheckArtifactBytes_fields {c : Recheck.RcReplay.Cert}
    {rcArt : Recheck.RcReplay.Artifact} {a : Recheck.Artifact}
    (h : rcArt.toRecheckArtifactBytes c = .ok a) :
    a.src = rcArt.front.src ∧ a.checked = rcArt.front.checked ∧
    a.cfg = rcArt.front.cfg.base ∧ a.fir = rcArt.front.fir ∧
    a.roots = rcArt.roots ∧ a.object = rcArt.backend.object := by
  unfold Recheck.RcReplay.Artifact.toRecheckArtifactBytes at h
  cases hw : Recheck.RcReplay.wrapBytesProgram rcArt.front with
  | none => simp [hw] at h
  | some p =>
    simp only [hw, bind, Except.bind, Except.mapError] at h
    cases hs : Xv.Select.selectFor rcArt.isa p.1 with
    | error _ => simp [hs] at h
    | ok xv =>
      simp only [hs] at h
      cases ha : Xv.Alloc.applyProgram xv c.base.alloc with
      | error _ => simp [ha] at h
      | ok xl =>
        simp only [ha, pure, Except.pure, Except.ok.injEq] at h
        subst h
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **End-to-end certified standard-input executable theorem (`ixcc verify-exe` → x86-64 process):**
from raw certified `.ix.cert` (Mode `0x01` OR Mode `0x02`) standard-input executable bytes
accepted by `Exe.Cert.verifyExeBytesStdin`, establishes simultaneously across ALL four certified
replay paths (zero-RC/immortal, plain-RC, zero-RC `--opt`, and plain-RC `--opt`, both
native-array and cons-list layouts):
1. Pure-logical `KF-4` seed-closure kernel acceptance, `tableRestrictsDefault`, and `N5`
   `checkClosureModes` (`StdinReplayAccepted`);
2. Hardened `.ix.cert` ELF64 trailer invariants (`zeroShdr` core equality, strict `0xCC` RX
   page-tail trap sled, `checkTrailer`);
3. For EVERY finite trace of the verified core executable `ce.checked.bytes` from
   `Process.Loaded`, the trace satisfies `ByteExeOutcomeT` against the verified source and
   readback view (traps reported, stuck source the ONLY escape). -/
theorem verifyExeBytesStdin_exe_sound {exeBytes : ByteArray} {extEnv? extEq? : Option ByteArray}
    {v : Exe.Cert.VerifiedExe}
    (h : Exe.Cert.verifyExeBytesStdin exeBytes extEnv? extEq? Src.KernelFront.defaultLimits = .ok v) :
    ∃ (payloadBytes : ByteArray) (payload : X86.Exe.Cert.Payload) (inp : Recheck.Input)
      (rc : Recheck.RouteCert) (a : Recheck.Artifact) (r : Recheck.Root) (ids : Exe.ByteArrayIds)
      (inpExe : X86.Exe.Input) (ce : X86.Exe.Bytes.Certified inpExe)
      (view : Nat → Option Obs → Option (Option Obs)),
      let selCfg : Recheck.Config :=
        { names := payload.rootNames, isa := some (if payload.isaV3 then .modern else .base) }
      let cfg : Recheck.Config := Recheck.Config.forInput selCfg inp
      v.exeKind = .bytes ∧
      Recheck.RouteCert.ofBytesAt payload.route payload.certBytes = .ok rc ∧
      Exe.Cert.StdinReplayAccepted cfg inp v.claim rc a Src.KernelFront.defaultLimits ∧
      Exe.buildBytesFor a v.layout (allowArr := v.claim.policy == .plainRc) = .ok ⟨inpExe, ce⟩ ∧
      a.roots.head? = some r ∧
      Exe.rootByteArrayIds? a.src r = some ids ∧
      X86.Exe.Cert.zeroShdr (exeBytes.extract 0 ce.checked.bytes.size) = ce.checked.bytes ∧
      (∀ i, ce.checked.bytes.size ≤ i → i < alignUp ce.checked.bytes.size X86.Exe.Cert.certPageSize →
        exeBytes.data[i]? = some X86.Exe.Cert.trapByte) ∧
      X86.Exe.Cert.checkTrailer ce.checked.bytes payloadBytes exeBytes = true ∧
      (∀ (pArr pList : Src.Slot) {args : List (List Nat)} {s₀ : ByteEval.State},
        Loaded ce.checked args s₀ →
        ∀ {σ : List Sys}, Trace ce.checked.bytes s₀ σ →
          ByteExeOutcomeT (srcByteEvalF a.src a.checked view ids pArr pList)
            (ByteSourceTraps a.src a.checked view ids pArr pList)
            (ByteSourceStuck a.src a.checked view ids pArr pList)
            inpExe.result (fileBase + ce.checked.plan.placement.dataOffset)
            (inputCap inpExe.layout) args σ) := by
  obtain ⟨payloadBytes, payload, _, _, rc, inp, a, inpExe, ce,
    hkind, -, -, -, ⟨hdec, -⟩, -, -, hrep, hbuild, hchk, hcore, hsled, -, -⟩ :=
    Exe.Cert.verifyExeBytesStdin_sound h
  have hbuild' := hbuild
  unfold Exe.buildBytesFor at hbuild'
  have ⟨r, hhead, ids, hids⟩ :
      ∃ r, a.roots.head? = some r ∧ ∃ ids, Exe.rootByteArrayIds? a.src r = some ids := by
    cases ha : (v.claim.policy == .plainRc) && a.fir.hasArrPrim with
    | true =>
      simp only [ha, ↓reduceIte] at hbuild'
      obtain ⟨r, hf, -⟩ := buildBytesArr_spec hbuild'
      obtain ⟨hhead, ⟨ids, hids, -⟩, -⟩ := fragmentBytesArr_spec hf
      exact ⟨r, hhead, ids, hids⟩
    | false =>
      simp only [ha, Bool.false_eq_true, ↓reduceIte] at hbuild'
      obtain ⟨r, hf, -⟩ := buildBytes_spec hbuild'
      obtain ⟨hhead, ⟨ids, hids, -⟩, -⟩ := fragmentBytes_spec hf
      exact ⟨r, hhead, ids, hids⟩
  cases hrep with
  | immortalZero cert cl hpol hcert hacc hrest hmod hrel hrun hfld =>
    have hnotPlain : (v.claim.policy == .plainRc) = false := by
      rcases hpol with hp | hp <;> rw [hp] <;> rfl
    have hbuild0 : Exe.buildBytes a v.layout = .ok ⟨inpExe, ce⟩ := by
      simpa [hnotPlain] using hbuild'
    exact ⟨payloadBytes, payload, inp, rc, a, r, ids, inpExe, ce, a.front.view,
      hkind, hdec, .immortalZero cert cl hpol hcert hacc hrest hmod hrel hrun hfld,
      hbuild, hhead, hids, hcore, hsled, hchk,
      fun pArr pList {_} {_} hload {_} hσ =>
        byte_exe_soundT hrun hbuild0 hhead hids pArr pList hload hσ⟩
  | plainRc cert cl rcArt hpol hcert hacc hrest hmod hrel hrun hto hfld =>
    obtain ⟨hsrc, hch, hcfg, hfir, hroots, hobj⟩ := toRecheckArtifactBytes_fields hto
    have hPlain : (v.claim.policy == .plainRc) = true := by rw [hpol]; rfl
    have hbuildRc : (if rcArt.front.fir.hasArrPrim then Exe.buildBytesArr a v.layout
        else Exe.buildBytes a v.layout) = .ok ⟨inpExe, ce⟩ := by
      simpa [hPlain, hfir] using hbuild'
    refine ⟨payloadBytes, payload, inp, rc, a, r, ids, inpExe, ce, rcArt.front.view,
      hkind, hdec, .plainRc cert cl rcArt hpol hcert hacc hrest hmod hrel hrun hto hfld,
      hbuild, hhead, hids, hcore, hsled, hchk, fun pArr pList {_} {_} hload {_} hσ => ?_⟩
    rw [hsrc, hch]
    exact Rc.byte_exe_soundT hrun hsrc hch hcfg hroots hobj hbuildRc
      (hroots ▸ hhead) (hsrc ▸ hids) pArr pList hload hσ
  | zeroOpt cert cl optArt hpol hcert hacc hrest hmod hrel hrun haEq hfld =>
    subst haEq
    have hnotPlain : (v.claim.policy == .plainRc) = false := by
      rcases hpol with hp | hp <;> rw [hp] <;> rfl
    have hbuild0 : Exe.buildBytes optArt.toRecheckArtifact v.layout = .ok ⟨inpExe, ce⟩ := by
      simpa [hnotPlain] using hbuild'
    exact ⟨payloadBytes, payload, inp, rc, optArt.toRecheckArtifact, r, ids, inpExe, ce,
      optArt.front.view, hkind, hdec,
      .zeroOpt cert cl optArt hpol hcert hacc hrest hmod hrel hrun rfl hfld,
      hbuild, hhead, hids, hcore, hsled, hchk,
      fun pArr pList {_} {_} hload {_} hσ =>
        Opt.byte_exe_soundT hrun hbuild0 hhead hids pArr pList hload hσ⟩
  | plainRcOpt cert cl rcOptArt hpol hcert hacc hrest hmod hrel hrun haEq hfld =>
    subst haEq
    have hPlain : (v.claim.policy == .plainRc) = true := by rw [hpol]; rfl
    have hfirOpt : rcOptArt.toRecheckArtifact.fir = rcOptArt.front.fir := rfl
    have hbuildRc : (if rcOptArt.front.fir.hasArrPrim then Exe.buildBytesArr rcOptArt.toRecheckArtifact v.layout
        else Exe.buildBytes rcOptArt.toRecheckArtifact v.layout) = .ok ⟨inpExe, ce⟩ := by
      simpa [hPlain, hfirOpt] using hbuild'
    exact ⟨payloadBytes, payload, inp, rc, rcOptArt.toRecheckArtifact, r, ids, inpExe, ce,
      rcOptArt.front.view, hkind, hdec,
      .plainRcOpt cert cl rcOptArt hpol hcert hacc hrest hmod hrel hrun rfl hfld,
      hbuild, hhead, hids, hcore, hsled, hchk,
      fun pArr pList {_} {_} hload {_} hσ =>
        RcOpt.byte_exe_soundT hrun hbuildRc hhead hids pArr pList hload hσ⟩

end IxCC.Exe.Bytes

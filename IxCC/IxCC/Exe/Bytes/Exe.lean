import IxCC.Exe.Plain.Exe
import IxCC.Recheck.Proof.ByteFront
import IxCC.X86.Exe.Bytes.Proof.Main

/-! # End-to-End Standard-Input Executable & Certified-Executable Theorems

Composes the standard-input `--exe --stdin` shell theorem
(`X86.Exe.Bytes.byte_shell_sound`) with the per-call byte-input compiler
refinement theorem (`Recheck.sound_bytes_at`), and lifts
`Exe.Cert.verifyExeBytesStdin_sound` all the way to x86-64 process execution:

- `Exe.Bytes.fragmentBytes_spec`, `Exe.Bytes.buildBytes_spec`
- `Exe.Bytes.ByteExeOutcome`, `Exe.Bytes.ByteShows.refines_exe`
- `Exe.Bytes.byte_exe_sound`
- `Exe.Bytes.verifyExeBytesStdin_exe_sound`
-/

set_option autoImplicit false

namespace IxCC.Exe.Bytes

open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.Process
open IxCC.X86.Exe.Bytes
open IxCC.Sem (Result Behaviour ClockMono Obs behaviour)

/-! ## Fragment & Builder Specs -/

/-- What `Exe.fragmentBytes` ensures about the first root, its `ByteArray`
layout, and its result kind. -/
theorem fragmentBytes_spec {a : Recheck.Artifact} {r : Recheck.Root} {result : ResultKind}
    (hf : Exe.fragmentBytes a = .ok (r, result)) :
    a.roots.head? = some r ∧
    (∃ ids, Exe.rootByteArrayIds? a.src r = some ids ∧ Exe.byteListLayoutOk a ids = true) ∧
    match (generalizing := false) result with
    | .nat => ∃ sig, r.ty = some (sig, .nat)
    | .enum n => ∃ sig idx ctors, r.ty = some (sig, .ind idx) ∧
        sig.inds[idx]? = some ctors ∧ ctors.length = n ∧ ctors.all List.isEmpty = true := by
  unfold Exe.fragmentBytes at hf
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hf
  cases hr : a.roots.head? with
  | none => simp [hr] at hf
  | some root =>
    simp only [hr] at hf
    cases hids : Exe.rootByteArrayIds? a.src root with
    | none => simp [hids] at hf
    | some ids =>
      simp only [hids] at hf
      cases hlay : Exe.byteListLayoutOk a ids with
      | false => simp [hlay] at hf
      | true =>
        simp only [hlay, ↓reduceIte] at hf
        cases hty : root.ty with
        | none => simp [hty] at hf
        | some st =>
          rcases st with ⟨sig, ty⟩
          cases ty with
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

/-- What `Exe.buildBytes` ensures about `inp` and `ce`. -/
theorem buildBytes_spec {a : Recheck.Artifact} {layout : Layout}
    {inp : X86.Exe.Input} {ce : X86.Exe.Bytes.Certified inp}
    (hb : Exe.buildBytes a layout = .ok ⟨inp, ce⟩) :
    ∃ r, Exe.fragmentBytes a = .ok (r, inp.result) ∧
      inp = { object := a.object, root := r.symbol, arity := 1, result := inp.result, layout } := by
  unfold Exe.buildBytes at hb
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hb
  cases hf : Exe.fragmentBytes a with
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

/-- The text size embedded in a standard-input `Certified` executable equals the
encoded text size of the backend artifact. -/
theorem byte_textSize_of_emit {xl : Xv.LProgram} {bcfg : Backend.Config} {b : Backend.Artifact}
    (hemit : Backend.emit xl bcfg = .ok b) {inp : X86.Exe.Input}
    (hobj : inp.object = b.object) (ce : X86.Exe.Bytes.Certified inp) :
    ce.checked.plan.placement.textSize = b.encoded.text.size := by
  obtain ⟨input, he⟩ := Backend.emit_parts hemit
  have ht := he.object.text
  rw [he.encoded] at ht
  obtain ⟨parsed, hp, hsize, -⟩ := (byteFileFacts ce).text
  have hpt : ELFRead.text? b.object = some parsed.text := by simp [ELFRead.text?, ← hobj, hp]
  rw [ht] at hpt
  rw [← hsize, ← Option.some.inj hpt]

/-! ## Source-level observable outcome for standard-input `--exe --stdin` -/

/-- Source evaluation of root 0 on `bs : List UInt8` (wrapped at parameter slots
`pArr`, `pList`), viewed through `a.front.view 0`. -/
def srcByteEval (a : Recheck.Artifact) (ids : Exe.ByteArrayIds) (pArr pList : Src.Slot)
    (bs : List UInt8) (o : Option Obs) : Prop :=
  ∃ root vBa k v,
    (a.src.roots[0]?.map Prod.snd) = some root ∧
    Recheck.srcByteArray? a.src ids pArr pList bs = some vBa ∧
    Src.run a.src k root [vBa] = .ok v ∧
    a.front.view 0 (Recheck.srcObs a v) = some o

/-- Root 0 goes wrong on `bs : List UInt8` (traps, gets stuck, or returns a
value rejected by `a.front.view 0`). -/
def ByteGoesWrong (a : Recheck.Artifact) (ids : Exe.ByteArrayIds) (pArr pList : Src.Slot)
    (bs : List UInt8) : Prop :=
  ∃ root vBa k,
    (a.src.roots[0]?.map Prod.snd) = some root ∧
    Recheck.srcByteArray? a.src ids pArr pList bs = some vBa ∧
    ((Src.run a.src k root [vBa]).bind fun v =>
      Sem.viewResult a.front.view 0 (Recheck.srcObs a v)).GoesWrong

/-- **Source-level observable outcome of a standard-input `--exe --stdin` process**:
every finite system-call trace `σ` from `Process.Loaded` is either:
- a confinement refusal (`ByteRefused`),
- a prefix of `startedB D`, or
- `startedB D ++ ρ` where:
  - `ReportsMsg .count ρ` (wrong argc), or
  - `args = []` and either:
    - `ρ` is a prefix of a stdin read sequence (`ReadsTo cap []`), or
    - `ρ = ρr ++ ρ'` where `ReadsTo cap [] out ρr` and:
      - `.full` → `ReportsMsg .tooLarge ρ'`
      - `.error` → `ReportsMsg .readFail ρ'`
      - `.eof bs` → either:
        - source evaluates to `some (Plain.resultObs result v)` and `PrintsResult result v ρ'`,
        - source evaluates to a non-matching observation `o` and `ReportsMsg .notValue ρ'`,
        - a resource exhaustion report (`.heap`, `.stack`, or `.natOverflow`),
        - `ρ' = []` (timeout / stopped before output), or
        - `goesWrong bs`. -/
def ByteExeOutcome (srcEval : List UInt8 → Option Obs → Prop) (goesWrong : List UInt8 → Prop)
    (result : ResultKind) (D cap : Nat) (args : List (List Nat)) (σ : List Sys) : Prop :=
  ByteRefused D σ ∨
  σ <+: startedB D ∨
  ∃ ρ, σ = startedB D ++ ρ ∧
    (ReportsMsg .count ρ ∨
     args = [] ∧
      ((∃ out ρr, ReadsTo cap [] out ρr ∧ ρ <+: ρr) ∨
       ∃ out ρr ρ', ReadsTo cap [] out ρr ∧ ρ = ρr ++ ρ' ∧
        match out with
        | .full => ReportsMsg .tooLarge ρ'
        | .error => ReportsMsg .readFail ρ'
        | .eof bs =>
          (∃ v, CallMatches result (.ok (some (Plain.resultObs result v))) (.value v) ∧
                srcEval bs (some (Plain.resultObs result v)) ∧ Plain.PrintsResult result v ρ') ∨
          (∃ o, CallMatches result (.ok o) .notValue ∧ srcEval bs o ∧ ReportsMsg .notValue ρ') ∨
          (∃ m, (m = .heap ∨ m = .stack ∨ m = .natOverflow) ∧ ReportsMsg (ofPlain m) ρ') ∨
          ρ' = [] ∨
          goesWrong bs))

private theorem behaviour_ne_diverges_inv {α : Type} {c : Nat → Result α} (hc : ClockMono c)
    {b : Behaviour α} (hb : behaviour c = b) (hne : b ≠ .diverges) :
    ∃ k, c k ≠ .timeout ∧ (c k).toBehaviour = b := by
  have hex : ∃ k, c k ≠ .timeout := Classical.byContradiction fun h => by
    have hall : ∀ k, c k = .timeout := fun k => Classical.byContradiction fun hk => h ⟨k, hk⟩
    rw [Sem.behaviour_of_forall_timeout hall] at hb
    exact hne hb.symm
  obtain ⟨k, hk⟩ := hex
  refine ⟨k, hk, ?_⟩
  rw [← Sem.behaviour_of_ne_timeout hc hk, hb]

/-- Extracting source-level `ok` and `GoesWrong` consequences from a
`Behaviour.Refines Eq` between viewed `Src.run` and `callBytes`. -/
private theorem refines_ok_or_wrong {c₁ : Nat → Result (Option Obs)} {c₂ : Nat → Result (Option Obs)}
    (h₁ : ClockMono c₁) (h₂ : ClockMono c₂)
    (href : Behaviour.Refines Eq (behaviour c₁) (behaviour c₂)) :
    (∀ k o, c₂ k = .ok o → (∃ k', c₁ k' = .ok o) ∨ (∃ k', (c₁ k').GoesWrong)) ∧
    (∀ k, (c₂ k).GoesWrong → ∃ k', (c₁ k').GoesWrong) := by
  constructor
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
        obtain ⟨k', -, hk'⟩ := behaviour_ne_diverges_inv h₁ h₁b (by simp)
        cases hck : c₁ k' with
        | ok o'' => rw [hck] at hk'; cases hk'; exact .inl ⟨k', hck⟩
        | _ => rw [hck] at hk'; cases hk'
    | stuck =>
      obtain ⟨k', -, hk'⟩ := behaviour_ne_diverges_inv h₁ h₁b (by simp)
      cases hck : c₁ k' with
      | stuck => exact .inr ⟨k', by rw [hck]; exact Result.goesWrong_stuck⟩
      | _ => rw [hck] at hk'; cases hk'
    | diverges => rw [h₁b] at href; cases href
    | trap => rw [h₁b] at href; cases href
    | resource _ => rw [h₁b] at href; cases href
  · intro k hgw
    have hne : c₂ k ≠ .timeout := fun h => by simp [h] at hgw
    have hb₂ : behaviour c₂ = (c₂ k).toBehaviour := Sem.behaviour_of_ne_timeout h₂ hne
    rw [hb₂] at href
    cases hc₂ : c₂ k with
    | trap =>
      rw [hc₂] at href
      cases h₁b : behaviour c₁ with
      | trap =>
        obtain ⟨k', -, hk'⟩ := behaviour_ne_diverges_inv h₁ h₁b (by simp)
        cases hck : c₁ k' with
        | trap => exact ⟨k', by rw [hck]; exact Result.goesWrong_trap⟩
        | _ => rw [hck] at hk'; cases hk'
      | stuck =>
        obtain ⟨k', -, hk'⟩ := behaviour_ne_diverges_inv h₁ h₁b (by simp)
        cases hck : c₁ k' with
        | stuck => exact ⟨k', by rw [hck]; exact Result.goesWrong_stuck⟩
        | _ => rw [hck] at hk'; cases hk'
      | terminates _ => rw [h₁b] at href; cases href
      | diverges => rw [h₁b] at href; cases href
      | resource _ => rw [h₁b] at href; cases href
    | stuck =>
      rw [hc₂] at href
      cases h₁b : behaviour c₁ with
      | stuck =>
        obtain ⟨k', -, hk'⟩ := behaviour_ne_diverges_inv h₁ h₁b (by simp)
        cases hck : c₁ k' with
        | stuck => exact ⟨k', by rw [hck]; exact Result.goesWrong_stuck⟩
        | _ => rw [hck] at hk'; cases hk'
      | terminates _ => rw [h₁b] at href; cases href
      | diverges => rw [h₁b] at href; cases href
      | trap => rw [h₁b] at href; cases href
      | resource _ => rw [h₁b] at href; cases href
    | ok _ => simp [hc₂] at hgw
    | timeout => simp [hc₂] at hgw
    | resource _ => simp [hc₂] at hgw

/-- Lift `ByteShows` over `objByteCall` to `ByteExeOutcome` via any per-call
two-site refinement theorem (`Recheck.sound_bytes_at`). -/
theorem ByteShows.refines_exe
    {obj : ByteArray} {roots : List Linked.Root} {r0 : Linked.Root}
    {textSize : Nat} {result : ResultKind} {D cap : Nat}
    {args : List (List Nat)} {σ : List Sys}
    {srcEval : List UInt8 → Option Obs → Prop} {goesWrong : List UInt8 → Prop}
    (hroot0 : roots[0]? = some r0)
    (hRefOk : ∀ (bs : List UInt8) (Drv : Driver) (site : Driver.Site) (k : Nat) (o : Option Obs),
      Drv.Ok textSize → (Drv.withSite site).Ok textSize →
      callBytes (linkedOf obj roots Drv site) r0 bs k = .ok o →
      srcEval bs o ∨ goesWrong bs)
    (hRefWrong : ∀ (bs : List UInt8) (Drv : Driver) (site : Driver.Site) (k : Nat),
      Drv.Ok textSize → (Drv.withSite site).Ok textSize →
      ¬ goesWrong bs →
      ¬ (callBytes (linkedOf obj roots Drv site) r0 bs k).GoesWrong)
    (hs : ByteShows (linkedOf obj roots) textSize result D cap args σ) :
    ByteExeOutcome srcEval goesWrong result D cap args σ := by
  have rootEq : ∀ {Drv : Driver} {site : Driver.Site} {r : Linked.Root},
      (linkedOf obj roots Drv site).linked.roots[0]? = some r → r = r0 := fun hr =>
    Option.some.inj (hr.symm.trans hroot0)
  rcases hs with href | hpre | ⟨ρ, heq, hbody⟩
  · exact .inl href
  · exact .inr (.inl hpre)
  · refine .inr (.inr ⟨ρ, heq, ?_⟩)
    rcases hbody with hcnt | ⟨hargs, hread⟩
    · exact .inl hcnt
    · refine .inr ⟨hargs, ?_⟩
      rcases hread with hpreR | ⟨out, ρr, ρ', hrd, hρ, hrest⟩
      · exact .inl hpreR
      · refine .inr ⟨out, ρr, ρ', hrd, hρ, ?_⟩
        cases out with
        | full => exact hrest
        | error => exact hrest
        | eof bs =>
          rcases hrest with ⟨v, hobj, hpr⟩ | ⟨hobj, hrep⟩ | ⟨m, hobj, hrep⟩ | ⟨_, hnil⟩ | hstuck
          · obtain ⟨Drv, site, r, k, hr0, hD, hR, hcm⟩ := hobj
            have hre := rootEq hr0; subst hre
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
            | heap => exact .inr (.inr (.inl ⟨.heap, .inl rfl, hrep⟩))
            | stack => exact .inr (.inr (.inl ⟨.stack, .inr (.inl rfl), hrep⟩))
            | natOverflow => exact .inr (.inr (.inl ⟨.natOverflow, .inr (.inr rfl), hrep⟩))
            | trap =>
              have hgw : goesWrong bs := Classical.byContradiction fun hngw =>
                hRefWrong bs Drv site k hD hR hngw (by rw [hcm]; exact Result.goesWrong_trap)
              exact .inr (.inr (.inr (.inr hgw)))
            | _ => cases hcm
          · exact .inr (.inr (.inr (.inl hnil)))
          · obtain ⟨Drv, site, r, k, hr0, hD, hR, hcm⟩ := hstuck
            have hre := rootEq hr0; subst hre
            have hgw : goesWrong bs := Classical.byContradiction fun hngw =>
              hRefWrong bs Drv site k hD hR hngw (by rw [hcm]; exact Result.goesWrong_stuck)
            exact .inr (.inr (.inr (.inr hgw)))

/-! ## Top-Level Standard-Input `--exe --stdin` Theorems -/

/-- **Standard-input standalone executable theorem** (immortal and zero-RC objects):
for an artifact `Recheck.runBytes` made and its checked standard-input executable
`Exe.buildBytes a layout`, every finite trace from `Process.Loaded` satisfies
`ByteExeOutcome` against `a.src` and `a.front.view` (for any type-parameter slots
`pArr`, `pList`). -/
theorem byte_exe_sound {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {a : Recheck.Artifact} (h : Recheck.runBytes cfg P c = .ok a)
    {layout : Layout} {inp : X86.Exe.Input} {ce : X86.Exe.Bytes.Certified inp}
    (hb : Exe.buildBytes a layout = .ok ⟨inp, ce⟩)
    {r : Recheck.Root} {ids : Exe.ByteArrayIds}
    (hhead : a.roots.head? = some r)
    (hids : Exe.rootByteArrayIds? a.src r = some ids)
    (pArr pList : Src.Slot)
    {args : List (List Nat)} {s₀ : ByteEval.State} (hload : Loaded ce.checked args s₀)
    {σ : List Sys} (hσ : Trace ce.checked.bytes s₀ σ) :
    ByteExeOutcome (srcByteEval a ids pArr pList) (ByteGoesWrong a ids pArr pList)
      inp.result (fileBase + ce.checked.plan.placement.dataOffset) (inputCap inp.layout) args σ := by
  obtain ⟨r', hf, hinp⟩ := buildBytes_spec hb
  obtain ⟨hhead', ⟨ids', hids', hlay'⟩, htySpec⟩ := fragmentBytes_spec hf
  have hrEq : r' = r := Option.some.inj (hhead'.symm.trans hhead)
  subst r'
  have hidsEq : ids' = ids := Option.some.inj (hids'.symm.trans hids)
  subst ids'
  obtain ⟨fn, sym, hsrc0, -, -, -, -, hparams, hsym, hlinked0⟩ := Recheck.runBytes_head_root h hhead
  obtain ⟨hrp1, -⟩ := Recheck.rootByteArrayIds?_spec hids
  let r0 : Linked.Root := Recheck.rootOf a 0 fn sym
  have hrm : Plain.PlainRootMatches inp r0 := by
    refine ⟨?_, ?_, ?_⟩
    · show sym = inp.root
      rw [← hsym, hinp]
    · show Recheck.cfgParams a.cfg fn = inp.arity
      rw [← hparams, hrp1, hinp]
    · have htyEq : r0.ty = r.ty := by
        show (a.front.src.roots[0]?).bind (fun p => Recheck.rootTy a.front.src a.front.cfg p.2) = r.ty
        obtain ⟨f, -, hsrc, -, -, -, -, -, hcfg, hlow, hroots⟩ := Recheck.runBytes_runLir h
        have hhead2 : a.roots.head? = some r := hhead
        rw [hroots, List.head?_eq_getElem?] at hhead2
        cases hsrL : f.src.roots with
        | nil => simp [hsrL, Recheck.rootsOf] at hhead2
        | cons x xs =>
          cases hceL : f.cfg.exports with
          | nil => simp [hsrL, hceL, Recheck.rootsOf] at hhead2
          | cons e es =>
            cases hlrL : f.lowered.roots with
            | nil => simp [hsrL, hceL, hlrL, Recheck.rootsOf] at hhead2
            | cons y ys =>
              simp only [hsrL, hceL, hlrL, List.length_cons, List.range_succ_eq_map,
                List.zip_cons_cons, Recheck.rootsOf, List.getElem?_cons_zero, Option.some.injEq] at hhead2
              rw [show a.front.src = a.src from rfl, show a.front.cfg = a.cfg from rfl,
                hsrc, hcfg, hsrL, ← hhead2]
              rfl
      rw [htyEq]
      exact htySpec
  have hs := byte_shell_sound ce hlinked0 hrm hload hσ
  obtain ⟨-, -, -, -, hemit, -⟩ := Recheck.runBytes_parts h
  have hts : ce.checked.plan.placement.textSize = a.backend.encoded.text.size :=
    byte_textSize_of_emit hemit (by rw [hinp]; rfl) ce
  have hobjEq : inp.object = a.object := by rw [hinp]
  rw [hobjEq, hts] at hs
  refine ByteShows.refines_exe hlinked0 ?_ ?_ hs
  · intro bs D site k o hD hR hcall
    obtain ⟨fn', sym', vBa, hsrc0', hvBa, hlow0', hlinked0', href⟩ :=
      Recheck.sound_bytes_at h hhead hids hlay' hD hR pArr pList bs
    have hreq : Recheck.rootOf a 0 fn' sym' = r0 :=
      Option.some.inj (hlinked0'.symm.trans hlinked0)
    rw [hreq] at href
    have hm1 : ClockMono fun k => (Src.run a.src k r.const [vBa]).bind fun v =>
        Sem.viewResult a.front.view 0 (Recheck.srcObs a v) :=
      ClockMono.bind (Src.run_mono a.src r.const [vBa]) fun _ => ClockMono.const _
    have hm2 : ClockMono fun k => callBytes (a.linkedAt D site) r0 bs k := by
      refine ClockMono.bind (X86.ObjectEval.call_mono _ _ _ _ _) fun v₀ => ?_
      cases X86.Exe.Bytes.layList (a.linkedAt D site).linked.driver v₀.2.bytes bs with
      | none => exact ClockMono.const _
      | some _ => exact ClockMono.bind (X86.ObjectEval.call_mono _ _ _ _ _) fun _ => ClockMono.const _
    have hlinkEq : a.linkedAt D site = linkedOf a.object a.linkedRoots D site := rfl
    rw [← hlinkEq] at hcall
    rcases (refines_ok_or_wrong hm1 hm2 href).1 k o hcall with ⟨k', hk'⟩ | ⟨k', hgw⟩
    · left
      cases hr : Src.run a.src k' r.const [vBa] with
      | ok v =>
        rw [hr, Result.bind_ok] at hk'
        exact ⟨r.const, vBa, k', v, by simp [hsrc0'], hvBa, hr,
          Sem.viewResult_eq_ok.1 hk'⟩
      | timeout | stuck | trap | resource _ => rw [hr] at hk'; cases hk'
    · right
      exact ⟨r.const, vBa, k', by simp [hsrc0'], hvBa, hgw⟩
  · intro bs D site k hD hR hngw hgwC
    obtain ⟨fn', sym', vBa, hsrc0', hvBa, hlow0', hlinked0', href⟩ :=
      Recheck.sound_bytes_at h hhead hids hlay' hD hR pArr pList bs
    have hreq : Recheck.rootOf a 0 fn' sym' = r0 :=
      Option.some.inj (hlinked0'.symm.trans hlinked0)
    rw [hreq] at href
    have hm1 : ClockMono fun k => (Src.run a.src k r.const [vBa]).bind fun v =>
        Sem.viewResult a.front.view 0 (Recheck.srcObs a v) :=
      ClockMono.bind (Src.run_mono a.src r.const [vBa]) fun _ => ClockMono.const _
    have hm2 : ClockMono fun k => callBytes (a.linkedAt D site) r0 bs k := by
      refine ClockMono.bind (X86.ObjectEval.call_mono _ _ _ _ _) fun v₀ => ?_
      cases X86.Exe.Bytes.layList (a.linkedAt D site).linked.driver v₀.2.bytes bs with
      | none => exact ClockMono.const _
      | some _ => exact ClockMono.bind (X86.ObjectEval.call_mono _ _ _ _ _) fun _ => ClockMono.const _
    have hlinkEq : a.linkedAt D site = linkedOf a.object a.linkedRoots D site := rfl
    rw [← hlinkEq] at hgwC
    obtain ⟨k', hgw⟩ := (refines_ok_or_wrong hm1 hm2 href).2 k hgwC
    exact hngw ⟨r.const, vBa, k', by simp [hsrc0'], hvBa, hgw⟩

/-- **End-to-end certified standard-input executable theorem (`ixcc verify-exe` → x86-64 process):**
from raw certified `.ix.cert` v1 standard-input executable bytes accepted by
`Exe.Cert.verifyExeBytesStdin`, establishes simultaneously:
1. Pure-logical `KF-4` seed-closure kernel acceptance, `tableRestrictsDefault`,
   and `N5` `checkClosureModes`;
2. Hardened `.ix.cert` v1 ELF64 trailer invariants (`zeroShdr` core equality,
   strict `0xCC` (`int3`) RX page-tail trap sled, `checkTrailer`);
3. For EVERY finite trace of the verified core executable `ce.checked.bytes` from
   `Process.Loaded`, the trace satisfies `ByteExeOutcome` against `a.src` and
   `a.front.view` (across `.immortal` and `.zeroRc` policies). -/
theorem verifyExeBytesStdin_exe_sound {exeBytes : ByteArray} {extEnv? extEq? : Option ByteArray}
    {v : Exe.Cert.VerifiedExe}
    (h : Exe.Cert.verifyExeBytesStdin exeBytes extEnv? extEq? Src.KernelFront.defaultLimits = .ok v) :
    ∃ (payloadBytes : ByteArray) (inp : Recheck.Input) (cert : Recheck.Cert)
      (cl : CompileClaim.ClosureAccepted inp v.claim.target cert.table Src.KernelFront.defaultLimits)
      (a : Recheck.Artifact) (r : Recheck.Root) (ids : Exe.ByteArrayIds)
      (inpExe : X86.Exe.Input) (ce : X86.Exe.Bytes.Certified inpExe),
      v.exeKind = .bytes ∧
      (v.claim.policy = .immortal ∨ v.claim.policy = .zeroRc) ∧
      Ix.Kernel.Admission.checkBytes Src.KernelFront.hash cl.defBinding
        Src.KernelFront.defaultLimits cl.records cl.blobs cl.hints.lookup = .ok cl.env ∧
      CompileClaim.tableRestrictsDefault inp.kernel.acc.table cl.defTable = true ∧
      CompileClaim.checkClosureModes cl.defTable cl.pre cl.env cl.constants cl.blobs = .ok () ∧
      Exe.buildBytes a v.layout = .ok ⟨inpExe, ce⟩ ∧
      a.roots.head? = some r ∧
      Exe.rootByteArrayIds? a.src r = some ids ∧
      X86.Exe.Cert.zeroShdr (exeBytes.extract 0 ce.checked.bytes.size) = ce.checked.bytes ∧
      (∀ i, ce.checked.bytes.size ≤ i → i < alignUp ce.checked.bytes.size X86.Exe.Cert.certPageSize →
        exeBytes.data[i]? = some X86.Exe.Cert.trapByte) ∧
      X86.Exe.Cert.checkTrailer ce.checked.bytes payloadBytes exeBytes = true ∧
      (∀ (pArr pList : Src.Slot) {args : List (List Nat)} {s₀ : ByteEval.State},
        Loaded ce.checked args s₀ →
        ∀ {σ : List Sys}, Trace ce.checked.bytes s₀ σ →
          ByteExeOutcome (srcByteEval a ids pArr pList) (ByteGoesWrong a ids pArr pList)
            inpExe.result (fileBase + ce.checked.plan.placement.dataOffset)
            (inputCap inpExe.layout) args σ) := by
  obtain ⟨payloadBytes, payload, envBytes, equations, certText, inp, cert, cl, a, inpExe, ce,
    hkind, hpol, -, -, -, -, -, -, -, -, hacc, hrest, hmod, -, hrun, -, -, hbuild, hchk,
    hcore, hsled, -, -⟩ := Exe.Cert.verifyExeBytesStdin_sound h
  obtain ⟨r, hf, -⟩ := buildBytes_spec hbuild
  obtain ⟨hhead, ⟨ids, hids, -⟩, -⟩ := fragmentBytes_spec hf
  exact ⟨payloadBytes, inp, cert, cl, a, r, ids, inpExe, ce,
    hkind, hpol, hacc, hrest, hmod, hbuild, hhead, hids, hcore, hsled, hchk,
    fun pArr pList {_} {_} hload {_} hσ => byte_exe_sound hrun hbuild hhead hids pArr pList hload hσ⟩

end IxCC.Exe.Bytes

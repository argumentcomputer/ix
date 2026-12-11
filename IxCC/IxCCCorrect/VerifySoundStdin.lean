import IxCC.Shape.Src.ByteCheck
import IxCCGrounding.ByteRoot
import IxCCCorrect.VerifySound

/-! # Pure soundness verifier and `Tier1Stdin` theorem (`IxCCCorrect.VerifySoundStdin`)

Composes the standard-input backend and executable proofs
(`Recheck.sound_bytes_at`, `Exe.Bytes.byte_exe_sound`), the shape checker for
`ByteArray` roots (`SrcShape.byteNotGoesWrong_of_cert_{nat,enum}`,
`SrcShape.byteRun_ok_of_cert`), and the `ByteArray`-input grounding theory
(`IxCCGrounding.ByteRoot.relV_byteArrayVal`, `byteArrayCtors_of_check`) into an
`EnvReading`-parametric, `String`-free, `HashSet`-free pure verifier
`verifySoundStdin`, proving the headline theorem **`verifySoundStdin_sound`**:

```lean
verifySoundStdin_sound :
  claim.abi.convention = .stdinBytes addrs →
  verifySoundStdin claim r core cfg P cert sc sch dBa dArr dList κ Sl Inst = some m →
  ReadsClaim claim envBytes r →
  HasModel r.kenv →
  Admits claim envBytes r ∧
  Tier1Stdin claim addrs envBytes core ∧
  LayoutIs claim core ∧
  ∃ a, Recheck.runBytes cfg P cert = .ok a ∧ MetricsMatch a core m
```

Together with `verifySoundStdin_tier1Of` (`Tier1Of claim envBytes core`), this
discharges L7's `Tier1Stdin` premise (`IxCCCorrect.Ep1Bridge.endToEnd_bytes_of`)
directly with zero `sorry`, zero new axioms (`⊆ [propext, Classical.choice, Quot.sound]`),
and zero modifications to `IxCCCorrect.Tiers`. -/

set_option autoImplicit false

namespace IxCC.Correct

open IxCC
open Ix.Kernel
open Ix.Kernel.SetTheory
open Ix.Kernel.SetModel
open IxCC.Src (Value Slot Term CId Program Levels)
open IxCC.Sem (Obs Lang Result)
open IxCC.Lam.Erase.Proof (CheckedProgram)
open IxCC.Grounding
open IxCC.X86 (Word)
open IxCC.X86.Exe
open IxCC.X86.Exe.Process
open IxCC.X86.Exe.Plain
open IxCC.X86.Exe.Bytes

universe u

/-! ## `LayoutIs` from a checked standard-input executable -/

private theorem readParse_size_pos_bytes {bytes : ByteArray} {view : Read.View}
    (h : Read.parse bytes = some view) : 0 < bytes.size := by
  unfold Read.parse at h
  cases hh : X86.ELFRead.header bytes with
  | none => simp [hh] at h
  | some hdr =>
    unfold X86.ELFRead.header X86.ELFRead.slice at hh
    split at hh
    · omega
    · simp at hh

/-- **Any certified standard-input executable satisfies `LayoutIs`** for any claim
whose layout equals `inp.layout` (`Bytes.frame` uses `inp.layout.segments`). -/
theorem layoutIs_of_certifiedBytes {claim : Claim} {inp : X86.Exe.Input}
    (ce : X86.Exe.Bytes.Certified inp) (hlay : inp.layout = claim.layout) :
    LayoutIs claim ce.checked.bytes := by
  obtain ⟨parts, -, -, hf⟩ := ce.checked.valid
  obtain ⟨view, hparse, -, hprogs⟩ := hf.header
  have hpos : 0 < ce.checked.plan.placement.fileSize := by
    rw [← hf.size]
    exact readParse_size_pos_bytes hparse
  refine ⟨hlay ▸ ce.layoutOk, view, hparse, ?_⟩
  rw [hprogs]
  change (((expectedProgramsFor inp.layout.segments ce.checked.plan.placement).filter
    fun ph => ph.kind == 1 && ph.fileSize == 0).map
    fun ph => (ph.address, ph.memorySize)) = claim.layout.segments
  rw [hlay]
  exact X86.Exe.programHeadersFor_zeroFilled_filter hpos

/-- **`Exe.buildBytes a claim.layout` establishes `LayoutIs claim ce.checked.bytes`.** -/
theorem layoutIs_of_buildBytes {claim : Claim} {a : Recheck.Artifact}
    {inp : X86.Exe.Input} {ce : X86.Exe.Bytes.Certified inp}
    (hb : IxCC.Exe.buildBytes a claim.layout = .ok ⟨inp, ce⟩) :
    LayoutIs claim ce.checked.bytes := by
  obtain ⟨_, _, hinp⟩ := IxCC.Exe.Bytes.buildBytes_spec hb
  exact layoutIs_of_certifiedBytes ce (by rw [hinp])

/-! ## Trace lemmas for standard-input executables (`stdout`, `stdin`, `EndOfInput`, `exitStatus`) -/

theorem readFrom_append (fd : Word) : ∀ σ τ : List Sys,
    readFrom fd (σ ++ τ) = readFrom fd σ ++ readFrom fd τ
  | [], _ => rfl
  | e :: σ, τ => by
    cases e <;> simp [readFrom, readFrom_append fd σ τ, List.append_assoc]

theorem stdout_startedB (D : Nat) : stdout (startedB D) = [] := rfl

theorem stdin_startedB (D : Nat) : stdin (startedB D) = [] := rfl

theorem stdout_bytesReportsMsg {m : X86.Exe.Bytes.Message} {ρ : List Sys}
    (h : X86.Exe.Bytes.ReportsMsg m ρ) : stdout ρ = [] := by
  obtain ⟨ok, full, hw, hp⟩ := h
  have h1 : written 1 ρ <+: written 1 full := written_prefix hp
  rw [writeSeq_written_other (fd := 2) (fd' := 1) (by decide) hw] at h1
  exact List.prefix_nil.mp h1

theorem stdout_byteRefused {D : Nat} {σ : List Sys} (h : ByteRefused D σ) : stdout σ = [] := by
  rcases h with ⟨r, ρ, -, hrep, hp⟩ | ⟨r, ρ, -, hrep, hp⟩
  · have h1 : written 1 σ <+: written 1 (Sys.prctl prSetNoNewPrivs 1 r :: ρ) := written_prefix hp
    have e : written 1 (Sys.prctl prSetNoNewPrivs 1 r :: ρ) = stdout ρ := rfl
    rw [e, stdout_bytesReportsMsg hrep] at h1
    exact List.prefix_nil.mp h1
  · have h1 : written 1 σ <+: written 1 (Sys.prctl prSetNoNewPrivs 1 0 ::
        Sys.seccomp seccompSetModeFilter 0 (UInt64.ofNat (X86.Exe.Bytes.fprogAddr D)) r :: ρ) :=
      written_prefix hp
    have e : written 1 (Sys.prctl prSetNoNewPrivs 1 0 ::
        Sys.seccomp seccompSetModeFilter 0 (UInt64.ofNat (X86.Exe.Bytes.fprogAddr D)) r :: ρ) =
        stdout ρ := rfl
    rw [e, stdout_bytesReportsMsg hrep] at h1
    exact List.prefix_nil.mp h1

theorem written1_readsTo {cap : Nat} : ∀ {acc : List UInt8} {out : ReadEnd} {ρr : List Sys},
    ReadsTo cap acc out ρr → written 1 ρr = []
  | _, _, _, .eof _ => rfl
  | _, _, _, .more _ _ _ _ rest => by simpa [written] using written1_readsTo rest
  | _, _, _, .full _ => rfl
  | _, _, _, .error _ _ => rfl

theorem stdout_readsTo {cap : Nat} {acc : List UInt8} {out : ReadEnd} {ρr : List Sys}
    (h : ReadsTo cap acc out ρr) : stdout ρr = [] :=
  written1_readsTo h

theorem noRead_of_writeSeq {fd : Word} {status : Nat} :
    ∀ {m : List UInt8} {ok : Bool} {ρ : List Sys}, WriteSeq fd status m ok ρ →
      ∀ fd' b r, Sys.read fd' b r ∉ ρ
  | _, _, _, .done, _, _, _ => by simp
  | _, _, _, .step _ _ _ hrest, fd', b, r => by
    simp only [List.mem_cons, reduceCtorEq, false_or]
    exact noRead_of_writeSeq hrest fd' b r
  | _, _, _, .refused _ _, _, _, _ => by simp

theorem noRead_of_prefix {ρ full : List Sys} (hp : ρ <+: full)
    (h : ∀ fd' b r, Sys.read fd' b r ∉ full) : ∀ fd' b r, Sys.read fd' b r ∉ ρ :=
  fun fd' b r hmem => h fd' b r (hp.subset hmem)

theorem readFrom_eq_nil_of_noRead (fd : Word) : ∀ {ρ : List Sys},
    (∀ fd' b r, Sys.read fd' b r ∉ ρ) → readFrom fd ρ = []
  | [], _ => rfl
  | e :: ρ, h => by
    have hrest : ∀ fd' b r, Sys.read fd' b r ∉ ρ := fun fd' b r hm => h fd' b r (List.mem_cons_of_mem _ hm)
    cases e with
    | read fd' b r => exact absurd (List.mem_cons_self ..) (h fd' b r)
    | write _ _ _ | prctl _ _ _ | seccomp _ _ _ _ | exit _ | other _ =>
      simpa [readFrom] using readFrom_eq_nil_of_noRead fd hrest

theorem readsTo_eof_stdin {cap : Nat} : ∀ {acc bs : List UInt8} {ρr : List Sys},
    ReadsTo cap acc (.eof bs) ρr →
      acc ++ stdin ρr = bs ∧ ∃ ρ₁, ρr = ρ₁ ++ [.read 0 [] 0] := by
  intro acc bs ρr h
  generalize hout : ReadEnd.eof bs = out at h
  induction h with
  | eof _ =>
    cases hout
    exact ⟨by simp [stdin, readFrom], [], rfl⟩
  | @more acc data r out ρ _ _ _ _ rest ih =>
    obtain ⟨hcat, ρ₁, hρ₁⟩ := ih hout
    refine ⟨?_, .read 0 data r :: ρ₁, by simp [hρ₁]⟩
    simpa [stdin, readFrom, List.append_assoc] using hcat
  | full _ => cases hout
  | error _ _ => cases hout

theorem stdin_and_eof_after_reads {cap D : Nat} {bs : List UInt8} {ρr ρ' : List Sys}
    (hr : ReadsTo cap [] (.eof bs) ρr)
    (hno : ∀ fd' b r, Sys.read fd' b r ∉ ρ') :
    stdin (startedB D ++ (ρr ++ ρ')) = bs ∧ EndOfInput (startedB D ++ (ρr ++ ρ')) := by
  obtain ⟨hcat, ρ₁, hρ₁⟩ := readsTo_eof_stdin hr
  have hbs : stdin ρr = bs := by simpa using hcat
  have hst : stdin (startedB D ++ (ρr ++ ρ')) = bs := by
    unfold stdin
    rw [readFrom_append, readFrom_append,
      show readFrom 0 (startedB D) = [] from rfl,
      show readFrom 0 ρr = bs from hbs,
      readFrom_eq_nil_of_noRead 0 hno]
    simp
  refine ⟨hst, startedB D ++ ρ₁, ρ', [], ?_, fun fd b r hm => absurd hm (hno fd b r)⟩
  rw [hρ₁]
  simp [List.append_assoc]

theorem bytesMessage_status_ne_zero (msg : X86.Exe.Bytes.Message) : UInt64.ofNat msg.status ≠ 0 := by
  cases msg <;> decide

theorem bytesReportsMsg_prefix_exit {msg : X86.Exe.Bytes.Message} {ρ : List Sys}
    (h : X86.Exe.Bytes.ReportsMsg msg ρ) {τ : List Sys} (hp : τ <+: ρ) : exitStatus τ ≠ some 0 := by
  intro hs
  obtain ⟨ok, full, hw, hρ⟩ := h
  obtain ⟨-, h2⟩ := writeSeq_prefix_exit hw (hp.trans hρ) hs
  cases ok with
  | true => exact bytesMessage_status_ne_zero msg (by simpa using h2.symm)
  | false => exact writeFailed_ne_zero (by simpa using h2.symm)

theorem readsTo_prefix_exit {cap : Nat} : ∀ {acc : List UInt8} {out : ReadEnd} {ρr : List Sys},
    ReadsTo cap acc out ρr → ∀ {τ : List Sys}, τ <+: ρr → exitStatus τ ≠ some 0
  | _, _, _, .eof _, _, hp =>
    cons_prefix_exit (by simp [exitStatus]) nil_prefix_exit hp
  | _, _, _, .more _ _ _ _ rest, _, hp =>
    cons_prefix_exit (by simp [exitStatus]) (fun _ hτ => readsTo_prefix_exit rest hτ) hp
  | _, _, _, .full _, _, hp => nil_prefix_exit _ hp
  | _, _, _, .error _ _, _, hp =>
    cons_prefix_exit (by simp [exitStatus]) nil_prefix_exit hp

theorem startedB_prefix_exit (D : Nat) {τ : List Sys} (hp : τ <+: startedB D) :
    exitStatus τ ≠ some 0 :=
  cons_prefix_exit (by simp [exitStatus])
    (fun _ hτ' => cons_prefix_exit (by simp [exitStatus]) nil_prefix_exit hτ') hp

/-- Remove the `goesWrong` disjunct from `ByteExeOutcome` when `∀ bs, ¬ goesWrong bs`. -/
theorem byteExeOutcome_noWrong {srcEval : List UInt8 → Option Obs → Prop}
    {goesWrong : List UInt8 → Prop} {result : ResultKind} {D cap : Nat}
    {args : List (List Nat)} {σ : List Sys}
    (h : IxCC.Exe.Bytes.ByteExeOutcome srcEval goesWrong result D cap args σ)
    (hno : ∀ bs, ¬ goesWrong bs) :
    IxCC.Exe.Bytes.ByteExeOutcome srcEval (fun _ => False) result D cap args σ := by
  rcases h with href | hpre | ⟨ρ, heq, hbody⟩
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
          rcases hrest with h1 | h2 | h3 | h4 | hgw
          · exact .inl h1
          · exact .inr (.inl h2)
          · exact .inr (.inr (.inl h3))
          · exact .inr (.inr (.inr (.inl h4)))
          · exact absurd hgw (hno bs)

/-- **First clause of `Tier1Stdin` from an escape-free `ByteExeOutcome`**: standard output
is empty, or `args = []`, stdin was read to EOF `bs`, and the trace is `startedB D ++ (ρr ++ ρ')`
with `PrintsResult result v ρ'` for a source-evaluated `v`. -/
theorem stdout_of_byteOutcome {srcEval : List UInt8 → Option Obs → Prop}
    {result : ResultKind} {D cap : Nat} {args : List (List Nat)} {σ : List Sys}
    (h : IxCC.Exe.Bytes.ByteExeOutcome srcEval (fun _ => False) result D cap args σ) :
    stdout σ = [] ∨
    ∃ bs v ρr ρ', args = [] ∧ ReadsTo cap [] (.eof bs) ρr ∧
      PlainCallMatches result (.ok (some (IxCC.Exe.Plain.resultObs result v))) (.value v) ∧
      srcEval bs (some (IxCC.Exe.Plain.resultObs result v)) ∧
      σ = startedB D ++ (ρr ++ ρ') ∧ PrintsResult result v ρ' := by
  have hrep : ∀ {m : X86.Exe.Bytes.Message} {ρ : List Sys}, σ = startedB D ++ ρ →
      X86.Exe.Bytes.ReportsMsg m ρ → stdout σ = [] := by
    intro m ρ heq hr
    rw [heq, show stdout (startedB D ++ ρ) = stdout ρ from (written_append 1 (startedB D) ρ).trans rfl]
    exact stdout_bytesReportsMsg hr
  have hrepR : ∀ {out : ReadEnd} {ρr ρ' : List Sys} {m : X86.Exe.Bytes.Message},
      σ = startedB D ++ (ρr ++ ρ') → ReadsTo cap [] out ρr → X86.Exe.Bytes.ReportsMsg m ρ' →
      stdout σ = [] := by
    intro out ρr ρ' m heq hrd hr
    rw [heq]
    unfold stdout
    rw [written_append, written_append,
      show written 1 (startedB D) = [] from rfl,
      written1_readsTo hrd, show written 1 ρ' = [] from stdout_bytesReportsMsg hr]
    rfl
  rcases h with href | hpre | ⟨ρ, heq, hbody⟩
  · exact .inl (stdout_byteRefused href)
  · refine .inl (List.prefix_nil.mp ?_)
    exact written_prefix (fd := 1) hpre
  · rcases hbody with hcnt | ⟨hargs, hread⟩
    · exact .inl (hrep heq hcnt)
    · rcases hread with ⟨out, ρr, hrd, hpre⟩ | ⟨out, ρr, ρ', hrd, hρ, hrest⟩
      · refine .inl ?_
        rw [heq, show stdout (startedB D ++ ρ) = stdout ρ from (written_append 1 (startedB D) ρ).trans rfl]
        have h1 : written 1 ρ <+: written 1 ρr := written_prefix hpre
        rw [written1_readsTo hrd] at h1
        exact List.prefix_nil.mp h1
      · rw [hρ] at heq
        cases out with
        | full => exact .inl (hrepR heq hrd hrest)
        | error => exact .inl (hrepR heq hrd hrest)
        | eof bs =>
          rcases hrest with ⟨v, hm, hs, hpr⟩ | ⟨_, _, _, hr⟩ | ⟨_, _, hr⟩ | hnil | hfalse
          · exact .inr ⟨bs, v, ρr, ρ', hargs, hrd, hm, hs, heq, hpr⟩
          · exact .inl (hrepR heq hrd hr)
          · exact .inl (hrepR heq hrd hr)
          · refine .inl ?_
            rw [heq, hnil, List.append_nil]
            unfold stdout
            rw [written_append, show written 1 (startedB D) = [] from rfl, written1_readsTo hrd]
            rfl
          · exact hfalse.elim

/-- **Second clause of `Tier1Stdin` from an escape-free `ByteExeOutcome`**: any trace ending
with `exit 0` has `args = []`, read stdin to EOF `bs`, and ran the full result write loop. -/
theorem exit_of_byteOutcome {srcEval : List UInt8 → Option Obs → Prop}
    {result : ResultKind} {D cap : Nat} {args : List (List Nat)} {σ : List Sys}
    (h : IxCC.Exe.Bytes.ByteExeOutcome srcEval (fun _ => False) result D cap args σ)
    (hexit : exitStatus σ = some 0) :
    ∃ bs v ρr full, args = [] ∧ ReadsTo cap [] (.eof bs) ρr ∧
      PlainCallMatches result (.ok (some (IxCC.Exe.Plain.resultObs result v))) (.value v) ∧
      srcEval bs (some (IxCC.Exe.Plain.resultObs result v)) ∧
      σ = startedB D ++ (ρr ++ full) ∧ WriteSeq 1 0 (renderPlain result v) true full := by
  rcases h with href | hpre | ⟨ρ, heq, hbody⟩
  · rcases href with ⟨r, ρ, -, hrep, hp⟩ | ⟨r, ρ, -, hrep, hp⟩
    · exact absurd hexit (cons_prefix_exit (by simp [exitStatus])
        (fun τ hτ => bytesReportsMsg_prefix_exit hrep hτ) hp)
    · exact absurd hexit (cons_prefix_exit (by simp [exitStatus])
        (fun τ hτ => cons_prefix_exit (by simp [exitStatus])
          (fun τ' hτ' => bytesReportsMsg_prefix_exit hrep hτ') hτ) hp)
  · exact absurd hexit (startedB_prefix_exit D hpre)
  · by_cases hρn : ρ = []
    · subst hρn
      rw [List.append_nil] at heq
      exact absurd hexit (startedB_prefix_exit D (by rw [heq]; exact List.prefix_refl _))
    have hρ : exitStatus ρ = some 0 := by
      rw [← exitStatus_append (a := startedB D) hρn, ← heq]; exact hexit
    rcases hbody with hcnt | ⟨hargs, hread⟩
    · exact absurd hρ (bytesReportsMsg_prefix_exit hcnt (List.prefix_refl ρ))
    · rcases hread with ⟨out, ρr, hrd, hpre⟩ | ⟨out, ρr, ρ', hrd, hρeq, hrest⟩
      · exact absurd hρ (readsTo_prefix_exit hrd hpre)
      · by_cases hρ'n : ρ' = []
        · subst hρ'n
          rw [List.append_nil] at hρeq
          rw [hρeq] at hρ
          exact absurd hρ (readsTo_prefix_exit hrd (List.prefix_refl ρr))
        have hρ' : exitStatus ρ' = some 0 := by
          rw [← exitStatus_append (a := ρr) hρ'n, ← hρeq]; exact hρ
        cases out with
        | full => exact absurd hρ' (bytesReportsMsg_prefix_exit hrest (List.prefix_refl ρ'))
        | error => exact absurd hρ' (bytesReportsMsg_prefix_exit hrest (List.prefix_refl ρ'))
        | eof bs =>
          rcases hrest with ⟨v, hm, hs, hpr⟩ | ⟨_, _, _, hr⟩ | ⟨_, _, hr⟩ | hnil | hfalse
          · obtain ⟨ok, full, hw, hpf⟩ := hpr
            obtain ⟨h1, h2⟩ := writeSeq_prefix_exit hw hpf hρ'
            cases ok with
            | false => exact absurd (by simpa using h2.symm) writeFailed_ne_zero
            | true => exact ⟨bs, v, ρr, full, hargs, hrd, hm, hs, by rw [heq, hρeq, h1], hw⟩
          · exact absurd hρ' (bytesReportsMsg_prefix_exit hr (List.prefix_refl ρ'))
          · exact absurd hρ' (bytesReportsMsg_prefix_exit hr (List.prefix_refl ρ'))
          · exact absurd hnil hρ'n
          · exact hfalse.elim

/-! ## Alignment of `bytesTerm`, `byteArrayE`, `srcByteArray?`, and `byteArrayVal?` -/

/-- Agreement between the claim's `BytesAddrs` (under `key`) and the grounding schema `sch`
(under `κ`). -/
def BytesAddrsMatch (addrs : BytesAddrs) (key : Ixon.Address → Option KKey)
    (sch : ExtSchema) (κ : CId → KKey) : Prop :=
  key addrs.byteArrayMk = some (κ sch.byteArray.mkCtor) ∧
  key addrs.arrayMk = some (κ sch.byteArray.arrayMkCtor) ∧
  key addrs.listNil = some (κ sch.list.nilCtor) ∧
  key addrs.listCons = some (κ sch.list.consCtor) ∧
  key addrs.uint8 = some (κ (sch.word .w8).ind) ∧
  key addrs.uint8OfNat = some (κ (sch.word .w8).ofNat)

/-- Boolean decision for `BytesAddrsMatch`. -/
def bytesAddrsMatchB (addrs : BytesAddrs) (key : Ixon.Address → Option KKey)
    (sch : ExtSchema) (κ : CId → KKey) : Bool :=
  decide (key addrs.byteArrayMk = some (κ sch.byteArray.mkCtor)) &&
  decide (key addrs.arrayMk = some (κ sch.byteArray.arrayMkCtor)) &&
  decide (key addrs.listNil = some (κ sch.list.nilCtor)) &&
  decide (key addrs.listCons = some (κ sch.list.consCtor)) &&
  decide (key addrs.uint8 = some (κ (sch.word .w8).ind)) &&
  decide (key addrs.uint8OfNat = some (κ (sch.word .w8).ofNat))

theorem bytesAddrsMatch_of_check {addrs : BytesAddrs} {key : Ixon.Address → Option KKey}
    {sch : ExtSchema} {κ : CId → KKey}
    (h : bytesAddrsMatchB addrs key sch κ = true) :
    BytesAddrsMatch addrs key sch κ := by
  unfold bytesAddrsMatchB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6⟩

private theorem bytesList_foldr_eq (sch : ExtSchema) (κ : CId → KKey) :
    ∀ bs : List UInt8,
      bs.foldr
        (fun b acc => Expr.mkAppN (.const (κ sch.list.consCtor) [.zero])
          [.const (κ (sch.word .w8).ind) [], .app (.const (κ (sch.word .w8).ofNat) []) (litE b.toNat), acc])
        (.app (.const (κ sch.list.nilCtor) [.zero]) (.const (κ (sch.word .w8).ind) [])) =
      byteListE sch κ bs
  | [] => rfl
  | b :: bs => by
    rw [List.foldr_cons, bytesList_foldr_eq sch κ bs]
    rfl

/-- **`bytesTerm` equals `some (byteArrayE sch κ bs)`** whenever `BytesAddrsMatch` holds. -/
theorem bytesTerm_eq_byteArrayE {addrs : BytesAddrs} {key : Ixon.Address → Option KKey}
    {sch : ExtSchema} {κ : CId → KKey}
    (h : BytesAddrsMatch addrs key sch κ) (bs : List UInt8) :
    bytesTerm addrs key bs = some (byteArrayE sch κ bs) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  unfold bytesTerm
  simp only [h1, h2, h3, h4, h5, h6, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
    Option.some.injEq]
  rw [bytesList_foldr_eq sch κ bs]
  rfl

/-- Agreement between the compiler's `Exe.ByteArrayIds` and the grounding schema `sch`. -/
def IdsMatchSchema (ids : Exe.ByteArrayIds) (sch : ExtSchema) : Prop :=
  ids.baMk = sch.byteArray.mkCtor ∧
  ids.arrMk = sch.byteArray.arrayMkCtor ∧
  ids.listNil = sch.list.nilCtor ∧
  ids.listCons = sch.list.consCtor

/-- Boolean decision for `IdsMatchSchema`. -/
def idsMatchSchemaB (ids : Exe.ByteArrayIds) (sch : ExtSchema) : Bool :=
  (ids.baMk == sch.byteArray.mkCtor) &&
  (ids.arrMk == sch.byteArray.arrayMkCtor) &&
  (ids.listNil == sch.list.nilCtor) &&
  (ids.listCons == sch.list.consCtor)

theorem idsMatchSchema_of_check {ids : Exe.ByteArrayIds} {sch : ExtSchema}
    (h : idsMatchSchemaB ids sch = true) : IdsMatchSchema ids sch := by
  unfold idsMatchSchemaB at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨h1, h2, h3, h4⟩

private theorem srcByteList?_eq_byteListVal? {p : Program} {ids : Exe.ByteArrayIds}
    {sch : ExtSchema} (h : IdsMatchSchema ids sch) (pList : Slot) :
    ∀ bs : List UInt8, Recheck.srcByteList? p ids pList bs = byteListVal? p sch pList bs
  | [] => by simp [Recheck.srcByteList?, byteListVal?, h.2.2.1]
  | b :: bs => by
    simp only [Recheck.srcByteList?, byteListVal?, h.2.2.2,
      srcByteList?_eq_byteListVal? h pList bs]

/-- **`Recheck.srcByteArray?` equals `byteArrayVal?`** whenever `IdsMatchSchema` holds. -/
theorem srcByteArray?_eq_byteArrayVal? {p : Program} {ids : Exe.ByteArrayIds}
    {sch : ExtSchema} (h : IdsMatchSchema ids sch) (pArr pList : Slot) (bs : List UInt8) :
    Recheck.srcByteArray? p ids pArr pList bs = byteArrayVal? p sch pArr pList bs := by
  simp only [Recheck.srcByteArray?, byteArrayVal?, h.1, h.2.1,
    srcByteList?_eq_byteListVal? h pList bs]

/-! ## `GroundedByte`: canonical-result grounding for `ByteArray → res` roots -/

section GroundedByte

variable {V : Type u} [Ix.Kernel.SetTheory V] {env : KEnv}

/-- **`rootSound_coreWK_byte` at a canonical result**: mirrors `GroundRoot.rootCanon_coreWK`
using `IxCCGrounding.ByteRoot.relV_byteArrayVal`. -/
theorem rootCanon_coreWK_byte {M : Model V env} (hL : LawsCore M) (hgr : GradedLaw M.cval env)
    {p : Program} {sch : ExtSchema} {κ : CId → KKey}
    {lpsOf : CId → List Nat} {ann : IxCC.Src.Relevance.Ann} {Sl : List CId} {root : CId}
    {res : FoTy} {R Wd : Prop} {Kd : CId → Prop}
    (hG : GroundFactsWithK R Wd Kd p env κ lpsOf ann (· ∈ Sl))
    (hR : RootFactsExt p env sch κ ann (· ∈ Sl) root [.byteArray] res.toExt)
    {Ok' : CId → Levels → Prop} (hAllK : ∀ k, AllP M p κ lpsOf (· ∈ Sl) Ok' k)
    (hOkR : Ok' root [])
    (hCtors : ByteArrayCtors p env sch κ lpsOf (· ∈ Sl) Ok')
    {bs : List UInt8} {vBa : Value}
    (hBa : byteArrayVal? p sch (u8TypeSlot sch) (u8TypeSlot sch) bs = some vBa)
    {k : Nat} {v : Value}
    (hrun : IxCC.Src.run p k root [vBa] = .ok v)
    (hcan : CanonAt p res v) (φ : LevelParam → Nat) (ρ : BVarIdx → V) (X : V)
    (hX : Denotes M.cval env φ ρ (.app (.const (κ root) []) (byteArrayE sch κ bs)) X) :
    Denotes M.cval env φ ρ (canonTerm κ v) X := by
  have hN := hG.natBasis
  have hF0 := natFacts M hN φ
  have hAll := hAllK k
  obtain ⟨ci, hfr, hlr, htr⟩ := hR.stored
  have hBaSt : ExtTypeStored p env sch κ (· ∈ Sl) .byteArray := hR.argTypes .byteArray (by simp)
  obtain ⟨hNatSt, hBA⟩ := hBaSt
  rw [IxCC.Src.run_eq] at hrun
  obtain ⟨f, hf, happ⟩ := Result.bind_eq_ok_iff.mp hrun
  obtain ⟨ci2, hf2, hlps⟩ := hG.faith.stored root hR.mem
  rw [hfr] at hf2
  cases hf2
  have hlv : LvAt φ (lpsOf root) [] := by rw [← hlps, hlr]; intro i _ h; simp at h
  have hrelf := hAll.evalConst [] root f φ hf hR.mem hOkR hlv
  obtain ⟨F, A, hFd, hAd, rfl⟩ := den_app.mp hX
  obtain rfl : F = M.cval (κ root) φ := (den_const0 hfr hlr).mp hFd
  obtain ⟨ciU, hfU, hlU, _⟩ := hBA.u8.ty
  obtain ⟨ciAM, _, _, _, hfAM, hlAM, _⟩ := hBA.arrayMk
  obtain ⟨ciBI, hfBI, hlBI, _⟩ := hBA.baInd
  obtain ⟨ciBM, _, hfBM, hlBM, _⟩ := hBA.baMk
  have hDenBa : Denotes M.cval env φ ρ (byteArrayE sch κ bs) (byteArraySet M sch κ φ bs) :=
    .app ((den_const0 hfBM hlBM).mpr rfl)
      (.app (.app ((den_const_zero1 hL.cval_params hfAM hlAM).mpr rfl) ((den_const0 hfU hlU).mpr rfl))
        ((byteListE_den M hL.cval_params hNatSt hBA φ ρ bs _).mpr rfl))
  obtain rfl : A = byteArraySet M sch κ φ bs := Denotes_functional hAd hDenBa
  obtain ⟨hRelBa, hMemBa⟩ :=
    relV_byteArrayVal M hL.cval_params hL.nat_accel hgr hNatSt hBA hCtors φ hBa
  obtain ⟨TT, hTT, hmem⟩ := mem_key M hfr φ ρ
  rw [htr] at hTT
  have hFit : Fits M.cval env φ ρ
      (piTele [((FoTyExt.byteArray).kexpr sch κ, { pw := PropWhen.never })] (res.toExt.kexpr sch κ))
      [byteArraySet M sch κ φ bs]
      (push (byteArraySet M sch κ φ bs) ρ)
      (res.toExt.kexpr sch κ) :=
    .cons ((den_const0 hfBI hlBI).mpr rfl) hMemBa .nil
  have hchain : AppChain (M.cval (κ root) φ) [byteArraySet M sch κ φ bs] :=
    appChain_of_fits _ _ hTT hmem hFit (by simp) (fun b hb => by
      simp only [List.mem_map, List.mem_singleton, exists_eq_left] at hb
      subst hb
      simp [regime])
  have hrelv := hAll.applyAll f [.val vBa] v _ [byteArraySet M sch κ φ bs] happ hrelf
    (.cons (.val hRelBa) .nil) hchain
  simp only [List.foldl_cons, List.foldl_nil] at hrelv
  cases res with
  | nat =>
    obtain ⟨w, rfl⟩ := hcan
    rw [relV_lit_eq hL hN φ hrelv]
    exact (lit_den M hF0 ρ w _).mpr rfl
  | enum D =>
    obtain ⟨c, ls, ps, s, lv, i, tyc, rfl, hdc⟩ := hcan
    have hE : EnumStored p env κ (· ∈ Sl) D := hR.resType.1
    obtain ⟨safe, ty, cs, hd, -, hctors, hback⟩ := hR.resType.1
    generalize hXv : app (M.cval (κ root) φ) (byteArraySet M sch κ φ bs) = Xv at hrelv ⊢
    cases hrelv with
    | @con _ _ _ _ ψ cvC np nf Ps Fs ρc σc Rc hSc _ hfc' hPl hFl _ hfs _ =>
    have hc : cs[i]? = some c := hback c hSc s lv i 0 0 tyc hdc
    obtain ⟨_, hden, _⟩ := enum_argWK (M := M) (Ok' := Ok') hG.faith hE hd hc φ
    obtain ⟨_, _, cvc, hfc, hlc, _⟩ := hctors i c hc
    obtain rfl := List.eq_nil_of_length_eq_zero (relVs_length hfs)
    have hnf : nf = 0 := by simpa using hFl.symm
    subst hnf
    rw [hfc] at hfc'
    simp only [Option.some.injEq, ConstantInfo.ctorInfo.injEq] at hfc'
    obtain ⟨rfl, rfl, -⟩ := hfc'
    obtain rfl := List.eq_nil_of_length_eq_zero hPl
    rw [List.nil_append, List.foldl_nil,
      hL.cval_params _ _ hfc ψ φ (by simp [ConstantInfo.toConstantVal, hlc])]
    exact (hden ρ _).mpr rfl

/-- **The decided hypotheses of the Pc-Prop `ByteArray`-input root theorem** (on `selEnv`). -/
structure GroundedByte (p : Program) (env : KEnv) (sch : ExtSchema) (κ : CId → KKey)
    (lpsOf : CId → List Nat) (ann : IxCC.Src.Relevance.Ann) (Sl : List CId)
    (Inst : List (CId × Levels)) (root : CId) (res : FoTy) : Prop where
  check : groundCheckWPP p (selEnv p env κ Sl) κ lpsOf ann Sl = true
  noCanon : noCanonAB p (selEnv p env κ Sl) κ Sl = true
  litDefs : litDefsB (selEnv p env κ Sl) = true
  inst : instCheckB p (selEnv p env κ Sl) κ lpsOf [root] Inst = true
  headRegime : headRegimeSB p (selEnv p env κ Sl) κ lpsOf ann Sl = true
  root : RootFactsExt p (selEnv p env κ Sl) sch κ ann (· ∈ Sl) root [.byteArray] res.toExt
  ctors : ByteArrayCtors p (selEnv p env κ Sl) sch κ lpsOf (· ∈ Sl) (OkIn p ann Inst)

/-- **Combined semantic soundness (`GroundedByte.same`)**: in every model of `env`, the root
applied to `byteArrayE sch κ bs` and the canonical result's term both denote the same set. -/
theorem GroundedByte.same {p : Program} {sch : ExtSchema} {κ : CId → KKey}
    {lpsOf : CId → List Nat} {ann : IxCC.Src.Relevance.Ann} {Sl : List CId}
    {Inst : List (CId × Levels)} {root : CId} {res : FoTy}
    (h : GroundedByte p env sch κ lpsOf ann Sl Inst root res)
    (M : Model V env) {bs : List UInt8} {vBa : Value} {k : Nat} {v : Value}
    (hBa : byteArrayVal? p sch (u8TypeSlot sch) (u8TypeSlot sch) bs = some vBa)
    (hrun : IxCC.Src.run p k root [vBa] = .ok v)
    (hcan : CanonAt p res v) (φ : LevelParam → Nat) (ρ : BVarIdx → V) :
    ∃ X, Denotes M.cval env φ ρ (.app (.const (κ root) []) (byteArrayE sch κ bs)) X ∧
      Denotes M.cval env φ ρ (canonTerm κ v) X := by
  have hS := selRetype_selEnv p env κ Sl
  obtain ⟨M', hc⟩ := model_selRetype M hS
  have hden := denotes_selRetype hS M.cval φ
  have hwp := groundCheckWP_of_WPP h.check
  obtain ⟨hseeds, hI, hU⟩ := instFacts_of_check h.inst
  have hG := groundFactsWP_of_check hwp
  have hC := caseFactsReadP_of_checkWP hwp
  have hPU := punitPropFacts_of_checkWPP h.check
  have hNC := noCanonA_of_check h.noCanon
  have hLD := litDefs_of_check h.litDefs
  have hroot : (root, ([] : Levels)) ∈ Inst := hseeds root (List.mem_singleton_self _)
  have hH := headRegimeS_of_sansK (sansK_of_checkWP hwp) h.headRegime
  have hT := sitesOk_of_headRegime M'.defn_value M'.graded hH
  have hLN := lawsNoCanon_of_model M' hLD
  -- Existence of denotation in `M'` (and hence in `M`)
  obtain ⟨ci, hfr, hlr, -⟩ := h.root.stored
  have hBaSt : ExtTypeStored p (selEnv p env κ Sl) sch κ (· ∈ Sl) .byteArray :=
    h.root.argTypes .byteArray (by simp)
  obtain ⟨hNatSt, hBA⟩ := hBaSt
  obtain ⟨ciU, hfU, hlU, _⟩ := hBA.u8.ty
  obtain ⟨ciAM, _, _, _, hfAM, hlAM, _⟩ := hBA.arrayMk
  obtain ⟨ciBM, _, hfBM, hlBM, _⟩ := hBA.baMk
  have hApp' : Denotes M'.cval (selEnv p env κ Sl) φ ρ
      (.app (.const (κ root) []) (byteArrayE sch κ bs))
      (app (M'.cval (κ root) φ) (byteArraySet M' sch κ φ bs)) :=
    .app ((den_const0 hfr hlr).mpr rfl)
      (.app ((den_const0 hfBM hlBM).mpr rfl)
        (.app (.app ((den_const_zero1 hLN.cval_params hfAM hlAM).mpr rfl) ((den_const0 hfU hlU).mpr rfl))
          ((byteListE_den M' hLN.cval_params hNatSt hBA φ ρ bs _).mpr rfl)))
  have hRes' := rootCanon_coreWK_byte (M := M') hLN.core M'.graded hG h.root
    (allPK (fundHypsK_of_instWPP hLN.core (.inr hNC.recs) hG hT hI hU
      (caseFires_of_instWP hLN.defn_value hLN.iota_rule hLN.cval_params hG.faith hG.natBasis hC
        hNC hU)
      (caseSubFires_of_instWPP hLN.defn_value hLN.iota_rule hLN.cval_params hG.faith hC hNC hPU)
      (wordFires_of_facts hLN.core M'.proj_law M'.graded hG.natBasis hG.faith.words)
      (strFacts_of_noE9B (noE9_of_sansK (sansK_of_checkWP hwp)))))
    ⟨h.root.ok, hroot⟩ h.ctors hBa hrun hcan φ ρ _ hApp'
  rw [hc, hden] at hApp' hRes'
  exact ⟨_, hApp', hRes'⟩

end GroundedByte

/-! ## `EnvReading`-parametric pure verifier for standard-input executables (`verifySoundStdin`) -/

/-- Shape decision for a `ByteArray → res` root (`res : FoTy`). -/
def shapeByteRootB (p : Program) (sc : SrcShape.Cert) (ids : Exe.ByteArrayIds)
    (root : CId) (dBa dArr dList : Nat) : FoTy → Bool
  | .nat =>
    SrcShape.byteRootShapeOk p sc ids root dBa dArr dList .nat &&
    decide (Recheck.resultTy p root = some .nat)
  | .enum D =>
    SrcShape.byteRootShapeOk p sc ids root dBa dArr dList (.enum D) &&
    (SrcShape.lookupEnum sc.enums D).isSome

/-- Grounding decision for a `ByteArray → res` root on `env' = selEnv`. -/
def groundOkStdinB (src : Program) (ann : Src.Relevance.Ann) (I : Lam.Erase.Input) (view : View)
    (ids : Exe.ByteArrayIds) (key : Ixon.Address → Option KKey)
    (target addr : Ixon.Address) (addrs : BytesAddrs) (root : CId) (sch : ExtSchema) (res : FoTy)
    (κ : CId → KKey) (lpsOf : CId → List Nat) (Sl : List CId) (env' : KEnv)
    (Inst : List (CId × Levels)) : Bool :=
  rootCheckExt src env' sch κ Sl ann root [.byteArray] res.toExt &&
  byteArrayCtorsB src env' sch κ lpsOf ann Sl Inst &&
  groundCheckWPP src env' κ lpsOf ann Sl &&
  noCanonAB src env' κ Sl &&
  litDefsB env' &&
  instCheckB src env' κ lpsOf [root] Inst &&
  headRegimeSB src env' κ lpsOf ann Sl &&
  decide (addr = target) &&
  decide (key target = some (κ root)) &&
  bytesAddrsMatchB addrs key sch κ &&
  idsMatchSchemaB ids sch &&
  resultOkB src I view key κ res

/-- The claim's `Abi` for a `stdinBytes` root with result `res`. -/
def abiOfStdin (src : Program) (I : Lam.Erase.Input) (view : View)
    (addrs : BytesAddrs) (res : FoTy) : Abi :=
  { convention := .stdinBytes addrs, params := [], result := resOf src I view res }

/-- **Pure `Bool` grounding + root-shape + ABI check for `stdinBytes` roots**,
parameterized by an arbitrary `r : EnvReading` (zero `String`, zero `HashSet`). -/
def groundShapeStdinPred (claim : Claim) (addrs : BytesAddrs) (r : EnvReading)
    (sc : SrcShape.Cert) (sch : ExtSchema) (dBa dArr dList : Nat)
    (κ : Src.NatMap KKey) (Sl : List CId) (Inst : List (CId × Levels))
    (src : Program) (checked : Src.Relevance.Checked) (ann : Src.Relevance.Ann)
    (view : View) (ids : Exe.ByteArrayIds) : Bool :=
  match src.roots.head? with
  | none => false
  | some (addr, root) =>
    match resTy src root with
    | none => false
    | some res =>
      let κFn := keyFnOfMap κ
      let tab := KTab.of r.kenv
      let lpsOf := lpsMapK tab κFn
      let env' := selEnv src r.kenv κFn Sl
      let I := Lam.Erase.Input.ofProgram src checked
      budgetBK src tab κFn Sl &&
      groundOkStdinB src ann I view ids r.keyAt claim.target addr addrs root sch res
        κFn lpsOf Sl env' Inst &&
      shapeByteRootB src sc ids root dBa dArr dList res &&
      decide (abiOfStdin src I view addrs res = claim.abi)

/-- **Pure, kernel-reducible soundness verifier for `stdinBytes` executables
(`verifySoundStdin`)**: replays `Recheck.runBytes`, rebuilds `Exe.buildBytes`,
verifies core byte equality, shape certificate (`SrcShape.certOk` +
`shapeByteRootB`), and `EnvReading`-parametric `ByteArray`-input grounding +
`BytesAddrs` alignment, returning deterministic `Option QualityMetrics`. -/
def verifySoundStdin
    (claim : Claim)
    (r : EnvReading)
    (core : ByteArray)
    (cfg : Recheck.Config) (P : Src.Program) (cert : Recheck.Cert)
    (sc : SrcShape.Cert) (sch : ExtSchema) (dBa dArr dList : Nat)
    (κ : Src.NatMap KKey) (Sl : List CId) (Inst : List (CId × Levels)) :
    Option QualityMetrics :=
  match claim.abi.convention with
  | .argvDecimal => none
  | .stdinBytes addrs =>
    match Recheck.runBytes cfg P cert with
    | .error _ => none
    | .ok a =>
      match a.roots.head? with
      | none => none
      | some r0 =>
        match Exe.rootByteArrayIds? a.src r0 with
        | none => none
        | some ids =>
          match Exe.buildBytes a claim.layout with
          | .error _ => none
          | .ok ⟨_, ce⟩ =>
            if X86.ELF.bytesEq core ce.checked.bytes &&
               SrcShape.certOk a.src sc &&
               groundShapeStdinPred claim addrs r sc sch dBa dArr dList κ Sl Inst
                 a.src a.checked cert.relevance (a.front.view 0) ids then
              some (computeQualityMetrics a core 0)
            else none

/-- Variant of `verifySoundStdin` taking the constant-key map as `List (CId × KKey)`. -/
def verifySoundStdinList
    (claim : Claim)
    (r : EnvReading)
    (core : ByteArray)
    (cfg : Recheck.Config) (P : Src.Program) (cert : Recheck.Cert)
    (sc : SrcShape.Cert) (sch : ExtSchema) (dBa dArr dList : Nat)
    (κ : List (CId × KKey)) (Sl : List CId) (Inst : List (CId × Levels)) :
    Option QualityMetrics :=
  verifySoundStdin claim r core cfg P cert sc sch dBa dArr dList (keyMapOfList κ) Sl Inst

/-! ## `EnvReading`-parametric `stdinBytes` grounding soundness -/

/-- `EnvReading`-parametric grounding facts for a `stdinBytes` root. -/
def GroundOkStdinR (r : EnvReading) (src : Program) (I : Lam.Erase.Input) (view : View)
    (ids : Exe.ByteArrayIds) (target : Ixon.Address) (addrs : BytesAddrs) (abi : Abi) : Prop :=
  ∃ (sch : ExtSchema) (κ : CId → KKey) (lpsOf : CId → List Nat) (ann : Src.Relevance.Ann)
      (Sl : List CId) (Inst : List (CId × Levels)) (root : CId) (res : FoTy),
    src.roots.head? = some (target, root) ∧
    resTy src root = some res ∧
    r.keyAt target = some (κ root) ∧
    BytesAddrsMatch addrs r.keyAt sch κ ∧
    IdsMatchSchema ids sch ∧
    GroundedByte src r.kenv sch κ lpsOf ann Sl Inst root res ∧
    ResultOk src I view r.keyAt κ res abi.result

theorem GroundOkStdinR.target_key {r : EnvReading} {src : Program} {I : Lam.Erase.Input}
    {view : View} {ids : Exe.ByteArrayIds} {target : Ixon.Address} {addrs : BytesAddrs} {abi : Abi}
    (h : GroundOkStdinR r src I view ids target addrs abi) :
    r.keyAt target ≠ none := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hk, _⟩ := h
  rw [hk]
  exact Option.some_ne_none _

theorem GroundOkStdinR.result_not_word {r : EnvReading} {src : Program} {I : Lam.Erase.Input}
    {view : View} {ids : Exe.ByteArrayIds} {target : Ixon.Address} {addrs : BytesAddrs} {abi : Abi}
    (h : GroundOkStdinR r src I view ids target addrs abi) (bits : Nat) (a : Ixon.Address) :
    abi.result ≠ ResTy.word bits a := by
  obtain ⟨_, _, _, _, _, _, _, res, _, _, _, _, _, _, hRes⟩ := h
  intro hw
  cases res with
  | nat =>
    have h1 : abi.result = ResTy.nat := hRes
    rw [h1] at hw; cases hw
  | enum D =>
    obtain ⟨addrs', h1, -⟩ := hRes
    rw [h1] at hw; cases hw

theorem GroundOkStdinR.result_not_data {r : EnvReading} {src : Program} {I : Lam.Erase.Input}
    {view : View} {ids : Exe.ByteArrayIds} {target : Ixon.Address} {addrs : BytesAddrs} {abi : Abi}
    (h : GroundOkStdinR r src I view ids target addrs abi) (ty : DataTy) :
    abi.result ≠ ResTy.data ty := by
  obtain ⟨_, _, _, _, _, _, _, res, _, _, _, _, _, _, hRes⟩ := h
  intro hw
  cases res with
  | nat =>
    have h1 : abi.result = ResTy.nat := hRes
    rw [h1] at hw; cases hw
  | enum D =>
    obtain ⟨addrs', h1, -⟩ := hRes
    rw [h1] at hw; cases hw

theorem groundShapeStdinPred_sound {claim : Claim} {addrs : BytesAddrs} {r : EnvReading}
    {sc : SrcShape.Cert} {sch : ExtSchema} {dBa dArr dList : Nat}
    {κ : Src.NatMap KKey} {Sl : List CId} {Inst : List (CId × Levels)}
    {src : Program} {checked : Src.Relevance.Checked} {ann : Src.Relevance.Ann}
    {view : View} {ids : Exe.ByteArrayIds}
    (h : groundShapeStdinPred claim addrs r sc sch dBa dArr dList κ Sl Inst
      src checked ann view ids = true) :
    GroundOkStdinR r src (Lam.Erase.Input.ofProgram src checked) view ids claim.target addrs claim.abi ∧
    ∃ (root : CId) (res : FoTy),
      src.roots.head? = some (claim.target, root) ∧
      resTy src root = some res ∧
      shapeByteRootB src sc ids root dBa dArr dList res = true := by
  unfold groundShapeStdinPred at h
  cases hr : src.roots.head? with
  | none => rw [hr] at h; cases h
  | some ar =>
    obtain ⟨addr, root⟩ := ar
    rw [hr] at h
    dsimp only at h
    cases hres : resTy src root with
    | none => rw [hres] at h; cases h
    | some res =>
      rw [hres] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨-, hok⟩, hshape⟩, habi⟩ := h
      unfold groundOkStdinB at hok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hRext, hCtors⟩, hWPP⟩, hNC⟩, hLD⟩, hInst⟩, hHR⟩, haddr⟩, hkey⟩,
        hAddrs⟩, hIds⟩, hResOk⟩ := hok
      subst haddr
      refine ⟨?_, root, res, rfl, hres, hshape⟩
      rw [← habi]
      exact ⟨sch, keyFnOfMap κ, lpsMapK (KTab.of r.kenv) (keyFnOfMap κ), ann, Sl, Inst, root, res,
        hr, hres, hkey, bytesAddrsMatch_of_check hAddrs, idsMatchSchema_of_check hIds,
        ⟨hWPP, hNC, hLD, hInst, hHR, rootFactsExt_of_check hRext, byteArrayCtors_of_check hCtors⟩,
        resultOk_sound hResOk⟩

/-! ## Canonical results and `AgreesStdin` from `srcByteEval` -/

/-- `Src.run` returns canonical forms at root 0 for every canonical byte-array value of `bs`. -/
def ReturnsCanonByte (p : Program) (ids : Exe.ByteArrayIds) (pArr pList : Slot)
    (bs : List UInt8) : Prop :=
  ∀ (addr : Ixon.Address) (root : CId) (vBa : Value) (k : Nat) (v : Value),
    p.roots.head? = some (addr, root) →
    Recheck.srcByteArray? p ids pArr pList bs = some vBa →
    IxCC.Src.run p k root [vBa] = .ok v →
    CanonResult p root v

theorem returnsCanonByte_of_shape {p : Program} {sc : SrcShape.Cert} {ids : Exe.ByteArrayIds}
    {addr : Ixon.Address} {root : CId} {dBa dArr dList : Nat} {res : FoTy}
    (hc : SrcShape.certOk p sc = true)
    (hroot : p.roots.head? = some (addr, root))
    (hres : resTy p root = some res)
    (hs : shapeByteRootB p sc ids root dBa dArr dList res = true)
    (pArr pList : Slot) (bs : List UInt8) :
    ReturnsCanonByte p ids pArr pList bs := by
  intro addr' root' vBa k v hroot' hvBa hrun
  have hrr : root' = root := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
  subst hrr
  refine ⟨res, hres, ?_⟩
  cases res with
  | nat =>
    simp only [shapeByteRootB, Bool.and_eq_true] at hs
    have hok := SrcShape.byteRun_ok_of_cert hc hs.1 pArr pList bs hvBa k
    rw [hrun] at hok
    rcases hok with hto | ⟨v', heq, hvv⟩
    · cases hto
    · cases heq
      exact hvv.nat_inv
  | enum D =>
    simp only [shapeByteRootB, Bool.and_eq_true] at hs
    have hok := SrcShape.byteRun_ok_of_cert hc hs.1 pArr pList bs hvBa k
    rw [hrun] at hok
    rcases hok with hto | ⟨v', heq, hvv⟩
    · cases hto
    · cases heq
      obtain ⟨c, ls, cs, rfl, hI, hcm⟩ := hvv.enum_inv
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hcm
      have hsig := SrcShape.sigOk_of_cert hc
      obtain ⟨s, lv, ty, hdc, -, -⟩ := hsig.enums D cs hI i c hi
      exact ⟨c, ls, [], s, lv, i, ty, rfl, hdc⟩

theorem agreesStdin_of_srcByteEvalR {claim : Claim} {addrs : BytesAddrs} {r : EnvReading}
    {a : Recheck.Artifact} {ids : Exe.ByteArrayIds} {sch : ExtSchema}
    {κ : CId → KKey} {lpsOf : CId → List Nat} {ann : Src.Relevance.Ann}
    {Sl : List CId} {Inst : List (CId × Levels)} {root : CId} {res : FoTy}
    (hroot : a.src.roots.head? = some (claim.target, root))
    (hres : resTy a.src root = some res)
    (hkey : r.keyAt claim.target = some (κ root))
    (hAddrs : BytesAddrsMatch addrs r.keyAt sch κ)
    (hIds : IdsMatchSchema ids sch)
    (hG : GroundedByte a.src r.kenv sch κ lpsOf ann Sl Inst root res)
    (hRes : ResultOk a.src (Lam.Erase.Input.ofProgram a.src a.checked) (a.front.view 0)
      r.keyAt κ res claim.abi.result)
    (hnat : ViewNat (a.front.view 0))
    {bs : List UInt8}
    (hcanon : ReturnsCanonByte a.src ids (u8TypeSlot sch) (u8TypeSlot sch) bs)
    {o : Obs}
    (h : IxCC.Exe.Bytes.srcByteEval a ids (u8TypeSlot sch) (u8TypeSlot sch) bs (some o)) :
    ∃ answer, o = abiObs claim.abi answer ∧ AgreesStdin.{u} claim addrs r bs answer := by
  obtain ⟨root', vBa, k, v, hsrc0, hvBa, hrun, hview⟩ := h
  have hroot0 : a.src.roots[0]? = some (claim.target, root) := by
    rw [← List.head?_eq_getElem?]; exact hroot
  rw [hroot0, Option.map_some, Option.some.injEq] at hsrc0
  subst hsrc0
  obtain ⟨res', hres', hcan⟩ := hcanon _ root vBa k v hroot hvBa hrun
  rw [hres] at hres'
  cases hres'
  have hBaVal : byteArrayVal? a.src sch (u8TypeSlot sch) (u8TypeSlot sch) bs = some vBa := by
    rwa [← srcByteArray?_eq_byteArrayVal? hIds]
  have hBT : bytesTerm addrs r.keyAt bs = some (byteArrayE sch κ bs) :=
    bytesTerm_eq_byteArrayE hAddrs bs
  have hcan0 := hcan
  cases res with
  | nat =>
    obtain ⟨n, rfl⟩ := hcan
    have hview' : a.front.view 0 (obsOf (Lam.Erase.Input.ofProgram a.src a.checked) (.lit n)) =
        some (some o) := hview
    have ho : o = .nat n := hnat n o (by rw [obsOf_lit] at hview'; exact hview')
    have hr : claim.abi.result = ResTy.nat := hRes
    refine ⟨.nat n, by rw [ho]; rfl, ?_⟩
    unfold AgreesStdin
    refine ⟨κ root, byteArrayE sch κ bs, litE n, hkey, hBT, by simp only [answerTerm, hr], ?_⟩
    intro V _ M φ ρ
    exact hG.same M hBaVal hrun hcan0 φ ρ
  | enum D =>
    obtain ⟨c, ls, ps, s, lv, i, ty, rfl, hdc⟩ := hcan
    obtain ⟨addrs', hr, -, hall⟩ := hRes
    obtain ⟨hl, t, hvt, haddr, hk⟩ := hall c s lv i ty hdc
    have hview' : a.front.view 0 (obsOf (Lam.Erase.Input.ofProgram a.src a.checked)
        (.con c ls ps [])) = some (some o) := hview
    have ho : o = .ctor t [] := by
      rw [obsOf_con hl, hvt] at hview'
      cases hview'
      rfl
    refine ⟨.node t [], by rw [ho]; rfl, ?_⟩
    unfold AgreesStdin
    refine ⟨κ root, byteArrayE sch κ bs, .const (κ c) [], hkey, hBT,
      by simp only [answerTerm, hr, haddr, Option.bind_some, hk, Option.map_some], ?_⟩
    intro V _ M φ ρ
    exact hG.same M hBaVal hrun hcan0 φ ρ

private theorem answer_lt_of_agreesStdinR {claim : Claim} {addrs : BytesAddrs} {r : EnvReading}
    {src : Program} {I : Lam.Erase.Input} {view : View} {ids : Exe.ByteArrayIds}
    (hok : GroundOkStdinR r src I view ids claim.target addrs claim.abi)
    {bs : List UInt8} {t : Nat} {fs : List Answer}
    (hag : AgreesStdin.{u} claim addrs r bs (.node t fs)) {cs : List Ixon.Address}
    (hr : claim.abi.result = ResTy.enum cs) : t < 2 ^ 63 := by
  obtain ⟨_, _, _, _, _, _, _, res, _, _, _, _, _, _, hRes⟩ := hok
  cases res with
  | nat =>
    have h1 : claim.abi.result = ResTy.nat := hRes
    rw [hr] at h1; cases h1
  | enum D =>
    obtain ⟨addrs', hr', hlt, -⟩ := hRes
    rw [hr] at hr'
    have hcs : addrs' = cs := by cases hr'; rfl
    rw [hcs] at hlt
    obtain ⟨target, arg, out, -, -, hterm, -⟩ := hag
    cases fs with
    | cons f fs => simp [answerTerm, hr] at hterm
    | nil =>
      simp only [answerTerm, hr] at hterm
      cases hget : cs[t]? with
      | none => rw [hget] at hterm; cases hterm
      | some a =>
        obtain ⟨h2, -⟩ := List.getElem?_eq_some_iff.mp hget
        omega

private theorem render_eq_of_obsStdinR {claim : Claim} {addrs : BytesAddrs} {r : EnvReading}
    {src : Program} {I : Lam.Erase.Input} {view : View} {ids : Exe.ByteArrayIds}
    (hok : GroundOkStdinR r src I view ids claim.target addrs claim.abi)
    {bs : List UInt8} {answer : Answer}
    (hag : AgreesStdin.{u} claim addrs r bs answer) {result : ResultKind} {v : Nat}
    (hmatch : PlainCallMatches result (.ok (some (IxCC.Exe.Plain.resultObs result v))) (.value v))
    (hobs : IxCC.Exe.Plain.resultObs result v = abiObs claim.abi answer) :
    claim.abi.render answer = renderPlain result v ∧ (renderPlain result v).length < 2 ^ 63 := by
  have hag0 := hag
  obtain ⟨target, arg, out, -, -, hterm, -⟩ := hag
  cases hr : claim.abi.result with
  | word bits a => exact absurd hr (hok.result_not_word bits a)
  | data ty => exact absurd hr (hok.result_not_data ty)
  | nat =>
    cases answer with
    | node t fs => simp [answerTerm, hr] at hterm
    | nat n =>
      cases result with
      | nat =>
        simp only [IxCC.Exe.Plain.resultObs, abiObs, Obs.nat.injEq] at hobs
        subst hobs
        have hv : v < 2 ^ 63 := (show _ ∧ v < 2 ^ 63 from hmatch).2
        have hl := (natDecimal_length_le v hv).2
        exact ⟨by simp [Abi.render, Abi.resultKind, hr], by simp [renderPlain]; omega⟩
      | enum k => simp [IxCC.Exe.Plain.resultObs, abiObs] at hobs
  | enum cs =>
    cases answer with
    | nat n => simp [answerTerm, hr] at hterm
    | node t fs =>
      have hlt := answer_lt_of_agreesStdinR hok hag0 hr
      cases result with
      | nat => simp [IxCC.Exe.Plain.resultObs, abiObs] at hobs
      | enum k =>
        simp only [IxCC.Exe.Plain.resultObs, abiObs, Obs.ctor.injEq, and_true] at hobs
        subst hobs
        have hl := (natDecimal_length_le v hlt).2
        exact ⟨by simp [Abi.render, Abi.resultKind, hr, renderPlain], by simp [renderPlain]; omega⟩

/-- The body of `Tier1Stdin` over any `r : EnvReading` and file `exe` (using `FileTrace exe`). -/
def Tier1StdinOnFile.{w} (claim : Claim) (addrs : BytesAddrs) (r : EnvReading)
    (exe : ByteArray) : Prop :=
  ∀ args, ArgsOk args → ∀ s₀, LoadedFile exe args s₀ → ∀ σ, FileTrace exe s₀ σ →
    (stdout σ = [] ∨
      ∃ answer, args = [] ∧ EndOfInput σ ∧
        stdout σ <+: claim.abi.render answer ∧ AgreesStdin.{w} claim addrs r (stdin σ) answer) ∧
    (exitStatus σ = some 0 →
      ∃ answer, args = [] ∧ EndOfInput σ ∧
        stdout σ = claim.abi.render answer ∧ AgreesStdin.{w} claim addrs r (stdin σ) answer)

/-- Image-independent lift from escape-free `ByteExeOutcome` to both clauses of `Tier1Stdin`
over any `r : EnvReading`. -/
theorem tier1StdinClauses_of_outcomeR {claim : Claim} {addrs : BytesAddrs} {r : EnvReading}
    {a : Recheck.Artifact} {ids : Exe.ByteArrayIds} {sch : ExtSchema}
    {κ : CId → KKey} {lpsOf : CId → List Nat} {ann : Src.Relevance.Ann}
    {Sl : List CId} {Inst : List (CId × Levels)} {root : CId} {res : FoTy}
    (hroot : a.src.roots.head? = some (claim.target, root))
    (hres : resTy a.src root = some res)
    (hkey : r.keyAt claim.target = some (κ root))
    (hAddrs : BytesAddrsMatch addrs r.keyAt sch κ)
    (hIds : IdsMatchSchema ids sch)
    (hG : GroundedByte a.src r.kenv sch κ lpsOf ann Sl Inst root res)
    (hRes : ResultOk a.src (Lam.Erase.Input.ofProgram a.src a.checked) (a.front.view 0)
      r.keyAt κ res claim.abi.result)
    (hnat : ViewNat (a.front.view 0))
    (hcanon : ∀ bs : List UInt8, ReturnsCanonByte a.src ids (u8TypeSlot sch) (u8TypeSlot sch) bs)
    {result : ResultKind} {D cap : Nat} {args : List (List Nat)} {σ : List Sys}
    (h : IxCC.Exe.Bytes.ByteExeOutcome
      (IxCC.Exe.Bytes.srcByteEval a ids (u8TypeSlot sch) (u8TypeSlot sch))
      (fun _ => False) result D cap args σ) :
    (stdout σ = [] ∨
      ∃ answer, args = [] ∧ EndOfInput σ ∧
        stdout σ <+: claim.abi.render answer ∧ AgreesStdin.{u} claim addrs r (stdin σ) answer) ∧
    (exitStatus σ = some 0 →
      ∃ answer, args = [] ∧ EndOfInput σ ∧
        stdout σ = claim.abi.render answer ∧ AgreesStdin.{u} claim addrs r (stdin σ) answer) := by
  have hok : GroundOkStdinR r a.src (Lam.Erase.Input.ofProgram a.src a.checked) (a.front.view 0)
      ids claim.target addrs claim.abi :=
    ⟨sch, κ, lpsOf, ann, Sl, Inst, root, res, hroot, hres, hkey, hAddrs, hIds, hG, hRes⟩
  constructor
  · rcases stdout_of_byteOutcome h with h0 | ⟨bs, v, ρr, ρ', hargs, hrd, hmatch, hsrc, rfl, hprint⟩
    · exact Or.inl h0
    · obtain ⟨answer, hobs, hag⟩ :=
        agreesStdin_of_srcByteEvalR.{u} hroot hres hkey hAddrs hIds hG hRes hnat (hcanon bs) hsrc
      obtain ⟨ok, full, hw, hpf⟩ := hprint
      have hno : ∀ fd' b r', Sys.read fd' b r' ∉ ρ' :=
        noRead_of_prefix hpf (noRead_of_writeSeq hw)
      obtain ⟨hstdin, heof⟩ := stdin_and_eof_after_reads (D := D) hrd hno
      refine Or.inr ⟨answer, hargs, heof, ?_, by rwa [hstdin]⟩
      have hout : stdout (startedB D ++ (ρr ++ ρ')) = stdout ρ' := by
        unfold stdout
        rw [written_append, written_append,
          show written 1 (startedB D) = [] from rfl, written1_readsTo hrd]
        rfl
      rw [hout]
      obtain ⟨hre, hl⟩ := render_eq_of_obsStdinR hok hag hmatch hobs
      rw [hre]
      exact stdout_printsResult ⟨ok, full, hw, hpf⟩ hl
  · intro hexit
    obtain ⟨bs, v, ρr, full, hargs, hrd, hmatch, hsrc, rfl, hw⟩ := exit_of_byteOutcome h hexit
    obtain ⟨answer, hobs, hag⟩ :=
      agreesStdin_of_srcByteEvalR.{u} hroot hres hkey hAddrs hIds hG hRes hnat (hcanon bs) hsrc
    have hno : ∀ fd' b r', Sys.read fd' b r' ∉ full := noRead_of_writeSeq hw
    obtain ⟨hstdin, heof⟩ := stdin_and_eof_after_reads (D := D) hrd hno
    refine ⟨answer, hargs, heof, ?_, by rwa [hstdin]⟩
    have hout : stdout (startedB D ++ (ρr ++ full)) = stdout full := by
      unfold stdout
      rw [written_append, written_append,
        show written 1 (startedB D) = [] from rfl, written1_readsTo hrd]
      rfl
    rw [hout]
    obtain ⟨hre, hl⟩ := render_eq_of_obsStdinR hok hag hmatch hobs
    rw [hre]
    exact writeSeq_written_full hw hl

/-! ## `¬ ByteGoesWrong` from `GroundOkStdinR` and `shapeByteRootB` -/

private theorem byteNotGoesWrong_of_groundShapeR {r : EnvReading} {a : Recheck.Artifact}
    {ids : Exe.ByteArrayIds} {target : Ixon.Address} {addrs : BytesAddrs} {abi : Abi}
    (hok : GroundOkStdinR r a.src (Lam.Erase.Input.ofProgram a.src a.checked) (a.front.view 0)
      ids target addrs abi)
    {sc : SrcShape.Cert} (hc : SrcShape.certOk a.src sc = true)
    {root : CId} {dBa dArr dList : Nat} {res : FoTy}
    (hroot : a.src.roots.head? = some (target, root))
    (hres : resTy a.src root = some res)
    (hs : shapeByteRootB a.src sc ids root dBa dArr dList res = true)
    (pArr pList : Slot) (bs : List UInt8) :
    ¬ IxCC.Exe.Bytes.ByteGoesWrong a ids pArr pList bs := by
  have hroot0 : a.src.roots[0]? = some (target, root) := by
    rw [← List.head?_eq_getElem?]
    exact hroot
  cases res with
  | nat =>
    simp only [shapeByteRootB, Bool.and_eq_true, decide_eq_true_eq] at hs
    have hty : a.front.tys 0 = some ({}, .nat) := by
      simp [Recheck.Front.tys, show a.front.src = a.src from rfl, hroot0, Recheck.rootTy, hs.2]
    exact SrcShape.byteNotGoesWrong_of_cert_nat hc hroot0 hs.1 (.inr hty) pArr pList bs
  | enum D =>
    simp only [shapeByteRootB, Bool.and_eq_true] at hs
    obtain ⟨hbr, hB⟩ := hs
    obtain ⟨cs, hcs⟩ := Option.isSome_iff_exists.1 hB
    have hsig := SrcShape.sigOk_of_cert hc
    obtain ⟨_, _, _, _, _, _, root', res', hroot', hres', _, _, _, _, hRes⟩ := hok
    have hrr : root' = root := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
    rw [hrr, hres] at hres'
    have hD : FoTy.enum D = res' := Option.some.inj hres'
    subst hD
    obtain ⟨addrs', -, -, hall⟩ := hRes
    refine SrcShape.byteNotGoesWrong_of_cert_enum hc hroot0 hbr hcs ?_ pArr pList bs
    intro c' hc'
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hc'
    obtain ⟨s, lv, ty, hd, -, -⟩ := hsig.enums D cs hcs i c' hi
    obtain ⟨hl, t, hv, -, -⟩ := hall c' s lv i ty hd
    refine ⟨hl, ?_⟩
    show a.front.view 0 (obsOf (Lam.Erase.Input.ofProgram a.src a.checked) (.con c' [] [] [])) ≠ none
    rw [hv]
    exact Option.some_ne_none _

/-! ## Headline soundness theorems (`verifySoundStdin_tier1Core`, `verifySoundStdin_sound`, `verifySoundStdin_tier1Of`) -/

/-- **Reading-parametric soundness of `verifySoundStdin`** (zero `readEnv` or `Accepted`
assumption, directly composable with independent environment reading and trailered-ELF
transfer): any accepted `verifySoundStdin` call pins `r.keyAt claim.target ≠ none`,
`LayoutIs claim core`, both clauses of `Tier1Stdin` on `core` (`Tier1StdinOnFile`), and
exact static quality metrics `MetricsMatch`. -/
theorem verifySoundStdin_tier1Core {claim : Claim} {addrs : BytesAddrs}
    {r : EnvReading} {core : ByteArray}
    {cfg : Recheck.Config} {P : Src.Program} {cert : Recheck.Cert}
    {sc : SrcShape.Cert} {sch : ExtSchema} {dBa dArr dList : Nat}
    {κ : Src.NatMap KKey} {Sl : List CId} {Inst : List (CId × Levels)}
    {m : QualityMetrics}
    (hconv : claim.abi.convention = .stdinBytes addrs)
    (h : verifySoundStdin claim r core cfg P cert sc sch dBa dArr dList κ Sl Inst = some m) :
    r.keyAt claim.target ≠ none ∧
    LayoutIs claim core ∧
    Tier1StdinOnFile.{u} claim addrs r core ∧
    ∃ (a : Recheck.Artifact), Recheck.runBytes cfg P cert = .ok a ∧ MetricsMatch a core m := by
  unfold verifySoundStdin at h
  simp only [hconv] at h
  cases hrun : Recheck.runBytes cfg P cert with
  | error e => simp only [hrun] at h; cases h
  | ok a =>
    simp only [hrun] at h
    cases hhead : a.roots.head? with
    | none => simp only [hhead] at h; cases h
    | some r0 =>
      simp only [hhead] at h
      cases hids : Exe.rootByteArrayIds? a.src r0 with
      | none => simp only [hids] at h; cases h
      | some ids =>
        simp only [hids] at h
        cases hb : Exe.buildBytes a claim.layout with
        | error e => simp only [hb] at h; cases h
        | ok built =>
          obtain ⟨inp, ce⟩ := built
          simp only [hb] at h
          split at h
          · rename_i hcond
            simp only [Option.some.injEq] at h
            simp only [Bool.and_eq_true, X86.ELF.bytesEq_eq, beq_iff_eq] at hcond
            obtain ⟨⟨hbytes, hcertOk⟩, hground⟩ := hcond
            obtain ⟨hok, root, res, hroot, hres, hshape⟩ := groundShapeStdinPred_sound hground
            have hlay : LayoutIs claim core := by
              rw [hbytes]
              exact layoutIs_of_buildBytes hb
            have hexec : execImage ce.checked.bytes = ce.checked.bytes :=
              execImage_checked ce.checked
            have htier : Tier1StdinOnFile.{u} claim addrs r core := by
              rw [hbytes]
              have hok0 := hok
              obtain ⟨sch', κ', lpsOf', ann', Sl', Inst', root', res',
                hroot', hres', hkey', hAddrs', hIds', hG', hRes'⟩ := hok
              have hrr : root' = root :=
                (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
              subst hrr
              rw [hres] at hres'
              have hresEq : res = res' := Option.some.inj hres'
              subst hresEq
              have hnoWrong : ∀ bs : List UInt8,
                  ¬ IxCC.Exe.Bytes.ByteGoesWrong a ids (u8TypeSlot sch') (u8TypeSlot sch') bs :=
                fun bs => byteNotGoesWrong_of_groundShapeR hok0 hcertOk hroot hres hshape
                  (u8TypeSlot sch') (u8TypeSlot sch') bs
              have hcanon : ∀ bs : List UInt8,
                  ReturnsCanonByte a.src ids (u8TypeSlot sch') (u8TypeSlot sch') bs :=
                fun bs => returnsCanonByte_of_shape hcertOk hroot hres hshape
                  (u8TypeSlot sch') (u8TypeSlot sch') bs
              intro args _ s₀ hload σ hσ
              unfold FileTrace at hσ
              rw [hexec] at hσ
              have hout := IxCC.Exe.Bytes.byte_exe_sound hrun hb hhead hids
                (u8TypeSlot sch') (u8TypeSlot sch')
                (LoadedFile.toLoaded ce.checked hload) hσ
              have hout0 := byteExeOutcome_noWrong hout hnoWrong
              exact tier1StdinClauses_of_outcomeR.{u} hroot' hres hkey' hAddrs' hIds' hG' hRes'
                (viewNat_viewOf _ _ 0) hcanon hout0
            exact ⟨hok.target_key, hlay, htier, a, rfl, ⟨0, .inl rfl, h.symm⟩⟩
          · cases h

/-- **Headline `stdinBytes` soundness theorem (`verifySoundStdin_sound`)**:
if pure `verifySoundStdin` accepts a `stdinBytes` claim with quality metrics `m`,
and `r` is the reading of `envBytes` for `claim` whose kernel environment has a
model (`HasModel r.kenv`), then:
1. `Admits claim envBytes r`;
2. **`Tier1Stdin claim addrs envBytes core`** (both stdout-prefix and exit-0 full-output
   clauses, with `args = []`, `EndOfInput σ`, and `AgreesStdin` on `stdin σ`);
3. `LayoutIs claim core`;
4. `Recheck.runBytes cfg P cert = .ok a ∧ MetricsMatch a core m`. -/
theorem verifySoundStdin_sound {claim : Claim} {addrs : BytesAddrs}
    {envBytes core : ByteArray} {r : EnvReading}
    {cfg : Recheck.Config} {P : Src.Program} {cert : Recheck.Cert}
    {sc : SrcShape.Cert} {sch : ExtSchema} {dBa dArr dList : Nat}
    {κ : Src.NatMap KKey} {Sl : List CId} {Inst : List (CId × Levels)}
    {m : QualityMetrics}
    (hconv : claim.abi.convention = .stdinBytes addrs)
    (h : verifySoundStdin claim r core cfg P cert sc sch dBa dArr dList κ Sl Inst = some m)
    (hread : ReadsClaim claim envBytes r)
    (hmodel : HasModel.{u} r.kenv) :
    Admits.{u} claim envBytes r ∧
    Tier1Stdin.{u} claim addrs envBytes core ∧
    LayoutIs claim core ∧
    ∃ (a : Recheck.Artifact), Recheck.runBytes cfg P cert = .ok a ∧ MetricsMatch a core m := by
  obtain ⟨hkey, hlay, htier, a, hrun, hmetrics⟩ := verifySoundStdin_tier1Core.{u} hconv h
  obtain ⟨env, hdec, hroot, hrole, hre⟩ := hread
  have hadmits : Admits.{u} claim envBytes r := ⟨env, hdec, hroot, hrole, hre, hmodel, hkey⟩
  exact ⟨hadmits, ⟨r, hadmits, htier⟩, hlay, a, hrun, hmetrics⟩

/-- **`Tier1Of` corollary**: discharges `Tier1Of claim envBytes core` directly without an
external convention hypothesis. -/
theorem verifySoundStdin_tier1Of {claim : Claim}
    {envBytes core : ByteArray} {r : EnvReading}
    {cfg : Recheck.Config} {P : Src.Program} {cert : Recheck.Cert}
    {sc : SrcShape.Cert} {sch : ExtSchema} {dBa dArr dList : Nat}
    {κ : Src.NatMap KKey} {Sl : List CId} {Inst : List (CId × Levels)}
    {m : QualityMetrics}
    (h : verifySoundStdin claim r core cfg P cert sc sch dBa dArr dList κ Sl Inst = some m)
    (hread : ReadsClaim claim envBytes r)
    (hmodel : HasModel.{u} r.kenv) :
    Admits.{u} claim envBytes r ∧
    Tier1Of.{u} claim envBytes core ∧
    LayoutIs claim core ∧
    ∃ (a : Recheck.Artifact), Recheck.runBytes cfg P cert = .ok a ∧ MetricsMatch a core m := by
  cases hconv : claim.abi.convention with
  | argvDecimal =>
    unfold verifySoundStdin at h
    rw [hconv] at h
    cases h
  | stdinBytes addrs =>
    obtain ⟨hadm, htier, hlay, a, hrun, hmet⟩ := verifySoundStdin_sound.{u} hconv h hread hmodel
    exact ⟨hadm, by simpa [Tier1Of, hconv] using htier, hlay, a, hrun, hmet⟩

/-- Convenience corollary for `verifySoundStdinList`. -/
theorem verifySoundStdinList_sound {claim : Claim} {addrs : BytesAddrs}
    {envBytes core : ByteArray} {r : EnvReading}
    {cfg : Recheck.Config} {P : Src.Program} {cert : Recheck.Cert}
    {sc : SrcShape.Cert} {sch : ExtSchema} {dBa dArr dList : Nat}
    {κ : List (CId × KKey)} {Sl : List CId} {Inst : List (CId × Levels)}
    {m : QualityMetrics}
    (hconv : claim.abi.convention = .stdinBytes addrs)
    (h : verifySoundStdinList claim r core cfg P cert sc sch dBa dArr dList κ Sl Inst = some m)
    (hread : ReadsClaim claim envBytes r)
    (hmodel : HasModel.{u} r.kenv) :
    Admits.{u} claim envBytes r ∧
    Tier1Stdin.{u} claim addrs envBytes core ∧
    LayoutIs claim core ∧
    ∃ (a : Recheck.Artifact), Recheck.runBytes cfg P cert = .ok a ∧ MetricsMatch a core m :=
  verifySoundStdin_sound hconv h hread hmodel

/-! ## Exact axiom fences (`⊆ [propext, Classical.choice, Quot.sound]`) -/

/-- info: 'IxCC.Correct.layoutIs_of_buildBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.layoutIs_of_buildBytes

/-- info: 'IxCC.Correct.bytesTerm_eq_byteArrayE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.bytesTerm_eq_byteArrayE

/-- info: 'IxCC.Correct.GroundedByte.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.GroundedByte.same

/-- info: 'IxCC.Correct.verifySoundStdin_tier1Core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.verifySoundStdin_tier1Core

/-- info: 'IxCC.Correct.verifySoundStdin_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.verifySoundStdin_sound

/-- info: 'IxCC.Correct.verifySoundStdin_tier1Of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.verifySoundStdin_tier1Of

end IxCC.Correct

import IxCC.Exe.Plain.Kept

/-!
# Plain executables whose source may trap (`IxCC.Exe.Plain.Trap`)

`PlainExeOutcome` (`IxCC.Exe.Plain.Exe`) lets a trace do anything when the source "goes wrong", and
going wrong there is stuck **or a trap**. That is the right escape for a stuck source, and the
existing theorems are built on it. It is too coarse for programs that index arrays: an array
access out of range is a trap at every level (decision D2, `IxCC.Src.ArrOp`), and a trap cannot be
excluded by a type-like check of the source, because the bound that rules it out is an erased
proof (`a[i]'h`). For such programs this module states what the executable does when the source
traps: it **reports the trap** (the shell's `trap` message on standard error, nothing on standard
output, inside the system-call envelope), and the only remaining escape is a stuck source.

* `TrapReported traps arity D args σ`: the arguments parse, the source traps on them, and the trace
  is the confinement followed by a prefix of the trap report.
* `PlainExeOutcomeT srcEval traps goesWrong …` is `PlainExeOutcome srcEval goesWrong …` or
  `TrapReported`.
* `plain_exe_soundT`, `Rc.plain_exe_soundT` (on the core image) and `plain_exe_trailer_soundT`,
  `Rc.plain_exe_trailer_soundT` (on any `ExecAgree` image, such as a shipped file): every finite
  trace satisfies `PlainExeOutcomeT` with `traps ns` "the viewed source traps on `ns` at some clock"
  and `goesWrong ns` "the viewed source is stuck on `ns` at some clock" (no trap in it).
* `PlainExeOutcomeT.stuck_of_other`, `plain_exe_keptT`, `Rc.plain_exe_keptT`: the `Unspecified`
  and `Kept` escapes are the stuck source only.

These sit beside the existing theorems and change none of them. They are obtained from the same
refinement of the viewed source by the object (`Recheck.object_refines_at`,
`Recheck.RcReplay.object_refinesUnified_at`), read with the two backward facts of
`Sem.RefinesOn` below (an object stuck at some clock has a source stuck at some clock; an object
trapping at some clock has a source trapping or stuck at some clock), and the shell's own
specification (`PlainShows`, whose `trap` case is the report). -/

set_option autoImplicit false

namespace IxCC.Sem.RefinesOn

variable {I S T : Type} [Lang I S] [Lang I T] {D : I → Prop} {s : S} {t : T}

/-- **A stuck target has a stuck source**, on an input of `D`. -/
theorem stuck_of_stuck (h : RefinesOn D s t) {i : I} (hi : D i) {k : Nat}
    (ht : Lang.run t i k = .stuck) : ∃ k', Lang.run s i k' = .stuck := by
  have hb : Lang.behaviour t i = .stuck := (behaviour_eq_stuck_iff (Lang.mono t i)).2 ⟨k, ht⟩
  have href := h i hi
  rw [hb] at href
  generalize hsb : Lang.behaviour s i = b at href
  cases href
  exact (behaviour_eq_stuck_iff (Lang.mono s i)).1 hsb

/-- **A trapping target has a trapping or a stuck source**, on an input of `D`. -/
theorem trap_or_stuck_of_trap (h : RefinesOn D s t) {i : I} (hi : D i) {k : Nat}
    (ht : Lang.run t i k = .trap) :
    (∃ k', Lang.run s i k' = .trap) ∨ ∃ k', Lang.run s i k' = .stuck := by
  have hb : Lang.behaviour t i = .trap := (behaviour_eq_trap_iff (Lang.mono t i)).2 ⟨k, ht⟩
  have href := h i hi
  rw [hb] at href
  generalize hsb : Lang.behaviour s i = b at href
  cases href with
  | trap => exact .inl ((behaviour_eq_trap_iff (Lang.mono s i)).1 hsb)
  | stuck => exact .inr ((behaviour_eq_stuck_iff (Lang.mono s i)).1 hsb)

end IxCC.Sem.RefinesOn

namespace IxCC.Exe.Plain

open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.Plain
open IxCC.X86.Exe.Process
open IxCC.X86.Exe.Cert
open IxCC.Sem (Result Obs Lang)

/-! ## The outcome -/

/-- **The source trapped and the executable reported it**: the arguments parse at the root's
arity to `ns`, the source traps on `ns` (`traps ns`), and the trace is the confinement followed by
a prefix of the shell's `trap` report (standard error, then the trap's exit status). -/
def TrapReported (traps : List Nat → Prop) (arity D : Nat) (args : List (List Nat))
    (σ : List Sys) : Prop :=
  ∃ ρ ns, σ = started D ++ ρ ∧ args.length = arity ∧ parseArgsList args = .ok ns ∧ traps ns ∧
    ReportsMsg arity .trap ρ

/-- **The observable outcome of a plain executable whose source may trap**: `PlainExeOutcome`
(where the escape is `goesWrong`), or the trap reported (`TrapReported`). With `goesWrong` the
stuck source and `traps` the trapping source, this is what the executable of a program that indexes
arrays guarantees: what it prints is what the source computes, and a run either completes, reports
a resource limit, reports a trap where the source traps, or stops early; it does anything else only
where the source is stuck. A trap cannot be ruled out by checking the source's shapes (an index's
bound is an erased proof), so it is a reported failure here, not an escape. -/
def PlainExeOutcomeT (srcEval : List Nat → Option Obs → Prop) (traps : List Nat → Prop)
    (goesWrong : List Nat → Prop) (arity : Nat) (result : ResultKind) (D : Nat)
    (args : List (List Nat)) (σ : List Sys) : Prop :=
  PlainExeOutcome srcEval goesWrong arity result D args σ ∨ TrapReported traps arity D args σ

/-- The viewed source traps on `ns` at some clock. -/
def SourceTraps (s : Sem.Viewed Lam.Erase.Proof.CheckedProgram) (ns : List Nat) : Prop :=
  ∃ k, Lang.run s (0, ns) k = .trap

/-- The viewed source is stuck on `ns` at some clock (no trap in it; a result the root's view
rejects is stuck in the viewed source). -/
def SourceStuck (s : Sem.Viewed Lam.Erase.Proof.CheckedProgram) (ns : List Nat) : Prop :=
  ∃ k, Lang.run s (0, ns) k = .stuck

theorem other_not_mem_writeSeq {fd : Word} {status : Nat} {m : List UInt8} {ok : Bool}
    {ρ : List Sys} (h : WriteSeq fd status m ok ρ) : ∀ w, Sys.other w ∉ ρ := by
  induction h with
  | done => intro w hm; simp at hm
  | step _ _ _ _ ih =>
    intro w hm
    rcases List.mem_cons.mp hm with h1 | h2
    · cases h1
    · exact ih w h2
  | refused _ _ => intro w hm; simp at hm

theorem other_not_mem_reportsMsg {arity : Nat} {m : Message} {ρ : List Sys}
    (h : ReportsMsg arity m ρ) (w : Word) : Sys.other w ∉ ρ := by
  obtain ⟨ok, full, hw, ⟨t, rfl⟩⟩ := h
  intro hm
  exact other_not_mem_writeSeq hw w (List.mem_append_left t hm)

/-- **An undocumented system call only where the source is stuck**: in `PlainExeOutcomeT`, a
`Sys.other` occurs only after the arguments parsed and `goesWrong ns` holds (the trap report has
none). -/
theorem PlainExeOutcomeT.goesWrong_of_other {srcEval : List Nat → Option Obs → Prop}
    {traps goesWrong : List Nat → Prop} {arity : Nat} {result : ResultKind} {D : Nat}
    {args : List (List Nat)} {σ : List Sys} {w : Word}
    (h : PlainExeOutcomeT srcEval traps goesWrong arity result D args (σ ++ [.other w])) :
    args.length = arity ∧
    ∃ ns, parseArgsList args = .ok ns ∧ goesWrong ns ∧ started D <+: σ := by
  rcases h with h | ⟨ρ, ns, heq, -, -, -, hrep⟩
  · exact PlainExeOutcome.goesWrong_of_other h
  · have hmem : Sys.other w ∈ started D ++ ρ := by rw [← heq]; simp
    rcases List.mem_append.mp hmem with h1 | h2
    · simp [started] at h1
    · exact absurd h2 (other_not_mem_reportsMsg hrep w)

/-- **`PlainShows` gives `PlainExeOutcomeT`** from the object's three backward facts at the root:
a value the object returns is one the source computes (or the source is stuck), a stuck object
has a stuck source, a trapping object has a trapping or a stuck source. -/
theorem PlainShows.refines_exeT
    {obj : ByteArray} {roots : List Linked.Root} {r0 : Linked.Root}
    {textSize arity : Nat} {result : ResultKind} {D : Nat}
    {args : List (List Nat)} {σ : List Sys}
    {srcEval : List Nat → Option Obs → Prop} {traps goesWrong : List Nat → Prop}
    (hroot0 : roots[0]? = some r0) (hrp : r0.params = arity)
    (hRefOk : ∀ (ns : List Nat) (Drv : X86.Driver) (site : X86.Driver.Site) (k : Nat) (o : Option Obs),
      ns.length = arity → Drv.Ok textSize → (Drv.withSite site).Ok textSize →
      Lang.run (linkedOf obj roots Drv site) (0, ns) k = .ok o →
      srcEval ns o ∨ goesWrong ns)
    (hRefStuck : ∀ (ns : List Nat) (Drv : X86.Driver) (site : X86.Driver.Site) (k : Nat),
      ns.length = arity → Drv.Ok textSize → (Drv.withSite site).Ok textSize →
      Lang.run (linkedOf obj roots Drv site) (0, ns) k = .stuck → goesWrong ns)
    (hRefTrap : ∀ (ns : List Nat) (Drv : X86.Driver) (site : X86.Driver.Site) (k : Nat),
      ns.length = arity → Drv.Ok textSize → (Drv.withSite site).Ok textSize →
      Lang.run (linkedOf obj roots Drv site) (0, ns) k = .trap → traps ns ∨ goesWrong ns)
    (hs : PlainShows (linkedOf obj roots) textSize arity result D args σ) :
    PlainExeOutcomeT srcEval traps goesWrong arity result D args σ := by
  have call_eq : ∀ {Drv : X86.Driver} {site : X86.Driver.Site} {r : Linked.Root} {ns : List Nat} {k : Nat},
      (linkedOf obj roots Drv site).linked.roots[0]? = some r →
      ns.length = arity →
      Lang.run (linkedOf obj roots Drv site) (0, ns) k =
      (linkedOf obj roots Drv site).call r ns k := by
    intro Drv site r ns k hr0 hlen
    have hrEq : r = r0 := Option.some.inj (hr0.symm.trans hroot0)
    subst hrEq
    show LinkedAt.run (linkedOf obj roots Drv site) (0, ns) k = _
    unfold LinkedAt.run
    rw [hr0]
    exact Sem.entryRun_exact (hlen.trans hrp.symm) k
  rcases hs with href | hpre | ⟨ρ, heq, hbody⟩
  · exact .inl (.inl href)
  · exact .inl (.inr (.inl hpre))
  · rcases hbody with hwrong | ⟨hlen, hparse⟩
    · exact .inl (.inr (.inr ⟨ρ, heq, .inl hwrong⟩))
    · cases hp : parseArgsList args with
      | overflow => rw [hp] at hparse; exact .inl (.inr (.inr ⟨ρ, heq, .inr ⟨hlen, by rw [hp]; exact hparse⟩⟩))
      | bad => rw [hp] at hparse; exact .inl (.inr (.inr ⟨ρ, heq, .inr ⟨hlen, by rw [hp]; exact hparse⟩⟩))
      | ok ns =>
        rw [hp] at hparse
        have hnsLen : ns.length = arity := (parseArgsList_ok_length hp).trans hlen
        -- the escape-or-outcome body of `PlainExeOutcome` at `.ok ns`
        have body : ((∃ v, PlainCallMatches result (.ok (some (resultObs result v))) (.value v) ∧
              srcEval ns (some (resultObs result v)) ∧ PrintsResult result v ρ) ∨
            (∃ o, PlainCallMatches result (.ok o) .notValue ∧ srcEval ns o ∧ ReportsMsg arity .notValue ρ) ∨
            (∃ m, (m = .heap ∨ m = .stack ∨ m = .natOverflow) ∧ ReportsMsg arity m ρ) ∨
            ρ = [] ∨ goesWrong ns) →
            PlainExeOutcomeT srcEval traps goesWrong arity result D args σ := fun hx =>
          .inl (.inr (.inr ⟨ρ, heq, .inr ⟨hlen, by rw [hp]; exact hx⟩⟩))
        rcases hparse with ⟨v, hobj, hpr⟩ | ⟨hobj, hrep⟩ | ⟨m, hobj, hrep⟩ | ⟨_, rfl⟩ | hstuck
        · obtain ⟨Drv, site, r, k, hr0, hD, hR, hcm⟩ := hobj
          have hcall := call_eq hr0 hnsLen (k := k)
          refine body ?_
          cases result with
          | nat =>
            rcases hcm with ⟨hres, hvlt⟩
            rw [← hcall] at hres
            rcases hRefOk ns Drv site k (some (.nat v)) hnsLen hD hR hres with hse | hgw
            · exact .inl ⟨v, ⟨rfl, hvlt⟩, hse, hpr⟩
            · exact .inr (.inr (.inr (.inr hgw)))
          | enum n =>
            rcases hcm with ⟨hres, hvlt⟩
            rw [← hcall] at hres
            rcases hRefOk ns Drv site k (some (.ctor v [])) hnsLen hD hR hres with hse | hgw
            · exact .inl ⟨v, ⟨rfl, hvlt⟩, hse, hpr⟩
            · exact .inr (.inr (.inr (.inr hgw)))
        · obtain ⟨Drv, site, r, k, hr0, hD, hR, hcm⟩ := hobj
          have hcall := call_eq hr0 hnsLen (k := k)
          refine body ?_
          cases result with
          | nat =>
            rcases hcm with hres | ⟨o, hres, hne⟩
            · rw [← hcall] at hres
              rcases hRefOk ns Drv site k none hnsLen hD hR hres with hse | hgw
              · exact .inr (.inl ⟨none, .inl rfl, hse, hrep⟩)
              · exact .inr (.inr (.inr (.inr hgw)))
            · rw [← hcall] at hres
              rcases hRefOk ns Drv site k (some o) hnsLen hD hR hres with hse | hgw
              · exact .inr (.inl ⟨some o, .inr ⟨o, rfl, hne⟩, hse, hrep⟩)
              · exact .inr (.inr (.inr (.inr hgw)))
          | enum n =>
            rcases hcm with hres | ⟨o, hres, hne⟩
            · rw [← hcall] at hres
              rcases hRefOk ns Drv site k none hnsLen hD hR hres with hse | hgw
              · exact .inr (.inl ⟨none, .inl rfl, hse, hrep⟩)
              · exact .inr (.inr (.inr (.inr hgw)))
            · rw [← hcall] at hres
              rcases hRefOk ns Drv site k (some o) hnsLen hD hR hres with hse | hgw
              · exact .inr (.inl ⟨some o, .inr ⟨o, rfl, hne⟩, hse, hrep⟩)
              · exact .inr (.inr (.inr (.inr hgw)))
        · obtain ⟨Drv, site, r, k, hr0, hD, hR, hcm⟩ := hobj
          cases m with
          | heap => exact body (.inr (.inr (.inl ⟨.heap, .inl rfl, hrep⟩)))
          | stack => exact body (.inr (.inr (.inl ⟨.stack, .inr (.inl rfl), hrep⟩)))
          | natOverflow =>
            exact body (.inr (.inr (.inl ⟨.natOverflow, .inr (.inr rfl), hrep⟩)))
          | trap =>
            have hcall := call_eq hr0 hnsLen (k := k)
            have ht : Lang.run (linkedOf obj roots Drv site) (0, ns) k = .trap := by
              rw [hcall]; exact hcm
            rcases hRefTrap ns Drv site k hnsLen hD hR ht with htr | hgw
            · exact .inr ⟨ρ, ns, heq, hlen, hp, htr, hrep⟩
            · exact body (.inr (.inr (.inr (.inr hgw))))
          | _ => cases hcm
        · exact body (.inr (.inr (.inr (.inl rfl))))
        · obtain ⟨Drv, site, r, k, hr0, hD, hR, hcm⟩ := hstuck
          have hcall := call_eq hr0 hnsLen (k := k)
          have hst : Lang.run (linkedOf obj roots Drv site) (0, ns) k = .stuck := by
            rw [hcall]; exact hcm
          exact body (.inr (.inr (.inr (.inr (hRefStuck ns Drv site k hnsLen hD hR hst)))))

/-! ## The backward facts at the root, from the object's refinement -/

section Facts

variable {s : Sem.Viewed Lam.Erase.Proof.CheckedProgram} {O : Type} [Lang (Nat × List Nat) O]
  {obj : O} {Dm : Nat × List Nat → Prop}

/-- A value the object returns is a value the viewed source computes, or the viewed source is
stuck. -/
theorem srcPlainEval_or_stuck (href : Sem.RefinesOn Dm s obj) {ns : List Nat}
    (hi : Dm (0, ns)) {k : Nat} {w : Lang.Val O} (hw : Lang.run obj (0, ns) k = .ok w) :
    (∃ k' v, Lang.run s.prog (0, ns) k' = .ok v ∧
      s.view 0 (Lang.obs v) = some (Lang.obs w)) ∨ SourceStuck s ns := by
  rcases href.backward hi hw with ⟨k', o, ho, hobs⟩ | ⟨k', hst⟩
  · obtain ⟨v, hv, hview⟩ := Sem.Viewed.run_ok ho
    exact .inl ⟨k', v, hv, hview.trans (congrArg some hobs)⟩
  · exact .inr ⟨k', hst⟩

end Facts

/-! ## The top-level outcome theorems -/

/-- **Plain executable theorem, traps reported** (immortal and zero-RC objects, the core image):
every finite trace satisfies `PlainExeOutcomeT` against the source, with a trapping source
reported and a stuck source the only escape. -/
theorem plain_exe_soundT {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {a : Recheck.Artifact} (h : Recheck.run cfg P c = .ok a)
    {layout : Layout} {inp : X86.Exe.Input} {ce : X86.Exe.Certified inp}
    (hb : Exe.build a layout = .ok ⟨inp, ce⟩)
    {args : List (List Nat)} (hargs : ArgsOk args)
    {s₀ : ByteEval.State} (hload : Loaded (Certified.checked ce) args s₀)
    {σ : List Sys} (hσ : Trace ce.bytes s₀ σ) :
    PlainExeOutcomeT (srcPlainEval a.src a.checked a.front.view)
      (SourceTraps a.front.source) (SourceStuck a.front.source)
      inp.arity inp.result (fileBase + ce.plan.placement.dataOffset) args σ := by
  obtain ⟨r, hf, hinp⟩ := build_spec hb
  obtain ⟨hahead, _, hnatParams, htySpec⟩ := fragment_spec hf
  have hroot0 := plain_linkedRoot h hf
  have hrm : PlainRootMatches inp { symbol := r.symbol, params := r.params, ty := r.ty } :=
    ⟨by rw [hinp], by rw [hinp], htySpec⟩
  have hs := plain_shell_sound ce hroot0 hrm hargs hload hσ
  obtain ⟨-, xv, -, -, hemit, -⟩ := Recheck.run_parts h
  have hts : ce.plan.placement.textSize = a.backend.encoded.text.size :=
    plain_textSize_of_emit hemit (by rw [hinp]; rfl) ce
  have hobjEq : inp.object = a.object := by rw [hinp]
  have hrp : ({ symbol := r.symbol, params := r.params, ty := r.ty } : Linked.Root).params = inp.arity := by
    rw [hinp]
  rw [hobjEq, hts] at hs
  exact PlainShows.refines_exeT hroot0 hrp
    (fun ns D site k o hlen hD hR hrun => by
      have hcov : a.front.Covered c (0, ns) :=
        Recheck.Artifact.covered_head h hahead hnatParams (hlen.trans hrp.symm)
      exact srcPlainEval_or_stuck (Recheck.object_refines_at h D hD site hR) hcov hrun)
    (fun ns D site k hlen hD hR hst => by
      have hcov : a.front.Covered c (0, ns) :=
        Recheck.Artifact.covered_head h hahead hnatParams (hlen.trans hrp.symm)
      exact (Recheck.object_refines_at h D hD site hR).stuck_of_stuck hcov hst)
    (fun ns D site k hlen hD hR htr => by
      have hcov : a.front.Covered c (0, ns) :=
        Recheck.Artifact.covered_head h hahead hnatParams (hlen.trans hrp.symm)
      exact (Recheck.object_refines_at h D hD site hR).trap_or_stuck_of_trap hcov htr)
    hs

/-- **Plain executable theorem, traps reported** (plain-RC objects, the core image). -/
theorem Rc.plain_exe_soundT {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.RcReplay.Cert}
    {a : Recheck.RcReplay.Artifact} (h : Recheck.RcReplay.runUnified cfg P c = .ok a)
    {a' : Recheck.Artifact} (h' : a.toRecheckArtifact c = .ok a')
    {layout : Layout} {inp : X86.Exe.Input} {ce : X86.Exe.Certified inp}
    (hb : Exe.build a' layout = .ok ⟨inp, ce⟩)
    {args : List (List Nat)} (hargs : ArgsOk args)
    {s₀ : ByteEval.State} (hload : Loaded (Certified.checked ce) args s₀)
    {σ : List Sys} (hσ : Trace ce.bytes s₀ σ) :
    PlainExeOutcomeT (srcPlainEval a.front.src a.front.checked a.front.view)
      (SourceTraps a.front.source) (SourceStuck a.front.source)
      inp.arity inp.result (fileBase + ce.plan.placement.dataOffset) args σ := by
  obtain ⟨xv', xl', rfl⟩ := toRecheck_spec h'
  obtain ⟨r, hf, hinp⟩ := build_spec hb
  obtain ⟨hahead, _, hnatParams, htySpec⟩ := fragment_spec hf
  have hhead' : a.roots.head? = some r := hahead
  rw [Recheck.RcReplay.runUnified_roots h] at hhead'
  have hfst : a.front.lowered.roots.map Prod.fst = a.front.cfg.base.exports :=
    Recheck.RcReplay.unified_public_roots (Recheck.RcReplay.runFrontUnified_spec (Recheck.RcReplay.runUnified_parts h).1).2.2.2.2.2.2.2.2
  have hroot0 : a.linkedRoots[0]? = some { symbol := r.symbol, params := r.params, ty := r.ty } :=
    head_linkedRoot hfst hhead'
  have hrm : PlainRootMatches inp { symbol := r.symbol, params := r.params, ty := r.ty } :=
    ⟨by rw [hinp], by rw [hinp], htySpec⟩
  have hs := plain_shell_sound ce hroot0 hrm hargs hload hσ
  obtain ⟨-, xv, xl, -, -, hemit, -⟩ := Recheck.RcReplay.runUnified_parts h
  have hts : ce.plan.placement.textSize = a.backend.encoded.text.size :=
    plain_textSize_of_emit hemit (by rw [hinp]; rfl) ce
  have hobjEq : inp.object = a.backend.object := by rw [hinp]; rfl
  have hrp : ({ symbol := r.symbol, params := r.params, ty := r.ty } : Linked.Root).params = inp.arity := by
    rw [hinp]
  rw [hobjEq, hts] at hs
  exact PlainShows.refines_exeT hroot0 hrp
    (fun ns D site k o hlen hD hR hrun => by
      have hcov : a.front.Covered c (0, ns) :=
        Recheck.RcReplay.Artifact.covered_head_unified h hahead hnatParams (hlen.trans hrp.symm)
      exact srcPlainEval_or_stuck (Recheck.RcReplay.object_refinesUnified_at h D hD site hR) hcov hrun)
    (fun ns D site k hlen hD hR hst => by
      have hcov : a.front.Covered c (0, ns) :=
        Recheck.RcReplay.Artifact.covered_head_unified h hahead hnatParams (hlen.trans hrp.symm)
      exact (Recheck.RcReplay.object_refinesUnified_at h D hD site hR).stuck_of_stuck hcov hst)
    (fun ns D site k hlen hD hR htr => by
      have hcov : a.front.Covered c (0, ns) :=
        Recheck.RcReplay.Artifact.covered_head_unified h hahead hnatParams (hlen.trans hrp.symm)
      exact (Recheck.RcReplay.object_refinesUnified_at h D hD site hR).trap_or_stuck_of_trap hcov htr)
    hs

/-- **Plain executable trailer theorem, traps reported** (immortal and zero-RC): `plain_exe_soundT`
on any `ExecAgree`-equivalent image (a shipped `.ix.cert` file passing `checkTrailer`). -/
theorem plain_exe_trailer_soundT {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {a : Recheck.Artifact} (h : Recheck.run cfg P c = .ok a)
    {layout : Layout} {inp : X86.Exe.Input} {ce : X86.Exe.Certified inp}
    (hb : Exe.build a layout = .ok ⟨inp, ce⟩)
    {img : ByteArray} (hag : ExecAgree ce.bytes img)
    {args : List (List Nat)} (hargs : ArgsOk args)
    {s_core s_img : ByteEval.State}
    (hload : Loaded (Certified.checked ce) args s_core)
    (habNH : ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
      (fun a => OutsideSegments inp.layout.segments a ∧ CanonicalUser a ∧ ¬ HeaderAddr a))
    (heq : HeaderEquiv s_core s_img)
    {σ : List Sys} (hσ : Trace img s_img σ) :
    PlainExeOutcomeT (srcPlainEval a.src a.checked a.front.view)
      (SourceTraps a.front.source) (SourceStuck a.front.source)
      inp.arity inp.result (fileBase + ce.plan.placement.dataOffset) args σ := by
  obtain ⟨r, hf, hinp⟩ := build_spec hb
  obtain ⟨hahead, _, hnatParams, htySpec⟩ := fragment_spec hf
  have hroot0 := plain_linkedRoot h hf
  have hrm : PlainRootMatches inp { symbol := r.symbol, params := r.params, ty := r.ty } :=
    ⟨by rw [hinp], by rw [hinp], htySpec⟩
  have hs := plain_shell_trailer_sound ce hroot0 hrm hag hargs hload habNH heq hσ
  obtain ⟨-, xv, -, -, hemit, -⟩ := Recheck.run_parts h
  have hts : ce.plan.placement.textSize = a.backend.encoded.text.size :=
    plain_textSize_of_emit hemit (by rw [hinp]; rfl) ce
  have hobjEq : inp.object = a.object := by rw [hinp]
  have hrp : ({ symbol := r.symbol, params := r.params, ty := r.ty } : Linked.Root).params = inp.arity := by
    rw [hinp]
  rw [hobjEq, hts] at hs
  exact PlainShows.refines_exeT hroot0 hrp
    (fun ns D site k o hlen hD hR hrun => by
      have hcov : a.front.Covered c (0, ns) :=
        Recheck.Artifact.covered_head h hahead hnatParams (hlen.trans hrp.symm)
      exact srcPlainEval_or_stuck (Recheck.object_refines_at h D hD site hR) hcov hrun)
    (fun ns D site k hlen hD hR hst => by
      have hcov : a.front.Covered c (0, ns) :=
        Recheck.Artifact.covered_head h hahead hnatParams (hlen.trans hrp.symm)
      exact (Recheck.object_refines_at h D hD site hR).stuck_of_stuck hcov hst)
    (fun ns D site k hlen hD hR htr => by
      have hcov : a.front.Covered c (0, ns) :=
        Recheck.Artifact.covered_head h hahead hnatParams (hlen.trans hrp.symm)
      exact (Recheck.object_refines_at h D hD site hR).trap_or_stuck_of_trap hcov htr)
    hs

/-- **Plain executable trailer theorem, traps reported** (plain-RC). -/
theorem Rc.plain_exe_trailer_soundT {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.RcReplay.Cert}
    {a : Recheck.RcReplay.Artifact} (h : Recheck.RcReplay.runUnified cfg P c = .ok a)
    {a' : Recheck.Artifact} (h' : a.toRecheckArtifact c = .ok a')
    {layout : Layout} {inp : X86.Exe.Input} {ce : X86.Exe.Certified inp}
    (hb : Exe.build a' layout = .ok ⟨inp, ce⟩)
    {img : ByteArray} (hag : ExecAgree ce.bytes img)
    {args : List (List Nat)} (hargs : ArgsOk args)
    {s_core s_img : ByteEval.State}
    (hload : Loaded (Certified.checked ce) args s_core)
    (habNH : ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
      (fun a => OutsideSegments inp.layout.segments a ∧ CanonicalUser a ∧ ¬ HeaderAddr a))
    (heq : HeaderEquiv s_core s_img)
    {σ : List Sys} (hσ : Trace img s_img σ) :
    PlainExeOutcomeT (srcPlainEval a.front.src a.front.checked a.front.view)
      (SourceTraps a.front.source) (SourceStuck a.front.source)
      inp.arity inp.result (fileBase + ce.plan.placement.dataOffset) args σ := by
  obtain ⟨xv', xl', rfl⟩ := toRecheck_spec h'
  obtain ⟨r, hf, hinp⟩ := build_spec hb
  obtain ⟨hahead, _, hnatParams, htySpec⟩ := fragment_spec hf
  have hhead' : a.roots.head? = some r := hahead
  rw [Recheck.RcReplay.runUnified_roots h] at hhead'
  have hfst : a.front.lowered.roots.map Prod.fst = a.front.cfg.base.exports :=
    Recheck.RcReplay.unified_public_roots (Recheck.RcReplay.runFrontUnified_spec (Recheck.RcReplay.runUnified_parts h).1).2.2.2.2.2.2.2.2
  have hroot0 : a.linkedRoots[0]? = some { symbol := r.symbol, params := r.params, ty := r.ty } :=
    head_linkedRoot hfst hhead'
  have hrm : PlainRootMatches inp { symbol := r.symbol, params := r.params, ty := r.ty } :=
    ⟨by rw [hinp], by rw [hinp], htySpec⟩
  have hs := plain_shell_trailer_sound ce hroot0 hrm hag hargs hload habNH heq hσ
  obtain ⟨-, xv, xl, -, -, hemit, -⟩ := Recheck.RcReplay.runUnified_parts h
  have hts : ce.plan.placement.textSize = a.backend.encoded.text.size :=
    plain_textSize_of_emit hemit (by rw [hinp]; rfl) ce
  have hobjEq : inp.object = a.backend.object := by rw [hinp]; rfl
  have hrp : ({ symbol := r.symbol, params := r.params, ty := r.ty } : Linked.Root).params = inp.arity := by
    rw [hinp]
  rw [hobjEq, hts] at hs
  exact PlainShows.refines_exeT hroot0 hrp
    (fun ns D site k o hlen hD hR hrun => by
      have hcov : a.front.Covered c (0, ns) :=
        Recheck.RcReplay.Artifact.covered_head_unified h hahead hnatParams (hlen.trans hrp.symm)
      exact srcPlainEval_or_stuck (Recheck.RcReplay.object_refinesUnified_at h D hD site hR) hcov hrun)
    (fun ns D site k hlen hD hR hst => by
      have hcov : a.front.Covered c (0, ns) :=
        Recheck.RcReplay.Artifact.covered_head_unified h hahead hnatParams (hlen.trans hrp.symm)
      exact (Recheck.RcReplay.object_refinesUnified_at h D hD site hR).stuck_of_stuck hcov hst)
    (fun ns D site k hlen hD hR htr => by
      have hcov : a.front.Covered c (0, ns) :=
        Recheck.RcReplay.Artifact.covered_head_unified h hahead hnatParams (hlen.trans hrp.symm)
      exact (Recheck.RcReplay.object_refinesUnified_at h D hD site hR).trap_or_stuck_of_trap hcov htr)
    hs

/-! ## `Kept`: the stuck source is the only escape -/

/-- A stuck object call at the root (`objPlainCall … .stuck`) has a stuck source (immortal and
zero-RC). -/
theorem stuck_of_objStuck {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {a : Recheck.Artifact} (h : Recheck.run cfg P c = .ok a)
    {layout : Layout} {inp : X86.Exe.Input} {ce : X86.Exe.Certified inp}
    (hb : Exe.build a layout = .ok ⟨inp, ce⟩)
    {ns : List Nat} (hlen : ns.length = inp.arity)
    (hst : objPlainCall (linkedOf inp.object a.linkedRoots) ce.plan.placement.textSize inp.result ns .stuck) :
    SourceStuck a.front.source ns := by
  obtain ⟨r, hf, hinp⟩ := build_spec hb
  obtain ⟨hahead, _, hnatParams, _⟩ := fragment_spec hf
  have hroot0 := plain_linkedRoot h hf
  obtain ⟨-, xv, -, -, hemit, -⟩ := Recheck.run_parts h
  have hts : ce.plan.placement.textSize = a.backend.encoded.text.size :=
    plain_textSize_of_emit hemit (by rw [hinp]; rfl) ce
  have hobjEq : inp.object = a.object := by rw [hinp]
  have hrp : ({ symbol := r.symbol, params := r.params, ty := r.ty } : Linked.Root).params = inp.arity := by rw [hinp]
  obtain ⟨Drv, site, r', k, hr0, hD, hR, hcm⟩ := hst
  have hrEq : r' = { symbol := r.symbol, params := r.params, ty := r.ty } := Option.some.inj (hr0.symm.trans hroot0)
  subst hrEq
  rw [hobjEq] at hcm
  have hcall : Sem.Lang.run (linkedOf a.object a.linkedRoots Drv site) (0, ns) k = .stuck := by
    show LinkedAt.run (linkedOf a.object a.linkedRoots Drv site) (0, ns) k = .stuck
    unfold LinkedAt.run; dsimp only
    rw [show (linkedOf a.object a.linkedRoots Drv site).linked.roots[0]? =
      some { symbol := r.symbol, params := r.params, ty := r.ty } from hroot0]
    dsimp only; rw [Sem.entryRun_exact (hlen.trans hrp.symm) k]; exact hcm
  have hcov : a.front.Covered c (0, ns) := Recheck.Artifact.covered_head h hahead hnatParams (hlen.trans hrp.symm)
  exact (Recheck.object_refines_at h Drv (hts ▸ hD) site (hts ▸ hR)).stuck_of_stuck hcov hcall

/-- A stuck object call at the root has a stuck source (plain-RC). -/
theorem Rc.stuck_of_objStuck {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.RcReplay.Cert}
    {a : Recheck.RcReplay.Artifact} (h : Recheck.RcReplay.runUnified cfg P c = .ok a)
    {a' : Recheck.Artifact} (h' : a.toRecheckArtifact c = .ok a')
    {layout : Layout} {inp : X86.Exe.Input} {ce : X86.Exe.Certified inp}
    (hb : Exe.build a' layout = .ok ⟨inp, ce⟩)
    {ns : List Nat} (hlen : ns.length = inp.arity)
    (hst : objPlainCall (linkedOf inp.object a.linkedRoots) ce.plan.placement.textSize inp.result ns .stuck) :
    SourceStuck a.front.source ns := by
  obtain ⟨xv', xl', rfl⟩ := toRecheck_spec h'
  obtain ⟨r, hf, hinp⟩ := build_spec hb
  obtain ⟨hahead, _, hnatParams, _⟩ := fragment_spec hf
  have hhead' : a.roots.head? = some r := hahead
  rw [Recheck.RcReplay.runUnified_roots h] at hhead'
  have hfst : a.front.lowered.roots.map Prod.fst = a.front.cfg.base.exports :=
    Recheck.RcReplay.unified_public_roots (Recheck.RcReplay.runFrontUnified_spec (Recheck.RcReplay.runUnified_parts h).1).2.2.2.2.2.2.2.2
  have hroot0 : a.linkedRoots[0]? = some { symbol := r.symbol, params := r.params, ty := r.ty } :=
    head_linkedRoot hfst hhead'
  obtain ⟨-, xv, xl, -, -, hemit, -⟩ := Recheck.RcReplay.runUnified_parts h
  have hts : ce.plan.placement.textSize = a.backend.encoded.text.size :=
    plain_textSize_of_emit hemit (by rw [hinp]; rfl) ce
  have hobjEq : inp.object = a.backend.object := by rw [hinp]; rfl
  have hrp : ({ symbol := r.symbol, params := r.params, ty := r.ty } : Linked.Root).params = inp.arity := by rw [hinp]
  obtain ⟨Drv, site, r', k, hr0, hD, hR, hcm⟩ := hst
  have hrEq : r' = { symbol := r.symbol, params := r.params, ty := r.ty } := Option.some.inj (hr0.symm.trans hroot0)
  subst hrEq
  rw [hobjEq] at hcm
  have hcall : Sem.Lang.run (linkedOf a.backend.object a.linkedRoots Drv site) (0, ns) k = .stuck := by
    show LinkedAt.run (linkedOf a.backend.object a.linkedRoots Drv site) (0, ns) k = .stuck
    unfold LinkedAt.run; dsimp only
    rw [show (linkedOf a.backend.object a.linkedRoots Drv site).linked.roots[0]? =
      some { symbol := r.symbol, params := r.params, ty := r.ty } from hroot0]
    dsimp only; rw [Sem.entryRun_exact (hlen.trans hrp.symm) k]; exact hcm
  have hcov : a.front.Covered c (0, ns) :=
    Recheck.RcReplay.Artifact.covered_head_unified h hahead hnatParams (hlen.trans hrp.symm)
  exact (Recheck.RcReplay.object_refinesUnified_at h Drv (hts ▸ hD) site (hts ▸ hR)).stuck_of_stuck hcov hcall

/-- **`Kept`, traps reported** (immortal and zero-RC): no byte outside the file's zero-filled
segments changes, unless the arguments parsed and the source is stuck on them. -/
theorem plain_exe_keptT {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {a : Recheck.Artifact} (h : Recheck.run cfg P c = .ok a)
    {layout : Layout} {inp : X86.Exe.Input} {ce : X86.Exe.Certified inp}
    (hb : Exe.build a layout = .ok ⟨inp, ce⟩)
    {img : ByteArray} (hag : ExecAgree ce.bytes img)
    {args : List (List Nat)} (hargs : ArgsOk args)
    {s_core s_img : ByteEval.State}
    (hload : Loaded (Certified.checked ce) args s_core)
    (habNH : ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
      (fun a => OutsideSegments inp.layout.segments a ∧ CanonicalUser a ∧ ¬ HeaderAddr a))
    (heq : HeaderEquiv s_core s_img)
    {σ : List Sys} {t_img : ByteEval.State} (hr : Run img s_img σ t_img) :
    (∀ addr, OutsideSegments inp.layout.segments addr → t_img.core.memory.bytes addr = s_img.core.memory.bytes addr) ∨
    (args.length = inp.arity ∧
     ∃ ns, parseArgsList args = .ok ns ∧ SourceStuck a.front.source ns ∧
       started (fileBase + ce.plan.placement.dataOffset) <+: σ) := by
  obtain ⟨r, hf, hinp⟩ := build_spec hb
  obtain ⟨_, _, _, htySpec⟩ := fragment_spec hf
  have hroot0 := plain_linkedRoot h hf
  have hrm : PlainRootMatches inp { symbol := r.symbol, params := r.params, ty := r.ty } :=
    ⟨by rw [hinp], by rw [hinp], htySpec⟩
  rcases plain_shell_kept ce hroot0 hrm hag hargs hload habNH heq hr with hkept | ⟨hlen, ns, hp, hst, hpre⟩
  · exact .inl hkept
  · exact .inr ⟨hlen, ns, hp, stuck_of_objStuck h hb ((parseArgsList_ok_length hp).trans hlen) hst, hpre⟩

/-- **`Kept`, traps reported** (plain-RC). -/
theorem Rc.plain_exe_keptT {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.RcReplay.Cert}
    {a : Recheck.RcReplay.Artifact} (h : Recheck.RcReplay.runUnified cfg P c = .ok a)
    {a' : Recheck.Artifact} (h' : a.toRecheckArtifact c = .ok a')
    {layout : Layout} {inp : X86.Exe.Input} {ce : X86.Exe.Certified inp}
    (hb : Exe.build a' layout = .ok ⟨inp, ce⟩)
    {img : ByteArray} (hag : ExecAgree ce.bytes img)
    {args : List (List Nat)} (hargs : ArgsOk args)
    {s_core s_img : ByteEval.State}
    (hload : Loaded (Certified.checked ce) args s_core)
    (habNH : ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
      (fun a => OutsideSegments inp.layout.segments a ∧ CanonicalUser a ∧ ¬ HeaderAddr a))
    (heq : HeaderEquiv s_core s_img)
    {σ : List Sys} {t_img : ByteEval.State} (hr : Run img s_img σ t_img) :
    (∀ addr, OutsideSegments inp.layout.segments addr → t_img.core.memory.bytes addr = s_img.core.memory.bytes addr) ∨
    (args.length = inp.arity ∧
     ∃ ns, parseArgsList args = .ok ns ∧ SourceStuck a.front.source ns ∧
       started (fileBase + ce.plan.placement.dataOffset) <+: σ) := by
  have h0 := h'
  obtain ⟨xv', xl', rfl⟩ := toRecheck_spec h'
  obtain ⟨r, hf, hinp⟩ := build_spec hb
  obtain ⟨hahead, _, _, htySpec⟩ := fragment_spec hf
  have hhead' : a.roots.head? = some r := hahead
  rw [Recheck.RcReplay.runUnified_roots h] at hhead'
  have hfst : a.front.lowered.roots.map Prod.fst = a.front.cfg.base.exports :=
    Recheck.RcReplay.unified_public_roots (Recheck.RcReplay.runFrontUnified_spec (Recheck.RcReplay.runUnified_parts h).1).2.2.2.2.2.2.2.2
  have hroot0 : a.linkedRoots[0]? = some { symbol := r.symbol, params := r.params, ty := r.ty } :=
    head_linkedRoot hfst hhead'
  have hrm : PlainRootMatches inp { symbol := r.symbol, params := r.params, ty := r.ty } :=
    ⟨by rw [hinp], by rw [hinp], htySpec⟩
  rcases plain_shell_kept ce hroot0 hrm hag hargs hload habNH heq hr with hkept | ⟨hlen, ns, hp, hst, hpre⟩
  · exact .inl hkept
  · exact .inr ⟨hlen, ns, hp, Rc.stuck_of_objStuck h h0 hb ((parseArgsList_ok_length hp).trans hlen) hst, hpre⟩

end IxCC.Exe.Plain

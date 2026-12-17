import IxCC.Compile
import IxCC.Compiler.Proof

/-! # What `compile` computed (`IxCC.Compile.Proof`)

The structural theorems about `Compile.compile`: a successful compile is a
successful `check` and `build` (`compile_parts`); `check` returned an input that
is the ingress of the bytes for the target, whose first root is the target, and
a certificate that the proved checker accepted for that input's program, with the
policy it was accepted under (`check_sound`); and `build` returned the executable
`Exe.build` or `Exe.buildMachine` wrote and checked for the artifact the checker
made, with a claim that names the target, the options, the environment's root and
role table, and the digest of exactly those bytes (`build_spec`).

Nothing here is about the producer: every statement is about what the checker
accepted. The semantic theorem, which composes these with the checker's and the
executables' soundness theorems, is `IxCCCorrect.Compile`. -/

set_option autoImplicit false

namespace IxCC.Compile

open IxCC.Recheck

/-! ## Steps -/

theorem bind_ok {α β : Type} {x : Except Err α} {f : α → Except Err β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem mapError_ok {ε α : Type} {f : ε → Err} {x : Except ε α} {a : α}
    (h : x.mapError f = .ok a) : x = .ok a := by
  cases x with
  | error e => cases h
  | ok a' => cases h; rfl

theorem require_ok {c : Bool} {e : Err} (h : require c e = .ok ()) : c = true := by
  cases c with
  | false => cases h
  | true => rfl

theorem orRefuse_ok {α : Type} {e : Err} {o : Option α} {a : α}
    (h : orRefuse e o = .ok a) : o = some a := by
  cases o with
  | none => cases h
  | some a' => cases h; rfl

/-! ## Ingress -/

/-- **What `ingressRoots` computed**: the kernel accepted the environment at the
limits, the mode check passed, the proposals are the ones discovered from the
environment under the admitted table's pins (no other source of hints), and the
program is read against the kernel's reading. -/
theorem ingressRoots_parts {env : Ixon.V3.Env} {chosen : Array (Ixon.Address × Option String)}
    {limits : Ix.Kernel.Admission.Limits} {inp : Input}
    (h : ingressRoots env chosen limits = .ok inp) :
    inp.env = env ∧
    Src.KernelFront.accept env limits = .ok inp.kernel.acc ∧
    Src.KernelFront.defaultModeCheck { inp.kernel.acc with eqns := modeCheckEqns inp.hints } = .ok () ∧
    inp.hints.proposals =
      Src.AutoHints.discover env (Src.KernelFront.pinsOfTable inp.kernel.acc.table) ∧
    Src.KernelFront.Reading.build inp.kernel.acc inp.program = .ok inp.kernel.rd ∧
    inp.kernel.fe = Ix.Kernel.mkFEnv inp.kernel.acc.env := by
  unfold ingressRoots at h
  obtain ⟨acc, hacc, h⟩ := bind_ok h
  obtain ⟨records, -, h⟩ := bind_ok h
  obtain ⟨_, hmode, h⟩ := bind_ok h
  obtain ⟨p, -, h⟩ := bind_ok h
  obtain ⟨rd, hrd, h⟩ := bind_ok h
  cases h
  exact ⟨rfl, mapError_ok hacc, mapError_ok hmode, rfl, mapError_ok hrd, rfl⟩

/-- **What `ingressAs` computed**: the bytes decode to the input's environment, the
target is a constant of it, and the rest is `ingressRoots_parts`. -/
theorem ingressAs_parts {envBytes : ByteArray} {target : Ixon.Address} {name : Option String}
    {limits : Ix.Kernel.Admission.Limits} {inp : Input}
    (h : ingressAs envBytes target name limits = .ok inp) :
    Ixon.V3.decodeAnonymousEnv envBytes = .ok inp.env ∧
    inp.env.consts.contains target = true ∧
    Src.KernelFront.accept inp.env limits = .ok inp.kernel.acc ∧
    Src.KernelFront.defaultModeCheck { inp.kernel.acc with eqns := modeCheckEqns inp.hints } = .ok () ∧
    inp.hints.proposals =
      Src.AutoHints.discover inp.env (Src.KernelFront.pinsOfTable inp.kernel.acc.table) ∧
    Src.KernelFront.Reading.build inp.kernel.acc inp.program = .ok inp.kernel.rd := by
  unfold ingressAs at h
  obtain ⟨env, henv, h⟩ := bind_ok h
  obtain ⟨_, hmem, h⟩ := bind_ok h
  obtain ⟨he, hacc, hmode, hprop, hrd, -⟩ := ingressRoots_parts h
  subst he
  exact ⟨mapError_ok henv, require_ok hmem, hacc, hmode, hprop, hrd⟩

/-- **What `ingress` computed** (`ingressAs` with the root unnamed). -/
theorem ingress_parts {envBytes : ByteArray} {target : Ixon.Address}
    {limits : Ix.Kernel.Admission.Limits} {inp : Input}
    (h : ingress envBytes target limits = .ok inp) :
    Ixon.V3.decodeAnonymousEnv envBytes = .ok inp.env ∧
    inp.env.consts.contains target = true ∧
    Src.KernelFront.accept inp.env limits = .ok inp.kernel.acc ∧
    Src.KernelFront.defaultModeCheck { inp.kernel.acc with eqns := modeCheckEqns inp.hints } = .ok () ∧
    inp.hints.proposals =
      Src.AutoHints.discover inp.env (Src.KernelFront.pinsOfTable inp.kernel.acc.table) ∧
    Src.KernelFront.Reading.build inp.kernel.acc inp.program = .ok inp.kernel.rd :=
  ingressAs_parts h

/-! ## The certificate checker -/

/-- **What the checker accepted, as a proposition.** The certificate is what the
verifier's reader reads from the certificate's file; its replay at `cfg`
accepted the program `P` and made the artifact; and the policy is one the artifact
supports: a zero-RC-format certificate is claimed `.immortal` when the checked program
does not select zero RC, and `.zeroRc` when it selects zero RC and passes the contract
recheck (`zeroRcOk`): never `.immortal` for a program that selects zero RC; a plain-RC
certificate is claimed `.plainRc`. -/
def Replay.Accepted (cfg : Config) (P : Src.Program) (bytes : ByteArray) (policy : CompilePolicy) :
    Replay → Prop
  | .zero cert a =>
    Recheck.Cert.ofBytes bytes = .ok cert ∧ Recheck.run cfg P cert = .ok a ∧
      (policy = .immortal ∧ selectsZeroRc a = false ∨ policy = .zeroRc ∧ zeroRcOk a = true)
  | .plain cert rc a =>
    RcReplay.Cert.ofBytes bytes = .ok cert ∧ RcReplay.runUnified cfg P cert = .ok rc ∧
      rc.toRecheckArtifact cert = .ok a ∧ policy = .plainRc

/-- What `certify` guarantees of its result at configuration `cfg`. -/
structure Certified.Sound (cfg : Config) (inp : Input) (c : Certified) : Prop where
  cfg_eq : c.cfg = cfg
  accepted : c.replay.Accepted cfg inp.program c.cert c.policy

theorem checkZero_ok {cfg : Config} {inp : Input} {cert : Recheck.Cert} {a : Recheck.Artifact}
    (h : checkZero cfg inp cert = .ok a) :
    checkCanonicalRelevance cfg inp cert.table cert.relevance = true ∧
    Recheck.run cfg inp.program cert = .ok a ∧
    DefAsserts.checkWithReading inp.kernel.rd a cert = .ok () := by
  unfold checkZero at h
  obtain ⟨_, hrel, h⟩ := bind_ok h
  exact ⟨require_ok hrel, DefAsserts.runWithReading_ok h⟩

theorem checkPlain_ok {cfg : Config} {inp : Input} {cert : RcReplay.Cert}
    {rc : RcReplay.Artifact} {a : Recheck.Artifact}
    (h : checkPlain cfg inp cert = .ok (rc, a)) :
    checkCanonicalRelevance cfg inp cert.base.table cert.base.relevance = true ∧
    RcReplay.runUnified cfg inp.program cert = .ok rc ∧
    DefAsserts.checkRcWithReading inp.kernel.rd rc cert = .ok () ∧
    rc.toRecheckArtifact cert = .ok a := by
  unfold checkPlain at h
  obtain ⟨_, hrel, h⟩ := bind_ok h
  obtain ⟨rc', hrun, h⟩ := bind_ok h
  obtain ⟨a', hto, h⟩ := bind_ok h
  cases h
  obtain ⟨hr, hd⟩ := DefAsserts.runRcWithReading_ok hrun
  exact ⟨require_ok hrel, hr, hd, hto⟩

/-- **The policy `zeroPolicy` gives**: `.immortal` only for a program that does not
select zero RC; `.zeroRc` only when the contract recheck accepts. -/
theorem zeroPolicy_ok {a : Recheck.Artifact} {policy : CompilePolicy}
    (h : zeroPolicy a = .ok policy) :
    policy = .immortal ∧ selectsZeroRc a = false ∨ policy = .zeroRc ∧ zeroRcOk a = true := by
  unfold zeroPolicy at h
  cases hs : selectsZeroRc a with
  | false =>
    rw [hs] at h
    cases h
    exact .inl ⟨rfl, rfl⟩
  | true =>
    rw [hs] at h
    cases hc : zeroRcContractsOk a with
    | false =>
      rw [hc] at h
      cases h
    | true =>
      rw [hc] at h
      cases h
      exact .inr ⟨rfl, by unfold zeroRcOk; rw [hs, hc]; rfl⟩

/-- **A program that selects zero RC and whose contract recheck refuses is declined**
(`exe.cert.policy`), never labelled `.immortal`. -/
theorem zeroPolicy_refuses {a : Recheck.Artifact} (hs : selectsZeroRc a = true)
    (hc : zeroRcContractsOk a = false) : zeroPolicy a = .error policyErr := by
  unfold zeroPolicy
  rw [hs, hc]
  rfl

theorem certifyZero_sound {cfg : Config} {inp : Input} {p : Recheck.Produced}
    {note : Option String} {c : Certified} (h : certifyZero cfg inp p note = .ok c) :
    c.Sound cfg inp := by
  unfold certifyZero at h
  obtain ⟨a, ha, h⟩ := bind_ok h
  obtain ⟨policy, hpol, h⟩ := bind_ok h
  cases h
  exact ⟨rfl, p.read, (checkZero_ok ha).2.1, zeroPolicy_ok hpol⟩

theorem certifyPlain_sound {cfg : Config} {inp : Input} {p : RcReplay.Produced}
    {rc : RcReplay.Artifact} {c : Certified}
    (hrun : RcReplay.runUnified cfg inp.program p.cert = .ok rc)
    (h : certifyPlain cfg inp p rc = .ok c) : c.Sound cfg inp := by
  unfold certifyPlain at h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨a, hto, h⟩ := bind_ok h
  cases h
  exact ⟨rfl, p.read, hrun, hto, rfl⟩

theorem certifyOn_sound {cfg : Config} {inp : Input} {c : Certified}
    (h : certifyOn cfg inp = .ok c) : c.Sound cfg inp := by
  unfold certifyOn at h
  obtain ⟨p, -, h⟩ := bind_ok h
  obtain ⟨⟨rc, a⟩, hchk, h⟩ := bind_ok h
  cases h
  obtain ⟨-, hrun, -, hto⟩ := checkPlain_ok hchk
  exact ⟨rfl, p.read, hrun, hto, rfl⟩

theorem certifyAuto_sound {cfg : Config} {inp : Input} {front : RcReplay.ProducedFir}
    {c : Certified} (h : certifyAuto cfg inp front = .ok c) : c.Sound cfg inp := by
  unfold certifyAuto at h
  split at h
  · obtain ⟨p, -, h⟩ := bind_ok h
    exact certifyZero_sound h
  · split at h
    · rename_i p rc hp
      exact certifyPlain_sound (IxCC.Compiler.producePlain_bytes hp).2 h
    · obtain ⟨p, -, h⟩ := bind_ok h
      exact certifyZero_sound h

/-- **`certify` returns what the checker accepted**, at the configuration it was
given, under every policy request. -/
theorem certify_sound {rc : Rc} {cfg : Config} {inp : Input} {c : Certified}
    (h : certify rc cfg inp = .ok c) : c.Sound cfg inp := by
  unfold certify at h
  cases rc with
  | off =>
    obtain ⟨p, -, h⟩ := bind_ok h
    exact certifyZero_sound h
  | on => exact certifyOn_sound h
  | auto =>
    obtain ⟨front, -, h⟩ := bind_ok h
    exact certifyAuto_sound h

theorem withRetry_ok {α : Type} {cfg : Config} {attempt : Config → Except Err α} {a : α}
    (h : withRetry cfg attempt = .ok a) : attempt cfg = .ok a ∨ attempt cfg.noRetry = .ok a := by
  unfold withRetry at h
  split at h
  · split at h
    · rename_i a' ha
      cases h
      exact .inl ha
    · exact .inr h
  · exact .inl h

/-! ## The two stages -/

theorem targetIsRoot_ok {inp : Input} {target : Ixon.Address} (h : targetIsRoot inp target = true) :
    ∃ rootId, inp.program.roots.head? = some (target, rootId) := by
  unfold targetIsRoot at h
  cases hhead : inp.program.roots.head? with
  | none => simp [hhead] at h
  | some pair =>
    obtain ⟨a, rootId⟩ := pair
    simp only [hhead] at h
    exact ⟨rootId, by rw [eq_of_beq h]⟩

/-- **What `check` returned.** The input is the ingress of the bytes for the
target at the options' kernel limits; the program's first root is the target; the
environment is role-bound with the returned role table; and the proved checker
accepted the returned certificate file for that input's program, at the input's
configuration or that without the inline-round retry (which differ in the
producer's budgets only), under the returned policy. -/
theorem check_sound {envBytes : ByteArray} {target : Ixon.Address} {opts : Options} {c : Checked}
    (h : check envBytes target opts = .ok c) :
    ingressAs envBytes target opts.name opts.kernelLimits = .ok c.inp ∧
    (∃ rootId, c.inp.program.roots.head? = some (target, rootId)) ∧
    c.inp.env.bindingAddress = some c.roleTable ∧
    (c.cfg = Config.forInput {} c.inp ∨ c.cfg = (Config.forInput {} c.inp).noRetry) ∧
    c.replay.Accepted c.cfg c.inp.program c.cert c.policy := by
  unfold check at h
  obtain ⟨inp, hing, h⟩ := bind_ok h
  obtain ⟨_, htarget, h⟩ := bind_ok h
  obtain ⟨roleTable, hrole, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨cert, hcert, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  cases h
  refine ⟨hing, targetIsRoot_ok (require_ok htarget), orRefuse_ok hrole, ?_⟩
  rcases withRetry_ok hcert with hc | hc
  · have hs := certify_sound hc
    exact ⟨.inl hs.cfg_eq, by rw [hs.cfg_eq]; exact hs.accepted⟩
  · have hs := certify_sound hc
    exact ⟨.inr hs.cfg_eq, by rw [hs.cfg_eq]; exact hs.accepted⟩

theorem seedClosureOf_ok {α : Type} {r : Except String α}
    (h : seedClosure.seedClosureOf r = .ok ()) : ∃ a, r = .ok a := by
  cases r with
  | ok a => exact ⟨a, rfl⟩
  | error m => cases h

theorem seedClosure_ok {inp : Input} {target : Ixon.Address} {tc : Src.Table.TableCert}
    {limits : Ix.Kernel.Admission.Limits} (h : seedClosure inp target tc limits = .ok ()) :
    ∃ acc, CompileClaim.checkSeedClosure inp target tc limits = .ok acc := by
  unfold seedClosure at h
  exact seedClosureOf_ok h

/-- **`check` ran the seed-closure check** (`KF-4` + `SP-0`) on the accepted
certificate's table, at the options' kernel limits, and it accepted: the records
the target and the table's theorems reach are admitted by the certified kernel's
logical entry under the committed prelude and default role table, which the
environment's role table restricts (`CompileClaim.ClosureAccepted`). -/
theorem check_seedClosure {envBytes : ByteArray} {target : Ixon.Address} {opts : Options}
    {c : Checked} (h : check envBytes target opts = .ok c) :
    ∃ acc, CompileClaim.checkSeedClosure c.inp target c.replay.table opts.kernelLimits = .ok acc := by
  unfold check at h
  obtain ⟨inp, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨roleTable, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨cert, -, h⟩ := bind_ok h
  obtain ⟨_, hseed, h⟩ := bind_ok h
  cases h
  exact seedClosure_ok hseed

theorem executable_plain {layout : X86.Exe.Layout} {a : Recheck.Artifact} {x : Executable}
    (h : executable .plain layout a = .ok x) :
    ∃ (i : X86.Exe.Input) (ce : X86.Exe.Certified i),
      Exe.build a layout = .ok ⟨i, ce⟩ ∧ x.bytes = ce.bytes ∧ x.arity = i.arity ∧ x.result = i.result := by
  unfold executable at h
  simp only at h
  split at h
  · rename_i b hb
    cases h
    obtain ⟨i, ce⟩ := b
    exact ⟨i, ce, hb, rfl, rfl, rfl⟩
  · cases h

theorem executable_machine {layout : X86.Exe.Layout} {a : Recheck.Artifact} {x : Executable}
    (h : executable .machine layout a = .ok x) :
    ∃ (root : Recheck.Root)
      (ce : X86.Exe.Machine.Certified { stack := layout.stack, region := layout.region } root.symbol a.object),
      Exe.buildMachine a { stack := layout.stack, region := layout.region } = .ok ⟨root, ce⟩ ∧
      x.bytes = ce.checked.bytes ∧ x.arity = root.params ∧ x.result = .nat := by
  unfold executable at h
  simp only at h
  split at h
  · rename_i b hb
    cases h
    obtain ⟨root, ce⟩ := b
    exact ⟨root, ce, hb, rfl, rfl, rfl⟩
  · cases h

/-- **What `build` returned.** The claim names the target, the options, the input's
environment root and role table and the checker's policy; its `exe` is the BLAKE3
digest of exactly the returned bytes and its `object` that of the artifact's object;
the certificate file is the one the checker accepted; and the bytes, with the
claim's arity and rendering, are those of the executable written and checked for
the artifact the checker made. -/
theorem build_spec {target : Ixon.Address} {opts : Options} {c : Checked} {out : Output}
    (h : build target opts c = .ok out) :
    out.claim.target = target ∧
    out.claim.options = opts ∧
    out.claim.env = c.inp.env.root ∧
    out.claim.roleTable = c.roleTable ∧
    out.claim.policy = c.policy ∧
    out.claim.exe = Ixon.Address.blake3Pure out.exe ∧
    out.claim.object = Ixon.Address.blake3Pure c.replay.artifact.object ∧
    out.cert = c.cert ∧
    ∃ x, executable opts.kind opts.layout c.replay.artifact = .ok x ∧
      out.exe = x.bytes ∧ out.claim.arity = x.arity ∧ out.claim.result = x.result := by
  unfold build at h
  obtain ⟨x, hx, h⟩ := bind_ok h
  cases h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, x, hx, rfl, rfl, rfl⟩

/-- **A successful compile is a successful `check` and `build`.** -/
theorem compile_parts {envBytes : ByteArray} {target : Ixon.Address} {opts : Options} {out : Output}
    (h : compile envBytes target opts = .ok out) :
    ∃ c, check envBytes target opts = .ok c ∧ build target opts c = .ok out := by
  unfold compile at h
  exact bind_ok h

/-- **`compile` is a function**: one output per environment, target and options.
(Every Lean function is; stated because it is the property the claim rests on: the
executable's digest is determined by the other fields of the claim.) -/
theorem compile_deterministic {envBytes : ByteArray} {target : Ixon.Address} {opts : Options}
    {out out' : Output} (h : compile envBytes target opts = .ok out)
    (h' : compile envBytes target opts = .ok out') : out = out' :=
  Except.ok.inj (h.symm.trans h')

/-! ## HOOK (a) (`compileShaped`) and HOOK (b) (`compileGrounded`) -/

private theorem except_bind_eq {α β : Type} {x : Except Err α} {f : α → Except Err β} {a : α}
    (hx : x = .ok a) : (x >>= f) = f a := by
  rw [hx]; rfl

/-- What `checkShapeZero` checked: the proposed certificate passes `SrcShape.certOk` and
`SrcShape.rootOk` at `n` parameters. -/
theorem checkShapeZero_checks {a : Recheck.Artifact} {n : Nat} {sc : SrcShape.Cert}
    (h : checkShapeZero a n = .ok sc) :
    sc = shapeCertOf a.src ∧
    SrcShape.certOk a.src sc = true ∧
    SrcShape.rootOk a.front sc 0 n = true := by
  unfold checkShapeZero at h
  try simp only at h
  split at h
  · cases h
  · split at h
    · rename_i hc
      split at h
      · rename_i hr
        cases h
        exact ⟨rfl, hc, hr⟩
      · cases h
    · cases h

/-- What `checkShapeRc` checked: the proposed certificate passes `SrcShape.certOk` and
`SrcShape.rcDataRootOk` at `n` parameters. -/
theorem checkShapeRc_checks {a : Recheck.RcReplay.Artifact} {n : Nat} {sc : SrcShape.Cert}
    (h : checkShapeRc a n = .ok sc) :
    sc = shapeCertOf a.front.src ∧
    SrcShape.certOk a.front.src sc = true ∧
    SrcShape.rcDataRootOk a.front sc 0 n = true := by
  unfold checkShapeRc at h
  try simp only at h
  split at h
  · cases h
  · split at h
    · rename_i hc
      split at h
      · rename_i hr
        cases h
        exact ⟨rfl, hc, hr⟩
      · cases h
    · cases h

/-- **No input of arity `n` goes wrong** (zero-RC-format path): acceptance by
`checkShapeZero` empties `a.front.GoesWrong` at root 0. -/
theorem checkShapeZero_notWrong {a : Recheck.Artifact} {n : Nat} {sc : SrcShape.Cert}
    (h : checkShapeZero a n = .ok sc) (ns : List Nat) (hns : ns.length = n) :
    ¬ a.front.GoesWrong (0, ns) := by
  obtain ⟨-, hc, hr⟩ := checkShapeZero_checks h
  rw [← hns] at hr
  apply IxCC.Progress.not_goesWrong_iff.2
  unfold SrcShape.rootOk at hr
  simp only [Bool.or_eq_true] at hr
  rcases hr with hn | hn
  · exact SrcShape.neverWrong_of_check (f := a.front) hc ns hn
  · exact SrcShape.neverWrong_of_enumRoot (f := a.front) hc ns hn

/-- **No input of arity `n` goes wrong** (plain-RC path): acceptance by `checkShapeRc`
empties `a.front.GoesWrong` at root 0. -/
theorem checkShapeRc_notWrong {a : Recheck.RcReplay.Artifact} {n : Nat} {sc : SrcShape.Cert}
    (h : checkShapeRc a n = .ok sc) (ns : List Nat) (hns : ns.length = n) :
    ¬ a.front.GoesWrong (0, ns) := by
  obtain ⟨-, hc, hr⟩ := checkShapeRc_checks h
  rw [← hns] at hr
  exact IxCC.Progress.rc_not_goesWrong_iff.2 (SrcShape.rc_neverWrong_of_dataRoot hc ns hr)

/-- **The object, at a root `checkShapeRc` accepted** (plain-RC path, any result the check
admits: a `Nat`, or a first-order constructor tree of `Nat`s): on every covered input of arity
`n`, a value the linked object returns is the root's view (`a.front.view 0`, the tree view at the
root's readback type) of a value SrcEval returns, and the object goes wrong at no clock. -/
theorem checkShapeRc_object_sound {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.RcReplay.Cert} {a : Recheck.RcReplay.Artifact}
    (hrun : Recheck.RcReplay.runUnified cfg P c = .ok a) {n : Nat} {sc : SrcShape.Cert}
    (h : checkShapeRc a n = .ok sc) (D : X86.Driver) (hD : D.Ok a.backend.encoded.text.size)
    (ns : List Nat) (hns : ns.length = n) (hi : a.front.Covered c (0, ns)) :
    (∀ k w, Sem.Lang.run (a.linked D) (0, ns) k = .ok w →
      ∃ k' v, Sem.Lang.run (⟨a.front.src, a.front.checked⟩ : Lam.Erase.Proof.CheckedProgram)
          (0, ns) k' = .ok v ∧
        a.front.view 0 (Sem.Lang.obs v) = some w) ∧
    (∀ k, ¬ (Sem.Lang.run (a.linked D) (0, ns) k).GoesWrong) :=
  IxCC.Progress.rc_sound_of_neverWrong hrun D hD (0, ns) hi
    (IxCC.Progress.rc_not_goesWrong_iff.1 (checkShapeRc_notWrong h ns hns))

/-- What `checkShapeZeroT` checked: `SrcShape.certOkT` and `SrcShape.rootOk` at `n`. -/
theorem checkShapeZeroT_checks {a : Recheck.Artifact} {n : Nat} {sc : SrcShape.Cert}
    (h : checkShapeZeroT a n = .ok sc) :
    sc = shapeCertTOf a.src ∧
    SrcShape.certOkT a.src sc = true ∧
    SrcShape.rootOk a.front sc 0 n = true := by
  unfold checkShapeZeroT at h
  try simp only at h
  split at h
  · cases h
  · split at h
    · rename_i hc
      split at h
      · rename_i hr
        cases h
        exact ⟨rfl, hc, hr⟩
      · cases h
    · cases h

/-- What `checkShapeRcT` checked: `SrcShape.certOkT` and `SrcShape.rcDataRootOk` at `n`. -/
theorem checkShapeRcT_checks {a : Recheck.RcReplay.Artifact} {n : Nat} {sc : SrcShape.Cert}
    (h : checkShapeRcT a n = .ok sc) :
    sc = shapeCertTOf a.front.src ∧
    SrcShape.certOkT a.front.src sc = true ∧
    SrcShape.rcDataRootOk a.front sc 0 n = true := by
  unfold checkShapeRcT at h
  try simp only at h
  split at h
  · cases h
  · split at h
    · rename_i hc
      split at h
      · rename_i hr
        cases h
        exact ⟨rfl, hc, hr⟩
      · cases h
    · cases h

/-- **No input of arity `n` is stuck** (zero-RC-format path): acceptance by `checkShapeZeroT`
gives `NeverStuck` at root 0; the source may trap. -/
theorem checkShapeZeroT_notStuck {a : Recheck.Artifact} {n : Nat} {sc : SrcShape.Cert}
    (h : checkShapeZeroT a n = .ok sc) (ns : List Nat) (hns : ns.length = n) :
    IxCC.Progress.NeverStuck a.front.source (0, ns) := by
  obtain ⟨-, hc, hr⟩ := checkShapeZeroT_checks h
  rw [← hns] at hr
  unfold SrcShape.rootOk at hr
  simp only [Bool.or_eq_true] at hr
  rcases hr with hn | hn
  · exact SrcShape.neverStuck_of_checkT_nat (f := a.front) hc ns hn
  · exact SrcShape.neverStuck_of_checkT_enum (f := a.front) hc ns hn

/-- **No input of arity `n` is stuck** (plain-RC path): acceptance by `checkShapeRcT` gives
`NeverStuck` at root 0 of the RC front; the source may trap. -/
theorem checkShapeRcT_notStuck {a : Recheck.RcReplay.Artifact} {n : Nat} {sc : SrcShape.Cert}
    (h : checkShapeRcT a n = .ok sc) (ns : List Nat) (hns : ns.length = n) :
    IxCC.Progress.NeverStuck a.front.source (0, ns) := by
  obtain ⟨-, hc, hr⟩ := checkShapeRcT_checks h
  rw [← hns] at hr
  exact SrcShape.rc_neverStuck_of_dataRootT hc ns hr

/-- **The object, at a root `checkShapeRcT` accepted** (plain-RC path, trap-allowing: a `Nat`
root or a first-order data root): on every covered input of arity `n`, a value the linked
object returns is the root's view of a value SrcEval returns, or SrcEval traps on that input;
the object is stuck at no clock. -/
theorem checkShapeRcT_object_sound {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.RcReplay.Cert} {a : Recheck.RcReplay.Artifact}
    (hrun : Recheck.RcReplay.runUnified cfg P c = .ok a) {n : Nat} {sc : SrcShape.Cert}
    (h : checkShapeRcT a n = .ok sc) (D : X86.Driver) (hD : D.Ok a.backend.encoded.text.size)
    (ns : List Nat) (hns : ns.length = n) (hi : a.front.Covered c (0, ns)) :
    (∀ k w, Sem.Lang.run (a.linked D) (0, ns) k = .ok w →
      (∃ k' v, Sem.Lang.run (⟨a.front.src, a.front.checked⟩ : Lam.Erase.Proof.CheckedProgram)
          (0, ns) k' = .ok v ∧
        a.front.view 0 (Sem.Lang.obs v) = some w) ∨
      ∃ k', Sem.Lang.run (⟨a.front.src, a.front.checked⟩ : Lam.Erase.Proof.CheckedProgram)
          (0, ns) k' = .trap) ∧
    (∀ k, Sem.Lang.run (a.linked D) (0, ns) k ≠ .stuck) := by
  have hst := checkShapeRcT_notStuck h ns hns
  refine ⟨fun k w hw => ?_, IxCC.Progress.rc_not_stuck hrun D hD (0, ns) hi hst⟩
  rcases (Recheck.RcReplay.soundUnified hrun D hD (0, ns) hi).1 k w hw with hv | ⟨k', hk'⟩
  · exact .inl hv
  · refine .inr ⟨k', ?_⟩
    have hk := IxCC.Progress.neverStuck_iff.1 hst k'
    rcases hk' with hgw | ⟨v, hv, hn⟩
    · cases hr : Sem.Lang.run (⟨a.front.src, a.front.checked⟩ : Lam.Erase.Proof.CheckedProgram)
          (0, ns) k' with
      | trap => rfl
      | stuck => exact absurd hr hk.1
      | ok _ => rw [hr] at hgw; exact hgw.elim
      | timeout => rw [hr] at hgw; exact hgw.elim
      | resource _ => rw [hr] at hgw; exact hgw.elim
    · exact absurd hn (hk.2 v hv)

/-- **A successful `compileShaped` is a successful `check`, `build`, and HOOK (a)
`checkShape`.** -/
theorem compileShaped_parts {envBytes : ByteArray} {target : Ixon.Address} {opts : Options}
    {out : Output} (h : compileShaped envBytes target opts = .ok out) :
    ∃ c sc, check envBytes target opts = .ok c ∧ build target opts c = .ok out ∧
      checkShape c.replay (paramsOf opts.kind out.claim.arity) = .ok sc := by
  unfold compileShaped at h
  obtain ⟨c, hc, h⟩ := bind_ok h
  obtain ⟨out', hb, h⟩ := bind_ok h
  obtain ⟨sc, hs, h⟩ := bind_ok h
  cases h
  exact ⟨c, sc, hc, hb, hs⟩

/-- **`compileShaped` refines `compile`**: it only refuses more. -/
theorem compileShaped_refines {envBytes : ByteArray} {target : Ixon.Address} {opts : Options}
    {out : Output} (h : compileShaped envBytes target opts = .ok out) :
    compile envBytes target opts = .ok out := by
  obtain ⟨c, -, hc, hb, -⟩ := compileShaped_parts h
  unfold compile
  rw [except_bind_eq hc]
  exact hb

theorem compileShaped_deterministic {envBytes : ByteArray} {target : Ixon.Address}
    {opts : Options} {out out' : Output}
    (h : compileShaped envBytes target opts = .ok out)
    (h' : compileShaped envBytes target opts = .ok out') : out = out' :=
  Except.ok.inj (h.symm.trans h')

/-- **A successful `compileGrounded` is a successful `check`, `build`, HOOK (a)
`checkShape`, and HOOK (b) `ground`.** -/
theorem compileGrounded_parts {ground : GroundHook} {envBytes : ByteArray}
    {target : Ixon.Address} {opts : Options} {out : Output}
    (h : compileGrounded ground envBytes target opts = .ok out) :
    ∃ c sc, check envBytes target opts = .ok c ∧ build target opts c = .ok out ∧
      checkShape c.replay (paramsOf opts.kind out.claim.arity) = .ok sc ∧
      ground c out sc = .ok () := by
  unfold compileGrounded at h
  obtain ⟨c, hc, h⟩ := bind_ok h
  obtain ⟨out', hb, h⟩ := bind_ok h
  obtain ⟨sc, hs, h⟩ := bind_ok h
  obtain ⟨⟨⟩, hg, h⟩ := bind_ok h
  cases h
  exact ⟨c, sc, hc, hb, hs, hg⟩

/-- **`compileGrounded` refines `compileShaped`**: HOOK (b) only refuses more. -/
theorem compileGrounded_refines_shaped {ground : GroundHook} {envBytes : ByteArray}
    {target : Ixon.Address} {opts : Options} {out : Output}
    (h : compileGrounded ground envBytes target opts = .ok out) :
    compileShaped envBytes target opts = .ok out := by
  obtain ⟨c, sc, hc, hb, hs, -⟩ := compileGrounded_parts h
  unfold compileShaped
  rw [except_bind_eq hc, except_bind_eq hb, except_bind_eq hs]
  rfl

/-- **`compileGrounded` refines `compile`**: both hooks only refuse more. -/
theorem compileGrounded_refines {ground : GroundHook} {envBytes : ByteArray}
    {target : Ixon.Address} {opts : Options} {out : Output}
    (h : compileGrounded ground envBytes target opts = .ok out) :
    compile envBytes target opts = .ok out :=
  compileShaped_refines (compileGrounded_refines_shaped h)

theorem compileGrounded_deterministic {ground : GroundHook} {envBytes : ByteArray}
    {target : Ixon.Address} {opts : Options} {out out' : Output}
    (h : compileGrounded ground envBytes target opts = .ok out)
    (h' : compileGrounded ground envBytes target opts = .ok out') : out = out' :=
  Except.ok.inj (h.symm.trans h')

theorem compileCertifiedGrounded_parts {envBytes : ByteArray} {target : Ixon.Address}
    {opts : Options} {out : Output}
    (h : compileCertifiedGrounded envBytes target opts = .ok out) :
    ∃ c sc, check envBytes target opts = .ok c ∧ build target opts c = .ok out ∧
      checkShape c.replay (paramsOf opts.kind out.claim.arity) = .ok sc ∧
      groundHookTier1 c out sc = .ok () :=
  compileGrounded_parts h

theorem compileCertifiedGrounded_refines_shaped {envBytes : ByteArray} {target : Ixon.Address}
    {opts : Options} {out : Output}
    (h : compileCertifiedGrounded envBytes target opts = .ok out) :
    compileShaped envBytes target opts = .ok out :=
  compileGrounded_refines_shaped h

theorem compileCertifiedGrounded_refines {envBytes : ByteArray} {target : Ixon.Address}
    {opts : Options} {out : Output}
    (h : compileCertifiedGrounded envBytes target opts = .ok out) :
    compile envBytes target opts = .ok out :=
  compileGrounded_refines h

theorem compileCertifiedGrounded_deterministic {envBytes : ByteArray}
    {target : Ixon.Address} {opts : Options} {out out' : Output}
    (h : compileCertifiedGrounded envBytes target opts = .ok out)
    (h' : compileCertifiedGrounded envBytes target opts = .ok out') : out = out' :=
  compileGrounded_deterministic h h'

end IxCC.Compile

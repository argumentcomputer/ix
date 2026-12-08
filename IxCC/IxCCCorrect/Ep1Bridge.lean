import IxCCCorrect.VerifySound
import IxCCCorrect.VerifySoundStdin
import IxCCCorrect.VerifySoundStdinA
import IxCCCorrect.Ep1Bridge.DeepMP
import IxCCCorrect.Ep1Bridge.SubReading
import IxCCGrounding.Lits
import IxCCGrounding.Check
import IxCCCorrect.AdmitsKernel

/-!
# The EP1 bridge, Route D: from a certified binary to a stored theorem (`IxCCCorrect.Ep1Bridge`)

The design is `docs/ep1-bridge.md` (decision D5′: Route D, the chain kept in the kernel's
meaning). A verifier binary prints `#1` and exits 0 on an input; a second environment `E_thm`
stores a theorem `T : ∀ x : A, @Eq Bool (f x) Bool.true → P` about the binary's target `f`. The
conclusion: in every model of `E_thm`'s reading, `P` holds of the input.

The links, each a theorem here or in a module this one imports:

1. **The binary's theorem** (`verifySound_tier1Core`): `verifySound` accepted gives `Tier1OnFile`
   over the binary's reading `r`.
2. **The `Bool` readback** (`agrees_true_of_render`, `tier1_true_of_exit`): an answer of a
   `[Bool.false, Bool.true]` enumeration rendered `#1` makes the target applied to the argument
   terms denote what `Bool.true` denotes, in every model of `r.kenv`.
3. **Restriction** (`IxCCCorrect.Ep1Bridge.SubReading`, gap G5): a model of `E_thm`'s reading
   `rT` restricts to a model of `r.kenv`, and the denotation moves back.
4. **The deep modus ponens** (`IxCCCorrect.Ep1Bridge.DeepMP`, gap G6) at the stored theorem.

`endToEnd_of` composes them for a root of one `Nat` parameter (the demonstrator's shape; EP1's
byte root restates link 1 when the byte ABI and its grounding land, P3/P4), with the argument's
membership in `⟦A⟧` as a premise; `endToEnd_nat_of` discharges it for `A = Nat` from the decided
`Nat` basis; `endToEnd_nat_of_decided` states every premise as an equation a run computes
(`verifySound`, IxCK's acceptance of the theorem environment, `subReadingB`, `natBasisB`,
`verifierRecordsB`, lookups and keys) besides the stored theorem's shape. The binary's reading `r`
enters only through `verifySound` and `subReadingB`; the kernel's acceptance of the theorem
environment gives `HasModel`, a conjunct of the conclusion, for non-vacuity.
-/

set_option autoImplicit false

namespace IxCC.Correct.Ep1Bridge

open IxCC.X86.Exe.Process
open Ix.Kernel Ix.Kernel.SetTheory
open IxCC.Grounding (KEnv KKey KExpr litE)
open IxCC.Correct.Closure (HeldIn)

universe w

/-! ## Link 2: the `Bool` readback (gap G3) -/

/-- **A `Bool` answer rendered `#1` is `Bool.true`'s constant.** With the result listed as the
enumeration `[Bool.false, Bool.true]` (by address), an answer that agrees with the kernel meaning
and renders as `#1` makes the target applied to the argument terms denote, in every model, what
the constant at `Bool.true`'s address denotes. -/
theorem agrees_true_of_render {claim : Claim} {r : EnvReading} {xs : List Nat}
    {answer : Answer} {aF aT : Ixon.Address}
    (hres : claim.abi.result = .enum [aF, aT])
    (hout : claim.abi.render answer = claim.abi.render (.node 1 []))
    (hag : Agrees.{w} claim r xs answer) :
    ∃ target kT, r.keyAt claim.target = some target ∧ r.keyAt aT = some kT ∧
      SameDenotation.{w} r.kenv
        (Ix.Kernel.Expr.mkAppN (.const target []) (argTerms claim.abi.params xs))
        (.const kT []) := by
  obtain ⟨target, out, ht, hans, hsame⟩ := hag
  have hrender : ∀ a : Answer, claim.abi.render a =
      match a with
      | .nat n => X86.Exe.Plain.renderPlain (.enum 2) n
      | .node k _ => X86.Exe.Plain.renderPlain (.enum 2) k := by
    intro a
    cases a <;> simp [Abi.render, Abi.resultKind, hres]
  cases answer with
  | nat n => simp [answerTerm, hres] at hans
  | node t fs =>
    cases fs with
    | cons f fs => simp [answerTerm, hres] at hans
    | nil =>
      have hr : X86.Exe.Plain.renderPlain (.enum 2) t =
          X86.Exe.Plain.renderPlain (.enum 2) 1 := by
        have h := hout
        rw [hrender, hrender] at h
        exact h
      simp only [answerTerm, hres] at hans
      match t, hans, hr with
      | 0, _, hr => exact absurd hr (by decide)
      | 1, hans, _ =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_some,
          Option.map_eq_some_iff] at hans
        obtain ⟨kT, hk, rfl⟩ := hans
        exact ⟨target, kT, ht, hk, hsame⟩
      | _ + 2, hans, _ => simp at hans

/-- **`Tier1OnFile`, a run that exits 0 after writing `#1`, and a `Bool` result** give the
arguments and `⟦target args⟧ = ⟦Bool.true⟧` in every model of the reading. -/
theorem tier1_true_of_exit {claim : Claim} {r : EnvReading} {exe : ByteArray}
    {aF aT : Ixon.Address}
    (h1 : Tier1OnFile.{w} claim r exe) (hres : claim.abi.result = .enum [aF, aT])
    {args : List (List Nat)} (hargs : ArgsOk args) {s₀ : X86.ByteEval.State}
    (hload : LoadedFile exe args s₀) {σ : List Sys} (hσ : FileTrace exe s₀ σ)
    (hexit : exitStatus σ = some 0) (hout : stdout σ = claim.abi.render (.node 1 [])) :
    ∃ xs target kT, claim.abi.parse args = some xs ∧
      r.keyAt claim.target = some target ∧ r.keyAt aT = some kT ∧
      SameDenotation.{w} r.kenv
        (Ix.Kernel.Expr.mkAppN (.const target []) (argTerms claim.abi.params xs))
        (.const kT []) := by
  obtain ⟨-, hex⟩ := h1 args hargs s₀ hload σ hσ
  obtain ⟨xs, answer, hparse, hstd, hag⟩ := hex hexit
  obtain ⟨target, kT, ht, hk, hsame⟩ := agrees_true_of_render hres (hstd.symm.trans hout) hag
  exact ⟨xs, target, kT, hparse, ht, hk, hsame⟩

/-- An invocation of a root of one `Nat` parameter denotes one argument. -/
theorem parse_one {abi : Abi} (hp : abi.params = [.nat]) {args : List (List Nat)}
    {xs : List Nat} (h : abi.parse args = some xs) : ∃ x, xs = [x] := by
  unfold Abi.parse Abi.arity at h
  rw [hp] at h
  split at h
  · rename_i hlen
    match args, hlen with
    | [a], _ =>
      cases ha : Abi.parseArg a with
      | none => simp [ha] at h
      | some x =>
        simp [ha] at h
        exact ⟨x, h.symm⟩
  · cases h

/-! ## The composed theorem -/

/-- **EP1 bridge, Route D, for a root of one `Nat` parameter.** The binary `core` with claim
`claim` passed `verifySound` against the reading `r` of the committed environment; `r` is a
sub-reading of `rT` (decided: `subReadingB`); `rT` stores the theorem
`T : ∀ x : A, @Eq.{u} B (f x) t → P` with `f`, `t` the keys `r` gives the claim's target and
`Bool.true`'s address, and the records `VerifierRecords` reads; every literal argument denotes a
member of `⟦A⟧`. Then `rT.kenv` has a model in every set theory, and on every invocation, loader
state and finite trace of `core` that exits 0 after writing `#1`, the invocation denotes one
number `x`, and in every model of `rT.kenv` the stored proposition `P` holds at `x`'s
denotation. -/
theorem endToEnd_of {claim : Claim} {r rT : EnvReading} {core : ByteArray}
    {cfg : Recheck.Config} {Pg : Src.Program} {cert : ZeroOrRcRawCert} {sc : SrcShape.Cert}
    {κ : Src.NatMap KKey} {Sl : List Src.CId} {Inst : List (Src.CId × Src.Levels)}
    {m : QualityMetrics}
    (hverify : verifySound claim r core cfg Pg cert sc κ Sl Inst = some m)
    {aF aT : Ixon.Address} (hres : claim.abi.result = .enum [aF, aT])
    (hparams : claim.abi.params = [.nat])
    (hsub : SubReading r rT) (hmodelT : HasModel.{w} rT.kenv)
    {fK tK bK : KKey} {u : Level}
    (hfK : r.keyAt claim.target = some fK) (htK : r.keyAt aT = some tK)
    (hheldF : HeldIn r.kenv fK) (hheldT : HeldIn r.kenv tK)
    (hrec : VerifierRecords rT.kenv bK tK fK u)
    {cv : ConstantVal .anon} {pf : KExpr} (hT : ConstantInfo.thmInfo cv pf ∈ rT.kenv.consts)
    {A P : KExpr} {m₁ m₂ : BinderMeta}
    (hty : cv.type =
      .forallE A (.forallE (.app (.app (.app (.const eqName [u]) (.const bK []))
        (.app (.const fK []) (.bvar 0))) (.const tK [])) P m₂) m₁)
    (harg : ∀ (V : Type w) [SetTheory V] (N : Model V rT.kenv) (φ : LevelParam → Nat)
      (ρ : BVarIdx → V) (x : Nat), ∃ X TA, Denotes N.cval rT.kenv φ ρ (litE x) X ∧
        Denotes N.cval rT.kenv φ ρ A TA ∧ X ∈ˢ TA) :
    HasModel.{w} rT.kenv ∧
    ∀ args, ArgsOk args → ∀ s₀, LoadedFile core args s₀ → ∀ σ, FileTrace core s₀ σ →
      exitStatus σ = some 0 → stdout σ = claim.abi.render (.node 1 []) →
      ∃ x, claim.abi.parse args = some [x] ∧
        ∀ (V : Type w) [SetTheory V] (N : Model V rT.kenv) (φ : LevelParam → Nat)
          (ρ : BVarIdx → V), ∃ X S z, Denotes N.cval rT.kenv φ ρ (litE x) X ∧
            Denotes N.cval rT.kenv φ (push pt (push X ρ)) P S ∧ z ∈ˢ S := by
  obtain ⟨-, -, htier, -⟩ := verifySound_tier1Core.{w} hverify
  refine ⟨hmodelT, fun args hargs s₀ hload σ hσ hexit hout => ?_⟩
  obtain ⟨xs, target, kT, hparse, ht, hk, hsame⟩ :=
    tier1_true_of_exit htier hres hargs hload hσ hexit hout
  have htarget : target = fK := Option.some.inj (ht.symm.trans hfK)
  have hkT : kT = tK := Option.some.inj (hk.symm.trans htK)
  subst htarget hkT
  obtain ⟨x, rfl⟩ := parse_one hparams hparse
  refine ⟨x, hparse, ?_⟩
  intro V _ N φ ρ
  obtain ⟨M, -, htr⟩ := transfers_of_subReading hsub N
  have hsameM := hsame V M φ ρ
  rw [hparams] at hsameM
  simp only [argTerms, Ix.Kernel.Expr.mkAppN] at hsameM
  obtain ⟨Y, hY₁, hY₂⟩ := hsameM
  have hY₁' := htr φ ρ _ _ (by simpa [Lit.RefsInL, litE] using hheldF) hY₁
  have hY₂' := htr φ ρ _ _ (by simpa [Lit.RefsInL] using hheldT) hY₂
  obtain ⟨X, TA, hX, hA, hXA⟩ := harg V N φ ρ x
  obtain ⟨S, z, hS, hz⟩ :=
    holds_of_stored_true N hrec hT hty φ ρ hX hA hXA ⟨Y, hY₁', hY₂'⟩
  exact ⟨X, S, z, hX, hS, hz⟩

/-- **The literal argument's membership, for `A = Nat`**, from the `Nat` basis of the theorem
environment (a decided fact, `IxCC.Grounding.natBasisB`). -/
theorem natArg_of_basis {kenv : KEnv} (hS : IxCC.Grounding.NatBasis kenv)
    (V : Type w) [SetTheory V] (N : Model V kenv) (φ : LevelParam → Nat) (ρ : BVarIdx → V)
    (x : Nat) : ∃ X TA, Denotes N.cval kenv φ ρ (litE x) X ∧
      Denotes N.cval kenv φ ρ (.const natName []) TA ∧ X ∈ˢ TA := by
  have hF := IxCC.Grounding.natFacts N hS φ
  exact ⟨IxCC.Grounding.litSet N φ x, N.cval natName φ,
    (IxCC.Grounding.lit_den N hF ρ x _).mpr rfl, (hF.natD ρ _).mpr rfl,
    IxCC.Grounding.lit_mem N hF x⟩

/-- **`endToEnd_of` at `A = Nat`**, the argument's membership discharged from the `Nat` basis. -/
theorem endToEnd_nat_of {claim : Claim} {r rT : EnvReading} {core : ByteArray}
    {cfg : Recheck.Config} {Pg : Src.Program} {cert : ZeroOrRcRawCert} {sc : SrcShape.Cert}
    {κ : Src.NatMap KKey} {Sl : List Src.CId} {Inst : List (Src.CId × Src.Levels)}
    {m : QualityMetrics}
    (hverify : verifySound claim r core cfg Pg cert sc κ Sl Inst = some m)
    {aF aT : Ixon.Address} (hres : claim.abi.result = .enum [aF, aT])
    (hparams : claim.abi.params = [.nat])
    (hsub : SubReading r rT) (hmodelT : HasModel.{w} rT.kenv)
    (hnat : IxCC.Grounding.NatBasis rT.kenv)
    {fK tK bK : KKey} {u : Level}
    (hfK : r.keyAt claim.target = some fK) (htK : r.keyAt aT = some tK)
    (hheldF : HeldIn r.kenv fK) (hheldT : HeldIn r.kenv tK)
    (hrec : VerifierRecords rT.kenv bK tK fK u)
    {cv : ConstantVal .anon} {pf : KExpr} (hT : ConstantInfo.thmInfo cv pf ∈ rT.kenv.consts)
    {P : KExpr} {m₁ m₂ : BinderMeta}
    (hty : cv.type =
      .forallE (.const natName []) (.forallE (.app (.app (.app (.const eqName [u])
        (.const bK [])) (.app (.const fK []) (.bvar 0))) (.const tK [])) P m₂) m₁) :
    HasModel.{w} rT.kenv ∧
    ∀ args, ArgsOk args → ∀ s₀, LoadedFile core args s₀ → ∀ σ, FileTrace core s₀ σ →
      exitStatus σ = some 0 → stdout σ = claim.abi.render (.node 1 []) →
      ∃ x, claim.abi.parse args = some [x] ∧
        ∀ (V : Type w) [SetTheory V] (N : Model V rT.kenv) (φ : LevelParam → Nat)
          (ρ : BVarIdx → V), ∃ X S z, Denotes N.cval rT.kenv φ ρ (litE x) X ∧
            Denotes N.cval rT.kenv φ (push pt (push X ρ)) P S ∧ z ∈ˢ S :=
  endToEnd_of hverify hres hparams hsub hmodelT hfK htK hheldF hheldT hrec hT hty
    (fun V _ N φ ρ x => natArg_of_basis hnat V N φ ρ x)

/-- **`endToEnd_nat_of` on decided premises**: every premise is an equation a run computes
(`verifySound`, IxCK's acceptance of the theorem environment, `subReadingB`, `natBasisB`,
`verifierRecordsB`, the readings' lookups and keys) or the stored theorem's shape. This is the
form the demonstrator (`isEven`, `docs/ep1-bridge.md`) discharges by running the checks. -/
theorem endToEnd_nat_of_decided {claim : Claim} {r : EnvReading} {core : ByteArray}
    {cfg : Recheck.Config} {Pg : Src.Program} {cert : ZeroOrRcRawCert} {sc : SrcShape.Cert}
    {κ : Src.NatMap KKey} {Sl : List Src.CId} {Inst : List (Src.CId × Src.Levels)}
    {m : QualityMetrics}
    (hverify : verifySound claim r core cfg Pg cert sc κ Sl Inst = some m)
    {aF aT : Ixon.Address} (hres : claim.abi.result = .enum [aF, aT])
    (hparams : claim.abi.params = [.nat])
    {envT : IxCC.Ixon.V3.Env} {limits : Ix.Kernel.Admission.Limits}
    {accT : Src.KernelFront.Accepted}
    (hacc : Src.KernelFront.accept envT limits = .ok accT)
    (hsubB : subReadingB r (EnvReading.ofAccepted accT) = true)
    (hnatB : IxCC.Grounding.natBasisB accT.env = true)
    {fK tK bK : KKey} {u : Level}
    (hfK : r.keyAt claim.target = some fK) (htK : r.keyAt aT = some tK)
    (hheldF : (r.kenv.find? fK).isSome = true) (hheldT : (r.kenv.find? tK).isSome = true)
    (hrecB : verifierRecordsB accT.env bK tK fK u = true)
    {specK : KKey} {cv : ConstantVal .anon} {pf : KExpr}
    (hT : accT.env.find? specK = some (.thmInfo cv pf))
    {P : KExpr} {m₁ m₂ : BinderMeta}
    (hty : cv.type =
      .forallE (.const natName []) (.forallE (.app (.app (.app (.const eqName [u])
        (.const bK [])) (.app (.const fK []) (.bvar 0))) (.const tK [])) P m₂) m₁) :
    HasModel.{w} accT.env ∧
    ∀ args, ArgsOk args → ∀ s₀, LoadedFile core args s₀ → ∀ σ, FileTrace core s₀ σ →
      exitStatus σ = some 0 → stdout σ = claim.abi.render (.node 1 []) →
      ∃ x, claim.abi.parse args = some [x] ∧
        ∀ (V : Type w) [SetTheory V] (N : Model V accT.env) (φ : LevelParam → Nat)
          (ρ : BVarIdx → V), ∃ X S z, Denotes N.cval accT.env φ ρ (litE x) X ∧
            Denotes N.cval accT.env φ (push pt (push X ρ)) P S ∧ z ∈ˢ S := by
  have _ := hacc
  exact endToEnd_nat_of (rT := EnvReading.ofAccepted accT) hverify hres hparams
    (subReading_of_B hsubB) (accepted_hasModel accT) (IxCC.Grounding.natBasis_of hnatB) hfK htK
    (Closure.heldIn_of_find hheldF) (Closure.heldIn_of_find hheldT) (verifierRecords_of_B hrecB)
    (List.mem_of_find?_eq_some hT) hty

/-! ## The byte root (`stdinBytes`, lane L6's statement `Tier1Stdin`)

EP1's root takes one `ByteArray`, standard input. `endToEnd_bytes_of` composes the bridge with
`Tier1Stdin` as a **hypothesis**: once lane L6 proves it for the stdin shell (and P4 grounds the
byte root), the composition is immediate. It relies on this shape of L6's statements
(`IxCCCorrect.Tiers`): `Tier1Stdin claim addrs envBytes exe` is
`∃ r, Admits claim envBytes r ∧ ∀ args …, (exit 0 → ∃ answer, args = [] ∧ EndOfInput σ ∧
stdout σ = claim.abi.render answer ∧ AgreesStdin claim addrs r (stdin σ) answer)` (with the prefix
clause), and `AgreesStdin` gives the target key, the argument term `bytesTerm addrs r.keyAt bs`
and `SameDenotation r.kenv (.app (.const target []) arg) out`. -/

/-- **The reading `Admits` names is the one `ReadsClaim` names**: both decode the same bytes and
run the same reader. -/
theorem reading_eq_of_admits {claim : Claim} {envBytes : ByteArray} {r r' : EnvReading}
    (ha : Admits.{w} claim envBytes r') (hr : ReadsClaim claim envBytes r) : r' = r := by
  obtain ⟨env, hd, -, -, he, -, -⟩ := ha
  obtain ⟨env', hd', -, -, he'⟩ := hr
  rw [hd] at hd'
  injection hd' with henv
  subst henv
  rw [he] at he'
  injection he'

/-- **An answer of a `[Bool.false, Bool.true]` enumeration rendered `#1` reads as `Bool.true`'s
constant.** -/
theorem answer_true_of_render {abi : Abi} {key : Ixon.Address → Option KKey} {answer : Answer}
    {out : KExpr} {aF aT : Ixon.Address}
    (hres : abi.result = .enum [aF, aT])
    (hout : abi.render answer = abi.render (.node 1 []))
    (hans : answerTerm abi key answer = some out) :
    ∃ kT, key aT = some kT ∧ out = .const kT [] := by
  have hrender : ∀ a : Answer, abi.render a =
      match a with
      | .nat n => X86.Exe.Plain.renderPlain (.enum 2) n
      | .node k _ => X86.Exe.Plain.renderPlain (.enum 2) k := by
    intro a
    cases a <;> simp [Abi.render, Abi.resultKind, hres]
  cases answer with
  | nat n => simp [answerTerm, hres] at hans
  | node t fs =>
    cases fs with
    | cons f fs => simp [answerTerm, hres] at hans
    | nil =>
      have hr : X86.Exe.Plain.renderPlain (.enum 2) t =
          X86.Exe.Plain.renderPlain (.enum 2) 1 := by
        have h := hout
        rw [hrender, hrender] at h
        exact h
      simp only [answerTerm, hres] at hans
      match t, hans, hr with
      | 0, _, hr => exact absurd hr (by decide)
      | 1, hans, _ =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_some,
          Option.map_eq_some_iff] at hans
        obtain ⟨kT, hk, rfl⟩ := hans
        exact ⟨kT, hk, rfl⟩
      | _ + 2, hans, _ => simp at hans

/-- **The constants of the `ByteArray` literal are held by `r`**: the key `r` gives each of the
convention's addresses is a key of `r.kenv` (decided on the reading). -/
def BytesHeld (addrs : BytesAddrs) (r : EnvReading) : Prop :=
  ∀ a ∈ [addrs.byteArrayMk, addrs.arrayMk, addrs.listNil, addrs.listCons, addrs.uint8,
    addrs.uint8OfNat], ∀ k, r.keyAt a = some k → HeldIn r.kenv k

/-- The list part of a `ByteArray` literal mentions only its constructors' keys. -/
theorem refsInL_bytesList {K : KKey → Prop} {nil cons ofNat : KKey} {ty : KExpr}
    (hnil : K nil) (hcons : K cons) (hof : K ofNat) (hty : Lit.RefsInL K ty) :
    ∀ bs : List UInt8, Lit.RefsInL K (bs.foldr
      (fun b acc => Ix.Kernel.Expr.mkAppN (.const cons [.zero])
        [ty, .app (.const ofNat []) (litE b.toNat), acc])
      (.app (.const nil [.zero]) ty))
  | [] => by simpa [Lit.RefsInL] using ⟨hnil, hty⟩
  | b :: bs => by
    simp only [List.foldr, Ix.Kernel.Expr.mkAppN, Lit.RefsInL, litE]
    exact ⟨⟨⟨hcons, hty⟩, hof, trivial⟩, refsInL_bytesList hnil hcons hof hty bs⟩

/-- **The argument term mentions only `r`'s keys.** -/
theorem refsInL_bytesTerm {addrs : BytesAddrs} {r : EnvReading} (hb : BytesHeld addrs r)
    {bs : List UInt8} {arg : KExpr} (h : bytesTerm addrs r.keyAt bs = some arg) :
    Lit.RefsInL (HeldIn r.kenv) arg := by
  simp only [bytesTerm, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨mk, hmk, arrayMk, harr, nil, hnil, cons, hcons, u8, hu8, ofNat, hof, rfl⟩ := h
  have held : ∀ a ∈ [addrs.byteArrayMk, addrs.arrayMk, addrs.listNil, addrs.listCons, addrs.uint8,
      addrs.uint8OfNat], ∀ k, r.keyAt a = some k → HeldIn r.kenv k := hb
  have hK := fun a ha k hk => held a ha k hk
  simp only [Ix.Kernel.Expr.mkAppN, Lit.RefsInL]
  exact ⟨hK _ (by simp) _ hmk, ⟨⟨hK _ (by simp) _ harr, hK _ (by simp) _ hu8⟩,
    refsInL_bytesList (hK _ (by simp) _ hnil) (hK _ (by simp) _ hcons) (hK _ (by simp) _ hof)
      (show Lit.RefsInL _ (.const u8 []) from hK _ (by simp) _ hu8) bs⟩⟩

/-- **EP1 bridge, Route D, for the byte root.** `Tier1Stdin` of the shipped core (lane L6's
statement, a hypothesis here), the reading `r` of the committed environment (`ReadsClaim`), a
`[Bool.false, Bool.true]` result, `r` a sub-reading of `rT`, and `rT` storing
`T : ∀ x : A, @Eq.{u} B (f x) t → P` with `f`, `t` the keys `r` gives the target and
`Bool.true`'s address; every `ByteArray` literal of the convention denotes a member of `⟦A⟧`
(P4's export). Then on every run of the core that exits 0 after writing `#1`, the invocation
passed no arguments, the run read standard input to its end, and in every model of `rT.kenv`
the stored proposition `P` holds at the denotation of the literal of the bytes it read. -/
theorem endToEnd_bytes_of {claim : Claim} {addrs : BytesAddrs} {envBytes core : ByteArray}
    {r rT : EnvReading}
    (h1 : Tier1Stdin.{w} claim addrs envBytes core) (hread : ReadsClaim claim envBytes r)
    {aF aT : Ixon.Address} (hres : claim.abi.result = .enum [aF, aT])
    (hsub : SubReading r rT) (hmodelT : HasModel.{w} rT.kenv)
    {fK tK bK : KKey} {u : Level}
    (hfK : r.keyAt claim.target = some fK) (htK : r.keyAt aT = some tK)
    (hheldF : HeldIn r.kenv fK) (hheldT : HeldIn r.kenv tK) (hbytes : BytesHeld addrs r)
    (hrec : VerifierRecords rT.kenv bK tK fK u)
    {cv : ConstantVal .anon} {pf : KExpr} (hT : ConstantInfo.thmInfo cv pf ∈ rT.kenv.consts)
    {A P : KExpr} {m₁ m₂ : BinderMeta}
    (hty : cv.type =
      .forallE A (.forallE (.app (.app (.app (.const eqName [u]) (.const bK []))
        (.app (.const fK []) (.bvar 0))) (.const tK [])) P m₂) m₁)
    (harg : ∀ (V : Type w) [SetTheory V] (N : Model V rT.kenv) (φ : LevelParam → Nat)
      (ρ : BVarIdx → V) (bs : List UInt8) (arg : KExpr), bytesTerm addrs r.keyAt bs = some arg →
        ∃ X TA, Denotes N.cval rT.kenv φ ρ arg X ∧ Denotes N.cval rT.kenv φ ρ A TA ∧
          X ∈ˢ TA) :
    HasModel.{w} rT.kenv ∧
    ∀ args, ArgsOk args → ∀ s₀, LoadedFile core args s₀ → ∀ σ, FileTrace core s₀ σ →
      exitStatus σ = some 0 → stdout σ = claim.abi.render (.node 1 []) →
      args = [] ∧ EndOfInput σ ∧ ∃ arg, bytesTerm addrs r.keyAt (stdin σ) = some arg ∧
        ∀ (V : Type w) [SetTheory V] (N : Model V rT.kenv) (φ : LevelParam → Nat)
          (ρ : BVarIdx → V), ∃ X S z, Denotes N.cval rT.kenv φ ρ arg X ∧
            Denotes N.cval rT.kenv φ (push pt (push X ρ)) P S ∧ z ∈ˢ S := by
  obtain ⟨r', hadm, hall⟩ := h1
  have hr : r' = r := reading_eq_of_admits hadm hread
  subst hr
  refine ⟨hmodelT, fun args hargs s₀ hload σ hσ hexit hout => ?_⟩
  obtain ⟨-, hex⟩ := hall args hargs s₀ hload σ hσ
  obtain ⟨answer, hnil, hend, hstd, target, arg, out, ht, harg', hans, hsame⟩ := hex hexit
  obtain ⟨kT, hk, rfl⟩ := answer_true_of_render hres (hstd.symm.trans hout) hans
  have htarget : target = fK := Option.some.inj (ht.symm.trans hfK)
  have hkT : kT = tK := Option.some.inj (hk.symm.trans htK)
  subst htarget hkT
  refine ⟨hnil, hend, arg, harg', ?_⟩
  intro V _ N φ ρ
  obtain ⟨M, -, htr⟩ := transfers_of_subReading hsub N
  obtain ⟨Y, hY₁, hY₂⟩ := hsame V M φ ρ
  have hY₁' := htr φ ρ _ _ (by
    simp only [Lit.RefsInL]
    exact ⟨hheldF, refsInL_bytesTerm hbytes harg'⟩) hY₁
  have hY₂' := htr φ ρ _ _ (by simpa [Lit.RefsInL] using hheldT) hY₂
  obtain ⟨X, TA, hX, hA, hXA⟩ := harg V N φ ρ _ _ harg'
  obtain ⟨S, z, hS, hz⟩ :=
    holds_of_stored_true N hrec hT hty φ ρ hX hA hXA ⟨Y, hY₁', hY₂'⟩
  exact ⟨X, S, z, hX, hS, hz⟩

/-! ## Decided `ByteArray` argument typing and full composition with `verifySoundStdin` /
`verifySoundStdinA` -/

/-- Decided check for `BytesHeld addrs r`. -/
def bytesHeldB (addrs : BytesAddrs) (r : EnvReading) : Bool :=
  [addrs.byteArrayMk, addrs.arrayMk, addrs.listNil, addrs.listCons, addrs.uint8,
    addrs.uint8OfNat].all fun a =>
    match r.keyAt a with
    | some k => (r.kenv.find? k).isSome
    | none => true

theorem bytesHeld_of_B {addrs : BytesAddrs} {r : EnvReading}
    (h : bytesHeldB addrs r = true) : BytesHeld addrs r := by
  intro a ha k hk
  have h1 := List.all_eq_true.mp h a ha
  simp only [hk] at h1
  exact Closure.heldIn_of_find h1

/-- **`SubReading` transfers `HasModel` downward** (every model of `rT.kenv` restricts to a
model of `r.kenv`). -/
theorem hasModel_of_subReading {r rT : EnvReading} (hsub : SubReading r rT)
    (hmodelT : HasModel.{w} rT.kenv) : HasModel.{w} r.kenv := by
  intro V _
  obtain ⟨N⟩ := hmodelT V
  obtain ⟨M, -, -⟩ := transfers_of_subReading hsub N
  exact ⟨M⟩

/-- The nine kernel keys of the `ByteArray` / `Array` / `List` / `UInt8` type tower in `E_thm`. -/
structure BytesKeys where
  baInd : KKey
  baMk : KKey
  arrInd : KKey
  arrMk : KKey
  listInd : KKey
  listNil : KKey
  listCons : KKey
  u8Ind : KKey
  u8OfNat : KKey
  deriving DecidableEq

/-- Decided check that `addrs` resolves under `key` to the six literal keys of `bk`. -/
def bytesKeysMatchB (addrs : BytesAddrs) (key : Ixon.Address → Option KKey) (bk : BytesKeys) :
    Bool :=
  decide (key addrs.byteArrayMk = some bk.baMk) &&
  decide (key addrs.arrayMk = some bk.arrMk) &&
  decide (key addrs.listNil = some bk.listNil) &&
  decide (key addrs.listCons = some bk.listCons) &&
  decide (key addrs.uint8 = some bk.u8Ind) &&
  decide (key addrs.uint8OfNat = some bk.u8OfNat)

/-- Decided check that `env` stores `NatBasis` and the exact Lean types for `UInt8`, `UInt8.ofNat`,
`List`, `List.nil`, `List.cons`, `Array`, `Array.mk`, `ByteArray`, and `ByteArray.mk`. -/
def bytesKeysStoredB (env : KEnv) (bk : BytesKeys) : Bool :=
  IxCC.Grounding.natBasisB env &&
  (match env.find? bk.u8Ind with
   | some ci => ci.toConstantVal.levelParams == [] &&
       decide (ci.toConstantVal.type = .sort (.succ .zero))
   | none => false) &&
  (match env.find? bk.u8OfNat with
   | some ci =>
     match ci.toConstantVal.type with
     | .forallE d b _ =>
       ci.toConstantVal.levelParams == [] &&
       decide (d = IxCC.Grounding.natK) && decide (b = .const bk.u8Ind [])
     | _ => false
   | none => false) &&
  (match env.find? bk.listInd with
   | some ci =>
     match ci.toConstantVal.levelParams, ci.toConstantVal.type with
     | [u], .forallE d b _ =>
       decide (d = .sort (.succ (.param u))) && decide (b = .sort (.succ (.param u)))
     | _, _ => false
   | none => false) &&
  (match env.find? bk.listNil with
   | some ci =>
     match ci.toConstantVal.levelParams, ci.toConstantVal.type with
     | [u], .forallE d b _ =>
       decide (d = .sort (.succ (.param u))) &&
       decide (b = .app (.const bk.listInd [.param u]) (.bvar 0))
     | _, _ => false
   | none => false) &&
  (match env.find? bk.listCons with
   | some ci =>
     match ci.toConstantVal.levelParams, ci.toConstantVal.type with
     | [u], .forallE d1 (.forallE d2 (.forallE d3 b _) _) _ =>
       decide (d1 = .sort (.succ (.param u))) &&
       decide (d2 = .bvar 0) &&
       decide (d3 = .app (.const bk.listInd [.param u]) (.bvar 1)) &&
       decide (b = .app (.const bk.listInd [.param u]) (.bvar 2))
     | _, _ => false
   | none => false) &&
  (match env.find? bk.arrInd with
   | some ci =>
     match ci.toConstantVal.levelParams, ci.toConstantVal.type with
     | [u], .forallE d b _ =>
       decide (d = .sort (.succ (.param u))) && decide (b = .sort (.succ (.param u)))
     | _, _ => false
   | none => false) &&
  (match env.find? bk.arrMk with
   | some ci =>
     match ci.toConstantVal.levelParams, ci.toConstantVal.type with
     | [u], .forallE d1 (.forallE d2 b _) _ =>
       decide (d1 = .sort (.succ (.param u))) &&
       decide (d2 = .app (.const bk.listInd [.param u]) (.bvar 0)) &&
       decide (b = .app (.const bk.arrInd [.param u]) (.bvar 1))
     | _, _ => false
   | none => false) &&
  (match env.find? bk.baInd with
   | some ci => ci.toConstantVal.levelParams == [] &&
       decide (ci.toConstantVal.type = .sort (.succ .zero))
   | none => false) &&
  (match env.find? bk.baMk with
   | some ci =>
     match ci.toConstantVal.type with
     | .forallE d b _ =>
       ci.toConstantVal.levelParams == [] &&
       decide (d = .app (.const bk.arrInd [.zero]) (.const bk.u8Ind [])) &&
       decide (b = .const bk.baInd [])
     | _ => false
   | none => false)

private theorem den_const_param1_zero' {V : Type w} [SetTheory V] {env : KEnv}
    (N : Model V env) {ρ : BVarIdx → V} {n : KKey} {ci : ConstantInfo .anon}
    {p q : LevelParam}
    (hf : env.find? n = some ci) (hl : ci.toConstantVal.levelParams = [p]) :
    Denotes N.cval env (fun _ => 0) ρ (.const n [.param q]) (N.cval n (fun _ => 0)) := by
  have hc := Denotes.const (cval := N.cval) (env := env) (φ := fun _ => 0) (ρ := ρ)
    (us := [.param q]) hf (by rw [hl]; rfl)
  have heq : N.cval n (Level.substFn (fun _ => 0) ci.toConstantVal.levelParams [.param q]) =
      N.cval n (fun _ => 0) :=
    N.cval_params n ci hf _ _ fun r hr => by
      rw [hl, List.mem_singleton] at hr; subst hr
      rw [hl]; simp [Level.substFn, Level.eval]
  rwa [heq] at hc

/-- **Every `ByteArray` literal denotes a member of `⟦ByteArray⟧`** in every model of an
environment passing `bytesKeysStoredB` (discharging `endToEnd_bytes_of`'s `harg` premise). -/
theorem bytesArg_of_stored {addrs : BytesAddrs} {r rT : EnvReading} {bk : BytesKeys}
    (hst : bytesKeysStoredB rT.kenv bk = true)
    (hmatch : bytesKeysMatchB addrs r.keyAt bk = true) :
    ∀ (V : Type w) [SetTheory V] (N : Model V rT.kenv) (φ : LevelParam → Nat)
      (ρ : BVarIdx → V) (bs : List UInt8) (arg : KExpr),
      bytesTerm addrs r.keyAt bs = some arg →
        ∃ X TA, Denotes N.cval rT.kenv φ ρ arg X ∧
          Denotes N.cval rT.kenv φ ρ (.const bk.baInd []) TA ∧ X ∈ˢ TA := by
  simp only [bytesKeysMatchB, Bool.and_eq_true, decide_eq_true_eq] at hmatch
  obtain ⟨⟨⟨⟨⟨hmBaMk, hmArrMk⟩, hmNil⟩, hmCons⟩, hmU8⟩, hmOfNat⟩ := hmatch
  simp only [bytesKeysStoredB, Bool.and_eq_true] at hst
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hNatB, hU8⟩, hOfN⟩, hListI⟩, hNil⟩, hCons⟩, hArrI⟩, hArrM⟩, hBaI⟩, hBaM⟩ := hst
  have hNat := IxCC.Grounding.natBasis_of hNatB
  -- Unpack each stored constant record from `bytesKeysStoredB`.
  cases hfU8 : rT.kenv.find? bk.u8Ind with
  | none => simp [hfU8] at hU8
  | some ciU8 =>
    simp only [hfU8, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hU8
    obtain ⟨hlU8, htyU8⟩ := hU8
    cases hfOfN : rT.kenv.find? bk.u8OfNat with
    | none => simp [hfOfN] at hOfN
    | some ciOfN =>
      simp only [hfOfN] at hOfN
      cases htyOfN : ciOfN.toConstantVal.type with
      | forallE dO bO mO =>
        simp only [htyOfN, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hOfN
        obtain ⟨⟨hlOfN, rfl⟩, rfl⟩ := hOfN
        cases hfLI : rT.kenv.find? bk.listInd with
        | none => simp [hfLI] at hListI
        | some ciLI =>
          simp only [hfLI] at hListI
          cases hlLI : ciLI.toConstantVal.levelParams with
          | nil => simp [hlLI] at hListI
          | cons uLI tLI =>
            cases tLI with
            | cons _ _ => simp [hlLI] at hListI
            | nil =>
              cases htyLI : ciLI.toConstantVal.type with
              | forallE dLI bLI mLI =>
                simp only [hlLI, htyLI, Bool.and_eq_true, decide_eq_true_eq] at hListI
                obtain ⟨rfl, rfl⟩ := hListI
                cases hfNil : rT.kenv.find? bk.listNil with
                | none => simp [hfNil] at hNil
                | some ciNil =>
                  simp only [hfNil] at hNil
                  cases hlNil : ciNil.toConstantVal.levelParams with
                  | nil => simp [hlNil] at hNil
                  | cons uN tN =>
                    cases tN with
                    | cons _ _ => simp [hlNil] at hNil
                    | nil =>
                      cases htyNil : ciNil.toConstantVal.type with
                      | forallE dN bN mN =>
                        simp only [hlNil, htyNil, Bool.and_eq_true, decide_eq_true_eq] at hNil
                        obtain ⟨rfl, rfl⟩ := hNil
                        cases hfCons : rT.kenv.find? bk.listCons with
                        | none => simp [hfCons] at hCons
                        | some ciCons =>
                          simp only [hfCons] at hCons
                          cases hlCons : ciCons.toConstantVal.levelParams with
                          | nil => simp [hlCons] at hCons
                          | cons uC tC =>
                            cases tC with
                            | cons _ _ => simp [hlCons] at hCons
                            | nil =>
                              cases htyCons : ciCons.toConstantVal.type with
                              | forallE dC1 bodyC1 mC1 =>
                                cases bodyC1 with
                                | forallE dC2 bodyC2 mC2 =>
                                  cases bodyC2 with
                                  | forallE dC3 bC mC3 =>
                                    simp only [hlCons, htyCons, Bool.and_eq_true, decide_eq_true_eq] at hCons
                                    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := hCons
                                    cases hfAI : rT.kenv.find? bk.arrInd with
                                    | none => simp [hfAI] at hArrI
                                    | some ciAI =>
                                      simp only [hfAI] at hArrI
                                      cases hlAI : ciAI.toConstantVal.levelParams with
                                      | nil => simp [hlAI] at hArrI
                                      | cons uAI tAI =>
                                        cases tAI with
                                        | cons _ _ => simp [hlAI] at hArrI
                                        | nil =>
                                          cases htyAI : ciAI.toConstantVal.type with
                                          | forallE dAI bAI mAI =>
                                            simp only [hlAI, htyAI, Bool.and_eq_true, decide_eq_true_eq] at hArrI
                                            obtain ⟨rfl, rfl⟩ := hArrI
                                            cases hfAM : rT.kenv.find? bk.arrMk with
                                            | none => simp [hfAM] at hArrM
                                            | some ciAM =>
                                              simp only [hfAM] at hArrM
                                              cases hlAM : ciAM.toConstantVal.levelParams with
                                              | nil => simp [hlAM] at hArrM
                                              | cons uAM tAM =>
                                                cases tAM with
                                                | cons _ _ => simp [hlAM] at hArrM
                                                | nil =>
                                                  cases htyAM : ciAM.toConstantVal.type with
                                                  | forallE dAM1 bodyAM mAM1 =>
                                                    cases bodyAM with
                                                    | forallE dAM2 bAM mAM2 =>
                                                      simp only [hlAM, htyAM, Bool.and_eq_true, decide_eq_true_eq] at hArrM
                                                      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hArrM
                                                      cases hfBaI : rT.kenv.find? bk.baInd with
                                                      | none => simp [hfBaI] at hBaI
                                                      | some ciBaI =>
                                                        simp only [hfBaI, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hBaI
                                                        obtain ⟨hlBaI, htyBaI⟩ := hBaI
                                                        cases hfBaM : rT.kenv.find? bk.baMk with
                                                        | none => simp [hfBaM] at hBaM
                                                        | some ciBaM =>
                                                          simp only [hfBaM] at hBaM
                                                          cases htyBaM : ciBaM.toConstantVal.type with
                                                          | forallE dBM bBM mBM =>
                                                            simp only [htyBaM, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hBaM
                                                            obtain ⟨⟨hlBaM, rfl⟩, rfl⟩ := hBaM
                                                            -- Now prove denotation + membership in every model `N`.
                                                            intro V _ N φ ρ bs arg hbt
                                                            simp only [bytesTerm, Option.bind_eq_bind, hmBaMk, hmArrMk, hmNil, hmCons, hmU8, hmOfNat,
                                                              Option.bind_some, Option.pure_def, Option.some.injEq] at hbt
                                                            subst hbt
                                                            have hF := IxCC.Grounding.natFacts N hNat φ
                                                            let U8 : V := N.cval bk.u8Ind φ
                                                            have hDenU8 : Denotes N.cval rT.kenv φ ρ (.const bk.u8Ind []) U8 :=
                                                              (IxCC.Grounding.den_const0 hfU8 hlU8).mpr rfl
                                                            have hU8U : U8 ∈ˢ (univ 1 : V) := by
                                                              obtain ⟨T, hT, hm⟩ := IxCC.Grounding.mem_key N hfU8 φ (fun _ => empty)
                                                              rw [htyU8] at hT
                                                              have hTe := IxCC.Grounding.den_sort.mp hT
                                                              simpa [Level.eval, U8] using hTe ▸ hm
                                                            have hByte : ∀ b : UInt8,
                                                                ∃ Xb, Denotes N.cval rT.kenv φ ρ
                                                                  (.app (.const bk.u8OfNat []) (litE b.toNat)) Xb ∧ Xb ∈ˢ U8 := by
                                                              intro b
                                                              obtain ⟨Tpi, hTpi, hm⟩ := IxCC.Grounding.mem_key N hfOfN φ (fun _ => empty)
                                                              rw [htyOfN] at hTpi
                                                              obtain ⟨B, hB, hmem⟩ := IxCC.Grounding.app_mem_den_pi hTpi
                                                                ((hF.natD _ _).mpr rfl) hm (IxCC.Grounding.lit_mem N hF b.toNat)
                                                              have hBU8 : B = U8 := (IxCC.Grounding.den_const0 hfU8 hlU8).mp hB
                                                              rw [hBU8] at hmem
                                                              exact ⟨app (N.cval bk.u8OfNat φ) (IxCC.Grounding.litSet N φ b.toNat),
                                                                .app ((IxCC.Grounding.den_const0 hfOfN hlOfN).mpr rfl)
                                                                  ((IxCC.Grounding.lit_den N hF ρ b.toNat _).mpr rfl), hmem⟩
                                                            have hList : ∀ l : List UInt8,
                                                                ∃ XL, Denotes N.cval rT.kenv φ ρ
                                                                  (l.foldr (fun b acc => Expr.mkAppN (.const bk.listCons [.zero])
                                                                    [.const bk.u8Ind [], .app (.const bk.u8OfNat []) (litE b.toNat), acc])
                                                                    (.app (.const bk.listNil [.zero]) (.const bk.u8Ind []))) XL ∧
                                                                  XL ∈ˢ app (N.cval bk.listInd (fun _ => 0)) U8 := by
                                                              intro l
                                                              induction l with
                                                              | nil =>
                                                                obtain ⟨Tpi, hTpi, hm⟩ := IxCC.Grounding.mem_key N hfNil (fun _ => 0) (fun _ => empty)
                                                                rw [htyNil] at hTpi
                                                                have hU : Denotes N.cval rT.kenv (fun _ => 0) (fun _ => empty)
                                                                    (.sort (.succ (.param uN))) (univ 1) := by
                                                                  rw [IxCC.Grounding.den_sort]; simp [Level.eval]
                                                                obtain ⟨B, hB, hmem⟩ := IxCC.Grounding.app_mem_den_pi hTpi hU hm hU8U
                                                                have hB' : Denotes N.cval rT.kenv (fun _ => 0)
                                                                    (push U8 (fun _ => empty))
                                                                    (.app (.const bk.listInd [.param uN]) (.bvar 0))
                                                                    (app (N.cval bk.listInd (fun _ => 0)) U8) :=
                                                                  .app (den_const_param1_zero' N hfLI hlLI) .bvar
                                                                rw [Denotes_functional hB hB'] at hmem
                                                                exact ⟨app (N.cval bk.listNil (fun _ => 0)) U8,
                                                                  .app ((IxCC.Grounding.den_const_zero1 N.cval_params hfNil hlNil).mpr rfl) hDenU8,
                                                                  hmem⟩
                                                              | cons b bs ih =>
                                                                obtain ⟨Xb, hXb, hmB⟩ := hByte b
                                                                obtain ⟨Xt, hXt, hmT⟩ := ih
                                                                obtain ⟨Tpi, hTpi, hm⟩ := IxCC.Grounding.mem_key N hfCons (fun _ => 0) (fun _ => empty)
                                                                rw [htyCons] at hTpi
                                                                have hU : Denotes N.cval rT.kenv (fun _ => 0) (fun _ => empty)
                                                                    (.sort (.succ (.param uC))) (univ 1) := by
                                                                  rw [IxCC.Grounding.den_sort]; simp [Level.eval]
                                                                have hLT : ∀ (i : Nat) (ρ' : BVarIdx → V), ρ' i = U8 →
                                                                    Denotes N.cval rT.kenv (fun _ => 0) ρ'
                                                                      (.app (.const bk.listInd [.param uC]) (.bvar i))
                                                                      (app (N.cval bk.listInd (fun _ => 0)) U8) := fun i ρ' hi =>
                                                                  .app (den_const_param1_zero' N hfLI hlLI) (IxCC.Grounding.den_bvar.mpr hi.symm)
                                                                obtain ⟨B1, hB1, hm1⟩ := IxCC.Grounding.app_mem_den_pi hTpi hU hm hU8U
                                                                obtain ⟨B2, hB2, hm2⟩ := IxCC.Grounding.app_mem_den_pi hB1 .bvar hm1 hmB
                                                                obtain ⟨B3, hB3, hm3⟩ := IxCC.Grounding.app_mem_den_pi hB2 (hLT 1 _ rfl) hm2 hmT
                                                                rw [Denotes_functional hB3 (hLT 2 _ rfl)] at hm3
                                                                exact ⟨app (app (app (N.cval bk.listCons (fun _ => 0)) U8) Xb) Xt,
                                                                  .app (.app (.app ((IxCC.Grounding.den_const_zero1 N.cval_params hfCons hlCons).mpr rfl)
                                                                    hDenU8) hXb) hXt, hm3⟩
                                                            obtain ⟨XL, hXL, hmL⟩ := hList bs
                                                            -- `Array.mk.{0} UInt8 XL ∈ Array.{0} UInt8`
                                                            obtain ⟨TpiA, hTpiA, hmAM⟩ := IxCC.Grounding.mem_key N hfAM (fun _ => 0) (fun _ => empty)
                                                            rw [htyAM] at hTpiA
                                                            have hUA : Denotes N.cval rT.kenv (fun _ => 0) (fun _ => empty)
                                                                (.sort (.succ (.param uAM))) (univ 1) := by
                                                              rw [IxCC.Grounding.den_sort]; simp [Level.eval]
                                                            have hLTA : Denotes N.cval rT.kenv (fun _ => 0)
                                                                (push U8 (fun _ => empty))
                                                                (.app (.const bk.listInd [.param uAM]) (.bvar 0))
                                                                (app (N.cval bk.listInd (fun _ => 0)) U8) :=
                                                              .app (den_const_param1_zero' N hfLI hlLI) .bvar
                                                            obtain ⟨BA1, hBA1, hmA1⟩ := IxCC.Grounding.app_mem_den_pi hTpiA hUA hmAM hU8U
                                                            obtain ⟨BA2, hBA2, hmA2⟩ := IxCC.Grounding.app_mem_den_pi hBA1 hLTA hmA1 hmL
                                                            have hATA : Denotes N.cval rT.kenv (fun _ => 0)
                                                                (push XL (push U8 (fun _ => empty)))
                                                                (.app (.const bk.arrInd [.param uAM]) (.bvar 1))
                                                                (app (N.cval bk.arrInd (fun _ => 0)) U8) :=
                                                              .app (den_const_param1_zero' N hfAI hlAI) (IxCC.Grounding.den_bvar.mpr rfl)
                                                            rw [Denotes_functional hBA2 hATA] at hmA2
                                                            let XArr : V := app (app (N.cval bk.arrMk (fun _ => 0)) U8) XL
                                                            have hDenArr : Denotes N.cval rT.kenv φ ρ
                                                                (Expr.mkAppN (.const bk.arrMk [.zero]) [.const bk.u8Ind [],
                                                                  bs.foldr (fun b acc => Expr.mkAppN (.const bk.listCons [.zero])
                                                                    [.const bk.u8Ind [], .app (.const bk.u8OfNat []) (litE b.toNat), acc])
                                                                    (.app (.const bk.listNil [.zero]) (.const bk.u8Ind []))]) XArr :=
                                                              .app (.app ((IxCC.Grounding.den_const_zero1 N.cval_params hfAM hlAM).mpr rfl) hDenU8) hXL
                                                            -- `ByteArray.mk XArr ∈ ByteArray`
                                                            obtain ⟨TpiB, hTpiB, hmBM⟩ := IxCC.Grounding.mem_key N hfBaM φ (fun _ => empty)
                                                            rw [htyBaM] at hTpiB
                                                            have hArrTy : Denotes N.cval rT.kenv φ (fun _ => empty)
                                                                (.app (.const bk.arrInd [.zero]) (.const bk.u8Ind []))
                                                                (app (N.cval bk.arrInd (fun _ => 0)) U8) :=
                                                              .app ((IxCC.Grounding.den_const_zero1 N.cval_params hfAI hlAI).mpr rfl)
                                                                ((IxCC.Grounding.den_const0 hfU8 hlU8).mpr rfl)
                                                            obtain ⟨BB, hBB, hmB⟩ := IxCC.Grounding.app_mem_den_pi hTpiB hArrTy hmBM hmA2
                                                            have hBB' : BB = N.cval bk.baInd φ :=
                                                              (IxCC.Grounding.den_const0 hfBaI hlBaI).mp hBB
                                                            rw [hBB'] at hmB
                                                            exact ⟨app (N.cval bk.baMk φ) XArr, N.cval bk.baInd φ,
                                                              .app ((IxCC.Grounding.den_const0 hfBaM hlBaM).mpr rfl) hDenArr,
                                                              (IxCC.Grounding.den_const0 hfBaI hlBaI).mpr rfl, hmB⟩
                                                          | _ => simp [htyBaM] at hBaM
                                                    | _ => simp [hlAM, htyAM] at hArrM
                                                  | _ => simp [hlAM, htyAM] at hArrM
                                          | _ => simp [hlAI, htyAI] at hArrI
                                  | _ => simp [hlCons, htyCons] at hCons
                                | _ => simp [hlCons, htyCons] at hCons
                              | _ => simp [hlCons, htyCons] at hCons
                      | _ => simp [hlNil, htyNil] at hNil
              | _ => simp [hlLI, htyLI] at hListI
      | _ => simp [htyOfN] at hOfN

/-- **EP1 bridge, Route D, connected to `verifySoundStdin`** (zero-RC/immortal non-array non-opt):
composes `verifySoundStdin_sound` with `endToEnd_bytes_of` and `bytesArg_of_stored`. -/
theorem endToEnd_bytes_of_verifySoundStdin {claim : Claim} {addrs : BytesAddrs}
    {envBytes core : ByteArray} {r rT : EnvReading}
    {cfg : Recheck.Config} {Pg : Src.Program} {cert : Recheck.Cert}
    {sc : SrcShape.Cert} {sch : IxCC.Grounding.ExtSchema} {dBa dArr dList : Nat}
    {κ : Src.NatMap KKey} {Sl : List Src.CId} {Inst : List (Src.CId × Src.Levels)}
    {m : QualityMetrics}
    (hconv : claim.abi.convention = .stdinBytes addrs)
    (hverify : verifySoundStdin claim r core cfg Pg cert sc sch dBa dArr dList κ Sl Inst = some m)
    (hread : ReadsClaim claim envBytes r)
    {aF aT : Ixon.Address} (hres : claim.abi.result = .enum [aF, aT])
    (hsub : SubReading r rT) (hmodelT : HasModel.{w} rT.kenv)
    {fK tK bK : KKey} {u : Level}
    (hfK : r.keyAt claim.target = some fK) (htK : r.keyAt aT = some tK)
    (hheldF : HeldIn r.kenv fK) (hheldT : HeldIn r.kenv tK) (hbytes : BytesHeld addrs r)
    {bk : BytesKeys} (hbkSt : bytesKeysStoredB rT.kenv bk = true)
    (hbkM : bytesKeysMatchB addrs r.keyAt bk = true)
    (hrec : VerifierRecords rT.kenv bK tK fK u)
    {cv : ConstantVal .anon} {pf : KExpr} (hT : ConstantInfo.thmInfo cv pf ∈ rT.kenv.consts)
    {P : KExpr} {m₁ m₂ : BinderMeta}
    (hty : cv.type =
      .forallE (.const bk.baInd []) (.forallE (.app (.app (.app (.const eqName [u]) (.const bK []))
        (.app (.const fK []) (.bvar 0))) (.const tK [])) P m₂) m₁) :
    HasModel.{w} rT.kenv ∧
    ∀ args, ArgsOk args → ∀ s₀, LoadedFile core args s₀ → ∀ σ, FileTrace core s₀ σ →
      exitStatus σ = some 0 → stdout σ = claim.abi.render (.node 1 []) →
      args = [] ∧ EndOfInput σ ∧ ∃ arg, bytesTerm addrs r.keyAt (stdin σ) = some arg ∧
        ∀ (V : Type w) [SetTheory V] (N : Model V rT.kenv) (φ : LevelParam → Nat)
          (ρ : BVarIdx → V), ∃ X S z, Denotes N.cval rT.kenv φ ρ arg X ∧
            Denotes N.cval rT.kenv φ (push pt (push X ρ)) P S ∧ z ∈ˢ S :=
  let hmodelR := hasModel_of_subReading.{w} hsub hmodelT
  let h1 := (verifySoundStdin_sound.{w} hconv hverify hread hmodelR).2.1
  endToEnd_bytes_of.{w} h1 hread hres hsub hmodelT hfK htK hheldF hheldT hbytes hrec hT hty
    (bytesArg_of_stored.{w} hbkSt hbkM)

/-- **EP1 bridge, Route D, connected to `verifySoundStdinA`** (Route M `LetTyped` + F6a `Array` +
all four `ZeroOrRcRawCert` paths: zero-RC/immortal, plain-RC, `--opt`, plain-RC `--opt`):
composes `verifySoundStdinA_sound` with `endToEnd_bytes_of` and `bytesArg_of_stored`. -/
theorem endToEnd_bytes_of_verifySoundStdinA {claim : Claim} {addrs : BytesAddrs}
    {envBytes core : ByteArray} {r rT : EnvReading}
    {cfg : Recheck.Config} {Pg : Src.Program} {cert : ZeroOrRcRawCert}
    {sc : SrcShape.Cert} {sch : IxCC.Grounding.ExtSchema} {dBa : Nat}
    {κ : Src.NatMap KKey} {Sl : List Src.CId} {Inst : List (Src.CId × Src.Levels)}
    {m : QualityMetrics}
    (hconv : claim.abi.convention = .stdinBytes addrs)
    (hverify : verifySoundStdinA claim r core cfg Pg cert sc sch dBa κ Sl Inst = some m)
    (hread : ReadsClaim claim envBytes r)
    {aF aT : Ixon.Address} (hres : claim.abi.result = .enum [aF, aT])
    (hsub : SubReading r rT) (hmodelT : HasModel.{w} rT.kenv)
    {fK tK bK : KKey} {u : Level}
    (hfK : r.keyAt claim.target = some fK) (htK : r.keyAt aT = some tK)
    (hheldF : HeldIn r.kenv fK) (hheldT : HeldIn r.kenv tK) (hbytes : BytesHeld addrs r)
    {bk : BytesKeys} (hbkSt : bytesKeysStoredB rT.kenv bk = true)
    (hbkM : bytesKeysMatchB addrs r.keyAt bk = true)
    (hrec : VerifierRecords rT.kenv bK tK fK u)
    {cv : ConstantVal .anon} {pf : KExpr} (hT : ConstantInfo.thmInfo cv pf ∈ rT.kenv.consts)
    {P : KExpr} {m₁ m₂ : BinderMeta}
    (hty : cv.type =
      .forallE (.const bk.baInd []) (.forallE (.app (.app (.app (.const eqName [u]) (.const bK []))
        (.app (.const fK []) (.bvar 0))) (.const tK [])) P m₂) m₁) :
    HasModel.{w} rT.kenv ∧
    ∀ args, ArgsOk args → ∀ s₀, LoadedFile core args s₀ → ∀ σ, FileTrace core s₀ σ →
      exitStatus σ = some 0 → stdout σ = claim.abi.render (.node 1 []) →
      args = [] ∧ EndOfInput σ ∧ ∃ arg, bytesTerm addrs r.keyAt (stdin σ) = some arg ∧
        ∀ (V : Type w) [SetTheory V] (N : Model V rT.kenv) (φ : LevelParam → Nat)
          (ρ : BVarIdx → V), ∃ X S z, Denotes N.cval rT.kenv φ ρ arg X ∧
            Denotes N.cval rT.kenv φ (push pt (push X ρ)) P S ∧ z ∈ˢ S :=
  let hmodelR := hasModel_of_subReading.{w} hsub hmodelT
  let h1 := (verifySoundStdinA_sound.{w} hconv hverify hread hmodelR).2.1
  endToEnd_bytes_of.{w} h1 hread hres hsub hmodelT hfK htK hheldF hheldT hbytes hrec hT hty
    (bytesArg_of_stored.{w} hbkSt hbkM)

/-- **`endToEnd_bytes_of_verifySoundStdinA` on purely decided premises**: every premise is a
computable equation (`verifySoundStdinA`, IxCK's acceptance of `E_thm`, `subReadingB`,
`bytesHeldB`, `bytesKeysStoredB`, `bytesKeysMatchB`, `verifierRecordsB`, keys, and the stored
theorem `T : ∀ x : ByteArray, @Eq.{u} Bool (f x) Bool.true → P`), without requiring `ReadsClaim`
or `envBytes` (using `verifySoundStdinA_tier1Core` directly, matching `endToEnd_nat_of_decided`). -/
theorem endToEnd_bytes_of_decided {claim : Claim} {addrs : BytesAddrs} {r : EnvReading}
    {core : ByteArray}
    {cfg : Recheck.Config} {Pg : Src.Program} {cert : ZeroOrRcRawCert}
    {sc : SrcShape.Cert} {sch : IxCC.Grounding.ExtSchema} {dBa : Nat}
    {κ : Src.NatMap KKey} {Sl : List Src.CId} {Inst : List (Src.CId × Src.Levels)}
    {m : QualityMetrics}
    (hconv : claim.abi.convention = .stdinBytes addrs)
    (hverify : verifySoundStdinA claim r core cfg Pg cert sc sch dBa κ Sl Inst = some m)
    {aF aT : Ixon.Address} (hres : claim.abi.result = .enum [aF, aT])
    {envT : IxCC.Ixon.V3.Env} {limits : Ix.Kernel.Admission.Limits}
    {accT : Src.KernelFront.Accepted}
    (hacc : Src.KernelFront.accept envT limits = .ok accT)
    (hsubB : subReadingB r (EnvReading.ofAccepted accT) = true)
    {fK tK bK : KKey} {u : Level}
    (hfK : r.keyAt claim.target = some fK) (htK : r.keyAt aT = some tK)
    (hheldF : (r.kenv.find? fK).isSome = true) (hheldT : (r.kenv.find? tK).isSome = true)
    (hbytesB : bytesHeldB addrs r = true)
    {bk : BytesKeys} (hbkSt : bytesKeysStoredB accT.env bk = true)
    (hbkM : bytesKeysMatchB addrs r.keyAt bk = true)
    (hrecB : verifierRecordsB accT.env bK tK fK u = true)
    {specK : KKey} {cv : ConstantVal .anon} {pf : KExpr}
    (hT : accT.env.find? specK = some (.thmInfo cv pf))
    {P : KExpr} {m₁ m₂ : BinderMeta}
    (hty : cv.type =
      .forallE (.const bk.baInd []) (.forallE (.app (.app (.app (.const eqName [u]) (.const bK []))
        (.app (.const fK []) (.bvar 0))) (.const tK [])) P m₂) m₁) :
    HasModel.{w} accT.env ∧
    ∀ args, ArgsOk args → ∀ s₀, LoadedFile core args s₀ → ∀ σ, FileTrace core s₀ σ →
      exitStatus σ = some 0 → stdout σ = claim.abi.render (.node 1 []) →
      args = [] ∧ EndOfInput σ ∧ ∃ arg, bytesTerm addrs r.keyAt (stdin σ) = some arg ∧
        ∀ (V : Type w) [SetTheory V] (N : Model V accT.env) (φ : LevelParam → Nat)
          (ρ : BVarIdx → V), ∃ X S z, Denotes N.cval accT.env φ ρ arg X ∧
            Denotes N.cval accT.env φ (push pt (push X ρ)) P S ∧ z ∈ˢ S := by
  have _ := hacc
  have hsub := subReading_of_B hsubB
  have hmodelT := accepted_hasModel.{w} accT
  have hbytes := bytesHeld_of_B hbytesB
  have hrec := verifierRecords_of_B hrecB
  have hTmem := List.mem_of_find?_eq_some hT
  have harg := bytesArg_of_stored.{w} (rT := EnvReading.ofAccepted accT) hbkSt hbkM
  obtain ⟨-, -, hall, -⟩ := verifySoundStdinA_tier1Core.{w} hconv hverify
  refine ⟨hmodelT, fun args hargs s₀ hload σ hσ hexit hout => ?_⟩
  obtain ⟨-, hex⟩ := hall args hargs s₀ hload σ hσ
  obtain ⟨answer, hnil, hend, hstd, target, arg, out, ht, harg', hans, hsame⟩ := hex hexit
  obtain ⟨kT, hk, rfl⟩ := answer_true_of_render hres (hstd.symm.trans hout) hans
  have htarget : target = fK := Option.some.inj (ht.symm.trans hfK)
  have hkT : kT = tK := Option.some.inj (hk.symm.trans htK)
  subst htarget hkT
  refine ⟨hnil, hend, arg, harg', ?_⟩
  intro V _ N φ ρ
  obtain ⟨M, -, htr⟩ := transfers_of_subReading hsub N
  obtain ⟨Y, hY₁, hY₂⟩ := hsame V M φ ρ
  have hY₁' := htr φ ρ _ _ (by
    simp only [Lit.RefsInL]
    exact ⟨Closure.heldIn_of_find hheldF, refsInL_bytesTerm hbytes harg'⟩) hY₁
  have hY₂' := htr φ ρ _ _ (by simpa [Lit.RefsInL] using Closure.heldIn_of_find hheldT) hY₂
  obtain ⟨X, TA, hX, hA, hXA⟩ := harg V N φ ρ _ _ harg'
  obtain ⟨S, z, hS, hz⟩ :=
    holds_of_stored_true N hrec hTmem hty φ ρ hX hA hXA ⟨Y, hY₁', hY₂'⟩
  exact ⟨X, S, z, hX, hS, hz⟩

end IxCC.Correct.Ep1Bridge

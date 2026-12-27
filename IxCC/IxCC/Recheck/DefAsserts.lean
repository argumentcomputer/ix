import IxCC.Recheck.DefAssertsCore
import IxCC.Recheck.Proof.UnboxedCheck

/-!
# `@[in_place]` and `@[unboxed]` Soundness Proofs for `DefAsserts` (`IxCC.Recheck.DefAsserts`)

Extends `IxCC.Recheck.DefAssertsCore` with the proof-module-dependent soundness theorems
(`checkFunAsserts_inPlace_sound`, `checkFunAsserts_unboxed_sound`,
`checkInlineRoundCallees_no_written_inline`, `checkPreAnfLoop_written_survives`) so
production binaries do not import `IxCC.Recheck.Proof.UnboxedCheck` or
`IxCC.Own.Plain.Proof.InPlace`.
-/

set_option autoImplicit false

namespace IxCC.Recheck.DefAsserts

open IxCC.Src (CId NatMap NatSet)

/-- **Soundness of `checkFunAsserts` on `@[in_place]`**: the assertion is accepted only on the
plain-RC route, on the raw program `R` the gates read (`rawForCheck_some`), with the plain-RC
ownership witness `rcOwn`; and there the conclusion of `Own.Plain.InPlace.checkInPlace_sound`
holds for `ip = R.ownCtx rcOwn`: every function the raw call graph reaches from `f` is a source
function or a runtime procedure `@[in_place]` admits, every reachable source function carries
`@[in_place]`, and the Own-level in-place check holds. A structural statement about the
checker's conjuncts, not an execution-level one. -/
theorem checkFunAsserts_inPlace_sound {ctx : CheckCtx} {f : Lir.FunId}
    {a : _root_.Ixon.DefAsserts} {witness? : Option StackWitness}
    {noRcFuns inPlaceFuns : Src.NatSet} {raw? : Option RawProg}
    (h : checkFunAsserts ctx f a witness? noRcFuns inPlaceFuns raw? = .ok ())
    (ha : a.inPlace = true) :
    ∃ (R : RawProg) (rcOwn : RcOwnCtx) (ip : Own.Plain.InPlace.InPlaceOwnCtx),
      raw? = some R ∧ ctx.rcOwn = some rcOwn ∧ ip = R.ownCtx rcOwn ∧
      (∀ g, Own.Plain.InPlace.LirReach R.program f g → g < ip.layout.sourceCount ∨
        g ∈ Cfg.Rc.RawGate.allow ip.layout ip.ll .inPlace) ∧
      (∀ g, Own.Plain.InPlace.LirReach R.program f g → g < ctx.cfg.size →
        inPlaceFuns.contains g = true) ∧
      (let (duns, jUniqsMap, jDunsMap) :=
        Own.Plain.inferDeepAuto ip.fir ip.own.bodies ip.own.borrows ip.own.uniqs
       Own.Plain.checkDeepOwnedHonoured ip.fir ip.own.bodies
         ip.own.borrows ip.own.uniqs duns jUniqsMap jDunsMap false = true ∧
       ∀ g, g < ip.fir.size → inPlaceFuns.contains g = true →
         ∃ fd body,
           ip.fir.fun? g = some fd ∧
           ip.own.bodies.get? g = some body ∧
           Own.Plain.erases body fd.body = true ∧
           Own.Plain.InPlace.checkInPlaceCode inPlaceFuns .leaf
             (Own.Plain.DeepCtx.entryWith (fd.params.map (·.1)) (ip.own.borrows.getD g [])
               (ip.own.uniqs.getD g ([], false)).1 (duns.getD g ([], false)).1)
             body ip.own.borrows ip.own.uniqs duns
             (ip.own.uniqs.getD g ([], false)).2 (duns.getD g ([], false)).2
             ip.fir.ctors ip.fir.known (jUniqsMap.getD g .leaf) (jDunsMap.getD g .leaf)
             false = .ok () ∧
           Own.Plain.InPlace.InPlaceCodeSafe inPlaceFuns body) := by
  have hne : (a == ({} : _root_.Ixon.DefAsserts)) = false := by
    cases hb : a == ({} : _root_.Ixon.DefAsserts) with
    | false => rfl
    | true =>
      have hab := eq_of_beq hb
      subst hab
      exact absurd ha (by decide)
  obtain ⟨R, rawReach, hR, -, hc⟩ :=
    checkInPlaceAssert_ok (checkExtAsserts_inPlace (checkFunAsserts_ext_ok h hne) ha)
  obtain ⟨ip, hip, hrest⟩ := Own.Plain.InPlace.checkInPlace_sound hc
  obtain ⟨rcOwn, hO, hipEq⟩ := rcOwn_map_ownCtx hip
  exact ⟨R, rcOwn, ip, hR, hO, hipEq, hrest⟩

/-- **Soundness of `checkFunAsserts` on `@[unboxed]`**: the assertion is accepted only on the
plain-RC route, on the raw program `R` the gates read (`rawForCheck_some`), with the plain-RC
ownership witness `rcOwn`; and there the conclusion of `UnboxedCheck.checkUnboxed_sound` holds
for `ip = R.ownCtx rcOwn` against the array layout `R` was lowered with: the layout validates,
every function the raw call graph reaches from `f` is a source function or a runtime procedure
`@[unboxed]` admits, none has a `.fail .natOverflow` exit, and every reachable source function
passes `funUnboxedFir`. A structural statement about the checker's conjuncts, not an
execution-level one. -/
theorem checkFunAsserts_unboxed_sound {ctx : CheckCtx} {f : Lir.FunId}
    {a : _root_.Ixon.DefAsserts} {witness? : Option StackWitness}
    {noRcFuns inPlaceFuns : Src.NatSet} {raw? : Option RawProg}
    (h : checkFunAsserts ctx f a witness? noRcFuns inPlaceFuns raw? = .ok ())
    (hu : a.unboxed = true) :
    ∃ (R : RawProg) (rcOwn : RcOwnCtx) (ip : Own.Plain.InPlace.InPlaceOwnCtx),
      raw? = some R ∧ ctx.rcOwn = some rcOwn ∧ ip = R.ownCtx rcOwn ∧
      Cfg.Rc.Raw.arrLayoutOk ip.fir R.arrLayout = true ∧
      (∀ g, Own.Plain.InPlace.LirReach R.program f g → g < ip.layout.sourceCount ∨
        g ∈ Cfg.Rc.RawGate.allow ip.layout ip.ll .unboxed) ∧
      (∀ g, Own.Plain.InPlace.LirReach R.program f g →
        UnboxedCheck.funcHasNatOverflow R.program g = false) ∧
      (∀ g, Own.Plain.InPlace.LirReach R.program f g → g < ctx.cfg.size →
        UnboxedCheck.funUnboxedFir ip.fir R.arrLayout g = true) := by
  have hne : (a == ({} : _root_.Ixon.DefAsserts)) = false := by
    cases hb : a == ({} : _root_.Ixon.DefAsserts) with
    | false => rfl
    | true =>
      have hab := eq_of_beq hb
      subst hab
      exact absurd hu (by decide)
  obtain ⟨R, rawReach, hR, -, hc⟩ :=
    checkUnboxedAssert_ok (checkExtAsserts_unboxed (checkFunAsserts_ext_ok h hne) hu)
  obtain ⟨L, ip, hL, hip, hok, hgate, hovf, hfir⟩ := UnboxedCheck.checkUnboxed_sound hc
  obtain ⟨rcOwn, hO, hipEq⟩ := rcOwn_map_ownCtx hip
  have hL' : R.arrLayout = L := Option.some.inj hL
  subst hL'
  exact ⟨R, rcOwn, ip, hR, hO, hipEq, hok, hgate, hovf, hfir⟩

/-- **Soundness of `checkInlineRoundCallees` for written contracts**: acceptance guarantees
that no callee in `callees` triggers `writtenInlineForbidden` (neither cross-origin inlining
of a written-contract global nor any inlining of a lifted `.lam` carrying written contracts). -/
theorem checkInlineRoundCallees_no_written_inline
    {asserts : NatMap _root_.Ixon.DefAsserts} {writtenOrigins : NatSet} {P : Anf.Program}
    {callerId : Anf.GlobalId} {callerKey : Key.GKey} {callerA : _root_.Ixon.DefAsserts}
    {callees : List Anf.GlobalId}
    (h : checkInlineRoundCallees asserts writtenOrigins P callerId callerKey callerA callees = .ok ()) :
    ∀ calleeId ∈ callees, ∀ gd, P.global? calleeId = some gd →
      writtenInlineForbidden writtenOrigins callerKey gd = false := by
  induction callees with
  | nil =>
    intro _ hmem
    cases hmem
  | cons cid rest ih =>
    unfold checkInlineRoundCallees at h
    simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    intro x hx gd hgd
    cases hpg : P.global? cid with
    | none =>
      simp only [hpg] at h
      rcases List.mem_cons.mp hx with rfl | hrest
      · rw [hpg] at hgd; cases hgd
      · exact ih h x hrest gd hgd
    | some cgd =>
      simp only [hpg] at h
      split at h
      · cases h
      · split at h
        · cases h
        · rename_i hnw
          rcases List.mem_cons.mp hx with rfl | hrest
          · rw [hpg] at hgd; cases hgd
            cases hwf : writtenInlineForbidden writtenOrigins callerKey gd with
            | false => rfl
            | true => exact absurd hwf hnw
          · exact ih h x hrest gd hgd

/-- **Soundness of `checkPreAnfLoop` for written contracts**: acceptance guarantees that
every pre-ANF reachable global carrying a written contract (and not inherently `.trap`)
survives in `Cfg` without being erased or `.trap`-stubbed. -/
theorem checkPreAnfLoop_written_survives
    {L : Lam.Program} {asserts : NatMap _root_.Ixon.DefAsserts}
    {writtenOrigins surviving stubbed : NatSet} {reach : List Lam.GlobalId}
    (h : checkPreAnfLoop L asserts writtenOrigins surviving stubbed reach = .ok ()) :
    ∀ g ∈ reach, ∀ gd, L.global? g = some gd → ∀ c, gkeyOrigin? gd.key = some c →
      lamGlobalProtectedWritten writtenOrigins gd = true →
      lamBodyIsTrap gd.body = false →
      surviving.contains c = true ∧ stubbed.contains c = false := by
  induction reach with
  | nil =>
    intro _ hmem
    cases hmem
  | cons g0 rest ih =>
    unfold checkPreAnfLoop at h
    simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    intro g hg gd hgd c hc hw hnt
    cases hlg : L.global? g0 with
    | none =>
      simp only [hlg] at h
      rcases List.mem_cons.mp hg with rfl | hrest
      · rw [hlg] at hgd; cases hgd
      · exact ih h g hrest gd hgd c hc hw hnt
    | some gd0 =>
      simp only [hlg] at h
      cases ho : gkeyOrigin? gd0.key with
      | none =>
        simp only [ho] at h
        rcases List.mem_cons.mp hg with rfl | hrest
        · rw [hlg] at hgd; cases hgd; rw [ho] at hc; cases hc
        · exact ih h g hrest gd hgd c hc hw hnt
      | some c0 =>
        simp only [ho] at h
        split at h
        · split at h <;> cases h
        · rename_i hok
          rcases List.mem_cons.mp hg with rfl | hrest
          · rw [hlg] at hgd; cases hgd; rw [ho] at hc; cases hc
            have hcond : ((surviving.contains c == false) || stubbed.contains c) = false := by
              cases hs : surviving.contains c <;> cases hst : stubbed.contains c
              · exfalso; exact hok (by simp [hw, hnt, hs, hst])
              · exfalso; exact hok (by simp [hw, hnt, hs, hst])
              · simp
              · exfalso; exact hok (by simp [hw, hnt, hs, hst])
            cases hs : surviving.contains c <;> cases hst : stubbed.contains c <;>
              simp [hs, hst] at hcond ⊢
          · exact ih h g hrest gd hgd c hc hw hnt

end IxCC.Recheck.DefAsserts

import Ix.Cert.CompileWritten.ExtendsAndWireEq
import Ix.Cert.CompileCorrectProof

/-! # `compileAndFinalize` unfolding and live written-artifact soundness

Transfers `ReaderStreamsTrace.compileCorrect` across `finalizedExtendsAnon` and
`finalizedExtends`, unfolds `Ix.CompileM.compileAndFinalize` on `.done`
outcomes, and proves `compileWritten_sound_anon`, `compileWritten_sound`,
`compileWritten_sound_checked`, and `compileWritten_sound_live`.
-/

namespace Ix.Cert

open Ix.Kernel (SetTheory)

universe w

/-! ## Compiler-correctness transfer across `finalizedExtends` -/

private theorem compiledReach_stored_of_premises {env : Ix.Environment} {roots : List Ix.Name}
    {sub : Ix.Environment} {ixe : Ixon.Env} {failures : Failures} {t : Ix.Kernel.RoleTable}
    {envQ : Ix.Kernel.Env .source}
    (P : Premises env roots sub ixe failures t envQ)
    {a : Address} (hr : CompiledReach ixe (Seed ixe sub) a) :
    ixe.consts.contains a = true := by
  obtain ⟨-, pre, ds, -, hds, -⟩ := P.source
  obtain ⟨hsrc, -, -, -, -, -, -⟩ := Ix.LeanIngress.prepareSourceCollapsedAtUsing_good hds
  obtain ⟨rs, fin, decls, s, kb, -, htrace, -, -, -, -, -⟩ :=
    SourcePrelude.prepareSourceCollapsed_prefix hsrc
  have hsched := ReaderStreamsTrace.trace_scheduled htrace
  obtain ⟨_, L, -, -, -, -, hL, -, hord, -⟩ :=
    ClosureLayout.closureOrder_segments P htrace (ReaderStreamsTrace.layoutsHold P hsched)
  exact (hL a).mp ((ClosureLayout.mem_segmentsOf L _ _ a).mp ((hord.complete a).mpr hr)).1

private theorem published_stored {env : Ix.Environment} {sub : Ix.Environment}
    {roots : List Ix.Name} {ixe : Ixon.Env} {failures : Failures}
    (hclos : IsClosure env roots sub) (hcomp : compileReport env = .ok (ixe, failures))
    {n : Ix.Name} {ci : Ix.ConstantInfo} {d : Ixon.Named}
    (hsub : sub.consts.get? n = some ci) (hd : ixe.named.get? n = some d) :
    ∃ lc, ixe.consts.get? d.addr = some lc ∧ d.addr = Address.blake3Pure lc.rawBytes := by
  obtain ⟨k, hnk, hmem⟩ :=
    Std.HashMap.getElem?_eq_some_iff_exists_beq_and_mem_toList.mp
      (by rwa [← Std.HashMap.get?_eq_getElem?] : ixe.named[n]? = some d)
  have henv : env.consts.get? n = some ci := hclos.mem_env hsub
  have hkcont : env.consts.contains k = true := by
    rw [Std.HashMap.contains_congr (BEq.symm hnk), Std.HashMap.contains_eq_isSome_getElem?,
      ← Std.HashMap.get?_eq_getElem?, henv]
    rfl
  obtain ⟨lc, hlc, -⟩ := publishedReadable hcomp k d hmem hkcont
  have hauth := (compileAuthentic env ixe (compile_eq_ok.mpr ⟨failures, hcomp⟩)).1 d.addr lc hlc
  exact ⟨lc, hlc, hauth⟩

/-- What survives in `artifact` from a certified `compileReport` output `ixe` on
closure `sub` (valid for both unstripped finalized artifacts and `--anon`-stripped
artifacts): `artifact` extends `ixe`, every constant of `sub` is published in
`ixe` at an address stored with identical `rawBytes`, decoded `get?`, and
`Address.blake3Pure` authenticity in `artifact`, `recordsOf artifact order =
recordsOf ixe order` on the accepted closure `order`, and every non-inert
constant's reading in `ReadingCovers` targets an address whose exact record
survives unchanged in `artifact`. -/
def PreservesPublishedClosure (ixe artifact : Ixon.Env) (sub : Ix.Environment)
    (t : Ix.Kernel.RoleTable) (envQ : Ix.Kernel.Env .source) : Prop :=
  ExtendsAnon ixe artifact ∧
  (∀ n ci, sub.consts.get? n = some ci →
    ∃ d lc lc', ixe.named.get? n = some d ∧ ixe.consts.get? d.addr = some lc ∧
      artifact.consts.get? d.addr = some lc' ∧ lc'.rawBytes = lc.rawBytes ∧
      lc'.get? = lc.get? ∧ recordAt artifact d.addr = recordAt ixe d.addr ∧
      d.addr = Address.blake3Pure lc'.rawBytes) ∧
  ∃ binding, Ix.Kernel.Admission.defaultBinding = .ok binding ∧
    ∃ limits order envA cx,
      IxonAcceptsRef binding limits ixe (Seed ixe sub) order envA ∧
      recordsOf artifact order = recordsOf ixe order ∧
      (∀ a ∈ order, ∃ lc lc', ixe.consts.get? a = some lc ∧
        artifact.consts.get? a = some lc' ∧ lc'.rawBytes = lc.rawBytes ∧
        lc'.get? = lc.get? ∧ recordAt artifact a = recordAt ixe a ∧
        a = Address.blake3Pure lc'.rawBytes) ∧
      (∀ a b, (a, b) ∈ blobsOf ixe order →
        artifact.blobs.get? a = some b ∧ (a, b) ∈ blobsOf artifact order ∧
        a = Address.blake3Pure b) ∧
      admissionContext binding limits ixe order = some cx ∧
      RenamesSource ixe t cx envQ envA ∧
      CommutesStrong.{w} (readingAt ixe t cx) envQ envA ∧
      ReadingCovers ixe t cx sub envQ ∧
      (∀ n ci, (n, ci) ∈ sub.consts.toList →
        quotientKey ixe t n ≠ Ix.Kernel.sorryAxName →
        (quotientKey ixe t n).isCompilerTrust = false →
        ∃ c ∈ envQ.consts, ∃ d lc lc' e,
          c.name = quotientKey ixe t n ∧
          ixe.named.get? n = some d ∧
          keyAddress ixe t c.name = some d.addr ∧
          readingAt ixe t cx c = some e ∧
          ixe.consts.get? d.addr = some lc ∧
          artifact.consts.get? d.addr = some lc' ∧
          lc'.rawBytes = lc.rawBytes ∧
          lc'.get? = lc.get? ∧
          recordAt artifact d.addr = recordAt ixe d.addr ∧
          d.addr = Address.blake3Pure lc'.rawBytes)

/-- **Compiler-correctness transfer across `finalizedExtendsAnon`** (applies to
both finalized and `--anon`-stripped artifacts). -/
theorem compileCorrect_transfer_anon
    {env : Ix.Environment} {roots : List Ix.Name} {sub : Ix.Environment}
    {ixe artifact : Ixon.Env} {failures : Failures} {t : Ix.Kernel.RoleTable}
    {envQ : Ix.Kernel.Env .source}
    (table : Ix.Kernel.Reader.defaultTable = .ok t)
    (source : SourceAcceptsQ blocksOf env roots sub ixe t envQ)
    (compiled : compileReport env = .ok (ixe, failures))
    (hnone : NoFailure failures sub)
    (bound : PublishedRolesBound t ixe)
    (agree : PublishedAgree ixe)
    (evAgrees : EvidenceCheck.EvidenceAgrees t ixe)
    (evChecks : RoleClosure.RoleEvidenceChecks)
    (hfe : Ix.CompileM.finalizedExtendsAnon ixe artifact = true) :
    PreservesPublishedClosure.{w} ixe artifact sub t envQ := by
  have hext := finalizedExtendsAnon_sound hfe
  obtain ⟨hpub, hcov⟩ := ReaderStreamsTrace.compileCorrect.{w}
    env roots sub ixe failures t envQ table source compiled hnone bound agree evAgrees evChecks
  have hauth := compileAuthentic env ixe (compile_eq_ok.mpr ⟨failures, compiled⟩)
  have hP : Premises env roots sub ixe failures t envQ :=
    ⟨table, source, compiled, hnone, bound, agree, evAgrees, evChecks⟩
  have hsubPres : ∀ n ci, sub.consts.get? n = some ci →
      ∃ d lc lc', ixe.named.get? n = some d ∧ ixe.consts.get? d.addr = some lc ∧
        artifact.consts.get? d.addr = some lc' ∧ lc'.rawBytes = lc.rawBytes ∧
        lc'.get? = lc.get? ∧ recordAt artifact d.addr = recordAt ixe d.addr ∧
        d.addr = Address.blake3Pure lc'.rawBytes := by
    intro n ci hci
    obtain ⟨d, hd⟩ := hpub n ci hci
    obtain ⟨lc, hlc, ha⟩ := published_stored source.1 compiled hci hd
    obtain ⟨lc', hlc', hraw, hget⟩ := hext.consts d.addr lc hlc
    exact ⟨d, lc, lc', hd, hlc, hlc', hraw, hget, hext.recordAt_eq hlc, by rw [hraw]; exact ha⟩
  obtain ⟨binding, hbind, limits, order, envA, cx, hacc, hcx, hren, hcomm, hread⟩ := hcov
  have hdom : ∀ a ∈ order, ixe.consts.contains a = true := fun a ha =>
    compiledReach_stored_of_premises hP ((hacc.1.complete a).mp ha)
  refine ⟨hext, hsubPres, binding, hbind, limits, order, envA, cx, hacc, hext.recordsOf_eq hdom,
    ?_, ?_, hcx, hren, hcomm, hread, ?_⟩
  · intro a ha
    have hc := hdom a ha
    rw [Std.HashMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists] at hc
    obtain ⟨lc, hlc⟩ := hc
    have hlc' : ixe.consts.get? a = some lc := by rwa [Std.HashMap.get?_eq_getElem?]
    obtain ⟨lcA, hlcA, hraw, hget⟩ := hext.consts a lc hlc'
    exact ⟨lc, lcA, hlc', hlcA, hraw, hget, hext.recordAt_eq hlc',
      by rw [hraw]; exact hauth.1 a lc hlc'⟩
  · intro a b hab
    obtain ⟨hbA, hmemA⟩ := hext.blobsOf_subset hdom hab
    unfold blobsOf at hab
    rw [List.mem_filter] at hab
    have hbi : ixe.blobs.get? a = some b := by
      rw [Std.HashMap.get?_eq_getElem?]
      exact Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hab.1
    exact ⟨hbA, hmemA, hauth.2 a b hbi⟩
  · intro n ci hmem hns hnt
    obtain ⟨c, hcQ, hcname, hka, hsome⟩ := hread n ci hmem hns hnt
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hsome
    have hci : sub.consts.get? n = some ci := by
      rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_eq_some_iff_exists_beq_and_mem_toList]
      exact ⟨n, BEq.rfl, hmem⟩
    obtain ⟨d, lc, lc', hd, hlc, hlc', hraw, hget, hrec, ha⟩ := hsubPres n ci hci
    rw [hd, Option.map_some] at hka
    exact ⟨c, hcQ, d, lc, lc', e, hcname, hd, hka, he, hlc, hlc', hraw, hget, hrec, ha⟩

/-- **Compiler-correctness transfer across `finalizedExtends`** (unstripped
finalized artifacts): every published constant and reading of `sub` survives in
`artifact` with the identical name-to-address entry, `rawBytes`, decoded
`Ixon.Constant`, and `Address.blake3Pure` authenticity, and `Published artifact sub`
holds. -/
theorem compileCorrect_transfer
    {env : Ix.Environment} {roots : List Ix.Name} {sub : Ix.Environment}
    {ixe artifact : Ixon.Env} {failures : Failures} {t : Ix.Kernel.RoleTable}
    {envQ : Ix.Kernel.Env .source}
    (table : Ix.Kernel.Reader.defaultTable = .ok t)
    (source : SourceAcceptsQ blocksOf env roots sub ixe t envQ)
    (compiled : compileReport env = .ok (ixe, failures))
    (hnone : NoFailure failures sub)
    (bound : PublishedRolesBound t ixe)
    (agree : PublishedAgree ixe)
    (evAgrees : EvidenceCheck.EvidenceAgrees t ixe)
    (evChecks : RoleClosure.RoleEvidenceChecks)
    (hfe : Ix.CompileM.finalizedExtends ixe artifact = true) :
    Published artifact sub ∧ Extends ixe artifact ∧
      PreservesPublishedClosure.{w} ixe artifact sub t envQ ∧
      (∀ n ci, sub.consts.get? n = some ci →
        ∃ d d' lc', ixe.named.get? n = some d ∧ artifact.named.get? n = some d' ∧
          d'.addr = d.addr ∧ artifact.consts.get? d'.addr = some lc' ∧
          recordAt artifact d'.addr = recordAt ixe d.addr) := by
  have hext := finalizedExtends_sound hfe
  have hAnon : Ix.CompileM.finalizedExtendsAnon ixe artifact = true := by
    unfold Ix.CompileM.finalizedExtends at hfe
    exact ((Bool.and_eq_true _ _).mp hfe).1
  have hpres := compileCorrect_transfer_anon.{w} table source compiled hnone bound agree
    evAgrees evChecks hAnon
  refine ⟨fun n ci hci => ?_, hext, hpres, fun n ci hci => ?_⟩
  · obtain ⟨d, _, _, hd, -⟩ := hpres.2.1 n ci hci
    obtain ⟨d', hd', -⟩ := hext.namedGet n d hd
    exact ⟨d', hd'⟩
  · obtain ⟨d, _, lc', hd, _, hlc', -, -, hrec, -⟩ := hpres.2.1 n ci hci
    obtain ⟨d', hd', haddr⟩ := hext.namedGet n d hd
    exact ⟨d, d', lc', hd, hd', haddr, by rwa [haddr], by rwa [haddr]⟩

/-- Executed-check variant of `compileCorrect_transfer`, taking
`compileChecked` (discharging `compileReport` and `artifactCheck` via
`compileChecked_ok` and `artifactCheck_sound`). -/
theorem compileCorrect_transfer_checked
    {env : Ix.Environment} {roots : List Ix.Name} {sub : Ix.Environment}
    {ixe artifact : Ixon.Env} {failures : Failures} {t : Ix.Kernel.RoleTable}
    {envQ : Ix.Kernel.Env .source}
    (table : Ix.Kernel.Reader.defaultTable = .ok t)
    (source : SourceAcceptsQ blocksOf env roots sub ixe t envQ)
    (compiled : compileChecked t env = .ok (ixe, failures))
    (hnone : NoFailure failures sub)
    (evChecks : RoleClosure.RoleEvidenceChecks)
    (hfe : Ix.CompileM.finalizedExtends ixe artifact = true) :
    Published artifact sub ∧ Extends ixe artifact ∧
      PreservesPublishedClosure.{w} ixe artifact sub t envQ ∧
      (∀ n ci, sub.consts.get? n = some ci →
        ∃ d d' lc', ixe.named.get? n = some d ∧ artifact.named.get? n = some d' ∧
          d'.addr = d.addr ∧ artifact.consts.get? d'.addr = some lc' ∧
          recordAt artifact d'.addr = recordAt ixe d.addr) := by
  obtain ⟨hrep, hchk⟩ := compileChecked_ok compiled
  obtain ⟨hbound, hagree, hev⟩ := artifactCheck_sound hchk
  exact compileCorrect_transfer.{w} table source hrep hnone hbound hagree hev evChecks hfe

/-! ## Unfolding `Ix.CompileM.compileAndFinalize` -/

private theorem io_bind_ok {α β : Type} {x : IO α} {f : α → IO β}
    {rw rw' : ST.Internal.Void IO.RealWorld} {b : β}
    (h : (x >>= f) rw = EST.Out.ok b rw') :
    ∃ a rw₁, x rw = EST.Out.ok a rw₁ ∧ f a rw₁ = EST.Out.ok b rw' := by
  change EST.bind x f rw = EST.Out.ok b rw' at h
  unfold EST.bind at h
  split at h
  · exact ⟨_, _, ‹_›, h⟩
  · cases h

private theorem io_pure_ok {α : Type} {a b : α} {rw rw' : ST.Internal.Void IO.RealWorld}
    (h : (pure a : IO α) rw = EST.Out.ok b rw') : a = b := by
  cases h; rfl

private theorem io_ofExcept_ok {α : Type} {x : Except String α}
    {rw rw' : ST.Internal.Void IO.RealWorld} {a : α}
    (h : (IO.ofExcept x : IO α) rw = EST.Out.ok a rw') :
    x = .ok a := by
  cases x with
  | error _ => cases h
  | ok _ => cases h; rfl

private theorem io_throw_ne_ok {α : Type} {e : IO.Error} {a : α}
    {rw rw' : ST.Internal.Void IO.RealWorld}
    (h : (throw e : IO α) rw = EST.Out.ok a rw') : False := by
  cases h

private theorem io_tryCatch_ok {α : Type} {body : IO α} {handler : IO.Error → IO α}
    {rw rw' : ST.Internal.Void IO.RealWorld} {a : α}
    (h : (tryCatch body handler) rw = EST.Out.ok a rw') :
    body rw = EST.Out.ok a rw' ∨
      ∃ e rw₁, body rw = EST.Out.error e rw₁ ∧ handler e rw₁ = EST.Out.ok a rw' := by
  change EST.tryCatch body handler rw = EST.Out.ok a rw' at h
  unfold EST.tryCatch at h
  split at h
  · exact .inl (by rwa [← h])
  · exact .inr ⟨_, _, ‹_›, h⟩

private theorem io_bind_throw_ne_ok {α β : Type} {e : IO.Error} {f : α → IO β}
    {rw rw' : ST.Internal.Void IO.RealWorld} {b : β}
    (h : ((throw e : IO α) >>= f) rw = EST.Out.ok b rw') : False := by
  obtain ⟨_, _, ht, _⟩ := io_bind_ok h
  exact io_throw_ne_ok ht

private theorem io_tryFinally'_ok {α β : Type} {body : IO α} {fin : Option α → IO β}
    {rw rw' : ST.Internal.Void IO.RealWorld} {p : α × β}
    (h : (tryFinally' body fin : IO (α × β)) rw = EST.Out.ok p rw') :
    ∃ rw₁, body rw = EST.Out.ok p.1 rw₁ := by
  dsimp only [tryFinally', instMonadFinallyEIO] at h
  unfold instMonadFinallyEIO._aux_1 at h
  cases hbr : body rw with
  | ok x s =>
    simp only [hbr] at h
    cases hfin : fin (some x) s with
    | ok y s' => simp only [hfin] at h; cases h; exact ⟨s, rfl⟩
    | error e s' => simp only [hfin] at h; cases h
  | error e s =>
    simp only [hbr] at h
    cases hfin : fin none s with
    | ok _ _ => simp only [hfin] at h; cases h
    | error _ _ => simp only [hfin] at h; cases h

private theorem io_tryFinally_ok {α β : Type} {body : IO α} {fin : IO β}
    {rw rw' : ST.Internal.Void IO.RealWorld} {a : α}
    (h : (tryFinally body fin : IO α) rw = EST.Out.ok a rw') :
    ∃ rw₁, body rw = EST.Out.ok a rw₁ := by
  obtain ⟨p, _, htf, hret⟩ := io_bind_ok
    (show ((tryFinally' body fun _ => fin) >>= fun p => pure p.1) rw = EST.Out.ok a rw' from h)
  have hp := io_pure_ok hret
  subst hp
  exact io_tryFinally'_ok htf

private theorem io_ite_ok {α : Type} {c : Bool} {t e : IO α} {rw rw' : ST.Internal.Void IO.RealWorld} {a : α}
    (h : (if c = true then t else e) rw = EST.Out.ok a rw') :
    (c = true ∧ t rw = EST.Out.ok a rw') ∨ (c = false ∧ e rw = EST.Out.ok a rw') := by
  cases c with
  | true => exact .inl ⟨rfl, h⟩
  | false => exact .inr ⟨rfl, h⟩

private theorem io_prefetch_ok {α β : Type} {c : Bool} {x : IO α} {k : Option α → IO β}
    {rw rw' : ST.Internal.Void IO.RealWorld} {b : β}
    (h : (if c = true then ((some <$> x) >>= k) else (pure (none : Option α) >>= k)) rw =
      EST.Out.ok b rw') :
    ∃ opt rw₁, k opt rw₁ = EST.Out.ok b rw' := by
  rcases io_ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨opt, rw₁, _, hk⟩ := io_bind_ok h
    exact ⟨opt, rw₁, hk⟩
  · obtain ⟨opt, rw₁, hp, hk⟩ := io_bind_ok h
    have := io_pure_ok hp; subst this
    exact ⟨none, rw₁, hk⟩

private theorem io_undecided_ok {α : Type} {c : Bool} {err : IO.Error} {k : Unit → IO α}
    {rw rw' : ST.Internal.Void IO.RealWorld} {a : α}
    (h : (if c = true then k () else ((throw err : IO Unit) >>= k)) rw = EST.Out.ok a rw') :
    k () rw = EST.Out.ok a rw' := by
  rcases io_ite_ok h with ⟨_, hk⟩ | ⟨_, hth⟩
  · exact hk
  · exact (io_bind_throw_ne_ok hth).elim

private theorem io_bind_pure_ok {α β : Type} {x : α} {k : α → IO β}
    {rw rw' : ST.Internal.Void IO.RealWorld} {b : β}
    (h : ((pure x : IO α) >>= k) rw = EST.Out.ok b rw') :
    k x rw = EST.Out.ok b rw' := by
  obtain ⟨v, _, hp, hk⟩ := io_bind_ok h
  cases hp
  exact hk

private theorem io_ite_bind_ok {α β : Type} {c : Bool} {x y : IO α} {k : α → IO β}
    {rw rw' : ST.Internal.Void IO.RealWorld} {b : β}
    (h : (if c = true then (x >>= k) else (y >>= k)) rw = EST.Out.ok b rw') :
    ∃ a rw₁, k a rw₁ = EST.Out.ok b rw' := by
  rcases io_ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨a, rw₁, _, hk⟩ := io_bind_ok h; exact ⟨a, rw₁, hk⟩
  · obtain ⟨a, rw₁, _, hk⟩ := io_bind_ok h; exact ⟨a, rw₁, hk⟩

private theorem io_unless_ok {α : Type} {c : Bool} {x : IO Unit} {k : Unit → IO α}
    {rw rw' : ST.Internal.Void IO.RealWorld} {a : α}
    (h : (if c = true then k () else (x >>= k)) rw = EST.Out.ok a rw') :
    ∃ rw₁, k () rw₁ = EST.Out.ok a rw' := by
  rcases io_ite_ok h with ⟨_, hk⟩ | ⟨_, h⟩
  · exact ⟨rw, hk⟩
  · obtain ⟨u, rw₁, _, hk⟩ := io_bind_ok h; cases u; exact ⟨rw₁, hk⟩

private theorem sourceAcceptsQ_of_consts_eq {condense : Ix.Environment → Ix.CondensedBlocks}
    {env₁ env₂ sub : Ix.Environment} {roots : List Ix.Name} {ixe : Ixon.Env}
    {t : Ix.Kernel.RoleTable} {envS : Ix.Kernel.Env .source}
    (heq : env₁.consts = env₂.consts)
    (h : SourceAcceptsQ condense env₁ roots sub ixe t envS) :
    SourceAcceptsQ condense env₂ roots sub ixe t envS := by
  refine ⟨fun n => ?_, h.2⟩
  have hreach : ∀ m, Reaches env₁ roots m ↔ Reaches env₂ roots m := by
    intro m
    constructor <;> intro hr
    · induction hr with
      | root hm => exact .root hm
      | step _ hd ih =>
        refine .step ih ?_
        unfold DependsOn at hd ⊢
        rwa [← heq]
    · induction hr with
      | root hm => exact .root hm
      | step _ hd ih =>
        refine .step ih ?_
        unfold DependsOn at hd ⊢
        rwa [heq]
  simpa only [heq, hreach n] using h.1 n

/-- Empty `Failures` implies `NoFailure` on every sub-environment. -/
theorem noFailure_of_isEmpty {failures : Failures} {sub : Ix.Environment}
    (h : failures.isEmpty = true) : NoFailure failures sub := by
  unfold Failures.isEmpty at h
  simp only [Bool.and_eq_true] at h
  intro n _ _
  unfold Failures.failed
  simp only [Bool.or_eq_false_iff]
  constructor
  · cases hc : failures.ungrounded.contains n with
    | false => rfl
    | true =>
      have := (Std.HashMap.isEmpty_iff_forall_not_mem.mp h.1) n
      exact absurd (Std.HashMap.mem_iff_contains.mpr hc) this
  · cases hc : failures.blocks.contains n with
    | false => rfl
    | true =>
      have := (Std.HashMap.isEmpty_iff_forall_not_mem.mp h.2) n
      exact absurd (Std.HashMap.mem_iff_contains.mpr hc) this

private theorem compileCertifiedPrepared_ok
    {prepared : List (Lean.Name × Lean.ConstantInfo)} {annotated : Bool} {workers : Nat}
    {log : String → IO Unit} {defaultRoles binderData keepAnnotator : Bool}
    {modeCheck : Ix.CompileM.ModeChecker} {deferModeCheck : Bool}
    {installExtra : List (Lean.Name × Lean.ConstantInfo)}
    {rw rw' : ST.Internal.Void IO.RealWorld} {out : Ix.CompileM.CertifiedOut}
    (h : Ix.CompileM.compileCertifiedPrepared prepared annotated workers log defaultRoles
            binderData keepAnnotator modeCheck deferModeCheck installExtra rw =
          EST.Out.ok (.ok out) rw') :
    out.prepared = prepared ∧
    out.annotated = annotated ∧
    (∃ env : Ix.Environment,
      env.consts = (Ix.CompileM.canonInput prepared.toArray workers).consts ∧
      compileReport env = .ok (out.env, out.failures) ∧
      Ix.CompileM.failureOutside env out.failures = none) ∧
    (annotated = true → out.failures.isEmpty = true) := by
  unfold Ix.CompileM.compileCertifiedPrepared at h
  obtain ⟨_, _, _, h⟩ := io_bind_ok h
  obtain ⟨env₀, _, hEnv₀, h⟩ := io_bind_ok h
  have hEnv₀Eq : env₀ = Ix.CompileM.canonInput prepared.toArray workers := by cases hEnv₀; rfl
  subst hEnv₀Eq
  clear hEnv₀
  generalize Ix.CompileM.canonInput prepared.toArray workers = canon at h ⊢
  rcases io_ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, _, _, h⟩ := io_bind_ok h
    obtain ⟨_, _, _, h⟩ := io_bind_ok h
    obtain ⟨abandon, _, _, h⟩ := io_bind_ok h
    let annTail (ixe : Ixon.Env) (failures : Failures)
        (annotator? : Option Ix.BinderAnnotator)
        (existing : Std.HashMap Ix.Kernel.Name Address) : IO (Except String Ix.CompileM.CertifiedOut) := do
      if annotated then
        unless failures.isEmpty do
          return .error "mode checking requires the complete requested closure"
        unless deferModeCheck do
          match modeCheck ixe with
          | .ok msg => log msg
          | .error e => return .error e
      let undecided := if binderData then
          (Ix.Compile.KernelAnnotate.undecidedSafe ixe workers).map toString
        else #[]
      return .ok { prepared, annotated, inputs := canon.consts.size, env := ixe, failures,
                   existing? := some existing, annotator?, undecided }
    have hAnnStep : ∀ {ixe : Ixon.Env} {failures : Failures}
        {annotator? : Option Ix.BinderAnnotator} {existing : Std.HashMap Ix.Kernel.Name Address}
        {s1 : ST.Internal.Void IO.RealWorld},
        annTail ixe failures annotator? existing s1 = EST.Out.ok (.ok out) rw' →
        out.prepared = prepared ∧ out.annotated = annotated ∧
        out.env = ixe ∧ out.failures = failures ∧
        (annotated = true → out.failures.isEmpty = true) := by
      intro ixe failures annotator? existing s1 hs
      dsimp only [annTail] at hs
      rcases io_ite_ok hs with ⟨_, hs⟩ | ⟨ha, hs⟩
      · rcases io_ite_ok hs with ⟨hfe, hs⟩ | ⟨_, hs⟩
        · rcases io_ite_ok hs with ⟨_, hs⟩ | ⟨_, hs⟩
          · cases hs; exact ⟨rfl, rfl, rfl, rfl, fun _ => hfe⟩
          · cases hmc : modeCheck ixe with
            | error _ => simp only [hmc] at hs; cases hs
            | ok _ =>
              simp only [hmc] at hs
              obtain ⟨_, _, _, hs⟩ := io_bind_ok hs
              cases hs; exact ⟨rfl, rfl, rfl, rfl, fun _ => hfe⟩
        · cases hs
      · cases hs; exact ⟨rfl, rfl, rfl, rfl, fun h' => nomatch (ha.symm.trans h')⟩
    let afterInstall (drop : Ix.Environment → IO (Task (Except IO.Error Unit)))
        (env1 : Ix.Environment)
        (report : { r : Ix.Compile.ReadyCompile.ReportResult // r = compileReport env1 }) :
        IO (Except String Ix.CompileM.CertifiedOut) := do
      let (ixe, failures) ← match report.val with
        | .ok o => pure o
        | .error e => return .error e
      if let some n := Ix.CompileM.failureOutside env1 failures then
        return .error s!"source accounting: failure name '{n.pretty}' is outside the original input"
      let annotator? := if keepAnnotator then env1.binderAnnotator? else none
      let _ ← drop env1
      let existing ← match Ix.RoleBinding.sourceAddresses ixe with
        | .ok m => pure m
        | .error e => return .error e
      if defaultRoles && binderData && Ix.CompileM.defaultRoleTableCurrent then
        if let some (n, r, addr) := Ix.CompileM.unboundPublishedRole ixe (some existing) then
          return .error s!"role check failed: the published role {n.pretty} ({repr r}) is at {addr}, \
            not its bound address in the default role table"
      annTail ixe failures annotator? existing
    have hAfterInstall : ∀ (drop : Ix.Environment → IO (Task (Except IO.Error Unit)))
        {env1 : Ix.Environment}
        {report : { r : Ix.Compile.ReadyCompile.ReportResult // r = compileReport env1 }}
        {s1 : ST.Internal.Void IO.RealWorld},
        env1.consts = canon.consts →
        afterInstall drop env1 report s1 = EST.Out.ok (.ok out) rw' →
        out.prepared = prepared ∧ out.annotated = annotated ∧
        (∃ env : Ix.Environment,
          env.consts = canon.consts ∧
          compileReport env = .ok (out.env, out.failures) ∧
          Ix.CompileM.failureOutside env out.failures = none) ∧
        (annotated = true → out.failures.isEmpty = true) := by
      intro drop env1 report s1 hConsts hs
      dsimp only [afterInstall] at hs
      cases hrv : report.val with
      | error _ => simp only [hrv] at hs; cases hs
      | ok pair =>
        rcases pair with ⟨ixe, failures⟩
        simp only [hrv] at hs
        have hs := io_bind_pure_ok hs
        cases hfo : Ix.CompileM.failureOutside env1 failures with
        | some _ => simp only [hfo] at hs; cases hs
        | none =>
          simp only [hfo] at hs
          obtain ⟨_, _, _, hs⟩ := io_bind_ok hs
          cases hsa : Ix.RoleBinding.sourceAddresses ixe with
          | error _ => simp only [hsa] at hs; cases hs
          | ok existing =>
            simp only [hsa] at hs
            have hs := io_bind_pure_ok hs
            rcases io_ite_ok hs with ⟨_, hs⟩ | ⟨_, hs⟩
            · cases hub : Ix.CompileM.unboundPublishedRole ixe (some existing) with
              | some _ => simp only [hub] at hs; cases hs
              | none =>
                simp only [hub] at hs
                obtain ⟨hpr, han, hev, hfl, hga⟩ := hAnnStep hs
                exact ⟨hpr, han, ⟨env1, hConsts, by rw [hev, hfl]; exact report.property.symm.trans hrv,
                  by rw [hfl]; exact hfo⟩, hga⟩
            · obtain ⟨hpr, han, hev, hfl, hga⟩ := hAnnStep hs
              exact ⟨hpr, han, ⟨env1, hConsts, by rw [hev, hfl]; exact report.property.symm.trans hrv,
                by rw [hfl]; exact hfo⟩, hga⟩
    let runAndFinish (drop : Ix.Environment → IO (Task (Except IO.Error Unit)))
        (env1 : Ix.Environment)
        (inst1 : Option (Task (Except String Ix.Compile.KernelAnnotate.Installed))) :
        IO (Except String Ix.CompileM.CertifiedOut) := do
      let t1 ← IO.monoMsNow
      let report ← try
        (·.1) <$> Ix.Compile.ReadyCompile.reportIO { workers := workers } env1
      catch e =>
        abandon.set true
        throw e
      let t2 ← IO.monoMsNow
      log s!"compileReport: {t2 - t1}ms"
      if let some task := inst1 then
        match ← IO.wait task with
        | .ok installed =>
          log s!"binder data: installed {installed.installed} declarations, {installed.failures.size} \
            refused ({installed.lenient} of them entered without their checks), phase A in \
            {installed.waves} waves; phases (ms) {installed.times}; \
            {installed.endMs - installed.startMs}ms, ready {installed.endMs - t1}ms into the compile"
          for (name, why) in installed.failures.extract 0 20 do
            log s!"binder data: the kernel refused {name}: {(why.replace "\n" " ").take 200}"
        | .error e => return .error s!"binder data: IxCK's environment is not installed: {e}"
      afterInstall drop env1 report
    have hAfterPrep : ∀ (drop : Ix.Environment → IO (Task (Except IO.Error Unit)))
        (env1 : Ix.Environment)
        (inst1 : Option (Task (Except String Ix.Compile.KernelAnnotate.Installed)))
        (s1 : ST.Internal.Void IO.RealWorld),
        env1.consts = canon.consts →
        runAndFinish drop env1 inst1 s1 = EST.Out.ok (.ok out) rw' →
        out.prepared = prepared ∧ out.annotated = annotated ∧
        (∃ env : Ix.Environment,
          env.consts = canon.consts ∧
          compileReport env = .ok (out.env, out.failures) ∧
          Ix.CompileM.failureOutside env out.failures = none) ∧
        (annotated = true → out.failures.isEmpty = true) := by
      intro drop env1 inst1 s1 hConsts hs
      dsimp only [runAndFinish] at hs
      obtain ⟨_, _, _, hs⟩ := io_bind_ok hs
      obtain ⟨report, _, _, hs⟩ := io_bind_ok hs
      obtain ⟨_, _, _, hs⟩ := io_bind_ok hs
      obtain ⟨_, _, _, hs⟩ := io_bind_ok hs
      cases inst1 with
      | none => exact hAfterInstall drop hConsts hs
      | some _ =>
        obtain ⟨wr, _, _, hs⟩ := io_bind_ok hs
        cases wr with
        | error _ => simp only at hs; cases hs
        | ok _ =>
          obtain ⟨_, _, _, hs⟩ := io_bind_ok hs
          obtain ⟨_, _, _, hs⟩ := io_bind_ok hs
          exact hAfterInstall drop hConsts hs
    rcases io_ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
    · cases hpre : Ix.Compile.KernelAnnotate.prelude? with
      | error _ => simp only [hpre] at h; cases h
      | ok _ =>
        simp only [hpre] at h
        obtain ⟨_, _, h⟩ := io_ite_bind_ok h
        obtain ⟨_, h⟩ := io_unless_ok h
        obtain ⟨task, s2, _, h⟩ := io_bind_ok h
        exact hAfterPrep _
          { canon with binderAnnotator? := some (Ix.Compile.KernelAnnotate.annotator canon task) }
          (some task) s2 rfl h
    · rcases io_ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
      · exact hAfterPrep _
          { canon with binderAnnotator? := some (Ix.Compile.BinderData.modeOnlyAnnotator canon) }
          none _ rfl h
      · exact hAfterPrep _ canon none _ rfl h
  · cases h

private theorem io_inline_binder_check_ok {α : Type}
    {defaultRoles : Bool} {log : String → IO Unit} {art : Ixon.Env}
    {und : Array String} {k : Ixon.Env → IO α} {er : α}
    {s1 s2 : ST.Internal.Void IO.RealWorld}
    (hb : (do
      if defaultRoles && Ix.CompileM.defaultRoleTableCurrent then
        if let some b := art.roleBinding then
          if let some t := Ix.Kernel.RoleTable.ofBytes b.bytes then
            if t.bound.size == Ix.Kernel.Role.all.length then
              let d ← IO.ofExcept Ix.Kernel.Reader.defaultTableAddress
              unless b.address == d do
                throw (IO.userError s!"role check failed: the compile binds every role in the \
                  table at {b.address}, not at the default table's address {d}")
      log (toString "binder data: " ++ toString und.size ++
        toString " safe record(s) with an undecided binder")
      forIn (und.extract 0 20) PUnit.unit fun names _ => do
        log (toString "binder data: undecided binder in safe " ++ toString names)
        pure (ForInStep.yield PUnit.unit)
      unless und.isEmpty do
        throw (IO.userError s!"binder data: {und.size} safe record(s) with an undecided \
          binder")
      k art) s1 = EST.Out.ok er s2) :
    ∃ s1' s2', k art s1' = EST.Out.ok er s2' := by
  have hDone : ∀ {s1 s2 : ST.Internal.Void IO.RealWorld}
      (hc : (do
        log (toString "binder data: " ++ toString und.size ++
          toString " safe record(s) with an undecided binder")
        forIn (und.extract 0 20) PUnit.unit fun names _ => do
          log (toString "binder data: undecided binder in safe " ++ toString names)
          pure (ForInStep.yield PUnit.unit)
        let __jp : Unit → _ := fun _ => k art
        if und.isEmpty = true then __jp ()
        else (throw (IO.userError (toString "binder data: " ++ toString und.size ++
          toString " safe record(s) with an undecided binder")) : IO Unit) >>= __jp) s1 =
        EST.Out.ok er s2),
      ∃ s1' s2', k art s1' = EST.Out.ok er s2' := by
    intro _ _ hc
    obtain ⟨_, _, _, hc⟩ := io_bind_ok hc
    obtain ⟨_, _, _, hc⟩ := io_bind_ok hc
    have hc := io_undecided_ok hc
    exact ⟨_, _, hc⟩
  rcases io_ite_ok hb with ⟨_, hb⟩ | ⟨_, hb⟩
  · cases hrb : art.roleBinding with
    | none => simp only [hrb] at hb; exact hDone hb
    | some b =>
      simp only [hrb] at hb
      cases ht : Ix.Kernel.RoleTable.ofBytes b.bytes with
      | none => simp only [ht] at hb; exact hDone hb
      | some t =>
        simp only [ht] at hb
        rcases io_ite_ok hb with ⟨_, hb⟩ | ⟨_, hb⟩
        · obtain ⟨_, _, _, hb⟩ := io_bind_ok hb
          exact hDone (io_undecided_ok hb)
        · exact hDone hb
  · exact hDone hb

set_option maxRecDepth 2048 in
/-- **Outcome inversion for `Ix.CompileM.compileAndFinalize`**: whenever
`compileAndFinalize` returns `.ok (out, .done artifact bytes)`, it prepared the
input, complied with `allowPartial` (or zero failures), produced `out.env` and
`out.failures` via `compileReport` on an environment with the canonicalized
input constants, validated optional §7 metadata via `validateFinalized` before
`strip`, enforced `checkCircuitMetaAnon` after `strip`, serialized `bytes`
via `Ixon.serEnvWithCircuitMeta artifact cm?`, verified decoded round-trip via
`LiveChecks.checkDecodedRoundTrip`, and (for `allowPartial = false`,
`defaultRoles = true`, `binderData = .inline`) executed all live R56
`CompileCorrect.finalizedCheckedFull` and alias-fiber audit checks. -/
theorem compileAndFinalize_done
    {source : Lean.Environment} {constants : List (Lean.Name × Lean.ConstantInfo)}
    {workers : Nat} {allowPartial : Bool} {log : String → IO Unit}
    {certSource : IO Lean.Environment} {strip : Ixon.Env → Ixon.Env}
    {defaultRoles prefetch : Bool} {binderData : Ix.CompileM.BinderDataMode}
    {onBinders : Ix.Compile.BinderData.Report → Ixon.Env → IO Unit}
    {modeCheck : Ix.CompileM.ModeChecker} {limits : Ix.Kernel.Admission.Limits}
    {circuitMeta : Ix.CompileM.CertifiedOut → Ixon.Env → Except String (Option Ixon.CircuitMeta)}
    {allowedAliases : Option (List (Ix.Name × Ix.Name))}
    {rw rw' : ST.Internal.Void IO.RealWorld} {out : Ix.CompileM.CertifiedOut}
    {artifact : Ixon.Env} {bytes : ByteArray}
    (h : Ix.CompileM.compileAndFinalize source constants workers allowPartial log certSource
            strip defaultRoles prefetch binderData onBinders modeCheck limits
            circuitMeta allowedAliases rw = EST.Out.ok (.ok (out, .done artifact bytes)) rw') :
    Ix.CompileM.prepareCertified source constants = .ok (out.prepared, out.annotated) ∧
    (allowPartial = true ∨ out.failures.isEmpty = true) ∧
    (∃ env : Ix.Environment,
      env.consts = (Ix.CompileM.canonInput out.prepared.toArray workers).consts ∧
      compileReport env = .ok (out.env, out.failures) ∧
      Ix.CompileM.failureOutside env out.failures = none) ∧
    (out.annotated = true → out.failures.isEmpty = true) ∧
    ∃ preStrip cm?,
      circuitMeta out preStrip = .ok cm? ∧
      Ix.CompileM.validateFinalized out.annotated modeCheck preStrip cm? = .ok () ∧
      artifact = strip preStrip ∧
      Ix.CompileM.finalizedExtendsAnon preStrip artifact = true ∧
      Ix.CompileM.checkCircuitMetaAnon artifact cm? = .ok () ∧
      Ixon.serEnvWithCircuitMeta artifact cm? = .ok bytes ∧
      Ix.CompileM.LiveChecks.checkDecodedRoundTrip artifact cm? bytes = .ok () ∧
      (allowPartial = false → defaultRoles = true → binderData = .inline →
        let canon := Ix.CompileM.canonInput out.prepared.toArray workers
        let roots := Ix.CompileM.LiveChecks.logicalRoots out.prepared
        let sub := Ix.CompileM.LiveChecks.closure canon roots
        Ix.CompileM.finalizedExtends out.env preStrip = true ∧
        ∃ t envQ,
          Ix.Kernel.Reader.defaultTable = .ok t ∧
          Ix.CompileM.LiveChecks.roleEvidenceCheck = true ∧
          Ix.CompileM.LiveChecks.artifactCheck t out.env = .ok () ∧
          Ix.LeanIngress.checkSourceCollapsedBundledAt out.env t sub (blocksOf sub) = .ok envQ ∧
          (∀ allowed, allowedAliases = some allowed →
            Ix.CompileM.LiveChecks.aliasFiberAuditCheck preStrip sub allowed = .ok ()) ∧
          Ix.CompileM.LiveChecks.finalizeExtendsCheck t out.env preStrip = .ok ()) := by
  unfold Ix.CompileM.compileAndFinalize at h
  obtain ⟨_, _, h⟩ := io_prefetch_ok h
  obtain ⟨_, hrun⟩ := io_tryFinally_ok h
  obtain ⟨certRes, _, hCert, hrun⟩ := io_bind_ok hrun
  cases certRes with
  | error _ => cases hrun
  | ok out₀ =>
    have hrun := io_bind_pure_ok hrun
    obtain ⟨_, _, _, hrun⟩ := io_bind_ok hrun
    obtain ⟨_, _, _, hrun⟩ := io_bind_ok hrun
    rcases io_ite_ok hrun with ⟨_, hrun⟩ | ⟨href, hrun⟩
    · cases hrun
    · obtain ⟨er, _, htc, her⟩ := io_bind_ok hrun
      have herEq : er = .error (.ok (out, .done artifact bytes)) ∨
          er = .ok (.ok (out, .done artifact bytes)) := by
        cases er <;> (cases her; simp)
      rcases io_tryCatch_ok htc with hbody | ⟨_, _, _, hcatch⟩
      · obtain ⟨_, _, _, hbody⟩ := io_bind_ok hbody
        have hPost : ∃ (preStrip : Ixon.Env) (cm? : Option Ixon.CircuitMeta),
            out₀ = out ∧
            circuitMeta out preStrip = .ok cm? ∧
            Ix.CompileM.validateFinalized out.annotated modeCheck preStrip cm? = .ok () ∧
            artifact = strip preStrip ∧
            Ix.CompileM.finalizedExtendsAnon preStrip artifact = true ∧
            Ix.CompileM.checkCircuitMetaAnon artifact cm? = .ok () ∧
            Ixon.serEnvWithCircuitMeta artifact cm? = .ok bytes ∧
            Ix.CompileM.LiveChecks.checkDecodedRoundTrip artifact cm? bytes = .ok () ∧
            (allowPartial = false → defaultRoles = true → binderData = .inline →
              let canon := Ix.CompileM.canonInput out.prepared.toArray workers
              let roots := Ix.CompileM.LiveChecks.logicalRoots out.prepared
              let sub := Ix.CompileM.LiveChecks.closure canon roots
              Ix.CompileM.finalizedExtends out.env preStrip = true ∧
              ∃ t envQ,
                Ix.Kernel.Reader.defaultTable = .ok t ∧
                Ix.CompileM.LiveChecks.roleEvidenceCheck = true ∧
                Ix.CompileM.LiveChecks.artifactCheck t out.env = .ok () ∧
                Ix.LeanIngress.checkSourceCollapsedBundledAt out.env t sub (blocksOf sub) = .ok envQ ∧
                (∀ allowed, allowedAliases = some allowed →
                  Ix.CompileM.LiveChecks.aliasFiberAuditCheck preStrip sub allowed = .ok ()) ∧
                Ix.CompileM.LiveChecks.finalizeExtendsCheck t out.env preStrip = .ok ()) := by
          have hTail : ∀ (preStrip : Ixon.Env) {s1 s2 : ST.Internal.Void IO.RealWorld}
              (hjt : (do
                let cm? ← IO.ofExcept (circuitMeta out₀ preStrip)
                IO.ofExcept (Ix.CompileM.validateFinalized out₀.annotated modeCheck preStrip cm?)
                let t1 ← liftM IO.monoMsNow
                have a := strip preStrip
                unless Ix.CompileM.finalizedExtendsAnon preStrip a do
                  throw (IO.userError "live cert check: strip violated finalizedExtendsAnon")
                IO.ofExcept (Ix.CompileM.checkCircuitMetaAnon a cm?)
                let bs ← IO.ofExcept (Ixon.serEnvWithCircuitMeta a cm?)
                IO.ofExcept (Ix.CompileM.LiveChecks.checkDecodedRoundTrip a cm? bs)
                let t2 ← liftM IO.monoMsNow
                log (toString "serialize (" ++ toString bs.size ++ toString " bytes): " ++
                  toString (t2 - t1) ++ toString "ms")
                EarlyReturnT.return (Except.ok (out₀, Ix.CompileM.Finalization.done a bs))) s1 =
                EST.Out.ok er s2),
              ∃ cm?,
                out₀ = out ∧
                circuitMeta out preStrip = .ok cm? ∧
                Ix.CompileM.validateFinalized out.annotated modeCheck preStrip cm? = .ok () ∧
                artifact = strip preStrip ∧
                Ix.CompileM.finalizedExtendsAnon preStrip artifact = true ∧
                Ix.CompileM.checkCircuitMetaAnon artifact cm? = .ok () ∧
                Ixon.serEnvWithCircuitMeta artifact cm? = .ok bytes ∧
                Ix.CompileM.LiveChecks.checkDecodedRoundTrip artifact cm? bytes = .ok () := by
            intro preStrip _ _ hjt
            obtain ⟨cm?, _, hCm, hjt⟩ := io_bind_ok hjt
            obtain ⟨uVal, _, hVal, hjt⟩ := io_bind_ok hjt; cases uVal
            obtain ⟨_, _, _, hjt⟩ := io_bind_ok hjt
            rcases io_ite_ok hjt with ⟨hStripExt, hjt⟩ | ⟨_, hjt⟩
            · obtain ⟨uAnon, _, hAnon, hjt⟩ := io_bind_ok hjt; cases uAnon
              obtain ⟨bs, _, hSer, hjt⟩ := io_bind_ok hjt
              obtain ⟨uRt, _, hRt, hjt⟩ := io_bind_ok hjt; cases uRt
              obtain ⟨_, _, _, hjt⟩ := io_bind_ok hjt
              obtain ⟨_, _, _, hjt⟩ := io_bind_ok hjt
              have herVal := io_pure_ok hjt
              rcases herEq with h1 | h1
              · rw [h1] at herVal; cases herVal
                exact ⟨cm?, rfl, io_ofExcept_ok hCm, io_ofExcept_ok hVal, rfl, hStripExt,
                  io_ofExcept_ok hAnon, io_ofExcept_ok hSer, io_ofExcept_ok hRt⟩
              · rw [h1] at herVal; cases herVal
            · exact (io_bind_throw_ne_ok hjt).elim
          cases binderData with
          | off =>
            dsimp only at hbody
            have hbody := io_bind_pure_ok hbody
            obtain ⟨_, _, _, hbody⟩ := io_bind_ok hbody
            obtain ⟨art, _, _, hbody⟩ := io_bind_ok hbody
            obtain ⟨_, _, _, hbody⟩ := io_bind_ok hbody
            obtain ⟨_, _, _, hbody⟩ := io_bind_ok hbody
            obtain ⟨_, _, _, hbody⟩ := io_bind_ok hbody
            have hbody := io_bind_pure_ok hbody
            rcases io_ite_ok hbody with ⟨_, hbody⟩ | ⟨_, hbody⟩
            · have hcond : (!allowPartial && defaultRoles && (Ix.CompileM.BinderDataMode.off != Ix.CompileM.BinderDataMode.off)) = false := by
                cases allowPartial <;> cases defaultRoles <;> decide
              simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hbody
              obtain ⟨cm?, houtEq, hCm, hVal, hStrip, hStripExt, hAnon, hSer, hRt⟩ := hTail art hbody
              exact ⟨art, cm?, houtEq, hCm, hVal, hStrip, hStripExt, hAnon, hSer, hRt, fun _ _ h => by cases h⟩
            · exact (io_bind_throw_ne_ok hbody).elim
          | inline =>
            dsimp only at hbody
            have hbody := io_bind_pure_ok hbody
            obtain ⟨_, _, _, hbody⟩ := io_bind_ok hbody
            obtain ⟨art, _, _, hbody⟩ := io_bind_ok hbody
            obtain ⟨_, _, _, hbody⟩ := io_bind_ok hbody
            obtain ⟨_, _, _, hbody⟩ := io_bind_ok hbody
            obtain ⟨_, _, _, hbody⟩ := io_bind_ok hbody
            let und := out₀.undecided ++
              (art.consts.fold (init := #[]) fun acc a lc =>
                if out₀.env.consts.contains a then acc else acc.push (a, lc)).filterMap
              fun (p : Address × Ixon.LazyConstant) => match p.2.get? with
                | some c =>
                  if !Ix.Compile.KernelAnnotate.unsafeOrPartial c &&
                      c.binders.any (·.nodes.any (·.isUndecided)) then some (toString p.1) else none
                | none => none
            have hInlineDone : ∀ {s1 s2 : ST.Internal.Void IO.RealWorld}
                {und : Array String}
                {k1 k2 : IO (Except (Except String (Ix.CompileM.CertifiedOut × Ix.CompileM.Finalization))
                  (Except String (Ix.CompileM.CertifiedOut × Ix.CompileM.Finalization)))}
                (hc : (log (toString "binder data: " ++ toString und.size ++
                    toString " safe record(s) with an undecided binder") >>= fun _ =>
                  forIn (und.extract 0 20) PUnit.unit (fun names _ => do
                    log (toString "binder data: undecided binder in safe " ++ toString names)
                    pure (ForInStep.yield PUnit.unit)) >>= fun _ =>
                  if und.isEmpty = true then k1
                  else (throw (IO.userError (toString "binder data: " ++ toString und.size ++
                    toString " safe record(s) with an undecided binder")) : IO Unit) >>= fun _ => k2) s1 =
                  EST.Out.ok er s2),
                ∃ s1', k1 s1' = EST.Out.ok er s2 := by
              intro _ _ _ _ _ hc
              obtain ⟨_, _, _, hc⟩ := io_bind_ok hc
              obtain ⟨_, _, _, hc⟩ := io_bind_ok hc
              rcases io_ite_ok hc with ⟨_, hc⟩ | ⟨_, hc⟩
              · exact ⟨_, hc⟩
              · exact (io_bind_throw_ne_ok hc).elim
            have hPeelIfThrow : ∀ {s1' s2' : ST.Internal.Void IO.RealWorld} {c : Bool} {m : String}
                {e1 e2 : IO (Except (Except String (Ix.CompileM.CertifiedOut × Ix.CompileM.Finalization))
                  (Except String (Ix.CompileM.CertifiedOut × Ix.CompileM.Finalization)))}
                (_ : (if c = true then e1 else (throw (IO.userError m) : IO Unit) >>= fun _ => e2) s1' =
                  EST.Out.ok er s2'),
                c = true ∧ e1 s1' = EST.Out.ok er s2' := by
              intro _ _ _ _ _ _ h
              rcases io_ite_ok h with ⟨hc, h⟩ | ⟨_, h⟩
              · exact ⟨hc, h⟩
              · exact (io_bind_throw_ne_ok h).elim
            have hPeelMatchThrow : ∀ {β : Type} {s1' s2' : ST.Internal.Void IO.RealWorld}
                {q : Except String β} {m : String}
                {e1 : IO (Except (Except String (Ix.CompileM.CertifiedOut × Ix.CompileM.Finalization))
                  (Except String (Ix.CompileM.CertifiedOut × Ix.CompileM.Finalization)))}
                {e2 : IO (Except (Except String (Ix.CompileM.CertifiedOut × Ix.CompileM.Finalization))
                  (Except String (Ix.CompileM.CertifiedOut × Ix.CompileM.Finalization)))}
                (_ : (match q with | .ok _ => e1 | .error _ => (throw (IO.userError m) : IO Unit) >>= fun _ => e2) s1' =
                  EST.Out.ok er s2'),
                (∃ envQ, q = .ok envQ) ∧ e1 s1' = EST.Out.ok er s2' := by
              intro _ _ _ q _ _ _ h
              cases q with
              | ok envQ => exact ⟨⟨envQ, rfl⟩, h⟩
              | error _ => exact (io_bind_throw_ne_ok h).elim
            -- Peel `h1` identically in each of the 5 `hInlineDone` branches without `isDefEq` on nested tails.
            have hGetRes : ∀ {s1' s2' : ST.Internal.Void IO.RealWorld}
                (hfe : Ix.CompileM.finalizedExtends out₀.env art = true)
                (hlive : (!allowPartial && defaultRoles && (Ix.CompileM.BinderDataMode.inline != Ix.CompileM.BinderDataMode.off)) = true →
                  ∃ t envQ,
                    Ix.Kernel.Reader.defaultTable = .ok t ∧
                    Ix.CompileM.LiveChecks.roleEvidenceCheck = true ∧
                    Ix.CompileM.LiveChecks.artifactCheck t out₀.env = .ok () ∧
                    Ix.LeanIngress.checkSourceCollapsedBundledAt out₀.env t
                      (Ix.CompileM.LiveChecks.closure (Ix.CompileM.canonInput out₀.prepared.toArray workers)
                        (Ix.CompileM.LiveChecks.logicalRoots out₀.prepared))
                      (blocksOf (Ix.CompileM.LiveChecks.closure (Ix.CompileM.canonInput out₀.prepared.toArray workers)
                        (Ix.CompileM.LiveChecks.logicalRoots out₀.prepared))) = .ok envQ ∧
                    (∀ allowed, allowedAliases = some allowed →
                      Ix.CompileM.LiveChecks.aliasFiberAuditCheck art
                        (Ix.CompileM.LiveChecks.closure (Ix.CompileM.canonInput out₀.prepared.toArray workers)
                          (Ix.CompileM.LiveChecks.logicalRoots out₀.prepared))
                        allowed = .ok ()) ∧
                    Ix.CompileM.LiveChecks.finalizeExtendsCheck t out₀.env art = .ok ())
                (ht : (do
                  let cm? ← IO.ofExcept (circuitMeta out₀ art)
                  IO.ofExcept (Ix.CompileM.validateFinalized out₀.annotated modeCheck art cm?)
                  let t1 ← liftM IO.monoMsNow
                  unless Ix.CompileM.finalizedExtendsAnon art (strip art) do
                    throw (IO.userError "live cert check: strip violated finalizedExtendsAnon")
                  IO.ofExcept (Ix.CompileM.checkCircuitMetaAnon (strip art) cm?)
                  let bytes ← IO.ofExcept (Ixon.serEnvWithCircuitMeta (strip art) cm?)
                  IO.ofExcept (Ix.CompileM.LiveChecks.checkDecodedRoundTrip (strip art) cm? bytes)
                  let __do_lift ← liftM IO.monoMsNow
                  log (toString "serialize (" ++ toString bytes.size ++ toString " bytes): " ++
                    toString (__do_lift - t1) ++ toString "ms")
                  EarlyReturnT.return (Except.ok (out₀, Ix.CompileM.Finalization.done (strip art) bytes))) s1' =
                  EST.Out.ok er s2'),
                ∃ (preStrip : Ixon.Env) (cm? : Option Ixon.CircuitMeta),
                  out₀ = out ∧
                  circuitMeta out preStrip = .ok cm? ∧
                  Ix.CompileM.validateFinalized out.annotated modeCheck preStrip cm? = .ok () ∧
                  artifact = strip preStrip ∧
                  Ix.CompileM.finalizedExtendsAnon preStrip artifact = true ∧
                  Ix.CompileM.checkCircuitMetaAnon artifact cm? = .ok () ∧
                  Ixon.serEnvWithCircuitMeta artifact cm? = .ok bytes ∧
                  Ix.CompileM.LiveChecks.checkDecodedRoundTrip artifact cm? bytes = .ok () ∧
                  (allowPartial = false → defaultRoles = true → Ix.CompileM.BinderDataMode.inline = .inline →
                    let canon := Ix.CompileM.canonInput out.prepared.toArray workers
                    let roots := Ix.CompileM.LiveChecks.logicalRoots out.prepared
                    let sub := Ix.CompileM.LiveChecks.closure canon roots
                    Ix.CompileM.finalizedExtends out.env preStrip = true ∧
                    ∃ t envQ,
                      Ix.Kernel.Reader.defaultTable = .ok t ∧
                      Ix.CompileM.LiveChecks.roleEvidenceCheck = true ∧
                      Ix.CompileM.LiveChecks.artifactCheck t out.env = .ok () ∧
                      Ix.LeanIngress.checkSourceCollapsedBundledAt out.env t sub (blocksOf sub) = .ok envQ ∧
                      (∀ allowed, allowedAliases = some allowed →
                        Ix.CompileM.LiveChecks.aliasFiberAuditCheck preStrip sub allowed = .ok ()) ∧
                      Ix.CompileM.LiveChecks.finalizeExtendsCheck t out.env preStrip = .ok ()) := by
              intro _ _ hfe hlive ht
              obtain ⟨cm?, houtEq, hCm, hVal, hStrip, hStripExt, hAnon, hSer, hRt⟩ := hTail art ht
              subst houtEq
              exact ⟨art, cm?, rfl, hCm, hVal, hStrip, hStripExt, hAnon, hSer, hRt, fun ha hd _ =>
                ⟨hfe, hlive (by rw [ha, hd]; decide)⟩⟩
            rcases io_ite_ok hbody with ⟨_, hbody⟩ | ⟨_, hbody⟩
            · cases hrb : art.roleBinding with
              | none =>
                simp only [hrb] at hbody
                obtain ⟨_, h1⟩ := hInlineDone hbody
                have h1 := io_bind_pure_ok h1
                obtain ⟨hfe, h1⟩ := hPeelIfThrow h1
                rcases io_ite_ok h1 with ⟨hcond, h1⟩ | ⟨hcond, h1⟩
                · obtain ⟨t, _, ht, h1⟩ := io_bind_ok h1
                  obtain ⟨hrec, h1⟩ := hPeelIfThrow h1
                  obtain ⟨uArt, _, hArt, h1⟩ := io_bind_ok h1; cases uArt
                  cases hq : Ix.LeanIngress.checkSourceCollapsedBundledAt out₀.env t
                      (Ix.CompileM.LiveChecks.closure (Ix.CompileM.canonInput out₀.prepared.toArray workers)
                        (Ix.CompileM.LiveChecks.logicalRoots out₀.prepared))
                      (blocksOf (Ix.CompileM.LiveChecks.closure (Ix.CompileM.canonInput out₀.prepared.toArray workers)
                        (Ix.CompileM.LiveChecks.logicalRoots out₀.prepared))) with
                  | ok envQ =>
                    rw [hq] at h1; dsimp only at h1
                    cases hAlOpt : allowedAliases with
                    | none =>
                      simp only [hAlOpt] at h1
                      obtain ⟨uFin, _, hFin, h1⟩ := io_bind_ok h1; cases uFin
                      simpa only [hAlOpt] using hGetRes hfe (fun _ => ⟨t, envQ, io_ofExcept_ok ht, hrec, io_ofExcept_ok hArt, hq, (fun _ ha => by rw [hAlOpt] at ha; cases ha), io_ofExcept_ok hFin⟩) h1
                    | some allowed =>
                      simp only [hAlOpt] at h1
                      obtain ⟨uAl, _, hAl, h1⟩ := io_bind_ok h1; cases uAl
                      obtain ⟨uFin, _, hFin, h1⟩ := io_bind_ok h1; cases uFin
                      simpa only [hAlOpt] using hGetRes hfe (fun _ => ⟨t, envQ, io_ofExcept_ok ht, hrec, io_ofExcept_ok hArt, hq, (fun _ ha => by rw [hAlOpt] at ha; cases ha; exact io_ofExcept_ok hAl), io_ofExcept_ok hFin⟩) h1
                  | error _ =>
                    rw [hq] at h1; exact (io_bind_throw_ne_ok h1).elim
                · exact hGetRes hfe (fun h2 => by rw [h2] at hcond; cases hcond) h1
              | some b =>
                simp only [hrb] at hbody
                cases ht : Ix.Kernel.RoleTable.ofBytes b.bytes with
                | none =>
                  simp only [ht] at hbody
                  obtain ⟨_, h1⟩ := hInlineDone hbody
                  have h1 := io_bind_pure_ok h1
                  obtain ⟨hfe, h1⟩ := hPeelIfThrow h1
                  rcases io_ite_ok h1 with ⟨hcond, h1⟩ | ⟨hcond, h1⟩
                  · obtain ⟨t, _, ht, h1⟩ := io_bind_ok h1
                    obtain ⟨hrec, h1⟩ := hPeelIfThrow h1
                    obtain ⟨uArt, _, hArt, h1⟩ := io_bind_ok h1; cases uArt
                    cases hq : Ix.LeanIngress.checkSourceCollapsedBundledAt out₀.env t
                        (Ix.CompileM.LiveChecks.closure (Ix.CompileM.canonInput out₀.prepared.toArray workers)
                          (Ix.CompileM.LiveChecks.logicalRoots out₀.prepared))
                        (blocksOf (Ix.CompileM.LiveChecks.closure (Ix.CompileM.canonInput out₀.prepared.toArray workers)
                          (Ix.CompileM.LiveChecks.logicalRoots out₀.prepared))) with
                    | ok envQ =>
                      rw [hq] at h1; dsimp only at h1
                      cases hAlOpt : allowedAliases with
                      | none =>
                        simp only [hAlOpt] at h1
                        obtain ⟨uFin, _, hFin, h1⟩ := io_bind_ok h1; cases uFin
                        simpa only [hAlOpt] using hGetRes hfe (fun _ => ⟨t, envQ, io_ofExcept_ok ht, hrec, io_ofExcept_ok hArt, hq, (fun _ ha => by rw [hAlOpt] at ha; cases ha), io_ofExcept_ok hFin⟩) h1
                      | some allowed =>
                        simp only [hAlOpt] at h1
                        obtain ⟨uAl, _, hAl, h1⟩ := io_bind_ok h1; cases uAl
                        obtain ⟨uFin, _, hFin, h1⟩ := io_bind_ok h1; cases uFin
                        simpa only [hAlOpt] using hGetRes hfe (fun _ => ⟨t, envQ, io_ofExcept_ok ht, hrec, io_ofExcept_ok hArt, hq, (fun _ ha => by rw [hAlOpt] at ha; cases ha; exact io_ofExcept_ok hAl), io_ofExcept_ok hFin⟩) h1
                    | error _ =>
                      rw [hq] at h1; exact (io_bind_throw_ne_ok h1).elim
                  · exact hGetRes hfe (fun h2 => by rw [h2] at hcond; cases hcond) h1
                | some t =>
                  simp only [ht] at hbody
                  rcases io_ite_ok hbody with ⟨_, hbody⟩ | ⟨_, hbody⟩
                  · obtain ⟨_, _, _, hbody⟩ := io_bind_ok hbody
                    obtain ⟨_, h1⟩ := hInlineDone (io_undecided_ok hbody)
                    have h1 := io_bind_pure_ok h1
                    obtain ⟨hfe, h1⟩ := hPeelIfThrow h1
                    rcases io_ite_ok h1 with ⟨hcond, h1⟩ | ⟨hcond, h1⟩
                    · obtain ⟨t, _, ht, h1⟩ := io_bind_ok h1
                      obtain ⟨hrec, h1⟩ := hPeelIfThrow h1
                      obtain ⟨uArt, _, hArt, h1⟩ := io_bind_ok h1; cases uArt
                      cases hq : Ix.LeanIngress.checkSourceCollapsedBundledAt out₀.env t
                          (Ix.CompileM.LiveChecks.closure (Ix.CompileM.canonInput out₀.prepared.toArray workers)
                            (Ix.CompileM.LiveChecks.logicalRoots out₀.prepared))
                          (blocksOf (Ix.CompileM.LiveChecks.closure (Ix.CompileM.canonInput out₀.prepared.toArray workers)
                            (Ix.CompileM.LiveChecks.logicalRoots out₀.prepared))) with
                      | ok envQ =>
                        rw [hq] at h1; dsimp only at h1
                        cases hAlOpt : allowedAliases with
                        | none =>
                          simp only [hAlOpt] at h1
                          obtain ⟨uFin, _, hFin, h1⟩ := io_bind_ok h1; cases uFin
                          simpa only [hAlOpt] using hGetRes hfe (fun _ => ⟨t, envQ, io_ofExcept_ok ht, hrec, io_ofExcept_ok hArt, hq, (fun _ ha => by rw [hAlOpt] at ha; cases ha), io_ofExcept_ok hFin⟩) h1
                        | some allowed =>
                          simp only [hAlOpt] at h1
                          obtain ⟨uAl, _, hAl, h1⟩ := io_bind_ok h1; cases uAl
                          obtain ⟨uFin, _, hFin, h1⟩ := io_bind_ok h1; cases uFin
                          simpa only [hAlOpt] using hGetRes hfe (fun _ => ⟨t, envQ, io_ofExcept_ok ht, hrec, io_ofExcept_ok hArt, hq, (fun _ ha => by rw [hAlOpt] at ha; cases ha; exact io_ofExcept_ok hAl), io_ofExcept_ok hFin⟩) h1
                      | error _ =>
                        rw [hq] at h1; exact (io_bind_throw_ne_ok h1).elim
                    · exact hGetRes hfe (fun h2 => by rw [h2] at hcond; cases hcond) h1
                  · obtain ⟨_, h1⟩ := hInlineDone hbody
                    have h1 := io_bind_pure_ok h1
                    obtain ⟨hfe, h1⟩ := hPeelIfThrow h1
                    rcases io_ite_ok h1 with ⟨hcond, h1⟩ | ⟨hcond, h1⟩
                    · obtain ⟨t, _, ht, h1⟩ := io_bind_ok h1
                      obtain ⟨hrec, h1⟩ := hPeelIfThrow h1
                      obtain ⟨uArt, _, hArt, h1⟩ := io_bind_ok h1; cases uArt
                      cases hq : Ix.LeanIngress.checkSourceCollapsedBundledAt out₀.env t
                          (Ix.CompileM.LiveChecks.closure (Ix.CompileM.canonInput out₀.prepared.toArray workers)
                            (Ix.CompileM.LiveChecks.logicalRoots out₀.prepared))
                          (blocksOf (Ix.CompileM.LiveChecks.closure (Ix.CompileM.canonInput out₀.prepared.toArray workers)
                            (Ix.CompileM.LiveChecks.logicalRoots out₀.prepared))) with
                      | ok envQ =>
                        rw [hq] at h1; dsimp only at h1
                        cases hAlOpt : allowedAliases with
                        | none =>
                          simp only [hAlOpt] at h1
                          obtain ⟨uFin, _, hFin, h1⟩ := io_bind_ok h1; cases uFin
                          simpa only [hAlOpt] using hGetRes hfe (fun _ => ⟨t, envQ, io_ofExcept_ok ht, hrec, io_ofExcept_ok hArt, hq, (fun _ ha => by rw [hAlOpt] at ha; cases ha), io_ofExcept_ok hFin⟩) h1
                        | some allowed =>
                          simp only [hAlOpt] at h1
                          obtain ⟨uAl, _, hAl, h1⟩ := io_bind_ok h1; cases uAl
                          obtain ⟨uFin, _, hFin, h1⟩ := io_bind_ok h1; cases uFin
                          simpa only [hAlOpt] using hGetRes hfe (fun _ => ⟨t, envQ, io_ofExcept_ok ht, hrec, io_ofExcept_ok hArt, hq, (fun _ ha => by rw [hAlOpt] at ha; cases ha; exact io_ofExcept_ok hAl), io_ofExcept_ok hFin⟩) h1
                      | error _ =>
                        rw [hq] at h1; exact (io_bind_throw_ne_ok h1).elim
                    · exact hGetRes hfe (fun h2 => by rw [h2] at hcond; cases hcond) h1
            · obtain ⟨_, h1⟩ := hInlineDone hbody
              have h1 := io_bind_pure_ok h1
              obtain ⟨hfe, h1⟩ := hPeelIfThrow h1
              rcases io_ite_ok h1 with ⟨hcond, h1⟩ | ⟨hcond, h1⟩
              · obtain ⟨t, _, ht, h1⟩ := io_bind_ok h1
                obtain ⟨hrec, h1⟩ := hPeelIfThrow h1
                obtain ⟨uArt, _, hArt, h1⟩ := io_bind_ok h1; cases uArt
                cases hq : Ix.LeanIngress.checkSourceCollapsedBundledAt out₀.env t
                    (Ix.CompileM.LiveChecks.closure (Ix.CompileM.canonInput out₀.prepared.toArray workers)
                      (Ix.CompileM.LiveChecks.logicalRoots out₀.prepared))
                    (blocksOf (Ix.CompileM.LiveChecks.closure (Ix.CompileM.canonInput out₀.prepared.toArray workers)
                      (Ix.CompileM.LiveChecks.logicalRoots out₀.prepared))) with
                | ok envQ =>
                  rw [hq] at h1; dsimp only at h1
                  cases hAlOpt : allowedAliases with
                  | none =>
                    simp only [hAlOpt] at h1
                    obtain ⟨uFin, _, hFin, h1⟩ := io_bind_ok h1; cases uFin
                    simpa only [hAlOpt] using hGetRes hfe (fun _ => ⟨t, envQ, io_ofExcept_ok ht, hrec, io_ofExcept_ok hArt, hq, (fun _ ha => by rw [hAlOpt] at ha; cases ha), io_ofExcept_ok hFin⟩) h1
                  | some allowed =>
                    simp only [hAlOpt] at h1
                    obtain ⟨uAl, _, hAl, h1⟩ := io_bind_ok h1; cases uAl
                    obtain ⟨uFin, _, hFin, h1⟩ := io_bind_ok h1; cases uFin
                    simpa only [hAlOpt] using hGetRes hfe (fun _ => ⟨t, envQ, io_ofExcept_ok ht, hrec, io_ofExcept_ok hArt, hq, (fun _ ha => by rw [hAlOpt] at ha; cases ha; exact io_ofExcept_ok hAl), io_ofExcept_ok hFin⟩) h1
                | error _ =>
                  rw [hq] at h1; exact (io_bind_throw_ne_ok h1).elim
              · exact hGetRes hfe (fun h2 => by rw [h2] at hcond; cases hcond) h1
          | post =>
            dsimp only at hbody
            have hPrelim : ∀ {s1 s2 : ST.Internal.Void IO.RealWorld}
                {k : Ixon.Env → IO (Except (Except String (Ix.CompileM.CertifiedOut × Ix.CompileM.Finalization))
                  (Except String (Ix.CompileM.CertifiedOut × Ix.CompileM.Finalization)))}
                {c : Bool} {m1 m2 : IO Ixon.Env}
                (h : (if c = true then m1 >>= k else m2 >>= k) s1 = EST.Out.ok er s2),
                ∃ prelim s1' s2', k prelim s1' = EST.Out.ok er s2' := by
              intro _ _ _ _ _ _ h
              rcases io_ite_ok h with ⟨_, h⟩ | ⟨_, h⟩ <;>
                (obtain ⟨p, _, _, h⟩ := io_bind_ok h; exact ⟨p, _, _, h⟩)
            obtain ⟨prelim, _, _, hbody⟩ := hPrelim hbody
            obtain ⟨ab, _, _, hbody⟩ := io_bind_ok hbody
            obtain ⟨_, _, _, hbody⟩ := io_bind_ok hbody
            obtain ⟨_, _, _, hbody⟩ := io_bind_ok hbody
            obtain ⟨_, _, _, hbody⟩ := io_bind_ok hbody
            obtain ⟨_, _, _, hbody⟩ := io_bind_ok hbody
            have hbody := io_undecided_ok hbody
            have hbody := io_bind_pure_ok hbody
            obtain ⟨_, _, _, hbody⟩ := io_bind_ok hbody
            obtain ⟨art, _, _, hbody⟩ := io_bind_ok hbody
            obtain ⟨_, _, _, hbody⟩ := io_bind_ok hbody
            obtain ⟨_, _, _, hbody⟩ := io_bind_ok hbody
            obtain ⟨_, _, _, hbody⟩ := io_bind_ok hbody
            have hbody := io_bind_pure_ok hbody
            rcases io_ite_ok hbody with ⟨_, hbody⟩ | ⟨_, hbody⟩
            · rcases io_ite_ok hbody with ⟨_, hbody⟩ | ⟨_, hbody⟩
              · obtain ⟨t, _, _, hbody⟩ := io_bind_ok hbody
                cases hrec : Ix.CompileM.LiveChecks.roleEvidenceCheck with
                | false => simp [hrec] at hbody; exact (io_bind_throw_ne_ok hbody).elim
                | true =>
                  simp only [hrec, ↓reduceIte] at hbody
                  obtain ⟨_, _, _, hbody⟩ := io_bind_ok hbody
                  cases hq : Ix.LeanIngress.checkSourceCollapsedBundledAt ab.1 t _ _ with
                  | error _ => rw [hq] at hbody; exact (io_bind_throw_ne_ok hbody).elim
                  | ok _ =>
                    rw [hq] at hbody; dsimp only at hbody
                    cases hAlOpt : allowedAliases with
                    | none =>
                      simp only [hAlOpt] at hbody
                      obtain ⟨_, _, _, hbody⟩ := io_bind_ok hbody
                      obtain ⟨cm?, houtEq, hCm, hVal, hStrip, hStripExt, hAnon, hSer, hRt⟩ := hTail art hbody
                      exact ⟨art, cm?, houtEq, hCm, hVal, hStrip, hStripExt, hAnon, hSer, hRt, fun _ _ h => by cases h⟩
                    | some _ =>
                      simp only [hAlOpt] at hbody
                      obtain ⟨_, _, _, hbody⟩ := io_bind_ok hbody
                      obtain ⟨_, _, _, hbody⟩ := io_bind_ok hbody
                      obtain ⟨cm?, houtEq, hCm, hVal, hStrip, hStripExt, hAnon, hSer, hRt⟩ := hTail art hbody
                      exact ⟨art, cm?, houtEq, hCm, hVal, hStrip, hStripExt, hAnon, hSer, hRt, fun _ _ h => by cases h⟩
              · obtain ⟨cm?, houtEq, hCm, hVal, hStrip, hStripExt, hAnon, hSer, hRt⟩ := hTail art hbody
                exact ⟨art, cm?, houtEq, hCm, hVal, hStrip, hStripExt, hAnon, hSer, hRt, fun _ _ h => by cases h⟩
            · exact (io_bind_throw_ne_ok hbody).elim
        obtain ⟨preStrip, cm?, houtEq, hCm, hVal, hStrip, hStripExt, hAnon, hSer, hRt, hlive⟩ := hPost
        subst houtEq
        unfold Ix.CompileM.compileCertified at hCert
        obtain ⟨_, _, _, hCert⟩ := io_bind_ok hCert
        cases hprep : Ix.CompileM.prepareCertified source constants with
        | error _ => simp only [hprep] at hCert; cases hCert
        | ok p =>
          rcases p with ⟨prepared, annotated⟩
          simp only [hprep] at hCert
          have hCert := io_bind_pure_ok hCert
          obtain ⟨_, _, _, hCert⟩ := io_bind_ok hCert
          obtain ⟨_, _, _, hCert⟩ := io_bind_ok hCert
          obtain ⟨hpr, han, henv, hann⟩ := compileCertifiedPrepared_ok hCert
          subst hpr han
          have hap : allowPartial = true ∨ out₀.failures.isEmpty = true := by
            cases allowPartial with
            | true => exact .inl rfl
            | false =>
              cases hfe' : out₀.failures.isEmpty with
              | true => exact .inr rfl
              | false => rw [hfe'] at href; cases href
          exact ⟨rfl, hap, henv, hann, preStrip, cm?, hCm, hVal, hStrip, hStripExt, hAnon, hSer, hRt, hlive⟩
      · cases hcatch
        rcases herEq with h1 | h1 <;> cases h1

/-- **Anonymous written-artifact soundness** (covers both finalized and
`--anon`-stripped outputs of `compileAndFinalize`). -/
theorem compileWritten_sound_anon
    {source : Lean.Environment} {constants : List (Lean.Name × Lean.ConstantInfo)}
    {workers : Nat} {allowPartial : Bool} {log : String → IO Unit}
    {certSource : IO Lean.Environment} {strip : Ixon.Env → Ixon.Env}
    {defaultRoles prefetch : Bool} {binderData : Ix.CompileM.BinderDataMode}
    {onBinders : Ix.Compile.BinderData.Report → Ixon.Env → IO Unit}
    {modeCheck : Ix.CompileM.ModeChecker} {limits : Ix.Kernel.Admission.Limits}
    {circuitMeta : Ix.CompileM.CertifiedOut → Ixon.Env → Except String (Option Ixon.CircuitMeta)}
    {allowedAliases : Option (List (Ix.Name × Ix.Name))}
    {rw rw' : ST.Internal.Void IO.RealWorld} {out : Ix.CompileM.CertifiedOut}
    {artifact : Ixon.Env} {bytes : ByteArray}
    {roots : List Ix.Name} {sub : Ix.Environment} {t : Ix.Kernel.RoleTable}
    {envQ : Ix.Kernel.Env .source}
    (hdone : Ix.CompileM.compileAndFinalize source constants workers allowPartial log certSource
                strip defaultRoles prefetch binderData onBinders modeCheck limits
                circuitMeta allowedAliases rw = EST.Out.ok (.ok (out, .done artifact bytes)) rw')
    (table : Ix.Kernel.Reader.defaultTable = .ok t)
    (sourceQ : SourceAcceptsQ blocksOf (Ix.CompileM.canonInput out.prepared.toArray workers)
      roots sub out.env t envQ)
    (hnone : NoFailure out.failures sub)
    (hart : artifactCheck t out.env = .ok ())
    (evChecks : RoleClosure.RoleEvidenceChecks)
    (hfe : Ix.CompileM.finalizedExtendsAnon out.env artifact = true) :
    Ix.CompileM.prepareCertified source constants = .ok (out.prepared, out.annotated) ∧
    (allowPartial = true ∨ out.failures.isEmpty = true) ∧
    PreservesPublishedClosure.{w} out.env artifact sub t envQ ∧
    WrittenBytesSpec out modeCheck strip circuitMeta artifact bytes := by
  obtain ⟨hprep, hap, ⟨env, hconsts, hrep, -⟩, -, preStrip, cm?, hCm, hVal, hStrip, hStripExt, hAnon, hSer, -, -⟩ :=
    compileAndFinalize_done hdone
  obtain ⟨hbound, hagree, hev⟩ := artifactCheck_sound hart
  have hsrc := sourceAcceptsQ_of_consts_eq hconsts.symm sourceQ
  have hpres := compileCorrect_transfer_anon.{w} table hsrc hrep hnone hbound hagree hev evChecks hfe
  exact ⟨hprep, hap, hpres, writtenBytesSpec_of_done hCm hVal hStrip hStripExt hAnon hSer⟩

/-- **Written-artifact soundness for `Ix.CompileM.compileAndFinalize`** (unstripped
finalized artifacts): ties `compileAndFinalize`'s exact `.done artifact bytes`
result to `compileCorrect_transfer`, `validateFinalized`, `checkCircuitMetaAnon`,
and `Ixon.serEnvWithCircuitMeta artifact cm? = .ok bytes` (including canonical
§7 section validation and suffix framing when `cm? = some cm`). -/
theorem compileWritten_sound
    {source : Lean.Environment} {constants : List (Lean.Name × Lean.ConstantInfo)}
    {workers : Nat} {allowPartial : Bool} {log : String → IO Unit}
    {certSource : IO Lean.Environment} {strip : Ixon.Env → Ixon.Env}
    {defaultRoles prefetch : Bool} {binderData : Ix.CompileM.BinderDataMode}
    {onBinders : Ix.Compile.BinderData.Report → Ixon.Env → IO Unit}
    {modeCheck : Ix.CompileM.ModeChecker} {limits : Ix.Kernel.Admission.Limits}
    {circuitMeta : Ix.CompileM.CertifiedOut → Ixon.Env → Except String (Option Ixon.CircuitMeta)}
    {allowedAliases : Option (List (Ix.Name × Ix.Name))}
    {rw rw' : ST.Internal.Void IO.RealWorld} {out : Ix.CompileM.CertifiedOut}
    {artifact : Ixon.Env} {bytes : ByteArray}
    {roots : List Ix.Name} {sub : Ix.Environment} {t : Ix.Kernel.RoleTable}
    {envQ : Ix.Kernel.Env .source}
    (hdone : Ix.CompileM.compileAndFinalize source constants workers allowPartial log certSource
                strip defaultRoles prefetch binderData onBinders modeCheck limits
                circuitMeta allowedAliases rw = EST.Out.ok (.ok (out, .done artifact bytes)) rw')
    (table : Ix.Kernel.Reader.defaultTable = .ok t)
    (sourceQ : SourceAcceptsQ blocksOf (Ix.CompileM.canonInput out.prepared.toArray workers)
      roots sub out.env t envQ)
    (hnone : NoFailure out.failures sub)
    (hart : artifactCheck t out.env = .ok ())
    (evChecks : RoleClosure.RoleEvidenceChecks)
    (hfe : Ix.CompileM.finalizedExtends out.env artifact = true) :
    Ix.CompileM.prepareCertified source constants = .ok (out.prepared, out.annotated) ∧
    (allowPartial = true ∨ out.failures.isEmpty = true) ∧
    Published artifact sub ∧
    Extends out.env artifact ∧
    PreservesPublishedClosure.{w} out.env artifact sub t envQ ∧
    WrittenBytesSpec out modeCheck strip circuitMeta artifact bytes := by
  have hext := finalizedExtends_sound hfe
  have hAnon : Ix.CompileM.finalizedExtendsAnon out.env artifact = true := by
    unfold Ix.CompileM.finalizedExtends at hfe
    exact ((Bool.and_eq_true _ _).mp hfe).1
  obtain ⟨hprep, hap, hpres, hspec⟩ :=
    compileWritten_sound_anon.{w} hdone table sourceQ hnone hart evChecks hAnon
  refine ⟨hprep, hap, fun n ci hci => ?_, hext, hpres, hspec⟩
  obtain ⟨d, _, _, hd, -⟩ := hpres.2.1 n ci hci
  obtain ⟨d', hd', -⟩ := hext.namedGet n d hd
  exact ⟨d', hd'⟩

/-- Executed-check variant of `compileWritten_sound` (parallel to
`CompileCorrect.checked`), discharging `SourceAcceptsQ` via
`checkSourceCollapsedBundledAt`, `RoleEvidenceChecks` via
`RoleClosure.roleEvidenceCheck`, and `NoFailure` directly from
`allowPartial = false` (via `noFailure_of_isEmpty`). -/
theorem compileWritten_sound_checked (V : Type w) [SetTheory V]
    (evidence : RoleClosure.roleEvidenceCheck = true)
    {source : Lean.Environment} {constants : List (Lean.Name × Lean.ConstantInfo)}
    {workers : Nat} {log : String → IO Unit}
    {certSource : IO Lean.Environment} {strip : Ixon.Env → Ixon.Env}
    {defaultRoles prefetch : Bool} {binderData : Ix.CompileM.BinderDataMode}
    {onBinders : Ix.Compile.BinderData.Report → Ixon.Env → IO Unit}
    {modeCheck : Ix.CompileM.ModeChecker} {limits : Ix.Kernel.Admission.Limits}
    {circuitMeta : Ix.CompileM.CertifiedOut → Ixon.Env → Except String (Option Ixon.CircuitMeta)}
    {allowedAliases : Option (List (Ix.Name × Ix.Name))}
    {rw rw' : ST.Internal.Void IO.RealWorld} {out : Ix.CompileM.CertifiedOut}
    {artifact : Ixon.Env} {bytes : ByteArray}
    {roots : List Ix.Name} {t : Ix.Kernel.RoleTable} {envQ : Ix.Kernel.Env .source}
    (hdone : Ix.CompileM.compileAndFinalize source constants workers false log certSource
                strip defaultRoles prefetch binderData onBinders modeCheck limits
                circuitMeta allowedAliases rw = EST.Out.ok (.ok (out, .done artifact bytes)) rw')
    (table : Ix.Kernel.Reader.defaultTable = .ok t)
    (quotient :
      let canon := Ix.CompileM.canonInput out.prepared.toArray workers
      Ix.LeanIngress.checkSourceCollapsedBundledAt out.env t (closure canon roots)
        (blocksOf (closure canon roots)) = .ok envQ)
    (hart : artifactCheck t out.env = .ok ())
    (hfe : Ix.CompileM.finalizedExtends out.env artifact = true) :
    let sub := closure (Ix.CompileM.canonInput out.prepared.toArray workers) roots
    Ix.CompileM.prepareCertified source constants = .ok (out.prepared, out.annotated) ∧
    out.failures.isEmpty = true ∧
    Published artifact sub ∧
    Extends out.env artifact ∧
    PreservesPublishedClosure.{w} out.env artifact sub t envQ ∧
    WrittenBytesSpec out modeCheck strip circuitMeta artifact bytes := by
  have hap := (compileAndFinalize_done hdone).2.1
  have hemp : out.failures.isEmpty = true := hap.resolve_left Bool.false_ne_true
  let canon := Ix.CompileM.canonInput out.prepared.toArray workers
  have hsrc := sourceAcceptsQ_of_check V (closureCorrect canon roots) quotient
  obtain ⟨hprep, -, hpub, hext, hpres, hspec⟩ := compileWritten_sound.{w} hdone table hsrc
    (noFailure_of_isEmpty hemp) hart (RoleClosure.roleEvidenceChecks_of_check V evidence) hfe
  exact ⟨hprep, hemp, hpub, hext, hpres, hspec⟩

/-! ## Closed live R56 soundness (`compileWritten_sound_live`) -/

private theorem isClosure_congr_consts {env₁ env₂ : Ix.Environment} {roots : List Ix.Name}
    {sub : Ix.Environment} (heq : env₁.consts = env₂.consts)
    (h : IsClosure env₁ roots sub) : IsClosure env₂ roots sub := by
  have hreach : ∀ n, Reaches env₁ roots n ↔ Reaches env₂ roots n := by
    intro n; constructor <;> intro hr
    · induction hr with
      | root hm => exact .root hm
      | step _ hd ih => exact .step ih (by unfold DependsOn at hd ⊢; rwa [← heq])
    · induction hr with
      | root hm => exact .root hm
      | step _ hd ih => exact .step ih (by unfold DependsOn at hd ⊢; rwa [heq])
  intro n
  exact ⟨fun hr => by rw [← heq]; exact (h n).1 ((hreach n).mpr hr),
    fun hr => (h n).2 (fun h1 => hr ((hreach n).mp h1))⟩

/-- **Closed live written-artifact soundness (`compileWritten_sound_live`)**:
derives EVERY `CompileCorrect.finalizedCheckedFull` premise (`defaultTable`,
`roleEvidenceCheck`, `artifactCheck`, `checkSourceCollapsedBundledAt`,
`NoFailure`, `FinalizedExtends`, optional `aliasFiberAuditCheck`, `finalizedExtends`,
post-`strip` `finalizedExtendsAnon`, `WrittenBytesSpecAt`, and structural
`EnvWireEq` across `deEnvWithCircuitMeta`) directly from
`hdone : Ix.CompileM.compileAndFinalize ... false ... true ... .inline ... = .ok (out, .done artifact bytes)`,
sharing a single `(t, envQ, preStrip, cm?, decoded)` existential across all
post-compile, post-`strip`, serialization, and round-trip conclusions. -/
theorem compileWritten_sound_live (V : Type w) [SetTheory V]
    {source : Lean.Environment} {constants : List (Lean.Name × Lean.ConstantInfo)}
    {workers : Nat} {log : String → IO Unit}
    {certSource : IO Lean.Environment} {strip : Ixon.Env → Ixon.Env}
    {prefetch : Bool}
    {onBinders : Ix.Compile.BinderData.Report → Ixon.Env → IO Unit}
    {modeCheck : Ix.CompileM.ModeChecker} {limits : Ix.Kernel.Admission.Limits}
    {circuitMeta : Ix.CompileM.CertifiedOut → Ixon.Env → Except String (Option Ixon.CircuitMeta)}
    {allowedAliases : Option (List (Ix.Name × Ix.Name))}
    {rw rw' : ST.Internal.Void IO.RealWorld} {out : Ix.CompileM.CertifiedOut}
    {artifact : Ixon.Env} {bytes : ByteArray}
    (hdone : Ix.CompileM.compileAndFinalize source constants workers false log certSource
                strip true prefetch .inline onBinders modeCheck limits
                circuitMeta allowedAliases rw = EST.Out.ok (.ok (out, .done artifact bytes)) rw') :
    let canon := Ix.CompileM.canonInput out.prepared.toArray workers
    let roots := Ix.CompileM.LiveChecks.logicalRoots out.prepared
    let sub := closure canon roots
    Ix.CompileM.prepareCertified source constants = .ok (out.prepared, out.annotated) ∧
    out.failures.isEmpty = true ∧
    ∃ t envQ preStrip cm? decoded,
      Ix.Kernel.Reader.defaultTable = .ok t ∧
      RoleClosure.roleEvidenceCheck = true ∧
      artifactCheck t out.env = .ok () ∧
      Ix.LeanIngress.checkSourceCollapsedBundledAt out.env t sub (blocksOf sub) = .ok envQ ∧
      (∀ allowed, allowedAliases = some allowed →
        aliasFiberAuditCheck preStrip sub allowed = .ok () ∧
        AliasFiberAuditContract preStrip sub allowed) ∧
      FinalizedExtends t out.env preStrip ∧
      Ix.CompileM.finalizedExtends out.env preStrip = true ∧
      artifact = strip preStrip ∧
      Ix.CompileM.finalizedExtendsAnon preStrip artifact = true ∧
      Published preStrip sub ∧
      IxonCommutesCovering.{w} preStrip sub t envQ ∧
      PreservesPublishedClosure.{w} out.env preStrip sub t envQ ∧
      PreservesPublishedClosure.{w} out.env artifact sub t envQ ∧
      (∀ members : List (Ix.Name × Ix.ConstantInfo),
        ∃ binding, Ix.Kernel.Admission.defaultBinding = .ok binding ∧
          ∃ limits' order envA cx,
            IxonAcceptsRef binding limits' preStrip (Seed preStrip sub) order envA ∧
            admissionContext binding limits' preStrip order = some cx ∧
            MutualBlockAligned preStrip sub t cx envQ envA members) ∧
      WrittenBytesSpecAt preStrip cm? out modeCheck strip circuitMeta artifact bytes ∧
      Ixon.deEnvWithCircuitMeta bytes = .ok (decoded, cm?) ∧
      Ix.CompileM.LiveChecks.envWireEqB artifact decoded = true ∧
      EnvWireEq artifact decoded := by
  obtain ⟨hprep, hap, ⟨env, hconsts, hrep, -⟩, -, preStrip, cm?, hCm, hVal, hStrip, hStripExt, hAnon, hSer, hRt, hlive⟩ :=
    compileAndFinalize_done hdone
  have hemp : out.failures.isEmpty = true := hap.resolve_left Bool.false_ne_true
  obtain ⟨hfe, t, envQ, ht, hrev, hart, hq, hal, hfin⟩ := hlive rfl rfl rfl
  let canon := Ix.CompileM.canonInput out.prepared.toArray workers
  let roots := Ix.CompileM.LiveChecks.logicalRoots out.prepared
  let sub := closure canon roots
  have hrev' : RoleClosure.roleEvidenceCheck = true := by
    rw [liveChecks_roleEvidenceCheck_eq] at hrev; exact hrev
  have hart' : artifactCheck t out.env = .ok () := by
    rw [liveChecks_artifactCheck_eq t out.env] at hart; exact hart
  have hal' : ∀ allowed, allowedAliases = some allowed →
      aliasFiberAuditCheck preStrip sub allowed = .ok () ∧
      AliasFiberAuditContract preStrip sub allowed := by
    intro allowed hall
    have h1 : Ix.CompileM.LiveChecks.closure canon roots = sub := liveChecks_closure_eq canon roots
    have h2 : Ix.CompileM.LiveChecks.aliasFiberAuditCheck preStrip sub allowed =
        aliasFiberAuditCheck preStrip sub allowed :=
      liveChecks_aliasFiberAuditCheck_eq preStrip sub allowed
    have hok := hal allowed hall
    rw [h1, h2] at hok
    exact ⟨hok, aliasFiberAuditCheck_sound hok⟩
  have hq' : Ix.LeanIngress.checkSourceCollapsedBundledAt out.env t sub (blocksOf sub) = .ok envQ := by
    have h1 : Ix.CompileM.LiveChecks.closure canon roots = sub := liveChecks_closure_eq canon roots
    rw [h1] at hq; exact hq
  have hfinExt : FinalizedExtends t out.env preStrip :=
    liveChecks_finalizeExtendsCheck_sound ht hfin
  have hcompiled : compileChecked t env = .ok (out.env, out.failures) := by
    show Except.bind (compileReport env) (fun o => Except.bind (artifactCheck t o.1) fun _ => Except.ok o) = _
    rw [hrep]; dsimp only [Except.bind]; rw [hart']
  have hnone : NoFailure out.failures sub := noFailure_of_isEmpty hemp
  have hsrc : SourceAcceptsQ blocksOf env roots sub out.env t envQ :=
    sourceAcceptsQ_of_check V (isClosure_congr_consts hconsts.symm (closureCorrect canon roots)) hq'
  have hevChecks : RoleClosure.RoleEvidenceChecks :=
    RoleClosure.roleEvidenceChecks_of_check V hrev'
  obtain ⟨hbound, hagree, hevAgrees⟩ := artifactCheck_sound hart'
  obtain ⟨hpub0, hcov0, _, _⟩ :=
    ReaderStreamsTrace.compileCorrect.artifactChecked.{w} ht hsrc hcompiled hnone hevChecks
  obtain ⟨hpubFinal, hcovFinal⟩ := hcov0.finalized ht hpub0 (sourceAcceptsQ_consts_good hsrc) hfinExt
  have hmutFinal := fun members => hcovFinal.mutualBlockAligned members
  have hfeAnonPre : Ix.CompileM.finalizedExtendsAnon out.env preStrip = true := by
    unfold Ix.CompileM.finalizedExtends at hfe
    exact ((Bool.and_eq_true _ _).mp hfe).1
  have hpresPre := compileCorrect_transfer_anon.{w} ht hsrc hrep hnone hbound hagree hevAgrees
    hevChecks hfeAnonPre
  have hpresArt := compileCorrect_transfer_anon.{w} ht hsrc hrep hnone hbound hagree hevAgrees
    hevChecks (finalizedExtendsAnon_trans hfeAnonPre hStripExt)
  have hspecAt := writtenBytesSpecAt_of_done hCm hVal hStrip hStripExt hAnon hSer
  obtain ⟨decoded, cm?', hde, hwire, hcmEq⟩ := checkDecodedRoundTrip_ok hRt
  subst hcmEq
  exact ⟨hprep, hemp,
    t, envQ, preStrip, cm?', decoded,
    ht, hrev', hart', hq', hal', hfinExt, hfe, hStrip, hStripExt,
    hpubFinal, hcovFinal, hpresPre, hpresArt, hmutFinal,
    hspecAt, hde, hwire, envWireEqB_sound hwire⟩

/-- info: 'Ix.Cert.compileWritten_sound_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Cert.compileWritten_sound_live

end Ix.Cert

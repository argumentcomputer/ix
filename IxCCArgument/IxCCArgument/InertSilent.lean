import IxCCArgument.EnvAdmission
import IxCCCorrect.ReadClosure
import IxCK.Kernel.Ixon.ReaderSpec
import IxCK.Ixon.Verify.Canonical
import IxCK.Ixon.Verify.Framing
import IxCK.Kernel.Ixon.RoleTableInj

/-!
# The records left out for inert use install nothing (`IxCCArgument.InertSilent`)

`SeedsAre` leaves out of IxVM's `checkEnv` claim every record that uses an inert axiom, and asks
(`InertUseSilent`) that each is bound to a role at which it has the kind phase A installs nothing
for (`SilentKind`). This module proves that this kind installs nothing, on IxCK's own reader and
install pass:

* `readRecord_silent`: IxCK's reader reads a record of a silent kind, keyed by its role, to exactly
  one declaration, of the silent shape (`SilentDecl`: an `.axiomDecl` under an inert role's key, or
  an `.opaqueDecl` under a compiler-trust opaque role's key);
* `annotDeclStep_silent`: phase A's step (`annotDeclStep`, the step of `installDecls`, which
  `readEnv` runs) at a declaration of that shape returns the environment and the pending checks
  it was given: it installs nothing;
* `installRun_silent`: in an accepting phase-A run, a stretch of such declarations leaves the
  environment as it was;
* `canonical_decode_agrees`: the kernel entry's canonical decoder (`Ixon.Canonical.deConstant`, at
  any limits) and the exact decoder `InertUseSilent` reads kinds with (`IxVM.Consistency.recordOf`
  is `Ixon.deConstantExact` of the record's bytes) give the same record wherever both decode;
* `bindingsOf_names`, `readRecord_silent_bound`: the reader's role map (`Reader.bindingsOf`, which
  `streamContext` uses, `streamContext_roles`) keys a role-bound reference by its role, so a
  record of a silent kind bound to its role is read to one silent declaration, given that the
  record resolves to its own member and no other binding resolves there;
* `readRecord_silent_of_table`: the same at a well-formed table (`RoleTable.check`, no address
  bound twice: `bound_unique`) for a record the context's store holds at its address (only a
  singleton's own address resolves to its member: `resolve_eq_member_singleton`).

What these do not cover, and where it is: that `readEnv`'s stream context holds each logical
record at its address (`contextOf`'s record map over the decoded records), that the stream
reads every such record (`Reader.StreamRead.mem`), and that IxVM's view `ixonEnvOf env` holds, at
each record's address, that record's bytes (its construction). These are the plumbing from
`readEnv`'s run to the per-record statements, part of the run comparison (`plans/BRIDGE-V3.md`).
-/

set_option autoImplicit false

namespace IxCC.Argument

open Ix.Kernel Ix.Kernel.Cached

variable {md : Mode}

/-- **A declaration phase A installs nothing for**: an axiom under an inert role's key, or an
opaque under a compiler-trust opaque role's key. -/
def SilentDecl : Declaration md → Prop
  | .axiomDecl cv => ∃ r : Role, r.inert = true ∧ cv.name = roleKey r
  | .opaqueDecl cv _ => ∃ r : Role, r.isCompilerTrustOpaque = true ∧ cv.name = roleKey r
  | _ => False

/-! ## Phase A installs nothing for a silent declaration -/

theorem inert_cases {r : Role} (hr : r.inert = true) :
    r = .sorryAx ∨ r = .trustCompiler ∨ r = .ofReduceBool ∨ r = .ofReduceNat := by
  cases r <;> first | exact absurd hr (by decide) | simp

theorem compilerTrustOpaque_cases {r : Role} (hr : r.isCompilerTrustOpaque = true) :
    r = .reduceBool ∨ r = .reduceNat := by
  cases r <;> first | exact absurd hr (by decide) | simp

/-- No standard axiom is keyed `sorryAx`. -/
theorem stdAxiomOkF_sorryAx (fe : FEnv md) {cvA : ConstantVal md}
    (h : cvA.name = roleKey .sorryAx) : stdAxiomOkF fe cvA = false := by
  unfold stdAxiomOkF
  rw [h]
  simp [propextName, choiceName, roleKey]

/-- **The ordinary step installs nothing at a silent declaration.** -/
theorem checkDeclC_silent (mode : CheckMode) (ev : Evidences md) (fe : FEnv md)
    {pd : Declaration md} (hs : SilentDecl pd) :
    Yields (checkDeclC mode ev fe pd) (fun fe' => fe' = fe) := by
  cases pd with
  | axiomDecl cv =>
    obtain ⟨r, hr, hname⟩ := hs
    unfold checkDeclC
    simp only []
    split
    · split
      · exact Yields.pure rfl
      · exact Yields.ofThrow
    split
    · split
      · split
        · exact Yields.ofThrow
        · split
          · exact Yields.bind fun _ => Yields.pure rfl
          · split
            · exact Yields.ofThrow
            · split
              · exact Yields.ofThrow
              · split
                · exact Yields.ofThrow
                · split
                  · exact Yields.ofThrow
                  · exact Yields.pure rfl
      · exact Yields.ofThrow
    · next hca =>
      split
      · exact Yields.ofThrow
      · have hsorry : cv.name = roleKey .sorryAx := by
          rw [hname] at hca ⊢
          rcases inert_cases hr with rfl | rfl | rfl | rfl
          · rfl
          all_goals exact absurd rfl hca
        refine Yields.bind' (IxCC.Correct.Closure.checkConstantValC_resolves mode fe cv)
          fun p hp => ?_
        obtain ⟨cvA, jty⟩ := p
        obtain ⟨hcv, -, -⟩ := hp
        have hA : cvA.name = roleKey .sorryAx := by
          simp only at hcv
          rw [hcv]
          exact hsorry
        have hstd := stdAxiomOkF_sorryAx fe hA
        simp only []
        split
        · next hpush => rw [hstd] at hpush; exact absurd hpush Bool.false_ne_true
        · yields
          all_goals exact Yields.pure rfl
  | opaqueDecl cv value =>
    obtain ⟨r, hr, hname⟩ := hs
    have hc : cv.name.isCompilerTrustOpaque = true := by
      rw [hname]
      rcases compilerTrustOpaque_cases hr with rfl | rfl <;> rfl
    unfold checkDeclC
    simp only []
    split
    · split
      · split
        · exact Yields.ofThrow
        · split
          · exact Yields.ofThrow
          · split
            · exact Yields.ofThrow
            · split
              · exact Yields.ofThrow
              · exact Yields.bind fun _ => Yields.pure rfl
      · exact Yields.ofThrow
    · next hc' => exact absurd hc hc'
  | defnDecl => exact False.elim hs
  | thmDecl => exact False.elim hs
  | basisDecl => exact False.elim hs
  | indDecl => exact False.elim hs
  | quotDecl => exact False.elim hs

/-- **Phase A's step body installs nothing at a silent declaration**: it returns the environment
and the pending checks it was given. -/
theorem annotStepC_silent (mode : CheckMode) (ev : Evidences md) (i : Nat) (fe : FEnv md)
    (pend : Array (PendingCheck md)) {pd : Declaration md} (hs : SilentDecl pd) :
    Yields (annotStepC mode ev i fe pend pd) (fun p => p = (fe, pend)) := by
  have hstep : Yields (do pure (← checkDeclStepC mode ev fe pd, pend) :
      (CheckCM md) (FEnv md × Array (PendingCheck md))) (fun p => p = (fe, pend)) := by
    refine Yields.bind' (Q := fun fe' => fe' = fe) ?_ fun fe' h' => Yields.pure (by rw [h'])
    unfold checkDeclStepC
    ybind
    exact checkDeclC_silent mode ev fe hs
  cases pd with
  | axiomDecl cv => exact hstep
  | opaqueDecl cv value =>
    obtain ⟨r, hr, hname⟩ := hs
    have hc : cv.name.isCompilerTrustOpaque = true := by
      rw [hname]
      rcases compilerTrustOpaque_cases hr with rfl | rfl <;> rfl
    unfold annotStepC
    simp only []
    split
    · exact hstep
    · next hc' => exact absurd hc hc'
  | defnDecl => exact False.elim hs
  | thmDecl => exact False.elim hs
  | basisDecl => exact False.elim hs
  | indDecl => exact False.elim hs
  | quotDecl => exact False.elim hs

/-- **Phase A's step installs nothing at a silent declaration**: an accepting step returns the
environment and the pending checks it was given, at the next position. -/
theorem annotDeclStep_silent {mode : CheckMode} {ev : Evidences md}
    {p : Nat × FEnv md × Array (PendingCheck md)} {pd : Declaration md} {s : CState md}
    {q : Nat × FEnv md × Array (PendingCheck md)} {s' : CState md} (hs : SilentDecl pd)
    (h : annotDeclStep mode ev p pd s = .ok (q, s')) : q = (p.1 + 1, p.2.1, p.2.2) := by
  obtain ⟨fe', pend', rfl, hstep⟩ := annotDeclStep_ok h
  have := annotStepC_silent mode ev p.1 p.2.1 p.2.2 hs s (fe', pend') s' hstep
  cases this
  rfl

/-- **A stretch of silent declarations leaves the environment as it was**, in an accepting phase-A
run. -/
theorem installRun_silent {mode : CheckMode} {ev : Evidences md} :
    ∀ {ds : List (Declaration md)} {p : Nat × FEnv md × Array (PendingCheck md)} {s : CState md}
      {q : Nat × FEnv md × Array (PendingCheck md)} {s' : CState md},
      InstallRun mode ev ds p s q s' → (∀ pd ∈ ds, SilentDecl pd) →
      q.2.1 = p.2.1 ∧ q.2.2 = p.2.2 := by
  intro ds p s q s' hrun
  induction hrun with
  | nil => exact fun _ => ⟨rfl, rfl⟩
  | @cons pd ds p p₁ q s s₁ s' hstep rest ih =>
    intro hall
    have h1 := annotDeclStep_silent (hall pd List.mem_cons_self) hstep
    obtain ⟨h2, h3⟩ := ih fun pd' hpd' => hall pd' (List.mem_cons_of_mem _ hpd')
    subst h1
    exact ⟨h2, h3⟩

/-! ## IxCK's reader reads a record of a silent kind to a silent declaration -/

/-- **A record of a silent kind, keyed by its role, is read to one silent declaration**: IxCK's
reader (`readRecord`) makes a safe axiom record an `.axiomDecl` and an opaque definition record an
`.opaqueDecl`, under the record's key (`readRecord_singleton`). -/
theorem readRecord_silent {cx : Reader.Ctx md} {st : Reader.State md} {owner : _root_.Address}
    {c : _root_.Ixon.Constant} {r : Role} {rd : Reader.Read md} (hk : SilentKind r c)
    (hkey : cx.memberKey (.member owner 0) = .ok (roleKey r))
    (h : Reader.readRecord cx st owner c = .ok rd) :
    ∃ d, rd.decls = #[d] ∧ SilentDecl d := by
  have hsing : Reader.isSingleton c.info = true := by
    rcases hk with ⟨-, a, ha, -⟩ | ⟨-, d, hd, -⟩
    · rw [ha]; rfl
    · rw [hd]; rfl
  obtain ⟨decl, hread, hdecls⟩ := Reader.readRecord_singleton hsing h
  refine ⟨decl, hdecls, ?_⟩
  cases hread with
  | defn info keyed _ _ kind =>
    rw [hkey] at keyed
    cases keyed
    rcases hk with ⟨-, a, ha, -⟩ | ⟨hr, d, hd, hkd⟩
    · rw [ha] at info; cases info
    · rw [hd] at info
      cases info
      rw [hkd] at kind
      cases kind
      show ∃ r' : Role, r'.isCompilerTrustOpaque = true ∧ _ = roleKey r'
      exact ⟨r, hr, rfl⟩
  | axio info _ keyed _ =>
    rw [hkey] at keyed
    cases keyed
    rcases hk with ⟨hr, a, ha, -⟩ | ⟨-, d, hd, -⟩
    · show ∃ r' : Role, r'.inert = true ∧ _ = roleKey r'
      exact ⟨r, hr, rfl⟩
    · rw [hd] at info; cases info
  | quot info _ _ =>
    rcases hk with ⟨-, a, ha, -⟩ | ⟨-, d, hd, -⟩
    · rw [ha] at info; cases info
    · rw [hd] at info; cases info


/-! ## The two decoders of a record agree -/

/-- **The kernel entry's canonical decoder and the exact decoder agree**: a record the canonical
decoder reads (at any limits) is the one the exact decoder reads from the same bytes. -/
theorem canonical_decode_agrees {maxBytes maxUnivNodes : Nat} {bytes : ByteArray}
    {c c' : _root_.Ixon.Constant}
    (hc : _root_.Ixon.Canonical.deConstant maxBytes maxUnivNodes bytes = .ok c')
    (hx : _root_.Ixon.deConstantExact bytes = .ok c) : c' = c := by
  obtain ⟨-, wire, enc⟩ :=
    _root_.Ixon.Verify.Canonical.deConstant_spec maxBytes maxUnivNodes bytes c' hc
  have h := _root_.Ixon.Verify.deConstantExact_serConstant c' wire
  rw [enc, hx] at h
  exact (Except.ok.inj h).symm

/-! ## The reader keys a role-bound record by its role -/

/-- **The fold of `Reader.bindingsOf`, abstractly**: an insert-if-absent fold over the table's
bindings gives `ref` the key of `r` when `(r, x)` is bound with `x` resolving to `ref` and every
binding resolving to `ref` is `r`'s. -/
theorem foldl_bind_names {store : Reader.Store} {r : Role} {x : _root_.Address}
    {ref : ConstRef _root_.Address}
    (f : Std.HashMap (ConstRef _root_.Address) (Key md) → Role × _root_.Address →
      Std.HashMap (ConstRef _root_.Address) (Key md))
    (hnone : ∀ m p, Reader.resolve store p.2 = none → f m p = m)
    (hsome : ∀ m p ref', Reader.resolve store p.2 = some ref' →
      f m p = if m.contains ref' then m else m.insert ref' (roleKey p.1))
    (hres : Reader.resolve store x = some ref) :
    ∀ (l : List (Role × _root_.Address)) (m : Std.HashMap (ConstRef _root_.Address) (Key md)),
      (∀ e ∈ l, Reader.resolve store e.2 = some ref → e.1 = r) →
      (m[ref]? = none ∨ m[ref]? = some (roleKey r)) →
      ((r, x) ∈ l ∨ m[ref]? = some (roleKey r)) →
      (l.foldl f m)[ref]? = some (roleKey r) := by
  intro l
  induction l with
  | nil =>
    intro m _ _ hin
    rcases hin with h | h
    · cases h
    · exact h
  | cons e l ih =>
    intro m hu hinv hin
    simp only [List.foldl_cons]
    have hu' : ∀ e ∈ l, Reader.resolve store e.2 = some ref → e.1 = r :=
      fun e' he' => hu e' (List.mem_cons_of_mem _ he')
    cases he : Reader.resolve store e.2 with
    | none =>
      rw [hnone m e he]
      refine ih m hu' hinv ?_
      rcases hin with h | h
      · rcases List.mem_cons.mp h with h | h
        · subst h
          dsimp only at he
          rw [hres] at he
          cases he
        · exact Or.inl h
      · exact Or.inr h
    | some ref' =>
      rw [hsome m e ref' he]
      by_cases hc : m.contains ref' = true
      · simp only [hc, ↓reduceIte]
        refine ih m hu' hinv ?_
        rcases hin with h | h
        · rcases List.mem_cons.mp h with h | h
          · subst h
            dsimp only at he
            rw [hres] at he
            cases he
            right
            rcases hinv with h0 | h0
            · rw [Std.HashMap.contains_eq_isSome_getElem?, h0] at hc
              cases hc
            · exact h0
          · exact Or.inl h
        · exact Or.inr h
      · simp only [hc, ↓reduceIte, Bool.false_eq_true]
        by_cases heq : ref' = ref
        · subst heq
          have hr : e.1 = r := hu e List.mem_cons_self he
          have hget : (m.insert ref' (roleKey e.1))[ref']? = some (roleKey r) := by
            rw [Std.HashMap.getElem?_insert_self, hr]
          exact ih _ hu' (Or.inr hget) (Or.inr hget)
        · have hget : (m.insert ref' (roleKey e.1))[ref]? = m[ref]? := by
            rw [Std.HashMap.getElem?_insert]
            simp [heq]
          refine ih _ hu' (by rw [hget]; exact hinv) ?_
          rcases hin with h | h
          · rcases List.mem_cons.mp h with h | h
            · subst h
              dsimp only at he
              rw [hres] at he
              cases he
              exact absurd rfl heq
            · exact Or.inl h
          · exact Or.inr (by rw [hget]; exact h)

/-- **`Reader.bindingsOf` gives a reference its role's key** when the table binds the role to an
address resolving to it and no other binding resolves to it (`RoleTable.check` binds no address
twice; at a singleton record, only its own address resolves to `.member x 0`). -/
theorem bindingsOf_names {store : Reader.Store} {t : RoleTable} {r : Role} {x : _root_.Address}
    {ref : ConstRef _root_.Address} (hmem : (r, x) ∈ t.bound.toList)
    (hres : Reader.resolve store x = some ref)
    (huniq : ∀ e ∈ t.bound.toList, Reader.resolve store e.2 = some ref → e.1 = r) :
    (Reader.bindingsOf (md := md) store t).names[ref]? = some (roleKey r) := by
  unfold Reader.bindingsOf
  dsimp only
  rw [← Array.foldl_toList]
  refine foldl_bind_names _ ?_ ?_ hres _ _ huniq (Or.inl (by simp)) (Or.inl hmem)
  · intro m p hp
    obtain ⟨r', a'⟩ := p
    simp only at hp ⊢
    simp only [hp]
  · intro m p ref' hp
    obtain ⟨r', a'⟩ := p
    simp only at hp ⊢
    simp only [hp]

/-- **A role-bound record of a silent kind is read to one silent declaration**, in any reader
context whose role map is `bindingsOf` of its store (as `contextWith`, hence `streamContext`,
builds it): `readRecord_silent` with the key from `bindingsOf_names`. -/
theorem readRecord_silent_bound {cx : Reader.Ctx md} {t : RoleTable}
    (hroles : cx.roles = Reader.bindingsOf cx.store t) {st : Reader.State md}
    {owner : _root_.Address} {c : _root_.Ixon.Constant} {r : Role} {rd : Reader.Read md}
    (hk : SilentKind r c) (hmem : (r, owner) ∈ t.bound.toList)
    (hres : Reader.resolve cx.store owner = some (.member owner 0))
    (huniq : ∀ e ∈ t.bound.toList, Reader.resolve cx.store e.2 = some (.member owner 0) →
      e.1 = r)
    (h : Reader.readRecord cx st owner c = .ok rd) :
    ∃ d, rd.decls = #[d] ∧ SilentDecl d := by
  have hkey : cx.memberKey (.member owner 0) = .ok (roleKey r) :=
    Reader.Ctx.memberKey_of_role (by rw [hroles]; exact bindingsOf_names hmem hres huniq)
  exact readRecord_silent hk hkey h

/-- `streamContext`'s role map is `bindingsOf` of its store. -/
theorem streamContext_roles (hash : ByteArray → _root_.Address) (t : RoleTable)
    (pre : Reader.Prelude .anon) (constants : List (_root_.Address × _root_.Ixon.Constant))
    (blobs : Ix.Kernel.Ingress.Blobs)
    (hint : ConstRef _root_.Address → Option ReducibilityHint) :
    (Ix.Kernel.Admission.streamContext hash t pre constants blobs hint).roles =
      Reader.bindingsOf (Ix.Kernel.Admission.streamContext hash t pre constants blobs hint).store
        t := rfl

theorem option_bind_eq_some {α β : Type} {o : Option α} {f : α → Option β} {v : β}
    (h : o.bind f = some v) : ∃ a, o = some a ∧ f a = some v := by
  cases o with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

/-- **Only a singleton's own address resolves to its member**: a projection resolves to a member
of a block record, and a block record is no singleton. -/
theorem resolve_eq_member_singleton {store : Reader.Store} {x a : _root_.Address}
    {c : _root_.Ixon.Constant} (hx : store x = some c)
    (hnot : ∀ ms, c.info ≠ .muts ms)
    (h : Reader.resolve store a = some (.member x 0)) : a = x := by
  unfold Reader.resolve at h
  cases hs : store a with
  | none => simp [hs] at h
  | some ca =>
    simp only [hs, Option.bind_eq_bind, Option.bind_some] at h
    unfold Reader.resolveSource at h
    cases hi : ca.info with
    | defn _ => simp only [hi, Option.some.injEq, ConstRef.member.injEq] at h; exact h.1
    | recr _ => simp only [hi, Option.some.injEq, ConstRef.member.injEq] at h; exact h.1
    | axio _ => simp only [hi, Option.some.injEq, ConstRef.member.injEq] at h; exact h.1
    | quot _ => simp only [hi, Option.some.injEq, ConstRef.member.injEq] at h; exact h.1
    | muts _ => simp [hi] at h
    | dPrj p =>
      simp only [hi, Option.bind_eq_bind] at h
      obtain ⟨_, -, h1⟩ := option_bind_eq_some h
      try dsimp only at h1
      obtain ⟨cb, hcb, h2⟩ := option_bind_eq_some h1
      try dsimp only at h2
      cases hci : cb.info with
      | muts ms =>
        rw [hci] at h2
        try dsimp only at h2
        obtain ⟨m, -, h3⟩ := option_bind_eq_some h2
        try dsimp only at h3
        cases m <;> simp at h3
        rw [← h3.1, hcb] at hx
        cases hx
        exact absurd hci (hnot ms)
      | _ => rw [hci] at h2; simp at h2
    | iPrj p =>
      simp only [hi, Option.bind_eq_bind] at h
      obtain ⟨_, -, h1⟩ := option_bind_eq_some h
      try dsimp only at h1
      obtain ⟨cb, hcb, h2⟩ := option_bind_eq_some h1
      try dsimp only at h2
      cases hci : cb.info with
      | muts ms =>
        rw [hci] at h2
        try dsimp only at h2
        obtain ⟨m, -, h3⟩ := option_bind_eq_some h2
        try dsimp only at h3
        cases m <;> simp at h3
        rw [← h3.1, hcb] at hx
        cases hx
        exact absurd hci (hnot ms)
      | _ => rw [hci] at h2; simp at h2
    | rPrj p =>
      simp only [hi, Option.bind_eq_bind] at h
      obtain ⟨_, -, h1⟩ := option_bind_eq_some h
      try dsimp only at h1
      obtain ⟨cb, hcb, h2⟩ := option_bind_eq_some h1
      try dsimp only at h2
      cases hci : cb.info with
      | muts ms =>
        rw [hci] at h2
        try dsimp only at h2
        obtain ⟨m, -, h3⟩ := option_bind_eq_some h2
        try dsimp only at h3
        cases m <;> simp at h3
        rw [← h3.1, hcb] at hx
        cases hx
        exact absurd hci (hnot ms)
      | _ => rw [hci] at h2; simp at h2
    | cPrj p =>
      simp only [hi, Option.bind_eq_bind] at h
      obtain ⟨_, -, h1⟩ := option_bind_eq_some h
      try dsimp only at h1
      obtain ⟨cb, -, h2⟩ := option_bind_eq_some h1
      try dsimp only at h2
      cases hci : cb.info with
      | muts ms =>
        rw [hci] at h2
        try dsimp only at h2
        obtain ⟨m, -, h3⟩ := option_bind_eq_some h2
        try dsimp only at h3
        cases m with
        | indc ind =>
          try dsimp only at h3
          obtain ⟨_, -, h4⟩ := option_bind_eq_some h3
          try dsimp only at h4
          obtain ⟨_, -, h5⟩ := option_bind_eq_some h4
          try dsimp only at h5
          simp at h5
        | _ => simp at h3
      | _ => rw [hci] at h2; simp at h2

/-- **The uniqueness `bindingsOf_names` asks for, from the table and the store**: at a
well-formed table (no address bound twice, `RoleTable.check_nodup`), every binding that resolves
to a non-block record's member at `x`, bound to `r`, is `r`'s. -/
theorem bound_unique {store : Reader.Store} {t : RoleTable} (ht : t.check = .ok ())
    {r : Role} {x : _root_.Address} {c : _root_.Ixon.Constant} (hmem : (r, x) ∈ t.bound.toList)
    (hx : store x = some c) (hnot : ∀ ms, c.info ≠ .muts ms) :
    ∀ e ∈ t.bound.toList, Reader.resolve store e.2 = some (.member x 0) → e.1 = r := by
  intro e he hres
  have hex : e.2 = x := resolve_eq_member_singleton hx hnot hres
  have := RoleTable.eq_of_nodup_map_snd (RoleTable.check_nodup ht).2 he hmem hex
  rw [this]

/-- A table's `addressOf?` is one of its bindings. -/
theorem mem_bound_of_addressOf? {t : RoleTable} {r : Role} {x : _root_.Address}
    (h : t.addressOf? r = some x) : (r, x) ∈ t.bound.toList := by
  unfold RoleTable.addressOf? at h
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  have hp1 : p.1 = r := by
    have := Array.find?_some hp
    simpa using this
  have hm := Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some hp)
  rw [← hp1]
  exact hm

/-- **A record of a silent kind, bound to its role by a well-formed table, is read to one silent
declaration**, in any reader context whose role map is `bindingsOf` of its store
(`streamContext_roles`) and whose store holds the record at its address: `readRecord_silent_bound`
with the uniqueness from the table (`bound_unique`). -/
theorem readRecord_silent_of_table {cx : Reader.Ctx md} {t : RoleTable} (ht : t.check = .ok ())
    (hroles : cx.roles = Reader.bindingsOf cx.store t) {st : Reader.State md}
    {owner : _root_.Address} {c : _root_.Ixon.Constant} {r : Role} {rd : Reader.Read md}
    (hk : SilentKind r c) (hbind : t.addressOf? r = some owner)
    (hstore : cx.store owner = some c) (h : Reader.readRecord cx st owner c = .ok rd) :
    ∃ d, rd.decls = #[d] ∧ SilentDecl d := by
  have hnot : ∀ ms, c.info ≠ .muts ms := by
    intro ms hm
    rcases hk with ⟨-, a, ha, -⟩ | ⟨-, d, hd, -⟩
    · rw [ha] at hm; cases hm
    · rw [hd] at hm; cases hm
  have hres : Reader.resolve cx.store owner = some (.member owner 0) := by
    unfold Reader.resolve
    rw [hstore]
    rcases hk with ⟨-, a, ha, -⟩ | ⟨-, d, hd, -⟩
    · simp [Reader.resolveSource, ha]
    · simp [Reader.resolveSource, hd]
  have hmem := mem_bound_of_addressOf? hbind
  exact readRecord_silent_bound hroles hk hmem hres (bound_unique ht hmem hstore hnot) h

end IxCC.Argument

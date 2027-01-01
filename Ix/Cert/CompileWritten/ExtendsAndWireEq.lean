import Ix.Cert.CompileWritten.LawfulAndMeta
import Ix.Cert.CompileCorrect

/-! # Finalization extension, wire equality, and `LiveChecks` soundness

Proves soundness of `finalizedExtendsAnon`, `finalizedExtends`,
`LiveChecks.envWireEqB` (`EnvWireEq`), `WrittenBytesSpecAt`/`WrittenBytesSpec`,
and `LiveChecks.finalizeExtendsCheck` (`FinalizedExtends`).
-/

namespace Ix.Cert

section LocalLawfulBEq

open scoped Ix.Cert.CompileWritten.LawfulBEq

/-! ## `finalizedExtendsAnon` and `finalizedExtends` soundness -/

/-- `lazyConstantPreserved` is reflexive on every `Ixon.LazyConstant`. -/
theorem lazyConstantPreserved_refl (lc : Ixon.LazyConstant) :
    Ix.CompileM.lazyConstantPreserved lc lc = true := by
  unfold Ix.CompileM.lazyConstantPreserved
  split <;> simp

/-- If `lazyConstantPreserved lc lc' = true`, then `lc'` has the exact same
`rawBytes` and decoded `get?` as `lc`. -/
theorem lazyConstantPreserved_sound {lc lc' : Ixon.LazyConstant}
    (h : Ix.CompileM.lazyConstantPreserved lc lc' = true) :
    lc'.rawBytes = lc.rawBytes ∧ lc'.get? = lc.get? := by
  unfold Ix.CompileM.lazyConstantPreserved at h
  split at h
  · rename_i hfast
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hfast
    rcases hfast with ⟨⟨⟨⟨hoff, hlen⟩, hc⟩, hc'⟩, hbuf⟩
    cases lc; cases lc'
    simp only at hoff hlen hc hc' hbuf
    subst hoff hlen hc hc' hbuf
    exact ⟨rfl, rfl⟩
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1.symm, h.2.symm⟩

/-- Anonymous extension relation: `artifact` preserves every constant (address,
`rawBytes`, and decoded `get?`), blob, reducibility hint, `main`, `assumptions`
membership, and pre-existing `roleBinding` of `ixe`. -/
structure ExtendsAnon (ixe artifact : Ixon.Env) : Prop where
  consts : ∀ a lc, ixe.consts.get? a = some lc →
    ∃ lc', artifact.consts.get? a = some lc' ∧ lc'.rawBytes = lc.rawBytes ∧ lc'.get? = lc.get?
  blobs : ∀ a b, ixe.blobs.get? a = some b → artifact.blobs.get? a = some b
  anonHints : ∀ a h, ixe.anonHints.get? a = some h → artifact.anonHints.get? a = some h
  main : artifact.main = ixe.main
  assumptions : ∀ a, artifact.assumptions.contains a = ixe.assumptions.contains a
  roleBinding : ∀ b, ixe.roleBinding = some b → artifact.roleBinding = some b

/-- Named extension relation: `ExtendsAnon` plus exact preservation of every
published `(name, named)` entry's structural key and address in `named`. -/
structure Extends (ixe artifact : Ixon.Env) : Prop extends ExtendsAnon ixe artifact where
  namedMem : ∀ n d, (n, d) ∈ ixe.named.toList →
    ∃ d', (n, d') ∈ artifact.named.toList ∧ d'.addr = d.addr
  namedGet : ∀ n d, ixe.named.get? n = some d →
    ∃ d', artifact.named.get? n = some d' ∧ d'.addr = d.addr

theorem ExtendsAnon.trans {a b c : Ixon.Env}
    (hab : ExtendsAnon a b) (hbc : ExtendsAnon b c) : ExtendsAnon a c where
  consts addr lc h := by
    obtain ⟨lc', hb, hr, hg⟩ := hab.consts addr lc h
    obtain ⟨lc'', hc, hr', hg'⟩ := hbc.consts addr lc' hb
    exact ⟨lc'', hc, hr'.trans hr, hg'.trans hg⟩
  blobs addr bytes h := hbc.blobs addr bytes (hab.blobs addr bytes h)
  anonHints addr hint h := hbc.anonHints addr hint (hab.anonHints addr hint h)
  main := hbc.main.trans hab.main
  assumptions addr := (hbc.assumptions addr).trans (hab.assumptions addr)
  roleBinding rb h := hbc.roleBinding rb (hab.roleBinding rb h)

theorem ExtendsAnon.contains_const {ixe artifact : Ixon.Env} (h : ExtendsAnon ixe artifact)
    {a : Address} (hc : ixe.consts.contains a = true) : artifact.consts.contains a = true := by
  rw [Std.HashMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists] at hc ⊢
  obtain ⟨lc, hlc⟩ := hc
  obtain ⟨lc', hlc', -, -⟩ := h.consts a lc (by rwa [Std.HashMap.get?_eq_getElem?])
  rw [Std.HashMap.get?_eq_getElem?] at hlc'
  exact ⟨lc', hlc'⟩

theorem ExtendsAnon.recordAt_eq {ixe artifact : Ixon.Env} (h : ExtendsAnon ixe artifact)
    {a : Address} {lc : Ixon.LazyConstant} (hlc : ixe.consts.get? a = some lc) :
    recordAt artifact a = recordAt ixe a := by
  obtain ⟨lc', hlc', -, hget⟩ := h.consts a lc hlc
  unfold recordAt
  rw [hlc, hlc']
  exact hget

theorem ExtendsAnon.recordsOf_eq {ixe artifact : Ixon.Env} (h : ExtendsAnon ixe artifact)
    {order : List Address} (hdom : ∀ a ∈ order, ixe.consts.contains a = true) :
    recordsOf artifact order = recordsOf ixe order := by
  unfold recordsOf
  induction order with
  | nil => rfl
  | cons a rest ih =>
    have ha := hdom a List.mem_cons_self
    rw [Std.HashMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists] at ha
    obtain ⟨lc, hlc⟩ := ha
    have hlc' : ixe.consts.get? a = some lc := by rwa [Std.HashMap.get?_eq_getElem?]
    obtain ⟨lcA, hlcA, hraw, -⟩ := h.consts a lc hlc'
    simp only [List.filterMap_cons, hlc', hlcA, hraw, Option.map_some]
    exact congrArg _ (ih fun x hx => hdom x (List.mem_cons_of_mem _ hx))

private theorem usedBlobs_foldl_eq {ixe artifact : Ixon.Env} (h : ExtendsAnon ixe artifact) :
    ∀ (order : List Address) (s : Std.HashSet Address),
      (∀ a ∈ order, ixe.consts.contains a = true) →
      order.foldl (fun s a => match recordAt artifact a with
        | some c => c.refs.foldl (fun acc x => acc.insert x) s | none => s) s =
      order.foldl (fun s a => match recordAt ixe a with
        | some c => c.refs.foldl (fun acc x => acc.insert x) s | none => s) s
  | [], _, _ => rfl
  | a :: rest, s, hdom => by
    have ha := hdom a List.mem_cons_self
    rw [Std.HashMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists] at ha
    obtain ⟨lc, hlc⟩ := ha
    rw [List.foldl_cons, List.foldl_cons,
      h.recordAt_eq (by rwa [Std.HashMap.get?_eq_getElem?] : ixe.consts.get? a = some lc)]
    exact usedBlobs_foldl_eq h rest _ fun x hx => hdom x (List.mem_cons_of_mem _ hx)

theorem ExtendsAnon.blobsOf_subset {ixe artifact : Ixon.Env} (h : ExtendsAnon ixe artifact)
    {order : List Address} (hdom : ∀ a ∈ order, ixe.consts.contains a = true)
    {a : Address} {b : ByteArray} (hm : (a, b) ∈ blobsOf ixe order) :
    artifact.blobs.get? a = some b ∧ (a, b) ∈ blobsOf artifact order := by
  unfold blobsOf at hm ⊢
  rw [List.mem_filter] at hm ⊢
  have hget : ixe.blobs.get? a = some b := by
    rw [Std.HashMap.get?_eq_getElem?]
    exact Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hm.1
  have hgetA := h.blobs a b hget
  refine ⟨hgetA, ?_, ?_⟩
  · apply Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr
    rwa [← Std.HashMap.get?_eq_getElem?]
  · exact (congrArg (fun s => s.contains a) (usedBlobs_foldl_eq h order ∅ hdom)).trans hm.2

theorem Extends.published {ixe artifact : Ixon.Env} {sub : Ix.Environment}
    (h : Extends ixe artifact) (hp : Published ixe sub) : Published artifact sub := by
  intro n ci hn
  obtain ⟨d, hd⟩ := hp n ci hn
  obtain ⟨d', hd', -⟩ := h.namedGet n d hd
  exact ⟨d', hd'⟩

theorem Extends.seed_subset {ixe artifact : Ixon.Env} {sub : Ix.Environment}
    (h : Extends ixe artifact) {a : Address} (hs : Seed ixe sub a) : Seed artifact sub a := by
  obtain ⟨n, ci, d, hci, hd, rfl⟩ := hs
  obtain ⟨d', hd', haddr⟩ := h.namedGet n d hd
  exact ⟨n, ci, d', hci, hd', haddr⟩

/-- **Soundness of `finalizedExtendsAnon`**. -/
theorem finalizedExtendsAnon_sound {ixe artifact : Ixon.Env}
    (h : Ix.CompileM.finalizedExtendsAnon ixe artifact = true) :
    ExtendsAnon ixe artifact := by
  unfold Ix.CompileM.finalizedExtendsAnon at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hConsts, hBlobs⟩, hHints⟩, hMain⟩, hAss1⟩, hAss2⟩, hRB⟩
  refine ⟨?_, ?_, ?_, beq_iff_eq.mp hMain, ?_, ?_⟩
  · intro a lc hlc
    have hmem : (a, lc) ∈ ixe.consts.toList :=
      Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr (by rwa [← Std.HashMap.get?_eq_getElem?])
    have hc := hConsts (a, lc) hmem
    rw [Std.HashMap.get?_eq_getElem?] at hc
    cases hA : artifact.consts[a]? with
    | none => rw [hA] at hc; cases hc
    | some lc' =>
      rw [hA] at hc
      exact ⟨lc', by rwa [Std.HashMap.get?_eq_getElem?], lazyConstantPreserved_sound hc⟩
  · intro a b hb
    have hmem : (a, b) ∈ ixe.blobs.toList :=
      Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr (by rwa [← Std.HashMap.get?_eq_getElem?])
    exact beq_iff_eq.mp (hBlobs (a, b) hmem)
  · intro a hint hh
    have hmem : (a, hint) ∈ ixe.anonHints.toList :=
      Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr (by rwa [← Std.HashMap.get?_eq_getElem?])
    exact beq_iff_eq.mp (hHints (a, hint) hmem)
  · intro a
    cases ha : ixe.assumptions.contains a with
    | true =>
      exact hAss1 a (Std.HashSet.mem_toList.mpr (Std.HashSet.mem_iff_contains.mpr ha))
    | false =>
      cases hb : artifact.assumptions.contains a with
      | false => rfl
      | true =>
        have hmem := hAss2 a (Std.HashSet.mem_toList.mpr (Std.HashSet.mem_iff_contains.mpr hb))
        rw [hmem] at ha
        cases ha
  · intro b hb
    rw [hb] at hRB
    exact beq_iff_eq.mp hRB

/-- **Soundness of `finalizedExtends`**. -/
theorem finalizedExtends_sound {ixe artifact : Ixon.Env}
    (h : Ix.CompileM.finalizedExtends ixe artifact = true) :
    Extends ixe artifact := by
  unfold Ix.CompileM.finalizedExtends at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hAnon, hNamed⟩ := h
  have hMem : ∀ n d, (n, d) ∈ ixe.named.toList →
      ∃ d', (n, d') ∈ artifact.named.toList ∧ d'.addr = d.addr := by
    intro n d hnd
    have hc := hNamed (n, d) hnd
    rw [Std.HashMap.get?_eq_getElem?] at hc
    cases hk : artifact.named.getKey? n with
    | none => rw [hk] at hc; cases hc
    | some k =>
      cases hd : artifact.named[n]? with
      | none => rw [hk, hd] at hc; cases hc
      | some d' =>
        rw [hk, hd] at hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        have hkn : k = n := Ix.Name.beqRaw_iff.mp hc.1
        subst hkn
        exact ⟨d', Std.HashMap.mem_toList_iff_getKey?_eq_some_and_getElem?_eq_some.mpr ⟨hk, hd⟩, hc.2⟩
  refine { toExtendsAnon := finalizedExtendsAnon_sound hAnon, namedMem := hMem, namedGet := ?_ }
  intro n d hnd
  obtain ⟨k, hnk, hmem⟩ :=
    Std.HashMap.getElem?_eq_some_iff_exists_beq_and_mem_toList.mp
      (by rwa [← Std.HashMap.get?_eq_getElem?] : ixe.named[n]? = some d)
  obtain ⟨d', hmem', haddr⟩ := hMem k d hmem
  have hget : artifact.named[n]? = some d' :=
    Std.HashMap.getElem?_eq_some_iff_exists_beq_and_mem_toList.mpr ⟨k, hnk, hmem'⟩
  rw [Std.HashMap.get?_eq_getElem?]
  exact ⟨d', hget, haddr⟩

/-- `finalizedExtendsAnon` is transitive. -/
theorem finalizedExtendsAnon_trans {a b c : Ixon.Env}
    (hab : Ix.CompileM.finalizedExtendsAnon a b = true)
    (hbc : Ix.CompileM.finalizedExtendsAnon b c = true) :
    Ix.CompileM.finalizedExtendsAnon a c = true := by
  have h12 := (finalizedExtendsAnon_sound hab).trans (finalizedExtendsAnon_sound hbc)
  unfold Ix.CompileM.finalizedExtendsAnon
  simp only [Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, beq_iff_eq.mpr h12.main⟩, ?_⟩, ?_⟩, ?_⟩
  · intro ⟨addr, lc⟩ hmem
    have hget : a.consts.get? addr = some lc := by
      rw [Std.HashMap.get?_eq_getElem?]
      exact Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hmem
    obtain ⟨lc'', hget'', hraw, hdec⟩ := h12.consts addr lc hget
    dsimp only
    rw [hget'']
    dsimp only
    unfold Ix.CompileM.lazyConstantPreserved
    split
    · rfl
    · simp only [Bool.and_eq_true, beq_iff_eq]
      exact ⟨hraw.symm, hdec.symm⟩
  · intro ⟨addr, bs⟩ hmem
    have hget : a.blobs.get? addr = some bs := by
      rw [Std.HashMap.get?_eq_getElem?]
      exact Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hmem
    exact beq_iff_eq.mpr (h12.blobs addr bs hget)
  · intro ⟨addr, hint⟩ hmem
    have hget : a.anonHints.get? addr = some hint := by
      rw [Std.HashMap.get?_eq_getElem?]
      exact Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hmem
    exact beq_iff_eq.mpr (h12.anonHints addr hint hget)
  · intro addr hmem
    have ha : a.assumptions.contains addr = true :=
      Std.HashSet.mem_iff_contains.mp (Std.HashSet.mem_toList.mp hmem)
    rw [h12.assumptions addr, ha]
  · intro addr hmem
    have hc : c.assumptions.contains addr = true :=
      Std.HashSet.mem_iff_contains.mp (Std.HashSet.mem_toList.mp hmem)
    rw [← h12.assumptions addr, hc]
  · cases hrb : a.roleBinding with
    | none => rfl
    | some rb => exact beq_iff_eq.mpr (h12.roleBinding rb hrb)

/-! ## `envWireEqB` soundness (`EnvWireEq`) -/

private theorem nodup_subset_perm_of_eq_length {α : Type} :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length = l₂.length → l₁.Perm l₂ := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ _ _ hlen
    cases l₂ with
    | nil => exact .nil
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    intro l₂ hnd hsub hlen
    have ⟨hxnot, hxs⟩ := List.nodup_cons.mp hnd
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem (hsub x List.mem_cons_self)
    have hsub' : ∀ z ∈ xs, z ∈ pre ++ post := by
      intro z hz
      have hmem := hsub z (List.mem_cons_of_mem _ hz)
      simp only [List.mem_append, List.mem_cons] at hmem ⊢
      rcases hmem with hp | rfl | hq
      · exact .inl hp
      · exact absurd hz hxnot
      · exact .inr hq
    have hlen' : xs.length = (pre ++ post).length := by
      simp only [List.length_cons, List.length_append] at hlen ⊢
      omega
    exact (List.Perm.cons x (ih hxs hsub' hlen')).trans List.perm_middle.symm

private theorem pairwise_bne_nodup {α : Type} [BEq α] [ReflBEq α] {l : List α}
    (hp : l.Pairwise (fun a b => (a == b) = false)) : l.Nodup := by
  induction hp with
  | nil => exact .nil
  | @cons a l hrel _ ih =>
    refine List.nodup_cons.mpr ⟨?_, ih⟩
    intro hmem
    have hne := hrel a hmem
    rw [beq_self_eq_true] at hne
    cases hne

private theorem pairwise_fst_bne_nodup {K V : Type} [BEq K] [ReflBEq K] {l : List (K × V)}
    (hp : l.Pairwise (fun a b => (a.1 == b.1) = false)) : l.Nodup := by
  induction hp with
  | nil => exact .nil
  | @cons a l hrel _ ih =>
    refine List.nodup_cons.mpr ⟨?_, ih⟩
    intro hmem
    have hne := hrel a hmem
    rw [beq_self_eq_true] at hne
    cases hne

private theorem hashMap_toList_nodup {K V : Type} [BEq K] [Hashable K] [EquivBEq K]
    [LawfulHashable K] (m : Std.HashMap K V) : m.toList.Nodup :=
  pairwise_fst_bne_nodup (by simpa [bne] using m.distinct_keys_toList)

private theorem hashMap_addr_ext {V : Type} {m₁ m₂ : Std.HashMap Address V}
    (hsize : m₁.size = m₂.size)
    (hsub : ∀ k v, (k, v) ∈ m₁.toList → m₂.get? k = some v) :
    ∀ k, m₂.get? k = m₁.get? k := by
  have hmem : ∀ p ∈ m₁.toList, p ∈ m₂.toList := by
    intro ⟨k, v⟩ hp
    have hget := hsub k v hp
    rw [Std.HashMap.get?_eq_getElem?] at hget
    exact Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hget
  have hlen : m₁.toList.length = m₂.toList.length := by
    rw [Std.HashMap.length_toList, Std.HashMap.length_toList, hsize]
  have hperm : m₁.toList.Perm m₂.toList :=
    nodup_subset_perm_of_eq_length (hashMap_toList_nodup m₁) hmem hlen
  intro k
  cases h1 : m₁.get? k with
  | some v =>
    have hp : (k, v) ∈ m₁.toList :=
      Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr (by rwa [← Std.HashMap.get?_eq_getElem?])
    exact hsub k v hp
  | none =>
    cases h2 : m₂.get? k with
    | none => rfl
    | some v =>
      have hp2 : (k, v) ∈ m₂.toList :=
        Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr (by rwa [← Std.HashMap.get?_eq_getElem?])
      have hp1 : (k, v) ∈ m₁.toList := hperm.mem_iff.mpr hp2
      have h1' : m₁.get? k = some v := by
        rw [Std.HashMap.get?_eq_getElem?]
        exact Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hp1
      rw [h1] at h1'; cases h1'

/-- Exact structural equality of every wire-serialized field of two `Ixon.Env`s:
constants (`rawBytes` and decoded `get?`), `blobs`, `anonHints`, `names`,
`named` (keys and entries), `comms`, `main`, `assumptions`, `roleBinding`, and
`envelopeVersion`. Unpacked from `Ix.CompileM.LiveChecks.envWireEqB` by
`envWireEqB_sound`. -/
structure EnvWireEq (a b : Ixon.Env) : Prop where
  constsRaw : ∀ addr,
    (b.consts.get? addr).map Ixon.LazyConstant.rawBytes =
      (a.consts.get? addr).map Ixon.LazyConstant.rawBytes
  constsGet : ∀ addr,
    (b.consts.get? addr).map Ixon.LazyConstant.get? =
      (a.consts.get? addr).map Ixon.LazyConstant.get?
  blobs : ∀ addr, b.blobs.get? addr = a.blobs.get? addr
  anonHints : ∀ addr, b.anonHints.get? addr = a.anonHints.get? addr
  names : ∀ addr, b.names.get? addr = a.names.get? addr
  namedKey : ∀ n, b.named.getKey? n = a.named.getKey? n
  named : ∀ n, b.named.get? n = a.named.get? n
  comms : ∀ addr, b.comms.get? addr = a.comms.get? addr
  main : b.main = a.main
  assumptions : ∀ addr, b.assumptions.contains addr = a.assumptions.contains addr
  roleBinding : b.roleBinding = a.roleBinding
  envelopeVersion : b.envelopeVersion = a.envelopeVersion

theorem EnvWireEq.recordAt_eq {a b : Ixon.Env} (h : EnvWireEq a b) (addr : Address) :
    recordAt b addr = recordAt a addr := by
  unfold recordAt
  have hg := h.constsGet addr
  cases ha : a.consts.get? addr <;> cases hb : b.consts.get? addr <;> simp_all

theorem EnvWireEq.toExtendsAnon {a b : Ixon.Env} (h : EnvWireEq a b) : ExtendsAnon a b where
  consts addr lc hlc := by
    have hr := h.constsRaw addr
    have hg := h.constsGet addr
    rw [hlc] at hr hg
    cases hb : b.consts.get? addr with
    | none => rw [hb] at hr; cases hr
    | some lc' =>
      rw [hb] at hr hg
      exact ⟨lc', rfl, Option.some.inj hr, Option.some.inj hg⟩
  blobs addr bs hbs := (h.blobs addr).trans hbs
  anonHints addr hint hh := (h.anonHints addr).trans hh
  main := h.main
  assumptions addr := h.assumptions addr
  roleBinding rb hrb := h.roleBinding.trans hrb

/-- **Soundness of `Ix.CompileM.LiveChecks.envWireEqB`**: unpacks the live
round-trip boolean check into exact structural `EnvWireEq a b`. -/
theorem envWireEqB_sound {a b : Ixon.Env}
    (h : Ix.CompileM.LiveChecks.envWireEqB a b = true) : EnvWireEq a b := by
  unfold Ix.CompileM.LiveChecks.envWireEqB at h
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hConstSz, hConsts⟩, hBlobSz⟩, hBlobs⟩, hHintSz⟩, hHints⟩,
    hNameSz⟩, hNames⟩, hNamedSz⟩, hNamed⟩, hCommSz⟩, hComms⟩, hMain⟩, hAssSz⟩, hAss⟩, hRB⟩, hEnvVer⟩
  -- 1. `consts`: equal key sets via cardinality + per-key `lazyConstantPreserved_sound`.
  have hConstKeysPerm : (a.consts.toList.map Prod.fst).Perm (b.consts.toList.map Prod.fst) := by
    have hnd : (a.consts.toList.map Prod.fst).Nodup :=
      pairwise_bne_nodup (List.pairwise_map.mpr (by simpa [bne] using a.consts.distinct_keys_toList))
    have hlen : (a.consts.toList.map Prod.fst).length = (b.consts.toList.map Prod.fst).length := by
      simp only [List.length_map, Std.HashMap.length_toList, hConstSz]
    refine nodup_subset_perm_of_eq_length hnd ?_ hlen
    intro k hk
    obtain ⟨⟨k', lc⟩, hp, rfl⟩ := List.mem_map.mp hk
    have hc := hConsts (k', lc) hp
    cases hb : b.consts.get? k' with
    | none => rw [hb] at hc; cases hc
    | some lc' =>
      have hp' : (k', lc') ∈ b.consts.toList :=
        Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr (by rwa [← Std.HashMap.get?_eq_getElem?])
      exact List.mem_map.mpr ⟨(k', lc'), hp', rfl⟩
  have hConstNone : ∀ addr, a.consts.get? addr = none → b.consts.get? addr = none := by
    intro addr ha
    cases hb : b.consts.get? addr with
    | none => rfl
    | some lc' =>
      have hmemB : addr ∈ b.consts.toList.map Prod.fst :=
        List.mem_map.mpr ⟨(addr, lc'),
          Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr (by rwa [← Std.HashMap.get?_eq_getElem?]), rfl⟩
      have hmemA : addr ∈ a.consts.toList.map Prod.fst := hConstKeysPerm.mem_iff.mpr hmemB
      obtain ⟨⟨k', lc⟩, hp, hkeq⟩ := List.mem_map.mp hmemA
      dsimp only at hkeq; subst hkeq
      have ha' : a.consts.get? k' = some lc := by
        rw [Std.HashMap.get?_eq_getElem?]
        exact Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hp
      rw [ha] at ha'; cases ha'
  have hConstsBoth : ∀ addr,
      (b.consts.get? addr).map Ixon.LazyConstant.rawBytes =
        (a.consts.get? addr).map Ixon.LazyConstant.rawBytes ∧
      (b.consts.get? addr).map Ixon.LazyConstant.get? =
        (a.consts.get? addr).map Ixon.LazyConstant.get? := by
    intro addr
    cases ha : a.consts.get? addr with
    | none => rw [hConstNone addr ha]; exact ⟨rfl, rfl⟩
    | some lc =>
      have hp : (addr, lc) ∈ a.consts.toList :=
        Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr (by rwa [← Std.HashMap.get?_eq_getElem?])
      have hc := hConsts (addr, lc) hp
      cases hb : b.consts.get? addr with
      | none => rw [hb] at hc; cases hc
      | some lc' =>
        rw [hb] at hc
        obtain ⟨hraw, hdec⟩ := lazyConstantPreserved_sound hc
        exact ⟨congrArg some hraw, congrArg some hdec⟩
  -- 2. `blobs`, `anonHints`, `names`, `comms` via `hashMap_addr_ext`.
  have hBlobsEq : ∀ addr, b.blobs.get? addr = a.blobs.get? addr :=
    hashMap_addr_ext hBlobSz fun k v hp => hBlobs (k, v) hp
  have hHintsEq : ∀ addr, b.anonHints.get? addr = a.anonHints.get? addr :=
    hashMap_addr_ext hHintSz fun k v hp => hHints (k, v) hp
  have hNamesEq : ∀ addr, b.names.get? addr = a.names.get? addr :=
    hashMap_addr_ext hNameSz fun k n hp => by
      have hc := hNames (k, n) hp
      cases hb : b.names.get? k with
      | none => rw [hb] at hc; cases hc
      | some n' => rw [hb] at hc; exact congrArg some (Ix.Name.beqRaw_iff.mp hc).symm
  have hCommsEq : ∀ addr, b.comms.get? addr = a.comms.get? addr :=
    hashMap_addr_ext hCommSz fun k v hp => hComms (k, v) hp
  -- 3. `named`: exact `toList` permutation (using `Ix.Name.beqRaw` + `LawfulBEq Ixon.Named`),
  -- yielding both `getKey?` and `get?` equality on every `Ix.Name`.
  have hNamedPerm : a.named.toList.Perm b.named.toList := by
    have hlen : a.named.toList.length = b.named.toList.length := by
      rw [Std.HashMap.length_toList, Std.HashMap.length_toList, hNamedSz]
    refine nodup_subset_perm_of_eq_length (hashMap_toList_nodup a.named) ?_ hlen
    intro ⟨k, d⟩ hp
    have hc := hNamed (k, d) hp
    rw [Std.HashMap.get?_eq_getElem?] at hc
    cases hk : b.named.getKey? k with
    | none => rw [hk] at hc; cases hc
    | some k' =>
      cases hd : b.named[k]? with
      | none => rw [hk, hd] at hc; cases hc
      | some d' =>
        rw [hk, hd] at hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        have hkk : k' = k := Ix.Name.beqRaw_iff.mp hc.1
        have hdd : d' = d := hc.2
        subst hkk hdd
        exact Std.HashMap.mem_toList_iff_getKey?_eq_some_and_getElem?_eq_some.mpr ⟨hk, hd⟩
  have hNamedGetEq : ∀ n, b.named.get? n = a.named.get? n := by
    intro n
    rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.get?_eq_getElem?]
    cases ha : a.named[n]? with
    | some d =>
      obtain ⟨k, hkn, hmem⟩ := Std.HashMap.getElem?_eq_some_iff_exists_beq_and_mem_toList.mp ha
      exact Std.HashMap.getElem?_eq_some_iff_exists_beq_and_mem_toList.mpr
        ⟨k, hkn, hNamedPerm.mem_iff.mp hmem⟩
    | none =>
      cases hb : b.named[n]? with
      | none => rfl
      | some d =>
        obtain ⟨k, hkn, hmem⟩ := Std.HashMap.getElem?_eq_some_iff_exists_beq_and_mem_toList.mp hb
        have ha' : a.named[n]? = some d :=
          Std.HashMap.getElem?_eq_some_iff_exists_beq_and_mem_toList.mpr
            ⟨k, hkn, hNamedPerm.mem_iff.mpr hmem⟩
        rw [ha] at ha'; cases ha'
  have hNamedKeyEq : ∀ n, b.named.getKey? n = a.named.getKey? n := by
    intro n
    have hkey_of_get : ∀ {m₁ m₂ : Std.HashMap Ix.Name Ixon.Named},
        (∀ p, p ∈ m₁.toList → p ∈ m₂.toList) →
        ∀ k, m₁.getKey? n = some k → m₂.getKey? n = some k := by
      intro m₁ m₂ hsub k hk
      have hcont : m₁.contains n = true := by
        rw [← Std.HashMap.isSome_getKey?_eq_contains, hk]; rfl
      have hisSome : m₁[n]?.isSome = true := by
        rwa [Std.HashMap.contains_eq_isSome_getElem?] at hcont
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hisSome
      obtain ⟨k', hk'n, hmem⟩ := Std.HashMap.getElem?_eq_some_iff_exists_beq_and_mem_toList.mp hd
      have hk1 : m₁.getKey? k' = some k' :=
        (Std.HashMap.mem_toList_iff_getKey?_eq_some_and_getElem?_eq_some.mp hmem).1
      have hkeq : m₁.getKey? n = some k' := (Std.HashMap.getKey?_congr hk'n).trans hk1
      rw [hk] at hkeq
      have hkk' : k = k' := Option.some.inj hkeq
      subst hkk'
      have hk2 : m₂.getKey? k = some k :=
        (Std.HashMap.mem_toList_iff_getKey?_eq_some_and_getElem?_eq_some.mp (hsub (k, d) hmem)).1
      exact (Std.HashMap.getKey?_congr hk'n).trans hk2
    cases ha : a.named.getKey? n with
    | some k => exact hkey_of_get (fun _ hp => hNamedPerm.mem_iff.mp hp) k ha
    | none =>
      cases hb : b.named.getKey? n with
      | none => rfl
      | some k =>
        have ha' := hkey_of_get (fun _ hp => hNamedPerm.mem_iff.mpr hp) k hb
        rw [ha] at ha'; cases ha'
  -- 4. `assumptions`: equal membership via cardinality + subset.
  have hAssPerm : a.assumptions.toList.Perm b.assumptions.toList := by
    have hnd : a.assumptions.toList.Nodup :=
      pairwise_bne_nodup (by simpa [bne] using Std.HashSet.distinct_toList (m := a.assumptions))
    have hlen : a.assumptions.toList.length = b.assumptions.toList.length := by
      rw [Std.HashSet.length_toList, Std.HashSet.length_toList, hAssSz]
    refine nodup_subset_perm_of_eq_length hnd ?_ hlen
    intro x hx
    exact Std.HashSet.mem_toList.mpr (Std.HashSet.mem_iff_contains.mpr (hAss x hx))
  have hAssEq : ∀ addr, b.assumptions.contains addr = a.assumptions.contains addr := by
    intro addr
    cases ha : a.assumptions.contains addr with
    | true =>
      have hx : addr ∈ a.assumptions.toList :=
        Std.HashSet.mem_toList.mpr (Std.HashSet.mem_iff_contains.mp ha)
      exact Std.HashSet.mem_iff_contains.mp (Std.HashSet.mem_toList.mp (hAssPerm.mem_iff.mp hx))
    | false =>
      cases hb : b.assumptions.contains addr with
      | false => rfl
      | true =>
        have hx : addr ∈ b.assumptions.toList :=
          Std.HashSet.mem_toList.mpr (Std.HashSet.mem_iff_contains.mp hb)
        have ha' : a.assumptions.contains addr = true :=
          Std.HashSet.mem_iff_contains.mp (Std.HashSet.mem_toList.mp (hAssPerm.mem_iff.mpr hx))
        rw [ha] at ha'; cases ha'
  exact {
    constsRaw := fun addr => (hConstsBoth addr).1
    constsGet := fun addr => (hConstsBoth addr).2
    blobs := hBlobsEq
    anonHints := hHintsEq
    names := hNamesEq
    namedKey := hNamedKeyEq
    named := hNamedGetEq
    comms := hCommsEq
    main := hMain.symm
    assumptions := hAssEq
    roleBinding := hRB.symm
    envelopeVersion := hEnvVer.symm
  }

end LocalLawfulBEq

/-! ## Written-artifact serialization specification and `compileWritten_sound` -/

/-- What `compileAndFinalize` establishes about the serialized `bytes` and
optional §7 circuit metadata on a `.done artifact bytes` result, anchored at an
explicit pre-`strip` artifact `preStrip` and metadata payload `cm?`. -/
def WrittenBytesSpecAt (preStrip : Ixon.Env) (cm? : Option Ixon.CircuitMeta)
    (out : Ix.CompileM.CertifiedOut) (modeCheck : Ix.CompileM.ModeChecker)
    (strip : Ixon.Env → Ixon.Env)
    (circuitMeta : Ix.CompileM.CertifiedOut → Ixon.Env → Except String (Option Ixon.CircuitMeta))
    (artifact : Ixon.Env) (bytes : ByteArray) : Prop :=
  circuitMeta out preStrip = .ok cm? ∧
  Ix.CompileM.validateFinalized out.annotated modeCheck preStrip cm? = .ok () ∧
  (out.annotated = true → ∃ msg, modeCheck preStrip = .ok msg) ∧
  artifact = strip preStrip ∧
  Ix.CompileM.finalizedExtendsAnon preStrip artifact = true ∧
  Ix.CompileM.checkCircuitMetaAnon artifact cm? = .ok () ∧
  Ixon.serEnvWithCircuitMeta artifact cm? = .ok bytes ∧
  match cm? with
  | none => Ixon.serEnv artifact = .ok bytes
  | some cm =>
    CircuitMetaValid preStrip cm ∧
    CircuitMetaValid artifact cm ∧
    (artifact.named.isEmpty = true → ∀ g ∈ cm.guesses, g.name = none) ∧
    ∃ envBytes sec,
      Ixon.serEnv artifact = .ok envBytes ∧
      Ixon.CircuitMeta.serSection cm = .ok sec ∧
      Ixon.runGetExact Ixon.CircuitMeta.getSection sec = .ok cm ∧
      bytes = envBytes ++ sec

/-- What `compileAndFinalize` establishes about the serialized `bytes` and
optional §7 circuit metadata on a `.done artifact bytes` result. -/
def WrittenBytesSpec (out : Ix.CompileM.CertifiedOut) (modeCheck : Ix.CompileM.ModeChecker)
    (strip : Ixon.Env → Ixon.Env)
    (circuitMeta : Ix.CompileM.CertifiedOut → Ixon.Env → Except String (Option Ixon.CircuitMeta))
    (artifact : Ixon.Env) (bytes : ByteArray) : Prop :=
  ∃ preStrip cm?,
    WrittenBytesSpecAt preStrip cm? out modeCheck strip circuitMeta artifact bytes

theorem writtenBytesSpecAt_of_done
    {out : Ix.CompileM.CertifiedOut} {modeCheck : Ix.CompileM.ModeChecker}
    {strip : Ixon.Env → Ixon.Env}
    {circuitMeta : Ix.CompileM.CertifiedOut → Ixon.Env → Except String (Option Ixon.CircuitMeta)}
    {preStrip artifact : Ixon.Env} {cm? : Option Ixon.CircuitMeta} {bytes : ByteArray}
    (hCm : circuitMeta out preStrip = .ok cm?)
    (hVal : Ix.CompileM.validateFinalized out.annotated modeCheck preStrip cm? = .ok ())
    (hStrip : artifact = strip preStrip)
    (hStripExt : Ix.CompileM.finalizedExtendsAnon preStrip artifact = true)
    (hAnon : Ix.CompileM.checkCircuitMetaAnon artifact cm? = .ok ())
    (hSer : Ixon.serEnvWithCircuitMeta artifact cm? = .ok bytes) :
    WrittenBytesSpecAt preStrip cm? out modeCheck strip circuitMeta artifact bytes := by
  obtain ⟨hMode, hMeta⟩ := validateFinalized_ok hVal
  refine ⟨hCm, hVal, hMode, hStrip, hStripExt, hAnon, hSer, ?_⟩
  cases cm? with
  | none => exact hSer
  | some cm =>
    have hcv := hMeta cm rfl
    have hcvArt : CircuitMetaValid artifact cm :=
      hcv.mono (fun _ hc => (finalizedExtendsAnon_sound hStripExt).contains_const hc)
    obtain ⟨envBytes, sec, hEnv, hSec, hBytes⟩ :=
      (serEnvWithCircuitMeta_some_iff artifact cm bytes).mp hSer
    obtain ⟨sec', hSec', hGet', -⟩ := hcv.roundTrip
    rw [hSec] at hSec'
    cases hSec'
    exact ⟨hcv, hcvArt, checkCircuitMetaAnon_ok hAnon, envBytes, sec, hEnv, hSec, hGet', hBytes⟩

theorem writtenBytesSpec_of_done
    {out : Ix.CompileM.CertifiedOut} {modeCheck : Ix.CompileM.ModeChecker}
    {strip : Ixon.Env → Ixon.Env}
    {circuitMeta : Ix.CompileM.CertifiedOut → Ixon.Env → Except String (Option Ixon.CircuitMeta)}
    {preStrip artifact : Ixon.Env} {cm? : Option Ixon.CircuitMeta} {bytes : ByteArray}
    (hCm : circuitMeta out preStrip = .ok cm?)
    (hVal : Ix.CompileM.validateFinalized out.annotated modeCheck preStrip cm? = .ok ())
    (hStrip : artifact = strip preStrip)
    (hStripExt : Ix.CompileM.finalizedExtendsAnon preStrip artifact = true)
    (hAnon : Ix.CompileM.checkCircuitMetaAnon artifact cm? = .ok ())
    (hSer : Ixon.serEnvWithCircuitMeta artifact cm? = .ok bytes) :
    WrittenBytesSpec out modeCheck strip circuitMeta artifact bytes :=
  ⟨preStrip, cm?, writtenBytesSpecAt_of_done hCm hVal hStrip hStripExt hAnon hSer⟩

/-! ## `LiveChecks` equivalence and `finalizeExtendsCheck` soundness -/

private theorem liveChecks_nameEq_eq : Ix.CompileM.LiveChecks.nameEq = nameEq := by
  funext a b
  induction a generalizing b with
  | anonymous h => cases b <;> simp [Ix.CompileM.LiveChecks.nameEq, nameEq]
  | str p s h ih => cases b <;> simp [Ix.CompileM.LiveChecks.nameEq, nameEq, ih]
  | num p i h ih => cases b <;> simp [Ix.CompileM.LiveChecks.nameEq, nameEq, ih]

private theorem liveChecks_hasStrLit_eq : Ix.CompileM.LiveChecks.hasStrLit = hasStrLit := by
  funext e
  induction e with
  | lit l _ => cases l <;> rfl
  | app f a _ ihf iha => simp only [Ix.CompileM.LiveChecks.hasStrLit, hasStrLit, ihf, iha]
  | lam _ t b _ _ iht ihb => simp only [Ix.CompileM.LiveChecks.hasStrLit, hasStrLit, iht, ihb]
  | forallE _ t b _ _ iht ihb => simp only [Ix.CompileM.LiveChecks.hasStrLit, hasStrLit, iht, ihb]
  | letE _ t v b _ _ iht ihv ihb => simp only [Ix.CompileM.LiveChecks.hasStrLit, hasStrLit, iht, ihv, ihb]
  | mdata _ e _ ih => simp only [Ix.CompileM.LiveChecks.hasStrLit, hasStrLit, ih]
  | proj _ _ e _ ih => simp only [Ix.CompileM.LiveChecks.hasStrLit, hasStrLit, ih]
  | _ => rfl

private theorem liveChecks_hasNatLit_eq : Ix.CompileM.LiveChecks.hasNatLit = hasNatLit := by
  funext e
  induction e with
  | lit l _ => cases l <;> rfl
  | app f a _ ihf iha => simp only [Ix.CompileM.LiveChecks.hasNatLit, hasNatLit, ihf, iha]
  | lam _ t b _ _ iht ihb => simp only [Ix.CompileM.LiveChecks.hasNatLit, hasNatLit, iht, ihb]
  | forallE _ t b _ _ iht ihb => simp only [Ix.CompileM.LiveChecks.hasNatLit, hasNatLit, iht, ihb]
  | letE _ t v b _ _ iht ihv ihb => simp only [Ix.CompileM.LiveChecks.hasNatLit, hasNatLit, iht, ihv, ihb]
  | mdata _ e _ ih => simp only [Ix.CompileM.LiveChecks.hasNatLit, hasNatLit, ih]
  | proj _ _ e _ ih => simp only [Ix.CompileM.LiveChecks.hasNatLit, hasNatLit, ih]
  | _ => rfl

private theorem liveChecks_literalSupport_eq :
    Ix.CompileM.LiveChecks.literalSupport = literalSupport := by
  funext ci
  unfold Ix.CompileM.LiveChecks.literalSupport literalSupport
  rw [liveChecks_hasStrLit_eq, liveChecks_hasNatLit_eq]
  rfl

private theorem liveChecks_dependencies_eq :
    Ix.CompileM.LiveChecks.dependencies = dependencies := by
  funext recursors ci
  unfold Ix.CompileM.LiveChecks.dependencies dependencies
  rw [liveChecks_literalSupport_eq, liveChecks_nameEq_eq]
  rfl

private theorem liveChecks_closureStep_eq :
    Ix.CompileM.LiveChecks.closureStep = closureStep := by
  funext env recursors s
  unfold Ix.CompileM.LiveChecks.closureStep closureStep
  rw [liveChecks_dependencies_eq]
  rfl

theorem liveChecks_closure_eq (env : Ix.Environment) (roots : List Ix.Name) :
    Ix.CompileM.LiveChecks.closure env roots = closure env roots := by
  unfold Ix.CompileM.LiveChecks.closure closure closureLoop
  rw [liveChecks_closureStep_eq]
  rfl

private theorem liveChecks_preludeAgreeB_eq :
    Ix.CompileM.LiveChecks.preludeAgreeB = PreludeAgree.preludeAgreeB := by
  funext preS preA
  unfold Ix.CompileM.LiveChecks.preludeAgreeB PreludeAgree.preludeAgreeB
  rfl

private theorem liveChecks_admitsOf_eq :
    Ix.CompileM.LiveChecks.admitsOf = RoleClosure.admitsOf := by
  funext bd; cases bd <;> rfl

private theorem liveChecks_defaultAdmits_eq :
    Ix.CompileM.LiveChecks.defaultAdmits = RoleClosure.defaultAdmits :=
  congrArg (fun f => f Ix.Kernel.Admission.defaultBinding) liveChecks_admitsOf_eq

private theorem liveChecks_preludeAgreesOf_eq :
    Ix.CompileM.LiveChecks.preludeAgreesOf = RoleClosure.preludeAgreesOf := by
  funext tbl
  cases tbl with
  | error _ => rfl
  | ok t =>
    dsimp only [Ix.CompileM.LiveChecks.preludeAgreesOf, RoleClosure.preludeAgreesOf,
      RoleClosure.agreesOfReadings]
    cases Ix.Kernel.Reader.preludeFor (md := .source) t with
    | error _ => rfl
    | ok preS =>
      cases Ix.Kernel.Reader.preludeFor (md := .anon) t with
      | error _ => rfl
      | ok preA =>
        have h : Ix.CompileM.LiveChecks.preludeAgreeB = PreludeAgree.preludeAgreeB :=
          liveChecks_preludeAgreeB_eq
        rw [h]

private theorem liveChecks_preludeAgrees_eq :
    Ix.CompileM.LiveChecks.preludeAgrees = RoleClosure.preludeAgrees :=
  congrArg (fun f => f Ix.Kernel.Reader.defaultTable) liveChecks_preludeAgreesOf_eq

theorem liveChecks_roleEvidenceCheck_eq :
    Ix.CompileM.LiveChecks.roleEvidenceCheck = RoleClosure.roleEvidenceCheck := by
  unfold Ix.CompileM.LiveChecks.roleEvidenceCheck RoleClosure.roleEvidenceCheck
  rw [liveChecks_defaultAdmits_eq, liveChecks_preludeAgrees_eq]
  have h1 : Ix.CompileM.LiveChecks.closureCheck = RoleClosure.closureCheck := rfl
  have h2 : Ix.CompileM.LiveChecks.preparedDefault = RoleClosure.preparedDefault := rfl
  have h3 : Ix.CompileM.LiveChecks.fallbackHashed = RoleClosure.fallbackHashed := rfl
  rw [h1, h2, h3]

private theorem liveChecks_recordOk_eq :
    Ix.CompileM.LiveChecks.recordOk = EvidenceCheck.recordOk := by
  funext ixe b full fb roles bound fbBlobs inReach rename a
  unfold Ix.CompileM.LiveChecks.recordOk EvidenceCheck.recordOk
  have hopt_eq : ∀ x y : Option Ixon.Constant, (x == y) = decide (x = y) := by
    intro x y
    by_cases h : x = y
    · subst h; simp [opt_const_beq_refl]
    · have hf : (x == y) = false := by
        cases hb : (x == y)
        · rfl
        · exact absurd (opt_const_eq_of_beq hb) h
      simp [h, hf]
  have hconst_eq : ∀ x y : Ixon.Constant, (x == y) = decide (x = y) := by
    intro x y
    by_cases h : x = y
    · subst h; simp [const_beq_refl]
    · have hf : (x == y) = false := by
        cases hb : (x == y)
        · rfl
        · exact absurd (const_eq_of_beq hb) h
      simp [h, hf]
  have hbr : Ix.CompileM.LiveChecks.bundleRecord b a = EvidenceCheck.bundleRecord b a := rfl
  have hrec : Ix.CompileM.LiveChecks.recordAt ixe a = recordAt ixe a := rfl
  have hty : Ix.CompileM.LiveChecks.typeOf b = EvidenceReading.typeOf b := rfl
  rw [hbr, hrec, hty]
  cases EvidenceCheck.bundleRecord b a with
  | none => rfl
  | some c =>
    dsimp only
    cases c.info with
    | defn d =>
      dsimp only
      simp only [hopt_eq, hconst_eq]
      cases recordAt ixe a with
      | none => rfl
      | some c' => dsimp only; rfl
    | _ => rfl

private theorem liveChecks_evidenceCheckB_eq :
    Ix.CompileM.LiveChecks.evidenceCheckB = EvidenceCheck.check := by
  funext ixe t b tA preA
  unfold Ix.CompileM.LiveChecks.evidenceCheckB EvidenceCheck.check
  rw [liveChecks_recordOk_eq]
  have hconst_eq : ∀ x y : Ixon.Constant, (x == y) = decide (x = y) := by
    intro x y
    by_cases h : x = y
    · subst h; simp [const_beq_refl]
    · have hf : (x == y) = false := by
        cases hb : (x == y)
        · rfl
        · exact absurd (const_eq_of_beq hb) h
      simp [h, hf]
  have htail : ∀ (xs : List (Address × Ixon.Constant)),
      xs.all (fun p =>
        match recordAt ixe p.1, EvidenceCheck.fallbackStore preA p.1 with
        | some c', some c => c' == c
        | _, _ => true) =
      xs.all (fun p =>
        match recordAt ixe p.1, EvidenceCheck.fallbackStore preA p.1 with
        | some c', some c => decide (c' = c)
        | _, _ => true) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.all_cons, ih]
      cases recordAt ixe p.1 <;> cases EvidenceCheck.fallbackStore preA p.1 <;> simp [hconst_eq]
  have hrecEq : Ix.CompileM.LiveChecks.recordAt = recordAt := rfl
  have hownEq : Ix.CompileM.LiveChecks.ownerOf = ownerOf := rfl
  have hgrEq : Ix.CompileM.LiveChecks.groundRoles = groundRoles := rfl
  have hfbEq : Ix.CompileM.LiveChecks.fallbackStore = EvidenceCheck.fallbackStore := rfl
  have hfsEq : Ix.CompileM.LiveChecks.fullStore = EvidenceCheck.fullStore := rfl
  have hrsEq : Ix.CompileM.LiveChecks.recordSuccs = EvidenceCheck.recordSuccs := by
    funext e a; unfold Ix.CompileM.LiveChecks.recordSuccs EvidenceCheck.recordSuccs
    rw [hrecEq, hownEq]
    cases recordAt e a <;> rfl
  have hrlEq : Ix.CompileM.LiveChecks.reachLoop = EvidenceCheck.reachLoop := by
    funext e fuel s fr
    induction fuel generalizing s fr with
    | zero => rfl
    | succ fuel ih =>
      unfold Ix.CompileM.LiveChecks.reachLoop EvidenceCheck.reachLoop
      have hst : Ix.CompileM.LiveChecks.reachStep e s fr = EvidenceCheck.reachStep e s fr := by
        unfold Ix.CompileM.LiveChecks.reachStep EvidenceCheck.reachStep; rw [hrsEq]
      rw [hst]
      split
      · rfl
      · exact ih _ _
  have hrdEq : Ix.CompileM.LiveChecks.reachSeeds = EvidenceCheck.reachSeeds := by
    funext e tbl ro a; unfold Ix.CompileM.LiveChecks.reachSeeds EvidenceCheck.reachSeeds
    rw [hgrEq]
  have hroEq : Ix.CompileM.LiveChecks.reachOf = EvidenceCheck.reachOf := by
    funext e tbl ro a; unfold Ix.CompileM.LiveChecks.reachOf EvidenceCheck.reachOf
    rw [hrdEq, hrlEq]
  have hpaEq : Ix.CompileM.LiveChecks.proofAddrs = EvidenceCheck.proofAddrs := rfl
  have hexEq : Ix.CompileM.LiveChecks.expectedOf = EvidenceCheck.expectedOf := rfl
  rw [hrecEq, hfbEq, hfsEq, hroEq, hpaEq, hexEq]
  have hpair : ∀ {x y z : Bool}, x = y → (z && x) = (z && y) := fun h => by rw [h]
  exact hpair (htail (preA.records ++ preA.evidence).toList)

private theorem liveChecks_evidenceCheckOf_eq (t : Ix.Kernel.RoleTable) (ixe : Ixon.Env) :
    (fun qb db => Ix.CompileM.LiveChecks.evidenceCheckOf qb db t ixe) =
    (fun qb db => EvidenceCheck.evidenceCheckOf qb db Ix.Kernel.Reader.preludeFor t ixe) := by
  funext qb db
  cases qb with
  | error _ => cases db <;> rfl
  | ok b =>
    cases db with
    | error _ => rfl
    | ok bd =>
      dsimp only [Ix.CompileM.LiveChecks.evidenceCheckOf, EvidenceCheck.evidenceCheckOf]
      generalize Ix.Kernel.Admission.admitBinding Address.admissionHash bd = adm
      cases adm with
      | error _ => rfl
      | ok tA =>
        dsimp only
        cases Ix.Kernel.Reader.preludeFor tA with
        | error _ => rfl
        | ok preA =>
          dsimp only
          rw [liveChecks_evidenceCheckB_eq]

private theorem liveChecks_evidenceCheck_eq (t : Ix.Kernel.RoleTable) (ixe : Ixon.Env) :
    Ix.CompileM.LiveChecks.evidenceCheck t ixe = EvidenceCheck.evidenceCheck t ixe :=
  congrFun (congrFun (liveChecks_evidenceCheckOf_eq t ixe) (Ix.RoleEvidence.quotientBundle ()))
    Ix.Kernel.Admission.defaultBinding

theorem liveChecks_artifactCheck_eq (t : Ix.Kernel.RoleTable) (ixe : Ixon.Env) :
    Ix.CompileM.LiveChecks.artifactCheck t ixe = artifactCheck t ixe := by
  unfold Ix.CompileM.LiveChecks.artifactCheck artifactCheck
  rw [liveChecks_evidenceCheck_eq]
  have h1 : Ix.CompileM.LiveChecks.publishedRolesBound t ixe = publishedRolesBound t ixe := rfl
  have h2 : Ix.CompileM.LiveChecks.publishedAgree ixe = publishedAgree ixe := rfl
  rw [h1, h2]

theorem liveChecks_aliasFiberAuditCheck_eq (ixe : Ixon.Env) (sub : Ix.Environment)
    (allowed : List (Ix.Name × Ix.Name)) :
    Ix.CompileM.LiveChecks.aliasFiberAuditCheck ixe sub allowed =
      aliasFiberAuditCheck ixe sub allowed := rfl

private theorem liveCheckStep_bind_ok {b : Bool} {msg : String} {k : Unit → Except String Unit}
    (h : (Ix.CompileM.LiveChecks.checkStep b msg >>= k) = .ok ()) : b = true ∧ k () = .ok () := by
  cases b with
  | false => simp [Ix.CompileM.LiveChecks.checkStep, bind, Except.bind] at h
  | true => simpa [Ix.CompileM.LiveChecks.checkStep, bind, Except.bind] using h

/-- Soundness of the `module`-visible `LiveChecks.finalizeExtendsCheck`:
yields `Ix.Cert.FinalizedExtends t ixe ixeFinal` identically to
`Ix.Cert.finalizeExtendsCheck_sound`. -/
theorem liveChecks_finalizeExtendsCheck_sound {t : Ix.Kernel.RoleTable} {ixe ixeFinal : Ixon.Env}
    (table : Ix.Kernel.Reader.defaultTable = .ok t)
    (h : Ix.CompileM.LiveChecks.finalizeExtendsCheck t ixe ixeFinal = .ok ()) :
    FinalizedExtends t ixe ixeFinal := by
  unfold Ix.CompileM.LiveChecks.finalizeExtendsCheck at h
  obtain ⟨h1, h⟩ := liveCheckStep_bind_ok h
  obtain ⟨h2, h⟩ := liveCheckStep_bind_ok h
  obtain ⟨h3, h⟩ := liveCheckStep_bind_ok h
  obtain ⟨h4, h⟩ := liveCheckStep_bind_ok h
  obtain ⟨h5a, h⟩ := liveCheckStep_bind_ok h
  obtain ⟨h5b, h⟩ := liveCheckStep_bind_ok h
  obtain ⟨h6a, h⟩ := liveCheckStep_bind_ok h
  obtain ⟨h6b, h⟩ := liveCheckStep_bind_ok h
  obtain ⟨h7a, h⟩ := liveCheckStep_bind_ok h
  obtain ⟨h7b, h⟩ := liveCheckStep_bind_ok h
  obtain ⟨h8a, h⟩ := liveCheckStep_bind_ok h
  obtain ⟨h8b, h⟩ := liveCheckStep_bind_ok h
  obtain ⟨h8c, h⟩ := liveCheckStep_bind_ok h
  obtain ⟨h9a, h⟩ := liveCheckStep_bind_ok h
  obtain ⟨h9b, h⟩ := liveCheckStep_bind_ok h
  obtain ⟨h9c, h⟩ := liveCheckStep_bind_ok h
  have hConsts : ∀ a lc, ixe.consts.get? a = some lc →
      ∃ lc', ixeFinal.consts.get? a = some lc' ∧ lc'.rawBytes = lc.rawBytes ∧ lc'.get? = lc.get? := by
    intro a lc hlk
    have hmem : (a, lc) ∈ ixe.consts.toList :=
      Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr (by rwa [← Std.HashMap.get?_eq_getElem?])
    have hi := List.all_eq_true.mp h1 (a, lc) hmem
    dsimp only at hi
    cases hlk' : ixeFinal.consts.get? a with
    | none => rw [hlk'] at hi; cases hi
    | some lc' =>
      rw [hlk'] at hi
      simp only [Bool.and_eq_true, beq_iff_eq] at hi
      exact ⟨lc', rfl, ByteArray.ext hi.1, opt_const_eq_of_beq hi.2⟩
  have hSeeds : ∀ n d, ixe.named.get? n = some d →
      ixeFinal.consts.contains d.addr = true → ixe.consts.contains d.addr = true := by
    intro n d hlk hcF
    obtain ⟨n', _, hmem⟩ := Std.HashMap.getElem?_eq_some_iff_exists_beq_and_mem_toList.mp
      (by rwa [← Std.HashMap.get?_eq_getElem?])
    have hi := List.all_eq_true.mp h2 (n', d) hmem
    simpa [hcF] using hi
  have hOwner : ∀ a c, recordAt ixe a = some c → ownerOf a c ≠ a →
      ixe.consts.contains (ownerOf a c) = true := by
    intro a c hrec hne
    unfold recordAt at hrec
    cases hlk : ixe.consts.get? a with
    | none => rw [hlk] at hrec; cases hrec
    | some lc =>
      rw [hlk] at hrec
      have hmem : (a, lc) ∈ ixe.consts.toList :=
        Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr (by rwa [← Std.HashMap.get?_eq_getElem?])
      have hi := List.all_eq_true.mp h3 (a, lc) hmem
      dsimp only at hi
      have hget : lc.get? = some c := hrec
      rw [hget] at hi
      simp only [Bool.or_eq_true, beq_iff_eq] at hi
      exact hi.resolve_left hne
  have hRefs : ∀ a c, recordAt ixe a = some c → ∀ b, c.refs.contains b = true →
      ixeFinal.consts.contains b = true → ixe.consts.contains b = true := by
    intro a c hrec b href hcF
    unfold recordAt at hrec
    cases hlk : ixe.consts.get? a with
    | none => rw [hlk] at hrec; cases hrec
    | some lc =>
      rw [hlk] at hrec
      have hmem : (a, lc) ∈ ixe.consts.toList :=
        Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr (by rwa [← Std.HashMap.get?_eq_getElem?])
      have hi := List.all_eq_true.mp h4 (a, lc) hmem
      dsimp only at hi
      have hget : lc.get? = some c := hrec
      rw [hget] at hi
      have hbi := List.all_eq_true.mp hi b (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp href))
      simpa [hcF] using hbi
  have hGround : ∀ a b, ixe.consts.contains a = true → GroundEdge ixeFinal a b → GroundEdge ixe a b := by
    intro a b ha hg
    obtain ⟨hbF, t', hdt, s, hs, hbr⟩ := hg
    rw [table] at hdt; cases hdt
    have hgrEq : ∀ r, Ix.CompileM.LiveChecks.groundRoles r = groundRoles r := fun _ => rfl
    have hlitEq : ∀ c, Ix.CompileM.LiveChecks.literalRoles c = literalRoles c := fun _ => rfl
    have hrecEq : ∀ e x, Ix.CompileM.LiveChecks.recordAt e x = recordAt e x := fun _ _ => rfl
    have hownEq : ∀ x c, Ix.CompileM.LiveChecks.ownerOf x c = ownerOf x c := fun _ _ => rfl
    have hbOrig : ixe.consts.contains b = true := by
      cases hbc : ixe.consts.contains b with
      | true => rfl
      | false =>
        have hsi := List.all_eq_true.mp h5b s (Ix.Kernel.Role.mem_all s)
        simp only [hs, hbF, hbc, Bool.not_false, Bool.and_self, ↓reduceIte, Bool.and_eq_true] at hsi
        rcases hbr with ⟨r, p, hrp, hgr, hpEq | ⟨c, hrecP, hown⟩⟩ | ⟨c, hrecA, hlit⟩
        · have hri := List.all_eq_true.mp hsi.1 r (Ix.Kernel.Role.mem_all r)
          have hgrB : (groundRoles r).contains s = true := List.elem_eq_true_of_mem hgr
          simp only [hgrEq, hgrB, ↓reduceIte, hrp, Bool.and_eq_true] at hri
          subst hpEq; rw [ha] at hri; cases hri.1
        · have hri := List.all_eq_true.mp hsi.1 r (Ix.Kernel.Role.mem_all r)
          have hgrB : (groundRoles r).contains s = true := List.elem_eq_true_of_mem hgr
          simp only [hgrEq, hgrB, ↓reduceIte, hrp, hrecEq, hrecP, hownEq, hown, ha, Bool.not_true, Bool.and_false] at hri
          cases hri
        · have hlcA : ∃ lc, ixe.consts.get? a = some lc := by
            rw [Std.HashMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists] at ha
            obtain ⟨lc, hlc⟩ := ha; exact ⟨lc, by rwa [Std.HashMap.get?_eq_getElem?]⟩
          obtain ⟨lc, hlc⟩ := hlcA
          obtain ⟨lcF, hlcF, _, hget⟩ := hConsts a lc hlc
          have hrecOrig : lc.get? = some c := by
            unfold recordAt at hrecA; rw [hlcF] at hrecA; exact hget.symm.trans hrecA
          have hmem : (a, lc) ∈ ixe.consts.toList :=
            Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr (by rwa [← Std.HashMap.get?_eq_getElem?])
          have hai := List.all_eq_true.mp hsi.2 (a, lc) hmem
          have hlitB : (literalRoles c).contains s = true := List.elem_eq_true_of_mem hlit
          simp only [hlitEq, hrecOrig, hlitB, Bool.not_true] at hai; cases hai
    refine ⟨hbOrig, t, table, s, hs, ?_⟩
    rcases hbr with ⟨r, p, hrp, hgr, hpEq | ⟨c, hrecP, hown⟩⟩ | ⟨c, hrecA, hlit⟩
    · exact Or.inl ⟨r, p, hrp, hgr, Or.inl hpEq⟩
    · have hpOrig : ixe.consts.contains p = true := by
        cases hpc : ixe.consts.contains p with
        | true => rfl
        | false =>
          unfold recordAt at hrecP
          cases hlkF : ixeFinal.consts.get? p with
          | none => rw [hlkF] at hrecP; cases hrecP
          | some lcF =>
            rw [hlkF] at hrecP
            have hmem : (p, lcF) ∈ ixeFinal.consts.toList :=
              Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr (by rwa [← Std.HashMap.get?_eq_getElem?])
            have hpi := List.all_eq_true.mp h5a (p, lcF) hmem
            have hget : lcF.get? = some c := hrecP
            simp only [hpc, Bool.false_eq_true, ↓reduceIte, hget, hownEq, hown, ha, Bool.not_true] at hpi
      have hlcP : ∃ lc, ixe.consts.get? p = some lc := by
        rw [Std.HashMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists] at hpOrig
        obtain ⟨lc, hlc⟩ := hpOrig; exact ⟨lc, by rwa [Std.HashMap.get?_eq_getElem?]⟩
      obtain ⟨lc, hlc⟩ := hlcP
      obtain ⟨lcF, hlcF, _, hget⟩ := hConsts p lc hlc
      have hrecOrig : recordAt ixe p = some c := by
        unfold recordAt at hrecP ⊢; rw [hlcF] at hrecP; rw [hlc]; exact hget.symm.trans hrecP
      exact Or.inl ⟨r, p, hrp, hgr, Or.inr ⟨c, hrecOrig, hown⟩⟩
    · have hlcA : ∃ lc, ixe.consts.get? a = some lc := by
        rw [Std.HashMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists] at ha
        obtain ⟨lc, hlc⟩ := ha; exact ⟨lc, by rwa [Std.HashMap.get?_eq_getElem?]⟩
      obtain ⟨lc, hlc⟩ := hlcA
      obtain ⟨lcF, hlcF, _, hget⟩ := hConsts a lc hlc
      have hrecOrig : recordAt ixe a = some c := by
        unfold recordAt at hrecA ⊢; rw [hlcF] at hrecA; rw [hlc]; exact hget.symm.trans hrecA
      exact Or.inr ⟨c, hrecOrig, hlit⟩
  have hRecs : ∀ a b, ixe.consts.contains a = true →
      (RecursorEdge ixeFinal a b ↔ RecursorEdge ixe a b) := by
    intro a b ha
    have hidxEq : ∀ e, Ix.CompileM.LiveChecks.artifactRecIndex e = artifactRecIndex e := fun _ => rfl
    constructor
    · rintro ⟨_, hne, shapeNew, hblk, r, hrMem, rfl⟩
      have hmem : (a, shapeNew) ∈ (artifactRecIndex ixeFinal).blocks.toList :=
        Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hblk
      have hai := List.all_eq_true.mp h6a (a, shapeNew) hmem
      simp only [ha, ↓reduceIte] at hai
      have hri := List.all_eq_true.mp hai r (Array.mem_toList_iff.mpr hrMem)
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at hri
      obtain ⟨hbc, hsh⟩ := hri.resolve_left hne
      rw [hidxEq] at hsh
      cases hshOld : (artifactRecIndex ixe).blocks[a]? with
      | none => rw [hshOld] at hsh; cases hsh
      | some shapeOld =>
        rw [hshOld] at hsh
        obtain ⟨r0, hr0Mem, hr0Eq⟩ := List.any_eq_true.mp hsh
        exact ⟨hbc, hne, shapeOld, hshOld, r0, Array.mem_toList_iff.mp hr0Mem, beq_iff_eq.mp hr0Eq⟩
    · rintro ⟨_, hne, shapeOld, hblk, r, hrMem, rfl⟩
      have hmem : (a, shapeOld) ∈ (artifactRecIndex ixe).blocks.toList :=
        Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hblk
      have hai := List.all_eq_true.mp h6b (a, shapeOld) hmem
      simp only [ha, ↓reduceIte] at hai
      have hri := List.all_eq_true.mp hai r (Array.mem_toList_iff.mpr hrMem)
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at hri
      obtain ⟨hbc, hsh⟩ := hri.resolve_left hne
      rw [hidxEq] at hsh
      cases hshNew : (artifactRecIndex ixeFinal).blocks[a]? with
      | none => rw [hshNew] at hsh; cases hsh
      | some shapeNew =>
        rw [hshNew] at hsh
        obtain ⟨r0, hr0Mem, hr0Eq⟩ := List.any_eq_true.mp hsh
        exact ⟨hbc, hne, shapeNew, hshNew, r0, Array.mem_toList_iff.mp hr0Mem, beq_iff_eq.mp hr0Eq⟩
  have hBlobsP : ∀ a bs, ixe.blobs.get? a = some bs → ixeFinal.blobs.get? a = some bs := by
    intro a bs hlk
    have hmem : (a, bs) ∈ ixe.blobs.toList :=
      Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr (by rwa [← Std.HashMap.get?_eq_getElem?])
    have hi := List.all_eq_true.mp h7a (a, bs) hmem
    dsimp only at hi
    cases hlk' : ixeFinal.blobs.get? a with
    | none => rw [hlk'] at hi; cases hi
    | some bs' =>
      rw [hlk'] at hi
      exact congrArg some (ByteArray.ext (beq_iff_eq.mp hi))
  have hBlobsC : ∀ a c, recordAt ixe a = some c → ∀ b, c.refs.contains b = true →
      ixeFinal.blobs.contains b = true → ixe.blobs.contains b = true := by
    intro a c hrec b href hbF
    unfold recordAt at hrec
    cases hlk : ixe.consts.get? a with
    | none => rw [hlk] at hrec; cases hrec
    | some lc =>
      rw [hlk] at hrec
      have hmem : (a, lc) ∈ ixe.consts.toList :=
        Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr (by rwa [← Std.HashMap.get?_eq_getElem?])
      have hi := List.all_eq_true.mp h7b (a, lc) hmem
      dsimp only at hi
      have hget : lc.get? = some c := hrec
      rw [hget] at hi
      have hbi := List.all_eq_true.mp hi b (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp href))
      simpa [hbF] using hbi
  have hHints : ∀ a i, ixe.consts.contains a = true →
      hintsOf ixeFinal (.member a i) = hintsOf ixe (.member a i) := by
    intro a i ha
    unfold hintsOf
    change (hintOf <$> ixeFinal.anonHints.get?
        (((Ix.CompileM.LiveChecks.projAtOf ixeFinal).get? (.member a i)).getD a)) =
      (hintOf <$> ixe.anonHints.get?
        (((Ix.CompileM.LiveChecks.projAtOf ixe).get? (.member a i)).getD a))
    cases hpo : (Ix.CompileM.LiveChecks.projAtOf ixe).get? (.member a i) with
    | some aOld =>
      have hmem : (Ix.Kernel.ConstRef.member a i, aOld) ∈ (Ix.CompileM.LiveChecks.projAtOf ixe).toList :=
        Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr (by rwa [← Std.HashMap.get?_eq_getElem?])
      have hi := List.all_eq_true.mp h8b (.member a i, aOld) hmem
      simp only [Ix.Kernel.ConstRef.block, ha, ↓reduceIte, Bool.and_eq_true] at hi
      rw [beq_iff_eq.mp hi.1]; simp only [Option.getD_some, opt_hint_eq_of_beq hi.2]
    | none =>
      have hpn : (Ix.CompileM.LiveChecks.projAtOf ixeFinal).get? (.member a i) = none := by
        cases hpn' : (Ix.CompileM.LiveChecks.projAtOf ixeFinal).get? (.member a i) with
        | none => rfl
        | some aNew =>
          have hmem : (Ix.Kernel.ConstRef.member a i, aNew) ∈ (Ix.CompileM.LiveChecks.projAtOf ixeFinal).toList :=
            Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr (by rwa [← Std.HashMap.get?_eq_getElem?])
          have hi := List.all_eq_true.mp h8c (.member a i, aNew) hmem
          simp only [Ix.Kernel.ConstRef.block, ha, ↓reduceIte,
            Std.HashMap.contains_eq_isSome_getElem?, ← Std.HashMap.get?_eq_getElem?, hpo] at hi
          cases hi
      rw [hpn]; simp only [Option.getD_none]
      have hlcA : ∃ lc, ixe.consts.get? a = some lc := by
        rw [Std.HashMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists] at ha
        obtain ⟨lc, hlc⟩ := ha; exact ⟨lc, by rwa [Std.HashMap.get?_eq_getElem?]⟩
      obtain ⟨lc, hlc⟩ := hlcA
      have hmem : (a, lc) ∈ ixe.consts.toList :=
        Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr (by rwa [← Std.HashMap.get?_eq_getElem?])
      rw [opt_hint_eq_of_beq (List.all_eq_true.mp h8a (a, lc) hmem)]
  have hNamed : ∀ n d, ixe.named.get? n = some d →
      ∃ d', ixeFinal.named.get? n = some d' ∧ d'.addr = d.addr := by
    intro n d hlk
    obtain ⟨n', hn'eq, hmem⟩ := Std.HashMap.getElem?_eq_some_iff_exists_beq_and_mem_toList.mp
      (by rwa [← Std.HashMap.get?_eq_getElem?])
    have hi := List.all_eq_true.mp h9a (n', d) hmem
    dsimp only at hi
    cases hlk' : ixeFinal.named.get? n' with
    | none => rw [hlk'] at hi; cases hi
    | some d' =>
      rw [hlk'] at hi
      have hcongr : ixeFinal.named.get? n = ixeFinal.named.get? n' := by
        rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.get?_eq_getElem?]
        exact Std.HashMap.getElem?_congr hn'eq
      exact ⟨d', hcongr.trans hlk', beq_iff_eq.mp hi⟩
  have hSA : ∀ (x : Ix.Kernel.Name) (a : Address), (Ix.LeanIngress.sourceAddrs ixe)[x]? = some a →
      (Ix.LeanIngress.sourceAddrs ixeFinal)[x]? = some a := by
    intro x a hlk
    have hmem : (x, a) ∈ (Ix.LeanIngress.sourceAddrs ixe).toList :=
      Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hlk
    have hi := List.all_eq_true.mp h9b (x, a) hmem
    simp only [Bool.and_eq_true, beq_iff_eq] at hi
    exact hi.1
  have hFA : ∀ (x : Ix.Kernel.Name), ((Ix.LeanIngress.sourceAddrs ixe)[x]?).isSome = true →
      Ix.LeanIngress.Key.subst (Ix.LeanIngress.fiberAliasAt ixeFinal (Ix.LeanIngress.roleAtMap t)) (.id x) =
        Ix.LeanIngress.Key.subst (Ix.LeanIngress.fiberAliasAt ixe (Ix.LeanIngress.roleAtMap t)) (.id x) := by
    intro x hsome
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hsome
    have hmem : (x, a) ∈ (Ix.LeanIngress.sourceAddrs ixe).toList :=
      Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr ha
    have hi := List.all_eq_true.mp h9b (x, a) hmem
    simp only [Bool.and_eq_true, beq_iff_eq] at hi
    exact hi.2
  have hRB : PublishedRolesBound t ixeFinal := (publishedRolesBound_iff t ixeFinal).mp h9c
  have hBun : ∀ b, Ix.RoleEvidence.quotientBundle () = .ok b →
      Ix.LeanIngress.bundleDisjointB ixeFinal b = true := by
    intro b hb
    rw [hb] at h
    obtain ⟨h10a, _⟩ := liveCheckStep_bind_ok h
    exact h10a
  exact ⟨hConsts, hSeeds, hOwner, hRefs, hGround, hRecs, hBlobsP, hBlobsC, hHints, hNamed,
    Or.inr ⟨hSA, hFA, hRB, hBun⟩⟩

/-- info: 'Ix.Cert.envWireEqB_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Cert.envWireEqB_sound

end Ix.Cert

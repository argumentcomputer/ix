import IxCCAiur.Compression.Refine.Aggr.B2M16Types

/-! Bind each decoded child to the two complete key addresses read by
`MultiStark::ix_aggr`. During the traversal the keys are pointer arguments.
Only actual system-loader calls require those pointers to be present.
The entry proof supplies their representation from the authenticated blob. -/

set_option autoImplicit false

namespace Refine.Aggr

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open StarkWire CompressWrapPure RecursionEntryPure
open MultiStarkSource.Aggregate (W)
open B2M16 (Addr64 RepAddr64 b2m16Addr allowedV64 allowedA64 b2m16KeyDigest)

/-- **The check at position `j` accepts its child**: the key, claims and batch calls exist and
decode; the decode/verify core of the mirror accepts `(key, claims, canonical proof)`; and the
key digest is one of the two digests `dV`, `dA` the aggregator pins (as deployed values), or the
check is the external one of `aggr_dynamic_link` (the last of `aggr_load_sys` and
`aggr_dynamic_link` before it is the latter). -/
def CheckOk (R : RepIface) (dV dA : Addr64) (cs : List (Call F)) (j : Nat) : Prop :=
  ∃ (cK cC cB : Call F) (kb cb : List UInt8) (B : BatchProof),
    lastCall (·.name == readSystemName) cs j = some cK ∧ streamArg cK = some kb ∧
    nextCall readClaimsName cs j = some cC ∧ streamArg cC = some cb ∧
    nextCall verifyBatchName cs j = some cB ∧ batchArg R cB = some B ∧
    ChildFacts R kb cb B cB ∧
    (b2m16Addr kb = dV ∨ b2m16Addr kb = dA ∨
      ∃ cE, lastCall (fun c => c.name == loadSysName || c.name == dynLinkName) cs j = some cE ∧
        cE.name = dynLinkName)

/-- **Every child check in `cs` accepts its child.** -/
def Good (R : RepIface) (dV dA : Addr64) (cs : List (Call F)) : Prop :=
  ∀ j c, cs[j]? = some c → c.name = avcName → CheckOk R dV dA cs j

theorem CheckOk.childAt {R : RepIface} {dV dA : Addr64} {cs : List (Call F)} {j : Nat}
    (h : CheckOk R dV dA cs j) :
    ∃ (kb cb : List UInt8) (B : BatchProof),
      childAt R cs j = (kb, cb, R.encodeProof (pinOf kb) B) ∧
      verifyBatchBytesCore 1 (WireBridge.ofBytes kb) (WireBridge.ofBytes cb)
        (WireBridge.ofBytes (R.encodeProof (pinOf kb) B)) = 1 ∧
      (b2m16Addr kb = dV ∨ b2m16Addr kb = dA ∨
        ∃ cE, lastCall (fun c => c.name == loadSysName || c.name == dynLinkName) cs j = some cE ∧
          cE.name = dynLinkName) := by
  obtain ⟨cK, cC, cB, kb, cb, B, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨kb, cb, B, by simp [Refine.Aggr.childAt, h1, h2, h3, h4, h5, h6], h7.1, h8⟩

theorem CheckOk.append_left {R : RepIface} {dV dA : Addr64} {l r : List (Call F)}
    {j : Nat} (hj : j < l.length) (h : CheckOk R dV dA l j) : CheckOk R dV dA (l ++ r) j := by
  obtain ⟨cK, cC, cB, kb, cb, B, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨cK, cC, cB, kb, cb, B, ?_, h2, nextCall_append_left hj h3, h4,
    nextCall_append_left hj h5, h6, h7, ?_⟩
  · rw [lastCall_append_left hj.le]; exact h1
  · rcases h8 with h8 | h8 | ⟨cE, hE, hn⟩
    · exact Or.inl h8
    · exact Or.inr (Or.inl h8)
    · exact Or.inr (Or.inr ⟨cE, by rw [lastCall_append_left hj.le]; exact hE, hn⟩)

theorem CheckOk.append_right {R : RepIface} {dV dA : Addr64} {l r : List (Call F)}
    {j : Nat} (h : CheckOk R dV dA r j) : CheckOk R dV dA (l ++ r) (l.length + j) := by
  obtain ⟨cK, cC, cB, kb, cb, B, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨cK, cC, cB, kb, cb, B, lastCall_append_right h1, h2,
    by rw [nextCall_append_right]; exact h3, h4, by rw [nextCall_append_right]; exact h5, h6, h7, ?_⟩
  rcases h8 with h8 | h8 | ⟨cE, hE, hn⟩
  · exact Or.inl h8
  · exact Or.inr (Or.inl h8)
  · exact Or.inr (Or.inr ⟨cE, lastCall_append_right hE, hn⟩)

theorem Good.append {R : RepIface} {dV dA : Addr64} {l r : List (Call F)}
    (hl : Good R dV dA l) (hr : Good R dV dA r) : Good R dV dA (l ++ r) := by
  intro j c hc hn
  by_cases hj : j < l.length
  · rw [List.getElem?_append_left hj] at hc
    exact (hl j c hc hn).append_left hj
  · obtain ⟨k, rfl⟩ : ∃ k, j = l.length + k := ⟨j - l.length, by omega⟩
    rw [List.getElem?_append_right (by omega), show l.length + k - l.length = k by omega] at hc
    exact (hr k c hc hn).append_right

theorem Good.nil (R : RepIface) (dV dA : Addr64) : Good R dV dA [] :=
  fun _ _ hc _ => by simp at hc

/-- Calls without a child check are good. -/
theorem Good.of_forall {R : RepIface} {dV dA : Addr64} {cs : List (Call F)}
    (h : ∀ c ∈ cs, c.name ≠ avcName) : Good R dV dA cs :=
  fun _ c hc hn => absurd hn (h c (List.mem_of_getElem? hc))

/-- A record that is not a child check, followed by good calls. -/
theorem Good.cons {R : RepIface} {dV dA : Addr64} {c : Call F} {cs : List (Call F)}
    (hc : c.name ≠ avcName) (h : Good R dV dA cs) : Good R dV dA (c :: cs) := by
  have : c :: cs = [c] ++ cs := rfl
  rw [this]
  exact Good.append (Good.of_forall (by simpa using hc)) h

/-- Both typed address pointers are present in every loader's input heap. -/
def KeysAt (v a : SourceValue F) (dV dA : Addr64) (cs : List (Call F)) : Prop :=
  ∀ c ∈ cs, c.name = loadSysName → RepAddr64 c.heap dV v ∧ RepAddr64 c.heap dA a

theorem KeysAt.subset {v a : SourceValue F} {dV dA : Addr64} {cs sub : List (Call F)}
    (keys : KeysAt v a dV dA cs) (incl : sub ⊆ cs) : KeysAt v a dV dA sub :=
  fun c mem => keys c (incl mem)

/-- Local rule used when composing calls. The entry theorem eliminates
this premise before exposing the child facts. -/
def ScopedGood (R : RepIface) (v a : SourceValue F) (cs : List (Call F)) : Prop :=
  ∀ dV dA, KeysAt v a dV dA cs → Good R dV dA cs

theorem ScopedGood.append {R : RepIface} {v a : SourceValue F} {l r : List (Call F)}
    (hl : ScopedGood R v a l) (hr : ScopedGood R v a r) : ScopedGood R v a (l ++ r) :=
  fun dV dA keys => Good.append
    (hl dV dA (keys.subset (fun _ hc => List.mem_append_left _ hc)))
    (hr dV dA (keys.subset (fun _ hc => List.mem_append_right _ hc)))

theorem ScopedGood.nil (R : RepIface) (v a : SourceValue F) : ScopedGood R v a [] :=
  fun dV dA _ => Good.nil R dV dA

theorem ScopedGood.cons {R : RepIface} {v a : SourceValue F} {c : Call F} {cs : List (Call F)}
    (hc : c.name ≠ avcName) (hg : ScopedGood R v a cs) : ScopedGood R v a (c :: cs) :=
  fun dV dA keys => Good.cons hc (hg dV dA (keys.subset (fun _ hm => List.mem_cons_of_mem _ hm)))

/-- The historical entry exposes the packed eight-word B2M16 digest of
the 144-byte allowed blob. Both key checks inside that execution use all
64 bytes. This is separate from the full-width v7 public ABI. -/
def IxAggrGood (R : RepIface) : Prop :=
  ∀ {ad od r : SourceValue F} {h : Heap F} {cs : List (Call F)},
    ObsFn W "MultiStark::ix_aggr" [ad, od] [] r h cs → FieldArgsBounded cs callBound →
    ∃ blob : List UInt8, blob.length = 144 ∧ ad = wordsV (b2m16KeyDigest blob) ∧
      Good R (allowedV64 blob) (allowedA64 blob) cs

end Refine.Aggr

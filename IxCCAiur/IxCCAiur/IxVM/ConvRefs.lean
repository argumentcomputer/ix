import IxCCAiur.IxVM.IxonWire
import IxCK.Kernel.Model.Restrict
import IxCK.Kernel.Units

/-! # Constant keys of converted singleton declarations

Every `.const` the wire-to-kernel converter emits takes its key from one of the conversion
context's key tables (`ConvCtx.refKeysTree`, `ConvCtx.recurKeysTree`) or from an earlier
converted sharing entry. So a property of keys that holds for every table entry holds for every
constant key of the result (`Ix.Kernel.Expr.RefsIn`).

- `wSingletonToDeclPreWith_refsIn`: if every reference key `keyOfAddrWith rt mk r` and the self
  key satisfy `K`, every key of the decoded declaration satisfies `K`.
- `wSingletonToDeclPre_refsNonAux`: the plain reading (no channel-7 overrides) keys every
  reference and itself through `keyOfAddr`, which is never auxiliary, so no key of a plainly read
  singleton is auxiliary.
-/

namespace IxCCAiur.IxVM.ConvRefs

open Ix.Kernel
open IxCCAiur.IxVM.Wire
open IxCCAiur.IxVM.IxonWire

/-! ## Key tables -/

/-- Every key stored in a 4-slot block satisfies `K`. -/
def Key4All (K : Key .anon → Prop) (b : Key4) : Prop :=
  ∀ r k, key4Get b r = some k → K k

/-- Every key stored in an `IdxKeyTree` satisfies `K`. -/
def KeyTreeAll (K : Key .anon → Prop) : IdxKeyTree → Prop
  | .empty => True
  | .node v c0 c1 c2 c3 =>
    Key4All K v ∧ KeyTreeAll K c0 ∧ KeyTreeAll K c1 ∧ KeyTreeAll K c2 ∧ KeyTreeAll K c3

theorem key4All_empty (K : Key .anon → Prop) : Key4All K emptyKey4 := by
  intro r k h
  cases r <;> exact nomatch h

theorem key4All_mk {K : Key .anon → Prop} {v0 v1 v2 v3 : Option (Key .anon)}
    (h0 : ∀ k, v0 = some k → K k) (h1 : ∀ k, v1 = some k → K k)
    (h2 : ∀ k, v2 = some k → K k) (h3 : ∀ k, v3 = some k → K k) :
    Key4All K (.mk v0 v1 v2 v3) := by
  intro r k h
  cases r
  · exact h0 k h
  · exact h1 k h
  · exact h2 k h
  · exact h3 k h

theorem key4All_set {K : Key .anon → Prop} {b : Key4} {v : Key .anon} (r : Quad)
    (hb : Key4All K b) (hv : K v) : Key4All K (key4Set b r v) := by
  cases b with
  | mk v0 v1 v2 v3 =>
    intro r' k h
    cases r <;> cases r' <;> simp only [key4Set, key4Get, Option.some.injEq] at h <;>
      first
        | (subst h; exact hv)
        | exact hb .q0 k h
        | exact hb .q1 k h
        | exact hb .q2 k h
        | exact hb .q3 k h

theorem keyTreeAll_blockLookup {K : Key .anon → Prop} {t : IdxKeyTree} (ht : KeyTreeAll K t)
    (q : Nat) : Key4All K (idxKeyBlockLookup t q) := by
  induction t generalizing q with
  | empty => exact key4All_empty K
  | node v c0 c1 c2 c3 ih0 ih1 ih2 ih3 =>
    obtain ⟨hv, h0, h1, h2, h3⟩ := ht
    cases q with
    | zero => exact hv
    | succ q' =>
      simp only [idxKeyBlockLookup]
      split
      · exact ih0 h0 _
      · exact ih1 h1 _
      · exact ih2 h2 _
      · exact ih3 h3 _

theorem keyTreeAll_lookup {K : Key .anon → Prop} {t : IdxKeyTree} (ht : KeyTreeAll K t)
    {i : Nat} {k : Key .anon} (h : idxKeyLookup t i = some k) : K k :=
  keyTreeAll_blockLookup ht (splitQuad i).q (splitQuad i).r k h

theorem keyTreeAll_blockInsert {K : Key .anon → Prop} (fuel : Nat) {t : IdxKeyTree} (q : Nat)
    {b : Key4} (ht : KeyTreeAll K t) (hb : Key4All K b) :
    KeyTreeAll K (idxKeyBlockInsertFuel fuel t q b) := by
  induction fuel generalizing t q with
  | zero => exact ht
  | succ fuel ih =>
    cases t with
    | empty =>
      cases q with
      | zero => exact ⟨hb, trivial, trivial, trivial, trivial⟩
      | succ q' =>
        simp only [idxKeyBlockInsertFuel]
        split
        · exact ⟨key4All_empty K, ih _ trivial, trivial, trivial, trivial⟩
        · exact ⟨key4All_empty K, trivial, ih _ trivial, trivial, trivial⟩
        · exact ⟨key4All_empty K, trivial, trivial, ih _ trivial, trivial⟩
        · exact ⟨key4All_empty K, trivial, trivial, trivial, ih _ trivial⟩
    | node v c0 c1 c2 c3 =>
      obtain ⟨hv, h0, h1, h2, h3⟩ := ht
      cases q with
      | zero => exact ⟨hb, h0, h1, h2, h3⟩
      | succ q' =>
        simp only [idxKeyBlockInsertFuel]
        split
        · exact ⟨hv, ih _ h0, h1, h2, h3⟩
        · exact ⟨hv, h0, ih _ h1, h2, h3⟩
        · exact ⟨hv, h0, h1, ih _ h2, h3⟩
        · exact ⟨hv, h0, h1, h2, ih _ h3⟩

theorem keyTreeAll_insert {K : Key .anon → Prop} {t : IdxKeyTree} (ht : KeyTreeAll K t)
    (idx : Nat) {v : Key .anon} (hv : K v) : KeyTreeAll K (idxKeyInsert t idx v) :=
  keyTreeAll_blockInsert 17 _ ht (key4All_set _ (keyTreeAll_blockLookup ht _) hv)

theorem keyTreeAll_buildRefKeysTreeAux {K : Key .anon → Prop} (rt : WRoleTable) :
    ∀ (q : Nat) {acc : IdxKeyTree} (refs : List DigestWords), KeyTreeAll K acc →
      (∀ r ∈ refs, K (keyOfAddr rt r)) → KeyTreeAll K (buildRefKeysTreeAux rt q acc refs)
  | _, _, [], hacc, _ => hacc
  | q, _, [a0], hacc, hr => by
    simp only [buildRefKeysTreeAux]
    exact keyTreeAll_blockInsert 17 q hacc
      (key4All_mk (fun _ h => by cases h; exact hr a0 (by simp)) (fun _ h => (nomatch h))
        (fun _ h => (nomatch h)) (fun _ h => (nomatch h)))
  | q, _, [a0, a1], hacc, hr => by
    simp only [buildRefKeysTreeAux]
    exact keyTreeAll_blockInsert 17 q hacc
      (key4All_mk (fun _ h => by cases h; exact hr a0 (by simp))
        (fun _ h => by cases h; exact hr a1 (by simp))
        (fun _ h => (nomatch h)) (fun _ h => (nomatch h)))
  | q, _, [a0, a1, a2], hacc, hr => by
    simp only [buildRefKeysTreeAux]
    exact keyTreeAll_blockInsert 17 q hacc
      (key4All_mk (fun _ h => by cases h; exact hr a0 (by simp))
        (fun _ h => by cases h; exact hr a1 (by simp))
        (fun _ h => by cases h; exact hr a2 (by simp)) (fun _ h => (nomatch h)))
  | q, _, a0 :: a1 :: a2 :: a3 :: rest, hacc, hr => by
    simp only [buildRefKeysTreeAux]
    exact keyTreeAll_buildRefKeysTreeAux rt (Nat.succ q) rest
      (keyTreeAll_blockInsert 17 q hacc
        (key4All_mk (fun _ h => by cases h; exact hr a0 (by simp))
          (fun _ h => by cases h; exact hr a1 (by simp))
          (fun _ h => by cases h; exact hr a2 (by simp))
          (fun _ h => by cases h; exact hr a3 (by simp))))
      (fun r hr' => hr r (by simp [hr']))

theorem keyTreeAll_buildRefKeysTreeWithAux {K : Key .anon → Prop} (rt : WRoleTable)
    (mk : AddrModelTrie) :
    ∀ (q : Nat) {acc : IdxKeyTree} (refs : List DigestWords), KeyTreeAll K acc →
      (∀ r ∈ refs, K (keyOfAddrWith rt mk r)) →
      KeyTreeAll K (buildRefKeysTreeWithAux rt mk q acc refs)
  | _, _, [], hacc, _ => hacc
  | q, _, [a0], hacc, hr => by
    simp only [buildRefKeysTreeWithAux]
    exact keyTreeAll_blockInsert 17 q hacc
      (key4All_mk (fun _ h => by cases h; exact hr a0 (by simp)) (fun _ h => (nomatch h))
        (fun _ h => (nomatch h)) (fun _ h => (nomatch h)))
  | q, _, [a0, a1], hacc, hr => by
    simp only [buildRefKeysTreeWithAux]
    exact keyTreeAll_blockInsert 17 q hacc
      (key4All_mk (fun _ h => by cases h; exact hr a0 (by simp))
        (fun _ h => by cases h; exact hr a1 (by simp))
        (fun _ h => (nomatch h)) (fun _ h => (nomatch h)))
  | q, _, [a0, a1, a2], hacc, hr => by
    simp only [buildRefKeysTreeWithAux]
    exact keyTreeAll_blockInsert 17 q hacc
      (key4All_mk (fun _ h => by cases h; exact hr a0 (by simp))
        (fun _ h => by cases h; exact hr a1 (by simp))
        (fun _ h => by cases h; exact hr a2 (by simp)) (fun _ h => (nomatch h)))
  | q, _, a0 :: a1 :: a2 :: a3 :: rest, hacc, hr => by
    simp only [buildRefKeysTreeWithAux]
    exact keyTreeAll_buildRefKeysTreeWithAux rt mk (Nat.succ q) rest
      (keyTreeAll_blockInsert 17 q hacc
        (key4All_mk (fun _ h => by cases h; exact hr a0 (by simp))
          (fun _ h => by cases h; exact hr a1 (by simp))
          (fun _ h => by cases h; exact hr a2 (by simp))
          (fun _ h => by cases h; exact hr a3 (by simp))))
      (fun r hr' => hr r (by simp [hr']))

theorem keyOfAddrWith_empty (rt : WRoleTable) (a : DigestWords) :
    keyOfAddrWith rt .empty a = keyOfAddr rt a := rfl

theorem keyTreeAll_buildRefKeysTreeWith {K : Key .anon → Prop} (rt : WRoleTable)
    (mk : AddrModelTrie) (refs : List DigestWords)
    (hr : ∀ r ∈ refs, K (keyOfAddrWith rt mk r)) :
    KeyTreeAll K (buildRefKeysTreeWith rt mk refs) := by
  cases mk with
  | empty =>
    exact keyTreeAll_buildRefKeysTreeAux rt 0 refs trivial
      (fun r h => by rw [← keyOfAddrWith_empty]; exact hr r h)
  | leaf _ _ | branch _ _ _ _ | bucket _ =>
    exact keyTreeAll_buildRefKeysTreeWithAux rt _ 0 refs trivial hr

/-! ## Expression tables -/

/-- Every expression stored in an `IdxExprTree` satisfies `P`. -/
def ExprTreeAll (P : Expr .anon → Prop) : IdxExprTree → Prop
  | .empty => True
  | .node v c0 c1 c2 c3 =>
    (∀ e, v = some e → P e) ∧
      ExprTreeAll P c0 ∧ ExprTreeAll P c1 ∧ ExprTreeAll P c2 ∧ ExprTreeAll P c3

theorem exprTreeAll_lookup {P : Expr .anon → Prop} {t : IdxExprTree} (ht : ExprTreeAll P t) :
    ∀ {i : Nat} {e : Expr .anon}, idxExprLookup t i = some e → P e := by
  induction t with
  | empty => intro _ _ h; exact nomatch h
  | node v c0 c1 c2 c3 ih0 ih1 ih2 ih3 =>
    obtain ⟨hv, h0, h1, h2, h3⟩ := ht
    intro i e h
    cases i with
    | zero => exact hv e h
    | succ i' =>
      simp only [idxExprLookup] at h
      split at h
      · exact ih0 h0 h
      · exact ih1 h1 h
      · exact ih2 h2 h
      · exact ih3 h3 h

theorem exprTreeAll_insertFuel {P : Expr .anon → Prop} (fuel : Nat) {t : IdxExprTree}
    (idx : Nat) {v : Expr .anon} (ht : ExprTreeAll P t) (hv : P v) :
    ExprTreeAll P (idxExprInsertFuel fuel t idx v) := by
  induction fuel generalizing t idx with
  | zero => exact ht
  | succ fuel ih =>
    cases t with
    | empty =>
      cases idx with
      | zero =>
        exact ⟨fun _ h => by cases h; exact hv, trivial, trivial, trivial, trivial⟩
      | succ i' =>
        simp only [idxExprInsertFuel]
        split
        · exact ⟨fun _ h => (nomatch h), ih _ trivial, trivial, trivial, trivial⟩
        · exact ⟨fun _ h => (nomatch h), trivial, ih _ trivial, trivial, trivial⟩
        · exact ⟨fun _ h => (nomatch h), trivial, trivial, ih _ trivial, trivial⟩
        · exact ⟨fun _ h => (nomatch h), trivial, trivial, trivial, ih _ trivial⟩
    | node ev c0 c1 c2 c3 =>
      obtain ⟨hv', h0, h1, h2, h3⟩ := ht
      cases idx with
      | zero => exact ⟨fun _ h => by cases h; exact hv, h0, h1, h2, h3⟩
      | succ i' =>
        simp only [idxExprInsertFuel]
        split
        · exact ⟨hv', ih _ h0, h1, h2, h3⟩
        · exact ⟨hv', h0, ih _ h1, h2, h3⟩
        · exact ⟨hv', h0, h1, ih _ h2, h3⟩
        · exact ⟨hv', h0, h1, h2, ih _ h3⟩

/-! ## Sharing-slot tables -/

/-- Every expression of a variant list satisfies `P`. -/
def VariantExprsAll (P : Expr .anon → Prop) : VariantExprs → Prop
  | .nil => True
  | .cons _ e rest => P e ∧ VariantExprsAll P rest

/-- Every expression of a sharing slot satisfies `P`. -/
def ShareSlotAll (P : Expr .anon → Prop) : ShareSlot → Prop
  | .none => True
  | .plain e => P e
  | .v0 e => P e
  | .multi ves => VariantExprsAll P ves

/-- Every slot of a 4-slot sharing block satisfies `ShareSlotAll P`. -/
def ShareSlot4All (P : Expr .anon → Prop) (b : ShareSlot4) : Prop :=
  ∀ r, ShareSlotAll P (shareSlot4Get b r)

/-- Every slot stored in an `IdxShareSlotTree` satisfies `ShareSlotAll P`. -/
def ShareTreeAll (P : Expr .anon → Prop) : IdxShareSlotTree → Prop
  | .empty => True
  | .node v c0 c1 c2 c3 =>
    ShareSlot4All P v ∧
      ShareTreeAll P c0 ∧ ShareTreeAll P c1 ∧ ShareTreeAll P c2 ∧ ShareTreeAll P c3
  | .withTail _ tail base => ShareSlot4All P tail ∧ ShareTreeAll P base

theorem variantExprsAll_lookup {P : Expr .anon → Prop} {ves : VariantExprs}
    (h : VariantExprsAll P ves) {variant : Nat} {e : Expr .anon}
    (hl : lookupVariantExprs variant ves = some e) : P e := by
  induction ves with
  | nil => exact nomatch hl
  | cons v e' rest ih =>
    obtain ⟨he', hrest⟩ := h
    simp only [lookupVariantExprs] at hl
    split at hl
    · cases hl; exact he'
    · exact ih hrest hl

theorem shareSlot4All_empty (P : Expr .anon → Prop) : ShareSlot4All P emptyShareSlot4 := by
  intro r
  cases r <;> trivial

theorem shareSlot4All_set {P : Expr .anon → Prop} {b : ShareSlot4} {v : ShareSlot} (r : Quad)
    (hb : ShareSlot4All P b) (hv : ShareSlotAll P v) : ShareSlot4All P (shareSlot4Set b r v) := by
  cases b with
  | mk s0 s1 s2 s3 =>
    intro r'
    cases r <;> cases r' <;>
      first
        | exact hv
        | exact hb .q0
        | exact hb .q1
        | exact hb .q2
        | exact hb .q3

theorem shareTreeAll_blockLookup {P : Expr .anon → Prop} {t : IdxShareSlotTree}
    (ht : ShareTreeAll P t) (q : Nat) : ShareSlot4All P (idxShareSlotBlockLookup t q) := by
  induction t generalizing q with
  | empty => exact shareSlot4All_empty P
  | node v c0 c1 c2 c3 ih0 ih1 ih2 ih3 =>
    obtain ⟨hv, h0, h1, h2, h3⟩ := ht
    cases q with
    | zero => exact hv
    | succ q' =>
      simp only [idxShareSlotBlockLookup]
      split
      · exact ih0 h0 _
      · exact ih1 h1 _
      · exact ih2 h2 _
      · exact ih3 h3 _
  | withTail tq tail base ihb =>
    obtain ⟨htail, hbase⟩ := ht
    simp only [idxShareSlotBlockLookup]
    split
    · exact htail
    · exact ihb hbase _

theorem shareTreeAll_lookup {P : Expr .anon → Prop} {t : IdxShareSlotTree}
    (ht : ShareTreeAll P t) (idx : Nat) : ShareSlotAll P (idxShareSlotLookup t idx) := by
  unfold idxShareSlotLookup
  dsimp only
  cases t with
  | empty => exact shareSlot4All_empty P _
  | node v c0 c1 c2 c3 => exact shareTreeAll_blockLookup ht _ _
  | withTail tq tail base =>
    obtain ⟨htail, hbase⟩ := ht
    dsimp only
    split
    · exact htail _
    · exact shareTreeAll_blockLookup hbase _ _

theorem shareTreeAll_blockInsert {P : Expr .anon → Prop} (fuel : Nat) {t : IdxShareSlotTree}
    (q : Nat) {b : ShareSlot4} (ht : ShareTreeAll P t) (hb : ShareSlot4All P b) :
    ShareTreeAll P (idxShareSlotBlockInsertFuel fuel t q b) := by
  induction fuel generalizing t q with
  | zero => exact ht
  | succ fuel ih =>
    cases t with
    | empty =>
      cases q with
      | zero => exact ⟨hb, trivial, trivial, trivial, trivial⟩
      | succ q' =>
        simp only [idxShareSlotBlockInsertFuel]
        split
        · exact ⟨shareSlot4All_empty P, ih _ trivial, trivial, trivial, trivial⟩
        · exact ⟨shareSlot4All_empty P, trivial, ih _ trivial, trivial, trivial⟩
        · exact ⟨shareSlot4All_empty P, trivial, trivial, ih _ trivial, trivial⟩
        · exact ⟨shareSlot4All_empty P, trivial, trivial, trivial, ih _ trivial⟩
    | node v c0 c1 c2 c3 =>
      obtain ⟨hv, h0, h1, h2, h3⟩ := ht
      cases q with
      | zero => exact ⟨hb, h0, h1, h2, h3⟩
      | succ q' =>
        simp only [idxShareSlotBlockInsertFuel]
        split
        · exact ⟨hv, ih _ h0, h1, h2, h3⟩
        · exact ⟨hv, h0, ih _ h1, h2, h3⟩
        · exact ⟨hv, h0, h1, ih _ h2, h3⟩
        · exact ⟨hv, h0, h1, h2, ih _ h3⟩
    | withTail _ _ base =>
      exact ih _ ht.2

/-! ## Converters -/

/-- Both key tables of a conversion context satisfy `K`. -/
def CtxKeysIn (K : Key .anon → Prop) (conv : ConvCtx) : Prop :=
  KeyTreeAll K conv.refKeysTree ∧ KeyTreeAll K conv.recurKeysTree

theorem convNatLit?_refsIn {K : Key .anon → Prop} {conv : ConvCtx} {b : Nat} {e : Expr .anon}
    (h : convNatLit? conv b = some e) : e.RefsIn K := by
  unfold convNatLit? at h
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; trivial)

theorem convStrLit?_refsIn {K : Key .anon → Prop} {conv : ConvCtx} {b : Nat} {e : Expr .anon}
    (h : convStrLit? conv b = some e) : e.RefsIn K := by
  unfold convStrLit? at h
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; trivial)

theorem wExprToKernelExprTreeFuel_refsIn {K : Key .anon → Prop} {shareTree : IdxExprTree}
    {conv : ConvCtx} (hC : CtxKeysIn K conv) (hS : ExprTreeAll (Expr.RefsIn K) shareTree) :
    ∀ (fuel : Nat) (e : WExpr) (x : Expr .anon),
      wExprToKernelExprTreeFuel shareTree conv fuel e = some x → x.RefsIn K := by
  intro fuel
  induction fuel with
  | zero => intro _ _ h; exact nomatch h
  | succ fuel ih =>
    intro e x h
    simp only [wExprToKernelExprTreeFuel] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | exact convNatLit?_refsIn h
      | exact convStrLit?_refsIn h
      | exact exprTreeAll_lookup hS h
      | (cases h
         first
           | trivial
           | exact keyTreeAll_lookup hC.1 ‹_›
           | exact keyTreeAll_lookup hC.2 ‹_›
           | (dsimp only [Expr.RefsIn]; exact ih _ _ ‹_›)
           | exact ⟨ih _ _ ‹_›, ih _ _ ‹_›⟩
           | exact ⟨ih _ _ ‹_›, ih _ _ ‹_›, ih _ _ ‹_›⟩)

theorem exprTreeAll_buildSharingTreeAux {K : Key .anon → Prop} {conv : ConvCtx}
    (hC : CtxKeysIn K conv) :
    ∀ (idx : Nat) {acc : IdxExprTree} (sharing : List WExpr),
      ExprTreeAll (Expr.RefsIn K) acc →
      ExprTreeAll (Expr.RefsIn K) (buildSharingTreeAux conv idx acc sharing)
  | _, _, [], hacc => hacc
  | idx, acc, se :: rest, hacc => by
    simp only [buildSharingTreeAux]
    apply exprTreeAll_buildSharingTreeAux hC (Nat.succ idx) rest
    split
    · exact exprTreeAll_insertFuel 17 idx hacc
        (wExprToKernelExprTreeFuel_refsIn hC hacc _ _ _ ‹_›)
    · exact hacc

theorem convPlainSlotFuel_refsIn {K : Key .anon → Prop} {slots : IdxShareSlotTree}
    {conv : ConvCtx} (hC : CtxKeysIn K conv) (hS : ShareTreeAll (Expr.RefsIn K) slots) :
    ∀ (fuel : Nat),
      (∀ (e : WExpr) (x : Expr .anon), convPlainSlotFuel slots conv fuel e = some x →
        x.RefsIn K) ∧
      (∀ (e : WExpr) (x : Expr .anon), convPlainSlotColdFuel slots conv fuel e = some x →
        x.RefsIn K) := by
  intro fuel
  induction fuel with
  | zero => exact ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
  | succ fuel ih =>
    refine ⟨fun e x h => ?_, fun e x h => ?_⟩
    · simp only [convPlainSlotFuel] at h
      repeat' split at h
      all_goals first
        | (cases h; done)
        | exact ih.2 _ _ h
        | (have hs := shareTreeAll_lookup hS ‹_›
           rw [‹idxShareSlotLookup _ _ = _›] at hs
           cases h
           exact hs)
        | (cases h
           first
             | trivial
             | exact keyTreeAll_lookup hC.1 ‹_›
             | exact ⟨ih.1 _ _ ‹_›, ih.1 _ _ ‹_›⟩)
    · simp only [convPlainSlotColdFuel] at h
      repeat' split at h
      all_goals first
        | (cases h; done)
        | exact convNatLit?_refsIn h
        | exact convStrLit?_refsIn h
        | (cases h
           first
             | trivial
             | exact keyTreeAll_lookup hC.2 ‹_›
             | (dsimp only [Expr.RefsIn]; exact ih.1 _ _ ‹_›)
             | exact ⟨ih.1 _ _ ‹_›, ih.1 _ _ ‹_›, ih.1 _ _ ‹_›⟩)

theorem annotShareV0Slot_refsIn {P : Expr .anon → Prop} {ke x : Expr .anon}
    {nodes rest : List WBinderNode} (hke : P ke) (h : annotShareV0Slot ke nodes = .ok x rest) :
    P x := by
  unfold annotShareV0Slot at h
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; exact hke)

theorem annotShareMultiSlot_refsIn {P : Expr .anon → Prop} {ves : VariantExprs} {x : Expr .anon}
    {nodes rest : List WBinderNode} (hves : VariantExprsAll P ves)
    (h : annotShareMultiSlot ves nodes = .ok x rest) : P x := by
  unfold annotShareMultiSlot at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact variantExprsAll_lookup hves ‹_›)

theorem annotateWExprSlotRef_refsIn {K : Key .anon → Prop} {actx : AnnotSlotCtx}
    (hC : CtxKeysIn K actx.conv) {rIdx : Nat} {us : NatList} {nodes rest : List WBinderNode}
    {x : Expr .anon} (h : annotateWExprSlotRef actx rIdx us nodes = .ok x rest) : x.RefsIn K := by
  unfold annotateWExprSlotRef at h
  dsimp only at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact keyTreeAll_lookup hC.1 ‹_›)

theorem annotateWExprSlotFuel_refsIn {K : Key .anon → Prop} {actx : AnnotSlotCtx}
    (hC : CtxKeysIn K actx.conv) (hS : ShareTreeAll (Expr.RefsIn K) actx.slots) :
    ∀ (fuel : Nat),
      (∀ e nodes x rest, annotateWExprSlotFuel actx fuel e nodes = .ok x rest → x.RefsIn K) ∧
      (∀ f a nodes x rest, annotateWExprSlotAppFuel actx fuel f a nodes = .ok x rest →
        x.RefsIn K) ∧
      (∀ isLam ty body nodes x rest,
        annotateWExprSlotBinderFuel actx isLam fuel ty body nodes = .ok x rest → x.RefsIn K) ∧
      (∀ e nodes x rest, annotateWExprSlotColdFuel actx fuel e nodes = .ok x rest →
        x.RefsIn K) := by
  intro fuel
  induction fuel with
  | zero =>
    exact ⟨fun _ _ _ _ h => (nomatch h), fun _ _ _ _ _ h => (nomatch h),
      fun _ _ _ _ _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h)⟩
  | succ fuel ih =>
    obtain ⟨ihF, ihA, ihB, ihC⟩ := ih
    refine ⟨fun e nodes x rest h => ?_, fun f a nodes x rest h => ?_,
      fun isLam ty body nodes x rest h => ?_, fun e nodes x rest h => ?_⟩
    · simp only [annotateWExprSlotFuel] at h
      repeat' split at h
      all_goals first
        | (cases h; done)
        | exact annotateWExprSlotRef_refsIn hC h
        | exact ihA _ _ _ _ _ h
        | exact ihB _ _ _ _ _ _ h
        | exact ihC _ _ _ _ h
        | (have hs := shareTreeAll_lookup hS ‹_›
           rw [‹idxShareSlotLookup _ _ = _›] at hs
           first
             | (cases h; exact hs)
             | exact annotShareV0Slot_refsIn hs h
             | exact annotShareMultiSlot_refsIn hs h)
        | (cases h; trivial)
    · simp only [annotateWExprSlotAppFuel] at h
      repeat' split at h
      all_goals first
        | (cases h; done)
        | (cases h; exact ⟨ihF _ _ _ _ ‹_›, ihF _ _ _ _ ‹_›⟩)
    · simp only [annotateWExprSlotBinderFuel] at h
      repeat' split at h
      all_goals first
        | (cases h; done)
        | (cases h; exact ⟨ihF _ _ _ _ ‹_›, ihF _ _ _ _ ‹_›⟩)
    · simp only [annotateWExprSlotColdFuel] at h
      repeat' split at h
      all_goals first
        | (cases h; done)
        | (cases h
           first
             | trivial
             | exact keyTreeAll_lookup hC.2 ‹_›
             | exact convNatLit?_refsIn ‹_›
             | exact convStrLit?_refsIn ‹_›
             | (dsimp only [Expr.RefsIn]; exact ihF _ _ _ _ ‹_›)
             | exact ⟨ihF _ _ _ _ ‹_›, ihF _ _ _ _ ‹_›, ihF _ _ _ _ ‹_›⟩)

theorem variantExprsAll_annotShareVariants {K : Key .anon → Prop} {actx : AnnotSlotCtx}
    (hC : CtxKeysIn K actx.conv) (hS : ShareTreeAll (Expr.RefsIn K) actx.slots) (se : WExpr) :
    ∀ vns : VariantNodes, VariantExprsAll (Expr.RefsIn K) (annotShareVariants actx se vns)
  | .nil => trivial
  | .cons v ns rest => by
    have ih := variantExprsAll_annotShareVariants hC hS se rest
    simp only [annotShareVariants]
    split
    · exact ⟨(annotateWExprSlotFuel_refsIn hC hS _).1 _ _ _ _ ‹_›, ih⟩
    · exact ih
    · exact ih

theorem shareSlotAll_multi_of_eq {K : Key .anon → Prop} {actx : AnnotSlotCtx}
    (hC : CtxKeysIn K actx.conv) (hS : ShareTreeAll (Expr.RefsIn K) actx.slots) {se : WExpr}
    {vns : VariantNodes} {ves : VariantExprs} (h : annotShareVariants actx se vns = ves) :
    ShareSlotAll (Expr.RefsIn K) (.multi ves) := by
  subst h
  exact variantExprsAll_annotShareVariants hC hS se vns

theorem shareSlotAll_evalShareSlot {K : Key .anon → Prop} {acc : IdxShareSlotTree}
    {conv : ConvCtx} (hC : CtxKeysIn K conv) (hS : ShareTreeAll (Expr.RefsIn K) acc)
    (sharedTree : IdxBinderTree) (remapLarge : Bool) (indLvls idx : Nat) (se : WExpr) :
    ShareSlotAll (Expr.RefsIn K) (evalShareSlot acc conv sharedTree remapLarge indLvls idx se) := by
  have hA := annotateWExprSlotFuel_refsIn (actx := { slots := acc, conv, remapLarge, indLvls })
    hC hS wExprDepthFuel
  have hP := (convPlainSlotFuel_refsIn hC hS wExprDepthFuel).1
  have hPlain : ShareSlotAll (Expr.RefsIn K)
      (match convPlainSlotFuel acc conv wExprDepthFuel se with
       | some ke => .plain ke
       | none => .none) := by
    cases hp : convPlainSlotFuel acc conv wExprDepthFuel se with
    | none => trivial
    | some ke => exact hP _ _ hp
  unfold evalShareSlot
  cases idxBinderLookup sharedTree idx with
  | nil => exact hPlain
  | cons v0 ns0 tl =>
    cases tl with
    | nil =>
      cases ns0 with
      | nil => exact hPlain
      | cons nd n1 =>
        dsimp only
        cases ha : annotateWExprSlotFuel { slots := acc, conv, remapLarge, indLvls }
            wExprDepthFuel se (nd :: n1) with
        | fail => trivial
        | ok ke rest =>
          cases rest with
          | cons _ _ => trivial
          | nil =>
            cases v0 with
            | zero => exact hA.1 _ _ _ _ ha
            | succ _ => exact ⟨hA.1 _ _ _ _ ha, trivial⟩
    | cons a b c =>
      dsimp only
      cases hv : annotShareVariants { slots := acc, conv, remapLarge, indLvls } se
          (.cons v0 ns0 (.cons a b c)) with
      | nil => trivial
      | cons _ _ _ =>
        exact shareSlotAll_multi_of_eq (actx := { slots := acc, conv, remapLarge, indLvls }) hC hS hv

theorem shareTreeAll_buildShareSlotTreeAux {K : Key .anon → Prop} {conv : ConvCtx}
    (hC : CtxKeysIn K conv) (sharedTree : IdxBinderTree) (remapLarge : Bool) (indLvls : Nat) :
    ∀ (sharing : List WExpr) (q idx : Nat) (rem : Quad) {tail : ShareSlot4}
      {base : IdxShareSlotTree},
      ShareSlot4All (Expr.RefsIn K) tail → ShareTreeAll (Expr.RefsIn K) base →
      ShareTreeAll (Expr.RefsIn K)
        (buildShareSlotTreeAux conv sharedTree remapLarge indLvls q idx rem tail base sharing)
  | [], q, _, rem, _, _, htail, hbase => by
    simp only [buildShareSlotTreeAux]
    cases rem
    · exact hbase
    · exact ⟨htail, hbase⟩
    · exact ⟨htail, hbase⟩
    · exact ⟨htail, hbase⟩
  | se :: rest, q, idx, rem, tail, base, htail, hbase => by
    have hacc : ShareTreeAll (Expr.RefsIn K)
        (match rem with
         | .q0 => base
         | .q1 | .q2 | .q3 => .withTail q tail base) := by
      cases rem
      · exact hbase
      · exact ⟨htail, hbase⟩
      · exact ⟨htail, hbase⟩
      · exact ⟨htail, hbase⟩
    have hslot := shareSlotAll_evalShareSlot hC hacc sharedTree remapLarge indLvls idx se
    simp only [buildShareSlotTreeAux]
    cases rem
    · exact shareTreeAll_buildShareSlotTreeAux hC sharedTree remapLarge indLvls rest _ _ _
        (shareSlot4All_set _ htail hslot) hbase
    · exact shareTreeAll_buildShareSlotTreeAux hC sharedTree remapLarge indLvls rest _ _ _
        (shareSlot4All_set _ htail hslot) hbase
    · exact shareTreeAll_buildShareSlotTreeAux hC sharedTree remapLarge indLvls rest _ _ _
        (shareSlot4All_set _ htail hslot) hbase
    · exact shareTreeAll_buildShareSlotTreeAux hC sharedTree remapLarge indLvls rest _ _ _
        (shareSlot4All_empty _) (shareTreeAll_blockInsert 17 q hbase (shareSlot4All_set _ htail hslot))

theorem shareTreeAll_mkRootConvCtx {K : Key .anon → Prop} {conv : ConvCtx}
    (hC : CtxKeysIn K conv) (blocks : List WBinderBlock) (remapLarge : Bool) (indLvls : Nat)
    (sharing : List WExpr) :
    ShareTreeAll (Expr.RefsIn K) (mkRootConvCtx conv blocks remapLarge indLvls sharing).actx.slots := by
  unfold mkRootConvCtx
  dsimp only
  split
  · trivial
  · exact shareTreeAll_buildShareSlotTreeAux hC _ _ _ _ 0 0 .q0 (shareSlot4All_empty _) trivial

theorem convertRootUnannotFallback_refsIn {K : Key .anon → Prop} {conv : ConvCtx}
    (hC : CtxKeysIn K conv) (sharing : List WExpr) (e : WExpr) {x : Expr .anon}
    (h : (convertRootUnannotFallback conv sharing e).toExpr? = some x) : x.RefsIn K := by
  unfold convertRootUnannotFallback at h
  cases sharing with
  | nil =>
    dsimp only at h
    split at h
    · cases h
      exact wExprToKernelExprTreeFuel_refsIn (shareTree := .empty) hC trivial _ _ _ ‹_›
    · exact nomatch h
  | cons s rest =>
    dsimp only at h
    split at h
    · cases h
      exact wExprToKernelExprTreeFuel_refsIn hC
        (exprTreeAll_buildSharingTreeAux hC 0 (acc := .empty) (s :: rest) trivial) _ _ _ ‹_›
    · exact nomatch h

theorem convertRootSlotCtx_refsIn {K : Key .anon → Prop} {rctx : RootConvCtx}
    (hC : CtxKeysIn K rctx.actx.conv) (hS : ShareTreeAll (Expr.RefsIn K) rctx.actx.slots)
    (rootIdx : Nat) (e : WExpr) {x : Expr .anon}
    (h : (convertRootSlotCtx rctx rootIdx e).toExpr? = some x) : x.RefsIn K := by
  unfold convertRootSlotCtx at h
  repeat' split at h
  all_goals first
    | exact convertRootUnannotFallback_refsIn hC _ _ h
    | (cases h; exact (annotateWExprSlotFuel_refsIn hC hS _).1 _ _ _ _ ‹_›)
    | (cases h; exact (convPlainSlotFuel_refsIn hC hS _).1 _ _ ‹_›)

/-! ## Singleton declarations -/

theorem RootConvRes.toExpr?_of_okPre {r : RootConvRes} {e : Expr .anon} (h : r = .okPre e) :
    r.toExpr? = some e := by
  rw [h]; rfl

theorem RootConvRes.toExpr?_of_okUnannot {r : RootConvRes} {e : Expr .anon} (h : r = .okUnannot e) :
    r.toExpr? = some e := by
  rw [h]; rfl

/-- Every key of a decoded singleton declaration (its name, its type's constants, and its
value's constants) satisfies `K`. Inductive and basis declarations are not decoded here. -/
def DeclRefsIn (K : Key .anon → Prop) : Declaration .anon → Prop
  | .defnDecl cv v _ => K cv.name ∧ cv.type.RefsIn K ∧ v.RefsIn K
  | .thmDecl cv v => K cv.name ∧ cv.type.RefsIn K ∧ v.RefsIn K
  | .opaqueDecl cv v => K cv.name ∧ cv.type.RefsIn K ∧ v.RefsIn K
  | .axiomDecl cv => K cv.name ∧ cv.type.RefsIn K
  | .quotDecl _ cv => K cv.name ∧ cv.type.RefsIn K
  | .basisDecl _ | .indDecl _ _ => True

/-- **Keys of a decoded singleton.** If every reference key and the self key, both read through
the channel-7 table `mk`, satisfy `K`, then so does every key of the decoded declaration. -/
theorem wSingletonToDeclPreWith_refsIn {K : Key .anon → Prop} {rt : WRoleTable}
    {mk : AddrModelTrie} {addr : DigestWords} {c : WConstant} {hint : ReducibilityHint}
    {blobs : BlobTrie} {d : Declaration .anon} {pre : Bool}
    (hRefs : ∀ r ∈ c.refs, K (keyOfAddrWith rt mk r))
    (hSelf : K (keyOfAddrWith rt mk addr))
    (h : wSingletonToDeclPreWith rt mk addr c hint blobs = some (d, pre)) :
    DeclRefsIn K d := by
  have hRefKeys := keyTreeAll_buildRefKeysTreeWith rt mk c.refs hRefs
  have hR : ∀ {conv : ConvCtx}, CtxKeysIn K conv → ∀ (rl : Bool) (il i : Nat) (we : WExpr)
      (x : Expr .anon),
      (convertRootSlotCtx (mkRootConvCtx conv c.binders rl il c.sharing) i we).toExpr? =
        some x → x.RefsIn K :=
    fun hC _ _ i we _ hx =>
      convertRootSlotCtx_refsIn hC (shareTreeAll_mkRootConvCtx hC _ _ _ _) i we hx
  unfold wSingletonToDeclPreWith at h
  unfold keyOfAddrWith at hSelf
  cases hlk : addrModelLookup mk addr with
  | none =>
    rw [hlk] at h hSelf
    dsimp only at h hSelf
    have hC : ∀ ut : IdxLevelTree, CtxKeysIn K
        { refsTree := buildIdxDigestTree c.refs
          refKeysTree := buildRefKeysTreeWith rt mk c.refs
          recurKeysTree := idxKeyInsert .empty 0 (keyOfAddr rt addr)
          univsTree := ut
          blobs } :=
      fun _ => ⟨hRefKeys, keyTreeAll_insert (t := .empty) trivial 0 hSelf⟩
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h; exact ⟨hSelf, hR (hC _) _ _ _ _ _ ‹_›, hR (hC _) _ _ _ _ _ ‹_›⟩)
      | (cases h; exact ⟨hSelf, hR (hC _) _ _ _ _ _ (RootConvRes.toExpr?_of_okPre ‹_›)⟩)
      | (cases h; exact ⟨hSelf, hR (hC _) _ _ _ _ _ (RootConvRes.toExpr?_of_okUnannot ‹_›)⟩)
  | some entry =>
    rw [hlk] at h hSelf
    dsimp only at h hSelf
    have hC : ∀ ut : IdxLevelTree, CtxKeysIn K
        { refsTree := buildIdxDigestTree c.refs
          refKeysTree := buildRefKeysTreeWith rt mk c.refs
          recurKeysTree := idxKeyInsert .empty 0 entry.key
          univsTree := ut
          blobs } :=
      fun _ => ⟨hRefKeys, keyTreeAll_insert (t := .empty) trivial 0 hSelf⟩
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h; exact ⟨hSelf, hR (hC _) _ _ _ _ _ ‹_›, hR (hC _) _ _ _ _ _ ‹_›⟩)

/-- **A plainly read singleton has no auxiliary key**: with no channel-7 overrides, every
reference and the self key are `keyOfAddr` keys, and `keyOfAddr` never returns an auxiliary
key. -/
theorem wSingletonToDeclPre_refsNonAux {rt : WRoleTable} {addr : DigestWords} {c : WConstant}
    {hint : ReducibilityHint} {blobs : BlobTrie} {d : Declaration .anon} {pre : Bool}
    (h : wSingletonToDeclPre rt addr c hint blobs = some (d, pre)) :
    DeclRefsIn (fun k => k.isAux = false) d :=
  wSingletonToDeclPreWith_refsIn (mk := .empty)
    (fun r _ => by
      show (keyOfAddr rt r).isAux = false
      unfold keyOfAddr; cases lookupRoleByAddr rt r <;> rfl)
    (by
      show (keyOfAddr rt addr).isAux = false
      unfold keyOfAddr; cases lookupRoleByAddr rt addr <;> rfl)
    h

end IxCCAiur.IxVM.ConvRefs

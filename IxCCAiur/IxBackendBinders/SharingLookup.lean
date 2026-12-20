import IxCCAiur.IxVM.LevelReading
import IxCCAiur.IxVM.ConvRefs

/-! # Reading an earlier sharing slot

Both converters build their tables left to right. The binder-aware
converter buffers four variants in a tail before inserting a radix-tree
block. Only the complete blocks can appear inside the radix tree.
-/

set_option autoImplicit false

namespace Ix.Cert.BackendAgreement.Sharing

open IxCCAiur.IxVM Wire IxonWire WireLift

private theorem split_eq {i j : Nat} (q : (splitQuad i).q = (splitQuad j).q)
    (r : (splitQuad i).r = (splitQuad j).r) : i = j := by
  have a := Nat.eq_of_beq_eq_true (splitQuad_complete i)
  have b := Nat.eq_of_beq_eq_true (splitQuad_complete j)
  rw [q, r] at a
  exact a.symm.trans b

private theorem expr_insert (fuel : Nat) (t : IdxExprTree) (i : Nat) (u : Ix.Kernel.Expr .anon)
    (bound : i < 4 ^ fuel) :
    idxExprLookup (idxExprInsertFuel (fuel + 1) t i u) i = some u := by
  induction fuel generalizing t i with
  | zero =>
    have eq : i = 0 := by omega
    subst i
    cases t <;> rfl
  | succ fuel ih =>
    cases i with
    | zero => cases t <;> rfl
    | succ i =>
      have smaller : (splitQuad i).q < 4 ^ fuel := by
        change i / 4 < 4 ^ fuel
        rw [Nat.pow_succ] at bound
        omega
      cases t <;> cases digit : (splitQuad i).r <;>
        rw [idxExprInsertFuel] <;> simp only [idxExprLookup, digit] <;>
        exact ih _ _ smaller

private theorem expr_insert_ne (fuel : Nat) (t : IdxExprTree) (i j : Nat)
    (u : Ix.Kernel.Expr .anon) (ne : i ≠ j) :
    idxExprLookup (idxExprInsertFuel fuel t i u) j = idxExprLookup t j := by
  induction fuel generalizing t i j with
  | zero => rfl
  | succ fuel ih =>
    cases i with
    | zero =>
      cases j with
      | zero => contradiction
      | succ j => cases t <;> cases digit : (splitQuad j).r <;>
          simp only [idxExprInsertFuel, idxExprLookup, digit]
    | succ i =>
      cases j with
      | zero => cases t <;> cases digit : (splitQuad i).r <;>
          simp only [idxExprInsertFuel, idxExprLookup, digit]
      | succ j =>
        have different : (splitQuad i).r = (splitQuad j).r → (splitQuad i).q ≠ (splitQuad j).q :=
          fun r q => ne (congrArg Nat.succ (split_eq q r))
        cases t <;> cases di : (splitQuad i).r <;> cases dj : (splitQuad j).r <;>
          simp only [idxExprInsertFuel, idxExprLookup, di, dj] <;>
          exact ih _ _ _ (different (by rw [di, dj]))


private inductive Packed : IdxShareSlotTree → Prop where
  | empty : Packed .empty
  | node {b t0 t1 t2 t3} : Packed t0 → Packed t1 → Packed t2 → Packed t3 →
      Packed (.node b t0 t1 t2 t3)

private theorem Packed.insert {t : IdxShareSlotTree} (h : Packed t)
    (fuel i : Nat) (b : ShareSlot4) : Packed (idxShareSlotBlockInsertFuel fuel t i b) := by
  induction fuel generalizing i t with
  | zero => exact h
  | succ fuel ih =>
    cases i with
    | zero => cases h <;> constructor <;> first | assumption | exact .empty
    | succ i =>
      cases h <;> cases digit : (splitQuad i).r <;>
        simp only [idxShareSlotBlockInsertFuel, digit] <;>
        constructor <;> first | assumption | exact .empty | exact ih (by first | assumption | exact .empty) _

private theorem block_insert (fuel : Nat) {t : IdxShareSlotTree} (packed : Packed t) (i : Nat) (u : ShareSlot4)
    (bound : i < 4 ^ fuel) :
    idxShareSlotBlockLookup (idxShareSlotBlockInsertFuel (fuel + 1) t i u) i = u := by
  induction fuel generalizing t i with
  | zero =>
    have eq : i = 0 := by omega
    subst i
    cases packed <;> rfl
  | succ fuel ih =>
    cases i with
    | zero => cases packed <;> rfl
    | succ i =>
      have smaller : (splitQuad i).q < 4 ^ fuel := by
        change i / 4 < 4 ^ fuel
        rw [Nat.pow_succ] at bound
        omega
      cases packed <;> cases digit : (splitQuad i).r <;>
        rw [idxShareSlotBlockInsertFuel] <;> simp only [idxShareSlotBlockLookup, digit] <;>
        exact ih (by first | assumption | exact .empty) _ smaller

private theorem block_insert_ne (fuel : Nat) {t : IdxShareSlotTree} (packed : Packed t) (i j : Nat)
    (u : ShareSlot4) (ne : i ≠ j) :
    idxShareSlotBlockLookup (idxShareSlotBlockInsertFuel fuel t i u) j = idxShareSlotBlockLookup t j := by
  induction fuel generalizing t i j with
  | zero => rfl
  | succ fuel ih =>
    cases i with
    | zero =>
      cases j with
      | zero => contradiction
      | succ j => cases packed <;> cases digit : (splitQuad j).r <;>
          simp only [idxShareSlotBlockInsertFuel, idxShareSlotBlockLookup, digit]
    | succ i =>
      cases j with
      | zero => cases packed <;> cases digit : (splitQuad i).r <;>
          simp only [idxShareSlotBlockInsertFuel, idxShareSlotBlockLookup, digit]
      | succ j =>
        have different : (splitQuad i).r = (splitQuad j).r → (splitQuad i).q ≠ (splitQuad j).q :=
          fun r q => ne (congrArg Nat.succ (split_eq q r))
        cases packed <;> cases di : (splitQuad i).r <;> cases dj : (splitQuad j).r <;>
          simp only [idxShareSlotBlockInsertFuel, idxShareSlotBlockLookup, di, dj] <;>
          exact ih (by first | assumption | exact .empty) _ _ (different (by rw [di, dj]))

private structure Buffer where
  q : Nat
  r : Quad
  tail : ShareSlot4
  base : IdxShareSlotTree

private def Buffer.size (b : Buffer) := b.q * 4 + quadVal b.r

private def Buffer.view (b : Buffer) : IdxShareSlotTree :=
  match b.r with
  | .q0 => b.base
  | .q1 | .q2 | .q3 => .withTail b.q b.tail b.base

private def Buffer.push (b : Buffer) (s : ShareSlot) : Buffer :=
  let tail := shareSlot4Set b.tail b.r s
  match b.r with
  | .q0 => ⟨b.q, .q1, tail, b.base⟩
  | .q1 => ⟨b.q, .q2, tail, b.base⟩
  | .q2 => ⟨b.q, .q3, tail, b.base⟩
  | .q3 => ⟨b.q + 1, .q0, emptyShareSlot4, idxShareSlotBlockInsertFuel 17 b.base b.q tail⟩

private theorem Buffer.size_push (b : Buffer) (s : ShareSlot) : (b.push s).size = b.size + 1 := by
  obtain ⟨q, r, tail, base⟩ := b
  cases r <;> simp only [size, push, quadVal] <;> omega

private theorem Buffer.packed_push {b : Buffer} (h : Packed b.base) (s : ShareSlot) :
    Packed (b.push s).base := by
  obtain ⟨q, r, tail, base⟩ := b
  cases r <;> first | exact h | exact h.insert _ _ _

private theorem slot_lookup (t : IdxShareSlotTree) (i : Nat) :
    idxShareSlotLookup t i =
      shareSlot4Get (idxShareSlotBlockLookup t (splitQuad i).q) (splitQuad i).r := by
  cases t <;> rfl

private theorem split_size (b : Buffer) :
    (splitQuad b.size).q = b.q ∧ (splitQuad b.size).r = b.r := by
  have h : splitQuadCheck b.size ⟨b.q, b.r⟩ = true := by
    unfold splitQuadCheck; exact Nat.beq_refl _
  rw [← splitQuad_sound _ _ h]
  exact ⟨rfl, rfl⟩

private theorem pushed_lookup (b : Buffer) (s : ShareSlot) (h : Packed b.base)
    (small : b.q < 4^16) (j : Nat) :
    idxShareSlotBlockLookup (b.push s).view j =
      if j = b.q then shareSlot4Set b.tail b.r s else idxShareSlotBlockLookup b.base j := by
  obtain ⟨q,r,t,base⟩ := b
  change Packed base at h
  change q < 4^16 at small
  by_cases eq : j = q
  · subst j
    rw [ite_eq_left rfl]
    cases r with
    | q3 => exact block_insert 16 h q _ small
    | _ => simp only [Buffer.push, Buffer.view, idxShareSlotBlockLookup, Nat.beq_refl]
  · rw [ite_eq_right eq]
    have ne : Nat.beq j q = false := by
      cases hb : Nat.beq j q with
      | false => rfl
      | true => exact False.elim (eq (Nat.eq_of_beq_eq_true hb))
    cases r with
    | q3 => exact block_insert_ne 17 h q _ _ (Ne.symm eq)
    | _ => simp only [Buffer.push, Buffer.view, idxShareSlotBlockLookup, ne]

private theorem Buffer.lookup_push (b : Buffer) (s : ShareSlot)
    (h : Packed b.base) (small : b.q < 4 ^ 16) :
    idxShareSlotLookup (b.push s).view b.size = s := by
  rw [slot_lookup, (split_size b).1, (split_size b).2]
  rw [pushed_lookup b s h small, ite_eq_left rfl]
  obtain ⟨q, r, ⟨s0,s1,s2,s3⟩, base⟩ := b
  cases r <;> rfl

private theorem Buffer.lookup_prior (b : Buffer) (s : ShareSlot)
    (h : Packed b.base) (small : b.q < 4 ^ 16) {i : Nat} (lt : i < b.size) :
    idxShareSlotLookup (b.push s).view i = idxShareSlotLookup b.view i := by
  rw [slot_lookup, slot_lookup, pushed_lookup b s h small]
  have eq : (splitQuad i).q * 4 + quadVal (splitQuad i).r = i :=
    Nat.eq_of_beq_eq_true (splitQuad_complete i)
  obtain ⟨q, r, ⟨s0,s1,s2,s3⟩, base⟩ := b
  change Packed base at h
  change q < 4 ^ 16 at small
  change i < q * 4 + quadVal r at lt
  by_cases same : (splitQuad i).q = q
  · rw [same] at eq ⊢
    rw [ite_eq_left rfl]
    cases r <;> cases j : (splitQuad i).r <;> rw [j] at eq <;>
      simp only [quadVal] at eq lt <;> first | omega |
      simp only [view, idxShareSlotBlockLookup, Nat.beq_refl, shareSlot4Set, shareSlot4Get]
  · have diff : Nat.beq (splitQuad i).q q = false := by
      cases hb : Nat.beq (splitQuad i).q q with
      | false => rfl
      | true => exact False.elim (same (Nat.eq_of_beq_eq_true hb))
    rw [ite_eq_right same]
    cases r <;> simp only [view, idxShareSlotBlockLookup, diff]

/-- A lookup is justified by one step of the same converter with a strict
prefix of the table. Missing fallback conversions do not create slots. -/
inductive History {T V : Type} (get : T → Nat → V)
    (eval : T → Nat → WExpr → V → Prop) (sharing : List WExpr) : Nat → T → Prop where
  | initial (t) : History get eval sharing 0 t
  | push {n t next e} (prior : History get eval sharing n t) (entry : sharing[n]? = some e)
      (atSlot : eval t n e (get next n))
      (kept : ∀ i, i < n → get next i = get t i) : History get eval sharing (n+1) next

theorem History.lookup {T V : Type} {get : T → Nat → V} {eval : T → Nat → WExpr → V → Prop}
    {sharing : List WExpr} {n t i e} (run : History get eval sharing n t)
    (lt : i < n) (slot : sharing[i]? = some e) :
    ∃ prior, History get eval sharing i prior ∧ eval prior i e (get t i) := by
  induction run with
  | initial => omega
  | @push n t next w h entry atSlot kept ih =>
    by_cases same : i = n
    · subst i
      cases Option.some.inj (slot.symm.trans entry)
      exact ⟨t, h, atSlot⟩
    · rw [kept i (by omega)]
      exact ih (by omega)

def PlainHistory (ctx : ConvCtx) (sharing : List WExpr) :=
  History idxExprLookup (fun t _ e v => ∀ x, v = some x →
    wExprToKernelExprTreeFuel t ctx wExprDepthFuel e = some x) sharing

def SlotHistory (ctx : ConvCtx) (blocks : IdxBinderTree) (remap : Bool) (levels : Nat)
    (sharing : List WExpr) :=
  History idxShareSlotLookup (fun t i e v =>
    v = evalShareSlot t ctx blocks remap levels i e) sharing

variable {ctx : ConvCtx} {blocks : IdxBinderTree} {remap : Bool} {levels : Nat}
    {sharing : List WExpr}

private theorem plain_aux (small : sharing.length < 4 ^ 16)
    (rest : List WExpr) (i : Nat) (t : IdxExprTree)
    (tail : sharing.drop i = rest) (bound : i ≤ sharing.length)
    (run : PlainHistory ctx sharing i t)
    (missing : ∀ j, i ≤ j → idxExprLookup t j = none) :
    PlainHistory ctx sharing sharing.length (buildSharingTreeAux ctx i t rest) := by
  induction rest generalizing i t with
  | nil =>
    have eq : i = sharing.length := by
      have len := congrArg List.length tail
      simp only [List.length_drop, List.length_nil] at len
      omega
    subst i
    exact run
  | cons e es ih =>
    have entry : sharing[i]? = some e := by
      rw [← Nat.add_zero i, ← List.getElem?_drop, tail]; rfl
    have hi := (List.getElem?_eq_some_iff.mp entry).1
    have next : sharing.drop (i+1) = es := by rw [← List.drop_drop, tail]; rfl
    rw [buildSharingTreeAux]
    split
    · rename_i ke ok
      refine ih (i+1) _ next hi (.push run entry ?_ ?_) ?_
      · intro x hx
        rw [idxExprInsert, expr_insert 16 t i ke (by omega)] at hx
        rw [ok, hx]
      · intro j lt
        exact expr_insert_ne _ _ _ _ _ (by omega)
      · intro j lt
        rw [idxExprInsert, expr_insert_ne _ _ _ _ _ (by omega)]
        exact missing j (by omega)
    · refine ih (i+1) _ next hi (.push run entry ?_ (by intros; rfl)) ?_
      · intro x hx
        rw [missing _ (by omega)] at hx
        cases hx
      · exact fun j hj => missing j (by omega)

theorem plain (ctx : ConvCtx) (small : sharing.length < 4 ^ 16) :
    PlainHistory ctx sharing sharing.length (buildSharingTreeAux ctx 0 .empty sharing) :=
  plain_aux small sharing 0 .empty rfl (Nat.zero_le _) (.initial _) (by intros; rfl)

private def Buffer.finish (ctx : ConvCtx) (blocks : IdxBinderTree) (remap : Bool)
    (levels : Nat) (b : Buffer) (rest : List WExpr) : IdxShareSlotTree :=
  buildShareSlotTreeAux ctx blocks remap levels b.q b.size b.r b.tail b.base rest

private theorem Buffer.finish_step (ctx : ConvCtx) (blocks : IdxBinderTree) (remap : Bool)
    (levels : Nat) (b : Buffer) (e : WExpr) (es : List WExpr) :
    finish ctx blocks remap levels b (e :: es) =
      finish ctx blocks remap levels
        (b.push (evalShareSlot b.view ctx blocks remap levels b.size e)) es := by
  unfold finish
  rw [size_push]
  obtain ⟨q,r,tail,base⟩ := b
  cases r <;> rfl

private theorem slots_aux (small : sharing.length < 4 ^ 16)
    (rest : List WExpr) (b : Buffer)
    (tail : sharing.drop b.size = rest) (bound : b.size ≤ sharing.length)
    (packed : Packed b.base) (run : SlotHistory ctx blocks remap levels sharing b.size b.view) :
    SlotHistory ctx blocks remap levels sharing sharing.length
      (Buffer.finish ctx blocks remap levels b rest) := by
  induction rest generalizing b with
  | nil =>
    have eq : b.size = sharing.length := by
      have len := congrArg List.length tail
      simp only [List.length_drop, List.length_nil] at len
      omega
    rw [← eq]
    obtain ⟨q, r, tail, base⟩ := b
    cases r <;> exact run
  | cons e es ih =>
    have entry : sharing[b.size]? = some e := by
      rw [← Nat.add_zero b.size, ← List.getElem?_drop, tail]; rfl
    have hi := (List.getElem?_eq_some_iff.mp entry).1
    have low : b.q < 4^16 := by unfold Buffer.size at hi; omega
    rw [Buffer.finish_step]
    apply ih _ _ _ (Buffer.packed_push packed _)
    · rw [Buffer.size_push]
      exact .push run entry (Buffer.lookup_push b _ packed low)
        (fun _ hj => Buffer.lookup_prior b _ packed low hj)
    · rw [Buffer.size_push, ← List.drop_drop, tail]
      rfl
    · rw [Buffer.size_push]
      exact hi

theorem slots (ctx : ConvCtx) (blocks : IdxBinderTree) (remap : Bool) (levels : Nat)
    (small : sharing.length < 4 ^ 16) :
    SlotHistory ctx blocks remap levels sharing sharing.length
      (buildShareSlotTreeAux ctx blocks remap levels 0 0 .q0 emptyShareSlot4 .empty sharing) :=
  slots_aux small sharing ⟨0, .q0, emptyShareSlot4, .empty⟩ rfl (Nat.zero_le _) .empty (.initial _)

private theorem parsed_length {fuel n : Nat} {s : ByteList} {res : ParseWExprList}
    {refs : WConstRefs} (read : parseWExprListFuel fuel n refs s = res)
    (ok : res.ok = true) : res.vals.length = n := by
  induction n generalizing fuel refs s res with
  | zero => cases fuel <;> cases read <;> first | rfl | cases ok
  | succ n ih =>
    cases fuel with
    | zero => cases read; cases ok
    | succ fuel =>
      rw [parseWExprListFuel] at read
      dsimp only at read
      split at read
      · cases read; cases ok
      split at read
      · rename_i success
        cases read
        exact congrArg Nat.succ (ih rfl success)
      · cases read; cases ok

theorem count {s : ByteList} {pc : ParsedWConst} (bytes : ByteListOk s)
    (read : parseWConstantWithRefs s = some pc) : pc.c.sharing.length < 4 ^ 16 := by
  unfold parseWConstantWithRefs at read
  dsimp only at read
  split at read
  · cases read
  rename_i info
  obtain ⟨_, _, infoRest, _⟩ := parseWConstInfo_reads bytes rfl info
  split at read
  · cases read
  rename_i shareCount
  have bound := (parseTagN0Small_reads infoRest rfl shareCount).1
  split at read
  · cases read
  rename_i sharing
  have len := parsed_length rfl sharing
  repeat' split at read
  all_goals cases read <;> exact len.symm ▸ bound

end Ix.Cert.BackendAgreement.Sharing

namespace Ix.Cert.BackendAgreement.Sharing

open IxCCAiur.IxVM Wire IxonWire ConvRefs

variable {P : Ix.Kernel.Expr .anon → Prop} {ctx : ConvCtx} {t : IdxShareSlotTree}
    {blocks : IdxBinderTree} {remap : Bool} {levels i : Nat} {se : WExpr}

/-- All binder variants of a sharing entry have the same unannotated
syntax when the plain and annotated converters agree on that entry. -/
theorem variants
    (plainRead : ∀ v, convPlainSlotFuel t ctx wExprDepthFuel se = some v → P v)
    (annotRead : ∀ ns v, annotateWExprSlotFuel ⟨t, ctx, remap, levels⟩
        wExprDepthFuel se ns = .ok v [] → P v) :
    ShareSlotAll P (evalShareSlot t ctx blocks remap levels i se) := by
  have plainSlot : ShareSlotAll P
      (match convPlainSlotFuel t ctx wExprDepthFuel se with
       | some v => .plain v
       | none => .none) := by
    cases hp : convPlainSlotFuel t ctx wExprDepthFuel se with
    | none => trivial
    | some v => exact plainRead _ hp
  have allVariants (vs : VariantNodes) :
      VariantExprsAll P (annotShareVariants ⟨t, ctx, remap, levels⟩ se vs) := by
    induction vs with
    | nil => trivial
    | cons v ns vs ih =>
      simp only [annotShareVariants]
      split
      · exact ⟨annotRead _ _ ‹_›, ih⟩
      · exact ih
      · exact ih
  unfold evalShareSlot
  cases idxBinderLookup blocks i with
  | nil => exact plainSlot
  | cons v ns rest =>
    cases rest with
    | nil =>
      cases ns with
      | nil => exact plainSlot
      | cons nd ns =>
        dsimp only
        cases read : annotateWExprSlotFuel ⟨t,ctx,remap,levels⟩ wExprDepthFuel se (nd :: ns) with
        | fail => trivial
        | ok x tail =>
          cases tail with
          | cons => trivial
          | nil =>
            cases v with
            | zero => exact annotRead _ _ read
            | succ => exact ⟨annotRead _ _ read, trivial⟩
    | cons a b c =>
      dsimp only
      have variants := allVariants (.cons v ns (.cons a b c))
      cases read : annotShareVariants ⟨t,ctx,remap,levels⟩ se (.cons v ns (.cons a b c)) with
      | nil => trivial
      | cons => rw [read] at variants; exact variants

theorem fromPlain {x : Ix.Kernel.Expr .anon}
    (ok : evalShareSlot t ctx blocks remap levels i se = .plain x) :
    convPlainSlotFuel t ctx wExprDepthFuel se = some x := by
  have plainSlot (h : (match convPlainSlotFuel t ctx wExprDepthFuel se with
      | some v => ShareSlot.plain v
      | none => .none) = .plain x) :
      convPlainSlotFuel t ctx wExprDepthFuel se = some x := by
    split at h
    · cases h; assumption
    · cases h
  unfold evalShareSlot at ok
  cases entry : idxBinderLookup blocks i with
  | nil => rw [entry] at ok; exact plainSlot ok
  | cons v ns rest =>
    rw [entry] at ok
    cases rest with
    | nil =>
      cases ns with
      | nil => exact plainSlot ok
      | cons nd ns =>
        dsimp only at ok
        cases read : annotateWExprSlotFuel ⟨t,ctx,remap,levels⟩ wExprDepthFuel se (nd :: ns) with
        | fail => rw [read] at ok; cases ok
        | ok y tail =>
          rw [read] at ok
          cases tail <;> cases v <;> cases ok
    | cons a b c =>
      dsimp only at ok
      cases read : annotShareVariants ⟨t,ctx,remap,levels⟩ se (.cons v ns (.cons a b c)) <;>
        rw [read] at ok <;> cases ok

end Ix.Cert.BackendAgreement.Sharing

import Aiur.Tiling.Bridge

/-!
# Lowered chips whose enables either checker certifies

`Bridge.Wide` asks `checkEnables bound c = true` of every single chip of the
plan. The exporters also run the fast checker `checkChipEnables` on the
unactivated chip, and it accepts chips whose enables `checkEnables` does not
certify at any bound. Both discharge the same fact, `Boolean c w` on every
satisfying row (`boolean_of_checkEnables`, `boolean_of_checkChipEnables`), and
`Wide` uses its `enablesOk` only for that fact (`Wide.boolean`).

`WideEither` is `Wide` with the per-chip disjunction of the two checkers in
place of `enablesOk`. `Wide.toEither` shows every `Wide` is one, and
`WideEither.checkMemo` is `Wide.checkMemo` for it. The proofs below are those of
`Bridge.lean` with `WideEither.boolean` in place of `Wide.boolean`; the lemmas
of `Bridge.lean` that do not mention `Wide` are used as they are.
-/

namespace Aiur.Tiling.Bridge

open Aiur.Circuit
open Aiur.Optimized

variable {F : Type} [Field F] [DecidableEq F]

/-- Either enable checker discharges `Boolean` on every row of the lowered chip. -/
theorem boolean_of_lower_either {bound : Nat} (small : SmallCast F bound) {idOf : String → Nat}
    {c : Chip F} (ok : checkEnables bound c = true ∨ checkChipEnables c = true)
    {w : Var → F} (holds : (lower idOf c).Holds w) : Boolean c w := by
  rcases ok with ok | ok
  · exact boolean_of_lower small ok holds
  · exact boolean_of_checkChipEnables ok fun q hq => holds q (List.mem_append_left _ hq)

/-! ## Balance at one tuple -/

section Main

variable {source : Circuit.System F} {id : String → Except String Nat}

/-- Rows of the lowered single chips of a plan, with balanced lookups, where each chip's
enables are certified by `checkEnables` or by `checkChipEnables`. -/
structure WideEither (plan : Grouping.Plan source id) (idOf : String → Nat) (bound : Nat)
    (rom : WireROM F) (root : Message F) (insts : List (Chip F × (Circuit.Var → F)))
    (tables : Ledger F) : Prop where
  chips : ∀ p ∈ insts, p.1 ∈ plan.singles
  holds : ∀ p ∈ insts, (lower idOf p.1).Holds p.2
  small : SmallCast F bound
  enablesOk : ∀ c ∈ plan.singles, checkEnables bound c = true ∨ checkChipEnables c = true
  tags : 2 < bound
  count : lookupCount insts < bound
  shaped : Shaped source plan.singles idOf root bound
  romPacked : ∀ e ∈ rom.entries, e.2.type = .tuple (List.replicate e.2.words.length .field)
  tableSupport : ∀ t, tables t ≠ 0 →
    (∃ mc ∈ source.mapClaims, t = encode idOf mc) ∨ ∃ e ∈ rom.entries, t = encodeRom e
  balanced : (insts.map fun p => (lower idOf p.1).rowLedger p.2).sum +
    Finsupp.single (encode idOf root) 1 + tables = 0

variable {plan : Grouping.Plan source id} {idOf : String → Nat} {bound : Nat} {rom : WireROM F}
  {root : Message F} {insts : List (Chip F × (Circuit.Var → F))} {tables : Ledger F}

/-- Every `Wide` is a `WideEither`: its chips are certified by `checkEnables`. -/
theorem Wide.toEither (W : Wide plan idOf bound rom root insts tables) :
    WideEither plan idOf bound rom root insts tables where
  chips := W.chips
  holds := W.holds
  small := W.small
  enablesOk := fun c hc => Or.inl (W.enablesOk c hc)
  tags := W.tags
  count := W.count
  shaped := W.shaped
  romPacked := W.romPacked
  tableSupport := W.tableSupport
  balanced := W.balanced

variable (W : WideEither plan idOf bound rom root insts tables)
include W

theorem WideEither.at (t : List F) :
    (insts.map fun p => recvCoef idOf p t + (sendVals idOf p t).sum + (memVals p t).sum).sum +
      (if encode idOf root = t then 1 else 0) + tables t = 0 := by
  have := congrArg (fun x : Ledger F => x t) W.balanced
  simp only [Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply, Tiling.System.ledger_list_sum,
    List.map_map, Finsupp.single_apply, eq_comm (a := t)] at this
  rw [← this]
  congr 3
  apply List.map_congr_left
  intro p _
  exact (lower_apply idOf p t).symm

theorem WideEither.boolean {p : Chip F × (Circuit.Var → F)} (hp : p ∈ insts) : Boolean p.1 p.2 :=
  boolean_of_lower_either W.small (W.enablesOk _ (W.chips p hp)) (W.holds p hp)

theorem WideEither.call_ne_rom : (CALL : F) ≠ (ROM : F) := by
  intro h
  have := W.small.inj (a := CALL) (b := ROM) (by simp [CALL]; have := W.tags; omega)
    (by simp [ROM]; exact W.tags) h
  simp [CALL, ROM] at this

theorem WideEither.parts {p : Chip F × (Circuit.Var → F)} (hp : p ∈ insts) :
    Circuit.Satisfies (Activation.compile p.1).constraints p.2 ∧
      (1 - p.2 p.1.numVars) * p.2 (p.1.numVars + 1) = 0 := by
  have h := W.holds p hp
  refine ⟨fun q hq => h q (List.mem_append_left _ hq), ?_⟩
  have := h _ (List.mem_append_right _ (List.mem_singleton_self _))
  simpa [Scalar.Circuit.ArithExpr.denote] using this

theorem WideEither.memVals_bits {p : Chip F × (Circuit.Var → F)} (hp : p ∈ insts) (t : List F) :
    ∀ x ∈ memVals p t, x = 0 ∨ x = 1 := by
  intro x hx
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx
  split
  · exact (W.boolean hp).2 m hm
  · exact Or.inl rfl

theorem WideEither.sendVals_bits {p : Chip F × (Circuit.Var → F)} (hp : p ∈ insts) (t : List F) :
    ∀ x ∈ sendVals idOf p t, x = 0 ∨ x = 1 := by
  intro x hx
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
  split
  · exact (W.boolean hp).1 s hs
  · exact Or.inl rfl

theorem WideEither.memLength : (insts.flatMap fun p => memVals p (t : List F)).length < bound := by
  have := W.count
  simp only [lookupCount] at this
  simp only [List.length_flatMap, memVals, List.length_map, Activation.compile] at *
  have le : (insts.map fun p => p.1.memory.length).sum ≤
      (insts.map fun p => p.1.sends.length + p.1.memory.length).sum :=
    nat_sum_map_le _ (fun p _ => Nat.le_add_left _ _)
  omega

theorem WideEither.sendLength :
    (insts.flatMap (fun p => sendVals idOf p (t : List F)) ++ [(0 : F)]).length < bound := by
  have := W.count
  simp only [lookupCount] at this
  simp only [List.length_append, List.length_flatMap, sendVals, List.length_map, Activation.compile,
    List.length_singleton] at *
  have le : (insts.map fun p => p.1.sends.length).sum ≤
      (insts.map fun p => p.1.sends.length + p.1.memory.length).sum :=
    nat_sum_map_le _ (fun p _ => Nat.le_add_right _ _)
  omega

/-- Every enabled memory lookup reads an entry of the ROM. -/
theorem WideEither.memory_valid {p : Chip F × (Circuit.Var → F)} (hp : p ∈ insts) :
    ∀ m ∈ (Activation.compile p.1).memory, MemoryLookup.Valid rom p.2 m := by
  intro m hm enabled
  set t := encodeRom (m.address.denote p.2, m.value.map (Circuit.ArithExpr.denote p.2))
  have bal := W.at t
  have callZero : ∀ m' : Message F, encode idOf m' ≠ t := by
    intro m' h
    have := congrArg List.head? h
    simp [encode, t, encodeRom] at this
    exact W.call_ne_rom this
  have recv0 : ∀ q, recvCoef idOf q t = 0 := fun q => by simp [recvCoef, callZero]
  have send0 : ∀ q, (sendVals idOf q t).sum = 0 := fun q => by
    apply List.sum_eq_zero; intro x hx
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx
    simp [callZero]
  simp only [recv0, send0, zero_add, callZero, ite_false, add_zero] at bal
  have sumNe : (insts.flatMap fun q => memVals q t).sum ≠ 0 := by
    apply zero_one_sum W.small
    · intro x hx
      obtain ⟨q, hq, hx⟩ := List.mem_flatMap.mp hx
      exact W.memVals_bits hq t x hx
    · exact List.mem_flatMap.mpr ⟨p, hp, List.mem_map.mpr ⟨m, hm, by simp [t, enabled]⟩⟩
    · exact W.memLength
  rw [sum_flatMap'] at sumNe
  have tablesNe : tables t ≠ 0 := by
    intro h; rw [h, add_zero] at bal; exact sumNe bal
  rcases W.tableSupport t tablesNe with ⟨mc, _, eq⟩ | ⟨e, he, eq⟩
  · exact absurd eq.symm (callZero mc)
  · have typeM : m.value.type = .tuple (List.replicate m.value.words.length .field) := by
      simp only [Activation.compile, List.mem_map] at hm
      obtain ⟨m0, hm0, rfl⟩ := hm
      exact W.shaped.memory p.1 (W.chips p hp) m0 hm0
    simp only [t, encodeRom, List.cons.injEq] at eq
    obtain ⟨_, _, addr, words⟩ := eq
    have : e = (m.address.denote p.2, m.value.map (Circuit.ArithExpr.denote p.2)) := by
      obtain ⟨ea, ev⟩ := e
      simp only at addr words
      have ty := W.romPacked _ he
      simp only at ty
      cases ev
      simp only [WireValue.map, WireValue.mk.injEq, Prod.mk.injEq] at *
      refine ⟨addr.symm, ?_, words.symm⟩
      rw [ty, typeM, ← words]; simp
    rw [← this]; exact he

/-- A claim the memo checker requires, other than a fixed-table claim, is
the conclusion of some active row. -/
theorem WideEither.provider {q : Message F} (notStatic : ¬ source.MapClaim q)
    (required : q = root ∨ ∃ p ∈ insts, q ∈ (Activation.compile p.1).requirements p.2) :
    ∃ p ∈ insts, p.2 p.1.numVars = 1 ∧ p.1.conclusion p.2 = q := by
  have qChannel : q.channel ∈ channels source plan.singles root := by
    rcases required with rfl | ⟨p, hp, hq⟩
    · simp [channels]
    · obtain ⟨s, hs, rfl, _⟩ := requirement_send hq
      simp only [channels, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_singleton]
      exact Or.inl (Or.inl (Or.inr ⟨p.1, W.chips p hp, s, hs, rfl⟩))
  have chipShape : ∀ c ∈ plan.singles, c.name = q.channel →
      Erasure.messageShape q = Erasure.signature c := by
    intro c hc name
    rcases required with rfl | ⟨p, hp, hq⟩
    · exact W.shaped.rootChip c hc name
    · obtain ⟨s, hs, rfl, _⟩ := requirement_send hq
      rw [message_shape]
      exact W.shaped.calls p.1 (W.chips p hp) s hs c hc name
  have mapShape : ∀ mc ∈ source.mapClaims, mc.channel = q.channel →
      Erasure.messageShape mc = Erasure.messageShape q := by
    intro mc hmc name
    rcases required with rfl | ⟨p, hp, hq⟩
    · exact W.shaped.rootMaps mc hmc name
    · obtain ⟨s, hs, rfl, _⟩ := requirement_send hq
      rw [message_shape]
      exact W.shaped.maps p.1 (W.chips p hp) s hs mc hmc name
  have idEq : ∀ x ∈ channels source plan.singles root, ∀ y ∈ channels source plan.singles root,
      (idOf x : F) = (idOf y : F) → x = y := fun x hx y hy h =>
    W.shaped.ids x hx y hy (W.small.inj (W.shaped.idBound x hx) (W.shaped.idBound y hy) h)
  set t := encode idOf q
  have bal := W.at t
  have romZero : ∀ e : F × WireValue F, encodeRom e ≠ t := by
    intro e h
    have := congrArg List.head? h
    simp [encode, t, encodeRom] at this
    exact W.call_ne_rom this.symm
  have mem0 : ∀ p, (memVals p t).sum = 0 := fun p => by
    apply List.sum_eq_zero; intro x hx
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hx
    simp [romZero]
  have tables0 : tables t = 0 := by
    by_contra ne
    rcases W.tableSupport t ne with ⟨mc, hmc, eq⟩ | ⟨e, _, eq⟩
    · have ids := congrArg (fun l => l.tail.head?) eq
      simp [encode, t] at ids
      have same : q.channel = mc.channel := idEq _ qChannel _ (by
        simp only [channels, List.mem_append, List.mem_map]
        exact Or.inl (Or.inr ⟨mc, hmc, rfl⟩)) ids
      have := encode_inj eq.symm same.symm (mapShape mc hmc same.symm)
      exact notStatic (this ▸ hmc)
    · exact romZero e eq.symm
  simp only [mem0, add_zero, tables0] at bal
  have split : (insts.map fun p => recvCoef idOf p t + (sendVals idOf p t).sum).sum =
      (insts.map fun p => recvCoef idOf p t).sum + (insts.map fun p => (sendVals idOf p t).sum).sum := by
    rw [← List.sum_map_add]
  rw [split] at bal
  have ySum : (insts.flatMap (fun p => sendVals idOf p t) ++
      [if encode idOf root = t then (1 : F) else 0]).sum ≠ 0 := by
    apply zero_one_sum W.small
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨p, hp, hx⟩ := List.mem_flatMap.mp hx
        exact W.sendVals_bits hp t x hx
      · simp only [List.mem_singleton] at hx; split at hx <;> simp [hx]
    · rcases required with rfl | ⟨p, hp, hq⟩
      · simp [t]
      · obtain ⟨s, _, _, s', hs', enabled, msg⟩ := requirement_send hq
        refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨p, hp, List.mem_map.mpr ⟨s', hs', ?_⟩⟩)
        simp [t, msg, enabled]
    · simpa using W.sendLength (t := t)
  rw [List.sum_append, List.sum_singleton, sum_flatMap'] at ySum
  have recvNe : (insts.map fun p => recvCoef idOf p t).sum ≠ 0 := by
    intro h
    apply ySum
    rw [h, zero_add] at bal
    exact bal
  obtain ⟨x, hx, ne⟩ := exists_ne_zero_of_sum recvNe
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  simp only [recvCoef] at ne
  split at ne
  · rename_i enc
    have mult : p.2 (p.1.numVars + 1) ≠ 0 := fun h => ne (by simp [h])
    have active : p.2 p.1.numVars = 1 := by
      have := (W.parts hp).2
      rcases mul_eq_zero.mp this with h | h
      · exact (sub_eq_zero.mp h).symm
      · exact absurd h mult
    refine ⟨p, hp, active, ?_⟩
    have ids := congrArg (fun l => l.tail.head?) enc
    simp [encode, t, Chip.conclusion] at ids
    have pChannel : p.1.name ∈ channels source plan.singles root := by
      simp only [channels, List.mem_append, List.mem_map]
      exact Or.inl (Or.inl (Or.inl ⟨p.1, W.chips p hp, rfl⟩))
    have same : p.1.name = q.channel := idEq _ pChannel _ qChannel ids
    apply encode_inj enc same
    rw [conclusion_shape]
    exact (chipShape p.1 (W.chips p hp) same).symm
  · exact absurd rfl ne

/-- Rows of the lowered chips with balanced lookups are accepted by the memo
checker of the plan, with integer weights chosen by `Balance.weigh`. -/
theorem WideEither.checkMemo (activated : plan.WellFormedActivation)
    (context : source.checkContext rom root = .ok ()) :
    ∃ rows : List (WeightedRow F), rows.length ≤ insts.length ∧
      plan.checkMemo rom root rows = .ok () := by
  let actives := insts.filter fun p => p.2 p.1.numVars = 1
  let rowOf : Chip F × (Circuit.Var → F) → Circuit.Row F := fun p =>
    Row.ofAssignment p.1.name (p.1.numVars + 1) p.2
  let claimsOf : Chip F × (Circuit.Var → F) → RuleClaims (Message F) := fun p =>
    ((Activation.compile p.1).conclusion p.2, (Activation.compile p.1).requirements p.2)
  let rules := actives.map claimsOf
  let static : Message F → Bool := fun c => decide (source.MapClaim c)
  let weighted := Balance.weigh (Balance.required static root rules) rules
  have fst : weighted.map Prod.fst = actives.map claimsOf := Balance.weigh_rules _ _
  have len : weighted.length = actives.length := by
    simpa using congrArg List.length fst
  have activeMem : ∀ p ∈ actives, p ∈ insts ∧ p.2 p.1.numVars = 1 := fun p hp => by
    simpa [actives] using hp
  have weighOk : ∀ x ∈ actives.zip weighted,
      plan.weigh rom ⟨rowOf x.1, x.2.2⟩ = .ok (some x.2) := by
    intro x hx
    have hp := activeMem x.1 (List.of_mem_zip hx).1
    have claim := zip_fst claimsOf actives weighted fst x hx
    obtain ⟨formed, formedA⟩ := activated x.1.1 (W.chips _ hp.1)
    have finite := Chip.finiteAssignment formedA x.1.2 rom
    have valid : (Activation.compile x.1.1).ValidAssignment rom x.1.2 :=
      ⟨(W.parts hp.1).1, W.memory_valid hp.1⟩
    have check : (Activation.compile x.1.1).checkRow rom (rowOf x.1) = .ok (claimsOf x.1) := by
      apply Chip.checkRow_iff.mpr
      refine ⟨⟨formedA, Row.ofAssignment_length _ _ _, (finite.1.mp valid)⟩, ?_⟩
      simp only [claimsOf]
      exact Prod.ext finite.2.1 finite.2.2
    have sel : (rowOf x.1).assignment x.1.1.numVars = 1 := by
      simp only [rowOf]
      rw [Row.ofAssignment_agree x.1.1.name (x.1.1.numVars + 1) x.1.2 x.1.1.numVars (Nat.lt_succ_self _)]
      exact hp.2
    have named : (rowOf x.1).chip = x.1.1.name := rfl
    simp only [Grouping.Plan.weigh, Grouping.Plan.inspectRow, named,
      find_single plan (W.chips _ hp.1), check, sel, ite_true]
    rw [show x.2 = (x.2.1, x.2.2) from rfl, claim]
  let rows : List (WeightedRow F) := (actives.zip weighted).map fun x => ⟨rowOf x.1, x.2.2⟩
  have mapped : rows.mapM (plan.weigh rom) = .ok (weighted.map some) := by
    have := mapM_map_ok (actives.zip weighted) (fun x => (⟨rowOf x.1, x.2.2⟩ : WeightedRow F))
      (plan.weigh rom) (fun x => some x.2) weighOk
    rw [this, show (fun x : (Chip F × (Circuit.Var → F)) × (RuleClaims (Message F) × Int) => some x.2) =
      some ∘ Prod.snd from rfl, ← List.map_map, List.map_snd_zip (by omega)]
  have active : Grouping.activeRules (weighted.map some) = weighted := by
    simp [Grouping.activeRules, List.filterMap_map]
  have covered : ∀ claim ∈ Balance.required static root rules, ∃ rule ∈ rules, rule.1 = claim := by
    intro claim hclaim
    simp only [Balance.required, List.mem_filter, Bool.not_eq_true', static,
      decide_eq_false_iff_not] at hclaim
    obtain ⟨member, notStatic⟩ := hclaim
    have required : claim = root ∨ ∃ p ∈ insts, claim ∈ (Activation.compile p.1).requirements p.2 := by
      rcases List.mem_cons.mp member with rfl | member
      · exact Or.inl rfl
      · obtain ⟨rule, hrule, hc⟩ := List.mem_flatMap.mp member
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hrule
        exact Or.inr ⟨p, (activeMem p hp).1, hc⟩
    obtain ⟨p, hp, act, conc⟩ := W.provider notStatic required
    exact ⟨claimsOf p, List.mem_map.mpr ⟨p, by simp [actives, hp, act], rfl⟩, conc⟩
  refine ⟨rows, by simp [rows, len]; exact List.length_filter_le _ _, ?_⟩
  have zero := Balance.weigh_balanced (static := static) (root := root) covered
  simp only [Grouping.Plan.checkMemo, context, mapped, active]
  simp only [weighted]
  simp [static] at zero ⊢
  exact zero

end Main

/-- info: 'Aiur.Tiling.Bridge.WideEither.checkMemo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WideEither.checkMemo

end Aiur.Tiling.Bridge

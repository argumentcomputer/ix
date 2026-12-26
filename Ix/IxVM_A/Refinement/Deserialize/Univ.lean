import Ix.IxVM_A.Refinement.Deserialize.Base

/-! # Universe representation (`RepUniv`) and `deserializeUniv_refines`

Factored per-arm refinement proofs for `IxonDeserialize::get_univ`,
`IxonDeserialize::get_univ_list`, and `IxonDeserialize::get_univs`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace IxVM.Refinement.Deserialize

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open IxVM_A (F)
open IxVM.Refinement.TagN

/-! ## Universe representation (`RepUniv`) and `deserializeUniv_refines` -/

/-- Canonical `SourceValue F` representation of an `Ixon.Univ` in `h : Heap F`.
Universe nodes are `Ixon::Univ` enum values whose recursive child fields
(`Succ`, `Max`, `IMax`) are heap pointers `.ptr (.enum "Ixon::Univ") addr`. -/
inductive RepUniv (h : Heap F) : Ixon.Univ → SourceValue F → Prop where
  | zero :
      RepUniv h .zero (.construct "Ixon::Univ" "Zero" [])
  | succ {u : Ixon.Univ} {addr : Nat} {v : SourceValue F}
      (cell : h[addr]? = some v)
      (innerRep : RepUniv h u v) :
      RepUniv h (.succ u) (.construct "Ixon::Univ" "Succ" [.ptr (.enum "Ixon::Univ") addr])
  | max {a b : Ixon.Univ} {addrA addrB : Nat} {va vb : SourceValue F}
      (cellA : h[addrA]? = some va)
      (cellB : h[addrB]? = some vb)
      (repA : RepUniv h a va)
      (repB : RepUniv h b vb) :
      RepUniv h (.max a b)
        (.construct "Ixon::Univ" "Max"
          [.ptr (.enum "Ixon::Univ") addrA, .ptr (.enum "Ixon::Univ") addrB])
  | imax {a b : Ixon.Univ} {addrA addrB : Nat} {va vb : SourceValue F}
      (cellA : h[addrA]? = some va)
      (cellB : h[addrB]? = some vb)
      (repA : RepUniv h a va)
      (repB : RepUniv h b vb) :
      RepUniv h (.imax a b)
        (.construct "Ixon::Univ" "IMax"
          [.ptr (.enum "Ixon::Univ") addrA, .ptr (.enum "Ixon::Univ") addrB])
  | var (idx : UInt64) :
      RepUniv h (.var idx) (.construct "Ixon::Univ" "Var" [u64Value idx.toNat])

theorem RepUniv.value_type {h : Heap F} {u : Ixon.Univ} {v : SourceValue F}
    (rep : RepUniv h u v) : v.type = .enum "Ixon::Univ" := by
  cases rep <;> simp only [value_type_construct]

theorem RepUniv.mono {h₁ h₂ : Heap F} {u : Ixon.Univ} {v : SourceValue F}
    (ext : Heap.Extends h₁ h₂) (rep : RepUniv h₁ u v) : RepUniv h₂ u v := by
  induction rep with
  | zero => exact .zero
  | succ cell _ ih => exact .succ (ext.getElem?_eq cell) ih
  | max cellA cellB _ _ ihA ihB =>
      exact .max (ext.getElem?_eq cellA) (ext.getElem?_eq cellB) ihA ihB
  | imax cellA cellB _ _ ihA ihB =>
      exact .imax (ext.getElem?_eq cellA) (ext.getElem?_eq cellB) ihA ihB
  | var idx => exact .var idx

theorem repUniv_heapMono₂ : HeapMono₂ RepUniv :=
  fun _ _ _ _ ext rep => rep.mono ext

theorem buildSuccChainSpec_extends (base : SourceValue F) (count : Nat) (h : Heap F) :
    Heap.Extends h (buildSuccChainSpec base count h).2 := by
  induction count with
  | zero => exact Heap.Extends.refl h
  | succ count ih =>
    dsimp only [buildSuccChainSpec]
    exact ih.trans (Heap.Extends.snoc _ _)

theorem buildSuccChainSpec_rep {base : SourceValue F} {u : Ixon.Univ} (count : Nat) {h : Heap F}
    (hrep : RepUniv h u base) :
    RepUniv (buildSuccChainSpec base count h).2 (u.addSucc count) (buildSuccChainSpec base count h).1 := by
  induction count with
  | zero => exact hrep
  | succ count ih =>
    dsimp only [buildSuccChainSpec, Ixon.Univ.addSucc]
    rw [ih.value_type]
    exact .succ (by simp) (ih.mono (Heap.Extends.snoc _ _))

/-- Canonical `SourceValue F` representation of a heap-allocated `&Ixon::Univ`
pointer (`(.ptr (.enum "Ixon::Univ") addr)` pointing to a `RepUniv` cell). -/
def RepUnivPtr (h : Heap F) (u : Ixon.Univ) (ptr : SourceValue F) : Prop :=
  ∃ addr v, ptr = .ptr (.enum "Ixon::Univ") addr ∧ h[addr]? = some v ∧ RepUniv h u v

theorem RepUnivPtr.mono {h₁ h₂ : Heap F} {u : Ixon.Univ} {ptr : SourceValue F}
    (ext : Heap.Extends h₁ h₂) (rep : RepUnivPtr h₁ u ptr) : RepUnivPtr h₂ u ptr := by
  rcases rep with ⟨addr, v, rfl, cell, uRep⟩
  exact ⟨addr, v, rfl, ext.getElem?_eq cell, uRep.mono ext⟩

theorem repUnivPtr_heapMono₂ : HeapMono₂ RepUnivPtr :=
  fun _ _ _ _ ext rep => rep.mono ext

/-- The prepared enum symbol for `Lists::Node<&Ixon::Univ>`. -/
abbrev univListEnum : String :=
  instanceName [] "Lists::Node" (some [(.ptr (.named "Ixon::Univ" []))])

/-- Read `count` universe levels in wire order using `Ixon.getUniv`. -/
def getUnivChildren : Nat → Ixon.GetM (List Ixon.Univ)
  | 0 => pure []
  | count + 1 => do
    let head ← Ixon.getUniv
    let tail ← getUnivChildren count
    return head :: tail

/-! ### Factored per-arm refinement lemmas for `IxonDeserialize::get_univ` -/

private abbrev UnivPost (bytes : List UInt8) (i : Nat) (h h' : Heap F) (r : SourceValue F) : Prop :=
  Heap.Extends h h' ∧
  ∃ (u : Ixon.Univ) (n : Nat) (uVal restPtr : SourceValue F),
    0 < n ∧
    (bytes.drop (i + n)).length < (bytes.drop i).length ∧
    (∀ fuel, (bytes.drop i).length < fuel →
      Ixon.getUnivFuel fuel { idx := i, bytes := ⟨bytes.toArray⟩ } =
        .ok u { idx := i + n, bytes := ⟨bytes.toArray⟩ }) ∧
    r = .tuple [uVal, restPtr] ∧
    RepUniv h' u uVal ∧
    Aiur.Library.Bytes.RepByteStream byteStreamEnum h' (bytes.drop (i + n)) restPtr

private def UnivRefinesAtUpTo (bytes : List UInt8) (bound : Nat) : Prop :=
  ∀ {j : Nat} {stream r : SourceValue F} {h h' : Heap F},
    (bytes.drop j).length < bound →
    Aiur.Library.Bytes.RepByteStream byteStreamEnum h (bytes.drop j) stream →
    EvalFn W "IxonDeserialize::get_univ" [stream] h r h' →
    UnivPost bytes j h h' r

private theorem deserializeUniv_arm0_zero {bytes : List UInt8} {i n1 : Nat} {t : Ixon.TagN}
    {locals : Environment F Nat} {restPtr1 r : SourceValue F} {h h' : Heap F}
    (hok1 : Ixon.getTagN 2 { idx := i, bytes := ⟨bytes.toArray⟩ } =
      .ok t { idx := i + n1, bytes := ⟨bytes.toArray⟩ })
    (hflag0 : t.flag = 0) (hval0 : t.value = 0)
    (hn1_pos : 0 < n1)
    (hdrop_lt1 : (bytes.drop (i + n1)).length < (bytes.drop i).length)
    (hrep1 : Aiur.Library.Bytes.RepByteStream byteStreamEnum h (bytes.drop (i + n1)) restPtr1)
    (hs : locals.find? (·.1 == "s") = some ("s", restPtr1))
    (d53 : EvalExpr W [] locals
      (.tuple [.construct "Ixon::Univ" (some []) "Zero" [], .var "s"]) h r h') :
    UnivPost bytes i h h' r := by
  obtain ⟨vs55, args56, rfl⟩ := d53.tuple_inv
  obtain ⟨v57, vs58, m59, rfl, d60, args61⟩ := args56.cons_inv
  obtain ⟨vs62, args63, rfl⟩ := d60.construct_inv
  obtain ⟨rfl, rfl⟩ := args63.nil_inv
  obtain ⟨v64, vs65, m66, rfl, d67, args68⟩ := args61.cons_inv
  obtain ⟨l69, rfl⟩ := d67.var_inv
  rw [hs, Option.some.injEq, Prod.mk.injEq] at l69; rcases l69 with ⟨_, rfl⟩
  obtain ⟨rfl, rfl⟩ := args68.nil_inv
  refine ⟨Heap.Extends.refl h', .zero, n1, .construct "Ixon::Univ" "Zero" [], restPtr1,
    hn1_pos, hdrop_lt1, fun fuel hfuel => ?_, rfl, .zero, hrep1⟩
  obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 := ⟨fuel - 1, by omega⟩
  simp only [Ixon.getUnivFuel, Ixon.getUnivFromTag, bind, EStateM.bind, pure, EStateM.pure,
    hok1, hflag0, hval0, beq_self_eq_true, ↓reduceIte]

private theorem deserializeUniv_arm0_succ {bytes : List UInt8} {i n1 : Nat} {t : Ixon.TagN}
    {locals : Environment F Nat} {restPtr1 r : SourceValue F} {h h' : Heap F}
    (hok1 : Ixon.getTagN 2 { idx := i, bytes := ⟨bytes.toArray⟩ } =
      .ok t { idx := i + n1, bytes := ⟨bytes.toArray⟩ })
    (hflag0 : t.flag = 0) (hval_ne : t.value ≠ 0)
    (hn1_pos : 0 < n1)
    (hdrop_lt1 : (bytes.drop (i + n1)).length < (bytes.drop i).length)
    (hrep1 : Aiur.Library.Bytes.RepByteStream byteStreamEnum h (bytes.drop (i + n1)) restPtr1)
    (hIH1 : UnivRefinesAtUpTo bytes ((bytes.drop (i + n1)).length + 1))
    (hs : locals.find? (·.1 == "s") = some ("s", restPtr1))
    (hsize : locals.find? (·.1 == "size") = some ("size", u64Value t.value.toNat))
    (d53 : EvalExpr W [] locals
      (.letValue (.tuple [.bind "base", .bind "s2"])
        (.call "IxonDeserialize::get_univ" (some []) [.var "s"])
        (.tuple
          [.call "IxonDeserialize::build_succ_chain" (some []) [.var "base", .var "size"],
           .var "s2"])) h r h') :
    UnivPost bytes i h h' r := by
  obtain ⟨v55, m56, bs57, d58, mt59, d60⟩ := d53.letValue_inv
  obtain ⟨vs61, m62, args63, callee64⟩ := d58.call_inv
  obtain ⟨v65, vs66, m67, rfl, d68, args69⟩ := args63.cons_inv
  obtain ⟨l70, rfl⟩ := d68.var_inv
  rw [hs, Option.some.injEq, Prod.mk.injEq] at l70; rcases l70 with ⟨_, rfl⟩
  obtain ⟨rfl, rfl⟩ := args69.nil_inv
  rw [instanceName_plain_some] at callee64
  obtain ⟨ext1, base, n2, baseVal, restPtr2, hn2_pos, hdrop_lt2, hfuel_base, rfl, baseRep, hrep2⟩ :=
    hIH1 (Nat.lt_succ_self _) hrep1 callee64
  obtain rfl := matchPattern_tuple2_bind rfl mt59
  obtain ⟨vs71, args72, rfl⟩ := d60.tuple_inv
  obtain ⟨v73, vs74, m75, rfl, d76, args77⟩ := args72.cons_inv
  obtain ⟨vs78, m79, args80, callee81⟩ := d76.call_inv
  obtain ⟨v82, vs83, m84, rfl, d85, args86⟩ := args80.cons_inv
  obtain ⟨l87, rfl⟩ := d85.var_inv
  simp only [List.cons_append, List.find?_cons, beq_self_eq_true, Option.some.injEq,
    Prod.mk.injEq] at l87
  rcases l87 with ⟨_, rfl⟩
  obtain ⟨v88, vs89, m90, rfl, d91, args92⟩ := args86.cons_inv
  obtain ⟨l93, rfl⟩ := d91.var_inv
  simp only [List.cons_append, List.nil_append, List.find?_cons,
    show ("base" == "size") = false by decide,
    show ("s2" == "size") = false by decide, hsize, Option.some.injEq, Prod.mk.injEq] at l93
  rcases l93 with ⟨_, rfl⟩
  obtain ⟨rfl, rfl⟩ := args92.nil_inv
  rw [instanceName_plain_some] at callee81
  have hchain := buildSuccChain_refines baseVal t.value.toNat_lt callee81
  obtain ⟨v94, vs95, m96, rfl, d97, args98⟩ := args77.cons_inv
  obtain ⟨l99, rfl⟩ := d97.var_inv
  simp only [List.cons_append, List.find?_cons, show ("base" == "s2") = false by decide,
    beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at l99
  rcases l99 with ⟨_, rfl⟩
  obtain ⟨rfl, rfl⟩ := args98.nil_inv
  have hv73 : v73 = (buildSuccChainSpec baseVal t.value.toNat m79).1 := congrArg Prod.fst hchain
  have hh' : h' = (buildSuccChainSpec baseVal t.value.toNat m79).2 := congrArg Prod.snd hchain
  subst hv73 hh'
  have ext2 := buildSuccChainSpec_extends baseVal t.value.toNat m79
  rw [Nat.add_assoc] at hdrop_lt2 hrep2
  refine ⟨ext1.trans ext2, base.addSucc t.value.toNat, n1 + n2,
    (buildSuccChainSpec baseVal t.value.toNat m79).1, restPtr2,
    by omega, Nat.lt_trans hdrop_lt2 hdrop_lt1, fun fuel hfuel => ?_, rfl,
    buildSuccChainSpec_rep t.value.toNat baseRep,
    Aiur.Library.Bytes.repByteStream_heapMono₂ byteStreamEnum ext2 hrep2⟩
  obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 := ⟨fuel - 1, by omega⟩
  have hbase_ok := hfuel_base fuel' (by omega)
  rw [Nat.add_assoc] at hbase_ok
  have hbeq : (t.value == 0) = false := beq_false_of_ne hval_ne
  simp only [Ixon.getUnivFuel, Ixon.getUnivFromTag, bind, EStateM.bind, pure, EStateM.pure,
    hok1, hflag0, hbeq, Bool.false_eq_true, ↓reduceIte, hbase_ok]

private theorem deserializeUniv_arm0 {bytes : List UInt8} {i n1 : Nat} {t : Ixon.TagN}
    {locals : Environment F Nat} {restPtr1 r : SourceValue F} {h h' : Heap F}
    (hok1 : Ixon.getTagN 2 { idx := i, bytes := ⟨bytes.toArray⟩ } =
      .ok t { idx := i + n1, bytes := ⟨bytes.toArray⟩ })
    (hflag0 : t.flag = 0)
    (hn1_pos : 0 < n1)
    (hdrop_lt1 : (bytes.drop (i + n1)).length < (bytes.drop i).length)
    (hrep1 : Aiur.Library.Bytes.RepByteStream byteStreamEnum h (bytes.drop (i + n1)) restPtr1)
    (hIH1 : UnivRefinesAtUpTo bytes ((bytes.drop (i + n1)).length + 1))
    (hs : locals.find? (·.1 == "s") = some ("s", restPtr1))
    (hsize : locals.find? (·.1 == "size") = some ("size", u64Value t.value.toNat))
    (d29 : EvalExpr W [] locals
      (.letValue (.bind "is_zero")
        (.call "UInt64::is_zero" (some []) [.var "size"])
        (.matchValue (.var "is_zero")
          [(.literal 1, .tuple [.construct "Ixon::Univ" (some []) "Zero" [], .var "s"]),
           (.literal 0,
             .letValue (.tuple [.bind "base", .bind "s2"])
               (.call "IxonDeserialize::get_univ" (some []) [.var "s"])
               (.tuple
                 [.call "IxonDeserialize::build_succ_chain" (some []) [.var "base", .var "size"],
                  .var "s2"]))])) h r h') :
    UnivPost bytes i h h' r := by
  obtain ⟨v31, m32, bs33, d34, mt35, d36⟩ := d29.letValue_inv
  obtain ⟨vs37, m38, args39, callee40⟩ := d34.call_inv
  obtain ⟨v41, vs42, m43, rfl, d44, args45⟩ := args39.cons_inv
  obtain ⟨l46, rfl⟩ := d44.var_inv
  rw [hsize, Option.some.injEq, Prod.mk.injEq] at l46; rcases l46 with ⟨_, rfl⟩
  obtain ⟨rfl, rfl⟩ := args45.nil_inv
  rw [instanceName_plain_some] at callee40
  obtain ⟨rfl, rfl⟩ := u64IsZero_refines t.value.toNat_lt callee40
  rw [matchPattern_bind] at mt35
  simp only [Except.ok.injEq, Option.some.injEq] at mt35; subst mt35
  obtain ⟨v47, m48, bs49, body50, d51, sel52, d53⟩ := d36.matchValue_inv
  obtain ⟨l54, rfl⟩ := d51.var_inv
  simp only [List.cons_append, List.find?_cons, beq_self_eq_true, Option.some.injEq,
    Prod.mk.injEq] at l54
  rcases l54 with ⟨_, rfl⟩
  have hs' : ([("is_zero", Value.field (if t.value.toNat = 0 then 1 else 0))] ++ locals).find?
      (·.1 == "s") = some ("s", restPtr1) := by
    simp only [List.cons_append, List.nil_append, List.find?_cons,
      show ("is_zero" == "s") = false by decide, hs]
  have hsize' : ([("is_zero", Value.field (if t.value.toNat = 0 then 1 else 0))] ++ locals).find?
      (·.1 == "size") = some ("size", u64Value t.value.toNat) := by
    simp only [List.cons_append, List.nil_append, List.find?_cons,
      show ("is_zero" == "size") = false by decide, hsize]
  rcases selectArm_literal_inv sel52 with ⟨hiz1, rfl, rfl⟩ | ⟨hneq1, sel53⟩
  · have hval0 : t.value = 0 := by
      apply UInt64.toNat_inj.mp
      by_contra hne
      simp only [UInt64.toNat_zero] at hne
      simp only [hne, ↓reduceIte, Value.field.injEq] at hiz1
      exact zero_ne_one hiz1
    clear hiz1 hIH1 hsize hsize'
    exact deserializeUniv_arm0_zero hok1 hflag0 hval0 hn1_pos hdrop_lt1 hrep1 hs' d53
  · clear hneq1
    rcases selectArm_literal_inv sel53 with ⟨hiz0, rfl, rfl⟩ | ⟨_, sel54⟩
    · have hval_ne : t.value ≠ 0 := by
        intro h0
        have h0' : t.value.toNat = 0 := congrArg UInt64.toNat h0
        simp only [h0', ↓reduceIte, Value.field.injEq] at hiz0
        exact one_ne_zero hiz0
      clear hiz0
      exact deserializeUniv_arm0_succ hok1 hflag0 hval_ne hn1_pos hdrop_lt1 hrep1 hIH1 hs' hsize' d53
    · simp only [SourceSemantics.selectArm] at sel54; cases sel54

private theorem deserializeUniv_arm1_max {bytes : List UInt8} {i n1 : Nat} {t : Ixon.TagN}
    {locals : Environment F Nat} {restPtr1 r : SourceValue F} {h h' : Heap F}
    (hok1 : Ixon.getTagN 2 { idx := i, bytes := ⟨bytes.toArray⟩ } =
      .ok t { idx := i + n1, bytes := ⟨bytes.toArray⟩ })
    (hflag1 : t.flag = 1)
    (hn1_pos : 0 < n1)
    (hdrop_lt1 : (bytes.drop (i + n1)).length < (bytes.drop i).length)
    (hrep1 : Aiur.Library.Bytes.RepByteStream byteStreamEnum h (bytes.drop (i + n1)) restPtr1)
    (hIH1 : UnivRefinesAtUpTo bytes ((bytes.drop (i + n1)).length + 1))
    (hs : locals.find? (·.1 == "s") = some ("s", restPtr1))
    (d29 : EvalExpr W [] locals
      (.letValue (.tuple [.bind "a", .bind "s2"])
        (.call "IxonDeserialize::get_univ" (some []) [.var "s"])
        (.letValue (.tuple [.bind "b", .bind "s3"])
          (.call "IxonDeserialize::get_univ" (some []) [.var "s2"])
          (.tuple
            [.construct "Ixon::Univ" (some []) "Max" [.store (.var "a"), .store (.var "b")],
             .var "s3"]))) h r h') :
    UnivPost bytes i h h' r := by
  obtain ⟨v31, m32, bs33, d34, mt35, d36⟩ := d29.letValue_inv
  obtain ⟨vs37, m38, args39, callee40⟩ := d34.call_inv
  obtain ⟨v41, vs42, m43, rfl, d44, args45⟩ := args39.cons_inv
  obtain ⟨l46, rfl⟩ := d44.var_inv
  rw [hs, Option.some.injEq, Prod.mk.injEq] at l46; rcases l46 with ⟨_, rfl⟩
  obtain ⟨rfl, rfl⟩ := args45.nil_inv
  rw [instanceName_plain_some] at callee40
  obtain ⟨ext1, a, n2, aVal, restPtr2, hn2_pos, hdrop_lt2, hfuel_a, rfl, repA, hrep2⟩ :=
    hIH1 (Nat.lt_succ_self _) hrep1 callee40
  obtain rfl := matchPattern_tuple2_bind rfl mt35
  obtain ⟨v47, m48, bs49, d50, mt51, d52⟩ := d36.letValue_inv
  obtain ⟨vs53, m54, args55, callee56⟩ := d50.call_inv
  obtain ⟨v57, vs58, m59, rfl, d60, args61⟩ := args55.cons_inv
  obtain ⟨l62, rfl⟩ := d60.var_inv
  simp only [List.cons_append, List.find?_cons, show ("a" == "s2") = false by decide,
    beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at l62
  rcases l62 with ⟨_, rfl⟩
  obtain ⟨rfl, rfl⟩ := args61.nil_inv
  rw [instanceName_plain_some] at callee56
  obtain ⟨ext2, b, n3, bVal, restPtr3, hn3_pos, hdrop_lt3, hfuel_b, rfl, repB, hrep3⟩ :=
    hIH1 (Nat.lt_succ_of_lt hdrop_lt2) hrep2 callee56
  obtain rfl := matchPattern_tuple2_bind rfl mt51
  obtain ⟨vs63, args64, rfl⟩ := d52.tuple_inv
  obtain ⟨v65, vs66, m67, rfl, d68, args69⟩ := args64.cons_inv
  obtain ⟨vs70, args71, rfl⟩ := d68.construct_inv
  obtain ⟨v72, vs73, m74, rfl, d75, args76⟩ := args71.cons_inv
  obtain ⟨v77, m78, d79, rfl, rfl⟩ := d75.store_inv
  obtain ⟨l80, rfl⟩ := d79.var_inv
  simp only [List.cons_append, List.nil_append, List.find?_cons, show ("b" == "a") = false by decide,
    show ("s3" == "a") = false by decide, beq_self_eq_true,
    Option.some.injEq, Prod.mk.injEq] at l80
  rcases l80 with ⟨_, rfl⟩
  obtain ⟨v81, vs82, m83, rfl, d84, args85⟩ := args76.cons_inv
  obtain ⟨v86, m87, d88, rfl, rfl⟩ := d84.store_inv
  obtain ⟨l89, rfl⟩ := d88.var_inv
  simp only [List.cons_append, List.find?_cons, beq_self_eq_true, Option.some.injEq,
    Prod.mk.injEq] at l89
  rcases l89 with ⟨_, rfl⟩
  obtain ⟨rfl, rfl⟩ := args85.nil_inv
  obtain ⟨v90, vs91, m92, rfl, d93, args94⟩ := args69.cons_inv
  obtain ⟨l95, rfl⟩ := d93.var_inv
  simp only [List.cons_append, List.find?_cons, show ("b" == "s3") = false by decide,
    beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at l95
  rcases l95 with ⟨_, rfl⟩
  obtain ⟨rfl, rfl⟩ := args94.nil_inv
  have ext_a := Heap.Extends.snoc m78 aVal
  have ext_b := Heap.Extends.snoc (m78 ++ [aVal]) bVal
  have cellA : ((m78 ++ [aVal]) ++ [bVal])[m78.length]? = some aVal :=
    ext_b.getElem?_eq (by simp)
  have cellB : ((m78 ++ [aVal]) ++ [bVal])[(m78 ++ [aVal]).length]? = some bVal := by simp
  have repA' := repA.mono ((ext2.trans ext_a).trans ext_b)
  have repB' := repB.mono (ext_a.trans ext_b)
  rw [repA.value_type, repB.value_type]
  have hdrop_total : (bytes.drop (i + (n1 + n2 + n3))).length < (bytes.drop i).length := by
    rw [show i + (n1 + n2 + n3) = i + n1 + n2 + n3 by omega]
    exact Nat.lt_trans hdrop_lt3 (Nat.lt_trans hdrop_lt2 hdrop_lt1)
  rw [show i + n1 + n2 + n3 = i + (n1 + n2 + n3) by omega] at hrep3
  refine ⟨((ext1.trans ext2).trans ext_a).trans ext_b, .max a b, n1 + n2 + n3,
    .construct "Ixon::Univ" "Max"
      [.ptr (.enum "Ixon::Univ") m78.length,
       .ptr (.enum "Ixon::Univ") (m78 ++ [aVal]).length],
    restPtr3, by omega, hdrop_total, fun fuel hfuel => ?_, rfl,
    .max cellA cellB repA' repB',
    Aiur.Library.Bytes.repByteStream_heapMono₂ byteStreamEnum (ext_a.trans ext_b) hrep3⟩
  obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 := ⟨fuel - 1, by omega⟩
  have ha_ok := hfuel_a fuel' (by omega)
  have hb_ok := hfuel_b fuel' (by omega)
  rw [show i + n1 + n2 + n3 = i + (n1 + n2 + n3) by omega] at hb_ok
  simp only [Ixon.getUnivFuel, Ixon.getUnivFromTag, bind, EStateM.bind, pure, EStateM.pure,
    hok1, hflag1, ha_ok, hb_ok]

private theorem deserializeUniv_arm2_imax {bytes : List UInt8} {i n1 : Nat} {t : Ixon.TagN}
    {locals : Environment F Nat} {restPtr1 r : SourceValue F} {h h' : Heap F}
    (hok1 : Ixon.getTagN 2 { idx := i, bytes := ⟨bytes.toArray⟩ } =
      .ok t { idx := i + n1, bytes := ⟨bytes.toArray⟩ })
    (hflag2 : t.flag = 2)
    (hn1_pos : 0 < n1)
    (hdrop_lt1 : (bytes.drop (i + n1)).length < (bytes.drop i).length)
    (hrep1 : Aiur.Library.Bytes.RepByteStream byteStreamEnum h (bytes.drop (i + n1)) restPtr1)
    (hIH1 : UnivRefinesAtUpTo bytes ((bytes.drop (i + n1)).length + 1))
    (hs : locals.find? (·.1 == "s") = some ("s", restPtr1))
    (d29 : EvalExpr W [] locals
      (.letValue (.tuple [.bind "a", .bind "s2"])
        (.call "IxonDeserialize::get_univ" (some []) [.var "s"])
        (.letValue (.tuple [.bind "b", .bind "s3"])
          (.call "IxonDeserialize::get_univ" (some []) [.var "s2"])
          (.tuple
            [.construct "Ixon::Univ" (some []) "IMax" [.store (.var "a"), .store (.var "b")],
             .var "s3"]))) h r h') :
    UnivPost bytes i h h' r := by
  obtain ⟨v31, m32, bs33, d34, mt35, d36⟩ := d29.letValue_inv
  obtain ⟨vs37, m38, args39, callee40⟩ := d34.call_inv
  obtain ⟨v41, vs42, m43, rfl, d44, args45⟩ := args39.cons_inv
  obtain ⟨l46, rfl⟩ := d44.var_inv
  rw [hs, Option.some.injEq, Prod.mk.injEq] at l46; rcases l46 with ⟨_, rfl⟩
  obtain ⟨rfl, rfl⟩ := args45.nil_inv
  rw [instanceName_plain_some] at callee40
  obtain ⟨ext1, a, n2, aVal, restPtr2, hn2_pos, hdrop_lt2, hfuel_a, rfl, repA, hrep2⟩ :=
    hIH1 (Nat.lt_succ_self _) hrep1 callee40
  obtain rfl := matchPattern_tuple2_bind rfl mt35
  obtain ⟨v47, m48, bs49, d50, mt51, d52⟩ := d36.letValue_inv
  obtain ⟨vs53, m54, args55, callee56⟩ := d50.call_inv
  obtain ⟨v57, vs58, m59, rfl, d60, args61⟩ := args55.cons_inv
  obtain ⟨l62, rfl⟩ := d60.var_inv
  simp only [List.cons_append, List.find?_cons, show ("a" == "s2") = false by decide,
    beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at l62
  rcases l62 with ⟨_, rfl⟩
  obtain ⟨rfl, rfl⟩ := args61.nil_inv
  rw [instanceName_plain_some] at callee56
  obtain ⟨ext2, b, n3, bVal, restPtr3, hn3_pos, hdrop_lt3, hfuel_b, rfl, repB, hrep3⟩ :=
    hIH1 (Nat.lt_succ_of_lt hdrop_lt2) hrep2 callee56
  obtain rfl := matchPattern_tuple2_bind rfl mt51
  obtain ⟨vs63, args64, rfl⟩ := d52.tuple_inv
  obtain ⟨v65, vs66, m67, rfl, d68, args69⟩ := args64.cons_inv
  obtain ⟨vs70, args71, rfl⟩ := d68.construct_inv
  obtain ⟨v72, vs73, m74, rfl, d75, args76⟩ := args71.cons_inv
  obtain ⟨v77, m78, d79, rfl, rfl⟩ := d75.store_inv
  obtain ⟨l80, rfl⟩ := d79.var_inv
  simp only [List.cons_append, List.nil_append, List.find?_cons, show ("b" == "a") = false by decide,
    show ("s3" == "a") = false by decide, beq_self_eq_true,
    Option.some.injEq, Prod.mk.injEq] at l80
  rcases l80 with ⟨_, rfl⟩
  obtain ⟨v81, vs82, m83, rfl, d84, args85⟩ := args76.cons_inv
  obtain ⟨v86, m87, d88, rfl, rfl⟩ := d84.store_inv
  obtain ⟨l89, rfl⟩ := d88.var_inv
  simp only [List.cons_append, List.find?_cons, beq_self_eq_true, Option.some.injEq,
    Prod.mk.injEq] at l89
  rcases l89 with ⟨_, rfl⟩
  obtain ⟨rfl, rfl⟩ := args85.nil_inv
  obtain ⟨v90, vs91, m92, rfl, d93, args94⟩ := args69.cons_inv
  obtain ⟨l95, rfl⟩ := d93.var_inv
  simp only [List.cons_append, List.find?_cons, show ("b" == "s3") = false by decide,
    beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at l95
  rcases l95 with ⟨_, rfl⟩
  obtain ⟨rfl, rfl⟩ := args94.nil_inv
  have ext_a := Heap.Extends.snoc m78 aVal
  have ext_b := Heap.Extends.snoc (m78 ++ [aVal]) bVal
  have cellA : ((m78 ++ [aVal]) ++ [bVal])[m78.length]? = some aVal :=
    ext_b.getElem?_eq (by simp)
  have cellB : ((m78 ++ [aVal]) ++ [bVal])[(m78 ++ [aVal]).length]? = some bVal := by simp
  have repA' := repA.mono ((ext2.trans ext_a).trans ext_b)
  have repB' := repB.mono (ext_a.trans ext_b)
  rw [repA.value_type, repB.value_type]
  have hdrop_total : (bytes.drop (i + (n1 + n2 + n3))).length < (bytes.drop i).length := by
    rw [show i + (n1 + n2 + n3) = i + n1 + n2 + n3 by omega]
    exact Nat.lt_trans hdrop_lt3 (Nat.lt_trans hdrop_lt2 hdrop_lt1)
  rw [show i + n1 + n2 + n3 = i + (n1 + n2 + n3) by omega] at hrep3
  refine ⟨((ext1.trans ext2).trans ext_a).trans ext_b, .imax a b, n1 + n2 + n3,
    .construct "Ixon::Univ" "IMax"
      [.ptr (.enum "Ixon::Univ") m78.length,
       .ptr (.enum "Ixon::Univ") (m78 ++ [aVal]).length],
    restPtr3, by omega, hdrop_total, fun fuel hfuel => ?_, rfl,
    .imax cellA cellB repA' repB',
    Aiur.Library.Bytes.repByteStream_heapMono₂ byteStreamEnum (ext_a.trans ext_b) hrep3⟩
  obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 := ⟨fuel - 1, by omega⟩
  have ha_ok := hfuel_a fuel' (by omega)
  have hb_ok := hfuel_b fuel' (by omega)
  rw [show i + n1 + n2 + n3 = i + (n1 + n2 + n3) by omega] at hb_ok
  simp only [Ixon.getUnivFuel, Ixon.getUnivFromTag, bind, EStateM.bind, pure, EStateM.pure,
    hok1, hflag2, ha_ok, hb_ok]

private theorem deserializeUniv_arm3_var {bytes : List UInt8} {i n1 : Nat} {t : Ixon.TagN}
    {locals : Environment F Nat} {restPtr1 r : SourceValue F} {h h' : Heap F}
    (hok1 : Ixon.getTagN 2 { idx := i, bytes := ⟨bytes.toArray⟩ } =
      .ok t { idx := i + n1, bytes := ⟨bytes.toArray⟩ })
    (hflag3 : t.flag = 3)
    (hn1_pos : 0 < n1)
    (hdrop_lt1 : (bytes.drop (i + n1)).length < (bytes.drop i).length)
    (hrep1 : Aiur.Library.Bytes.RepByteStream byteStreamEnum h (bytes.drop (i + n1)) restPtr1)
    (hsize : locals.find? (·.1 == "size") = some ("size", u64Value t.value.toNat))
    (hs : locals.find? (·.1 == "s") = some ("s", restPtr1))
    (d29 : EvalExpr W [] locals
      (.tuple [.construct "Ixon::Univ" (some []) "Var" [.var "size"], .var "s"]) h r h') :
    UnivPost bytes i h h' r := by
  obtain ⟨vs31, args32, rfl⟩ := d29.tuple_inv
  obtain ⟨v33, vs34, m35, rfl, d36, args37⟩ := args32.cons_inv
  obtain ⟨vs38, args39, rfl⟩ := d36.construct_inv
  obtain ⟨v40, vs41, m42, rfl, d43, args44⟩ := args39.cons_inv
  obtain ⟨l45, rfl⟩ := d43.var_inv
  rw [hsize, Option.some.injEq, Prod.mk.injEq] at l45; rcases l45 with ⟨_, rfl⟩
  obtain ⟨rfl, rfl⟩ := args44.nil_inv
  obtain ⟨v46, vs47, m48, rfl, d49, args50⟩ := args37.cons_inv
  obtain ⟨l51, rfl⟩ := d49.var_inv
  rw [hs, Option.some.injEq, Prod.mk.injEq] at l51; rcases l51 with ⟨_, rfl⟩
  obtain ⟨rfl, rfl⟩ := args50.nil_inv
  refine ⟨Heap.Extends.refl h', .var t.value, n1,
    .construct "Ixon::Univ" "Var" [u64Value t.value.toNat], restPtr1,
    hn1_pos, hdrop_lt1, fun fuel hfuel => ?_, rfl, .var t.value, hrep1⟩
  obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 := ⟨fuel - 1, by omega⟩
  simp only [Ixon.getUnivFuel, Ixon.getUnivFromTag, bind, EStateM.bind, pure, EStateM.pure,
    hok1, hflag3]

/-- **Every terminating derivation of `IxonDeserialize::get_univ` at reader
offset `i`** refines `Ixon.getUnivFuel fuel` for every `fuel > (bytes.drop i).length`,
extending the heap with a `RepUniv` value and advancing the stream by `n > 0`
bytes. -/
theorem deserializeUniv_refines_at {bytes : List UInt8} {i : Nat}
    {stream r : SourceValue F} {h h' : Heap F}
    (rep : Aiur.Library.Bytes.RepByteStream byteStreamEnum h (bytes.drop i) stream)
    (ev : EvalFn W "IxonDeserialize::get_univ" [stream] h r h') :
    Heap.Extends h h' ∧
    ∃ (u : Ixon.Univ) (n : Nat) (uVal restPtr : SourceValue F),
      0 < n ∧
      (bytes.drop (i + n)).length < (bytes.drop i).length ∧
      (∀ fuel, (bytes.drop i).length < fuel →
        Ixon.getUnivFuel fuel { idx := i, bytes := ⟨bytes.toArray⟩ } =
          .ok u { idx := i + n, bytes := ⟨bytes.toArray⟩ }) ∧
      r = .tuple [uVal, restPtr] ∧
      RepUniv h' u uVal ∧
      Aiur.Library.Bytes.RepByteStream byteStreamEnum h' (bytes.drop (i + n)) restPtr := by
  suffices H : ∀ m, ∀ {i : Nat} {stream r : SourceValue F} {h h' : Heap F},
      (bytes.drop i).length = m →
      Aiur.Library.Bytes.RepByteStream byteStreamEnum h (bytes.drop i) stream →
      EvalFn W "IxonDeserialize::get_univ" [stream] h r h' →
      UnivPost bytes i h h' r by
    exact H _ rfl rep ev
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro i stream r h h' hm rep ev
  have body := ev.function_inv IxVM_A.IxonDeserialize.get_univ.lookup
    (by simp [IxVM_A.IxonDeserialize.get_univ, ControlLower.hasControl])
  simp only [IxVM_A.IxonDeserialize.get_univ] at body
  obtain ⟨v0, m1, bs2, d3, mt4, d5⟩ := body.letValue_inv
  obtain ⟨vs6, m7, args8, callee9⟩ := d3.call_inv
  obtain ⟨v10, vs11, m12, rfl, d13, args14⟩ := args8.cons_inv
  obtain ⟨l15, rfl⟩ := d13.var_inv
  simp only [List.map, List.zip] at l15
  have l15' : v10 = stream := by
    change some ("stream", stream) = some ("stream", v10) at l15
    exact (Prod.mk.inj (Option.some.inj l15)).2.symm
  subst l15'
  obtain ⟨rfl, rfl⟩ := args14.nil_inv
  rw [instanceName_plain_some] at callee9
  obtain ⟨rfl, t, n1, restPtr1, hok_drop, hrep1, rfl⟩ := getTagN2_refines rep callee9
  have hok1 : Ixon.getTagN 2 { idx := i, bytes := ⟨bytes.toArray⟩ } =
      .ok t { idx := i + n1, bytes := ⟨bytes.toArray⟩ } := getTagN_drop hok_drop
  obtain ⟨hn1_pos, _⟩ := getTagN_pos hok_drop
  have hdrop_lt1 : (bytes.drop (i + n1)).length < (bytes.drop i).length := by
    rw [← List.drop_drop]
    exact drop_length_lt_of_getTagN hok_drop
  rw [List.drop_drop] at hrep1
  have hIH1 : UnivRefinesAtUpTo bytes ((bytes.drop (i + n1)).length + 1) :=
    fun hlt rep' ev' => ih _ (by omega) rfl rep' ev'
  obtain rfl := matchPattern_tuple2_bind rfl mt4
  obtain ⟨v16, m17, bs18, d19, mt20, d21⟩ := d5.letValue_inv
  obtain ⟨l22, rfl⟩ := d19.var_inv
  simp only [List.cons_append, List.find?_cons, beq_self_eq_true, Option.some.injEq,
    Prod.mk.injEq] at l22
  rcases l22 with ⟨_, rfl⟩
  obtain rfl := matchPattern_tuple2_bind rfl mt20
  obtain ⟨v23, m24, bs25, body26, d27, sel28, d29⟩ := d21.matchValue_inv
  obtain ⟨l30, rfl⟩ := d27.var_inv
  simp only [List.cons_append, List.find?_cons, beq_self_eq_true, Option.some.injEq,
    Prod.mk.injEq] at l30
  rcases l30 with ⟨_, rfl⟩
  clear hok_drop rep hm ih
  rcases selectArm_literal_inv sel28 with ⟨hc0, rfl, rfl⟩ | ⟨hneq0, sel1⟩
  · have hflag0 : t.flag = 0 :=
      UInt8.ext ((natCast_eq_zero_iff t.flag.toNat_lt).mp (Value.field.inj hc0))
    clear hc0
    exact deserializeUniv_arm0 hok1 hflag0 hn1_pos hdrop_lt1 hrep1 hIH1 rfl rfl d29
  · clear hneq0
    rcases selectArm_literal_inv sel1 with ⟨hc1, rfl, rfl⟩ | ⟨hneq1, sel2⟩
    · have hflag1 : t.flag = 1 :=
        UInt8.ext ((natCast_eq_one_iff t.flag.toNat_lt).mp (Value.field.inj hc1))
      clear hc1
      exact deserializeUniv_arm1_max hok1 hflag1 hn1_pos hdrop_lt1 hrep1 hIH1 rfl d29
    · clear hneq1
      rcases selectArm_literal_inv sel2 with ⟨hc2, rfl, rfl⟩ | ⟨hneq2, sel3⟩
      · have hflag2 : t.flag = 2 :=
          UInt8.ext ((natCast_eq_ofNat_iff (n := 2) t.flag.toNat_lt (by decide)).mp (Value.field.inj hc2))
        clear hc2
        exact deserializeUniv_arm2_imax hok1 hflag2 hn1_pos hdrop_lt1 hrep1 hIH1 rfl d29
      · clear hneq2
        rcases selectArm_literal_inv sel3 with ⟨hc3, rfl, rfl⟩ | ⟨_, sel4⟩
        · have hflag3 : t.flag = 3 :=
            UInt8.ext ((natCast_eq_ofNat_iff (n := 3) t.flag.toNat_lt (by decide)).mp (Value.field.inj hc3))
          clear hc3 hIH1
          exact deserializeUniv_arm3_var hok1 hflag3 hn1_pos hdrop_lt1 hrep1 rfl rfl d29
        · simp only [SourceSemantics.selectArm] at sel4; cases sel4

/-- **Every terminating derivation of `IxonDeserialize::get_univ` at reader
offset `i`** refines `Ixon.getUniv` at `i`, producing a `RepUniv` value and the
advanced stream pointer. -/
theorem getUniv_refines_at {bytes : List UInt8} {i : Nat}
    {stream r : SourceValue F} {h h' : Heap F}
    (rep : Aiur.Library.Bytes.RepByteStream byteStreamEnum h (bytes.drop i) stream)
    (ev : EvalFn W "IxonDeserialize::get_univ" [stream] h r h') :
    Heap.Extends h h' ∧
    ∃ (u : Ixon.Univ) (n : Nat) (uVal restPtr : SourceValue F),
      Ixon.getUniv { idx := i, bytes := ⟨bytes.toArray⟩ } =
        .ok u { idx := i + n, bytes := ⟨bytes.toArray⟩ } ∧
      r = .tuple [uVal, restPtr] ∧
      RepUniv h' u uVal ∧
      Aiur.Library.Bytes.RepByteStream byteStreamEnum h' (bytes.drop (i + n)) restPtr := by
  obtain ⟨ext, u, n, uVal, restPtr, _, _, hfuel, hr, uRep, restRep⟩ :=
    deserializeUniv_refines_at rep ev
  have hok : Ixon.getUniv { idx := i, bytes := ⟨bytes.toArray⟩ } =
      .ok u { idx := i + n, bytes := ⟨bytes.toArray⟩ } := by
    unfold Ixon.getUniv
    change Ixon.getUnivFuel ((ByteArray.mk bytes.toArray).size - i + 1)
      { idx := i, bytes := ⟨bytes.toArray⟩ } = _
    exact hfuel _ (by simp [ByteArray.size])
  exact ⟨ext, u, n, uVal, restPtr, hok, hr, uRep, restRep⟩

/-- **Every terminating derivation of `IxonDeserialize::get_univ` from the
start of `bytes`** refines `Ixon.getUniv (start bytes)`, producing a `RepUniv`
value and a stream pointer to the remaining bytes. -/
theorem deserializeUniv_refines {bytes : List UInt8}
    {stream r : SourceValue F} {h h' : Heap F}
    (rep : Aiur.Library.Bytes.RepByteStream byteStreamEnum h bytes stream)
    (ev : EvalFn W "IxonDeserialize::get_univ" [stream] h r h') :
    Heap.Extends h h' ∧
    ∃ (u : Ixon.Univ) (n : Nat) (uVal restPtr : SourceValue F),
      Ixon.getUniv (start bytes) =
        .ok u { idx := n, bytes := ⟨bytes.toArray⟩ } ∧
      r = .tuple [uVal, restPtr] ∧
      RepUniv h' u uVal ∧
      Aiur.Library.Bytes.RepByteStream byteStreamEnum h' (bytes.drop n) restPtr := by
  simpa [start] using getUniv_refines_at (i := 0) (by simpa using rep) ev

/-- Alias of `deserializeUniv_refines` matching the Aiur function name
`IxonDeserialize::get_univ`. -/
theorem getUniv_refines {bytes : List UInt8}
    {stream r : SourceValue F} {h h' : Heap F}
    (rep : Aiur.Library.Bytes.RepByteStream byteStreamEnum h bytes stream)
    (ev : EvalFn W "IxonDeserialize::get_univ" [stream] h r h') :
    Heap.Extends h h' ∧
    ∃ (u : Ixon.Univ) (n : Nat) (uVal restPtr : SourceValue F),
      Ixon.getUniv (start bytes) =
        .ok u { idx := n, bytes := ⟨bytes.toArray⟩ } ∧
      r = .tuple [uVal, restPtr] ∧
      RepUniv h' u uVal ∧
      Aiur.Library.Bytes.RepByteStream byteStreamEnum h' (bytes.drop n) restPtr :=
  deserializeUniv_refines rep ev

/-- **Every terminating derivation of `IxonDeserialize::get_univ_list` at
reader offset `i`** refines `getUnivChildren count` at `i`, allocating a
`RepList univListEnum RepUnivPtr` of the decoded universes and advancing the
stream pointer by the consumed bytes. -/
theorem getUnivList_refines_at (count : Nat) (hcount : count < 18446744073709551616)
    {bytes : List UInt8} {i : Nat} {stream r : SourceValue F} {h h' : Heap F}
    (rep : Aiur.Library.Bytes.RepByteStream byteStreamEnum h (bytes.drop i) stream)
    (ev : EvalFn W "IxonDeserialize::get_univ_list" [stream, u64Value count] h r h') :
    Heap.Extends h h' ∧
    ∃ (univs : List Ixon.Univ) (n : Nat) (listPtr restPtr : SourceValue F),
      getUnivChildren count { idx := i, bytes := ⟨bytes.toArray⟩ } =
        .ok univs { idx := i + n, bytes := ⟨bytes.toArray⟩ } ∧
      univs.length = count ∧
      r = .tuple [listPtr, restPtr] ∧
      Aiur.Library.List.RepList univListEnum RepUnivPtr h' univs listPtr ∧
      Aiur.Library.Bytes.RepByteStream byteStreamEnum h' (bytes.drop (i + n)) restPtr := by
  induction count generalizing i stream r h h' with
  | zero =>
    have body := ev.function_inv IxVM_A.IxonDeserialize.get_univ_list.lookup
      (by simp [IxVM_A.IxonDeserialize.get_univ_list, ControlLower.hasControl])
    simp only [IxVM_A.IxonDeserialize.get_univ_list] at body
    obtain ⟨v0, m1, bs2, d3, mt4, d5⟩ := body.letValue_inv
    obtain ⟨vs6, m7, args8, callee9⟩ := d3.call_inv
    obtain ⟨v10, vs11, m12, rfl, d13, args14⟩ := args8.cons_inv
    obtain ⟨l15, rfl⟩ := d13.var_inv; simp at l15; subst l15
    obtain ⟨rfl, rfl⟩ := args14.nil_inv
    rw [instanceName_plain_some] at callee9
    obtain ⟨hiz, rfl⟩ := u64IsZero_refines hcount callee9
    simp only [↓reduceIte] at hiz; subst hiz
    rw [matchPattern_bind] at mt4
    simp only [Except.ok.injEq, Option.some.injEq] at mt4; subst mt4
    obtain ⟨v18, m19, bs20, body21, d22, sel23, d24⟩ := d5.matchValue_inv
    obtain ⟨l25, rfl⟩ := d22.var_inv; simp at l25; subst l25
    rcases selectArm_literal_inv sel23 with ⟨_, rfl, rfl⟩ | ⟨hc26, _⟩
    · obtain ⟨vs28, args29, rfl⟩ := d24.tuple_inv
      obtain ⟨v30, vs31, m32, rfl, d33, args34⟩ := args29.cons_inv
      obtain ⟨v35, m36, d37, rfl, rfl⟩ := d33.store_inv
      obtain ⟨vs38, args39, rfl⟩ := d37.construct_inv
      obtain ⟨rfl, rfl⟩ := args39.nil_inv
      obtain ⟨v40, vs41, m42, rfl, d43, args44⟩ := args34.cons_inv
      obtain ⟨l45, rfl⟩ := d43.var_inv; simp at l45; subst l45
      obtain ⟨rfl, rfl⟩ := args44.nil_inv
      rw [value_type_construct]
      have ext := Aiur.Library.List.allocNil_extends univListEnum m36
      refine ⟨ext, [], 0, (Aiur.Library.List.allocNil univListEnum m36).1, stream,
        by simp [getUnivChildren, pure, EStateM.pure], rfl, rfl,
        Aiur.Library.List.allocNil_rep univListEnum RepUnivPtr m36,
        Aiur.Library.Bytes.repByteStream_heapMono₂ byteStreamEnum ext rep⟩
    · exact (hc26 rfl).elim
  | succ count ih =>
    have body := ev.function_inv IxVM_A.IxonDeserialize.get_univ_list.lookup
      (by simp [IxVM_A.IxonDeserialize.get_univ_list, ControlLower.hasControl])
    simp only [IxVM_A.IxonDeserialize.get_univ_list] at body
    obtain ⟨v0, m1, bs2, d3, mt4, d5⟩ := body.letValue_inv
    obtain ⟨vs6, m7, args8, callee9⟩ := d3.call_inv
    obtain ⟨v10, vs11, m12, rfl, d13, args14⟩ := args8.cons_inv
    obtain ⟨l15, rfl⟩ := d13.var_inv; simp at l15; subst l15
    obtain ⟨rfl, rfl⟩ := args14.nil_inv
    rw [instanceName_plain_some] at callee9
    obtain ⟨hiz, rfl⟩ := u64IsZero_refines hcount callee9
    simp only [Nat.succ_ne_zero, ↓reduceIte] at hiz; subst hiz
    rw [matchPattern_bind] at mt4
    simp only [Except.ok.injEq, Option.some.injEq] at mt4; subst mt4
    obtain ⟨v18, m19, bs20, body21, d22, sel23, d24⟩ := d5.matchValue_inv
    obtain ⟨l25, rfl⟩ := d22.var_inv; simp at l25; subst l25
    rcases selectArm_literal_inv sel23 with ⟨hc26, _, _⟩ | ⟨_, sel27⟩
    · simp at hc26
    · rcases selectArm_literal_inv sel27 with ⟨_, rfl, rfl⟩ | ⟨hc28, _⟩
      · obtain ⟨v30, m31, bs32, d33, mt34, d35⟩ := d24.letValue_inv
        obtain ⟨vs36, m37, args38, callee39⟩ := d33.call_inv
        obtain ⟨v40, vs41, m42, rfl, d43, args44⟩ := args38.cons_inv
        obtain ⟨l45, rfl⟩ := d43.var_inv; simp at l45; subst l45
        obtain ⟨rfl, rfl⟩ := args44.nil_inv
        rw [instanceName_plain_some] at callee39
        obtain ⟨ext1, u, n1, uVal, restPtr1, hok1, rfl, uRep, hrep1⟩ :=
          getUniv_refines_at rep callee39
        obtain rfl := matchPattern_tuple2_bind rfl mt34
        obtain ⟨v54, m55, bs56, d57, mt58, d59⟩ := d35.letValue_inv
        obtain ⟨vs60, m61, args62, callee63⟩ := d57.call_inv
        obtain ⟨v64, vs65, m66, rfl, d67, args68⟩ := args62.cons_inv
        obtain ⟨l69, rfl⟩ := d67.var_inv; simp at l69; subst l69
        obtain ⟨v70, vs71, m72, rfl, d73, args74⟩ := args68.cons_inv
        obtain ⟨vs75, m76, args77, callee78⟩ := d73.call_inv
        obtain ⟨v79, vs80, m81, rfl, d82, args83⟩ := args77.cons_inv
        obtain ⟨l84, rfl⟩ := d82.var_inv; simp at l84; subst l84
        obtain ⟨rfl, rfl⟩ := args83.nil_inv
        rw [instanceName_plain_some] at callee78
        obtain ⟨hsp, rfl⟩ := u64SaturatingPred_refines hcount callee78
        simp only [Nat.add_sub_cancel] at hsp; subst hsp
        obtain ⟨rfl, rfl⟩ := args74.nil_inv
        rw [instanceName_plain_some] at callee63
        obtain ⟨ext2, tailUnivs, n2, tailListPtr, restPtr2, hok2, hlen2, rfl, tailListRep, hrep2⟩ :=
          ih (by omega) hrep1 callee63
        obtain rfl := matchPattern_tuple2_bind rfl mt58
        obtain ⟨vs95, args96, rfl⟩ := d59.tuple_inv
        obtain ⟨v97, vs98, m99, rfl, d100, args101⟩ := args96.cons_inv
        obtain ⟨v102, m103, d104, rfl, rfl⟩ := d100.store_inv
        obtain ⟨vs105, args106, rfl⟩ := d104.construct_inv
        obtain ⟨v107, vs108, m109, rfl, d110, args111⟩ := args106.cons_inv
        obtain ⟨v112, m113, d114, rfl, rfl⟩ := d110.store_inv
        obtain ⟨l115, rfl⟩ := d114.var_inv; simp at l115; subst l115
        obtain ⟨v116, vs117, m118, rfl, d119, args120⟩ := args111.cons_inv
        obtain ⟨l121, rfl⟩ := d119.var_inv; simp at l121; subst l121
        obtain ⟨rfl, rfl⟩ := args120.nil_inv
        obtain ⟨v122, vs123, m124, rfl, d125, args126⟩ := args101.cons_inv
        obtain ⟨l127, rfl⟩ := d125.var_inv; simp at l127; subst l127
        obtain ⟨rfl, rfl⟩ := args126.nil_inv
        rw [value_type_construct, uRep.value_type]
        have ext_u := Heap.Extends.snoc m113 uVal
        let uPtr : SourceValue F := .ptr (.enum "Ixon::Univ") m113.length
        have uPtrRep : RepUnivPtr (m113 ++ [uVal]) u uPtr :=
          ⟨m113.length, uVal, rfl, by simp, uRep.mono (ext2.trans ext_u)⟩
        have tailListRep_u := tailListRep.mono repUnivPtr_heapMono₂ ext_u
        have ext3 := Aiur.Library.List.allocCons_extends univListEnum uPtr tailListPtr (m113 ++ [uVal])
        refine ⟨((ext1.trans ext2).trans ext_u).trans ext3, u :: tailUnivs, n1 + n2,
          (Aiur.Library.List.allocCons univListEnum uPtr tailListPtr (m113 ++ [uVal])).1, restPtr2,
          ?_, by simp [hlen2], rfl,
          Aiur.Library.List.allocCons_rep univListEnum repUnivPtr_heapMono₂ uPtrRep tailListRep_u,
          by rw [← Nat.add_assoc]; exact Aiur.Library.Bytes.repByteStream_heapMono₂ byteStreamEnum (ext_u.trans ext3) hrep2⟩
        simp only [getUnivChildren, bind, EStateM.bind, hok1, hok2, pure, EStateM.pure, Nat.add_assoc]
      · exact (hc28 rfl).elim

/-- **Every terminating derivation of `IxonDeserialize::get_univ_list` from the
start of `bytes`** refines `getUnivChildren count (start bytes)`, allocating a
`RepList univListEnum RepUnivPtr` of `count` universes and advancing the stream. -/
theorem deserializeUnivChildren_refines (count : Nat) (hcount : count < 18446744073709551616)
    {bytes : List UInt8} {stream r : SourceValue F} {h h' : Heap F}
    (rep : Aiur.Library.Bytes.RepByteStream byteStreamEnum h bytes stream)
    (ev : EvalFn W "IxonDeserialize::get_univ_list" [stream, u64Value count] h r h') :
    Heap.Extends h h' ∧
    ∃ (univs : List Ixon.Univ) (n : Nat) (listPtr restPtr : SourceValue F),
      getUnivChildren count (start bytes) =
        .ok univs { idx := n, bytes := ⟨bytes.toArray⟩ } ∧
      univs.length = count ∧
      r = .tuple [listPtr, restPtr] ∧
      Aiur.Library.List.RepList univListEnum RepUnivPtr h' univs listPtr ∧
      Aiur.Library.Bytes.RepByteStream byteStreamEnum h' (bytes.drop n) restPtr := by
  simpa [start] using getUnivList_refines_at count hcount (i := 0) (by simpa using rep) ev

/-- Alias of `deserializeUnivChildren_refines` matching the Aiur function name
`IxonDeserialize::get_univ_list`. -/
theorem getUnivList_refines (count : Nat) (hcount : count < 18446744073709551616)
    {bytes : List UInt8} {stream r : SourceValue F} {h h' : Heap F}
    (rep : Aiur.Library.Bytes.RepByteStream byteStreamEnum h bytes stream)
    (ev : EvalFn W "IxonDeserialize::get_univ_list" [stream, u64Value count] h r h') :
    Heap.Extends h h' ∧
    ∃ (univs : List Ixon.Univ) (n : Nat) (listPtr restPtr : SourceValue F),
      getUnivChildren count (start bytes) =
        .ok univs { idx := n, bytes := ⟨bytes.toArray⟩ } ∧
      univs.length = count ∧
      r = .tuple [listPtr, restPtr] ∧
      Aiur.Library.List.RepList univListEnum RepUnivPtr h' univs listPtr ∧
      Aiur.Library.Bytes.RepByteStream byteStreamEnum h' (bytes.drop n) restPtr :=
  deserializeUnivChildren_refines count hcount rep ev

/-- **Every terminating derivation of `IxonDeserialize::get_univs` on a valid
byte stream** reads a TagN0 count `t` followed by `t.value.toNat` universe
levels into a `RepList univListEnum RepUnivPtr`. -/
theorem getUnivs_refines {bytes : List UInt8} {stream r : SourceValue F} {h h' : Heap F}
    (rep : Aiur.Library.Bytes.RepByteStream byteStreamEnum h bytes stream)
    (ev : EvalFn W "IxonDeserialize::get_univs" [stream] h r h') :
    Heap.Extends h h' ∧
    ∃ (t : Ixon.TagN) (n1 n2 : Nat) (univs : List Ixon.Univ) (listPtr restPtr : SourceValue F),
      Ixon.getTagN 0 (start bytes) = .ok t { idx := n1, bytes := ⟨bytes.toArray⟩ } ∧
      t.flag = 0 ∧
      getUnivChildren t.value.toNat (start (bytes.drop n1)) =
        .ok univs { idx := n2, bytes := ⟨(bytes.drop n1).toArray⟩ } ∧
      univs.length = t.value.toNat ∧
      r = .tuple [listPtr, restPtr] ∧
      Aiur.Library.List.RepList univListEnum RepUnivPtr h' univs listPtr ∧
      Aiur.Library.Bytes.RepByteStream byteStreamEnum h' ((bytes.drop n1).drop n2) restPtr := by
  have body := ev.function_inv IxVM_A.IxonDeserialize.get_univs.lookup
    (by simp [IxVM_A.IxonDeserialize.get_univs, ControlLower.hasControl])
  simp only [IxVM_A.IxonDeserialize.get_univs] at body
  obtain ⟨v0, m1, bs2, d3, mt4, d5⟩ := body.letValue_inv
  obtain ⟨vs6, m7, args8, callee9⟩ := d3.call_inv
  obtain ⟨v10, vs11, m12, rfl, d13, args14⟩ := args8.cons_inv
  obtain ⟨l15, rfl⟩ := d13.var_inv; simp at l15; subst l15
  obtain ⟨rfl, rfl⟩ := args14.nil_inv
  rw [instanceName_plain_some] at callee9
  obtain ⟨rfl, t, n1, restPtr1, hok1, hflag, hrep1, rfl⟩ := getTagN0_refines rep callee9
  obtain rfl := matchPattern_tuple2_bind rfl mt4
  obtain ⟨vs24, m25, args26, callee27⟩ := d5.call_inv
  obtain ⟨v28, vs29, m30, rfl, d31, args32⟩ := args26.cons_inv
  obtain ⟨l33, rfl⟩ := d31.var_inv; simp at l33; subst l33
  obtain ⟨v34, vs35, m36, rfl, d37, args38⟩ := args32.cons_inv
  obtain ⟨l39, rfl⟩ := d37.var_inv; simp at l39; subst l39
  obtain ⟨rfl, rfl⟩ := args38.nil_inv
  rw [instanceName_plain_some] at callee27
  obtain ⟨ext, univs, n2, listPtr, restPtr2, hok2, hlen, rfl, listRep, dropRep⟩ :=
    deserializeUnivChildren_refines t.value.toNat t.value.toNat_lt hrep1 callee27
  exact ⟨ext, t, n1, n2, univs, listPtr, restPtr2, hok1, hflag, hok2, hlen, rfl, listRep, dropRep⟩

end IxVM.Refinement.Deserialize

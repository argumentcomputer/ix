import IxVM_A.Mirrors.TagN

/-! The mirrors of the UInt64 and IxonDeserialize primitives and their callees, with their
lemmas (`Aiur.Generic.Derive.Mirrors`), derived from `IxVM.source`. -/

namespace IxVM.Refinement.Mirrors

set_option maxRecDepth 100000

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open IxVM_A (F)

/-- The mirror of `IxonDeserialize::get_address` (64-byte direct read). -/
def «IxonDeserialize::get_address» : Nat → Heap F → SourceValue F → Option (SourceValue F × Heap F)
  | 0, _, _ => none
  | _ + 1, h, x_stream =>
      (readStreamBytes 64 h x_stream).map fun p =>
        let v : SourceValue F := .tuple p.1
        (.tuple [.ptr v.type h.length, p.2], h ++ [v])

/-- Every derivation of `IxonDeserialize::get_address` is a run of its mirror. -/
abbrev «IxonDeserialize::get_address».Complete : Prop :=
  ∀ {x_stream : SourceValue F} {h h' : Heap F} {r : SourceValue F},
    EvalFn W "IxonDeserialize::get_address" [x_stream] h r h' →
    ∃ k0, ∀ k ≥ k0, «IxonDeserialize::get_address» k h x_stream = some (r, h')

private def mkAddrReadChain (sVar : String) : List String → Generic.Expr F → Generic.Expr F
  | [], tail => tail
  | b :: bs, tail =>
      .letValue (.construct (.named "Lists::Node" [.field]) "Cons" [.bind b, .bind "s"])
        (.load (.var sVar)) (mkAddrReadChain "s" bs tail)

private theorem evalExpr_addrReadChain (sVar : String) (ns : List String)
    (hnd : ns.Nodup) (hns : "s" ∉ ns) (tail : Generic.Expr F) :
    ∀ {locals : Environment F Nat} {sPtr r : SourceValue F} {h h' : Heap F},
      locals.find? (·.1 == sVar) = some (sVar, sPtr) →
      EvalExpr W [] locals (mkAddrReadChain sVar ns tail) h r h' →
      ∃ (bs : List (SourceValue F)) (sEnd : SourceValue F) (locals' : Environment F Nat),
        bs.length = ns.length ∧
        readStreamBytes ns.length h sPtr = some (bs, sEnd) ∧
        (∀ k, k ≠ "s" → k ∉ ns → locals'.find? (·.1 == k) = locals.find? (·.1 == k)) ∧
        (ns = [] → locals' = locals ∧ sEnd = sPtr) ∧
        (ns ≠ [] → locals'.find? (·.1 == "s") = some ("s", sEnd)) ∧
        (∀ p ∈ ns.zip bs, locals'.find? (·.1 == p.1) = some p) ∧
        EvalExpr W [] locals' tail h r h' := by
  induction ns generalizing sVar with
  | nil =>
    intro locals sPtr r h h' _ ev
    exact ⟨[], sPtr, locals, rfl, rfl, fun _ _ _ => rfl, fun _ => ⟨rfl, rfl⟩,
      fun hne => (hne rfl).elim, by simp, ev⟩
  | cons b ns ih =>
    intro locals sPtr r h h' hs ev
    simp only [List.nodup_cons] at hnd
    simp only [List.mem_cons, not_or] at hns
    obtain ⟨v0, m1, bs2, d3, mt4, d5⟩ := ev.letValue_inv
    obtain ⟨p6, d7, hld⟩ := d3.load_inv
    obtain ⟨l8, rfl⟩ := d7.var_inv
    rw [hs, Option.some.injEq, Prod.mk.injEq] at l8
    rcases l8 with ⟨_, rfl⟩
    obtain ⟨ys, hv0, hlen_ys, ml⟩ := matchPattern_construct_inv mt4
    rcases ys with _ | ⟨y0, _ | ⟨y1, _ | ⟨_, _⟩⟩⟩ <;> simp at hlen_ys
    simp only [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq, Option.some.injEq] at ml
    subst ml
    subst hv0
    have hne_bs : (b == "s") = false := beq_false_of_ne (Ne.symm hns.1)
    have hs_next : ([(b, y0), ("s", y1)] ++ locals).find? (·.1 == "s") = some ("s", y1) := by
      simp [hne_bs]
    obtain ⟨tlBs, sEnd, locals', hlen_tl, hread_tl, hpres_tl, hnil_tl, hs_end, hlookup_tl, d_tail⟩ :=
      ih "s" hnd.2 hns.2 hs_next d5
    refine ⟨y0 :: tlBs, sEnd, locals', by simp [hlen_tl], ?_, ?_, fun h => (List.cons_ne_nil _ _ h).elim, ?_, ?_, d_tail⟩
    · simp only [List.length_cons, readStreamBytes_succ, bindOk, hld, matchConstruct_construct,
        List.length_cons, List.length_nil, eq_self, and_self, ↓reduceIte, bindCons, hread_tl,
        Option.map_some]
    · intro k hks hkmem
      simp only [List.mem_cons, not_or] at hkmem
      rw [hpres_tl k hks hkmem.2]
      have hkb : (b == k) = false := beq_false_of_ne (Ne.symm hkmem.1)
      have hks' : ("s" == k) = false := beq_false_of_ne (Ne.symm hks)
      simp [hkb, hks']
    · intro _
      cases ns with
      | nil =>
        obtain ⟨rfl, rfl⟩ := hnil_tl rfl
        exact hs_next
      | cons _ _ => exact hs_end (List.cons_ne_nil _ _)
    · intro p hp
      simp only [List.zip_cons_cons, List.mem_cons] at hp
      rcases hp with rfl | hp
      · rw [hpres_tl b (Ne.symm hns.1) hnd.1]
        simp
      · exact hlookup_tl p hp

private theorem evalArgs_addrVars {locals : Environment F Nat}
    {ns : List String} {bs vs : List (SourceValue F)} {h h' : Heap F}
    (hlen : ns.length = bs.length)
    (hlookup : ∀ p ∈ ns.zip bs, locals.find? (·.1 == p.1) = some p)
    (ev : EvalArgs W [] locals (ns.map .var) h vs h') :
    vs = bs ∧ h' = h := by
  induction ns generalizing bs vs h h' with
  | nil =>
    cases bs with
    | nil =>
      obtain ⟨rfl, rfl⟩ := ev.nil_inv
      exact ⟨rfl, rfl⟩
    | cons _ _ => simp at hlen
  | cons b ns ih =>
    cases bs with
    | nil => simp at hlen
    | cons v bs =>
      obtain ⟨v0, vs1, m2, rfl, d3, args4⟩ := ev.cons_inv
      obtain ⟨l5, rfl⟩ := d3.var_inv
      have h0 := hlookup (b, v) (by simp)
      rw [h0, Option.some.injEq, Prod.mk.injEq] at l5
      rcases l5 with ⟨_, rfl⟩
      obtain ⟨rfl, rfl⟩ := ih (by simpa using hlen) (fun p hp => hlookup p (by simp [hp])) args4
      exact ⟨rfl, rfl⟩

private def addrByteNames : List String :=
  (List.range 64).map fun i => s!"b{i}"

private theorem get_address_body_eq :
    IxVM_A.IxonDeserialize.get_address.body =
      mkAddrReadChain "stream" addrByteNames
        (.tuple [.store (.array (addrByteNames.map .var)), .var "s"]) := rfl

theorem «IxonDeserialize::get_address».of_eval : «IxonDeserialize::get_address».Complete := by
  intro x_stream h h' r ev
  have body := ev.function_inv IxVM_A.IxonDeserialize.get_address.lookup
    (by simp [IxVM_A.IxonDeserialize.get_address, ControlLower.hasControl])
  simp only [IxVM_A.IxonDeserialize.get_address, List.map, List.zip] at body
  change EvalExpr W [] [("stream", x_stream)] IxVM_A.IxonDeserialize.get_address.body h r h' at body
  rw [get_address_body_eq] at body
  obtain ⟨bs, sEnd, locals', hlen, hread, -, -, hs_end, hlookup, d_tail⟩ :=
    evalExpr_addrReadChain "stream" addrByteNames (by decide) (by decide) _ (sPtr := x_stream) (by simp) body
  obtain ⟨vs, args, rfl⟩ := d_tail.tuple_inv
  obtain ⟨v0, vs1, m2, rfl, d3, args4⟩ := args.cons_inv
  obtain ⟨v5, m6, d7, rfl, rfl⟩ := d3.store_inv
  obtain ⟨vs8, args9, rfl⟩ := d7.array_inv
  obtain ⟨rfl, rfl⟩ := evalArgs_addrVars (by simpa [addrByteNames] using hlen.symm) hlookup args9
  obtain ⟨v10, vs11, m12, rfl, d13, args14⟩ := args4.cons_inv
  obtain ⟨l15, rfl⟩ := d13.var_inv
  rw [hs_end (by decide), Option.some.injEq, Prod.mk.injEq] at l15
  rcases l15 with ⟨_, rfl⟩
  obtain ⟨rfl, rfl⟩ := args14.nil_inv
  refine ⟨1, fun k hk => ?_⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp only [«IxonDeserialize::get_address», show addrByteNames.length = 64 by decide] at hread ⊢
  rw [hread]
  rfl

/-- The UInt64 and IxonDeserialize primitives. -/
def deserializeRoots : List String := [
  "UInt64::from_bytes", "UInt64::to_bytes", "UInt64::from_fields",
  "UInt64::is_zero", "UInt64::eq", "UInt64::wrapping_succ",
  "UInt64::saturating_pred", "UInt64::to_field", "UInt64::sub_with_borrow",
  "UInt64::and", "UInt64::or", "UInt64::xor",
  "IxonDeserialize::read_byte",
  "IxonDeserialize::get_bytes16",
  "IxonDeserialize::unpack_def_kind_safety",
  "IxonDeserialize::assert_wire_bool",
  "IxonDeserialize::get_quot_kind",
  "IxonDeserialize::get_u64_list",
  "IxonDeserialize::build_succ_chain",
  "IxonDeserialize::get_constant",
  "UInt32::less_than_fields"]

end IxVM.Refinement.Mirrors

#ixvm_mirrors IxVM.Refinement.Mirrors.deserializeRoots (IxVM.Refinement.Mirrors.tagNRoots ++ ["IxonDeserialize::get_address"])

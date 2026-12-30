import IxCC.Src.Relevance.Proof.P1.Cases
import IxCC.Src.Relevance.Proof.P1.Basic
import IxCC.Src.Relevance.Proof.P1.Prefix

/-! # P1, relevance preservation: δ (E8, `evalConst`, `headValue`, F6, F6w)

The cases of the core (`IxCC.Src.Relevance.Proof.P1.Cases`) at a constant reference and at what δ
makes of it:

* E8 (`case_const`): the reference's instance is handled (`RefsHandled`): out of the program, or
  reached at its normalised profile, which agrees with the evaluated levels (`Agree.inst`, with
  `univsOk`'s count); a bare constant's `WholeTerm` excludes an eliminator over a field written
  erased, every eliminator's arity being positive (`elimShape_arity_pos`).
* δ (`case_evalConst`): out of the program there is no entry and no table entry (`Canonical.dense`),
  so δ is stuck; at a reached instance a run body (`eqn`, a safe definition, an opaque by value) has
  tier C, its references handled and its universe counts at the instance's profile under the empty
  environment; a `csimp` redirect's target is a bare constant that is no eliminator over a field
  written erased (`Canonical.redirects`), its reference handled by `WellAnnotated.closed` through
  `Program.runtimeRefs`; every special head is `specialHead?` of the constant (`HeadSeen`), a word
  operation's from the reached word entry.
* `case_headValue`: a nullary head fires with no argument; any other is a partial application with
  none.
* F6 (`case_prim`): a primitive ignores no argument (`headConst?` is `none`), so every slot is
  `LiveSlot`; the result is a literal or `boolValue`'s field-less constructor.
* F6w (`case_word`): the result is a literal or the tower `mkWord?`, whose one marker is `Fin.mk`'s
  proof field, which the pinned `Fin.mk` drops at the empty profile and which sits in a value of its
  two fields (`Canonical.finProof`, from the reached word entry of `HeadSeen`).

P1 itself is `IxCC.Src.Relevance.Proof.P1.Main`. -/

set_option autoImplicit false

namespace IxCC.Src.Relevance.Proof.P1

open IxCC.Src
open Check Check.Canonical
open IxCC.Lam.Erase.Proof (Agree)

variable {p : Program} {ann : Ann} {ch : Checked}

/-! ## Helpers (to Basic) -/

/-- Every eliminator's arity is positive (its major is an argument). To Basic. -/
theorem elimShape_arity_pos {c : CId} {shape : ElimShape} (h : elimShape? p c = some shape) :
    0 < shape.arity := by
  unfold elimShape? at h
  split at h
  · split at h
    · cases h
      dsimp only
      omega
    · cases h
  · split at h
    · cases h
      dsimp only
      omega
    · cases h
  · cases h

/-- A bare constant whose `WholeTerm` holds is no eliminator over a field written erased. To
Basic. -/
theorem wholeTerm_const_elim {c : CId} {us : List Ixon.Univ} (h : WholeTerm p (.const c us)) :
    ∀ shape, elimShape? p c = some shape → erasedMinors p shape = false := by
  intro shape hsh
  cases he : erasedMinors p shape
  · rfl
  · have h1 := h c us shape (by simp [Term.spineL, Term.spine, Term.spine.go]) hsh he
    have h2 := elimShape_arity_pos hsh
    simp [Term.spineL, Term.spine, Term.spine.go] at h1
    omega

/-- A bare constant that is no eliminator over a field written erased has `WholeTerm`. To Basic. -/
theorem wholeTerm_const {c : CId} {us : List Ixon.Univ}
    (h : ∀ shape, elimShape? p c = some shape → erasedMinors p shape = false) :
    WholeTerm p (.const c us) := by
  intro c' us' shape hhd hsh he
  simp only [Term.spineL, Term.spine, Term.spine.go, Term.const.injEq] at hhd
  obtain ⟨rfl, rfl⟩ := hhd
  rw [h shape hsh] at he
  cases he

/-- A constructor value is `Whole`. To Basic. -/
theorem whole_con {c : CId} {ls : Levels} {ps : List Slot} {fs : List Value} :
    Whole p (.con c ls ps fs) := fun _ _ _ he => nomatch he

/-- A literal is `Whole`. To Basic. -/
theorem whole_lit {n : Nat} : Whole p (.lit n) := fun _ _ _ he => nomatch he

/-- A marker is `Whole`. To Basic. -/
theorem whole_irr {t : Option Term} {ρ : Env} {ls : Levels} : Whole p (.irr t ρ ls) :=
  fun _ _ _ he => nomatch he

/-- A constructor value whose fields are all `Live` and `Whole` is `Live`. To Basic. -/
theorem live_con_of_fields {c : CId} {ls : Levels} {ps : List Slot} {fs : List Value}
    (h : ∀ v ∈ fs, Live p ann ch v ∧ Whole p v) : Live p ann ch (.con c ls ps fs) := by
  refine .con (fun i v hi _ => (h v (List.mem_iff_getElem?.2 ⟨i, hi⟩)).1)
    (fun i v hi => (h v (List.mem_iff_getElem?.2 ⟨i, hi⟩)).2) ⟨?_, ?_⟩
  · intro i v hi hirr
    rw [live_not_irr (h v (List.mem_iff_getElem?.2 ⟨i, hi⟩)).1] at hirr
    cases hirr
  · intro v hi hirr
    rw [live_not_irr (h v (List.mem_iff_getElem?.2 ⟨0, hi⟩)).1] at hirr
    cases hirr

/-- Prepend one `Step` to a `TransGen`. -/
private theorem transGen_head {a b c : Call} (hab : Step p a b)
    (hbc : Relation.TransGen (Step p) b c) : Relation.TransGen (Step p) a c := by
  induction hbc with
  | single h => exact .tail (.single hab) h
  | tail _ h ih => exact .tail ih h

/-- A head that ignores no argument has every slot `LiveSlot`. -/
theorem fireOk_live_of_no_ignore {h : Head} {ls : Levels} {args : List Slot}
    (hfire : FireOk p ann ch h ls args) (hno : ∀ j, ¬ HeadIgnores ann h ls j) :
    ∀ s ∈ args, LiveSlot p ann ch s := by
  intro s hs
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hs
  exact hfire.live j s hj (fun ⟨h1, _⟩ => hno j h1)

/-- Forcing a `LiveSlot` yields a `Live` and `Whole` value. -/
theorem force_live_of_liveSlot {k : Nat} {s : Slot} {v : Value}
    (hs : LiveSlot p ann ch s)
    (hb : ∀ c', Relation.TransGen (Step p) (.force k s) c' → Inv p ann ch c')
    (hf : force p k s = .ok v) : Live p ann ch v ∧ Whole p v := by
  cases hs with
  | val hl hw =>
    rw [force_val] at hf
    cases hf
    exact ⟨hl, hw⟩
  | @name t ρ ls q bs hag htok henv =>
    rw [force_name] at hf
    cases k with
    | zero => cases hf
    | succ k' =>
      simp only [Sem.later_succ] at hf
      have hfr : Pre p ann ch (.eval k' ls ρ t) :=
        ⟨q, bs, hag, henv, htok.refs, htok.univs, Or.inl htok.c⟩
      obtain ⟨hl, hw⟩ := (hb _ (.single Step.forceName) hfr).1 v hf
      exact ⟨hl, hw (wholeTerm_of_termC htok.c)⟩

/-- Forcing a list of `LiveSlot`s yields `Live` and `Whole` values. -/
theorem forceAll_live_of_liveSlots {k : Nat} :
    ∀ {ss : List Slot} {vs : List Value},
      (∀ s ∈ ss, LiveSlot p ann ch s) →
      (∀ c', Relation.TransGen (Step p) (.forceAll k ss) c' → Inv p ann ch c') →
      forceAll p k ss = .ok vs →
      ∀ v ∈ vs, Live p ann ch v ∧ Whole p v
  | [], _, _, _, hf => by
    rw [forceAll_nil] at hf
    cases hf
    intro _ h; cases h
  | s :: ss, vs, hss, hb, hf => by
    rw [forceAll_cons] at hf
    obtain ⟨v, hv, hrest⟩ := bind_ok_inv hf
    obtain ⟨vs', hvs', heq⟩ := bind_ok_inv hrest
    cases heq
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact force_live_of_liveSlot (hss s (List.mem_cons_self ..))
        (fun c' ht => hb c' (transGen_head Step.allForce ht)) hv
    · exact forceAll_live_of_liveSlots (fun s' hs' => hss s' (List.mem_cons_of_mem _ hs'))
        (fun c' ht => hb c' (transGen_head (Step.allForceRest hv) ht)) hvs' x hx'

/-- Every slot in `arrayForceSlots op args` is `LiveSlot` under `FireOk`. -/
theorem arrayForceSlots_live {op : ArrayOp} {ls : Levels} {args : List Slot}
    {sα : Slot} {toForce : List Slot}
    (hfire : FireOk p ann ch (.array op) ls args)
    (hfs : Program.arrayForceSlots op args = some (sα, toForce)) :
    ∀ s ∈ toForce, LiveSlot p ann ch s := by
  cases args with
  | nil => simp [Program.arrayForceSlots] at hfs
  | cons a0 rest =>
    cases op with
    | set =>
      cases rest with
      | cons sa rest1 =>
        cases rest1 with
        | cons si rest2 =>
          cases rest2 with
          | cons sv rest3 =>
            cases rest3 with
            | cons sh rest4 =>
              cases rest4 with
              | nil =>
                simp only [Program.arrayForceSlots, Option.some.injEq, Prod.mk.injEq] at hfs
                obtain ⟨-, rfl⟩ := hfs
                intro s hs
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
                rcases hs with rfl | rfl | rfl
                · exact hfire.live 1 s rfl (by simp [HeadIgnores, headReadsWith])
                · exact hfire.live 2 s rfl (by simp [HeadIgnores, headReadsWith])
                · exact hfire.live 3 s rfl (by simp [HeadIgnores, headReadsWith])
              | cons _ _ => simp [Program.arrayForceSlots] at hfs
            | nil => simp [Program.arrayForceSlots] at hfs
          | nil => simp [Program.arrayForceSlots] at hfs
        | nil => simp [Program.arrayForceSlots] at hfs
      | nil => simp [Program.arrayForceSlots] at hfs
    | getInternal =>
      cases rest with
      | cons sa rest1 =>
        cases rest1 with
        | cons si rest2 =>
          cases rest2 with
          | cons sh rest3 =>
            cases rest3 with
            | nil =>
              simp only [Program.arrayForceSlots, Option.some.injEq, Prod.mk.injEq] at hfs
              obtain ⟨-, rfl⟩ := hfs
              intro s hs
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
              rcases hs with rfl | rfl
              · exact hfire.live 1 s rfl (by simp [HeadIgnores, headReadsWith])
              · exact hfire.live 2 s rfl (by simp [HeadIgnores, headReadsWith])
            | cons _ _ => simp [Program.arrayForceSlots] at hfs
          | nil => simp [Program.arrayForceSlots] at hfs
        | nil => simp [Program.arrayForceSlots] at hfs
      | nil => simp [Program.arrayForceSlots] at hfs
    | toLimbs | ofLimbs =>
      cases rest with
      | nil =>
        simp only [Program.arrayForceSlots, Option.some.injEq, Prod.mk.injEq] at hfs
        obtain ⟨-, rfl⟩ := hfs
        intro s hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        subst hs
        exact hfire.live 0 s rfl (by simp [HeadIgnores, headReadsWith])
      | cons _ _ => simp [Program.arrayForceSlots] at hfs
    | mk | emptyWithCapacity | size | getD | setIfInBounds | push | pop | extract | copySlice | swap =>
      simp only [Program.arrayForceSlots, Option.some.injEq, Prod.mk.injEq] at hfs
      obtain ⟨-, rfl⟩ := hfs
      intro s hs
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hs
      exact hfire.live (j + 1) s (by simpa using hj) (by simp [HeadIgnores, headReadsWith])

/-- Every slot in `wordForceSlots w op args` is `LiveSlot` under `FireOk`. -/
theorem wordForceSlots_live {w : Width} {op : WordOp} {ls : Levels} {args : List Slot}
    {toForce : List Slot}
    (hfire : FireOk p ann ch (.word w op) ls args)
    (hfs : Program.wordForceSlots w op args = some toForce) :
    ∀ s ∈ toForce, LiveSlot p ann ch s := by
  have hall := fun i (hi : i < args.length) (hr : headReadsWith p.decl? p.table.resolveOf (.word w op) i = true) =>
    hfire.live i (args[i]) (List.getElem?_eq_getElem hi) (fun ⟨hign, _⟩ => by
      cases w <;> cases op <;> simp_all [HeadIgnores, headReadsWith])
  unfold Program.wordForceSlots at hfs
  by_cases hdw : (w == .w64 && op.isDivWide) = true
  · simp only [hdw, ↓reduceIte] at hfs
    have hw64 : w = .w64 := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hdw; exact hdw.1
    have hdwOp : op = .divWideQ ∨ op = .divWideR := by
      simp only [Bool.and_eq_true] at hdw
      cases op <;> simp [WordOp.isDivWide] at hdw ⊢
    subst hw64
    rcases args with _ | ⟨sHi, _ | ⟨sLo, _ | ⟨sD, _ | ⟨sP, _ | _⟩⟩⟩⟩ <;> simp at hfs
    subst hfs
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact hall 0 (by simp) (by rcases hdwOp with rfl | rfl <;> rfl)
    · exact hall 1 (by simp) (by rcases hdwOp with rfl | rfl <;> rfl)
    · exact hall 2 (by simp) (by rcases hdwOp with rfl | rfl <;> rfl)
  · simp only [hdw, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hfs
    subst hfs
    intro s hs
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
    refine hall i hi ?_
    cases w <;> cases op <;> simp_all [WordOp.isDivWide, headReadsWith]

/-- Every slot in `limbForceSlots op args` is `LiveSlot` under `FireOk`. -/
theorem limbForceSlots_live {op : LimbOp} {ls : Levels} {args : List Slot}
    {toForce : List Slot}
    (hfire : FireOk p ann ch (.limb op) ls args)
    (hfs : Program.limbForceSlots op args = some toForce) :
    ∀ s ∈ toForce, LiveSlot p ann ch s := by
  cases op with
  | divWide64 =>
    cases args with
    | cons s0 r1 =>
      cases r1 with
      | cons s1 r2 =>
        cases r2 with
        | cons s2 r3 =>
          cases r3 with
          | cons s3 r4 =>
            cases r4 with
            | nil =>
              simp only [Program.limbForceSlots, Option.some.injEq] at hfs
              subst hfs
              intro s hs
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
              rcases hs with rfl | rfl | rfl
              · exact hfire.live 0 s rfl (by simp [HeadIgnores, headReadsWith])
              · exact hfire.live 1 s rfl (by simp [HeadIgnores, headReadsWith])
              · exact hfire.live 2 s rfl (by simp [HeadIgnores, headReadsWith])
            | cons _ _ => simp [Program.limbForceSlots] at hfs
          | nil => simp [Program.limbForceSlots] at hfs
        | nil => simp [Program.limbForceSlots] at hfs
      | nil => simp [Program.limbForceSlots] at hfs
    | nil => simp [Program.limbForceSlots] at hfs
  | clz64 | mulWide64 | addCarry64 | subBorrow64 =>
    simp only [Program.limbForceSlots, Option.some.injEq] at hfs
    subst hfs
    intro s hs
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hs
    exact hfire.live j s hj (by simp [HeadIgnores, headReadsWith])

/-- Unpacking a `Live` `List` value yields `Live` and `Whole` elements when `List.cons` keeps
field 0 at every profile. -/
theorem asList_live {lc : CId} (hlc : p.known.listCons = some lc)
    {sf lv ind cidx np ty} (hd : p.decl? lc = some (.ctor sf lv ind cidx np 2 ty))
    (hkeep : ∀ ls, ch.keeps lc ls 0 = true) :
    ∀ {v : Value} {xs : List Value},
      Live p ann ch v → p.asList? v = some xs → ∀ x ∈ xs, Live p ann ch x ∧ Whole p x
  | .con c ls [_] [], xs, _, h => by
    simp only [Program.asList?] at h
    split at h
    · cases h; intro _ hm; cases hm
    · cases h
  | .con c ls [_] [hdv, tl], xs, hl, h => by
    simp only [Program.asList?] at h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨hce, _⟩ := hcond
      rw [hlc] at hce
      cases hce
      obtain ⟨xs', htl, rfl⟩ := Option.map_eq_some_iff.1 h
      cases hl with
      | con hread hwhole _ =>
        have hhd_live : Live p ann ch hdv := by
          apply hread 0 hdv rfl
          left
          simp [ReadsField, hd, hkeep]
        have hhd_whole : Whole p hdv := hwhole 0 hdv rfl
        have htl_nirr : tl.isIrr = false := by
          cases tl <;> first | rfl | (simp [Program.asList?] at htl)
        have htl_live : Live p ann ch tl := hread 1 tl rfl (Or.inr htl_nirr)
        have hxs' := asList_live hlc hd hkeep htl_live htl
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact ⟨hhd_live, hhd_whole⟩
        · exact hxs' x hx'
    · cases h
  | .con _ _ [] _, _, _, h | .con _ _ (_ :: _ :: _) _, _, _, h
  | .con _ _ [_] [_], _, _, h | .con _ _ [_] (_ :: _ :: _ :: _), _, _, h
  | .lit _, _, _, h | .str _, _, _, h | .clo .., _, _, h
  | .pap .., _, _, h | .irr .., _, _, h => by simp [Program.asList?] at h

/-- Building a `List` value from `Live` and `Whole` elements yields a `Live` and `Whole` value. -/
theorem mkList_live {sα : Slot} :
    ∀ {xs : List Value} {v : Value},
      (∀ x ∈ xs, Live p ann ch x ∧ Whole p x) →
      p.mkList? sα xs = some v →
      Live p ann ch v ∧ Whole p v
  | [], v, _, hm => by
    unfold Program.mkList? at hm
    cases hnil : p.known.listNil with
    | none => simp [hnil] at hm
    | some cn =>
      simp only [hnil, Bind.bind, Option.bind, Option.pure_def, Option.some.injEq] at hm
      subst hm
      exact ⟨live_con_of_fields (fun _ h => by cases h), whole_con⟩
  | x :: xs, v, hxs, hm => by
    unfold Program.mkList? at hm
    cases hcons : p.known.listCons with
    | none => simp [hcons] at hm
    | some cc =>
      simp only [hcons, Bind.bind, Option.bind] at hm
      cases htl : p.mkList? sα xs with
      | none => simp [htl] at hm
      | some tl =>
        simp only [htl, Option.pure_def, Option.some.injEq] at hm
        subst hm
        have htl' := mkList_live (fun y hy => hxs y (List.mem_cons_of_mem _ hy)) htl
        refine ⟨live_con_of_fields fun y hy => ?_, whole_con⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · exact hxs y (List.mem_cons_self ..)
        · exact htl'

/-- Building an `Array` value from `Live` and `Whole` elements yields a `Live` and `Whole` value. -/
theorem mkArray_live {sα : Slot} {xs : List Value} {v : Value}
    (hxs : ∀ x ∈ xs, Live p ann ch x ∧ Whole p x)
    (hm : p.mkArray? sα xs = some v) : Live p ann ch v ∧ Whole p v := by
  unfold Program.mkArray? at hm
  cases ham : p.known.arrayMk with
  | none => simp [ham] at hm
  | some am =>
    simp only [ham, Bind.bind, Option.bind] at hm
    cases hl : p.mkList? sα xs with
    | none => simp [hl] at hm
    | some lv =>
      simp only [hl, Option.pure_def, Option.some.injEq] at hm
      subst hm
      have hlv := mkList_live hxs hl
      refine ⟨live_con_of_fields fun y hy => ?_, whole_con⟩
      simp only [List.mem_singleton] at hy
      subst hy
      exact hlv

/-- Building a `Prod.mk` pair from two `Live` and `Whole` values yields a `Live` and `Whole` value. -/
theorem mkProd_live {cA cB : CId} {va vb v : Value}
    (ha : Live p ann ch va ∧ Whole p va) (hb : Live p ann ch vb ∧ Whole p vb)
    (hm : p.mkProd? cA cB va vb = some v) : Live p ann ch v ∧ Whole p v := by
  unfold Program.mkProd? at hm
  cases hpm : p.known.prodMk with
  | none => simp [hpm] at hm
  | some pm =>
    simp only [hpm, Bind.bind, Option.bind, Option.pure_def, Option.some.injEq] at hm
    subst hm
    refine ⟨live_con_of_fields fun y hy => ?_, whole_con⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact ha
    · exact hb

/-- Building a word tower yields a `Live` and `Whole` value whenever `finProof` holds. -/
theorem mkWord_live (hf : Facts p ann ch) {c : CId} (hc : c ∈ ch.reached)
    (hwl : BuildsWords p c)
    {w' : Width} {n : Nat} {t : Value} (hm : p.mkWord? w' n = some t) :
    Live p ann ch t ∧ Whole p t := by
  cases h1 : p.wordCtor? w' with
  | none => simp [Program.mkWord?, h1] at hm
  | some c0 =>
    cases h2 : p.known.bitVecOfFin with
    | none => simp [Program.mkWord?, h1, h2] at hm
    | some bv =>
      cases h3 : p.known.finMk with
      | none => simp [Program.mkWord?, h1, h2, h3] at hm
      | some fin =>
        simp [Program.mkWord?, h1, h2, h3] at hm
        subst hm
        obtain ⟨⟨sf, lv, ind, cidx, np, ty, hdfin⟩, hkeep⟩ :=
          hf.canon.finProof c hc hwl fin h3
        refine ⟨live_con_of_fields fun v hv => ?_, whole_con⟩
        simp only [List.mem_singleton] at hv
        subst hv
        refine ⟨live_con_of_fields fun v hv => ?_, whole_con⟩
        simp only [List.mem_singleton] at hv
        subst hv
        refine ⟨.con ?_ ?_ ⟨?_, ?_⟩, whole_con⟩
        · intro i v hi hr
          rcases i with _ | _ | i
          · simp at hi; subst hi; exact .lit n
          · simp at hi; subst hi
            simp [ReadsField, hdfin, Checked.keeps, profileOf, hkeep, Value.isIrr] at hr
          · simp at hi
        · intro i v hi
          rcases i with _ | _ | i
          · simp at hi; subst hi; exact whole_lit
          · simp at hi; subst hi; exact whole_irr
          · simp at hi
        · intro i v _ _ _ sf' lv' ind' cidx' np' nf' ty' hd'
          rw [hdfin] at hd'
          simp only [Option.some.injEq, Decl.ctor.injEq] at hd'
          obtain ⟨-, -, -, -, -, h6, -⟩ := hd'
          simp only [List.length_cons, List.length_nil]
          omega
        · intro v hv hirr
          simp at hv; subst hv
          simp [Value.isIrr] at hirr

/-- `boolValue`'s result is a constructor with no parameter and no field. -/
theorem boolValue_ok {b : Bool} {v : Value} (h : p.boolValue b = .ok v) :
    ∃ c, v = .con c [] [] [] := by
  unfold Program.boolValue at h
  repeat' (first | (cases h; exact ⟨_, rfl⟩) | (cases h; done) | split at h)

/-- A word operation's result on its forced arguments is `wordResult`'s. -/
theorem wordValue_ok {w : Width} {op : WordOp} {vs : List Value} {v : Value}
    (h : p.wordValue w op vs = .ok v) : ∃ r, p.wordResult r = .ok v := by
  unfold Program.wordValue at h
  repeat' (first | exact ⟨_, h⟩ | (cases h; done) | (simp only at h) | split at h)

/-! ## E8 -/

/-- E8: δ at the evaluated levels has its precondition (the reference's instance is handled), and
a bare constant whose `WholeTerm` holds is no eliminator over a field written erased. -/
theorem case_const : CaseConst p ann ch := by
  intro k ls ρ c us hf hs hpre hcoh ih
  obtain ⟨q, bs, hag, -, hrefs, hu, -⟩ := hpre
  have hpc : Pre p ann ch (.evalConst k (us.map (evalUniv ls)) c) := by
    have hmem : (c, q.inst us) ∈ (Term.const c us).relevantRefs q [] := by
      simp [Term.relevantRefs]
    rcases hrefs _ hmem with hge | hin
    · exact Or.inl hge
    · refine Or.inr ⟨_, hag.inst us (lvlsOf p c) ?_, hin⟩
      simpa [univsOk] using hu
  refine ⟨fun v hv => ?_, fun c' hst _ => ?_⟩
  · rw [eval_const] at hv
    obtain ⟨hl, hw⟩ := (ih _ (.single Step.const) hpc).1 v hv
    exact ⟨hl, fun hwt => hw (wholeTerm_const_elim hwt)⟩
  · cases hst
    exact hpc

/-! ## δ -/

/-- δ: out of the program, stuck; at a reached instance, every step has its precondition and the
result is the step's. -/
theorem case_evalConst : CaseEvalConst p ann ch := by
  intro k ls c hf hs hpre hcoh ih
  rcases hpre with hge | ⟨q, hag, hinst⟩
  · -- out of the program: no entry and no table entry
    obtain ⟨hent, hres⟩ := hf.canon.dense c hge
    have hd : p.decl? c = none := by simp [Program.decl?, hent]
    clear ih hcoh
    refine ⟨fun v hv => ?_, fun c' hst _ => ?_⟩
    · rw [evalConst_eq] at hv
      simp [hres, hd] at hv
    · cases hst <;> simp_all
  · have hreached : c ∈ ch.reached := hf.reached (c, q) hinst
    -- a run body of the instance under the empty environment
    have hbody : ∀ key t, key ∈ p.runtimeKeys c → p.termOf key = some t →
        Frame p ann ch ls [] t ∧ WholeTerm p t := by
      intro key t hk ht
      have htc : TermC p ann q [] t := (hf.wa.instsC (c, q) hinst).terms key hk t ht
      exact ⟨⟨q, [], hag, ⟨rfl, fun x s _ hx => by simp at hx⟩, refsHandled_runtime hf hinst hk ht,
        (hf.canon.univs c hreached).1 key hk t ht, Or.inl htc⟩, wholeTerm_of_termC htc⟩
    -- a `csimp` redirect's target
    have hcsimp : ∀ g vs thm, p.table.resolveOf c = some (.csimp g vs thm) →
        Frame p ann ch ls [] (.const g vs) ∧ WholeTerm p (.const g vs) := by
      intro g vs thm hres
      have hred := hf.canon.redirects c hreached g vs thm hres
      refine ⟨⟨q, [], hag, ⟨rfl, fun x s _ hx => by simp at hx⟩, ?_,
        (hf.canon.univs c hreached).2 g vs thm hres, Or.inr (Or.inr ⟨g, vs, rfl, hred⟩)⟩,
        wholeTerm_const hred⟩
      intro x hx
      simp only [Term.relevantRefs, List.mem_singleton] at hx
      subst hx
      apply hf.wa.closed (c, q) hinst
      simp [Program.instRefs, Program.runtimeRefs, hres]
    -- a special head of the constant
    have hseen : ∀ h, specialHead? p c = some h → headConst? h = some c → HeadSeen p ch ls h := by
      intro h hsp hc
      refine ⟨fun c' hc' => ?_, fun w op hw => ?_, fun op ha => ?_, fun op hl => ?_⟩
      · rw [hc] at hc'
        obtain rfl := Option.some.inj hc'
        exact ⟨hsp, q, hag, hinst⟩
      · subst hw; simp [headConst?] at hc
      · subst ha; simp [headConst?] at hc
      · subst hl; simp [headConst?] at hc
    have hseenWord : ∀ w op thm, p.table.resolveOf c = some (.word w op thm) →
        HeadSeen p ch ls (.word w op) := by
      intro w op thm hres
      refine ⟨(fun c' hc' => by simp [headConst?] at hc'), (fun w' op' hw => ?_),
        (fun _ ha => by cases ha), (fun _ hl => by cases hl)⟩
      cases hw
      exact ⟨c, hreached, thm, hres⟩
    have hseenArray : ∀ op thm, p.table.resolveOf c = some (.array op thm) →
        HeadSeen p ch ls (.array op) := by
      intro op thm hres
      refine ⟨(fun c' hc' => by simp [headConst?] at hc'), (fun _ _ hw => by cases hw),
        (fun op' ha => ?_), (fun _ hl => by cases hl)⟩
      cases ha
      exact ⟨c, hreached, thm, hres⟩
    have hseenLimb : ∀ op thm, p.table.resolveOf c = some (.limb op thm) →
        HeadSeen p ch ls (.limb op) := by
      intro op thm hres
      refine ⟨(fun c' hc' => by simp [headConst?] at hc'), (fun _ _ hw => by cases hw),
        (fun _ ha => by cases ha), (fun op' hl => ?_)⟩
      cases hl
      exact ⟨c, hreached, thm, hres⟩
    have hseenPrim : ∀ op, HeadSeen p ch ls (.prim op) := by
      intro op
      refine ⟨(fun c' hc' => by simp [headConst?] at hc'), (fun _ _ hw => by cases hw),
        (fun _ ha => by cases ha), (fun _ hl => by cases hl)⟩
    -- every step has its precondition
    have hstep : ∀ c', Step p (.evalConst k ls c) c' → Pre p ann ch c' := by
      intro c' hst
      cases hst with
      | prim hres => exact hseenPrim _
      | word hres => exact hseenWord _ _ _ hres
      | array hres => exact hseenArray _ _ hres
      | limb hres => exact hseenLimb _ _ hres
      | csimp hres => exact (hcsimp _ _ _ hres).1
      | eqn hres =>
        exact (hbody (.eqn c) _ (by simp [Program.runtimeKeys, hres])
          (by simp [Program.termOf, hres])).1
      | case hres => exact hseen _ (by simp [specialHead?, hres]) rfl
      | ctor hres hd => exact hseen _ (by simp [specialHead?, hres, hd]) rfl
      | recr hres hd => exact hseen _ (by simp [specialHead?, hres, hd]) rfl
      | quotMk hres hd => exact hseen _ (by simp [specialHead?, hres, hd]) rfl
      | quotLift hres hd => exact hseen _ (by simp [specialHead?, hres, hd]) rfl
      | defn hres hd =>
        exact (hbody (.value c) _
          (by simp [Program.runtimeKeys, Program.isEvaluatedBody, hres, hd])
          (by simp [Program.termOf, hd])).1
      | opaq hres hd hop =>
        exact (hbody (.value c) _
          (by simp [Program.runtimeKeys, Program.isEvaluatedBody, hres, hd, hop])
          (by simp [Program.termOf, hd])).1
    refine ⟨fun v hv => ?_, fun c' hst _ => hstep c' hst⟩
    have hpost : ∀ c', Step p (.evalConst k ls c) c' → Post p ann ch c' :=
      fun c' st => (ih c' (.single st) (hstep c' st)).1
    -- a special head of the constant: its value's facts
    have hhead : ∀ h, headConst? h = some c → Step p (.evalConst k ls c) (.headValue k ls h) →
        headValue p k ls h = .ok v → Live p ann ch v ∧
          ((∀ shape, elimShape? p c = some shape → erasedMinors p shape = false) → Whole p v) := by
      intro h hc st hv'
      obtain ⟨hl, hw⟩ := hpost _ st v hv'
      refine ⟨hl, fun hcw => hw fun c' shape hc' hsh => ?_⟩
      rw [hc] at hc'
      obtain rfl := Option.some.inj hc'
      exact hcw shape hsh
    rw [evalConst_eq] at hv
    cases hres : p.table.resolveOf c with
    | some e =>
      cases e with
      | prim op =>
        simp only [hres] at hv
        obtain ⟨hl, hw⟩ := hpost _ (Step.prim hres) v hv
        exact ⟨hl, fun _ => hw fun c' shape hc' => by simp [headConst?] at hc'⟩
      | word w op thm =>
        simp only [hres] at hv
        obtain ⟨hl, hw⟩ := hpost _ (Step.word hres) v hv
        exact ⟨hl, fun _ => hw fun c' shape hc' => by simp [headConst?] at hc'⟩
      | array op thm =>
        simp only [hres] at hv
        obtain ⟨hl, hw⟩ := hpost _ (Step.array hres) v hv
        exact ⟨hl, fun _ => hw fun c' shape hc' => by simp [headConst?] at hc'⟩
      | limb op thm =>
        simp only [hres] at hv
        obtain ⟨hl, hw⟩ := hpost _ (Step.limb hres) v hv
        exact ⟨hl, fun _ => hw fun c' shape hc' => by simp [headConst?] at hc'⟩
      | csimp g vs thm =>
        simp only [hres] at hv
        cases k with
        | zero => cases hv
        | succ k =>
          simp only [Sem.later_succ] at hv
          obtain ⟨hl, hw⟩ := hpost _ (Step.csimp hres) v hv
          exact ⟨hl, fun _ => hw (hcsimp g vs thm hres).2⟩
      | eqn thm body =>
        simp only [hres] at hv
        cases k with
        | zero => cases hv
        | succ k =>
          simp only [Sem.later_succ] at hv
          obtain ⟨hl, hw⟩ := hpost _ (Step.eqn hres) v hv
          exact ⟨hl, fun _ => hw (hbody (.eqn c) body (by simp [Program.runtimeKeys, hres])
            (by simp [Program.termOf, hres])).2⟩
      | case r =>
        simp only [hres] at hv
        exact hhead (.cases c) rfl (Step.case hres) hv
    | none =>
      simp only [hres] at hv
      cases hd : p.decl? c with
      | none => simp [hd] at hv
      | some d =>
        cases d with
        | ctor sf lv ind cidx np nf ty =>
          simp only [hd] at hv
          exact hhead (.ctor c) rfl (Step.ctor hres hd) hv
        | recr sf kk lv np nmot nmin ni ind rules ty =>
          simp only [hd] at hv
          exact hhead (.recr c) rfl (Step.recr hres hd) hv
        | quot kind lv ty =>
          cases kind with
          | ctor =>
            simp only [hd] at hv
            exact hhead (.quotMk c) rfl (Step.quotMk hres hd) hv
          | lift =>
            simp only [hd] at hv
            exact hhead (.quotLift c) rfl (Step.quotLift hres hd) hv
          | type => simp [hd] at hv
          | ind => simp [hd] at hv
        | defn kind safety lv ty body =>
          cases kind with
          | defn =>
            cases safety with
            | safe =>
              simp only [hd] at hv
              cases k with
              | zero => cases hv
              | succ k =>
                simp only [Sem.later_succ] at hv
                obtain ⟨hl, hw⟩ := hpost _ (Step.defn hres hd) v hv
                exact ⟨hl, fun _ => hw (hbody (.value c) body
                  (by simp [Program.runtimeKeys, Program.isEvaluatedBody, hres, hd])
                  (by simp [Program.termOf, hd])).2⟩
            | _ => simp [hd] at hv
          | opaq =>
            cases safety with
            | safe =>
              simp only [hd] at hv
              split at hv
              · rename_i hop
                cases k with
                | zero => cases hv
                | succ k =>
                  simp only [Sem.later_succ] at hv
                  obtain ⟨hl, hw⟩ := hpost _ (Step.opaq hres hd hop) v hv
                  exact ⟨hl, fun _ => hw (hbody (.value c) body
                    (by simp [Program.runtimeKeys, Program.isEvaluatedBody, hres, hd, hop])
                    (by simp [Program.termOf, hd])).2⟩
              · cases hv
            | _ => simp [hd] at hv
          | _ => simp [hd] at hv
        | induct => simp [hd] at hv
        | axio => simp [hd] at hv
        | thm => simp [hd] at hv

/-! ## A special head as a value -/

/-- A special head as a value: fired at once when nullary, else a partial application with no
argument. -/
theorem case_headValue : CaseHeadValue p ann ch := by
  intro k ls h hf hs hpre hcoh ih
  have hseen : HeadSeen p ch ls h := hpre
  have hfire : p.headArity h = 0 → Pre p ann ch (.fire k h ls []) := fun h0 =>
    ⟨by simp [h0], hseen, fun j s hj => by simp at hj,
      fun c shape _ _ pos j kidx _ s hs' => by simp at hs'⟩
  refine ⟨fun v hv => ?_, fun c' hst _ => ?_⟩
  · rw [headValue_eq] at hv
    split at hv
    · rename_i e
      have h0 : p.headArity h = 0 := by simpa using e
      obtain ⟨hl, hw⟩ := (ih _ (.single (Step.nullary h0)) (hfire h0)).1 v hv
      exact ⟨hl, fun _ => hw⟩
    · rename_i e
      have h0 : p.headArity h ≠ 0 := by simpa using e
      cases hv
      refine ⟨.pap hseen (fun j s hj => by simp at hj)
        (fun c shape _ _ pos j kidx _ s hs' => by simp at hs') (Nat.pos_of_ne_zero h0), ?_⟩
      intro hcond h' ls' args heq
      cases heq
      exact hcond
  · cases hst with
    | nullary h0 => exact hfire h0

/-! ## F6, F6w -/

/-- F6: every slot is `LiveSlot` (a primitive ignores none), and the result is a literal or a
field-less constructor. -/
theorem case_prim : CasePrim p ann ch := by
  intro k op ls args hf hs hpre hcoh ih
  have hfire : FireOk p ann ch (.prim op) ls args := hpre
  have hlive := fireOk_live_of_no_ignore hfire (fun _ ⟨_, _, _, hc, _⟩ => by simp [headConst?] at hc)
  refine ⟨fun v hv => ?_, fun c' hst _ => ?_⟩
  · rw [fire_prim] at hv
    obtain ⟨vs, -, hv⟩ := bind_ok_inv hv
    simp only [primValue] at hv
    cases hl : litArgs vs with
    | none => simp [hl] at hv
    | some ns =>
      simp only [hl] at hv
      cases he : op.evalLits ns with
      | none => simp [he] at hv
      | some r =>
        cases r with
        | nat n =>
          simp only [he, Sem.Result.ok.injEq] at hv
          subst hv
          exact ⟨.lit n, whole_lit⟩
        | bool b =>
          simp only [he] at hv
          obtain ⟨c0, rfl⟩ := boolValue_ok hv
          exact ⟨live_con_of_fields (fun v hv => by simp at hv), whole_con⟩
  · cases hst with
    | primArgs => exact fun s hs' => Or.inl (hlive s hs')

/-- F6w: every slot is `LiveSlot` (a word operation ignores none), and the result is a literal or
the tower `mkWord?`, whose marker is the pinned `Fin.mk`'s proof field, dropped at the empty
profile, in a value of its two fields (`Canonical.finProof`). -/
theorem case_word : CaseWord p ann ch := by
  intro k w op ls args hf hs hpre hcoh ih
  have hfire : FireOk p ann ch (.word w op) ls args := hpre
  obtain ⟨c, hc, thm, hres⟩ := hfire.inst.2.1 w op rfl
  have hstep : ∀ toForce, Program.wordForceSlots w op args = some toForce →
      ∀ s ∈ toForce, LiveSlot p ann ch s := fun toForce hfs => wordForceSlots_live hfire hfs
  refine ⟨fun v hv => ?_, fun c' hst _ => ?_⟩
  · rw [fire_word] at hv
    cases hfs : Program.wordForceSlots w op args with
    | none => simp [hfs] at hv
    | some toForce =>
      rw [hfs] at hv; dsimp only at hv
      obtain ⟨vs, -, hv⟩ := bind_ok_inv hv
      obtain ⟨r, hr⟩ := wordValue_ok hv
      cases r with
      | word w' n =>
        simp only [Program.wordResult] at hr
        cases hm : p.mkWord? w' n with
        | none =>
          rw [hm] at hr
          cases hr
        | some t =>
          rw [hm] at hr
          simp only [Sem.Result.ofOption, Sem.Result.ok.injEq] at hr
          subst hr
          exact mkWord_live hf hc (Or.inl ⟨w, op, thm, hres⟩) hm
      | nat n =>
        simp only [Program.wordResult, Sem.Result.ok.injEq] at hr
        subst hr
        exact ⟨.lit n, whole_lit⟩
      | dec b =>
        simp only [Program.wordResult] at hr
        cases hr
  · cases hst with
    | wordArgs hfs => exact fun s hs' => Or.inl (hstep _ hfs s hs')

/-- When `listCons` is unpinned, `asList?` can only succeed with `[]`. -/
private theorem asList_eq_nil_of_listCons_none (hlc : p.known.listCons = none) :
    ∀ {v : Value} {xs : List Value}, p.asList? v = some xs → xs = []
  | .con _ _ [_] [], _, h => by simp only [Program.asList?] at h; split at h <;> simp_all
  | .con _ _ [_] [_, _], _, h => by simp [Program.asList?, hlc] at h
  | .con _ _ [] _, _, h | .con _ _ (_ :: _ :: _) _, _, h
  | .con _ _ [_] [_], _, h | .con _ _ [_] (_ :: _ :: _ :: _), _, h
  | .lit _, _, h | .str _, _, h | .clo .., _, h
  | .pap .., _, h | .irr .., _, h => by simp [Program.asList?] at h

/-- What `arrayValue` returns when it succeeds: a literal, an element of a forced input array,
a forced input value, or `mkArray?` built solely from forced input values and elements of forced
input arrays (every operation but the representation primitives). -/
theorem arrayValue_ok_arr {op : ArrayOp} {ls : Levels} {sα : Slot} {vs : List Value} {v : Value}
    (hnr : op.isNatRep = false) (h : p.arrayValue op ls sα vs = .ok v) :
    (∃ n, v = .lit n) ∨
    (∃ a xs, a ∈ vs ∧ p.asArray? a = some xs ∧ v ∈ xs) ∨
    v ∈ vs ∨
    (∃ xs, p.mkArray? sα xs = some v ∧
      ∀ x ∈ xs, x ∈ vs ∨ (∃ a ys, a ∈ vs ∧ p.asArray? a = some ys ∧ x ∈ ys) ∨
        (∃ l ys, l ∈ vs ∧ p.asList? l = some ys ∧ x ∈ ys)) := by
  unfold Program.arrayValue at h
  rw [ite_eq_right (show ¬ (op.isNatRep = true) by rw [hnr]; decide)] at h
  split at h
  · cases h
  · cases op with
    | mk =>
      cases vs with
      | cons l rest =>
        cases rest with
        | nil =>
          dsimp only at h
          cases hl : p.asList? l with
          | none => rw [hl] at h; cases h
          | some xs =>
            rw [hl] at h; dsimp only at h
            cases hm : p.mkArray? sα xs with
            | none => rw [hm] at h; cases h
            | some w =>
              rw [hm] at h; simp only [Sem.Result.ofOption, Sem.Result.ok.injEq] at h; subst h
              exact Or.inr (Or.inr (Or.inr ⟨xs, hm, fun y hy =>
                Or.inr (Or.inr ⟨l, xs, List.mem_cons_self .., hl, hy⟩)⟩))
        | cons _ _ => cases h
      | nil => cases h
    | emptyWithCapacity =>
      cases vs with
      | cons v0 rest =>
        cases v0 <;> cases rest <;> try (cases h; done)
        dsimp only at h
        cases hm : p.mkArray? sα [] with
        | none => rw [hm] at h; cases h
        | some w =>
          rw [hm] at h; simp only [Sem.Result.ofOption, Sem.Result.ok.injEq] at h; subst h
          exact Or.inr (Or.inr (Or.inr ⟨[], hm, fun _ hx => by cases hx⟩))
      | nil => cases h
    | size =>
      cases vs with
      | cons a rest =>
        cases rest with
        | nil =>
          dsimp only at h
          cases ha : p.asArray? a with
          | none => rw [ha] at h; cases h
          | some xs =>
            rw [ha] at h; simp only [Sem.Result.ok.injEq] at h; subst h
            exact Or.inl ⟨xs.length, rfl⟩
        | cons _ _ => cases h
      | nil => cases h
    | push =>
      cases vs with
      | cons a rest =>
        cases rest with
        | cons x rest' =>
          cases rest' with
          | nil =>
            dsimp only at h
            cases ha : p.asArray? a with
            | none => rw [ha] at h; cases h
            | some xs =>
              rw [ha] at h; dsimp only at h
              cases hm : p.mkArray? sα (xs ++ [x]) with
              | none => rw [hm] at h; cases h
              | some w =>
                rw [hm] at h; simp only [Sem.Result.ofOption, Sem.Result.ok.injEq] at h; subst h
                refine Or.inr (Or.inr (Or.inr ⟨xs ++ [x], hm, fun y hy => ?_⟩))
                rw [List.mem_append, List.mem_singleton] at hy
                rcases hy with hy | rfl
                · exact Or.inr (Or.inl ⟨a, xs, List.mem_cons_self .., ha, hy⟩)
                · exact Or.inl (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          | cons _ _ => cases h
        | nil => cases h
      | nil => cases h
    | pop =>
      cases vs with
      | cons a rest =>
        cases rest with
        | nil =>
          dsimp only at h
          cases ha : p.asArray? a with
          | none => rw [ha] at h; cases h
          | some xs =>
            rw [ha] at h; dsimp only at h
            cases hm : p.mkArray? sα xs.dropLast with
            | none => rw [hm] at h; cases h
            | some w =>
              rw [hm] at h; simp only [Sem.Result.ofOption, Sem.Result.ok.injEq] at h; subst h
              exact Or.inr (Or.inr (Or.inr ⟨xs.dropLast, hm, fun y hy =>
                Or.inr (Or.inl ⟨a, xs, List.mem_cons_self .., ha, List.dropLast_subset _ hy⟩)⟩))
        | cons _ _ => cases h
      | nil => cases h
    | setIfInBounds =>
      cases vs with
      | cons a rest =>
        cases rest with
        | cons vi rest1 =>
          cases vi <;> cases rest1 <;> try (cases h; done)
          rename_i n x rest2
          cases rest2 with
          | nil =>
            dsimp only at h
            cases ha : p.asArray? a with
            | none => rw [ha] at h; cases h
            | some xs =>
              rw [ha] at h; dsimp only at h
              cases hm : p.mkArray? sα (xs.set n x) with
              | none => rw [hm] at h; cases h
              | some w =>
                rw [hm] at h; simp only [Sem.Result.ofOption, Sem.Result.ok.injEq] at h; subst h
                refine Or.inr (Or.inr (Or.inr ⟨xs.set n x, hm, fun y hy => ?_⟩))
                rcases List.mem_or_eq_of_mem_set hy with hy | rfl
                · exact Or.inr (Or.inl ⟨a, xs, List.mem_cons_self .., ha, hy⟩)
                · exact Or.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
          | cons _ _ => cases h
        | nil => cases h
      | nil => cases h
    | getD =>
      cases vs with
      | cons a rest =>
        cases rest with
        | cons vi rest1 =>
          cases vi <;> cases rest1 <;> try (cases h; done)
          rename_i n d rest2
          cases rest2 with
          | nil =>
            dsimp only at h
            cases ha : p.asArray? a with
            | none => rw [ha] at h; cases h
            | some xs =>
              rw [ha] at h; simp only [Sem.Result.ok.injEq] at h; subst h
              rw [List.getD_eq_getElem?_getD]
              cases hi : xs[n]? with
              | none => exact Or.inr (Or.inr (Or.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
              | some y => exact Or.inr (Or.inl ⟨a, xs, List.mem_cons_self .., ha, List.mem_iff_getElem?.2 ⟨n, hi⟩⟩)
          | cons _ _ => cases h
        | nil => cases h
      | nil => cases h
    | set =>
      cases vs with
      | cons a rest =>
        cases rest with
        | cons vi rest1 =>
          cases vi <;> cases rest1 <;> try (cases h; done)
          rename_i n x rest2
          cases rest2 with
          | nil =>
            dsimp only at h
            cases ha : p.asArray? a with
            | none => rw [ha] at h; cases h
            | some xs =>
              rw [ha] at h; dsimp only at h
              cases hm : p.mkArray? sα (xs.set n x) with
              | none => rw [hm] at h; cases h
              | some w =>
                rw [hm] at h; simp only [Sem.Result.ofOption, Sem.Result.ok.injEq] at h; subst h
                refine Or.inr (Or.inr (Or.inr ⟨xs.set n x, hm, fun y hy => ?_⟩))
                rcases List.mem_or_eq_of_mem_set hy with hy | rfl
                · exact Or.inr (Or.inl ⟨a, xs, List.mem_cons_self .., ha, hy⟩)
                · exact Or.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
          | cons _ _ => cases h
        | nil => cases h
      | nil => cases h
    | getInternal =>
      cases vs with
      | cons a rest =>
        cases rest with
        | cons vi rest1 =>
          cases vi <;> cases rest1 <;> try (cases h; done)
          rename_i n
          dsimp only at h
          cases ha : p.asArray? a with
          | none => rw [ha] at h; cases h
          | some xs =>
            rw [ha] at h; dsimp only at h
            cases hi : xs[n]? with
            | none => rw [hi] at h; cases h
            | some y =>
              rw [hi] at h; simp only [Sem.Result.ok.injEq] at h; subst h
              exact Or.inr (Or.inl ⟨a, xs, List.mem_cons_self .., ha, List.mem_iff_getElem?.2 ⟨n, hi⟩⟩)
        | nil => cases h
      | nil => cases h
    | extract | copySlice | swap => cases h
    | toLimbs | ofLimbs => simp at hnr

theorem mapM_mkWord_mem : ∀ {ns : List Nat} {ws : List Value},
    ns.mapM (p.mkWord? .w64) = some ws → ∀ x ∈ ws, ∃ n, p.mkWord? .w64 n = some x
  | [], ws, h, x, hx => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    simp at hx
  | n :: ns, ws, h, x, hx => by
    cases hw : p.mkWord? .w64 n with
    | none => simp [List.mapM_cons, hw] at h
    | some w =>
      cases hws : ns.mapM (p.mkWord? .w64) with
      | none => simp [List.mapM_cons, hw, hws] at h
      | some ws' =>
        simp only [List.mapM_cons, hw, hws, Option.bind_eq_bind, Option.bind_some,
          Option.pure_def, Option.some.injEq] at h
        subst h
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨n, hw⟩
        · exact mapM_mkWord_mem hws x hx

/-- What the representation primitives return when they succeed: a literal (`ofLimbs`), or an
array of `UInt64` word towers with an `irr` type slot (`toLimbs`). -/
theorem natRepValue_ok {op : ArrayOp} {ls : Levels} {vs : List Value} {v : Value}
    (h : p.natRepValue op ls vs = .ok v) :
    (∃ n, v = .lit n) ∨
    (op = .toLimbs ∧ ∃ cU ws, p.mkArray? (.val (.irr (some (.const cU [])) [] [])) ws = some v ∧
      ∀ x ∈ ws, ∃ n, p.mkWord? .w64 n = some x) := by
  unfold Program.natRepValue at h
  split at h
  · cases h
  · split at h
    · next n cU _ =>
      cases hws : (NatRep.limbsOf n).mapM (p.mkWord? .w64) with
      | none => simp [hws] at h
      | some ws =>
        cases hm : p.mkArray? (.val (.irr (some (.const cU [])) [] [])) ws with
        | none => simp [hws, hm, Sem.Result.ofOption] at h
        | some a =>
          simp only [hws, hm, Sem.Result.ofOption, Sem.Result.ok.injEq] at h
          subst h
          exact Or.inr ⟨rfl, cU, ws, hm, mapM_mkWord_mem hws⟩
    · next _ a =>
      cases has : p.asArray? a with
      | none => simp [has] at h
      | some xs =>
        cases hns : xs.mapM (p.asWord? .w64) with
        | none => simp [has, hns] at h
        | some ns =>
          simp only [has, hns, Sem.Result.ok.injEq] at h
          exact Or.inl ⟨_, h.symm⟩
    · cases h

/-- What `arrayValue` returns when it succeeds: `arrayValue_ok_arr`'s four cases, or an array of
`UInt64` word towers with an `irr` type slot (`toLimbs`). -/
theorem arrayValue_ok {op : ArrayOp} {ls : Levels} {sα : Slot} {vs : List Value} {v : Value}
    (h : p.arrayValue op ls sα vs = .ok v) :
    (∃ n, v = .lit n) ∨
    (∃ a xs, a ∈ vs ∧ p.asArray? a = some xs ∧ v ∈ xs) ∨
    v ∈ vs ∨
    (∃ xs, p.mkArray? sα xs = some v ∧
      ∀ x ∈ xs, x ∈ vs ∨ (∃ a ys, a ∈ vs ∧ p.asArray? a = some ys ∧ x ∈ ys) ∨
        (∃ l ys, l ∈ vs ∧ p.asList? l = some ys ∧ x ∈ ys)) ∨
    (op = .toLimbs ∧ ∃ cU ws, p.mkArray? (.val (.irr (some (.const cU [])) [] [])) ws = some v ∧
      ∀ x ∈ ws, ∃ n, p.mkWord? .w64 n = some x) := by
  cases hnr : op.isNatRep with
  | true =>
    have h' : p.natRepValue op ls vs = .ok v := by
      unfold Program.arrayValue at h; rwa [ite_eq_left hnr] at h
    rcases natRepValue_ok h' with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inr (Or.inr (Or.inr h2)))
  | false =>
    rcases arrayValue_ok_arr hnr h with h1 | h2 | h3 | h4
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))

/-- What `limbValue` returns when it succeeds: a `UInt64` word tower, a `Prod.mk` of two
`UInt64` word towers, or a `Prod.mk` of a `UInt64` word tower and a fieldless `Bool` constructor. -/
theorem limbValue_ok {op : LimbOp} {vs : List Value} {v : Value}
    (h : p.limbValue op vs = .ok v) :
    (∃ n, p.mkWord? .w64 n = some v) ∨
    (∃ cA cB va vb n1 n2, p.mkWord? .w64 n1 = some va ∧ p.mkWord? .w64 n2 = some vb ∧
      p.mkProd? cA cB va vb = some v) ∨
    (∃ cA cB va n1 cb0, p.mkWord? .w64 n1 = some va ∧
      p.mkProd? cA cB va (.con cb0 [] [] []) = some v) := by
  cases vs with
  | nil => simp [Program.limbValue] at h
  | cons v1 r1 =>
    cases r1 with
    | nil =>
      simp only [Program.limbValue] at h
      split at h
      · cases h
      · cases h1 : p.asWord? .w64 v1 with
        | none => rw [h1] at h; cases h
        | some x =>
          rw [h1] at h; dsimp only at h
          cases hm : p.mkWord? .w64 (if x == 0 then 64 else 63 - Nat.log2 x) with
          | none => rw [hm] at h; cases h
          | some t =>
            rw [hm] at h; simp only [Sem.Result.ofOption, Sem.Result.ok.injEq] at h; subst h
            exact Or.inl ⟨_, hm⟩
    | cons v2 r2 =>
      cases r2 with
      | nil =>
        simp only [Program.limbValue] at h
        split at h
        · cases h
        · cases h1 : p.asWord? .w64 v1 with
          | none => rw [h1] at h; cases h
          | some x =>
            cases h2 : p.asWord? .w64 v2 with
            | none => rw [h1, h2] at h; cases h
            | some y =>
              cases h3 : p.known.uint64 with
              | none => rw [h1, h2, h3] at h; cases h
              | some cU64 =>
                rw [h1, h2, h3] at h; dsimp only at h
                cases hlo : p.mkWord? .w64 ((x * y) % Width.size .w64) with
                | none => simp [hlo, Bind.bind, Option.bind, Sem.Result.ofOption] at h
                | some lo =>
                  cases hhi : p.mkWord? .w64 ((x * y) / Width.size .w64) with
                  | none => simp [hlo, hhi, Bind.bind, Option.bind, Sem.Result.ofOption] at h
                  | some hi =>
                    simp only [hlo, hhi, Bind.bind, Option.bind] at h
                    cases hp : p.mkProd? cU64 cU64 lo hi with
                    | none => rw [hp] at h; cases h
                    | some pv =>
                      rw [hp] at h; simp only [Sem.Result.ofOption, Sem.Result.ok.injEq] at h; subst h
                      exact Or.inr (Or.inl ⟨cU64, cU64, lo, hi, _, _, hlo, hhi, hp⟩)
      | cons v3 r3 =>
        cases r3 with
        | nil =>
          simp only [Program.limbValue] at h
          cases op with
          | divWide64 =>
            cases h1 : p.asWord? .w64 v1 with
            | none => rw [h1] at h; cases h
            | some hi =>
              cases h2 : p.asWord? .w64 v2 with
              | none => rw [h1, h2] at h; cases h
              | some lo =>
                cases h3 : p.asWord? .w64 v3 with
                | none => rw [h1, h2, h3] at h; cases h
                | some d =>
                  cases h4 : p.known.uint64 with
                  | none => rw [h1, h2, h3, h4] at h; cases h
                  | some cU64 =>
                    rw [h1, h2, h3, h4] at h; dsimp only at h
                    split at h
                    · cases hq : p.mkWord? .w64 ((hi * Width.size .w64 + lo) / d) with
                      | none => simp [hq, Bind.bind, Option.bind, Sem.Result.ofOption] at h
                      | some qv =>
                        cases hr : p.mkWord? .w64 ((hi * Width.size .w64 + lo) % d) with
                        | none => simp [hq, hr, Bind.bind, Option.bind, Sem.Result.ofOption] at h
                        | some rv =>
                          simp only [hq, hr, Bind.bind, Option.bind] at h
                          cases hp : p.mkProd? cU64 cU64 qv rv with
                          | none => rw [hp] at h; cases h
                          | some pv =>
                            rw [hp] at h; simp only [Sem.Result.ofOption, Sem.Result.ok.injEq] at h; subst h
                            exact Or.inr (Or.inl ⟨cU64, cU64, qv, rv, _, _, hq, hr, hp⟩)
                    · cases h
          | addCarry64 =>
            cases h1 : p.asWord? .w64 v1 with
            | none => rw [h1] at h; cases h
            | some x =>
              cases h2 : p.asWord? .w64 v2 with
              | none => rw [h1, h2] at h; cases h
              | some y =>
                cases h3 : p.asBool? v3 with
                | none => rw [h1, h2, h3] at h; cases h
                | some cb =>
                  cases h4 : p.known.uint64 with
                  | none => rw [h1, h2, h3, h4] at h; cases h
                  | some cU64 =>
                    cases h5 : p.known.bool with
                    | none => rw [h1, h2, h3, h4, h5] at h; cases h
                    | some cBool =>
                      rw [h1, h2, h3, h4, h5] at h; dsimp only at h
                      cases hlo : p.mkWord? .w64 ((x + y + cb.toNat) % Width.size .w64) with
                      | none => rw [hlo] at h; cases h
                      | some lo =>
                        cases hbv : p.boolValue (decide (Width.size .w64 ≤ x + y + cb.toNat)) with
                        | ok carry =>
                          rw [hlo, hbv] at h; dsimp only at h
                          cases hp : p.mkProd? cU64 cBool lo carry with
                          | none => rw [hp] at h; cases h
                          | some pv =>
                            rw [hp] at h; simp only [Sem.Result.ofOption, Sem.Result.ok.injEq] at h; subst h
                            obtain ⟨cb0, rfl⟩ := boolValue_ok hbv
                            exact Or.inr (Or.inr ⟨cU64, cBool, lo, _, cb0, hlo, hp⟩)
                        | timeout | resource _ | trap | stuck => rw [hlo, hbv] at h; cases h
          | subBorrow64 =>
            cases h1 : p.asWord? .w64 v1 with
            | none => rw [h1] at h; cases h
            | some x =>
              cases h2 : p.asWord? .w64 v2 with
              | none => rw [h1, h2] at h; cases h
              | some y =>
                cases h3 : p.asBool? v3 with
                | none => rw [h1, h2, h3] at h; cases h
                | some bb =>
                  cases h4 : p.known.uint64 with
                  | none => rw [h1, h2, h3, h4] at h; cases h
                  | some cU64 =>
                    cases h5 : p.known.bool with
                    | none => rw [h1, h2, h3, h4, h5] at h; cases h
                    | some cBool =>
                      rw [h1, h2, h3, h4, h5] at h; dsimp only at h
                      cases hlo : p.mkWord? .w64
                          (if x < y + bb.toNat then Width.size .w64 + x - (y + bb.toNat) else x - (y + bb.toNat)) with
                      | none => rw [hlo] at h; cases h
                      | some lo =>
                        cases hbv : p.boolValue (decide (x < y + bb.toNat)) with
                        | ok bout =>
                          rw [hlo, hbv] at h; dsimp only at h
                          cases hp : p.mkProd? cU64 cBool lo bout with
                          | none => rw [hp] at h; cases h
                          | some pv =>
                            rw [hp] at h; simp only [Sem.Result.ofOption, Sem.Result.ok.injEq] at h; subst h
                            obtain ⟨cb0, rfl⟩ := boolValue_ok hbv
                            exact Or.inr (Or.inr ⟨cU64, cBool, lo, _, cb0, hlo, hp⟩)
                        | timeout | resource _ | trap | stuck => rw [hlo, hbv] at h; cases h
          | clz64 | mulWide64 => cases h
        | cons _ _ => simp [Program.limbValue] at h

/-- F6a: every forced slot is `LiveSlot` (type and proof slots are excluded by `arrayForceSlots`),
and the result is a literal, a live element, or a live `Array`/`List` tower (`Canonical.arrListCons`). -/
theorem case_array : CaseArray p ann ch := by
  intro k op ls args hf hs hpre hcoh ih
  have hfire : FireOk p ann ch (.array op) ls args := hpre
  obtain ⟨c, hc, thm, hres⟩ := hfire.inst.2.2.1 op rfl
  have hstep : ∀ sα toForce, Program.arrayForceSlots op args = some (sα, toForce) →
      ∀ s ∈ toForce, LiveSlot p ann ch s := fun sα toForce hfs => arrayForceSlots_live hfire hfs
  refine ⟨fun v hv => ?_, fun c' hst _ => ?_⟩
  · rw [fire_array] at hv
    cases hfs : Program.arrayForceSlots op args with
    | none => simp [hfs] at hv
    | some pair =>
      obtain ⟨sα, toForce⟩ := pair
      rw [hfs] at hv; dsimp only at hv
      obtain ⟨vs, hfa, hv⟩ := bind_ok_inv hv
      have hvs : ∀ x ∈ vs, Live p ann ch x ∧ Whole p x :=
        forceAll_live_of_liveSlots (hstep sα toForce hfs)
          (fun c' ht => ih c' (transGen_head (Step.arrayArgs hfs) ht)) hfa
      have hasList : ∀ lv xs, Live p ann ch lv → p.asList? lv = some xs →
          ∀ x ∈ xs, Live p ann ch x ∧ Whole p x := by
        intro lv xs hlv_live hl
        cases hlc : p.known.listCons with
        | none =>
          rw [asList_eq_nil_of_listCons_none hlc hl]
          intro _ hm; cases hm
        | some lc =>
          obtain ⟨⟨sf, lv', ind, cidx, np, ty, hd⟩, hkeep⟩ :=
            hf.canon.arrListCons c hc op thm hres lc hlc
          exact asList_live hlc hd hkeep hlv_live hl
      have hasArr : ∀ a xs, Live p ann ch a → p.asArray? a = some xs →
          ∀ x ∈ xs, Live p ann ch x ∧ Whole p x := by
        intro a xs hla ha
        cases a with
        | con ca lsa ps fs =>
          cases ps with
          | cons _ ps' => cases ps' with
            | nil => cases fs with
              | cons lv fs' => cases fs' with
                | nil =>
                  simp only [Program.asArray?] at ha
                  split at ha
                  · cases hla with
                    | con hread _ _ =>
                      have hlv_nirr : lv.isIrr = false := by
                        cases lv <;> first | rfl | (simp [Program.asList?] at ha)
                      have hlv_live : Live p ann ch lv := hread 0 lv rfl (Or.inr hlv_nirr)
                      exact hasList lv xs hlv_live ha
                  · cases ha
                | cons _ _ => simp [Program.asArray?] at ha
              | nil => simp [Program.asArray?] at ha
            | cons _ _ => simp [Program.asArray?] at ha
          | nil => simp [Program.asArray?] at ha
        | _ => simp [Program.asArray?] at ha
      rcases arrayValue_ok hv with ⟨n, rfl⟩ | ⟨a, xs, ha, has, hx⟩ | hvmem | ⟨xs, hm, hxs⟩ |
        ⟨rfl, cU, ws, hm, hws⟩
      · exact ⟨.lit n, whole_lit⟩
      · exact hasArr a xs (hvs a ha).1 has v hx
      · exact hvs v hvmem
      · refine mkArray_live (fun y hy => ?_) hm
        rcases hxs y hy with h1 | ⟨a, ys, ha, has, hy'⟩ | ⟨lv, ys, hlv, has, hy'⟩
        · exact hvs y h1
        · exact hasArr a ys (hvs a ha).1 has y hy'
        · exact hasList lv ys (hvs lv hlv).1 has y hy'
      · exact mkArray_live (fun y hy => by
          obtain ⟨n, hn⟩ := hws y hy
          exact mkWord_live hf hc (Or.inr (Or.inr ⟨thm, hres⟩)) hn) hm
  · cases hst with
    | arrayArgs hfs => exact fun s hs' => Or.inl (hstep _ _ hfs s hs')

/-- F6l: every forced slot is `LiveSlot` (`divWide64`'s proof slot is excluded by `limbForceSlots`),
and the result is a `UInt64` tower or a `Prod.mk` of `UInt64`/`Bool` towers (`Canonical.finProof`). -/
theorem case_limb : CaseLimb p ann ch := by
  intro k op ls args hf hs hpre hcoh ih
  have hfire : FireOk p ann ch (.limb op) ls args := hpre
  obtain ⟨c, hc, thm, hres⟩ := hfire.inst.2.2.2 op rfl
  have hstep : ∀ toForce, Program.limbForceSlots op args = some toForce →
      ∀ s ∈ toForce, LiveSlot p ann ch s := fun toForce hfs => limbForceSlots_live hfire hfs
  have hword : ∀ n t, p.mkWord? .w64 n = some t → Live p ann ch t ∧ Whole p t :=
    fun n t hm => mkWord_live hf hc (Or.inr (Or.inl ⟨op, thm, hres⟩)) hm
  refine ⟨fun v hv => ?_, fun c' hst _ => ?_⟩
  · rw [fire_limb] at hv
    cases hfs : Program.limbForceSlots op args with
    | none => simp [hfs] at hv
    | some toForce =>
      rw [hfs] at hv; dsimp only at hv
      obtain ⟨vs, -, hv⟩ := bind_ok_inv hv
      rcases limbValue_ok hv with ⟨n, hm⟩ | ⟨cA, cB, va, vb, n1, n2, h1, h2, hp⟩ |
        ⟨cA, cB, va, n1, cb0, h1, hp⟩
      · exact hword n v hm
      · exact mkProd_live (hword n1 va h1) (hword n2 vb h2) hp
      · exact mkProd_live (hword n1 va h1) ⟨live_con_of_fields (fun _ h => by cases h), whole_con⟩ hp
  · cases hst with
    | limbArgs hfs => exact fun s hs' => Or.inl (hstep _ hfs s hs')

end IxCC.Src.Relevance.Proof.P1

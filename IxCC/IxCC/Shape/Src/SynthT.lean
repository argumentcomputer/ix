import IxCC.Shape.Src.JudgmentT
import IxCC.Shape.Src.Check

/-!
# Shape synthesis that reads a word as its tower entry (`IxCC.Shape.Src.SynthT`)

The term judgment `HasShape` lets a word be read as its width's tower entry (`HasShape.wordData`):
that is how a decision's reference body (`UInt64.decLt`, `decLe`, `decEq`: not primitives, F6w
leaves them to their bodies) projects `x.toBitVec` out of a word. The decision's synthesis
`synth` (`IxCC.Shape.Src.Check`) never applies that rule, so no body that compares two words checks
(the old fragment leaves the decisions out). `synthT` is `synth` with every shape's parts
(`partsT`) also giving, for a word of a width with entries, the width's `UIntN` entry; `synthT_sound`
is `synth_sound` with `wordData` for the new part. A projection of field 0 out of an array also
gives the entry the certificate names for the structure and the element shape (`projArrRes`,
`HasShape.projArr`): the array's list. With it, the checks that read a body (`rulesOkT`,
`recrOkAtT`, `recrSubOkAtT`) are restated.
-/

set_option autoImplicit false

namespace IxCC.SrcShape

open IxCC.Src
open IxCC.Shape (Shape arrows)

/-- A shape's parts (`parts`), and for a word of a width with entries the width's entry. -/
def partsT (words : List (Width × Nat × Nat × Nat)) : Shape → List Shape
  | .inter a b => .inter a b :: (partsT words a ++ partsT words b)
  | .natLt b => [.natLt b, .nat]
  | .word w => .word w :: ((words.lookup w).map fun e => Shape.data e.1).toList
  | σ => [σ]

theorem hasShape_partsT {cert : Cert} {ls : Levels} {Γ : List Shape} {e : Term} :
    ∀ (σ τ : Shape), τ ∈ partsT cert.words σ → HasShape cert.sig ls Γ e σ →
      HasShape cert.sig ls Γ e τ
  | .inter a b, τ, h, he => by
    simp only [partsT, List.mem_cons, List.mem_append] at h
    rcases h with h | h | h
    · subst h
      exact he
    · exact hasShape_partsT a τ h (.interL he)
    · exact hasShape_partsT b τ h (.interR he)
  | .natLt _, τ, h, he => by
    simp only [partsT, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h
    · subst h
      exact he
    · subst h
      exact .natLtNat he
  | .word w, τ, h, he => by
    simp only [partsT, List.mem_cons] at h
    rcases h with h | h
    · subst h
      exact he
    · cases hl : cert.words.lookup w with
      | none => simp [hl] at h
      | some x =>
        simp only [hl, Option.map_some, Option.toList_some, List.mem_singleton] at h
        subst h
        exact .wordData he (by simp [Cert.sig, hl])
  | .nat, τ, h, he => by simp [partsT] at h; subst h; exact he
  | .enum _, τ, h, he => by simp [partsT] at h; subst h; exact he
  | .data _, τ, h, he => by simp [partsT] at h; subst h; exact he
  | .irr, τ, h, he => by simp [partsT] at h; subst h; exact he
  | .fn _ _, τ, h, he => by simp [partsT] at h; subst h; exact he
  | .any, τ, h, he => by simp [partsT] at h; subst h; exact he
  | .arr _ _, τ, h, he => by simp [partsT] at h; subst h; exact he

/-- `wants.reach` over `partsT` (pruning only: soundness does not read it). -/
def reachT (words : List (Width × Nat × Nat × Nat)) : Nat → Shape → Shape → Bool
  | 0, ρ, τ => decide (ρ ∈ partsT words τ)
  | n + 1, ρ, τ => (partsT words τ).any fun τ' =>
    match τ' with
    | .fn _ τ'' => reachT words n ρ τ''
    | _ => false

/-- `wants` over `partsT`. -/
def wantsT (words : List (Width × Nat × Nat × Nat)) : Exp → Shape → Bool
  | .full ρ, .fn _ τ => reachT words 0 ρ τ
  | .after n ρ, .fn _ τ => reachT words (n + 1) ρ τ
  | .full _, _ => false
  | .after _ _, _ => false
  | _, _ => true

/-- Deduplicate and drop shapes already subsumed by another entry via `partsT`
(e.g. `.data d` when `.word w` is present, or `.nat` when `.natLt b` is present),
eliminating exponential branching on `let`-chains of words and ranged naturals. -/
def letShapesT (words : List (Width × Nat × Nat × Nat)) (xs : List Shape) : List Shape :=
  let u := dedupShapes xs
  u.filter fun σ => !(u.any fun τ => τ != σ && (partsT words τ).contains σ)

theorem mem_letShapesT {words : List (Width × Nat × Nat × Nat)} {xs : List Shape} {σ : Shape}
    (h : σ ∈ letShapesT words xs) : σ ∈ xs :=
  mem_of_mem_dedupShapes (List.mem_filter.1 h).1

/-- `appStep` over `partsT`. -/
@[noinline] def appStepT (words : List (Width × Nat × Nat × Nat)) (irrArg readsE lamA : Bool)
    (full : Exp → List Shape) (asN : List Shape) (e : Exp) (fs : List Shape) : List Shape :=
  dedupShapes (((dedupShapes (fs.filter (wantsT words e))).flatMap fun s =>
    appRes irrArg (fun σ => if readsE then chkWith full lamA σ else chkWith (fun _ => asN) false σ)
      s).flatMap (partsT words))

/-- `proj s i` of an array of elements of shape `e`: at field 0, the entry the certificate's array
lists name for `(s, e)`. -/
def projArrRes (arrs : List (CId × Shape × Nat)) (s : CId) (i : Nat) : Shape → List Shape
  | .arr e none => if i = 0 then ((arrListOf arrs s e).map Shape.data).toList else []
  | _ => []

theorem mem_projArrRes {cert : Cert} {s : CId} {i : Nat} {σ τ : Shape}
    (h : τ ∈ projArrRes cert.arrLists s i σ) :
    ∃ e d, σ = .arr e none ∧ i = 0 ∧ τ = .data d ∧ cert.sig.arrList s e = some d := by
  match σ, h with
  | .arr e none, h =>
    simp only [projArrRes] at h
    split at h
    · rename_i hi
      cases hl : arrListOf cert.arrLists s e with
      | none => simp [hl] at h
      | some d =>
        simp only [hl, Option.map_some, Option.toList_some, List.mem_singleton] at h
        exact ⟨e, d, rfl, hi, h, hl⟩
    · simp at h

/-- **Shape synthesis with words read as their tower entries**: `synth` over `partsT`. -/
def synthT (insts : List (CId × Levels × Shape)) (datas : List DataDecl) (lets : List Shape)
    (words : List (Width × Nat × Nat × Nat)) (str : Option Nat)
    (arrs : List (CId × Shape × Nat)) (ls : Levels) :
    List Shape → Term → Exp → List Shape
  | Γ, .var i, _ => ((Γ[i]?).toList).flatMap (partsT words)
  | _, .natLit n, e =>
    .nat :: (match e with
      | .full (.natLt b) => if n < b then [.natLt b] else []
      | _ => [])
  | _, .strLit _, _ => .any :: str.toList.map .data
  | _, .sort _, _ => [.irr]
  | _, .pi _ _ _, _ => [.irr]
  | _, .const c us, _ => (instsOf insts c (us.map (evalUniv ls))).flatMap (partsT words)
  | Γ, .app f a _ r, e =>
    let irr := r.irrAt ls
    let re := readsExp a
    let beta := isBetaLam f
    let asN := if irr || (re && !beta) then [] else synthT insts datas lets words str arrs ls Γ a .none
    appStepT words irr re (isLam a)
      (fun e => synthT insts datas lets words str arrs ls Γ a e) asN e
      (if beta then
        (if irr then [Shape.irr] else asN).flatMap fun σ =>
          synthT insts datas lets words str arrs ls Γ f (.dom σ e)
      else synthT insts datas lets words str arrs ls Γ f (fnExp e))
  | Γ, .lam b _ body, e =>
    match e with
    | .full (.fn σ τ) =>
      if b.propWhen.allowsBeta ls then
        if chkWith (fun e => synthT insts datas lets words str arrs ls (σ :: Γ) body e) (isLam body)
            τ then
          [.fn σ τ]
        else []
      else []
    | .dom σ rest =>
      if b.propWhen.allowsBeta ls then
        (synthT insts datas lets words str arrs ls (σ :: Γ) body rest).map fun τ => .fn σ τ
      else []
    | _ => []
  | Γ, .letE _ _ r _ v body, e =>
    if r.irrAt ls then synthT insts datas lets words str arrs ls (.irr :: Γ) body e
    else
      let direct := (letShapesT words (synthT insts datas lets words str arrs ls Γ v .none)).flatMap
        fun σ => synthT insts datas lets words str arrs ls (σ :: Γ) body e
      let fromLets := if isLam v then
          if hasLetLam v then
            lets.flatMap fun σ =>
              let bs := synthT insts datas lets words str arrs ls (σ :: Γ) body e
              if bs.isEmpty then []
              else if chkWith (fun e => synthT insts datas lets words str arrs ls Γ v e) true σ then bs
              else []
          else
            (letShapesT words (lets.filter fun σ =>
              chkWith (fun e => synthT insts datas lets words str arrs ls Γ v e) true σ)).flatMap
              fun σ => synthT insts datas lets words str arrs ls (σ :: Γ) body e
        else []
      dedupShapes (direct ++ fromLets)
  | Γ, .proj s i e', _ =>
    dedupShapes (((synthT insts datas lets words str arrs ls Γ e' .none).flatMap fun σ =>
      projRes datas s i σ ++ projArrRes arrs s i σ).flatMap (partsT words))

/-- A shape `synthT` gives is a derivation. -/
theorem synthT_sound (cert : Cert) (ls : Levels) : ∀ (t : Term) (Γ : List Shape) (e : Exp)
    (σ : Shape),
      σ ∈ synthT cert.insts cert.datas cert.lets cert.words cert.str cert.arrLists ls Γ t e →
      HasShape cert.sig ls Γ t σ := by
  intro t
  induction t with
  | var i =>
    intro Γ e σ h
    simp only [synthT] at h
    obtain ⟨s, hs, hp⟩ := List.mem_flatMap.1 h
    exact hasShape_partsT _ _ hp (.var (by simpa using hs))
  | sort u =>
    intro Γ e σ h
    simp [synthT] at h
    subst h
    exact .sort
  | const c us =>
    intro Γ e σ h
    simp only [synthT] at h
    obtain ⟨s, hs, hp⟩ := List.mem_flatMap.1 h
    exact hasShape_partsT _ _ hp (.const (mem_instsOf _ _ _ _ hs))
  | app f a m r ihf iha =>
    intro Γ e σ h
    simp only [synthT, appStepT] at h
    have h := mem_of_mem_dedupShapes h
    obtain ⟨τ₀, h, hp⟩ := List.mem_flatMap.1 h
    refine hasShape_partsT _ _ hp ?_
    obtain ⟨s, hs, hτ⟩ := List.mem_flatMap.1 h
    have hs := (List.mem_filter.1 (mem_of_mem_dedupShapes hs)).1
    have hf : HasShape cert.sig ls Γ f s := by
      split at hs
      · obtain ⟨σ₀, -, hs'⟩ := List.mem_flatMap.1 hs
        exact ihf _ _ _ hs'
      · exact ihf _ _ _ hs
    obtain ⟨σ', rfl, hc⟩ := mem_appRes hτ
    rcases hc with ⟨hr, rfl⟩ | ⟨hr, ha⟩
    · exact .appIrr hr hf
    · split at ha
      · exact .app hr hf (chkWith_sound _ (fun e σ h => iha _ _ _ h) _ isLam_eq _ ha)
      · rename_i hre
        have hreF : readsExp a = false := by cases h' : readsExp a <;> simp_all
        simp only [hr, hreF, Bool.false_and, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at ha
        exact .app hr hf (chkWith_sound _ (fun _ σ h => iha _ _ _ h) false
          (fun h => absurd h Bool.false_ne_true) _ ha)
  | lam b d body _ ihb =>
    intro Γ e σ h
    cases e with
    | none => simp [synthT] at h
    | after _ _ => simp [synthT] at h
    | dom σ' rest =>
      simp only [synthT] at h
      split at h
      · rename_i hb
        obtain ⟨τ', hbody, rfl⟩ := List.mem_map.1 h
        exact .lam hb (ihb _ _ _ hbody)
      · simp at h
    | full s =>
      cases s with
      | fn σ' τ' =>
        simp only [synthT] at h
        split at h
        · rename_i hb
          split at h
          · rename_i hbody
            simp only [List.mem_singleton] at h
            subst h
            exact .lam hb (chkWith_sound _ (fun e σ h => ihb _ _ _ h) _ isLam_eq _ hbody)
          · simp at h
        · simp at h
      | nat => simp [synthT] at h
      | data _ => simp [synthT] at h
      | enum _ => simp [synthT] at h
      | irr => simp [synthT] at h
      | inter _ _ => simp [synthT] at h
      | any => simp [synthT] at h
      | word _ => simp [synthT] at h
      | natLt _ => simp [synthT] at h
      | arr _ _ => simp [synthT] at h
  | pi b d c _ _ =>
    intro Γ e σ h
    simp [synthT] at h
    subst h
    exact .pi
  | letE nonDep lm r ty v body _ ihv ihb =>
    intro Γ e σ h
    simp only [synthT] at h
    split at h
    · rename_i hr
      exact .letIrr hr (ihb _ _ _ h)
    · rename_i hr
      have h := mem_of_mem_dedupShapes h
      rcases List.mem_append.1 h with hdir | hlet
      · obtain ⟨σ', hv, hb⟩ := List.mem_flatMap.1 hdir
        exact .letE (by simpa using hr) (ihv _ _ _ (mem_letShapesT hv)) (ihb _ _ _ hb)
      · split at hlet
        · rename_i hl
          split at hlet
          · obtain ⟨σ', -, hbr⟩ := List.mem_flatMap.1 hlet
            split at hbr
            · cases hbr
            · split at hbr
              · rename_i hchk
                exact .letE (by simpa using hr)
                  (chkWith_sound _ (fun e σ h => ihv _ _ _ h) true (fun _ => isLam_eq hl) _ hchk)
                  (ihb _ _ _ hbr)
              · cases hbr
          · obtain ⟨σ', hv, hb⟩ := List.mem_flatMap.1 hlet
            have hv := (List.mem_filter.1 (mem_letShapesT hv)).2
            exact .letE (by simpa using hr)
              (chkWith_sound _ (fun e σ h => ihv _ _ _ h) true (fun _ => isLam_eq hl) _ hv)
              (ihb _ _ _ hb)
        · cases hlet
  | proj s i e' ihe =>
    intro Γ e σ h
    simp only [synthT] at h
    have h := mem_of_mem_dedupShapes h
    obtain ⟨τ₀, h, hp⟩ := List.mem_flatMap.1 h
    refine hasShape_partsT _ _ hp ?_
    obtain ⟨σ', hs, hτ⟩ := List.mem_flatMap.1 h
    rcases List.mem_append.1 hτ with hτ | hτ
    · obtain ⟨d, D, c, fl, rfl, hD, hst, hind, hct, hi⟩ := mem_projRes hτ
      exact .proj (ihe _ _ _ hs) hD hst hind hct hi
    · obtain ⟨e'', d, rfl, rfl, rfl, hd⟩ := mem_projArrRes hτ
      exact .projArr (ihe _ _ _ hs) hd
  | natLit n =>
    intro Γ e σ h
    simp only [synthT, List.mem_cons] at h
    rcases h with h | h
    · subst h
      exact .natLit
    · split at h
      · rename_i b
        split at h
        · rename_i hlt
          simp only [List.mem_singleton] at h
          subst h
          exact .natLitLt hlt
        · simp at h
      · simp at h
  | strLit s =>
    intro Γ e σ h
    simp only [synthT, List.mem_cons, List.mem_map, Option.mem_toList] at h
    rcases h with rfl | ⟨d, hd, rfl⟩
    · cases hc : cert.str with
      | none => exact .strLit hc
      | some d => exact .toAny (.strData hc)
    · exact .strData hd

/-- The check of a term against a shape with `synthT`. -/
def chkT (cert : Cert) (ls : Levels) (Γ : List Shape) (t : Term) (σ : Shape) : Bool :=
  chkWith (fun e => synthT cert.insts cert.datas cert.lets cert.words cert.str cert.arrLists ls Γ t e)
    (isLam t) σ

theorem chkT_sound {cert : Cert} {ls : Levels} {Γ : List Shape} {t : Term} {σ : Shape}
    (h : chkT cert ls Γ t σ = true) : HasShape cert.sig ls Γ t σ :=
  chkWith_sound _ (fun _ _ h => synthT_sound cert ls _ _ _ _ h) _ isLam_eq _ h

/-! ## The checks that read a body, over `synthT` -/

/-- `rulesOk` over `synthT`. -/
def rulesOkT (cert : Cert) (ls : Levels) (rules : List Rule) (pre : List Shape) (τ : Shape) :
    Nat → List (List Shape) → Bool
  | _, [] => true
  | j, fl :: rest =>
    (match rules[j]? with
      | some rule =>
        match peelLams (pre.length + fl.length) rule.rhs with
        | some body =>
          decide (τ ∈ synthT cert.insts cert.datas cert.lets cert.words cert.str cert.arrLists ls
            (fl.reverse ++ pre.reverse) body (.full τ))
        | none => false
      | none => false) && rulesOkT cert ls rules pre τ (j + 1) rest

theorem rulesOkT_sound {cert : Cert} {ls : Levels} {rules : List Rule} {pre : List Shape}
    {τ : Shape} : ∀ (flds : List (List Shape)) (j0 : Nat),
    rulesOkT cert ls rules pre τ j0 flds = true →
    ∀ (i : Nat) (fl : List Shape), flds[i]? = some fl → ∃ (rule : Rule) (body : Term),
      rules[j0 + i]? = some rule ∧ peelLams (pre.length + fl.length) rule.rhs = some body ∧
      HasShape cert.sig ls (fl.reverse ++ pre.reverse) body τ
  | [], _, _, i, fl, hi => by simp at hi
  | fl0 :: rest, j0, h, i, fl, hi => by
    simp only [rulesOkT, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      cases hr : rules[j0]? with
      | none => simp [hr] at h1
      | some rule =>
        cases hp : peelLams (pre.length + fl0.length) rule.rhs with
        | none => simp [hr, hp] at h1
        | some body =>
          simp only [hr, hp, decide_eq_true_eq] at h1
          exact ⟨rule, body, rfl, hp, synthT_sound cert ls _ _ _ _ h1⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      obtain ⟨rule, body, hr, hp, hb⟩ := rulesOkT_sound rest (j0 + 1) h2 i fl hi
      have e : j0 + (i + 1) = j0 + 1 + i := by omega
      rw [e]
      exact ⟨rule, body, hr, hp, hb⟩

/-- `recrOkAt` over `synthT`. -/
def recrOkAtT (p : Program) (cert : Cert) (ls : Levels) (σ : Shape) (ind : CId)
    (np nmot nmin ni : Nat) (rules : List Rule) (ps ms : List Shape) (maj τ : Shape) : Bool :=
  match fldsOf p cert ind maj with
  | some (np', flds) =>
    decide (np' = np) && decide (nmot = 1) && decide (ni = 0) && decide (ps.length = np) &&
      decide (ms.length = nmin) && decide (σ = arrows ((ps ++ .irr :: ms) ++ [maj]) τ) &&
      rulesOkT cert ls rules (ps ++ .irr :: ms) τ 0 flds
  | none => false

/-- `recrOk` over `synthT`. -/
def recrOkT (p : Program) (cert : Cert) (ls : Levels) (σ : Shape) (ind : CId)
    (np nmot nmin ni : Nat) (rules : List Rule) : Bool :=
  recrOkAtT p cert ls σ ind np nmot nmin ni rules (argsUpTo np σ)
    (argsUpTo nmin (resAfter (np + 1) σ)) (argAt (np + 1 + nmin) σ) (resAfter (np + 2 + nmin) σ)

theorem recrOkAtT_sound {p : Program} {cert : Cert} {ls : Levels} {σ : Shape} {r : CId}
    {s kk : Bool} {lv np nmot nmin ni : Nat} {ind : CId} {rules : List Rule} {ty : Term}
    {ps ms : List Shape} {maj τ : Shape}
    (hdecl : p.decl? r = some (.recr s kk lv np nmot nmin ni ind rules ty))
    (hkind : (p.table.recKindOf r).map (·.atLevels ls) = some .ordinary)
    (h : recrOkAtT p cert ls σ ind np nmot nmin ni rules ps ms maj τ = true) :
    ∃ σs τ, HeadOk p cert.sig (.recr r) ls σs τ ∧ σ = arrows σs τ := by
  unfold recrOkAtT at h
  cases hf : fldsOf p cert ind maj with
  | none => simp [hf] at h
  | some pr =>
    obtain ⟨np', flds⟩ := pr
    simp only [hf, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨hnp', hnm⟩, hni⟩, hps⟩, hms⟩, hσ⟩, hrules⟩ := h
    have hsc := fldsOf_sound hf
    rw [hnp', ← hps] at hsc
    rw [hnm, hni, ← hps, ← hms] at hdecl
    refine ⟨_, _, .recr r ls ps maj ind flds ms τ s kk lv rules ty hdecl hkind hsc ?_, hσ⟩
    intro j fl hfl
    obtain ⟨rule, body, hr, hp, hb⟩ := rulesOkT_sound flds 0 hrules j fl hfl
    rw [Nat.zero_add] at hr
    exact ⟨rule, body, hr, hp, hb⟩

/-- `recrSubOkAt` over `synthT`. -/
def recrSubOkAtT (cert : Cert) (ls : Levels) (σ : Shape) (np nmot nmin ni : Nat)
    (rules : List Rule) (srcs : List FieldSrc) (pre idx : List Shape) (maj τ : Shape) : Bool :=
  decide (pre.length = np + nmot + nmin) && decide (idx.length = ni) &&
    decide (σ = arrows (pre ++ (idx ++ [maj])) τ) &&
    match rules[0]? with
    | some rule =>
      match peelLams (pre.length + srcs.length) rule.rhs with
      | some body => chkT cert ls ((srcs.map (srcShape idx)).reverse ++ pre.reverse) body τ
      | none => false
    | none => false

/-- `recrSubOk` over `synthT`. -/
def recrSubOkT (cert : Cert) (ls : Levels) (σ : Shape) (np nmot nmin ni : Nat)
    (rules : List Rule) (srcs : List FieldSrc) : Bool :=
  recrSubOkAtT cert ls σ np nmot nmin ni rules srcs (argsUpTo (np + nmot + nmin) σ)
    (argsUpTo ni (resAfter (np + nmot + nmin) σ)) (argAt (np + nmot + nmin + ni) σ)
    (resAfter (np + nmot + nmin + ni + 1) σ)

theorem recrSubOkAtT_sound {p : Program} {cert : Cert} {ls : Levels} {σ : Shape} {r : CId}
    {s kk : Bool} {lv np nmot nmin ni : Nat} {ind : CId} {rules : List Rule} {ty : Term}
    {w : PropWhen} {srcs : List FieldSrc} {pre idx : List Shape} {maj τ : Shape}
    (hdecl : p.decl? r = some (.recr s kk lv np nmot nmin ni ind rules ty))
    (hkind : (p.table.recKindOf r).map (·.atLevels ls) = some (.subsingleton w srcs))
    (h : recrSubOkAtT cert ls σ np nmot nmin ni rules srcs pre idx maj τ = true) :
    ∃ σs τ, HeadOk p cert.sig (.recr r) ls σs τ ∧ σ = arrows σs τ := by
  unfold recrSubOkAtT at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hpre, hidx⟩, hσ⟩, hrule⟩ := h
  cases hr : rules[0]? with
  | none => simp [hr] at hrule
  | some rule =>
    cases hp : peelLams (pre.length + srcs.length) rule.rhs with
    | none => simp [hr, hp] at hrule
    | some body =>
      simp only [hr, hp] at hrule
      rw [← hidx] at hdecl
      exact ⟨_, _, .recrSub r ls pre idx maj τ s kk lv np nmot nmin ind rules ty w srcs rule body
        hdecl hkind hpre hr hp (chkT_sound hrule), hσ⟩

end IxCC.SrcShape

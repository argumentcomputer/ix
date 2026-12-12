import IxCK.Kernel.Rules.Rel
import IxCK.Kernel.Rules.NatOffset
import IxCK.Kernel.Verify.Rename.Core7
import IxCK.Kernel.Verify.Rename.Native3
import IxCK.Kernel.Verify.Leaves

/-! # The rules tier commutes with renaming

The six relations of the rules tier (`Rules.Red`, `Rules.DefEq`, `Rules.Infer`,
`Rules.Certs`, `Rules.DefEqList`, `Rules.EtaProjCerts`) are preserved by a renaming
of the input keys, `Expr.mapKeys f`, between environments related as the renaming
walk relates them (`EnvRelG`). This is the derivation-level counterpart of the
run-level simulations (`IxCK/Kernel/Verify/Rename/Core*.lean`), and it reuses their
per-helper commutations.

**The hypotheses (`Renaming`).**
* The environments are related at the trivial link: every lookup at a good key is
  answered alike, renamed.
* Every key the source environment answers is good. A rescue rule reads a recursor
  that its subject does not mention, so its key's goodness cannot come from the
  subject.
* The scope allows every role.

**What each relation's renaming states.**
* A reduction or inference keeps goodness: a good subject has a good reduct or
  type.
* The other relations take their subjects' goodness as premises.

So `f` only ever meets good keys, on which it is injective. -/

namespace Ix.Cert.RulesRename

open Ix.Kernel Ix.Kernel.Rules

variable {md md' : Mode} {f : md.Id → md'.Id} {P : KeyScope md}

/-- **Environments related by a renaming, for the rules tier** (see the module
docstring). -/
structure Renaming (P : KeyScope md) (f : md.Id → md'.Id) (env : Env md) (env' : Env md') : Prop where
  rel : EnvRelG P f TrueLink env env'
  found : ∀ (k : Key md) (c : ConstantInfo md), env.find? k = some c → k.Good P
  roles : P.All

variable {env : Env md} {env' : Env md'}

namespace Renaming

theorem find (hR : Renaming P f env env') {k : Key md} {c : ConstantInfo md}
    (h : env.find? k = some c) : env'.find? (k.map f) = some (c.mapKeys f) := by
  rw [hR.rel.find k (hR.found k c h), h]
  rfl

theorem good (hR : Renaming P f env env') {k : Key md} {c : ConstantInfo md}
    (h : env.find? k = some c) : c.Good P :=
  hR.rel.good k c (hR.found k c h) h

end Renaming

/-! ## Helpers -/

theorem head_map {e : Expr md} {c : Key md} {us : List Level} (h : e.getAppFn = .const c us) :
    (e.mapKeys f).getAppFn = .const (c.map f) us := by
  rw [← Expr.mapKeys_getAppFn, h]
  rfl

theorem head_good {e : Expr md} {c : Key md} {us : List Level} (he : e.Good P)
    (h : e.getAppFn = .const c us) : c.Good P := by
  have hg := Expr.Good.getAppFn he
  rw [h] at hg
  exact hg

/-- A body opened at a good binder domain is good. -/
theorem good_inst_fvar {body ty : Expr md} {d : Nat} (hb : body.Good P) (ht : ty.Good P) :
    (body.instantiate1 (.fvar d ty)).Good P :=
  Expr.Good.instantiate1 (v := .fvar d ty) hb ht 0

theorem natBinOpNames_contains_map (k : Key md) :
    (natBinOpNames (md := md')).contains (k.map f) = (natBinOpNames (md := md)).contains k := by
  simp [natBinOpNames, natDivModNames]

theorem natBinOpNames_mem_map {k : Key md} (h : k ∈ (natBinOpNames (md := md))) :
    k.map f ∈ (natBinOpNames (md := md')) := by
  rw [← List.contains_iff_mem, natBinOpNames_contains_map, List.contains_iff_mem]
  exact h

/-! ## The `Nat` offset helpers, renamed -/

theorem natAddLit_mapKeys (b : Expr md) (k : Nat) :
    (natAddLit b k).mapKeys f = natAddLit (b.mapKeys f) k := by
  unfold natAddLit
  by_cases hk : k = 0
  · rw [ite_eq_left hk, ite_eq_left hk]
  · rw [ite_eq_right hk, ite_eq_right hk]
    rfl

theorem natAddLit_good {b : Expr md} (hadd : (natAddName : Key md).Good P) (hb : b.Good P)
    (k : Nat) : (natAddLit b k).Good P := by
  unfold natAddLit
  by_cases hk : k = 0
  · rw [ite_eq_left hk]
    exact hb
  · rw [ite_eq_right hk]
    exact ⟨⟨hadd, hb⟩, trivial⟩

theorem natAddTyOk_map (o : Option (ConstantInfo md)) :
    natAddTyOk (o.map (ConstantInfo.mapKeys f)) = natAddTyOk o := by
  rcases o with _ | ⟨_ | ⟨⟨n, lps, t⟩, v, h⟩ | _ | _ | _ | _ | _⟩ <;> try rfl
  simp only [Option.map_some, ConstantInfo.mapKeys, natAddTyOk, ConstantVal.mapKeys]
  rcases t with _ | _ | _ | _ | _ | _ |
    ⟨d₁, _ | _ | _ | _ | _ | _ | ⟨d₂, c, mb₂⟩ | _ | _ | _, mb₁⟩ | _ | _ | _ <;>
    simp

theorem natAddTyOk_ren (hR : Renaming P f env env') :
    natAddTyOk (env'.find? natAddName) = natAddTyOk (env.find? natAddName) := by
  have h : env'.find? natAddName = (env.find? natAddName).map (ConstantInfo.mapKeys f) :=
    hR.rel.find natAddName (hR.roles .natAdd)
  rw [h, natAddTyOk_map]

/-- `natOffsetOf` commutes with the renaming. -/
theorem natOffsetOf_mapKeys : ∀ e : Expr md,
    natOffsetOf (e.mapKeys f) = (natOffsetOf e).map (fun p => (p.1.mapKeys f, p.2)) := by
  refine natOffsetOf_rec (fun e ih => ?_)
  cases e with
  | lit l => cases l <;> rfl
  | app g x =>
    cases g with
    | const c us =>
      show natOffsetOf (.app (.const (c.map f) us) (x.mapKeys f)) = _
      rw [natOffsetOf_succ, natOffsetOf_succ]
      by_cases hc : c = natSuccName
      · subst hc
        rw [ite_eq_left (show (natSuccName : Key md).map f = natSuccName from rfl),
          ite_eq_left rfl, ih x (Or.inl ⟨us, rfl⟩)]
        cases natOffsetOf x with
        | none => rfl
        | some p => obtain ⟨b, k⟩ := p; rfl
      · have hc' : ¬ c.map f = natSuccName := fun h => hc (Key.map_eq_role_iff.mp h)
        rw [ite_eq_right hc', ite_eq_right hc]
        rfl
    | app g' y =>
      cases g' with
      | const c us =>
        cases x with
        | lit l =>
          cases l with
          | natVal m =>
            show natOffsetOf (.app (.app (.const (c.map f) us) (y.mapKeys f))
              (.lit (.natVal m))) = _
            rw [natOffsetOf_add, natOffsetOf_add]
            by_cases hc : c = natAddName
            · subst hc
              rw [ite_eq_left (show (natAddName : Key md).map f = natAddName from rfl),
                ite_eq_left rfl, ih y (Or.inr ⟨us, m, rfl⟩)]
              cases natOffsetOf y with
              | none => rfl
              | some p => obtain ⟨b, k⟩ := p; rfl
            · have hc' : ¬ c.map f = natAddName := fun h => hc (Key.map_eq_role_iff.mp h)
              rw [ite_eq_right hc', ite_eq_right hc]
              rfl
          | strVal _ => rfl
        | _ => rfl
      | _ => rfl
    | _ => rfl
  | _ => rfl

/-- `natOffsetAdd` is blind to the renaming. -/
theorem natOffsetAdd_mapKeys : ∀ e : Expr md, natOffsetAdd (e.mapKeys f) = natOffsetAdd e := by
  refine natOffsetOf_rec (fun e ih => ?_)
  cases e with
  | app g x =>
    cases g with
    | const c us =>
      show natOffsetAdd (.app (.const (c.map f) us) (x.mapKeys f)) = _
      rw [natOffsetAdd_succ, natOffsetAdd_succ]
      by_cases hc : c = natSuccName
      · subst hc
        rw [ite_eq_left (show (natSuccName : Key md).map f = natSuccName from rfl),
          ite_eq_left rfl, ih x (Or.inl ⟨us, rfl⟩)]
      · have hc' : ¬ c.map f = natSuccName := fun h => hc (Key.map_eq_role_iff.mp h)
        rw [ite_eq_right hc', ite_eq_right hc]
    | app g' y =>
      cases g' with
      | const c us =>
        cases x with
        | lit l =>
          cases l with
          | natVal m =>
            show natOffsetAdd (.app (.app (.const (c.map f) us) (y.mapKeys f))
              (.lit (.natVal m))) = _
            rw [natOffsetAdd_add, natOffsetAdd_add]
            by_cases hc : c = natAddName
            · subst hc
              rw [ite_eq_left (show (natAddName : Key md).map f = natAddName from rfl),
                ite_eq_left rfl]
            · have hc' : ¬ c.map f = natAddName := fun h => hc (Key.map_eq_role_iff.mp h)
              rw [ite_eq_right hc', ite_eq_right hc]
          | strVal _ => rfl
        | _ => rfl
      | _ => rfl
    | _ => rfl
  | _ => rfl

/-- An offset's base of a good term is good: a subterm, or the literal `0`. -/
theorem natOffsetOf_good : ∀ (e : Expr md) {b : Expr md} {k : Nat},
    natOffsetOf e = some (b, k) → e.Good P → b.Good P := by
  refine natOffsetOf_rec (fun e ih => ?_)
  intro b k h he
  rcases natOffsetOf_some h with ⟨rfl, rfl⟩ | ⟨us, x, rfl, hx⟩ | ⟨us, x, n, rfl, hx⟩
  · trivial
  · rcases natOffsetStep_eq hx with ⟨k', hx', rfl⟩ | ⟨-, rfl, rfl⟩
    · exact ih x (Or.inl ⟨us, rfl⟩) hx' he.2
    · exact he.2
  · rcases natOffsetStep_eq hx with ⟨k', hx', rfl⟩ | ⟨-, rfl, rfl⟩
    · exact ih x (Or.inr ⟨us, n, rfl⟩) hx' he.1.2
    · exact he.1.2

/-- The parameter comparands of a fired rule are good. -/
theorem comparands_good {rl : RecRule md} (hrl : rl.Good P) (lps : List LevelParam)
    (us : List Level) (cvjLps : List LevelParam) {args : List (Expr md)}
    (hargs : Expr.GoodList P args) (rP : Nat) :
    Expr.GoodList P (recFireComparands rl lps us cvjLps args rP).2 := by
  unfold recFireComparands
  cases hfire : rl.fire with
  | nested lvls pins =>
    have hp : Expr.GoodList P pins := by
      have := hrl.2.1
      rw [hfire] at this
      exact this
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨p, hp', rfl⟩ := hx
    exact Expr.Good.instSpine (hargs.take rP) (Expr.Good.instantiateLevelParams (hp p hp') _ _)
  | inert => exact hargs.take _
  | plain => exact hargs.take _

/-! ## A typed subject is good

The equality-reflection rule (`Red.eqProof`) types a proof term its subject does not
contain; its renaming needs that term's goodness: `infer_good` below (moved here,
ahead of the renaming), with the subject's leaves (`leaves_good`). -/

/-- A good term's leaves carry good types. -/
theorem leaves_good : ∀ {e : Expr md}, e.Good P → ∀ l ∈ e.fvarLeaves, l.2.Good P := by
  intro e
  induction e with
  | fvar idx ty ih =>
    intro he l hl
    simp only [Expr.fvarLeaves, List.mem_cons] at hl
    rcases hl with rfl | hl
    · exact he
    · exact ih he l hl
  | app f a ihf iha =>
    intro he l hl
    simp only [Expr.fvarLeaves, List.mem_append] at hl
    rcases hl with hl | hl
    · exact ihf he.1 l hl
    · exact iha he.2 l hl
  | lam ty b _ iht ihb | forallE ty b _ iht ihb =>
    intro he l hl
    simp only [Expr.fvarLeaves, List.mem_append] at hl
    rcases hl with hl | hl
    · exact iht he.1 l hl
    · exact ihb he.2 l hl
  | letE t v b _ iht ihv ihb =>
    intro he l hl
    simp only [Expr.fvarLeaves, List.mem_append] at hl
    rcases hl with (hl | hl) | hl
    · exact iht he.1 l hl
    · exact ihv he.2.1 l hl
    · exact ihb he.2.2 l hl
  | proj _ _ e ih =>
    intro he l hl
    simp only [Expr.fvarLeaves] at hl
    exact ih he.2 l hl
  | bvar | sort | const | lit => intro _ l hl; simp [Expr.fvarLeaves] at hl


/-- Instantiation keeps every key of the instantiated term. -/
theorem good_of_instantiate1 {v : Expr md} :
    ∀ (e : Expr md) (k : Nat), (e.instantiate1 v k).Good P → e.Good P := by
  intro e
  induction e with
  | bvar => intros; trivial
  | fvar i t _ => intro k h; simpa [Expr.instantiate1] using h
  | sort => intros; trivial
  | const n us => intro k h; simpa [Expr.instantiate1] using h
  | app a b iha ihb =>
    intro k h
    simp only [Expr.instantiate1, Expr.Good] at h
    exact ⟨iha k h.1, ihb k h.2⟩
  | lam t b m iht ihb =>
    intro k h
    simp only [Expr.instantiate1, Expr.Good] at h
    exact ⟨iht k h.1, ihb (k + 1) h.2⟩
  | forallE t b m iht ihb =>
    intro k h
    simp only [Expr.instantiate1, Expr.Good] at h
    exact ⟨iht k h.1, ihb (k + 1) h.2⟩
  | letE t v' b l iht ihv ihb =>
    intro k h
    simp only [Expr.instantiate1, Expr.Good] at h
    exact ⟨iht k h.1, ihv k h.2.1, ihb (k + 1) h.2.2⟩
  | lit l => intro k h; simpa [Expr.instantiate1] using h
  | proj s i e ih =>
    intro k h
    simp only [Expr.instantiate1, Expr.Good] at h
    exact ⟨h.1, ih k h.2⟩

/-- **A term typed at the full grade is good**, when every key the environment
answers is good, every role is allowed, and the term's free variables carry good
types. Full-grade typing checks every subterm: constants are found, projections
go through a stored table, and binder domains are typed. -/
theorem infer_good (found : ∀ (k : Key md) (c : ConstantInfo md), env.find? k = some c → k.Good P)
    (roles : P.All) :
    ∀ {g : Grade} {d : Nat} {e t : Expr md}, Infer env g d e t → g = .full →
      (∀ l ∈ e.fvarLeaves, l.2.Good P) → e.Good P
  | _, _, _, _, .sort, _, _ => trivial
  | _, _, _, _, .fvar (idx := idx) (ty := ty) _, _, hl => hl (idx, ty) (by simp [Expr.fvarLeaves])
  | _, _, _, _, .const hf _ _, _, _ => found _ _ hf
  | _, _, _, _, .natLit _, _, _ => trivial
  | _, _, _, _, .strLit _, _, _ => roles.str
  | _, _, _, _, .forallE hs _ hbs _ _, hg, hl => by
    have hty := infer_good found roles hs hg
      (fun l h => hl l (by simp only [Expr.fvarLeaves, List.mem_append]; exact Or.inl h))
    refine ⟨hty, good_of_instantiate1 _ 0 (infer_good found roles hbs hg fun l h => ?_)⟩
    rcases Expr.fvarLeaves_instantiate1 _ 0 h with h' | h'
    · exact hl l (by simp only [Expr.fvarLeaves, List.mem_append]; exact Or.inr h')
    · simp only [Expr.fvarLeaves, List.mem_cons] at h'
      rcases h' with rfl | h'
      · exact hty
      · exact hl l (by simp only [Expr.fvarLeaves, List.mem_append]; exact Or.inl h')
  | _, _, _, _, .lam hs _ hbt _ _ _ _, hg, hl => by
    have hty := infer_good found roles (hs hg) rfl
      (fun l h => hl l (by simp only [Expr.fvarLeaves, List.mem_append]; exact Or.inl h))
    refine ⟨hty, good_of_instantiate1 _ 0 (infer_good found roles hbt hg fun l h => ?_)⟩
    rcases Expr.fvarLeaves_instantiate1 _ 0 h with h' | h'
    · exact hl l (by simp only [Expr.fvarLeaves, List.mem_append]; exact Or.inr h')
    · simp only [Expr.fvarLeaves, List.mem_cons] at h'
      rcases h' with rfl | h'
      · exact hty
      · exact hl l (by simp only [Expr.fvarLeaves, List.mem_append]; exact Or.inl h')
  | _, _, _, _, .lamPW hs _ hbt _ _, hg, hl => by
    have hty := infer_good found roles (hs hg) rfl
      (fun l h => hl l (by simp only [Expr.fvarLeaves, List.mem_append]; exact Or.inl h))
    refine ⟨hty, good_of_instantiate1 _ 0 (infer_good found roles hbt hg fun l h => ?_)⟩
    rcases Expr.fvarLeaves_instantiate1 _ 0 h with h' | h'
    · exact hl l (by simp only [Expr.fvarLeaves, List.mem_append]; exact Or.inr h')
    · simp only [Expr.fvarLeaves, List.mem_cons] at h'
      rcases h' with rfl | h'
      · exact hty
      · exact hl l (by simp only [Expr.fvarLeaves, List.mem_append]; exact Or.inl h')
  | _, _, _, _, .app htf _ hta _, hg, hl =>
    ⟨infer_good found roles htf hg
      (fun l h => hl l (by simp only [Expr.fvarLeaves, List.mem_append]; exact Or.inl h)),
     infer_good found roles hta hg
      (fun l h => hl l (by simp only [Expr.fvarLeaves, List.mem_append]; exact Or.inr h))⟩
  | _, _, _, _, .appSkip _ _ _, hg, _ => nomatch hg
  | _, _, _, _, .proj htpe _ _ hent _ _ _, hg, hl => by
    refine ⟨?_, infer_good found roles htpe hg (fun l h => hl l (by simpa [Expr.fvarLeaves] using h))⟩
    unfold Env.findProj? at hent
    split at hent
    · rename_i tbl htbl
      simpa [projTableName, auxKey] using found _ _ htbl
    · exact nomatch hent


/-! ## The renaming -/

mutual

/-- **A reduction, renamed**: a good subject has a good reduct, and the renamed
subject reduces to the renamed reduct. -/
theorem red_rename (hR : Renaming P f env env') :
    ∀ {d : Nat} {e e' : Expr md}, Red env d e e' → e.Good P →
      e'.Good P ∧ Red env' d (e.mapKeys f) (e'.mapKeys f)
  | _, _, _, .refl, he => ⟨he, .refl⟩
  | _, _, _, .trans h₁ h₂, he => by
    obtain ⟨g₁, r₁⟩ := red_rename hR h₁ he
    obtain ⟨g₂, r₂⟩ := red_rename hR h₂ g₁
    exact ⟨g₂, .trans r₁ r₂⟩
  | _, _, _, .appFn h, he => by
    obtain ⟨g, r⟩ := red_rename hR h he.1
    exact ⟨⟨g, he.2⟩, .appFn r⟩
  | _, _, _, .projArg h, he => by
    obtain ⟨g, r⟩ := red_rename hR h he.2
    exact ⟨⟨he.1, g⟩, .projArg r⟩
  | _, _, _, .appArg h, he => by
    obtain ⟨g, r⟩ := red_rename hR h he.2
    exact ⟨⟨he.1, g⟩, .appArg r⟩
  | _, _, _, .betaGate hnev, he => by
    refine ⟨Expr.Good.instantiate1 he.1.2 he.2 0, ?_⟩
    rw [Expr.mapKeys_instantiate1]
    exact .betaGate hnev
  | _, _, _, .beta hta hd, he => by
    obtain ⟨gta, ita⟩ := infer_rename hR hta he.2
    refine ⟨Expr.Good.instantiate1 he.1.2 he.2 0, ?_⟩
    rw [Expr.mapKeys_instantiate1]
    exact .beta ita (defEq_rename hR hd gta he.1.1)
  | _, _, _, .delta hu, he =>
    ⟨unfoldDefinition_good hR.rel he hu,
      .delta (by rw [unfoldDefinition_ren hR.rel he, hu]; rfl)⟩
  | d, _, _, .deltaThm (n := n) (us := us) (cv := cv) (value := value)
      hf hlen hvf hvb hinf hde hinfT hred hz, _ => by
    have hci := hR.good hf
    simp only [ConstantInfo.Good] at hci
    have hvg : (value.instantiateLevelParams cv.levelParams us).Good P :=
      Expr.Good.instantiateLevelParams hci.2 _ _
    obtain ⟨gvt, ivt⟩ := infer_rename hR hinf hci.2
    obtain ⟨gs, its⟩ := infer_rename hR hinfT hci.1.2
    obtain ⟨-, rs⟩ := red_rename hR hred gs
    have dvt := defEq_rename hR hde gvt hci.1.2
    refine ⟨hvg, ?_⟩
    have key := Red.deltaThm (env := env') (d := d) (n := n.map f) (us := us)
      (cv := cv.mapKeys f) (value := value.mapKeys f)
      (by rw [hR.find hf]; rfl)
      (by rw [ConstantVal.mapKeys_levelParams]; exact hlen)
      (by rw [Expr.hasFvar_mapKeys]; exact hvf)
      (by rw [Expr.looseBVarsBounded_mapKeys]; exact hvb)
      ivt (by rw [ConstantVal.mapKeys_type]; exact dvt)
      (by rw [ConstantVal.mapKeys_type]; exact its)
      rs hz
    rw [ConstantVal.mapKeys_levelParams, ← Expr.mapKeys_instantiateLevelParams] at key
    exact key
  | _, _, _, .eqProof (b := b) (p := p) (T := T) hhead hfE hp hwp hbp hlp ha hda hb hdb hT
      hred hv, he => by
    have hpg : p.Good P :=
      infer_good hR.found hR.roles hp rfl (fun l hl => leaves_good he l (hlp l hl))
    obtain ⟨gS, iS⟩ := infer_rename hR hp hpg
    have hTg : T.Good P := gS.1.1.2
    have hbg : b.Good P := gS.2
    obtain ⟨gta, ita⟩ := infer_rename hR ha he
    obtain ⟨gtb, itb⟩ := infer_rename hR hb hbg
    obtain ⟨gsT, itT⟩ := infer_rename hR hT hTg
    obtain ⟨-, rs⟩ := red_rename hR hred gsT
    refine ⟨hbg, .eqProof (head_map hhead) (hR.find hfE) iS
      (by rw [Expr.wscopedB_mapKeys]; exact hwp)
      (by rw [Expr.looseBVarsBounded_mapKeys]; exact hbp) ?_
      ita (defEq_rename hR hda gta hTg) itb (defEq_rename hR hdb gtb hTg) itT rs hv⟩
    rw [Expr.fvarLeaves_mapKeys, Expr.fvarLeaves_mapKeys]
    intro l hl
    obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
    exact List.mem_map.mpr ⟨l', hlp l' hl', rfl⟩
  | _, _, _, .defEqClosed (a := a) hsp haf hab hbf hbb ha'f ha'b hb'f hb'b hia hra hib hrb hde, _ => by
    have ha'g : _ := infer_good hR.found hR.roles hia rfl (fun l hl => by
      rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar ha'f] at hl; cases hl)
    have hb'g : _ := infer_good hR.found hR.roles hib rfl (fun l hl => by
      rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar hb'f] at hl; cases hl)
    obtain ⟨-, ia⟩ := infer_rename hR hia ha'g
    obtain ⟨-, ra⟩ := red_rename hR hra ha'g
    obtain ⟨-, ib⟩ := infer_rename hR hib hb'g
    obtain ⟨hbg, rb⟩ := red_rename hR hrb hb'g
    have hsp' : isSortOrPi (a.mapKeys f) = false := by
      cases a <;> first | exact hsp | rfl
    exact ⟨hbg, .defEqClosed hsp'
      (by rw [Expr.hasFvar_mapKeys]; exact haf)
      (by rw [Expr.looseBVarsBounded_mapKeys]; exact hab)
      (by rw [Expr.hasFvar_mapKeys]; exact hbf)
      (by rw [Expr.looseBVarsBounded_mapKeys]; exact hbb)
      (by rw [Expr.hasFvar_mapKeys]; exact ha'f)
      (by rw [Expr.looseBVarsBounded_mapKeys]; exact ha'b)
      (by rw [Expr.hasFvar_mapKeys]; exact hb'f)
      (by rw [Expr.looseBVarsBounded_mapKeys]; exact hb'b)
      ia ra ib rb (defEq_rename hR hde ha'g hb'g)⟩
  | _, _, _, .natLit h, _ => by
    refine ⟨natLitToConstructor_good hR.roles.pre _, ?_⟩
    rw [natLitToConstructor_mapKeys]
    exact .natLit (by rw [natLitSupported_ren hR.rel]; exact h)
  | _, _, _, .natZeroLit h, _ => by
    refine ⟨trivial, ?_⟩
    rw [show (Expr.const natZeroName [] : Expr md) = natLitToConstructor 0 from rfl,
      natLitToConstructor_mapKeys]
    exact .natZeroLit (by rw [natLitSupported_ren hR.rel]; exact h)
  | _, _, _, .strLit h, _ => by
    refine ⟨strLitToConstructor_good hR.roles.pre hR.roles.str _, ?_⟩
    rw [strLitToConstructor_mapKeys]
    exact .strLit (by rw [strLitSupported_ren hR.rel hR.roles.str]; exact h)
  | _, _, _, .strLitFold h, _ => by
    refine ⟨hR.roles.str, ?_⟩
    rw [strLitToConstructor_mapKeys]
    exact .strLitFold (by rw [strLitSupported_ren hR.rel hR.roles.str]; exact h)
  | _, _, _, .natSucc hsup hw hn, he => by
    obtain ⟨-, rw'⟩ := red_rename hR hw he.2
    exact ⟨trivial, .natSucc (by rw [natLitSupported_ren hR.rel]; exact hsup) rw'
      (by rw [rawNatLit?_mapKeys]; exact hn)⟩
  | _, _, _, .natPred hst hw hn, he => by
    obtain ⟨hcg, ha⟩ := he
    obtain ⟨-, rw'⟩ := red_rename hR hw ha
    exact ⟨trivial, .natPred (by
      change natOpStored env' (Key.map f natPredName) = true
      rw [natOpStored_ren hR.rel hcg]; exact hst) rw'
      (by rw [rawNatLit?_mapKeys]; exact hn)⟩
  | _, _, _, .natOp (c := c) hc hst hwa hn₁ hwb hn₂ hr, he => by
    obtain ⟨⟨hcg, ha⟩, hb⟩ := he
    obtain ⟨-, rwa⟩ := red_rename hR hwa ha
    obtain ⟨-, rwb⟩ := red_rename hR hwb hb
    refine ⟨natOpResult_good hR.roles.pre c _ _ _ hr, ?_⟩
    exact .natOp (natBinOpNames_mem_map hc) (by rw [natOpStored_ren hR.rel hcg]; exact hst) rwa
      (by rw [rawNatLit?_mapKeys]; exact hn₁) rwb (by rw [rawNatLit?_mapKeys]; exact hn₂)
      (by rw [natOpResult_map, hr]; rfl)
  | _, _, _, .natAddSucc (us := us) (b := b) (k := k) hs ht, he => by
    refine ⟨⟨hR.roles .natSucc, natAddLit_good (hR.roles .natAdd) he.1.2 k⟩, ?_⟩
    show Red env' _ (.app (.app (.const natAddName us) (b.mapKeys f)) (.lit (.natVal (k + 1))))
      (.app (.const natSuccName []) ((natAddLit b k).mapKeys f))
    rw [natAddLit_mapKeys]
    exact .natAddSucc (by rw [natLitSupported_ren hR.rel]; exact hs)
      (by rw [natAddTyOk_ren hR]; exact ht)
  | _, _, _, .natAddZero hs ht hw hn, he => by
    obtain ⟨-, rw'⟩ := red_rename hR hw he.2
    exact ⟨he.1.2, .natAddZero (by rw [natLitSupported_ren hR.rel]; exact hs)
      (by rw [natAddTyOk_ren hR]; exact ht) rw' (by rw [rawNatLit?_mapKeys]; exact hn)⟩
  | _, _, _, .proj (sn := sn) (e := u) (entry := entry) (cvC := cvC) hent hhead hi hlen hus hfire
      hctor hcerts, he => by
    obtain ⟨hsn, hu⟩ := he
    have hargs := Expr.Good.getAppArgs hu
    refine ⟨Expr.GoodList.getD hargs _, ?_⟩
    have hcerts' := certs_rename hR hcerts
      (Expr.Good.instantiateLevelParams (hR.good hctor).2 _ _) hargs
    have key := Red.proj (env := env') (sn := sn.map f) (e := u.mapKeys f)
      (entry := entry.mapKeys f) (cvC := cvC.mapKeys f)
      (by rw [hR.rel.findProj? hsn, hent]; rfl) (head_map hhead) hi
      (by rw [Expr.getAppArgs_mapKeys, List.length_map]; exact hlen) hus
      hfire (hR.find hctor)
      (by simpa [Expr.getAppArgs_mapKeys] using hcerts')
    rw [Expr.getAppArgs_mapKeys, List.getD_map_bvar] at key
    exact key
  | _, _, _, .iota (e := e) (c := c) (us := us) (cv := cv) (mI := mI) (rP := rP) (rules := rules)
      (major := major) (cj := cj) (usj := usj) (cvj := cvj) (rl := rl) (residual := residual)
      hhead hrec hlen hus hmajor hmhead hctor hrule hmlen hfire hlv hparams hcertR hcertC hres
      hidx, he => by
    have hargs := Expr.Good.getAppArgs he
    have hcG := hR.good hrec
    obtain ⟨gmaj, rmaj⟩ := red_rename hR hmajor (Expr.GoodList.getD hargs mI)
    have hmargs := Expr.Good.getAppArgs gmaj
    have hcjG := hR.good hctor
    have hrlG : rl.Good P := hcG.2 rl (List.mem_of_find?_eq_some hrule)
    have hcj : cj.Good P := hR.found _ _ hctor
    have hcmp := comparands_good hrlG cv.levelParams us cvj.levelParams hargs rP
    refine ⟨Expr.Good.mkAppN (Expr.Good.instantiateLevelParams hrlG.2.2 _ _)
      (by simp only [Expr.goodList_append]; exact ⟨hargs.take _, hmargs.drop _⟩), ?_⟩
    have key := Red.iota (env := env') (d := _) (e := e.mapKeys f) (c := c.map f) (us := us)
      (cv := cv.mapKeys f) (mI := mI) (rP := rP) (rules := rules.map (RecRule.mapKeys f))
      (major := major.mapKeys f) (cj := cj.map f) (usj := usj) (cvj := cvj.mapKeys f)
      (rl := rl.mapKeys f) (residual := residual.mapKeys f)
      (head_map hhead) (hR.find hrec)
      (by rw [Expr.getAppArgs_mapKeys, List.length_map]; exact hlen) hus
      (by rw [Expr.getAppArgs_mapKeys, List.getD_map_bvar]; exact rmaj)
      (head_map hmhead) (hR.find hctor)
      (by rw [rules_find?_ren hR.rel.inj hcG.2 hcj, hrule]; rfl)
      (by rw [Expr.getAppArgs_mapKeys, List.length_map]; exact hmlen)
      (by simpa using hfire)
      (by simpa only [Expr.getAppArgs_mapKeys, ConstantVal.mapKeys_levelParams,
        recFireComparands_mapKeys] using hlv)
      (fun hc => by
        have := defEqList_rename hR (hparams (by simpa using hc)) (hmargs.take _) hcmp
        simpa only [Expr.getAppArgs_mapKeys, ConstantVal.mapKeys_levelParams,
          recFireComparands_mapKeys, RecRule.mapKeys_ctorParams, List.map_take] using this)
      (by
        have := certs_rename hR hcertR (Expr.Good.instantiateLevelParams hcG.1.2 _ _)
          (by simp only [Expr.goodList_append, Expr.goodList_cons, Expr.goodList_nil, and_true]
              exact ⟨hargs.take _, gmaj⟩)
        simpa [Expr.getAppArgs_mapKeys] using this)
      (by
        have := certs_rename hR hcertC (Expr.Good.instantiateLevelParams hcjG.2 _ _) hmargs
        simpa [Expr.getAppArgs_mapKeys] using this)
      (fun hne => by
        simp only [ConstantVal.mapKeys_type, ConstantVal.mapKeys_levelParams,
          ← Expr.mapKeys_instantiateLevelParams, Expr.getAppArgs_mapKeys, piResidual_mapKeys,
          hres hne, Option.map_some])
      (fun hne => by
        have hresG := piResidual_good (Expr.Good.instantiateLevelParams hcjG.2 _ _) hmargs
          (hres hne)
        have := defEqList_rename hR (hidx hne) ((Expr.Good.getAppArgs hresG).drop _)
          ((hargs.take _).drop _)
        rw [Expr.getAppArgs_mapKeys, Expr.getAppArgs_mapKeys, RecRule.mapKeys_ctorParams,
          ← List.map_take, ← List.map_drop, ← List.map_drop]
        exact this)
    simpa [Expr.getAppArgs_mapKeys] using key
  | _, _, _, .rescueK (major := major) (fab := fab) (tmaj := tmaj) (rl := rl) (cnP := cnP)
      (ust := ust) hrec hk hctor hres hind htm htmaj hthead hlv hnP hfab hws hb hlv' hcerts htf hdt
      hpi, he => by
    have hrlG : rl.Good P := (hR.good hrec).2 rl (List.mem_singleton_self rl)
    have hcvjG := hR.good hctor
    obtain ⟨gtm, itm⟩ := infer_rename hR htm he
    obtain ⟨gtmaj, rtmaj⟩ := red_rename hR htmaj gtm
    have htargs := Expr.Good.getAppArgs gtmaj
    have hfabG : fab.Good P := by
      rw [hfab]
      exact Expr.Good.mkAppN hrlG.1 (htargs.take _)
    obtain ⟨gtf, itf⟩ := infer_rename hR htf hfabG
    refine ⟨hfabG, ?_⟩
    have hcerts' := certs_rename hR hcerts (Expr.Good.instantiateLevelParams hcvjG.2 _ _)
      (htargs.take _)
    exact Red.rescueK (env := env') (hR.find hrec) hk (hR.find hctor)
      (by rw [ConstantVal.mapKeys_type, ← Expr.mapKeys_piResult, ← Expr.mapKeys_getAppFn, hres]; rfl)
      (hR.find hind) itm rtmaj (head_map hthead) hlv
      (by rw [Expr.getAppArgs_mapKeys, List.length_map]; exact hnP)
      (by rw [hfab, Expr.mapKeys_mkAppN, Expr.getAppArgs_mapKeys, List.map_take]; rfl)
      (by rw [Expr.wscopedB_mapKeys]; exact hws) (by rw [Expr.looseBVarsBounded_mapKeys]; exact hb)
      (by rw [fvarLeaves_all_contains_ren hR.rel.inj hfabG he]; exact hlv')
      (by simpa only [Expr.getAppArgs_mapKeys, List.map_take, ConstantVal.mapKeys_type,
            ConstantVal.mapKeys_levelParams, Expr.mapKeys_instantiateLevelParams] using hcerts')
      itf (defEq_rename hR hdt gtmaj gtf) (defEq_rename hR hpi hfabG he)
  | _, _, _, .rescueEta (major := major) (fab := fab) (tmaj := tmaj) (rl := rl) (T := T)
      (ust := ust) (caps := caps) hrec heta hctor hres hind htm htmaj hthead hlen hlv hnz hfab hws
      hb hlv' hcerts hproj hpi, he => by
    have hrlG : rl.Good P := (hR.good hrec).2 rl (List.mem_singleton_self rl)
    have hcvjG := hR.good hctor
    have hT : T.Good P := hR.found _ _ hind
    obtain ⟨gtm, itm⟩ := infer_rename hR htm he
    obtain ⟨gtmaj, rtmaj⟩ := red_rename hR htmaj gtm
    have htargs := Expr.Good.getAppArgs gtmaj
    have hfargs : Expr.GoodList P (etaFabArgsE env T ust tmaj.getAppArgs major caps.etaFields) := by
      unfold etaFabArgsE
      simp only [Expr.goodList_append]
      exact ⟨htargs, etaProjs_good hT htargs he _⟩
    have hfabG : fab.Good P := by
      rw [hfab]
      exact Expr.Good.mkAppN hrlG.1 hfargs
    refine ⟨hfabG, ?_⟩
    have hcerts' := certs_rename hR hcerts (Expr.Good.instantiateLevelParams hcvjG.2 _ _) hfargs
    have hargsE : (etaFabArgsE env T ust tmaj.getAppArgs major caps.etaFields).map (Expr.mapKeys f) =
        etaFabArgsE env' (T.map f) ust (tmaj.mapKeys f).getAppArgs (major.mapKeys f)
          (caps.mapKeys f).etaFields := by
      rw [Expr.getAppArgs_mapKeys, etaFabArgsE_ren hR.rel hT]
      rfl
    exact Red.rescueEta (env := env') (hR.find hrec) heta (hR.find hctor)
      (by rw [ConstantVal.mapKeys_type, ← Expr.mapKeys_piResult, ← Expr.mapKeys_getAppFn, hres]; rfl)
      (hR.find hind) itm rtmaj (head_map hthead)
      (by rw [Expr.getAppArgs_mapKeys, List.length_map]; exact hlen) hlv hnz
      (by rw [hfab, Expr.mapKeys_mkAppN, hargsE]; rfl)
      (by rw [Expr.wscopedB_mapKeys]; exact hws) (by rw [Expr.looseBVarsBounded_mapKeys]; exact hb)
      (by rw [fvarLeaves_all_contains_ren hR.rel.inj hfabG he]; exact hlv')
      (by
        rw [← hargsE]
        simpa only [ConstantVal.mapKeys_type, ConstantVal.mapKeys_levelParams,
          Expr.mapKeys_instantiateLevelParams] using hcerts')
      (fun hno => by
        have hno' : towerSlotsAll env T caps.etaFields = false := by
          rw [← towerSlotsAll_ren hR.rel hT]; exact hno
        have := etaProjCerts_rename hR (hproj hno') hT htargs he
        rw [Expr.getAppArgs_mapKeys]
        exact this)
      (defEq_rename hR hpi hfabG he)
  | _, _, _, .rescueAnd (major := major) (fab := fab) (tmaj := tmaj) (rl := rl) (ust := ust)
      hrec hctor hres hind htm htmaj hthead hlen hlv hslots hfab hws hb hlv' hcerts htf hdt hpi,
      he => by
    have hrlG : rl.Good P := (hR.good hrec).2 rl (List.mem_singleton_self rl)
    have hcvjG := hR.good hctor
    have hand : (andName : Key md).Good P := hR.roles _
    obtain ⟨gtm, itm⟩ := infer_rename hR htm he
    obtain ⟨gtmaj, rtmaj⟩ := red_rename hR htmaj gtm
    have htargs := Expr.Good.getAppArgs gtmaj
    have hfargs : Expr.GoodList P
        (tmaj.getAppArgs ++ [.proj andName 0 major, .proj andName 1 major]) := by
      simp only [Expr.goodList_append, Expr.goodList_cons, Expr.goodList_nil, and_true]
      exact ⟨htargs, ⟨hand, he⟩, ⟨hand, he⟩⟩
    have hfabG : fab.Good P := by
      rw [hfab]
      exact Expr.Good.mkAppN hrlG.1 hfargs
    obtain ⟨gtf, itf⟩ := infer_rename hR htf hfabG
    refine ⟨hfabG, ?_⟩
    have hcerts' := certs_rename hR hcerts (Expr.Good.instantiateLevelParams hcvjG.2 _ _) hfargs
    exact Red.rescueAnd (env := env') (hR.find hrec) (hR.find hctor)
      (by rw [ConstantVal.mapKeys_type, ← Expr.mapKeys_piResult, ← Expr.mapKeys_getAppFn, hres]; rfl)
      (hR.find hind) itm rtmaj (head_map hthead)
      (by rw [Expr.getAppArgs_mapKeys, List.length_map]; exact hlen) hlv
      (fun j hj => by
        obtain ⟨e, hfe, hct, hnP, hnF, hfire⟩ := hslots j hj
        have h := hR.rel.findProj? (T := andName) hand j
        simp only [Key.map_role] at h
        refine ⟨e.mapKeys f, by rw [h, hfe]; rfl, ?_, hnP, hnF, hfire⟩
        rw [RecRule.mapKeys_ctor, ← hct]
        rfl)
      (by rw [hfab, Expr.mapKeys_mkAppN, List.map_append, Expr.getAppArgs_mapKeys]; rfl)
      (by rw [Expr.wscopedB_mapKeys]; exact hws) (by rw [Expr.looseBVarsBounded_mapKeys]; exact hb)
      (by rw [fvarLeaves_all_contains_ren hR.rel.inj hfabG he]; exact hlv')
      (by rw [Expr.getAppArgs_mapKeys]; simp only [List.map_append, List.map_cons, List.map_nil,
            Expr.mapKeys_instantiateLevelParams] at hcerts'; exact hcerts')
      itf (defEq_rename hR hdt gtmaj gtf) (defEq_rename hR hpi hfabG he)

/-- **A conversion between good terms, renamed.** -/
theorem defEq_rename (hR : Renaming P f env env') :
    ∀ {d : Nat} {a b : Expr md}, DefEq env d a b → a.Good P → b.Good P →
      DefEq env' d (a.mapKeys f) (b.mapKeys f)
  | _, _, _, .refl, _, _ => .refl
  | _, _, _, .symm h, ha, hb => .symm (defEq_rename hR h hb ha)
  | _, _, _, .redL hr h, ha, hb => by
    obtain ⟨g, r⟩ := red_rename hR hr ha
    exact .redL r (defEq_rename hR h g hb)
  | _, _, _, .sort h, _, _ => .sort h
  | _, _, _, .fvar, _, _ => .fvar
  | _, _, _, .const h, _, _ => .const h
  | _, _, _, .natZero, _, _ => .natZero
  | _, _, _, .natSucc h, _, hb => .natSucc (defEq_rename hR h trivial hb.2)
  | _, _, _, .natOffset (ba := ba) (bb := bb) (k := k) hs ht ha hb' h, hga, hgb =>
    .natOffset (ba := ba.mapKeys f) (bb := bb.mapKeys f) (k := k)
      (by rw [natLitSupported_ren hR.rel]; exact hs)
      (fun h' => by
        rw [natAddTyOk_ren hR]
        exact ht (by simp only [natOffsetAdd_mapKeys] at h'; exact h'))
      (by rw [natOffsetOf_mapKeys, ha]; rfl) (by rw [natOffsetOf_mapKeys, hb']; rfl)
      (defEq_rename hR h (natOffsetOf_good _ ha hga) (natOffsetOf_good _ hb' hgb))
  | _, _, _, .forallE hty hbody hpw, ha, hb => by
    have h1 := defEq_rename hR hty ha.1 hb.1
    have h2 := defEq_rename hR hbody (good_inst_fvar ha.2 hb.1)
      (good_inst_fvar hb.2 hb.1)
    simp only [Expr.mapKeys_instantiate1, Expr.mapKeys] at h2
    exact .forallE h1 h2 hpw
  | _, _, _, .lam hty hbody hpw, ha, hb => by
    have h1 := defEq_rename hR hty ha.1 hb.1
    have h2 := defEq_rename hR hbody (good_inst_fvar ha.2 hb.1)
      (good_inst_fvar hb.2 hb.1)
    simp only [Expr.mapKeys_instantiate1, Expr.mapKeys] at h2
    exact .lam h1 h2 hpw
  | _, _, _, .app hf ha', ha, hb => .app (defEq_rename hR hf ha.1 hb.1) (defEq_rename hR ha' ha.2 hb.2)
  | _, _, _, .proj h, ha, hb => .proj (defEq_rename hR h ha.2 hb.2)
  | _, _, _, .eta htb hwtb hty hbody hpw, ha, hb => by
    obtain ⟨gtb, itb⟩ := infer_rename hR htb hb
    obtain ⟨gw, rw'⟩ := red_rename hR hwtb gtb
    have h1 := defEq_rename hR hty gw.1 ha.1
    have h2 := defEq_rename hR hbody (good_inst_fvar ha.2 ha.1) ⟨hb, ha.1⟩
    simp only [Expr.mapKeys_instantiate1, Expr.mapKeys] at h2
    exact .eta itb rw' h1 h2 hpw
  | _, _, _, .proofFast h₁ h₂, ha, hb =>
    .proofFast (by rw [isProofFast_ren hR.rel ha]; exact h₁) (by rw [isProofFast_ren hR.rel hb]; exact h₂)
  | _, _, _, .proofIrrel hta htta hu hu0 htb httb hv hv0, ha, hb => by
    obtain ⟨g1, i1⟩ := infer_rename hR hta ha
    obtain ⟨g2, i2⟩ := infer_rename hR htta g1
    obtain ⟨-, r1⟩ := red_rename hR hu g2
    obtain ⟨g3, i3⟩ := infer_rename hR htb hb
    obtain ⟨g4, i4⟩ := infer_rename hR httb g3
    obtain ⟨-, r2⟩ := red_rename hR hv g4
    exact .proofIrrel i1 i2 r1 hu0 i3 i4 r2 hv0
  | _, _, _, .unitLike hta hwta hua htb hwtb hub, ha, hb => by
    obtain ⟨g1, i1⟩ := infer_rename hR hta ha
    obtain ⟨g2, r1⟩ := red_rename hR hwta g1
    obtain ⟨g3, i3⟩ := infer_rename hR htb hb
    obtain ⟨g4, r2⟩ := red_rename hR hwtb g3
    exact .unitLike i1 r1 (by rw [isUnitLikeTy_ren hR.rel g2]; exact hua) i3 r2
      (by rw [isUnitLikeTy_ren hR.rel g4]; exact hub)
  | _, _, _, .structEta (T := T) (caps := caps) htb hwtb hhead hctor hlen hthead hind heta hetaCtor
      hresT hresc htlen hlv hlps hslots hus hcerts hproj hparams hfields, ha, hb => by
    obtain ⟨gtb, itb⟩ := infer_rename hR htb hb
    obtain ⟨gw, rw'⟩ := red_rename hR hwtb gtb
    have hT : T.Good P := hR.found _ _ hind
    have hwargs := Expr.Good.getAppArgs gw
    have haargs := Expr.Good.getAppArgs ha
    have hcerts' := certs_rename hR hcerts
      (Expr.Good.instantiateLevelParams (hR.good hind).1.2 _ _) hwargs
    have hparams' := defEqList_rename hR hparams (haargs.take _) hwargs
    have hfields' := defEqList_rename hR hfields (haargs.drop _) (etaProjs_good hT hwargs hb _)
    refine .structEta itb rw' (head_map hhead) (hR.find hctor)
      (by rw [Expr.getAppArgs_mapKeys, List.length_map]; exact hlen) (head_map hthead)
      (hR.find hind) heta (by show caps.etaCtor.map (Key.map f) = _; rw [hetaCtor]; rfl)
      (by rw [reservedBasisNames_contains_map]; exact hresT)
      (by rw [reservedBasisNames_contains_map]; exact hresc)
      (by rw [Expr.getAppArgs_mapKeys, List.length_map]; exact htlen) hlv hlps
      (by rw [towerSlotsAll_ren hR.rel hT, recSlotsAll_ren hR.rel hT]; exact hslots) hus
      (by simpa [Expr.getAppArgs_mapKeys] using hcerts')
      (fun hno => by
        have hno' : towerSlotsAll env T caps.etaFields = false := by
          rw [← towerSlotsAll_ren hR.rel hT]; exact hno
        have := etaProjCerts_rename hR (hproj hno') hT hwargs hb
        rw [Expr.getAppArgs_mapKeys]
        exact this)
      (by rw [Expr.getAppArgs_mapKeys, Expr.getAppArgs_mapKeys, ← List.map_take]; exact hparams')
      (by
        rw [Expr.getAppArgs_mapKeys, Expr.getAppArgs_mapKeys, ← List.map_drop,
          etaProjs_ren hR.rel hT]
        exact hfields')
  | _, _, _, .structUnit (T := T) hta hwta hthead hind hunit hresT htlen hlv htb hwtb hd hcerts,
      ha, hb => by
    obtain ⟨g1, i1⟩ := infer_rename hR hta ha
    obtain ⟨g2, r1⟩ := red_rename hR hwta g1
    obtain ⟨g3, i3⟩ := infer_rename hR htb hb
    obtain ⟨g4, r2⟩ := red_rename hR hwtb g3
    have hcerts' := certs_rename hR hcerts
      (Expr.Good.instantiateLevelParams (hR.good hind).1.2 _ _) (Expr.Good.getAppArgs g2)
    exact .structUnit i1 r1 (head_map hthead) (hR.find hind) hunit
      (by rw [reservedBasisNames_contains_map]; exact hresT)
      (by rw [Expr.getAppArgs_mapKeys, List.length_map]; exact htlen) hlv i3 r2
      (defEq_rename hR hd g2 g4) (by simpa [Expr.getAppArgs_mapKeys] using hcerts')
  | _, _, _, .proofIrrelTy hta htta hu hu0 htb hd, ha, hb => by
    obtain ⟨g1, i1⟩ := infer_rename hR hta ha
    obtain ⟨g2, i2⟩ := infer_rename hR htta g1
    obtain ⟨-, r1⟩ := red_rename hR hu g2
    obtain ⟨g3, i3⟩ := infer_rename hR htb hb
    exact .proofIrrelTy i1 i2 r1 hu0 i3 (defEq_rename hR hd g1 g3)
  | _, _, _, .unitLikeTy hta hwta hthead hind hunit htlen hcerts hkind htb hd, ha, hb => by
    obtain ⟨g1, i1⟩ := infer_rename hR hta ha
    obtain ⟨g2, r1⟩ := red_rename hR hwta g1
    obtain ⟨g3, i3⟩ := infer_rename hR htb hb
    have hcerts' := certs_rename hR hcerts
      (Expr.Good.instantiateLevelParams (hR.good hind).1.2 _ _) (Expr.Good.getAppArgs g2)
    exact .unitLikeTy i1 r1 (head_map hthead) (hR.find hind) hunit
      (by rw [Expr.getAppArgs_mapKeys, List.length_map]; exact htlen)
      (by simpa [Expr.getAppArgs_mapKeys] using hcerts')
      (hkind.imp (fun h => by rw [reservedBasisNames_contains_map]; exact h)
        (fun h => by rw [isUnitLikeTy_ren hR.rel g2]; exact h))
      i3 (defEq_rename hR hd g1 g3)
  | _, _, _, .structEtaTy (b := b) (cnF := cnF) (T := T) (caps := caps) hhead hctor hlen hind
      heta hetaCtor hpos htow hta hwta hcerts htb hd hfields, hgb, hga => by
    obtain ⟨gta, ita⟩ := infer_rename hR hta hga
    obtain ⟨-, rw'⟩ := red_rename hR hwta gta
    obtain ⟨gtb, itb⟩ := infer_rename hR htb hgb
    have hT : T.Good P := hR.found _ _ hind
    have haargs := Expr.Good.getAppArgs hga
    have hcerts' := certs_rename hR hcerts
      (Expr.Good.instantiateLevelParams (hR.good hind).1.2 _ _) (haargs.take _)
    have hprojs : Expr.GoodList P ((List.range cnF).map fun i => Expr.proj T i b) := by
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨_, _, rfl⟩ := hx
      exact ⟨hT, hgb⟩
    have hfields' := defEqList_rename hR hfields hprojs (haargs.drop _)
    rw [List.map_map, List.map_drop, ← Expr.getAppArgs_mapKeys] at hfields'
    rw [Expr.mapKeys_mkAppN, List.map_take, ← Expr.getAppArgs_mapKeys] at rw'
    exact .structEtaTy (head_map hhead) (hR.find hctor)
      (by rw [Expr.getAppArgs_mapKeys, List.length_map]; exact hlen) (hR.find hind) heta
      (by show caps.etaCtor.map (Key.map f) = _; rw [hetaCtor]; rfl) hpos
      (by rw [towerSlotsAll_ren hR.rel hT]; exact htow) ita rw'
      (by simpa only [Expr.getAppArgs_mapKeys, List.map_take, ConstantVal.mapKeys_type,
            ConstantVal.mapKeys_levelParams, Expr.mapKeys_instantiateLevelParams] using hcerts')
      itb (defEq_rename hR hd gtb gta) hfields'
  | _, _, _, .eqProof (a := a) (b := b) (p := p) (T := T) hfE haf hab hbf hbb hpf hpb hp ha hda hb
      hdb hT hred hv, _, _ => by
    have hpg : p.Good P := infer_good hR.found hR.roles hp rfl (fun l hl => by
      rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar hpf] at hl; cases hl)
    obtain ⟨gS, iS⟩ := infer_rename hR hp hpg
    have hTg : T.Good P := gS.1.1.2
    have hag : a.Good P := gS.1.2
    have hbg : b.Good P := gS.2
    obtain ⟨gta, ita⟩ := infer_rename hR ha hag
    obtain ⟨gtb, itb⟩ := infer_rename hR hb hbg
    obtain ⟨gsT, itT⟩ := infer_rename hR hT hTg
    obtain ⟨-, rs⟩ := red_rename hR hred gsT
    exact .eqProof (hR.find hfE)
      (by rw [Expr.hasFvar_mapKeys]; exact haf)
      (by rw [Expr.looseBVarsBounded_mapKeys]; exact hab)
      (by rw [Expr.hasFvar_mapKeys]; exact hbf)
      (by rw [Expr.looseBVarsBounded_mapKeys]; exact hbb)
      (by rw [Expr.hasFvar_mapKeys]; exact hpf)
      (by rw [Expr.looseBVarsBounded_mapKeys]; exact hpb)
      iS ita (defEq_rename hR hda gta hTg) itb (defEq_rename hR hdb gtb hTg) itT rs hv
  | _, _, _, .instClosed (ks := ks) (us := us) hlen haLv hbLv haf hab hbf hbb hde, ha, hb => by
    have hgoodInst : ∀ e : Expr md, (e.instantiateLevelParams ks us).Good P → e.Good P := by
      intro e hge
      induction e with
      | bvar | sort | lit => trivial
      | fvar _ ty ih => exact ih hge
      | const => exact hge
      | app f' a' ihf iha => exact ⟨ihf hge.1, iha hge.2⟩
      | lam t b _ iht ihb => exact ⟨iht hge.1, ihb hge.2⟩
      | forallE t b _ iht ihb => exact ⟨iht hge.1, ihb hge.2⟩
      | letE t v b _ iht ihv ihb => exact ⟨iht hge.1, ihv hge.2.1, ihb hge.2.2⟩
      | proj _ _ e' ih => exact ⟨hge.1, ih hge.2⟩
    have halp : ∀ e : Expr md, (e.mapKeys f).allLevelParamsDefined ks = e.allLevelParamsDefined ks := by
      intro e
      induction e with
      | bvar | sort | const | lit => rfl
      | fvar _ ty ih => exact ih
      | app f' a' ihf iha => simp [Expr.mapKeys, Expr.allLevelParamsDefined, ihf, iha]
      | lam t b _ iht ihb => simp [Expr.mapKeys, Expr.allLevelParamsDefined, iht, ihb]
      | forallE t b _ iht ihb => simp [Expr.mapKeys, Expr.allLevelParamsDefined, iht, ihb]
      | letE t v b _ iht ihv ihb => simp [Expr.mapKeys, Expr.allLevelParamsDefined, iht, ihv, ihb]
      | proj _ _ e' ih => exact ih
    rw [Expr.mapKeys_instantiateLevelParams, Expr.mapKeys_instantiateLevelParams]
    exact .instClosed hlen
      (by rw [halp]; exact haLv) (by rw [halp]; exact hbLv)
      (by rw [Expr.hasFvar_mapKeys]; exact haf)
      (by rw [Expr.looseBVarsBounded_mapKeys]; exact hab)
      (by rw [Expr.hasFvar_mapKeys]; exact hbf)
      (by rw [Expr.looseBVarsBounded_mapKeys]; exact hbb)
      (defEq_rename hR hde (hgoodInst _ ha) (hgoodInst _ hb))
  | _, _, _, .transClosed (b' := b') hbf hbb hb'f hb'b hib hpb hab hbc, ha, hc => by
    have hb'g : b'.Good P := infer_good hR.found hR.roles hib rfl (fun l hl => by
      rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar hb'f] at hl; cases hl)
    obtain ⟨_, ib⟩ := infer_rename hR hib hb'g
    obtain ⟨hbg, pb⟩ := piRed_rename hR hpb hb'g
    exact .transClosed
      (by rw [Expr.hasFvar_mapKeys]; exact hbf)
      (by rw [Expr.looseBVarsBounded_mapKeys]; exact hbb)
      (by rw [Expr.hasFvar_mapKeys]; exact hb'f)
      (by rw [Expr.looseBVarsBounded_mapKeys]; exact hb'b)
      ib pb (defEq_rename hR hab ha hbg) (defEq_rename hR hbc hbg hc)

/-- **An inference, renamed**: a good subject has a good type, and the renamed
subject infers the renamed type. -/
theorem infer_rename (hR : Renaming P f env env') :
    ∀ {g : Grade} {d : Nat} {e t : Expr md}, Infer env g d e t → e.Good P →
      t.Good P ∧ Infer env' g d (e.mapKeys f) (t.mapKeys f)
  | _, _, _, _, .sort, _ => ⟨trivial, .sort⟩
  | _, _, _, _, .fvar h, he => ⟨he, .fvar h⟩
  | g, d, _, _, .const hf htower hus, _ => by
    refine ⟨Expr.Good.instantiateLevelParams (hR.good hf).toConstantVal.2 _ _, ?_⟩
    have key := Infer.const (env := env') (g := g) (d := d) (hR.find hf)
      (by rw [ConstantInfo.isTowerEntry_mapKeys]; exact htower)
      (by rw [ConstantInfo.mapKeys_toConstantVal, ConstantVal.mapKeys_levelParams]; exact hus)
    rw [ConstantInfo.mapKeys_toConstantVal, ConstantVal.mapKeys_type,
      ConstantVal.mapKeys_levelParams, ← Expr.mapKeys_instantiateLevelParams] at key
    exact key
  | _, _, _, _, .natLit h, _ =>
    ⟨hR.roles _, .natLit (by rw [natLitSupported_ren hR.rel]; exact h)⟩
  | _, _, _, _, .strLit h, _ =>
    ⟨hR.roles _, .strLit (by rw [strLitSupported_ren hR.rel hR.roles.str]; exact h)⟩
  | _, _, _, _, .forallE hs hu hbs hv hz, he => by
    obtain ⟨gs, is⟩ := infer_rename hR hs he.1
    obtain ⟨-, ru⟩ := red_rename hR hu gs
    obtain ⟨gbs, ibs⟩ := infer_rename hR hbs (good_inst_fvar he.2 he.1)
    obtain ⟨-, rv⟩ := red_rename hR hv gbs
    simp only [Expr.mapKeys_instantiate1, Expr.mapKeys] at ibs
    exact ⟨trivial, .forallE is ru ibs rv hz⟩
  | _, _, _, _, .lam (body := body) hs hu hbt hchain hbtt hv hz, he => by
    obtain ⟨gbt, ibt⟩ := infer_rename hR hbt (good_inst_fvar he.2 he.1)
    simp only [Expr.mapKeys_instantiate1, Expr.mapKeys] at ibt
    refine ⟨⟨he.1, Expr.Good.abstract1 gbt _ _⟩, ?_⟩
    have hn : ∀ h : (body.mapKeys f).lamPw = none, body.lamPw = none := fun h => by
      rwa [Expr.lamPw_mapKeys] at h
    have key := Infer.lam (env := env')
      (fun hg => (infer_rename hR (hs hg) he.1).2)
      (fun hg => (red_rename hR (hu hg) (infer_rename hR (hs hg) he.1).1).2)
      ibt
      (fun pwI h => hchain pwI (by rwa [Expr.lamPw_mapKeys] at h))
      (fun h => (infer_rename hR (hbtt (hn h)) gbt).2)
      (fun h => (red_rename hR (hv (hn h)) (infer_rename hR (hbtt (hn h)) gbt).1).2)
      (fun h => hz (hn h))
    simpa using key
  | _, _, _, _, .lamPW hs hu hbt hnone htspw, he => by
    obtain ⟨gbt, ibt⟩ := infer_rename hR hbt (good_inst_fvar he.2 he.1)
    simp only [Expr.mapKeys_instantiate1, Expr.mapKeys] at ibt
    refine ⟨⟨he.1, Expr.Good.abstract1 gbt _ _⟩, ?_⟩
    have key := Infer.lamPW (env := env')
      (fun hg => (infer_rename hR (hs hg) he.1).2)
      (fun hg => (red_rename hR (hu hg) (infer_rename hR (hs hg) he.1).1).2)
      ibt
      (by rw [Expr.lamPw_mapKeys]; exact hnone)
      (by rw [typeSortPW_ren hR.rel gbt]; exact htspw)
    simpa using key
  | _, _, _, _, .app htf hw hta hd, he => by
    obtain ⟨gtf, itf⟩ := infer_rename hR htf he.1
    obtain ⟨gw, rw'⟩ := red_rename hR hw gtf
    obtain ⟨gta, ita⟩ := infer_rename hR hta he.2
    refine ⟨Expr.Good.instantiate1 gw.2 he.2 0, ?_⟩
    rw [Expr.mapKeys_instantiate1]
    exact .app itf rw' ita (defEq_rename hR hd gta gw.1)
  | _, _, _, _, .appSkip htf hw hnev, he => by
    obtain ⟨gtf, itf⟩ := infer_rename hR htf he.1
    obtain ⟨gw, rw'⟩ := red_rename hR hw gtf
    refine ⟨Expr.Good.instantiate1 gw.2 he.2 0, ?_⟩
    rw [Expr.mapKeys_instantiate1]
    exact .appSkip itf rw' hnev
  | _, _, _, _, .proj htpe hte hhead hent hlen hus hprop, he => by
    obtain ⟨hsn, hpe⟩ := he
    obtain ⟨gt, it⟩ := infer_rename hR htpe hpe
    obtain ⟨gte, rte⟩ := red_rename hR hte gt
    refine ⟨ProjEntry.typeAt_good (hR.rel.findProj?_good hsn hent) _
      (Expr.Good.getAppArgs gte) hpe, ?_⟩
    have key := Infer.proj (env := env') it rte (head_map hhead)
      (by rw [hR.rel.findProj? hsn, hent]; rfl)
      (by rw [Expr.getAppArgs_mapKeys, List.length_map]; exact hlen) hus (by exact hprop)
    simpa [Expr.getAppArgs_mapKeys] using key

/-- **A telescope certificate, renamed.** -/
theorem certs_rename (hR : Renaming P f env env') :
    ∀ {d : Nat} {lic : Bool} {ty : Expr md} {args : List (Expr md)},
      Certs env d lic ty args → ty.Good P → Expr.GoodList P args →
        Certs env' d lic (ty.mapKeys f) (args.map (Expr.mapKeys f))
  | _, _, _, _, .nil, _, _ => .nil
  | _, _, _, _, .skip hlic hnev hrest, hty, hargs => by
    simp only [Expr.goodList_cons] at hargs
    have h := certs_rename hR hrest (Expr.Good.instantiate1 hty.2 hargs.1 0) hargs.2
    rw [Expr.mapKeys_instantiate1] at h
    exact .skip hlic hnev h
  | _, _, _, _, .cert hta hd hrest, hty, hargs => by
    simp only [Expr.goodList_cons] at hargs
    obtain ⟨gta, ita⟩ := infer_rename hR hta hargs.1
    have h := certs_rename hR hrest (Expr.Good.instantiate1 hty.2 hargs.1 0) hargs.2
    rw [Expr.mapKeys_instantiate1] at h
    exact .cert ita (defEq_rename hR hd gta hty.1) h

/-- **A pairwise conversion, renamed.** -/
theorem defEqList_rename (hR : Renaming P f env env') :
    ∀ {d : Nat} {as bs : List (Expr md)}, DefEqList env d as bs → Expr.GoodList P as →
      Expr.GoodList P bs → DefEqList env' d (as.map (Expr.mapKeys f)) (bs.map (Expr.mapKeys f))
  | _, _, _, .nil, _, _ => .nil
  | _, _, _, .cons h hs, ha, hb => by
    simp only [Expr.goodList_cons] at ha hb
    exact .cons (defEq_rename hR h ha.1 hb.1) (defEqList_rename hR hs ha.2 hb.2)

/-- **The per-field certificates of a projection-function family, renamed.** -/
theorem etaProjCerts_rename (hR : Renaming P f env env') :
    ∀ {d : Nat} {T : Key md} {us' : List Level} {targs : List (Expr md)} {b : Expr md}
      {lpsT : List LevelParam} {idxs : List Nat},
      EtaProjCerts env d T us' targs b lpsT idxs → T.Good P → Expr.GoodList P targs → b.Good P →
        EtaProjCerts env' d (T.map f) us' (targs.map (Expr.mapKeys f)) (b.mapKeys f) lpsT idxs
  | _, _, _, _, _, _, _, .nil, _, _, _ => .nil
  | _, _, _, _, _, _, _, .cons hf hlps hstrip hcerts hrest, hT, ht, hb => by
    have hcerts' := certs_rename hR hcerts (Expr.Good.instantiateLevelParams (hR.good hf).1.2 _ _)
      (by simp only [Expr.goodList_append, Expr.goodList_cons, Expr.goodList_nil, and_true]
          exact ⟨ht, hb⟩)
    refine .cons (by rw [← projFnName_map]; exact hR.find hf) hlps (by simpa using hstrip)
      (by simpa using hcerts') (etaProjCerts_rename hR hrest hT ht hb)

/-- **`PiRed`, renamed.** -/
theorem piRed_rename (hR : Renaming P f env env') :
    ∀ {d : Nat} {e e' : Expr md}, PiRed env d e e' → e.Good P →
      e'.Good P ∧ PiRed env' d (e.mapKeys f) (e'.mapKeys f)
  | _, _, _, .ofRed hr, he =>
    let ⟨h1, h2⟩ := red_rename hR hr he
    ⟨h1, .ofRed h2⟩
  | _, _, _, .app hf ha, he =>
    let ⟨hf1, hf2⟩ := piRed_rename hR hf he.1
    let ⟨ha1, ha2⟩ := piRed_rename hR ha he.2
    ⟨⟨hf1, ha1⟩, .app hf2 ha2⟩
  | _, _, _, .forallE (A := A) (A' := A') (B := B) (B' := B') hws hA hB, he => by
    obtain ⟨hga', hA'⟩ := piRed_rename hR hA he.1
    obtain ⟨hgbopen', hB'⟩ := piRed_rename hR hB (good_inst_fvar he.2 he.1)
    simp only [Expr.mapKeys_instantiate1, Expr.mapKeys] at hB'
    refine ⟨⟨hga', good_of_instantiate1 B' 0 hgbopen'⟩,
      .forallE (by rw [Expr.wscopedB_mapKeys]; exact hws) hA' hB'⟩
  | _, _, _, .lam (A := A) (A' := A') (B := B) (B' := B') hws hA hB, he => by
    obtain ⟨hga', hA'⟩ := piRed_rename hR hA he.1
    obtain ⟨hgbopen', hB'⟩ := piRed_rename hR hB (good_inst_fvar he.2 he.1)
    simp only [Expr.mapKeys_instantiate1, Expr.mapKeys] at hB'
    refine ⟨⟨hga', good_of_instantiate1 B' 0 hgbopen'⟩,
      .lam (by rw [Expr.wscopedB_mapKeys]; exact hws) hA' hB'⟩

end

end Ix.Cert.RulesRename

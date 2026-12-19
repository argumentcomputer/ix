module

public import IxCK.Kernel.Model.PartitionCoherence
public import IxCK.Kernel.Binding.Spec
import all IxCK.Kernel.Verify.CoreFast
import all IxCK.Kernel.Verify.CoreFinal

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxHeartbeats 3200000

@[expose] public section

/-!
# Generalized Compositional Primitive Soundness (`IxCK/Kernel/Verify/CompositionalPrim.lean`)

Generalizes `CoreFast`, `CoreFinal`, `CoreFastThmBlind`, `FinalCheck`, and `PartitionCoherence`
so that a partial compositional leaf `envLeaf` running with enabled native primitives `ctx.prim`
does **not** need `PrimEnableValidND ctx.prim envLeaf` on the leaf itself — and may even omit
`envB`'s certificate theorems or assume theorems via `.axiomInfo` placeholders — as long as the
enclosing glued environment `X` satisfies:
1. `EnvExtAssumed envLeaf X` (which is strictly weaker than both `EnvExt envLeaf X` and
   `EnvExtThmBlind envLeaf X`, additionally permitting `.axiomInfo cv` in `envLeaf` where `X`
   holds `.thmInfo cv v`),
2. `StoreClosed X`, and
3. `PrimEnableValid ctx.prim X` (or `PrimEnableValidND ctx.prim X` — discharged for **every**
   `prim : PrimEnable` directly from `Binding.PrimEqnEnv envB.eraseThmVals` whenever
   `EnvExtThmBlind envB X`, with zero `envB ⊆ envLeaf` requirement!).

This directly closes the `IxCK` leaf-prim seam noted in `IxCCAiur/IxCCAiur/IxVM/PartitionGlue.lean`
and `IxCCAiur/IxCCAiur/IxVM/ConditionalSound.lean`, eliminating the `AssumedBatchCoherent.primValid`
obligation for partial compositional leaves while keeping existing `IxCK/Kernel/Verify/*.lean`
files and `ClosureManifest` 100% untouched.

Zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`, zero `bv_decide`,
zero `unsafe`, zero `implemented_by`.
-/

namespace Ix.Kernel

open Ix.Kernel.Rules Ix.Kernel.Semantics Ix.Kernel.Model

/-! ## Section 1: Assumed-theorem-tolerant environment extension (`EnvExtAssumed`) -/

/-- Collapse `.thmInfo cv _` to `.axiomInfo cv`, canonicalize `.defnInfo` reducibility
hints to `.opaque`, and erase non-`Prop` projection-table `guards`
(`ProjTable.canonNonPropGuards`), leaving all other constant kinds unchanged.
For every `Red.deltaThm`-free kernel operation (`CoreFast`, `CoreFinal`, `FinalCheck`),
`.axiomInfo cv` and `.thmInfo cv _` are behaviorally indistinguishable, reducibility
hints are ignored by `unfoldDefinition`, and non-`Prop` `ProjTable.guards` are
semantically vacuous by `fireSem_nonProp_guards_irrel`. -/
def ConstantInfo.eraseThmOrAxiom : ConstantInfo md → ConstantInfo md
  | .thmInfo cv _ => .axiomInfo cv
  | .defnInfo cv v _ => .defnInfo cv v .opaque
  | .projInfo tbl => .projInfo tbl.canonNonPropGuards
  | c => c

@[simp] theorem ConstantInfo.eraseThmOrAxiom_toConstantVal (c : ConstantInfo md) :
    c.eraseThmOrAxiom.toConstantVal = c.toConstantVal := by
  cases c with
  | projInfo tbl =>
    simp only [ConstantInfo.eraseThmOrAxiom, ConstantInfo.toConstantVal,
      ProjTable.canonNonPropGuards_structName, ProjTable.canonNonPropGuards_levelParams]
  | _ => rfl

@[simp] theorem ConstantInfo.eraseThmOrAxiom_name (c : ConstantInfo md) :
    c.eraseThmOrAxiom.name = c.name := by
  simp only [ConstantInfo.name, ConstantInfo.eraseThmOrAxiom_toConstantVal]

@[simp] theorem ConstantInfo.eraseThmOrAxiom_isTowerEntry (c : ConstantInfo md) :
    c.eraseThmOrAxiom.isTowerEntry = c.isTowerEntry := by
  cases c <;> rfl

@[simp] theorem ConstantInfo.eraseThmOrAxiom_eraseThmVal (c : ConstantInfo md) :
    c.eraseThmVal.eraseThmOrAxiom = c.eraseThmOrAxiom := by
  cases c <;> rfl

@[simp] theorem ConstantInfo.eraseThmOrAxiom_canonCoherent (c : ConstantInfo md) :
    c.canonCoherent.eraseThmOrAxiom = c.eraseThmOrAxiom := by
  cases c with
  | projInfo tbl =>
    simp only [ConstantInfo.canonCoherent, ConstantInfo.eraseThmOrAxiom,
      ProjTable.canonNonPropGuards_idemp]
  | _ => rfl

theorem ConstantInfo.eraseThmOrAxiom_eq_of_eraseThmVal_eq {c₁ c₂ : ConstantInfo md}
    (h : c₁.eraseThmVal = c₂.eraseThmVal) :
    c₁.eraseThmOrAxiom = c₂.eraseThmOrAxiom := by
  rw [← ConstantInfo.eraseThmOrAxiom_eraseThmVal c₁, h, ConstantInfo.eraseThmOrAxiom_eraseThmVal]

theorem ConstantInfo.eraseThmOrAxiom_eq_of_canonCoherent_eq {c₁ c₂ : ConstantInfo md}
    (h : c₁.canonCoherent = c₂.canonCoherent) :
    c₁.eraseThmOrAxiom = c₂.eraseThmOrAxiom := by
  rw [← ConstantInfo.eraseThmOrAxiom_canonCoherent c₁, h,
    ConstantInfo.eraseThmOrAxiom_canonCoherent]

theorem ConstantInfo.eraseThmOrAxiom_eq_defn_mp {c₂ : ConstantInfo md}
    {cv : ConstantVal md} {v : Expr md} {hint : ReducibilityHint}
    (h : ConstantInfo.eraseThmOrAxiom (.defnInfo cv v hint) = c₂.eraseThmOrAxiom) :
    ∃ hint₂, c₂ = .defnInfo cv v hint₂ := by
  cases c₂ with
  | defnInfo cv₂ v₂ hint₂ =>
    simp only [ConstantInfo.eraseThmOrAxiom, ConstantInfo.defnInfo.injEq, and_true] at h
    exact ⟨hint₂, by rw [h.1, h.2]⟩
  | axiomInfo _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _ | projInfo _ =>
    exact nomatch h

theorem ConstantInfo.eraseThmOrAxiom_eq_ind_mp {c₂ : ConstantInfo md}
    {cv : ConstantVal md} {caps : IndCaps md}
    (h : ConstantInfo.eraseThmOrAxiom (.indInfo cv caps) = c₂.eraseThmOrAxiom) :
    c₂ = .indInfo cv caps := by
  cases c₂ with
  | indInfo _ _ => exact h.symm
  | axiomInfo _ | thmInfo _ _ | defnInfo _ _ _ | ctorInfo _ _ _ | recInfo _ _ _ _ | projInfo _ =>
    exact nomatch h

theorem ConstantInfo.eraseThmOrAxiom_eq_ctor_mp {c₂ : ConstantInfo md}
    {cv : ConstantVal md} {nP nF : Nat}
    (h : ConstantInfo.eraseThmOrAxiom (.ctorInfo cv nP nF) = c₂.eraseThmOrAxiom) :
    c₂ = .ctorInfo cv nP nF := by
  cases c₂ with
  | ctorInfo _ _ _ => exact h.symm
  | axiomInfo _ | thmInfo _ _ | defnInfo _ _ _ | indInfo _ _ | recInfo _ _ _ _ | projInfo _ =>
    exact nomatch h

theorem ConstantInfo.eraseThmOrAxiom_eq_rec_mp {c₂ : ConstantInfo md}
    {cv : ConstantVal md} {mI rP : Nat} {rules : List (RecRule md)}
    (h : ConstantInfo.eraseThmOrAxiom (.recInfo cv mI rP rules) = c₂.eraseThmOrAxiom) :
    c₂ = .recInfo cv mI rP rules := by
  cases c₂ with
  | recInfo _ _ _ _ => exact h.symm
  | axiomInfo _ | thmInfo _ _ | defnInfo _ _ _ | indInfo _ _ | ctorInfo _ _ _ | projInfo _ =>
    exact nomatch h

theorem ConstantInfo.eraseThmOrAxiom_eq_proj_mp {c₂ : ConstantInfo md} {tbl : ProjTable md}
    (h : ConstantInfo.eraseThmOrAxiom (.projInfo tbl) = c₂.eraseThmOrAxiom) :
    ∃ tbl₂, c₂ = .projInfo tbl₂ ∧ tbl.canonNonPropGuards = tbl₂.canonNonPropGuards := by
  cases c₂ with
  | projInfo tbl₂ => exact ⟨tbl₂, rfl, ConstantInfo.projInfo.inj h⟩
  | axiomInfo _ | thmInfo _ _ | defnInfo _ _ _ | indInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _ =>
    exact nomatch h

/-- **Assumed-theorem- and non-`Prop`-guard-tolerant environment extension (`EnvExtAssumed`)**:
generalizes `EnvExt`, `EnvExtThmBlind`, and `EnvExtCoherent` by additionally allowing `env` to
carry assumed `.axiomInfo cv` declarations in place of `X`'s proved `.thmInfo cv v` declarations
and allowing non-`Prop` `.projInfo` entries to differ in `guards`, while matching all other
constants and all projection-table slot availability identically. -/
structure EnvExtAssumed (env X : Env md) : Prop where
  find : ∀ {k : Key md} {c : ConstantInfo md}, env.find? k = some c →
    ∃ cX, X.find? k = some cX ∧ c.eraseThmOrAxiom = cX.eraseThmOrAxiom
  tables : ∀ {T : Key md} {cv : ConstantVal md} {caps : IndCaps md},
    env.find? T = some (.indInfo cv caps) →
      ∀ i : Nat, (X.findProj? T i).isSome = (env.findProj? T i).isSome

namespace EnvExtAssumed

theorem refl (env : Env md) : EnvExtAssumed env env where
  find := fun hf => ⟨_, hf, rfl⟩
  tables := fun _ _ => rfl

theorem trans {env₁ env₂ env₃ : Env md}
    (h₁ : EnvExtAssumed env₁ env₂) (h₂ : EnvExtAssumed env₂ env₃) :
    EnvExtAssumed env₁ env₃ where
  find := fun hf => by
    obtain ⟨c₂, hf₂, heq₁⟩ := h₁.find hf
    obtain ⟨c₃, hf₃, heq₂⟩ := h₂.find hf₂
    exact ⟨c₃, hf₃, heq₁.trans heq₂⟩
  tables := fun hT i => by
    obtain ⟨c₂, hf₂, heq⟩ := h₁.find hT
    have hc₂ : c₂ = .indInfo _ _ := ConstantInfo.eraseThmOrAxiom_eq_ind_mp heq
    subst hc₂
    rw [h₂.tables hf₂ i, h₁.tables hT i]

theorem of_envExt {env X : Env md} (h : EnvExt env X) : EnvExtAssumed env X where
  find := fun hf => ⟨_, h.find hf, rfl⟩
  tables := fun hT i => by rw [h.findProj?_eq hT i]

theorem of_envExtCoherent {env X : Env md} (h : EnvExtCoherent env X) : EnvExtAssumed env X where
  find := fun hf => by
    obtain ⟨cX, hcX, hcc⟩ := h.find hf
    exact ⟨cX, hcX, ConstantInfo.eraseThmOrAxiom_eq_of_canonCoherent_eq hcc⟩
  tables := fun {T} {cv} {caps} hT i => by
    have ht := h.tables hT
    unfold Env.findProj?
    cases hfX : X.find? (projTableName T) with
    | none =>
      rw [hfX] at ht
      cases hfE : env.find? (projTableName T) with
      | none => rfl
      | some _ => rw [hfE] at ht; exact nomatch ht
    | some cX =>
      rw [hfX] at ht
      cases hfE : env.find? (projTableName T) with
      | none => rw [hfE] at ht; exact nomatch ht
      | some cE =>
        rw [hfE] at ht
        have hcc : cX.canonCoherent = cE.canonCoherent := Option.some.inj ht
        cases cX with
        | projInfo tX =>
          obtain ⟨tE, rfl, hcg⟩ := ConstantInfo.canonCoherent_eq_projInfo_iff.mp hcc.symm
          obtain ⟨_, _, _, _, hnF, _, _, _, _⟩ := ProjTable.canonNonPropGuards_eq_fields hcg
          dsimp only
          by_cases hi : i < tE.numFields
          · rw [if_pos hi, if_pos (hnF ▸ hi)]
            rfl
          · rw [if_neg hi, if_neg (hnF ▸ hi)]
        | thmInfo _ _ | axiomInfo _ | defnInfo _ _ _ | indInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _ =>
          cases cE with
          | projInfo _ => exact nomatch hcc
          | _ => rfl

theorem of_envExtThmBlind {env X : Env md} (h : EnvExtThmBlind env X) : EnvExtAssumed env X :=
  of_envExtCoherent (EnvExtCoherent.of_envExtThmBlind h)

theorem toEraseThmVals {env X : Env md} (h : EnvExtAssumed env X) :
    EnvExtAssumed env.eraseThmVals X.eraseThmVals where
  find := fun {k} {c} hf => by
    rw [Env.find?_eraseThmVals] at hf
    obtain ⟨c₀, hc₀, rfl⟩ := Option.map_eq_some_iff.mp hf
    obtain ⟨cX, hcX, heq⟩ := h.find hc₀
    refine ⟨cX.eraseThmVal, ?_, ?_⟩
    · rw [Env.find?_eraseThmVals, hcX]; rfl
    · simp only [ConstantInfo.eraseThmOrAxiom_eraseThmVal]; exact heq
  tables := fun {T} {cv} {caps} hT i => by
    have hT₀ : env.find? T = some (.indInfo cv caps) :=
      Env.find?_eraseThmVals_nonThm_mp hT rfl
    rw [Env.findProj?_eraseThmVals, Env.findProj?_eraseThmVals]
    exact h.tables hT₀ i

theorem ofEraseThmVals {env X : Env md} (h : EnvExtAssumed env.eraseThmVals X.eraseThmVals) :
    EnvExtAssumed env X where
  find := fun {k} {c} hf => by
    have hfE : env.eraseThmVals.find? k = some c.eraseThmVal := by
      rw [Env.find?_eraseThmVals, hf]; rfl
    obtain ⟨cXE, hcXE, heq⟩ := h.find hfE
    rw [Env.find?_eraseThmVals] at hcXE
    obtain ⟨cX, hcX, rfl⟩ := Option.map_eq_some_iff.mp hcXE
    refine ⟨cX, hcX, ?_⟩
    simpa only [ConstantInfo.eraseThmOrAxiom_eraseThmVal] using heq
  tables := fun {T} {cv} {caps} hT i => by
    have hT₀ : env.eraseThmVals.find? T = some (.indInfo cv caps) :=
      Env.find?_eraseThmVals_nonThm_mpr hT rfl
    have ht := h.tables hT₀ i
    rwa [Env.findProj?_eraseThmVals, Env.findProj?_eraseThmVals] at ht

theorem find_any {env X : Env md} (h : EnvExtAssumed env X) {k : Key md} {c : ConstantInfo md}
    (hf : env.find? k = some c) :
    ∃ cX, X.find? k = some cX ∧ cX.isTowerEntry = c.isTowerEntry ∧
      cX.toConstantVal = c.toConstantVal := by
  obtain ⟨cX, hcX, heq⟩ := h.find hf
  refine ⟨cX, hcX, ?_, ?_⟩
  · rw [← ConstantInfo.eraseThmOrAxiom_isTowerEntry cX, ← heq,
      ConstantInfo.eraseThmOrAxiom_isTowerEntry]
  · rw [← ConstantInfo.eraseThmOrAxiom_toConstantVal cX, ← heq,
      ConstantInfo.eraseThmOrAxiom_toConstantVal]

theorem find_isSome {env X : Env md} (h : EnvExtAssumed env X) {k : Key md}
    (hs : (env.find? k).isSome = true) : (X.find? k).isSome = true := by
  cases hf : env.find? k with
  | none => rw [hf] at hs; exact nomatch hs
  | some c =>
    obtain ⟨cX, hcX, _⟩ := h.find hf
    rw [hcX]; rfl

theorem find_defn {env X : Env md} (h : EnvExtAssumed env X) {k : Key md}
    {cv : ConstantVal md} {v : Expr md} {hint : ReducibilityHint}
    (hf : env.find? k = some (.defnInfo cv v hint)) :
    ∃ hintX, X.find? k = some (.defnInfo cv v hintX) := by
  obtain ⟨cX, hcX, heq⟩ := h.find hf
  obtain ⟨hintX, rfl⟩ := ConstantInfo.eraseThmOrAxiom_eq_defn_mp heq
  exact ⟨hintX, hcX⟩

theorem find_ind {env X : Env md} (h : EnvExtAssumed env X) {k : Key md}
    {cv : ConstantVal md} {caps : IndCaps md}
    (hf : env.find? k = some (.indInfo cv caps)) :
    X.find? k = some (.indInfo cv caps) := by
  obtain ⟨cX, hcX, heq⟩ := h.find hf
  rw [ConstantInfo.eraseThmOrAxiom_eq_ind_mp heq] at hcX
  exact hcX

theorem find_ctor {env X : Env md} (h : EnvExtAssumed env X) {k : Key md}
    {cv : ConstantVal md} {nP nF : Nat}
    (hf : env.find? k = some (.ctorInfo cv nP nF)) :
    X.find? k = some (.ctorInfo cv nP nF) := by
  obtain ⟨cX, hcX, heq⟩ := h.find hf
  rw [ConstantInfo.eraseThmOrAxiom_eq_ctor_mp heq] at hcX
  exact hcX

theorem find_rec {env X : Env md} (h : EnvExtAssumed env X) {k : Key md}
    {cv : ConstantVal md} {mI rP : Nat} {rules : List (RecRule md)}
    (hf : env.find? k = some (.recInfo cv mI rP rules)) :
    X.find? k = some (.recInfo cv mI rP rules) := by
  obtain ⟨cX, hcX, heq⟩ := h.find hf
  rw [ConstantInfo.eraseThmOrAxiom_eq_rec_mp heq] at hcX
  exact hcX

theorem find_proj_coh {env X : Env md} (h : EnvExtAssumed env X) {k : Key md}
    {tbl : ProjTable md} (hf : env.find? k = some (.projInfo tbl)) :
    ∃ tblX, X.find? k = some (.projInfo tblX) ∧
      tbl.canonNonPropGuards = tblX.canonNonPropGuards := by
  obtain ⟨cX, hcX, heq⟩ := h.find hf
  obtain ⟨tblX, rfl, hcg⟩ := ConstantInfo.eraseThmOrAxiom_eq_proj_mp heq
  exact ⟨tblX, hcX, hcg⟩

theorem findProj?_coh {env X : Env md} (h : EnvExtAssumed env X) {sn : Key md} {i : Nat}
    {entry : ProjEntry md} (hp : env.findProj? sn i = some entry) :
    ∃ entry', X.findProj? sn i = some entry' ∧
      entry'.levelParams = entry.levelParams ∧
      entry'.numParams = entry.numParams ∧
      entry'.ctor = entry.ctor ∧
      entry'.numFields = entry.numFields ∧
      entry'.body = entry.body ∧
      entry'.structSort = entry.structSort ∧
      entry'.off = entry.off ∧
      ∀ us, Rules.FireSem entry us ↔ Rules.FireSem entry' us := by
  unfold Env.findProj? at hp ⊢
  cases hf : env.find? (projTableName sn) with
  | none => rw [hf] at hp; exact nomatch hp
  | some ci =>
    rw [hf] at hp
    cases ci with
    | projInfo tbl =>
      obtain ⟨tblX, hfX, hcg⟩ := h.find_proj_coh hf
      obtain ⟨_, hlps, hnP, hct, hnF, hss, hbod, hoff, hfire⟩ :=
        ProjTable.canonNonPropGuards_eq_fields hcg
      rw [hfX]; dsimp only at hp ⊢
      by_cases hi : i < tbl.numFields
      · rw [if_pos hi] at hp
        obtain rfl := Option.some.inj hp
        rw [if_pos (hnF ▸ hi)]
        exact ⟨tblX.entry i, rfl, hlps.symm, hnP.symm, hct.symm, hnF.symm,
          by simp only [ProjTable.entry, hbod], hss.symm, hoff.symm, fun us => hfire i us⟩
      · rw [if_neg hi] at hp; exact nomatch hp
    | _ => exact nomatch hp

theorem natLitSupported_mono {env X : Env md} (h : EnvExtAssumed env X)
    (hs : natLitSupported env = true) : natLitSupported X = true := by
  unfold natLitSupported at hs ⊢
  simp only [Bool.and_eq_true] at hs ⊢
  rcases hs with ⟨⟨h1, h2⟩, h3⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · cases hf : env.find? natName with
    | none => rw [hf] at h1; exact nomatch h1
    | some ci =>
      rw [hf] at h1
      cases ci with
      | indInfo cv caps => rw [h.find_ind hf]; exact h1
      | _ => exact nomatch h1
  · cases hf : env.find? natZeroName with
    | none => rw [hf] at h2; exact nomatch h2
    | some ci =>
      rw [hf] at h2
      cases ci with
      | ctorInfo cv nP nF => rw [h.find_ctor hf]; exact h2
      | _ => exact nomatch h2
  · cases hf : env.find? natSuccName with
    | none => rw [hf] at h3; exact nomatch h3
    | some ci =>
      rw [hf] at h3
      cases ci with
      | ctorInfo cv nP nF => rw [h.find_ctor hf]; exact h3
      | _ => exact nomatch h3

private theorem mono_cv_pred {env X : Env md} (h : EnvExtAssumed env X)
    (p : Option (ConstantInfo md) → Bool)
    (hnone : p none = false)
    (hcv : ∀ c₁ c₂, c₁.toConstantVal = c₂.toConstantVal → p (some c₁) = p (some c₂))
    {k : Key md} (hk : p (env.find? k) = true) :
    p (X.find? k) = true := by
  cases hf : env.find? k with
  | none => rw [hf, hnone] at hk; exact nomatch hk
  | some c =>
    rw [hf] at hk
    obtain ⟨cX, hfx, _, heq⟩ := h.find_any hf
    rw [hfx, hcv cX c heq]
    exact hk

theorem strLitSupported_mono {env X : Env md} (h : EnvExtAssumed env X)
    (hs : strLitSupported env = true) : strLitSupported X = true := by
  unfold strLitSupported at hs ⊢
  simp only [Bool.and_eq_true] at hs ⊢
  rcases hs with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
  exact ⟨⟨⟨⟨⟨⟨⟨h.natLitSupported_mono h1,
    mono_cv_pred h stringTyOk rfl (fun _ _ heq => by simp only [stringTyOk, heq]) h2⟩,
    mono_cv_pred h stringOfListTyOk rfl (fun _ _ heq => by simp only [stringOfListTyOk, heq]) h3⟩,
    mono_cv_pred h listTyOk rfl (fun _ _ heq => by simp only [listTyOk, heq]) h4⟩,
    mono_cv_pred h listNilTyOk rfl (fun _ _ heq => by simp only [listNilTyOk, heq]) h5⟩,
    mono_cv_pred h listConsTyOk rfl (fun _ _ heq => by simp only [listConsTyOk, heq]) h6⟩,
    mono_cv_pred h charTyOk rfl (fun _ _ heq => by simp only [charTyOk, heq]) h7⟩,
    mono_cv_pred h charOfNatTyOk rfl (fun _ _ heq => by simp only [charOfNatTyOk, heq]) h8⟩

theorem natOpStored_mono {env X : Env md} (h : EnvExtAssumed env X) {c : Key md}
    (hs : natOpStored env c = true) : natOpStored X c = true := by
  unfold natOpStored at hs ⊢
  cases hf : env.find? c with
  | none => rw [hf] at hs; exact nomatch hs
  | some ci =>
    rw [hf] at hs
    cases ci with
    | defnInfo cv v hint =>
      obtain ⟨_, hfX⟩ := h.find_defn hf
      rw [hfX]
    | _ => exact nomatch hs

theorem natAddTyOk_mono {env X : Env md} (h : EnvExtAssumed env X)
    (hs : Rules.natAddTyOk (env.find? natAddName) = true) :
    Rules.natAddTyOk (X.find? natAddName) = true := by
  cases hf : env.find? natAddName with
  | none => rw [hf] at hs; exact nomatch hs
  | some ci =>
    rw [hf] at hs
    cases ci with
    | defnInfo cv v hint =>
      obtain ⟨_, hfX⟩ := h.find_defn hf
      rw [hfX]; exact hs
    | _ => exact nomatch hs

theorem unfoldDefinition_mono {env X : Env md} (h : EnvExtAssumed env X) {e e' : Expr md}
    (hu : unfoldDefinition env e = some e') : unfoldDefinition X e = some e' := by
  unfold unfoldDefinition at hu ⊢
  cases hfn : e.getAppFn with
  | const n us =>
    rw [hfn] at hu
    dsimp only at hu ⊢
    cases hf : env.find? n with
    | none => rw [hf] at hu; exact nomatch hu
    | some ci =>
      rw [hf] at hu
      cases ci with
      | defnInfo cv v hint =>
        obtain ⟨_, hfX⟩ := h.find_defn hf
        rw [hfX]
        exact hu
      | _ => exact nomatch hu
  | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
  | lit _ | proj _ _ _ => rw [hfn] at hu; exact nomatch hu

theorem isUnitLikeTy_mono {env X : Env md} (h : EnvExtAssumed env X) {e : Expr md}
    (hu : isUnitLikeTy env e = true) : isUnitLikeTy X e = true := by
  cases e with
  | const c us =>
    simp only [isUnitLikeTy, Bool.and_eq_true] at hu ⊢
    obtain ⟨⟨hc, hp1⟩, hp2⟩ := hu
    refine ⟨⟨hc, ?_⟩, ?_⟩
    · cases hf : env.find? punitName with
      | none => rw [hf] at hp1; exact nomatch hp1
      | some ci =>
        rw [hf] at hp1
        cases ci with
        | indInfo cv caps => rw [h.find_ind hf]
        | _ => exact nomatch hp1
    · cases hf : env.find? punitRecName with
      | none => rw [hf] at hp2; exact nomatch hp2
      | some ci =>
        rw [hf] at hp2
        cases ci with
        | recInfo cv mI rP rules => rw [h.find_rec hf]; exact hp2
        | _ => exact nomatch hp2
  | _ => exact nomatch hu

theorem towerSlotsAll_eq {env X : Env md} (h : EnvExtAssumed env X) {T : Key md}
    {cv : ConstantVal md} {caps : IndCaps md}
    (hT : env.find? T = some (.indInfo cv caps)) (nF : Nat) :
    towerSlotsAll X T nF = towerSlotsAll env T nF := by
  unfold towerSlotsAll
  have h1 : ∀ j, (X.findProj? T j).isSome = (env.findProj? T j).isSome := h.tables hT
  simp only [h1]

theorem etaProjs_eq {env X : Env md} (h : EnvExtAssumed env X) {T : Key md}
    {cv : ConstantVal md} {caps : IndCaps md}
    (hT : env.find? T = some (.indInfo cv caps)) (us : List Level)
    (targs : List (Expr md)) (b : Expr md) (nF : Nat) :
    etaProjs X T us targs b nF = etaProjs env T us targs b nF := by
  unfold etaProjs
  rw [h.towerSlotsAll_eq hT nF]

theorem etaFabArgsE_eq {env X : Env md} (h : EnvExtAssumed env X) {T : Key md}
    {cv : ConstantVal md} {caps : IndCaps md}
    (hT : env.find? T = some (.indInfo cv caps)) (us : List Level)
    (targs : List (Expr md)) (b : Expr md) (nF : Nat) :
    etaFabArgsE X T us targs b nF = etaFabArgsE env T us targs b nF := by
  unfold etaFabArgsE
  rw [h.etaProjs_eq hT]

theorem recSlotsAll_mono {env X : Env md} (h : EnvExtAssumed env X) (T : Key md) (nF : Nat)
    (hr : recSlotsAll env T nF = true) : recSlotsAll X T nF = true := by
  unfold recSlotsAll at hr ⊢
  rw [List.all_eq_true] at hr ⊢
  intro j hj
  have h1 := hr j hj
  cases hf : env.find? (projFnName T j) with
  | none => rw [hf] at h1; exact nomatch h1
  | some ci =>
    rw [hf] at h1
    cases ci with
    | recInfo cv mI rP rules => rw [h.find_rec hf]
    | _ => exact nomatch h1

theorem headTypePW_mono {env X : Env md} (h : EnvExtAssumed env X) (e : Expr md) (n : Nat)
    {pw : PropWhen} (ht : headTypePW env.find? e n = some pw) :
    headTypePW X.find? e n = some pw := by
  cases e with
  | const I us =>
    simp only [headTypePW] at ht ⊢
    cases hf : env.find? I with
    | none => rw [hf] at ht; exact nomatch ht
    | some ci =>
      rw [hf] at ht
      obtain ⟨ciX, hfx, htw, hcv⟩ := h.find_any hf
      rw [hfx]
      dsimp only at ht ⊢
      rw [htw, hcv]
      exact ht
  | _ => exact ht

theorem typeSortPW_mono {env X : Env md} (h : EnvExtAssumed env X) (T : Expr md)
    {pw : PropWhen} (ht : typeSortPW env.find? T = some pw) :
    typeSortPW X.find? T = some pw := by
  unfold typeSortPW at ht ⊢
  cases T with
  | forallE _ _ _ | sort _ => exact ht
  | _ => exact h.headTypePW_mono _ _ ht

theorem headProofPW_mono {env X : Env md} (h : EnvExtAssumed env X) (e : Expr md)
    {pw : PropWhen} (hp : headProofPW env.find? e = some pw) :
    headProofPW X.find? e = some pw := by
  cases e with
  | const c us =>
    simp only [headProofPW] at hp ⊢
    cases hf : env.find? c with
    | none => rw [hf] at hp; exact nomatch hp
    | some ci =>
      rw [hf] at hp
      obtain ⟨ciX, hfx, htw, hcv⟩ := h.find_any hf
      rw [hfx]
      dsimp only at hp ⊢
      rw [htw, hcv]
      by_cases hte : ci.isTowerEntry = true
      · rw [if_pos hte] at hp; exact nomatch hp
      · rw [if_neg hte] at hp ⊢
        by_cases hlen : us.length = ci.toConstantVal.levelParams.length
        · rw [if_pos hlen] at hp ⊢
          cases hts : typeSortPW env.find? ci.toConstantVal.type with
          | none => rw [hts] at hp; exact nomatch hp
          | some pw0 =>
            rw [hts] at hp
            rw [h.typeSortPW_mono _ hts]
            exact hp
        · rw [if_neg hlen] at hp; exact nomatch hp
  | fvar _ ty =>
    simp only [headProofPW] at hp ⊢
    exact h.typeSortPW_mono ty hp
  | _ => exact hp

theorem proofPW_mono {env X : Env md} (h : EnvExtAssumed env X) (a : Expr md)
    {pw : PropWhen} (hp : proofPW env.find? a = some pw) :
    proofPW X.find? a = some pw := by
  unfold proofPW at hp ⊢
  cases a with
  | lam _ _ _ => exact hp
  | _ => exact h.headProofPW_mono _ hp

theorem isProofFast_mono {env X : Env md} (h : EnvExtAssumed env X) (a : Expr md)
    (hp : isProofFast env.find? a = true) : isProofFast X.find? a = true := by
  unfold isProofFast at hp ⊢
  cases hpw : proofPW env.find? a with
  | none => rw [hpw] at hp; exact nomatch hp
  | some pw =>
    rw [hpw] at hp
    rw [h.proofPW_mono a hpw]
    exact hp

theorem andRescueSlotsSem_mono {env X : Env md} (h : EnvExtAssumed env X)
    {ctor : Key md} {nP : Nat} {ust : List Level}
    (ha : AndRescueSlotsSem env ctor nP ust) :
    AndRescueSlotsSem X ctor nP ust := by
  intro j hj
  obtain ⟨e, hfe, hct, hnP, hnF, hfire⟩ := ha j hj
  obtain ⟨e', hfe', _, hnP', hct', hnF', _, _, _, hfireEq⟩ := h.findProj?_coh hfe
  exact ⟨e', hfe', hct'.trans hct, hnP'.trans hnP, hnF'.trans hnF, (hfireEq _).mp hfire⟩

theorem constsResolve_mono {env X : Env md} (h : EnvExtAssumed env X) :
    ∀ {e : Expr md}, e.constsResolve env = true → e.constsResolve X = true := by
  intro e
  induction e with
  | bvar _ | sort _ => intro _; rfl
  | lit l =>
    cases l with
    | natVal _ =>
      simp only [Expr.constsResolve, Bool.and_eq_true]
      exact fun hr => ⟨⟨h.find_isSome hr.1.1, h.find_isSome hr.1.2⟩, h.find_isSome hr.2⟩
    | strVal _ =>
      simp only [Expr.constsResolve, Bool.and_eq_true]
      rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨h.find_isSome h1, h.find_isSome h2⟩, h.find_isSome h3⟩, h.find_isSome h4⟩,
        h.find_isSome h5⟩, h.find_isSome h6⟩, h.find_isSome h7⟩, h.find_isSome h8⟩,
        h.find_isSome h9⟩, h.find_isSome h10⟩
  | const _ _ => exact fun hr => h.find_isSome hr
  | fvar _ _ iht => exact iht
  | app _ _ ihf iha =>
    intro hr; simp only [Expr.constsResolve, Bool.and_eq_true] at hr ⊢
    exact ⟨ihf hr.1, iha hr.2⟩
  | lam _ _ _ iht ihb =>
    intro hr; simp only [Expr.constsResolve, Bool.and_eq_true] at hr ⊢
    exact ⟨iht hr.1, ihb hr.2⟩
  | forallE _ _ _ iht ihb =>
    intro hr; simp only [Expr.constsResolve, Bool.and_eq_true] at hr ⊢
    exact ⟨iht hr.1, ihb hr.2⟩
  | letE _ _ _ _ iht ihv ihb =>
    intro hr; simp only [Expr.constsResolve, Bool.and_eq_true] at hr ⊢
    exact ⟨⟨iht hr.1.1, ihv hr.1.2⟩, ihb hr.2⟩
  | proj _ _ _ ihe =>
    intro hr; simp only [Expr.constsResolve, Bool.and_eq_true] at hr ⊢
    exact ⟨h.find_isSome hr.1, ihe hr.2⟩

theorem cons_same {env X : Env md} (h : EnvExtAssumed env X)
    (c : ConstantInfo md)
    (hpt : ∀ cv caps, c = .indInfo cv caps → X.find? (projTableName cv.name) = none)
    (hnoProj : ∀ T cv caps, env.find? T = some (.indInfo cv caps) → c.name ≠ projTableName T) :
    EnvExtAssumed ⟨c :: env.consts⟩ ⟨c :: X.consts⟩ where
  find := fun {k} {ci} hf => by
    rw [Env.find?_cons] at hf ⊢
    split at hf
    · next hck =>
      rw [if_pos hck]
      obtain rfl := Option.some.inj hf
      exact ⟨c, rfl, rfl⟩
    · next hck =>
      rw [if_neg hck]
      exact h.find hf
  tables := fun {T} {cv} {caps} hT i => by
    rw [Env.find?_cons] at hT
    split at hT
    · next hcT =>
      have hcEq : c = .indInfo cv caps := Option.some.inj hT
      have hTcv : T = cv.name := by rw [← hcT, hcEq]; rfl
      have hne : c.name ≠ projTableName T := by
        rw [hcT]
        exact fun heq => Nat.ne_of_lt (sizeOf_lt_auxKey T .projTable) (congrArg sizeOf heq)
      unfold Env.findProj?
      rw [Env.find?_cons, if_neg hne, Env.find?_cons, if_neg hne, hTcv, hpt cv caps hcEq]
      cases hf : env.find? (projTableName cv.name) with
      | none => rfl
      | some ci =>
        cases ci with
        | projInfo tbl =>
          obtain ⟨_, hX, _⟩ := h.find_proj_coh hf
          rw [hpt cv caps hcEq] at hX
          exact nomatch hX
        | _ => rfl
    · next hcT =>
      have hne : c.name ≠ projTableName T := hnoProj T cv caps hT
      unfold Env.findProj?
      rw [Env.find?_cons, if_neg hne, Env.find?_cons, if_neg hne]
      exact h.tables hT i

theorem natOpGuard_mono {env X : Env md} (h : EnvExtAssumed env X) {c : Key md}
    (hg : natOpGuard env c = true) : natOpGuard X c = true := by
  unfold natOpGuard at hg ⊢
  simp only [Bool.and_eq_true, List.all_eq_true] at hg ⊢
  obtain ⟨⟨hnat, hdeps⟩, hbool⟩ := hg
  refine ⟨⟨h.natLitSupported_mono hnat, fun n hn => ?_⟩, ?_⟩
  · have hdn := hdeps n hn
    cases hf : env.find? n with
    | none => rw [hf] at hdn; exact nomatch hdn
    | some ci =>
      rw [hf] at hdn
      cases ci with
      | defnInfo cv v hint =>
        obtain ⟨_, hfX⟩ := h.find_defn hf
        rw [hfX]; exact hdn
      | _ => exact nomatch hdn
  · split
    · next hcond =>
      rw [if_pos hcond] at hbool
      simp only [Bool.and_eq_true] at hbool ⊢
      refine ⟨?_, ?_⟩
      · cases hf : env.find? boolTrueName with
        | none => rw [hf] at hbool; exact nomatch hbool.1
        | some ci =>
          rw [hf] at hbool
          obtain ⟨ciX, hfx, _, hcv⟩ := h.find_any hf
          rw [hfx]; dsimp only at hbool ⊢; rw [hcv]; exact hbool.1
      · cases hf : env.find? boolFalseName with
        | none => rw [hf] at hbool; exact nomatch hbool.2
        | some ci =>
          rw [hf] at hbool
          obtain ⟨ciX, hfx, _, hcv⟩ := h.find_any hf
          rw [hfx]; dsimp only at hbool ⊢; rw [hcv]; exact hbool.2
    · rfl

theorem natOpCod_mono {env X : Env md} (h : EnvExtAssumed env X) {c : Key md} {e : Expr md}
    (hc : natOpCod env c e = true) : natOpCod X c e = true := by
  unfold natOpCod at hc ⊢
  by_cases hcmp : (c = natBeqName || c = natBleName) = true
  · rw [if_pos hcmp] at hc ⊢
    simp only [Bool.and_eq_true] at hc ⊢
    refine ⟨hc.1, ?_⟩
    cases hf : env.find? boolName with
    | none => rw [hf] at hc; exact nomatch hc.2
    | some ci =>
      rw [hf] at hc
      obtain ⟨ciX, hfx, _, hcv⟩ := h.find_any hf
      rw [hfx]; dsimp only at hc ⊢; rw [hcv]; exact hc.2
  · rw [if_neg hcmp] at hc ⊢
    exact hc

theorem natOpTyPinned_mono {env X : Env md} (h : EnvExtAssumed env X) {c : Key md} {ty : Expr md}
    (ht : natOpTyPinned env c ty = true) : natOpTyPinned X c ty = true := by
  unfold natOpTyPinned at ht ⊢
  by_cases hpred : c = natPredName
  · rw [if_pos hpred] at ht ⊢
    cases ty with
    | forallE dom body mb =>
      simp only [Bool.and_eq_true] at ht ⊢
      exact ⟨ht.1, h.natOpCod_mono ht.2⟩
    | _ => exact nomatch ht
  · rw [if_neg hpred] at ht ⊢
    cases ty with
    | forallE dom inner mb =>
      cases inner with
      | forallE dom2 body mb2 =>
        simp only [Bool.and_eq_true] at ht ⊢
        exact ⟨ht.1, h.natOpCod_mono ht.2⟩
      | _ => exact nomatch ht
    | _ => exact nomatch ht

theorem natOpStoredOk_mono {env X : Env md} (h : EnvExtAssumed env X) {n : Key md}
    (hs : natOpStoredOk env n = true) : natOpStoredOk X n = true := by
  unfold natOpStoredOk at hs ⊢
  cases hf : env.find? n with
  | none => rw [hf] at hs; exact nomatch hs
  | some ci =>
    rw [hf] at hs
    cases ci with
    | defnInfo cv v hint =>
      obtain ⟨_, hfX⟩ := h.find_defn hf
      rw [hfX]
      simp only [Bool.and_eq_true] at hs ⊢
      exact ⟨hs.1, h.natOpTyPinned_mono hs.2⟩
    | _ => exact nomatch hs

theorem divModEnvGuard_mono {env X : Env md} (h : EnvExtAssumed env X) {c : Key md}
    (hg : divModEnvGuard env c = true) : divModEnvGuard X c = true := by
  unfold divModEnvGuard at hg ⊢
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hg ⊢
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hg
  refine ⟨⟨⟨⟨h.natOpGuard_mono h1, fun n hn => h.natOpStoredOk_mono (h2 n hn)⟩, ?_⟩, ?_⟩, ?_⟩
  · exact h.find_ind h3
  · cases hf : env.find? boolTrueName with
    | none => rw [hf] at h4; exact nomatch h4
    | some ci =>
      rw [hf] at h4
      obtain ⟨ciX, hfx, _, hcv⟩ := h.find_any hf
      rw [hfx]; dsimp only at h4 ⊢; rw [hcv]; exact h4
  · cases hf : env.find? boolFalseName with
    | none => rw [hf] at h5; exact nomatch h5
    | some ci =>
      rw [hf] at h5
      obtain ⟨ciX, hfx, _, hcv⟩ := h.find_any hf
      rw [hfx]; dsimp only at h5 ⊢; rw [hcv]; exact h5

theorem stdAxiomOk_mono {env X : Env md} (h : EnvExtAssumed env X) {cv : ConstantVal md}
    (hs : stdAxiomOk env cv = true) : stdAxiomOk X cv = true := by
  unfold stdAxiomOk at hs ⊢
  by_cases hpe : cv.name = propextName
  · rw [if_pos hpe] at hs ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs ⊢
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hs
    refine ⟨⟨⟨⟨h.find_ind h1, ?_⟩, ?_⟩, ?_⟩, h5⟩
    · cases hf : env.find? iffName with
      | none => rw [hf] at h2; exact nomatch h2
      | some ci =>
        rw [hf] at h2
        cases ci with
        | indInfo _ _ => rw [h.find_ind hf]; exact h2
        | _ => exact nomatch h2
    · cases hf : env.find? iffIntroName with
      | none => rw [hf] at h3; exact nomatch h3
      | some ci =>
        rw [hf] at h3
        cases ci with
        | ctorInfo _ nP nF => rw [h.find_ctor hf]; exact h3
        | _ => exact nomatch h3
    · cases hf : env.find? iffRecName with
      | none => rw [hf] at h4; exact nomatch h4
      | some ci =>
        rw [hf] at h4
        cases ci with
        | recInfo _ _ _ _ => rw [h.find_rec hf]; exact h4
        | _ => exact nomatch h4
  · rw [if_neg hpe] at hs ⊢
    by_cases hch : cv.name = choiceName
    · rw [if_pos hch] at hs ⊢
      simp only [Bool.and_eq_true] at hs ⊢
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hs
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, h4⟩
      · cases hf : env.find? nonemptyName with
        | none => rw [hf] at h1; exact nomatch h1
        | some ci =>
          rw [hf] at h1
          cases ci with
          | indInfo _ _ => rw [h.find_ind hf]; exact h1
          | _ => exact nomatch h1
      · cases hf : env.find? nonemptyIntroName with
        | none => rw [hf] at h2; exact nomatch h2
        | some ci =>
          rw [hf] at h2
          cases ci with
          | ctorInfo _ _ _ => rw [h.find_ctor hf]; exact h2
          | _ => exact nomatch h2
      · cases hf : env.find? nonemptyRecName with
        | none => rw [hf] at h3; exact nomatch h3
        | some ci =>
          rw [hf] at h3
          cases ci with
          | recInfo _ _ _ _ => rw [h.find_rec hf]; exact h3
          | _ => exact nomatch h3
    · rw [if_neg hch] at hs; exact nomatch hs

end EnvExtAssumed

/-! ## Section 2: Generalized `CoreFast` soundness into enclosing `X` -/

private theorem natAddSuccStepIdx_sound_ext {final : FinalTrie md} {limit : Nat}
    {env X : Env md} (hag : EnvAgree final limit env) (hext : EnvExtAssumed env X)
    {d : Nat} {e e' : Expr md}
    (h : natAddSuccStepIdx final limit e = some e') :
    Red X d e e' := by
  unfold natAddSuccStepIdx at h
  cases hm : matchNatAddSuccFO e with
  | none => rw [hm] at h; exact nomatch h
  | step b k =>
    rw [hm] at h
    dsimp only at h
    by_cases hg : (natLitSupportedIdx final limit && natAddTyOkIdx final limit) = true
    · rw [if_pos hg] at h
      obtain rfl := Option.some.inj h
      obtain ⟨hsup, hty⟩ := (Bool.and_eq_true _ _).mp hg
      rw [natLitSupportedIdx_eq hag] at hsup
      rw [natAddTyOkIdx_eq hag, natAddTyOkFO_eq] at hty
      obtain ⟨us, rfl⟩ := matchNatAddSuccFO_spec hm
      rw [natAddLitFO_eq]
      exact .natAddSucc (hext.natLitSupported_mono hsup) (hext.natAddTyOk_mono hty)
    · rw [if_neg hg] at h; exact nomatch h

private theorem litToCtorIfNat_red_ext {env X : Env md} (hext : EnvExtAssumed env X)
    (d n : Nat) :
    Red X d (.lit (.natVal n)) (litToCtorIfNat env (.lit (.natVal n))) := by
  unfold litToCtorIfNat
  dsimp only
  by_cases hs : natLitSupported env = true
  · rw [if_pos hs]
    exact .natLit (hext.natLitSupported_mono hs)
  · rw [if_neg hs]
    exact .refl

private theorem exprAsProj?_eq_some {e : Expr md} {p : ProjParts md}
    (h : exprAsProj? e = some p) : e = .proj p.structName p.idx p.sub := by
  cases e with
  | proj s i sub => obtain rfl := Option.some.inj h; rfl
  | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _
  | letE _ _ _ _ | lit _ => exact nomatch h

private theorem classifyLazyDeltaFO_spec (optA optB : Option (UnfoldInfo md)) :
    match classifyLazyDeltaFO optA optB with
    | .neither => True
    | .onlyLeft infoA => optA = some infoA
    | .onlyRight infoB => optB = some infoB
    | .unfoldLeft infoA => optA = some infoA
    | .unfoldRight infoB => optB = some infoB
    | .sameRegular infoA infoB => optA = some infoA ∧ optB = some infoB
    | .unfoldBoth infoA infoB => optA = some infoA ∧ optB = some infoB := by
  unfold classifyLazyDeltaFO
  cases optA with
  | none => cases optB <;> trivial
  | some a =>
    cases optB with
    | none => rfl
    | some b =>
      dsimp only
      by_cases h1 : reducibilityHintLtFO b.hint a.hint = true
      · simp only [h1, ↓reduceIte]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : reducibilityHintLtFO a.hint b.hint = true
        · simp only [h2, ↓reduceIte]
        · simp only [h2, Bool.false_eq_true, ↓reduceIte]
          by_cases h3 : reducibilityHintSameRegularFO a.hint b.hint = true <;> simp [h3]

private structure CoreFastSoundExt (prim : PrimEnable) (final : FinalTrie md) (limit : Nat)
    (env X : Env md) (fuel : Nat) : Prop where
  reduceNat : ∀ d e out, reduceNatFastP prim fuel final limit d e = .ok (some out) → Red X d e out
  extractNat : ∀ d e n, natLitSupported X = true →
    extractNatFastP prim fuel final limit d e = .ok (some n) → Red X d e (.lit (.natVal n))
  extractInt : ∀ d e s, natLitSupported X = true →
    extractIntFastP prim fuel final limit d e = .ok (some s) → Red X d e (intLitExpr s.toInt)
  extractBvOfNat : ∀ d w e n, natLitSupported X = true →
    extractBvOfNatFastP prim fuel final limit d w e = .ok (some n) →
    Red X d e (.app (.app (.const bitVecOfNatName []) (.lit (.natVal w))) (.lit (.natVal n)))
  extractChar : ∀ d e cp, natLitSupported X = true →
    extractCharFastP prim fuel final limit d e = .ok (some cp) →
    isValidCharScalarFO cp = true ∧
      Red X d e (.app (.const charOfNatName []) (.lit (.natVal cp)))
  foldCharList : ∀ d e buf, strLitSupported X = true →
    foldCharListFastP prim fuel final limit d e = .ok (some buf) →
    ∃ cs : List Char, buf.bytes = cs.flatMap String.utf8EncodeChar ∧ Red X d e (strLitList cs)
  reducePrimUn1 : ∀ d r a out,
    isPrimArity1Role prim r = true → (X.find? (.role r)).isSome = true →
    reducePrimUn1FastP prim fuel final limit d r a = .ok (some out) →
    Red X d (.app (.const (.role r) []) a) out
  reducePrimBin2 : ∀ d r a b out,
    isPrimArity2Role prim r = true → (X.find? (.role r)).isSome = true →
    reducePrimBin2FastP prim fuel final limit d r a b = .ok (some out) →
    Red X d (.app (.app (.const (.role r) []) a) b) out
  reducePrimTri3 : ∀ d r a b c out,
    isPrimArity3Role prim r = true → (X.find? (.role r)).isSome = true →
    reducePrimTri3FastP prim fuel final limit d r a b c = .ok (some out) →
    Red X d (.app (.app (.app (.const (.role r) []) a) b) c) out
  reducePrim : ∀ d e out, reducePrimFastP prim fuel final limit d e = .ok (some out) → Red X d e out
  iotaRec : ∀ d (h : IotaRecHead md) out,
    X.find? h.recName = some (.recInfo h.cv h.majorIdx h.ruleParams h.rules) →
    h.args.length = h.majorIdx + 1 →
    h.us.length = h.cv.levelParams.length →
    iotaRecFastP prim fuel final limit d h = .ok (some out) →
    Red X d (Expr.mkAppN (.const h.recName h.us) h.args) out
  majorToCtor : ∀ d recName cv mI rP rules major out,
    X.find? recName = some (.recInfo cv mI rP rules) →
    majorToCtorFastP prim fuel final limit d rules major = .ok out → Red X d major out
  structEtaCertWith : ∀ d a b tb wtb,
    Infer X .io d b tb → Red X d tb wtb →
    structEtaCertWithFastP prim fuel final limit d a b wtb = .ok true → DefEq X d a b
  structEtaCertWith_proj : ∀ d a b wtb T us' cvT caps,
    wtb.getAppFn = .const T us' →
    X.find? T = some (.indInfo cvT caps) →
    towerSlotsAll X T caps.etaFields = false →
    structEtaCertWithFastP prim fuel final limit d a b wtb = .ok true →
    EtaProjCerts X d T us' wtb.getAppArgs b cvT.levelParams (List.range caps.etaFields)
  reduceProjCore : ∀ d sn i c out,
    reduceProjCoreFastP prim fuel final limit d sn i c = .ok (some out) →
    Red X d (.proj sn i c) out
  tryUnfoldProjApp : ∀ d e out,
    tryUnfoldProjAppFastP prim fuel final limit d e = .ok (some out) →
    Red X d e out
  lazyDeltaProj : ∀ d sn i a b,
    lazyDeltaProjFastP prim fuel final limit d sn i a b = .ok true →
    DefEq X d (.proj sn i a) (.proj sn i b)
  defeqCore : ∀ d pi a b, defeqCoreFastP prim fuel final limit d pi a b = .ok true → DefEq X d a b
  whnfCore : ∀ d cheap e out, whnfCoreFastP prim fuel final limit d cheap e = .ok out → Red X d e out
  inferIO : ∀ d e t, inferIOFastP prim fuel final limit d e = .ok t → Infer X .io d e t
  structUnitCert : ∀ d a b, structUnitCertFastP prim fuel final limit d a b = .ok true → DefEq X d a b
  proofIrrel : ∀ d a b, proofIrrelFastP prim fuel final limit d a b = .ok true → DefEq X d a b
  propIrrel : ∀ d a b, propIrrelFastP prim fuel final limit d a b = .ok true → DefEq X d a b
  stuckIrrel : ∀ d a b, stuckIrrelFastP prim fuel final limit d a b = .ok true → DefEq X d a b
  defeqStuck : ∀ d a' b', defeqStuckFastP prim fuel final limit d a' b' = .ok true → DefEq X d a' b'
  whnf : ∀ d e out, whnfFastP prim fuel final limit d e = .ok out → Red X d e out
  iotaCertsSpine : ∀ d lic tySpine subsRev args,
    allBVarClosedFO subsRev = true →
    iotaCertsSpineFastP prim fuel final limit d lic tySpine subsRev args = .ok true →
    Certs X d lic (tySpine.instantiateList subsRev 0) args
  structEtaProjCerts : ∀ d T us' targs b lpsT idxs,
    structEtaProjCertsFastP prim fuel final limit d T us' targs b lpsT idxs = .ok true →
    EtaProjCerts X d T us' targs b lpsT idxs
  etaCert : ∀ d ty₁ body₁ m₁ b,
    etaCertFastP prim fuel final limit d ty₁ body₁ m₁ b = .ok true →
    DefEq X d (.lam ty₁ body₁ m₁) b
  defEqList : ∀ d as bs, defEqListFastP prim fuel final limit d as bs = .ok true →
    DefEqList X d as bs
  defeq : ∀ d pi a b, defeqFastP prim fuel final limit d pi a b = .ok true → DefEq X d a b
  whnfBetaSpine : ∀ d cheap e subsRev args out,
    allBVarClosedFO subsRev = true →
    whnfBetaSpineFastP prim fuel final limit d cheap e subsRev args = .ok out →
    Red X d (Expr.mkAppN (e.instantiateList subsRev 0) args) out
  inferIOAppSpine : ∀ d f tySpine subsRev args out,
    allBVarClosedFO subsRev = true →
    Infer X .io d f (tySpine.instantiateList subsRev 0) →
    inferIOAppSpineFastP prim fuel final limit d tySpine subsRev args = .ok out →
    Infer X .io d (Expr.mkAppN f args) out
  inferIOForallTele : ∀ d e fvsRev u,
    allBVarClosedFO fvsRev = true →
    inferIOForallTeleFastP prim fuel final limit d e fvsRev = .ok u →
    ∃ sb, Infer X .io d (e.instantiateList fvsRev 0) sb ∧ Red X d sb (.sort u)
  inferIOLamTele : ∀ baseDepth k e fvsRev res,
    fvsRev.length = k →
    IsFvarChain baseDepth fvsRev →
    e.fvarRange ≤ baseDepth →
    e.bvarBound ≤ k →
    inferIOLamTeleFastP prim fuel final limit baseDepth k e fvsRev = .ok res →
    ∃ rawTy, Infer X .io (baseDepth + k) (e.instantiateList fvsRev 0) rawTy ∧
      res = rawTy.abstractRange baseDepth k 0
  defeqTele : ∀ d isForall a b fvsRev,
    allBVarClosedFO fvsRev = true →
    defeqTeleFastP prim fuel final limit d isForall a b fvsRev = .ok true →
    DefEq X d (a.instantiateList fvsRev 0) (b.instantiateList fvsRev 0)

section ExtSteps

variable {prim : PrimEnable} {final : FinalTrie md} {limit : Nat} {env X : Env md} {fuel : Nat}

private theorem step_reduceNat_ext (hag : EnvAgree final limit env) (hext : EnvExtAssumed env X)
    (ih : CoreFastSoundExt prim final limit env X fuel) :
    ∀ d e out, reduceNatFastP prim (fuel + 1) final limit d e = .ok (some out) → Red X d e out := by
  intro d e out h
  unfold reduceNatFastP at h
  simp only [rawNatLit?FO_eq, natOpResultFO_eq, keyEqFO_eq, natBeq_eq_beq] at h
  cases hsh : classifyNatRedFO e with
  | none => simp only [hsh] at h; exact nomatch h
  | prim => simp only [hsh] at h; exact ih.reducePrim d e out h
  | succ arg =>
    simp only [hsh] at h
    have he := classifyNatRedFO_succ hsh; subst he
    by_cases hsup : natLitSupportedIdx final limit = true
    · rw [if_pos hsup] at h
      rw [natLitSupportedIdx_eq hag] at hsup
      cases hw : whnfFastP prim fuel final limit d arg with
      | error _ => simp only [hw] at h; exact nomatch h
      | ok wa =>
        simp only [hw] at h
        cases hr : rawNatLit? wa with
        | none => simp only [hr] at h; exact nomatch h
        | some n =>
          simp only [hr] at h
          obtain rfl := Option.some.inj (SilentM.ok.inj h)
          exact .natSucc (hext.natLitSupported_mono hsup) (ih.whnf d arg wa hw) hr
    · rw [if_neg hsup] at h; exact nomatch h
  | pred arg =>
    simp only [hsh] at h
    have he := classifyNatRedFO_pred hsh; subst he
    by_cases hst : (prim.natOps && natOpStoredIdx final limit natPredName) = true
    · rw [if_pos hst] at h
      have hst := ((Bool.and_eq_true _ _).mp hst).2
      rw [natOpStoredIdx_eq hag] at hst
      cases hw : whnfFastP prim fuel final limit d arg with
      | error _ => simp only [hw] at h; exact nomatch h
      | ok wa =>
        simp only [hw] at h
        cases hr : rawNatLit? wa with
        | none => simp only [hr] at h; exact nomatch h
        | some n =>
          simp only [hr] at h
          obtain rfl := Option.some.inj (SilentM.ok.inj h)
          exact .natPred (hext.natOpStored_mono hst) (ih.whnf d arg wa hw) hr
    · rw [if_neg hst] at h; exact nomatch h
  | bin c a arg =>
    simp only [hsh] at h
    have he := classifyNatRedFO_bin hsh; subst he
    by_cases hbin : (prim.natOps && isNatBinOp c && natOpStoredIdx final limit c) = true
    · rw [if_pos hbin] at h
      obtain ⟨h10, hst⟩ := (Bool.and_eq_true _ _).mp hbin
      have hmem := ((Bool.and_eq_true _ _).mp h10).2
      rw [natOpStoredIdx_eq hag] at hst
      cases hwa : whnfFastP prim fuel final limit d a with
      | error _ => simp only [hwa] at h; exact nomatch h
      | ok wa =>
        simp only [hwa] at h
        cases hra : rawNatLit? wa with
        | some n₁ =>
          simp only [hra] at h
          cases hwb : whnfFastP prim fuel final limit d arg with
          | error _ => simp only [hwb] at h; exact nomatch h
          | ok wb =>
            simp only [hwb] at h
            cases hrb : rawNatLit? wb with
            | none => simp only [hrb] at h; exact nomatch h
            | some n₂ =>
              simp only [hrb] at h
              exact .natOp (isNatBinOp_mem hmem) (hext.natOpStored_mono hst)
                (ih.whnf d a wa hwa) hra (ih.whnf d arg wb hwb) hrb
                (natOpResultExec_sound (SilentM.ok.inj h))
        | none =>
          simp only [hra] at h
          by_cases hadd : ((c == natAddName) && natLitSupportedIdx final limit &&
              prim.natOps && natAddTyOkIdx final limit) = true
          · rw [if_pos hadd] at h
            obtain ⟨h123, hty⟩ := (Bool.and_eq_true _ _).mp hadd
            obtain ⟨h12, _⟩ := (Bool.and_eq_true _ _).mp h123
            obtain ⟨hce, hsup⟩ := (Bool.and_eq_true _ _).mp h12
            obtain rfl := eq_of_beq hce
            rw [natLitSupportedIdx_eq hag] at hsup
            rw [natAddTyOkIdx_eq hag, natAddTyOkFO_eq] at hty
            cases hrb : rawNatLit? arg with
            | none => simp only [hrb] at h; exact nomatch h
            | some n₂ =>
              simp only [hrb] at h
              by_cases hz : (n₂ == 0) = true
              · rw [if_pos hz] at h
                obtain rfl := eq_of_beq hz
                obtain rfl := Option.some.inj (SilentM.ok.inj h)
                exact .natAddZero (hext.natLitSupported_mono hsup) (hext.natAddTyOk_mono hty) .refl hrb
              · rw [if_neg hz] at h; exact nomatch h
          · rw [if_neg hadd] at h; exact nomatch h
    · rw [if_neg hbin] at h; exact nomatch h

private theorem step_extractNat_ext (ih : CoreFastSoundExt prim final limit env X fuel) :
    ∀ d e n, natLitSupported X = true →
      extractNatFastP prim (fuel + 1) final limit d e = .ok (some n) →
      Red X d e (.lit (.natVal n)) := by
  intro d e n hnat h
  unfold extractNatFastP at h
  simp only [rawNatLit?FO_eq] at h
  cases hr : rawNatLit? e with
  | some k =>
    simp only [hr] at h
    obtain rfl := Option.some.inj (SilentM.ok.inj h)
    exact red_rawNatLit hnat hr
  | none =>
    simp only [hr] at h
    cases hw : whnfFastP prim fuel final limit d e with
    | error _ => simp only [hw] at h; exact nomatch h
    | ok w =>
      simp only [hw] at h
      exact .trans (ih.whnf d e w hw) (red_rawNatLit hnat (SilentM.ok.inj h))

private theorem step_extractInt_ext (ih : CoreFastSoundExt prim final limit env X fuel) :
    ∀ d e s, natLitSupported X = true →
      extractIntFastP prim (fuel + 1) final limit d e = .ok (some s) →
      Red X d e (intLitExpr s.toInt) := by
  intro d e s hnat h
  have hOfNat {x a : Expr md} (hx : Red X d x (.app (.const intOfNatName []) a))
      (h' : (match extractNatFastP prim fuel final limit d a with
             | .error _ => .error ()
             | .ok optN =>
               match optN with
               | some n => .ok (some ⟨false, n⟩)
               | none => .ok none : SilentM md (Option SignedNat)) = .ok (some s)) :
      Red X d x (intLitExpr s.toInt) := by
    cases hn : extractNatFastP prim fuel final limit d a with
    | error _ => simp only [hn] at h'; exact nomatch h'
    | ok optN =>
      simp only [hn] at h'
      cases optN with
      | none => exact nomatch h'
      | some n =>
        obtain rfl := Option.some.inj (SilentM.ok.inj h')
        rw [SignedNat.toInt_false]
        exact .trans hx (.appArg (ih.extractNat d a n hnat hn))
  have hNegSucc {x a : Expr md} (hx : Red X d x (.app (.const intNegSuccName []) a))
      (h' : (match extractNatFastP prim fuel final limit d a with
             | .error _ => .error ()
             | .ok optN =>
               match optN with
               | some n => .ok (some ⟨true, n + 1⟩)
               | none => .ok none : SilentM md (Option SignedNat)) = .ok (some s)) :
      Red X d x (intLitExpr s.toInt) := by
    cases hn : extractNatFastP prim fuel final limit d a with
    | error _ => simp only [hn] at h'; exact nomatch h'
    | ok optN =>
      simp only [hn] at h'
      cases optN with
      | none => exact nomatch h'
      | some n =>
        obtain rfl := Option.some.inj (SilentM.ok.inj h')
        have hti : (SignedNat.mk true (n + 1)).toInt = Int.negSucc n := rfl
        rw [hti]
        exact .trans hx (.appArg (ih.extractNat d a n hnat hn))
  unfold extractIntFastP at h
  cases hm : matchIntCtorFO e with
  | ofNat a =>
    simp only [hm] at h
    exact hOfNat (matchIntCtorFO_ofNat hm ▸ .refl) h
  | negSucc a =>
    simp only [hm] at h
    exact hNegSucc (matchIntCtorFO_negSucc hm ▸ .refl) h
  | none =>
    simp only [hm] at h
    cases hw : whnfFastP prim fuel final limit d e with
    | error _ => simp only [hw] at h; exact nomatch h
    | ok w =>
      simp only [hw] at h
      cases hmw : matchIntCtorFO w with
      | ofNat a =>
        simp only [hmw] at h
        exact hOfNat (matchIntCtorFO_ofNat hmw ▸ ih.whnf d e w hw) h
      | negSucc a =>
        simp only [hmw] at h
        exact hNegSucc (matchIntCtorFO_negSucc hmw ▸ ih.whnf d e w hw) h
      | none => simp only [hmw] at h; exact nomatch h

private theorem step_extractBvOfNat_ext (hag : EnvAgree final limit env)
    (hext : EnvExtAssumed env X) (ih : CoreFastSoundExt prim final limit env X fuel) :
    ∀ d w e n, natLitSupported X = true →
      extractBvOfNatFastP prim (fuel + 1) final limit d w e = .ok (some n) →
      Red X d e (.app (.app (.const bitVecOfNatName []) (.lit (.natVal w))) (.lit (.natVal n))) := by
  intro d w e n hnat h
  have hMatch {x : Expr md} {p : BvOfNatParts md}
      (hx : Red X d x (.app (.app (.const bitVecOfNatName []) p.width) p.val))
      (h' : (match extractNatFastP prim fuel final limit d p.width with
             | .error _ => .error ()
             | .ok optW =>
               match optW with
               | some vw =>
                 if Nat.beq vw w then extractNatFastP prim fuel final limit d p.val
                 else .ok none
               | none => .ok none : SilentM md (Option Nat)) = .ok (some n)) :
      Red X d x (.app (.app (.const bitVecOfNatName []) (.lit (.natVal w))) (.lit (.natVal n))) := by
    cases hw : extractNatFastP prim fuel final limit d p.width with
    | error _ => simp only [hw] at h'; exact nomatch h'
    | ok optW =>
      simp only [hw] at h'
      cases optW with
      | none => exact nomatch h'
      | some vw =>
        dsimp only at h'
        by_cases heq : Nat.beq vw w = true
        · rw [if_pos heq] at h'
          obtain rfl : vw = w := Nat.eq_of_beq_eq_true heq
          exact .trans hx
            (.trans (.appFn (.appArg (ih.extractNat d p.width vw hnat hw)))
              (.appArg (ih.extractNat d p.val n hnat h')))
        · rw [if_neg heq] at h'; exact nomatch h'
  unfold extractBvOfNatFastP at h
  cases hm : matchBvOfNatFO e with
  | some p =>
    simp only [hm] at h
    exact hMatch (matchBvOfNatFO_some hm ▸ .refl) h
  | none =>
    simp only [hm] at h
    cases hwc : whnfCoreFastP prim fuel final limit d false e with
    | error _ => simp only [hwc] at h; exact nomatch h
    | ok w1 =>
      simp only [hwc] at h
      cases hmw : matchBvOfNatFO w1 with
      | some p =>
        simp only [hmw] at h
        exact hMatch (matchBvOfNatFO_some hmw ▸ ih.whnfCore d false e w1 hwc) h
      | none =>
        simp only [hmw] at h
        rw [unfoldDefinitionIdx_eq hag] at h
        cases hud : unfoldDefinition env w1 with
        | none => simp only [hud] at h; exact nomatch h
        | some w2 =>
          simp only [hud] at h
          exact .trans (ih.whnfCore d false e w1 hwc)
            (.trans (.delta (hext.unfoldDefinition_mono hud)) (ih.extractBvOfNat d w w2 n hnat h))

private theorem step_extractChar_ext (hag : EnvAgree final limit env)
    (hext : EnvExtAssumed env X) (ih : CoreFastSoundExt prim final limit env X fuel) :
    ∀ d e cp, natLitSupported X = true →
      extractCharFastP prim (fuel + 1) final limit d e = .ok (some cp) →
      isValidCharScalarFO cp = true ∧
        Red X d e (.app (.const charOfNatName []) (.lit (.natVal cp))) := by
  intro d e cp hnat h
  have hMatch {x a : Expr md} (hx : Red X d x (.app (.const charOfNatName []) a))
      (h' : (match extractNatFastP prim fuel final limit d a with
             | .error _ => .error ()
             | .ok optCp =>
               match optCp with
               | some c => if isValidCharScalarFO c then .ok (some c) else .ok none
               | none => .ok none : SilentM md (Option Nat)) = .ok (some cp)) :
      isValidCharScalarFO cp = true ∧
        Red X d x (.app (.const charOfNatName []) (.lit (.natVal cp))) := by
    cases hn : extractNatFastP prim fuel final limit d a with
    | error _ => simp only [hn] at h'; exact nomatch h'
    | ok optCp =>
      simp only [hn] at h'
      cases optCp with
      | none => exact nomatch h'
      | some c =>
        dsimp only at h'
        by_cases hv : isValidCharScalarFO c = true
        · rw [if_pos hv] at h'
          obtain rfl := Option.some.inj (SilentM.ok.inj h')
          exact ⟨hv, .trans hx (.appArg (ih.extractNat d a c hnat hn))⟩
        · rw [if_neg hv] at h'; exact nomatch h'
  unfold extractCharFastP at h
  cases hm : matchCharOfNatFO e with
  | some a =>
    simp only [hm] at h
    exact hMatch (matchCharOfNatFO_some hm ▸ .refl) h
  | none =>
    simp only [hm] at h
    cases hwc : whnfCoreFastP prim fuel final limit d false e with
    | error _ => simp only [hwc] at h; exact nomatch h
    | ok w1 =>
      simp only [hwc] at h
      cases hmw : matchCharOfNatFO w1 with
      | some a =>
        simp only [hmw] at h
        exact hMatch (matchCharOfNatFO_some hmw ▸ ih.whnfCore d false e w1 hwc) h
      | none =>
        simp only [hmw] at h
        have hUnfold (hu : (match unfoldDefinitionIdx final limit w1 with
            | some w2 => extractCharFastP prim fuel final limit d w2
            | none => .ok none) = .ok (some cp)) :
            isValidCharScalarFO cp = true ∧
              Red X d e (.app (.const charOfNatName []) (.lit (.natVal cp))) := by
          rw [unfoldDefinitionIdx_eq hag] at hu
          cases hud : unfoldDefinition env w1 with
          | none => simp only [hud] at hu; exact nomatch hu
          | some w2 =>
            simp only [hud] at hu
            obtain ⟨hv, hr⟩ := ih.extractChar d w2 cp hnat hu
            exact ⟨hv, .trans (ih.whnfCore d false e w1 hwc) (.trans (.delta (hext.unfoldDefinition_mono hud)) hr)⟩
        by_cases hpc : (prim.any && isPrimRedCandidate prim w1) = true
        · rw [if_pos hpc] at h
          cases hrp : reducePrimFastP prim fuel final limit d w1 with
          | error _ => simp only [hrp] at h; exact nomatch h
          | ok optR =>
            simp only [hrp] at h
            cases optR with
            | some w2 =>
              obtain ⟨hv, hr⟩ := ih.extractChar d w2 cp hnat h
              exact ⟨hv, .trans (ih.whnfCore d false e w1 hwc) (.trans (ih.reducePrim d w1 w2 hrp) hr)⟩
            | none => exact hUnfold h
        · rw [if_neg hpc] at h
          exact hUnfold h

private theorem step_foldCharList_ext (ih : CoreFastSoundExt prim final limit env X fuel) :
    ∀ d e buf, strLitSupported X = true →
      foldCharListFastP prim (fuel + 1) final limit d e = .ok (some buf) →
      ∃ cs : List Char, buf.bytes = cs.flatMap String.utf8EncodeChar ∧
        Red X d e (strLitList cs) := by
  intro d e buf hstr h
  have hnat := natLitSupported_of_strLitSupported hstr
  have hTyRed : ∀ tyE : Expr md,
      (if isCharConstFO tyE then .ok true
       else
         match whnfFastP prim fuel final limit d tyE with
         | .error _ => .error ()
         | .ok wTy => .ok (isCharConstFO wTy) : SilentM md Bool) = .ok true →
      Red X d tyE (.const charName []) := by
    intro tyE ht
    by_cases hc : isCharConstFO tyE = true
    · exact isCharConstFO_eq_true hc ▸ .refl
    · rw [if_neg hc] at ht
      cases hw : whnfFastP prim fuel final limit d tyE with
      | error _ => simp only [hw] at ht; exact nomatch ht
      | ok wTy =>
        simp only [hw] at ht
        exact isCharConstFO_eq_true (SilentM.ok.inj ht) ▸ ih.whnf d tyE wTy hw
  have hAfterStep : ∀ (st : CharListStep md),
      (match st with
       | .none => True
       | .nil tyE => Red X d e (.app (.const listNilName [.zero]) tyE)
       | .cons tyE chE tlE =>
         Red X d e (.app (.app (.app (.const listConsName [.zero]) tyE) chE) tlE)) →
      (match st with
       | .none => .ok none
       | .nil tyE =>
         let tyOk : SilentM md Bool :=
           if isCharConstFO tyE then .ok true
           else
             match whnfFastP prim fuel final limit d tyE with
             | .error _ => .error ()
             | .ok wTy => .ok (isCharConstFO wTy)
         match tyOk with
         | .error _ => .error ()
         | .ok ok =>
           match ok with
           | true => .ok (some Utf8Buf.empty)
           | false => .ok none
       | .cons tyE chE tlE =>
         let tyOk : SilentM md Bool :=
           if isCharConstFO tyE then .ok true
           else
             match whnfFastP prim fuel final limit d tyE with
             | .error _ => .error ()
             | .ok wTy => .ok (isCharConstFO wTy)
         match tyOk with
         | .error _ => .error ()
         | .ok ok =>
           match ok with
           | false => .ok none
           | true =>
             match extractCharFastP prim fuel final limit d chE with
             | .error _ => .error ()
             | .ok optCp =>
               match optCp with
               | none => .ok none
               | some cp =>
                 match hcp : isValidCharScalarFO cp with
                 | false => .ok none
                 | true =>
                   match foldCharListFastP prim fuel final limit d tlE with
                   | .error _ => .error ()
                   | .ok optTl =>
                     match optTl with
                     | none => .ok none
                     | some tlBuf => .ok (some (Utf8Buf.prependChar cp hcp tlBuf)) :
        SilentM md (Option Utf8Buf)) = .ok (some buf) →
      ∃ cs : List Char, buf.bytes = cs.flatMap String.utf8EncodeChar ∧
        Red X d e (strLitList cs) := by
    intro st hst h'
    cases st with
    | none => exact nomatch h'
    | nil tyE =>
      dsimp only at h'
      cases htok : (if isCharConstFO tyE then SilentM.ok true
          else match whnfFastP prim fuel final limit d tyE with
            | .error _ => SilentM.error ()
            | .ok wTy => SilentM.ok (isCharConstFO wTy) : SilentM md Bool) with
      | error _ => simp only [htok] at h'; exact nomatch h'
      | ok ok =>
        simp only [htok] at h'
        cases ok with
        | false => exact nomatch h'
        | true =>
          obtain rfl := Option.some.inj (SilentM.ok.inj h')
          exact ⟨[], rfl, .trans hst (.appArg (hTyRed tyE htok))⟩
    | cons tyE chE tlE =>
      dsimp only at h'
      cases htok : (if isCharConstFO tyE then SilentM.ok true
          else match whnfFastP prim fuel final limit d tyE with
            | .error _ => SilentM.error ()
            | .ok wTy => SilentM.ok (isCharConstFO wTy) : SilentM md Bool) with
      | error _ => simp only [htok] at h'; exact nomatch h'
      | ok ok =>
        simp only [htok] at h'
        cases ok with
        | false => exact nomatch h'
        | true =>
          cases hch : extractCharFastP prim fuel final limit d chE with
          | error _ => simp only [hch] at h'; exact nomatch h'
          | ok optCp =>
            simp only [hch] at h'
            cases optCp with
            | none => exact nomatch h'
            | some cp =>
              dsimp only at h'
              split at h'
              · exact nomatch h'
              · rename_i hcp
                cases htl : foldCharListFastP prim fuel final limit d tlE with
                | error _ => simp only [htl] at h'; exact nomatch h'
                | ok optTl =>
                  simp only [htl] at h'
                  cases optTl with
                  | none => exact nomatch h'
                  | some tlBuf =>
                    obtain rfl := Option.some.inj (SilentM.ok.inj h')
                    obtain ⟨_, hredCh⟩ := ih.extractChar d chE cp hnat hch
                    obtain ⟨cs, htlBytes, hredTl⟩ := ih.foldCharList d tlE tlBuf hstr htl
                    let ch : Char := Char.ofNatAux cp (isValidCharScalarFO_valid hcp)
                    have hchNat : ch.toNat = cp := rfl
                    refine ⟨ch :: cs, ?_, ?_⟩
                    · change primUtf8EncodePrepend (UInt32.ofNat cp).toNat tlBuf.bytes =
                        String.utf8EncodeChar ch ++ cs.flatMap String.utf8EncodeChar
                      rw [uint32_ofNat_toNat_of_valid hcp, ← hchNat,
                        primUtf8EncodePrepend_char ch tlBuf.bytes, htlBytes]
                    · have htyR := hTyRed tyE htok
                      rw [← hchNat] at hredCh
                      exact .trans hst
                        (.trans (.appFn (.appFn (.appArg htyR)))
                          (.trans (.appFn (.appArg hredCh)) (.appArg hredTl)))
  unfold foldCharListFastP at h
  cases hm : matchCharListHeadFO e with
  | nil tyE =>
    simp only [hm] at h
    exact hAfterStep (.nil tyE) (matchCharListHeadFO_nil hm ▸ .refl) h
  | cons tyE chE tlE =>
    simp only [hm] at h
    exact hAfterStep (.cons tyE chE tlE) (matchCharListHeadFO_cons hm ▸ .refl) h
  | none =>
    simp only [hm] at h
    cases hw : whnfFastP prim fuel final limit d e with
    | error _ => simp only [hw] at h; exact nomatch h
    | ok w =>
      simp only [hw] at h
      cases hmw : matchCharListHeadFO w with
      | none => simp only [hmw] at h; exact nomatch h
      | nil tyE =>
        simp only [hmw] at h
        have hred : Red X d e (.app (.const listNilName [.zero]) tyE) :=
          matchCharListHeadFO_nil hmw ▸ ih.whnf d e w hw
        exact hAfterStep (.nil tyE) hred h
      | cons tyE chE tlE =>
        simp only [hmw] at h
        have hred : Red X d e (.app (.app (.app (.const listConsName [.zero]) tyE) chE) tlE) :=
          matchCharListHeadFO_cons hmw ▸ ih.whnf d e w hw
        exact hAfterStep (.cons tyE chE tlE) hred h

private theorem step_reducePrimUn1_ext (hag : EnvAgree final limit env)
    (hext : EnvExtAssumed env X) (hprim : PrimEnableValid prim X)
    (ih : CoreFastSoundExt prim final limit env X fuel) :
    ∀ d r a out,
      isPrimArity1Role prim r = true → (X.find? (.role r)).isSome = true →
      reducePrimUn1FastP prim (fuel + 1) final limit d r a = .ok (some out) →
      Red X d (.app (.const (.role r) []) a) out := by
  intro d r a out hrole hfind h
  unfold reducePrimUn1FastP at h
  by_cases h1 : roleEqFO r .stringOfList = true
  · rw [if_pos h1] at h
    obtain rfl : r = .stringOfList := by rw [roleEqFO_eq, beq_iff_eq] at h1; exact h1
    by_cases hs : strLitSupportedIdx final limit = true
    · rw [if_pos hs] at h
      rw [strLitSupportedIdx_eq hag] at hs
      have hsX := hext.strLitSupported_mono hs
      cases hf : foldCharListFastP prim fuel final limit d a with
      | error _ => simp only [hf] at h; exact nomatch h
      | ok optBuf =>
        simp only [hf] at h
        cases optBuf with
        | none => exact nomatch h
        | some buf =>
          obtain rfl := Option.some.inj (SilentM.ok.inj h)
          obtain ⟨cs, hbytes, hredA⟩ := ih.foldCharList d a buf hsX hf
          have hstrEq : buf.toString = String.ofList cs := utf8Buf_toString_of_chars buf cs hbytes
          have htlEq : buf.toString.toList = cs := by rw [hstrEq, String.toList_ofList]
          have hctor : strLitToConstructor (md := md) buf.toString =
              .app (.const stringOfListName []) (strLitList cs) := by
            rw [strLitToConstructor_eq, htlEq]
          exact .trans (.appArg hredA) (hctor ▸ .strLitFold hsX)
    · rw [if_neg hs] at h; exact nomatch h
  rw [if_neg h1] at h
  by_cases h2 : isIntUn1Role r = true
  · rw [if_pos h2] at h
    unfold isIntUn1Role at h2
    unfold intUn1CapOk at h
    by_cases hneg : roleEqFO r .intNeg = true
    · rw [if_pos hneg] at h
      obtain rfl : r = .intNeg := by rw [roleEqFO_eq, beq_iff_eq] at hneg; exact hneg
      have hInt : IntPrimEqns X := hprim.1 hrole
      by_cases hs : intCtorsSupportedIdx final limit = true
      · rw [if_pos hs] at h
        rw [intCtorsSupportedIdx_eq hag] at hs
        have hnatX := hext.natLitSupported_mono (natLitSupported_of_intCtorsSupported hs)
        cases ha : extractIntFastP prim fuel final limit d a with
        | error _ => simp only [ha] at h; exact nomatch h
        | ok optA =>
          simp only [ha] at h
          cases optA with
          | none => exact nomatch h
          | some sa =>
            change SilentM.ok (some (mkIntExpr (primIntNeg sa))) = .ok (some out) at h
            obtain rfl := Option.some.inj (SilentM.ok.inj h)
            rw [mkIntExpr_eq, primIntNeg_toInt]
            exact .trans (.appArg (ih.extractInt d a sa hnatX ha))
              (hInt.intNeg d sa.toInt hfind)
      · rw [if_neg hs] at h; exact nomatch h
    · rw [if_neg hneg] at h
      have hna : r = .intNatAbs := by
        simp only [roleEqFO_eq, Bool.or_eq_true, beq_iff_eq] at h2 hneg
        rcases h2 with rfl | rfl
        · exact absurd rfl hneg
        · rfl
      subst hna
      have hInt : IntPrimEqns X := hprim.1 hrole
      by_cases hs : natLitSupportedIdx final limit = true
      · rw [if_pos hs] at h
        rw [natLitSupportedIdx_eq hag] at hs
        have hnatX := hext.natLitSupported_mono hs
        cases ha : extractIntFastP prim fuel final limit d a with
        | error _ => simp only [ha] at h; exact nomatch h
        | ok optA =>
          simp only [ha] at h
          cases optA with
          | none => exact nomatch h
          | some sa =>
            change SilentM.ok (some (.lit (.natVal (primIntNatAbs sa)))) = .ok (some out) at h
            obtain rfl := Option.some.inj (SilentM.ok.inj h)
            rw [primIntNatAbs_eq]
            exact .trans (.appArg (ih.extractInt d a sa hnatX ha)) (hInt.intNatAbs d sa.toInt hfind)
      · rw [if_neg hs] at h; exact nomatch h
  rw [if_neg h2] at h
  by_cases h4 : roleEqFO r .charUtf8Size = true
  · rw [if_pos h4] at h
    obtain rfl : r = .charUtf8Size := by rw [roleEqFO_eq, beq_iff_eq] at h4; exact h4
    have hStr : StrPrimEqns X := hprim.2.2 hrole
    by_cases hs : natLitSupportedIdx final limit = true
    · rw [if_pos hs] at h
      rw [natLitSupportedIdx_eq hag] at hs
      have hnatX := hext.natLitSupported_mono hs
      cases ha : extractCharFastP prim fuel final limit d a with
      | error _ => simp only [ha] at h; exact nomatch h
      | ok optCp =>
        simp only [ha] at h
        cases optCp with
        | none => exact nomatch h
        | some cp =>
          obtain rfl := Option.some.inj (SilentM.ok.inj h)
          obtain ⟨hcp, hredA⟩ := ih.extractChar d a cp hnatX ha
          let ch : Char := Char.ofNatAux cp (isValidCharScalarFO_valid hcp)
          have hchNat : ch.toNat = cp := rfl
          rw [← hchNat, primCharUtf8Size_eq ch]
          rw [← hchNat] at hredA
          exact .trans (.appArg hredA) (hStr.charUtf8Size d ch hfind)
    · rw [if_neg hs] at h; exact nomatch h
  rw [if_neg h4] at h
  by_cases h5 : isStrLitUn1Role r = true
  · rw [if_pos h5] at h
    unfold isStrLitUn1Role at h5
    unfold strLitUn1CapOk at h
    by_cases hub : roleEqFO r .stringUtf8ByteSize = true
    · rw [if_pos hub] at h
      obtain rfl : r = .stringUtf8ByteSize := by rw [roleEqFO_eq, beq_iff_eq] at hub; exact hub
      have hStr : StrPrimEqns X := hprim.2.2 hrole
      by_cases hs : natLitSupportedIdx final limit = true
      · rw [if_pos hs] at h
        cases hw : whnfFastP prim fuel final limit d a with
        | error _ => simp only [hw] at h; exact nomatch h
        | ok wa =>
          simp only [hw] at h
          cases hsl : exprAsStrLit? wa with
          | none => simp only [hsl] at h; exact nomatch h
          | some s =>
            simp only [hsl] at h
            change SilentM.ok (some (.lit (.natVal (primBytesLen s.toByteArray.data.toList)))) = .ok (some out) at h
            obtain rfl := Option.some.inj (SilentM.ok.inj h)
            rw [primBytesLen_eq s]
            exact .trans (.appArg (exprAsStrLit?_eq_some hsl ▸ ih.whnf d a wa hw))
              (hStr.strUtf8ByteSize d s hfind)
      · rw [if_neg hs] at h; exact nomatch h
    rw [if_neg hub] at h
    by_cases hbk : roleEqFO r .stringBack = true
    · rw [if_pos hbk] at h
      obtain rfl : r = .stringBack := by rw [roleEqFO_eq, beq_iff_eq] at hbk; exact hbk
      have hStr : StrPrimEqns X := hprim.2.2 hrole
      by_cases hs : strLitSupportedIdx final limit = true
      · rw [if_pos hs] at h
        cases hw : whnfFastP prim fuel final limit d a with
        | error _ => simp only [hw] at h; exact nomatch h
        | ok wa =>
          simp only [hw] at h
          cases hsl : exprAsStrLit? wa with
          | none => simp only [hsl] at h; exact nomatch h
          | some s =>
            simp only [hsl] at h
            change SilentM.ok (some (.app (.const charOfNatName [])
              (.lit (.natVal (primUtf8LastChar s.toByteArray.data.toList))))) = .ok (some out) at h
            obtain rfl := Option.some.inj (SilentM.ok.inj h)
            rw [primUtf8LastChar_eq s]
            exact .trans (.appArg (exprAsStrLit?_eq_some hsl ▸ ih.whnf d a wa hw))
              (hStr.strBack d s hfind)
      · rw [if_neg hs] at h; exact nomatch h
    rw [if_neg hbk] at h
    have hba : r = .stringToByteArray := by
      simp only [roleEqFO_eq, Bool.or_eq_true, beq_iff_eq] at h5 hub hbk
      rcases h5 with (rfl | rfl) | rfl
      · exact absurd rfl hub
      · exact absurd rfl hbk
      · rfl
    subst hba
    have hStr : StrPrimEqns X := hprim.2.2 hrole
    by_cases hs : strToBASupportedIdx final limit = true
    · rw [if_pos hs] at h
      cases hw : whnfFastP prim fuel final limit d a with
      | error _ => simp only [hw] at h; exact nomatch h
      | ok wa =>
        simp only [hw] at h
        cases hsl : exprAsStrLit? wa with
        | none => simp only [hsl] at h; exact nomatch h
        | some s =>
          simp only [hsl] at h
          change SilentM.ok (if primBytesIsEmpty s.toByteArray.data.toList then
            some (.const byteArrayEmptyName []) else none) = .ok (some out) at h
          by_cases hemp : primBytesIsEmpty s.toByteArray.data.toList = true
          · rw [if_pos hemp] at h
            obtain rfl := Option.some.inj (SilentM.ok.inj h)
            have hs0 : s = "" := (primBytesIsEmpty_eq s).mp hemp
            subst hs0
            exact .trans (.appArg (exprAsStrLit?_eq_some hsl ▸ ih.whnf d a wa hw))
              (hStr.strToByteArrayEmpty d hfind)
          · rw [if_neg hemp] at h; exact nomatch h
    · rw [if_neg hs] at h; exact nomatch h
  rw [if_neg h5] at h; exact nomatch h

private theorem step_reducePrimBin2_ext (hag : EnvAgree final limit env)
    (hext : EnvExtAssumed env X) (hprim : PrimEnableValid prim X)
    (ih : CoreFastSoundExt prim final limit env X fuel) :
    ∀ d r a b out,
      isPrimArity2Role prim r = true → (X.find? (.role r)).isSome = true →
      reducePrimBin2FastP prim (fuel + 1) final limit d r a b = .ok (some out) →
      Red X d (.app (.app (.const (.role r) []) a) b) out := by
  intro d r a b out hrole hfind h
  unfold reducePrimBin2FastP at h
  by_cases hg1 : isIntBin2Role r = true
  · rw [if_pos hg1] at h
    unfold isIntBin2Role at hg1
    by_cases hs : intCtorsSupportedIdx final limit = true
    · rw [if_pos hs] at h
      rw [intCtorsSupportedIdx_eq hag] at hs
      have hnat := hext.natLitSupported_mono (natLitSupported_of_intCtorsSupported hs)
      cases ha : extractIntFastP prim fuel final limit d a with
      | error _ => simp only [ha] at h; exact nomatch h
      | ok optA =>
        simp only [ha] at h
        cases optA with
        | none => exact nomatch h
        | some sa =>
          cases hb : extractIntFastP prim fuel final limit d b with
          | error _ => simp only [hb] at h; exact nomatch h
          | ok optB =>
            simp only [hb] at h
            cases optB with
            | none => exact nomatch h
            | some sb =>
              try dsimp only at h
              unfold evalIntBin2Prim at h
              have hargs : Red X d (.app (.app (.const (.role r) []) a) b)
                  (.app (.app (.const (.role r) []) (intLitExpr sa.toInt)) (intLitExpr sb.toInt)) :=
                .trans (.appFn (.appArg (ih.extractInt d a sa hnat ha)))
                  (.appArg (ih.extractInt d b sb hnat hb))
              simp only [roleEqFO_eq, Bool.or_eq_true, beq_iff_eq] at hg1
              by_cases ha1 : roleEqFO r .intAdd = true
              · rw [if_pos ha1] at h
                obtain rfl : r = .intAdd := by rw [roleEqFO_eq, beq_iff_eq] at ha1; exact ha1
                obtain rfl := Option.some.inj (SilentM.ok.inj h)
                rw [mkIntExpr_eq, primIntAdd_toInt]
                exact .trans hargs ((hprim.1 hrole).intAdd d sa.toInt sb.toInt hfind)
              rw [if_neg ha1] at h
              by_cases ha2 : roleEqFO r .intSub = true
              · rw [if_pos ha2] at h
                obtain rfl : r = .intSub := by rw [roleEqFO_eq, beq_iff_eq] at ha2; exact ha2
                obtain rfl := Option.some.inj (SilentM.ok.inj h)
                rw [mkIntExpr_eq, primIntSub_toInt]
                exact .trans hargs ((hprim.1 hrole).intSub d sa.toInt sb.toInt hfind)
              rw [if_neg ha2] at h
              by_cases ha3 : roleEqFO r .intMul = true
              · rw [if_pos ha3] at h
                obtain rfl : r = .intMul := by rw [roleEqFO_eq, beq_iff_eq] at ha3; exact ha3
                obtain rfl := Option.some.inj (SilentM.ok.inj h)
                rw [mkIntExpr_eq, primIntMul_toInt]
                exact .trans hargs ((hprim.1 hrole).intMul d sa.toInt sb.toInt hfind)
              rw [if_neg ha3] at h
              by_cases ha4 : roleEqFO r .intEdiv = true
              · rw [if_pos ha4] at h
                obtain rfl : r = .intEdiv := by rw [roleEqFO_eq, beq_iff_eq] at ha4; exact ha4
                obtain rfl := Option.some.inj (SilentM.ok.inj h)
                rw [mkIntExpr_eq, primIntEdiv_toInt]
                exact .trans hargs ((hprim.1 hrole).intEdiv d sa.toInt sb.toInt hfind)
              rw [if_neg ha4] at h
              have hr5 : r = .intEmod := by
                simp only [roleEqFO_eq, beq_iff_eq] at ha1 ha2 ha3 ha4
                rcases hg1 with (((rfl | rfl) | rfl) | rfl) | rfl
                · exact absurd rfl ha1
                · exact absurd rfl ha2
                · exact absurd rfl ha3
                · exact absurd rfl ha4
                · rfl
              subst hr5
              obtain rfl := Option.some.inj (SilentM.ok.inj h)
              rw [mkIntExpr_eq, primIntEmod_toInt]
              exact .trans hargs ((hprim.1 hrole).intEmod d sa.toInt sb.toInt hfind)
    · rw [if_neg hs] at h; exact nomatch h
  rw [if_neg hg1] at h
  by_cases hg2 : isIntNatRole r = true
  · rw [if_pos hg2] at h
    unfold isIntNatRole at hg2
    by_cases hs : intCtorsSupportedIdx final limit = true
    · rw [if_pos hs] at h
      rw [intCtorsSupportedIdx_eq hag] at hs
      have hnat := hext.natLitSupported_mono (natLitSupported_of_intCtorsSupported hs)
      cases ha : extractIntFastP prim fuel final limit d a with
      | error _ => simp only [ha] at h; exact nomatch h
      | ok optA =>
        simp only [ha] at h
        cases optA with
        | none => exact nomatch h
        | some sa =>
          cases hb : extractNatFastP prim fuel final limit d b with
          | error _ => simp only [hb] at h; exact nomatch h
          | ok optN =>
            simp only [hb] at h
            cases optN with
            | none => exact nomatch h
            | some n =>
              try dsimp only at h
              unfold evalIntNatPrim at h
              have hargs : Red X d (.app (.app (.const (.role r) []) a) b)
                  (.app (.app (.const (.role r) []) (intLitExpr sa.toInt)) (.lit (.natVal n))) :=
                .trans (.appFn (.appArg (ih.extractInt d a sa hnat ha)))
                  (.appArg (ih.extractNat d b n hnat hb))
              simp only [roleEqFO_eq, Bool.or_eq_true, beq_iff_eq] at hg2
              by_cases hb1 : roleEqFO r .intPow = true
              · rw [if_pos hb1] at h
                obtain rfl : r = .intPow := by rw [roleEqFO_eq, beq_iff_eq] at hb1; exact hb1
                by_cases hcap : (Nat.ble n primCapMax &&
                    (Nat.ble sa.mag 2 || Nat.ble n 1 || Nat.beq (Nat.shiftRight sa.mag (primCapMax / n)) 0)) = true
                · rw [if_pos hcap] at h
                  obtain rfl := Option.some.inj (SilentM.ok.inj h)
                  rw [mkIntExpr_eq, primIntPow_toInt]
                  simp only [Bool.and_eq_true, Bool.or_eq_true] at hcap
                  have hmag : sa.toInt.natAbs = sa.mag := by
                    unfold SignedNat.toInt
                    by_cases h0 : sa.mag = 0
                    · simp [h0]
                    · cases sa.neg <;> simp [h0]
                  have hbit : sa.toInt.natAbs > 2 → n > 1 → Nat.shiftRight sa.toInt.natAbs (16777216 / n) = 0 := by
                    rw [hmag]
                    intro hm hn
                    rcases hcap.2 with (h1 | h2) | h3
                    · exact absurd (Nat.le_of_ble_eq_true h1) (by omega)
                    · exact absurd (Nat.le_of_ble_eq_true h2) (by omega)
                    · exact Nat.eq_of_beq_eq_true h3
                  exact .trans hargs
                    ((hprim.1 hrole).intPow d sa.toInt n (Nat.le_of_ble_eq_true hcap.1) hbit hfind)
                · rw [if_neg hcap] at h; exact nomatch h
              rw [if_neg hb1] at h
              by_cases hb2 : roleEqFO r .intBmod = true
              · rw [if_pos hb2] at h
                obtain rfl : r = .intBmod := by rw [roleEqFO_eq, beq_iff_eq] at hb2; exact hb2
                obtain rfl := Option.some.inj (SilentM.ok.inj h)
                rw [mkIntExpr_eq, primIntBmod_toInt]
                exact .trans hargs ((hprim.1 hrole).intBmod d sa.toInt n hfind)
              rw [if_neg hb2] at h
              have hr3 : r = .intBdiv := by
                simp only [roleEqFO_eq, beq_iff_eq] at hb1 hb2
                rcases hg2 with (rfl | rfl) | rfl
                · exact absurd rfl hb1
                · exact absurd rfl hb2
                · rfl
              subst hr3
              obtain rfl := Option.some.inj (SilentM.ok.inj h)
              rw [mkIntExpr_eq, primIntBdiv_toInt]
              exact .trans hargs ((hprim.1 hrole).intBdiv d sa.toInt n hfind)
    · rw [if_neg hs] at h; exact nomatch h
  rw [if_neg hg2] at h
  by_cases hg3 : roleEqFO r .bitVecToNat = true
  · rw [if_pos hg3] at h
    obtain rfl : r = .bitVecToNat := by rw [roleEqFO_eq, beq_iff_eq] at hg3; exact hg3
    have hBv : BitVecPrimEqns X := hprim.2.1 hrole
    by_cases hs : natLitSupportedIdx final limit = true
    · rw [if_pos hs] at h
      rw [natLitSupportedIdx_eq hag] at hs
      have hnatX := hext.natLitSupported_mono hs
      cases ha : extractNatFastP prim fuel final limit d a with
      | error _ => simp only [ha] at h; exact nomatch h
      | ok optW =>
        simp only [ha] at h
        cases optW with
        | none => exact nomatch h
        | some w =>
          dsimp only at h
          by_cases hcap : Nat.ble w primCapMax = true
          · rw [if_pos hcap] at h
            cases hb : extractBvOfNatFastP prim fuel final limit d w b with
            | error _ => simp only [hb] at h; exact nomatch h
            | ok optN =>
              simp only [hb] at h
              cases optN with
              | none => exact nomatch h
              | some n =>
                obtain rfl := Option.some.inj (SilentM.ok.inj h)
                rw [primBitVecToNat_eq]
                exact .trans (.appFn (.appArg (ih.extractNat d a w hnatX ha)))
                  (.trans (.appArg (ih.extractBvOfNat d w b n hnatX hb))
                    (hBv.bitVecToNat d w n (Nat.le_of_ble_eq_true hcap) hfind))
          · rw [if_neg hcap] at h; exact nomatch h
    · rw [if_neg hs] at h; exact nomatch h
  rw [if_neg hg3] at h
  by_cases hg4 : isStrLitBin2Role r = true
  · rw [if_pos hg4] at h
    unfold isStrLitBin2Role at hg4
    unfold strLitBin2CapOk at h
    by_cases hdeq : roleEqFO r .stringDecEq = true
    · rw [if_pos hdeq] at h
      obtain rfl : r = .stringDecEq := by rw [roleEqFO_eq, beq_iff_eq] at hdeq; exact hdeq
      have hStr : StrPrimEqns X := hprim.2.2 hrole
      by_cases hs : strDecEqSupportedIdx final limit = true
      · rw [if_pos hs] at h
        cases hwa : whnfFastP prim fuel final limit d a with
        | error _ => simp only [hwa] at h; exact nomatch h
        | ok wa =>
          simp only [hwa] at h
          cases hs1 : exprAsStrLit? wa with
          | none => simp only [hs1] at h; exact nomatch h
          | some s₁ =>
            simp only [hs1] at h
            cases hwb : whnfFastP prim fuel final limit d b with
            | error _ => simp only [hwb] at h; exact nomatch h
            | ok wb =>
              simp only [hwb] at h
              cases hs2 : exprAsStrLit? wb with
              | none => simp only [hs2] at h; exact nomatch h
              | some s₂ =>
                simp only [hs2] at h
                change SilentM.ok (if primBytesEq s₁.toByteArray.data.toList s₂.toByteArray.data.toList then
                  some (mkStrDecEqReflExpr s₁) else none) = .ok (some out) at h
                by_cases heq : primBytesEq s₁.toByteArray.data.toList s₂.toByteArray.data.toList = true
                · rw [if_pos heq] at h
                  obtain rfl := Option.some.inj (SilentM.ok.inj h)
                  have hsEq : s₁ = s₂ := beq_iff_eq.mp (primBytesEq_eq s₁ s₂ ▸ heq)
                  subst hsEq
                  exact .trans (.appFn (.appArg (exprAsStrLit?_eq_some hs1 ▸ ih.whnf d a wa hwa)))
                    (.trans (.appArg (exprAsStrLit?_eq_some hs2 ▸ ih.whnf d b wb hwb))
                      (hStr.strDecEqRefl d s₁ hfind))
                · rw [if_neg heq] at h; exact nomatch h
      · rw [if_neg hs] at h; exact nomatch h
    rw [if_neg hdeq] at h
    have happ : r = .stringAppend := by
      simp only [roleEqFO_eq, Bool.or_eq_true, beq_iff_eq] at hg4 hdeq
      rcases hg4 with rfl | rfl
      · exact absurd rfl hdeq
      · rfl
    subst happ
    have hStr : StrPrimEqns X := hprim.2.2 hrole
    by_cases hs : strLitSupportedIdx final limit = true
    · rw [if_pos hs] at h
      cases hwa : whnfFastP prim fuel final limit d a with
      | error _ => simp only [hwa] at h; exact nomatch h
      | ok wa =>
        simp only [hwa] at h
        cases hs1 : exprAsStrLit? wa with
        | none => simp only [hs1] at h; exact nomatch h
        | some s₁ =>
          simp only [hs1] at h
          cases hwb : whnfFastP prim fuel final limit d b with
          | error _ => simp only [hwb] at h; exact nomatch h
          | ok wb =>
            simp only [hwb] at h
            cases hs2 : exprAsStrLit? wb with
            | none => simp only [hs2] at h; exact nomatch h
            | some s₂ =>
              simp only [hs2] at h
              change SilentM.ok (some (.lit (.strVal (primStringAppend s₁ s₂)))) = .ok (some out) at h
              obtain rfl := Option.some.inj (SilentM.ok.inj h)
              rw [primStringAppend_eq s₁ s₂]
              exact .trans (.appFn (.appArg (exprAsStrLit?_eq_some hs1 ▸ ih.whnf d a wa hwa)))
                (.trans (.appArg (exprAsStrLit?_eq_some hs2 ▸ ih.whnf d b wb hwb))
                  (hStr.strAppend d s₁ s₂ hfind))
    · rw [if_neg hs] at h; exact nomatch h
  rw [if_neg hg4] at h; exact nomatch h

private theorem step_reducePrimTri3_ext (hag : EnvAgree final limit env)
    (hext : EnvExtAssumed env X) (hprim : PrimEnableValid prim X)
    (ih : CoreFastSoundExt prim final limit env X fuel) :
    ∀ d r a b c out,
      isPrimArity3Role prim r = true → (X.find? (.role r)).isSome = true →
      reducePrimTri3FastP prim (fuel + 1) final limit d r a b c = .ok (some out) →
      Red X d (.app (.app (.app (.const (.role r) []) a) b) c) out := by
  intro d r a b c out hrole hfind h
  unfold reducePrimTri3FastP at h
  by_cases hg : roleEqFO r .bitVecUlt = true
  · rw [if_pos hg] at h
    obtain rfl : r = .bitVecUlt := by rw [roleEqFO_eq, beq_iff_eq] at hg; exact hg
    have hBv : BitVecPrimEqns X := hprim.2.1 hrole
    by_cases hs : (natLitSupportedIdx final limit && boolCtorsSupportedIdx final limit) = true
    · rw [if_pos hs] at h
      have hnat : natLitSupported env = true := by
        rw [← natLitSupportedIdx_eq hag]; exact (Bool.and_eq_true _ _ |>.mp hs).1
      have hnatX := hext.natLitSupported_mono hnat
      cases ha : extractNatFastP prim fuel final limit d a with
      | error _ => simp only [ha] at h; exact nomatch h
      | ok optW =>
        simp only [ha] at h
        cases optW with
        | none => exact nomatch h
        | some w =>
          dsimp only at h
          by_cases hcap : Nat.ble w primCapMax = true
          · rw [if_pos hcap] at h
            cases hb : extractBvOfNatFastP prim fuel final limit d w b with
            | error _ => simp only [hb] at h; exact nomatch h
            | ok optL =>
              simp only [hb] at h
              cases optL with
              | none => exact nomatch h
              | some l =>
                cases hc : extractBvOfNatFastP prim fuel final limit d w c with
                | error _ => simp only [hc] at h; exact nomatch h
                | ok optR =>
                  simp only [hc] at h
                  cases optR with
                  | none => exact nomatch h
                  | some rVal =>
                    obtain rfl := Option.some.inj (SilentM.ok.inj h)
                    have hif : (if primBitVecUlt w l rVal then (boolTrueName : Key md) else boolFalseName) =
                        (if l % 2 ^ w < rVal % 2 ^ w then boolTrueName else boolFalseName) := by
                      rw [primBitVecUlt_eq w l rVal]
                      by_cases hlt : l % 2 ^ w < rVal % 2 ^ w
                      · rw [if_pos (decide_eq_true hlt), if_pos hlt]
                      · rw [if_neg (by rw [decide_eq_false hlt]; decide), if_neg hlt]
                    rw [hif]
                    exact .trans (.appFn (.appFn (.appArg (ih.extractNat d a w hnatX ha))))
                      (.trans (.appFn (.appArg (ih.extractBvOfNat d w b l hnatX hb)))
                        (.trans (.appArg (ih.extractBvOfNat d w c rVal hnatX hc))
                          (hBv.bitVecUlt d w l rVal (Nat.le_of_ble_eq_true hcap) hfind)))
          · rw [if_neg hcap] at h; exact nomatch h
    · rw [if_neg hs] at h; exact nomatch h
  rw [if_neg hg] at h; exact nomatch h

private theorem step_reducePrim_ext (hag : EnvAgree final limit env)
    (hext : EnvExtAssumed env X) (ih : CoreFastSoundExt prim final limit env X fuel) :
    ∀ d e out, reducePrimFastP prim (fuel + 1) final limit d e = .ok (some out) →
      Red X d e out := by
  intro d e out h
  unfold reducePrimFastP at h
  cases hcl : classifyPrimRedFO prim e with
  | none => simp only [hcl] at h; exact nomatch h
  | un1 r a =>
    simp only [hcl] at h
    obtain ⟨rfl, hrole⟩ := classifyPrimRedFO_un1 hcl
    by_cases hf : (indexedFind? final limit (.role r)).isSome = true
    · rw [if_pos hf] at h
      rw [hag (.role r)] at hf
      exact ih.reducePrimUn1 d r a out hrole (hext.find_isSome hf) h
    · rw [if_neg hf] at h; exact nomatch h
  | bin2 r a b =>
    simp only [hcl] at h
    obtain ⟨rfl, hrole⟩ := classifyPrimRedFO_bin2 hcl
    by_cases hf : (indexedFind? final limit (.role r)).isSome = true
    · rw [if_pos hf] at h
      rw [hag (.role r)] at hf
      exact ih.reducePrimBin2 d r a b out hrole (hext.find_isSome hf) h
    · rw [if_neg hf] at h; exact nomatch h
  | tri3 r a b c =>
    simp only [hcl] at h
    obtain ⟨rfl, hrole⟩ := classifyPrimRedFO_tri3 hcl
    by_cases hf : (indexedFind? final limit (.role r)).isSome = true
    · rw [if_pos hf] at h
      rw [hag (.role r)] at hf
      exact ih.reducePrimTri3 d r a b c out hrole (hext.find_isSome hf) h
    · rw [if_neg hf] at h; exact nomatch h

private theorem step_iotaCertsSpine_ext (ih : CoreFastSoundExt prim final limit env X fuel) :
    ∀ d lic tySpine subsRev args,
      allBVarClosedFO subsRev = true →
      iotaCertsSpineFastP prim (fuel + 1) final limit d lic tySpine subsRev args = .ok true →
      Certs X d lic (tySpine.instantiateList subsRev 0) args := by
  intro d lic tySpine subsRev args hsubs h
  unfold iotaCertsSpineFastP at h
  cases args with
  | nil => exact .nil
  | cons arg rest =>
    dsimp only at h
    cases hp : exprAsForall? tySpine with
    | none => simp only [hp] at h; exact nomatch h
    | some p =>
      simp only [hp] at h
      have hty := exprAsForall?_eq_some hp; subst hty
      by_cases hbb : Nat.beq (bvarBoundFO arg) 0 = true
      · rw [if_pos hbb] at h
        have hsubs' : allBVarClosedFO (arg :: subsRev) = true := by
          simp only [allBVarClosedFO, hbb, hsubs, Bool.and_self]
        by_cases hsk : (lic && p.bmeta.pw.isNever) = true
        · rw [if_pos hsk] at h
          obtain ⟨hlic, hnev⟩ := Bool.and_eq_true _ _ |>.mp hsk
          have hnext := ih.iotaCertsSpine d lic p.body (arg :: subsRev) rest hsubs' h
          rw [Expr.instantiateList_cons subsRev p.body arg 0] at hnext
          rw [Expr.instantiateList]
          exact .skip hlic hnev hnext
        · rw [if_neg hsk] at h
          cases hta : inferIOFastP prim fuel final limit d arg with
          | error _ => simp only [hta] at h; exact nomatch h
          | ok ta =>
            simp only [hta] at h
            rw [instantiateListClosedFO_eq p.ty subsRev hsubs 0] at h
            cases hde : defeqFastP prim fuel final limit d true ta (p.ty.instantiateList subsRev 0) with
            | error _ => simp only [hde] at h; exact nomatch h
            | ok b =>
              simp only [hde] at h
              cases b with
              | false => exact nomatch h
              | true =>
                have hnext := ih.iotaCertsSpine d lic p.body (arg :: subsRev) rest hsubs' h
                rw [Expr.instantiateList_cons subsRev p.body arg 0] at hnext
                rw [Expr.instantiateList]
                exact .cert (ih.inferIO d arg ta hta) (ih.defeq d true ta _ hde) hnext
      · rw [if_neg hbb] at h; exact nomatch h

private theorem step_defEqList_ext (ih : CoreFastSoundExt prim final limit env X fuel) :
    ∀ d as bs, defEqListFastP prim (fuel + 1) final limit d as bs = .ok true →
      DefEqList X d as bs := by
  intro d as bs h
  unfold defEqListFastP at h
  cases as with
  | nil =>
    cases bs with
    | nil => exact .nil
    | cons _ _ => exact nomatch h
  | cons a as' =>
    cases bs with
    | nil => exact nomatch h
    | cons b bs' =>
      dsimp only at h
      cases h1 : defeqFastP prim fuel final limit d true a b with
      | error _ => simp only [h1] at h; exact nomatch h
      | ok ok1 =>
        simp only [h1] at h
        cases ok1 with
        | false => exact nomatch h
        | true => exact .cons (ih.defeq d true a b h1) (ih.defEqList d as' bs' h)

private theorem step_proofIrrel_ext (hag : EnvAgree final limit env)
    (hext : EnvExtAssumed env X) (ih : CoreFastSoundExt prim final limit env X fuel) :
    ∀ d a b, proofIrrelFastP prim (fuel + 1) final limit d a b = .ok true → DefEq X d a b := by
  intro d a b h
  unfold proofIrrelFastP at h
  cases hta : inferIOFastP prim fuel final limit d a with
  | error _ => simp only [hta] at h; exact nomatch h
  | ok ta =>
    simp only [hta] at h
    cases hwta : whnfFastP prim fuel final limit d ta with
    | error _ => simp only [hwta] at h; exact nomatch h
    | ok wta =>
      simp only [hwta] at h
      by_cases hu : isUnitLikeTyIdx final limit wta = true
      · rw [if_pos hu] at h
        rw [isUnitLikeTyIdx_eq hag] at hu
        cases htb : inferIOFastP prim fuel final limit d b with
        | error _ => simp only [htb] at h; exact nomatch h
        | ok tb =>
          simp only [htb] at h
          cases hwtb : whnfFastP prim fuel final limit d tb with
          | error _ => simp only [hwtb] at h; exact nomatch h
          | ok wtb =>
            simp only [hwtb] at h
            have hub : isUnitLikeTy env wtb = true := by
              rw [← isUnitLikeTyIdx_eq hag]; exact SilentM.ok.inj h
            exact .unitLike (ih.inferIO d a ta hta) (ih.whnf d ta wta hwta)
              (hext.isUnitLikeTy_mono hu)
              (ih.inferIO d b tb htb) (ih.whnf d tb wtb hwtb) (hext.isUnitLikeTy_mono hub)
      · rw [if_neg hu] at h
        cases htta : inferIOFastP prim fuel final limit d ta with
        | error _ => simp only [htta] at h; exact nomatch h
        | ok tta =>
          simp only [htta] at h
          cases hwa : whnfFastP prim fuel final limit d tta with
          | error _ => simp only [hwa] at h; exact nomatch h
          | ok wa =>
            simp only [hwa] at h
            cases hsa : exprAsSort? wa with
            | none => simp only [hsa] at h; exact nomatch h
            | some uT =>
              simp only [hsa] at h
              have hwaS := exprAsSort?_eq_some hsa; subst hwaS
              by_cases hokA : Level.isAlwaysZero uT = true
              · rw [if_pos hokA] at h
                cases htb : inferIOFastP prim fuel final limit d b with
                | error _ => simp only [htb] at h; exact nomatch h
                | ok tb =>
                  simp only [htb] at h
                  cases httb : inferIOFastP prim fuel final limit d tb with
                  | error _ => simp only [httb] at h; exact nomatch h
                  | ok ttb =>
                    simp only [httb] at h
                    cases hwb : whnfFastP prim fuel final limit d ttb with
                    | error _ => simp only [hwb] at h; exact nomatch h
                    | ok wb =>
                      simp only [hwb] at h
                      cases hsb : exprAsSort? wb with
                      | none => simp only [hsb] at h; exact nomatch h
                      | some vT =>
                        simp only [hsb] at h
                        have hwbS := exprAsSort?_eq_some hsb; subst hwbS
                        exact .proofIrrel (ih.inferIO d a ta hta) (ih.inferIO d ta tta htta)
                          (ih.whnf d tta (.sort uT) hwa)
                          (Level.isAlwaysZero_sound hokA)
                          (ih.inferIO d b tb htb) (ih.inferIO d tb ttb httb)
                          (ih.whnf d ttb (.sort vT) hwb)
                          (Level.isAlwaysZero_sound (SilentM.ok.inj h))
              · rw [if_neg hokA] at h; exact nomatch h

private theorem step_propIrrel_ext (hag : EnvAgree final limit env)
    (hext : EnvExtAssumed env X) (ih : CoreFastSoundExt prim final limit env X fuel) :
    ∀ d a b, propIrrelFastP prim (fuel + 1) final limit d a b = .ok true → DefEq X d a b := by
  intro d a b h
  unfold propIrrelFastP at h
  cases hp : proofFastPairIdx final limit a b with
  | no => rw [hp] at h; exact nomatch h
  | yes =>
    obtain ⟨ha, hb⟩ := proofFastPairIdx_yes hag hp
    exact .proofFast (hext.isProofFast_mono a ha) (hext.isProofFast_mono b hb)
  | slow =>
    rw [hp] at h; dsimp only at h
    cases hta : inferIOFastP prim fuel final limit d a with
    | error _ => simp only [hta] at h; exact nomatch h
    | ok ta =>
      simp only [hta] at h
      cases htta : inferIOFastP prim fuel final limit d ta with
      | error _ => simp only [htta] at h; exact nomatch h
      | ok tta =>
        simp only [htta] at h
        cases hwa : whnfFastP prim fuel final limit d tta with
        | error _ => simp only [hwa] at h; exact nomatch h
        | ok wa =>
          simp only [hwa] at h
          cases hsa : exprAsSort? wa with
          | none => simp only [hsa] at h; exact nomatch h
          | some uT =>
            simp only [hsa] at h
            have hwaS := exprAsSort?_eq_some hsa; subst hwaS
            by_cases hokA : Level.isAlwaysZero uT = true
            · rw [if_pos hokA] at h
              cases htb : inferIOFastP prim fuel final limit d b with
              | error _ => simp only [htb] at h; exact nomatch h
              | ok tb =>
                simp only [htb] at h
                cases httb : inferIOFastP prim fuel final limit d tb with
                | error _ => simp only [httb] at h; exact nomatch h
                | ok ttb =>
                  simp only [httb] at h
                  cases hwb : whnfFastP prim fuel final limit d ttb with
                  | error _ => simp only [hwb] at h; exact nomatch h
                  | ok wb =>
                    simp only [hwb] at h
                    cases hsb : exprAsSort? wb with
                    | none => simp only [hsb] at h; exact nomatch h
                    | some vT =>
                      simp only [hsb] at h
                      have hwbS := exprAsSort?_eq_some hsb; subst hwbS
                      exact .proofIrrel (ih.inferIO d a ta hta) (ih.inferIO d ta tta htta)
                        (ih.whnf d tta (.sort uT) hwa)
                        (Level.isAlwaysZero_sound hokA)
                        (ih.inferIO d b tb htb) (ih.inferIO d tb ttb httb)
                        (ih.whnf d ttb (.sort vT) hwb)
                        (Level.isAlwaysZero_sound (SilentM.ok.inj h))
            · rw [if_neg hokA] at h; exact nomatch h

private theorem step_structEtaProjCerts_ext (hag : EnvAgree final limit env)
    (hext : EnvExtAssumed env X) (ih : CoreFastSoundExt prim final limit env X fuel) :
    ∀ d T us' targs b lpsT idxs,
      structEtaProjCertsFastP prim (fuel + 1) final limit d T us' targs b lpsT idxs = .ok true →
      EtaProjCerts X d T us' targs b lpsT idxs := by
  intro d T us' targs b lpsT idxs h
  unfold structEtaProjCertsFastP at h
  simp only [natListEqFO_eq, stripPisFO_eq, exprInstLevelParamsFO_eq] at h
  cases idxs with
  | nil => exact .nil
  | cons i rest =>
    dsimp only at h
    rw [hag (projFnName T i)] at h
    cases hf : env.find? (projFnName T i) with
    | none => simp only [hf] at h; exact nomatch h
    | some ci =>
      simp only [hf] at h
      cases hrp : ciAsRecInfo? ci with
      | none => simp only [hrp] at h; exact nomatch h
      | some rp =>
        simp only [hrp] at h
        have hci := ciAsRecInfo?_eq_some hrp; subst hci
        by_cases hcond : (rp.cv.levelParams == lpsT &&
            (rp.cv.type.stripPis (targs.length + 1)).isSome) = true
        · rw [if_pos hcond] at h
          obtain ⟨hlp, hsp⟩ := Bool.and_eq_true _ _ |>.mp hcond
          cases hic : iotaCertsSpineFastP prim fuel final limit d false
              (rp.cv.type.instantiateLevelParams rp.cv.levelParams us') [] (targs ++ [b]) with
          | error _ => simp only [hic] at h; exact nomatch h
          | ok ok1 =>
            simp only [hic] at h
            cases ok1 with
            | false => exact nomatch h
            | true =>
              have hcerts := ih.iotaCertsSpine d false _ [] (targs ++ [b]) rfl hic
              rw [Expr.instantiateList_nil] at hcerts
              exact .cons (hext.find_rec hf) (eq_of_beq hlp) hsp hcerts
                (ih.structEtaProjCerts d T us' targs b lpsT rest h)
        · rw [if_neg hcond] at h; exact nomatch h

private theorem step_structEtaCertWith_both_ext (hag : EnvAgree final limit env)
    (hext : EnvExtAssumed env X) (ih : CoreFastSoundExt prim final limit env X fuel)
    {d : Nat} {a b wtb : Expr md}
    (h : structEtaCertWithFastP prim (fuel + 1) final limit d a b wtb = .ok true) :
    ∃ c us cvc cnP cnF T us' cvT caps,
      a.getAppFn = .const c us ∧
      X.find? c = some (.ctorInfo cvc cnP cnF) ∧
      a.getAppArgs.length = cnP + cnF ∧
      wtb.getAppFn = .const T us' ∧
      X.find? T = some (.indInfo cvT caps) ∧
      caps.eta = true ∧ caps.etaCtor = some c ∧
      reservedBasisNames.contains T = false ∧
      reservedBasisNames.contains c = false ∧
      wtb.getAppArgs.length = caps.etaParams ∧
      us'.length = cvT.levelParams.length ∧
      cvc.levelParams = cvT.levelParams ∧
      (towerSlotsAll X T caps.etaFields || recSlotsAll X T caps.etaFields) = true ∧
      (∀ φ, Level.EvalEqList φ us us') ∧
      Certs X d false (cvT.type.instantiateLevelParams cvT.levelParams us') wtb.getAppArgs ∧
      (towerSlotsAll X T caps.etaFields = false →
        EtaProjCerts X d T us' wtb.getAppArgs b cvT.levelParams (List.range caps.etaFields)) ∧
      DefEqList X d (a.getAppArgs.take caps.etaParams) wtb.getAppArgs ∧
      DefEqList X d (a.getAppArgs.drop caps.etaParams)
        (etaProjs X T us' wtb.getAppArgs b caps.etaFields) := by
  unfold structEtaCertWithFastP at h
  cases hhd : structEtaHeadIdx final limit a wtb with
  | none => simp only [hhd] at h; exact nomatch h
  | some hd =>
    simp only [hhd, exprInstLevelParamsFO_eq, towerSlotsAllIdx_eq hag, etaProjsIdx_eq hag] at h
    obtain ⟨c, cvc, cnP, cnF, hafn, hfc, haArgs, hal, hwfn, hfT, hwArgs,
      heta, hctor, hrT, hrc, hwl, husl, hclps, hslots⟩ := structEtaHeadIdx_spec hag hhd
    rw [haArgs, hwArgs] at h
    have htwEq := hext.towerSlotsAll_eq hfT hd.caps.etaFields
    have hepEq := hext.etaProjs_eq hfT hd.us' wtb.getAppArgs b hd.caps.etaFields
    have hslotsX : (towerSlotsAll X hd.T hd.caps.etaFields || recSlotsAll X hd.T hd.caps.etaFields) = true := by
      rw [Bool.or_eq_true] at hslots ⊢
      rcases hslots with ht | hr
      · exact Or.inl (htwEq.trans ht)
      · exact Or.inr (hext.recSlotsAll_mono hd.T hd.caps.etaFields hr)
    cases hlev : liftOptSilent (md := md) (Level.isEquivListPure fuel hd.us hd.us') with
    | error _ => simp only [hlev] at h; exact nomatch h
    | ok bok =>
      simp only [hlev] at h
      cases bok with
      | false => exact nomatch h
      | true =>
        cases hic : iotaCertsSpineFastP prim fuel final limit d false
            (hd.cvT.type.instantiateLevelParams hd.cvT.levelParams hd.us') [] wtb.getAppArgs with
        | error _ => simp only [hic] at h; exact nomatch h
        | ok okic =>
          simp only [hic] at h
          cases okic with
          | false => exact nomatch h
          | true =>
            have hproj :
                (towerSlotsAll X hd.T hd.caps.etaFields = false →
                  EtaProjCerts X d hd.T hd.us' wtb.getAppArgs b hd.cvT.levelParams
                    (List.range hd.caps.etaFields)) ∧
                (match defEqListFastP prim fuel final limit d
                    (a.getAppArgs.take hd.caps.etaParams) wtb.getAppArgs with
                 | .error _ => .error ()
                 | .ok okd =>
                   match okd with
                   | false => .ok false
                   | true =>
                     defEqListFastP prim fuel final limit d
                       (a.getAppArgs.drop hd.caps.etaParams)
                       (etaProjs env hd.T hd.us' wtb.getAppArgs b hd.caps.etaFields) :
                   SilentM md Bool) = .ok true := by
              by_cases hts : towerSlotsAll env hd.T hd.caps.etaFields = true
              · rw [if_pos hts] at h
                exact ⟨fun hf => absurd (htwEq.trans hts) (by rw [hf]; decide), h⟩
              · rw [if_neg hts] at h
                cases hp : structEtaProjCertsFastP prim fuel final limit d hd.T hd.us'
                    wtb.getAppArgs b hd.cvT.levelParams (List.range hd.caps.etaFields) with
                | error _ => simp only [hp] at h; exact nomatch h
                | ok okp =>
                  simp only [hp] at h
                  cases okp with
                  | false => exact nomatch h
                  | true =>
                    exact ⟨fun _ => ih.structEtaProjCerts d hd.T hd.us' wtb.getAppArgs b
                      hd.cvT.levelParams (List.range hd.caps.etaFields) hp, h⟩
            obtain ⟨hprojC, hrest⟩ := hproj
            cases hdp : defEqListFastP prim fuel final limit d
                (a.getAppArgs.take hd.caps.etaParams) wtb.getAppArgs with
            | error _ => simp only [hdp] at hrest; exact nomatch hrest
            | ok okp =>
              simp only [hdp] at hrest
              cases okp with
              | false => exact nomatch hrest
              | true =>
                have hcerts := ih.iotaCertsSpine d false _ [] wtb.getAppArgs rfl hic
                rw [Expr.instantiateList_nil] at hcerts
                exact ⟨c, hd.us, cvc, cnP, cnF, hd.T, hd.us', hd.cvT, hd.caps,
                  hafn, hext.find_ctor hfc, hal, hwfn, hext.find_ind hfT, heta, hctor, hrT, hrc,
                  hwl, husl, hclps, hslotsX,
                  Level.isEquivListPure_sound (liftOptSilent_ok hlev),
                  hcerts, hprojC,
                  ih.defEqList d _ _ hdp, hepEq.symm ▸ ih.defEqList d _ _ hrest⟩

private theorem step_structUnitCert_ext (hag : EnvAgree final limit env)
    (hext : EnvExtAssumed env X) (ih : CoreFastSoundExt prim final limit env X fuel) :
    ∀ d a b, structUnitCertFastP prim (fuel + 1) final limit d a b = .ok true → DefEq X d a b := by
  intro d a b h
  unfold structUnitCertFastP at h
  cases hta : inferIOFastP prim fuel final limit d a with
  | error _ => simp only [hta] at h; exact nomatch h
  | ok ta =>
    simp only [hta] at h
    cases hwta : whnfFastP prim fuel final limit d ta with
    | error _ => simp only [hwta] at h; exact nomatch h
    | ok wta =>
      simp only [hwta] at h
      cases hhd : structUnitHeadIdx final limit wta with
      | none => simp only [hhd] at h; exact nomatch h
      | some hd =>
        simp only [hhd, exprInstLevelParamsFO_eq] at h
        obtain ⟨T, caps, hfn, hfT, hwArgs, hul, hrT, hlen, husl⟩ :=
          structUnitHeadIdx_spec hag hhd
        rw [hwArgs] at h
        cases htb : inferIOFastP prim fuel final limit d b with
        | error _ => simp only [htb] at h; exact nomatch h
        | ok tb =>
          simp only [htb] at h
          cases hwtb : whnfFastP prim fuel final limit d tb with
          | error _ => simp only [hwtb] at h; exact nomatch h
          | ok wtb =>
            simp only [hwtb] at h
            cases hde : defeqFastP prim fuel final limit d true wta wtb with
            | error _ => simp only [hde] at h; exact nomatch h
            | ok okd =>
              simp only [hde] at h
              cases okd with
              | false => exact nomatch h
              | true =>
                have hcerts := ih.iotaCertsSpine d false _ [] wta.getAppArgs rfl h
                rw [Expr.instantiateList_nil] at hcerts
                exact .structUnit (ih.inferIO d a ta hta) (ih.whnf d ta wta hwta)
                  hfn (hext.find_ind hfT) hul hrT hlen husl
                  (ih.inferIO d b tb htb) (ih.whnf d tb wtb hwtb)
                  (ih.defeq d true wta wtb hde) hcerts

private theorem step_etaCert_ext (ih : CoreFastSoundExt prim final limit env X fuel) :
    ∀ d ty₁ body₁ m₁ b,
      etaCertFastP prim (fuel + 1) final limit d ty₁ body₁ m₁ b = .ok true →
      DefEq X d (.lam ty₁ body₁ m₁) b := by
  intro d ty₁ body₁ m₁ b h
  unfold etaCertFastP at h
  simp only [pwEqFO_eq, instantiate1FO_eq] at h
  cases htb : inferIOFastP prim fuel final limit d b with
  | error _ => simp only [htb] at h; exact nomatch h
  | ok tb =>
    simp only [htb] at h
    cases hwtb : whnfFastP prim fuel final limit d tb with
    | error _ => simp only [hwtb] at h; exact nomatch h
    | ok wtb =>
      simp only [hwtb] at h
      cases hp : exprAsForall? wtb with
      | none => simp only [hp] at h; exact nomatch h
      | some p =>
        simp only [hp] at h
        have hw := exprAsForall?_eq_some hp; subst hw
        cases hty : defeqFastP prim fuel final limit d true p.ty ty₁ with
        | error _ => simp only [hty] at h; exact nomatch h
        | ok ok1 =>
          simp only [hty] at h
          cases ok1 with
          | false => exact nomatch h
          | true =>
            cases hbd : defeqFastP prim fuel final limit (d + 1) true
                (body₁.instantiate1 (.fvar d ty₁)) (.app b (.fvar d ty₁)) with
            | error _ => simp only [hbd] at h; exact nomatch h
            | ok ok2 =>
              simp only [hbd] at h
              cases ok2 with
              | false => exact nomatch h
              | true =>
                by_cases hpw : (m₁.pw == p.bmeta.pw) = true
                · exact .eta (ih.inferIO d b tb htb)
                    (ih.whnf d tb (.forallE p.ty p.body p.bmeta) hwtb)
                    (ih.defeq d true p.ty ty₁ hty) (ih.defeq (d + 1) true _ _ hbd) (eq_of_beq hpw)
                · rw [if_neg hpw] at h; exact nomatch h

private theorem step_stuckIrrel_ext (ih : CoreFastSoundExt prim final limit env X fuel) :
    ∀ d a b, stuckIrrelFastP prim (fuel + 1) final limit d a b = .ok true → DefEq X d a b := by
  intro d a b h
  unfold stuckIrrelFastP at h
  dsimp only at h
  have hTail :
      (match structUnitCertFastP prim fuel final limit d a b with
       | .error _ => .error ()
       | .ok okU =>
         match okU with
         | true => .ok true
         | false => proofIrrelFastP prim fuel final limit d a b : SilentM md Bool) = .ok true →
      DefEq X d a b := by
    intro ht
    cases h3 : structUnitCertFastP prim fuel final limit d a b with
    | error _ => simp only [h3] at ht; exact nomatch ht
    | ok ok3 =>
      simp only [h3] at ht
      cases ok3 with
      | true => exact ih.structUnitCert d a b h3
      | false => exact ih.proofIrrel d a b ht
  have hAfterL :
      (match (if etaCtorShapeIdx final limit b then
          match inferIOFastP prim fuel final limit d a with
          | .error _ => .error ()
          | .ok ta =>
            match whnfFastP prim fuel final limit d ta with
            | .error _ => .error ()
            | .ok wta => structEtaCertWithFastP prim fuel final limit d b a wta
          else .ok false : SilentM md Bool) with
       | .error _ => .error ()
       | .ok okR =>
         match okR with
         | true => .ok true
         | false =>
           match structUnitCertFastP prim fuel final limit d a b with
           | .error _ => .error ()
           | .ok okU =>
             match okU with
             | true => .ok true
             | false => proofIrrelFastP prim fuel final limit d a b : SilentM md Bool) = .ok true →
      DefEq X d a b := by
    intro hR
    by_cases hsh : etaCtorShapeIdx final limit b = true
    · rw [if_pos hsh] at hR
      cases hta : inferIOFastP prim fuel final limit d a with
      | error _ => simp only [hta] at hR; exact nomatch hR
      | ok ta =>
        simp only [hta] at hR
        cases hwta : whnfFastP prim fuel final limit d ta with
        | error _ => simp only [hwta] at hR; exact nomatch hR
        | ok wta =>
          simp only [hwta] at hR
          cases hse : structEtaCertWithFastP prim fuel final limit d b a wta with
          | error _ => simp only [hse] at hR; exact nomatch hR
          | ok okR =>
            simp only [hse] at hR
            cases okR with
            | true =>
              exact .symm (ih.structEtaCertWith d b a ta wta (ih.inferIO d a ta hta)
                (ih.whnf d ta wta hwta) hse)
            | false => exact hTail hR
    · rw [if_neg hsh] at hR
      exact hTail hR
  by_cases hsh : etaCtorShapeIdx final limit a = true
  · rw [if_pos hsh] at h
    cases htb : inferIOFastP prim fuel final limit d b with
    | error _ => simp only [htb] at h; exact nomatch h
    | ok tb =>
      simp only [htb] at h
      cases hwtb : whnfFastP prim fuel final limit d tb with
      | error _ => simp only [hwtb] at h; exact nomatch h
      | ok wtb =>
        simp only [hwtb] at h
        cases hse : structEtaCertWithFastP prim fuel final limit d a b wtb with
        | error _ => simp only [hse] at h; exact nomatch h
        | ok okL =>
          simp only [hse] at h
          cases okL with
          | true =>
            exact ih.structEtaCertWith d a b tb wtb (ih.inferIO d b tb htb)
              (ih.whnf d tb wtb hwtb) hse
          | false => exact hAfterL h
  · rw [if_neg hsh] at h
    exact hAfterL h

private theorem step_majorToCtor_ext (hag : EnvAgree final limit env)
    (hext : EnvExtAssumed env X) (ih : CoreFastSoundExt prim final limit env X fuel) :
    ∀ d recName cv mI rP rules major out,
      X.find? recName = some (.recInfo cv mI rP rules) →
      majorToCtorFastP prim (fuel + 1) final limit d rules major = .ok out →
      Red X d major out := by
  intro d recName cv mI rP rules major out hrec h
  unfold majorToCtorFastP at h
  simp only [keyEqFO_eq, natBeq_eq_beq, capsNeverZeroFO_eq, exprInstLevelParamsFO_eq,
    collectAppSpineAcc_nil_fn, collectAppSpineAcc_nil_args, looseBVarsBoundedFO_eq] at h
  cases hpl : rescuePlanIdx final limit rules major with
  | none => simp only [hpl] at h; obtain rfl := SilentM.ok.inj h; exact .refl
  | k rl cvj cnP T =>
    simp only [hpl] at h
    obtain ⟨cnF, tus, cvT, caps, rfl, hk, hfc, hpi, hfT⟩ := rescuePlanIdx_k hag hpl
    cases htm : inferIOFastP prim fuel final limit d major with
    | error _ => simp only [htm] at h; exact nomatch h
    | ok tm =>
      simp only [htm] at h
      cases hwtm : whnfFastP prim fuel final limit d tm with
      | error _ => simp only [hwtm] at h; exact nomatch h
      | ok tmaj =>
        simp only [hwtm] at h
        cases hhd : exprAsConst? tmaj.getAppFn with
        | none => simp only [hhd] at h; obtain rfl := SilentM.ok.inj h; exact .refl
        | some hd =>
          simp only [hhd] at h
          have hfn := exprAsConst?_eq_some hhd
          by_cases hc1 : (hd.name == T && cvj.levelParams.length == hd.levels.length &&
              Nat.ble cnP tmaj.getAppArgs.length) = true
          · rw [if_pos hc1] at h
            simp only [Bool.and_eq_true, beq_iff_eq] at hc1
            obtain ⟨⟨hTT, hlps⟩, hleB⟩ := hc1
            have hle : cnP ≤ tmaj.getAppArgs.length := Nat.le_of_ble_eq_true hleB
            rw [hTT] at hfn
            generalize hfab : Expr.mkAppN (.const rl.ctor hd.levels) (tmaj.getAppArgs.take cnP) = fab at h
            by_cases hsc : (exprListWscopedFO d (tmaj.getAppArgs.take cnP) &&
                fab.looseBVarsBounded 0 &&
                exprListFvarLeavesSubFO major (tmaj.getAppArgs.take cnP)) = true
            · rw [if_pos hsc] at h
              simp only [Bool.and_eq_true] at hsc
              obtain ⟨⟨hws0, hlb⟩, hlv0⟩ := hsc
              have hws : fab.wscopedB d = true := by
                rw [← hfab]
                exact wscopedB_mkAppN d _ (.const rl.ctor hd.levels)
                  (by simp only [Expr.wscopedB]) ((exprListWscopedFO_iff d _).mp hws0)
              have hlv : fab.fvarLeaves.all (fun l => major.fvarLeaves.contains l) = true := by
                apply fvarLeaves_all_contains_of_sub
                intro l hl
                rw [← hfab] at hl
                rcases mem_fvarLeaves_mkAppN _ (.const rl.ctor hd.levels) l hl with
                  hconst | ⟨a, ha, hla⟩
                · simp only [Expr.fvarLeaves, List.not_mem_nil] at hconst
                · exact exprListFvarLeavesSubFO_sound major hlv0 a ha l hla
              cases hic : iotaCertsSpineFastP prim fuel final limit d false
                  (cvj.type.instantiateLevelParams cvj.levelParams hd.levels) []
                  (tmaj.getAppArgs.take cnP) with
              | error _ => simp only [hic] at h; exact nomatch h
              | ok okic =>
                simp only [hic] at h
                cases okic with
                | false => obtain rfl := SilentM.ok.inj h; exact .refl
                | true =>
                  cases htf : inferIOFastP prim fuel final limit d fab with
                  | error _ => simp only [htf] at h; exact nomatch h
                  | ok tf =>
                    simp only [htf] at h
                    cases hde : defeqFastP prim fuel final limit d true tmaj tf with
                    | error _ => simp only [hde] at h; exact nomatch h
                    | ok okde =>
                      simp only [hde] at h
                      cases okde with
                      | false => obtain rfl := SilentM.ok.inj h; exact .refl
                      | true =>
                        cases hpi' : proofIrrelFastP prim fuel final limit d fab major with
                        | error _ => simp only [hpi'] at h; exact nomatch h
                        | ok okpi =>
                          simp only [hpi'] at h
                          cases okpi with
                          | false => obtain rfl := SilentM.ok.inj h; exact .refl
                          | true =>
                            have hcerts := ih.iotaCertsSpine d false _ [] _ rfl hic
                            rw [Expr.instantiateList_nil] at hcerts
                            have hinfF := ih.inferIO d fab tf htf
                            have hpirrel := ih.proofIrrel d fab major hpi'
                            obtain rfl := SilentM.ok.inj h
                            exact .rescueK hrec hk (hext.find_ctor hfc) hpi (hext.find_ind hfT)
                              (ih.inferIO d major tm htm) (ih.whnf d tm tmaj hwtm)
                              hfn hlps hle hfab.symm hws hlb hlv
                              hcerts hinfF
                              (ih.defeq d true tmaj tf hde) hpirrel
            · rw [if_neg hsc] at h; obtain rfl := SilentM.ok.inj h; exact .refl
          · rw [if_neg hc1] at h; obtain rfl := SilentM.ok.inj h; exact .refl
  | eta rl cvj T cvT caps =>
    simp only [hpl] at h
    obtain ⟨cnP, cnF, tus, rfl, heta, hfc, hpi, hfT⟩ := rescuePlanIdx_eta hag hpl
    cases htm : inferIOFastP prim fuel final limit d major with
    | error _ => simp only [htm] at h; exact nomatch h
    | ok tm =>
      simp only [htm] at h
      cases hwtm : whnfFastP prim fuel final limit d tm with
      | error _ => simp only [hwtm] at h; exact nomatch h
      | ok tmaj =>
        simp only [hwtm] at h
        cases hhd : exprAsConst? tmaj.getAppFn with
        | none => simp only [hhd] at h; obtain rfl := SilentM.ok.inj h; exact .refl
        | some hd =>
          simp only [hhd] at h
          have hfn := exprAsConst?_eq_some hhd
          rw [etaFabArgsEIdx_eq hag, towerSlotsAllIdx_eq hag, recSlotsAllIdx_eq hag] at h
          by_cases hc2 : (hd.name == T && tmaj.getAppArgs.length == caps.etaParams &&
              hd.levels.length == cvT.levelParams.length &&
              capsNeverZero cvT.levelParams hd.levels caps &&
              (towerSlotsAll env T caps.etaFields || recSlotsAll env T caps.etaFields)) = true
          · rw [if_pos hc2] at h
            simp only [Bool.and_eq_true, beq_iff_eq] at hc2
            obtain ⟨⟨⟨⟨hTT, hplen⟩, husl⟩, hnz⟩, _⟩ := hc2
            rw [hTT] at hfn
            have hfabArgsEq := hext.etaFabArgsE_eq hfT hd.levels tmaj.getAppArgs major caps.etaFields
            generalize hfabArgs : etaFabArgsE env T hd.levels tmaj.getAppArgs major caps.etaFields = fabArgs at h hfabArgsEq
            generalize hfab : Expr.mkAppN (.const rl.ctor hd.levels) fabArgs = fab at h
            by_cases hsc : (((caps.etaFields == 0) || wscopedFO d major) &&
                exprListWscopedFO d tmaj.getAppArgs && fab.looseBVarsBounded 0 &&
                exprListFvarLeavesSubFO major tmaj.getAppArgs) = true
            · rw [if_pos hsc] at h
              simp only [Bool.and_eq_true] at hsc
              obtain ⟨⟨⟨hmws, haws⟩, hlb⟩, hlv0⟩ := hsc
              have hws : fab.wscopedB d = true := by
                rw [← hfab, ← hfabArgs]
                exact wscopedB_mkAppN d _ (.const rl.ctor hd.levels)
                  (by simp only [Expr.wscopedB]) (wscopedB_etaFabArgsE hmws haws)
              have hlv : fab.fvarLeaves.all (fun l => major.fvarLeaves.contains l) = true := by
                apply fvarLeaves_all_contains_of_sub
                intro l hl
                rw [← hfab, ← hfabArgs] at hl
                rcases mem_fvarLeaves_mkAppN _ (.const rl.ctor hd.levels) l hl with
                  hconst | ⟨a, ha, hla⟩
                · simp only [Expr.fvarLeaves, List.not_mem_nil] at hconst
                · exact fvarLeaves_etaFabArgsE hlv0 a ha l hla
              cases hic : iotaCertsSpineFastP prim fuel final limit d false
                  (cvj.type.instantiateLevelParams cvj.levelParams hd.levels) [] fabArgs with
              | error _ => simp only [hic] at h; exact nomatch h
              | ok okic =>
                simp only [hic] at h
                cases okic with
                | false => obtain rfl := SilentM.ok.inj h; exact .refl
                | true =>
                  have hcerts := ih.iotaCertsSpine d false _ [] fabArgs rfl hic
                  rw [Expr.instantiateList_nil] at hcerts
                  cases hse : structEtaCertWithFastP prim fuel final limit d fab major tmaj with
                  | error _ => simp only [hse] at h; exact nomatch h
                  | ok okse =>
                    simp only [hse] at h
                    cases okse with
                    | true =>
                      have hde := ih.structEtaCertWith d fab major tm tmaj
                        (ih.inferIO d major tm htm) (ih.whnf d tm tmaj hwtm) hse
                      have hproj : towerSlotsAll X T caps.etaFields = false →
                          EtaProjCerts X d T hd.levels tmaj.getAppArgs major
                            cvT.levelParams (List.range caps.etaFields) :=
                        fun hts => ih.structEtaCertWith_proj d fab major tmaj
                          T hd.levels cvT caps hfn (hext.find_ind hfT) hts hse
                      obtain rfl := SilentM.ok.inj h
                      rw [← hfabArgsEq] at hfab hcerts
                      exact .rescueEta hrec heta (hext.find_ctor hfc) hpi (hext.find_ind hfT)
                        (ih.inferIO d major tm htm) (ih.whnf d tm tmaj hwtm)
                        hfn hplen husl hnz hfab.symm hws hlb hlv
                        hcerts hproj hde
                    | false =>
                      by_cases hz : (caps.etaFields == 0) = true
                      · rw [if_pos hz] at h
                        have hz0 : caps.etaFields = 0 := eq_of_beq hz
                        cases hpi' : proofIrrelFastP prim fuel final limit d fab major with
                        | error _ => simp only [hpi'] at h; exact nomatch h
                        | ok okpi =>
                          simp only [hpi'] at h
                          cases okpi with
                          | false => obtain rfl := SilentM.ok.inj h; exact .refl
                          | true =>
                            have hpirrel := ih.proofIrrel d fab major hpi'
                            obtain rfl := SilentM.ok.inj h
                            rw [← hfabArgsEq] at hfab hcerts
                            exact .rescueEta hrec heta (hext.find_ctor hfc) hpi (hext.find_ind hfT)
                              (ih.inferIO d major tm htm) (ih.whnf d tm tmaj hwtm)
                              hfn hplen husl hnz hfab.symm hws hlb hlv
                              hcerts
                              (fun _ => by rw [hz0]; exact .nil) hpirrel
                      · rw [if_neg hz] at h; obtain rfl := SilentM.ok.inj h; exact .refl
            · rw [if_neg hsc] at h; obtain rfl := SilentM.ok.inj h; exact .refl
          · rw [if_neg hc2] at h; obtain rfl := SilentM.ok.inj h; exact .refl
  | andR rl cvj cnP =>
    simp only [hpl] at h
    obtain ⟨cnF, tus, cvT, caps, rfl, hfc, hpi, hfT⟩ := rescuePlanIdx_andR hag hpl
    cases htm : inferIOFastP prim fuel final limit d major with
    | error _ => simp only [htm] at h; exact nomatch h
    | ok tm =>
      simp only [htm] at h
      cases hwtm : whnfFastP prim fuel final limit d tm with
      | error _ => simp only [hwtm] at h; exact nomatch h
      | ok tmaj =>
        simp only [hwtm] at h
        cases hhd : exprAsConst? tmaj.getAppFn with
        | none => simp only [hhd] at h; obtain rfl := SilentM.ok.inj h; exact .refl
        | some hd =>
          simp only [hhd] at h
          have hfn := exprAsConst?_eq_some hhd
          by_cases hc3 : (hd.name == andName && tmaj.getAppArgs.length == cnP &&
              cvj.levelParams.length == hd.levels.length &&
              andRescueSlotsPure final limit rl.ctor cnP hd.levels) = true
          · rw [if_pos hc3] at h
            simp only [Bool.and_eq_true, beq_iff_eq] at hc3
            obtain ⟨⟨⟨hTT, hplen⟩, hlps⟩, hslots⟩ := hc3
            rw [hTT] at hfn
            generalize hfabArgs : tmaj.getAppArgs ++ [.proj andName 0 major, .proj andName 1 major] = fabArgs at h
            generalize hfab : Expr.mkAppN (.const rl.ctor hd.levels) fabArgs = fab at h
            by_cases hsc : (wscopedFO d major && exprListWscopedFO d tmaj.getAppArgs &&
                fab.looseBVarsBounded 0 && exprListFvarLeavesSubFO major tmaj.getAppArgs) = true
            · rw [if_pos hsc] at h
              simp only [Bool.and_eq_true] at hsc
              obtain ⟨⟨⟨hmws, haws⟩, hlb⟩, hlv0⟩ := hsc
              have hws : fab.wscopedB d = true := by
                rw [← hfab, ← hfabArgs]
                apply wscopedB_mkAppN d _ (.const rl.ctor hd.levels) (by simp only [Expr.wscopedB])
                intro a ha
                rcases List.mem_append.mp ha with h1 | h2
                · exact (exprListWscopedFO_iff d _).mp haws a h1
                · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
                  rw [wscopedFO_eq] at hmws
                  rcases h2 with rfl | rfl <;> simp only [Expr.wscopedB, hmws]
              have hlv : fab.fvarLeaves.all (fun l => major.fvarLeaves.contains l) = true := by
                apply fvarLeaves_all_contains_of_sub
                intro l hl
                rw [← hfab, ← hfabArgs] at hl
                rcases mem_fvarLeaves_mkAppN _ (.const rl.ctor hd.levels) l hl with
                  hconst | ⟨a, ha, hla⟩
                · simp only [Expr.fvarLeaves, List.not_mem_nil] at hconst
                · rcases List.mem_append.mp ha with h1 | h2
                  · exact exprListFvarLeavesSubFO_sound major hlv0 a h1 l hla
                  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
                    rcases h2 with rfl | rfl <;> (simp only [Expr.fvarLeaves] at hla; exact hla)
              cases hic : iotaCertsSpineFastP prim fuel final limit d false
                  (cvj.type.instantiateLevelParams cvj.levelParams hd.levels) [] fabArgs with
              | error _ => simp only [hic] at h; exact nomatch h
              | ok okic =>
                simp only [hic] at h
                cases okic with
                | false => obtain rfl := SilentM.ok.inj h; exact .refl
                | true =>
                  have hcerts := ih.iotaCertsSpine d false _ [] fabArgs rfl hic
                  rw [Expr.instantiateList_nil] at hcerts
                  cases htf : inferIOFastP prim fuel final limit d fab with
                  | error _ => simp only [htf] at h; exact nomatch h
                  | ok tf =>
                    simp only [htf] at h
                    cases hde : defeqFastP prim fuel final limit d true tmaj tf with
                    | error _ => simp only [hde] at h; exact nomatch h
                    | ok okde =>
                      simp only [hde] at h
                      cases okde with
                      | false => obtain rfl := SilentM.ok.inj h; exact .refl
                      | true =>
                        cases hpi' : proofIrrelFastP prim fuel final limit d fab major with
                        | error _ => simp only [hpi'] at h; exact nomatch h
                        | ok okpi =>
                          simp only [hpi'] at h
                          cases okpi with
                          | false => obtain rfl := SilentM.ok.inj h; exact .refl
                          | true =>
                            have hinfF := ih.inferIO d fab tf htf
                            have hpirrel := ih.proofIrrel d fab major hpi'
                            obtain rfl := SilentM.ok.inj h
                            subst fabArgs
                            exact .rescueAnd hrec (hext.find_ctor hfc) hpi (hext.find_ind hfT)
                              (ih.inferIO d major tm htm)
                              (ih.whnf d tm tmaj hwtm)
                              hfn hplen hlps
                              (hext.andRescueSlotsSem_mono (andRescueSlotsPure_sem hag hslots))
                              hfab.symm hws hlb hlv
                              hcerts hinfF
                              (ih.defeq d true tmaj tf hde) hpirrel
            · rw [if_neg hsc] at h; obtain rfl := SilentM.ok.inj h; exact .refl
          · rw [if_neg hc3] at h; obtain rfl := SilentM.ok.inj h; exact .refl

private theorem step_iotaRec_ext (hag : EnvAgree final limit env)
    (hext : EnvExtAssumed env X) (ih : CoreFastSoundExt prim final limit env X fuel) :
    ∀ d (hd : IotaRecHead md) out,
      X.find? hd.recName = some (.recInfo hd.cv hd.majorIdx hd.ruleParams hd.rules) →
      hd.args.length = hd.majorIdx + 1 →
      hd.us.length = hd.cv.levelParams.length →
      iotaRecFastP prim (fuel + 1) final limit d hd = .ok (some out) →
      Red X d (Expr.mkAppN (.const hd.recName hd.us) hd.args) out := by
  intro d hd out hfc halen husl h
  let e : Expr md := Expr.mkAppN (.const hd.recName hd.us) hd.args
  have hga := getApp_mkAppN (.const hd.recName hd.us) hd.args
  have hfn : e.getAppFn = .const hd.recName hd.us := hga.1
  have hargs : e.getAppArgs = hd.args := hga.2
  have halenE : e.getAppArgs.length = hd.majorIdx + 1 := by rw [hargs]; exact halen
  change Red X d e out
  unfold iotaRecFastP at h
  simp only [natBeq_eq_beq, recRuleKFO_eq, strLitToConstructorFO_eq, recRuleFireIsInertFO_eq,
    recFireComparandsFO_eq, exprInstLevelParamsFO_eq, piResidualFO_eq] at h
  split at h
  · exact nomatch h
  · rename_i hitOpt hph
    cases hitOpt with
    | none => exact nomatch h
    | some hit =>
      try dsimp only at h
      have hprep : Red X d (hd.args.getD hd.majorIdx (.bvar 0)) hit.major ∧
          iotaMajorRuleIdx final limit hd.rules hit.major = some hit.mr := by
        by_cases hk : recRuleK hd.rules = true
        · rw [if_pos hk] at hph
          cases hmr0 : iotaMajorRuleIdx final limit hd.rules (hd.args.getD hd.majorIdx (.bvar 0)) with
          | some mr =>
            simp only [hmr0] at hph
            obtain rfl := Option.some.inj (SilentM.ok.inj hph)
            exact ⟨.refl, hmr0⟩
          | none =>
            simp only [hmr0] at hph
            cases hm1 : majorToCtorFastP prim fuel final limit d hd.rules (hd.args.getD hd.majorIdx (.bvar 0)) with
            | error _ => simp only [hm1] at hph; exact nomatch hph
            | ok majorK =>
              simp only [hm1] at hph
              split at hph
              · exact nomatch hph
              · cases hmr1 : iotaMajorRuleIdx final limit hd.rules majorK with
                | none => simp only [hmr1] at hph; exact nomatch hph
                | some mr =>
                  simp only [hmr1] at hph
                  obtain rfl := Option.some.inj (SilentM.ok.inj hph)
                  exact ⟨ih.majorToCtor d hd.recName hd.cv hd.majorIdx hd.ruleParams hd.rules _ majorK hfc hm1, hmr1⟩
        · rw [if_neg hk] at hph
          cases hns0 : (if prim.natOps then natAddSuccStepIdx final limit (hd.args.getD hd.majorIdx (.bvar 0)) else none) with
          | some majorS =>
            simp only [hns0] at hph
            have hns0' : natAddSuccStepIdx final limit (hd.args.getD hd.majorIdx (.bvar 0)) = some majorS := by
              split at hns0
              · exact hns0
              · exact nomatch hns0
            cases hmr0 : iotaMajorRuleIdx final limit hd.rules majorS with
            | none => simp only [hmr0] at hph; exact nomatch hph
            | some mr =>
              simp only [hmr0] at hph
              obtain rfl := Option.some.inj (SilentM.ok.inj hph)
              exact ⟨natAddSuccStepIdx_sound_ext hag hext hns0', hmr0⟩
          | none =>
            simp only [hns0] at hph
            cases hw0 : whnfFastP prim fuel final limit d (hd.args.getD hd.majorIdx (.bvar 0)) with
            | error _ => simp only [hw0] at hph; exact nomatch hph
            | ok major₀ =>
              simp only [hw0] at hph
              cases hns1 : (if prim.natOps then natAddSuccStepIdx final limit major₀ else none) with
              | some majorS =>
                simp only [hns1] at hph
                have hns1' : natAddSuccStepIdx final limit major₀ = some majorS := by
                  split at hns1
                  · exact hns1
                  · exact nomatch hns1
                cases hmr1 : iotaMajorRuleIdx final limit hd.rules majorS with
                | none => simp only [hmr1] at hph; exact nomatch hph
                | some mr =>
                  simp only [hmr1] at hph
                  obtain rfl := Option.some.inj (SilentM.ok.inj hph)
                  exact ⟨.trans (ih.whnf d _ major₀ hw0) (natAddSuccStepIdx_sound_ext hag hext hns1'), hmr1⟩
              | none =>
                simp only [hns1] at hph
                split at hph
                · exact nomatch hph
                · rename_i major₁ hlitM
                  have hred1 : Red X d major₀ major₁ := by
                    cases hcl : classifyLitFO major₀ with
                    | strExpand s =>
                      simp only [hcl] at hlitM
                      have hm0 := classifyLitFO_str hcl
                      unfold strLitWhnfStepIdx at hlitM
                      by_cases hs : strLitSupportedIdx final limit = true
                      · rw [if_pos hs] at hlitM
                        simp only [strLitToConstructorFO_eq] at hlitM
                        rw [strLitSupportedIdx_eq hag] at hs
                        have hsX := hext.strLitSupported_mono hs
                        cases hud : unfoldDefinitionIdx final limit (strLitToConstructor s) with
                        | none =>
                          simp only [hud] at hlitM
                          obtain rfl := SilentM.ok.inj hlitM
                          exact hm0 ▸ .strLit hsX
                        | some eStr' =>
                          simp only [hud] at hlitM
                          rw [unfoldDefinitionIdx_eq hag] at hud
                          exact hm0 ▸ .strLitWhnf hsX
                            (.trans (.delta (hext.unfoldDefinition_mono hud)) (ih.whnf d eStr' major₁ hlitM))
                      · rw [if_neg hs] at hlitM
                        dsimp only at hlitM
                        obtain rfl := SilentM.ok.inj hlitM
                        rw [hm0]; exact .refl
                    | natCtor n =>
                      simp only [hcl] at hlitM
                      obtain rfl := SilentM.ok.inj hlitM
                      rw [classifyLitFO_nat hcl, litToCtorIfNatIdx_eq hag]
                      exact litToCtorIfNat_red_ext hext d n
                    | keep =>
                      simp only [hcl] at hlitM
                      obtain rfl := SilentM.ok.inj hlitM
                      exact .refl
                  cases hmr1 : iotaMajorRuleIdx final limit hd.rules major₁ with
                  | some mr =>
                    simp only [hmr1] at hph
                    obtain rfl := Option.some.inj (SilentM.ok.inj hph)
                    exact ⟨.trans (ih.whnf d _ major₀ hw0) hred1, hmr1⟩
                  | none =>
                    simp only [hmr1] at hph
                    cases hm2 : majorToCtorFastP prim fuel final limit d hd.rules major₁ with
                    | error _ => simp only [hm2] at hph; exact nomatch hph
                    | ok major =>
                      simp only [hm2] at hph
                      split at hph
                      · exact nomatch hph
                      · cases hmr2 : iotaMajorRuleIdx final limit hd.rules major with
                        | none => simp only [hmr2] at hph; exact nomatch hph
                        | some mr =>
                          simp only [hmr2] at hph
                          obtain rfl := Option.some.inj (SilentM.ok.inj hph)
                          exact ⟨.trans (ih.whnf d _ major₀ hw0)
                            (.trans hred1 (ih.majorToCtor d hd.recName hd.cv hd.majorIdx hd.ruleParams
                              hd.rules major₁ major hfc hm2)), hmr2⟩
      obtain ⟨hredMaj, hmr⟩ := hprep
      obtain ⟨cnP, cnF, hmfn, hfcj, hrl, hmargs, hmlen⟩ := iotaMajorRuleIdx_spec hag hmr
      by_cases hinert : (hit.mr.rule.fire == .inert) = true
      · rw [if_pos hinert] at h; exact nomatch h
      rw [if_neg hinert] at h
      have hneInert : hit.mr.rule.fire ≠ .inert := fun heq => hinert (beq_iff_eq.mpr heq)
      cases hlev : liftOptSilent (md := md) (Level.isEquivListPure fuel hit.mr.usj
          (recFireComparands hit.mr.rule hd.cv.levelParams hd.us hit.mr.cvj.levelParams
            hd.args hd.ruleParams).1) with
      | error _ => simp only [hlev] at h; exact nomatch h
      | ok oklev =>
        simp only [hlev] at h
        cases oklev with
        | false => exact nomatch h
        | true =>
          try dsimp only at h
          split at h
          · exact nomatch h
          · rename_i okp hpk
            cases okp with
            | false => exact nomatch h
            | true =>
              try dsimp only at h
              have hparamOk : hit.mr.rule.compareParams = true →
                  DefEqList X d (hit.major.getAppArgs.take hit.mr.rule.ctorParams)
                    (recFireComparands hit.mr.rule hd.cv.levelParams hd.us hit.mr.cvj.levelParams
                      e.getAppArgs hd.ruleParams).2 := by
                intro hcp
                rw [if_pos hcp, hmargs] at hpk
                rw [hargs]
                exact ih.defEqList d _ _ hpk
              split at h
              · exact nomatch h
              · rename_i ok1 hok1
                cases ok1 with
                | false => exact nomatch h
                | true =>
                  try dsimp only at h
                  have hlen1 : (e.getAppArgs.take hd.majorIdx ++ [hit.major]).length = hd.majorIdx + 1 := by
                    simp only [List.length_append, List.length_take, List.length_singleton, halenE]
                    omega
                  have hcerts1 : Certs X d true
                      (hd.cv.type.instantiateLevelParams hd.cv.levelParams hd.us)
                      (e.getAppArgs.take hd.majorIdx ++ [hit.major]) := by
                    by_cases hs1 : slotsNeverFO hd.cv.type (hd.majorIdx + 1) = true
                    · exact slotsNeverFO_certs _ _ (by rw [hlen1]; exact slotsNeverFO_instLevelParams _ _ _ _ hs1)
                    · rw [if_neg hs1] at hok1
                      by_cases hs2 : slotsNeverFO (hd.cv.type.instantiateLevelParams hd.cv.levelParams hd.us)
                          (hd.majorIdx + 1) = true
                      · exact slotsNeverFO_certs _ _ (by rw [hlen1]; exact hs2)
                      · rw [if_neg hs2] at hok1
                        have hc := ih.iotaCertsSpine d true _ [] _ rfl hok1
                        rw [Expr.instantiateList_nil, ← hargs] at hc
                        exact hc
                  split at h
                  · exact nomatch h
                  · rename_i ok2i hok2i
                    cases ok2i with
                    | false => exact nomatch h
                    | true =>
                      obtain rfl := Option.some.inj (SilentM.ok.inj h)
                      have hcerts2AndIdx :
                          Certs X d true
                            (hit.mr.cvj.type.instantiateLevelParams hit.mr.cvj.levelParams hit.mr.usj)
                            hit.major.getAppArgs ∧
                          ∃ residual : Expr md,
                            (hd.majorIdx ≠ hd.ruleParams →
                              piResidual (hit.mr.cvj.type.instantiateLevelParams hit.mr.cvj.levelParams hit.mr.usj)
                                hit.major.getAppArgs = some residual) ∧
                            (hd.majorIdx ≠ hd.ruleParams →
                              DefEqList X d (residual.getAppArgs.drop hit.mr.rule.ctorParams)
                                ((e.getAppArgs.take hd.majorIdx).drop hd.ruleParams)) := by
                        simp only [Bool.not_not] at hok2i
                        by_cases hfast2 : (slotsNeverFO hit.mr.cvj.type (hit.mr.rule.ctorParams + hit.mr.rule.nfields) &&
                            (hd.majorIdx == hd.ruleParams)) = true
                        · obtain ⟨hsC, hmrEq⟩ := (Bool.and_eq_true _ _).mp hfast2
                          have heqmr : hd.majorIdx = hd.ruleParams := eq_of_beq hmrEq
                          exact ⟨slotsNeverFO_certs _ _ (by rw [hmlen]; exact slotsNeverFO_instLevelParams _ _ _ _ hsC),
                            .bvar 0, fun hne => absurd heqmr hne, fun hne => absurd heqmr hne⟩
                        · rw [if_neg hfast2] at hok2i
                          split at hok2i
                          · exact nomatch hok2i
                          · rename_i ok2 hok2
                            cases ok2 with
                            | false => exact nomatch hok2i
                            | true =>
                              try dsimp only at hok2i
                              have hcerts2 : Certs X d true
                                  (hit.mr.cvj.type.instantiateLevelParams hit.mr.cvj.levelParams hit.mr.usj)
                                  hit.major.getAppArgs := by
                                by_cases hsc : (slotsNeverFO hit.mr.cvj.type (hit.mr.rule.ctorParams + hit.mr.rule.nfields) ||
                                    slotsNeverFO (hit.mr.cvj.type.instantiateLevelParams hit.mr.cvj.levelParams hit.mr.usj)
                                      (hit.mr.rule.ctorParams + hit.mr.rule.nfields)) = true
                                · rcases (Bool.or_eq_true _ _).mp hsc with hsC1 | hsC2
                                  · exact slotsNeverFO_certs _ _ (by rw [hmlen]; exact slotsNeverFO_instLevelParams _ _ _ _ hsC1)
                                  · exact slotsNeverFO_certs _ _ (by rw [hmlen]; exact hsC2)
                                · rw [if_neg hsc] at hok2
                                  have hc := ih.iotaCertsSpine d true _ [] _ rfl hok2
                                  rw [Expr.instantiateList_nil, hmargs] at hc
                                  exact hc
                              by_cases hmrEq : (hd.majorIdx == hd.ruleParams) = true
                              · have heqmr : hd.majorIdx = hd.ruleParams := eq_of_beq hmrEq
                                exact ⟨hcerts2, .bvar 0, fun hne => absurd heqmr hne, fun hne => absurd heqmr hne⟩
                              · rw [if_neg hmrEq, hmargs] at hok2i
                                cases hres : piResidual
                                    (hit.mr.cvj.type.instantiateLevelParams hit.mr.cvj.levelParams hit.mr.usj)
                                    hit.major.getAppArgs with
                                | none => simp only [hres] at hok2i; exact nomatch hok2i
                                | some residual =>
                                  simp only [hres, Expr.getAppArgsFast_eq] at hok2i
                                  refine ⟨hcerts2, residual, fun _ => rfl, fun _ => ?_⟩
                                  rw [hargs]
                                  exact ih.defEqList d _ _ hok2i
                      obtain ⟨hcerts2, residual, hresP, hidxP⟩ := hcerts2AndIdx
                      have hredMajE : Red X d (e.getAppArgs.getD hd.majorIdx (.bvar 0)) hit.major := by
                        rw [hargs]; exact hredMaj
                      have hlevE : ∀ φ, Level.EvalEqList φ hit.mr.usj
                          (recFireComparands hit.mr.rule hd.cv.levelParams hd.us hit.mr.cvj.levelParams
                            e.getAppArgs hd.ruleParams).1 := by
                        rw [hargs]; exact Level.isEquivListPure_sound (liftOptSilent_ok hlev)
                      have hiota := Red.iota hfn hfc halenE husl hredMajE
                        hmfn (hext.find_ctor hfcj) hrl hmlen hneInert hlevE hparamOk hcerts1 hcerts2 hresP hidxP
                      rw [hargs, ← hmargs] at hiota
                      exact .trans hiota (iotaApplyRhsFO_red _ _)

private theorem step_reduceProjCore_ext (hag : EnvAgree final limit env)
    (hext : EnvExtAssumed env X)
    (ih : CoreFastSoundExt prim final limit env X fuel) :
    ∀ d sn i c out,
      reduceProjCoreFastP prim (fuel + 1) final limit d sn i c = .ok (some out) →
      Red X d (.proj sn i c) out := by
  intro d sn i c out h
  unfold reduceProjCoreFastP at h
  simp only [natBeq_eq_beq, strLitToConstructorFO_eq, keyEqFO_eq,
    exprInstLevelParamsFO_eq, collectAppSpineRev_fn, collectAppSpineRev_argsRev,
    listRevFast_eq, List.reverse_reverse, List.length_reverse] at h
  have hAfterLit : ∀ (e' : Expr md), Red X d c e' →
      (match indexedFindProj? final limit sn i with
       | none => .ok none
       | some entry =>
         match exprAsConst? e'.getAppFn with
         | none => .ok none
         | some hd =>
           if hd.name == entry.ctor && decide (i < entry.numFields) &&
               e'.getAppArgs.length == entry.numParams + entry.numFields &&
               hd.levels.length == entry.levelParams.length &&
               entry.fireOkPure hd.levels then
             match indexedFind? final limit hd.name with
             | none => .ok none
             | some ci =>
               match ciAsCtorInfo? ci with
               | none => .ok none
               | some cp =>
                 let ctorArity := entry.numParams + entry.numFields
                 let okicStep : SilentM md Bool :=
                   if slotsNeverFO cp.cv.type ctorArity then .ok true
                   else
                     let ctorTyInst := cp.cv.type.instantiateLevelParams cp.cv.levelParams hd.levels
                     if slotsNeverFO ctorTyInst ctorArity then .ok true
                     else iotaCertsSpineFastP prim fuel final limit d true ctorTyInst [] e'.getAppArgs
                 match okicStep with
                 | .error _ => .error ()
                 | .ok okic =>
                   match okic with
                   | true => .ok (some (e'.getAppArgs.reverse.getD (entry.numFields - 1 - i) (.bvar 0)))
                   | false => .ok none
           else .ok none : SilentM md (Option (Expr md))) = .ok (some out) →
      Red X d (.proj sn i c) out := by
    intro e' hredC h
    rw [hag.findProj?_eq] at h
    cases hfp : env.findProj? sn i with
    | none => simp only [hfp] at h; exact nomatch h
    | some entry =>
      simp only [hfp] at h
      cases hhd : exprAsConst? e'.getAppFn with
      | none => simp only [hhd] at h; exact nomatch h
      | some hd =>
        simp only [hhd] at h
        have hfn := exprAsConst?_eq_some hhd
        by_cases hcond : (hd.name == entry.ctor && decide (i < entry.numFields) &&
            e'.getAppArgs.length == entry.numParams + entry.numFields &&
            hd.levels.length == entry.levelParams.length &&
            entry.fireOkPure hd.levels) = true
        · rw [if_pos hcond] at h
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
          obtain ⟨⟨⟨⟨hname, hi⟩, hlen⟩, husl⟩, hfire⟩ := hcond
          rw [hname] at hfn h
          rw [hag entry.ctor] at h
          cases hfc : env.find? entry.ctor with
          | none => simp only [hfc] at h; exact nomatch h
          | some ci =>
            simp only [hfc] at h
            cases hcp : ciAsCtorInfo? ci with
            | none => simp only [hcp] at h; exact nomatch h
            | some cp =>
              simp only [hcp] at h
              have hci := ciAsCtorInfo?_eq_some hcp; subst hci
              cases hic : (if slotsNeverFO cp.cv.type (entry.numParams + entry.numFields) then .ok true
                  else if slotsNeverFO (cp.cv.type.instantiateLevelParams cp.cv.levelParams hd.levels)
                      (entry.numParams + entry.numFields) then .ok true
                  else iotaCertsSpineFastP prim fuel final limit d true
                      (cp.cv.type.instantiateLevelParams cp.cv.levelParams hd.levels) []
                      e'.getAppArgs : SilentM md Bool) with
              | error _ => simp only [hic] at h; exact nomatch h
              | ok okic =>
                simp only [hic] at h
                cases okic with
                | false => exact nomatch h
                | true =>
                  dsimp only at h
                  have hcerts : Certs X d true
                      (cp.cv.type.instantiateLevelParams cp.cv.levelParams hd.levels)
                      e'.getAppArgs := by
                    by_cases hs1 : slotsNeverFO cp.cv.type (entry.numParams + entry.numFields) = true
                    · exact slotsNeverFO_certs _ _ (by rw [hlen]; exact slotsNeverFO_instLevelParams _ _ _ _ hs1)
                    · rw [if_neg hs1] at hic
                      by_cases hs2 : slotsNeverFO
                          (cp.cv.type.instantiateLevelParams cp.cv.levelParams hd.levels)
                          (entry.numParams + entry.numFields) = true
                      · exact slotsNeverFO_certs _ _ (by rw [hlen]; exact hs2)
                      · rw [if_neg hs2] at hic
                        have hc := ih.iotaCertsSpine d true _ [] e'.getAppArgs rfl hic
                        rwa [Expr.instantiateList_nil] at hc
                  obtain ⟨entry', hfp', hlps', hnP', hct', hnF', _, _, _, hfireEq⟩ :=
                    hext.findProj?_coh hfp
                  have hfc' := hext.find_ctor hfc
                  rw [← hct'] at hfc'
                  have hprojStep := Red.proj hfp' (by rw [hct']; exact hfn) (by rw [hnF']; exact hi)
                    (by rw [hnP', hnF']; exact hlen) (by rw [hlps']; exact husl)
                    ((hfireEq _).mp (fireOkPure_sem hfire))
                    hfc' hcerts
                  rw [getD_reverse_proj hlen hi] at h
                  obtain rfl := Option.some.inj (SilentM.ok.inj h)
                  exact Red.trans (.projArg hredC) (by simpa only [hnP'] using hprojStep)
        · rw [if_neg hcond] at h; exact nomatch h
  cases hsl : exprAsStrLit? c with
  | none => simp only [hsl] at h; exact hAfterLit c .refl h
  | some s =>
    simp only [hsl] at h
    have hc0 := exprAsStrLit?_eq_some hsl
    unfold strLitWhnfStepIdx at h
    by_cases hs : strLitSupportedIdx final limit = true
    · rw [if_pos hs] at h
      simp only [strLitToConstructorFO_eq] at h
      cases hud : unfoldDefinitionIdx final limit (strLitToConstructor s) with
      | none =>
        simp only [hud] at h
        rw [strLitSupportedIdx_eq hag] at hs
        exact hAfterLit (strLitToConstructor s) (hc0 ▸ .strLit (hext.strLitSupported_mono hs)) h
      | some eStr' =>
        simp only [hud] at h
        cases hws : whnfFastP prim fuel final limit d eStr' with
        | error _ => simp only [hws] at h; exact nomatch h
        | ok e' =>
          simp only [hws] at h
          rw [strLitSupportedIdx_eq hag] at hs
          rw [unfoldDefinitionIdx_eq hag] at hud
          exact hAfterLit e'
            (hc0 ▸ .strLitWhnf (hext.strLitSupported_mono hs)
              (.trans (.delta (hext.unfoldDefinition_mono hud)) (ih.whnf d eStr' e' hws))) h
    · rw [if_neg hs] at h
      dsimp only at h
      exact hAfterLit (.lit (.strVal s)) (by rw [← hc0]; exact .refl) h

private theorem step_tryUnfoldProjApp_ext (ih : CoreFastSoundExt prim final limit env X fuel) :
    ∀ d e out,
      tryUnfoldProjAppFastP prim (fuel + 1) final limit d e = .ok (some out) →
      Red X d e out := by
  intro d e out h
  unfold tryUnfoldProjAppFastP at h
  by_cases hp : headIsProjFO e = true
  · rw [if_pos hp] at h
    cases hwc : whnfCoreFastP prim fuel final limit d false e with
    | error _ => simp only [hwc] at h; exact nomatch h
    | ok e' =>
      simp only [hwc] at h
      by_cases heq : exprEqFO e' e = true
      · rw [if_pos heq] at h; exact nomatch h
      · rw [if_neg heq] at h
        obtain rfl := Option.some.inj (SilentM.ok.inj h)
        exact ih.whnfCore d false e e' hwc
  · rw [if_neg hp] at h; exact nomatch h

private theorem step_lazyDeltaProj_ext (hag : EnvAgree final limit env)
    (hext : EnvExtAssumed env X) (hSC : StoreClosed X)
    (ih : CoreFastSoundExt prim final limit env X fuel) :
    ∀ d sn i a b,
      lazyDeltaProjFastP prim (fuel + 1) final limit d sn i a b = .ok true →
      DefEq X d (.proj sn i a) (.proj sn i b) := by
  intro d sn i a b h
  unfold lazyDeltaProjFastP at h
  simp only [exprEqFO_eq] at h
  by_cases heq : (a == b) = true
  · obtain rfl := eq_of_beq heq; exact .refl
  rw [if_neg heq] at h
  by_cases hreb : Nat.blt (clampDepthPairFO d a b) d = true
  · rw [if_pos hreb] at h
    obtain ⟨hlt, haD, hbD⟩ := clampDepthPairFO_lt hreb
    exact defeq_lift_open hSC (Nat.le_of_lt hlt) haD hbD (ih.lazyDeltaProj _ sn i a b h)
  rw [if_neg hreb] at h
  have hspec := classifyLazyDeltaFO_spec (unfoldInfoIdx final limit a) (unfoldInfoIdx final limit b)
  cases hcld : classifyLazyDeltaFO (unfoldInfoIdx final limit a) (unfoldInfoIdx final limit b) with
  | onlyLeft infoA =>
    rw [hcld] at h hspec; dsimp only at h hspec
    have hda := hext.unfoldDefinition_mono (unfoldInfoIdx_unfold_eq hag hspec)
    cases hps : (if headIsProjFO b then tryUnfoldProjAppFastP prim fuel final limit d b else .ok none) with
    | error _ => simp only [hps] at h; exact nomatch h
    | ok optB =>
      simp only [hps] at h
      cases optB with
      | some b₂ =>
        have hredB : Red X d b b₂ := by
          by_cases hp : headIsProjFO b = true
          · rw [if_pos hp] at hps; exact ih.tryUnfoldProjApp d b b₂ hps
          · rw [if_neg hp] at hps; exact nomatch hps
        exact .redR (.projArg hredB) (ih.lazyDeltaProj d sn i a b₂ h)
      | none =>
        cases hwa : whnfCoreFastP prim fuel final limit d true (applyUnfoldInfo infoA a) with
        | error _ => simp only [hwa] at h; exact nomatch h
        | ok a₃ =>
          simp only [hwa] at h
          exact .redL (.projArg (.trans (.delta hda) (ih.whnfCore d true _ a₃ hwa)))
            (ih.lazyDeltaProj d sn i a₃ b h)
  | onlyRight infoB =>
    rw [hcld] at h hspec; dsimp only at h hspec
    have hdb := hext.unfoldDefinition_mono (unfoldInfoIdx_unfold_eq hag hspec)
    cases hps : (if headIsProjFO a then tryUnfoldProjAppFastP prim fuel final limit d a else .ok none) with
    | error _ => simp only [hps] at h; exact nomatch h
    | ok optA =>
      simp only [hps] at h
      cases optA with
      | some a₂ =>
        have hredA : Red X d a a₂ := by
          by_cases hp : headIsProjFO a = true
          · rw [if_pos hp] at hps; exact ih.tryUnfoldProjApp d a a₂ hps
          · rw [if_neg hp] at hps; exact nomatch hps
        exact .redL (.projArg hredA) (ih.lazyDeltaProj d sn i a₂ b h)
      | none =>
        cases hwb : whnfCoreFastP prim fuel final limit d true (applyUnfoldInfo infoB b) with
        | error _ => simp only [hwb] at h; exact nomatch h
        | ok b₃ =>
          simp only [hwb] at h
          exact .redR (.projArg (.trans (.delta hdb) (ih.whnfCore d true _ b₃ hwb)))
            (ih.lazyDeltaProj d sn i a b₃ h)
  | unfoldLeft infoA =>
    rw [hcld] at h hspec; dsimp only at h hspec
    have hda := hext.unfoldDefinition_mono (unfoldInfoIdx_unfold_eq hag hspec)
    cases hwa : whnfCoreFastP prim fuel final limit d true (applyUnfoldInfo infoA a) with
    | error _ => simp only [hwa] at h; exact nomatch h
    | ok a₃ =>
      simp only [hwa] at h
      exact .redL (.projArg (.trans (.delta hda) (ih.whnfCore d true _ a₃ hwa)))
        (ih.lazyDeltaProj d sn i a₃ b h)
  | unfoldRight infoB =>
    rw [hcld] at h hspec; dsimp only at h hspec
    have hdb := hext.unfoldDefinition_mono (unfoldInfoIdx_unfold_eq hag hspec)
    cases hwb : whnfCoreFastP prim fuel final limit d true (applyUnfoldInfo infoB b) with
    | error _ => simp only [hwb] at h; exact nomatch h
    | ok b₃ =>
      simp only [hwb] at h
      exact .redR (.projArg (.trans (.delta hdb) (ih.whnfCore d true _ b₃ hwb)))
        (ih.lazyDeltaProj d sn i a b₃ h)
  | sameRegular infoA infoB =>
    rw [hcld] at h hspec; dsimp only at h hspec
    have hda := hext.unfoldDefinition_mono (unfoldInfoIdx_unfold_eq hag hspec.1)
    have hdb := hext.unfoldDefinition_mono (unfoldInfoIdx_unfold_eq hag hspec.2)
    have hBoth : (match whnfCoreFastP prim fuel final limit d true (applyUnfoldInfo infoA a) with
        | .error _ => .error ()
        | .ok a₃ =>
          match whnfCoreFastP prim fuel final limit d true (applyUnfoldInfo infoB b) with
          | .error _ => .error ()
          | .ok b₃ => lazyDeltaProjFastP prim fuel final limit d sn i a₃ b₃ : SilentM md Bool) = .ok true →
        DefEq X d (.proj sn i a) (.proj sn i b) := by
      intro hb
      cases hwa : whnfCoreFastP prim fuel final limit d true (applyUnfoldInfo infoA a) with
      | error _ => simp only [hwa] at hb; exact nomatch hb
      | ok a₃ =>
        simp only [hwa] at hb
        cases hwb : whnfCoreFastP prim fuel final limit d true (applyUnfoldInfo infoB b) with
        | error _ => simp only [hwb] at hb; exact nomatch hb
        | ok b₃ =>
          simp only [hwb] at hb
          exact .redBoth (.projArg (.trans (.delta hda) (ih.whnfCore d true _ a₃ hwa)))
            (.projArg (.trans (.delta hdb) (ih.whnfCore d true _ b₃ hwb)))
            (ih.lazyDeltaProj d sn i a₃ b₃ hb)
    cases hsm : sameHeadMatchFO a b with
    | none => simp only [hsm] at h; exact hBoth h
    | fvarEq _ _ => simp only [hsm] at h; exact hBoth h
    | constEq us us' as bs =>
      simp only [hsm] at h
      obtain ⟨n, haf, hbf, rfl, rfl⟩ := sameHeadMatchFO_const hsm
      cases hlv : Level.isEquivListPure fuel us us' with
      | none => simp only [hlv] at h; exact hBoth h
      | some blv =>
        simp only [hlv] at h
        cases blv with
        | false => try dsimp only at h; exact hBoth h
        | true =>
          try dsimp only at h
          cases hdl : defEqListFastP prim fuel final limit d a.getAppArgs.reverse b.getAppArgs.reverse with
          | error _ => simp only [hdl] at h; exact nomatch h
          | ok bsh =>
            simp only [hdl] at h
            cases bsh with
            | true =>
              exact .proj (.constSpine haf hbf (Level.isEquivListPure_sound hlv)
                (defEqList_of_reverse (ih.defEqList d _ _ hdl)))
            | false => try dsimp only at h; exact hBoth h
  | unfoldBoth infoA infoB =>
    rw [hcld] at h hspec; dsimp only at h hspec
    have hda := hext.unfoldDefinition_mono (unfoldInfoIdx_unfold_eq hag hspec.1)
    have hdb := hext.unfoldDefinition_mono (unfoldInfoIdx_unfold_eq hag hspec.2)
    cases hwa : whnfCoreFastP prim fuel final limit d true (applyUnfoldInfo infoA a) with
    | error _ => simp only [hwa] at h; exact nomatch h
    | ok a₃ =>
      simp only [hwa] at h
      cases hwb : whnfCoreFastP prim fuel final limit d true (applyUnfoldInfo infoB b) with
      | error _ => simp only [hwb] at h; exact nomatch h
      | ok b₃ =>
        simp only [hwb] at h
        exact .redBoth (.projArg (.trans (.delta hda) (ih.whnfCore d true _ a₃ hwa)))
          (.projArg (.trans (.delta hdb) (ih.whnfCore d true _ b₃ hwb)))
          (ih.lazyDeltaProj d sn i a₃ b₃ h)
  | neither =>
    rw [hcld] at h; dsimp only at h
    cases hrx : reduceProjCoreFastP prim fuel final limit d sn i a with
    | error _ => simp only [hrx] at h; exact nomatch h
    | ok optX =>
      simp only [hrx] at h
      cases optX with
      | none => exact .proj (ih.defeq d true a b h)
      | some x =>
        cases hry : reduceProjCoreFastP prim fuel final limit d sn i b with
        | error _ => simp only [hry] at h; exact nomatch h
        | ok optY =>
          simp only [hry] at h
          cases optY with
          | none => exact .proj (ih.defeq d true a b h)
          | some y =>
            exact .redBoth (ih.reduceProjCore d sn i a x hrx) (ih.reduceProjCore d sn i b y hry)
              (ih.defeq d true x y h)

private theorem step_whnfCore_ext (hag : EnvAgree final limit env)
    (hext : EnvExtAssumed env X) (hSC : StoreClosed X)
    (ih : CoreFastSoundExt prim final limit env X fuel) :
    ∀ d cheap e out, whnfCoreFastP prim (fuel + 1) final limit d cheap e = .ok out → Red X d e out := by
  intro d cheap e out h
  unfold whnfCoreFastP at h
  simp only [natBeq_eq_beq, hasFvarFO_eq, strLitToConstructorFO_eq, keyEqFO_eq,
    exprInstLevelParamsFO_eq, collectAppSpineRev_fn, collectAppSpineRev_argsRev,
    listRevFast_eq, List.reverse_reverse, List.length_reverse] at h
  have hrebStep {e₀ : Expr md} {kCont : SilentM md (Expr md)}
      (hk : (if Nat.blt (clampDepthFO d e₀) d then
        match whnfCoreFastP prim fuel final limit (clampDepthFO d e₀) cheap e₀ with
        | .ok r => if fvarBoundDeepLeFO (clampDepthFO d e₀) r then .ok r else .error ()
        | .error _ => .error ()
      else kCont) = .ok out)
      (hfall : kCont = .ok out → Red X d e₀ out) : Red X d e₀ out := by
    by_cases hreb : Nat.blt (clampDepthFO d e₀) d = true
    · rw [if_pos hreb] at hk
      obtain ⟨hlt, heD⟩ := clampDepthFO_lt hreb
      cases h0 : whnfCoreFastP prim fuel final limit (clampDepthFO d e₀) cheap e₀ with
      | error _ => simp only [h0] at hk; exact nomatch hk
      | ok r0 =>
        simp only [h0] at hk
        by_cases hrz : fvarBoundDeepLeFO (clampDepthFO d e₀) r0 = true
        · rw [if_pos hrz] at hk
          obtain rfl := SilentM.ok.inj hk
          exact red_lift_open hSC (Nat.le_of_lt hlt) heD
            (fvarsLtDeep_of_fvarBoundDeepLeFO hrz) (ih.whnfCore _ cheap e₀ r0 h0)
        · rw [if_neg hrz] at hk; exact nomatch hk
    · rw [if_neg hreb] at hk
      exact hfall hk
  cases e with
  | sort _ | fvar _ _ | forallE _ _ _ | lam _ _ _ | const _ _ | lit _ =>
    dsimp only at h; obtain rfl := SilentM.ok.inj h; exact .refl
  | letE _ _ _ _ | bvar _ => exact nomatch h
  | app f a =>
    dsimp only at h
    refine hrebStep (e₀ := .app f a) h fun h => ?_
    cases hfn : (Expr.app f a).getAppFn with
    | lam ty body mb =>
      simp only [hfn] at h
      have hmk : Expr.mkAppN (.lam ty body mb) (Expr.app f a).getAppArgs = .app f a := by
        rw [← hfn]; exact Expr.mkAppN_getApp' (.app f a)
      by_cases hbb : (bvarBoundFO (Expr.app f a) == 0) = true
      · rw [if_pos hbb] at h
        have hargsC : allBVarClosedFO (Expr.app f a).getAppArgs = true :=
          allBVarClosedFO_of_forall (bvarBound_getAppArgs (.app f a)
            (by rw [← bvarBoundFO_eq]; exact eq_of_beq hbb))
        have hbp := runBetaPeelNeverFO_sound (env := X) (d := d)
          (fn := .lam ty body mb) hargsC
        cases hact : runBetaPeelNeverFO (.lam ty body mb) (Expr.app f a).getAppArgs with
        | done e' =>
          rw [hact] at h hbp; dsimp only at h hbp
          obtain rfl := SilentM.ok.inj h
          rwa [hmk] at hbp
        | cont e' =>
          rw [hact] at h hbp; dsimp only at h hbp
          rw [hmk] at hbp
          by_cases hnw : exprNeedsWhnfCoreFO e' = true
          · rw [if_pos hnw] at h; exact .trans hbp (ih.whnfCore d cheap e' out h)
          · rw [if_neg hnw] at h; obtain rfl := SilentM.ok.inj h; exact hbp
        | cert lamFn subsRev rest =>
          rw [hact] at h hbp; dsimp only at h hbp
          rw [hmk] at hbp
          exact .trans hbp.2 (ih.whnfBetaSpine d cheap lamFn subsRev rest out hbp.1 h)
      · rw [if_neg hbb] at h
        have hred := ih.whnfBetaSpine d cheap (.lam ty body mb) [] (Expr.app f a).getAppArgs out rfl h
        rw [Expr.instantiateList_nil, hmk] at hred
        exact hred
    | const n us =>
      simp only [hfn] at h
      cases hrh : recHeadIdx final limit n us (Expr.app f a).getAppArgs.reverse with
      | none => simp only [hrh] at h; obtain rfl := SilentM.ok.inj h; exact .refl
      | some hd =>
        simp only [hrh] at h
        obtain ⟨hrn, hus, hfc, hle, hargsT, halen, husl⟩ := recHeadIdx_spec hag hrh
        rw [List.reverse_reverse] at hargsT
        have hfc' : X.find? hd.recName = some (.recInfo hd.cv hd.majorIdx hd.ruleParams hd.rules) := by
          rw [hrn]; exact hext.find_rec hfc
        have husl' : hd.us.length = hd.cv.levelParams.length := by rw [hus]; exact husl
        cases hiota : iotaRecFastP prim fuel final limit d hd with
        | error _ => simp only [hiota] at h; exact nomatch h
        | ok opt =>
          simp only [hiota] at h
          cases opt with
          | none => obtain rfl := SilentM.ok.inj h; exact .refl
          | some r =>
            dsimp only at h
            have hmk : Expr.mkAppN (.const n us) (Expr.app f a).getAppArgs = .app f a := by
              rw [← hfn]; exact Expr.mkAppN_getApp' (.app f a)
            have hred0 := ih.iotaRec d hd r hfc' halen husl' hiota
            rw [hrn, hus, hargsT] at hred0
            by_cases hlen : ((Expr.app f a).getAppArgs.length == hd.majorIdx + 1) = true
            · rw [if_pos hlen] at h
              have htake : (Expr.app f a).getAppArgs.take (hd.majorIdx + 1) = (Expr.app f a).getAppArgs := by
                rw [← eq_of_beq hlen, List.take_length]
              rw [htake, hmk] at hred0
              by_cases hnw : exprNeedsWhnfCoreFO r = true
              · rw [if_pos hnw] at h; exact .trans hred0 (ih.whnfCore d cheap r out h)
              · rw [if_neg hnw] at h; obtain rfl := SilentM.ok.inj h; exact hred0
            · rw [if_neg hlen] at h
              have hred1 := red_mkAppN_fn hred0 ((Expr.app f a).getAppArgs.drop (hd.majorIdx + 1))
              rw [← mkAppN_append_eq, List.take_append_drop, hmk] at hred1
              exact .trans hred1 (ih.whnfCore d cheap _ out h)
    | proj sn i pe =>
      simp only [hfn] at h
      have hmk : Expr.mkAppN (.proj sn i pe) (Expr.app f a).getAppArgs = .app f a := by
        rw [← hfn]; exact Expr.mkAppN_getApp' (.app f a)
      cases hwc : whnfCoreFastP prim fuel final limit d cheap (.proj sn i pe) with
      | error _ => simp only [hwc] at h; exact nomatch h
      | ok fn' =>
        simp only [hwc] at h
        have hredFn : Red X d (.app f a) (Expr.mkAppN fn' (Expr.app f a).getAppArgs) := by
          have hr := red_mkAppN_fn (ih.whnfCore d cheap _ fn' hwc) (Expr.app f a).getAppArgs
          rwa [hmk] at hr
        cases hcl : classifyProjHeadFO fn' (Expr.app f a).getAppArgs.reverse with
        | beta lamFn bArgs =>
          simp only [hcl] at h
          obtain ⟨rfl, rfl⟩ := classifyProjHeadFO_beta hcl
          rw [List.reverse_reverse] at h
          by_cases hbb : (bvarBoundFO (Expr.app f a) == 0) = true
          · rw [if_pos hbb] at h
            have hargsC : allBVarClosedFO (Expr.app f a).getAppArgs = true :=
              allBVarClosedFO_of_forall (bvarBound_getAppArgs (.app f a)
                (by rw [← bvarBoundFO_eq]; exact eq_of_beq hbb))
            have hbp := runBetaPeelNeverFO_sound (env := X) (d := d)
              (fn := lamFn) hargsC
            cases hact : runBetaPeelNeverFO lamFn (Expr.app f a).getAppArgs with
            | done e' =>
              rw [hact] at h hbp; dsimp only at h hbp; obtain rfl := SilentM.ok.inj h
              exact .trans hredFn hbp
            | cont e' =>
              rw [hact] at h hbp; dsimp only at h hbp
              by_cases hnw : exprNeedsWhnfCoreFO e' = true
              · rw [if_pos hnw] at h; exact .trans hredFn (.trans hbp (ih.whnfCore d cheap e' out h))
              · rw [if_neg hnw] at h; obtain rfl := SilentM.ok.inj h; exact .trans hredFn hbp
            | cert lamFn' subsRev rest =>
              rw [hact] at h hbp; dsimp only at h hbp
              exact .trans hredFn (.trans hbp.2 (ih.whnfBetaSpine d cheap lamFn' subsRev rest out hbp.1 h))
          · rw [if_neg hbb] at h
            have hred2 := ih.whnfBetaSpine d cheap lamFn [] (Expr.app f a).getAppArgs out rfl h
            rw [Expr.instantiateList_nil] at hred2
            exact .trans hredFn hred2
        | constSpine n us cArgsRev =>
          simp only [hcl] at h
          have hcs := classifyProjHeadFO_constSpine hcl
          rw [List.reverse_reverse] at hcs
          cases hrh : recHeadIdx final limit n us cArgsRev with
          | none => simp only [hrh] at h; obtain rfl := SilentM.ok.inj h; exact hredFn
          | some hd =>
            simp only [hrh] at h
            obtain ⟨hrn, hus, hfc, hle, hargsT, halen, husl⟩ := recHeadIdx_spec hag hrh
            have hfc' : X.find? hd.recName = some (.recInfo hd.cv hd.majorIdx hd.ruleParams hd.rules) := by
              rw [hrn]; exact hext.find_rec hfc
            have husl' : hd.us.length = hd.cv.levelParams.length := by rw [hus]; exact husl
            cases hiota : iotaRecFastP prim fuel final limit d hd with
            | error _ => simp only [hiota] at h; exact nomatch h
            | ok opt =>
              simp only [hiota] at h
              cases opt with
              | none => obtain rfl := SilentM.ok.inj h; exact hredFn
              | some r =>
                dsimp only at h
                have hred0 := ih.iotaRec d hd r hfc' halen husl' hiota
                rw [hrn, hus, hargsT] at hred0
                by_cases hlen : (cArgsRev.length == hd.majorIdx + 1) = true
                · rw [if_pos hlen] at h
                  have htake : cArgsRev.reverse.take (hd.majorIdx + 1) = cArgsRev.reverse := by
                    have hlr : cArgsRev.reverse.length = hd.majorIdx + 1 := by
                      rw [List.length_reverse]; exact eq_of_beq hlen
                    rw [← hlr, List.take_length]
                  rw [htake, hcs] at hred0
                  by_cases hnw : exprNeedsWhnfCoreFO r = true
                  · rw [if_pos hnw] at h; exact .trans hredFn (.trans hred0 (ih.whnfCore d cheap r out h))
                  · rw [if_neg hnw] at h; obtain rfl := SilentM.ok.inj h; exact .trans hredFn hred0
                · rw [if_neg hlen] at h
                  have hredI := red_mkAppN_fn hred0 (cArgsRev.reverse.drop (hd.majorIdx + 1))
                  rw [← mkAppN_append_eq, List.take_append_drop, hcs] at hredI
                  exact .trans hredFn (.trans hredI (ih.whnfCore d cheap _ out h))
        | stuck =>
          simp only [hcl] at h; obtain rfl := SilentM.ok.inj h; exact hredFn
    | fvar _ _ | sort _ | forallE _ _ _ | lit _ | app _ _ =>
      simp only [hfn] at h; obtain rfl := SilentM.ok.inj h; exact .refl
    | letE _ _ _ _ | bvar _ =>
      simp only [hfn] at h; exact nomatch h
  | proj sn i pe =>
    dsimp only at h
    refine hrebStep (e₀ := .proj sn i pe) h fun h => ?_
    cases hsc : (if cheap then
        if exprNeedsWhnfCoreFO pe then whnfCoreFastP prim fuel final limit d true pe else .ok pe
      else whnfFastP prim fuel final limit d pe) with
    | error _ => simp only [hsc] at h; exact nomatch h
    | ok c =>
      simp only [hsc] at h
      have hredC : Red X d pe c := by
        cases cheap with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hsc
          exact ih.whnf d pe c hsc
        | true =>
          simp only [↓reduceIte] at hsc
          by_cases hnw : exprNeedsWhnfCoreFO pe = true
          · rw [if_pos hnw] at hsc; exact ih.whnfCore d true pe c hsc
          · rw [if_neg hnw] at hsc; obtain rfl := SilentM.ok.inj hsc; exact .refl
      cases hrc : reduceProjCoreFastP prim fuel final limit d sn i c with
      | error _ => simp only [hrc] at h; exact nomatch h
      | ok opt =>
        simp only [hrc] at h
        cases opt with
        | none => obtain rfl := SilentM.ok.inj h; exact .refl
        | some projOut =>
          try dsimp only at h
          have hbase := Red.trans (.projArg hredC) (ih.reduceProjCore d sn i c projOut hrc)
          by_cases hnw : exprNeedsWhnfCoreFO projOut = true
          · rw [if_pos hnw] at h; exact .trans hbase (ih.whnfCore d cheap projOut out h)
          · rw [if_neg hnw] at h; obtain rfl := SilentM.ok.inj h; exact hbase

private theorem step_whnf_ext (hag : EnvAgree final limit env)
    (hext : EnvExtAssumed env X) (hSC : StoreClosed X)
    (ih : CoreFastSoundExt prim final limit env X fuel) :
    ∀ d e out, whnfFastP prim (fuel + 1) final limit d e = .ok out → Red X d e out := by
  intro d e out h
  unfold whnfFastP at h
  simp only [natBeq_eq_beq, hasFvarFO_eq] at h
  cases hk : classifyWhnfKind e with
  | val => simp only [hk] at h; obtain rfl := SilentM.ok.inj h; exact .refl
  | err => simp only [hk] at h; exact nomatch h
  | constHead =>
    simp only [hk] at h
    have hfv : e.hasFvar = false := classifyWhnfKind_const hk
    by_cases hnz : (!(d == 0)) = true
    · rw [if_pos hnz] at h
      cases h0 : whnfFastP prim fuel final limit 0 e with
      | error _ => simp only [h0] at h; exact nomatch h
      | ok r0 =>
        simp only [h0] at h
        by_cases hrz : (!r0.hasFvar) = true
        · rw [if_pos hrz] at h
          obtain rfl := SilentM.ok.inj h
          exact red_lift_closed hSC hfv (not_eq_true_imp_false hrz) (ih.whnf 0 e r0 h0)
        · rw [if_neg hrz] at h; exact nomatch h
    · rw [if_neg hnz] at h
      have hd0 : d = 0 := by
        cases hq : (d == 0) with
        | true => exact eq_of_beq hq
        | false => exact absurd (by simp [hq]) hnz
      subst hd0
      cases hud : unfoldConstHeadIdx final limit e with
      | none => simp only [hud] at h; obtain rfl := SilentM.ok.inj h; exact .refl
      | some e₂ =>
        simp only [hud] at h
        exact .trans (.delta (hext.unfoldDefinition_mono (unfoldConstHeadIdx_eq hag hud)))
          (ih.whnf 0 e₂ out h)
  | redex =>
    simp only [hk] at h
    by_cases hreb : Nat.blt (clampDepthFO d e) d = true
    · rw [if_pos hreb] at h
      obtain ⟨hlt, heD⟩ := clampDepthFO_lt hreb
      cases h0 : whnfFastP prim fuel final limit (clampDepthFO d e) e with
      | error _ => simp only [h0] at h; exact nomatch h
      | ok r0 =>
        simp only [h0] at h
        by_cases hrz : fvarBoundDeepLeFO (clampDepthFO d e) r0 = true
        · rw [if_pos hrz] at h
          obtain rfl := SilentM.ok.inj h
          exact red_lift_open hSC (Nat.le_of_lt hlt) heD
            (fvarsLtDeep_of_fvarBoundDeepLeFO hrz) (ih.whnf _ e r0 h0)
        · rw [if_neg hrz] at h; exact nomatch h
    · rw [if_neg hreb] at h
      cases hwc : whnfCoreFastP prim fuel final limit d false e with
      | error _ => simp only [hwc] at h; exact nomatch h
      | ok e₁ =>
        simp only [hwc] at h
        cases hnat : (if isNativeRedCandidate e₁ then
            reduceNatFastP prim fuel final limit d e₁
          else .ok none) with
        | error _ => simp only [hnat] at h; exact nomatch h
        | ok res =>
          simp only [hnat] at h
          cases res with
          | some e₂ =>
            dsimp only at h
            have hred12 : Red X d e₁ e₂ := by
              by_cases hcand : isNativeRedCandidate e₁ = true
              · rw [if_pos hcand] at hnat
                exact ih.reduceNat d e₁ e₂ hnat
              · rw [if_neg hcand] at hnat; exact nomatch hnat
            by_cases hlit : exprIsLitFO e₂ = true
            · rw [if_pos hlit] at h
              obtain rfl := SilentM.ok.inj h
              exact .trans (ih.whnfCore d false e e₁ hwc) hred12
            · rw [if_neg hlit] at h
              exact .trans (ih.whnfCore d false e e₁ hwc)
                (.trans hred12 (ih.whnf d e₂ out h))
          | none =>
            rw [unfoldDefinitionIdx_eq hag] at h
            cases hud : unfoldDefinition env e₁ with
            | none => simp only [hud] at h; obtain rfl := SilentM.ok.inj h; exact ih.whnfCore d false e e₁ hwc
            | some e₂ =>
              simp only [hud] at h
              exact .trans (ih.whnfCore d false e e₁ hwc)
                (.trans (.delta (hext.unfoldDefinition_mono hud)) (ih.whnf d e₂ out h))

private theorem step_inferIO_ext (hag : EnvAgree final limit env)
    (hext : EnvExtAssumed env X) (hSC : StoreClosed X)
    (ih : CoreFastSoundExt prim final limit env X fuel) :
    ∀ d e t, inferIOFastP prim (fuel + 1) final limit d e = .ok t → Infer X .io d e t := by
  intro d e t h
  unfold inferIOFastP at h
  simp only [natBeq_eq_beq, hasFvarFO_eq, bvarBoundFO_eq, fvarBoundFO_eq,
    exprMetaFO_bvarBound, exprMetaFO_fvarBound, clampDepthWithFO_fvarRange,
    exprInstLevelParamsFO_eq, pwEqFO_eq, keyEqFO_eq, instantiate1FO_eq, abstract1FO_eq,
    collectAppSpineRev_fn, collectAppSpineRev_argsRev,
    listRevFast_eq, List.reverse_reverse, List.length_reverse] at h
  have hrebStep {e₀ : Expr md} {kCont : SilentM md (Expr md)}
      (hk : (if Nat.blt (clampDepthFO d e₀) d then
        match inferIOFastP prim fuel final limit (clampDepthFO d e₀) e₀ with
        | .ok r => if fvarBoundDeepLeFO (clampDepthFO d e₀) r then .ok r else .error ()
        | .error _ => .error ()
      else kCont) = .ok t)
      (hfall : kCont = .ok t → Infer X .io d e₀ t) : Infer X .io d e₀ t := by
    by_cases hreb : Nat.blt (clampDepthFO d e₀) d = true
    · rw [if_pos hreb] at hk
      obtain ⟨hlt, heD⟩ := clampDepthFO_lt hreb
      cases h0 : inferIOFastP prim fuel final limit (clampDepthFO d e₀) e₀ with
      | error _ => simp only [h0] at hk; exact nomatch hk
      | ok r0 =>
        simp only [h0] at hk
        by_cases hrz : fvarBoundDeepLeFO (clampDepthFO d e₀) r0 = true
        · rw [if_pos hrz] at hk
          obtain rfl := SilentM.ok.inj hk
          exact infer_lift_open hSC (Nat.le_of_lt hlt) heD
            (fvarsLtDeep_of_fvarBoundDeepLeFO hrz) (ih.inferIO _ e₀ r0 h0)
        · rw [if_neg hrz] at hk; exact nomatch hk
    · rw [if_neg hreb] at hk
      exact hfall hk
  cases e with
  | sort u => dsimp only at h; obtain rfl := SilentM.ok.inj h; exact .sort
  | fvar idx ty =>
    dsimp only at h
    by_cases hlt : idx < d
    · rw [if_pos hlt] at h; obtain rfl := SilentM.ok.inj h; exact .fvar hlt
    · rw [if_neg hlt] at h; exact nomatch h
  | const n us =>
    dsimp only at h
    rw [hag n] at h
    cases hf : env.find? n with
    | none => simp only [hf] at h; exact nomatch h
    | some ci =>
      simp only [hf] at h
      by_cases htw : ci.isTowerEntry = true
      · rw [if_pos htw] at h; exact nomatch h
      rw [if_neg htw] at h
      have htwF : ci.isTowerEntry = false := by
        cases h1 : ci.isTowerEntry with
        | false => rfl
        | true => exact absurd h1 htw
      by_cases hlen : (us.length == ci.toConstantVal.levelParams.length) = true
      · rw [if_pos hlen] at h; obtain rfl := SilentM.ok.inj h
        obtain ⟨ciX, hfx, htwX, hcvX⟩ := hext.find_any hf
        rw [← hcvX]
        exact .const hfx (htwX.trans htwF) (by rw [hcvX]; exact eq_of_beq hlen)
      · rw [if_neg hlen] at h; exact nomatch h
  | lit l =>
    cases l with
    | natVal n =>
      dsimp only at h
      rw [natLitSupportedIdx_eq hag] at h
      by_cases hs : natLitSupported env = true
      · rw [if_pos hs] at h; obtain rfl := SilentM.ok.inj h
        exact .natLit (hext.natLitSupported_mono hs)
      · rw [if_neg hs] at h; exact nomatch h
    | strVal s =>
      dsimp only at h
      rw [strLitSupportedIdx_eq hag] at h
      by_cases hs : strLitSupported env = true
      · rw [if_pos hs] at h; obtain rfl := SilentM.ok.inj h
        exact .strLit (hext.strLitSupported_mono hs)
      · rw [if_neg hs] at h; exact nomatch h
  | forallE ty body mb =>
    dsimp only at h
    refine hrebStep (e₀ := .forallE ty body mb) h fun h => ?_
    cases hty : inferIOFastP prim fuel final limit d ty with
    | error _ => simp only [hty] at h; exact nomatch h
    | ok sty =>
      simp only [hty] at h
      cases hwty : whnfFastP prim fuel final limit d sty with
      | error _ => simp only [hwty] at h; exact nomatch h
      | ok wty =>
        simp only [hwty] at h
        cases hsu : exprAsSort? wty with
        | none => simp only [hsu] at h; exact nomatch h
        | some u =>
          simp only [hsu] at h
          have hw := exprAsSort?_eq_some hsu; subst hw
          cases hb : inferIOForallTeleFastP prim fuel final limit (d + 1) body [.fvar d ty] with
          | error _ => simp only [hb] at h; exact nomatch h
          | ok v =>
            simp only [hb] at h
            by_cases hpw : (Level.zeronessOf v == mb.pw) = true
            · rw [if_pos hpw] at h; obtain rfl := SilentM.ok.inj h
              obtain ⟨sb, hsb, hred⟩ := ih.inferIOForallTele (d + 1) body [.fvar d ty] v rfl hb
              rw [Expr.instantiateList_cons, Expr.instantiateList_nil] at hsb
              exact .forallE (ih.inferIO d ty sty hty) (ih.whnf d sty (.sort u) hwty)
                hsb hred (eq_of_beq hpw)
            · rw [if_neg hpw] at h; exact nomatch h
  | lam ty body mb =>
    dsimp only at h
    refine hrebStep (e₀ := .lam ty body mb) h fun h => ?_
    by_cases htele : ((Expr.lam ty body mb).bvarBound == 0 &&
        Nat.ble (fvarBoundDeep (.lam ty body mb)) d) = true
    · rw [if_pos htele] at h
      obtain ⟨hbbB, hfvB⟩ := Bool.and_eq_true _ _ |>.mp htele
      have hbb : (Expr.lam ty body mb).bvarBound ≤ 0 := Nat.le_of_eq (eq_of_beq hbbB)
      have hfv : (Expr.lam ty body mb).fvarRange ≤ d :=
        Nat.le_trans (fvarRange_le_fvarBoundDeep _) (Nat.le_of_ble_eq_true hfvB)
      obtain ⟨rawTy, hinf, ht⟩ := ih.inferIOLamTele d 0 (.lam ty body mb) [] t rfl trivial hfv hbb h
      rw [Expr.instantiateList_nil] at hinf
      rw [abstractRange_zero] at ht
      subst ht
      exact hinf
    · rw [if_neg htele] at h
      cases hb : inferIOFastP prim fuel final limit (d + 1) (body.instantiate1 (.fvar d ty) 0) with
      | error _ => simp only [hb] at h; exact nomatch h
      | ok bt =>
        simp only [hb] at h
        cases hlpw : body.lamPw with
        | some pwI =>
          simp only [hlpw] at h
          by_cases hpw : (mb.pw == pwI) = true
          · rw [if_pos hpw] at h; obtain rfl := SilentM.ok.inj h
            exact .lam (s := .bvar 0) (u := .zero) (btt := .bvar 0) (v := .zero)
              (fun h' => nomatch h') (fun h' => nomatch h')
              (ih.inferIO (d + 1) _ bt hb)
              (fun pw' h' => by simp only [hlpw] at h'; obtain rfl := Option.some.inj h'; exact eq_of_beq hpw)
              (fun h' => by simp only [hlpw] at h'; exact nomatch h')
              (fun h' => by simp only [hlpw] at h'; exact nomatch h')
              (fun h' => by simp only [hlpw] at h'; exact nomatch h')
          · rw [if_neg hpw] at h; exact nomatch h
        | none =>
          simp only [hlpw] at h
          rw [typeSortPWIdx_eq hag] at h
          cases hts : typeSortPW env.find? bt with
          | some pw =>
            simp only [hts] at h
            by_cases hpw : (pw == mb.pw) = true
            · rw [if_pos hpw] at h; obtain rfl := SilentM.ok.inj h
              have hpwEq : pw = mb.pw := eq_of_beq hpw
              subst hpwEq
              exact .lamPW (s := .bvar 0) (u := .zero)
                (fun h' => nomatch h') (fun h' => nomatch h')
                (ih.inferIO (d + 1) _ bt hb) hlpw (hext.typeSortPW_mono bt hts)
            · rw [if_neg hpw] at h; exact nomatch h
          | none =>
            simp only [hts] at h
            cases hbtt : inferIOFastP prim fuel final limit (d + 1) bt with
            | error _ => simp only [hbtt] at h; exact nomatch h
            | ok btt =>
              simp only [hbtt] at h
              cases hwb : whnfFastP prim fuel final limit (d + 1) btt with
              | error _ => simp only [hwb] at h; exact nomatch h
              | ok wb =>
                simp only [hwb] at h
                cases hsv : exprAsSort? wb with
                | none => simp only [hsv] at h; exact nomatch h
                | some vb =>
                  simp only [hsv] at h
                  have hwbS := exprAsSort?_eq_some hsv; subst hwbS
                  by_cases hpw : (Level.zeronessOf vb == mb.pw) = true
                  · rw [if_pos hpw] at h; obtain rfl := SilentM.ok.inj h
                    exact .lam (s := .bvar 0) (u := .zero)
                      (fun h' => nomatch h') (fun h' => nomatch h')
                      (ih.inferIO (d + 1) _ bt hb)
                      (fun _ h' => by simp only [hlpw] at h'; exact nomatch h')
                      (fun _ => ih.inferIO (d + 1) bt btt hbtt)
                      (fun _ => ih.whnf (d + 1) btt (.sort vb) hwb)
                      (fun _ => eq_of_beq hpw)
                  · rw [if_neg hpw] at h; exact nomatch h
  | app f a =>
    dsimp only at h
    refine hrebStep (e₀ := .app f a) h fun h => ?_
    cases hf : inferIOFastP prim fuel final limit d (Expr.app f a).getAppFn with
    | error _ => simp only [hf] at h; exact nomatch h
    | ok tf =>
      simp only [hf] at h
      have htf : Infer X .io d (Expr.app f a).getAppFn (tf.instantiateList [] 0) := by
        rw [Expr.instantiateList_nil]; exact ih.inferIO d _ tf hf
      have hres := ih.inferIOAppSpine d (Expr.app f a).getAppFn tf [] (Expr.app f a).getAppArgs t rfl htf h
      rwa [Expr.mkAppN_getApp'] at hres
  | proj sn i pe =>
    dsimp only at h
    refine hrebStep (e₀ := .proj sn i pe) h fun h => ?_
    cases hpe : inferIOFastP prim fuel final limit d pe with
    | error _ => simp only [hpe] at h; exact nomatch h
    | ok tpe =>
      simp only [hpe] at h
      cases hw : whnfFastP prim fuel final limit d tpe with
      | error _ => simp only [hw] at h; exact nomatch h
      | ok te =>
        simp only [hw] at h
        cases hhd : exprAsConst? te.getAppFn with
        | none => simp only [hhd] at h; exact nomatch h
        | some hd =>
          simp only [hhd] at h
          have hfn := exprAsConst?_eq_some hhd
          rw [hag.findProj?_eq] at h
          cases hfp : env.findProj? hd.name i with
          | none => simp only [hfp] at h; exact nomatch h
          | some entry =>
            simp only [hfp] at h
            by_cases hcond : (hd.name == sn && te.getAppArgs.length == entry.numParams &&
                hd.levels.length == entry.levelParams.length &&
                entry.fireOkPure hd.levels) = true
            · rw [if_pos hcond] at h
              have hres := projEntryTypeAtClosedRevFO?_eq_some (liftOptSilent_ok h)
              subst hres
              simp only [Bool.and_eq_true, beq_iff_eq] at hcond
              obtain ⟨⟨⟨hname, hlen⟩, husl⟩, hfire⟩ := hcond
              rw [hname] at hfn hfp
              obtain ⟨entry', hfp', hlps', hnP', _, _, hbody', _, _, hfireEq⟩ :=
                hext.findProj?_coh hfp
              have hinf := Infer.proj (ih.inferIO d pe tpe hpe) (ih.whnf d tpe te hw)
                hfn hfp' (by rw [hnP']; exact hlen) (by rw [hlps']; exact husl)
                ((hfireEq _).mp (fireOkPure_sem hfire))
              unfold ProjEntry.typeAt at hinf ⊢
              rw [hbody', hlps'] at hinf
              exact hinf
            · rw [if_neg hcond] at h; exact nomatch h
  | letE _ _ _ _ | bvar _ => exact nomatch h

private theorem step_defeqStuck_ext (hag : EnvAgree final limit env)
    (hext : EnvExtAssumed env X) (ih : CoreFastSoundExt prim final limit env X fuel) :
    ∀ d a' b', defeqStuckFastP prim (fuel + 1) final limit d a' b' = .ok true → DefEq X d a' b' := by
  intro d a' b' h
  unfold defeqStuckFastP at h
  simp only [pwEqFO_eq, strLitToConstructorFO_eq] at h
  have hspec := classifyStuckFO_spec X d a' b'
  cases hact : classifyStuckFO a' b' with
  | okTrue => rw [hact] at hspec; exact hspec
  | okFalse => simp only [hact] at h; exact nomatch h
  | eqLevel u v =>
    simp only [hact] at h hspec
    exact hspec (Level.isEquivPure_sound (liftOptSilent_ok h))
  | eqConst us us' =>
    simp only [hact] at h hspec
    cases hl : liftOptSilent (md := md) (Level.isEquivListPure fuel us us') with
    | error _ => simp only [hl] at h; exact nomatch h
    | ok bl =>
      simp only [hl] at h
      cases bl with
      | true => exact hspec (Level.isEquivListPure_sound (liftOptSilent_ok hl))
      | false => exact ih.stuckIrrel d a' b' h
  | defeqPair x y =>
    simp only [hact] at h hspec
    exact hspec (ih.defeq d true x y h)
  | strLitL st =>
    simp only [hact] at h hspec
    unfold strLitDefEqStepLIdx at h
    rw [strLitSupportedIdx_eq hag] at h
    by_cases hs : strLitSupported env = true
    · rw [if_pos hs] at h
      simp only [strLitToConstructorFO_eq] at h
      have hsX := hext.strLitSupported_mono hs
      cases hud : unfoldDefinitionIdx final limit (strLitToConstructor st) with
      | some eStr' =>
        simp only [hud] at h
        rw [unfoldDefinitionIdx_eq hag] at hud
        exact hspec hsX (.deltaL (hext.unfoldDefinition_mono hud) (ih.defeq d true eStr' b' h))
      | none =>
        simp only [hud] at h
        cases hm : matchStringOfListFO b' with
        | some x =>
          simp only [hm] at h
          have hde : DefEq X d (strLitToConstructor st) b' := by
            rw [matchStringOfListFO_eq_some hm, ← strLitToConstructorFO_eq, strLitToConstructorFO]
            exact .app .refl (ih.defeq d true _ x h)
          exact hspec hsX hde
        | none =>
          simp only [hm] at h
          exact ih.stuckIrrel d a' b' h
    · rw [if_neg hs] at h
      dsimp only at h
      exact ih.stuckIrrel d a' b' h
  | strLitR st =>
    simp only [hact] at h hspec
    unfold strLitDefEqStepRIdx at h
    rw [strLitSupportedIdx_eq hag] at h
    by_cases hs : strLitSupported env = true
    · rw [if_pos hs] at h
      simp only [strLitToConstructorFO_eq] at h
      have hsX := hext.strLitSupported_mono hs
      cases hud : unfoldDefinitionIdx final limit (strLitToConstructor st) with
      | some eStr' =>
        simp only [hud] at h
        rw [unfoldDefinitionIdx_eq hag] at hud
        exact hspec hsX (.deltaR (hext.unfoldDefinition_mono hud) (ih.defeq d true a' eStr' h))
      | none =>
        simp only [hud] at h
        cases hm : matchStringOfListFO a' with
        | some x =>
          simp only [hm] at h
          have hde : DefEq X d a' (strLitToConstructor st) := by
            rw [matchStringOfListFO_eq_some hm, ← strLitToConstructorFO_eq, strLitToConstructorFO]
            exact .app .refl (ih.defeq d true x _ h)
          exact hspec hsX hde
        | none =>
          simp only [hm] at h
          exact ih.stuckIrrel d a' b' h
    · rw [if_neg hs] at h
      dsimp only at h
      exact ih.stuckIrrel d a' b' h
  | binders isForall ty₁ body₁ m₁ ty₂ body₂ m₂ =>
    simp only [hact] at h hspec
    cases h1 : defeqFastP prim fuel final limit d true ty₁ ty₂ with
    | error _ => simp only [h1] at h; exact nomatch h
    | ok b1 =>
      simp only [h1] at h
      cases b1 with
      | false => exact nomatch h
      | true =>
        cases h2 : defeqTeleFastP prim fuel final limit (d + 1) isForall body₁ body₂ [.fvar d ty₂] with
        | error _ => simp only [h2] at h; exact nomatch h
        | ok b2 =>
          simp only [h2] at h
          cases b2 with
          | false => exact nomatch h
          | true =>
            by_cases hpw : (m₁.pw == m₂.pw) = true
            · have hde2 := ih.defeqTele (d + 1) isForall body₁ body₂ [.fvar d ty₂] rfl h2
              rw [Expr.instantiateList_cons, Expr.instantiateList_nil,
                Expr.instantiateList_cons, Expr.instantiateList_nil] at hde2
              exact hspec (ih.defeq d true ty₁ ty₂ h1) hde2 (eq_of_beq hpw)
            · rw [if_neg hpw] at h; exact nomatch h
  | appApp fn₁ fn₂ as₁ as₂ =>
    simp only [hact] at h hspec
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hspec
    cases hfn : defeqFastP prim fuel final limit d true a'.getAppFn b'.getAppFn with
    | error _ => simp only [hfn] at h; exact nomatch h
    | ok bfn =>
      simp only [hfn] at h
      cases bfn with
      | false => exact ih.stuckIrrel d a' b' h
      | true =>
        cases hargs : defEqListFastP prim fuel final limit d a'.getAppArgs.reverse b'.getAppArgs.reverse with
        | error _ => simp only [hargs] at h; exact nomatch h
        | ok bargs =>
          simp only [hargs] at h
          cases bargs with
          | true => exact .spine (ih.defeq d true _ _ hfn) (defEqList_of_reverse (ih.defEqList d _ _ hargs))
          | false => exact ih.stuckIrrel d a' b' h
  | projSub e₁ e₂ =>
    simp only [hact] at h hspec
    cases he1 : defeqFastP prim fuel final limit d true e₁ e₂ with
    | error _ => simp only [he1] at h; exact nomatch h
    | ok be1 =>
      simp only [he1] at h
      cases be1 with
      | true => exact hspec (ih.defeq d true e₁ e₂ he1)
      | false => exact ih.stuckIrrel d a' b' h
  | etaL ty₁ body₁ m₁ =>
    simp only [hact] at h hspec
    cases he : etaCertFastP prim fuel final limit d ty₁ body₁ m₁ b' with
    | error _ => simp only [he] at h; exact nomatch h
    | ok be =>
      simp only [he] at h
      cases be with
      | true => rw [hspec]; exact ih.etaCert d ty₁ body₁ m₁ b' he
      | false => exact ih.stuckIrrel d a' b' h
  | etaR ty₂ body₂ m₂ =>
    simp only [hact] at h hspec
    cases he : etaCertFastP prim fuel final limit d ty₂ body₂ m₂ a' with
    | error _ => simp only [he] at h; exact nomatch h
    | ok be =>
      simp only [he] at h
      cases be with
      | true => rw [hspec]; exact .symm (ih.etaCert d ty₂ body₂ m₂ a' he)
      | false => exact ih.stuckIrrel d a' b' h
  | irrel =>
    simp only [hact] at h
    exact ih.stuckIrrel d a' b' h

private theorem step_defeqCore_ext (hag : EnvAgree final limit env)
    (hext : EnvExtAssumed env X) (hSC : StoreClosed X)
    (ih : CoreFastSoundExt prim final limit env X fuel) :
    ∀ d pi a' b', defeqCoreFastP prim (fuel + 1) final limit d pi a' b' = .ok true → DefEq X d a' b' := by
  intro d pi a' b' h
  unfold defeqCoreFastP at h
  simp only [exprEqFO_eq, natBeq_eq_beq, hasFvarFO_eq, fvarBoundFO_eq, exprQuickPairFO_eq,
    reducibilityHintLtFO_eq] at h
  by_cases heq' : (a' == b') = true
  · obtain rfl := eq_of_beq heq'; exact .refl
  rw [if_neg heq'] at h
  by_cases hreb : Nat.blt (clampDepthPairFO d a' b') d = true
  · rw [if_pos hreb] at h
    obtain ⟨hlt, haD, hbD⟩ := clampDepthPairFO_lt hreb
    exact defeq_lift_open hSC (Nat.le_of_lt hlt) haD hbD (ih.defeqCore _ pi a' b' h)
  rw [if_neg hreb] at h
  by_cases hfp : (pi && !a'.quickPair b' &&
      proofFastIsYesFO (proofFastPairIdx final limit a' b')) = true
  · have hy : proofFastIsYesFO (proofFastPairIdx final limit a' b') = true :=
      ((Bool.and_eq_true _ _).mp hfp).2
    cases hpf : proofFastPairIdx final limit a' b' with
    | yes =>
      obtain ⟨ha, hb⟩ := proofFastPairIdx_yes hag hpf
      exact .proofFast (hext.isProofFast_mono a' ha) (hext.isProofFast_mono b' hb)
    | no | slow => simp only [hpf, proofFastIsYesFO] at hy; exact nomatch hy
  rw [if_neg hfp] at h
  try dsimp only at h
  cases hpr : (if pi && !a'.quickPair b' then
      propIrrelFastP prim fuel final limit d a' b' else .ok false) with
  | error _ => simp only [hpr] at h; exact nomatch h
  | ok bpr =>
    simp only [hpr] at h
    cases bpr with
    | true =>
      by_cases hpc : (pi && !a'.quickPair b') = true
      · rw [if_pos hpc] at hpr; exact ih.propIrrel d a' b' hpr
      · rw [if_neg hpc] at hpr; exact nomatch hpr
    | false =>
      try dsimp only at h
      cases hrl : (if isNativeRedCandidate a' && (fvarBoundDeep a' == 0) then
          reduceNatFastP prim fuel final limit 0 a'
        else .ok none) with
      | error _ => simp only [hrl] at h; exact nomatch h
      | ok resL =>
        simp only [hrl] at h
        cases resL with
        | some a₂ =>
          dsimp only at h
          have hredD : Red X d a' a₂ := by
            by_cases hcl : (isNativeRedCandidate a' && (fvarBoundDeep a' == 0)) = true
            · rw [if_pos hcl] at hrl
              have ha'F : a'.hasFvar = false :=
                Expr.hasFvar_eq_false_iff.mpr ((fvarBoundDeep_eq_zero_iff a').mp (eq_of_beq ((Bool.and_eq_true _ _).mp hcl).2))
              exact red_lift_closed hSC ha'F (reduceNatFastP_closed ha'F hrl) (ih.reduceNat 0 a' a₂ hrl)
            · rw [if_neg hcl] at hrl; exact nomatch hrl
          by_cases hlit : exprIsLitFO a₂ = true
          · rw [if_pos hlit] at h
            exact .redL hredD (ih.defeqCore d true a₂ b' h)
          · rw [if_neg hlit] at h
            cases hwa : whnfCoreFastP prim fuel final limit d true a₂ with
            | error _ => simp only [hwa] at h; exact nomatch h
            | ok a₂' =>
              simp only [hwa] at h
              exact .redL (.trans hredD (ih.whnfCore d true a₂ a₂' hwa))
                (ih.defeqCore d true a₂' b' h)
        | none =>
          try dsimp only at h
          cases hrr : (if isNativeRedCandidate b' && (fvarBoundDeep b' == 0) then
              reduceNatFastP prim fuel final limit 0 b'
            else .ok none) with
          | error _ => simp only [hrr] at h; exact nomatch h
          | ok resR =>
            simp only [hrr] at h
            cases resR with
            | some b₂ =>
              dsimp only at h
              have hredD : Red X d b' b₂ := by
                by_cases hcl : (isNativeRedCandidate b' && (fvarBoundDeep b' == 0)) = true
                · rw [if_pos hcl] at hrr
                  have hb'F : b'.hasFvar = false :=
                    Expr.hasFvar_eq_false_iff.mpr ((fvarBoundDeep_eq_zero_iff b').mp (eq_of_beq ((Bool.and_eq_true _ _).mp hcl).2))
                  exact red_lift_closed hSC hb'F (reduceNatFastP_closed hb'F hrr) (ih.reduceNat 0 b' b₂ hrr)
                · rw [if_neg hcl] at hrr; exact nomatch hrr
              by_cases hlit : exprIsLitFO b₂ = true
              · rw [if_pos hlit] at h
                exact .redR hredD (ih.defeqCore d true a' b₂ h)
              · rw [if_neg hlit] at h
                cases hwb : whnfCoreFastP prim fuel final limit d true b₂ with
                | error _ => simp only [hwb] at h; exact nomatch h
                | ok b₂' =>
                  simp only [hwb] at h
                  exact .redR (.trans hredD (ih.whnfCore d true b₂ b₂' hwb))
                    (ih.defeqCore d true a' b₂' h)
            | none =>
              try dsimp only at h
              have hAfterOff :
                  (match classifyLazyDeltaFO (unfoldInfoIdx final limit a')
                      (unfoldInfoIdx final limit b') with
                   | .unfoldLeft infoA =>
                     match whnfCoreFastP prim fuel final limit d true (applyUnfoldInfo infoA a') with
                     | .error _ => .error ()
                     | .ok a₂' => defeqCoreFastP prim fuel final limit d false a₂' b'
                   | .unfoldRight infoB =>
                     match whnfCoreFastP prim fuel final limit d true (applyUnfoldInfo infoB b') with
                     | .error _ => .error ()
                     | .ok b₂' => defeqCoreFastP prim fuel final limit d false a' b₂'
                   | .sameRegular infoA infoB =>
                     let sameHeadStep : SilentM md Bool :=
                       match sameHeadMatchFO a' b' with
                       | .constEq us us' as bs =>
                         match Level.isEquivListPure fuel us us' with
                         | some blv =>
                           match blv with
                           | true => defEqListFastP prim fuel final limit d as bs
                           | false => .ok false
                         | none => .ok false
                       | .fvarEq _ _ => .ok false
                       | .none => .ok false
                     match sameHeadStep with
                     | .error _ => .error ()
                     | .ok bsh =>
                       match bsh with
                       | true => .ok true
                       | false =>
                         defeqFastP prim fuel final limit d false
                           (applyUnfoldInfo infoA a') (applyUnfoldInfo infoB b')
                   | .unfoldBoth infoA infoB =>
                     defeqFastP prim fuel final limit d false
                       (applyUnfoldInfo infoA a') (applyUnfoldInfo infoB b')
                   | .onlyLeft infoA =>
                     let projStep : SilentM md (Option (Expr md)) :=
                       if headIsProjFO b' then
                         tryUnfoldProjAppFastP prim fuel final limit d b'
                       else .ok none
                     match projStep with
                     | .error _ => .error ()
                     | .ok optB =>
                       match optB with
                       | some b₂ => defeqCoreFastP prim fuel final limit d false a' b₂
                       | none =>
                         match whnfCoreFastP prim fuel final limit d true (applyUnfoldInfo infoA a') with
                         | .error _ => .error ()
                         | .ok a₂' => defeqCoreFastP prim fuel final limit d false a₂' b'
                   | .onlyRight infoB =>
                     let projStep : SilentM md (Option (Expr md)) :=
                       if headIsProjFO a' then
                         tryUnfoldProjAppFastP prim fuel final limit d a'
                       else .ok none
                     match projStep with
                     | .error _ => .error ()
                     | .ok optA =>
                       match optA with
                       | some a₂ => defeqCoreFastP prim fuel final limit d false a₂ b'
                       | none =>
                         match whnfCoreFastP prim fuel final limit d true (applyUnfoldInfo infoB b') with
                         | .error _ => .error ()
                         | .ok b₂' => defeqCoreFastP prim fuel final limit d false a' b₂'
                   | .neither =>
                     let projPairStep : SilentM md Bool :=
                       match exprAsProj? a' with
                       | some pa =>
                         match exprAsProj? b' with
                         | some pb =>
                           if keyEqFO pa.structName pb.structName && (pa.idx == pb.idx) then
                             lazyDeltaProjFastP prim fuel final limit d pa.structName pa.idx
                               pa.sub pb.sub
                           else .ok false
                         | none => .ok false
                       | none => .ok false
                     match projPairStep with
                     | .error _ => .error ()
                     | .ok bpp =>
                       match bpp with
                       | true => .ok true
                       | false =>
                         if !headIsProjFO a' && !headIsProjFO b' then
                           defeqStuckFastP prim fuel final limit d a' b'
                         else
                           let fullA : SilentM md (Expr md) :=
                             if headIsProjFO a' then
                               whnfCoreFastP prim fuel final limit d false a'
                             else .ok a'
                           match fullA with
                           | .error _ => .error ()
                           | .ok a₂ =>
                             let fullB : SilentM md (Expr md) :=
                               if headIsProjFO b' then
                                 whnfCoreFastP prim fuel final limit d false b'
                               else .ok b'
                             match fullB with
                             | .error _ => .error ()
                             | .ok b₂ =>
                               if (a₂ == a') && (b₂ == b') then
                                 defeqStuckFastP prim fuel final limit d a' b'
                               else
                                 defeqFastP prim fuel final limit d true a₂ b₂ : SilentM md Bool) = .ok true →
                  DefEq X d a' b' := by
                intro h
                have hspec := classifyLazyDeltaFO_spec (unfoldInfoIdx final limit a')
                  (unfoldInfoIdx final limit b')
                cases hcld : classifyLazyDeltaFO (unfoldInfoIdx final limit a')
                    (unfoldInfoIdx final limit b') with
                | unfoldLeft infoA =>
                  rw [hcld] at h hspec; dsimp only at h hspec
                  have hda := hext.unfoldDefinition_mono (unfoldInfoIdx_unfold_eq hag hspec)
                  cases hwa : whnfCoreFastP prim fuel final limit d true (applyUnfoldInfo infoA a') with
                  | error _ => simp only [hwa] at h; exact nomatch h
                  | ok a₂' =>
                    simp only [hwa] at h
                    exact .redL (.trans (.delta hda) (ih.whnfCore d true _ a₂' hwa))
                      (ih.defeqCore d false a₂' b' h)
                | unfoldRight infoB =>
                  rw [hcld] at h hspec; dsimp only at h hspec
                  have hdb := hext.unfoldDefinition_mono (unfoldInfoIdx_unfold_eq hag hspec)
                  cases hwb : whnfCoreFastP prim fuel final limit d true (applyUnfoldInfo infoB b') with
                  | error _ => simp only [hwb] at h; exact nomatch h
                  | ok b₂' =>
                    simp only [hwb] at h
                    exact .redR (.trans (.delta hdb) (ih.whnfCore d true _ b₂' hwb))
                      (ih.defeqCore d false a' b₂' h)
                | sameRegular infoA infoB =>
                  rw [hcld] at h hspec; dsimp only at h hspec
                  have hda := hext.unfoldDefinition_mono (unfoldInfoIdx_unfold_eq hag hspec.1)
                  have hdb := hext.unfoldDefinition_mono (unfoldInfoIdx_unfold_eq hag hspec.2)
                  cases hsm : sameHeadMatchFO a' b' with
                  | none =>
                    simp only [hsm] at h
                    exact .deltaBoth hda hdb (ih.defeq d false _ _ h)
                  | fvarEq _ _ =>
                    simp only [hsm] at h
                    exact .deltaBoth hda hdb (ih.defeq d false _ _ h)
                  | constEq us us' as bs =>
                    simp only [hsm] at h
                    obtain ⟨n, haf, hbf, rfl, rfl⟩ := sameHeadMatchFO_const hsm
                    cases hlv : Level.isEquivListPure fuel us us' with
                    | none =>
                      simp only [hlv] at h
                      exact .deltaBoth hda hdb (ih.defeq d false _ _ h)
                    | some blv =>
                      simp only [hlv] at h
                      cases blv with
                      | false =>
                        try dsimp only at h
                        exact .deltaBoth hda hdb (ih.defeq d false _ _ h)
                      | true =>
                        try dsimp only at h
                        cases hdl : defEqListFastP prim fuel final limit d a'.getAppArgs.reverse b'.getAppArgs.reverse with
                        | error _ => simp only [hdl] at h; exact nomatch h
                        | ok bsh =>
                          simp only [hdl] at h
                          cases bsh with
                          | true =>
                            exact .constSpine haf hbf (Level.isEquivListPure_sound hlv)
                              (defEqList_of_reverse (ih.defEqList d _ _ hdl))
                          | false =>
                            try dsimp only at h
                            exact .deltaBoth hda hdb (ih.defeq d false _ _ h)
                | unfoldBoth infoA infoB =>
                  rw [hcld] at h hspec; dsimp only at h hspec
                  have hda := hext.unfoldDefinition_mono (unfoldInfoIdx_unfold_eq hag hspec.1)
                  have hdb := hext.unfoldDefinition_mono (unfoldInfoIdx_unfold_eq hag hspec.2)
                  exact .deltaBoth hda hdb (ih.defeq d false _ _ h)
                | onlyLeft infoA =>
                  rw [hcld] at h hspec; dsimp only at h hspec
                  have hda := hext.unfoldDefinition_mono (unfoldInfoIdx_unfold_eq hag hspec)
                  cases hps : (if headIsProjFO b' then
                      tryUnfoldProjAppFastP prim fuel final limit d b' else .ok none) with
                  | error _ => simp only [hps] at h; exact nomatch h
                  | ok optB =>
                    simp only [hps] at h
                    cases optB with
                    | some b₂ =>
                      have hredB : Red X d b' b₂ := by
                        by_cases hp : headIsProjFO b' = true
                        · rw [if_pos hp] at hps; exact ih.tryUnfoldProjApp d b' b₂ hps
                        · rw [if_neg hp] at hps; exact nomatch hps
                      exact .redR hredB (ih.defeqCore d false a' b₂ h)
                    | none =>
                      cases hwa : whnfCoreFastP prim fuel final limit d true (applyUnfoldInfo infoA a') with
                      | error _ => simp only [hwa] at h; exact nomatch h
                      | ok a₂' =>
                        simp only [hwa] at h
                        exact .redL (.trans (.delta hda) (ih.whnfCore d true _ a₂' hwa))
                          (ih.defeqCore d false a₂' b' h)
                | onlyRight infoB =>
                  rw [hcld] at h hspec; dsimp only at h hspec
                  have hdb := hext.unfoldDefinition_mono (unfoldInfoIdx_unfold_eq hag hspec)
                  cases hps : (if headIsProjFO a' then
                      tryUnfoldProjAppFastP prim fuel final limit d a' else .ok none) with
                  | error _ => simp only [hps] at h; exact nomatch h
                  | ok optA =>
                    simp only [hps] at h
                    cases optA with
                    | some a₂ =>
                      have hredA : Red X d a' a₂ := by
                        by_cases hp : headIsProjFO a' = true
                        · rw [if_pos hp] at hps; exact ih.tryUnfoldProjApp d a' a₂ hps
                        · rw [if_neg hp] at hps; exact nomatch hps
                      exact .redL hredA (ih.defeqCore d false a₂ b' h)
                    | none =>
                      cases hwb : whnfCoreFastP prim fuel final limit d true (applyUnfoldInfo infoB b') with
                      | error _ => simp only [hwb] at h; exact nomatch h
                      | ok b₂' =>
                        simp only [hwb] at h
                        exact .redR (.trans (.delta hdb) (ih.whnfCore d true _ b₂' hwb))
                          (ih.defeqCore d false a' b₂' h)
                | neither =>
                  rw [hcld] at h; dsimp only at h
                  have hAfterProjPair :
                      (if !headIsProjFO a' && !headIsProjFO b' then
                         defeqStuckFastP prim fuel final limit d a' b'
                       else
                         let fullA : SilentM md (Expr md) :=
                           if headIsProjFO a' then whnfCoreFastP prim fuel final limit d false a'
                           else .ok a'
                         match fullA with
                         | .error _ => .error ()
                         | .ok a₂ =>
                           let fullB : SilentM md (Expr md) :=
                             if headIsProjFO b' then whnfCoreFastP prim fuel final limit d false b'
                             else .ok b'
                           match fullB with
                           | .error _ => .error ()
                           | .ok b₂ =>
                             if (a₂ == a') && (b₂ == b') then
                               defeqStuckFastP prim fuel final limit d a' b'
                             else
                               defeqFastP prim fuel final limit d true a₂ b₂ : SilentM md Bool) = .ok true →
                      DefEq X d a' b' := by
                    intro h2
                    by_cases hnp : (!headIsProjFO a' && !headIsProjFO b') = true
                    · rw [if_pos hnp] at h2; exact ih.defeqStuck d a' b' h2
                    · rw [if_neg hnp] at h2; dsimp only at h2
                      cases hfa : (if headIsProjFO a' then
                          whnfCoreFastP prim fuel final limit d false a' else .ok a') with
                      | error _ => simp only [hfa] at h2; exact nomatch h2
                      | ok a₂ =>
                        simp only [hfa] at h2
                        have hredA : Red X d a' a₂ := by
                          by_cases hpa : headIsProjFO a' = true
                          · rw [if_pos hpa] at hfa; exact ih.whnfCore d false a' a₂ hfa
                          · rw [if_neg hpa] at hfa; obtain rfl := SilentM.ok.inj hfa; exact .refl
                        cases hfb : (if headIsProjFO b' then
                            whnfCoreFastP prim fuel final limit d false b' else .ok b') with
                        | error _ => simp only [hfb] at h2; exact nomatch h2
                        | ok b₂ =>
                          simp only [hfb] at h2
                          have hredB : Red X d b' b₂ := by
                            by_cases hpb : headIsProjFO b' = true
                            · rw [if_pos hpb] at hfb; exact ih.whnfCore d false b' b₂ hfb
                            · rw [if_neg hpb] at hfb; obtain rfl := SilentM.ok.inj hfb; exact .refl
                          by_cases hsame : ((a₂ == a') && (b₂ == b')) = true
                          · rw [if_pos hsame] at h2; exact ih.defeqStuck d a' b' h2
                          · rw [if_neg hsame] at h2
                            exact .redBoth hredA hredB (ih.defeq d true a₂ b₂ h2)
                  cases hpa : exprAsProj? a' with
                  | none => simp only [hpa] at h; exact hAfterProjPair h
                  | some pa =>
                    simp only [hpa] at h
                    cases hpb : exprAsProj? b' with
                    | none => simp only [hpb] at h; exact hAfterProjPair h
                    | some pb =>
                      simp only [hpb] at h
                      by_cases hsi : (keyEqFO pa.structName pb.structName && (pa.idx == pb.idx)) = true
                      · rw [if_pos hsi] at h
                        cases hldp : lazyDeltaProjFastP prim fuel final limit d pa.structName pa.idx
                            pa.sub pb.sub with
                        | error _ => simp only [hldp] at h; exact nomatch h
                        | ok bpp =>
                          simp only [hldp] at h
                          cases bpp with
                          | true =>
                            simp only [Bool.and_eq_true, keyEqFO_eq, beq_iff_eq] at hsi
                            have hae := exprAsProj?_eq_some hpa
                            have hbe := exprAsProj?_eq_some hpb
                            rw [hae, hbe, ← hsi.1, ← hsi.2]
                            exact ih.lazyDeltaProj d pa.structName pa.idx pa.sub pb.sub hldp
                          | false => exact hAfterProjPair h
                      · rw [if_neg hsi] at h; exact hAfterProjPair h
              cases hmp : matchNatOffsetPairFO a' b' with
              | none =>
                simp only [hmp] at h
                exact hAfterOff h
              | eq ba bb needsAdd =>
                simp only [hmp] at h
                by_cases hg : (natLitSupportedIdx final limit &&
                    (!needsAdd || (prim.natOps && natAddTyOkIdx final limit))) = true
                · rw [if_pos hg] at h
                  cases hoff : defeqFastP prim fuel final limit d true ba bb with
                  | error _ => simp only [hoff] at h; exact nomatch h
                  | ok boff =>
                    simp only [hoff] at h
                    cases boff with
                    | true =>
                      obtain ⟨hsup, htyB⟩ := (Bool.and_eq_true _ _).mp hg
                      rw [natLitSupportedIdx_eq hag] at hsup
                      obtain ⟨k, hoa, hob, hna⟩ := matchNatOffsetPairFO_eq hmp
                      have htyImp : Rules.natOffsetAdd a' = true ∨ Rules.natOffsetAdd b' = true →
                          Rules.natAddTyOk (X.find? natAddName) = true := by
                        intro hor
                        have hnt := hna hor
                        rw [hnt] at htyB
                        simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true,
                          natAddTyOkIdx_eq hag, natAddTyOkFO_eq] at htyB
                        exact hext.natAddTyOk_mono htyB.2
                      exact .natOffset (hext.natLitSupported_mono hsup) htyImp hoa hob
                        (ih.defeq d true ba bb hoff)
                    | false =>
                      try dsimp only at h
                      exact hAfterOff h
                · rw [if_neg hg] at h
                  try dsimp only at h
                  exact hAfterOff h
              | zeroL ba =>
                simp only [hmp] at h
                by_cases hg : (natLitSupportedIdx final limit && prim.natOps &&
                    natAddTyOkIdx final limit) = true
                · rw [if_pos hg] at h
                  cases hoff : defeqFastP prim fuel final limit d true ba b' with
                  | error _ => simp only [hoff] at h; exact nomatch h
                  | ok boff =>
                    simp only [hoff] at h
                    cases boff with
                    | true =>
                      obtain ⟨h12, hty⟩ := (Bool.and_eq_true _ _).mp hg
                      have hsup := ((Bool.and_eq_true _ _).mp h12).1
                      rw [natLitSupportedIdx_eq hag] at hsup
                      rw [natAddTyOkIdx_eq hag, natAddTyOkFO_eq] at hty
                      exact .redL (natOffsetViewFO_zero_red (hext.natLitSupported_mono hsup)
                        (hext.natAddTyOk_mono hty) a' ba
                        (matchNatOffsetPairFO_zeroL hmp)) (ih.defeq d true ba b' hoff)
                    | false =>
                      try dsimp only at h
                      exact hAfterOff h
                · rw [if_neg hg] at h
                  try dsimp only at h
                  exact hAfterOff h
              | zeroR bb =>
                simp only [hmp] at h
                by_cases hg : (natLitSupportedIdx final limit && prim.natOps &&
                    natAddTyOkIdx final limit) = true
                · rw [if_pos hg] at h
                  cases hoff : defeqFastP prim fuel final limit d true a' bb with
                  | error _ => simp only [hoff] at h; exact nomatch h
                  | ok boff =>
                    simp only [hoff] at h
                    cases boff with
                    | true =>
                      obtain ⟨h12, hty⟩ := (Bool.and_eq_true _ _).mp hg
                      have hsup := ((Bool.and_eq_true _ _).mp h12).1
                      rw [natLitSupportedIdx_eq hag] at hsup
                      rw [natAddTyOkIdx_eq hag, natAddTyOkFO_eq] at hty
                      exact .redR (natOffsetViewFO_zero_red (hext.natLitSupported_mono hsup)
                        (hext.natAddTyOk_mono hty) b' bb
                        (matchNatOffsetPairFO_zeroR hmp)) (ih.defeq d true a' bb hoff)
                    | false =>
                      try dsimp only at h
                      exact hAfterOff h
                · rw [if_neg hg] at h
                  try dsimp only at h
                  exact hAfterOff h

private theorem step_defeq_ext (hag : EnvAgree final limit env)
    (hext : EnvExtAssumed env X) (hSC : StoreClosed X)
    (ih : CoreFastSoundExt prim final limit env X fuel) :
    ∀ d pi a b, defeqFastP prim (fuel + 1) final limit d pi a b = .ok true → DefEq X d a b := by
  intro d pi a b h
  unfold defeqFastP at h
  simp only [exprEqFO_eq, natBeq_eq_beq, hasFvarFO_eq, exprQuickPairFO_eq] at h
  by_cases heq : (a == b) = true
  · obtain rfl := eq_of_beq heq; exact .refl
  rw [if_neg heq] at h
  by_cases hreb : Nat.blt (clampDepthPairFO d a b) d = true
  · rw [if_pos hreb] at h
    obtain ⟨hlt, haD, hbD⟩ := clampDepthPairFO_lt hreb
    exact defeq_lift_open hSC (Nat.le_of_lt hlt) haD hbD (ih.defeq _ pi a b h)
  rw [if_neg hreb] at h
  generalize hpiRes : (if pi && !a.quickPair b then proofFastPairIdx final limit a b else .slow) =
    piRes at h
  by_cases hy : proofFastIsYesFO piRes = true
  · cases hpr : piRes with
    | yes =>
      rw [hpr] at hpiRes
      by_cases hpg : (pi && !a.quickPair b) = true
      · rw [if_pos hpg] at hpiRes
        obtain ⟨ha, hb⟩ := proofFastPairIdx_yes hag hpiRes
        exact .proofFast (hext.isProofFast_mono a ha) (hext.isProofFast_mono b hb)
      · rw [if_neg hpg] at hpiRes; exact nomatch hpiRes
    | no | slow => simp only [hpr, proofFastIsYesFO] at hy; exact nomatch hy
  rw [if_neg hy] at h
  generalize hpi' : (if proofFastIsNoFO piRes then false else pi) = pi' at h
  cases hca : (if d == 0 then classifyCtorPairIdx final limit a b else .neither) with
  | diffCtor => simp only [hca] at h; exact nomatch h
  | sameCtor =>
    simp only [hca] at h
    exact ih.defeqCore d pi' a b h
  | rightCtor cB =>
    simp only [hca] at h
    have hd0 : d = 0 := by
      by_cases h0 : (d == 0) = true
      · exact eq_of_beq h0
      · rw [if_neg h0] at hca; exact nomatch hca
    subst hd0
    cases hw : whnfFastP prim fuel final limit 0 a with
    | error _ => simp only [hw] at h; exact nomatch h
    | ok w =>
      simp only [hw] at h
      by_cases hwb : (w == b) = true
      · have hwb' := eq_of_beq hwb
        rw [← hwb']
        exact .redL (ih.whnf 0 a w hw) .refl
      · rw [if_neg hwb] at h
        cases hcw : closedCtorHeadIdx final limit w with
        | none =>
          simp only [hcw] at h
          exact .redL (ih.whnf 0 a w hw) (ih.defeqCore 0 pi' w b h)
        | some cW =>
          simp only [hcw] at h
          by_cases hck : keyEqFO cW cB = true
          · rw [if_pos hck] at h
            exact .redL (ih.whnf 0 a w hw) (ih.defeqCore 0 pi' w b h)
          · rw [if_neg hck] at h; exact nomatch h
  | leftCtor cA =>
    simp only [hca] at h
    have hd0 : d = 0 := by
      by_cases h0 : (d == 0) = true
      · exact eq_of_beq h0
      · rw [if_neg h0] at hca; exact nomatch hca
    subst hd0
    cases hw : whnfFastP prim fuel final limit 0 b with
    | error _ => simp only [hw] at h; exact nomatch h
    | ok w =>
      simp only [hw] at h
      by_cases haw : (a == w) = true
      · have haw' := eq_of_beq haw
        rw [haw']
        exact .redR (ih.whnf 0 b w hw) .refl
      · rw [if_neg haw] at h
        cases hcw : closedCtorHeadIdx final limit w with
        | none =>
          simp only [hcw] at h
          exact .redR (ih.whnf 0 b w hw) (ih.defeqCore 0 pi' a w h)
        | some cW =>
          simp only [hcw] at h
          by_cases hck : keyEqFO cA cW = true
          · rw [if_pos hck] at h
            exact .redR (ih.whnf 0 b w hw) (ih.defeqCore 0 pi' a w h)
          · rw [if_neg hck] at h; exact nomatch h
  | neither =>
    simp only [hca] at h
    cases hwa : (if exprNeedsWhnfCoreFO a then whnfCoreFastP prim fuel final limit d true a else .ok a) with
    | error _ => simp only [hwa] at h; exact nomatch h
    | ok a' =>
      simp only [hwa] at h
      have hredA : Red X d a a' := by
        by_cases hn : exprNeedsWhnfCoreFO a = true
        · rw [if_pos hn] at hwa; exact ih.whnfCore d true a a' hwa
        · rw [if_neg hn] at hwa; obtain rfl := SilentM.ok.inj hwa; exact .refl
      cases hwb : (if exprNeedsWhnfCoreFO b then whnfCoreFastP prim fuel final limit d true b else .ok b) with
      | error _ => simp only [hwb] at h; exact nomatch h
      | ok b' =>
        simp only [hwb] at h
        have hredB : Red X d b b' := by
          by_cases hn : exprNeedsWhnfCoreFO b = true
          · rw [if_pos hn] at hwb; exact ih.whnfCore d true b b' hwb
          · rw [if_neg hn] at hwb; obtain rfl := SilentM.ok.inj hwb; exact .refl
        exact .redBoth hredA hredB (ih.defeqCore d pi' a' b' h)

private theorem step_whnfBetaSpine_ext (ih : CoreFastSoundExt prim final limit env X fuel) :
    ∀ d cheap e subsRev args out,
      allBVarClosedFO subsRev = true →
      whnfBetaSpineFastP prim (fuel + 1) final limit d cheap e subsRev args = .ok out →
      Red X d (Expr.mkAppN (e.instantiateList subsRev 0) args) out := by
  intro d cheap e subsRev args out hsubs h
  unfold whnfBetaSpineFastP at h
  cases args with
  | nil =>
    dsimp only [Expr.mkAppN] at h ⊢
    rw [instantiateListClosedFO_eq e subsRev hsubs 0] at h
    cases hlam : exprAsLam? (e.instantiateList subsRev 0) with
    | some _ => simp only [hlam] at h; obtain rfl := SilentM.ok.inj h; exact .refl
    | none => simp only [hlam] at h; exact ih.whnfCore d cheap _ out h
  | cons arg rest =>
    dsimp only at h
    cases hlam : exprAsLam? e with
    | none =>
      simp only [hlam] at h
      rw [instantiateListClosedFO_eq e subsRev hsubs 0] at h
      exact ih.whnfCore d cheap _ out h
    | some p =>
      simp only [hlam] at h
      have he := exprAsLam?_eq_some hlam; subst he
      by_cases hbb : Nat.beq (bvarBoundFO arg) 0 = true
      · rw [if_pos hbb] at h
        have hsubs' : allBVarClosedFO (arg :: subsRev) = true := by
          simp only [allBVarClosedFO, hbb, hsubs, Bool.and_self]
        by_cases hnev : p.bmeta.pw.isNever = true
        · rw [if_pos hnev] at h
          have hnext := ih.whnfBetaSpine d cheap p.body (arg :: subsRev) rest out hsubs' h
          rw [Expr.instantiateList_cons subsRev p.body arg 0] at hnext
          dsimp only [Expr.mkAppN]
          rw [Expr.instantiateList]
          exact .trans (red_mkAppN_fn (.betaGate hnev) rest) hnext
        · rw [if_neg hnev] at h
          cases hta : inferIOFastP prim fuel final limit d arg with
          | error _ => simp only [hta] at h; exact nomatch h
          | ok ta =>
            simp only [hta] at h
            rw [instantiateListClosedFO_eq p.ty subsRev hsubs 0] at h
            cases hde : defeqFastP prim fuel final limit d true ta (p.ty.instantiateList subsRev 0) with
            | error _ => simp only [hde] at h; exact nomatch h
            | ok okd =>
              simp only [hde] at h
              cases okd with
              | true =>
                have hnext := ih.whnfBetaSpine d cheap p.body (arg :: subsRev) rest out hsubs' h
                rw [Expr.instantiateList_cons subsRev p.body arg 0] at hnext
                dsimp only [Expr.mkAppN]
                rw [Expr.instantiateList]
                exact .trans (red_mkAppN_fn (.beta (ih.inferIO d arg ta hta)
                  (ih.defeq d true ta _ hde)) rest) hnext
              | false =>
                rw [instantiateListClosedFO_eq (.lam p.ty p.body p.bmeta) subsRev hsubs 0] at h
                obtain rfl := SilentM.ok.inj h
                exact .refl
      · rw [if_neg hbb] at h
        rw [instantiateListClosedFO_eq (.lam p.ty p.body p.bmeta) subsRev hsubs 0] at h
        obtain rfl := SilentM.ok.inj h
        exact .refl

private theorem step_inferIOAppSpine_ext (ih : CoreFastSoundExt prim final limit env X fuel) :
    ∀ d f tySpine subsRev args out,
      allBVarClosedFO subsRev = true →
      Infer X .io d f (tySpine.instantiateList subsRev 0) →
      inferIOAppSpineFastP prim (fuel + 1) final limit d tySpine subsRev args = .ok out →
      Infer X .io d (Expr.mkAppN f args) out := by
  intro d f tySpine subsRev args out hsubs hf h
  unfold inferIOAppSpineFastP at h
  cases args with
  | nil =>
    dsimp only [Expr.mkAppN] at h ⊢
    rw [instantiateListClosedFO_eq tySpine subsRev hsubs 0] at h
    obtain rfl := SilentM.ok.inj h
    exact hf
  | cons arg rest =>
    dsimp only [Expr.mkAppN] at h ⊢
    by_cases hbb : Nat.beq (bvarBoundFO arg) 0 = true
    · rw [if_pos hbb] at h
      have hsubs' : allBVarClosedFO (arg :: subsRev) = true := by
        simp only [allBVarClosedFO, hbb, hsubs, Bool.and_self]
      cases hp : exprAsForall? tySpine with
      | some p =>
        simp only [hp] at h
        have hty := exprAsForall?_eq_some hp; subst hty
        rw [Expr.instantiateList] at hf
        by_cases hnev : p.bmeta.pw.isNever = true
        · rw [if_pos hnev] at h
          have hfa : Infer X .io d (.app f arg)
              ((p.body.instantiateList subsRev 1).instantiate1 arg 0) :=
            .appSkip hf .refl hnev
          rw [← Expr.instantiateList_cons subsRev p.body arg 0] at hfa
          exact ih.inferIOAppSpine d (.app f arg) p.body (arg :: subsRev) rest out hsubs' hfa h
        · rw [if_neg hnev] at h
          cases hta : inferIOFastP prim fuel final limit d arg with
          | error _ => simp only [hta] at h; exact nomatch h
          | ok ta =>
            simp only [hta] at h
            rw [instantiateListClosedFO_eq p.ty subsRev hsubs 0] at h
            cases hde : defeqFastP prim fuel final limit d true ta (p.ty.instantiateList subsRev 0) with
            | error _ => simp only [hde] at h; exact nomatch h
            | ok okd =>
              simp only [hde] at h
              cases okd with
              | false => exact nomatch h
              | true =>
                have hfa : Infer X .io d (.app f arg)
                    ((p.body.instantiateList subsRev 1).instantiate1 arg 0) :=
                  .app hf .refl (ih.inferIO d arg ta hta) (ih.defeq d true ta _ hde)
                rw [← Expr.instantiateList_cons subsRev p.body arg 0] at hfa
                exact ih.inferIOAppSpine d (.app f arg) p.body (arg :: subsRev) rest out hsubs' hfa h
      | none =>
        simp only [hp] at h
        rw [instantiateListClosedFO_eq tySpine subsRev hsubs 0] at h
        cases hwf : whnfFastP prim fuel final limit d (tySpine.instantiateList subsRev 0) with
        | error _ => simp only [hwf] at h; exact nomatch h
        | ok wf =>
          simp only [hwf] at h
          cases hp2 : exprAsForall? wf with
          | none => simp only [hp2] at h; exact nomatch h
          | some p =>
            simp only [hp2] at h
            have hwfF := exprAsForall?_eq_some hp2; subst hwfF
            have hsubs1 : allBVarClosedFO [arg] = true := by
              simp only [allBVarClosedFO, hbb, Bool.and_true]
            by_cases hnev : p.bmeta.pw.isNever = true
            · rw [if_pos hnev] at h
              have hfa : Infer X .io d (.app f arg) (p.body.instantiate1 arg 0) :=
                .appSkip hf (ih.whnf d _ _ hwf) hnev
              have hfa' : Infer X .io d (.app f arg) (p.body.instantiateList [arg] 0) := by
                rwa [Expr.instantiateList_cons, Expr.instantiateList_nil]
              exact ih.inferIOAppSpine d (.app f arg) p.body [arg] rest out hsubs1 hfa' h
            · rw [if_neg hnev] at h
              cases hta : inferIOFastP prim fuel final limit d arg with
              | error _ => simp only [hta] at h; exact nomatch h
              | ok ta =>
                simp only [hta] at h
                cases hde : defeqFastP prim fuel final limit d true ta p.ty with
                | error _ => simp only [hde] at h; exact nomatch h
                | ok okd =>
                  simp only [hde] at h
                  cases okd with
                  | false => exact nomatch h
                  | true =>
                    have hfa : Infer X .io d (.app f arg) (p.body.instantiate1 arg 0) :=
                      .app hf (ih.whnf d _ _ hwf) (ih.inferIO d arg ta hta)
                        (ih.defeq d true ta p.ty hde)
                    have hfa' : Infer X .io d (.app f arg) (p.body.instantiateList [arg] 0) := by
                      rwa [Expr.instantiateList_cons, Expr.instantiateList_nil]
                    exact ih.inferIOAppSpine d (.app f arg) p.body [arg] rest out hsubs1 hfa' h
    · rw [if_neg hbb] at h; exact nomatch h

private theorem step_inferIOForallTele_ext (ih : CoreFastSoundExt prim final limit env X fuel) :
    ∀ d e fvsRev u,
      allBVarClosedFO fvsRev = true →
      inferIOForallTeleFastP prim (fuel + 1) final limit d e fvsRev = .ok u →
      ∃ sb, Infer X .io d (e.instantiateList fvsRev 0) sb ∧ Red X d sb (.sort u) := by
  intro d e fvsRev u hsubs h
  unfold inferIOForallTeleFastP at h
  simp only [pwEqFO_eq] at h
  cases hp : exprAsForall? e with
  | some p =>
    simp only [hp] at h
    have he := exprAsForall?_eq_some hp; subst he
    rw [instantiateListClosedFO_eq p.ty fvsRev hsubs 0] at h
    cases hty : inferIOFastP prim fuel final limit d (p.ty.instantiateList fvsRev 0) with
    | error _ => simp only [hty] at h; exact nomatch h
    | ok sty =>
      simp only [hty] at h
      cases hwty : whnfFastP prim fuel final limit d sty with
      | error _ => simp only [hwty] at h; exact nomatch h
      | ok wty =>
        simp only [hwty] at h
        cases hsu : exprAsSort? wty with
        | none => simp only [hsu] at h; exact nomatch h
        | some u₀ =>
          simp only [hsu] at h
          have hw := exprAsSort?_eq_some hsu; subst hw
          have hsubs' : allBVarClosedFO (.fvar d (p.ty.instantiateList fvsRev 0) :: fvsRev) = true := by
            simp only [allBVarClosedFO, bvarBoundFO, exprMetaFO, Nat.beq_refl, Bool.true_and, hsubs]
          cases hrec : inferIOForallTeleFastP prim fuel final limit (d + 1) p.body
              (.fvar d (p.ty.instantiateList fvsRev 0) :: fvsRev) with
          | error _ => simp only [hrec] at h; exact nomatch h
          | ok v =>
            simp only [hrec] at h
            by_cases hpw : (Level.zeronessOf v == p.bmeta.pw) = true
            · rw [if_pos hpw] at h; obtain rfl := SilentM.ok.inj h
              obtain ⟨sb, hsb, hred⟩ := ih.inferIOForallTele (d + 1) p.body _ v hsubs' hrec
              rw [Expr.instantiateList_cons fvsRev p.body _ 0] at hsb
              refine ⟨.sort (.imax u₀ v), ?_, .refl⟩
              rw [Expr.instantiateList]
              exact .forallE (ih.inferIO d _ sty hty) (ih.whnf d sty (.sort u₀) hwty)
                hsb hred (eq_of_beq hpw)
            · rw [if_neg hpw] at h; exact nomatch h
  | none =>
    simp only [hp] at h
    rw [instantiateListClosedFO_eq e fvsRev hsubs 0] at h
    cases hsb : inferIOFastP prim fuel final limit d (e.instantiateList fvsRev 0) with
    | error _ => simp only [hsb] at h; exact nomatch h
    | ok sb =>
      simp only [hsb] at h
      cases hwb : whnfFastP prim fuel final limit d sb with
      | error _ => simp only [hwb] at h; exact nomatch h
      | ok wb =>
        simp only [hwb] at h
        cases hsv : exprAsSort? wb with
        | none => simp only [hsv] at h; exact nomatch h
        | some v =>
          simp only [hsv] at h
          have hwbS := exprAsSort?_eq_some hsv; subst hwbS
          obtain rfl := SilentM.ok.inj h
          exact ⟨sb, ih.inferIO d _ sb hsb, ih.whnf d sb (.sort v) hwb⟩

private theorem step_inferIOLamTele_ext (hag : EnvAgree final limit env)
    (hext : EnvExtAssumed env X) (ih : CoreFastSoundExt prim final limit env X fuel) :
    ∀ baseDepth k e fvsRev res,
      fvsRev.length = k →
      IsFvarChain baseDepth fvsRev →
      e.fvarRange ≤ baseDepth →
      e.bvarBound ≤ k →
      inferIOLamTeleFastP prim (fuel + 1) final limit baseDepth k e fvsRev = .ok res →
      ∃ rawTy, Infer X .io (baseDepth + k) (e.instantiateList fvsRev 0) rawTy ∧
        res = rawTy.abstractRange baseDepth k 0 := by
  intro baseDepth k e fvsRev res hlen hchain hfv hbb h
  unfold inferIOLamTeleFastP at h
  simp only [pwEqFO_eq] at h
  cases hlam : exprAsLam? e with
  | none => simp only [hlam] at h; exact nomatch h
  | some p =>
    simp only [hlam] at h
    have he := exprAsLam?_eq_some hlam; subst he
    simp only [Expr.fvarRange, Expr.bvarBound, Nat.max_le] at hfv hbb
    rw [instantiateListClosedFO_eq p.ty fvsRev hchain.allBVarClosed 0] at h
    have hlen' : (Expr.fvar (baseDepth + k) (p.ty.instantiateList fvsRev 0) :: fvsRev).length = k + 1 := by
      simp [hlen]
    have hchain' : IsFvarChain baseDepth
        (Expr.fvar (baseDepth + k) (p.ty.instantiateList fvsRev 0) :: fvsRev) :=
      ⟨⟨_, by rw [hlen]⟩, hchain⟩
    have hdom : (p.ty.instantiateList fvsRev 0).abstractRange baseDepth k 0 = p.ty := by
      rw [← hlen]
      exact abstractRange_instantiateList_fvarChain hchain p.ty 0 hfv.1 (by omega)
    cases hlpw : p.body.lamPw with
    | some pwI =>
      simp only [hlpw] at h
      have hlpw' : (p.body.instantiateList fvsRev 1).lamPw = some pwI :=
        (lamPw_instantiateList_fvarChain hchain p.body 1).trans hlpw
      by_cases hpw : (p.bmeta.pw == pwI) = true
      · rw [if_pos hpw] at h
        cases hrec : inferIOLamTeleFastP prim fuel final limit baseDepth (k + 1) p.body
            (.fvar (baseDepth + k) (p.ty.instantiateList fvsRev 0) :: fvsRev) with
        | error _ => simp only [hrec] at h; exact nomatch h
        | ok resBody =>
          simp only [hrec] at h
          obtain rfl := SilentM.ok.inj h
          obtain ⟨bt, hbt, hresBody⟩ :=
            ih.inferIOLamTele baseDepth (k + 1) p.body _ resBody hlen' hchain' hfv.2 (by omega) hrec
          rw [Expr.instantiateList_cons fvsRev p.body _ 0] at hbt
          refine ⟨.forallE (p.ty.instantiateList fvsRev 0) (bt.abstract1 (baseDepth + k) 0) p.bmeta,
            ?_, ?_⟩
          · rw [Expr.instantiateList]
            exact .lam (s := .bvar 0) (u := .zero) (btt := .bvar 0) (v := .zero)
              (fun h' => nomatch h') (fun h' => nomatch h') hbt
              (fun pw' h' => by rw [hlpw'] at h'; obtain rfl := Option.some.inj h'; exact eq_of_beq hpw)
              (fun h' => by rw [hlpw'] at h'; exact nomatch h')
              (fun h' => by rw [hlpw'] at h'; exact nomatch h')
              (fun h' => by rw [hlpw'] at h'; exact nomatch h')
          · simp only [Expr.abstractRange, hdom, ← abstractRange_succ bt baseDepth k 0, ← hresBody]
      · rw [if_neg hpw] at h; exact nomatch h
    | none =>
      simp only [hlpw] at h
      have hlpw' : (p.body.instantiateList fvsRev 1).lamPw = none :=
        (lamPw_instantiateList_fvarChain hchain p.body 1).trans hlpw
      rw [instantiateListClosedFO_eq p.body _ hchain'.allBVarClosed 0] at h
      cases hbt0 : inferIOFastP prim fuel final limit (baseDepth + k + 1)
          (p.body.instantiateList (.fvar (baseDepth + k) (p.ty.instantiateList fvsRev 0) :: fvsRev) 0) with
      | error _ => simp only [hbt0] at h; exact nomatch h
      | ok bt =>
        simp only [hbt0] at h
        rw [typeSortPWIdx_eq hag] at h
        cases hts : typeSortPW env.find? bt with
        | some pw =>
          simp only [hts] at h
          by_cases hpw : (pw == p.bmeta.pw) = true
          · rw [if_pos hpw, abstractRangeFO_eq] at h
            obtain rfl := SilentM.ok.inj h
            have hpwEq : pw = p.bmeta.pw := eq_of_beq hpw
            subst hpwEq
            have hbt := ih.inferIO (baseDepth + k + 1) _ bt hbt0
            rw [Expr.instantiateList_cons fvsRev p.body _ 0] at hbt
            refine ⟨.forallE (p.ty.instantiateList fvsRev 0)
              (bt.abstract1 (baseDepth + k) 0) p.bmeta, ?_, ?_⟩
            · rw [Expr.instantiateList]
              exact .lamPW (s := .bvar 0) (u := .zero)
                (fun h' => nomatch h') (fun h' => nomatch h') hbt hlpw'
                (hext.typeSortPW_mono bt hts)
            · simp only [Expr.abstractRange, hdom, ← abstractRange_succ bt baseDepth k 0]
          · rw [if_neg hpw] at h; exact nomatch h
        | none =>
          simp only [hts] at h
          cases hbtt : inferIOFastP prim fuel final limit (baseDepth + k + 1) bt with
          | error _ => simp only [hbtt] at h; exact nomatch h
          | ok btt =>
            simp only [hbtt] at h
            cases hwb : whnfFastP prim fuel final limit (baseDepth + k + 1) btt with
            | error _ => simp only [hwb] at h; exact nomatch h
            | ok wb =>
              simp only [hwb] at h
              cases hsv : exprAsSort? wb with
              | none => simp only [hsv] at h; exact nomatch h
              | some vb =>
                simp only [hsv] at h
                have hwbS := exprAsSort?_eq_some hsv; subst hwbS
                by_cases hpw : (Level.zeronessOf vb == p.bmeta.pw) = true
                · rw [if_pos hpw, abstractRangeFO_eq] at h
                  obtain rfl := SilentM.ok.inj h
                  have hbt := ih.inferIO (baseDepth + k + 1) _ bt hbt0
                  rw [Expr.instantiateList_cons fvsRev p.body _ 0] at hbt
                  refine ⟨.forallE (p.ty.instantiateList fvsRev 0)
                    (bt.abstract1 (baseDepth + k) 0) p.bmeta, ?_, ?_⟩
                  · rw [Expr.instantiateList]
                    exact .lam (s := .bvar 0) (u := .zero)
                      (fun h' => nomatch h') (fun h' => nomatch h') hbt
                      (fun _ h' => by rw [hlpw'] at h'; exact nomatch h')
                      (fun _ => ih.inferIO (baseDepth + k + 1) bt btt hbtt)
                      (fun _ => ih.whnf (baseDepth + k + 1) btt (.sort vb) hwb)
                      (fun _ => eq_of_beq hpw)
                  · simp only [Expr.abstractRange, hdom, ← abstractRange_succ bt baseDepth k 0]
                · rw [if_neg hpw] at h; exact nomatch h

private theorem step_defeqTele_ext (ih : CoreFastSoundExt prim final limit env X fuel) :
    ∀ d isForall a b fvsRev,
      allBVarClosedFO fvsRev = true →
      defeqTeleFastP prim (fuel + 1) final limit d isForall a b fvsRev = .ok true →
      DefEq X d (a.instantiateList fvsRev 0) (b.instantiateList fvsRev 0) := by
  intro d isForall a b fvsRev hsubs h
  unfold defeqTeleFastP at h
  simp only [exprEqFO_eq, pwEqFO_eq] at h
  by_cases heq : (a == b) = true
  · obtain rfl := eq_of_beq heq; exact .refl
  rw [if_neg heq] at h
  cases hbp : extractBinderPair isForall a b with
  | none =>
    simp only [hbp] at h
    rw [instantiateListClosedFO_eq a fvsRev hsubs 0,
      instantiateListClosedFO_eq b fvsRev hsubs 0] at h
    exact ih.defeq d true _ _ h
  | some bp =>
    simp only [hbp] at h
    rw [instantiateListClosedFO_eq bp.ty₁ fvsRev hsubs 0,
      instantiateListClosedFO_eq bp.ty₂ fvsRev hsubs 0] at h
    have hdom : DefEq X d (bp.ty₁.instantiateList fvsRev 0) (bp.ty₂.instantiateList fvsRev 0) ∧
        (match defeqTeleFastP prim fuel final limit (d + 1) isForall bp.body₁ bp.body₂
            (.fvar d (bp.ty₂.instantiateList fvsRev 0) :: fvsRev) with
         | .error _ => .error ()
         | .ok b2 =>
           match b2 with
           | false => .ok false
           | true => if (bp.m₁.pw == bp.m₂.pw) = true then .ok true else .error () : SilentM md Bool) = .ok true := by
      by_cases hteq : (bp.ty₁ == bp.ty₂) = true
      · rw [if_pos hteq] at h
        have hte := eq_of_beq hteq
        rw [hte]; exact ⟨.refl, h⟩
      · rw [if_neg hteq] at h
        cases h1 : defeqFastP prim fuel final limit d true
            (bp.ty₁.instantiateList fvsRev 0) (bp.ty₂.instantiateList fvsRev 0) with
        | error _ => simp only [h1] at h; exact nomatch h
        | ok b1 =>
          simp only [h1] at h
          cases b1 with
          | false => exact nomatch h
          | true => exact ⟨ih.defeq d true _ _ h1, h⟩
    obtain ⟨hde1, h⟩ := hdom
    have hsubs' : allBVarClosedFO (.fvar d (bp.ty₂.instantiateList fvsRev 0) :: fvsRev) = true := by
      simp only [allBVarClosedFO, bvarBoundFO, exprMetaFO, Nat.beq_refl, Bool.true_and, hsubs]
    cases h2 : defeqTeleFastP prim fuel final limit (d + 1) isForall bp.body₁ bp.body₂
        (.fvar d (bp.ty₂.instantiateList fvsRev 0) :: fvsRev) with
    | error _ => simp only [h2] at h; exact nomatch h
    | ok b2 =>
      simp only [h2] at h
      cases b2 with
      | false => exact nomatch h
      | true =>
        dsimp only at h
        by_cases hpw : (bp.m₁.pw == bp.m₂.pw) = true
        · have hde2 := ih.defeqTele (d + 1) isForall bp.body₁ bp.body₂ _ hsubs' h2
          rw [Expr.instantiateList_cons fvsRev bp.body₁ _ 0,
            Expr.instantiateList_cons fvsRev bp.body₂ _ 0] at hde2
          cases isForall with
          | true =>
            obtain ⟨rfl, rfl⟩ := extractBinderPair_true hbp
            rw [Expr.instantiateList, Expr.instantiateList]
            exact .forallE hde1 hde2 (eq_of_beq hpw)
          | false =>
            obtain ⟨rfl, rfl⟩ := extractBinderPair_false hbp
            rw [Expr.instantiateList, Expr.instantiateList]
            exact .lam hde1 hde2 (eq_of_beq hpw)
        · rw [if_neg hpw] at h; exact nomatch h

end ExtSteps

private theorem coreFast_soundP_ext {prim : PrimEnable} {final : FinalTrie md} {limit : Nat}
    {env X : Env md} (hag : EnvAgree final limit env) (hext : EnvExtAssumed env X)
    (hSC : StoreClosed X) (hprim : PrimEnableValid prim X) :
    ∀ fuel : Nat, CoreFastSoundExt prim final limit env X fuel
  | 0 =>
    { reduceNat := fun _ _ _ h => by unfold reduceNatFastP at h; exact nomatch h
      extractNat := fun _ _ _ _ h => by unfold extractNatFastP at h; exact nomatch h
      extractInt := fun _ _ _ _ h => by unfold extractIntFastP at h; exact nomatch h
      extractBvOfNat := fun _ _ _ _ _ h => by unfold extractBvOfNatFastP at h; exact nomatch h
      extractChar := fun _ _ _ _ h => by unfold extractCharFastP at h; exact nomatch h
      foldCharList := fun _ _ _ _ h => by unfold foldCharListFastP at h; exact nomatch h
      reducePrimUn1 := fun _ _ _ _ _ _ h => by unfold reducePrimUn1FastP at h; exact nomatch h
      reducePrimBin2 := fun _ _ _ _ _ _ _ h => by unfold reducePrimBin2FastP at h; exact nomatch h
      reducePrimTri3 := fun _ _ _ _ _ _ _ _ h => by unfold reducePrimTri3FastP at h; exact nomatch h
      reducePrim := fun _ _ _ h => by unfold reducePrimFastP at h; exact nomatch h
      iotaRec := fun _ _ _ _ _ _ h => by unfold iotaRecFastP at h; exact nomatch h
      majorToCtor := fun _ _ _ _ _ _ _ _ _ h => by unfold majorToCtorFastP at h; exact nomatch h
      structEtaCertWith := fun _ _ _ _ _ _ _ h => by unfold structEtaCertWithFastP at h; exact nomatch h
      structEtaCertWith_proj := fun _ _ _ _ _ _ _ _ _ _ _ h => by unfold structEtaCertWithFastP at h; exact nomatch h
      reduceProjCore := fun _ _ _ _ _ h => by unfold reduceProjCoreFastP at h; exact nomatch h
      tryUnfoldProjApp := fun _ _ _ h => by unfold tryUnfoldProjAppFastP at h; exact nomatch h
      lazyDeltaProj := fun _ _ _ _ _ h => by unfold lazyDeltaProjFastP at h; exact nomatch h
      defeqCore := fun _ _ _ _ h => by unfold defeqCoreFastP at h; exact nomatch h
      whnfCore := fun _ _ _ _ h => by unfold whnfCoreFastP at h; exact nomatch h
      inferIO := fun _ _ _ h => by unfold inferIOFastP at h; exact nomatch h
      structUnitCert := fun _ _ _ h => by unfold structUnitCertFastP at h; exact nomatch h
      proofIrrel := fun _ _ _ h => by unfold proofIrrelFastP at h; exact nomatch h
      propIrrel := fun _ _ _ h => by unfold propIrrelFastP at h; exact nomatch h
      stuckIrrel := fun _ _ _ h => by unfold stuckIrrelFastP at h; exact nomatch h
      defeqStuck := fun _ _ _ h => by unfold defeqStuckFastP at h; exact nomatch h
      whnf := fun _ _ _ h => by unfold whnfFastP at h; exact nomatch h
      iotaCertsSpine := fun _ _ _ _ _ _ h => by unfold iotaCertsSpineFastP at h; exact nomatch h
      structEtaProjCerts := fun _ _ _ _ _ _ _ h => by unfold structEtaProjCertsFastP at h; exact nomatch h
      etaCert := fun _ _ _ _ _ h => by unfold etaCertFastP at h; exact nomatch h
      defEqList := fun _ _ _ h => by unfold defEqListFastP at h; exact nomatch h
      defeq := fun _ _ _ _ h => by unfold defeqFastP at h; exact nomatch h
      whnfBetaSpine := fun _ _ _ _ _ _ _ h => by unfold whnfBetaSpineFastP at h; exact nomatch h
      inferIOAppSpine := fun _ _ _ _ _ _ _ _ h => by unfold inferIOAppSpineFastP at h; exact nomatch h
      inferIOForallTele := fun _ _ _ _ _ h => by unfold inferIOForallTeleFastP at h; exact nomatch h
      inferIOLamTele := fun _ _ _ _ _ _ _ _ _ h => by unfold inferIOLamTeleFastP at h; exact nomatch h
      defeqTele := fun _ _ _ _ _ _ h => by unfold defeqTeleFastP at h; exact nomatch h }
  | fuel + 1 =>
    let ih := coreFast_soundP_ext hag hext hSC hprim fuel
    { reduceNat := step_reduceNat_ext hag hext ih
      extractNat := step_extractNat_ext ih
      extractInt := step_extractInt_ext ih
      extractBvOfNat := step_extractBvOfNat_ext hag hext ih
      extractChar := step_extractChar_ext hag hext ih
      foldCharList := step_foldCharList_ext ih
      reducePrimUn1 := step_reducePrimUn1_ext hag hext hprim ih
      reducePrimBin2 := step_reducePrimBin2_ext hag hext hprim ih
      reducePrimTri3 := step_reducePrimTri3_ext hag hext hprim ih
      reducePrim := step_reducePrim_ext hag hext ih
      iotaRec := step_iotaRec_ext hag hext ih
      majorToCtor := step_majorToCtor_ext hag hext ih
      structEtaCertWith := fun d a b tb wtb htb hred h => by
        obtain ⟨c, us, cvc, cnP, cnF, T, us', cvT, caps, hafn, hfc, hal, hwfn, hfT,
          heta, hctor, hrT, hrc, hwl, husl, hclps, hslots, hlev, hic, hproj, hdp, hdf⟩ :=
          step_structEtaCertWith_both_ext hag hext ih h
        exact .structEta htb hred hafn hfc hal hwfn hfT heta hctor hrT hrc hwl husl
          hclps hslots hlev hic hproj hdp hdf
      structEtaCertWith_proj := fun d a b wtb T us' cvT caps hwfn hfT hts h => by
        obtain ⟨_, _, _, _, _, T₀, us'₀, cvT₀, caps₀, _, _, _, hwfn₀, hfT₀,
          _, _, _, _, _, _, _, _, _, _, hproj, _, _⟩ :=
          step_structEtaCertWith_both_ext hag hext ih h
        obtain ⟨rfl, rfl⟩ := Expr.const.inj (hwfn₀.symm.trans hwfn)
        obtain ⟨rfl, rfl⟩ := ConstantInfo.indInfo.inj (Option.some.inj (hfT₀.symm.trans hfT))
        exact hproj hts
      reduceProjCore := step_reduceProjCore_ext hag hext ih
      tryUnfoldProjApp := step_tryUnfoldProjApp_ext ih
      lazyDeltaProj := step_lazyDeltaProj_ext hag hext hSC ih
      defeqCore := step_defeqCore_ext hag hext hSC ih
      whnfCore := step_whnfCore_ext hag hext hSC ih
      inferIO := step_inferIO_ext hag hext hSC ih
      structUnitCert := step_structUnitCert_ext hag hext ih
      proofIrrel := step_proofIrrel_ext hag hext ih
      propIrrel := step_propIrrel_ext hag hext ih
      stuckIrrel := step_stuckIrrel_ext ih
      defeqStuck := step_defeqStuck_ext hag hext ih
      whnf := step_whnf_ext hag hext hSC ih
      iotaCertsSpine := step_iotaCertsSpine_ext ih
      structEtaProjCerts := step_structEtaProjCerts_ext hag hext ih
      etaCert := step_etaCert_ext ih
      defEqList := step_defEqList_ext ih
      defeq := step_defeq_ext hag hext hSC ih
      whnfBetaSpine := step_whnfBetaSpine_ext ih
      inferIOAppSpine := step_inferIOAppSpine_ext ih
      inferIOForallTele := step_inferIOForallTele_ext ih
      inferIOLamTele := step_inferIOLamTele_ext hag hext ih
      defeqTele := step_defeqTele_ext ih }

/-- Generalized soundness of `whnfCoreFastP` into `Rules.Red X` under `EnvExtAssumed env X`
and `PrimEnableValid prim X`. -/
theorem whnfCoreFast_soundP_ext {prim : PrimEnable} {final : FinalTrie md} {limit : Nat}
    {env X : Env md} (hag : EnvAgree final limit env) (hext : EnvExtAssumed env X)
    (hSC : StoreClosed X) (hprim : PrimEnableValid prim X)
    {fuel d : Nat} {cheap : Bool} {e out : Expr md}
    (h : whnfCoreFastP prim fuel final limit d cheap e = .ok out) :
    Rules.Red X d e out :=
  (coreFast_soundP_ext hag hext hSC hprim fuel).whnfCore d cheap e out h

/-- Generalized soundness of `whnfFastP` into `Rules.Red X` under `EnvExtAssumed env X`
and `PrimEnableValid prim X`. -/
theorem whnfFast_soundP_ext {prim : PrimEnable} {final : FinalTrie md} {limit : Nat}
    {env X : Env md} (hag : EnvAgree final limit env) (hext : EnvExtAssumed env X)
    (hSC : StoreClosed X) (hprim : PrimEnableValid prim X)
    {fuel d : Nat} {e out : Expr md}
    (h : whnfFastP prim fuel final limit d e = .ok out) :
    Rules.Red X d e out :=
  (coreFast_soundP_ext hag hext hSC hprim fuel).whnf d e out h

/-- Generalized soundness of `ensureSortFastP` into `Rules.Red X d e (.sort u)` under
`EnvExtAssumed env X` and `PrimEnableValid prim X`. -/
theorem ensureSortFast_soundP_ext {prim : PrimEnable} {final : FinalTrie md} {limit : Nat}
    {env X : Env md} (hag : EnvAgree final limit env) (hext : EnvExtAssumed env X)
    (hSC : StoreClosed X) (hprim : PrimEnableValid prim X)
    {fuel d : Nat} {e : Expr md} {u : Level}
    (h : ensureSortFastP prim fuel final limit d e = .ok u) :
    Rules.Red X d e (.sort u) := by
  unfold ensureSortFastP at h
  cases hw : whnfFastP prim fuel final limit d e with
  | error _ => simp only [hw] at h; exact nomatch h
  | ok w =>
    simp only [hw] at h
    cases hs : exprAsSort? w with
    | none => simp only [hs] at h; exact nomatch h
    | some v =>
      simp only [hs] at h
      have hws := exprAsSort?_eq_some hs; subst hws
      obtain rfl := SilentM.ok.inj h
      exact whnfFast_soundP_ext hag hext hSC hprim hw

/-- Generalized soundness of `inferIOFastP` into `Rules.Infer X .io` under
`EnvExtAssumed env X` and `PrimEnableValid prim X`. -/
theorem inferIOFast_soundP_ext {prim : PrimEnable} {final : FinalTrie md} {limit : Nat}
    {env X : Env md} (hag : EnvAgree final limit env) (hext : EnvExtAssumed env X)
    (hSC : StoreClosed X) (hprim : PrimEnableValid prim X)
    {fuel d : Nat} {e t : Expr md}
    (h : inferIOFastP prim fuel final limit d e = .ok t) :
    Rules.Infer X .io d e t :=
  (coreFast_soundP_ext hag hext hSC hprim fuel).inferIO d e t h

/-- Generalized soundness of `defeqFastP` into `Rules.DefEq X` under
`EnvExtAssumed env X` and `PrimEnableValid prim X`. -/
theorem defeqFast_soundP_ext {prim : PrimEnable} {final : FinalTrie md} {limit : Nat}
    {env X : Env md} (hag : EnvAgree final limit env) (hext : EnvExtAssumed env X)
    (hSC : StoreClosed X) (hprim : PrimEnableValid prim X)
    {fuel d : Nat} {pi : Bool} {a b : Expr md}
    (h : defeqFastP prim fuel final limit d pi a b = .ok true) :
    Rules.DefEq X d a b :=
  (coreFast_soundP_ext hag hext hSC hprim fuel).defeq d pi a b h

/-- Generalized soundness of `isDefEqFastP` into `Rules.DefEq X` under
`EnvExtAssumed env X` and `PrimEnableValid prim X`. -/
theorem isDefEqFast_soundP_ext {prim : PrimEnable} {final : FinalTrie md} {limit : Nat}
    {env X : Env md} (hag : EnvAgree final limit env) (hext : EnvExtAssumed env X)
    (hSC : StoreClosed X) (hprim : PrimEnableValid prim X)
    {fuel d : Nat} {a b : Expr md}
    (h : isDefEqFastP prim fuel final limit d a b = .ok true) :
    Rules.DefEq X d a b :=
  defeqFast_soundP_ext hag hext hSC hprim h

private structure InferFastSoundExt (prim : PrimEnable) (final : FinalTrie md) (limit : Nat)
    (env X : Env md) (fuel : Nat) : Prop where
  infer : ∀ d e t, inferFastP prim fuel final limit d e = .ok t → Infer X .full d e t
  inferAppSpine : ∀ d f tySpine subsRev args out,
    allBVarClosedFO subsRev = true →
    Infer X .full d f (tySpine.instantiateList subsRev 0) →
    inferAppSpineFastP prim fuel final limit d tySpine subsRev args = .ok out →
    Infer X .full d (Expr.mkAppN f args) out
  inferForallTele : ∀ d e fvsRev u,
    allBVarClosedFO fvsRev = true →
    inferForallTeleFastP prim fuel final limit d e fvsRev = .ok u →
    ∃ sb, Infer X .full d (e.instantiateList fvsRev 0) sb ∧ Red X d sb (.sort u)
  inferLamTele : ∀ baseDepth k e fvsRev res,
    fvsRev.length = k →
    IsFvarChain baseDepth fvsRev →
    e.fvarRange ≤ baseDepth →
    e.bvarBound ≤ k →
    inferLamTeleFastP prim fuel final limit baseDepth k e fvsRev = .ok res →
    ∃ rawTy, Infer X .full (baseDepth + k) (e.instantiateList fvsRev 0) rawTy ∧
      res = rawTy.abstractRange baseDepth k 0

private theorem step_inferFull_ext {prim : PrimEnable} {final : FinalTrie md} {limit : Nat}
    {env X : Env md} {fuel : Nat}
    (hag : EnvAgree final limit env) (hext : EnvExtAssumed env X)
    (hSC : StoreClosed X) (hprim : PrimEnableValid prim X)
    (ih : InferFastSoundExt prim final limit env X fuel) :
    ∀ d e t, inferFastP prim (fuel + 1) final limit d e = .ok t → Infer X .full d e t := by
  intro d e t h
  unfold inferFastP at h
  simp only [natBeq_eq_beq, hasFvarFO_eq, bvarBoundFO_eq, fvarBoundFO_eq,
    exprMetaFO_bvarBound, exprMetaFO_fvarBound, clampDepthWithFO_fvarRange,
    exprInstLevelParamsFO_eq, pwEqFO_eq, keyEqFO_eq, instantiate1FO_eq, abstract1FO_eq,
    collectAppSpineRev_fn, collectAppSpineRev_argsRev,
    listRevFast_eq, List.reverse_reverse, List.length_reverse] at h
  have hrebStep {e₀ : Expr md} {kCont : SilentM md (Expr md)}
      (hk : (if Nat.blt (clampDepthFO d e₀) d then
        match inferFastP prim fuel final limit (clampDepthFO d e₀) e₀ with
        | .ok r => if fvarBoundDeepLeFO (clampDepthFO d e₀) r then .ok r else .error ()
        | .error _ => .error ()
      else kCont) = .ok t)
      (hfall : kCont = .ok t → Infer X .full d e₀ t) : Infer X .full d e₀ t := by
    by_cases hreb : Nat.blt (clampDepthFO d e₀) d = true
    · rw [if_pos hreb] at hk
      obtain ⟨hlt, heD⟩ := clampDepthFO_lt hreb
      cases h0 : inferFastP prim fuel final limit (clampDepthFO d e₀) e₀ with
      | error _ => simp only [h0] at hk; exact nomatch hk
      | ok r0 =>
        simp only [h0] at hk
        by_cases hrz : fvarBoundDeepLeFO (clampDepthFO d e₀) r0 = true
        · rw [if_pos hrz] at hk
          obtain rfl := SilentM.ok.inj hk
          exact infer_lift_open hSC (Nat.le_of_lt hlt) heD
            (fvarsLtDeep_of_fvarBoundDeepLeFO hrz) (ih.infer _ e₀ r0 h0)
        · rw [if_neg hrz] at hk; exact nomatch hk
    · rw [if_neg hreb] at hk
      exact hfall hk
  cases e with
  | sort u => dsimp only at h; obtain rfl := SilentM.ok.inj h; exact .sort
  | fvar idx ty =>
    dsimp only at h
    by_cases hlt : idx < d
    · rw [if_pos hlt] at h; obtain rfl := SilentM.ok.inj h; exact .fvar hlt
    · rw [if_neg hlt] at h; exact nomatch h
  | const n us =>
    dsimp only at h
    rw [hag n] at h
    cases hf : env.find? n with
    | none => simp only [hf] at h; exact nomatch h
    | some ci =>
      simp only [hf] at h
      by_cases htw : ci.isTowerEntry = true
      · rw [if_pos htw] at h; exact nomatch h
      rw [if_neg htw] at h
      have htwF : ci.isTowerEntry = false := by
        cases h1 : ci.isTowerEntry with
        | false => rfl
        | true => exact absurd h1 htw
      by_cases hlen : (us.length == ci.toConstantVal.levelParams.length) = true
      · rw [if_pos hlen] at h; obtain rfl := SilentM.ok.inj h
        obtain ⟨ciX, hfx, htwX, hcvX⟩ := hext.find_any hf
        rw [← hcvX]
        exact .const hfx (htwX.trans htwF) (by rw [hcvX]; exact eq_of_beq hlen)
      · rw [if_neg hlen] at h; exact nomatch h
  | lit l =>
    cases l with
    | natVal n =>
      dsimp only at h
      rw [natLitSupportedIdx_eq hag] at h
      by_cases hs : natLitSupported env = true
      · rw [if_pos hs] at h; obtain rfl := SilentM.ok.inj h
        exact .natLit (hext.natLitSupported_mono hs)
      · rw [if_neg hs] at h; exact nomatch h
    | strVal s =>
      dsimp only at h
      rw [strLitSupportedIdx_eq hag] at h
      by_cases hs : strLitSupported env = true
      · rw [if_pos hs] at h; obtain rfl := SilentM.ok.inj h
        exact .strLit (hext.strLitSupported_mono hs)
      · rw [if_neg hs] at h; exact nomatch h
  | forallE ty body mb =>
    dsimp only at h
    refine hrebStep (e₀ := .forallE ty body mb) h fun h => ?_
    cases hty : inferFastP prim fuel final limit d ty with
    | error _ => simp only [hty] at h; exact nomatch h
    | ok sty =>
      simp only [hty] at h
      cases hwty : whnfFastP prim fuel final limit d sty with
      | error _ => simp only [hwty] at h; exact nomatch h
      | ok wty =>
        simp only [hwty] at h
        cases hsu : exprAsSort? wty with
        | none => simp only [hsu] at h; exact nomatch h
        | some u =>
          simp only [hsu] at h
          have hw := exprAsSort?_eq_some hsu; subst hw
          cases hb : inferForallTeleFastP prim fuel final limit (d + 1) body [.fvar d ty] with
          | error _ => simp only [hb] at h; exact nomatch h
          | ok v =>
            simp only [hb] at h
            by_cases hpw : (Level.zeronessOf v == mb.pw) = true
            · rw [if_pos hpw] at h; obtain rfl := SilentM.ok.inj h
              obtain ⟨sb, hsb, hred⟩ := ih.inferForallTele (d + 1) body [.fvar d ty] v rfl hb
              rw [Expr.instantiateList_cons, Expr.instantiateList_nil] at hsb
              exact .forallE (ih.infer d ty sty hty) (whnfFast_soundP_ext hag hext hSC hprim hwty)
                hsb hred (eq_of_beq hpw)
            · rw [if_neg hpw] at h; exact nomatch h
  | lam ty body mb =>
    dsimp only at h
    refine hrebStep (e₀ := .lam ty body mb) h fun h => ?_
    by_cases htele : ((Expr.lam ty body mb).bvarBound == 0 &&
        Nat.ble (fvarBoundDeep (.lam ty body mb)) d) = true
    · rw [if_pos htele] at h
      obtain ⟨hbbB, hfvB⟩ := Bool.and_eq_true _ _ |>.mp htele
      have hbb : (Expr.lam ty body mb).bvarBound ≤ 0 := Nat.le_of_eq (eq_of_beq hbbB)
      have hfv : (Expr.lam ty body mb).fvarRange ≤ d :=
        Nat.le_trans (fvarRange_le_fvarBoundDeep _) (Nat.le_of_ble_eq_true hfvB)
      obtain ⟨rawTy, hinf, ht⟩ := ih.inferLamTele d 0 (.lam ty body mb) [] t rfl trivial hfv hbb h
      rw [Expr.instantiateList_nil] at hinf
      rw [abstractRange_zero] at ht
      subst ht
      exact hinf
    · rw [if_neg htele] at h
      cases hty : inferFastP prim fuel final limit d ty with
      | error _ => simp only [hty] at h; exact nomatch h
      | ok sty =>
        simp only [hty] at h
        cases hwty : whnfFastP prim fuel final limit d sty with
        | error _ => simp only [hwty] at h; exact nomatch h
        | ok wty =>
          simp only [hwty] at h
          cases hsu : exprAsSort? wty with
          | none => simp only [hsu] at h; exact nomatch h
          | some u =>
            simp only [hsu] at h
            have hw := exprAsSort?_eq_some hsu; subst hw
            cases hb : inferFastP prim fuel final limit (d + 1) (body.instantiate1 (.fvar d ty) 0) with
            | error _ => simp only [hb] at h; exact nomatch h
            | ok bt =>
              simp only [hb] at h
              cases hlpw : body.lamPw with
              | some pwI =>
                simp only [hlpw] at h
                by_cases hpw : (mb.pw == pwI) = true
                · rw [if_pos hpw] at h; obtain rfl := SilentM.ok.inj h
                  exact .lam (btt := .bvar 0) (v := .zero)
                    (fun _ => ih.infer d ty sty hty)
                    (fun _ => whnfFast_soundP_ext hag hext hSC hprim hwty)
                    (ih.infer (d + 1) _ bt hb)
                    (fun pw' h' => by simp only [hlpw] at h'; obtain rfl := Option.some.inj h'; exact eq_of_beq hpw)
                    (fun h' => by simp only [hlpw] at h'; exact nomatch h')
                    (fun h' => by simp only [hlpw] at h'; exact nomatch h')
                    (fun h' => by simp only [hlpw] at h'; exact nomatch h')
                · rw [if_neg hpw] at h; exact nomatch h
              | none =>
                simp only [hlpw] at h
                rw [typeSortPWIdx_eq hag] at h
                cases hts : typeSortPW env.find? bt with
                | some pw =>
                  simp only [hts] at h
                  by_cases hpw : (pw == mb.pw) = true
                  · rw [if_pos hpw] at h; obtain rfl := SilentM.ok.inj h
                    have hpwEq : pw = mb.pw := eq_of_beq hpw
                    subst hpwEq
                    exact .lamPW
                      (fun _ => ih.infer d ty sty hty)
                      (fun _ => whnfFast_soundP_ext hag hext hSC hprim hwty)
                      (ih.infer (d + 1) _ bt hb) hlpw (hext.typeSortPW_mono bt hts)
                  · rw [if_neg hpw] at h; exact nomatch h
                | none =>
                  simp only [hts] at h
                  cases hbtt : inferIOFastP prim fuel final limit (d + 1) bt with
                  | error _ => simp only [hbtt] at h; exact nomatch h
                  | ok btt =>
                    simp only [hbtt] at h
                    cases hwb : whnfFastP prim fuel final limit (d + 1) btt with
                    | error _ => simp only [hwb] at h; exact nomatch h
                    | ok wb =>
                      simp only [hwb] at h
                      cases hsv : exprAsSort? wb with
                      | none => simp only [hsv] at h; exact nomatch h
                      | some vb =>
                        simp only [hsv] at h
                        have hwbS := exprAsSort?_eq_some hsv; subst hwbS
                        by_cases hpw : (Level.zeronessOf vb == mb.pw) = true
                        · rw [if_pos hpw] at h; obtain rfl := SilentM.ok.inj h
                          exact .lam
                            (fun _ => ih.infer d ty sty hty)
                            (fun _ => whnfFast_soundP_ext hag hext hSC hprim hwty)
                            (ih.infer (d + 1) _ bt hb)
                            (fun _ h' => by simp only [hlpw] at h'; exact nomatch h')
                            (fun _ => inferIOFast_soundP_ext hag hext hSC hprim hbtt)
                            (fun _ => whnfFast_soundP_ext hag hext hSC hprim hwb)
                            (fun _ => eq_of_beq hpw)
                        · rw [if_neg hpw] at h; exact nomatch h
  | app f a =>
    dsimp only at h
    refine hrebStep (e₀ := .app f a) h fun h => ?_
    cases hf : inferFastP prim fuel final limit d (Expr.app f a).getAppFn with
    | error _ => simp only [hf] at h; exact nomatch h
    | ok tf =>
      simp only [hf] at h
      have htf : Infer X .full d (Expr.app f a).getAppFn (tf.instantiateList [] 0) := by
        rw [Expr.instantiateList_nil]; exact ih.infer d _ tf hf
      have hres := ih.inferAppSpine d (Expr.app f a).getAppFn tf [] (Expr.app f a).getAppArgs t rfl htf h
      rwa [Expr.mkAppN_getApp'] at hres
  | proj sn i pe =>
    dsimp only at h
    refine hrebStep (e₀ := .proj sn i pe) h fun h => ?_
    cases hpe : inferFastP prim fuel final limit d pe with
    | error _ => simp only [hpe] at h; exact nomatch h
    | ok tpe =>
      simp only [hpe] at h
      cases hw : whnfFastP prim fuel final limit d tpe with
      | error _ => simp only [hw] at h; exact nomatch h
      | ok te =>
        simp only [hw] at h
        cases hhd : exprAsConst? te.getAppFn with
        | none => simp only [hhd] at h; exact nomatch h
        | some hd =>
          simp only [hhd] at h
          have hfn := exprAsConst?_eq_some hhd
          rw [hag.findProj?_eq] at h
          cases hfp : env.findProj? hd.name i with
          | none => simp only [hfp] at h; exact nomatch h
          | some entry =>
            simp only [hfp] at h
            by_cases hcond : (hd.name == sn && te.getAppArgs.length == entry.numParams &&
                hd.levels.length == entry.levelParams.length &&
                entry.fireOkPure hd.levels) = true
            · rw [if_pos hcond] at h
              have hres := projEntryTypeAtClosedRevFO?_eq_some (liftOptSilent_ok h)
              subst hres
              simp only [Bool.and_eq_true, beq_iff_eq] at hcond
              obtain ⟨⟨⟨hname, hlen⟩, husl⟩, hfire⟩ := hcond
              rw [hname] at hfn hfp
              obtain ⟨entry', hfp', hlps', hnP', _, _, hbody', _, _, hfireEq⟩ :=
                hext.findProj?_coh hfp
              have hinf := Infer.proj (ih.infer d pe tpe hpe) (whnfFast_soundP_ext hag hext hSC hprim hw)
                hfn hfp' (by rw [hnP']; exact hlen) (by rw [hlps']; exact husl)
                ((hfireEq _).mp (fireOkPure_sem hfire))
              unfold ProjEntry.typeAt at hinf ⊢
              rw [hbody', hlps'] at hinf
              exact hinf
            · rw [if_neg hcond] at h; exact nomatch h
  | letE _ _ _ _ | bvar _ => exact nomatch h

private theorem step_inferAppSpine_ext {prim : PrimEnable} {final : FinalTrie md} {limit : Nat}
    {env X : Env md} {fuel : Nat}
    (hag : EnvAgree final limit env) (hext : EnvExtAssumed env X)
    (hSC : StoreClosed X) (hprim : PrimEnableValid prim X)
    (ih : InferFastSoundExt prim final limit env X fuel) :
    ∀ d f tySpine subsRev args out,
      allBVarClosedFO subsRev = true →
      Infer X .full d f (tySpine.instantiateList subsRev 0) →
      inferAppSpineFastP prim (fuel + 1) final limit d tySpine subsRev args = .ok out →
      Infer X .full d (Expr.mkAppN f args) out := by
  intro d f tySpine subsRev args out hsubs hf h
  unfold inferAppSpineFastP at h
  cases args with
  | nil =>
    dsimp only [Expr.mkAppN] at h ⊢
    rw [instantiateListClosedFO_eq tySpine subsRev hsubs 0] at h
    obtain rfl := SilentM.ok.inj h
    exact hf
  | cons arg rest =>
    dsimp only [Expr.mkAppN] at h ⊢
    by_cases hbb : Nat.beq (bvarBoundFO arg) 0 = true
    · rw [if_pos hbb] at h
      have hsubs' : allBVarClosedFO (arg :: subsRev) = true := by
        simp only [allBVarClosedFO, hbb, hsubs, Bool.and_self]
      cases hp : exprAsForall? tySpine with
      | some p =>
        simp only [hp] at h
        have hty := exprAsForall?_eq_some hp; subst hty
        rw [Expr.instantiateList] at hf
        cases hta : inferFastP prim fuel final limit d arg with
        | error _ => simp only [hta] at h; exact nomatch h
        | ok ta =>
          simp only [hta] at h
          rw [instantiateListClosedFO_eq p.ty subsRev hsubs 0] at h
          cases hde : defeqFastP prim fuel final limit d true ta (p.ty.instantiateList subsRev 0) with
          | error _ => simp only [hde] at h; exact nomatch h
          | ok okd =>
            simp only [hde] at h
            cases okd with
            | false => exact nomatch h
            | true =>
              have hfa : Infer X .full d (.app f arg)
                  ((p.body.instantiateList subsRev 1).instantiate1 arg 0) :=
                .app hf .refl (ih.infer d arg ta hta) (defeqFast_soundP_ext hag hext hSC hprim hde)
              rw [← Expr.instantiateList_cons subsRev p.body arg 0] at hfa
              exact ih.inferAppSpine d (.app f arg) p.body (arg :: subsRev) rest out hsubs' hfa h
      | none =>
        simp only [hp] at h
        rw [instantiateListClosedFO_eq tySpine subsRev hsubs 0] at h
        cases hwf : whnfFastP prim fuel final limit d (tySpine.instantiateList subsRev 0) with
        | error _ => simp only [hwf] at h; exact nomatch h
        | ok wf =>
          simp only [hwf] at h
          cases hp2 : exprAsForall? wf with
          | none => simp only [hp2] at h; exact nomatch h
          | some p =>
            simp only [hp2] at h
            have hwfF := exprAsForall?_eq_some hp2; subst hwfF
            have hsubs1 : allBVarClosedFO [arg] = true := by
              simp only [allBVarClosedFO, hbb, Bool.and_true]
            cases hta : inferFastP prim fuel final limit d arg with
            | error _ => simp only [hta] at h; exact nomatch h
            | ok ta =>
              simp only [hta] at h
              cases hde : defeqFastP prim fuel final limit d true ta p.ty with
              | error _ => simp only [hde] at h; exact nomatch h
              | ok okd =>
                simp only [hde] at h
                cases okd with
                | false => exact nomatch h
                | true =>
                  have hfa : Infer X .full d (.app f arg) (p.body.instantiate1 arg 0) :=
                    .app hf (whnfFast_soundP_ext hag hext hSC hprim hwf) (ih.infer d arg ta hta)
                      (defeqFast_soundP_ext hag hext hSC hprim hde)
                  have hfa' : Infer X .full d (.app f arg) (p.body.instantiateList [arg] 0) := by
                    rwa [Expr.instantiateList_cons, Expr.instantiateList_nil]
                  exact ih.inferAppSpine d (.app f arg) p.body [arg] rest out hsubs1 hfa' h
    · rw [if_neg hbb] at h; exact nomatch h

private theorem step_inferForallTele_ext {prim : PrimEnable} {final : FinalTrie md} {limit : Nat}
    {env X : Env md} {fuel : Nat}
    (hag : EnvAgree final limit env) (hext : EnvExtAssumed env X)
    (hSC : StoreClosed X) (hprim : PrimEnableValid prim X)
    (ih : InferFastSoundExt prim final limit env X fuel) :
    ∀ d e fvsRev u,
      allBVarClosedFO fvsRev = true →
      inferForallTeleFastP prim (fuel + 1) final limit d e fvsRev = .ok u →
      ∃ sb, Infer X .full d (e.instantiateList fvsRev 0) sb ∧ Red X d sb (.sort u) := by
  intro d e fvsRev u hsubs h
  unfold inferForallTeleFastP at h
  simp only [pwEqFO_eq] at h
  cases hp : exprAsForall? e with
  | some p =>
    simp only [hp] at h
    have he := exprAsForall?_eq_some hp; subst he
    rw [instantiateListClosedFO_eq p.ty fvsRev hsubs 0] at h
    cases hty : inferFastP prim fuel final limit d (p.ty.instantiateList fvsRev 0) with
    | error _ => simp only [hty] at h; exact nomatch h
    | ok sty =>
      simp only [hty] at h
      cases hwty : whnfFastP prim fuel final limit d sty with
      | error _ => simp only [hwty] at h; exact nomatch h
      | ok wty =>
        simp only [hwty] at h
        cases hsu : exprAsSort? wty with
        | none => simp only [hsu] at h; exact nomatch h
        | some u₀ =>
          simp only [hsu] at h
          have hw := exprAsSort?_eq_some hsu; subst hw
          have hsubs' : allBVarClosedFO (.fvar d (p.ty.instantiateList fvsRev 0) :: fvsRev) = true := by
            simp only [allBVarClosedFO, bvarBoundFO, exprMetaFO, Nat.beq_refl, Bool.true_and, hsubs]
          cases hrec : inferForallTeleFastP prim fuel final limit (d + 1) p.body
              (.fvar d (p.ty.instantiateList fvsRev 0) :: fvsRev) with
          | error _ => simp only [hrec] at h; exact nomatch h
          | ok v =>
            simp only [hrec] at h
            by_cases hpw : (Level.zeronessOf v == p.bmeta.pw) = true
            · rw [if_pos hpw] at h; obtain rfl := SilentM.ok.inj h
              obtain ⟨sb, hsb, hred⟩ := ih.inferForallTele (d + 1) p.body _ v hsubs' hrec
              rw [Expr.instantiateList_cons fvsRev p.body _ 0] at hsb
              refine ⟨.sort (.imax u₀ v), ?_, .refl⟩
              rw [Expr.instantiateList]
              exact .forallE (ih.infer d _ sty hty) (whnfFast_soundP_ext hag hext hSC hprim hwty)
                hsb hred (eq_of_beq hpw)
            · rw [if_neg hpw] at h; exact nomatch h
  | none =>
    simp only [hp] at h
    rw [instantiateListClosedFO_eq e fvsRev hsubs 0] at h
    cases hsb : inferFastP prim fuel final limit d (e.instantiateList fvsRev 0) with
    | error _ => simp only [hsb] at h; exact nomatch h
    | ok sb =>
      simp only [hsb] at h
      cases hwb : whnfFastP prim fuel final limit d sb with
      | error _ => simp only [hwb] at h; exact nomatch h
      | ok wb =>
        simp only [hwb] at h
        cases hsv : exprAsSort? wb with
        | none => simp only [hsv] at h; exact nomatch h
        | some v =>
          simp only [hsv] at h
          have hwbS := exprAsSort?_eq_some hsv; subst hwbS
          obtain rfl := SilentM.ok.inj h
          exact ⟨sb, ih.infer d _ sb hsb, whnfFast_soundP_ext hag hext hSC hprim hwb⟩

private theorem step_inferLamTele_ext {prim : PrimEnable} {final : FinalTrie md} {limit : Nat}
    {env X : Env md} {fuel : Nat}
    (hag : EnvAgree final limit env) (hext : EnvExtAssumed env X)
    (hSC : StoreClosed X) (hprim : PrimEnableValid prim X)
    (ih : InferFastSoundExt prim final limit env X fuel) :
    ∀ baseDepth k e fvsRev res,
      fvsRev.length = k →
      IsFvarChain baseDepth fvsRev →
      e.fvarRange ≤ baseDepth →
      e.bvarBound ≤ k →
      inferLamTeleFastP prim (fuel + 1) final limit baseDepth k e fvsRev = .ok res →
      ∃ rawTy, Infer X .full (baseDepth + k) (e.instantiateList fvsRev 0) rawTy ∧
        res = rawTy.abstractRange baseDepth k 0 := by
  intro baseDepth k e fvsRev res hlen hchain hfv hbb h
  unfold inferLamTeleFastP at h
  simp only [pwEqFO_eq] at h
  cases hlam : exprAsLam? e with
  | none => simp only [hlam] at h; exact nomatch h
  | some p =>
    simp only [hlam] at h
    have he := exprAsLam?_eq_some hlam; subst he
    simp only [Expr.fvarRange, Expr.bvarBound, Nat.max_le] at hfv hbb
    rw [instantiateListClosedFO_eq p.ty fvsRev hchain.allBVarClosed 0] at h
    cases hty : inferFastP prim fuel final limit (baseDepth + k) (p.ty.instantiateList fvsRev 0) with
    | error _ => simp only [hty] at h; exact nomatch h
    | ok sty =>
      simp only [hty] at h
      cases hwty : whnfFastP prim fuel final limit (baseDepth + k) sty with
      | error _ => simp only [hwty] at h; exact nomatch h
      | ok wty =>
        simp only [hwty] at h
        cases hsu : exprAsSort? wty with
        | none => simp only [hsu] at h; exact nomatch h
        | some u =>
          simp only [hsu] at h
          have hw := exprAsSort?_eq_some hsu; subst hw
          have hlen' : (Expr.fvar (baseDepth + k) (p.ty.instantiateList fvsRev 0) :: fvsRev).length = k + 1 := by
            simp [hlen]
          have hchain' : IsFvarChain baseDepth
              (Expr.fvar (baseDepth + k) (p.ty.instantiateList fvsRev 0) :: fvsRev) :=
            ⟨⟨_, by rw [hlen]⟩, hchain⟩
          have hdom : (p.ty.instantiateList fvsRev 0).abstractRange baseDepth k 0 = p.ty := by
            rw [← hlen]
            exact abstractRange_instantiateList_fvarChain hchain p.ty 0 hfv.1 (by omega)
          cases hlpw : p.body.lamPw with
          | some pwI =>
            simp only [hlpw] at h
            have hlpw' : (p.body.instantiateList fvsRev 1).lamPw = some pwI :=
              (lamPw_instantiateList_fvarChain hchain p.body 1).trans hlpw
            by_cases hpw : (p.bmeta.pw == pwI) = true
            · rw [if_pos hpw] at h
              cases hrec : inferLamTeleFastP prim fuel final limit baseDepth (k + 1) p.body
                  (.fvar (baseDepth + k) (p.ty.instantiateList fvsRev 0) :: fvsRev) with
              | error _ => simp only [hrec] at h; exact nomatch h
              | ok resBody =>
                simp only [hrec] at h
                obtain rfl := SilentM.ok.inj h
                obtain ⟨bt, hbt, hresBody⟩ :=
                  ih.inferLamTele baseDepth (k + 1) p.body _ resBody hlen' hchain' hfv.2 (by omega) hrec
                rw [Expr.instantiateList_cons fvsRev p.body _ 0] at hbt
                refine ⟨.forallE (p.ty.instantiateList fvsRev 0)
                  (bt.abstract1 (baseDepth + k) 0) p.bmeta, ?_, ?_⟩
                · rw [Expr.instantiateList]
                  exact .lam (btt := .bvar 0) (v := .zero)
                    (fun _ => ih.infer (baseDepth + k) _ sty hty)
                    (fun _ => whnfFast_soundP_ext hag hext hSC hprim hwty) hbt
                    (fun pw' h' => by rw [hlpw'] at h'; obtain rfl := Option.some.inj h'; exact eq_of_beq hpw)
                    (fun h' => by rw [hlpw'] at h'; exact nomatch h')
                    (fun h' => by rw [hlpw'] at h'; exact nomatch h')
                    (fun h' => by rw [hlpw'] at h'; exact nomatch h')
                · simp only [Expr.abstractRange, hdom, ← abstractRange_succ bt baseDepth k 0,
                    ← hresBody]
            · rw [if_neg hpw] at h; exact nomatch h
          | none =>
            simp only [hlpw] at h
            have hlpw' : (p.body.instantiateList fvsRev 1).lamPw = none :=
              (lamPw_instantiateList_fvarChain hchain p.body 1).trans hlpw
            rw [instantiateListClosedFO_eq p.body _ hchain'.allBVarClosed 0] at h
            cases hbt0 : inferFastP prim fuel final limit (baseDepth + k + 1)
                (p.body.instantiateList (.fvar (baseDepth + k) (p.ty.instantiateList fvsRev 0) :: fvsRev) 0) with
            | error _ => simp only [hbt0] at h; exact nomatch h
            | ok bt =>
              simp only [hbt0] at h
              rw [typeSortPWIdx_eq hag] at h
              cases hts : typeSortPW env.find? bt with
              | some pw =>
                simp only [hts] at h
                by_cases hpw : (pw == p.bmeta.pw) = true
                · rw [if_pos hpw, abstractRangeFO_eq] at h
                  obtain rfl := SilentM.ok.inj h
                  have hpwEq : pw = p.bmeta.pw := eq_of_beq hpw
                  subst hpwEq
                  have hbt := ih.infer (baseDepth + k + 1) _ bt hbt0
                  rw [Expr.instantiateList_cons fvsRev p.body _ 0] at hbt
                  refine ⟨.forallE (p.ty.instantiateList fvsRev 0)
                    (bt.abstract1 (baseDepth + k) 0) p.bmeta, ?_, ?_⟩
                  · rw [Expr.instantiateList]
                    exact .lamPW
                      (fun _ => ih.infer (baseDepth + k) _ sty hty)
                      (fun _ => whnfFast_soundP_ext hag hext hSC hprim hwty) hbt hlpw'
                      (hext.typeSortPW_mono bt hts)
                  · simp only [Expr.abstractRange, hdom, ← abstractRange_succ bt baseDepth k 0]
                · rw [if_neg hpw] at h; exact nomatch h
              | none =>
                simp only [hts] at h
                cases hbtt : inferIOFastP prim fuel final limit (baseDepth + k + 1) bt with
                | error _ => simp only [hbtt] at h; exact nomatch h
                | ok btt =>
                  simp only [hbtt] at h
                  cases hwb : whnfFastP prim fuel final limit (baseDepth + k + 1) btt with
                  | error _ => simp only [hwb] at h; exact nomatch h
                  | ok wb =>
                    simp only [hwb] at h
                    cases hsv : exprAsSort? wb with
                    | none => simp only [hsv] at h; exact nomatch h
                    | some vb =>
                      simp only [hsv] at h
                      have hwbS := exprAsSort?_eq_some hsv; subst hwbS
                      by_cases hpw : (Level.zeronessOf vb == p.bmeta.pw) = true
                      · rw [if_pos hpw, abstractRangeFO_eq] at h
                        obtain rfl := SilentM.ok.inj h
                        have hbt := ih.infer (baseDepth + k + 1) _ bt hbt0
                        rw [Expr.instantiateList_cons fvsRev p.body _ 0] at hbt
                        refine ⟨.forallE (p.ty.instantiateList fvsRev 0)
                          (bt.abstract1 (baseDepth + k) 0) p.bmeta, ?_, ?_⟩
                        · rw [Expr.instantiateList]
                          exact .lam
                            (fun _ => ih.infer (baseDepth + k) _ sty hty)
                            (fun _ => whnfFast_soundP_ext hag hext hSC hprim hwty) hbt
                            (fun _ h' => by rw [hlpw'] at h'; exact nomatch h')
                            (fun _ => inferIOFast_soundP_ext hag hext hSC hprim hbtt)
                            (fun _ => whnfFast_soundP_ext hag hext hSC hprim hwb)
                            (fun _ => eq_of_beq hpw)
                        · simp only [Expr.abstractRange, hdom, ← abstractRange_succ bt baseDepth k 0]
                      · rw [if_neg hpw] at h; exact nomatch h

private theorem inferFast_sound_allP_ext {prim : PrimEnable} {final : FinalTrie md} {limit : Nat}
    {env X : Env md} (hag : EnvAgree final limit env) (hext : EnvExtAssumed env X)
    (hSC : StoreClosed X) (hprim : PrimEnableValid prim X) :
    ∀ fuel : Nat, InferFastSoundExt prim final limit env X fuel
  | 0 =>
    { infer := fun _ _ _ h => by unfold inferFastP at h; exact nomatch h
      inferAppSpine := fun _ _ _ _ _ _ _ _ h => by unfold inferAppSpineFastP at h; exact nomatch h
      inferForallTele := fun _ _ _ _ _ h => by unfold inferForallTeleFastP at h; exact nomatch h
      inferLamTele := fun _ _ _ _ _ _ _ _ _ h => by unfold inferLamTeleFastP at h; exact nomatch h }
  | fuel + 1 =>
    let ih := inferFast_sound_allP_ext hag hext hSC hprim fuel
    { infer := step_inferFull_ext hag hext hSC hprim ih
      inferAppSpine := step_inferAppSpine_ext hag hext hSC hprim ih
      inferForallTele := step_inferForallTele_ext hag hext hSC hprim ih
      inferLamTele := step_inferLamTele_ext hag hext hSC hprim ih }

/-- Generalized soundness of `inferFastP` into `Rules.Infer X .full` under
`EnvExtAssumed env X` and `PrimEnableValid prim X`. -/
theorem inferFast_soundP_ext {prim : PrimEnable} {final : FinalTrie md} {limit : Nat}
    {env X : Env md} (hag : EnvAgree final limit env) (hext : EnvExtAssumed env X)
    (hSC : StoreClosed X) (hprim : PrimEnableValid prim X)
    {fuel d : Nat} {e t : Expr md}
    (h : inferFastP prim fuel final limit d e = .ok t) :
    Rules.Infer X .full d e t :=
  (inferFast_sound_allP_ext hag hext hSC hprim fuel).infer d e t h

/-! ## Section 3: Generalized `CoreFinal` soundness into enclosing `X` -/

private theorem primEnableValid_toEffective_ext {X : Env md} {ctx : FinalEnv md}
    (hprim : PrimEnableValid ctx.prim X) : PrimEnableValid ctx.effectivePrim X :=
  ⟨hprim.1, hprim.2.1, hprim.2.2⟩

theorem whnfCoreFinal_sound_ext_natOpt {env X : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    (hext : EnvExtAssumed env X) (hSCX : StoreClosed X)
    (hprim : PrimEnableValid ctx.prim X)
    {fuel d : Nat} {cheap : Bool} {e out : Expr md} (he : e.constsResolve env = true)
    (h : whnfCoreFinal fuel ctx d cheap e = .ok out) :
    Rules.Red X d e out ∧ out.constsResolve env = true := by
  obtain ⟨heq, hres⟩ := (coreFinal_sim hfa hwf hrc hnop fuel).whnfCore d cheap e he
  have hresOut := hres out h
  rw [heq] at h
  exact ⟨whnfCoreFast_soundP_ext (mkTrieOfEnv_agree env) hext hSCX
    (primEnableValid_toEffective_ext hprim) h, hresOut⟩

/-- Generalized soundness of `whnfCoreFinal` into `Rules.Red X` under `EnvExtAssumed env X`
and `PrimEnableValid ctx.prim X` (requiring NO `PrimEnableValid ctx.prim env`). -/
theorem whnfCoreFinal_sound_ext {env X : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hext : EnvExtAssumed env X) (hSCX : StoreClosed X)
    (hprim : PrimEnableValid ctx.prim X)
    {fuel d : Nat} {cheap : Bool} {e out : Expr md} (he : e.constsResolve env = true)
    (h : whnfCoreFinal fuel ctx d cheap e = .ok out) :
    Rules.Red X d e out ∧ out.constsResolve env = true :=
  whnfCoreFinal_sound_ext_natOpt hfa hwf hrc (fun _ => hnop) hext hSCX hprim he h

theorem whnfFinal_sound_ext_natOpt {env X : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    (hext : EnvExtAssumed env X) (hSCX : StoreClosed X)
    (hprim : PrimEnableValid ctx.prim X)
    {fuel d : Nat} {e out : Expr md} (he : e.constsResolve env = true)
    (h : whnfFinal fuel ctx d e = .ok out) :
    Rules.Red X d e out ∧ out.constsResolve env = true := by
  obtain ⟨heq, hres⟩ := (coreFinal_sim hfa hwf hrc hnop fuel).whnf d e he
  have hresOut := hres out h
  rw [heq] at h
  exact ⟨whnfFast_soundP_ext (mkTrieOfEnv_agree env) hext hSCX
    (primEnableValid_toEffective_ext hprim) h, hresOut⟩

/-- Generalized soundness of `whnfFinal` into `Rules.Red X` under `EnvExtAssumed env X`
and `PrimEnableValid ctx.prim X`. -/
theorem whnfFinal_sound_ext {env X : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hext : EnvExtAssumed env X) (hSCX : StoreClosed X)
    (hprim : PrimEnableValid ctx.prim X)
    {fuel d : Nat} {e out : Expr md} (he : e.constsResolve env = true)
    (h : whnfFinal fuel ctx d e = .ok out) :
    Rules.Red X d e out ∧ out.constsResolve env = true :=
  whnfFinal_sound_ext_natOpt hfa hwf hrc (fun _ => hnop) hext hSCX hprim he h

theorem inferIOFinal_sound_ext_natOpt {env X : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    (hext : EnvExtAssumed env X) (hSCX : StoreClosed X)
    (hprim : PrimEnableValid ctx.prim X)
    {fuel d : Nat} {e ty : Expr md} (he : e.constsResolve env = true)
    (h : inferIOFinal fuel ctx d e = .ok ty) :
    Rules.Infer X .io d e ty ∧ ty.constsResolve env = true := by
  obtain ⟨heq, hres⟩ := (coreFinal_sim hfa hwf hrc hnop fuel).inferIO d e he
  have hresTy := hres ty h
  rw [heq] at h
  exact ⟨inferIOFast_soundP_ext (mkTrieOfEnv_agree env) hext hSCX
    (primEnableValid_toEffective_ext hprim) h, hresTy⟩

/-- Generalized soundness of `inferIOFinal` into `Rules.Infer X .io` under `EnvExtAssumed env X`
and `PrimEnableValid ctx.prim X`. -/
theorem inferIOFinal_sound_ext {env X : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hext : EnvExtAssumed env X) (hSCX : StoreClosed X)
    (hprim : PrimEnableValid ctx.prim X)
    {fuel d : Nat} {e ty : Expr md} (he : e.constsResolve env = true)
    (h : inferIOFinal fuel ctx d e = .ok ty) :
    Rules.Infer X .io d e ty ∧ ty.constsResolve env = true :=
  inferIOFinal_sound_ext_natOpt hfa hwf hrc (fun _ => hnop) hext hSCX hprim he h

theorem inferFinal_sound_ext_natOpt {env X : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    (hext : EnvExtAssumed env X) (hSCX : StoreClosed X)
    (hprim : PrimEnableValid ctx.prim X)
    {fuel d : Nat} {e ty : Expr md} (he : e.constsResolve env = true)
    (h : inferFinal fuel ctx d e = .ok ty) :
    Rules.Infer X .full d e ty ∧ ty.constsResolve env = true := by
  obtain ⟨heq, hres⟩ := (inferFinal_sim hfa hwf hrc hnop fuel).infer d e he
  have hresTy := hres ty h
  rw [heq] at h
  exact ⟨inferFast_soundP_ext (mkTrieOfEnv_agree env) hext hSCX
    (primEnableValid_toEffective_ext hprim) h, hresTy⟩

/-- Generalized soundness of `inferFinal` into `Rules.Infer X .full` under `EnvExtAssumed env X`
and `PrimEnableValid ctx.prim X`. -/
theorem inferFinal_sound_ext {env X : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hext : EnvExtAssumed env X) (hSCX : StoreClosed X)
    (hprim : PrimEnableValid ctx.prim X)
    {fuel d : Nat} {e ty : Expr md} (he : e.constsResolve env = true)
    (h : inferFinal fuel ctx d e = .ok ty) :
    Rules.Infer X .full d e ty ∧ ty.constsResolve env = true :=
  inferFinal_sound_ext_natOpt hfa hwf hrc (fun _ => hnop) hext hSCX hprim he h

theorem isDefEqFinal_sound_ext_natOpt {env X : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    (hext : EnvExtAssumed env X) (hSCX : StoreClosed X)
    (hprim : PrimEnableValid ctx.prim X)
    {fuel d : Nat} {a b : Expr md}
    (ha : a.constsResolve env = true) (hb : b.constsResolve env = true)
    (h : isDefEqFinal fuel ctx d a b = .ok true) :
    Rules.DefEq X d a b := by
  have heq := (coreFinal_sim hfa hwf hrc hnop fuel).defeq d true a b ha hb
  unfold isDefEqFinal at h
  rw [heq] at h
  exact defeqFast_soundP_ext (mkTrieOfEnv_agree env) hext hSCX
    (primEnableValid_toEffective_ext hprim) h

/-- Generalized soundness of `isDefEqFinal` into `Rules.DefEq X` under `EnvExtAssumed env X`
and `PrimEnableValid ctx.prim X`. -/
theorem isDefEqFinal_sound_ext {env X : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hext : EnvExtAssumed env X) (hSCX : StoreClosed X)
    (hprim : PrimEnableValid ctx.prim X)
    {fuel d : Nat} {a b : Expr md}
    (ha : a.constsResolve env = true) (hb : b.constsResolve env = true)
    (h : isDefEqFinal fuel ctx d a b = .ok true) :
    Rules.DefEq X d a b :=
  isDefEqFinal_sound_ext_natOpt hfa hwf hrc (fun _ => hnop) hext hSCX hprim ha hb h

theorem ensureSortFinal_sound_ext_natOpt {env X : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    (hext : EnvExtAssumed env X) (hSCX : StoreClosed X)
    (hprim : PrimEnableValid ctx.prim X)
    {fuel d : Nat} {e : Expr md} {u : Level} (he : e.constsResolve env = true)
    (h : ensureSortFinal fuel ctx d e = .ok u) :
    Rules.Red X d e (.sort u) := by
  unfold ensureSortFinal at h
  cases hw : whnfFinal fuel ctx d e with
  | error _ => simp only [hw] at h; exact nomatch h
  | ok w =>
    simp only [hw] at h
    cases w with
    | sort u₀ =>
      dsimp only [exprAsSort?] at h
      obtain rfl := SilentM.ok.inj h
      exact (whnfFinal_sound_ext_natOpt hfa hwf hrc hnop hext hSCX hprim he hw).1
    | bvar _ | fvar _ _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => dsimp only [exprAsSort?] at h; exact nomatch h

/-- Generalized soundness of `ensureSortFinal` into `Rules.Red X d e (.sort u)` under
`EnvExtAssumed env X` and `PrimEnableValid ctx.prim X`. -/
theorem ensureSortFinal_sound_ext {env X : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hext : EnvExtAssumed env X) (hSCX : StoreClosed X)
    (hprim : PrimEnableValid ctx.prim X)
    {fuel d : Nat} {e : Expr md} {u : Level} (he : e.constsResolve env = true)
    (h : ensureSortFinal fuel ctx d e = .ok u) :
    Rules.Red X d e (.sort u) :=
  ensureSortFinal_sound_ext_natOpt hfa hwf hrc (fun _ => hnop) hext hSCX hprim he h

/-! ## Section 4: Generalized `CoreFastThmBlind` and `FinalCheck` soundness -/

theorem whnfCoreFinal_soundND_ext_natOpt {env X : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwfT : ctx.trie.WF) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    (hext : EnvExtAssumed env X) (hSCX : StoreClosed X)
    (hprimX : PrimEnableValidND ctx.prim X)
    {fuel d : Nat} {cheap : Bool} {e out : Expr md} (he : e.constsResolve env = true)
    (h : whnfCoreFinal fuel ctx d cheap e = .ok out) :
    Rules.RedND X d e out ∧ out.constsResolve env = true := by
  have htb := finalThmBlindEq_eraseOverlayCtx hfa hwfT
  rw [whnfCoreFinal_thmBlind htb] at h
  have ⟨hr, hres⟩ := whnfCoreFinal_sound_ext_natOpt (finalEnvAgree_eraseOverlayCtx hfa hwfT)
    hwf.eraseThmVals hrc.eraseThmVals (fun ho => (hnop (htb.natOps.trans ho)).eraseThmVals)
    hext.toEraseThmVals hSCX.eraseThmVals (by rw [← htb.prim]; exact hprimX)
    (by rw [Expr.constsResolve_eraseThmVals]; exact he) h
  rw [Expr.constsResolve_eraseThmVals] at hres
  exact ⟨hr, hres⟩

/-- Generalized theorem-value-blind (`Red.deltaThm`-free) soundness of `whnfCoreFinal` into
enclosing environment `X`, requiring `PrimEnableValidND ctx.prim X` only on `X` (never on `env`)
and allowing `env` to carry assumed `.axiomInfo` placeholders for `X`'s `.thmInfo` declarations
or omit `envB`'s certificate theorems. -/
theorem whnfCoreFinal_soundND_ext {env X : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwfT : ctx.trie.WF) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hext : EnvExtAssumed env X) (hSCX : StoreClosed X)
    (hprimX : PrimEnableValidND ctx.prim X)
    {fuel d : Nat} {cheap : Bool} {e out : Expr md} (he : e.constsResolve env = true)
    (h : whnfCoreFinal fuel ctx d cheap e = .ok out) :
    Rules.RedND X d e out ∧ out.constsResolve env = true :=
  whnfCoreFinal_soundND_ext_natOpt hfa hwfT hwf hrc (fun _ => hnop) hext hSCX hprimX he h

theorem whnfFinal_soundND_ext_natOpt {env X : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwfT : ctx.trie.WF) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    (hext : EnvExtAssumed env X) (hSCX : StoreClosed X)
    (hprimX : PrimEnableValidND ctx.prim X)
    {fuel d : Nat} {e out : Expr md} (he : e.constsResolve env = true)
    (h : whnfFinal fuel ctx d e = .ok out) :
    Rules.RedND X d e out ∧ out.constsResolve env = true := by
  have htb := finalThmBlindEq_eraseOverlayCtx hfa hwfT
  rw [whnfFinal_thmBlind htb] at h
  have ⟨hr, hres⟩ := whnfFinal_sound_ext_natOpt (finalEnvAgree_eraseOverlayCtx hfa hwfT)
    hwf.eraseThmVals hrc.eraseThmVals (fun ho => (hnop (htb.natOps.trans ho)).eraseThmVals)
    hext.toEraseThmVals hSCX.eraseThmVals (by rw [← htb.prim]; exact hprimX)
    (by rw [Expr.constsResolve_eraseThmVals]; exact he) h
  rw [Expr.constsResolve_eraseThmVals] at hres
  exact ⟨hr, hres⟩

/-- Generalized theorem-value-blind (`Red.deltaThm`-free) soundness of `whnfFinal` into `X`. -/
theorem whnfFinal_soundND_ext {env X : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwfT : ctx.trie.WF) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hext : EnvExtAssumed env X) (hSCX : StoreClosed X)
    (hprimX : PrimEnableValidND ctx.prim X)
    {fuel d : Nat} {e out : Expr md} (he : e.constsResolve env = true)
    (h : whnfFinal fuel ctx d e = .ok out) :
    Rules.RedND X d e out ∧ out.constsResolve env = true :=
  whnfFinal_soundND_ext_natOpt hfa hwfT hwf hrc (fun _ => hnop) hext hSCX hprimX he h

theorem inferIOFinal_soundND_ext_natOpt {env X : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwfT : ctx.trie.WF) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    (hext : EnvExtAssumed env X) (hSCX : StoreClosed X)
    (hprimX : PrimEnableValidND ctx.prim X)
    {fuel d : Nat} {e ty : Expr md} (he : e.constsResolve env = true)
    (h : inferIOFinal fuel ctx d e = .ok ty) :
    Rules.InferND X .io d e ty ∧ ty.constsResolve env = true := by
  have htb := finalThmBlindEq_eraseOverlayCtx hfa hwfT
  rw [inferIOFinal_thmBlind htb] at h
  have ⟨hi, hres⟩ := inferIOFinal_sound_ext_natOpt (finalEnvAgree_eraseOverlayCtx hfa hwfT)
    hwf.eraseThmVals hrc.eraseThmVals (fun ho => (hnop (htb.natOps.trans ho)).eraseThmVals)
    hext.toEraseThmVals hSCX.eraseThmVals (by rw [← htb.prim]; exact hprimX)
    (by rw [Expr.constsResolve_eraseThmVals]; exact he) h
  rw [Expr.constsResolve_eraseThmVals] at hres
  exact ⟨hi, hres⟩

/-- Generalized theorem-value-blind (`Red.deltaThm`-free) soundness of `inferIOFinal` into `X`. -/
theorem inferIOFinal_soundND_ext {env X : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwfT : ctx.trie.WF) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hext : EnvExtAssumed env X) (hSCX : StoreClosed X)
    (hprimX : PrimEnableValidND ctx.prim X)
    {fuel d : Nat} {e ty : Expr md} (he : e.constsResolve env = true)
    (h : inferIOFinal fuel ctx d e = .ok ty) :
    Rules.InferND X .io d e ty ∧ ty.constsResolve env = true :=
  inferIOFinal_soundND_ext_natOpt hfa hwfT hwf hrc (fun _ => hnop) hext hSCX hprimX he h

theorem inferFinal_soundND_ext_natOpt {env X : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwfT : ctx.trie.WF) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    (hext : EnvExtAssumed env X) (hSCX : StoreClosed X)
    (hprimX : PrimEnableValidND ctx.prim X)
    {fuel d : Nat} {e ty : Expr md} (he : e.constsResolve env = true)
    (h : inferFinal fuel ctx d e = .ok ty) :
    Rules.InferND X .full d e ty ∧ ty.constsResolve env = true := by
  have htb := finalThmBlindEq_eraseOverlayCtx hfa hwfT
  rw [inferFinal_thmBlind_eq htb] at h
  have ⟨hi, hres⟩ := inferFinal_sound_ext_natOpt (finalEnvAgree_eraseOverlayCtx hfa hwfT)
    hwf.eraseThmVals hrc.eraseThmVals (fun ho => (hnop (htb.natOps.trans ho)).eraseThmVals)
    hext.toEraseThmVals hSCX.eraseThmVals (by rw [← htb.prim]; exact hprimX)
    (by rw [Expr.constsResolve_eraseThmVals]; exact he) h
  rw [Expr.constsResolve_eraseThmVals] at hres
  exact ⟨hi, hres⟩

/-- Generalized theorem-value-blind (`Red.deltaThm`-free) soundness of `inferFinal` into `X`. -/
theorem inferFinal_soundND_ext {env X : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwfT : ctx.trie.WF) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hext : EnvExtAssumed env X) (hSCX : StoreClosed X)
    (hprimX : PrimEnableValidND ctx.prim X)
    {fuel d : Nat} {e ty : Expr md} (he : e.constsResolve env = true)
    (h : inferFinal fuel ctx d e = .ok ty) :
    Rules.InferND X .full d e ty ∧ ty.constsResolve env = true :=
  inferFinal_soundND_ext_natOpt hfa hwfT hwf hrc (fun _ => hnop) hext hSCX hprimX he h

theorem isDefEqFinal_soundND_ext_natOpt {env X : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwfT : ctx.trie.WF) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    (hext : EnvExtAssumed env X) (hSCX : StoreClosed X)
    (hprimX : PrimEnableValidND ctx.prim X)
    {fuel d : Nat} {a b : Expr md}
    (ha : a.constsResolve env = true) (hb : b.constsResolve env = true)
    (h : isDefEqFinal fuel ctx d a b = .ok true) :
    Rules.DefEqND X d a b := by
  have htb := finalThmBlindEq_eraseOverlayCtx hfa hwfT
  rw [isDefEqFinal_thmBlind htb] at h
  exact isDefEqFinal_sound_ext_natOpt (finalEnvAgree_eraseOverlayCtx hfa hwfT)
    hwf.eraseThmVals hrc.eraseThmVals (fun ho => (hnop (htb.natOps.trans ho)).eraseThmVals)
    hext.toEraseThmVals hSCX.eraseThmVals (by rw [← htb.prim]; exact hprimX)
    (by rw [Expr.constsResolve_eraseThmVals]; exact ha)
    (by rw [Expr.constsResolve_eraseThmVals]; exact hb) h

/-- Generalized theorem-value-blind (`Red.deltaThm`-free) soundness of `isDefEqFinal` into `X`. -/
theorem isDefEqFinal_soundND_ext {env X : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwfT : ctx.trie.WF) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hext : EnvExtAssumed env X) (hSCX : StoreClosed X)
    (hprimX : PrimEnableValidND ctx.prim X)
    {fuel d : Nat} {a b : Expr md}
    (ha : a.constsResolve env = true) (hb : b.constsResolve env = true)
    (h : isDefEqFinal fuel ctx d a b = .ok true) :
    Rules.DefEqND X d a b :=
  isDefEqFinal_soundND_ext_natOpt hfa hwfT hwf hrc (fun _ => hnop) hext hSCX hprimX ha hb h

theorem ensureSortFinal_soundND_ext_natOpt {env X : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwfT : ctx.trie.WF) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    (hext : EnvExtAssumed env X) (hSCX : StoreClosed X)
    (hprimX : PrimEnableValidND ctx.prim X)
    {fuel d : Nat} {e : Expr md} {u : Level} (he : e.constsResolve env = true)
    (h : ensureSortFinal fuel ctx d e = .ok u) :
    Rules.RedND X d e (.sort u) := by
  have htb := finalThmBlindEq_eraseOverlayCtx hfa hwfT
  rw [ensureSortFinal_thmBlind htb] at h
  exact ensureSortFinal_sound_ext_natOpt (finalEnvAgree_eraseOverlayCtx hfa hwfT)
    hwf.eraseThmVals hrc.eraseThmVals (fun ho => (hnop (htb.natOps.trans ho)).eraseThmVals)
    hext.toEraseThmVals hSCX.eraseThmVals (by rw [← htb.prim]; exact hprimX)
    (by rw [Expr.constsResolve_eraseThmVals]; exact he) h

/-- Generalized theorem-value-blind (`Red.deltaThm`-free) soundness of `ensureSortFinal` into `X`. -/
theorem ensureSortFinal_soundND_ext {env X : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwfT : ctx.trie.WF) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hext : EnvExtAssumed env X) (hSCX : StoreClosed X)
    (hprimX : PrimEnableValidND ctx.prim X)
    {fuel d : Nat} {e : Expr md} {u : Level} (he : e.constsResolve env = true)
    (h : ensureSortFinal fuel ctx d e = .ok u) :
    Rules.RedND X d e (.sort u) :=
  ensureSortFinal_soundND_ext_natOpt hfa hwfT hwf hrc (fun _ => hnop) hext hSCX hprimX he h

/-- Direct lift of `whnfFinal` into full `Rules.Red X` under `EnvExtAssumed env X` and
`PrimEnableValidND ctx.prim X`. -/
theorem whnfFinal_sound_assumed {env X : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwfT : ctx.trie.WF) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hext : EnvExtAssumed env X) (hSCX : StoreClosed X)
    (hprimX : PrimEnableValidND ctx.prim X)
    {fuel d : Nat} {e out : Expr md} (he : e.constsResolve env = true)
    (h : whnfFinal fuel ctx d e = .ok out) :
    Rules.Red X d e out :=
  Rules.redND_self (whnfFinal_soundND_ext hfa hwfT hwf hrc hnop hext hSCX hprimX he h).1

/-- Direct lift of `inferFinal` into full `Rules.Infer X .full` under `EnvExtAssumed env X` and
`PrimEnableValidND ctx.prim X`. -/
theorem inferFinal_sound_assumed {env X : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwfT : ctx.trie.WF) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hext : EnvExtAssumed env X) (hSCX : StoreClosed X)
    (hprimX : PrimEnableValidND ctx.prim X)
    {fuel d : Nat} {e ty : Expr md} (he : e.constsResolve env = true)
    (h : inferFinal fuel ctx d e = .ok ty) :
    Rules.Infer X .full d e ty :=
  Rules.inferND_self (inferFinal_soundND_ext hfa hwfT hwf hrc hnop hext hSCX hprimX he h).1

/-- Direct lift of `isDefEqFinal` into full `Rules.DefEq X` under `EnvExtAssumed env X` and
`PrimEnableValidND ctx.prim X`. -/
theorem isDefEqFinal_sound_assumed {env X : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwfT : ctx.trie.WF) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hext : EnvExtAssumed env X) (hSCX : StoreClosed X)
    (hprimX : PrimEnableValidND ctx.prim X)
    {fuel d : Nat} {a b : Expr md}
    (ha : a.constsResolve env = true) (hb : b.constsResolve env = true)
    (h : isDefEqFinal fuel ctx d a b = .ok true) :
    Rules.DefEq X d a b :=
  Rules.defEqND_self (isDefEqFinal_soundND_ext hfa hwfT hwf hrc hnop hext hSCX hprimX ha hb h)

/-- Direct lift of `ensureSortFinal` into full `Rules.Red X d e (.sort u)` under
`EnvExtAssumed env X` and `PrimEnableValidND ctx.prim X`. -/
theorem ensureSortFinal_sound_assumed {env X : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwfT : ctx.trie.WF) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hext : EnvExtAssumed env X) (hSCX : StoreClosed X)
    (hprimX : PrimEnableValidND ctx.prim X)
    {fuel d : Nat} {e : Expr md} {u : Level} (he : e.constsResolve env = true)
    (h : ensureSortFinal fuel ctx d e = .ok u) :
    Rules.Red X d e (.sort u) :=
  Rules.redND_self (ensureSortFinal_soundND_ext hfa hwfT hwf hrc hnop hext hSCX hprimX he h)

/-! ### Generalized `FinalCheck` declaration-step soundness (`rulesJNDIn X`) -/

/-- **`Red.deltaThm`-free judgement package evaluated in enclosing environment `X`**:
every environment-dependent reduction/inference/defeq judgement runs in `X.eraseThmVals`
(requiring `PrimEnableValidND ctx.prim X` only on `X`, never on the partial leaf `env`),
while annotations remain environment-free and stored theorem values are preserved verbatim. -/
def Semantics.rulesJNDIn (X : Env md) : Semantics.Judgements md where
  annot _env d e e' := Rules.Annot d e e'
  infer _env d e t := Rules.InferND X .full d e t
  defeq _env d a b := Rules.DefEqND X d a b
  sort _env d t u := Rules.RedND X d t (.sort u)
  isZero u := ∀ φ : LevelParam → Nat, Level.eval φ u = 0
  thmValue _ v' := v'

theorem judgeFrames_rulesJNDIn (X env : Env md) :
    Model.JudgeFrames (Semantics.rulesJNDIn X) env where
  annot_syntax := fun hann hf hb =>
    ⟨Expr.not_hasFvar_of_fvarsBelow_zero
        ((annot_wscoped hann (Expr.WScoped.of_not_hasFvar hf)).fvarsBelow),
      annot_bounded hann hb⟩
  annot_wscoped := fun hann hw => annot_wscoped hann hw
  annot_bounded := fun hann hb => annot_bounded hann hb
  annot_leaves := fun hann hw hb => annot_leaves hann hw hb

theorem checkConstantValFinal_rulesJNDIn_natOpt
    {ctx : FinalEnv md} {limit : Nat} {env X : Env md}
    (hfa : FinalEnvAgree env ctx) (hwfT : ctx.trie.WF) (hag : EnvAgree ctx.trie limit env)
    (hwf : EnvWF env) (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    (hext : EnvExtAssumed env X) (hSCX : StoreClosed X)
    (hprimX : PrimEnableValidND ctx.prim X)
    {fuel : Nat} {pre : Bool} {cv cv' : ConstantVal md}
    (h : checkConstantValFinal fuel pre ctx limit cv = .ok cv') :
    ∃ type', cv' = { cv with type := type' } ∧
      ConstantValRunJ (Semantics.rulesJNDIn X) env cv type' := by
  unfold checkConstantValFinal at h
  simp only [keyListContainsFO_eq, keyIsProjFnShapeFO_eq, natListNodupFO_eq,
    looseBVarsBoundedFO_eq, hasFvarFO_eq, exprAllLevelParamsDefinedFO_eq] at h
  rw [hag cv.name] at h
  by_cases hdup : (env.find? cv.name).isSome = true
  · rw [if_pos hdup] at h; exact nomatch h
  rw [if_neg hdup] at h
  have hnone : (env.find? cv.name).isNone = true := by
    cases hf : env.find? cv.name with
    | none => rfl
    | some _ => rw [hf] at hdup; exact absurd rfl hdup
  by_cases hres : reservedBasisNames.contains cv.name = true
  · rw [if_pos hres] at h; exact nomatch h
  rw [if_neg hres] at h
  have hresF : reservedBasisNames.contains cv.name = false := by
    cases hr : reservedBasisNames.contains cv.name with
    | false => rfl
    | true => exact absurd hr hres
  by_cases hpsh : cv.name.isProjFnShape = true
  · rw [if_pos hpsh] at h; exact nomatch h
  rw [if_neg hpsh] at h
  have hpshF : cv.name.isProjFnShape = false := by
    cases hp : cv.name.isProjFnShape with
    | false => rfl
    | true => exact absurd hp hpsh
  by_cases hnd : LevelParam.nodup cv.levelParams = true
  case neg => simp [hnd] at h
  simp only [hnd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hlb : cv.type.looseBVarsBounded 0 = true
  case neg => simp [hlb] at h
  simp only [hlb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hfv : cv.type.hasFvar = true
  · rw [if_pos hfv] at h; exact nomatch h
  rw [if_neg hfv] at h
  have hfvF : cv.type.hasFvar = false := by
    cases hf : cv.type.hasFvar with
    | false => rfl
    | true => exact absurd hf hfv
  rw [constsResolveIdx_eq hag] at h
  by_cases hcr0 : cv.type.constsResolve env = true
  case neg => simp [hcr0] at h
  simp only [hcr0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  cases hann : annotateFinal fuel ctx pre 0 cv.type with
  | error _ => simp only [hann] at h; exact nomatch h
  | ok type' =>
    simp only [hann] at h
    by_cases hlp : (type'.allLevelParamsDefined cv.levelParams &&
        cv.type.allLevelParamsDefined cv.levelParams) = true
    case neg => simp [hlp] at h
    simp only [hlp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨hlp2, _⟩ := Bool.and_eq_true _ _ |>.mp hlp
    obtain ⟨hAnnR, hcr⟩ := annotateFinal_sound_natOpt hfa hwf hrc hnop hcr0 hann
    cases hinf : inferFinal fuel ctx 0 type' with
    | error _ => simp only [hinf] at h; exact nomatch h
    | ok stype =>
      simp only [hinf] at h
      obtain ⟨hInfR, hstRes⟩ :=
        inferFinal_soundND_ext_natOpt hfa hwfT hwf hrc hnop hext hSCX hprimX hcr hinf
      cases hsort : ensureSortFinal fuel ctx 0 stype with
      | error _ => simp only [hsort] at h; exact nomatch h
      | ok u =>
        simp only [hsort] at h
        obtain rfl := SilentM.ok.inj h
        exact ⟨type', rfl, hnone, hresF, hpshF, hnd, hlb, hfvF,
          hAnnR, hlp2, hcr, stype, u, hInfR,
          ensureSortFinal_soundND_ext_natOpt hfa hwfT hwf hrc hnop hext hSCX hprimX hstRes hsort⟩

theorem checkConstantValFinal_rulesJNDIn
    {ctx : FinalEnv md} {limit : Nat} {env X : Env md}
    (hfa : FinalEnvAgree env ctx) (hwfT : ctx.trie.WF) (hag : EnvAgree ctx.trie limit env)
    (hwf : EnvWF env) (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hext : EnvExtAssumed env X) (hSCX : StoreClosed X)
    (hprimX : PrimEnableValidND ctx.prim X)
    {fuel : Nat} {pre : Bool} {cv cv' : ConstantVal md}
    (h : checkConstantValFinal fuel pre ctx limit cv = .ok cv') :
    ∃ type', cv' = { cv with type := type' } ∧
      ConstantValRunJ (Semantics.rulesJNDIn X) env cv type' :=
  checkConstantValFinal_rulesJNDIn_natOpt hfa hwfT hag hwf hrc (fun _ => hnop) hext hSCX hprimX h

theorem certifyNatEqsFinal_rulesJNDIn_natOpt
    {ctx : FinalEnv md} {env X : Env md}
    (hfa : FinalEnvAgree env ctx) (hwfT : ctx.trie.WF) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    (hext : EnvExtAssumed env X) (hSCX : StoreClosed X)
    (hprimX : PrimEnableValidND ctx.prim X) {fuel : Nat} :
    ∀ {eqs : List (Expr md × Expr md)},
      (∀ eq ∈ eqs, eq.1.constsResolve env = true ∧ eq.2.constsResolve env = true) →
      certifyNatEqsFinal fuel ctx eqs = .ok true →
      NatEqsRunJ (Semantics.rulesJNDIn X) env eqs
  | [], _, _ => fun _ h => nomatch h
  | eq :: rest, hres, h => by
    unfold certifyNatEqsFinal at h
    cases hde : isDefEqFinal fuel ctx 2 eq.1 eq.2 with
    | error _ => simp only [hde] at h; exact nomatch h
    | ok b =>
      simp only [hde] at h
      cases b with
      | false => exact nomatch h
      | true =>
        intro e he
        rcases List.mem_cons.mp he with heq | he'
        · rw [heq]
          obtain ⟨h1, h2⟩ := hres eq List.mem_cons_self
          exact isDefEqFinal_soundND_ext_natOpt hfa hwfT hwf hrc hnop hext hSCX hprimX h1 h2 hde
        · exact certifyNatEqsFinal_rulesJNDIn_natOpt hfa hwfT hwf hrc hnop hext hSCX hprimX
            (fun x hx => hres x (List.mem_cons_of_mem eq hx)) h e he'

theorem certifyNatEqsFinal_rulesJNDIn
    {ctx : FinalEnv md} {env X : Env md}
    (hfa : FinalEnvAgree env ctx) (hwfT : ctx.trie.WF) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hext : EnvExtAssumed env X) (hSCX : StoreClosed X)
    (hprimX : PrimEnableValidND ctx.prim X) {fuel : Nat}
    {eqs : List (Expr md × Expr md)}
    (hres : ∀ eq ∈ eqs, eq.1.constsResolve env = true ∧ eq.2.constsResolve env = true)
    (h : certifyNatEqsFinal fuel ctx eqs = .ok true) :
    NatEqsRunJ (Semantics.rulesJNDIn X) env eqs :=
  certifyNatEqsFinal_rulesJNDIn_natOpt hfa hwfT hwf hrc (fun _ => hnop) hext hSCX hprimX hres h

private theorem constsResolve_divModCertApplied_ext {env : Env md} {proofS : Expr md}
    {hyps : List (Expr md)} (hnat : natLitSupported env = true)
    (hp : proofS.constsResolve env = true)
    (hh : hyps.all (·.constsResolve env) = true) :
    (divModCertApplied proofS hyps).constsResolve env = true := by
  have hn : (env.find? natName).isSome = true := (constsResolve_natLit_of_supported hnat).1
  have hbase : (Expr.app (.app proofS (.fvar 0 (.const natName [])))
      (.fvar 1 (.const natName []))).constsResolve env = true := by
    simp only [Expr.constsResolve, hp, hn, Bool.and_self]
  unfold divModCertApplied
  cases hyps with
  | nil => exact hbase
  | cons h1 rest =>
    cases rest with
    | nil =>
      simp only [List.all_cons, List.all_nil, Bool.and_true] at hh
      simp only [Expr.constsResolve, hp, hn, hh, Bool.and_self]
    | cons h2 rest2 =>
      cases rest2 with
      | nil =>
        simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hh
        simp only [Expr.constsResolve, hp, hn, hh.1, hh.2, Bool.and_self]
      | cons _ _ => exact hbase

private theorem checkDivModAppliedFinal_rulesJNDIn
    {ctx : FinalEnv md} {env X : Env md}
    (hfa : FinalEnvAgree env ctx) (hwfT : ctx.trie.WF) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    (hext : EnvExtAssumed env X) (hSCX : StoreClosed X)
    (hprimX : PrimEnableValidND ctx.prim X)
    {fuel : Nat} {pre : Bool} {applied rhs : Expr md}
    (hAppRes : applied.constsResolve env = true) (hRhsRes : rhs.constsResolve env = true)
    (h : checkDivModAppliedFinal fuel pre ctx applied rhs = .ok true) :
    ∃ appliedA tp,
      (Semantics.rulesJNDIn X).annot env 4 applied appliedA ∧
      (Semantics.rulesJNDIn X).infer env 4 appliedA tp ∧
      (Semantics.rulesJNDIn X).defeq env 4 tp rhs := by
  unfold checkDivModAppliedFinal at h
  cases hann : annotateFinal fuel ctx pre 4 applied with
  | error _ => simp only [hann] at h; exact nomatch h
  | ok appliedA =>
    simp only [hann] at h
    obtain ⟨hAnnR, hAppARes⟩ := annotateFinal_sound_natOpt hfa hwf hrc hnop hAppRes hann
    cases hinf : inferFinal fuel ctx 4 appliedA with
    | error _ => simp only [hinf] at h; exact nomatch h
    | ok tp =>
      simp only [hinf] at h
      obtain ⟨hInfR, hTpRes⟩ :=
        inferFinal_soundND_ext_natOpt hfa hwfT hwf hrc hnop hext hSCX hprimX hAppARes hinf
      exact ⟨appliedA, tp, hAnnR, hInfR,
        isDefEqFinal_soundND_ext_natOpt hfa hwfT hwf hrc hnop hext hSCX hprimX hTpRes hRhsRes h⟩

theorem checkDivModCertsFinal_rulesJNDIn_natOpt
    {ctx : FinalEnv md} {limit : Nat} {env X : Env md}
    (hfa : FinalEnvAgree env ctx) (hwfT : ctx.trie.WF) (hag : EnvAgree ctx.trie limit env)
    (hwf : EnvWF env) (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    (hext : EnvExtAssumed env X) (hSCX : StoreClosed X)
    (hprimX : PrimEnableValidND ctx.prim X)
    {fuel : Nat} {pre : Bool} {c : Key md} {annVal : Expr md}
    (hnat : natLitSupported env = true) :
    ∀ {stmts : List (List (Expr md) × Expr md)} {proofs : List (Expr md)},
      checkDivModCertsFinal fuel pre ctx limit c annVal stmts proofs = .ok true →
      (stmts.zip proofs).all (fun p => divModCertGuard env c annVal p.1.1 p.1.2 p.2) = true ∧
      DivModCertsJ (Semantics.rulesJNDIn X) env c annVal stmts proofs
  | [], [], _ => ⟨rfl, .nil⟩
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | (hyps, eqE) :: srest, proof :: prest, h => by
    unfold checkDivModCertsFinal at h
    simp only [exprSubstConstAllFO_eq, exprSubstConst0FO_eq, substConst0List_eq,
      looseBVarsBoundedFO_eq, hasFvarFO_eq, exprAllLevelParamsDefinedFO_eq,
      constsResolveIdx_eq hag, allExprsResolveIdx_eq hag] at h
    have hgd :
        ((Expr.substConstAll c annVal proof).looseBVarsBounded 0 &&
          !(Expr.substConstAll c annVal proof).hasFvar &&
          (Expr.substConstAll c annVal proof).allLevelParamsDefined [] &&
          (Expr.substConstAll c annVal proof).constsResolve env &&
          (hyps.map (Expr.substConst0 c annVal)).all (·.constsResolve env) &&
          (Expr.substConst0 c annVal eqE).constsResolve env) =
        divModCertGuard env c annVal hyps eqE proof := rfl
    rw [hgd] at h
    by_cases hg : divModCertGuard env c annVal hyps eqE proof = true
    case neg => simp [hg] at h
    rw [if_pos hg] at h
    have hspRes : (Expr.substConstAll c annVal proof).constsResolve env = true := by
      unfold divModCertGuard at hg
      simp only [Bool.and_eq_true] at hg; exact hg.1.1.2
    have hhypsRes : (hyps.map (Expr.substConst0 c annVal)).all (·.constsResolve env) = true := by
      unfold divModCertGuard at hg
      simp only [Bool.and_eq_true] at hg; exact hg.1.2
    have hRhsRes : (Expr.substConst0 c annVal eqE).constsResolve env = true := by
      unfold divModCertGuard at hg
      simp only [Bool.and_eq_true] at hg; exact hg.2
    have hAppRes : (divModCertApplied (Expr.substConstAll c annVal proof)
        (hyps.map (Expr.substConst0 c annVal))).constsResolve env = true :=
      constsResolve_divModCertApplied_ext hnat hspRes hhypsRes
    split at h
    · exact nomatch h
    · rename_i ok hst
      cases ok with
      | false => exact nomatch h
      | true =>
        have hstep : ∃ appliedA tp,
            (Semantics.rulesJNDIn X).annot env 4
              (divModCertApplied (Expr.substConstAll c annVal proof)
                (hyps.map (Expr.substConst0 c annVal))) appliedA ∧
            (Semantics.rulesJNDIn X).infer env 4 appliedA tp ∧
            (Semantics.rulesJNDIn X).defeq env 4 tp (Expr.substConst0 c annVal eqE) := by
          cases ha1 : checkDivModAppliedFinal fuel pre ctx
              (divModCertApplied (Expr.substConstAll c annVal proof)
                (hyps.map (Expr.substConst0 c annVal)))
              (Expr.substConst0 c annVal eqE) with
          | error _ =>
            simp only [ha1] at hst
            by_cases hp : pre = true
            · rw [if_pos hp] at hst
              exact checkDivModAppliedFinal_rulesJNDIn hfa hwfT hwf hrc hnop hext hSCX hprimX
                hAppRes hRhsRes hst
            · rw [if_neg hp] at hst; exact nomatch hst
          | ok ok1 =>
            simp only [ha1] at hst
            cases ok1 with
            | true =>
              exact checkDivModAppliedFinal_rulesJNDIn hfa hwfT hwf hrc hnop hext hSCX hprimX
                hAppRes hRhsRes ha1
            | false =>
              dsimp only at hst
              by_cases hp : pre = true
              · rw [if_pos hp] at hst
                exact checkDivModAppliedFinal_rulesJNDIn hfa hwfT hwf hrc hnop hext hSCX hprimX
                  hAppRes hRhsRes hst
              · rw [if_neg hp] at hst; exact nomatch hst
        obtain ⟨appliedA, tp, hA, hI, hD⟩ := hstep
        obtain ⟨hrestG, hrestJ⟩ :=
          checkDivModCertsFinal_rulesJNDIn_natOpt hfa hwfT hag hwf hrc hnop hext hSCX hprimX hnat h
        exact ⟨by simp only [List.zip_cons_cons, List.all_cons, hg, hrestG, Bool.and_self],
          .cons hg hA hI hD hrestJ⟩

theorem checkDivModCertsFinal_rulesJNDIn
    {ctx : FinalEnv md} {limit : Nat} {env X : Env md}
    (hfa : FinalEnvAgree env ctx) (hwfT : ctx.trie.WF) (hag : EnvAgree ctx.trie limit env)
    (hwf : EnvWF env) (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hext : EnvExtAssumed env X) (hSCX : StoreClosed X)
    (hprimX : PrimEnableValidND ctx.prim X)
    {fuel : Nat} {pre : Bool} {c : Key md} {annVal : Expr md}
    (hnat : natLitSupported env = true)
    {stmts : List (List (Expr md) × Expr md)} {proofs : List (Expr md)}
    (h : checkDivModCertsFinal fuel pre ctx limit c annVal stmts proofs = .ok true) :
    (stmts.zip proofs).all (fun p => divModCertGuard env c annVal p.1.1 p.1.2 p.2) = true ∧
    DivModCertsJ (Semantics.rulesJNDIn X) env c annVal stmts proofs :=
  checkDivModCertsFinal_rulesJNDIn_natOpt hfa hwfT hag hwf hrc (fun _ => hnop) hext hSCX hprimX hnat h

/-- **Generalized per-declaration step soundness for `checkDeclTrieFinal` (`rulesJNDIn X`)**
with weakened `NatOpGuardInv` (vacuous when `ctx.natOps = false`). -/
theorem checkDeclTrieFinal_step_rulesJNDIn_natOpt
    {ctx ctx' : FinalEnv md} (hinv : FinalTrieInv ctx.trie) (hwfT : ctx.trie.WF)
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {limit limit' : Nat} {env env' X : Env md} {d : Declaration md}
    (hag : EnvAgree ctx.trie limit env) (hnla : NoLateAux ctx.trie limit)
    (hcaps : FinalCapsMatch ctx env) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    (hext : EnvExtAssumed env X) (hSCX : StoreClosed X)
    (hprimX : PrimEnableValidND ctx.prim X)
    (h : checkDeclTrieFinal fuel pre ev (ctx, limit, env) d = .ok (ctx', limit', env')) :
    ctx'.trie = ctx.trie ∧
    ctx'.prim = ctx.prim ∧
    limit ≤ limit' ∧
    EnvAgree ctx.trie limit' env' ∧
    FinalCapsMatch ctx' env' ∧
    RecCtorsResolved env' ∧
    PrimOpsPreserved ctx.prim env env' ∧
    (∀ (Y : Env md) (added : List (ConstantInfo md)),
      env' = ⟨added ++ env.consts⟩ → PrimOpsPreserved ctx.prim Y ⟨added ++ Y.consts⟩) ∧
    (env' = env ∨
     DeclRunJ (Semantics.rulesJNDIn X) (DeclUniformRunJ Semantics.rulesJND Rules.RedND env) env d env') := by
  have hfa : FinalEnvAgree env ctx := FinalEnvAgree.of_caps hinv hag hnla hcaps
  have hSC : StoreClosed env := StoreClosed.of_envWF hwf
  have hadded_cons : ∀ (ci : ConstantInfo md),
      (∀ Y : Env md, PrimOpsPreserved ctx.prim Y ⟨ci :: Y.consts⟩) →
      ∀ (Y : Env md) (added : List (ConstantInfo md)),
        (⟨ci :: env.consts⟩ : Env md) = ⟨added ++ env.consts⟩ →
        PrimOpsPreserved ctx.prim Y ⟨added ++ Y.consts⟩ := by
    intro ci hP Y added heq
    have hc : [ci] ++ env.consts = added ++ env.consts := congrArg Env.consts heq
    have hrev : env.consts.reverse ++ [ci].reverse = env.consts.reverse ++ added.reverse := by
      rw [← List.reverse_append, ← List.reverse_append, hc]
    have ha : [ci] = added := by
      simpa only [List.reverse_reverse] using congrArg List.reverse (List.append_cancel_left hrev)
    subst ha
    exact hP Y
  have hadded_refl : ∀ (Y : Env md) (added : List (ConstantInfo md)),
      env = ⟨added ++ env.consts⟩ → PrimOpsPreserved ctx.prim Y ⟨added ++ Y.consts⟩ := by
    intro Y added heq
    have hl := congrArg (fun e : Env md => e.consts.length) heq
    simp only [List.length_append] at hl
    have hnil : added = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    exact PrimOpsPreserved.refl ctx.prim Y
  have hadded_basis : ∀ {kind : BasisKind},
      DeclBasisRun env kind env' →
      ∀ (Y : Env md) (added : List (ConstantInfo md)),
        env' = ⟨added ++ env.consts⟩ → PrimOpsPreserved ctx.prim Y ⟨added ++ Y.consts⟩ := by
    intro kind hbr Y added heq
    obtain ⟨henv', _⟩ := basisInstallRun_eq hbr.2
    have hc : kind.declsA.reverse ++ env.consts = added ++ env.consts :=
      congrArg Env.consts (henv'.symm.trans heq)
    have hrev : env.consts.reverse ++ (kind.declsA.reverse).reverse =
        env.consts.reverse ++ added.reverse := by
      rw [← List.reverse_append, ← List.reverse_append, hc]
    have ha : kind.declsA.reverse = added := by
      simpa only [List.reverse_reverse] using congrArg List.reverse (List.append_cancel_left hrev)
    subst ha
    have hno : ∀ (c : ConstantInfo md), c ∈ (kind.declsA (md := md)).reverse →
        ∀ (k : Key md), (k ∈ intPrimOpNames ∨ k ∈ bitVecPrimOpNames ∨ k ∈ strPrimOpNames) → c.name ≠ k := by
      intro c hc k hk heqk
      have hres := basis_declsA_reserved kind c (List.mem_reverse.mp hc)
      cases c with
      | projInfo tbl =>
        have hpr : (projTableName tbl.structName).isProjFnShape = true :=
          Semantics.projTableName_isProjFnShape tbl.structName
        dsimp only [ConstantInfo.name, ConstantInfo.toConstantVal] at heqk
        rw [heqk] at hpr
        rcases hk with hi | hb | hs
        · simp only [intPrimOpNames, List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            exact nomatch hpr
        · simp only [bitVecPrimOpNames, List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl <;> exact nomatch hpr
        · simp only [strPrimOpNames, List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> exact nomatch hpr
      | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _ =>
        dsimp only at hres
        rw [heqk] at hres
        rcases hk with hi | hb | hs
        · simp only [intPrimOpNames, List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            exact nomatch hres
        · simp only [bitVecPrimOpNames, List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl <;> exact nomatch hres
        · simp only [strPrimOpNames, List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> exact nomatch hres
    refine ⟨fun _ k hk => EnvExt.find?_append_of_fresh (fun c hc => hno c hc k (Or.inl hk)),
      fun _ k hk => EnvExt.find?_append_of_fresh (fun c hc => hno c hc k (Or.inr (Or.inl hk))),
      fun _ k hk => EnvExt.find?_append_of_fresh (fun c hc => hno c hc k (Or.inr (Or.inr hk)))⟩
  unfold checkDeclTrieFinal at h
  by_cases hanc : declAnchorOkFO d = true
  case neg => simp [hanc] at h
  simp only [hanc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  simp only [keyListContainsFO_eq, evidenceDefeqOkFO_eq, natOpDepsFO_eq, natOpEquationsFO_eq,
    anchorMismatch?FO_eq, exprAllLevelParamsDefinedFO_eq, keyEqFO_eq, quotSoundAxiomCanonEqFO_eq,
    natListNodupFO_eq, basisPinHitFO_eq, indParamsOkFO_eq, constantInfoListEqFO_eq,
    quotPinHitFO_eq, keyIsCompilerTrustFO_eq, keyIsCompilerTrustAxiomFO_eq,
    keyIsCompilerTrustOpaqueFO_eq, keyIsTrustCompilerFO_eq,
    looseBVarsBoundedFO_eq, hasFvarFO_eq] at h
  cases d with
  | defnDecl cv value hint =>
    dsimp only at h
    by_cases hct : (cv.name.isCompilerTrust || (ctx.prim.any && keyIsEnabledPrimOpFO ctx.prim cv.name)) = true
    · rw [if_pos hct] at h; exact nomatch h
    rw [if_neg hct] at h
    have hnotPrim : ¬ (ctx.prim.any && keyIsEnabledPrimOpFO ctx.prim cv.name) = true :=
      fun hp => hct (Bool.or_eq_true _ _ |>.mpr (Or.inr hp))
    cases hccv : checkConstantValFinal fuel pre ctx limit cv with
    | error _ => simp only [hccv] at h; exact nomatch h
    | ok cv' =>
      simp only [hccv] at h
      obtain ⟨type', rfl, hcvJ⟩ :=
        checkConstantValFinal_rulesJNDIn_natOpt hfa hwfT hag hwf hrc hnop hext hSCX hprimX hccv
      have htypeRes : type'.constsResolve env = true := hcvJ.2.2.2.2.2.2.2.2.1
      cases hdef : checkDefnValFinal fuel pre ctx limit env
          { cv with type := type' } value hint with
      | error _ => simp only [hdef] at h; exact nomatch h
      | ok res =>
        obtain ⟨ctx2, limit2, env2, value'⟩ := res
        simp only [hdef] at h
        unfold checkDefnValFinal at hdef
        simp only [looseBVarsBoundedFO_eq, hasFvarFO_eq, exprAllLevelParamsDefinedFO_eq] at hdef
        by_cases hlbv : value.looseBVarsBounded 0 = true
        case neg => simp [hlbv] at hdef
        simp only [hlbv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdef
        by_cases hfvv : value.hasFvar = true
        · rw [if_pos hfvv] at hdef; exact nomatch hdef
        rw [if_neg hfvv] at hdef
        have hfvvF : value.hasFvar = false := by
          cases hf : value.hasFvar with
          | false => rfl
          | true => exact absurd hf hfvv
        rw [constsResolveIdx_eq hag] at hdef
        by_cases hcr0 : value.constsResolve env = true
        case neg => simp [hcr0] at hdef
        simp only [hcr0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdef
        cases hannv : annotateFinal fuel ctx pre 0 value with
        | error _ => simp only [hannv] at hdef; exact nomatch hdef
        | ok jv =>
          simp only [hannv] at hdef
          by_cases hlpv : (jv.allLevelParamsDefined cv.levelParams &&
              value.allLevelParamsDefined cv.levelParams) = true
          case neg => simp [hlpv] at hdef
          simp only [hlpv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdef
          obtain ⟨hlpv2, _⟩ := Bool.and_eq_true _ _ |>.mp hlpv
          obtain ⟨hAnnV, hcrv⟩ := annotateFinal_sound_natOpt hfa hwf hrc hnop hcr0 hannv
          cases hinfv : inferFinal fuel ctx 0 jv with
          | error _ => simp only [hinfv] at hdef; exact nomatch hdef
          | ok vtype =>
            simp only [hinfv] at hdef
            obtain ⟨hInfV, hvtyRes⟩ :=
              inferFinal_soundND_ext_natOpt hfa hwfT hwf hrc hnop hext hSCX hprimX hcrv hinfv
            cases hdev : isDefEqFinal fuel ctx 0 vtype type' with
            | error _ => simp only [hdev] at hdef; exact nomatch hdef
            | ok bde =>
              simp only [hdev] at hdef
              cases bde with
              | false => exact nomatch hdef
              | true =>
                cases hsl : slotAdvance? ctx.trie limit
                    (.defnInfo { cv with type := type' } jv hint) with
                | none => simp only [hsl] at hdef; exact nomatch hdef
                | some lim2 =>
                  simp only [hsl] at hdef
                  have hq := SilentM.ok.inj hdef
                  have hc2 : refreshFinalEnvCaps ctx lim2 = ctx2 := congrArg Prod.fst hq
                  have hl2 : lim2 = limit2 := congrArg (fun p => p.2.1) hq
                  have he2 : (⟨.defnInfo { cv with type := type' } jv hint :: env.consts⟩ : Env md) = env2 :=
                    congrArg (fun p => p.2.2.1) hq
                  have hv2 : jv = value' := congrArg (fun p => p.2.2.2) hq
                  subst hc2; subst hl2; subst he2; subst hv2
                  have hsucc := slotAdvance?_eq_succ hsl
                  subst hsucc
                  obtain ⟨_, hag2⟩ := hag.step_slot hinv hsl
                  obtain ⟨htrie2, hcaps2⟩ := FinalCapsMatch.refresh hag hag2 (Nat.le_succ limit) hcaps
                  have hrc2 : RecCtorsResolved ⟨.defnInfo { cv with type := type' } jv hint :: env.consts⟩ :=
                    hrc.cons_nonRec (fun _ _ _ _ h0 => nomatch h0)
                  have hpres2 : PrimOpsPreserved ctx.prim env ⟨.defnInfo { cv with type := type' } jv hint :: env.consts⟩ :=
                    PrimOpsPreserved.cons_of_guard (ci := .defnInfo { cv with type := type' } jv hint) hnotPrim
                  have hpresAll : ∀ Y added,
                      (⟨.defnInfo { cv with type := type' } jv hint :: env.consts⟩ : Env md) = ⟨added ++ env.consts⟩ →
                      PrimOpsPreserved ctx.prim Y ⟨added ++ Y.consts⟩ :=
                    hadded_cons (.defnInfo { cv with type := type' } jv hint)
                      (fun _ => PrimOpsPreserved.cons_of_guard (ci := .defnInfo { cv with type := type' } jv hint) hnotPrim)
                  have hvfJ : ValueFrontRunJ (Semantics.rulesJNDIn X) env cv value type' jv :=
                    ⟨hlbv, hfvvF, hAnnV, hlpv2, hcrv, vtype, hInfV,
                      isDefEqFinal_soundND_ext_natOpt hfa hwfT hwf hrc hnop hext hSCX hprimX hvtyRes htypeRes hdev⟩
                  have hnat :
                      (natOpNames.contains cv.name = true →
                        natOpGuard ⟨.defnInfo { cv with type := type' } jv hint :: env.consts⟩ cv.name = true ∧
                        (natOpDeps cv.name).all
                          (natOpStoredOk ⟨.defnInfo { cv with type := type' } jv hint :: env.consts⟩) = true ∧
                        NatEqsRunJ (Semantics.rulesJNDIn X) env
                          ((natOpEquations 0 cv.name).map fun eq =>
                            (Expr.substConst0 cv.name jv eq.1,
                             Expr.substConst0 cv.name jv eq.2))) ∧
                      ((if natDivModNames.contains cv.name then
                        match checkDivModEvidenceFinal fuel pre ev ctx limit (limit + 1)
                            cv.name jv with
                        | .ok _ => .ok (refreshFinalEnvCaps ctx (limit + 1), limit + 1,
                            ⟨.defnInfo { cv with type := type' } jv hint :: env.consts⟩)
                        | .error _ => .error ()
                      else .ok (refreshFinalEnvCaps ctx (limit + 1), limit + 1,
                          ⟨.defnInfo { cv with type := type' } jv hint :: env.consts⟩)) :
                        SilentM md (FinalEnv md × Nat × Env md)) =
                        .ok (ctx', limit', env') := by
                    by_cases hno : natOpNames.contains cv.name = true
                    · rw [if_pos hno] at h
                      by_cases hev : evidenceDefeqOk ev cv.name = true
                      case neg => simp [hev] at h
                      simp only [hev, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                      rw [natOpGuardIdx_eq hag2, allNatOpStoredOkIdx_eq hag2, substNatOpEqs_eq] at h
                      by_cases hg : (natOpGuard ⟨.defnInfo { cv with type := type' } jv hint :: env.consts⟩ cv.name &&
                          (natOpDeps cv.name).all
                            (natOpStoredOk ⟨.defnInfo { cv with type := type' } jv hint :: env.consts⟩)) = true
                      case neg => simp [hg] at h
                      simp only [hg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                      obtain ⟨hg1, hg2⟩ := Bool.and_eq_true _ _ |>.mp hg
                      by_cases heqr : allNatOpEqsResolveIdx ctx.trie limit
                          ((natOpEquations 0 cv.name).map fun eq =>
                            (Expr.substConst0 cv.name jv eq.1,
                             Expr.substConst0 cv.name jv eq.2)) = true
                      case neg => simp [heqr] at h
                      simp only [heqr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                      cases hcert : certifyNatEqsFinal fuel ctx
                          ((natOpEquations 0 cv.name).map fun eq =>
                            (Expr.substConst0 cv.name jv eq.1,
                             Expr.substConst0 cv.name jv eq.2)) with
                      | error _ => simp only [hcert] at h; exact nomatch h
                      | ok okB =>
                        simp only [hcert] at h
                        cases okB with
                        | false => exact nomatch h
                        | true =>
                          exact ⟨fun _ => ⟨hg1, hg2,
                            certifyNatEqsFinal_rulesJNDIn_natOpt hfa hwfT hwf hrc hnop hext hSCX hprimX
                              (allNatOpEqsResolveIdx_spec hag heqr) hcert⟩, h⟩
                    · rw [if_neg hno] at h
                      exact ⟨fun hc => absurd hc hno, h⟩
                  obtain ⟨hnatJ, hdiv⟩ := hnat
                  by_cases hdm : natDivModNames.contains cv.name = true
                  · rw [if_pos hdm] at hdiv
                    cases hde2 : checkDivModEvidenceFinal fuel pre ev ctx limit (limit + 1)
                        cv.name jv with
                    | error _ => simp only [hde2] at hdiv; exact nomatch hdiv
                    | ok u =>
                      cases u; simp only [hde2] at hdiv
                      have ht := SilentM.ok.inj hdiv
                      have hcEq : refreshFinalEnvCaps ctx (limit + 1) = ctx' := congrArg Prod.fst ht
                      have hlEq : limit + 1 = limit' := congrArg (fun p => p.2.1) ht
                      have heEq : (⟨.defnInfo { cv with type := type' } jv hint :: env.consts⟩ : Env md) = env' :=
                        congrArg (fun p => p.2.2) ht
                      subst hcEq; subst hlEq; subst heEq
                      refine ⟨htrie2, refreshFinalEnvCaps_prim ctx (limit + 1), Nat.le_succ limit,
                        hag2, hcaps2, hrc2, hpres2, hpresAll,
                        Or.inr ⟨type', jv, hcvJ, hvfJ, rfl, hnatJ, fun _ => ?_⟩⟩
                      unfold checkDivModEvidenceFinal at hde2
                      simp only [evidenceProofsFO_eq, divModCertStmtsFO_eq] at hde2
                      rw [hcaps.1, divModEnvGuardIdx_eq hag2] at hde2
                      by_cases hdg : (natLitSupported env && divModEnvGuard
                          ⟨.defnInfo { cv with type := type' } jv hint :: env.consts⟩ cv.name) = true
                      case neg => simp [hdg] at hde2
                      rw [if_pos hdg] at hde2
                      obtain ⟨hnatEnv, hdg'⟩ := (Bool.and_eq_true _ _).mp hdg
                      cases hp : evidenceProofs ev cv.name with
                      | none => simp only [hp] at hde2; exact nomatch hde2
                      | some proofs =>
                        simp only [hp] at hde2
                        cases hcs : checkDivModCertsFinal fuel pre ctx limit cv.name jv
                            (divModCertStmts cv.name) proofs with
                        | error _ => simp only [hcs] at hde2; exact nomatch hde2
                        | ok okc =>
                          simp only [hcs] at hde2
                          cases okc with
                          | false => exact nomatch hde2
                          | true =>
                            obtain ⟨hcg, hcj⟩ :=
                              checkDivModCertsFinal_rulesJNDIn_natOpt hfa hwfT hag hwf hrc hnop hext
                                hSCX hprimX hnatEnv hcs
                            exact ⟨hdg', proofs, hcg, hcj⟩
                  · rw [if_neg hdm] at hdiv
                    have ht := SilentM.ok.inj hdiv
                    have hcEq : refreshFinalEnvCaps ctx (limit + 1) = ctx' := congrArg Prod.fst ht
                    have hlEq : limit + 1 = limit' := congrArg (fun p => p.2.1) ht
                    have heEq : (⟨.defnInfo { cv with type := type' } jv hint :: env.consts⟩ : Env md) = env' :=
                      congrArg (fun p => p.2.2) ht
                    subst hcEq; subst hlEq; subst heEq
                    exact ⟨htrie2, refreshFinalEnvCaps_prim ctx (limit + 1), Nat.le_succ limit,
                      hag2, hcaps2, hrc2, hpres2, hpresAll,
                      Or.inr ⟨type', jv, hcvJ, hvfJ, rfl, hnatJ, fun hc => absurd hc hdm⟩⟩
  | thmDecl cv value =>
    dsimp only at h
    by_cases hct : (cv.name.isCompilerTrust || (ctx.prim.any && keyIsEnabledPrimOpFO ctx.prim cv.name)) = true
    · rw [if_pos hct] at h; exact nomatch h
    rw [if_neg hct] at h
    have hnotPrim : ¬ (ctx.prim.any && keyIsEnabledPrimOpFO ctx.prim cv.name) = true :=
      fun hp => hct (Bool.or_eq_true _ _ |>.mpr (Or.inr hp))
    cases hccv : checkConstantValFinal fuel pre ctx limit cv with
    | error _ => simp only [hccv] at h; exact nomatch h
    | ok cv' =>
      simp only [hccv] at h
      obtain ⟨type', rfl, hcvJ⟩ :=
        checkConstantValFinal_rulesJNDIn_natOpt hfa hwfT hag hwf hrc hnop hext hSCX hprimX hccv
      have htypeRes : type'.constsResolve env = true := hcvJ.2.2.2.2.2.2.2.2.1
      unfold checkThmValFinal at h
      simp only [looseBVarsBoundedFO_eq, hasFvarFO_eq, exprAllLevelParamsDefinedFO_eq] at h
      cases hst : inferFinal fuel ctx 0 type' with
      | error _ => simp only [hst] at h; exact nomatch h
      | ok stype =>
        simp only [hst] at h
        obtain ⟨hStR, hstRes⟩ :=
          inferFinal_soundND_ext_natOpt hfa hwfT hwf hrc hnop hext hSCX hprimX htypeRes hst
        cases hsort : ensureSortFinal fuel ctx 0 stype with
        | error _ => simp only [hsort] at h; exact nomatch h
        | ok u =>
          simp only [hsort] at h
          by_cases hz0 : Level.isAlwaysZero u = true
          case neg => simp [hz0] at h
          case pos =>
            simp only [hz0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hlbv : value.looseBVarsBounded 0 = true
            case neg => simp [hlbv] at h
            simp only [hlbv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hfvv : value.hasFvar = true
            · rw [if_pos hfvv] at h; exact nomatch h
            rw [if_neg hfvv] at h
            have hfvvF : value.hasFvar = false := by
              cases hf : value.hasFvar with
              | false => rfl
              | true => exact absurd hf hfvv
            rw [constsResolveIdx_eq hag] at h
            by_cases hcr0 : value.constsResolve env = true
            case neg => simp [hcr0] at h
            simp only [hcr0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            cases hannv : annotateFinal fuel ctx pre 0 value with
            | error _ => simp only [hannv] at h; exact nomatch h
            | ok jv =>
              simp only [hannv] at h
              by_cases hlpv : (jv.allLevelParamsDefined cv.levelParams &&
                  value.allLevelParamsDefined cv.levelParams) = true
              case neg => simp [hlpv] at h
              simp only [hlpv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
              obtain ⟨hlpv2, _⟩ := Bool.and_eq_true _ _ |>.mp hlpv
              obtain ⟨hAnnV, hcrv⟩ := annotateFinal_sound_natOpt hfa hwf hrc hnop hcr0 hannv
              cases hinfv : inferFinal fuel ctx 0 jv with
              | error _ => simp only [hinfv] at h; exact nomatch h
              | ok vtype =>
                simp only [hinfv] at h
                obtain ⟨hInfV, hvtyRes⟩ :=
                  inferFinal_soundND_ext_natOpt hfa hwfT hwf hrc hnop hext hSCX hprimX hcrv hinfv
                cases hdev : isDefEqFinal fuel ctx 0 vtype type' with
                | error _ => simp only [hdev] at h; exact nomatch h
                | ok bde =>
                  simp only [hdev] at h
                  cases bde with
                  | false => exact nomatch h
                  | true =>
                    cases hsl : slotAdvance? ctx.trie limit
                        (.thmInfo { cv with type := type' } jv) with
                    | none => simp only [hsl] at h; exact nomatch h
                    | some lim' =>
                      simp only [hsl] at h
                      have ht := SilentM.ok.inj h
                      have hcEq : refreshFinalEnvCaps ctx lim' = ctx' := congrArg Prod.fst ht
                      have hlEq : lim' = limit' := congrArg (fun p => p.2.1) ht
                      have heEq : (⟨.thmInfo { cv with type := type' } jv :: env.consts⟩ : Env md) = env' :=
                        congrArg (fun p => p.2.2) ht
                      subst hcEq; subst hlEq; subst heEq
                      have hsucc := slotAdvance?_eq_succ hsl
                      subst hsucc
                      obtain ⟨_, hag'⟩ := hag.step_slot hinv hsl
                      obtain ⟨htrie', hcaps'⟩ :=
                        FinalCapsMatch.refresh hag hag' (Nat.le_succ limit) hcaps
                      have hrc' : RecCtorsResolved ⟨.thmInfo { cv with type := type' } jv :: env.consts⟩ :=
                        hrc.cons_nonRec (fun _ _ _ _ h0 => nomatch h0)
                      have hpres' : PrimOpsPreserved ctx.prim env ⟨.thmInfo { cv with type := type' } jv :: env.consts⟩ :=
                        PrimOpsPreserved.cons_of_guard (ci := .thmInfo { cv with type := type' } jv) hnotPrim
                      refine ⟨htrie', refreshFinalEnvCaps_prim ctx (limit + 1), Nat.le_succ limit,
                        hag', hcaps', hrc', hpres',
                        hadded_cons (.thmInfo { cv with type := type' } jv)
                          (fun _ => PrimOpsPreserved.cons_of_guard (ci := .thmInfo { cv with type := type' } jv) hnotPrim),
                        Or.inr ⟨type', jv, hcvJ,
                          ⟨stype, u, hStR,
                            ensureSortFinal_soundND_ext_natOpt hfa hwfT hwf hrc hnop hext hSCX hprimX hstRes hsort,
                            Level.isAlwaysZero_sound hz0⟩,
                          ⟨hlbv, hfvvF, hAnnV, hlpv2, hcrv, vtype, hInfV,
                            isDefEqFinal_soundND_ext_natOpt hfa hwfT hwf hrc hnop hext hSCX hprimX hvtyRes htypeRes hdev⟩,
                          rfl⟩⟩
  | opaqueDecl cv value =>
    dsimp only at h
    by_cases hct : cv.name.isCompilerTrustOpaque = true
    · rw [if_pos hct] at h
      by_cases hpin : (anchorMismatch? cv).isNone = true
      case neg => rw [if_neg hpin] at h; exact nomatch h
      rw [if_pos hpin, hag cv.name] at h
      by_cases hdup : (env.find? cv.name).isSome = true
      · rw [if_pos hdup] at h; exact nomatch h
      rw [if_neg hdup] at h
      by_cases hlb : value.looseBVarsBounded 0 = true
      case neg => simp [hlb] at h
      simp only [hlb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hfv : value.hasFvar = true
      · rw [if_pos hfv] at h; exact nomatch h
      rw [if_neg hfv] at h
      by_cases hlp : value.allLevelParamsDefined cv.levelParams = true
      case neg => simp [hlp] at h
      simp only [hlp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases hccv : checkConstantValFinal fuel pre ctx limit cv with
      | error _ => simp only [hccv] at h; exact nomatch h
      | ok _ =>
        simp only [hccv] at h
        have ht := SilentM.ok.inj h
        have hcEq : ctx = ctx' := congrArg Prod.fst ht
        have hlEq : limit = limit' := congrArg (fun p => p.2.1) ht
        have heEq : env = env' := congrArg (fun p => p.2.2) ht
        subst hcEq; subst hlEq; subst heEq
        exact ⟨rfl, rfl, Nat.le_refl _, hag, hcaps, hrc, PrimOpsPreserved.refl ctx.prim env,
          hadded_refl, Or.inl rfl⟩
    · rw [if_neg hct] at h
      by_cases hcta : (cv.name.isCompilerTrustAxiom || (ctx.prim.any && keyIsEnabledPrimOpFO ctx.prim cv.name)) = true
      · rw [if_pos hcta] at h; exact nomatch h
      rw [if_neg hcta] at h
      have hnotPrim : ¬ (ctx.prim.any && keyIsEnabledPrimOpFO ctx.prim cv.name) = true :=
        fun hp => hcta (Bool.or_eq_true _ _ |>.mpr (Or.inr hp))
      cases hccv : checkConstantValFinal fuel pre ctx limit cv with
      | error _ => simp only [hccv] at h; exact nomatch h
      | ok cv' =>
        simp only [hccv] at h
        obtain ⟨type', rfl, hcvJ⟩ :=
          checkConstantValFinal_rulesJNDIn_natOpt hfa hwfT hag hwf hrc hnop hext hSCX hprimX hccv
        have htypeRes : type'.constsResolve env = true := hcvJ.2.2.2.2.2.2.2.2.1
        unfold checkOpaqueValFinal at h
        simp only [looseBVarsBoundedFO_eq, hasFvarFO_eq, exprAllLevelParamsDefinedFO_eq] at h
        by_cases hlbv : value.looseBVarsBounded 0 = true
        case neg => simp [hlbv] at h
        simp only [hlbv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hfvv : value.hasFvar = true
        · rw [if_pos hfvv] at h; exact nomatch h
        rw [if_neg hfvv] at h
        have hfvvF : value.hasFvar = false := by
          cases hf : value.hasFvar with
          | false => rfl
          | true => exact absurd hf hfvv
        rw [constsResolveIdx_eq hag] at h
        by_cases hcr0 : value.constsResolve env = true
        case neg => simp [hcr0] at h
        simp only [hcr0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        cases hannv : annotateFinal fuel ctx pre 0 value with
        | error _ => simp only [hannv] at h; exact nomatch h
        | ok jv =>
          simp only [hannv] at h
          by_cases hlpv : (jv.allLevelParamsDefined cv.levelParams &&
              value.allLevelParamsDefined cv.levelParams) = true
          case neg => simp [hlpv] at h
          simp only [hlpv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨hlpv2, _⟩ := Bool.and_eq_true _ _ |>.mp hlpv
          obtain ⟨hAnnV, hcrv⟩ := annotateFinal_sound_natOpt hfa hwf hrc hnop hcr0 hannv
          cases hinfv : inferFinal fuel ctx 0 jv with
          | error _ => simp only [hinfv] at h; exact nomatch h
          | ok vtype =>
            simp only [hinfv] at h
            obtain ⟨hInfV, hvtyRes⟩ :=
              inferFinal_soundND_ext_natOpt hfa hwfT hwf hrc hnop hext hSCX hprimX hcrv hinfv
            cases hdev : isDefEqFinal fuel ctx 0 vtype type' with
            | error _ => simp only [hdev] at h; exact nomatch h
            | ok bde =>
              simp only [hdev] at h
              cases bde with
              | false => exact nomatch h
              | true =>
                cases hsl : slotAdvance? ctx.trie limit (.axiomInfo { cv with type := type' }) with
                | none => simp only [hsl] at h; exact nomatch h
                | some lim' =>
                  simp only [hsl] at h
                  have ht := SilentM.ok.inj h
                  have hcEq : refreshFinalEnvCaps ctx lim' = ctx' := congrArg Prod.fst ht
                  have hlEq : lim' = limit' := congrArg (fun p => p.2.1) ht
                  have heEq : (⟨.axiomInfo { cv with type := type' } :: env.consts⟩ : Env md) = env' :=
                    congrArg (fun p => p.2.2) ht
                  subst hcEq; subst hlEq; subst heEq
                  have hsucc := slotAdvance?_eq_succ hsl
                  subst hsucc
                  obtain ⟨_, hag'⟩ := hag.step_slot hinv hsl
                  obtain ⟨htrie', hcaps'⟩ :=
                    FinalCapsMatch.refresh hag hag' (Nat.le_succ limit) hcaps
                  have hrc' : RecCtorsResolved ⟨.axiomInfo { cv with type := type' } :: env.consts⟩ :=
                    hrc.cons_nonRec (fun _ _ _ _ h0 => nomatch h0)
                  have hpres' : PrimOpsPreserved ctx.prim env ⟨.axiomInfo { cv with type := type' } :: env.consts⟩ :=
                    PrimOpsPreserved.cons_of_guard (ci := .axiomInfo { cv with type := type' }) hnotPrim
                  exact ⟨htrie', refreshFinalEnvCaps_prim ctx (limit + 1), Nat.le_succ limit,
                    hag', hcaps', hrc', hpres',
                    hadded_cons (.axiomInfo { cv with type := type' })
                      (fun _ => PrimOpsPreserved.cons_of_guard (ci := .axiomInfo { cv with type := type' }) hnotPrim),
                    Or.inr ⟨type', jv, hcvJ,
                      ⟨hlbv, hfvvF, hAnnV, hlpv2, hcrv, vtype, hInfV,
                        isDefEqFinal_soundND_ext_natOpt hfa hwfT hwf hrc hnop hext hSCX hprimX hvtyRes htypeRes hdev⟩,
                      rfl⟩⟩
  | axiomDecl cv =>
    dsimp only at h
    by_cases hqs : (cv.name == quotSoundName) = true
    · rw [if_pos hqs] at h
      by_cases hpin : ConstantInfo.canonEq (.axiomInfo cv)
          (quotBasis.getD 4 (.axiomInfo default)) = true
      · rw [if_pos hpin] at h
        have ht := SilentM.ok.inj h
        have hcEq : ctx = ctx' := congrArg Prod.fst ht
        have hlEq : limit = limit' := congrArg (fun p => p.2.1) ht
        have heEq : env = env' := congrArg (fun p => p.2.2) ht
        subst hcEq; subst hlEq; subst heEq
        exact ⟨rfl, rfl, Nat.le_refl _, hag, hcaps, hrc, PrimOpsPreserved.refl ctx.prim env,
          hadded_refl, Or.inl rfl⟩
      · rw [if_neg hpin] at h; exact nomatch h
    rw [if_neg hqs] at h
    by_cases hct : cv.name.isCompilerTrustAxiom = true
    · rw [if_pos hct] at h
      by_cases hpin : (anchorMismatch? cv).isNone = true
      case neg => rw [if_neg hpin] at h; exact nomatch h
      rw [if_pos hpin, hag cv.name] at h
      by_cases hdup : (env.find? cv.name).isSome = true
      · rw [if_pos hdup] at h; exact nomatch h
      rw [if_neg hdup] at h
      by_cases htc : cv.name.isTrustCompiler = true
      · rw [if_pos htc] at h
        cases hccv : checkConstantValFinal fuel pre ctx limit cv with
        | error _ => simp only [hccv] at h; exact nomatch h
        | ok _ =>
          simp only [hccv] at h
          have ht := SilentM.ok.inj h
          have hcEq : ctx = ctx' := congrArg Prod.fst ht
          have hlEq : limit = limit' := congrArg (fun p => p.2.1) ht
          have heEq : env = env' := congrArg (fun p => p.2.2) ht
          subst hcEq; subst hlEq; subst heEq
          exact ⟨rfl, rfl, Nat.le_refl _, hag, hcaps, hrc, PrimOpsPreserved.refl ctx.prim env,
            hadded_refl, Or.inl rfl⟩
      · rw [if_neg htc] at h
        by_cases hnd : LevelParam.nodup cv.levelParams = true
        case neg => simp [hnd] at h
        simp only [hnd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hlb : cv.type.looseBVarsBounded 0 = true
        case neg => simp [hlb] at h
        simp only [hlb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hfv : cv.type.hasFvar = true
        · rw [if_pos hfv] at h; exact nomatch h
        rw [if_neg hfv] at h
        by_cases hlp : cv.type.allLevelParamsDefined cv.levelParams = true
        case neg => simp [hlp] at h
        simp only [hlp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        have ht := SilentM.ok.inj h
        have hcEq : ctx = ctx' := congrArg Prod.fst ht
        have hlEq : limit = limit' := congrArg (fun p => p.2.1) ht
        have heEq : env = env' := congrArg (fun p => p.2.2) ht
        subst hcEq; subst hlEq; subst heEq
        exact ⟨rfl, rfl, Nat.le_refl _, hag, hcaps, hrc, PrimOpsPreserved.refl ctx.prim env,
          hadded_refl, Or.inl rfl⟩
    rw [if_neg hct] at h
    by_cases hcto : cv.name.isCompilerTrustOpaque = true
    · rw [if_pos hcto] at h; exact nomatch h
    rw [if_neg hcto] at h
    cases hccv : checkConstantValFinal fuel pre ctx limit cv with
    | error _ => simp only [hccv] at h; exact nomatch h
    | ok cvA =>
      simp only [hccv] at h
      obtain ⟨type', rfl, hcvJ⟩ :=
        checkConstantValFinal_rulesJNDIn_natOpt hfa hwfT hag hwf hrc hnop hext hSCX hprimX hccv
      rw [stdAxiomOkIdx_eq hag] at h
      by_cases hstd : stdAxiomOk env { cv with type := type' } = true
      · rw [if_pos hstd] at h
        cases hsl : slotAdvance? ctx.trie limit (.axiomInfo { cv with type := type' }) with
        | none => simp only [hsl] at h; exact nomatch h
        | some lim' =>
          simp only [hsl] at h
          have ht := SilentM.ok.inj h
          have hcEq : refreshFinalEnvCaps ctx lim' = ctx' := congrArg Prod.fst ht
          have hlEq : lim' = limit' := congrArg (fun p => p.2.1) ht
          have heEq : (⟨.axiomInfo { cv with type := type' } :: env.consts⟩ : Env md) = env' :=
            congrArg (fun p => p.2.2) ht
          subst hcEq; subst hlEq; subst heEq
          have hsucc := slotAdvance?_eq_succ hsl
          subst hsucc
          obtain ⟨_, hag'⟩ := hag.step_slot hinv hsl
          obtain ⟨htrie', hcaps'⟩ :=
            FinalCapsMatch.refresh hag hag' (Nat.le_succ limit) hcaps
          have hrc' : RecCtorsResolved ⟨.axiomInfo { cv with type := type' } :: env.consts⟩ :=
            hrc.cons_nonRec (fun _ _ _ _ h0 => nomatch h0)
          have hstdName : cv.name = propextName ∨ cv.name = choiceName := by
            unfold stdAxiomOk at hstd
            by_cases h1 : cv.name = propextName
            · exact Or.inl h1
            · rw [if_neg h1] at hstd
              by_cases h2 : cv.name = choiceName
              · exact Or.inr h2
              · rw [if_neg h2] at hstd; exact nomatch hstd
          have hstdPres : ∀ Y : Env md,
              PrimOpsPreserved ctx.prim Y ⟨.axiomInfo { cv with type := type' } :: Y.consts⟩ := by
            intro Y
            have hne : ∀ k : Key md,
                (k ∈ intPrimOpNames ∨ k ∈ bitVecPrimOpNames ∨ k ∈ strPrimOpNames) →
                (ConstantInfo.axiomInfo { cv with type := type' }).name ≠ k := by
              intro k hk heqk
              dsimp only [ConstantInfo.name, ConstantInfo.toConstantVal] at heqk
              rw [heqk] at hstdName
              rcases hk with hi | hb | hs
              · simp only [intPrimOpNames, List.mem_cons, List.not_mem_nil, or_false] at hi
                rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                  rcases hstdName with h0 | h0 <;> exact nomatch h0
              · simp only [bitVecPrimOpNames, List.mem_cons, List.not_mem_nil, or_false] at hb
                rcases hb with rfl | rfl <;>
                  rcases hstdName with h0 | h0 <;> exact nomatch h0
              · simp only [strPrimOpNames, List.mem_cons, List.not_mem_nil, or_false] at hs
                rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
                  rcases hstdName with h0 | h0 <;> exact nomatch h0
            exact ⟨fun _ k hk => EnvExt.find?_cons_ne (hne k (Or.inl hk)),
              fun _ k hk => EnvExt.find?_cons_ne (hne k (Or.inr (Or.inl hk))),
              fun _ k hk => EnvExt.find?_cons_ne (hne k (Or.inr (Or.inr hk)))⟩
          exact ⟨htrie', refreshFinalEnvCaps_prim ctx (limit + 1), Nat.le_succ limit,
            hag', hcaps', hrc', PrimOpsPreserved.cons_stdAxiom hstd,
            hadded_cons (.axiomInfo { cv with type := type' }) hstdPres,
            Or.inr (Or.inr ⟨type', hcvJ, Or.inl ⟨hstd, rfl⟩⟩)⟩
      · rw [if_neg hstd] at h
        by_cases hpc : (cv.name == propextName || cv.name == choiceName) = true
        · rw [if_pos hpc] at h; exact nomatch h
        rw [if_neg hpc] at h
        by_cases htol : (cv.name == sorryAxName) = true
        · rw [if_pos htol] at h
          have ht := SilentM.ok.inj h
          have hcEq : ctx = ctx' := congrArg Prod.fst ht
          have hlEq : limit = limit' := congrArg (fun p => p.2.1) ht
          have heEq : env = env' := congrArg (fun p => p.2.2) ht
          subst hcEq; subst hlEq; subst heEq
          exact ⟨rfl, rfl, Nat.le_refl _, hag, hcaps, hrc, PrimOpsPreserved.refl ctx.prim env,
            hadded_refl, Or.inl rfl⟩
        · rw [if_neg htol] at h; exact nomatch h
  | basisDecl kind =>
    dsimp only at h
    obtain ⟨htrie', hprim', hle', hag', hcaps', hrc', hpres', hbr⟩ :=
      checkBasisDeclFinal_sound hinv hag hcaps hrc h
    exact ⟨htrie', hprim', hle', hag', hcaps', hrc', hpres', hadded_basis hbr, Or.inr hbr⟩
  | indDecl block nP =>
    dsimp only at h
    rw [indShapeOkIdx_eq hag] at h
    by_cases hsh : indShapeOk env.find? block = true
    case neg => simp [hsh] at h
    simp only [hsh, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases hpin : basisPinHit block with
    | some kind =>
      simp only [hpin] at h
      obtain ⟨htrie', hprim', hle', hag', hcaps', hrc', hpres', hbr⟩ :=
        checkBasisDeclFinal_sound hinv hag hcaps hrc h
      refine ⟨htrie', hprim', hle', hag', hcaps', hrc', hpres', hadded_basis hbr, Or.inr ?_⟩
      show (match basisPinHit block with
        | some kind => DeclBasisRun env kind env'
        | none => _)
      rw [hpin]
      exact hbr
    | none =>
      simp only [hpin] at h
      by_cases hnp : indParamsOk nP block = true
      case neg => rw [if_neg hnp] at h; exact nomatch h
      rw [if_pos hnp] at h
      have hfinish : ∀ e2,
          DeclUniformRunJ Semantics.rulesJND Rules.RedND env block nP e2 →
          ((let k := e2.consts.length - env.consts.length
           let added := e2.consts.take k
           if e2.consts.drop k == env.consts then
             if !addedNoBackAuxIdx ctx.trie limit added ||
                 (ctx.prim.any && constListTouchesPrimOpFO ctx.prim added) then .error ()
             else
               match slotAdvanceRev? ctx.trie limit added with
               | some limit' =>
                 if addedRecCtorsOkIdx ctx.trie limit' added then
                   .ok (refreshFinalEnvCaps ctx limit', limit', e2)
                 else .error ()
               | none => .error ()
           else .error ()) : SilentM md (FinalEnv md × Nat × Env md)) = .ok (ctx', limit', env') →
          ctx'.trie = ctx.trie ∧
          ctx'.prim = ctx.prim ∧
          limit ≤ limit' ∧
          EnvAgree ctx.trie limit' env' ∧
          FinalCapsMatch ctx' env' ∧
          RecCtorsResolved env' ∧
          PrimOpsPreserved ctx.prim env env' ∧
          (∀ (Y : Env md) (added : List (ConstantInfo md)),
            env' = ⟨added ++ env.consts⟩ → PrimOpsPreserved ctx.prim Y ⟨added ++ Y.consts⟩) ∧
          (env' = env ∨
           DeclRunJ (Semantics.rulesJNDIn X) (DeclUniformRunJ Semantics.rulesJND Rules.RedND env) env (.indDecl block nP) env') := by
        intro e2 hind hfin
        dsimp only at hfin
        generalize e2.consts.length - env.consts.length = k at hfin
        by_cases hdrop : (e2.consts.drop k == env.consts) = true
        · rw [if_pos hdrop] at hfin
          by_cases hnb : addedNoBackAuxIdx ctx.trie limit (e2.consts.take k) = true
          case neg => simp [hnb] at hfin
          simp only [hnb, Bool.not_true, Bool.false_or] at hfin
          by_cases hpr : (ctx.prim.any && constListTouchesPrimOpFO ctx.prim (e2.consts.take k)) = true
          · rw [if_pos hpr] at hfin; exact nomatch hfin
          rw [if_neg hpr] at hfin
          cases hsl : slotAdvanceRev? ctx.trie limit (e2.consts.take k) with
          | none => simp only [hsl] at hfin; exact nomatch hfin
          | some lim' =>
            simp only [hsl] at hfin
            by_cases hrcOk : addedRecCtorsOkIdx ctx.trie lim' (e2.consts.take k) = true
            · rw [if_pos hrcOk] at hfin
              have ht := SilentM.ok.inj hfin
              have hcEq : refreshFinalEnvCaps ctx lim' = ctx' := congrArg Prod.fst ht
              have hlEq : lim' = limit' := congrArg (fun p => p.2.1) ht
              have heEq : e2 = env' := congrArg (fun p => p.2.2) ht
              subst hcEq; subst hlEq; subst heEq
              have hsplitConsts : e2.consts = e2.consts.take k ++ env.consts := by
                rw [← eq_of_beq hdrop, List.take_append_drop]
              have hsplit : e2 = ⟨e2.consts.take k ++ env.consts⟩ := by
                cases e2; simp only [Env.mk.injEq]; exact hsplitConsts
              have hle' : limit ≤ lim' := slotAdvanceList?_le hsl
              have hag' : EnvAgree ctx.trie lim' e2 := by
                rw [hsplit]
                exact hag.step_slots_rev hinv hsl
              obtain ⟨htrie', hcaps'⟩ := FinalCapsMatch.refresh hag hag' hle' hcaps
              have hpres' : PrimOpsPreserved ctx.prim env e2 := by
                rw [hsplit]; exact PrimOpsPreserved.append_of_guard hpr
              have hpresAll : ∀ Y added, e2 = ⟨added ++ env.consts⟩ →
                  PrimOpsPreserved ctx.prim Y ⟨added ++ Y.consts⟩ := by
                intro Y added heq
                have hc : e2.consts.take k ++ env.consts = added ++ env.consts :=
                  congrArg Env.consts (hsplit.symm.trans heq)
                have hrev : env.consts.reverse ++ (e2.consts.take k).reverse =
                    env.consts.reverse ++ added.reverse := by
                  rw [← List.reverse_append, ← List.reverse_append, hc]
                have ha : e2.consts.take k = added := by
                  simpa only [List.reverse_reverse] using
                    congrArg List.reverse (List.append_cancel_left hrev)
                subst ha
                exact PrimOpsPreserved.append_of_guard hpr
              have hkeep : ∀ key, (env.find? key).isSome = true → (e2.find? key).isSome = true := by
                intro key hk
                cases hf : env.find? key with
                | none => rw [hf] at hk; exact nomatch hk
                | some ci => rw [envAgree_mono_find hag hag' hle' hf]; rfl
              have hrc' : RecCtorsResolved e2 :=
                RecCtorsResolved.of_added hag' hrc hsplitConsts hkeep hrcOk
              refine ⟨htrie', refreshFinalEnvCaps_prim ctx lim', hle', hag', hcaps', hrc', hpres',
                hpresAll, Or.inr ?_⟩
              show (match basisPinHit block with
                | some kind => DeclBasisRun env kind e2
                | none => DeclUniformRunJ Semantics.rulesJND Rules.RedND env block nP e2)
              rw [hpin]
              exact hind
            · rw [if_neg hrcOk] at hfin; exact nomatch hfin
        · rw [if_neg hdrop] at hfin; exact nomatch hfin
      cases hparts : blockParts?FO nP block with
      | none => simp only [hparts] at h; exact nomatch h
      | some p =>
        simp only [hparts] at h
        cases hres : checkBlockFast env block p ctx.natOps with
        | error _ => simp only [hres] at h; exact nomatch h
        | ok e2 =>
          simp only [hres] at h
          exact hfinish e2 (BlockRun.checkBlockFast_rulesJND hSC hparts hres).1 h
  | quotDecl k cv =>
    dsimp only at h
    by_cases hqp : quotPinHit k cv = true
    case neg => rw [if_neg hqp] at h; exact nomatch h
    rw [if_pos hqp] at h
    cases k with
    | type =>
      dsimp only at h
      obtain ⟨htrie', hprim', hle', hag', hcaps', hrc', hpres', hbr⟩ :=
        checkBasisDeclFinal_sound hinv hag hcaps hrc h
      exact ⟨htrie', hprim', hle', hag', hcaps', hrc', hpres', hadded_basis hbr, Or.inr hbr⟩
    | ctor | lift | ind | sound =>
      dsimp only at h
      have ht := SilentM.ok.inj h
      have hcEq : ctx = ctx' := congrArg Prod.fst ht
      have hlEq : limit = limit' := congrArg (fun p => p.2.1) ht
      have heEq : env = env' := congrArg (fun p => p.2.2) ht
      subst hcEq; subst hlEq; subst heEq
      exact ⟨rfl, rfl, Nat.le_refl _, hag, hcaps, hrc, PrimOpsPreserved.refl ctx.prim env,
        hadded_refl, Or.inl rfl⟩

/-- **Generalized per-declaration step soundness for `checkDeclTrieFinal` (`rulesJNDIn X`)**:
eliminates `PrimEnableValidND ctx.prim env` on the partial leaf environment completely!
Requires only syntactic leaf invariants (`FinalTrieInv`, `ctx.trie.WF`, `EnvAgree`, `NoLateAux`,
`FinalCapsMatch`, `EnvWF`, `RecCtorsResolved`, `NatOpGuardInv`), `EnvExtAssumed env X`,
`StoreClosed X`, and **`PrimEnableValidND ctx.prim X`** on the enclosing glued environment `X`.
In addition to preserving all leaf invariants and `PrimOpsPreserved` on BOTH `env` and ANY
enclosing environment `Y` extended by the same `added` constants, yields either a no-op
(`env' = env`) or `DeclRunJ (rulesJNDIn X) (IndRoutesJ rulesJND env) env d env'`. -/
theorem checkDeclTrieFinal_step_rulesJNDIn
    {ctx ctx' : FinalEnv md} (hinv : FinalTrieInv ctx.trie) (hwfT : ctx.trie.WF)
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {limit limit' : Nat} {env env' X : Env md} {d : Declaration md}
    (hag : EnvAgree ctx.trie limit env) (hnla : NoLateAux ctx.trie limit)
    (hcaps : FinalCapsMatch ctx env) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hext : EnvExtAssumed env X) (hSCX : StoreClosed X)
    (hprimX : PrimEnableValidND ctx.prim X)
    (h : checkDeclTrieFinal fuel pre ev (ctx, limit, env) d = .ok (ctx', limit', env')) :
    ctx'.trie = ctx.trie ∧
    ctx'.prim = ctx.prim ∧
    limit ≤ limit' ∧
    EnvAgree ctx.trie limit' env' ∧
    FinalCapsMatch ctx' env' ∧
    RecCtorsResolved env' ∧
    PrimOpsPreserved ctx.prim env env' ∧
    (∀ (Y : Env md) (added : List (ConstantInfo md)),
      env' = ⟨added ++ env.consts⟩ → PrimOpsPreserved ctx.prim Y ⟨added ++ Y.consts⟩) ∧
    (env' = env ∨
     DeclRunJ (Semantics.rulesJNDIn X) (DeclUniformRunJ Semantics.rulesJND Rules.RedND env) env d env') :=
  checkDeclTrieFinal_step_rulesJNDIn_natOpt hinv hwfT hag hnla hcaps hwf hrc (fun _ => hnop)
    hext hSCX hprimX h

/-! ## Section 5: Generalized `PartitionCoherence`, leaf invariants, and `Binding.PrimEqnEnv` discharge -/

universe w

/-! ### `PrimEnableValidND` monotonicity and `Binding.PrimEqnEnv` discharge -/

/-- `PrimEnableValidND` weakens along `EnvExt X X'` whenever `PrimOpsPreserved p X X'`. -/
theorem PrimEnableValidND.weaken_of_preserved {p : PrimEnable} {X X' : Env md}
    (hext : EnvExt X X') (hpres : PrimOpsPreserved p X X')
    (hprim : PrimEnableValidND p X) : PrimEnableValidND p X' :=
  PrimEnableValid.weaken (EnvExtThmBlind.of_envExt hext).toEnvExt_eraseThmVals
    (fun hi k hk => by rw [Env.find?_eraseThmVals, Env.find?_eraseThmVals, hpres.1 hi k hk])
    (fun hb k hk => by rw [Env.find?_eraseThmVals, Env.find?_eraseThmVals, hpres.2.1 hb k hk])
    (fun hs k hk => by rw [Env.find?_eraseThmVals, Env.find?_eraseThmVals, hpres.2.2 hs k hk])
    hprim

private theorem binding_intLitExpr_eq (x : Int) :
    Ix.Kernel.Binding.intLitExpr x = intLitExpr (md := .anon) x := by
  cases x <;> rfl

/-- Any environment `env : Env .anon` carrying `Ix.Kernel.Binding.PrimEqnEnv env` satisfies
`PrimEnableValid p env` for **every** `p : PrimEnable` (including `PrimEnable.all`). -/
theorem primEnableValid_of_bindingPrimEqnEnv {env : Env .anon}
    (hpe : Ix.Kernel.Binding.PrimEqnEnv env) (p : PrimEnable) :
    PrimEnableValid p env := by
  refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_⟩
  · exact
      { intNeg := fun d x _ => by simpa only [binding_intLitExpr_eq] using hpe.intNeg d x
        intNatAbs := fun d x _ => by simpa only [binding_intLitExpr_eq] using hpe.intNatAbs d x
        intAdd := fun d x y _ => by simpa only [binding_intLitExpr_eq] using hpe.intAdd d x y
        intSub := fun d x y _ => by simpa only [binding_intLitExpr_eq] using hpe.intSub d x y
        intMul := fun d x y _ => by simpa only [binding_intLitExpr_eq] using hpe.intMul d x y
        intEdiv := fun d x y _ => by simpa only [binding_intLitExpr_eq] using hpe.intEdiv d x y
        intEmod := fun d x y _ => by simpa only [binding_intLitExpr_eq] using hpe.intEmod d x y
        intPow := fun d x n hn hbit _ => by simpa only [binding_intLitExpr_eq] using hpe.intPow d x n hn hbit
        intBmod := fun d x m _ => by simpa only [binding_intLitExpr_eq] using hpe.intBmod d x m
        intBdiv := fun d x m _ => by simpa only [binding_intLitExpr_eq] using hpe.intBdiv d x m }
  · exact
      { bitVecToNat := fun d w n hw _ => hpe.bitVecToNat d w n hw
        bitVecUlt := fun d w n₁ n₂ hw _ => hpe.bitVecUlt d w n₁ n₂ hw }
  · exact
      { charUtf8Size := fun d c _ => hpe.charUtf8Size d c
        strUtf8ByteSize := fun d s _ => hpe.strUtf8ByteSize d s
        strBack := fun d s _ => hpe.strBack d s
        strToByteArrayEmpty := fun d _ => hpe.strToByteArrayEmpty d
        strDecEqRefl := fun d s _ => hpe.strDecEqRefl d s
        strAppend := fun d s₁ s₂ _ => hpe.strAppend d s₁ s₂ }

/-- **Direct binding-to-glued-environment primitive discharge (`PrimEnableValidND` & `PrimEnableValid`)**:
whenever a verified binding environment `envB` satisfies `Binding.PrimEqnEnv envB.eraseThmVals`
and embeds theorem-blindly into the glued environment `X` (`EnvExtThmBlind envB X`), then `X`
satisfies BOTH `PrimEnableValidND p X` and `PrimEnableValid p X` for **every** `p : PrimEnable`
(including `PrimEnable.all`) — with ZERO requirement that `envB ⊆ envLeaf`! -/
theorem primEnableValidND_of_bindingPrimEqnEnv {envB X : Env .anon}
    (hpe : Ix.Kernel.Binding.PrimEqnEnv envB.eraseThmVals)
    (hExtB : EnvExtThmBlind envB X) (p : PrimEnable) :
    PrimEnableValidND p X ∧ PrimEnableValid p X := by
  have hpeX : Ix.Kernel.Binding.PrimEqnEnv X.eraseThmVals :=
    hpe.weaken hExtB.toEnvExt_eraseThmVals
  have hND : PrimEnableValidND p X := primEnableValid_of_bindingPrimEqnEnv hpeX p
  have hEraseSome : ∀ k : Key .anon,
      (X.find? k).isSome = true → (X.eraseThmVals.find? k).isSome = true := by
    intro k hk
    rw [Env.find?_eraseThmVals]
    cases hf : X.find? k with
    | none => rw [hf] at hk; exact nomatch hk
    | some _ => rfl
  have hFull : PrimEnableValid p X :=
    ⟨fun hi =>
      { intNeg := fun d x hf => redND_self ((hND.1 hi).intNeg d x (hEraseSome _ hf))
        intNatAbs := fun d x hf => redND_self ((hND.1 hi).intNatAbs d x (hEraseSome _ hf))
        intAdd := fun d x y hf => redND_self ((hND.1 hi).intAdd d x y (hEraseSome _ hf))
        intSub := fun d x y hf => redND_self ((hND.1 hi).intSub d x y (hEraseSome _ hf))
        intMul := fun d x y hf => redND_self ((hND.1 hi).intMul d x y (hEraseSome _ hf))
        intEdiv := fun d x y hf => redND_self ((hND.1 hi).intEdiv d x y (hEraseSome _ hf))
        intEmod := fun d x y hf => redND_self ((hND.1 hi).intEmod d x y (hEraseSome _ hf))
        intPow := fun d x n hn hbit hf => redND_self ((hND.1 hi).intPow d x n hn hbit (hEraseSome _ hf))
        intBmod := fun d x m hf => redND_self ((hND.1 hi).intBmod d x m (hEraseSome _ hf))
        intBdiv := fun d x m hf => redND_self ((hND.1 hi).intBdiv d x m (hEraseSome _ hf)) },
     fun hb =>
      { bitVecToNat := fun d w n hw hf => redND_self ((hND.2.1 hb).bitVecToNat d w n hw (hEraseSome _ hf))
        bitVecUlt := fun d w n₁ n₂ hw hf => redND_self ((hND.2.1 hb).bitVecUlt d w n₁ n₂ hw (hEraseSome _ hf)) },
     fun hs =>
      { charUtf8Size := fun d c hf => redND_self ((hND.2.2 hs).charUtf8Size d c (hEraseSome _ hf))
        strUtf8ByteSize := fun d s hf => redND_self ((hND.2.2 hs).strUtf8ByteSize d s (hEraseSome _ hf))
        strBack := fun d s hf => redND_self ((hND.2.2 hs).strBack d s (hEraseSome _ hf))
        strToByteArrayEmpty := fun d hf => redND_self ((hND.2.2 hs).strToByteArrayEmpty d (hEraseSome _ hf))
        strDecEqRefl := fun d s hf => redND_self ((hND.2.2 hs).strDecEqRefl d s (hEraseSome _ hf))
        strAppend := fun d s₁ s₂ hf => redND_self ((hND.2.2 hs).strAppend d s₁ s₂ (hEraseSome _ hf)) }⟩
  exact ⟨hND, hFull⟩

/-! ### Leaf syntactic invariant preservation (`StoreInv`, `NatOpGuardInv`) without leaf `PrimEnableValidND` -/

private theorem judgeFrames_rulesJND (env : Env md) :
    Model.JudgeFrames (Semantics.rulesJND (md := md)) env where
  annot_syntax := fun hann hf hb =>
    ⟨Expr.not_hasFvar_of_fvarsBelow_zero
        ((annot_wscoped hann (Expr.WScoped.of_not_hasFvar hf)).fvarsBelow),
      annot_bounded hann hb⟩
  annot_wscoped := fun hann hw => annot_wscoped hann hw
  annot_bounded := fun hann hb => annot_bounded hann hb
  annot_leaves := fun hann hw hb => annot_leaves hann hw hb

private theorem env_find?_append_isSome {L₁ L₂ : List (ConstantInfo md)} {k : Key md}
    (h : (Env.find? ⟨L₂⟩ k).isSome = true) :
    (Env.find? ⟨L₁ ++ L₂⟩ k).isSome = true := by
  simp only [Env.find?, List.find?_append] at h ⊢
  cases L₁.find? (·.name == k) with
  | some _ => rfl
  | none => exact h

private theorem consBlockInds_isSome {p₁ : BlockShape md} {isRec : Bool} :
    ∀ {cvTas : List (ConstantVal md)} {i : Nat} {env : Env md} {k : Key md},
      (env.find? k).isSome = true →
      ((consBlockInds p₁ isRec cvTas i env).find? k).isSome = true
  | [], _, _, _, h => h
  | cvTa :: rest, i, env, k, h => by
    simp only [consBlockInds]
    refine consBlockInds_isSome (k := k) ?_
    exact env_find?_append_isSome (L₁ := [.indInfo cvTa (blockCapsAt p₁ i isRec)]) h

private theorem consBlockInds_mem_isSome {p₁ : BlockShape md} {isRec : Bool} :
    ∀ {cvTas : List (ConstantVal md)} {i : Nat} {env : Env md} {cv : ConstantVal md},
      cv ∈ cvTas → ((consBlockInds p₁ isRec cvTas i env).find? cv.name).isSome = true
  | [], _, _, _, h => nomatch h
  | cvTa :: rest, i, env, cv, h => by
    simp only [consBlockInds]
    rcases List.mem_cons.mp h with rfl | hrest
    · exact consBlockInds_isSome (by
        have hself := Env.find?_cons_self (.indInfo cv (blockCapsAt p₁ i isRec)) env
        dsimp only [ConstantInfo.name, ConstantInfo.toConstantVal] at hself
        rw [hself]; rfl)
    · exact consBlockInds_mem_isSome hrest

private theorem consSumCtors_isSome {nP : Nat} :
    ∀ {cs : List (ConstantVal md × Nat)} {env : Env md} {k : Key md},
      (env.find? k).isSome = true →
      ((Ix.Kernel.consSumCtors nP cs env).find? k).isSome = true
  | [], _, _, h => h
  | c :: rest, env, k, h => by
    simp only [Ix.Kernel.consSumCtors]
    exact consSumCtors_isSome (env_find?_append_isSome (L₁ := [.ctorInfo c.1 nP c.2]) h)

private theorem consSumCtors_mem_isSome {nP : Nat} :
    ∀ {cs : List (ConstantVal md × Nat)} {env : Env md} {c : ConstantVal md × Nat},
      c ∈ cs → ((Ix.Kernel.consSumCtors nP cs env).find? c.1.name).isSome = true
  | [], _, _, h => nomatch h
  | c0 :: rest, env, c, h => by
    simp only [Ix.Kernel.consSumCtors]
    rcases List.mem_cons.mp h with rfl | hrest
    · exact consSumCtors_isSome (by
        have hself := Env.find?_cons_self (.ctorInfo c.1 nP c.2) env
        dsimp only [ConstantInfo.name, ConstantInfo.toConstantVal] at hself
        rw [hself]; rfl)
    · exact consSumCtors_mem_isSome hrest

private theorem consBlockCtors_isSome {nP : Nat} :
    ∀ {css : List (List (ConstantVal md × Nat))} {env : Env md} {k : Key md},
      (env.find? k).isSome = true →
      ((consBlockCtors nP css env).find? k).isSome = true
  | [], _, _, h => h
  | cs :: rest, env, k, h => by
    simp only [consBlockCtors]
    exact consBlockCtors_isSome (consSumCtors_isSome h)

private theorem consBlockCtors_mem_isSome {nP : Nat} :
    ∀ {css : List (List (ConstantVal md × Nat))} {env : Env md}
      {cs : List (ConstantVal md × Nat)} {c : ConstantVal md × Nat},
      cs ∈ css → c ∈ cs → ((consBlockCtors nP css env).find? c.1.name).isSome = true
  | [], _, _, _, hcs, _ => nomatch hcs
  | cs0 :: rest, env, cs, c, hcs, hc => by
    simp only [consBlockCtors]
    rcases List.mem_cons.mp hcs with rfl | hrest
    · exact consBlockCtors_isSome (consSumCtors_mem_isSome hc)
    · exact consBlockCtors_mem_isSome hrest hc

private theorem consBlockRecsT_isSome {find? : Key md → Option (ConstantInfo md)}
    {resolves : Expr md → Bool} {p : BlockShape md} :
    ∀ {m : Nat} {out : List (ConstantVal md × TargetMajor md × List (Expr md))}
      {env : Env md} {k : Key md},
      (env.find? k).isSome = true →
      ((consBlockRecsT find? resolves p m out env).find? k).isSome = true
  | _, [], _, _, h => h
  | m, (cv, M, rhss) :: rest, env, k, h => by
    simp only [consBlockRecsT]
    exact consBlockRecsT_isSome (env_find?_append_isSome (L₁ := [_]) h)

private theorem consBlockRecsT_mem_isSome {find? : Key md → Option (ConstantInfo md)}
    {resolves : Expr md → Bool} {p : BlockShape md} :
    ∀ {m : Nat} {out : List (ConstantVal md × TargetMajor md × List (Expr md))}
      {env : Env md} {e : ConstantVal md × TargetMajor md × List (Expr md)},
      e ∈ out →
      ((consBlockRecsT find? resolves p m out env).find? e.1.name).isSome = true
  | _, [], _, _, h => nomatch h
  | m, (cv, M, rhss) :: rest, env, e, h => by
    simp only [consBlockRecsT]
    rcases List.mem_cons.mp h with rfl | hrest
    · exact consBlockRecsT_isSome (by
        have hself := Env.find?_cons_self
          (.recInfo cv (p.majorIdxAt m) (p.rulePrefixAt m)
            (tgtStoredRules find? resolves cv (p.majorIdxAt m) (p.rulePrefixAt m) M rhss)) env
        dsimp only [ConstantInfo.name, ConstantInfo.toConstantVal] at hself
        rw [hself]; rfl)
    · exact consBlockRecsT_mem_isSome hrest

private theorem blockTablesRunJ_isSome {p : BlockShape md}
    {rows : List (MemberShape md × List (ConstantVal md × Nat) × List (List Level))}
    {env env' : Env md} (h : BlockTablesRunJ p rows env env') {k : Key md}
    (hk : (env.find? k).isSome = true) : (env'.find? k).isSome = true := by
  induction h with
  | nil => exact hk
  | cons_table _ _ _ _ _ _ _ ih => exact ih (env_find?_append_isSome (L₁ := [_]) hk)
  | cons_skip _ _ ih => exact ih hk

private theorem consBlockRecsBare_isSome_of_names {p : BlockShape md}
    {env env' : Env md} (hBase : ∀ k, (env.find? k).isSome = true → (env'.find? k).isSome = true) :
    ∀ {m : Nat} {xs : List (ConstantVal md × Nat)},
      (∀ x ∈ xs, (env'.find? x.1.name).isSome = true) →
      ∀ {k : Key md}, ((consBlockRecsBare p m xs env).find? k).isSome = true →
        (env'.find? k).isSome = true
  | _, [], _, _, hk => hBase _ hk
  | m, (cv, nIdx) :: rest, hxs, k, hk => by
    have hprev := consBlockRecsBare_isSome_of_names (env := ⟨.recInfo cv (p.majorIdxAt m) (p.rulePrefixAt m) [] :: env.consts⟩)
      (fun k' hk' => by
        rw [Env.find?_cons] at hk'
        split at hk'
        · next heq => exact heq ▸ hxs (cv, nIdx) List.mem_cons_self
        · exact hBase k' hk')
      (fun x hx => hxs x (List.mem_cons_of_mem _ hx)) hk
    exact hprev

private theorem constsResolve_mono_isSome {env₁ env₂ : Env md}
    (h : ∀ k, (env₁.find? k).isSome = true → (env₂.find? k).isSome = true) :
    ∀ {e : Expr md}, e.constsResolve env₁ = true → e.constsResolve env₂ = true
  | .bvar _, _ => rfl
  | .fvar _ ty, he => constsResolve_mono_isSome h (e := ty) he
  | .sort _, _ => rfl
  | .const n _, he => h n he
  | .app f a, he => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at he ⊢
    exact ⟨constsResolve_mono_isSome h he.1, constsResolve_mono_isSome h he.2⟩
  | .lam t b _, he => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at he ⊢
    exact ⟨constsResolve_mono_isSome h he.1, constsResolve_mono_isSome h he.2⟩
  | .forallE t b _, he => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at he ⊢
    exact ⟨constsResolve_mono_isSome h he.1, constsResolve_mono_isSome h he.2⟩
  | .letE t v b _, he => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at he ⊢
    exact ⟨⟨constsResolve_mono_isSome h he.1.1, constsResolve_mono_isSome h he.1.2⟩,
      constsResolve_mono_isSome h he.2⟩
  | .lit l, he => by
    cases l with
    | natVal _ =>
      simp only [Expr.constsResolve, Expr.constsResolveBy, Bool.and_eq_true] at he ⊢
      exact ⟨⟨h _ he.1.1, h _ he.1.2⟩, h _ he.2⟩
    | strVal _ =>
      simp only [Expr.constsResolve, Expr.constsResolveBy, Bool.and_eq_true] at he ⊢
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨h _ he.1.1.1.1.1.1.1.1.1, h _ he.1.1.1.1.1.1.1.1.2⟩,
        h _ he.1.1.1.1.1.1.1.2⟩, h _ he.1.1.1.1.1.1.2⟩, h _ he.1.1.1.1.1.2⟩,
        h _ he.1.1.1.1.2⟩, h _ he.1.1.1.2⟩, h _ he.1.1.2⟩, h _ he.1.2⟩, h _ he.2⟩
  | .proj s _ e, he => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at he ⊢
    exact ⟨h s he.1, constsResolve_mono_isSome h he.2⟩

private theorem sumRules_mem_rhs {find? : Key md → Option (ConstantInfo md)} {recName : Key md}
    {nP mI rP : Nat} {recTy : Expr md} :
    ∀ {cs : List (ConstantVal md × Nat)} {rhss : List (Expr md)} {rl : RecRule md},
      rl ∈ Ix.Kernel.sumRules find? recName nP mI rP recTy cs rhss →
      rl.rhs ∈ rhss ∧ ∀ lvls pins, rl.fire ≠ .nested lvls pins
  | [], _, _, h => nomatch h
  | _ :: _, [], _, h => nomatch h
  | c :: cs, rhs :: rhss, rl, h => by
    simp only [Ix.Kernel.sumRules, List.mem_cons] at h
    rcases h with rfl | hrest
    · refine ⟨List.mem_cons_self, fun lvls pins heq => ?_⟩
      unfold Ix.Kernel.recRuleBits at heq
      dsimp only at heq
      split at heq <;> exact nomatch heq
    · obtain ⟨h1, h2⟩ := sumRules_mem_rhs hrest
      exact ⟨List.mem_cons_of_mem _ h1, h2⟩

private theorem nestedRuleSyn_pins_resolves {resolves : Expr md → Bool}
    {lps : List LevelParam} {tyA : Expr md} {mI rP cnP : Nat}
    {lvls : List Level} {pins : List (Expr md)}
    (h : Ix.Kernel.nestedRuleSyn resolves lps tyA mI rP cnP = some (lvls, pins)) :
    ∀ pin ∈ pins, resolves pin = true := by
  unfold Ix.Kernel.nestedRuleSyn at h
  split at h
  · split at h
    · split at h
      · dsimp only at h
        split at h
        · next hcond =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
          intro pin hpin
          have hall := List.all_eq_true.mp hcond.2.2.2.1 pin hpin
          simp only [Bool.and_eq_true] at hall
          exact hall.1.2
        · exact nomatch h
      · exact nomatch h
    · exact nomatch h
  · exact nomatch h

private theorem tgtStoredRules_resolves {envC envBare env₂ : Env md}
    (hC2 : ∀ k, (envC.find? k).isSome = true → (env₂.find? k).isSome = true)
    (hB2 : ∀ k, (envBare.find? k).isSome = true → (env₂.find? k).isSome = true)
    {cv : ConstantVal md} {mI rP : Nat} {M : TargetMajor md} {rhss : List (Expr md)}
    (hrhss : ∀ rhs ∈ rhss, rhs.constsResolve envBare = true)
    {rl : RecRule md}
    (hrl : rl ∈ tgtStoredRules envC.find? (·.constsResolve envC) cv mI rP M rhss) :
    rl.rhs.constsResolve env₂ = true ∧
    ∀ lvls pins, rl.fire = .nested lvls pins → ∀ pin ∈ pins, pin.constsResolve env₂ = true := by
  unfold tgtStoredRules at hrl
  dsimp only at hrl
  cases hM : M.member with
  | some _ =>
    rw [hM] at hrl
    obtain ⟨hmem, hno⟩ := sumRules_mem_rhs hrl
    exact ⟨constsResolve_mono_isSome hB2 (hrhss rl.rhs hmem),
      fun lvls pins hne => absurd hne (hno lvls pins)⟩
  | none =>
    rw [hM] at hrl
    obtain ⟨rl0, hrl0, rfl⟩ := List.mem_map.mp hrl
    obtain ⟨hmem, _⟩ := sumRules_mem_rhs hrl0
    refine ⟨constsResolve_mono_isSome hB2 (hrhss rl0.rhs hmem), fun lvls pins hfire => ?_⟩
    unfold Ix.Kernel.auxRuleFireR at hfire
    cases hsyn : Ix.Kernel.nestedRuleSyn (·.constsResolve envC) cv.levelParams cv.type mI rP M.nPc with
    | none => rw [hsyn] at hfire; exact nomatch hfire
    | some p =>
      rw [hsyn] at hfire
      obtain ⟨rfl, rfl⟩ := RecRuleFire.nested.inj hfire
      intro pin hpin
      exact constsResolve_mono_isSome hC2 (nestedRuleSyn_pins_resolves hsyn pin hpin)

private theorem consBlockInds_consts_mem {p₁ : BlockShape md} {isRec : Bool} :
    ∀ {cvTas : List (ConstantVal md)} {i : Nat} {env : Env md} {c : ConstantInfo md},
      c ∈ (consBlockInds p₁ isRec cvTas i env).consts →
      c ∈ env.consts ∨ ∃ j cvTa, cvTas[j]? = some cvTa ∧ c = .indInfo cvTa (blockCapsAt p₁ (i + j) isRec)
  | [], _, _, _, h => Or.inl h
  | cvTa :: rest, i, env, c, h => by
    simp only [consBlockInds] at h
    rcases consBlockInds_consts_mem h with h1 | ⟨j, cv', hj, rfl⟩
    · rcases List.mem_cons.mp h1 with rfl | hold
      · exact Or.inr ⟨0, cvTa, rfl, by simp⟩
      · exact Or.inl hold
    · exact Or.inr ⟨j + 1, cv', by simpa using hj, by simp [Nat.add_assoc, Nat.add_comm 1 j]⟩

private theorem consBlockCtors_consts_mem {nP : Nat} :
    ∀ {css : List (List (ConstantVal md × Nat))} {env : Env md} {c : ConstantInfo md},
      c ∈ (consBlockCtors nP css env).consts →
      c ∈ env.consts ∨ ∃ cs ∈ css, ∃ cA ∈ cs, c = .ctorInfo cA.1 nP cA.2
  | [], _, _, h => Or.inl h
  | cs :: rest, env, c, h => by
    simp only [consBlockCtors] at h
    rcases consBlockCtors_consts_mem h with h1 | ⟨cs', hcs', cA, hcA, rfl⟩
    · have hsum : ∀ {xs : List (ConstantVal md × Nat)} {e : Env md},
          c ∈ (Ix.Kernel.consSumCtors nP xs e).consts →
          c ∈ e.consts ∨ ∃ cA ∈ xs, c = .ctorInfo cA.1 nP cA.2 := by
        intro xs
        induction xs with
        | nil => intro e hm; exact Or.inl hm
        | cons x rest' ih =>
          intro e hm
          simp only [Ix.Kernel.consSumCtors] at hm
          rcases ih hm with hm1 | ⟨cA, hcA, rfl⟩
          · rcases List.mem_cons.mp hm1 with rfl | hold
            · exact Or.inr ⟨x, List.mem_cons_self, rfl⟩
            · exact Or.inl hold
          · exact Or.inr ⟨cA, List.mem_cons_of_mem _ hcA, rfl⟩
      rcases hsum h1 with hold | ⟨cA, hcA, rfl⟩
      · exact Or.inl hold
      · exact Or.inr ⟨cs, List.mem_cons_self, cA, hcA, rfl⟩
    · exact Or.inr ⟨cs', List.mem_cons_of_mem _ hcs', cA, hcA, rfl⟩

private theorem consBlockRecsT_consts_mem {find? : Key md → Option (ConstantInfo md)}
    {resolves : Expr md → Bool} {p : BlockShape md} :
    ∀ {m : Nat} {out : List (ConstantVal md × TargetMajor md × List (Expr md))}
      {env : Env md} {c : ConstantInfo md},
      c ∈ (consBlockRecsT find? resolves p m out env).consts →
      c ∈ env.consts ∨
        ∃ j entry, out[j]? = some entry ∧
          c = .recInfo entry.1 (p.majorIdxAt (m + j)) (p.rulePrefixAt (m + j))
            (tgtStoredRules find? resolves entry.1 (p.majorIdxAt (m + j)) (p.rulePrefixAt (m + j))
              entry.2.1 entry.2.2)
  | _, [], _, _, h => Or.inl h
  | m, entry :: rest, env, c, h => by
    simp only [consBlockRecsT] at h
    rcases consBlockRecsT_consts_mem h with h1 | ⟨j, e', hj, rfl⟩
    · rcases List.mem_cons.mp h1 with rfl | hold
      · exact Or.inr ⟨0, entry, rfl, by simp⟩
      · exact Or.inl hold
    · exact Or.inr ⟨j + 1, e', by simpa using hj, by simp [Nat.add_assoc, Nat.add_comm 1 j]⟩

private theorem blockTablesRunJ_consts_mem {p : BlockShape md}
    {rows : List (MemberShape md × List (ConstantVal md × Nat) × List (List Level))}
    {env env' : Env md} (h : BlockTablesRunJ p rows env env') {c : ConstantInfo md}
    (hc : c ∈ env'.consts) :
    c ∈ env.consts ∨
      ∃ ms cA sorts bodies envCur,
        (ms, [cA], [sorts]) ∈ rows ∧
        (∀ k, (envCur.find? k).isSome = true → (env'.find? k).isSome = true) ∧
        (∀ b ∈ bodies.toList, b.constsResolve envCur = true) ∧
        c = .projInfo ⟨ms.cvT.name, p.lps, p.nP, cA.1.name, cA.2, p.resSort, bodies,
          Ix.Kernel.structProjGuards cA.1.type p.nP cA.2 sorts, 1⟩ ∧
        env'.find? c.name = some c := by
  induction h with
  | nil => exact Or.inl hc
  | @cons_table ms cA sorts rest envCur envEnd bodies _ _ _ hbod _ hfrT hrest ih =>
    rcases ih hc with h1 | ⟨ms', cA', s', b', eC', hmem, his, hres, rfl, hfind⟩
    · rcases List.mem_cons.mp h1 with rfl | hold
      · let tbl : ProjTable md := ⟨ms.cvT.name, p.lps, p.nP, cA.1.name, cA.2, p.resSort, bodies,
          Ix.Kernel.structProjGuards cA.1.type p.nP cA.2 sorts, 1⟩
        have hfindSelf : envEnd.find? (ConstantInfo.projInfo tbl).name = some (.projInfo tbl) := by
          have aux : ∀ {r : List (MemberShape md × List (ConstantVal md × Nat) × List (List Level))}
              {e1 e2 : Env md}, BlockTablesRunJ p r e1 e2 →
              e1.find? (projTableName ms.cvT.name) = some (.projInfo tbl) →
              e2.find? (projTableName ms.cvT.name) = some (.projInfo tbl) := by
            intro r e1 e2 hbt
            induction hbt with
            | nil => exact id
            | @cons_table ms2 _ _ _ _ _ _ _ _ _ _ _ hfr2 _ ih2 =>
              intro h1'
              apply ih2
              exact Env.find?_cons_of_fresh hfr2 h1'
            | cons_skip _ _ ih2 => exact ih2
          exact aux hrest (Env.find?_cons_self (.projInfo tbl) envCur)
        refine Or.inr ⟨ms, cA, sorts, bodies, envCur, List.mem_cons_self,
          fun k hk => blockTablesRunJ_isSome hrest (env_find?_append_isSome (L₁ := [_]) hk),
          fun b hb => (hbod b hb).2.2.1, rfl, hfindSelf⟩
      · exact Or.inl hold
    · exact Or.inr ⟨ms', cA', s', b', eC', List.mem_cons_of_mem _ hmem, his, hres, rfl, hfind⟩
  | cons_skip _ _ ih =>
    rcases ih hc with h1 | ⟨ms', cA', s', b', eC', hmem, his, hres, rfl, hfind⟩
    · exact Or.inl h1
    · exact Or.inr ⟨ms', cA', s', b', eC', List.mem_cons_of_mem _ hmem, his, hres, rfl, hfind⟩

private theorem consBlockInds_find?_at {p₁ : BlockShape md} {isRec : Bool} :
    ∀ {cvTas : List (ConstantVal md)} {i : Nat} {env : Env md},
      (cvTas.map (·.name)).Nodup →
      ∀ {j : Nat} {cvTa : ConstantVal md}, cvTas[j]? = some cvTa →
        (consBlockInds p₁ isRec cvTas i env).find? cvTa.name =
          some (.indInfo cvTa (blockCapsAt p₁ (i + j) isRec))
  | [], _, _, _, _, _, h => nomatch h
  | cv0 :: rest, i, env, hnd, j, cvTa, h => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [consBlockInds]
    cases j with
    | zero =>
      obtain rfl := Option.some.inj h
      have hne : ∀ {xs : List (ConstantVal md)} {k : Nat} {e : Env md},
          cv0.name ∉ xs.map (·.name) →
          (consBlockInds p₁ isRec xs k e).find? cv0.name = e.find? cv0.name := by
        intro xs
        induction xs with
        | nil => intro _ _ _; rfl
        | cons x xs' ih =>
          intro k e hnm
          simp only [List.map_cons, List.mem_cons, not_or] at hnm
          simp only [consBlockInds]
          rw [ih hnm.2]
          exact EnvExt.find?_cons_ne (fun heq => hnm.1 heq.symm)
      rw [hne hnd.1]
      have hself := Env.find?_cons_self (.indInfo cv0 (blockCapsAt p₁ i isRec)) env
      dsimp only [ConstantInfo.name, ConstantInfo.toConstantVal] at hself
      simpa using hself
    | succ j' =>
      simpa [Nat.add_assoc, Nat.add_comm 1 j'] using
        consBlockInds_find?_at (p₁ := p₁) (isRec := isRec) (i := i + 1)
          (env := ⟨.indInfo cv0 (blockCapsAt p₁ i isRec) :: env.consts⟩) hnd.2 h

private theorem consBlockRecsT_find?_at {find? : Key md → Option (ConstantInfo md)}
    {resolves : Expr md → Bool} {p : BlockShape md} :
    ∀ {m : Nat} {out : List (ConstantVal md × TargetMajor md × List (Expr md))} {env : Env md},
      (out.map (·.1.name)).Nodup →
      ∀ {j : Nat} {entry : ConstantVal md × TargetMajor md × List (Expr md)}, out[j]? = some entry →
        (consBlockRecsT find? resolves p m out env).find? entry.1.name =
          some (.recInfo entry.1 (p.majorIdxAt (m + j)) (p.rulePrefixAt (m + j))
            (tgtStoredRules find? resolves entry.1 (p.majorIdxAt (m + j)) (p.rulePrefixAt (m + j))
              entry.2.1 entry.2.2))
  | _, [], _, _, _, _, h => nomatch h
  | m, e0 :: rest, env, hnd, j, entry, h => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [consBlockRecsT]
    cases j with
    | zero =>
      obtain rfl := Option.some.inj h
      have hne : ∀ {xs : List (ConstantVal md × TargetMajor md × List (Expr md))} {k : Nat} {e : Env md},
          e0.1.name ∉ xs.map (·.1.name) →
          (consBlockRecsT find? resolves p k xs e).find? e0.1.name = e.find? e0.1.name := by
        intro xs
        induction xs with
        | nil => intro _ _ _; rfl
        | cons x xs' ih =>
          intro k e hnm
          simp only [List.map_cons, List.mem_cons, not_or] at hnm
          simp only [consBlockRecsT]
          rw [ih hnm.2]
          exact EnvExt.find?_cons_ne (fun heq => hnm.1 heq.symm)
      rw [hne hnd.1]
      have hself := Env.find?_cons_self
        (.recInfo e0.1 (p.majorIdxAt m) (p.rulePrefixAt m)
          (tgtStoredRules find? resolves e0.1 (p.majorIdxAt m) (p.rulePrefixAt m) e0.2.1 e0.2.2)) env
      dsimp only [ConstantInfo.name, ConstantInfo.toConstantVal] at hself
      simpa using hself
    | succ j' =>
      simpa [Nat.add_assoc, Nat.add_comm 1 j'] using
        consBlockRecsT_find?_at (find? := find?) (resolves := resolves) (p := p) (m := m + 1)
          (env := ⟨.recInfo e0.1 (p.majorIdxAt m) (p.rulePrefixAt m)
            (tgtStoredRules find? resolves e0.1 (p.majorIdxAt m) (p.rulePrefixAt m) e0.2.1 e0.2.2) :: env.consts⟩)
          hnd.2 h

private theorem blockTablesRunJ_find?_of_find {p : BlockShape md}
    {rows : List (MemberShape md × List (ConstantVal md × Nat) × List (List Level))}
    {env env' : Env md} (h : BlockTablesRunJ p rows env env') {k : Key md} {c : ConstantInfo md}
    (hf : env.find? k = some c) : env'.find? k = some c := by
  induction h with
  | nil => exact hf
  | @cons_table _ _ _ _ _ _ _ _ _ _ _ _ hfrT _ ih => exact ih (Env.find?_cons_of_fresh hfrT hf)
  | cons_skip _ _ ih => exact ih hf

private theorem consBlockRecsT_find?_of_find {find? : Key md → Option (ConstantInfo md)}
    {resolves : Expr md → Bool} {p : BlockShape md} :
    ∀ {m : Nat} {out : List (ConstantVal md × TargetMajor md × List (Expr md))} {env : Env md},
      (∀ e ∈ out, env.find? e.1.name = none) →
      (out.map (·.1.name)).Nodup →
      ∀ {k : Key md} {c : ConstantInfo md}, env.find? k = some c →
        (consBlockRecsT find? resolves p m out env).find? k = some c
  | _, [], _, _, _, _, _, hf => hf
  | m, e0 :: rest, env, hfr, hnd, k, c, hf => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [consBlockRecsT]
    refine consBlockRecsT_find?_of_find (fun e he => ?_) hnd.2
      (Env.find?_cons_of_fresh (hfr e0 List.mem_cons_self) hf)
    rw [Env.find?_cons]
    split
    · next heq =>
      simp only [ConstantInfo.name, ConstantInfo.toConstantVal] at heq
      exact absurd (heq ▸ List.mem_map_of_mem he) hnd.1
    · exact hfr e (List.mem_cons_of_mem _ he)

private theorem consSumCtors_find?_of_find {nP : Nat} :
    ∀ {cs : List (ConstantVal md × Nat)} {env : Env md},
      (∀ c ∈ cs, env.find? c.1.name = none) →
      (cs.map (·.1.name)).Nodup →
      ∀ {k : Key md} {ci : ConstantInfo md}, env.find? k = some ci →
        (Ix.Kernel.consSumCtors nP cs env).find? k = some ci
  | [], _, _, _, _, _, hf => hf
  | c0 :: rest, env, hfr, hnd, k, ci, hf => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [Ix.Kernel.consSumCtors]
    refine consSumCtors_find?_of_find (fun c hc => ?_) hnd.2
      (Env.find?_cons_of_fresh (hfr c0 List.mem_cons_self) hf)
    rw [Env.find?_cons]
    split
    · next heq =>
      simp only [ConstantInfo.name, ConstantInfo.toConstantVal] at heq
      exact absurd (heq ▸ List.mem_map_of_mem hc) hnd.1
    · exact hfr c (List.mem_cons_of_mem _ hc)

private theorem consSumCtors_find?_at {nP : Nat} :
    ∀ {cs : List (ConstantVal md × Nat)} {env : Env md},
      (cs.map (·.1.name)).Nodup →
      ∀ {c : ConstantVal md × Nat}, c ∈ cs →
        (Ix.Kernel.consSumCtors nP cs env).find? c.1.name = some (.ctorInfo c.1 nP c.2)
  | [], _, _, _, h => nomatch h
  | c0 :: rest, env, hnd, c, h => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [Ix.Kernel.consSumCtors]
    rcases List.mem_cons.mp h with rfl | hrest
    · have hne : ∀ {xs : List (ConstantVal md × Nat)} {e : Env md},
          c.1.name ∉ xs.map (·.1.name) →
          (Ix.Kernel.consSumCtors nP xs e).find? c.1.name = e.find? c.1.name := by
        intro xs
        induction xs with
        | nil => intro _ _; rfl
        | cons x xs' ih =>
          intro e hnm
          simp only [List.map_cons, List.mem_cons, not_or] at hnm
          simp only [Ix.Kernel.consSumCtors]
          rw [ih hnm.2]
          exact EnvExt.find?_cons_ne (fun heq => hnm.1 heq.symm)
      rw [hne hnd.1]
      exact Env.find?_cons_self (.ctorInfo c.1 nP c.2) env
    · exact consSumCtors_find?_at hnd.2 hrest

private theorem consBlockCtors_find?_of_find {nP : Nat} :
    ∀ {css : List (List (ConstantVal md × Nat))} {env : Env md},
      (∀ cs ∈ css, ∀ c ∈ cs, env.find? c.1.name = none) →
      (css.flatten.map (·.1.name)).Nodup →
      ∀ {k : Key md} {ci : ConstantInfo md}, env.find? k = some ci →
        (consBlockCtors nP css env).find? k = some ci
  | [], _, _, _, _, _, hf => hf
  | cs0 :: rest, env, hfr, hnd, k, ci, hf => by
    simp only [List.flatten_cons, List.map_append, List.nodup_append] at hnd
    simp only [consBlockCtors]
    refine consBlockCtors_find?_of_find (fun cs hcs c hc => ?_) hnd.2.1
      (consSumCtors_find?_of_find (fun c hc => hfr cs0 List.mem_cons_self c hc) hnd.1 hf)
    have hnm : c.1.name ∉ cs0.map (·.1.name) := fun hm =>
      hnd.2.2 c.1.name hm c.1.name (List.mem_map.mpr ⟨c, List.mem_flatten.mpr ⟨cs, hcs, hc⟩, rfl⟩) rfl
    have hne : ∀ {xs : List (ConstantVal md × Nat)} {e : Env md},
        c.1.name ∉ xs.map (·.1.name) →
        (Ix.Kernel.consSumCtors nP xs e).find? c.1.name = e.find? c.1.name := by
      intro xs
      induction xs with
      | nil => intro _ _; rfl
      | cons x xs' ih =>
        intro e hm
        simp only [List.map_cons, List.mem_cons, not_or] at hm
        simp only [Ix.Kernel.consSumCtors]
        rw [ih hm.2]
        exact EnvExt.find?_cons_ne (fun heq => hm.1 heq.symm)
    rw [hne hnm]
    exact hfr cs (List.mem_cons_of_mem _ hcs) c hc

private theorem consBlockCtors_find?_at {nP : Nat} :
    ∀ {css : List (List (ConstantVal md × Nat))} {env : Env md},
      (css.flatten.map (·.1.name)).Nodup →
      ∀ {cs : List (ConstantVal md × Nat)} {c : ConstantVal md × Nat},
        cs ∈ css → c ∈ cs →
        (consBlockCtors nP css env).find? c.1.name = some (.ctorInfo c.1 nP c.2)
  | [], _, _, _, _, hcs, _ => nomatch hcs
  | cs0 :: rest, env, hnd, cs, c, hcs, hc => by
    simp only [List.flatten_cons, List.map_append, List.nodup_append] at hnd
    simp only [consBlockCtors]
    rcases List.mem_cons.mp hcs with rfl | hrest
    · have hnm : c.1.name ∉ rest.flatten.map (·.1.name) := fun hm =>
        hnd.2.2 c.1.name (List.mem_map_of_mem hc) c.1.name hm rfl
      have hne : ∀ {xss : List (List (ConstantVal md × Nat))} {e : Env md},
          c.1.name ∉ xss.flatten.map (·.1.name) →
          (consBlockCtors nP xss e).find? c.1.name = e.find? c.1.name := by
        intro xss
        induction xss with
        | nil => intro _ _; rfl
        | cons xs xss' ih =>
          intro e hm
          simp only [List.flatten_cons, List.map_append, List.mem_append, not_or] at hm
          simp only [consBlockCtors]
          rw [ih hm.2]
          have hneS : ∀ {ys : List (ConstantVal md × Nat)} {e' : Env md},
              c.1.name ∉ ys.map (·.1.name) →
              (Ix.Kernel.consSumCtors nP ys e').find? c.1.name = e'.find? c.1.name := by
            intro ys
            induction ys with
            | nil => intro _ _; rfl
            | cons y ys' ihy =>
              intro e' hmy
              simp only [List.map_cons, List.mem_cons, not_or] at hmy
              simp only [Ix.Kernel.consSumCtors]
              rw [ihy hmy.2]
              exact EnvExt.find?_cons_ne (fun heq => hmy.1 heq.symm)
          exact hneS hm.1
      rw [hne hnm]
      exact consSumCtors_find?_at hnd.1 hc
    · exact consBlockCtors_find?_at hnd.2.1 hrest hc

/-- `StoreInv` preservation across a uniform inductive block step `DeclUniformRunJ` whenever
the post-step leaf embeds coherently (`EnvExtCoherent envLeaf' X'`) into a `StoreInv X'`
environment and satisfies `RecCtorsResolved envLeaf'`. -/
theorem storeInv_declUniformRunJ_of_coherent {J : Judgements md}
    {W : Env md → Nat → Expr md → Expr md → Prop}
    {envLeaf envLeaf' X' : Env md} {block : List (ConstantInfo md)} {nP : Nat}
    (hS : Open.StoreInv envLeaf) (hSX' : Open.StoreInv X')
    (hx' : EnvExtCoherent envLeaf' X') (hrc' : RecCtorsResolved envLeaf')
    (hrun : DeclUniformRunJ J W envLeaf block nP envLeaf') :
    Open.StoreInv envLeaf' := by
  have hExtAll : EnvExt envLeaf envLeaf' := hrun.envExt
  obtain ⟨w, h⟩ := hrun
  let envC := consBlockCtors w.p₁.nP w.ctorsAs w.env₁
  let envR := consBlockRecsT envC.find? (·.constsResolve envC) w.p₁ 0 w.out envC
  let envBare := genRecEnvR w.p₁ w.g.cls w.cvGs w.rd.recCls envC
  have hp1_members : w.p₁.members = w.p₀.members := by rw [h.inds_ok.head_sort]; rfl
  have h01 : ∀ k, (envLeaf.find? k).isSome = true → (w.env₁.find? k).isSome = true := by
    intro k hk; rw [h.inds_ok.env_eq]; exact consBlockInds_isSome hk
  have h1C : ∀ k, (w.env₁.find? k).isSome = true → (envC.find? k).isSome = true :=
    fun _ hk => consBlockCtors_isSome hk
  have hCR : ∀ k, (envC.find? k).isSome = true → (envR.find? k).isSome = true :=
    fun _ hk => consBlockRecsT_isSome hk
  have hR2 : ∀ k, (envR.find? k).isSome = true → (envLeaf'.find? k).isSome = true :=
    fun _ hk => blockTablesRunJ_isSome h.tables_ok hk
  have h02 : ∀ k, (envLeaf.find? k).isSome = true → (envLeaf'.find? k).isSome = true :=
    fun k hk => hR2 k (hCR k (h1C k (h01 k hk)))
  have h12 : ∀ k, (w.env₁.find? k).isSome = true → (envLeaf'.find? k).isSome = true :=
    fun k hk => hR2 k (hCR k (h1C k hk))
  have hC2 : ∀ k, (envC.find? k).isSome = true → (envLeaf'.find? k).isSome = true :=
    fun k hk => hR2 k (hCR k hk)
  have hB2 : ∀ k, (envBare.find? k).isSome = true → (envLeaf'.find? k).isSome = true := by
    intro k hk
    refine consBlockRecsBare_isSome_of_names hC2 (fun x hx => ?_) hk
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    have hq1 : q.1 ∈ w.cvGs := (List.of_mem_zip hq).1
    obtain ⟨i, hi, hiEq⟩ := List.getElem_of_mem hq1
    have hiR : i < w.p₁.recs.length := by rw [← h.recs_ok.gen.cvGs_len]; exact hi
    have hiOut : i < w.out.length := by rw [h.recs_ok.gen.out_len]; exact hiR
    have hiCls : i < w.rd.recCls.length := by rw [h.recs_ok.gen.recCls_len]; exact hiR
    obtain ⟨he1, _⟩ := h.recs_ok.gen.out_ok i w.cvGs[i] w.rd.recCls[i] w.out[i]
      (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hiCls) (List.getElem?_eq_getElem hiOut)
    dsimp only
    rw [← hiEq, ← he1]
    exact hR2 _ (consBlockRecsT_mem_isSome (List.getElem_mem hiOut))
  have hcvNames : w.cvTas.map (·.name) = w.p₀.memberNames := by
    apply List.ext_getElem
    · simp [h.inds_ok.len_eq, BlockShape.memberNames]
    · intro i hi1 _
      have hi_cv : i < w.cvTas.length := by simpa using hi1
      have hi_m : i < w.p₀.members.length := by rw [← h.inds_ok.len_eq]; exact hi_cv
      have hi_s : i < w.sorts.length := by rw [h.inds_ok.sorts_len]; exact hi_m
      obtain ⟨_, _, ⟨_, _, hEq⟩, _, _⟩ :=
        h.inds_ok.members_ok i w.p₀.members[i] w.cvTas[i] w.sorts[i]
          (List.getElem?_eq_getElem hi_m) (List.getElem?_eq_getElem hi_cv)
          (List.getElem?_eq_getElem hi_s)
      have hn : w.cvTas[i].name = w.p₀.members[i].cvT.name := by rw [hEq]
      simpa [BlockShape.memberNames] using hn
  have hCtorsNames : (w.ctorsAs.flatten).map (·.1.name) = w.p₀.allCtors.map (·.1.name) := by
    have hmap : w.ctorsAs.map (List.map (·.1.name)) =
        w.p₀.members.map (fun ms => ms.ctors.map (·.1.name)) := by
      apply List.ext_getElem
      · simp [h.ctors_ok.1, hp1_members]
      · intro i hi1 hi2
        have hi_c : i < w.ctorsAs.length := by simpa using hi1
        have hi_p0 : i < w.p₀.members.length := by simpa using hi2
        have hi_p1 : i < w.p₁.members.length := by rw [hp1_members]; exact hi_p0
        have hi_s : i < w.sortsss.length := by rw [h.ctors_ok.2.1]; exact hi_p1
        have hi_cv : i < w.cvTas.length := by rw [h.inds_ok.len_eq]; exact hi_p0
        obtain ⟨hl1, hl2, hall⟩ := h.ctors_ok.2.2 i w.p₁.members[i] w.cvTas[i] w.ctorsAs[i] w.sortsss[i]
          (List.getElem?_eq_getElem hi_p1) (List.getElem?_eq_getElem hi_cv)
          (List.getElem?_eq_getElem hi_c) (List.getElem?_eq_getElem hi_s)
        simp only [List.getElem_map]
        have hm_eq : w.p₁.members[i] = w.p₀.members[i] := by
          have := congrArg (fun l => l[i]?) hp1_members
          rw [List.getElem?_eq_getElem hi_p1, List.getElem?_eq_getElem hi_p0] at this
          exact Option.some.inj this
        rw [← hm_eq]
        apply List.ext_getElem
        · simp [hl1]
        · intro j hj1 hj2
          have hj_c : j < w.ctorsAs[i].length := by simpa using hj1
          have hj_m : j < w.p₁.members[i].ctors.length := by simpa using hj2
          have hj_s : j < w.sortsss[i].length := by rw [hl2]; exact hj_m
          simp only [List.getElem_map]
          obtain ⟨_, _, _, ⟨_, _, hEq⟩, _⟩ := hall j w.p₁.members[i].ctors[j] w.ctorsAs[i][j]
            w.sortsss[i][j] (List.getElem?_eq_getElem hj_m) (List.getElem?_eq_getElem hj_c)
            (List.getElem?_eq_getElem hj_s)
          rw [hEq]
    calc (w.ctorsAs.flatten).map (·.1.name)
        = (w.ctorsAs.map (List.map (·.1.name))).flatten := by rw [List.map_flatten]
      _ = (w.p₀.members.map (fun ms => ms.ctors.map (·.1.name))).flatten := by rw [hmap]
      _ = (w.p₀.members.flatMap (·.ctors)).map (·.1.name) := by
          simp only [List.flatMap, List.map_flatten, List.map_map]; rfl
      _ = w.p₀.allCtors.map (·.1.name) := rfl
  have hCtorFresh : ∀ cs ∈ w.ctorsAs, ∀ c ∈ cs, w.env₁.find? c.1.name = none := by
    intro cs hcs c hc
    obtain ⟨mi, hmi, rfl⟩ := List.getElem_of_mem hcs
    obtain ⟨ci, hci, rfl⟩ := List.getElem_of_mem hc
    have hmi1 : mi < w.p₁.members.length := by rw [← h.ctors_ok.1]; exact hmi
    have hmi2 : mi < w.sortsss.length := by rw [h.ctors_ok.2.1]; exact hmi1
    have hmi3 : mi < w.cvTas.length := by rw [h.inds_ok.len_eq, ← hp1_members]; exact hmi1
    obtain ⟨hl1, hl2, hall⟩ := h.ctors_ok.2.2 mi w.p₁.members[mi] w.cvTas[mi] w.ctorsAs[mi] w.sortsss[mi]
      (List.getElem?_eq_getElem hmi1) (List.getElem?_eq_getElem hmi3)
      (List.getElem?_eq_getElem hmi) (List.getElem?_eq_getElem hmi2)
    have hci1 : ci < w.p₁.members[mi].ctors.length := by rw [← hl1]; exact hci
    have hci2 : ci < w.sortsss[mi].length := by rw [hl2]; exact hci1
    obtain ⟨_, _, _, ⟨_, hcrun, hEq⟩, _⟩ := hall ci w.p₁.members[mi].ctors[ci] w.ctorsAs[mi][ci]
      w.sortsss[mi][ci] (List.getElem?_eq_getElem hci1) (List.getElem?_eq_getElem hci)
      (List.getElem?_eq_getElem hci2)
    rw [hEq]
    exact Option.isNone_iff_eq_none.mp hcrun.1
  have hOutInfo : ∀ (m : Nat) (hm : m < w.out.length),
      ∃ rc, w.p₁.recs[m]? = some rc ∧ w.out[m].1.name = rc.cvR.name ∧
        envC.find? w.out[m].1.name = none := by
    intro m hm
    have hG := h.recs_ok.gen
    have hmr : m < w.p₁.recs.length := by rw [← hG.out_len]; exact hm
    have hone := h.recs_ok.classes.recs_one
    simp only [Bool.and_eq_true, beq_iff_eq] at hone
    have hrcm : w.rd.recCls[m]? = some m := by
      rw [hone.2, List.getElem?_range (by rw [← hone.1]; exact hmr)]
    have hcg : m < w.cvGs.length := by rw [hG.cvGs_len]; exact hmr
    have hcr : m < w.cvRis.length := by rw [hG.cvRis_len]; exact hmr
    obtain ⟨he1, _⟩ := hG.out_ok m w.cvGs[m] m w.out[m] (List.getElem?_eq_getElem hcg) hrcm
      (List.getElem?_eq_getElem hm)
    obtain ⟨_, _, _, gty, _, ⟨ty, hrun, hcv⟩, _, _, _⟩ := hG.recTys_ok m w.p₁.recs[m] w.cvRis[m] m
      w.cvGs[m] (List.getElem?_eq_getElem hmr) (List.getElem?_eq_getElem hcr) hrcm
      (List.getElem?_eq_getElem hcg)
    refine ⟨w.p₁.recs[m], List.getElem?_eq_getElem hmr, by rw [he1, hcv], ?_⟩
    rw [he1, hcv]
    exact Option.isNone_iff_eq_none.mp hrun.1
  have hOutNames : w.out.map (·.1.name) = w.p₁.recs.map (·.cvR.name) := by
    apply List.ext_getElem
    · simp [h.recs_ok.gen.out_len]
    · intro m hm1 _
      have hm : m < w.out.length := by simpa using hm1
      have hmr : m < w.p₁.recs.length := by rw [← h.recs_ok.gen.out_len]; exact hm
      obtain ⟨rc, hrcm, hn, _⟩ := hOutInfo m hm
      rw [List.getElem?_eq_getElem hmr] at hrcm
      cases hrcm
      simp [hn]
  have hOutFresh : ∀ e ∈ w.out, envC.find? e.1.name = none := by
    intro e he
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem he
    obtain ⟨_, _, _, hfr⟩ := hOutInfo m hm
    exact hfr
  have hwf' : EnvWF envLeaf' := by
    intro c hc
    have hcohWF : envLeaf'.find? c.name = some c → ConstResolvesIn envLeaf' c → ConstWF envLeaf' c := by
      intro hf hres
      obtain ⟨cX, hcX, hcoh⟩ := hx'.find hf
      exact constWF_of_constCoherent_resolves hSX'.wf hcX hcoh hres
    rcases blockTablesRunJ_consts_mem h.tables_ok hc with hR | ⟨ms, cA, sorts, bodies, envCur, _, his, hresB, rfl, hfT⟩
    · rcases consBlockRecsT_consts_mem hR with hC | ⟨j, entry, hj, rfl⟩
      · rcases consBlockCtors_consts_mem hC with h1 | ⟨cs, hcs, cA, hcA, rfl⟩
        · rw [h.inds_ok.env_eq] at h1
          rcases consBlockInds_consts_mem h1 with h0 | ⟨j, cvTa, hj, rfl⟩
          · exact Ix.Kernel.Model.constWF_mono h02 (hS.wf c h0)
          · have hf1 : w.env₁.find? cvTa.name = some (.indInfo cvTa (blockCapsAt w.p₁ (0 + j) (blockRawRec w.p₀))) := by
              rw [h.inds_ok.env_eq]
              exact consBlockInds_find?_at (p₁ := w.p₁) (isRec := blockRawRec w.p₀) (i := 0) (env := envLeaf)
                (by rw [hcvNames]; exact h.members_nodup) hj
            have hfC : envC.find? cvTa.name = some (.indInfo cvTa (blockCapsAt w.p₁ (0 + j) (blockRawRec w.p₀))) :=
              consBlockCtors_find?_of_find hCtorFresh (by rw [hCtorsNames]; exact h.ctors_nodup) hf1
            have hfR : envR.find? cvTa.name = some (.indInfo cvTa (blockCapsAt w.p₁ (0 + j) (blockRawRec w.p₀))) :=
              consBlockRecsT_find?_of_find hOutFresh (by rw [hOutNames]; exact h.recs_ok.gen.names_nodup) hfC
            have hf2 := blockTablesRunJ_find?_of_find h.tables_ok hfR
            have hj_len : j < w.cvTas.length := (List.getElem?_eq_some_iff.mp hj).1
            have hj_m : j < w.p₀.members.length := by rw [← h.inds_ok.len_eq]; exact hj_len
            have hj_s : j < w.sorts.length := by rw [h.inds_ok.sorts_len]; exact hj_m
            obtain ⟨_, _, ⟨ty', hcrun, hEq⟩, _, _⟩ :=
              h.inds_ok.members_ok j w.p₀.members[j] cvTa w.sorts[j]
                (List.getElem?_eq_getElem hj_m) hj (List.getElem?_eq_getElem hj_s)
            have htyRes : cvTa.type.constsResolve envLeaf' = true := by
              rw [hEq]; exact constsResolve_mono_isSome h02 hcrun.2.2.2.2.2.2.2.2.1
            exact hcohWF hf2 ⟨htyRes, (fun _ _ _ h0 => nomatch h0),
              (fun _ _ _ _ h0 => nomatch h0), (fun _ h0 => nomatch h0)⟩
        · have hfC : envC.find? cA.1.name = some (.ctorInfo cA.1 w.p₁.nP cA.2) :=
            consBlockCtors_find?_at (by rw [hCtorsNames]; exact h.ctors_nodup) hcs hcA
          have hfR : envR.find? cA.1.name = some (.ctorInfo cA.1 w.p₁.nP cA.2) :=
            consBlockRecsT_find?_of_find hOutFresh (by rw [hOutNames]; exact h.recs_ok.gen.names_nodup) hfC
          have hf2 := blockTablesRunJ_find?_of_find h.tables_ok hfR
          obtain ⟨mi, hmi, rfl⟩ := List.getElem_of_mem hcs
          obtain ⟨ci, hci, rfl⟩ := List.getElem_of_mem hcA
          have hmi1 : mi < w.p₁.members.length := by rw [← h.ctors_ok.1]; exact hmi
          have hmi2 : mi < w.sortsss.length := by rw [h.ctors_ok.2.1]; exact hmi1
          have hmi3 : mi < w.cvTas.length := by rw [h.inds_ok.len_eq, ← hp1_members]; exact hmi1
          obtain ⟨hl1, hl2, hall⟩ := h.ctors_ok.2.2 mi w.p₁.members[mi] w.cvTas[mi] w.ctorsAs[mi] w.sortsss[mi]
            (List.getElem?_eq_getElem hmi1) (List.getElem?_eq_getElem hmi3)
            (List.getElem?_eq_getElem hmi) (List.getElem?_eq_getElem hmi2)
          have hci1 : ci < w.p₁.members[mi].ctors.length := by rw [← hl1]; exact hci
          have hci2 : ci < w.sortsss[mi].length := by rw [hl2]; exact hci1
          obtain ⟨_, _, _, ⟨ty', hcrun, hEq⟩, _⟩ := hall ci w.p₁.members[mi].ctors[ci] w.ctorsAs[mi][ci]
            w.sortsss[mi][ci] (List.getElem?_eq_getElem hci1) (List.getElem?_eq_getElem hci)
            (List.getElem?_eq_getElem hci2)
          have htyRes : (w.ctorsAs[mi][ci]).1.type.constsResolve envLeaf' = true := by
            rw [hEq]; exact constsResolve_mono_isSome h12 hcrun.2.2.2.2.2.2.2.2.1
          exact hcohWF hf2 ⟨htyRes, (fun _ _ _ h0 => nomatch h0),
            (fun _ _ _ _ h0 => nomatch h0), (fun _ h0 => nomatch h0)⟩
      · have hfR : envR.find? entry.1.name =
            some (.recInfo entry.1 (w.p₁.majorIdxAt (0 + j)) (w.p₁.rulePrefixAt (0 + j))
              (tgtStoredRules envC.find? (·.constsResolve envC) entry.1
                (w.p₁.majorIdxAt (0 + j)) (w.p₁.rulePrefixAt (0 + j)) entry.2.1 entry.2.2)) :=
          consBlockRecsT_find?_at (find? := envC.find?) (resolves := (·.constsResolve envC))
            (p := w.p₁) (m := 0) (env := envC)
            (by rw [hOutNames]; exact h.recs_ok.gen.names_nodup) hj
        have hf2 := blockTablesRunJ_find?_of_find h.tables_ok hfR
        have hjOut : j < w.out.length := (List.getElem?_eq_some_iff.mp hj).1
        have hjR : j < w.p₁.recs.length := by rw [← h.recs_ok.gen.out_len]; exact hjOut
        have hjG : j < w.cvGs.length := by rw [h.recs_ok.gen.cvGs_len]; exact hjR
        have hjRi : j < w.cvRis.length := by rw [h.recs_ok.gen.cvRis_len]; exact hjR
        have hjCls : j < w.rd.recCls.length := by rw [h.recs_ok.gen.recCls_len]; exact hjR
        obtain ⟨he1, _, hlenRhss, hgenRules⟩ := h.recs_ok.gen.out_ok j w.cvGs[j] w.rd.recCls[j] entry
          (List.getElem?_eq_getElem hjG) (List.getElem?_eq_getElem hjCls) hj
        obtain ⟨_, _, _, gty, _, ⟨ty', hcrun, hEq⟩, _, _, _⟩ :=
          h.recs_ok.gen.recTys_ok j w.p₁.recs[j] w.cvRis[j] w.rd.recCls[j] w.cvGs[j]
            (List.getElem?_eq_getElem hjR) (List.getElem?_eq_getElem hjRi)
            (List.getElem?_eq_getElem hjCls) (List.getElem?_eq_getElem hjG)
        have htyRes : entry.1.type.constsResolve envLeaf' = true := by
          rw [he1, hEq]; exact constsResolve_mono_isSome hC2 hcrun.2.2.2.2.2.2.2.2.1
        have hrhssRes : ∀ rhs ∈ entry.2.2, rhs.constsResolve envBare = true := by
          intro rhs hrhs
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hrhs
          have hkC : k < (w.g.ctors.getD w.rd.recCls[j] []).length := by rw [← hlenRhss]; exact hk
          obtain ⟨_, _, _, _, _, _, _, hcr, _, _, _⟩ :=
            hgenRules k (w.g.ctors.getD w.rd.recCls[j] [])[k] entry.2.2[k]
              (List.getElem?_eq_getElem hkC) (List.getElem?_eq_getElem hk)
          exact hcr
        exact hcohWF hf2
          ⟨htyRes, (fun _ _ _ h0 => nomatch h0), (fun _ _ _ _ hrec rl hrl => by
            cases hrec
            exact tgtStoredRules_resolves hC2 hB2 hrhssRes hrl),
          (fun _ h0 => nomatch h0)⟩
    · refine hcohWF hfT ⟨rfl, (fun _ _ _ h0 => nomatch h0), (fun _ _ _ _ h0 => nomatch h0),
        fun tbl hp i b hb => ?_⟩
      cases hp
      have hbMem : b ∈ bodies.toList := by
        dsimp only at hb
        cases bodies with
        | mk l => exact List.mem_of_getElem? (by simpa using hb)
      exact constsResolve_mono_isSome his (hresB b hbMem)
  have hrcS' : RecCtorsStored envLeaf' :=
    recCtorsStored_of_envExtCoherent hSX'.rec_ctors hx' hwf' hrc'
  have hproj' : ProjOkT envLeaf' := by
    intro n tbl hf i hi
    have hmem : ConstantInfo.projInfo tbl ∈ envLeaf'.consts := List.mem_of_find?_eq_some hf
    rcases blockTablesRunJ_consts_mem h.tables_ok hmem with hR | ⟨ms, cA, sorts, bodies, _, hrow, _, _, heqT, _⟩
    · have hold : envLeaf.find? n = some (.projInfo tbl) := by
        rcases consBlockRecsT_consts_mem hR with hC | ⟨_, _, _, h0⟩
        · rcases consBlockCtors_consts_mem hC with h1 | ⟨_, _, _, _, h0⟩
          · rw [h.inds_ok.env_eq] at h1
            rcases consBlockInds_consts_mem h1 with h0 | ⟨_, _, _, h0⟩
            · cases hf0 : envLeaf.find? n with
              | none =>
                exfalso
                have := hwf' _ hmem
                -- `c ∈ envLeaf.consts` means `envLeaf.find? c.name` is `some`
                have hnm : (ConstantInfo.projInfo tbl).name = n := Env.find?_name hf
                have hne : ∀ {L : List (ConstantInfo md)} {x : ConstantInfo md},
                    x ∈ L → L.find? (·.name == x.name) = none → False := by
                  intro L x hx hfn
                  have := List.find?_eq_none.mp hfn x hx
                  simp at this
                exact hne h0 (by rw [hnm]; exact hf0)
              | some ci0 =>
                have hf2 := hExtAll.find hf0
                rw [hf] at hf2
                obtain rfl := Option.some.inj hf2
                rfl
            · exact nomatch h0
          · exact nomatch h0
        · exact nomatch h0
      exact TowerHead.mono (fun _ _ _ hf0 => hExtAll.find hf0) (hS.proj_ok n tbl hold i hi)
    · cases heqT
      have hmsMem : ms ∈ w.p₁.members := (List.of_mem_zip hrow).1
      rw [hp1_members] at hmsMem
      obtain ⟨mi, hmi, hmsEq⟩ := List.getElem_of_mem hmsMem
      have hmiCv : mi < w.cvTas.length := by rw [h.inds_ok.len_eq]; exact hmi
      have hmiS : mi < w.sorts.length := by rw [h.inds_ok.sorts_len]; exact hmi
      obtain ⟨_, _, ⟨_, _, hEqT⟩, _, _⟩ :=
        h.inds_ok.members_ok mi w.p₀.members[mi] w.cvTas[mi] w.sorts[mi]
          (List.getElem?_eq_getElem hmi) (List.getElem?_eq_getElem hmiCv)
          (List.getElem?_eq_getElem hmiS)
      have hsT : (envLeaf'.find? ms.cvT.name).isSome = true := by
        have hnm : w.cvTas[mi].name = ms.cvT.name := by rw [hEqT, hmsEq]
        rw [← hnm]
        apply h12
        rw [h.inds_ok.env_eq]
        exact consBlockInds_mem_isSome (List.getElem_mem hmiCv)
      have hcsMem : [cA] ∈ w.ctorsAs := (List.of_mem_zip (List.of_mem_zip hrow).2).1
      have hsC : (envLeaf'.find? cA.1.name).isSome = true :=
        hC2 _ (consBlockCtors_mem_isSome hcsMem List.mem_cons_self)
      obtain ⟨tblX, hfX, hcg⟩ := hx'.find_proj_coh hf
      obtain ⟨hsn, hlps, hnP, hct, hnF, hss, _, hoff, _⟩ := ProjTable.canonNonPropGuards_eq_fields hcg
      obtain ⟨h1, h2, h3, ⟨cvT, caps, hTX, hTlps, hTsp⟩, ⟨cvC, hCX, hClps, hCsp⟩, _⟩ :=
        hSX'.proj_ok n tblX hfX i (hnF ▸ hi)
      dsimp only [ProjTable.entry] at h1 h2 h3 hTX hTlps hTsp hCX hClps hCsp ⊢
      rw [← hsn] at h1 hTX hCsp
      rw [← hct] at h2 hCX
      rw [← hnF] at h3 hCX hCsp
      rw [← hlps] at hTlps hClps hCsp
      rw [← hnP] at hTsp hCX hCsp
      rw [← hss] at hTsp
      exact ⟨h1, h2, h3,
        ⟨cvT, caps, hx'.find?_isSome_eq_nonThmProj hTX rfl hsT, hTlps, hTsp⟩,
        ⟨cvC, hx'.find?_isSome_eq_nonThmProj hCX rfl hsC, hClps, hCsp⟩,
        Or.inl (Nat.le_refl 1)⟩
  exact ⟨hwf', hrcS', hproj'⟩

/-- Every `rulesJNDIn X` declaration step preserves `Open.StoreInv envLeaf` (hence `EnvWF envLeaf`)
without needing `PrimEnableValidND` or `EnvModelTU` on the leaf, given coherent post-step
embedding into a `StoreInv X'` glued environment. -/
theorem declRunJ_rulesJNDIn_preserves_storeInv {envLeaf envLeaf' X X' : Env md} {d : Declaration md}
    (hS : Open.StoreInv envLeaf) (hSX' : Open.StoreInv X')
    (hx' : EnvExtCoherent envLeaf' X') (hrc' : RecCtorsResolved envLeaf')
    (hrun : DeclRunJ (Semantics.rulesJNDIn X) (DeclUniformRunJ Semantics.rulesJND Rules.RedND envLeaf) envLeaf d envLeaf') :
    Open.StoreInv envLeaf' := by
  cases d with
  | defnDecl _ _ _ => exact storeInv_declDefnRunJ (judgeFrames_rulesJNDIn X envLeaf) hS hrun
  | thmDecl _ _ => exact storeInv_declThmRunJ (judgeFrames_rulesJNDIn X envLeaf) hS hrun
  | opaqueDecl _ _ => exact storeInv_declOpaqueRunJ (judgeFrames_rulesJNDIn X envLeaf) hS hrun
  | axiomDecl _ => exact storeInv_declAxiomRunJ (judgeFrames_rulesJNDIn X envLeaf) hS hrun
  | basisDecl _ => exact storeInv_basis hS hrun
  | quotDecl k _ =>
    cases k with
    | type => exact storeInv_basis hS hrun
    | ctor | lift | ind | sound => subst hrun; exact hS
  | indDecl block _ =>
    simp only [DeclRunJ] at hrun
    cases hpin : basisPinHit block with
    | some _ => rw [hpin] at hrun; exact storeInv_basis hS hrun
    | none => rw [hpin] at hrun; exact storeInv_declUniformRunJ_of_coherent hS hSX' hx' hrc' hrun

/-- Every `rulesJNDIn X` declaration step preserves `NatOpGuardInv envLeaf`. -/
theorem declRunJ_rulesJNDIn_preserves_natOpGuardInv {envLeaf envLeaf' X : Env md} {d : Declaration md}
    (hnop : NatOpGuardInv envLeaf)
    (hrun : DeclRunJ (Semantics.rulesJNDIn X) (DeclUniformRunJ Semantics.rulesJND Rules.RedND envLeaf) envLeaf d envLeaf') :
    NatOpGuardInv envLeaf' := by
  have hnoNew : ∀ (env₂ : Env md), EnvExt envLeaf env₂ →
      (∀ c, (c ∈ natOpNames ∨ c ∈ natDivModNames) →
        ∀ cv v hint, env₂.find? c = some (.defnInfo cv v hint) →
          envLeaf.find? c = some (.defnInfo cv v hint)) →
      NatOpGuardInv env₂ := by
    intro env₂ hext hsame c hc hst
    unfold natOpStored at hst
    cases hf : env₂.find? c with
    | none => rw [hf] at hst; exact nomatch hst
    | some ci =>
      rw [hf] at hst
      cases ci with
      | defnInfo cv v hint =>
        have hst0 : natOpStored envLeaf c = true := by
          unfold natOpStored; rw [hsame c hc cv v hint hf]
        exact natOpGuard_ext hext (hnop c hc hst0)
      | _ => exact nomatch hst
  have hext : EnvExt envLeaf envLeaf' :=
    declRunJ_envExt (fun hb => basisRun_envExt hb) (fun hI => hI.envExt) hrun
  cases d with
  | defnDecl cv _ hint =>
    obtain ⟨type', value', _, _, rfl, hnat, hdm⟩ := hrun
    intro c hc hst
    by_cases hceq : cv.name = c
    · subst hceq
      rcases hc with hn | hd
      · exact (hnat (List.contains_iff_mem.mpr hn)).1
      · have hdiv := (hdm (List.contains_iff_mem.mpr hd)).1
        unfold divModEnvGuard at hdiv
        simp only [Bool.and_eq_true] at hdiv
        exact hdiv.1.1.1.1
    · have hst0 : natOpStored envLeaf c = true := by
        unfold natOpStored at hst ⊢
        have hfEq : Env.find? ⟨.defnInfo ⟨cv.name, cv.levelParams, type'⟩ value' hint :: envLeaf.consts⟩ c =
            envLeaf.find? c := by
          rw [Env.find?_cons]
          split
          · next heq => exact absurd heq hceq
          · rfl
        rw [hfEq] at hst
        exact hst
      exact natOpGuard_ext hext (hnop c hc hst0)
  | thmDecl _ _ =>
    obtain ⟨_, _, _, _, _, rfl⟩ := hrun
    refine hnoNew _ hext fun _ _ _ _ _ hf => ?_
    rw [Env.find?_cons] at hf
    split at hf
    · exact nomatch hf
    · exact hf
  | opaqueDecl _ _ =>
    obtain ⟨_, _, _, _, rfl⟩ := hrun
    refine hnoNew _ hext fun _ _ _ _ _ hf => ?_
    rw [Env.find?_cons] at hf
    split at hf
    · exact nomatch hf
    · exact hf
  | axiomDecl _ =>
    rcases hrun with ⟨_, rfl⟩ | ⟨_, _, hbr⟩
    · exact hnop
    · rcases hbr with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩
      · refine hnoNew _ hext fun _ _ _ _ _ hf => ?_
        rw [Env.find?_cons] at hf
        split at hf
        · exact nomatch hf
        · exact hf
      · exact hnop
  | basisDecl kind =>
    exact declRunJ_preserves_natOpGuardInv (d := .basisDecl kind) hnop hrun
  | quotDecl k cv =>
    cases k with
    | type => exact declRunJ_preserves_natOpGuardInv (d := .quotDecl .type cv) hnop hrun
    | ctor | lift | ind | sound => subst hrun; exact hnop
  | indDecl block nP =>
    simp only [DeclRunJ] at hrun
    cases hpin : basisPinHit block with
    | some kind =>
      rw [hpin] at hrun
      exact declRunJ_preserves_natOpGuardInv (d := .basisDecl kind) hnop hrun
    | none =>
      rw [hpin] at hrun
      have hrun' : DeclRunJ rulesJND (DeclUniformRunJ rulesJND Rules.RedND envLeaf) envLeaf (.indDecl block nP) envLeaf' := by
        simp only [DeclRunJ, hpin]; exact hrun
      exact declRunJ_preserves_natOpGuardInv_uniform hnop hrun'

/-! ### Weakening `DeclRunJ (rulesJNDIn X)` into `DeclRunJ rulesJND X` -/

private theorem declBasisRun_weaken_assumed {env env₂ X : Env md} {kind : BasisKind}
    (hext : EnvExtAssumed env X)
    (hfresh : ∀ c ∈ kind.declsA, X.find? c.name = none)
    (h : DeclBasisRun env kind env₂) :
    env₂ = ⟨kind.declsA.reverse ++ env.consts⟩ ∧
    DeclBasisRun X kind ⟨kind.declsA.reverse ++ X.consts⟩ := by
  obtain ⟨hquot, hinst⟩ := h
  obtain ⟨henv₂, hinstX⟩ := BasisInstallRun.weaken hinst hfresh
  exact ⟨henv₂, ⟨fun hk => hext.find_ind (hquot hk), hinstX⟩⟩

private theorem constantValRunJ_rulesJNDIn_weaken {env X : Env md}
    (hext : EnvExtAssumed env X) {cv : ConstantVal md} {type' : Expr md}
    (hfresh : X.find? cv.name = none)
    (h : ConstantValRunJ (Semantics.rulesJNDIn X) env cv type') :
    ConstantValRunJ Semantics.rulesJND X cv type' := by
  obtain ⟨_, h2, h3, h4, h5, h6, h7, h8, h9, stype, u, h10, h11⟩ := h
  exact ⟨Option.isNone_iff_eq_none.mpr hfresh, h2, h3, h4, h5, h6, h7, h8,
    hext.constsResolve_mono h9, stype, u, h10, h11⟩

private theorem valueFrontRunJ_rulesJNDIn_weaken {env X : Env md}
    (hext : EnvExtAssumed env X) {cv : ConstantVal md} {value type' value' : Expr md}
    (h : ValueFrontRunJ (Semantics.rulesJNDIn X) env cv value type' value') :
    ValueFrontRunJ Semantics.rulesJND X cv value type' value' := by
  obtain ⟨h1, h2, h3, h4, h5, vtype, h6, h7⟩ := h
  exact ⟨h1, h2, h3, h4, hext.constsResolve_mono h5, vtype, h6, h7⟩

private theorem divModCertGuard_mono {env X : Env md} (hext : EnvExtAssumed env X)
    {c : Key md} {annVal : Expr md} {hyps : List (Expr md)} {eqE proof : Expr md}
    (hg : divModCertGuard env c annVal hyps eqE proof = true) :
    divModCertGuard X c annVal hyps eqE proof = true := by
  unfold divModCertGuard at hg ⊢
  simp only [Bool.and_eq_true, List.all_eq_true] at hg ⊢
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hg
  exact ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, hext.constsResolve_mono h4⟩,
    fun e he => hext.constsResolve_mono (h5 e he)⟩, hext.constsResolve_mono h6⟩

private theorem divModCertsJ_rulesJNDIn_weaken {env X : Env md}
    (hext : EnvExtAssumed env X) {c : Key md} {annVal : Expr md} :
    ∀ {stmts : List (List (Expr md) × Expr md)} {proofs : List (Expr md)},
      DivModCertsJ (Semantics.rulesJNDIn X) env c annVal stmts proofs →
      DivModCertsJ Semantics.rulesJND X c annVal stmts proofs
  | _, _, .nil => .nil
  | _, _, .cons hg ha hi hd rest =>
    .cons (divModCertGuard_mono hext hg) ha hi hd (divModCertsJ_rulesJNDIn_weaken hext rest)

/-- **Non-inductive declaration weakening under `EnvExtAssumed env X`**:
transfers any `rulesJNDIn X` declaration run for `defnDecl`, `thmDecl`, `opaqueDecl`,
`axiomDecl`, `basisDecl`, `quotDecl`, or pinned-basis `indDecl` directly into
`DeclRunJ rulesJND (DeclUniformRunJ rulesJND Rules.RedND X) X` — even when `env` uses `.axiomInfo`
placeholders for `X`'s `.thmInfo` declarations and omits `envB`'s certificate theorems! -/
theorem declRunJ_rulesJNDIn_weaken_nonInd {env env' X : Env md} {d : Declaration md}
    (hext : EnvExtAssumed env X)
    (hfresh : DeclFresh X d)
    (hnonInd : ∀ block nP, d = .indDecl block nP → basisPinHit block ≠ none)
    (hrun : DeclRunJ (Semantics.rulesJNDIn X) (DeclUniformRunJ Semantics.rulesJND Rules.RedND env) env d env') :
    env' = env ∨
    ∃ added, env' = ⟨added ++ env.consts⟩ ∧
      DeclRunJ Semantics.rulesJND (DeclUniformRunJ Semantics.rulesJND Rules.RedND X) X d ⟨added ++ X.consts⟩ := by
  cases d with
  | defnDecl cv value hint =>
    obtain ⟨type', value', hcv, hvf, rfl, hnat, hdm⟩ := hrun
    have hpsh : cv.name.isProjFnShape = false := hcv.2.2.1
    let ci : ConstantInfo md := .defnInfo ⟨cv.name, cv.levelParams, type'⟩ value' hint
    have hext1 : EnvExtAssumed ⟨ci :: env.consts⟩ ⟨ci :: X.consts⟩ :=
      hext.cons_same ci (fun _ _ h0 => nomatch h0) fun T _ _ _ heq => by
        dsimp only [ci, ConstantInfo.name, ConstantInfo.toConstantVal] at heq
        have hpr := Semantics.projTableName_isProjFnShape T
        rw [← heq, hpsh] at hpr
        exact nomatch hpr
    refine Or.inr ⟨[ci], rfl, type', value',
      constantValRunJ_rulesJNDIn_weaken hext hfresh hcv,
      valueFrontRunJ_rulesJNDIn_weaken hext hvf, rfl, ?_, ?_⟩
    · intro hn
      obtain ⟨g1, g2, g3⟩ := hnat hn
      refine ⟨hext1.natOpGuard_mono g1, ?_, g3⟩
      rw [List.all_eq_true] at g2 ⊢
      exact fun x hx => hext1.natOpStoredOk_mono (g2 x hx)
    · intro hd
      obtain ⟨hdg, proofs, hpg, hcs⟩ := hdm hd
      refine ⟨hext1.divModEnvGuard_mono hdg, proofs, ?_, divModCertsJ_rulesJNDIn_weaken hext hcs⟩
      unfold divModCertsGuard at hpg ⊢
      rw [List.all_eq_true] at hpg ⊢
      exact fun p hp => divModCertGuard_mono hext (hpg p hp)
  | thmDecl cv value =>
    obtain ⟨type', value', hcv, hprop, hvf, rfl⟩ := hrun
    exact Or.inr ⟨[.thmInfo ⟨cv.name, cv.levelParams, type'⟩ value'], rfl,
      type', value',
      constantValRunJ_rulesJNDIn_weaken hext hfresh hcv,
      hprop,
      valueFrontRunJ_rulesJNDIn_weaken hext hvf, rfl⟩
  | opaqueDecl cv value =>
    obtain ⟨type', value', hcv, hvf, rfl⟩ := hrun
    exact Or.inr ⟨[.axiomInfo ⟨cv.name, cv.levelParams, type'⟩], rfl,
      type', value',
      constantValRunJ_rulesJNDIn_weaken hext hfresh hcv,
      valueFrontRunJ_rulesJNDIn_weaken hext hvf, rfl⟩
  | axiomDecl cv =>
    rcases hrun with ⟨hqs, rfl⟩ | ⟨type', hcv, hbr⟩
    · exact Or.inl rfl
    · rcases hbr with ⟨hstd, rfl⟩ | ⟨_, _, _, _, rfl⟩
      · have hpc : cv.name = propextName ∨ cv.name = choiceName := by
          unfold stdAxiomOk at hstd
          by_cases h1 : cv.name = propextName
          · exact Or.inl h1
          · rw [if_neg h1] at hstd
            by_cases h2 : cv.name = choiceName
            · exact Or.inr h2
            · rw [if_neg h2] at hstd; exact nomatch hstd
        exact Or.inr ⟨[.axiomInfo ⟨cv.name, cv.levelParams, type'⟩], rfl,
          Or.inr ⟨type', constantValRunJ_rulesJNDIn_weaken hext (hfresh hpc) hcv,
            Or.inl ⟨hext.stdAxiomOk_mono hstd, rfl⟩⟩⟩
      · exact Or.inl rfl
  | basisDecl kind =>
    obtain ⟨henv', hX⟩ := declBasisRun_weaken_assumed hext hfresh hrun
    exact Or.inr ⟨kind.declsA.reverse, henv', hX⟩
  | quotDecl k cv =>
    cases k with
    | type =>
      obtain ⟨henv', hX⟩ := declBasisRun_weaken_assumed hext hfresh hrun
      exact Or.inr ⟨BasisKind.quotK.declsA.reverse, henv', hX⟩
    | ctor | lift | ind | sound =>
      subst hrun; exact Or.inl rfl
  | indDecl block nP =>
    simp only [DeclRunJ, DeclFresh] at hrun hfresh ⊢
    cases hpin : basisPinHit block with
    | some kind =>
      rw [hpin] at hrun hfresh
      obtain ⟨henv', hX⟩ := declBasisRun_weaken_assumed hext hfresh hrun
      exact Or.inr ⟨kind.declsA.reverse, henv', hX⟩
    | none => exact absurd hpin (hnonInd block nP rfl)

/-- **Full declaration weakening under `EnvExtCoherent env X` (all declaration kinds including `.indDecl`)**:
combines `declRunJ_rulesJNDIn_weaken_nonInd` with `DeclRunJ.weaken_coherent_uniform` for
non-basis inductives (whose `checkBlockFast` runs with `PrimEnable.none`). -/
theorem declRunJ_rulesJNDIn_weaken {env env' X : Env md} {d : Declaration md}
    (hx : EnvExtCoherent env X)
    (hcompat : TwinEnvCompat env X)
    (hfresh : DeclFresh X d)
    (hfreshInd : ∀ block nP, d = .indDecl block nP → basisPinHit block = none →
      IndBlockFresh X block nP)
    (hnpf : NoProjFnNames X) (hwf : EnvWF env)
    (hshape : ∀ block nP, d = .indDecl block nP → indShapeOk env.find? block = true)
    (hrun : DeclRunJ (Semantics.rulesJNDIn X) (DeclUniformRunJ Semantics.rulesJND Rules.RedND env) env d env') :
    env' = env ∨
    ∃ added, env' = ⟨added ++ env.consts⟩ ∧
      DeclRunJ Semantics.rulesJND (DeclUniformRunJ Semantics.rulesJND Rules.RedND X) X d ⟨added ++ X.consts⟩ := by
  cases d with
  | indDecl block nP =>
    cases hpin : basisPinHit block with
    | some kind =>
      exact declRunJ_rulesJNDIn_weaken_nonInd (EnvExtAssumed.of_envExtCoherent hx) hfresh
        (fun b _ heq => by cases heq; rw [hpin]; exact nofun) hrun
    | none =>
      have hrun' : DeclRunJ rulesJND (DeclUniformRunJ rulesJND Rules.RedND env) env (.indDecl block nP) env' := by
        simp only [DeclRunJ, hpin] at hrun ⊢; exact hrun
      exact hrun'.weaken_coherent_uniform hx hcompat hfresh hfreshInd hnpf hwf hshape
  | defnDecl _ _ _ | thmDecl _ _ | opaqueDecl _ _ | axiomDecl _ | basisDecl _ | quotDecl _ _ =>
    exact declRunJ_rulesJNDIn_weaken_nonInd (EnvExtAssumed.of_envExtCoherent hx) hfresh
      (fun _ _ h0 => nomatch h0) hrun

/-! ### Generalized `PartitionCoherence` single-step & schedule theorems (ZERO leaf `PrimEnableValidND`!) -/

/-- **Generalized single-declaration owned step gluing (`partition_owned_step_envModelT_gluedPrim`)**:
exact drop-in replacement for `PartitionCoherence.partition_owned_step_envModelTU` where
`PrimEnableValidND ctx.prim envLeaf` on the leaf is **completely eliminated** and replaced by
`PrimEnableValidND ctx.prim X` on the enclosing glued environment `X`!
Also preserves `PrimEnableValidND ctx.prim X'` and `NoProjFnNames X'` to the extended glued
environment `X'`. -/
theorem partition_owned_step_envModelT_gluedPrim_natOpt {V : Type w} [SetTheory V]
    {ctx ctx' : FinalEnv md} {limit limit' : Nat} {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {envLeaf envLeaf' X : Env md} {d : Declaration md}
    (hinv : FinalTrieInv ctx.trie) (hwfT : ctx.trie.WF)
    (hag : EnvAgree ctx.trie limit envLeaf) (hnla : NoLateAux ctx.trie limit)
    (hcaps : FinalCapsMatch ctx envLeaf) (hwf : EnvWF envLeaf)
    (hrc : RecCtorsResolved envLeaf) (hnop : ctx.natOps = true → NatOpGuardInv envLeaf)
    (hprimX : PrimEnableValidND ctx.prim X)
    (hcheck : checkDeclTrieFinal fuel pre ev (ctx, limit, envLeaf) d = .ok (ctx', limit', envLeaf'))
    (hx : EnvExtCoherent envLeaf X) (hcompat : TwinEnvCompat envLeaf X)
    (hfresh : DeclFresh X d)
    (hfreshInd : ∀ block nP, d = .indDecl block nP → basisPinHit block = none →
      IndBlockFresh X block nP)
    (hfreshPt : ∀ added, envLeaf' = ⟨added ++ envLeaf.consts⟩ →
      ∀ c ∈ added, ∀ cv caps, c = .indInfo cv caps → X.find? (projTableName cv.name) = none)
    (hnpf : NoProjFnNames X)
    (hM : EnvModelTU V .verified X) :
    ∃ X',
      EnvExt X X' ∧
      EnvExtCoherent envLeaf' X' ∧
      EnvModelTU V .verified X' ∧
      NoProjFnNames X' ∧
      PrimEnableValidND ctx.prim X' ∧
      (envLeaf' = envLeaf ∧ X' = X ∨
        ∃ added, envLeaf' = ⟨added ++ envLeaf.consts⟩ ∧ X' = ⟨added ++ X.consts⟩) := by
  have hSCX : StoreClosed X := StoreClosed.of_envWF (EnvModelT.storeInv hM.toT).wf
  obtain ⟨_, _, _, _, _, _, _, hpresAll, hstep⟩ :=
    checkDeclTrieFinal_step_rulesJNDIn_natOpt hinv hwfT hag hnla hcaps hwf hrc hnop
      (EnvExtAssumed.of_envExtCoherent hx) hSCX hprimX hcheck
  rcases hstep with rfl | hrun
  · exact ⟨X, EnvExt.refl X, hx, hM, hnpf, hprimX, Or.inl ⟨rfl, rfl⟩⟩
  · have hshape : ∀ block nP, d = .indDecl block nP → indShapeOk envLeaf.find? block = true :=
      fun _ _ hd => by subst hd; exact checkDeclTrieFinal_indShape hag hcheck
    rcases declRunJ_rulesJNDIn_weaken hx hcompat hfresh hfreshInd hnpf hwf hshape hrun with
      rfl | ⟨added, rfl, hXrun⟩
    · exact ⟨X, EnvExt.refl X, hx, hM, hnpf, hprimX, Or.inl ⟨rfl, rfl⟩⟩
    · have hExtX : EnvExt X ⟨added ++ X.consts⟩ := declRunJ_envExt_uniform hXrun
      refine ⟨⟨added ++ X.consts⟩, hExtX,
        hx.append_same (hfreshPt added rfl),
        declStep_preservesTU_rulesJND (uniformStepSound V .verified) hXrun hM,
        declRunJ_preserves_noProjFnNames_uniform hnpf hXrun,
        hprimX.weaken_of_preserved hExtX (hpresAll X added rfl),
        Or.inr ⟨added, rfl, rfl⟩⟩

theorem partition_owned_step_envModelT_gluedPrim {V : Type w} [SetTheory V]
    {ctx ctx' : FinalEnv md} {limit limit' : Nat} {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {envLeaf envLeaf' X : Env md} {d : Declaration md}
    (hinv : FinalTrieInv ctx.trie) (hwfT : ctx.trie.WF)
    (hag : EnvAgree ctx.trie limit envLeaf) (hnla : NoLateAux ctx.trie limit)
    (hcaps : FinalCapsMatch ctx envLeaf) (hwf : EnvWF envLeaf)
    (hrc : RecCtorsResolved envLeaf) (hnop : NatOpGuardInv envLeaf)
    (hprimX : PrimEnableValidND ctx.prim X)
    (hcheck : checkDeclTrieFinal fuel pre ev (ctx, limit, envLeaf) d = .ok (ctx', limit', envLeaf'))
    (hx : EnvExtCoherent envLeaf X) (hcompat : TwinEnvCompat envLeaf X)
    (hfresh : DeclFresh X d)
    (hfreshInd : ∀ block nP, d = .indDecl block nP → basisPinHit block = none →
      IndBlockFresh X block nP)
    (hfreshPt : ∀ added, envLeaf' = ⟨added ++ envLeaf.consts⟩ →
      ∀ c ∈ added, ∀ cv caps, c = .indInfo cv caps → X.find? (projTableName cv.name) = none)
    (hnpf : NoProjFnNames X)
    (hM : EnvModelTU V .verified X) :
    ∃ X',
      EnvExt X X' ∧
      EnvExtCoherent envLeaf' X' ∧
      EnvModelTU V .verified X' ∧
      NoProjFnNames X' ∧
      PrimEnableValidND ctx.prim X' ∧
      (envLeaf' = envLeaf ∧ X' = X ∨
        ∃ added, envLeaf' = ⟨added ++ envLeaf.consts⟩ ∧ X' = ⟨added ++ X.consts⟩) :=
  partition_owned_step_envModelT_gluedPrim_natOpt hinv hwfT hag hnla hcaps hwf hrc (fun _ => hnop)
    hprimX hcheck hx hcompat hfresh hfreshInd hfreshPt hnpf hM

theorem partition_owned_idemp_step_envModelT_gluedPrim_natOpt {V : Type w} [SetTheory V]
    {ctx ctx' : FinalEnv md} {limit limit' : Nat} {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {envLeaf envLeaf' X : Env md} {d : Declaration md} {added : List (ConstantInfo md)}
    (hinv : FinalTrieInv ctx.trie) (hwfT : ctx.trie.WF)
    (hag : EnvAgree ctx.trie limit envLeaf) (hnla : NoLateAux ctx.trie limit)
    (hcaps : FinalCapsMatch ctx envLeaf) (hwf : EnvWF envLeaf)
    (hrc : RecCtorsResolved envLeaf) (hnop : ctx.natOps = true → NatOpGuardInv envLeaf)
    (hprimX : PrimEnableValidND ctx.prim X)
    (hcheck : checkDeclTrieFinal fuel pre ev (ctx, limit, envLeaf) d = .ok (ctx', limit', envLeaf'))
    (hx : EnvExtCoherent envLeaf X)
    (hadded : envLeaf' = ⟨added ++ envLeaf.consts⟩)
    (hcoh : CoherentAdded envLeaf X added)
    (hM : EnvModelTU V .verified X) :
    ctx'.trie = ctx.trie ∧
    ctx'.prim = ctx.prim ∧
    limit ≤ limit' ∧
    EnvAgree ctx.trie limit' envLeaf' ∧
    FinalCapsMatch ctx' envLeaf' ∧
    RecCtorsResolved envLeaf' ∧
    PrimOpsPreserved ctx.prim envLeaf envLeaf' ∧
    EnvExtCoherent envLeaf' X ∧
    EnvModelTU V .verified X := by
  have hSCX : StoreClosed X := StoreClosed.of_envWF (EnvModelT.storeInv hM.toT).wf
  obtain ⟨ht, hp, hle, hag', hcaps', hrc', hpres, _, _⟩ :=
    checkDeclTrieFinal_step_rulesJNDIn_natOpt hinv hwfT hag hnla hcaps hwf hrc hnop
      (EnvExtAssumed.of_envExtCoherent hx) hSCX hprimX hcheck
  refine ⟨ht, hp, hle, hag', hcaps', hrc', hpres, ?_, hM⟩
  rw [hadded]
  exact hx.append_coherent hcoh

/-- **Generalized idempotent owned step gluing (`partition_owned_idemp_step_envModelT_gluedPrim`)**:
drop-in replacement for `PartitionCoherence.partition_owned_idemp_step_envModelT` requiring
`PrimEnableValidND ctx.prim X` only on `X` (never on `envLeaf`), and additionally returning
leaf `StoreInv` and `NatOpGuardInv` preservation when given `StoreInv envLeaf`. -/
theorem partition_owned_idemp_step_envModelT_gluedPrim {V : Type w} [SetTheory V]
    {ctx ctx' : FinalEnv md} {limit limit' : Nat} {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {envLeaf envLeaf' X : Env md} {d : Declaration md} {added : List (ConstantInfo md)}
    (hinv : FinalTrieInv ctx.trie) (hwfT : ctx.trie.WF)
    (hag : EnvAgree ctx.trie limit envLeaf) (hnla : NoLateAux ctx.trie limit)
    (hcaps : FinalCapsMatch ctx envLeaf) (hwf : EnvWF envLeaf)
    (hrc : RecCtorsResolved envLeaf) (hnop : NatOpGuardInv envLeaf)
    (hprimX : PrimEnableValidND ctx.prim X)
    (hcheck : checkDeclTrieFinal fuel pre ev (ctx, limit, envLeaf) d = .ok (ctx', limit', envLeaf'))
    (hx : EnvExtCoherent envLeaf X)
    (hadded : envLeaf' = ⟨added ++ envLeaf.consts⟩)
    (hcoh : CoherentAdded envLeaf X added)
    (hM : EnvModelTU V .verified X) :
    ctx'.trie = ctx.trie ∧
    ctx'.prim = ctx.prim ∧
    limit ≤ limit' ∧
    EnvAgree ctx.trie limit' envLeaf' ∧
    FinalCapsMatch ctx' envLeaf' ∧
    RecCtorsResolved envLeaf' ∧
    PrimOpsPreserved ctx.prim envLeaf envLeaf' ∧
    EnvExtCoherent envLeaf' X ∧
    EnvModelTU V .verified X :=
  partition_owned_idemp_step_envModelT_gluedPrim_natOpt hinv hwfT hag hnla hcaps hwf hrc
    (fun _ => hnop) hprimX hcheck hx hadded hcoh hM

theorem EnvExtAssumed.append_same {env X : Env md} (hext : EnvExtAssumed env X)
    {added : List (ConstantInfo md)}
    (hpt : ∀ c ∈ added, ∀ cv caps, c = .indInfo cv caps → X.find? (projTableName cv.name) = none)
    (hnb : ∀ c ∈ added, ∀ T cv caps, env.find? T = some (.indInfo cv caps) → c.name ≠ projTableName T) :
    EnvExtAssumed ⟨added ++ env.consts⟩ ⟨added ++ X.consts⟩ where
  find := fun {k} {ci} hf => by
    simp only [Env.find?, List.find?_append] at hf ⊢
    cases h1 : added.find? (·.name == k) with
    | some c =>
      rw [h1] at hf
      obtain rfl := Option.some.inj hf
      exact ⟨c, rfl, rfl⟩
    | none =>
      rw [h1] at hf
      exact hext.find hf
  tables := fun {T} {cv} {caps} hT i => by
    simp only [Env.find?, List.find?_append] at hT
    cases h1 : added.find? (·.name == T) with
    | some c =>
      rw [h1] at hT
      have hcEq : c = .indInfo cv caps := Option.some.inj hT
      have hcMem : c ∈ added := List.mem_of_find?_eq_some h1
      have hTname : cv.name = T := by
        have hbn := List.find?_some h1
        rw [beq_iff_eq] at hbn
        rw [← hbn, hcEq]; rfl
      unfold Env.findProj?
      simp only [Env.find?, List.find?_append]
      cases added.find? (·.name == projTableName T) with
      | some _ => rfl
      | none =>
        have hXnone : X.find? (projTableName T) = none := by
          rw [← hTname]; exact hpt c hcMem cv caps hcEq
        have hEnone : env.find? (projTableName T) = none := by
          cases hf : env.find? (projTableName T) with
          | none => rfl
          | some ce =>
            obtain ⟨_, hfx, _, _⟩ := hext.find_any hf
            rw [hXnone] at hfx; exact nomatch hfx
        change (match X.find? (projTableName T) with
            | some (.projInfo tbl) => if i < tbl.numFields then some (tbl.entry i) else none
            | _ => none).isSome =
          (match env.find? (projTableName T) with
            | some (.projInfo tbl) => if i < tbl.numFields then some (tbl.entry i) else none
            | _ => none).isSome
        rw [hXnone, hEnone]
    | none =>
      rw [h1] at hT
      have hnoneA : added.find? (·.name == projTableName T) = none := by
        rw [List.find?_eq_none]
        intro c hc
        rw [beq_iff_eq]
        exact hnb c hc T cv caps hT
      unfold Env.findProj?
      simp only [Env.find?, List.find?_append, hnoneA]
      exact hext.tables hT i

/-- **Generalized assumed-`.axiomInfo`-tolerant owned non-inductive step**:
even when a partial leaf installs assumed `.axiomInfo cv` placeholders for `envB`'s `.thmInfo`
declarations (giving `EnvExtAssumed envLeaf X` rather than `EnvExtThmBlind envLeaf X`), every
checked non-inductive declaration (`defnDecl`, `thmDecl`, `opaqueDecl`, `axiomDecl`, `basisDecl`,
`quotDecl`) extends `EnvModelTU V .verified X`, `EnvExtAssumed envLeaf' X'`, and
`PrimEnableValidND ctx.prim X'`. -/
theorem partition_owned_nonInd_step_envModelT_assumed {V : Type w} [SetTheory V]
    {ctx ctx' : FinalEnv md} {limit limit' : Nat} {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {envLeaf envLeaf' X : Env md} {d : Declaration md}
    (hinv : FinalTrieInv ctx.trie) (hwfT : ctx.trie.WF)
    (hag : EnvAgree ctx.trie limit envLeaf) (hnla : NoLateAux ctx.trie limit)
    (hcaps : FinalCapsMatch ctx envLeaf) (hwf : EnvWF envLeaf)
    (hrc : RecCtorsResolved envLeaf) (hnop : NatOpGuardInv envLeaf)
    (hprimX : PrimEnableValidND ctx.prim X)
    (hcheck : checkDeclTrieFinal fuel pre ev (ctx, limit, envLeaf) d = .ok (ctx', limit', envLeaf'))
    (hext : EnvExtAssumed envLeaf X)
    (hfresh : DeclFresh X d)
    (hnonInd : ∀ block nP, d = .indDecl block nP → basisPinHit block ≠ none)
    (hfreshPt : ∀ added, envLeaf' = ⟨added ++ envLeaf.consts⟩ →
      ∀ c ∈ added, ∀ cv caps, c = .indInfo cv caps → X.find? (projTableName cv.name) = none)
    (hnoBackProj : ∀ added, envLeaf' = ⟨added ++ envLeaf.consts⟩ →
      ∀ c ∈ added, ∀ T cv caps, envLeaf.find? T = some (.indInfo cv caps) → c.name ≠ projTableName T)
    (hM : EnvModelTU V .verified X) :
    ∃ X',
      EnvExt X X' ∧
      EnvExtAssumed envLeaf' X' ∧
      EnvModelTU V .verified X' ∧
      PrimEnableValidND ctx.prim X' ∧
      (envLeaf' = envLeaf ∧ X' = X ∨
        ∃ added, envLeaf' = ⟨added ++ envLeaf.consts⟩ ∧ X' = ⟨added ++ X.consts⟩) := by
  have hSCX : StoreClosed X := StoreClosed.of_envWF (EnvModelT.storeInv hM.toT).wf
  obtain ⟨_, _, _, _, _, _, _, hpresAll, hstep⟩ :=
    checkDeclTrieFinal_step_rulesJNDIn hinv hwfT hag hnla hcaps hwf hrc hnop
      hext hSCX hprimX hcheck
  rcases hstep with rfl | hrun
  · exact ⟨X, EnvExt.refl X, hext, hM, hprimX, Or.inl ⟨rfl, rfl⟩⟩
  · rcases declRunJ_rulesJNDIn_weaken_nonInd hext hfresh hnonInd hrun with rfl | ⟨added, rfl, hXrun⟩
    · exact ⟨X, EnvExt.refl X, hext, hM, hprimX, Or.inl ⟨rfl, rfl⟩⟩
    · have hExtX : EnvExt X ⟨added ++ X.consts⟩ := declRunJ_envExt_uniform hXrun
      refine ⟨⟨added ++ X.consts⟩, hExtX,
        hext.append_same (hfreshPt added rfl) (hnoBackProj added rfl),
        declStep_preservesTU_rulesJND (uniformStepSound V .verified) hXrun hM,
        hprimX.weaken_of_preserved hExtX (hpresAll X added rfl),
        Or.inr ⟨added, rfl, rfl⟩⟩

/-! ### Generalized single-leaf & multi-leaf schedules with glued-`X` primitive validity -/

/-- One atomic step of a single leaf against an evolving glued environment `X`, where native
primitive validity (`PrimEnableValidND ctx.prim X`) is checked on the glued environment `X`
rather than on the partial leaf `envLeaf` (eliminating `AssumedBatchCoherent.primValid`!). -/
inductive LeafStepGluedPrim : Env md → Env md → Env md → Env md → Prop where
  | assumed {envLeaf envLeaf' X : Env md}
      {ctx ctx' : FinalEnv md} {limit limit' : Nat}
      {cis : List (ConstantInfo md)}
      (hinv : FinalTrieInv ctx.trie)
      (hag : EnvAgree ctx.trie limit envLeaf)
      (hcaps : FinalCapsMatch ctx envLeaf)
      (hrc : RecCtorsResolved envLeaf)
      (hadv : advanceAssumedListFinal (ctx, limit, envLeaf) cis = some (ctx', limit', envLeaf'))
      (hcoh : CoherentAssumed envLeaf X cis) :
      LeafStepGluedPrim envLeaf X envLeaf' X
  | owned {envLeaf envLeaf' X X' : Env md}
      {fuel : Nat} {pre : Bool} {ev : Evidences md}
      {ctx ctx' : FinalEnv md} {limit limit' : Nat}
      {d : Declaration md}
      (hinv : FinalTrieInv ctx.trie) (hwfT : ctx.trie.WF)
      (hag : EnvAgree ctx.trie limit envLeaf)
      (hnla : NoLateAux ctx.trie limit)
      (hcaps : FinalCapsMatch ctx envLeaf)
      (hwf : EnvWF envLeaf)
      (hrc : RecCtorsResolved envLeaf)
      (hnop : NatOpGuardInv envLeaf)
      (hprimX : PrimEnableValidND ctx.prim X)
      (hcheck : checkDeclTrieFinal fuel pre ev (ctx, limit, envLeaf) d = .ok (ctx', limit', envLeaf'))
      (hnlm : NoLateModel envLeaf X)
      (hfresh : DeclFresh X d)
      (hfreshInd : ∀ block nP, d = .indDecl block nP → basisPinHit block = none →
        IndBlockFresh X block nP)
      (hfreshPt : ∀ added, envLeaf' = ⟨added ++ envLeaf.consts⟩ →
        ∀ c ∈ added, ∀ cv caps, c = .indInfo cv caps → X.find? (projTableName cv.name) = none)
      (hXeq : (envLeaf' = envLeaf ∧ X' = X) ∨
        ∃ added, envLeaf' = ⟨added ++ envLeaf.consts⟩ ∧ X' = ⟨added ++ X.consts⟩) :
      LeafStepGluedPrim envLeaf X envLeaf' X'
  | ownedIdemp {envLeaf envLeaf' X : Env md}
      {fuel : Nat} {pre : Bool} {ev : Evidences md}
      {ctx ctx' : FinalEnv md} {limit limit' : Nat}
      {d : Declaration md} {added : List (ConstantInfo md)}
      (hinv : FinalTrieInv ctx.trie) (hwfT : ctx.trie.WF)
      (hag : EnvAgree ctx.trie limit envLeaf)
      (hnla : NoLateAux ctx.trie limit)
      (hcaps : FinalCapsMatch ctx envLeaf)
      (hwf : EnvWF envLeaf)
      (hrc : RecCtorsResolved envLeaf)
      (hnop : NatOpGuardInv envLeaf)
      (hprimX : PrimEnableValidND ctx.prim X)
      (hcheck : checkDeclTrieFinal fuel pre ev (ctx, limit, envLeaf) d = .ok (ctx', limit', envLeaf'))
      (hadded : envLeaf' = ⟨added ++ envLeaf.consts⟩)
      (hcoh : CoherentAdded envLeaf X added) :
      LeafStepGluedPrim envLeaf X envLeaf' X

/-- Multi-step execution trace of a single partial leaf using glued-`X` primitive validity. -/
inductive LeafScheduleGluedPrim (envLeaf₀ X₀ : Env md) : Env md → Env md → Prop where
  | refl : LeafScheduleGluedPrim envLeaf₀ X₀ envLeaf₀ X₀
  | step {env₁ X₁ env₂ X₂ : Env md} :
      LeafScheduleGluedPrim envLeaf₀ X₀ env₁ X₁ →
      LeafStepGluedPrim env₁ X₁ env₂ X₂ →
      LeafScheduleGluedPrim envLeaf₀ X₀ env₂ X₂

theorem LeafScheduleGluedPrim.trans {e0 X0 e1 X1 e2 X2 : Env md}
    (h1 : LeafScheduleGluedPrim e0 X0 e1 X1) (h2 : LeafScheduleGluedPrim e1 X1 e2 X2) :
    LeafScheduleGluedPrim e0 X0 e2 X2 := by
  induction h2 with
  | refl => exact h1
  | step _ hs ih => exact .step ih hs

private theorem list_append_cancel_right_cp {α : Type} {a b c : List α} (h : a ++ c = b ++ c) :
    a = b := by
  have hrev : c.reverse ++ a.reverse = c.reverse ++ b.reverse := by
    rw [← List.reverse_append, ← List.reverse_append, h]
  simpa only [List.reverse_reverse] using congrArg List.reverse (List.append_cancel_left hrev)

/-- Single-leaf glued-prim step preserves `EnvExt X X'`, `EnvModelTU V .verified X'`,
`NoProjFnNames X'`, and `EnvExtCoherent envLeaf' X'`. -/
theorem leafStepGluedPrim_envModelT {V : Type w} [SetTheory V]
    {envLeaf envLeaf' X X' : Env md}
    (hstep : LeafStepGluedPrim envLeaf X envLeaf' X')
    (hnpf : NoProjFnNames X)
    (hM : EnvModelTU V .verified X)
    (hx : EnvExtCoherent envLeaf X) :
    EnvExt X X' ∧ EnvModelTU V .verified X' ∧ NoProjFnNames X' ∧ EnvExtCoherent envLeaf' X' := by
  cases hstep with
  | assumed hinv hag hcaps hrc hadv hcoh =>
    obtain ⟨_, _, _, _, _, hx'⟩ :=
      advanceAssumed_preserves_envExtCoherent hinv hag hcaps hrc hadv hx hcoh
    exact ⟨EnvExt.refl X, hM, hnpf, hx'⟩
  | owned hinv hwfT hag hnla hcaps hwf hrc hnop hprimX hcheck hnlm hfresh hfreshInd hfreshPt hXeq =>
    have hcompat : TwinEnvCompat envLeaf X :=
      twinEnvCompat_of_leaf_invariants hwf hrc hnlm
    obtain ⟨X₁, hXX₁, hx₁, hM₁, hnpf₁, _, hrel₁⟩ :=
      partition_owned_step_envModelT_gluedPrim hinv hwfT hag hnla hcaps hwf hrc hnop hprimX
        hcheck hx hcompat hfresh hfreshInd hfreshPt hnpf hM
    have hEqX : X' = X₁ := by
      rcases hXeq with ⟨heL, rfl⟩ | ⟨a1, h1, rfl⟩
      · rcases hrel₁ with ⟨_, rfl⟩ | ⟨a2, h2, rfl⟩
        · rfl
        · have hl := congrArg (fun e : Env md => e.consts.length) (heL.symm.trans h2)
          simp only [List.length_append] at hl
          have hnil : a2 = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hnil; rfl
      · rcases hrel₁ with ⟨heL, rfl⟩ | ⟨a2, h2, rfl⟩
        · have hl := congrArg (fun e : Env md => e.consts.length) (heL.symm.trans h1)
          simp only [List.length_append] at hl
          have hnil : a1 = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hnil; rfl
        · have hc : a1 ++ envLeaf.consts = a2 ++ envLeaf.consts :=
            congrArg Env.consts (h1.symm.trans h2)
          have ha : a1 = a2 := list_append_cancel_right_cp hc
          subst ha; rfl
    subst hEqX
    exact ⟨hXX₁, hM₁, hnpf₁, hx₁⟩
  | ownedIdemp hinv hwfT hag hnla hcaps hwf hrc hnop hprimX hcheck hadded hcoh =>
    obtain ⟨_, _, _, _, _, _, _, hx', hM'⟩ :=
      partition_owned_idemp_step_envModelT_gluedPrim hinv hwfT hag hnla hcaps hwf hrc hnop
        hprimX hcheck hx hadded hcoh hM
    exact ⟨EnvExt.refl X, hM', hnpf, hx'⟩

/-- Multi-step single-leaf glued-prim schedule preserves `EnvExt X₀ X'`, `EnvModelTU V .verified X'`,
`NoProjFnNames X'`, and `EnvExtCoherent envLeaf' X'`. -/
theorem leafScheduleGluedPrim_envModelT {V : Type w} [SetTheory V]
    {envLeaf₀ envLeaf' X₀ X' : Env md}
    (hsched : LeafScheduleGluedPrim envLeaf₀ X₀ envLeaf' X')
    (hnpf : NoProjFnNames X₀)
    (hM : EnvModelTU V .verified X₀)
    (hx : EnvExtCoherent envLeaf₀ X₀) :
    EnvExt X₀ X' ∧ EnvModelTU V .verified X' ∧ NoProjFnNames X' ∧ EnvExtCoherent envLeaf' X' := by
  induction hsched with
  | refl => exact ⟨EnvExt.refl X₀, hM, hnpf, hx⟩
  | step _ hstep ih =>
    obtain ⟨hExt1, hM1, hnpf1, hx1⟩ := ih
    obtain ⟨hExt2, hM2, hnpf2, hx2⟩ := leafStepGluedPrim_envModelT hstep hnpf1 hM1 hx1
    exact ⟨hExt1.trans hExt2, hM2, hnpf2, hx2⟩

/-- **Multi-leaf DAG gluing schedule with glued-`X` primitive validity**:
exact drop-in generalization of `PartitionStep` / `PartitionSchedule` eliminating
`PrimEnableValidND ctx.prim (leafEnvs k)` from every leaf step. -/
inductive PartitionStepGluedPrim (n : Nat) :
    (Fin n → Env md) → Env md → (Fin n → Env md) → Env md → Prop where
  | ofLeaf (k : Fin n) {leafEnvs : Fin n → Env md} {X envLeaf' X' : Env md}
      (hstep : LeafStepGluedPrim (leafEnvs k) X envLeaf' X') :
      PartitionStepGluedPrim n leafEnvs X
        (fun j => if j = k then envLeaf' else leafEnvs j) X'

inductive PartitionScheduleGluedPrim (n : Nat) : (Fin n → Env md) → Env md → Prop where
  | empty : PartitionScheduleGluedPrim n (fun _ => Env.empty) Env.empty
  | step {leafEnvs leafEnvs' : Fin n → Env md} {X X' : Env md} :
      PartitionScheduleGluedPrim n leafEnvs X →
      PartitionStepGluedPrim n leafEnvs X leafEnvs' X' →
      PartitionScheduleGluedPrim n leafEnvs' X'

/-- Single-step preservation of `EnvModelTU V .verified X ∧ NoProjFnNames X ∧ ∀ j, EnvExtCoherent (leafEnvs j) X`
under `PartitionStepGluedPrim`. -/
theorem partitionStepGluedPrim_envModelTU {V : Type w} [SetTheory V] {n : Nat}
    {leafEnvs leafEnvs' : Fin n → Env md} {X X' : Env md}
    (hstep : PartitionStepGluedPrim n leafEnvs X leafEnvs' X')
    (hnpf : NoProjFnNames X)
    (hM : EnvModelTU V .verified X)
    (hExt : ∀ j : Fin n, EnvExtCoherent (leafEnvs j) X) :
    EnvModelTU V .verified X' ∧ NoProjFnNames X' ∧ ∀ j : Fin n, EnvExtCoherent (leafEnvs' j) X' := by
  cases hstep with
  | ofLeaf k hleaf =>
    obtain ⟨hXX', hM', hnpf', hx'⟩ := leafStepGluedPrim_envModelT hleaf hnpf hM (hExt k)
    refine ⟨hM', hnpf', fun j => ?_⟩
    dsimp only
    by_cases hjk : j = k
    · rw [if_pos hjk]; exact hx'
    · rw [if_neg hjk]; exact (hExt j).trans (EnvExtCoherent.of_envExt hXX')

/-- **Multi-leaf DAG gluing theorem (`EnvModelTU`) with zero leaf `PrimEnableValidND` obligations**. -/
theorem partitionGluedPrim_fold_envModelTU (V : Type w) [SetTheory V] {n : Nat}
    {leafEnvs : Fin n → Env md} {X : Env md}
    (hsched : PartitionScheduleGluedPrim n leafEnvs X) :
    EnvModelTU V .verified X ∧ NoProjFnNames X ∧ ∀ j : Fin n, EnvExtCoherent (leafEnvs j) X := by
  induction hsched with
  | empty => exact ⟨EnvModelTU.empty, NoProjFnNames.empty, fun _ => EnvExtCoherent.refl Env.empty⟩
  | step _ hstep ih => exact partitionStepGluedPrim_envModelTU hstep ih.2.1 ih.1 ih.2.2

/-- **Multi-leaf DAG gluing theorem (`EnvModelT`) with zero leaf `PrimEnableValidND` obligations**. -/
theorem partitionGluedPrim_fold_envModelT (V : Type w) [SetTheory V] {n : Nat}
    {leafEnvs : Fin n → Env md} {X : Env md}
    (hsched : PartitionScheduleGluedPrim n leafEnvs X) :
    EnvModelT V .verified X ∧ ∀ j : Fin n, EnvExtCoherent (leafEnvs j) X :=
  let ⟨hM, _, hExt⟩ := partitionGluedPrim_fold_envModelTU V hsched
  ⟨hM.toT, hExt⟩

/-- **Public `Ix.Kernel.Model` soundness for a glued-prim multi-leaf partition**. -/
theorem partitionGluedPrim_glued_model_sound (V : Type w) [SetTheory V] {n : Nat}
    {leafEnvs : Fin n → Env md} {X : Env md}
    (hsched : PartitionScheduleGluedPrim n leafEnvs X) :
    Nonempty (Ix.Kernel.Model V X) := by
  obtain ⟨⟨⟨mp, _⟩, _⟩, _⟩ := partitionGluedPrim_fold_envModelT V hsched
  exact ⟨Ix.Kernel.Model.Model.ofEnvModelM mp⟩

/-- **Consistency (`False`) for the glued union of a glued-prim multi-leaf partition**. -/
theorem partitionGluedPrim_no_proof_of_False (V : Type w) [SetTheory V] {n : Nat}
    {leafEnvs : Fin n → Env md} {X : Env md}
    (hsched : PartitionScheduleGluedPrim n leafEnvs X) :
    ∀ c ∈ X.consts, c.toConstantVal.type = .const falseName [] → False := by
  obtain ⟨⟨⟨mp, _⟩, _⟩, _⟩ := partitionGluedPrim_fold_envModelT V hsched
  exact fun c hc hty => no_constant_of_False mp c hc hty

/-- **Consistency (`Empty`) for the glued union of a glued-prim multi-leaf partition**. -/
theorem partitionGluedPrim_no_proof_of_Empty (V : Type w) [SetTheory V] {n : Nat}
    {leafEnvs : Fin n → Env md} {X : Env md}
    (hsched : PartitionScheduleGluedPrim n leafEnvs X) :
    ∀ c ∈ X.consts, c.toConstantVal.type = .const emptyName [] → False := by
  obtain ⟨⟨⟨mp, _⟩, _⟩, _⟩ := partitionGluedPrim_fold_envModelT V hsched
  exact fun c hc hty => no_constant_of_Empty mp c hc hty

/-- **End-to-end binding-backed partial-leaf schedule soundness**:
given a verified binding environment `envB` carrying `Binding.PrimEqnEnv envB.eraseThmVals`
that embeds into `X₀` (`EnvExtThmBlind envB X₀`), any partial leaf starting from `envLeaf₀`
with `EnvExtCoherent envLeaf₀ X₀` (even with `envLeaf₀ = Env.empty`, omitting `envB`'s
certificate theorems and using dummy `[.zero, ...]` guards on non-`Prop` structures!) preserves
`EnvExt X₀ X'`, `EnvModelTU V .verified X'`, `NoProjFnNames X'`, `EnvExtCoherent envLeaf' X'`, AND
`∀ p, PrimEnableValidND p X' ∧ PrimEnableValid p X'` across any
`LeafScheduleGluedPrim envLeaf₀ X₀ envLeaf' X'`. -/
theorem leafScheduleGluedPrim_of_bindingPrimEqnEnv {V : Type w} [SetTheory V]
    {envB envLeaf₀ envLeaf' X₀ X' : Env .anon}
    (hpe : Ix.Kernel.Binding.PrimEqnEnv envB.eraseThmVals)
    (hExtB : EnvExtThmBlind envB X₀)
    (hsched : LeafScheduleGluedPrim envLeaf₀ X₀ envLeaf' X')
    (hnpf : NoProjFnNames X₀)
    (hM : EnvModelTU V .verified X₀)
    (hx : EnvExtCoherent envLeaf₀ X₀) :
    EnvExt X₀ X' ∧
    EnvModelTU V .verified X' ∧
    NoProjFnNames X' ∧
    EnvExtCoherent envLeaf' X' ∧
    (∀ p : PrimEnable, PrimEnableValidND p X' ∧ PrimEnableValid p X') := by
  obtain ⟨hExtX, hM', hnpf', hx'⟩ := leafScheduleGluedPrim_envModelT hsched hnpf hM hx
  exact ⟨hExtX, hM', hnpf', hx', fun p =>
    primEnableValidND_of_bindingPrimEqnEnv hpe (hExtB.trans (EnvExtThmBlind.of_envExt hExtX)) p⟩

end Ix.Kernel

/-! ## Section 6: Axiom Hygiene Fences (`#guard_msgs in #print axioms`) -/

/-- info: 'Ix.Kernel.whnfCoreFast_soundP_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Kernel.whnfCoreFast_soundP_ext

/-- info: 'Ix.Kernel.whnfFast_soundP_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Kernel.whnfFast_soundP_ext

/-- info: 'Ix.Kernel.inferFast_soundP_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Kernel.inferFast_soundP_ext

/-- info: 'Ix.Kernel.isDefEqFast_soundP_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Kernel.isDefEqFast_soundP_ext

/-- info: 'Ix.Kernel.ensureSortFast_soundP_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Kernel.ensureSortFast_soundP_ext

/-- info: 'Ix.Kernel.whnfFinal_sound_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Kernel.whnfFinal_sound_ext

/-- info: 'Ix.Kernel.inferFinal_sound_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Kernel.inferFinal_sound_ext

/-- info: 'Ix.Kernel.isDefEqFinal_sound_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Kernel.isDefEqFinal_sound_ext

/-- info: 'Ix.Kernel.ensureSortFinal_sound_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Kernel.ensureSortFinal_sound_ext

/-- info: 'Ix.Kernel.whnfFinal_soundND_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Kernel.whnfFinal_soundND_ext

/-- info: 'Ix.Kernel.inferFinal_soundND_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Kernel.inferFinal_soundND_ext

/-- info: 'Ix.Kernel.isDefEqFinal_soundND_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Kernel.isDefEqFinal_soundND_ext

/-- info: 'Ix.Kernel.ensureSortFinal_soundND_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Kernel.ensureSortFinal_soundND_ext

/-- info: 'Ix.Kernel.checkDeclTrieFinal_step_rulesJNDIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Kernel.checkDeclTrieFinal_step_rulesJNDIn

/-- info: 'Ix.Kernel.primEnableValidND_of_bindingPrimEqnEnv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Kernel.primEnableValidND_of_bindingPrimEqnEnv

/-- info: 'Ix.Kernel.partition_owned_step_envModelT_gluedPrim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Kernel.partition_owned_step_envModelT_gluedPrim

/-- info: 'Ix.Kernel.partition_owned_idemp_step_envModelT_gluedPrim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Kernel.partition_owned_idemp_step_envModelT_gluedPrim

/-- info: 'Ix.Kernel.partition_owned_nonInd_step_envModelT_assumed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Kernel.partition_owned_nonInd_step_envModelT_assumed

/-- info: 'Ix.Kernel.leafScheduleGluedPrim_envModelT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Kernel.leafScheduleGluedPrim_envModelT

/-- info: 'Ix.Kernel.partitionGluedPrim_fold_envModelT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Kernel.partitionGluedPrim_fold_envModelT

/-- info: 'Ix.Kernel.partitionGluedPrim_glued_model_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Kernel.partitionGluedPrim_glued_model_sound

/-- info: 'Ix.Kernel.partitionGluedPrim_no_proof_of_False' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Kernel.partitionGluedPrim_no_proof_of_False

/-- info: 'Ix.Kernel.partitionGluedPrim_no_proof_of_Empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Kernel.partitionGluedPrim_no_proof_of_Empty

/-- info: 'Ix.Kernel.leafScheduleGluedPrim_of_bindingPrimEqnEnv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Kernel.leafScheduleGluedPrim_of_bindingPrimEqnEnv

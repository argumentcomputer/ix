import IxCCAiur.IxVM.RouteAgree
import IxCK.Kernel.Audit.Axioms

/-! # Keys in installed singleton declarations

Every constant occurrence in the stored type and theorem proof comes from
the singleton's own address or its reference list under the same role table.
As in `Expr.RefsIn`, literal expansions and projection metadata are separate.
-/

set_option autoImplicit false

namespace IxCCAiur.IxVM.CollectorKeys

open Ix.Kernel Wire IxonWire ClaimVerify VerifySemantics ConvRefs

variable {K : Key .anon → Prop} {e v : Expr .anon}

private theorem instantiate_refsIn (he : e.RefsIn K) (hv : v.RefsIn K) (d : Nat) :
    (e.instantiate1 v d).RefsIn K := by
  induction e generalizing d <;> simp_all [Expr.instantiate1, Expr.RefsIn]
  split
  · exact hv
  · split <;> trivial

private theorem abstract_refsIn (he : e.RefsIn K) (d k : Nat) :
    (e.abstract1 d k).RefsIn K := by
  induction e generalizing k <;> simp_all [Expr.abstract1, Expr.RefsIn]
  split <;> trivial

/-- Opening binders, substituting lets and closing binders preserve the
source's restriction on constant keys. -/
theorem annot_refsIn {d : Nat} (h : Rules.Annot d e v) (he : e.RefsIn K) :
    v.RefsIn K := by
  induction h with
  | bvar | fvar | sort | const | lit => exact he
  | app _ _ f a => exact ⟨f he.1, a he.2⟩
  | forallE _ _ ty body | lam _ _ ty body =>
    exact ⟨ty he.1, abstract_refsIn (body (instantiate_refsIn (v := .fvar _ _) he.2 trivial 0)) _ _⟩
  | proj _ body => exact body he
  | letE _ body => exact body (instantiate_refsIn he.2.2 he.2.1 0)
  | letE' _ _ val body => exact body (instantiate_refsIn he.2.2 (val he.2.1) 0)

def FromRecord (rt : WRoleTable) (addr : DigestWords) (c : WConstant) (k : Key .anon) : Prop :=
  k = keyOfAddr rt addr ∨ ∃ a ∈ c.refs, k = keyOfAddr rt a

variable {rt : WRoleTable} {addr : DigestWords} {c : WConstant}
    {blobs : BlobTrie} {ci : ConstantInfo .anon}

theorem singleton_keys {d : Declaration .anon} {pre : Bool} {hint : ReducibilityHint}
    (read : wSingletonToDeclPre rt addr c hint blobs = some (d, pre)) :
    DeclRefsIn (FromRecord rt addr c) d :=
  wSingletonToDeclPre_refsIn (fun a ha => .inr ⟨a, ha, rfl⟩) (.inl rfl) read

theorem singleton_type_keys (matchDecl : DeclMatchesSingleton rt blobs addr c ci)
    (kind : (∃ wd, c.info = .defn wd) ∨ (∃ a, c.info = .axio a)) :
    ci.toConstantVal.name = keyOfAddr rt addr ∧
    ci.toConstantVal.type.RefsIn (FromRecord rt addr c) := by
  obtain ⟨_, d, _, _, read, shape, name, _, annot⟩ :=
    declMatchesSingleton_type_annot matchDecl kind
  have keys := singleton_keys read
  have self := wSingletonToDeclPre_decl_name read
  cases d <;> simp only at shape <;> try contradiction
  all_goals
    cases shape
    refine ⟨name.trans self, annot_refsIn annot ?_⟩
    first | exact keys.2.1 | exact keys.2

theorem singleton_theorem_keys {wd : WDef}
    (matchDecl : DeclMatchesSingleton rt blobs addr c ci)
    (info : c.info = .defn wd) (kind : wd.kind = .thm) :
    ∃ ty proof,
      ci = .thmInfo ⟨keyOfAddr rt addr, levelParamsRange wd.lvls, ty⟩ proof ∧
      ty.RefsIn (FromRecord rt addr c) ∧ proof.RefsIn (FromRecord rt addr c) := by
  obtain ⟨_, _, _, _, read, same, stored⟩ := matchDecl
  have keys := singleton_keys read
  simp only [wSingletonToDeclPre, info, kind] at read
  split at read
  · cases read
  split at read
  · cases read
  cases read
  rcases same with rfl
  · obtain ⟨_, _, rfl, hty, hval⟩ := stored
    exact ⟨_, _, rfl, annot_refsIn hty keys.2.1, annot_refsIn hval keys.2.2⟩

#guard_kernel_axioms annot_refsIn [propext]
#guard_kernel_axioms singleton_keys [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms singleton_type_keys [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms singleton_theorem_keys [propext, Classical.choice, Quot.sound]

end IxCCAiur.IxVM.CollectorKeys

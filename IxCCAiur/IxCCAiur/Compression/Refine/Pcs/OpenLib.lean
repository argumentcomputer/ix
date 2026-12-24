import IxCCAiur.Compression.Refine.Pcs.OpenRep
import Ix.Cert.MultiStarkSource.Obs.MLib
import Aiur.Library.List.SourceSpec
import IxVM_A_Refinement.Lib.Words
import Ix.Cert.MultiStarkSource.Blake3
import Ix.Cert.MultiStarkSource.WorldTransfer

/-! # Library functions the PCS opening reaches, in the aggregator's world (`Refine.Pcs.OpenLib`)

* The generic list functions `Lists::length`, `Lists::concat` and `Lists::drop` at every
  instance: the length as a field element, the concatenation, the list without its first
  `n.val` elements. The proofs invert the aggregator's path lemmas (`Obs.MLib`) as IxVM's
  `IxVM.Refinement.Lib.Lists` does in IxVM's world.
* `UInt32::less_than_fields`, `Fields::is_zero`, `UInt8::to_field`: the aggregator and IxVM
  include the same library, `libNames` lists what these reach and `lib_agree` checks by
  evaluation that it is the same in both programs, so their IxVM contracts apply. -/

set_option autoImplicit false

namespace Refine.Pcs

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library Aiur.Library.List
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open Aiur.Library.List.SourceSpec (rep_nil_of_load rep_cons_of_load rep_store_cons rep_store_nil
  val_sub_one sub_one_inv)

/-! ## Generic lists -/

section Lists
variable {α : Type} {t : Generic.Ty} {R : Heap F → α → SourceValue F → Prop}

/-- **`Lists::length`**: the length, as a field element; no allocation. -/
theorem length_spec {xs : List α} : ∀ {l r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    ObsFn W (Instance.mk "Lists::length" [t]).symbol [l] h r h' cs →
    RepList (Instance.mk "Lists::Node" [t]).symbol R h xs l →
    r = .field (xs.length : F) ∧ h' = h := by
  induction xs with
  | nil =>
    intro l r h h' cs ev hl
    rcases MultiStarkSource.Aggregate.Obs.«Lists::length».obs ev with ⟨ld, rfl, rfl, -⟩ |
      ⟨w, rest, x, m, cs', ld, ev', rfl, op, -⟩
    · simp
    · obtain ⟨z, zs, he, -, -⟩ := rep_cons_of_load hl ld
      cases he
  | cons z zs ih =>
    intro l r h h' cs ev hl
    rcases MultiStarkSource.Aggregate.Obs.«Lists::length».obs ev with ⟨ld, rfl, rfl, -⟩ |
      ⟨w, rest, x, m, cs', ld, ev', rfl, op, -⟩
    · cases rep_nil_of_load hl ld
    · obtain ⟨z', zs', he, -, hzs⟩ := rep_cons_of_load hl ld
      injection he with h1 h2
      subst h1 h2
      obtain ⟨rfl, rfl⟩ := ih ev' hzs
      simp only [evalBinOp, Except.ok.injEq] at op
      subst op
      simp

/-- **`Lists::concat`**: the concatenation, in the final heap. -/
theorem concat_spec (hR : HeapMono₂ R) {xs : List α} :
    ∀ {ys : List α} {a b r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    ObsFn W (Instance.mk "Lists::concat" [t]).symbol [a, b] h r h' cs →
    RepList (Instance.mk "Lists::Node" [t]).symbol R h xs a →
    RepList (Instance.mk "Lists::Node" [t]).symbol R h ys b →
    RepList (Instance.mk "Lists::Node" [t]).symbol R h' (xs ++ ys) r := by
  induction xs with
  | nil =>
    intro ys a b r h h' cs ev ha hb
    rcases MultiStarkSource.Aggregate.Obs.«Lists::concat».obs ev with ⟨ld, rfl, rfl, -⟩ |
      ⟨x, rest, v, m, cs', ld, rfl, rfl, ev', -⟩
    · simpa using hb
    · obtain ⟨z, zs, he, -, -⟩ := rep_cons_of_load ha ld
      cases he
  | cons z zs ih =>
    intro ys a b r h h' cs ev ha hb
    rcases MultiStarkSource.Aggregate.Obs.«Lists::concat».obs ev with ⟨ld, rfl, rfl, -⟩ |
      ⟨x, rest, v, m, cs', ld, rfl, rfl, ev', -⟩
    · cases rep_nil_of_load ha ld
    · obtain ⟨z', zs', he, hz, hzs⟩ := rep_cons_of_load ha ld
      injection he with h1 h2
      subst h1 h2
      have hrec := ih ev' hzs hb
      exact rep_store_cons hR (hR ev'.heap_extends hz) hrec

/-- **`Lists::drop`** with the counter `n`: a derivation exists only for `n.val` at most the
length, and returns the list without its first `n.val` elements (no allocation). -/
theorem drop_spec (k : Nat) : ∀ {xs : List α} {l r : SourceValue F} {n : F} {h h' : Heap F}
    {cs : List (Call F)}, n.val = k →
    ObsFn W (Instance.mk "Lists::drop" [t]).symbol [l, .field n] h r h' cs →
    RepList (Instance.mk "Lists::Node" [t]).symbol R h xs l →
    n.val ≤ xs.length ∧ RepList (Instance.mk "Lists::Node" [t]).symbol R h (xs.drop n.val) r ∧
      h' = h := by
  induction k with
  | zero =>
    intro xs l r n h h' cs hk ev hl
    rcases MultiStarkSource.Aggregate.Obs.«Lists::drop».obs ev with ⟨hv, rfl, rfl, -⟩ |
      ⟨m, p, cs', v, w, rest, hne, op, ev', ld, rfl, rfl, -⟩
    · injection hv with hn
      subst hn
      refine ⟨by simp, by simpa using hl, rfl⟩
    · have hn : n ≠ 0 := fun e => hne (by rw [e])
      have hpred := val_sub_one hn
      omega
  | succ k ih =>
    intro xs l r n h h' cs hk ev hl
    rcases MultiStarkSource.Aggregate.Obs.«Lists::drop».obs ev with ⟨hv, rfl, rfl, -⟩ |
      ⟨m, p, cs', v, w, rest, hne, op, ev', ld, rfl, rfl, -⟩
    · injection hv with hn
      subst hn
      refine ⟨by simp, by simpa using hl, rfl⟩
    · have hn : n ≠ 0 := fun e => hne (by rw [e])
      obtain rfl := sub_one_inv op
      have hpred := val_sub_one hn
      obtain ⟨hle, hdrop, rfl⟩ := ih (n := n - 1) (by omega) ev' hl
      obtain ⟨z, zs, hzs, -, hrest⟩ := rep_cons_of_load hdrop ld
      have hlen : (n - 1).val < xs.length := by
        have := congrArg List.length hzs
        simp only [List.length_drop, List.length_cons] at this
        omega
      refine ⟨by omega, ?_, rfl⟩
      rw [← hpred, ← List.tail_drop, hzs]
      exact hrest

end Lists

/-! ## Words and fields, through IxVM -/

/-- The word and field library functions the PCS opening reaches. -/
def libNames : List String :=
  multistark_closure% "UInt32::less_than_fields" ++ multistark_closure% "Fields::is_zero" ++
  multistark_closure% "UInt8::to_field"

/-- **The aggregator's world and IxVM's agree on these library functions.** -/
theorem lib_agree : MultiStarkSource.Transfer.Agree W IxVM_A.source.world (· ∈ libNames) :=
  MultiStarkSource.Transfer.agree_of_sourceAgree (fuel := 2) (by decide +kernel) rfl

theorem toIxVM {name : String} {args : List (SourceValue F)} {h h' : Heap F}
    {r : SourceValue F} (hn : name ∈ libNames) (ev : EvalFn W name args h r h') :
    ∃ cs, ObsFn IxVM_A.source.world name args h r h' cs :=
  (MultiStarkSource.Transfer.EvalFn.transfer lib_agree ev hn).observe

/-- **`UInt32::less_than_fields`**: both arguments are below `2^32`, and the result is their
comparison. -/
theorem less_than_fields {a b : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "UInt32::less_than_fields" [.field a, .field b] h r h') :
    a.val < 2 ^ 32 ∧ b.val < 2 ^ 32 ∧ r = .field (if a.val < b.val then 1 else 0) ∧ h' = h := by
  obtain ⟨_, ob⟩ := toIxVM (by decide +kernel) ev
  obtain ⟨a', b', ha, hb, h1, h2, rfl, rfl⟩ := IxVM.Refinement.Lib.less_than_fields_spec ob
  cases Value.field.inj ha
  cases Value.field.inj hb
  exact ⟨h1, h2, rfl, rfl⟩

/-- **`Fields::is_zero`**. -/
theorem fields_is_zero {a : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Fields::is_zero" [.field a] h r h') :
    r = .field (if a = 0 then 1 else 0) ∧ h' = h := by
  obtain ⟨_, ob⟩ := toIxVM (by decide +kernel) ev
  exact IxVM.Refinement.Lib.is_zero_field ob

/-- **`UInt8::to_field`** returns its argument. -/
theorem u8_to_field {x r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "UInt8::to_field" [x] h r h') : r = x ∧ h' = h := by
  obtain ⟨_, ob⟩ := toIxVM (by decide +kernel) ev
  exact IxVM.Refinement.Lib.u8_to_field_spec ob

/-! ## Field arithmetic on canonical naturals -/

theorem p_val : p = 18446744069414584321 := rfl

/-- The value of the cast of a canonical natural. -/
theorem val_natCast {n : Nat} (hn : Canon n) : ((n : F)).val = n :=
  ZMod.val_natCast_of_lt hn

/-- `less_than_fields` on two canonical naturals. -/
theorem less_than_nat {a b : Nat} (ha : Canon a) (hb : Canon b) {r : SourceValue F}
    {h h' : Heap F} (ev : EvalFn W "UInt32::less_than_fields" [natV a, natV b] h r h') :
    a < 2 ^ 32 ∧ b < 2 ^ 32 ∧ r = natV (if a < b then 1 else 0) ∧ h' = h := by
  obtain ⟨h1, h2, rfl, rfl⟩ := less_than_fields ev
  rw [val_natCast ha, val_natCast hb] at *
  refine ⟨h1, h2, ?_, rfl⟩
  split <;> simp

end Refine.Pcs

import Ix.Cert.MultiStarkSource.Source
import Ix.Cert.MultiStarkSource.WorldTransfer
import Ix.Cert.MultiStarkSource.ByteStream
import IxCCAiur.Compression.Refine.Core
import Ix.Cert.ProgramBridge.Claimed
import Aiur.Generic.Refinement.Obs

/-! # World transfer `Recursion.W → Aggregate.W`, bounded `read_byte_stream`, and entry inversion (`Refine.Outer.Transfer`)

Bridges the recursive verifier's source world `MultiStarkSource.Recursion.W` to the aggregator's
source world `MultiStarkSource.Aggregate.W` where all `IxCCAiur.Compression.Refine.*` lemmas live:

* `SubWorld` / `ObsFn.transferSub`: one-way semantic embedding of source worlds when the target
  world extends the source world's nominals (enums & structs), preserves every callee in `S`, and
  agrees on all constants and patterns used in their bodies (including `.orElse`, `.record`, and
  `.constructAs` patterns, and arbitrary generic function instances).
* `rec_to_aggr_obs`: moves any observed derivation in `MultiStarkSource.Recursion.W` of any callee
  other than `"MultiStark::verify_multi_stark_proof"` directly into `MultiStarkSource.Aggregate.W`
  with identical call trace `cs`.
* `fieldArgsBounded_of_retainedRec`: restricts `FieldArgsBoundedOn (· ∈ retainedNamesRec)` to
  `Refine.FieldArgsBounded`.
* `read_byte_stream_bounded`: proves unconditionally from `FieldArgsBounded cs callBound` that any
  observed derivation of `StarkIO::read_byte_stream` builds a valid byte stream of length at most
  `8 * callBound + 7` (`< 2 ^ 43 < 2 ^ 64`), even for arbitrary field lengths `len : F`.
* `verify_multi_stark_proof_obs`: unpacks the straight-line body of
  `MultiStark::verify_multi_stark_proof` and transfers every sub-call into
  `MultiStarkSource.Aggregate.W`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.Outer

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStarkSource.Transfer (PatAgree selectArm_agree selectArm_mem literalOf literalOf_eq
  source_constDepth)
open MultiStarkSource.Aggregate.Leaf (Stream stream_cons_snoc node_instance select_len sub_field
  read_byte_stream_spec u8_fromFields Small)

/-! ## One-way sub-world embedding -/

section SubWorld

/-- An expression closed for one-way transfer from `w₁` to `w₂` over callees `S`
(when `w₁.typed` implies `w₂.typed` globally). -/
inductive SubClosed (w₁ w₂ : World F) (S : String → Prop) : Types → Generic.Expr F → Prop where
  | literal {types : Types} {x : F} : SubClosed w₁ w₂ S types (.literal x)
  | var {types : Types} {name : String} : SubClosed w₁ w₂ S types (.var name)
  | global {types : Types} {name : String} {type : Generic.Ty}
      (agree : ∀ p, w₁.constant name (type.subst types) = .ok p →
        w₂.constant name (type.subst types) = .ok p)
      (body : ∀ pattern body, w₁.constant name (type.subst types) = .ok pattern →
        Consts.toExpr pattern = .ok body → SubClosed w₁ w₂ S [] body) :
      SubClosed w₁ w₂ S types (.global name (some type))
  | globalNone {types : Types} {name : String} : SubClosed w₁ w₂ S types (.global name none)
  | tuple {types : Types} {es : List (Generic.Expr F)} (items : ∀ e ∈ es, SubClosed w₁ w₂ S types e) :
      SubClosed w₁ w₂ S types (.tuple es)
  | array {types : Types} {es : List (Generic.Expr F)} (items : ∀ e ∈ es, SubClosed w₁ w₂ S types e) :
      SubClosed w₁ w₂ S types (.array es)
  | «repeat» {types : Types} {e : Generic.Expr F} {n : Nat} (value : SubClosed w₁ w₂ S types e) :
      SubClosed w₁ w₂ S types (.repeat e n)
  | index {types : Types} {e : Generic.Expr F} {i : Nat} (value : SubClosed w₁ w₂ S types e) :
      SubClosed w₁ w₂ S types (.index e i)
  | slice {types : Types} {e : Generic.Expr F} {i : Nat} {j : Option Nat}
      (value : SubClosed w₁ w₂ S types e) : SubClosed w₁ w₂ S types (.slice e i j)
  | construct {types : Types} {name : String} {args : Option (List Generic.Ty)} {ctor : String}
      {es : List (Generic.Expr F)} (items : ∀ e ∈ es, SubClosed w₁ w₂ S types e) :
      SubClosed w₁ w₂ S types (.construct name args ctor es)
  | constructAs {types : Types} {params : List String} {t : Generic.Ty} {ctor : String}
      {es : List (Generic.Expr F)} (items : ∀ e ∈ es, SubClosed w₁ w₂ S types e) :
      SubClosed w₁ w₂ S types (.constructAs params t ctor es)
  | record {types : Types} {head} {es : List (Generic.Expr F)}
      (items : ∀ e ∈ es, SubClosed w₁ w₂ S types e) : SubClosed w₁ w₂ S types (.record head es)
  | member {types : Types} {e : Generic.Expr F} {field} (value : SubClosed w₁ w₂ S types e) :
      SubClosed w₁ w₂ S types (.member e field)
  | update {types : Types} {paths} {es : List (Generic.Expr F)}
      (items : ∀ e ∈ es, SubClosed w₁ w₂ S types e) : SubClosed w₁ w₂ S types (.update paths es)
  | builtin {types : Types} {op} {es : List (Generic.Expr F)}
      (items : ∀ e ∈ es, SubClosed w₁ w₂ S types e) : SubClosed w₁ w₂ S types (.builtin op es)
  | project {types : Types} {e : Generic.Expr F} {i : Nat} (value : SubClosed w₁ w₂ S types e) :
      SubClosed w₁ w₂ S types (.project e i)
  | letValue {types : Types} {p : Generic.Pattern F} {e b : Generic.Expr F}
      (pat : PatAgree w₁ w₂ types p)
      (value : SubClosed w₁ w₂ S types e) (body : SubClosed w₁ w₂ S types b) :
      SubClosed w₁ w₂ S types (.letValue p e b)
  | store {types : Types} {e : Generic.Expr F} (value : SubClosed w₁ w₂ S types e) :
      SubClosed w₁ w₂ S types (.store e)
  | load {types : Types} {e : Generic.Expr F} (value : SubClosed w₁ w₂ S types e) :
      SubClosed w₁ w₂ S types (.load e)
  | hint {types : Types} {t : Generic.Ty} {e : Generic.Expr F} {channel : String}
      (key : SubClosed w₁ w₂ S types e) : SubClosed w₁ w₂ S types (.hint t e channel)
  | neg {types : Types} {e : Generic.Expr F} (value : SubClosed w₁ w₂ S types e) :
      SubClosed w₁ w₂ S types (.neg e)
  | binary {types : Types} {op} {l r : Generic.Expr F} (left : SubClosed w₁ w₂ S types l)
      (right : SubClosed w₁ w₂ S types r) : SubClosed w₁ w₂ S types (.binary op l r)
  | call {types : Types} {name : String} {typeArgs : Option (List Generic.Ty)}
      {es : List (Generic.Expr F)}
      (callee : S (instanceName types name typeArgs))
      (items : ∀ e ∈ es, SubClosed w₁ w₂ S types e) :
      SubClosed w₁ w₂ S types (.call name typeArgs es)
  | matchValue {types : Types} {e : Generic.Expr F} {arms : List (Generic.Pattern F × Generic.Expr F)}
      (value : SubClosed w₁ w₂ S types e)
      (pats : ∀ a ∈ arms, PatAgree w₁ w₂ types a.1)
      (bodies : ∀ a ∈ arms, SubClosed w₁ w₂ S types a.2) :
      SubClosed w₁ w₂ S types (.matchValue e arms)
  | control {types : Types} {k} {e : Generic.Expr F} (body : SubClosed w₁ w₂ S types e) :
      SubClosed w₁ w₂ S types (.control k e)

/-- One-way embedding of world `w₁` into world `w₂` over callees `S`. -/
structure SubWorld (w₁ w₂ : World F) (S : String → Prop) : Prop where
  prepare : ∀ name, S name → ∀ args triple,
    w₁.prepare name args = .ok triple → w₂.prepare name args = .ok triple
  typed : ∀ T c, w₁.typed T c = true → w₂.typed T c = true
  closed : ∀ name, S name → ∀ args types locals expr,
    w₁.prepare name args = .ok (types, locals, expr) → SubClosed w₁ w₂ S types expr

private theorem subClosed_head {w₁ w₂ : World F} {S : String → Prop} {types : Types}
    {e : Generic.Expr F} {es : List (Generic.Expr F)}
    (h : ∀ x ∈ e :: es, SubClosed w₁ w₂ S types x) : SubClosed w₁ w₂ S types e :=
  h e List.mem_cons_self

private theorem subClosed_tail {w₁ w₂ : World F} {S : String → Prop} {types : Types}
    {e : Generic.Expr F} {es : List (Generic.Expr F)}
    (h : ∀ x ∈ e :: es, SubClosed w₁ w₂ S types x) : ∀ x ∈ es, SubClosed w₁ w₂ S types x :=
  fun x hx => h x (List.mem_cons_of_mem _ hx)

private theorem subArm_closed {w₁ w₂ : World F} {S : String → Prop} {types : Types}
    {arms : List (Generic.Pattern F × Generic.Expr F)} {body : Generic.Expr F}
    {w : World F} {heap : Heap F} {v : SourceValue F} {bindings : Environment F Nat}
    (h : ∀ a ∈ arms, SubClosed w₁ w₂ S types a.2)
    (sel : SourceSemantics.selectArm w types heap v arms = .ok (some (bindings, body))) :
    SubClosed w₁ w₂ S types body := by
  obtain ⟨p, hp⟩ := MultiStarkSource.Transfer.selectArm_mem sel
  exact h _ hp

/-- **One-way observed derivation transfer**: moves an `ObsFn` derivation in `w₁` to `w₂`
with the exact same call trace `calls`. -/
theorem ObsFn.transferSub {w₁ w₂ : World F} {S : String → Prop}
    (sub : SubWorld w₁ w₂ S) {name : String} {args : List (SourceValue F)}
    {before after : Heap F} {result : SourceValue F} {calls : List (Call F)}
    (ev : ObsFn w₁ name args before result after calls) (hS : S name) :
    ObsFn w₂ name args before result after calls := by
  revert hS
  induction ev using ObsFn.rec
    (motive_1 := fun types locals expr before result after calls _ =>
      SubClosed w₁ w₂ S types expr → ObsExpr w₂ types locals expr before result after calls)
    (motive_2 := fun types locals exprs before values after calls _ =>
      (∀ e ∈ exprs, SubClosed w₁ w₂ S types e) →
        ObsArgs w₂ types locals exprs before values after calls)
    (motive_4 := fun types locals expr before target result after calls _ =>
      SubClosed w₁ w₂ S types expr → ObsExit w₂ types locals expr before target result after calls)
    (motive_5 := fun types locals exprs before target result after calls _ =>
      (∀ e ∈ exprs, SubClosed w₁ w₂ S types e) →
        ObsArgsExit w₂ types locals exprs before target result after calls) with
  | block _ ih => rename_i hc; cases hc with | control h => exact .block (ih h)
  | blockExit _ ih => rename_i hc; cases hc with | control h => exact .blockExit (ih h)
  | literal => exact .literal
  | var lookup => exact .var lookup
  | global lookup interpreted _ ih =>
    rename_i hc
    cases hc with
    | global agree body =>
      exact .global (agree _ lookup) interpreted (ih (body _ _ lookup interpreted))
  | tuple _ ih => rename_i hc; cases hc with | tuple h => exact .tuple (ih h)
  | array _ ih => rename_i hc; cases hc with | array h => exact .array (ih h)
  | «repeat» _ ih => rename_i hc; cases hc with | «repeat» h => exact .«repeat» (ih h)
  | index _ projected ih => rename_i hc; cases hc with | index h => exact .index (ih h) projected
  | slice _ sliced ih => rename_i hc; cases hc with | slice h => exact .slice (ih h) sliced
  | builtin _ applied ih => rename_i hc; cases hc with | builtin h => exact .builtin (ih h) applied
  | update _ updated ih => rename_i hc; cases hc with | update h => exact .update (ih h) updated
  | record _ ih => rename_i hc; cases hc with | record h => exact .record (ih h)
  | member _ projected ih =>
    rename_i hc; cases hc with | member h => exact .member (ih h) projected
  | construct _ ih => rename_i hc; cases hc with | construct h => exact .construct (ih h)
  | constructAs _ ih => rename_i hc; cases hc with | constructAs h => exact .constructAs (ih h)
  | project _ projected ih =>
    rename_i hc; cases hc with | project h => exact .project (ih h) projected
  | letValue _ matched _ ih₁ ih₂ =>
    rename_i hc
    cases hc with
    | letValue pat value body =>
      exact .letValue (ih₁ value) ((pat _ _).symm.trans matched) (ih₂ body)
  | store _ ih => rename_i hc; cases hc with | store h => exact .store (ih h)
  | load _ loaded ih => rename_i hc; cases hc with | load h => exact .load (ih h) loaded
  | hint _ typed ih =>
    rename_i hc; cases hc with | hint key => exact .hint (ih key) (sub.typed _ _ typed)
  | neg _ operation ih => rename_i hc; cases hc with | neg h => exact .neg (ih h) operation
  | binary _ _ operation ih₁ ih₂ =>
    rename_i hc; cases hc with | binary l r => exact .binary (ih₁ l) (ih₂ r) operation
  | call _ _ ih₁ ih₂ =>
    rename_i hc; cases hc with | call callee items => exact .call (ih₁ items) (ih₂ callee)
  | matchValue _ selected _ ih₁ ih₂ =>
    rename_i hc
    cases hc with
    | matchValue value pats bodies =>
      exact .matchValue (ih₁ value)
        ((selectArm_agree pats).symm.trans selected)
        (ih₂ (subArm_closed bodies selected))
  | nil => exact .nil
  | cons _ _ ih₁ ih₂ =>
    rename_i hc; exact .cons (ih₁ (subClosed_head hc)) (ih₂ (subClosed_tail hc))
  | intro prepared _ ih =>
    intro hS
    exact .intro (sub.prepare _ hS _ _ prepared) (ih (sub.closed _ hS _ _ _ _ prepared))
  | returned prepared _ ih =>
    intro hS
    exact .returned (sub.prepare _ hS _ _ prepared) (ih (sub.closed _ hS _ _ _ _ prepared))
  | exit _ ih => rename_i hc; cases hc with | control h => exact .exit (ih h)
  | exitPayload _ ih => rename_i hc; cases hc with | control h => exact .exitPayload (ih h)
  | fromBlock different _ ih =>
    rename_i hc; cases hc with | control h => exact .fromBlock different (ih h)
  | fromGlobal lookup interpreted _ ih =>
    rename_i hc
    cases hc with
    | global agree body =>
      exact .fromGlobal (agree _ lookup) interpreted (ih (body _ _ lookup interpreted))
  | fromTuple _ ih => rename_i hc; cases hc with | tuple h => exact .fromTuple (ih h)
  | fromArray _ ih => rename_i hc; cases hc with | array h => exact .fromArray (ih h)
  | fromRepeat _ ih => rename_i hc; cases hc with | «repeat» h => exact .fromRepeat (ih h)
  | fromIndex _ ih => rename_i hc; cases hc with | index h => exact .fromIndex (ih h)
  | fromSlice _ ih => rename_i hc; cases hc with | slice h => exact .fromSlice (ih h)
  | fromBuiltin _ ih => rename_i hc; cases hc with | builtin h => exact .fromBuiltin (ih h)
  | fromUpdate _ ih => rename_i hc; cases hc with | update h => exact .fromUpdate (ih h)
  | fromRecord _ ih => rename_i hc; cases hc with | record h => exact .fromRecord (ih h)
  | fromMember _ ih => rename_i hc; cases hc with | member h => exact .fromMember (ih h)
  | fromConstruct _ ih => rename_i hc; cases hc with | construct h => exact .fromConstruct (ih h)
  | fromConstructAs _ ih =>
    rename_i hc; cases hc with | constructAs h => exact .fromConstructAs (ih h)
  | fromProject _ ih => rename_i hc; cases hc with | project h => exact .fromProject (ih h)
  | fromLetValue _ ih => rename_i hc; cases hc with | letValue _ h _ => exact .fromLetValue (ih h)
  | letBody _ matched _ ih₁ ih₂ =>
    rename_i hc
    cases hc with
    | letValue pat value body =>
      exact .letBody (ih₁ value) ((pat _ _).symm.trans matched) (ih₂ body)
  | fromStore _ ih => rename_i hc; cases hc with | store h => exact .fromStore (ih h)
  | fromLoad _ ih => rename_i hc; cases hc with | load h => exact .fromLoad (ih h)
  | fromHint _ ih => rename_i hc; cases hc with | hint h => exact .fromHint (ih h)
  | fromNeg _ ih => rename_i hc; cases hc with | neg h => exact .fromNeg (ih h)
  | binaryLeft _ ih => rename_i hc; cases hc with | binary l _ => exact .binaryLeft (ih l)
  | binaryRight _ _ ih₁ ih₂ =>
    rename_i hc; cases hc with | binary l r => exact .binaryRight (ih₁ l) (ih₂ r)
  | fromCall _ ih => rename_i hc; cases hc with | call _ items => exact .fromCall (ih items)
  | fromMatchValue _ ih =>
    rename_i hc; cases hc with | matchValue value _ _ => exact .fromMatchValue (ih value)
  | matchBody _ selected _ ih₁ ih₂ =>
    rename_i hc
    cases hc with
    | matchValue value pats bodies =>
      exact .matchBody (ih₁ value)
        ((selectArm_agree pats).symm.trans selected)
        (ih₂ (subArm_closed bodies selected))
  | head _ ih => rename_i hc; exact .head (ih (subClosed_head hc))
  | tail _ _ ih₁ ih₂ =>
    rename_i hc; exact .tail (ih₁ (subClosed_head hc)) (ih₂ (subClosed_tail hc))

/-! ## Decidable checker for source-to-source sub-world embedding -/

private theorem wellFormed_mono {A : Type} {e₁ e₂ : String → Option Aiur.EnumDecl}
    (hmono : ∀ n d, e₁ n = some d → e₂ n = some d) :
    ∀ v : Value F A, wellFormed e₁ v = true → wellFormed e₂ v = true
  | .field _, _ => by rw [wellFormed]
  | .ptr _ _, _ => by rw [wellFormed]
  | .tuple xs, h => by
    rw [wellFormed, List.all_eq_true] at h ⊢
    intro b hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
    exact wellFormed_mono hmono x (h _ (List.mem_map.mpr ⟨x, hx, rfl⟩))
  | .construct n c xs, h => by
    rw [wellFormed] at h ⊢
    cases he₁ : e₁ n with
    | none => simp [he₁] at h
    | some d =>
      have he₂ := hmono n d he₁
      rw [he₁] at h
      rw [he₂]
      simp only [bind, Option.bind] at h ⊢
      cases hf : d.constructors.find? (·.name == c) with
      | none => simp [hf] at h
      | some ctor =>
        rw [hf] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h ⊢
        refine ⟨h.1, fun b hb => ?_⟩
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
        exact wellFormed_mono hmono x (h.2 _ (List.mem_map.mpr ⟨x, hx, rfl⟩))
termination_by v => sizeOf v
decreasing_by
  all_goals simp_wf
  all_goals have := List.sizeOf_lt_of_mem hx; omega

private theorem list_map_congr_id {α : Type} {f : α → α} :
    ∀ {l : List α}, (∀ x ∈ l, f x = x) → l.map f = l
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.map_cons, h x List.mem_cons_self,
      list_map_congr_id (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem ty_subst_of_concrete (env : Types) :
    ∀ t : Generic.Ty, t.concrete = true → t.subst env = t
  | .field, _ => by simp [Generic.Ty.subst]
  | .param _, h => by simp [Generic.Ty.concrete, Generic.Ty.parameters] at h
  | .ptr target, h => by
    simp only [Generic.Ty.subst]
    congr 1
    exact ty_subst_of_concrete env target
      (by simpa [Generic.Ty.concrete, Generic.Ty.parameters] using h)
  | .array target n, h => by
    simp only [Generic.Ty.subst]
    congr 1
    exact ty_subst_of_concrete env target
      (by simpa [Generic.Ty.concrete, Generic.Ty.parameters] using h)
  | .tuple items, h => by
    simp only [Generic.Ty.concrete, Generic.Ty.parameters, List.isEmpty_iff,
      List.flatMap_eq_nil_iff] at h
    simp only [Generic.Ty.subst]
    congr 1
    exact list_map_congr_id fun x hx =>
      ty_subst_of_concrete env x (by simp [Generic.Ty.concrete, h x hx])
  | .named name args, h => by
    simp only [Generic.Ty.concrete, Generic.Ty.parameters, List.isEmpty_iff,
      List.flatMap_eq_nil_iff] at h
    simp only [Generic.Ty.subst]
    congr 1
    exact list_map_congr_id fun x hx =>
      ty_subst_of_concrete env x (by simp [Generic.Ty.concrete, h x hx])
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals try omega
  all_goals have := List.sizeOf_lt_of_mem hx; omega

/-- A callee symbol whose underlying function name is not `excluded`. -/
def NotExcluded (excluded : String) (name : String) : Prop :=
  match (Instance.ofSymbol name).toOption with
  | some k => k.name ≠ excluded
  | none => True

private theorem notExcluded_instanceName {excluded name : String} {types : Types}
    {typeArgs : Option (List Generic.Ty)}
    (hne : name ≠ excluded) (hhead : name.toList.head? ≠ some '$') :
    NotExcluded excluded (instanceName types name typeArgs) := by
  unfold NotExcluded instanceName
  have hsym := Instance.ofSymbol_symbol ⟨name, (typeArgs.getD []).map (Generic.Ty.subst types)⟩
    (fun _ => hhead)
  rw [hsym]
  exact hne

mutual
/-- Pattern agreement check supporting `.orElse`, `.record`, `.constructAs`, and concrete globals. -/
def patSubOk (w₁ w₂ : World F) : Generic.Pattern F → Bool
  | .literal _ | .wildcard | .bind _ => true
  | .global name (some type) =>
    type.concrete &&
      match literalOf (w₁.constant name type), literalOf (w₂.constant name type) with
      | some x, some y => decide (x = y)
      | _, _ => false
  | .global _ none => false
  | .load p => patSubOk w₁ w₂ p
  | .repeat p _ => patSubOk w₁ w₂ p
  | .tuple ps | .array ps | .construct _ _ ps | .constructAs _ _ _ ps | .record _ ps =>
    patSubOkList w₁ w₂ ps
  | .orElse l r _ => patSubOk w₁ w₂ l && patSubOk w₁ w₂ r

def patSubOkList (w₁ w₂ : World F) : List (Generic.Pattern F) → Bool
  | [] => true
  | p :: ps => patSubOk w₁ w₂ p && patSubOkList w₁ w₂ ps
end

private theorem matchListWith_congr {α : Type}
    {f₁ f₂ : α → SourceValue F → Except EvalError (Option (Environment F Nat))}
    (hf : ∀ a b, f₁ a b = f₂ a b) :
    ∀ (xs : List α) (ys : List (SourceValue F)),
      matchListWith f₁ xs ys = matchListWith f₂ xs ys
  | [], [] => rfl
  | a :: xs, b :: ys => by simp only [matchListWith, hf a b, matchListWith_congr hf xs ys]
  | [], _ :: _ | _ :: _, [] => rfl

mutual
private theorem patSubOk_match {w₁ w₂ : World F} (hd₁ : 0 < w₁.constDepth) (hd₂ : 0 < w₂.constDepth)
    (types : Types) :
    ∀ p : Generic.Pattern F, patSubOk w₁ w₂ p = true → ∀ heap v,
      matchPatternWith w₁.constant w₁.constDepth types heap p v =
        matchPatternWith w₂.constant w₂.constDepth types heap p v
  | .literal _, _, _, _ => by simp only [matchPatternWith]
  | .wildcard, _, _, _ => by simp only [matchPatternWith]
  | .bind _, _, _, _ => by simp only [matchPatternWith]
  | .global name (some type), h, heap, v => by
    simp only [patSubOk, Bool.and_eq_true] at h
    obtain ⟨hconc, hlit⟩ := h
    cases h₁ : literalOf (w₁.constant name type) with
    | none => simp [h₁] at hlit
    | some x =>
      cases h₂ : literalOf (w₂.constant name type) with
      | none => simp [h₁, h₂] at hlit
      | some y =>
        simp only [h₁, h₂, decide_eq_true_eq] at hlit
        subst hlit
        obtain ⟨d₁, e₁⟩ := Nat.exists_eq_succ_of_ne_zero hd₁.ne'
        obtain ⟨d₂, e₂⟩ := Nat.exists_eq_succ_of_ne_zero hd₂.ne'
        rw [e₁, e₂]
        simp only [matchPatternWith, ty_subst_of_concrete types type hconc,
          literalOf_eq h₁, literalOf_eq h₂, bind, Except.bind]
  | .global _ none, h, _, _ => by simp [patSubOk] at h
  | .load p, h, heap, v => by
    simp only [patSubOk] at h
    have ih := patSubOk_match hd₁ hd₂ types p h
    simp only [matchPatternWith, ih]
  | .repeat p _, h, heap, v => by
    simp only [patSubOk] at h
    have ih := patSubOk_match hd₁ hd₂ types p h heap
    cases v <;> simp only [matchPatternWith, ih]
  | .tuple ps, h, heap, v => by
    simp only [patSubOk] at h
    have ih := patSubOkList_match hd₁ hd₂ types ps h
    have hf : ∀ (q : {x // x ∈ ps}) (u : SourceValue F),
        matchPatternWith w₁.constant w₁.constDepth types heap q.1 u =
          matchPatternWith w₂.constant w₂.constDepth types heap q.1 u :=
      fun q u => ih q.1 q.2 heap u
    cases v <;> simp only [matchPatternWith, hf]
  | .array ps, h, heap, v => by
    simp only [patSubOk] at h
    have ih := patSubOkList_match hd₁ hd₂ types ps h
    have hf : ∀ (q : {x // x ∈ ps}) (u : SourceValue F),
        matchPatternWith w₁.constant w₁.constDepth types heap q.1 u =
          matchPatternWith w₂.constant w₂.constDepth types heap q.1 u :=
      fun q u => ih q.1 q.2 heap u
    cases v <;> simp only [matchPatternWith, hf]
  | .construct _ _ ps, h, heap, v => by
    simp only [patSubOk] at h
    have ih := patSubOkList_match hd₁ hd₂ types ps h
    have hf : ∀ (q : {x // x ∈ ps}) (u : SourceValue F),
        matchPatternWith w₁.constant w₁.constDepth types heap q.1 u =
          matchPatternWith w₂.constant w₂.constDepth types heap q.1 u :=
      fun q u => ih q.1 q.2 heap u
    cases v <;> simp only [matchPatternWith, hf]
  | .constructAs _ _ _ ps, h, heap, v => by
    simp only [patSubOk] at h
    have ih := patSubOkList_match hd₁ hd₂ types ps h
    have hf : ∀ (q : {x // x ∈ ps}) (u : SourceValue F),
        matchPatternWith w₁.constant w₁.constDepth types heap q.1 u =
          matchPatternWith w₂.constant w₂.constDepth types heap q.1 u :=
      fun q u => ih q.1 q.2 heap u
    cases v <;> simp only [matchPatternWith, hf]
  | .record head ps, h, heap, v => by
    simp only [patSubOk] at h
    have ih := patSubOkList_match hd₁ hd₂ types ps h
    cases v with
    | construct name ctor vs =>
      simp only [matchPatternWith]
      refine ite_congr rfl (fun _ => rfl) fun _ => ?_
      simp only [bind, Except.bind, pure, Except.pure]
      refine ite_congr rfl (fun _ => rfl) fun _ => ?_
      exact matchListWith_congr
        (fun child u => by cases child with | none => rfl | some q => exact ih q.1 q.2 heap u)
        _ vs
    | field _ | tuple _ | ptr _ _ => simp only [matchPatternWith]
  | .orElse l r _, h, heap, v => by
    simp only [patSubOk, Bool.and_eq_true] at h
    have ihl := patSubOk_match hd₁ hd₂ types l h.1 heap v
    have ihr := patSubOk_match hd₁ hd₂ types r h.2 heap v
    simp only [matchPatternWith, ihl, ihr]

private theorem patSubOkList_match {w₁ w₂ : World F} (hd₁ : 0 < w₁.constDepth)
    (hd₂ : 0 < w₂.constDepth) (types : Types) :
    ∀ ps : List (Generic.Pattern F), patSubOkList w₁ w₂ ps = true → ∀ pat ∈ ps, ∀ heap v,
      matchPatternWith w₁.constant w₁.constDepth types heap pat v =
        matchPatternWith w₂.constant w₂.constDepth types heap pat v
  | [], _ => by simp
  | pat :: ps, h => by
    simp only [patSubOkList, Bool.and_eq_true] at h
    intro q hq
    rcases List.mem_cons.mp hq with hqp | hq
    · rw [hqp]; exact patSubOk_match hd₁ hd₂ types pat h.1
    · exact patSubOkList_match hd₁ hd₂ types ps h.2 q hq
end

private theorem patSubOk_sound {w₁ w₂ : World F} (hd₁ : 0 < w₁.constDepth)
    (hd₂ : 0 < w₂.constDepth) {types : Types} {pat : Generic.Pattern F}
    (h : patSubOk w₁ w₂ pat = true) :
    PatAgree w₁ w₂ types pat :=
  fun heap v => patSubOk_match hd₁ hd₂ types pat h heap v

mutual
/-- Expression check for one-way sub-world embedding, independent of `types`. -/
def bodySubAux (w₁ w₂ : World F) (excluded : String) (k : Generic.Pattern F → Bool) :
    Generic.Expr F → Bool
  | .literal _ | .var _ | .global _ none => true
  | .global name (some type) =>
    type.concrete &&
      match w₁.constant name type, w₂.constant name type with
      | .ok p, .ok q => p == q && k p
      | _, _ => false
  | .tuple es | .array es | .construct _ _ _ es | .constructAs _ _ _ es | .record _ es
  | .update _ es | .builtin _ es => bodySubAuxList w₁ w₂ excluded k es
  | .repeat e _ | .index e _ | .slice e _ _ | .member e _ | .project e _ | .store e | .load e
  | .hint _ e _ | .neg e | .control _ e => bodySubAux w₁ w₂ excluded k e
  | .letValue p e b =>
    patSubOk w₁ w₂ p && bodySubAux w₁ w₂ excluded k e && bodySubAux w₁ w₂ excluded k b
  | .binary _ l r => bodySubAux w₁ w₂ excluded k l && bodySubAux w₁ w₂ excluded k r
  | .call name _ es =>
    (name != excluded) && (name.toList.head? != some '$') && bodySubAuxList w₁ w₂ excluded k es
  | .matchValue e arms =>
    bodySubAux w₁ w₂ excluded k e && bodySubAuxArms w₁ w₂ excluded k arms

def bodySubAuxList (w₁ w₂ : World F) (excluded : String) (k : Generic.Pattern F → Bool) :
    List (Generic.Expr F) → Bool
  | [] => true
  | e :: es => bodySubAux w₁ w₂ excluded k e && bodySubAuxList w₁ w₂ excluded k es

def bodySubAuxArms (w₁ w₂ : World F) (excluded : String) (k : Generic.Pattern F → Bool) :
    List (Generic.Pattern F × Generic.Expr F) → Bool
  | [] => true
  | (p, b) :: arms =>
    patSubOk w₁ w₂ p && bodySubAux w₁ w₂ excluded k b && bodySubAuxArms w₁ w₂ excluded k arms
end

mutual
/-- Constant body check supporting literals, globals, repeats, loads, tuples, and arrays. -/
def constSubOk (g : Generic.Expr F → Bool) : Generic.Pattern F → Bool
  | .literal _ => true
  | .global n t => g (.global n t)
  | .repeat p _ => constSubOk g p
  | .load p => constSubOk g p
  | .tuple ps | .array ps => constSubOkList g ps
  | _ => false

def constSubOkList (g : Generic.Expr F → Bool) : List (Generic.Pattern F) → Bool
  | [] => true
  | p :: ps => constSubOk g p && constSubOkList g ps
end

/-- Closedness check following constant definitions `fuel` deep. -/
def bodySubOk (w₁ w₂ : World F) (excluded : String) : Nat → Generic.Expr F → Bool
  | 0 => bodySubAux w₁ w₂ excluded (fun _ => false)
  | fuel + 1 => bodySubAux w₁ w₂ excluded (constSubOk (bodySubOk w₁ w₂ excluded fuel))

mutual
private theorem bodySubAux_sound {w₁ w₂ : World F} {excluded : String}
    {k : Generic.Pattern F → Bool}
    (hk : ∀ p b, k p = true → Consts.toExpr p = .ok b → SubClosed w₁ w₂ (NotExcluded excluded) [] b)
    (hd₁ : 0 < w₁.constDepth) (hd₂ : 0 < w₂.constDepth) (types : Types) :
    ∀ e : Generic.Expr F, bodySubAux w₁ w₂ excluded k e = true →
      SubClosed w₁ w₂ (NotExcluded excluded) types e
  | .literal _, _ => .literal
  | .var _, _ => .var
  | .global _ none, _ => .globalNone
  | .global name (some type), h => by
    simp only [bodySubAux, Bool.and_eq_true] at h
    obtain ⟨hconc, hbody⟩ := h
    have hsub := ty_subst_of_concrete types type hconc
    cases h₁ : w₁.constant name type with
    | error _ => simp [h₁] at hbody
    | ok p =>
      cases h₂ : w₂.constant name type with
      | error _ => simp [h₁, h₂] at hbody
      | ok q =>
        simp only [h₁, h₂, Bool.and_eq_true, beq_iff_eq] at hbody
        obtain ⟨rfl, hkp⟩ := hbody
        refine .global (fun pat hp => ?_) (fun pat body hp hb => ?_)
        · rw [hsub] at hp ⊢
          rw [h₁, Except.ok.injEq] at hp
          subst hp
          exact h₂
        · rw [hsub, h₁, Except.ok.injEq] at hp
          subst hp
          exact hk p body hkp hb
  | .tuple es, h => .tuple (bodySubAuxList_sound hk hd₁ hd₂ types es (by simpa only [bodySubAux] using h))
  | .array es, h => .array (bodySubAuxList_sound hk hd₁ hd₂ types es (by simpa only [bodySubAux] using h))
  | .construct _ _ _ es, h =>
    .construct (bodySubAuxList_sound hk hd₁ hd₂ types es (by simpa only [bodySubAux] using h))
  | .constructAs _ _ _ es, h =>
    .constructAs (bodySubAuxList_sound hk hd₁ hd₂ types es (by simpa only [bodySubAux] using h))
  | .record _ es, h =>
    .record (bodySubAuxList_sound hk hd₁ hd₂ types es (by simpa only [bodySubAux] using h))
  | .update _ es, h =>
    .update (bodySubAuxList_sound hk hd₁ hd₂ types es (by simpa only [bodySubAux] using h))
  | .builtin _ es, h =>
    .builtin (bodySubAuxList_sound hk hd₁ hd₂ types es (by simpa only [bodySubAux] using h))
  | .repeat e _, h => .«repeat» (bodySubAux_sound hk hd₁ hd₂ types e (by simpa only [bodySubAux] using h))
  | .index e _, h => .index (bodySubAux_sound hk hd₁ hd₂ types e (by simpa only [bodySubAux] using h))
  | .slice e _ _, h => .slice (bodySubAux_sound hk hd₁ hd₂ types e (by simpa only [bodySubAux] using h))
  | .member e _, h => .member (bodySubAux_sound hk hd₁ hd₂ types e (by simpa only [bodySubAux] using h))
  | .project e _, h => .project (bodySubAux_sound hk hd₁ hd₂ types e (by simpa only [bodySubAux] using h))
  | .store e, h => .store (bodySubAux_sound hk hd₁ hd₂ types e (by simpa only [bodySubAux] using h))
  | .load e, h => .load (bodySubAux_sound hk hd₁ hd₂ types e (by simpa only [bodySubAux] using h))
  | .hint _ e _, h => .hint (bodySubAux_sound hk hd₁ hd₂ types e (by simpa only [bodySubAux] using h))
  | .neg e, h => .neg (bodySubAux_sound hk hd₁ hd₂ types e (by simpa only [bodySubAux] using h))
  | .control _ e, h => .control (bodySubAux_sound hk hd₁ hd₂ types e (by simpa only [bodySubAux] using h))
  | .letValue p e b, h => by
    simp only [bodySubAux, Bool.and_eq_true] at h
    exact .letValue (patSubOk_sound hd₁ hd₂ h.1.1)
      (bodySubAux_sound hk hd₁ hd₂ types e h.1.2)
      (bodySubAux_sound hk hd₁ hd₂ types b h.2)
  | .binary _ l r, h => by
    simp only [bodySubAux, Bool.and_eq_true] at h
    exact .binary (bodySubAux_sound hk hd₁ hd₂ types l h.1)
      (bodySubAux_sound hk hd₁ hd₂ types r h.2)
  | .call name typeArgs es, h => by
    simp only [bodySubAux, Bool.and_eq_true, bne_iff_ne] at h
    exact .call (notExcluded_instanceName h.1.1 h.1.2)
      (bodySubAuxList_sound hk hd₁ hd₂ types es h.2)
  | .matchValue e arms, h => by
    simp only [bodySubAux, Bool.and_eq_true] at h
    exact .matchValue (bodySubAux_sound hk hd₁ hd₂ types e h.1)
      (fun a ha => (bodySubAuxArms_sound hk hd₁ hd₂ types arms h.2 a ha).1)
      (fun a ha => (bodySubAuxArms_sound hk hd₁ hd₂ types arms h.2 a ha).2)

private theorem bodySubAuxList_sound {w₁ w₂ : World F} {excluded : String}
    {k : Generic.Pattern F → Bool}
    (hk : ∀ p b, k p = true → Consts.toExpr p = .ok b → SubClosed w₁ w₂ (NotExcluded excluded) [] b)
    (hd₁ : 0 < w₁.constDepth) (hd₂ : 0 < w₂.constDepth) (types : Types) :
    ∀ es : List (Generic.Expr F), bodySubAuxList w₁ w₂ excluded k es = true →
      ∀ e ∈ es, SubClosed w₁ w₂ (NotExcluded excluded) types e
  | [], _ => by simp
  | e :: es, h => by
    simp only [bodySubAuxList, Bool.and_eq_true] at h
    intro x hx
    rcases List.mem_cons.mp hx with hxe | hx
    · rw [hxe]; exact bodySubAux_sound hk hd₁ hd₂ types e h.1
    · exact bodySubAuxList_sound hk hd₁ hd₂ types es h.2 x hx

private theorem bodySubAuxArms_sound {w₁ w₂ : World F} {excluded : String}
    {k : Generic.Pattern F → Bool}
    (hk : ∀ p b, k p = true → Consts.toExpr p = .ok b → SubClosed w₁ w₂ (NotExcluded excluded) [] b)
    (hd₁ : 0 < w₁.constDepth) (hd₂ : 0 < w₂.constDepth) (types : Types) :
    ∀ arms : List (Generic.Pattern F × Generic.Expr F), bodySubAuxArms w₁ w₂ excluded k arms = true →
      ∀ a ∈ arms, PatAgree w₁ w₂ types a.1 ∧ SubClosed w₁ w₂ (NotExcluded excluded) types a.2
  | [], _ => by simp
  | (p, b) :: arms, h => by
    simp only [bodySubAuxArms, Bool.and_eq_true] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨patSubOk_sound hd₁ hd₂ h.1.1, bodySubAux_sound hk hd₁ hd₂ types b h.1.2⟩
    · exact bodySubAuxArms_sound hk hd₁ hd₂ types arms h.2 x hx
end

mutual
private theorem constSubOk_sound {w₁ w₂ : World F} {excluded : String}
    {g : Generic.Expr F → Bool}
    (hg : ∀ e, g e = true → SubClosed w₁ w₂ (NotExcluded excluded) [] e) :
    ∀ (p : Generic.Pattern F) (b : Generic.Expr F), constSubOk g p = true →
      Consts.toExpr p = .ok b → SubClosed w₁ w₂ (NotExcluded excluded) [] b
  | .literal _, b, _, hb => by
    simp only [Consts.toExpr, pure, Except.pure, Except.ok.injEq] at hb
    subst hb; exact .literal
  | .global n t, b, h, hb => by
    simp only [Consts.toExpr, pure, Except.pure, Except.ok.injEq] at hb
    subst hb; exact hg _ h
  | .repeat p n, b, h, hb => by
    simp only [constSubOk] at h
    cases he : Consts.toExpr p with
    | error _ => simp [Consts.toExpr, he, bind, Except.bind] at hb
    | ok e =>
      simp [Consts.toExpr, he, bind, Except.bind, pure, Except.pure] at hb
      subst hb; exact .«repeat» (constSubOk_sound hg p e h he)
  | .load p, b, h, hb => by
    simp only [constSubOk] at h
    cases he : Consts.toExpr p with
    | error _ => simp [Consts.toExpr, he, bind, Except.bind] at hb
    | ok e =>
      simp [Consts.toExpr, he, bind, Except.bind, pure, Except.pure] at hb
      subst hb; exact .store (constSubOk_sound hg p e h he)
  | .tuple ps, b, h, hb => by
    simp only [constSubOk] at h
    simp only [Consts.toExpr, bind, Except.bind] at hb
    cases hm : ps.mapM Consts.toExpr with
    | error _ => simp [hm] at hb
    | ok es =>
      rw [hm] at hb
      simp only [pure, Except.pure, Except.ok.injEq] at hb
      subst hb
      exact .tuple (constSubOkList_sound hg ps es h hm)
  | .array ps, b, h, hb => by
    simp only [constSubOk] at h
    simp only [Consts.toExpr, bind, Except.bind] at hb
    cases hm : ps.mapM Consts.toExpr with
    | error _ => simp [hm] at hb
    | ok es =>
      rw [hm] at hb
      simp only [pure, Except.pure, Except.ok.injEq] at hb
      subst hb
      exact .array (constSubOkList_sound hg ps es h hm)
  | .wildcard, _, h, _ | .bind _, _, h, _ | .orElse .., _, h, _ | .record .., _, h, _
  | .construct .., _, h, _ | .constructAs .., _, h, _ => by simp [constSubOk] at h

private theorem constSubOkList_sound {w₁ w₂ : World F} {excluded : String}
    {g : Generic.Expr F → Bool}
    (hg : ∀ e, g e = true → SubClosed w₁ w₂ (NotExcluded excluded) [] e) :
    ∀ (ps : List (Generic.Pattern F)) (es : List (Generic.Expr F)),
      constSubOkList g ps = true → ps.mapM Consts.toExpr = .ok es →
      ∀ e ∈ es, SubClosed w₁ w₂ (NotExcluded excluded) [] e
  | [], es, _, hmap => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hmap
    subst hmap; simp
  | p :: ps, es, h, hmap => by
    simp only [constSubOkList, Bool.and_eq_true] at h
    simp only [List.mapM_cons, bind, Except.bind] at hmap
    cases hp : Consts.toExpr p with
    | error _ => simp [hp] at hmap
    | ok e =>
      rw [hp] at hmap
      cases hps : ps.mapM Consts.toExpr with
      | error _ => simp [hps] at hmap
      | ok rest =>
        rw [hps] at hmap
        simp only [pure, Except.pure, Except.ok.injEq] at hmap
        subst hmap
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact constSubOk_sound hg p x h.1 hp
        · exact constSubOkList_sound hg ps rest h.2 hps x hx
end

private theorem bodySubOk_sound {w₁ w₂ : World F} {excluded : String}
    (hd₁ : 0 < w₁.constDepth) (hd₂ : 0 < w₂.constDepth) :
    ∀ (fuel : Nat) (types : Types) (e : Generic.Expr F),
      bodySubOk w₁ w₂ excluded fuel e = true → SubClosed w₁ w₂ (NotExcluded excluded) types e
  | 0, types, e, h =>
    bodySubAux_sound (fun _ _ hp _ => Bool.noConfusion hp) hd₁ hd₂ types e (by simpa only [bodySubOk] using h)
  | fuel + 1, types, e, h =>
    bodySubAux_sound (fun p b hp hb =>
      constSubOk_sound (fun e' he' => bodySubOk_sound hd₁ hd₂ fuel [] e' he') p b hp hb)
      hd₁ hd₂ types e (by simpa only [bodySubOk] using h)

private theorem subClosed_constantExpr {w₁ w₂ : World F} {S : String → Prop} {types : Types}
    (c : Constant F) : SubClosed w₁ w₂ S types (constantExpr c) := by
  cases c with
  | field => simpa only [constantExpr] using (SubClosed.literal (w₁ := w₁) (w₂ := w₂) (S := S))
  | ptr _ address => exact Empty.elim address
  | tuple values =>
    simp only [constantExpr]
    refine .tuple fun e he => ?_
    obtain ⟨value, hv, rfl⟩ := List.mem_map.mp he
    exact subClosed_constantExpr value
  | construct name ctor values =>
    simp only [constantExpr]
    refine .construct fun e he => ?_
    obtain ⟨value, hv, rfl⟩ := List.mem_map.mp he
    exact subClosed_constantExpr value
termination_by sizeOf c

private theorem ctorDecl_eq_of_beq {a b : Generic.ConstructorDecl} (h : (a == b) = true) : a = b := by
  cases a with | mk n1 f1 =>
  cases b with | mk n2 f2 =>
  have h' : (n1 == n2 && f1 == f2) = true := h
  simp only [Bool.and_eq_true, beq_iff_eq] at h'
  obtain ⟨rfl, rfl⟩ := h'; rfl

private theorem ctorDeclList_eq_of_beq : ∀ {xs ys : List Generic.ConstructorDecl},
    (xs == ys) = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [BEq.beq, List.beq, Bool.and_eq_true] at h
    rw [ctorDecl_eq_of_beq h.1, ctorDeclList_eq_of_beq h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [BEq.beq, List.beq] at h

private theorem enumDecl_eq_of_beq {a b : Generic.EnumDecl} (h : (a == b) = true) : a = b := by
  cases a with | mk n1 tp1 c1 =>
  cases b with | mk n2 tp2 c2 =>
  have h' : (n1 == n2 && (tp1 == tp2 && c1 == c2)) = true := h
  simp only [Bool.and_eq_true, beq_iff_eq] at h'
  obtain ⟨rfl, rfl, hc⟩ := h'
  rw [ctorDeclList_eq_of_beq hc]

private theorem function_eq_of_beq {a b : Generic.Function F} (h : (a == b) = true) : a = b := by
  cases a with | mk n1 tp1 p1 r1 b1 i1 =>
  cases b with | mk n2 tp2 p2 r2 b2 i2 =>
  have h' : (n1 == n2 && (tp1 == tp2 && (p1 == p2 && (r1 == r2 && (b1 == b2 && i1 == i2))))) = true := h
  simp only [Bool.and_eq_true, beq_iff_eq] at h'
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h'
  rfl

private theorem opt_eq_of_beq {α : Type} [BEq α] (hα : ∀ {a b : α}, (a == b) = true → a = b)
    {x y : Option α} (h : (x == y) = true) : x = y := by
  cases x with
  | none => cases y with | none => rfl | some _ => cases h
  | some a => cases y with | none => cases h | some b => exact congrArg some (hα h)

/-- **Whole-program sub-world embedding**: if `s₂` extends `s₁`'s nominals and functions (except
`excluded`), shares `s₁`'s static tables without shadowing any map name, and every non-excluded
function body of `s₁` passes `bodySubOk`, then `s₁.world` embeds into `s₂.world` on
`NotExcluded excluded`. -/
theorem subWorld_of_checks {s₁ s₂ : Source F} {excluded : String} {fuel : Nat}
    (ht : s₁.tables = s₂.tables)
    (hNominals : s₁.program.nominals.all (fun e => s₂.program.findEnum? e.name == some e) = true)
    (hFuncs : (s₁.program.functions.filter (·.name != excluded)).all
      (fun f => s₂.program.findFunction? f.name == some f) = true)
    (hMaps : s₁.tables.maps.all
      (fun m => m.name.toList.head? != some '$' && (s₂.program.findFunction? m.name).isNone) = true)
    (hBodies : (s₁.program.functions.filter (·.name != excluded)).all
      (fun f => bodySubOk s₁.world s₂.world excluded fuel f.body) = true) :
    SubWorld s₁.world s₂.world (NotExcluded excluded) := by
  have hEnumMono : ∀ n d, s₁.program.enum? n = some d → s₂.program.enum? n = some d := by
    intro n d h1
    simp only [Generic.Program.enum?] at h1 ⊢
    cases hsym : Instance.ofSymbol n with
    | error _ => simp [hsym, bind, Except.bind, Except.toOption] at h1
    | ok key =>
      simp only [hsym, bind, Except.bind, resolveEnum] at h1 ⊢
      cases hfe : s₁.program.findEnum? key.name with
      | none => simp [hfe, Except.toOption] at h1
      | some decl =>
        have hmem := List.mem_of_find?_eq_some hfe
        have hname : decl.name = key.name := by
          have := List.find?_some hfe
          simpa using this
        have hfe2 : s₂.program.findEnum? key.name = some decl := by
          rw [← hname]
          exact opt_eq_of_beq enumDecl_eq_of_beq (List.all_eq_true.mp hNominals decl hmem)
        simpa [hfe, hfe2] using h1
  have hTyped : ∀ T c, s₁.world.typed T c = true → s₂.world.typed T c = true := by
    intro T c h
    show hasType s₂.program.enum? T c = true
    have h' : hasType s₁.program.enum? T c = true := h
    simp only [hasType, Bool.and_eq_true, decide_eq_true_eq] at h' ⊢
    exact ⟨h'.1, wellFormed_mono hEnumMono c h'.2⟩
  have hFuncMono : ∀ name sf, NotExcluded excluded name →
      s₁.program.sourceFunction? name = some sf →
      s₂.program.sourceFunction? name = some sf ∧
        ∃ f ∈ s₁.program.functions, f.name ≠ excluded ∧ f.body = sf.body := by
    intro name sf hne h1
    simp only [Generic.Program.sourceFunction?, bind, Option.bind] at h1 ⊢
    cases hsym : (Instance.ofSymbol name).toOption with
    | none => simp [hsym] at h1
    | some key =>
      simp only [NotExcluded, hsym] at hne
      simp only [hsym] at h1 ⊢
      cases hff : s₁.program.findFunction? key.name with
      | none => simp [hff] at h1
      | some f =>
        have hmem : f ∈ s₁.program.functions := List.mem_of_find?_eq_some hff
        have hfName : f.name = key.name := by
          have := List.find?_some hff
          simpa using this
        have hfNe : f.name ≠ excluded := by rw [hfName]; exact hne
        have hfilt : f ∈ s₁.program.functions.filter (·.name != excluded) :=
          List.mem_filter.mpr ⟨hmem, by simpa using hfNe⟩
        have hff2 : s₂.program.findFunction? key.name = some f := by
          rw [← hfName]
          exact opt_eq_of_beq function_eq_of_beq (List.all_eq_true.mp hFuncs f hfilt)
        simp only [hff, hff2] at h1 ⊢
        cases hargs : (arguments f.typeParams key.types).toOption with
        | none => simp [hargs] at h1
        | some types =>
          simp only [hargs] at h1 ⊢
          have hsf : sf = SourceFunction.mk types
              (List.map (fun x => (x.1, (Generic.Ty.subst types x.2).toCore)) f.params) f.body := by
            simp only [pure, Option.some.injEq] at h1
            exact h1.symm
          exact ⟨h1, f, hmem, hfNe, by rw [hsf]⟩
  refine ⟨?_, hTyped, ?_⟩
  · intro name hne args triple hprep
    simp only [Source.world, sourceWorld] at hprep ⊢
    cases h1 : s₁.program.sourceFunction? name with
    | some sf =>
      obtain ⟨h2, -⟩ := hFuncMono name sf hne h1
      simp only [h1, h2] at hprep ⊢
      unfold SourceFunction.prepare at hprep ⊢
      split at hprep
      · rename_i hok
        have hwf2 : (args.map (wellFormed s₂.program.enum?)).all id = true := by
          rw [List.all_eq_true]
          intro b hb
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
          exact wellFormed_mono hEnumMono a
            (List.all_eq_true.mp hok.2 _ (List.mem_map.mpr ⟨a, ha, rfl⟩))
        simp [hok.1, hwf2] at hprep ⊢
        exact hprep
      · cases hprep
    | none =>
      simp only [h1] at hprep
      cases hl : lookupMap s₁.tables name args with
      | error _ => simp [hl, bind, Except.bind] at hprep
      | ok c =>
        have hfm : ∃ m ∈ s₁.tables.maps, m.name = name := by
          unfold lookupMap at hl
          cases hm : s₁.tables.findMap? name with
          | none => simp [hm, throw, throwThe, MonadExceptOf.throw] at hl
          | some m =>
            exact ⟨m, List.mem_of_find?_eq_some hm, by simpa using List.find?_some hm⟩
        obtain ⟨m, hmMem, rfl⟩ := hfm
        have hmChk := List.all_eq_true.mp hMaps m hmMem
        simp only [Bool.and_eq_true, bne_iff_ne, Option.isNone_iff_eq_none] at hmChk
        have hsym : Instance.ofSymbol m.name = .ok ⟨m.name, []⟩ :=
          Instance.ofSymbol_symbol ⟨m.name, []⟩ (fun _ => hmChk.1)
        have h2 : s₂.program.sourceFunction? m.name = none := by
          simp [Generic.Program.sourceFunction?, hsym, Except.toOption, hmChk.2]
        rw [h2, ← ht]
        simpa [hl] using hprep
  · intro name hne args types locals expr hprep
    cases h1 : s₁.program.sourceFunction? name with
    | some sf =>
      obtain ⟨rfl, -, rfl⟩ := Source.world_prepare_of_sourceFunction h1 hprep
      obtain ⟨-, f, hmem, hfNe, hbodyEq⟩ := hFuncMono name sf hne h1
      have hfilt : f ∈ s₁.program.functions.filter (·.name != excluded) :=
        List.mem_filter.mpr ⟨hmem, by simpa using hfNe⟩
      have hbok := List.all_eq_true.mp hBodies f hfilt
      rw [← hbodyEq]
      exact bodySubOk_sound (source_constDepth s₁) (source_constDepth s₂) fuel _ _ hbok
    | none =>
      simp only [Source.world, sourceWorld, h1] at hprep
      cases hl : lookupMap s₁.tables name args with
      | error _ => simp [hl, bind, Except.bind] at hprep
      | ok c =>
        simp [hl, bind, Except.bind, pure, Except.pure] at hprep
        obtain ⟨rfl, rfl, rfl⟩ := hprep
        exact subClosed_constantExpr c

end SubWorld

/-! ## Embedding `MultiStarkSource.Recursion.W → MultiStarkSource.Aggregate.W` -/

/-- Any callee symbol in `MultiStarkSource.Recursion` other than the entry
`"MultiStark::verify_multi_stark_proof"`. -/
def IsRecCallee (name : String) : Prop :=
  NotExcluded "MultiStark::verify_multi_stark_proof" name

private theorem rec_nominals_ok :
    MultiStarkSource.Recursion.source.program.nominals.all
      (fun e => MultiStarkSource.Aggregate.source.program.findEnum? e.name == some e) = true := by
  decide +kernel

private theorem rec_funcs_ok :
    (MultiStarkSource.Recursion.source.program.functions.filter
      (·.name != "MultiStark::verify_multi_stark_proof")).all
      (fun f => MultiStarkSource.Aggregate.source.program.findFunction? f.name == some f) = true := by
  decide +kernel

private theorem rec_maps_ok :
    MultiStarkSource.Recursion.source.tables.maps.all
      (fun m => m.name.toList.head? != some '$' &&
        (MultiStarkSource.Aggregate.source.program.findFunction? m.name).isNone) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem rec_bodies_ok :
    (MultiStarkSource.Recursion.source.program.functions.filter
      (·.name != "MultiStark::verify_multi_stark_proof")).all
      (fun f => bodySubOk MultiStarkSource.Recursion.source.world
        MultiStarkSource.Aggregate.source.world
        "MultiStark::verify_multi_stark_proof" 2 f.body) = true := by
  decide +kernel

/-- **The recursive verifier's world embeds into the aggregator's world** on all callees of
`MultiStark::verify_multi_stark_proof`, preserving every call trace unchanged. -/
theorem rec_to_aggr_subWorld :
    SubWorld MultiStarkSource.Recursion.W MultiStarkSource.Aggregate.W IsRecCallee :=
  subWorld_of_checks (excluded := "MultiStark::verify_multi_stark_proof") (fuel := 2)
    MultiStarkSource.recursion_tables_eq rec_nominals_ok rec_funcs_ok rec_maps_ok rec_bodies_ok

private theorem isRecCallee_plain {name : String}
    (hne : name ≠ "MultiStark::verify_multi_stark_proof")
    (hh : name.toByteArray.data.toList.head? ≠ some 36) :
    IsRecCallee name := by
  unfold IsRecCallee
  have h := notExcluded_instanceName (excluded := "MultiStark::verify_multi_stark_proof")
    (types := []) (typeArgs := none) hne (head_ne_of_bytes hh)
  simpa [instanceName, Instance.symbol] using h

/-- Transfer an observed derivation in `MultiStarkSource.Recursion.W` to
`MultiStarkSource.Aggregate.W` with identical call trace `cs`. -/
theorem rec_to_aggr_obs {name : String} {args : List (SourceValue F)}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (ob : ObsFn MultiStarkSource.Recursion.W name args h r h' cs)
    (hc : IsRecCallee name) :
    ObsFn MultiStarkSource.Aggregate.W name args h r h' cs :=
  ObsFn.transferSub rec_to_aggr_subWorld ob hc

/-! ## Retained-function field-argument bound -/

private theorem fieldArgsAt_eq_ss (name : String) (j : Nat) (cs : List (Call F)) :
    Refine.fieldArgsAt name j cs = SourceSemantics.fieldArgsAt name j cs := by
  unfold Refine.fieldArgsAt SourceSemantics.fieldArgsAt
  congr 1; funext c
  split_ifs
  · cases c.args[j]? with
    | none => rfl
    | some v => cases v <;> rfl
  · rfl

/-- The recursive verifier's retained-function field-argument bound implies the shared
`Refine.FieldArgsBounded` bound used by all `IxCCAiur.Compression.Refine.*` lemmas. -/
theorem fieldArgsBounded_of_retainedRec {cs : List (Call F)} {N : Nat}
    (h : FieldArgsBoundedOn (· ∈ Ix.Cert.ProgramBridge.retainedNamesRec) cs N) :
    Refine.FieldArgsBounded cs N := by
  intro name hn j
  have hrec : name ∈ Ix.Cert.ProgramBridge.retainedNamesRec := by
    have := (List.mem_filter.mp hn).2
    simpa using this
  rw [fieldArgsAt_eq_ss]
  exact h name hrec j

/-! ## Bounded `StarkIO::read_byte_stream` for arbitrary field length `len : F` -/

private def inv8 : F := -((2 ^ 61 - 2 ^ 29 : Nat) : F)

private theorem eight_mul_inv8 : (8 : F) * inv8 = 1 := by decide

private theorem read_byte_stream_len_is_field {ch idx len r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (ob : ObsFn MultiStarkSource.Aggregate.W "StarkIO::read_byte_stream" [ch, idx, len] h r h' cs) :
    ∃ x : F, len = .field x := by
  have hprep : ∃ triple, MultiStarkSource.Aggregate.W.prepare "StarkIO::read_byte_stream"
      [ch, idx, len] = .ok triple := by
    cases ob with
    | intro p _ => exact ⟨_, p⟩
    | returned p _ => exact ⟨_, p⟩
  obtain ⟨triple, hp⟩ := hprep
  have hlu := MultiStarkSource.Aggregate.StarkIO.read_byte_stream.lookup
  simp only [MultiStarkSource.Aggregate.W, Source.world, sourceWorld,
    MultiStarkSource.Aggregate.source, hlu] at hp
  unfold SourceFunction.prepare at hp
  split at hp
  · rename_i hty
    have hmap := hty.1
    have hlenTy : len.type = .field := by
      simp [MultiStarkSource.Aggregate.StarkIO.read_byte_stream, Generic.Ty.toCore] at hmap
      exact hmap.2.2.symm
    cases len with
    | field x => exact ⟨x, rfl⟩
    | tuple _ => simp only [Value.type] at hlenTy; cases hlenTy
    | ptr _ _ => simp only [Value.type] at hlenTy; cases hlenTy
    | construct _ _ _ => simp only [Value.type] at hlenTy; cases hlenTy
  · cases hp

private theorem mem_fieldArgsAt_of_mem {name : String} {j : Nat} {cs : List (Call F)}
    {c : Call F} {x : F} (hc : c ∈ cs) (hname : c.name = name) (harg : c.args[j]? = some (.field x)) :
    x ∈ Refine.fieldArgsAt name j cs := by
  simp only [Refine.fieldArgsAt, List.mem_filterMap]
  exact ⟨c, hc, by simp [hname, harg]⟩

private theorem mem_fieldArgsAt_mono {name : String} {j : Nat} {cs₁ cs₂ : List (Call F)}
    (hsub : cs₁ ⊆ cs₂) {x : F} (hx : x ∈ Refine.fieldArgsAt name j cs₁) :
    x ∈ Refine.fieldArgsAt name j cs₂ := by
  simp only [Refine.fieldArgsAt, List.mem_filterMap] at hx ⊢
  obtain ⟨c, hc, h⟩ := hx
  exact ⟨c, hsub hc, h⟩

private theorem read_byte_stream_obs_aux : ∀ (n : Nat) {ch idx r : SourceValue F} {x : F}
    {h h' : Heap F} {cs : List (Call F)},
    cs.length ≤ n →
    ObsFn MultiStarkSource.Aggregate.W "StarkIO::read_byte_stream" [ch, idx, .field x] h r h' cs →
    Heap.Extends h h' ∧ ∃ (k : Nat) (l : List UInt8),
      l.length ≤ 8 * k + 7 ∧ Stream h' l r ∧
      (∀ j, j < k → (x - 8 * ((j + 1 : Nat) : F)) ∈ Refine.fieldArgsAt "StarkIO::read_byte_stream" 2 cs) ∧
      (∀ j, j < k → (x - 8 * ((j : Nat) : F)) ≠ 0) := by
  intro n
  induction n with
  | zero =>
    intro ch idx r x h h' cs hlen ob
    have hcs0 : cs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    have body := ob.function_inv MultiStarkSource.Aggregate.StarkIO.read_byte_stream.lookup
      (by simp [MultiStarkSource.Aggregate.StarkIO.read_byte_stream, ControlLower.hasControl])
    simp only [MultiStarkSource.Aggregate.StarkIO.read_byte_stream] at body
    obtain ⟨v0, m1, bs2, bd3, c1, c2, d4, sel5, d6, hcalls⟩ := body.matchValue_inv
    obtain ⟨l7, rfl, rfl⟩ := d4.var_inv
    simp at l7
    subst l7
    obtain ⟨rfl, hsel⟩ := select_len (b1 := _) (by exact sel5)
    rcases hsel with ⟨h0, rfl⟩ | ⟨-, hs, rfl⟩ | ⟨h0, -, rfl⟩
    · subst h0
      obtain ⟨ext, l, hll, hs'⟩ := read_byte_stream_spec 0 (by decide) (by simpa using ob.erase)
      exact ⟨ext, 0, l, by omega, hs', fun _ hj => by omega, fun _ hj => by omega⟩
    · rcases hs with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl
      · obtain ⟨ext, l, hll, hs'⟩ := read_byte_stream_spec 1 (by decide) (by simpa using ob.erase)
        exact ⟨ext, 0, l, by omega, hs', fun _ hj => by omega, fun _ hj => by omega⟩
      · obtain ⟨ext, l, hll, hs'⟩ := read_byte_stream_spec 2 (by decide) (by simpa using ob.erase)
        exact ⟨ext, 0, l, by omega, hs', fun _ hj => by omega, fun _ hj => by omega⟩
      · obtain ⟨ext, l, hll, hs'⟩ := read_byte_stream_spec 3 (by decide) (by simpa using ob.erase)
        exact ⟨ext, 0, l, by omega, hs', fun _ hj => by omega, fun _ hj => by omega⟩
      · obtain ⟨ext, l, hll, hs'⟩ := read_byte_stream_spec 4 (by decide) (by simpa using ob.erase)
        exact ⟨ext, 0, l, by omega, hs', fun _ hj => by omega, fun _ hj => by omega⟩
      · obtain ⟨ext, l, hll, hs'⟩ := read_byte_stream_spec 5 (by decide) (by simpa using ob.erase)
        exact ⟨ext, 0, l, by omega, hs', fun _ hj => by omega, fun _ hj => by omega⟩
      · obtain ⟨ext, l, hll, hs'⟩ := read_byte_stream_spec 6 (by decide) (by simpa using ob.erase)
        exact ⟨ext, 0, l, by omega, hs', fun _ hj => by omega, fun _ hj => by omega⟩
      · obtain ⟨ext, l, hll, hs'⟩ := read_byte_stream_spec 7 (by decide) (by simpa using ob.erase)
        exact ⟨ext, 0, l, by omega, hs', fun _ hj => by omega, fun _ hj => by omega⟩
    · -- Arm 3 makes calls, contradicting `cs = []`
      obtain ⟨_, _, _, _, _, d11, mt12, d13, hc13⟩ := d6.letValue_inv
      obtain ⟨_, _, _, _, _, dx0, _, _, hcx0⟩ := d13.letValue_inv
      obtain ⟨_, _, _, _, _, _, hcal0⟩ := dx0.call_inv
      rw [hc13, hcx0, hcal0] at hcalls
      simp [hcs0] at hcalls
  | succ n ih =>
    intro ch idx r x h h' cs hlen ob
    have body := ob.function_inv MultiStarkSource.Aggregate.StarkIO.read_byte_stream.lookup
      (by simp [MultiStarkSource.Aggregate.StarkIO.read_byte_stream, ControlLower.hasControl])
    simp only [MultiStarkSource.Aggregate.StarkIO.read_byte_stream] at body
    obtain ⟨v0, m1, bs2, bd3, c1, c2, d4, sel5, d6, hcalls⟩ := body.matchValue_inv
    obtain ⟨l7, rfl, rfl⟩ := d4.var_inv
    simp at l7
    subst l7
    obtain ⟨rfl, hsel⟩ := select_len (b1 := _) (by exact sel5)
    rcases hsel with ⟨h0, rfl⟩ | ⟨-, hs, rfl⟩ | ⟨h0, -, rfl⟩
    · subst h0
      obtain ⟨ext, l, hll, hs'⟩ := read_byte_stream_spec 0 (by decide) (by simpa using ob.erase)
      exact ⟨ext, 0, l, by omega, hs', fun _ hj => by omega, fun _ hj => by omega⟩
    · rcases hs with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl
      · obtain ⟨ext, l, hll, hs'⟩ := read_byte_stream_spec 1 (by decide) (by simpa using ob.erase)
        exact ⟨ext, 0, l, by omega, hs', fun _ hj => by omega, fun _ hj => by omega⟩
      · obtain ⟨ext, l, hll, hs'⟩ := read_byte_stream_spec 2 (by decide) (by simpa using ob.erase)
        exact ⟨ext, 0, l, by omega, hs', fun _ hj => by omega, fun _ hj => by omega⟩
      · obtain ⟨ext, l, hll, hs'⟩ := read_byte_stream_spec 3 (by decide) (by simpa using ob.erase)
        exact ⟨ext, 0, l, by omega, hs', fun _ hj => by omega, fun _ hj => by omega⟩
      · obtain ⟨ext, l, hll, hs'⟩ := read_byte_stream_spec 4 (by decide) (by simpa using ob.erase)
        exact ⟨ext, 0, l, by omega, hs', fun _ hj => by omega, fun _ hj => by omega⟩
      · obtain ⟨ext, l, hll, hs'⟩ := read_byte_stream_spec 5 (by decide) (by simpa using ob.erase)
        exact ⟨ext, 0, l, by omega, hs', fun _ hj => by omega, fun _ hj => by omega⟩
      · obtain ⟨ext, l, hll, hs'⟩ := read_byte_stream_spec 6 (by decide) (by simpa using ob.erase)
        exact ⟨ext, 0, l, by omega, hs', fun _ hj => by omega, fun _ hj => by omega⟩
      · obtain ⟨ext, l, hll, hs'⟩ := read_byte_stream_spec 7 (by decide) (by simpa using ob.erase)
        exact ⟨ext, 0, l, by omega, hs', fun _ hj => by omega, fun _ hj => by omega⟩
    · -- Arm 3: 8 hinted bytes checked by 4 `UInt8::from_fields` calls, then recursive call at `x - 8`
      obtain ⟨v8, m9, bs10, ch1, ch2, d11, mt12, d13, hc13⟩ := d6.letValue_inv
      obtain ⟨inp, c, dk, -, rfl⟩ := d11.hint_inv
      obtain ⟨vs14, args15, rfl⟩ := dk.tuple_inv
      obtain ⟨_, _, _, _, _, rfl, d16, args17, rfl⟩ := args15.cons_inv
      obtain ⟨-, rfl, rfl⟩ := d16.var_inv
      obtain ⟨_, _, _, _, _, rfl, d18, args19, rfl⟩ := args17.cons_inv
      obtain ⟨-, rfl, rfl⟩ := d18.var_inv
      obtain ⟨rfl, rfl, rfl⟩ := args19.nil_inv
      obtain ⟨ys20, -, hl21, ml22⟩ := matchPattern_array_inv mt12
      rcases ys20 with _ | ⟨y0, _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | ⟨y4, _ | ⟨y5, _ | ⟨y6, _ |
        ⟨y7, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hl21
      simp [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure] at ml22
      subst ml22
      -- 4 pairs of `UInt8::from_fields`
      obtain ⟨p0, n0, bs0, ca0, cb0, dx0, mt0, d0, hc0⟩ := d13.letValue_inv
      obtain ⟨vsa0, ma0, ca0a, ca0b, argsa0, callee0, hca0⟩ := dx0.call_inv
      obtain ⟨_, _, _, _, _, rfl, da0, argsb0, rfl⟩ := argsa0.cons_inv
      obtain ⟨la0, rfl, rfl⟩ := da0.var_inv; simp at la0; subst la0
      obtain ⟨_, _, _, _, _, rfl, db0, argsc0, rfl⟩ := argsb0.cons_inv
      obtain ⟨lb0, rfl, rfl⟩ := db0.var_inv; simp at lb0; subst lb0
      obtain ⟨rfl, rfl, rfl⟩ := argsc0.nil_inv
      rw [instanceName_plain_some] at callee0
      obtain ⟨c0, c1, rfl, rfl, rfl, rfl⟩ := u8_fromFields callee0.erase
      obtain ⟨zs0, hp0, hl0, ml0⟩ := matchPattern_tuple_inv mt0
      rcases zs0 with _ | ⟨z0, _ | ⟨z1, _ | ⟨_, _⟩⟩⟩ <;> simp at hl0
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hp0
      rcases hp0 with ⟨rfl, rfl⟩
      simp [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure] at ml0
      subst ml0
      obtain ⟨p1, n1, bs1, ca1, cb1, dx1, mt1, d1, hc1⟩ := d0.letValue_inv
      obtain ⟨vsa1, ma1, ca1a, ca1b, argsa1, callee1, hca1⟩ := dx1.call_inv
      obtain ⟨_, _, _, _, _, rfl, da1, argsb1, rfl⟩ := argsa1.cons_inv
      obtain ⟨la1, rfl, rfl⟩ := da1.var_inv; simp at la1; subst la1
      obtain ⟨_, _, _, _, _, rfl, db1, argsc1, rfl⟩ := argsb1.cons_inv
      obtain ⟨lb1, rfl, rfl⟩ := db1.var_inv; simp at lb1; subst lb1
      obtain ⟨rfl, rfl, rfl⟩ := argsc1.nil_inv
      rw [instanceName_plain_some] at callee1
      obtain ⟨c2, c3, rfl, rfl, rfl, rfl⟩ := u8_fromFields callee1.erase
      obtain ⟨zs1, hp1, hl1, ml1⟩ := matchPattern_tuple_inv mt1
      rcases zs1 with _ | ⟨z2, _ | ⟨z3, _ | ⟨_, _⟩⟩⟩ <;> simp at hl1
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hp1
      rcases hp1 with ⟨rfl, rfl⟩
      simp [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure] at ml1
      subst ml1
      obtain ⟨p2, n2, bs2', ca2, cb2, dx2, mt2, d2, hc2⟩ := d1.letValue_inv
      obtain ⟨vsa2, ma2, ca2a, ca2b, argsa2, callee2, hca2⟩ := dx2.call_inv
      obtain ⟨_, _, _, _, _, rfl, da2, argsb2, rfl⟩ := argsa2.cons_inv
      obtain ⟨la2, rfl, rfl⟩ := da2.var_inv; simp at la2; subst la2
      obtain ⟨_, _, _, _, _, rfl, db2, argsc2, rfl⟩ := argsb2.cons_inv
      obtain ⟨lb2, rfl, rfl⟩ := db2.var_inv; simp at lb2; subst lb2
      obtain ⟨rfl, rfl, rfl⟩ := argsc2.nil_inv
      rw [instanceName_plain_some] at callee2
      obtain ⟨c4, c5, rfl, rfl, rfl, rfl⟩ := u8_fromFields callee2.erase
      obtain ⟨zs2, hp2, hl2, ml2⟩ := matchPattern_tuple_inv mt2
      rcases zs2 with _ | ⟨z4, _ | ⟨z5, _ | ⟨_, _⟩⟩⟩ <;> simp at hl2
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hp2
      rcases hp2 with ⟨rfl, rfl⟩
      simp [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure] at ml2
      subst ml2
      obtain ⟨p3, n3, bs3, ca3, cb3, dx3, mt3, d3, hc3⟩ := d2.letValue_inv
      obtain ⟨vsa3, ma3, ca3a, ca3b, argsa3, callee3, hca3⟩ := dx3.call_inv
      obtain ⟨_, _, _, _, _, rfl, da3, argsb3, rfl⟩ := argsa3.cons_inv
      obtain ⟨la3, rfl, rfl⟩ := da3.var_inv; simp at la3; subst la3
      obtain ⟨_, _, _, _, _, rfl, db3, argsc3, rfl⟩ := argsb3.cons_inv
      obtain ⟨lb3, rfl, rfl⟩ := db3.var_inv; simp at lb3; subst lb3
      obtain ⟨rfl, rfl, rfl⟩ := argsc3.nil_inv
      rw [instanceName_plain_some] at callee3
      obtain ⟨c6, c7, rfl, rfl, rfl, rfl⟩ := u8_fromFields callee3.erase
      obtain ⟨zs3, hp3, hl3, ml3⟩ := matchPattern_tuple_inv mt3
      rcases zs3 with _ | ⟨z6, _ | ⟨z7, _ | ⟨_, _⟩⟩⟩ <;> simp at hl3
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hp3
      rcases hp3 with ⟨rfl, rfl⟩
      simp [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure] at ml3
      subst ml3
      -- recursive call at `x - 8`
      obtain ⟨v23, m24, bs25, cr1, cr2, d26, mt27, d28, hcr⟩ := d3.letValue_inv
      obtain ⟨vs29, m30, cra, crb, args31, callee32, hcra⟩ := d26.call_inv
      obtain ⟨_, _, _, _, _, rfl, d33, args34, rfl⟩ := args31.cons_inv
      obtain ⟨l35, rfl, rfl⟩ := d33.var_inv; simp at l35; subst l35
      obtain ⟨vIdx8, _, _, _, _, rfl, d36, args37, rfl⟩ := args34.cons_inv
      obtain ⟨x38, y39, m40, _, _, d41, d42, op43, rfl⟩ := d36.binary_inv
      obtain ⟨-, rfl, rfl⟩ := d41.var_inv
      obtain ⟨rfl, rfl, rfl⟩ := d42.literal_inv
      obtain ⟨_, _, _, _, _, rfl, d44, args45, rfl⟩ := args37.cons_inv
      obtain ⟨x46, y47, m48, _, _, d49, d50, op51, rfl⟩ := d44.binary_inv
      obtain ⟨l52, rfl, rfl⟩ := d49.var_inv; simp at l52; subst l52
      obtain ⟨rfl, rfl, rfl⟩ := d50.literal_inv
      obtain ⟨rfl, rfl, rfl⟩ := args45.nil_inv
      rw [sub_field] at op51
      cases op51
      rw [instanceName_plain_some] at callee32
      have hrecCallMem :
          (⟨"StarkIO::read_byte_stream", [ch, vIdx8, .field (x - 8)], m30⟩ : Call F) ∈ cs := by
        rw [hcalls, hc13, hc0, hc1, hc2, hc3, hcr, hcra]
        simp [instanceName_plain_some]
      have hcrbSub : crb ⊆ cs := by
        intro c hc
        rw [hcalls, hc13, hc0, hc1, hc2, hc3, hcr, hcra]
        simp [hc]
      have hcrbLen : crb.length ≤ n := by
        have hlenEq : cs.length =
            (ca0 ++ ca1 ++ ca2 ++ ca3 ++
              (⟨"StarkIO::read_byte_stream", [ch, vIdx8, .field (x - 8)], m30⟩ :: crb) ++ cr2).length := by
          rw [hcalls, hc13, hc0, hc1, hc2, hc3, hcr, hcra]
          simp [instanceName_plain_some, List.append_assoc]
        simp only [List.length_append, List.length_cons] at hlenEq
        omega
      obtain ⟨ext1, k', l', hll', rep, hmem', hne'⟩ := ih hcrbLen callee32
      -- finish the 8 stored stream cells directly on `ObsExpr`
      rw [matchPattern_bind] at mt27
      simp only [Except.ok.injEq, Option.some.injEq] at mt27
      subst mt27
      have obs_store_cons : ∀ {locals : Environment F Nat} {vname : String}
          {tailE : Generic.Expr F} {m0 m1 : Heap F} {res : SourceValue F} {cs' : List (Call F)}
          {b : UInt8},
          locals.find? (·.1 == vname) = some (vname, MultiStarkSource.Aggregate.Leaf.byteV b) →
          ObsExpr MultiStarkSource.Aggregate.W [] locals
            (.store (.construct "Lists::Node" (some [.field]) "Cons" [.var vname, tailE]))
            m0 res m1 cs' →
          ∃ tval tmid, ObsExpr MultiStarkSource.Aggregate.W [] locals tailE m0 tval tmid cs' ∧
            m1 = tmid ++ [.construct IxVM.Refinement.byteStreamEnum "Cons"
              [MultiStarkSource.Aggregate.Leaf.byteV b, tval]] ∧
            res = .ptr (.enum IxVM.Refinement.byteStreamEnum) tmid.length := by
        intro locals vname tailE m0 m1 res cs' b hloc dob
        obtain ⟨_, tmid, dc, rfl, rfl⟩ := dob.store_inv
        obtain ⟨_, args, rfl⟩ := dc.construct_inv
        obtain ⟨vh, _, _, _, _, rfl, df, a1, rfl⟩ := args.cons_inv
        obtain ⟨lh, rfl, rfl⟩ := df.var_inv
        rw [hloc] at lh; cases lh
        obtain ⟨vt, _, _, _, _, rfl, dg, a2, rfl⟩ := a1.cons_inv
        obtain ⟨rfl, rfl, rfl⟩ := a2.nil_inv
        simp only [node_instance, Value.type, List.nil_append, List.append_nil]
        exact ⟨vt, tmid, dg, rfl, rfl⟩
      obtain ⟨t0, m_0, g0, rfl, rfl⟩ := obs_store_cons (b := c0) (by simp) d28
      obtain ⟨t1, m_1, g1, rfl, rfl⟩ := obs_store_cons (b := c1) (by simp) g0
      obtain ⟨t2, m_2, g2, rfl, rfl⟩ := obs_store_cons (b := c2) (by simp) g1
      obtain ⟨t3, m_3, g3, rfl, rfl⟩ := obs_store_cons (b := c3) (by simp) g2
      obtain ⟨t4, m_4, g4, rfl, rfl⟩ := obs_store_cons (b := c4) (by simp) g3
      obtain ⟨t5, m_5, g5, rfl, rfl⟩ := obs_store_cons (b := c5) (by simp) g4
      obtain ⟨t6, m_6, g6, rfl, rfl⟩ := obs_store_cons (b := c6) (by simp) g5
      obtain ⟨t7, m_7, g7, rfl, rfl⟩ := obs_store_cons (b := c7) (by simp) g6
      obtain ⟨qt, rfl, rfl⟩ := g7.var_inv
      simp at qt
      subst qt
      refine ⟨ext1.trans (Heap.Extends.iff_isPrefix.mpr (by simp)),
        k' + 1, c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 :: l',
        by simp only [List.length_cons]; omega,
        stream_cons_snoc (stream_cons_snoc (stream_cons_snoc (stream_cons_snoc
          (stream_cons_snoc (stream_cons_snoc (stream_cons_snoc (stream_cons_snoc rep))))))),
        fun j hj => ?_, fun j hj => ?_⟩
      · cases j with
        | zero =>
          have h1 : x - 8 * ((0 + 1 : Nat) : F) = x - 8 := by ring
          rw [h1]
          exact mem_fieldArgsAt_of_mem hrecCallMem rfl rfl
        | succ j' =>
          have h1 : x - 8 * ((j' + 1 + 1 : Nat) : F) = (x - 8) - 8 * ((j' + 1 : Nat) : F) := by
            push_cast; ring
          rw [h1]
          exact mem_fieldArgsAt_mono hcrbSub (hmem' j' (by omega))
      · cases j with
        | zero => simpa using h0
        | succ j' =>
          have h1 : x - 8 * ((j' + 1 : Nat) : F) = (x - 8) - 8 * ((j' : Nat) : F) := by
            push_cast; ring
          rw [h1]
          exact hne' j' (by omega)

/-- **`StarkIO::read_byte_stream` builds a valid byte stream of length at most `8 * callBound + 7`**
for ANY field length `len` under `Refine.FieldArgsBounded cs callBound`. -/
theorem read_byte_stream_bounded {ch idx len r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (ob : ObsFn MultiStarkSource.Aggregate.W "StarkIO::read_byte_stream" [ch, idx, len] h r h' cs)
    (hb : Refine.FieldArgsBounded cs Refine.callBound) :
    Heap.Extends h h' ∧ ∃ l : List UInt8, l.length ≤ 8 * Refine.callBound + 7 ∧ Stream h' l r := by
  obtain ⟨x, rfl⟩ := read_byte_stream_len_is_field ob
  obtain ⟨ext, k, l, hll, hst, hmem, hne⟩ := read_byte_stream_obs_aux cs.length le_rfl ob
  have hkp : k < Refine.p := by
    by_contra hge
    have hle : Refine.p ≤ k := Nat.le_of_not_lt hge
    let j : Nat := (x * inv8).val
    have hjlt : j < k := lt_of_lt_of_le (ZMod.val_lt _) hle
    have hzero : x - 8 * ((j : Nat) : F) = 0 := by
      have hjcast : ((j : Nat) : F) = x * inv8 := ZMod.natCast_zmod_val _
      rw [hjcast]
      calc x - 8 * (x * inv8) = x - ((8 : F) * inv8) * x := by ring
        _ = x - 1 * x := by rw [eight_mul_inv8]
        _ = 0 := by ring
    exact hne j hjlt hzero
  let f : Fin k → F := fun j => x - 8 * ((j.val + 1 : Nat) : F)
  have hfInj : Function.Injective f := by
    intro j₁ j₂ heq
    have hsub : (8 : F) * ((j₁.val : Nat) : F) = (8 : F) * ((j₂.val : Nat) : F) := by
      have h1 : x - 8 * ((j₁.val + 1 : Nat) : F) = x - 8 * ((j₂.val + 1 : Nat) : F) := heq
      push_cast at h1
      linear_combination -h1
    have hcast : ((j₁.val : Nat) : F) = ((j₂.val : Nat) : F) := by
      have hmul := congrArg (· * inv8) hsub
      calc ((j₁.val : Nat) : F) = ((8 : F) * inv8) * ((j₁.val : Nat) : F) := by
            rw [eight_mul_inv8, one_mul]
        _ = (8 : F) * ((j₁.val : Nat) : F) * inv8 := by ring
        _ = (8 : F) * ((j₂.val : Nat) : F) * inv8 := hmul
        _ = ((8 : F) * inv8) * ((j₂.val : Nat) : F) := by ring
        _ = ((j₂.val : Nat) : F) := by rw [eight_mul_inv8, one_mul]
    exact Fin.ext (Refine.natCast_inj (lt_trans j₁.isLt hkp) (lt_trans j₂.isLt hkp) hcast)
  let xs : List F := (List.finRange k).map f
  have hnodup : xs.Nodup := (List.nodup_finRange k).map hfInj
  have hsub : ∀ y ∈ xs, y ∈ (Refine.fieldArgsAt "StarkIO::read_byte_stream" 2 cs).dedup := by
    intro y hy
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hy
    rw [List.mem_dedup]
    exact hmem j.val j.isLt
  have hkLe : k ≤ Refine.callBound := by
    have h1 : xs.length ≤ (Refine.fieldArgsAt "StarkIO::read_byte_stream" 2 cs).dedup.length :=
      (hnodup.subperm hsub).length_le
    have h2 : (Refine.fieldArgsAt "StarkIO::read_byte_stream" 2 cs).dedup.length ≤ Refine.callBound :=
      hb.at (by decide +kernel) 2
    simpa [xs] using le_trans h1 h2
  exact ⟨ext, l, by omega, hst⟩

/-! ## Entry inversion for `MultiStark::verify_multi_stark_proof` -/

private theorem verify_multi_stark_proof_lookup :
    MultiStarkSource.Recursion.program.sourceFunction? "MultiStark::verify_multi_stark_proof" =
      some ⟨[],
        MultiStarkSource.Recursion.Entry.verify_multi_stark_proof.params.map
          (fun p => (p.1, (p.2.subst []).toCore)),
        MultiStarkSource.Recursion.Entry.verify_multi_stark_proof.body⟩ := by
  have hfind : MultiStarkSource.Recursion.program.findFunction? "MultiStark::verify_multi_stark_proof" =
      some MultiStarkSource.Recursion.Entry.verify_multi_stark_proof :=
    opt_eq_of_beq function_eq_of_beq (by decide +kernel)
  have hhead : "MultiStark::verify_multi_stark_proof".toList.head? ≠ some '$' :=
    head_ne_of_bytes (by decide +kernel)
  have hsym : Instance.ofSymbol "MultiStark::verify_multi_stark_proof" =
      .ok ⟨"MultiStark::verify_multi_stark_proof", []⟩ :=
    Instance.ofSymbol_symbol ⟨"MultiStark::verify_multi_stark_proof", []⟩ (fun _ => hhead)
  simp [Generic.Program.sourceFunction?, hsym, Except.toOption, hfind,
    MultiStarkSource.Recursion.Entry.verify_multi_stark_proof, arguments,
    bind, Option.bind, Except.bind, pure, Except.pure]

private theorem verify_multi_stark_proof_noControl :
    ControlLower.hasControl
      MultiStarkSource.Recursion.Entry.verify_multi_stark_proof.body = false := by
  decide +kernel

private theorem hint_pair_fields {w : Source F} {c : Constant F}
    (ht : w.world.typed (.tuple [.field, .field]) c = true) :
    ∃ a b : F, (c.toValue : SourceValue F) = .tuple [.field a, .field b] := by
  have hty : c.type = .tuple [.field, .field] := by
    have h' : hasType w.program.enum? (.tuple [.field, .field]) c = true := ht
    simp only [hasType, Bool.and_eq_true, decide_eq_true_eq] at h'
    exact h'.1
  cases c with
  | field _ => simp [Value.type] at hty
  | ptr _ a => exact Empty.elim a
  | construct _ _ _ => simp [Value.type] at hty
  | tuple xs =>
    rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨_, _⟩⟩⟩ <;> simp [Value.type] at hty
    cases x with
    | field a =>
      cases y with
      | field b => exact ⟨a, b, by simp [Constant.toValue, Value.mapAddress]⟩
      | ptr _ e => exact Empty.elim e
      | tuple _ => simp [Value.type] at hty
      | construct _ _ _ => simp [Value.type] at hty
    | ptr _ e => exact Empty.elim e
    | tuple _ => simp [Value.type] at hty
    | construct _ _ _ => simp [Value.type] at hty

set_option maxHeartbeats 800000 in
/-- **Inversion of `MultiStark::verify_multi_stark_proof`**: unpacks the straight-line entry body
and transfers every sub-call into `MultiStarkSource.Aggregate.W` while preserving all sub-traces
inside `cs`. -/
theorem verify_multi_stark_proof_obs {sdV cdV r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (ob : ObsFn MultiStarkSource.Recursion.W "MultiStark::verify_multi_stark_proof"
      [sdV, cdV] h r h' cs) :
    r = .tuple [] ∧
    ∃ (idx len sidx slen cidx clen : F)
      (sbytes dh1 sysV srest cbytes dh2 claimsV crest : SourceValue F)
      (m1 m2 m3 m4 m5 m6 m7 m8 : Heap F)
      (cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 : List (Call F)),
      ObsFn MultiStarkSource.Aggregate.W "StarkIO::read_byte_stream"
        [.field 1, .field sidx, .field slen] h sbytes m1 cs1 ∧
      ObsFn MultiStarkSource.Aggregate.W "Blake3::hash" [sbytes] m1 dh1 m2 cs2 ∧
      ObsFn MultiStarkSource.Aggregate.W "Blake3::pack_digest" [dh1] m2 sdV m3 cs3 ∧
      ObsFn MultiStarkSource.Aggregate.W "SystemDeserialize::read_system"
        [sbytes] m3 (.tuple [sysV, srest]) m4 cs4 ∧
      loadValue m4 srest = .ok (.construct IxVM.Refinement.byteStreamEnum "Nil" []) ∧
      ObsFn MultiStarkSource.Aggregate.W "StarkIO::read_byte_stream"
        [.field 2, .field cidx, .field clen] m4 cbytes m5 cs5 ∧
      ObsFn MultiStarkSource.Aggregate.W "Blake3::hash" [cbytes] m5 dh2 m6 cs6 ∧
      ObsFn MultiStarkSource.Aggregate.W "Blake3::pack_digest" [dh2] m6 cdV m7 cs7 ∧
      ObsFn MultiStarkSource.Aggregate.W "StarkVerifier::read_claims"
        [cbytes] m7 (.tuple [claimsV, crest]) m8 cs8 ∧
      loadValue m8 crest = .ok (.construct IxVM.Refinement.byteStreamEnum "Nil" []) ∧
      ObsFn MultiStarkSource.Aggregate.W "StarkVerifier::verify_batch_at"
        [sysV, .field idx, .field len, claimsV] m8 (.field 1) h' cs9 ∧
      cs1 ⊆ cs ∧ cs5 ⊆ cs ∧ cs8 ⊆ cs ∧ cs9 ⊆ cs := by
  have body := ob.function_inv verify_multi_stark_proof_lookup verify_multi_stark_proof_noControl
  simp only [MultiStarkSource.Recursion.Entry.verify_multi_stark_proof] at body
  -- 1. let (idx, len) = hint::<(Field, Field)>("stark.io.info", (0, 0));
  obtain ⟨v1, m0a, bs1, c1a, c1b, d1h, mt1, d2, hc1⟩ := body.letValue_inv
  obtain ⟨_, c1val, d1k, ht1, rfl⟩ := d1h.hint_inv
  obtain ⟨_, a1k, rfl⟩ := d1k.tuple_inv
  obtain ⟨_, _, _, _, _, rfl, d1k0, a1k1, rfl⟩ := a1k.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := d1k0.literal_inv
  obtain ⟨_, _, _, _, _, rfl, d1k1, a1k2, rfl⟩ := a1k1.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := d1k1.literal_inv
  obtain ⟨rfl, rfl, rfl⟩ := a1k2.nil_inv
  obtain ⟨idx, len, hc1v⟩ := hint_pair_fields (w := MultiStarkSource.Recursion.source)
    (by simpa [Generic.Ty.subst, Generic.Ty.toCore] using ht1)
  rw [hc1v] at mt1
  obtain ⟨vs1, hvs1, hlen1, ml1⟩ := matchPattern_tuple_inv mt1
  rcases vs1 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> simp at hlen1
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hvs1
  obtain ⟨rfl, rfl⟩ := hvs1
  simp [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure] at ml1
  subst ml1
  -- 2. let (sidx, slen) = hint::<(Field, Field)>("stark.io.info", (1, 0));
  obtain ⟨v2, m0b, bs2, c2a, c2b, d2h, mt2, d3, hc2⟩ := d2.letValue_inv
  obtain ⟨_, c2val, d2k, ht2, rfl⟩ := d2h.hint_inv
  obtain ⟨_, a2k, rfl⟩ := d2k.tuple_inv
  obtain ⟨_, _, _, _, _, rfl, d2k0, a2k1, rfl⟩ := a2k.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := d2k0.literal_inv
  obtain ⟨_, _, _, _, _, rfl, d2k1, a2k2, rfl⟩ := a2k1.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := d2k1.literal_inv
  obtain ⟨rfl, rfl, rfl⟩ := a2k2.nil_inv
  obtain ⟨sidx, slen, hc2v⟩ := hint_pair_fields (w := MultiStarkSource.Recursion.source)
    (by simpa [Generic.Ty.subst, Generic.Ty.toCore] using ht2)
  rw [hc2v] at mt2
  obtain ⟨vs2, hvs2, hlen2, ml2⟩ := matchPattern_tuple_inv mt2
  rcases vs2 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> simp at hlen2
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hvs2
  obtain ⟨rfl, rfl⟩ := hvs2
  simp [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure] at ml2
  subst ml2
  -- 3. let sbytes = StarkIO::read_byte_stream(1, sidx, slen);
  obtain ⟨sbytes, m1, bs3, c3a, c3b, d3c, mt3, d4, hc3⟩ := d3.letValue_inv
  obtain ⟨_, m1a, c3aa, cs1, a3c, evRbs1, hc3a⟩ := d3c.call_inv
  obtain ⟨_, _, _, _, _, rfl, d3a0, a3a1, rfl⟩ := a3c.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := d3a0.literal_inv
  obtain ⟨_, _, _, _, _, rfl, d3a1, a3a2, rfl⟩ := a3a1.cons_inv
  obtain ⟨l3a1, rfl, rfl⟩ := d3a1.var_inv; simp at l3a1; subst l3a1
  obtain ⟨_, _, _, _, _, rfl, d3a2, a3a3, rfl⟩ := a3a2.cons_inv
  obtain ⟨l3a2, rfl, rfl⟩ := d3a2.var_inv; simp at l3a2; subst l3a2
  obtain ⟨rfl, rfl, rfl⟩ := a3a3.nil_inv
  rw [instanceName_plain_some] at evRbs1
  have hmt3 := matchPattern_bind_inv mt3; subst hmt3
  -- 4. assert_eq!(Blake3::pack_digest(Blake3::hash(sbytes)), system_digest);
  obtain ⟨_, m3, bs4, c4a, c4b, d4b, mt4, d5, hc4⟩ := d4.letValue_inv
  obtain ⟨_, a4b, ap4⟩ := d4b.builtin_inv
  obtain ⟨_, _, _, _, _, rfl, d4p, a4b1, hc4a⟩ := a4b.cons_inv
  obtain ⟨_, m2, c4pa, cs3, a4p, evPack1, hc4p⟩ := d4p.call_inv
  obtain ⟨dh1, _, _, _, _, rfl, d4h, a4p1, hc4pa⟩ := a4p.cons_inv
  obtain ⟨_, m1b, c4ha, cs2, a4h, evHash1, hc4h⟩ := d4h.call_inv
  obtain ⟨_, _, _, _, _, rfl, d4ha, a4h1, rfl⟩ := a4h.cons_inv
  obtain ⟨l4ha, rfl, rfl⟩ := d4ha.var_inv; simp at l4ha; subst l4ha
  obtain ⟨rfl, rfl, rfl⟩ := a4h1.nil_inv
  obtain ⟨rfl, rfl, rfl⟩ := a4p1.nil_inv
  obtain ⟨_, _, _, _, _, rfl, d4sd, a4b2, rfl⟩ := a4b1.cons_inv
  obtain ⟨l4sd, rfl, rfl⟩ := d4sd.var_inv; simp at l4sd; subst l4sd
  obtain ⟨rfl, rfl, rfl⟩ := a4b2.nil_inv
  obtain ⟨hpd1, rfl⟩ := Builtin.assertEq_inv ap4
  subst hpd1
  rw [instanceName_plain_some] at evHash1 evPack1
  have hmt4 := matchPattern_wildcard_inv mt4; subst hmt4
  -- 5. let (sys, srest) = SystemDeserialize::read_system(sbytes);
  obtain ⟨v5, m4, bs5, c5a, c5b, d5c, mt5, d6, hc5⟩ := d5.letValue_inv
  obtain ⟨_, m3a, c5aa, cs4, a5c, evSys, hc5a⟩ := d5c.call_inv
  obtain ⟨_, _, _, _, _, rfl, d5a0, a5a1, rfl⟩ := a5c.cons_inv
  obtain ⟨l5a0, rfl, rfl⟩ := d5a0.var_inv; simp at l5a0; subst l5a0
  obtain ⟨rfl, rfl, rfl⟩ := a5a1.nil_inv
  rw [instanceName_plain_some] at evSys
  obtain ⟨vs5, hv5, hlen5, ml5⟩ := matchPattern_tuple_inv mt5
  rcases vs5 with _ | ⟨sysV, _ | ⟨srest, _ | ⟨_, _⟩⟩⟩ <;> simp at hlen5
  subst hv5
  simp [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure] at ml5
  subst ml5
  -- 6. let Lists::Node::Nil = (*(srest));
  obtain ⟨v6, m4a, bs6, c6a, c6b, d6l, mt6, d7, hc6⟩ := d6.letValue_inv
  obtain ⟨_, d6v, hldS⟩ := d6l.load_inv
  obtain ⟨l6v, rfl, rfl⟩ := d6v.var_inv; simp at l6v; subst l6v
  obtain ⟨vs6, hv6, hlen6, ml6⟩ := matchPattern_construct_inv mt6
  rcases vs6 with _ | ⟨_, _⟩ <;> simp at hlen6
  rw [constructorName_named, node_instance] at hv6
  subst hv6
  simp [matchListWith, pure, Except.pure] at ml6
  subst ml6
  -- 7. let (cidx, clen) = hint::<(Field, Field)>("stark.io.info", (2, 0));
  obtain ⟨v7, m4b, bs7, c7a, c7b, d7h, mt7, d8, hc7⟩ := d7.letValue_inv
  obtain ⟨_, c7val, d7k, ht7, rfl⟩ := d7h.hint_inv
  obtain ⟨_, a7k, rfl⟩ := d7k.tuple_inv
  obtain ⟨_, _, _, _, _, rfl, d7k0, a7k1, rfl⟩ := a7k.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := d7k0.literal_inv
  obtain ⟨_, _, _, _, _, rfl, d7k1, a7k2, rfl⟩ := a7k1.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := d7k1.literal_inv
  obtain ⟨rfl, rfl, rfl⟩ := a7k2.nil_inv
  obtain ⟨cidx, clen, hc7v⟩ := hint_pair_fields (w := MultiStarkSource.Recursion.source)
    (by simpa [Generic.Ty.subst, Generic.Ty.toCore] using ht7)
  rw [hc7v] at mt7
  obtain ⟨vs7, hvs7, hlen7, ml7⟩ := matchPattern_tuple_inv mt7
  rcases vs7 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> simp at hlen7
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hvs7
  obtain ⟨rfl, rfl⟩ := hvs7
  simp [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure] at ml7
  subst ml7
  -- 8. let cbytes = StarkIO::read_byte_stream(2, cidx, clen);
  obtain ⟨cbytes, m5, bs8, c8a, c8b, d8c, mt8, d9, hc8⟩ := d8.letValue_inv
  obtain ⟨_, m5a, c8aa, cs5, a8c, evRbs2, hc8a⟩ := d8c.call_inv
  obtain ⟨_, _, _, _, _, rfl, d8a0, a8a1, rfl⟩ := a8c.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := d8a0.literal_inv
  obtain ⟨_, _, _, _, _, rfl, d8a1, a8a2, rfl⟩ := a8a1.cons_inv
  obtain ⟨l8a1, rfl, rfl⟩ := d8a1.var_inv; simp at l8a1; subst l8a1
  obtain ⟨_, _, _, _, _, rfl, d8a2, a8a3, rfl⟩ := a8a2.cons_inv
  obtain ⟨l8a2, rfl, rfl⟩ := d8a2.var_inv; simp at l8a2; subst l8a2
  obtain ⟨rfl, rfl, rfl⟩ := a8a3.nil_inv
  rw [instanceName_plain_some] at evRbs2
  have hmt8 := matchPattern_bind_inv mt8; subst hmt8
  -- 9. assert_eq!(Blake3::pack_digest(Blake3::hash(cbytes)), claims_digest);
  obtain ⟨_, m7, bs9, c9a, c9b, d9b, mt9, d10, hc9⟩ := d9.letValue_inv
  obtain ⟨_, a9b, ap9⟩ := d9b.builtin_inv
  obtain ⟨_, _, _, _, _, rfl, d9p, a9b1, hc9a⟩ := a9b.cons_inv
  obtain ⟨_, m6, c9pa, cs7, a9p, evPack2, hc9p⟩ := d9p.call_inv
  obtain ⟨dh2, _, _, _, _, rfl, d9h, a9p1, hc9pa⟩ := a9p.cons_inv
  obtain ⟨_, m5b, c9ha, cs6, a9h, evHash2, hc9h⟩ := d9h.call_inv
  obtain ⟨_, _, _, _, _, rfl, d9ha, a9h1, rfl⟩ := a9h.cons_inv
  obtain ⟨l9ha, rfl, rfl⟩ := d9ha.var_inv; simp at l9ha; subst l9ha
  obtain ⟨rfl, rfl, rfl⟩ := a9h1.nil_inv
  obtain ⟨rfl, rfl, rfl⟩ := a9p1.nil_inv
  obtain ⟨_, _, _, _, _, rfl, d9cd, a9b2, rfl⟩ := a9b1.cons_inv
  obtain ⟨l9cd, rfl, rfl⟩ := d9cd.var_inv; simp at l9cd; subst l9cd
  obtain ⟨rfl, rfl, rfl⟩ := a9b2.nil_inv
  obtain ⟨hpd2, rfl⟩ := Builtin.assertEq_inv ap9
  subst hpd2
  rw [instanceName_plain_some] at evHash2 evPack2
  have hmt9 := matchPattern_wildcard_inv mt9; subst hmt9
  -- 10. let (claims, crest) = StarkVerifier::read_claims(cbytes);
  obtain ⟨v10, m8, bs10, c10a, c10b, d10c, mt10, d11, hc10⟩ := d10.letValue_inv
  obtain ⟨_, m7a, c10aa, cs8, a10c, evCl, hc10a⟩ := d10c.call_inv
  obtain ⟨_, _, _, _, _, rfl, d10a0, a10a1, rfl⟩ := a10c.cons_inv
  obtain ⟨l10a0, rfl, rfl⟩ := d10a0.var_inv; simp at l10a0; subst l10a0
  obtain ⟨rfl, rfl, rfl⟩ := a10a1.nil_inv
  rw [instanceName_plain_some] at evCl
  obtain ⟨vs10, hv10, hlen10, ml10⟩ := matchPattern_tuple_inv mt10
  rcases vs10 with _ | ⟨claimsV, _ | ⟨crest, _ | ⟨_, _⟩⟩⟩ <;> simp at hlen10
  subst hv10
  simp [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure] at ml10
  subst ml10
  -- 11. let Lists::Node::Nil = (*(crest));
  obtain ⟨v11, m8a, bs11, c11a, c11b, d11l, mt11, d12, hc11⟩ := d11.letValue_inv
  obtain ⟨_, d11v, hldC⟩ := d11l.load_inv
  obtain ⟨l11v, rfl, rfl⟩ := d11v.var_inv; simp at l11v; subst l11v
  obtain ⟨vs11, hv11, hlen11, ml11⟩ := matchPattern_construct_inv mt11
  rcases vs11 with _ | ⟨_, _⟩ <;> simp at hlen11
  rw [constructorName_named, node_instance] at hv11
  subst hv11
  simp [matchListWith, pure, Except.pure] at ml11
  subst ml11
  -- 12. assert_eq!(StarkVerifier::verify_batch_at(sys, idx, len, claims), 1); ()
  obtain ⟨_, m9, bs12, c12a, c12b, d12b, mt12, d13, hc12⟩ := d12.letValue_inv
  obtain ⟨_, a12b, ap12⟩ := d12b.builtin_inv
  obtain ⟨_, _, _, _, _, rfl, d12v, a12b1, hc12a⟩ := a12b.cons_inv
  obtain ⟨_, m8b, c12va, cs9, a12v, evBat, hc12v⟩ := d12v.call_inv
  obtain ⟨_, _, _, _, _, rfl, d12v0, a12v1, rfl⟩ := a12v.cons_inv
  obtain ⟨l12v0, rfl, rfl⟩ := d12v0.var_inv; simp at l12v0; subst l12v0
  obtain ⟨_, _, _, _, _, rfl, d12v1, a12v2, rfl⟩ := a12v1.cons_inv
  obtain ⟨l12v1, rfl, rfl⟩ := d12v1.var_inv; simp at l12v1; subst l12v1
  obtain ⟨_, _, _, _, _, rfl, d12v2, a12v3, rfl⟩ := a12v2.cons_inv
  obtain ⟨l12v2, rfl, rfl⟩ := d12v2.var_inv; simp at l12v2; subst l12v2
  obtain ⟨_, _, _, _, _, rfl, d12v3, a12v4, rfl⟩ := a12v3.cons_inv
  obtain ⟨l12v3, rfl, rfl⟩ := d12v3.var_inv; simp at l12v3; subst l12v3
  obtain ⟨rfl, rfl, rfl⟩ := a12v4.nil_inv
  obtain ⟨_, _, _, _, _, rfl, d12lit, a12b2, rfl⟩ := a12b1.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := d12lit.literal_inv
  obtain ⟨rfl, rfl, rfl⟩ := a12b2.nil_inv
  obtain ⟨hbat1, rfl⟩ := Builtin.assertEq_inv ap12
  subst hbat1
  rw [instanceName_plain_some] at evBat
  have hmt12 := matchPattern_wildcard_inv mt12; subst hmt12
  -- 13. final `()`
  obtain ⟨_, a13, rfl⟩ := d13.tuple_inv
  obtain ⟨rfl, rfl, rfl⟩ := a13.nil_inv
  -- Transfer every sub-call to `MultiStarkSource.Aggregate.W`!
  have tRbs1 := rec_to_aggr_obs evRbs1
    (isRecCallee_plain (name := "StarkIO::read_byte_stream") (by decide +kernel) (by decide +kernel))
  have tHash1 := rec_to_aggr_obs evHash1
    (isRecCallee_plain (name := "Blake3::hash") (by decide +kernel) (by decide +kernel))
  have tPack1 := rec_to_aggr_obs evPack1
    (isRecCallee_plain (name := "Blake3::pack_digest") (by decide +kernel) (by decide +kernel))
  have tSys := rec_to_aggr_obs evSys
    (isRecCallee_plain (name := "SystemDeserialize::read_system") (by decide +kernel) (by decide +kernel))
  have tRbs2 := rec_to_aggr_obs evRbs2
    (isRecCallee_plain (name := "StarkIO::read_byte_stream") (by decide +kernel) (by decide +kernel))
  have tHash2 := rec_to_aggr_obs evHash2
    (isRecCallee_plain (name := "Blake3::hash") (by decide +kernel) (by decide +kernel))
  have tPack2 := rec_to_aggr_obs evPack2
    (isRecCallee_plain (name := "Blake3::pack_digest") (by decide +kernel) (by decide +kernel))
  have tCl := rec_to_aggr_obs evCl
    (isRecCallee_plain (name := "StarkVerifier::read_claims") (by decide +kernel) (by decide +kernel))
  have tBat := rec_to_aggr_obs evBat
    (isRecCallee_plain (name := "StarkVerifier::verify_batch_at") (by decide +kernel) (by decide +kernel))
  refine ⟨rfl, idx, len, sidx, slen, cidx, clen, sbytes, dh1, sysV, srest, cbytes, dh2,
    claimsV, crest, _, _, _, _, _, _, _, _, cs1, cs2, cs3, cs4, cs5, cs6, cs7, cs8, cs9,
    tRbs1, tHash1, tPack1, tSys, hldS, tRbs2, tHash2, tPack2, tCl, hldC, tBat,
    ?_, ?_, ?_, ?_⟩
  · intro c hc; rw [hc1, hc2, hc3, hc3a]; simp [hc]
  · intro c hc; rw [hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc8a]; simp [hc]
  · intro c hc; rw [hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc10a]; simp [hc]
  · intro c hc; rw [hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc12a, hc12v]
    simp [hc]

/-- info: 'Refine.Outer.rec_to_aggr_obs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rec_to_aggr_obs

/-- info: 'Refine.Outer.read_byte_stream_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms read_byte_stream_bounded

/-- info: 'Refine.Outer.verify_multi_stark_proof_obs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_multi_stark_proof_obs

end Refine.Outer

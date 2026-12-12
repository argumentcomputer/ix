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

private def RecFnSharedWithAggr (f : Generic.Function F) : Prop :=
  f.name = "MultiStark::verify_multi_stark_proof" ∨
  ∃ a ∈ MultiStarkSource.Aggregate.functions, f = a

private theorem rec_mem_step {α : Type} {a : α} {l l₀ : List α}
    (h : ∀ x ∈ a :: l, x ∈ l₀) : a ∈ l₀ ∧ ∀ x ∈ l, x ∈ l₀ :=
  ⟨h a List.mem_cons_self, fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

private theorem rec_forall_mem_cons_intro {α : Type} {p : α → Prop} {a : α} {l : List α}
    (ha : p a) (hl : ∀ x ∈ l, p x) : ∀ x ∈ a :: l, p x :=
  fun _ hx => (List.mem_cons.mp hx).elim (fun h => h ▸ ha) (hl _)

private theorem rec_forall_mem_nil_intro {α : Type} {p : α → Prop} : ∀ x ∈ ([] : List α), p x :=
  fun _ hx => nomatch hx

private theorem recFnShared_of_mem {f a : Generic.Function F}
    (ha : a ∈ MultiStarkSource.Aggregate.functions) (heq : f = a) :
    RecFnSharedWithAggr f :=
  .inr ⟨a, ha, heq⟩

private theorem recFnShared_of_entry {f : Generic.Function F}
    (hn : f.name = "MultiStark::verify_multi_stark_proof") :
    RecFnSharedWithAggr f :=
  .inl hn

private inductive RecByteTrie (α : Type) where
  | node (val : Option α) (children : List (UInt8 × RecByteTrie α))

private def RecByteTrie.findChild {α : Type} (b : UInt8) :
    List (UInt8 × RecByteTrie α) → Option (RecByteTrie α)
  | [] => none
  | (k, ch) :: rest => if k == b then some ch else RecByteTrie.findChild b rest

private def RecByteTrie.lookup {α : Type} : RecByteTrie α → List UInt8 → Option α
  | .node val _, [] => val
  | .node _ children, b :: bs =>
    match RecByteTrie.findChild b children with
    | some ch => ch.lookup bs
    | none => none

private inductive RecByteTrie.Forall {α : Type} (P : List UInt8 → α → Prop) :
    List UInt8 → RecByteTrie α → Prop where
  | node {acc : List UInt8} {val : Option α} {children : List (UInt8 × RecByteTrie α)}
      (hv : ∀ v, val = some v → P acc.reverse v)
      (hc : ∀ p ∈ children, RecByteTrie.Forall P (p.1 :: acc) p.2) :
      RecByteTrie.Forall P acc (.node val children)

private theorem RecByteTrie.findChild_mem {α : Type} {b : UInt8}
    {children : List (UInt8 × RecByteTrie α)} {ch : RecByteTrie α}
    (h : RecByteTrie.findChild b children = some ch) : (b, ch) ∈ children := by
  induction children with
  | nil => simp [findChild] at h
  | cons hd tl ih =>
    rcases hd with ⟨k, c⟩
    simp only [findChild] at h
    split at h
    · rename_i heq
      simp only [Option.some.injEq] at h
      rw [beq_iff_eq.mp heq, h]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

private theorem RecByteTrie.lookup_sound {α : Type} {P : List UInt8 → α → Prop} :
    ∀ {bs acc : List UInt8} {t : RecByteTrie α} {v : α},
      t.Forall P acc → t.lookup bs = some v → P (acc.reverse ++ bs) v
  | [], acc, .node val _, v, .node hv _, hlu => by
    simp only [lookup] at hlu
    simpa using hv v hlu
  | b :: bs, acc, .node _ children, v, .node _ hc, hlu => by
    simp only [lookup] at hlu
    cases hfc : RecByteTrie.findChild b children with
    | none => simp [hfc] at hlu
    | some ch =>
      rw [hfc] at hlu
      have hrec := RecByteTrie.lookup_sound (hc (b, ch) (RecByteTrie.findChild_mem hfc)) hlu
      simpa [List.reverse_cons, List.append_assoc] using hrec

private theorem recTrie_forall_node {α : Type} {P : List UInt8 → α → Prop}
    {acc : List UInt8} {val : Option α} {children : List (UInt8 × RecByteTrie α)}
    (hv : ∀ v, val = some v → P acc.reverse v)
    (hc : ∀ p ∈ children, RecByteTrie.Forall P (p.1 :: acc) p.2) :
    RecByteTrie.Forall P acc (.node val children) :=
  .node hv hc

private theorem recTrie_val_none {α : Type} {P : α → Prop} :
    ∀ v, (none : Option α) = some v → P v :=
  fun _ h => nomatch h

private theorem recTrie_val_some {α : Type} {P : α → Prop} {v₀ : α} (h : P v₀) :
    ∀ v, some v₀ = some v → P v :=
  fun _ heq => Option.some.inj heq ▸ h

private theorem recTrie_leaf_ok {P : String → Generic.Ty × Bool → Prop}
    {bs : List UInt8} {v₀ : Generic.Ty × Bool} (name₀ : String)
    (hbytes : name₀.toByteArray.data.toList = bs) (h : P name₀ v₀) :
    ∀ name : String, name.toByteArray.data.toList = bs → P name v₀ := by
  intro name hbn
  have heq : name = name₀ := by
    apply String.toByteArray_inj.mp
    cases h1 : name.toByteArray with | mk d1 =>
    cases h2 : name₀.toByteArray with | mk d2 =>
    rw [h1] at hbn; rw [h2] at hbytes
    cases d1; cases d2
    dsimp only at hbn hbytes
    rw [hbn, ← hbytes]
  exact heq ▸ h

mutual
private def recPatOkRank0 (trie : RecByteTrie (Generic.Ty × Bool)) : Generic.Pattern F → Bool
  | .literal _ | .wildcard | .bind _ => true
  | .global name (some type) =>
    match trie.lookup name.toByteArray.data.toList with
    | some (ty', true) => ty' == type
    | _ => false
  | .global _ none => false
  | .load p | .repeat p _ => recPatOkRank0 trie p
  | .tuple ps | .array ps | .construct _ _ ps | .constructAs _ _ _ ps | .record _ ps =>
    recPatOkRank0List trie ps
  | .orElse l r _ => recPatOkRank0 trie l && recPatOkRank0 trie r

private def recPatOkRank0List (trie : RecByteTrie (Generic.Ty × Bool)) :
    List (Generic.Pattern F) → Bool
  | [] => true
  | p :: ps => recPatOkRank0 trie p && recPatOkRank0List trie ps
end

private theorem recPatOkRank0List_iff {trie : RecByteTrie (Generic.Ty × Bool)}
    {ps : List (Generic.Pattern F)} :
    recPatOkRank0List trie ps = true ↔ ∀ p ∈ ps, recPatOkRank0 trie p = true := by
  induction ps with
  | nil => simp [recPatOkRank0List]
  | cons p ps ih =>
    simp only [recPatOkRank0List, Bool.and_eq_true, ih, List.mem_cons, forall_eq_or_imp]

mutual
private def recPatOk (trie : RecByteTrie (Generic.Ty × Bool)) : Generic.Pattern F → Bool
  | .literal _ | .wildcard | .bind _ => true
  | .global name (some type) =>
    match trie.lookup name.toByteArray.data.toList with
    | some (ty', _) => ty' == type
    | none => false
  | .global _ none => false
  | .load p | .repeat p _ => recPatOk trie p
  | .tuple ps | .array ps | .construct _ _ ps | .constructAs _ _ _ ps | .record _ ps =>
    recPatOkList trie ps
  | .orElse l r _ => recPatOk trie l && recPatOk trie r

private def recPatOkList (trie : RecByteTrie (Generic.Ty × Bool)) :
    List (Generic.Pattern F) → Bool
  | [] => true
  | p :: ps => recPatOk trie p && recPatOkList trie ps
end

private theorem recPatOkList_iff {trie : RecByteTrie (Generic.Ty × Bool)}
    {ps : List (Generic.Pattern F)} :
    recPatOkList trie ps = true ↔ ∀ p ∈ ps, recPatOk trie p = true := by
  induction ps with
  | nil => simp [recPatOkList]
  | cons p ps ih =>
    simp only [recPatOkList, Bool.and_eq_true, ih, List.mem_cons, forall_eq_or_imp]

mutual
private def recExprOk (trie : RecByteTrie (Generic.Ty × Bool)) : Generic.Expr F → Bool
  | .literal _ | .var _ | .global _ none => true
  | .global name (some type) =>
    match trie.lookup name.toByteArray.data.toList with
    | some (ty', _) => ty' == type
    | none => false
  | .tuple es | .array es | .construct _ _ _ es | .constructAs _ _ _ es | .record _ es
  | .update _ es | .builtin _ es => recExprOkList trie es
  | .repeat e _ | .index e _ | .slice e _ _ | .member e _ | .project e _ | .store e | .load e
  | .hint _ e _ | .neg e | .control _ e => recExprOk trie e
  | .letValue p e b => recPatOk trie p && recExprOk trie e && recExprOk trie b
  | .binary _ l r => recExprOk trie l && recExprOk trie r
  | .call name _ es =>
    match name.toByteArray.data.toList.head? with
    | some 36 => false
    | some 77 => (name != "MultiStark::verify_multi_stark_proof") && recExprOkList trie es
    | _ => recExprOkList trie es
  | .matchValue e arms => recExprOk trie e && recExprOkArms trie arms

private def recExprOkList (trie : RecByteTrie (Generic.Ty × Bool)) :
    List (Generic.Expr F) → Bool
  | [] => true
  | e :: es => recExprOk trie e && recExprOkList trie es

private def recExprOkArms (trie : RecByteTrie (Generic.Ty × Bool)) :
    List (Generic.Pattern F × Generic.Expr F) → Bool
  | [] => true
  | (p, b) :: arms => recPatOk trie p && recExprOk trie b && recExprOkArms trie arms
end

private theorem recExprOkList_iff {trie : RecByteTrie (Generic.Ty × Bool)}
    {es : List (Generic.Expr F)} :
    recExprOkList trie es = true ↔ ∀ e ∈ es, recExprOk trie e = true := by
  induction es with
  | nil => simp [recExprOkList]
  | cons e es ih =>
    simp only [recExprOkList, Bool.and_eq_true, ih, List.mem_cons, forall_eq_or_imp]

private theorem recExprOkArms_iff {trie : RecByteTrie (Generic.Ty × Bool)}
    {arms : List (Generic.Pattern F × Generic.Expr F)} :
    recExprOkArms trie arms = true ↔
      ∀ a ∈ arms, recPatOk trie a.1 = true ∧ recExprOk trie a.2 = true := by
  induction arms with
  | nil => simp [recExprOkArms]
  | cons a arms ih =>
    rcases a with ⟨p, b⟩
    simp only [recExprOkArms, Bool.and_eq_true, ih, List.mem_cons, forall_eq_or_imp]

private theorem rec_elaborateConst_literal_field (p : Generic.Program F) (name : String) (v : F)
    (hfind : Consts.lookup p.consts name = .ok (.literal v)) :
    elaborateConst p name .field = .ok (.literal v) := by
  unfold elaborateConst
  rw [hfind]
  with_unfolding_all rfl

private theorem rec_world_constant_literal_field (s : Generic.Source F) (name : String) (v : F)
    (hfind : Consts.lookup s.program.consts name = .ok (.literal v)) :
    s.world.constant name .field = .ok (.literal v) := by
  simp only [Source.world, sourceWorld,
    rec_elaborateConst_literal_field s.program name v hfind, Except.mapError]

private def RecGlobalOk (trie : RecByteTrie (Generic.Ty × Bool)) (name : String) :
    Generic.Ty × Bool → Prop
  | (ty, true) =>
    ty.concrete = true ∧
    ∃ v : F,
      MultiStarkSource.Recursion.W.constant name ty = .ok (.literal v) ∧
      MultiStarkSource.Aggregate.W.constant name ty = .ok (.literal v)
  | (ty, false) =>
    ty.concrete = true ∧
    ∃ pat,
      MultiStarkSource.Recursion.W.constant name ty = .ok pat ∧
      MultiStarkSource.Aggregate.W.constant name ty = .ok pat ∧
      recPatOkRank0 trie pat = true

private theorem recGlobalOk_nonLit_of_check (trie : RecByteTrie (Generic.Ty × Bool))
    (name : String) (ty : Generic.Ty)
    (h : (ty.concrete &&
      match MultiStarkSource.Recursion.W.constant name ty,
            MultiStarkSource.Aggregate.W.constant name ty with
      | .ok p, .ok q => p == q && recPatOkRank0 trie p
      | _, _ => false) = true) :
    RecGlobalOk trie name (ty, false) := by
  simp only [Bool.and_eq_true] at h
  obtain ⟨hconc, hm⟩ := h
  refine ⟨hconc, ?_⟩
  cases h1 : MultiStarkSource.Recursion.W.constant name ty with
  | error _ => simp [h1] at hm
  | ok p =>
    cases h2 : MultiStarkSource.Aggregate.W.constant name ty with
    | error _ => simp [h1, h2] at hm
    | ok q =>
      simp only [h1, h2, Bool.and_eq_true, beq_iff_eq] at hm
      obtain ⟨rfl, hpat⟩ := hm
      exact ⟨p, rfl, rfl, hpat⟩

section RecTransferElab
open Lean Elab Command

private def recTrieInsert {α : Type} :
    RecByteTrie α → List UInt8 → α → RecByteTrie α
  | .node _ children, [], v => .node (some v) children
  | .node val children, b :: bs, v =>
    let rec go : List (UInt8 × RecByteTrie α) → List (UInt8 × RecByteTrie α)
      | [] => [(b, recTrieInsert (.node none []) bs v)]
      | (k, ch) :: rest =>
        if k == b then (k, recTrieInsert ch bs v) :: rest
        else (k, ch) :: go rest
    .node val (go children)

private partial def recTrieToExpr {α : Type} (αExpr : Lean.Expr) (valToExpr : α → Lean.Expr) :
    RecByteTrie α → Lean.Expr
  | .node val children =>
    let optVal := match val with
      | none => mkApp (mkConst ``Option.none [0]) αExpr
      | some v => mkApp2 (mkConst ``Option.some [0]) αExpr (valToExpr v)
    let pairTy := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``UInt8)
      (mkApp (mkConst ``RecByteTrie) αExpr)
    let chExpr := children.foldr
      (fun (k, ch) tail =>
        let p := mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``UInt8)
          (mkApp (mkConst ``RecByteTrie) αExpr) (toExpr k) (recTrieToExpr αExpr valToExpr ch)
        mkApp3 (mkConst ``List.cons [0]) pairTy p tail)
      (mkApp (mkConst ``List.nil [0]) pairTy)
    mkApp3 (mkConst ``RecByteTrie.node) αExpr optVal chExpr

private partial def unpackListExpr (e : Lean.Expr) (acc : Array Lean.Expr := #[]) :
    Array Lean.Expr :=
  if e.isAppOfArity ``List.cons 3 then
    unpackListExpr (e.getArg! 2) (acc.push (e.getArg! 1))
  else acc

mutual
private def collectRecPatGlobals (acc : Array (String × Generic.Ty)) :
    Generic.Pattern F → Array (String × Generic.Ty)
  | .global n (some t) => if acc.contains (n, t) then acc else acc.push (n, t)
  | .load p | .repeat p _ => collectRecPatGlobals acc p
  | .tuple ps | .array ps | .construct _ _ ps | .constructAs _ _ _ ps | .record _ ps =>
    collectRecPatListGlobals acc ps
  | .orElse l r _ => collectRecPatGlobals (collectRecPatGlobals acc l) r
  | _ => acc

private def collectRecPatListGlobals (acc : Array (String × Generic.Ty)) :
    List (Generic.Pattern F) → Array (String × Generic.Ty)
  | [] => acc
  | p :: ps => collectRecPatListGlobals (collectRecPatGlobals acc p) ps
end

mutual
private def collectRecExprGlobals (acc : Array (String × Generic.Ty)) :
    Generic.Expr F → Array (String × Generic.Ty)
  | .global n (some t) => if acc.contains (n, t) then acc else acc.push (n, t)
  | .tuple es | .array es | .construct _ _ _ es | .constructAs _ _ _ es | .record _ es
  | .update _ es | .builtin _ es | .call _ _ es => collectRecExprListGlobals acc es
  | .repeat e _ | .index e _ | .slice e _ _ | .member e _ | .project e _ | .store e | .load e
  | .hint _ e _ | .neg e | .control _ e => collectRecExprGlobals acc e
  | .letValue p e b => collectRecExprGlobals (collectRecExprGlobals (collectRecPatGlobals acc p) e) b
  | .binary _ l r => collectRecExprGlobals (collectRecExprGlobals acc l) r
  | .matchValue e arms => collectRecArmGlobals (collectRecExprGlobals acc e) arms
  | _ => acc

private def collectRecExprListGlobals (acc : Array (String × Generic.Ty)) :
    List (Generic.Expr F) → Array (String × Generic.Ty)
  | [] => acc
  | e :: es => collectRecExprListGlobals (collectRecExprGlobals acc e) es

private def collectRecArmGlobals (acc : Array (String × Generic.Ty)) :
    List (Generic.Pattern F × Generic.Expr F) → Array (String × Generic.Ty)
  | [] => acc
  | (p, b) :: arms => collectRecArmGlobals (collectRecExprGlobals (collectRecPatGlobals acc p) b) arms
end

elab "#rec_shared_facts" : command => do
  let rFns := MultiStarkSource.Recursion.functions
  let aFns := MultiStarkSource.Aggregate.functions
  let mut aIdx : Std.HashMap String Nat := {}
  let mut idx := 0
  for a in aFns do
    aIdx := aIdx.insert a.name idx
    idx := idx + 1
  for f in rFns do
    if f.name != "MultiStark::verify_multi_stark_proof" then
      match aIdx[f.name]? with
      | none => throwError "Recursion function {f.name} not found in Aggregate"
      | some k =>
        if !(f == aFns[k]!) then
          throwError "Recursion function {f.name} differs from Aggregate"
  let fieldType := mkConst ``MultiStark.F
  let fnType := mkApp (mkConst ``Aiur.Generic.Function) fieldType
  let fnListType := mkApp (mkConst ``List [0]) fnType
  let pred := mkConst ``RecFnSharedWithAggr
  let aggrFnsConst := mkConst ``MultiStarkSource.Aggregate.functions
  let mkArr (a b : Lean.Expr) : Lean.Expr := Lean.Expr.forallE `_ a b .default
  let mkMem (ty listTy listVal x : Lean.Expr) : Lean.Expr :=
    mkAppN (mkConst ``Membership.mem [0, 0])
      #[ty, listTy, mkApp (mkConst ``List.instMembership [0]) ty, listVal, x]
  let mkAllMem (ty listTy curList targetList : Lean.Expr) : Lean.Expr :=
    Lean.Expr.forallE `x ty
      (mkArr (mkMem ty listTy curList (mkBVar 0)) (mkMem ty listTy targetList (mkBVar 1)))
      .default
  let aConsts : Array Lean.Expr := aFns.toArray.map fun a =>
    mkConst (MultiStarkSource.Elab.functionName `MultiStarkSource.Aggregate a.name)
  let mut aSuf : Array Lean.Expr :=
    Array.replicate (aConsts.size + 1) (mkApp (mkConst ``List.nil [0]) fnType)
  for i in [0:aConsts.size] do
    let j := aConsts.size - 1 - i
    aSuf := aSuf.set! j (mkApp3 (mkConst ``List.cons [0]) fnType aConsts[j]! aSuf[j + 1]!)
  let proofVal : Lean.Expr ← liftTermElabM do
    let rec buildAggrLets (i : Nat) (curH : Lean.Expr) (aMems : Array Lean.Expr) :
        MetaM Lean.Expr := do
      if h : i < aConsts.size then
        let a := aConsts[i]
        let tail := aSuf[i + 1]!
        let stepVal := mkAppN (mkConst ``rec_mem_step)
          #[fnType, a, tail, aggrFnsConst, curH]
        let stepTy := mkApp2 (mkConst ``And)
          (mkMem fnType fnListType aggrFnsConst a)
          (mkAllMem fnType fnListType tail aggrFnsConst)
        Meta.withLetDecl (`ap ++ Name.mkNum .anonymous i) stepTy stepVal fun p => do
          let memA := mkAppN (mkConst ``And.left)
            #[mkMem fnType fnListType aggrFnsConst a,
              mkAllMem fnType fnListType tail aggrFnsConst, p]
          let nextH := mkAppN (mkConst ``And.right)
            #[mkMem fnType fnListType aggrFnsConst a,
              mkAllMem fnType fnListType tail aggrFnsConst, p]
          let body ← buildAggrLets (i + 1) nextH (aMems.push memA)
          Meta.mkLetFVars #[p] body
      else
        let mut tailList := mkApp (mkConst ``List.nil [0]) fnType
        let mut tailProof := mkApp2 (mkConst ``rec_forall_mem_nil_intro) fnType pred
        for f in rFns.reverse do
          let fConst := mkConst (MultiStarkSource.Elab.functionName `MultiStarkSource.Recursion f.name)
          let fProof : Lean.Expr :=
            if f.name == "MultiStark::verify_multi_stark_proof" then
              mkApp2 (mkConst ``recFnShared_of_entry) fConst
                (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``String)
                  (toExpr "MultiStark::verify_multi_stark_proof"))
            else
              let ak := aIdx[f.name]!
              let aConst := aConsts[ak]!
              mkAppN (mkConst ``recFnShared_of_mem)
                #[fConst, aConst, aMems[ak]!,
                  mkApp2 (mkConst ``Eq.refl [1]) fnType aConst]
          tailProof := mkAppN (mkConst ``rec_forall_mem_cons_intro)
            #[fnType, pred, fConst, tailList, fProof, tailProof]
          tailList := mkApp3 (mkConst ``List.cons [0]) fnType fConst tailList
        return tailProof
    let aggrId := Lean.Expr.lam `x fnType
      (Lean.Expr.lam `hx (mkMem fnType fnListType aggrFnsConst (mkBVar 0)) (mkBVar 0) .default)
      .default
    buildAggrLets 0 aggrId #[]
  let thmType : Lean.Expr :=
    Lean.Expr.forallE `f fnType
      (mkArr (mkMem fnType fnListType (mkConst ``MultiStarkSource.Recursion.functions) (mkBVar 0))
        (mkApp pred (mkBVar 1)))
      .default
  let privName := mkPrivateName (← getEnv) `Refine.Outer.rec_shared_with_aggr
  liftCoreM <| addDecl (.thmDecl {
    name := privName
    levelParams := []
    type := thmType
    value := proofVal
  })

elab "#rec_const_keys" : command => do
  let rKeys := MultiStarkSource.Recursion.consts.map (fun c => nameKey c.name)
  let aKeys := MultiStarkSource.Aggregate.consts.map (fun c => nameKey c.name)
  let natListTy := mkApp (mkConst ``List [0]) (mkConst ``Nat)
  let rPriv := mkPrivateName (← getEnv) `Refine.Outer.recConstKeys
  let aPriv := mkPrivateName (← getEnv) `Refine.Outer.aggrConstKeys
  liftCoreM <| addAndCompile (.defnDecl {
    name := rPriv, levelParams := [], type := natListTy, value := toExpr rKeys,
    hints := .regular 0, safety := .safe
  })
  liftCoreM <| addAndCompile (.defnDecl {
    name := aPriv, levelParams := [], type := natListTy, value := toExpr aKeys,
    hints := .regular 0, safety := .safe
  })

elab "#rec_global_trie" : command => do
  let mut gs : Array (String × Generic.Ty) := #[]
  for f in MultiStarkSource.Recursion.functions do
    if f.name != "MultiStark::verify_multi_stark_proof" then
      gs := collectRecExprGlobals gs f.body
  let mut i := 0
  while i < gs.size do
    let (n, t) := gs[i]!
    let isLit := t == .field &&
      match Consts.lookup MultiStarkSource.Recursion.consts n with
      | .ok (.literal _) => true
      | _ => false
    if !isLit then
      if let .ok pat := MultiStarkSource.Recursion.W.constant n t then
        gs := collectRecPatGlobals gs pat
    i := i + 1
  let mut trie : RecByteTrie (Generic.Ty × Bool) := .node none []
  for (n, t) in gs do
    let isLit : Bool :=
      t == .field &&
      match Consts.lookup MultiStarkSource.Recursion.consts n with
      | .ok (.literal _) => true
      | _ => false
    trie := recTrieInsert trie n.toByteArray.data.toList (t, isLit)
  let valTy := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Generic.Ty) (mkConst ``Bool)
  let trieTy := mkApp (mkConst ``RecByteTrie) valTy
  let valToExpr : Generic.Ty × Bool → Lean.Expr := fun (t, b) =>
    mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``Generic.Ty) (mkConst ``Bool) (toExpr t) (toExpr b)
  let privTrie := mkPrivateName (← getEnv) `Refine.Outer.recGlobalTrie
  liftCoreM <| addAndCompile (.defnDecl {
    name := privTrie, levelParams := [], type := trieTy,
    value := recTrieToExpr valTy valToExpr trie,
    hints := .regular 0, safety := .safe
  })

end RecTransferElab

#rec_shared_facts
#rec_const_keys
#rec_global_trie

private theorem recConstKeys_eq :
    MultiStarkSource.Recursion.consts.map (fun c => nameKey c.name) = recConstKeys := by
  decide +kernel

set_option cbv.maxSteps 1000000 in
private theorem recConstKeys_nodup : recConstKeys.Nodup :=
  nodup_of_sortedKeys (by cbv; decide +kernel)

private theorem recConstNames_nodup :
    (MultiStarkSource.Recursion.consts.map (·.name)).Nodup :=
  nodup_of_nameKeys (by simpa only [List.map_map, Function.comp_def, recConstKeys_eq] using recConstKeys_nodup)

private theorem aggrConstKeys_eq :
    MultiStarkSource.Aggregate.consts.map (fun c => nameKey c.name) = aggrConstKeys := by
  decide +kernel

set_option cbv.maxSteps 1000000 in
private theorem aggrConstKeys_nodup : aggrConstKeys.Nodup :=
  nodup_of_sortedKeys (by cbv; decide +kernel)

private theorem aggrConstNames_nodup :
    (MultiStarkSource.Aggregate.consts.map (·.name)).Nodup :=
  nodup_of_nameKeys (by simpa only [List.map_map, Function.comp_def, aggrConstKeys_eq] using aggrConstKeys_nodup)

private theorem recGlobalOk_lit (name : String) (v : F)
    {d₁ d₂ : Generic.ConstDecl F}
    (h1 : d₁ ∈ MultiStarkSource.Recursion.consts)
    (h2 : d₂ ∈ MultiStarkSource.Aggregate.consts)
    (hn1 : d₁.name = name) (hv1 : d₁.value = .literal v)
    (hn2 : d₂.name = name) (hv2 : d₂.value = .literal v) :
    RecGlobalOk recGlobalTrie name (.field, true) := by
  refine ⟨by simp [Generic.Ty.concrete, Generic.Ty.parameters], v, ?_, ?_⟩
  · apply rec_world_constant_literal_field
    have hl := Consts.lookup_of_mem recConstNames_nodup h1
    rwa [hn1, hv1] at hl
  · apply rec_world_constant_literal_field
    have hl := Consts.lookup_of_mem aggrConstNames_nodup h2
    rwa [hn2, hv2] at hl

section RecTrieProofElab
open Lean Elab Command

private partial def buildRecTrieProof
    (rExprs aExprs rMems aMems : Array Lean.Expr)
    (rIdx aIdx : Std.HashMap String Nat)
    (bytesToName : Std.HashMap (List UInt8) String)
    (PExpr : Lean.Expr)
    (acc : List UInt8) (accExpr : Lean.Expr)
    (t : RecByteTrie (Generic.Ty × Bool)) : MetaM Lean.Expr := do
  let fieldType := mkConst ``MultiStark.F
  let valTy := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Generic.Ty) (mkConst ``Bool)
  let trieTy := mkApp (mkConst ``RecByteTrie) valTy
  let pairChTy := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``UInt8) trieTy
  let u8ListTy := mkApp (mkConst ``List [0]) (mkConst ``UInt8)
  let trieConst := mkConst ``recGlobalTrie
  let mkArr (a b : Lean.Expr) : Lean.Expr := Lean.Expr.forallE `_ a b .default
  let valToExpr : Generic.Ty × Bool → Lean.Expr := fun (t, b) =>
    mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``Generic.Ty) (mkConst ``Bool) (toExpr t) (toExpr b)
  let bytesExprOfName (nExpr : Lean.Expr) : Lean.Expr :=
    mkApp2 (mkConst ``Array.toList [0]) (mkConst ``UInt8)
      (mkApp (mkConst ``ByteArray.data) (mkApp (mkConst ``String.toByteArray) nExpr))
  match t with
  | .node val children =>
    let revExpr := mkApp2 (mkConst ``List.reverse [0]) (mkConst ``UInt8) accExpr
    let pAtRev := Lean.Expr.lam `v valTy
      (Lean.Expr.forallE `name (mkConst ``String)
        (mkArr
          (mkApp3 (mkConst ``Eq [1]) u8ListTy (bytesExprOfName (mkBVar 0)) revExpr)
          (mkApp3 (mkConst ``RecGlobalOk) trieConst (mkBVar 1) (mkBVar 2)))
        .default)
      .default
    let hv : Lean.Expr ← match val with
      | none => pure (mkApp2 (mkConst ``recTrie_val_none) valTy pAtRev)
      | some (ty, isLit) =>
        let bs := acc.reverse
        let some name₀ := bytesToName[bs]?
          | throwError "no const name for trie bytes {bs}"
        let nameExpr := toExpr name₀
        let vExpr := valToExpr (ty, isLit)
        let hOk : Lean.Expr ←
          if isLit then
            let some rk := rIdx[name₀]? | throwError "const {name₀} not in Recursion.consts"
            let some ak := aIdx[name₀]? | throwError "const {name₀} not in Aggregate.consts"
            let d₁ := rExprs[rk]!
            let d₂ := aExprs[ak]!
            let litVal := (d₁.getArg! 2).getArg! 1
            pure <| mkAppN (mkConst ``recGlobalOk_lit)
              #[nameExpr, litVal, d₁, d₂, rMems[rk]!, aMems[ak]!,
                mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``String) nameExpr,
                mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``Generic.Pattern) fieldType)
                  (d₁.getArg! 2),
                mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``String) nameExpr,
                mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``Generic.Pattern) fieldType)
                  (d₁.getArg! 2)]
          else
            pure <| mkAppN (mkConst ``recGlobalOk_nonLit_of_check)
              #[trieConst, nameExpr, toExpr ty,
                mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)]
        let hLeaf := mkAppN (mkConst ``recTrie_leaf_ok)
          #[mkApp (mkConst ``RecGlobalOk) trieConst, revExpr, vExpr, nameExpr,
            mkApp2 (mkConst ``Eq.refl [1]) u8ListTy revExpr, hOk]
        pure <| mkAppN (mkConst ``recTrie_val_some) #[valTy, pAtRev, vExpr, hLeaf]
    let childPred := Lean.Expr.lam `p pairChTy
      (mkAppN (mkConst ``RecByteTrie.Forall)
        #[valTy, PExpr,
          mkApp3 (mkConst ``List.cons [0]) (mkConst ``UInt8)
            (mkProj ``Prod 0 (mkBVar 0)) accExpr,
          mkProj ``Prod 1 (mkBVar 0)])
      .default
    let mut chTailList := mkApp (mkConst ``List.nil [0]) pairChTy
    let mut chTailProof := mkApp2 (mkConst ``rec_forall_mem_nil_intro) pairChTy childPred
    for (b, ch) in children.reverse do
      let bExpr := toExpr b
      let chAccExpr := mkApp3 (mkConst ``List.cons [0]) (mkConst ``UInt8) bExpr accExpr
      let chProof ← buildRecTrieProof rExprs aExprs rMems aMems rIdx aIdx bytesToName PExpr
        (b :: acc) chAccExpr ch
      let chExpr := recTrieToExpr valTy valToExpr ch
      let pairExpr := mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``UInt8) trieTy bExpr chExpr
      chTailProof := mkAppN (mkConst ``rec_forall_mem_cons_intro)
        #[pairChTy, childPred, pairExpr, chTailList, chProof, chTailProof]
      chTailList := mkApp3 (mkConst ``List.cons [0]) pairChTy pairExpr chTailList
    let optVal := match val with
      | none => mkApp (mkConst ``Option.none [0]) valTy
      | some v => mkApp2 (mkConst ``Option.some [0]) valTy (valToExpr v)
    return mkAppN (mkConst ``recTrie_forall_node)
      #[valTy, PExpr, accExpr, optVal, chTailList, hv, chTailProof]

elab "#rec_global_trie_sound" : command => do
  let env ← getEnv
  let some (.defnInfo rInfo) := env.find? ``MultiStarkSource.Recursion.consts
    | throwError "MultiStarkSource.Recursion.consts not found"
  let some (.defnInfo aInfo) := env.find? ``MultiStarkSource.Aggregate.consts
    | throwError "MultiStarkSource.Aggregate.consts not found"
  let rExprs := unpackListExpr rInfo.value
  let aExprs := unpackListExpr aInfo.value
  let rConsts := MultiStarkSource.Recursion.consts
  let aConsts := MultiStarkSource.Aggregate.consts
  unless rExprs.size == rConsts.length && aExprs.size == aConsts.length do
    throwError "const list expression length mismatch: {rExprs.size}/{rConsts.length}, {aExprs.size}/{aConsts.length}"
  let mut rIdx : Std.HashMap String Nat := {}
  for i in [0:rConsts.length] do
    rIdx := rIdx.insert rConsts[i]!.name i
  let mut aIdx : Std.HashMap String Nat := {}
  for i in [0:aConsts.length] do
    aIdx := aIdx.insert aConsts[i]!.name i
  let mut bytesToName : Std.HashMap (List UInt8) String := {}
  for c in rConsts do
    bytesToName := bytesToName.insert c.name.toByteArray.data.toList c.name
  let fieldType := mkConst ``MultiStark.F
  let cdType := mkApp (mkConst ``Generic.ConstDecl) fieldType
  let cdListType := mkApp (mkConst ``List [0]) cdType
  let rConstsConst := mkConst ``MultiStarkSource.Recursion.consts
  let aConstsConst := mkConst ``MultiStarkSource.Aggregate.consts
  let valTy := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Generic.Ty) (mkConst ``Bool)
  let u8ListTy := mkApp (mkConst ``List [0]) (mkConst ``UInt8)
  let trieConst := mkConst ``recGlobalTrie
  let mkArr (a b : Lean.Expr) : Lean.Expr := Lean.Expr.forallE `_ a b .default
  let mkMem (ty listTy listVal x : Lean.Expr) : Lean.Expr :=
    mkAppN (mkConst ``Membership.mem [0, 0])
      #[ty, listTy, mkApp (mkConst ``List.instMembership [0]) ty, listVal, x]
  let mkAllMem (ty listTy curList targetList : Lean.Expr) : Lean.Expr :=
    Lean.Expr.forallE `x ty
      (mkArr (mkMem ty listTy curList (mkBVar 0)) (mkMem ty listTy targetList (mkBVar 1)))
      .default
  let mut rSuf : Array Lean.Expr :=
    Array.replicate (rExprs.size + 1) (mkApp (mkConst ``List.nil [0]) cdType)
  for i in [0:rExprs.size] do
    let j := rExprs.size - 1 - i
    rSuf := rSuf.set! j (mkApp3 (mkConst ``List.cons [0]) cdType rExprs[j]! rSuf[j + 1]!)
  let mut aSuf : Array Lean.Expr :=
    Array.replicate (aExprs.size + 1) (mkApp (mkConst ``List.nil [0]) cdType)
  for i in [0:aExprs.size] do
    let j := aExprs.size - 1 - i
    aSuf := aSuf.set! j (mkApp3 (mkConst ``List.cons [0]) cdType aExprs[j]! aSuf[j + 1]!)
  let bytesExprOfName (nExpr : Lean.Expr) : Lean.Expr :=
    mkApp2 (mkConst ``Array.toList [0]) (mkConst ``UInt8)
      (mkApp (mkConst ``ByteArray.data) (mkApp (mkConst ``String.toByteArray) nExpr))
  let PExpr : Lean.Expr :=
    Lean.Expr.lam `bs u8ListTy
      (Lean.Expr.lam `v valTy
        (Lean.Expr.forallE `name (mkConst ``String)
          (mkArr
            (mkApp3 (mkConst ``Eq [1]) u8ListTy (bytesExprOfName (mkBVar 0)) (mkBVar 2))
            (mkApp3 (mkConst ``RecGlobalOk) trieConst (mkBVar 1) (mkBVar 2)))
          .default)
        .default)
      .default
  let proofVal : Lean.Expr ← liftTermElabM do
    let rec buildRLets (i : Nat) (curH : Lean.Expr) (rMems : Array Lean.Expr) :
        MetaM Lean.Expr := do
      if h : i < rExprs.size then
        let a := rExprs[i]
        let tail := rSuf[i + 1]!
        let stepVal := mkAppN (mkConst ``rec_mem_step)
          #[cdType, a, tail, rConstsConst, curH]
        let stepTy := mkApp2 (mkConst ``And)
          (mkMem cdType cdListType rConstsConst a)
          (mkAllMem cdType cdListType tail rConstsConst)
        Meta.withLetDecl (`rc ++ Name.mkNum .anonymous i) stepTy stepVal fun p => do
          let memA := mkAppN (mkConst ``And.left)
            #[mkMem cdType cdListType rConstsConst a,
              mkAllMem cdType cdListType tail rConstsConst, p]
          let nextH := mkAppN (mkConst ``And.right)
            #[mkMem cdType cdListType rConstsConst a,
              mkAllMem cdType cdListType tail rConstsConst, p]
          let body ← buildRLets (i + 1) nextH (rMems.push memA)
          Meta.mkLetFVars #[p] body
      else
        let rec buildALets (j : Nat) (curA : Lean.Expr) (aMems : Array Lean.Expr) :
            MetaM Lean.Expr := do
          if h' : j < aExprs.size then
            let a := aExprs[j]
            let tail := aSuf[j + 1]!
            let stepVal := mkAppN (mkConst ``rec_mem_step)
              #[cdType, a, tail, aConstsConst, curA]
            let stepTy := mkApp2 (mkConst ``And)
              (mkMem cdType cdListType aConstsConst a)
              (mkAllMem cdType cdListType tail aConstsConst)
            Meta.withLetDecl (`ac ++ Name.mkNum .anonymous j) stepTy stepVal fun p => do
              let memA := mkAppN (mkConst ``And.left)
                #[mkMem cdType cdListType aConstsConst a,
                  mkAllMem cdType cdListType tail aConstsConst, p]
              let nextA := mkAppN (mkConst ``And.right)
                #[mkMem cdType cdListType aConstsConst a,
                  mkAllMem cdType cdListType tail aConstsConst, p]
              let body ← buildALets (j + 1) nextA (aMems.push memA)
              Meta.mkLetFVars #[p] body
          else
            buildRecTrieProof rExprs aExprs rMems aMems rIdx aIdx bytesToName PExpr
              [] (mkApp (mkConst ``List.nil [0]) (mkConst ``UInt8)) recGlobalTrie
        let aId := Lean.Expr.lam `x cdType
          (Lean.Expr.lam `hx (mkMem cdType cdListType aConstsConst (mkBVar 0)) (mkBVar 0) .default)
          .default
        buildALets 0 aId #[]
    let rId := Lean.Expr.lam `x cdType
      (Lean.Expr.lam `hx (mkMem cdType cdListType rConstsConst (mkBVar 0)) (mkBVar 0) .default)
      .default
    buildRLets 0 rId #[]
  let thmType := mkAppN (mkConst ``RecByteTrie.Forall)
    #[valTy, PExpr, mkApp (mkConst ``List.nil [0]) (mkConst ``UInt8), trieConst]
  let privName := mkPrivateName (← getEnv) `Refine.Outer.recGlobalTrie_forall
  liftCoreM <| addDecl (.thmDecl {
    name := privName
    levelParams := []
    type := thmType
    value := proofVal
  })

end RecTrieProofElab

#rec_global_trie_sound

private theorem recGlobalTrie_lookup_ok {name : String} {v : Generic.Ty × Bool}
    (h : recGlobalTrie.lookup name.toByteArray.data.toList = some v) :
    RecGlobalOk recGlobalTrie name v :=
  RecByteTrie.lookup_sound recGlobalTrie_forall h name rfl

private theorem rec_constDepth_ge2 : 2 ≤ MultiStarkSource.Recursion.W.constDepth := by decide
private theorem aggr_constDepth_ge2 : 2 ≤ MultiStarkSource.Aggregate.W.constDepth := by decide

private theorem matchPatternWith_rec_rank0 (d₁ d₂ : Nat) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (types : Types) :
    ∀ p : Generic.Pattern F, recPatOkRank0 recGlobalTrie p = true → ∀ heap v,
      matchPatternWith MultiStarkSource.Recursion.W.constant d₁ types heap p v =
        matchPatternWith MultiStarkSource.Aggregate.W.constant d₂ types heap p v
  | .literal _, _, _, _ | .wildcard, _, _, _ | .bind _, _, _, _ => by simp only [matchPatternWith]
  | .global name (some ty), h, heap, v => by
    simp only [recPatOkRank0] at h
    cases hlu : recGlobalTrie.lookup name.toByteArray.data.toList with
    | none => simp [hlu] at h
    | some pair =>
      rcases pair with ⟨ty', isLit⟩
      cases isLit with
      | false => simp [hlu] at h
      | true =>
        simp only [hlu, beq_iff_eq] at h
        subst h
        obtain ⟨hconc, val, h1, h2⟩ := recGlobalTrie_lookup_ok hlu
        obtain ⟨d₁', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d₁ ≠ 0)
        obtain ⟨d₂', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d₂ ≠ 0)
        simp only [matchPatternWith, ty_subst_of_concrete types ty' hconc, h1, h2, bind, Except.bind]
  | .global _ none, h, _, _ => by simp [recPatOkRank0] at h
  | .load p, h, heap, v => by
    simp only [recPatOkRank0] at h
    simp only [matchPatternWith, matchPatternWith_rec_rank0 d₁ d₂ hd₁ hd₂ types p h]
  | .repeat p _, h, heap, v => by
    simp only [recPatOkRank0] at h
    have ih := matchPatternWith_rec_rank0 d₁ d₂ hd₁ hd₂ types p h heap
    cases v <;> simp only [matchPatternWith, ih]
  | .tuple ps, h, heap, v => by
    rw [recPatOkRank0, recPatOkRank0List_iff] at h
    have hf : ∀ (q : {x // x ∈ ps}) (u : SourceValue F),
        matchPatternWith MultiStarkSource.Recursion.W.constant d₁ types heap q.1 u =
          matchPatternWith MultiStarkSource.Aggregate.W.constant d₂ types heap q.1 u :=
      fun q u => matchPatternWith_rec_rank0 d₁ d₂ hd₁ hd₂ types q.1 (h q.1 q.2) heap u
    cases v <;> simp only [matchPatternWith, hf]
  | .array ps, h, heap, v => by
    rw [recPatOkRank0, recPatOkRank0List_iff] at h
    have hf : ∀ (q : {x // x ∈ ps}) (u : SourceValue F),
        matchPatternWith MultiStarkSource.Recursion.W.constant d₁ types heap q.1 u =
          matchPatternWith MultiStarkSource.Aggregate.W.constant d₂ types heap q.1 u :=
      fun q u => matchPatternWith_rec_rank0 d₁ d₂ hd₁ hd₂ types q.1 (h q.1 q.2) heap u
    cases v <;> simp only [matchPatternWith, hf]
  | .construct _ _ ps, h, heap, v => by
    rw [recPatOkRank0, recPatOkRank0List_iff] at h
    have hf : ∀ (q : {x // x ∈ ps}) (u : SourceValue F),
        matchPatternWith MultiStarkSource.Recursion.W.constant d₁ types heap q.1 u =
          matchPatternWith MultiStarkSource.Aggregate.W.constant d₂ types heap q.1 u :=
      fun q u => matchPatternWith_rec_rank0 d₁ d₂ hd₁ hd₂ types q.1 (h q.1 q.2) heap u
    cases v <;> simp only [matchPatternWith, hf]
  | .constructAs _ _ _ ps, h, heap, v => by
    rw [recPatOkRank0, recPatOkRank0List_iff] at h
    have hf : ∀ (q : {x // x ∈ ps}) (u : SourceValue F),
        matchPatternWith MultiStarkSource.Recursion.W.constant d₁ types heap q.1 u =
          matchPatternWith MultiStarkSource.Aggregate.W.constant d₂ types heap q.1 u :=
      fun q u => matchPatternWith_rec_rank0 d₁ d₂ hd₁ hd₂ types q.1 (h q.1 q.2) heap u
    cases v <;> simp only [matchPatternWith, hf]
  | .record head ps, h, heap, v => by
    rw [recPatOkRank0, recPatOkRank0List_iff] at h
    cases v with
    | construct name ctor vs =>
      simp only [matchPatternWith]
      refine ite_congr rfl (fun _ => rfl) fun _ => ?_
      simp only [bind, Except.bind, pure, Except.pure]
      refine ite_congr rfl (fun _ => rfl) fun _ => ?_
      exact matchListWith_congr
        (fun child u => by
          cases child with
          | none => rfl
          | some q => exact matchPatternWith_rec_rank0 d₁ d₂ hd₁ hd₂ types q.1 (h q.1 q.2) heap u)
        _ vs
    | field _ | tuple _ | ptr _ _ => simp only [matchPatternWith]
  | .orElse l r _, h, heap, v => by
    simp only [recPatOkRank0, Bool.and_eq_true] at h
    have ihl := matchPatternWith_rec_rank0 d₁ d₂ hd₁ hd₂ types l h.1 heap v
    have ihr := matchPatternWith_rec_rank0 d₁ d₂ hd₁ hd₂ types r h.2 heap v
    simp only [matchPatternWith, ihl, ihr]
termination_by p => sizeOf p
decreasing_by
  all_goals simp_wf
  all_goals first | omega | (have := List.sizeOf_lt_of_mem q.2; omega)

private theorem matchPatternWith_rec (d₁ d₂ : Nat) (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂)
    (types : Types) :
    ∀ p : Generic.Pattern F, recPatOk recGlobalTrie p = true → ∀ heap v,
      matchPatternWith MultiStarkSource.Recursion.W.constant d₁ types heap p v =
        matchPatternWith MultiStarkSource.Aggregate.W.constant d₂ types heap p v
  | .literal _, _, _, _ | .wildcard, _, _, _ | .bind _, _, _, _ => by simp only [matchPatternWith]
  | .global name (some ty), h, heap, v => by
    simp only [recPatOk] at h
    cases hlu : recGlobalTrie.lookup name.toByteArray.data.toList with
    | none => simp [hlu] at h
    | some pair =>
      rcases pair with ⟨ty', isLit⟩
      simp only [hlu, beq_iff_eq] at h
      subst h
      obtain ⟨d₁', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d₁ ≠ 0)
      obtain ⟨d₂', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d₂ ≠ 0)
      cases isLit with
      | true =>
        obtain ⟨hconc, val, h1, h2⟩ := recGlobalTrie_lookup_ok hlu
        simp only [matchPatternWith, ty_subst_of_concrete types ty' hconc, h1, h2, bind, Except.bind]
      | false =>
        obtain ⟨hconc, pat, h1, h2, hpat⟩ := recGlobalTrie_lookup_ok hlu
        simp only [matchPatternWith, ty_subst_of_concrete types ty' hconc, h1, h2, bind, Except.bind]
        exact matchPatternWith_rec_rank0 d₁' d₂' (by omega) (by omega) [] pat hpat heap v
  | .global _ none, h, _, _ => by simp [recPatOk] at h
  | .load p, h, heap, v => by
    simp only [recPatOk] at h
    simp only [matchPatternWith, matchPatternWith_rec d₁ d₂ hd₁ hd₂ types p h]
  | .repeat p _, h, heap, v => by
    simp only [recPatOk] at h
    have ih := matchPatternWith_rec d₁ d₂ hd₁ hd₂ types p h heap
    cases v <;> simp only [matchPatternWith, ih]
  | .tuple ps, h, heap, v => by
    rw [recPatOk, recPatOkList_iff] at h
    have hf : ∀ (q : {x // x ∈ ps}) (u : SourceValue F),
        matchPatternWith MultiStarkSource.Recursion.W.constant d₁ types heap q.1 u =
          matchPatternWith MultiStarkSource.Aggregate.W.constant d₂ types heap q.1 u :=
      fun q u => matchPatternWith_rec d₁ d₂ hd₁ hd₂ types q.1 (h q.1 q.2) heap u
    cases v <;> simp only [matchPatternWith, hf]
  | .array ps, h, heap, v => by
    rw [recPatOk, recPatOkList_iff] at h
    have hf : ∀ (q : {x // x ∈ ps}) (u : SourceValue F),
        matchPatternWith MultiStarkSource.Recursion.W.constant d₁ types heap q.1 u =
          matchPatternWith MultiStarkSource.Aggregate.W.constant d₂ types heap q.1 u :=
      fun q u => matchPatternWith_rec d₁ d₂ hd₁ hd₂ types q.1 (h q.1 q.2) heap u
    cases v <;> simp only [matchPatternWith, hf]
  | .construct _ _ ps, h, heap, v => by
    rw [recPatOk, recPatOkList_iff] at h
    have hf : ∀ (q : {x // x ∈ ps}) (u : SourceValue F),
        matchPatternWith MultiStarkSource.Recursion.W.constant d₁ types heap q.1 u =
          matchPatternWith MultiStarkSource.Aggregate.W.constant d₂ types heap q.1 u :=
      fun q u => matchPatternWith_rec d₁ d₂ hd₁ hd₂ types q.1 (h q.1 q.2) heap u
    cases v <;> simp only [matchPatternWith, hf]
  | .constructAs _ _ _ ps, h, heap, v => by
    rw [recPatOk, recPatOkList_iff] at h
    have hf : ∀ (q : {x // x ∈ ps}) (u : SourceValue F),
        matchPatternWith MultiStarkSource.Recursion.W.constant d₁ types heap q.1 u =
          matchPatternWith MultiStarkSource.Aggregate.W.constant d₂ types heap q.1 u :=
      fun q u => matchPatternWith_rec d₁ d₂ hd₁ hd₂ types q.1 (h q.1 q.2) heap u
    cases v <;> simp only [matchPatternWith, hf]
  | .record head ps, h, heap, v => by
    rw [recPatOk, recPatOkList_iff] at h
    cases v with
    | construct name ctor vs =>
      simp only [matchPatternWith]
      refine ite_congr rfl (fun _ => rfl) fun _ => ?_
      simp only [bind, Except.bind, pure, Except.pure]
      refine ite_congr rfl (fun _ => rfl) fun _ => ?_
      exact matchListWith_congr
        (fun child u => by
          cases child with
          | none => rfl
          | some q => exact matchPatternWith_rec d₁ d₂ hd₁ hd₂ types q.1 (h q.1 q.2) heap u)
        _ vs
    | field _ | tuple _ | ptr _ _ => simp only [matchPatternWith]
  | .orElse l r _, h, heap, v => by
    simp only [recPatOk, Bool.and_eq_true] at h
    have ihl := matchPatternWith_rec d₁ d₂ hd₁ hd₂ types l h.1 heap v
    have ihr := matchPatternWith_rec d₁ d₂ hd₁ hd₂ types r h.2 heap v
    simp only [matchPatternWith, ihl, ihr]
termination_by p => sizeOf p
decreasing_by
  all_goals simp_wf
  all_goals first | omega | (have := List.sizeOf_lt_of_mem q.2; omega)

private theorem rec_patAgree_of_ok {types : Types} {p : Generic.Pattern F}
    (hp : recPatOk recGlobalTrie p = true) :
    PatAgree MultiStarkSource.Recursion.W MultiStarkSource.Aggregate.W types p :=
  fun heap v => matchPatternWith_rec _ _ rec_constDepth_ge2 aggr_constDepth_ge2 types p hp heap v

private theorem rec_mapM_toExpr_all {P : Generic.Pattern F → Prop} {Q : Generic.Expr F → Prop}
    (hstep : ∀ p e, P p → Consts.toExpr p = .ok e → Q e) :
    ∀ {ps : List (Generic.Pattern F)} {es : List (Generic.Expr F)},
      (∀ p ∈ ps, P p) → ps.mapM Consts.toExpr = .ok es → ∀ e ∈ es, Q e
  | [], es, _, hm => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hm
    subst hm; intro _ h; cases h
  | p :: ps, es, hp, hm => by
    simp only [List.mapM_cons, bind, Except.bind] at hm
    cases h1 : Consts.toExpr p with
    | error _ => simp [h1] at hm
    | ok e1 =>
      rw [h1] at hm
      cases h2 : ps.mapM Consts.toExpr with
      | error _ => simp [h2] at hm
      | ok es2 =>
        rw [h2] at hm; simp only [pure, Except.pure, Except.ok.injEq] at hm; subst hm
        intro e he
        rcases List.mem_cons.mp he with rfl | he2
        · exact hstep p e (hp p List.mem_cons_self) h1
        · exact rec_mapM_toExpr_all hstep (fun q hq => hp q (List.mem_cons_of_mem _ hq)) h2 e he2

private theorem subClosed_of_litGlobal {types : Types} {name : String} {ty : Generic.Ty}
    (h : RecGlobalOk recGlobalTrie name (ty, true)) :
    SubClosed MultiStarkSource.Recursion.W MultiStarkSource.Aggregate.W IsRecCallee types
      (.global name (some ty)) := by
  obtain ⟨hconc, val, h1, h2⟩ := h
  have hsub := ty_subst_of_concrete types ty hconc
  refine .global (fun pat hp => ?_) (fun pat body hp hb => ?_)
  · rw [hsub, h1, Except.ok.injEq] at hp; subst hp
    rw [hsub]; exact h2
  · rw [hsub, h1, Except.ok.injEq] at hp; subst hp
    simp only [Consts.toExpr, pure, Except.pure, Except.ok.injEq] at hb; subst hb
    exact .literal

private theorem subClosed_of_toExpr_rank0 :
    ∀ (p : Generic.Pattern F) (e : Generic.Expr F),
      recPatOkRank0 recGlobalTrie p = true → Consts.toExpr p = .ok e →
      SubClosed MultiStarkSource.Recursion.W MultiStarkSource.Aggregate.W IsRecCallee [] e
  | .literal _, e, _, h => by
    simp only [Consts.toExpr, pure, Except.pure, Except.ok.injEq] at h; subst h; exact .literal
  | .global name (some ty), e, hp, h => by
    simp only [Consts.toExpr, pure, Except.pure, Except.ok.injEq] at h; subst h
    simp only [recPatOkRank0] at hp
    cases hlu : recGlobalTrie.lookup name.toByteArray.data.toList with
    | none => simp [hlu] at hp
    | some pair =>
      rcases pair with ⟨ty', isLit⟩
      cases isLit with
      | false => simp [hlu] at hp
      | true =>
        simp only [hlu, beq_iff_eq] at hp; subst hp
        exact subClosed_of_litGlobal (recGlobalTrie_lookup_ok hlu)
  | .global _ none, _, hp, _ => by simp [recPatOkRank0] at hp
  | .load p, e, hp, h => by
    simp only [recPatOkRank0] at hp
    simp only [Consts.toExpr, bind, Except.bind] at h
    cases hpe : Consts.toExpr p with
    | error _ => simp [hpe] at h
    | ok e' =>
      rw [hpe] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      exact .store (subClosed_of_toExpr_rank0 p e' hp hpe)
  | .repeat p _, e, hp, h => by
    simp only [recPatOkRank0] at hp
    simp only [Consts.toExpr, bind, Except.bind] at h
    cases hpe : Consts.toExpr p with
    | error _ => simp [hpe] at h
    | ok e' =>
      rw [hpe] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      exact .«repeat» (subClosed_of_toExpr_rank0 p e' hp hpe)
  | .tuple ps, e, hp, h => by
    rw [recPatOkRank0, recPatOkRank0List_iff] at hp
    simp only [Consts.toExpr, bind, Except.bind] at h
    cases hm : ps.mapM Consts.toExpr with
    | error _ => simp [hm] at h
    | ok es =>
      rw [hm] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      exact .tuple (rec_mapM_toExpr_all (P := fun q => q ∈ ps ∧ recPatOkRank0 recGlobalTrie q = true)
        (fun q b hq hb => subClosed_of_toExpr_rank0 q b hq.2 hb) (fun q hq => ⟨hq, hp q hq⟩) hm)
  | .array ps, e, hp, h => by
    rw [recPatOkRank0, recPatOkRank0List_iff] at hp
    simp only [Consts.toExpr, bind, Except.bind] at h
    cases hm : ps.mapM Consts.toExpr with
    | error _ => simp [hm] at h
    | ok es =>
      rw [hm] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      exact .array (rec_mapM_toExpr_all (P := fun q => q ∈ ps ∧ recPatOkRank0 recGlobalTrie q = true)
        (fun q b hq hb => subClosed_of_toExpr_rank0 q b hq.2 hb) (fun q hq => ⟨hq, hp q hq⟩) hm)
  | .record _ ps, e, hp, h => by
    rw [recPatOkRank0, recPatOkRank0List_iff] at hp
    simp only [Consts.toExpr, bind, Except.bind] at h
    cases hm : ps.mapM Consts.toExpr with
    | error _ => simp [hm] at h
    | ok es =>
      rw [hm] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      exact .record (rec_mapM_toExpr_all (P := fun q => q ∈ ps ∧ recPatOkRank0 recGlobalTrie q = true)
        (fun q b hq hb => subClosed_of_toExpr_rank0 q b hq.2 hb) (fun q hq => ⟨hq, hp q hq⟩) hm)
  | .construct ty _ ps, e, hp, h => by
    cases ty with
    | named _ _ =>
      rw [recPatOkRank0, recPatOkRank0List_iff] at hp
      simp only [Consts.toExpr, bind, Except.bind] at h
      cases hm : ps.mapM Consts.toExpr with
      | error _ => simp [hm] at h
      | ok es =>
        rw [hm] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
        exact .construct (rec_mapM_toExpr_all (P := fun q => q ∈ ps ∧ recPatOkRank0 recGlobalTrie q = true)
          (fun q b hq hb => subClosed_of_toExpr_rank0 q b hq.2 hb) (fun q hq => ⟨hq, hp q hq⟩) hm)
    | _ => simp [Consts.toExpr, throw, throwThe, MonadExceptOf.throw] at h
  | .constructAs _ _ _ ps, e, hp, h => by
    rw [recPatOkRank0, recPatOkRank0List_iff] at hp
    simp only [Consts.toExpr, bind, Except.bind] at h
    cases hm : ps.mapM Consts.toExpr with
    | error _ => simp [hm] at h
    | ok es =>
      rw [hm] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      exact .constructAs (rec_mapM_toExpr_all (P := fun q => q ∈ ps ∧ recPatOkRank0 recGlobalTrie q = true)
        (fun q b hq hb => subClosed_of_toExpr_rank0 q b hq.2 hb) (fun q hq => ⟨hq, hp q hq⟩) hm)
  | .orElse .., _, _, h | .wildcard, _, _, h | .bind _, _, _, h => by
    simp [Consts.toExpr, throw, throwThe, MonadExceptOf.throw] at h
termination_by p => sizeOf p
decreasing_by
  all_goals simp_wf
  all_goals first | omega | (have := List.sizeOf_lt_of_mem hq.1; omega)

private theorem subClosed_of_recExprOk {types : Types} :
    ∀ e : Generic.Expr F, recExprOk recGlobalTrie e = true →
      SubClosed MultiStarkSource.Recursion.W MultiStarkSource.Aggregate.W IsRecCallee types e
  | .literal _, _ => .literal
  | .var _, _ => .var
  | .global _ none, _ => .globalNone
  | .global name (some ty), h => by
    simp only [recExprOk] at h
    cases hlu : recGlobalTrie.lookup name.toByteArray.data.toList with
    | none => simp [hlu] at h
    | some pair =>
      rcases pair with ⟨ty', isLit⟩
      simp only [hlu, beq_iff_eq] at h; subst h
      cases isLit with
      | true => exact subClosed_of_litGlobal (recGlobalTrie_lookup_ok hlu)
      | false =>
        obtain ⟨hconc, pat, h1, h2, hpat⟩ := recGlobalTrie_lookup_ok hlu
        have hsub := ty_subst_of_concrete types ty' hconc
        refine .global (fun p hp => ?_) (fun p b hp hb => ?_)
        · rw [hsub, h1, Except.ok.injEq] at hp; subst hp
          rw [hsub]; exact h2
        · rw [hsub, h1, Except.ok.injEq] at hp; subst hp
          exact subClosed_of_toExpr_rank0 pat b hpat hb
  | .tuple es, h => by
    rw [recExprOk, recExprOkList_iff] at h
    exact .tuple fun x hx => subClosed_of_recExprOk x (h x hx)
  | .array es, h => by
    rw [recExprOk, recExprOkList_iff] at h
    exact .array fun x hx => subClosed_of_recExprOk x (h x hx)
  | .repeat e _, h => .«repeat» (subClosed_of_recExprOk e h)
  | .index e _, h => .index (subClosed_of_recExprOk e h)
  | .slice e _ _, h => .slice (subClosed_of_recExprOk e h)
  | .construct _ _ _ es, h => by
    rw [recExprOk, recExprOkList_iff] at h
    exact .construct fun x hx => subClosed_of_recExprOk x (h x hx)
  | .constructAs _ _ _ es, h => by
    rw [recExprOk, recExprOkList_iff] at h
    exact .constructAs fun x hx => subClosed_of_recExprOk x (h x hx)
  | .record _ es, h => by
    rw [recExprOk, recExprOkList_iff] at h
    exact .record fun x hx => subClosed_of_recExprOk x (h x hx)
  | .member e _, h => .member (subClosed_of_recExprOk e h)
  | .update _ es, h => by
    rw [recExprOk, recExprOkList_iff] at h
    exact .update fun x hx => subClosed_of_recExprOk x (h x hx)
  | .builtin _ es, h => by
    rw [recExprOk, recExprOkList_iff] at h
    exact .builtin fun x hx => subClosed_of_recExprOk x (h x hx)
  | .project e _, h => .project (subClosed_of_recExprOk e h)
  | .letValue p e b, h => by
    simp only [recExprOk, Bool.and_eq_true] at h
    exact .letValue (rec_patAgree_of_ok h.1.1) (subClosed_of_recExprOk e h.1.2)
      (subClosed_of_recExprOk b h.2)
  | .store e, h => .store (subClosed_of_recExprOk e h)
  | .load e, h => .load (subClosed_of_recExprOk e h)
  | .hint _ e _, h => .hint (subClosed_of_recExprOk e h)
  | .neg e, h => .neg (subClosed_of_recExprOk e h)
  | .binary _ l r, h => by
    simp only [recExprOk, Bool.and_eq_true] at h
    exact .binary (subClosed_of_recExprOk l h.1) (subClosed_of_recExprOk r h.2)
  | .call name _ es, h => by
    simp only [recExprOk] at h
    have hEntryByte :
        "MultiStark::verify_multi_stark_proof".toByteArray.data.toList.head? = some 77 := by
      decide +kernel
    cases hb : name.toByteArray.data.toList.head? with
    | none =>
      rw [hb] at h
      have hne : name ≠ "MultiStark::verify_multi_stark_proof" := by
        intro heq; subst heq; rw [hEntryByte] at hb; cases hb
      have hh : name.toList.head? ≠ some '$' := head_ne_of_bytes (by rw [hb]; decide)
      rw [recExprOkList_iff] at h
      exact .call (notExcluded_instanceName hne hh) fun x hx => subClosed_of_recExprOk x (h x hx)
    | some b =>
      rw [hb] at h
      by_cases hb36 : b = 36
      · subst hb36; simp at h
      · have hh : name.toList.head? ≠ some '$' := head_ne_of_bytes (by rw [hb]; simp [hb36])
        by_cases hb77 : b = 77
        · subst hb77
          simp only [Bool.and_eq_true, bne_iff_ne, recExprOkList_iff] at h
          exact .call (notExcluded_instanceName h.1 hh) fun x hx =>
            subClosed_of_recExprOk x (h.2 x hx)
        · have hne : name ≠ "MultiStark::verify_multi_stark_proof" := by
            intro heq; subst heq; rw [hEntryByte] at hb
            exact hb77 (Option.some.inj hb).symm
          have h' : recExprOkList recGlobalTrie es = true := by
            split at h
            · rename_i h36; exact absurd (Option.some.inj h36) hb36
            · rename_i h77; exact absurd (Option.some.inj h77) hb77
            · exact h
          rw [recExprOkList_iff] at h'
          exact .call (notExcluded_instanceName hne hh) fun x hx => subClosed_of_recExprOk x (h' x hx)
  | .matchValue e arms, h => by
    simp only [recExprOk, Bool.and_eq_true, recExprOkArms_iff] at h
    exact .matchValue (subClosed_of_recExprOk e h.1)
      (fun a ha => rec_patAgree_of_ok (h.2 a ha).1)
      (fun a ha => subClosed_of_recExprOk a.2 (h.2 a ha).2)
  | .control _ e, h => .control (subClosed_of_recExprOk e h)
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega)
    | (have := List.sizeOf_lt_of_mem ha; cases a; simp_all only [Prod.mk.sizeOf_spec]; omega)

private theorem rec_maps_fast_ok :
    MultiStarkSource.Recursion.source.tables.maps.all
      (fun m => m.name.toByteArray.data.toList.head? != some 36 &&
        !(MultiStarkSource.Aggregate.functionKeys.contains (nameKey m.name))) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem rec_bodies_fast_ok :
    MultiStarkSource.Recursion.functions.all (fun f =>
      (f.name == "MultiStark::verify_multi_stark_proof") ||
      recExprOk recGlobalTrie f.body) = true := by
  decide +kernel

/-- **The recursive verifier's world embeds into the aggregator's world** on all callees of
`MultiStark::verify_multi_stark_proof`, preserving every call trace unchanged. -/
theorem rec_to_aggr_subWorld :
    SubWorld MultiStarkSource.Recursion.W MultiStarkSource.Aggregate.W IsRecCallee := by
  have hEnumMono : ∀ n d, MultiStarkSource.Recursion.program.enum? n = some d →
      MultiStarkSource.Aggregate.program.enum? n = some d := by
    intro n d h1
    simp only [Generic.Program.enum?] at h1 ⊢
    cases hsym : Instance.ofSymbol n with
    | error _ => simp [hsym, bind, Except.bind, Except.toOption] at h1
    | ok key =>
      simp only [hsym, bind, Except.bind, resolveEnum] at h1 ⊢
      cases hfe : MultiStarkSource.Recursion.program.findEnum? key.name with
      | none => simp [hfe, Except.toOption] at h1
      | some decl =>
        have hmem := List.mem_of_find?_eq_some hfe
        have hname : decl.name = key.name := by simpa using List.find?_some hfe
        have hfe2 : MultiStarkSource.Aggregate.program.findEnum? key.name = some decl := by
          rw [← hname]
          exact opt_eq_of_beq enumDecl_eq_of_beq (List.all_eq_true.mp rec_nominals_ok decl hmem)
        simpa [hfe, hfe2] using h1
  have hTyped : ∀ T c, MultiStarkSource.Recursion.W.typed T c = true →
      MultiStarkSource.Aggregate.W.typed T c = true := by
    intro T c h
    show hasType MultiStarkSource.Aggregate.program.enum? T c = true
    have h' : hasType MultiStarkSource.Recursion.program.enum? T c = true := h
    simp only [hasType, Bool.and_eq_true, decide_eq_true_eq] at h' ⊢
    exact ⟨h'.1, wellFormed_mono hEnumMono c h'.2⟩
  have hFuncMono : ∀ name sf, IsRecCallee name →
      MultiStarkSource.Recursion.program.sourceFunction? name = some sf →
      MultiStarkSource.Aggregate.program.sourceFunction? name = some sf ∧
        ∃ f ∈ MultiStarkSource.Recursion.functions,
          f.name ≠ "MultiStark::verify_multi_stark_proof" ∧ f.body = sf.body := by
    intro name sf hne h1
    simp only [Generic.Program.sourceFunction?, bind, Option.bind] at h1 ⊢
    cases hsym : (Instance.ofSymbol name).toOption with
    | none => simp [hsym] at h1
    | some key =>
      simp only [IsRecCallee, NotExcluded, hsym] at hne
      simp only [hsym] at h1 ⊢
      cases hff : MultiStarkSource.Recursion.program.findFunction? key.name with
      | none => simp [hff] at h1
      | some f =>
        have hmem : f ∈ MultiStarkSource.Recursion.functions := List.mem_of_find?_eq_some hff
        have hfName : f.name = key.name := by simpa using List.find?_some hff
        have hfNe : f.name ≠ "MultiStark::verify_multi_stark_proof" := by rw [hfName]; exact hne
        obtain ⟨a, haMem, rfl⟩ := (rec_shared_with_aggr f hmem).resolve_left hfNe
        have hff2 : MultiStarkSource.Aggregate.program.findFunction? key.name = some f := by
          rw [← hfName]
          exact Program.findFunction?_of_mem MultiStarkSource.Aggregate.functionNames_nodup haMem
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
    simp only [MultiStarkSource.Recursion.W, MultiStarkSource.Aggregate.W,
      MultiStarkSource.Recursion.source, MultiStarkSource.Aggregate.source,
      Source.world, sourceWorld] at hprep ⊢
    cases h1 : MultiStarkSource.Recursion.program.sourceFunction? name with
    | some sf =>
      obtain ⟨h2, -⟩ := hFuncMono name sf hne h1
      simp only [h1, h2] at hprep ⊢
      unfold SourceFunction.prepare at hprep ⊢
      split at hprep
      · rename_i hok
        have hwf2 : (args.map (wellFormed MultiStarkSource.Aggregate.program.enum?)).all id = true := by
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
      cases hl : lookupMap IxVM_A.coreTables name args with
      | error _ => simp [hl, bind, Except.bind] at hprep
      | ok c =>
        have hfm : ∃ m ∈ MultiStarkSource.Recursion.source.tables.maps, m.name = name := by
          unfold lookupMap at hl
          cases hm : IxVM_A.coreTables.findMap? name with
          | none => simp [hm, throw, throwThe, MonadExceptOf.throw] at hl
          | some m =>
            exact ⟨m, List.mem_of_find?_eq_some hm, by simpa using List.find?_some hm⟩
        obtain ⟨m, hmMem, rfl⟩ := hfm
        have hmChk := List.all_eq_true.mp rec_maps_fast_ok m hmMem
        simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hmChk
        have hkeyNotMem : nameKey m.name ∉
            MultiStarkSource.Aggregate.program.functions.map (fun f => nameKey f.name) := by
          change nameKey m.name ∉ MultiStarkSource.Aggregate.functions.map (fun f => nameKey f.name)
          rw [MultiStarkSource.Aggregate.functionKeys_eq]
          intro hmem
          exact Bool.noConfusion (hmChk.2.symm.trans (List.contains_iff_mem.mpr hmem))
        have h2 : MultiStarkSource.Aggregate.program.sourceFunction? m.name = none :=
          Program.sourceFunction?_of_key hkeyNotMem (head_ne_of_bytes hmChk.1)
        rw [h2]
        simpa [hl] using hprep
  · intro name hne args types locals expr hprep
    cases h1 : MultiStarkSource.Recursion.program.sourceFunction? name with
    | some sf =>
      obtain ⟨rfl, -, rfl⟩ := Source.world_prepare_of_sourceFunction h1 hprep
      obtain ⟨-, f, hmem, hfNe, hbodyEq⟩ := hFuncMono name sf hne h1
      have hbok := List.all_eq_true.mp rec_bodies_fast_ok f hmem
      simp only [Bool.or_eq_true, beq_iff_eq] at hbok
      have hok := hbok.resolve_left hfNe
      rw [← hbodyEq]
      exact subClosed_of_recExprOk f.body hok
    | none =>
      simp only [MultiStarkSource.Recursion.W, MultiStarkSource.Recursion.source,
        Source.world, sourceWorld, h1] at hprep
      cases hl : lookupMap IxVM_A.coreTables name args with
      | error _ => simp [hl, bind, Except.bind] at hprep
      | ok c =>
        simp [hl, bind, Except.bind, pure, Except.pure] at hprep
        obtain ⟨rfl, rfl, rfl⟩ := hprep
        exact subClosed_constantExpr c

theorem isRecCallee_plain {name : String}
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
    have hmemRet : "StarkIO::read_byte_stream" ∈ Refine.retainedNames :=
      List.mem_filter.mpr ⟨by decide +kernel, decide_eq_true (by decide +kernel)⟩
    have h2 : (Refine.fieldArgsAt "StarkIO::read_byte_stream" 2 cs).dedup.length ≤ Refine.callBound :=
      hb.at hmemRet 2
    simpa [xs] using le_trans h1 h2
  exact ⟨ext, l, by omega, hst⟩

/-! ## Entry lookup helpers for `MultiStark::verify_multi_stark_proof` -/

theorem verify_multi_stark_proof_lookup :
    MultiStarkSource.Recursion.program.sourceFunction? "MultiStark::verify_multi_stark_proof" =
      some ⟨[],
        MultiStarkSource.Recursion.Entry.verify_multi_stark_proof.params.map
          (fun p => (p.1, (p.2.subst []).toCore)),
        MultiStarkSource.Recursion.Entry.verify_multi_stark_proof.body⟩ := by
  have hfind : MultiStarkSource.Recursion.program.findFunction? "MultiStark::verify_multi_stark_proof" =
      some MultiStarkSource.Recursion.Entry.verify_multi_stark_proof := rfl
  have hhead : "MultiStark::verify_multi_stark_proof".toList.head? ≠ some '$' :=
    head_ne_of_bytes (by decide +kernel)
  have hsym : Instance.ofSymbol "MultiStark::verify_multi_stark_proof" =
      .ok ⟨"MultiStark::verify_multi_stark_proof", []⟩ :=
    Instance.ofSymbol_symbol ⟨"MultiStark::verify_multi_stark_proof", []⟩ (fun _ => hhead)
  simp [Generic.Program.sourceFunction?, hsym, Except.toOption, hfind,
    MultiStarkSource.Recursion.Entry.verify_multi_stark_proof, arguments,
    bind, Option.bind, Except.bind, pure, Except.pure]

theorem verify_multi_stark_proof_noControl :
    ControlLower.hasControl
      MultiStarkSource.Recursion.Entry.verify_multi_stark_proof.body = false := by
  decide +kernel

theorem hint_pair_fields {w : Source F} {c : Constant F}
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

/-- info: 'Refine.Outer.rec_to_aggr_obs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rec_to_aggr_obs

/-- info: 'Refine.Outer.read_byte_stream_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms read_byte_stream_bounded

end Refine.Outer

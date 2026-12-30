import IxCCAiur.TypedGadgetsDefs
import Aiur.Library.Blake3.BlockLoop
import Aiur.Library.Bytes.Correctness
import Aiur.Generic.LawfulBEq

/-! # Standalone Operational `EvalFn` Contracts for `Aiur.Library.Blake3` (`IxCCAiur.Blake3Spec`)

Certified Tier-1 compiler-intrinsic contracts for `Aiur.Library.Blake3` directly over
`Aiur.Generic.SourceSemantics.EvalFn`, with zero dependency on `IxVM` or `IxVMRefinement`.

This module provides:
1. **`hasNoControl` / `no_evalExit_of_noControl`**: proves that any source expression without
   `.control` nodes (even when it references `.global` constants such as `UInt8::BYTE_0` or
   `UInt32::ZERO`) cannot produce an abrupt `EvalExit`, reducing `EvalFn` directly to `EvalExpr`.
2. **Value representations, byte streams, and layer stacks**: `bv`, `w4`, `wv`, `vecV`, `stateV`,
   `u64v`, `digestV`, `Stream` (over `Aiur.Library.Bytes.RepByteStream`), and `Stack` — plus
   bridge lemmas to `TypedGadgets.isU32Val` and `Gadgets.isU64Val`.
3. **Decidably checkable `Blake3LibraryWorld` and `checkBlake3World`**: checks the 5 static
   `UInt8` lookup maps and 7 backing tables (`checkBlake3Tables`), the byte/zero constants, and
   all 43 elaborated library functions (`checkBlake3Functions`), with soundness theorem
   `blake3LibraryWorld_of_check`.
4. **Complete operational `EvalFn` contracts** over ANY `[Field F] [DecidableEq F]` satisfying
   `Aiur.Library.U32.Compatible F` (covering `TypedGadgets.FieldCompatible64 F`,
   `Gadgets.FieldCompatible F`, Goldilocks `ZMod (2^64 - 2^32 + 1)`, and every prime field
   `ZMod p` with `3 * 2^32 ≤ p`), building directly on `Aiur.Library.Blake3.Correctness` and
   `Aiur.Library.Blake3.BlockLoop`:
   * `eval_iv`, `eval_g_function`, `eval_compress_inner_j`, `eval_compress`, `eval_compress_init`
   * `eval_take_block`, `eval_bytes_to_block`, `eval_pad_block`, `eval_finish`,
     `eval_compress_chunks`, `eval_hash_blocks`
   * `eval_next_layer`, `eval_compress_layer`, `eval_hash`, `eval_hash_digest`
   * `eval_digest_bytes`, `eval_address_to_fields`, `eval_address_from_fields`,
     `eval_verify_bytes_against`, `eval_bytes_to_addr`, `eval_pack_word`, `eval_pack_digest`
5. **Bundled `Blake3Contracts`** with `ofLibraryWorld`, `ofCheck`, `ofCheck64`, `ofCheckZMod`,
   and `ofCheckGoldilocks`.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.Blake3Spec

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Gadgets IxCC.AiurBackend.World IxCC.AiurBackend.TypedGadgets

/-! ## Section 1: Control-Free Expressions and `EvalExpr` Inversion Helpers -/

section NoControl

variable {F : Type}

mutual

/-- Syntactic predicate: `e` contains no `.control` node (allowing `.global` constants). -/
def hasNoControl : Aiur.Generic.Expr F → Bool
  | .control _ _ => false
  | .literal _ | .var _ | .global _ _ => true
  | .tuple xs | .array xs | .builtin _ xs | .update _ xs | .record _ xs
  | .construct _ _ _ xs | .constructAs _ _ _ xs | .call _ _ xs => hasNoControlList xs
  | .repeat e _ | .index e _ | .slice e _ _ | .member e _ | .project e _
  | .store e | .load e | .hint _ e _ | .neg e => hasNoControl e
  | .letValue _ e b | .binary _ e b => hasNoControl e && hasNoControl b
  | .matchValue e arms => hasNoControl e && hasNoControlArms arms

def hasNoControlList : List (Aiur.Generic.Expr F) → Bool
  | [] => true
  | e :: es => hasNoControl e && hasNoControlList es

def hasNoControlArms : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F) → Bool
  | [] => true
  | (_, b) :: rest => hasNoControl b && hasNoControlArms rest

end

theorem hasNoControlList_iff {es : List (Aiur.Generic.Expr F)} :
    hasNoControlList es = true ↔ ∀ e ∈ es, hasNoControl e = true := by
  induction es with
  | nil => simp [hasNoControlList]
  | cons a tl ih =>
    simp [hasNoControlList, Bool.and_eq_true, ih]

theorem hasNoControlArms_iff {arms : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)} :
    hasNoControlArms arms = true ↔ ∀ arm ∈ arms, hasNoControl arm.2 = true := by
  induction arms with
  | nil => simp [hasNoControlArms]
  | cons a tl ih =>
    rcases a with ⟨p, b⟩
    simp [hasNoControlArms, Bool.and_eq_true, ih]

private theorem mapM_toExpr_noControl
    {ps : List (Aiur.Generic.Pattern F)} {es : List (Aiur.Generic.Expr F)}
    (hrec : ∀ p ∈ ps, ∀ e, Consts.toExpr p = .ok e → hasNoControl e = true)
    (h : ps.mapM Consts.toExpr = .ok es) :
    hasNoControlList es = true := by
  induction ps generalizing es with
  | nil =>
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h; rfl
  | cons p tl ih =>
    simp only [List.mapM_cons, bind, Except.bind] at h
    cases hp : Consts.toExpr p with
    | error _ => simp [hp] at h
    | ok e =>
      simp only [hp] at h
      cases htl : tl.mapM Consts.toExpr with
      | error _ => simp [htl] at h
      | ok es' =>
        simp only [htl, pure, Except.pure, Except.ok.injEq] at h
        subst h
        simp only [hasNoControlList, Bool.and_eq_true]
        exact ⟨hrec p List.mem_cons_self e hp,
          ih (fun q hq => hrec q (List.mem_cons_of_mem _ hq)) htl⟩

/-- Any expression produced by `Consts.toExpr` has no `.control` nodes. -/
theorem hasNoControl_of_toExpr :
    ∀ {p : Aiur.Generic.Pattern F} {e : Aiur.Generic.Expr F},
      Consts.toExpr p = .ok e → hasNoControl e = true
  | .literal _, _, h => by
    simp [Consts.toExpr, pure, Except.pure] at h; subst h; rfl
  | .global _ _, _, h => by
    simp [Consts.toExpr, pure, Except.pure] at h; subst h; rfl
  | .wildcard, _, h | .bind _, _, h | .orElse _ _ _, _, h => by
    simp [Consts.toExpr] at h
  | .load p, e, h => by
    simp only [Consts.toExpr, bind, Except.bind] at h
    cases hp : Consts.toExpr p with
    | error _ => simp [hp] at h
    | ok e' =>
      simp only [hp, pure, Except.pure, Except.ok.injEq] at h
      subst h
      simpa [hasNoControl] using hasNoControl_of_toExpr hp
  | .repeat p n, e, h => by
    simp only [Consts.toExpr, bind, Except.bind] at h
    cases hp : Consts.toExpr p with
    | error _ => simp [hp] at h
    | ok e' =>
      simp only [hp, pure, Except.pure, Except.ok.injEq] at h
      subst h
      simpa [hasNoControl] using hasNoControl_of_toExpr hp
  | .tuple ps, e, h => by
    simp only [Consts.toExpr, bind, Except.bind] at h
    cases hps : ps.mapM Consts.toExpr with
    | error _ => simp [hps] at h
    | ok es =>
      simp only [hps, pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact mapM_toExpr_noControl (fun q hq _ hq' => by
        have : sizeOf q < sizeOf (Generic.Pattern.tuple ps) := by
          have := List.sizeOf_lt_of_mem hq
          simp [Generic.Pattern.tuple.sizeOf_spec]; omega
        exact hasNoControl_of_toExpr hq') hps
  | .array ps, e, h => by
    simp only [Consts.toExpr, bind, Except.bind] at h
    cases hps : ps.mapM Consts.toExpr with
    | error _ => simp [hps] at h
    | ok es =>
      simp only [hps, pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact mapM_toExpr_noControl (fun q hq _ hq' => by
        have : sizeOf q < sizeOf (Generic.Pattern.array ps) := by
          have := List.sizeOf_lt_of_mem hq
          simp [Generic.Pattern.array.sizeOf_spec]; omega
        exact hasNoControl_of_toExpr hq') hps
  | .record head ps, e, h => by
    simp only [Consts.toExpr, bind, Except.bind] at h
    cases hps : ps.mapM Consts.toExpr with
    | error _ => simp [hps] at h
    | ok es =>
      simp only [hps, pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact mapM_toExpr_noControl (fun q hq _ hq' => by
        have : sizeOf q < sizeOf (Generic.Pattern.record head ps) := by
          have := List.sizeOf_lt_of_mem hq
          simp [Generic.Pattern.record.sizeOf_spec]; omega
        exact hasNoControl_of_toExpr hq') hps
  | .construct t c ps, e, h => by
    cases t with
    | named n ts =>
      simp only [Consts.toExpr, bind, Except.bind] at h
      cases hps : ps.mapM Consts.toExpr with
      | error _ => simp [hps] at h
      | ok es =>
        simp only [hps, pure, Except.pure, Except.ok.injEq] at h
        subst h
        exact mapM_toExpr_noControl (fun q hq _ hq' => by
          have : sizeOf q < sizeOf (Generic.Pattern.construct (.named n ts) c ps) := by
            have := List.sizeOf_lt_of_mem hq
            simp [Generic.Pattern.construct.sizeOf_spec]; omega
          exact hasNoControl_of_toExpr hq') hps
    | field | tuple _ | array _ _ | ptr _ | param _ =>
      simp [Consts.toExpr] at h
  | .constructAs params t c ps, e, h => by
    simp only [Consts.toExpr, bind, Except.bind] at h
    cases hps : ps.mapM Consts.toExpr with
    | error _ => simp [hps] at h
    | ok es =>
      simp only [hps, pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact mapM_toExpr_noControl (fun q hq _ hq' => by
        have : sizeOf q < sizeOf (Generic.Pattern.constructAs params t c ps) := by
          have := List.sizeOf_lt_of_mem hq
          simp [Generic.Pattern.constructAs.sizeOf_spec]; omega
        exact hasNoControl_of_toExpr hq') hps
termination_by p _ _ => sizeOf p

variable [Field F] [DecidableEq F]

mutual

/-- An expression with no `.control` node admits no abrupt `EvalExit`, even if it
evaluates `.global` constants. -/
theorem no_evalExit_of_noControl {world : World F} :
    ∀ {types : Types} {locals : Environment F Nat} {e : Aiur.Generic.Expr F}
      {before after : Heap F} {target : ExitTarget} {result : SourceValue F},
      hasNoControl e = true →
      EvalExit world types locals e before target result after → False
  | _, _, _, _, _, _, _, hnc, .exit _
  | _, _, _, _, _, _, _, hnc, .exitPayload _
  | _, _, _, _, _, _, _, hnc, .fromBlock _ _ => by
    simp [hasNoControl] at hnc
  | _, _, _, _, _, _, _, _, .fromGlobal _ hto body =>
    no_evalExit_of_noControl (hasNoControl_of_toExpr hto) body
  | _, _, _, _, _, _, _, hnc, .fromTuple items
  | _, _, _, _, _, _, _, hnc, .fromArray items
  | _, _, _, _, _, _, _, hnc, .fromBuiltin items
  | _, _, _, _, _, _, _, hnc, .fromUpdate items
  | _, _, _, _, _, _, _, hnc, .fromRecord items
  | _, _, _, _, _, _, _, hnc, .fromConstruct items
  | _, _, _, _, _, _, _, hnc, .fromConstructAs items
  | _, _, _, _, _, _, _, hnc, .fromCall items => by
    simp only [hasNoControl] at hnc
    exact no_evalArgsExit_of_noControl hnc items
  | _, _, _, _, _, _, _, hnc, .fromRepeat h
  | _, _, _, _, _, _, _, hnc, .fromIndex h
  | _, _, _, _, _, _, _, hnc, .fromSlice h
  | _, _, _, _, _, _, _, hnc, .fromMember h
  | _, _, _, _, _, _, _, hnc, .fromProject h
  | _, _, _, _, _, _, _, hnc, .fromStore h
  | _, _, _, _, _, _, _, hnc, .fromLoad h
  | _, _, _, _, _, _, _, hnc, .fromHint h
  | _, _, _, _, _, _, _, hnc, .fromNeg h => by
    simp only [hasNoControl] at hnc
    exact no_evalExit_of_noControl hnc h
  | _, _, _, _, _, _, _, hnc, .fromLetValue h
  | _, _, _, _, _, _, _, hnc, .binaryLeft h => by
    simp only [hasNoControl, Bool.and_eq_true] at hnc
    exact no_evalExit_of_noControl hnc.1 h
  | _, _, _, _, _, _, _, hnc, .letBody _ _ h
  | _, _, _, _, _, _, _, hnc, .binaryRight _ h => by
    simp only [hasNoControl, Bool.and_eq_true] at hnc
    exact no_evalExit_of_noControl hnc.2 h
  | _, _, _, _, _, _, _, hnc, .fromMatchValue h => by
    simp only [hasNoControl, Bool.and_eq_true] at hnc
    exact no_evalExit_of_noControl hnc.1 h
  | _, _, _, _, _, _, _, hnc, .matchBody _ sel h => by
    simp only [hasNoControl, Bool.and_eq_true] at hnc
    obtain ⟨p, hmem⟩ := selectArm_body_mem sel
    exact no_evalExit_of_noControl ((hasNoControlArms_iff.mp hnc.2) (p, _) hmem) h

theorem no_evalArgsExit_of_noControl {world : World F} :
    ∀ {types : Types} {locals : Environment F Nat} {es : List (Aiur.Generic.Expr F)}
      {before after : Heap F} {target : ExitTarget} {result : SourceValue F},
      hasNoControlList es = true →
      EvalArgsExit world types locals es before target result after → False
  | _, _, _, _, _, _, _, hnc, .head h => by
    simp only [hasNoControlList, Bool.and_eq_true] at hnc
    exact no_evalExit_of_noControl hnc.1 h
  | _, _, _, _, _, _, _, hnc, .tail _ h => by
    simp only [hasNoControlList, Bool.and_eq_true] at hnc
    exact no_evalArgsExit_of_noControl hnc.2 h

end

/-- Any `EvalFn` of a control-free function reduces directly to `EvalExpr` on its body. -/
theorem evalFn_noControl_inv {world : World F} {name : String} {paramNames : List String}
    {body : Aiur.Generic.Expr F} {args : List (SourceValue F)}
    {h h' : Heap F} {r : SourceValue F}
    (hfn : WorldHasFn world name paramNames body) (hnc : hasNoControl body = true)
    (ev : EvalFn world name args h r h') :
    args.length = paramNames.length ∧
    EvalExpr world [] (paramNames.zip args) body h r h' := by
  cases ev with
  | intro prep b =>
    obtain ⟨rfl, hlen, rfl, rfl⟩ := hfn _ _ _ _ prep
    exact ⟨hlen, b⟩
  | returned prep b =>
    obtain ⟨rfl, _, rfl, rfl⟩ := hfn _ _ _ _ prep
    exact False.elim (no_evalExit_of_noControl hnc b)

end NoControl

section EvalHelpers

variable {F : Type} [Field F] [DecidableEq F]

theorem evalExpr_var_eq {world : World F} {types : Types} {locals : Environment F Nat}
    {name : String} {v r : SourceValue F} {h h' : Heap F}
    (hlook : locals.find? (·.1 == name) = some (name, v))
    (ev : EvalExpr world types locals (.var name) h r h') :
    r = v ∧ h' = h := by
  obtain ⟨hl, rfl⟩ := evalExpr_var_inv ev
  have heq := Option.some.inj (hl.symm.trans hlook)
  exact ⟨(Prod.mk.inj heq).2, rfl⟩

theorem evalExpr_global_literal_inv {world : World F} {types : Types} {locals : Environment F Nat}
    {name : String} {x : F} {h h' : Heap F} {r : SourceValue F}
    (hconst : world.constant name .field = .ok (.literal x))
    (ev : EvalExpr world types locals (.global name (some .field)) h r h') :
    r = .field x ∧ h' = h := by
  cases ev with
  | global hlook hto hb =>
    simp only [Ty.subst] at hlook
    rw [hconst] at hlook
    cases hlook
    simp only [Consts.toExpr, pure, Except.pure, Except.ok.injEq] at hto
    subst hto
    exact evalExpr_literal_inv hb

theorem evalExpr_repeat_inv {world : World F} {types : Types} {locals : Environment F Nat}
    {e : Aiur.Generic.Expr F} {n : Nat} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world types locals (.repeat e n) h r h') :
    ∃ v, EvalExpr world types locals e h v h' ∧ r = .tuple (List.replicate n v) := by
  cases ev with
  | «repeat» hv => exact ⟨_, hv, rfl⟩

theorem evalExpr_load_inv {world : World F} {types : Types} {locals : Environment F Nat}
    {e : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world types locals (.load e) h r h') :
    ∃ p, EvalExpr world types locals e h p h' ∧ loadValue h' p = .ok r := by
  cases ev with
  | load hp hl => exact ⟨_, hp, hl⟩

theorem evalExpr_store_inv {world : World F} {types : Types} {locals : Environment F Nat}
    {e : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world types locals (.store e) h r h') :
    ∃ v hm, EvalExpr world types locals e h v hm ∧
      r = .ptr v.type hm.length ∧ h' = hm ++ [v] := by
  cases ev with
  | store hv => exact ⟨_, _, hv, rfl, rfl⟩

theorem evalExpr_slice_inv {world : World F} {types : Types} {locals : Environment F Nat}
    {e : Aiur.Generic.Expr F} {start : Nat} {stop : Option Nat} {h h' : Heap F}
    {r : SourceValue F}
    (ev : EvalExpr world types locals (.slice e start stop) h r h') :
    ∃ v, EvalExpr world types locals e h v h' ∧ sliceValue v start stop = .ok r := by
  cases ev with
  | slice hv hs => exact ⟨_, hv, hs⟩

theorem evalExpr_project_inv {world : World F} {types : Types} {locals : Environment F Nat}
    {e : Aiur.Generic.Expr F} {idx : Nat} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world types locals (.project e idx) h r h') :
    ∃ v, EvalExpr world types locals e h v h' ∧ projectValue v idx = .ok r := by
  cases ev with
  | project hv hp => exact ⟨_, hv, hp⟩

theorem evalExpr_ascribe_inv {world : World F} {types : Types} {locals : Environment F Nat}
    {t : Generic.Ty} {e : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world types locals (.builtin (.ascribe t) [e]) h r h') :
    EvalExpr world types locals e h r h' := by
  cases ev with
  | builtin hargs happ =>
    cases hargs with
    | cons he ht =>
      cases ht
      simp only [Builtin.apply, Except.ok.injEq] at happ
      subst happ
      exact he

theorem evalExpr_update1_inv {world : World F} {types : Types} {locals : Environment F Nat}
    {i n : Nat} {base repl : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world types locals (.update [[.index i n]] [base, repl]) h r h') :
    ∃ vb vr hm,
      EvalExpr world types locals base h vb hm ∧
      EvalExpr world types locals repl hm vr h' ∧
      Update.value types [[.index i n]] [vb, vr] = .ok r := by
  cases ev with
  | update hargs hup =>
    cases hargs with
    | cons hb ht1 =>
      cases ht1 with
      | cons hr ht2 =>
        cases ht2
        exact ⟨_, _, _, hb, hr, hup⟩

theorem evalExpr_call0_inv {world : World F} {locals : Environment F Nat}
    {name : String} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (.call name (some []) []) h r h') :
    EvalFn world name [] h r h' := by
  obtain ⟨vs, hm, hargs, hcal⟩ := evalExpr_call_inv ev
  cases hargs
  exact hcal

theorem evalExpr_call4_inv {world : World F} {locals : Environment F Nat}
    {name : String} {e0 e1 e2 e3 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (.call name (some []) [e0, e1, e2, e3]) h r h') :
    ∃ v0 v1 v2 v3 h1 h2 h3 hm,
      EvalExpr world [] locals e0 h v0 h1 ∧
      EvalExpr world [] locals e1 h1 v1 h2 ∧
      EvalExpr world [] locals e2 h2 v2 h3 ∧
      EvalExpr world [] locals e3 h3 v3 hm ∧
      EvalFn world name [v0, v1, v2, v3] hm r h' := by
  obtain ⟨vs, hm, hargs, hcal⟩ := evalExpr_call_inv ev
  cases hargs with | cons h0 t0 =>
  cases t0 with | cons h1 t1 =>
  cases t1 with | cons h2 t2 =>
  cases t2 with | cons h3 t3 =>
  cases t3
  exact ⟨_, _, _, _, _, _, _, _, h0, h1, h2, h3, hcal⟩

theorem evalExpr_call5_inv {world : World F} {locals : Environment F Nat}
    {name : String} {e0 e1 e2 e3 e4 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (.call name (some []) [e0, e1, e2, e3, e4]) h r h') :
    ∃ v0 v1 v2 v3 v4 h1 h2 h3 h4 hm,
      EvalExpr world [] locals e0 h v0 h1 ∧
      EvalExpr world [] locals e1 h1 v1 h2 ∧
      EvalExpr world [] locals e2 h2 v2 h3 ∧
      EvalExpr world [] locals e3 h3 v3 h4 ∧
      EvalExpr world [] locals e4 h4 v4 hm ∧
      EvalFn world name [v0, v1, v2, v3, v4] hm r h' := by
  obtain ⟨vs, hm, hargs, hcal⟩ := evalExpr_call_inv ev
  cases hargs with | cons h0 t0 =>
  cases t0 with | cons h1 t1 =>
  cases t1 with | cons h2 t2 =>
  cases t2 with | cons h3 t3 =>
  cases t3 with | cons h4 t4 =>
  cases t4
  exact ⟨_, _, _, _, _, _, _, _, _, _, h0, h1, h2, h3, h4, hcal⟩

theorem evalExpr_call6_inv {world : World F} {locals : Environment F Nat}
    {name : String} {e0 e1 e2 e3 e4 e5 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (.call name (some []) [e0, e1, e2, e3, e4, e5]) h r h') :
    ∃ v0 v1 v2 v3 v4 v5 h1 h2 h3 h4 h5 hm,
      EvalExpr world [] locals e0 h v0 h1 ∧
      EvalExpr world [] locals e1 h1 v1 h2 ∧
      EvalExpr world [] locals e2 h2 v2 h3 ∧
      EvalExpr world [] locals e3 h3 v3 h4 ∧
      EvalExpr world [] locals e4 h4 v4 h5 ∧
      EvalExpr world [] locals e5 h5 v5 hm ∧
      EvalFn world name [v0, v1, v2, v3, v4, v5] hm r h' := by
  obtain ⟨vs, hm, hargs, hcal⟩ := evalExpr_call_inv ev
  cases hargs with | cons h0 t0 =>
  cases t0 with | cons h1 t1 =>
  cases t1 with | cons h2 t2 =>
  cases t2 with | cons h3 t3 =>
  cases t3 with | cons h4 t4 =>
  cases t4 with | cons h5 t5 =>
  cases t5
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, h0, h1, h2, h3, h4, h5, hcal⟩

theorem evalExpr_call7_inv {world : World F} {locals : Environment F Nat}
    {name : String} {e0 e1 e2 e3 e4 e5 e6 : Aiur.Generic.Expr F} {h h' : Heap F}
    {r : SourceValue F}
    (ev : EvalExpr world [] locals (.call name (some []) [e0, e1, e2, e3, e4, e5, e6]) h r h') :
    ∃ v0 v1 v2 v3 v4 v5 v6 h1 h2 h3 h4 h5 h6 hm,
      EvalExpr world [] locals e0 h v0 h1 ∧
      EvalExpr world [] locals e1 h1 v1 h2 ∧
      EvalExpr world [] locals e2 h2 v2 h3 ∧
      EvalExpr world [] locals e3 h3 v3 h4 ∧
      EvalExpr world [] locals e4 h4 v4 h5 ∧
      EvalExpr world [] locals e5 h5 v5 h6 ∧
      EvalExpr world [] locals e6 h6 v6 hm ∧
      EvalFn world name [v0, v1, v2, v3, v4, v5, v6] hm r h' := by
  obtain ⟨vs, hm, hargs, hcal⟩ := evalExpr_call_inv ev
  cases hargs with | cons h0 t0 =>
  cases t0 with | cons h1 t1 =>
  cases t1 with | cons h2 t2 =>
  cases t2 with | cons h3 t3 =>
  cases t3 with | cons h4 t4 =>
  cases t4 with | cons h5 t5 =>
  cases t5 with | cons h6 t6 =>
  cases t6
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h0, h1, h2, h3, h4, h5, h6, hcal⟩

theorem evalExpr_construct2_inv {world : World F} {locals : Environment F Nat}
    {en ctor : String} {a b : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (.construct en (some []) ctor [a, b]) h r h') :
    ∃ va vb hm,
      EvalExpr world [] locals a h va hm ∧
      EvalExpr world [] locals b hm vb h' ∧
      r = .construct en ctor [va, vb] := by
  cases ev with
  | construct hargs =>
    cases hargs with | cons ha t1 =>
    cases t1 with | cons hb t2 =>
    cases t2
    exact ⟨_, _, _, ha, hb, by simp [instanceName, Instance.symbol]⟩

theorem evalExpr_let_array4_inv {world : World F} {types : Types} {locals : Environment F Nat}
    {x0 x1 x2 x3 : String} {e b : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world types locals
      (.letValue (.array [.bind x0, .bind x1, .bind x2, .bind x3]) e b) h r h') :
    ∃ v0 v1 v2 v3 hm,
      EvalExpr world types locals e h (.tuple [v0, v1, v2, v3]) hm ∧
      EvalExpr world types ([(x0, v0), (x1, v1), (x2, v2), (x3, v3)] ++ locals) b hm r h' := by
  cases ev with
  | letValue hv hm hb =>
    rename_i inp _ bindings
    cases inp with
    | tuple vs =>
      rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩⟩ <;>
        simp [World.matchPattern, matchPatternWith, matchListWith] at hm
      subst hm
      exact ⟨v0, v1, v2, v3, _, hv, hb⟩
    | field _ | ptr _ _ | construct _ _ _ => simp [World.matchPattern, matchPatternWith] at hm

/-- Inversion of `EvalArgs` over a mapped list of heap-preserving expressions. -/
theorem evalArgs_map_inv {α : Type*} {world : World F} {types : Types}
    {locals : Environment F Nat} {f : α → Aiur.Generic.Expr F} {g : α → SourceValue F}
    (xs : List α)
    (heach : ∀ x ∈ xs, ∀ h r h', EvalExpr world types locals (f x) h r h' → r = g x ∧ h' = h)
    {h h' : Heap F} {vs : List (SourceValue F)}
    (ev : EvalArgs world types locals (xs.map f) h vs h') :
    vs = xs.map g ∧ h' = h := by
  induction xs generalizing h vs with
  | nil =>
    cases ev; exact ⟨rfl, rfl⟩
  | cons x tl ih =>
    cases ev with
    | cons hd tlEv =>
      obtain ⟨rfl, rfl⟩ := heach x List.mem_cons_self _ _ _ hd
      obtain ⟨rfl, rfl⟩ := ih (fun y hy => heach y (List.mem_cons_of_mem _ hy)) tlEv
      exact ⟨rfl, rfl⟩

theorem evalExpr_array_map_inv {α : Type*} {world : World F} {types : Types}
    {locals : Environment F Nat} {f : α → Aiur.Generic.Expr F} {g : α → SourceValue F}
    (xs : List α)
    (heach : ∀ x ∈ xs, ∀ h r h', EvalExpr world types locals (f x) h r h' → r = g x ∧ h' = h)
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world types locals (.array (xs.map f)) h r h') :
    r = .tuple (xs.map g) ∧ h' = h := by
  cases ev with
  | array hargs =>
    obtain ⟨rfl, rfl⟩ := evalArgs_map_inv xs heach hargs
    exact ⟨rfl, rfl⟩

theorem evalExpr_match_inv {world : World F} {types : Types} {locals : Environment F Nat}
    {scr : Aiur.Generic.Expr F} {arms : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world types locals (.matchValue scr arms) h r h') :
    ∃ v hm bs body,
      EvalExpr world types locals scr h v hm ∧
      selectArm world types hm v arms = .ok (some (bs, body)) ∧
      EvalExpr world types (bs ++ locals) body hm r h' := by
  cases ev with
  | matchValue hv hsel hb => exact ⟨_, _, _, _, hv, hsel, hb⟩

omit [Field F] in
theorem selectArm_nil_inv {world : World F} {types : Types} {h : Heap F} {v : SourceValue F}
    {bs : Environment F Nat} {body : Aiur.Generic.Expr F}
    (hsel : SourceSemantics.selectArm world types h v [] = .ok (some (bs, body))) : False := by
  simp [SourceSemantics.selectArm, pure, Except.pure] at hsel

omit [Field F] in
theorem selectArm_cons_inv {world : World F} {types : Types} {h : Heap F} {v : SourceValue F}
    {p : Aiur.Generic.Pattern F} {b : Aiur.Generic.Expr F}
    {rest : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)}
    {bs : Environment F Nat} {body : Aiur.Generic.Expr F}
    (hsel : SourceSemantics.selectArm world types h v ((p, b) :: rest) = .ok (some (bs, body))) :
    (world.matchPattern types h p v = .ok (some bs) ∧ body = b) ∨
    (world.matchPattern types h p v = .ok none ∧
      SourceSemantics.selectArm world types h v rest = .ok (some (bs, body))) := by
  simp only [SourceSemantics.selectArm, bind, Except.bind] at hsel
  cases hm : world.matchPattern types h p v with
  | error _ => simp [hm] at hsel
  | ok opt =>
    simp only [hm] at hsel
    cases opt with
    | some bs' =>
      simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hsel
      exact .inl ⟨by rw [hsel.1], hsel.2.symm⟩
    | none =>
      exact .inr ⟨rfl, hsel⟩

/-- Inversion of `match e { c => b1, _ => b2 }`. -/
theorem evalExpr_match_lit_wild_inv {world : World F} {types : Types} {locals : Environment F Nat}
    {scr b1 b2 : Aiur.Generic.Expr F} {c : F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world types locals
      (.matchValue scr [(.literal c, b1), (.wildcard, b2)]) h r h') :
    ∃ v hm, EvalExpr world types locals scr h v hm ∧
      ((v = .field c ∧ EvalExpr world types locals b1 hm r h') ∨
       (v ≠ .field c ∧ EvalExpr world types locals b2 hm r h')) := by
  obtain ⟨v, hm, bs, body, hscr, hsel, hbody⟩ := evalExpr_match_inv ev
  rcases selectArm_cons_inv hsel with ⟨hmatch, rfl⟩ | ⟨hnomatch, hsel2⟩
  · cases v with
    | field x =>
      simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hmatch
      split at hmatch
      · next hcx =>
        simp only [Except.ok.injEq, Option.some.injEq] at hmatch
        subst hmatch
        exact ⟨.field x, hm, hscr, .inl ⟨by rw [hcx], by simpa using hbody⟩⟩
      · simp at hmatch
    | tuple _ | ptr _ _ | construct _ _ _ =>
      simp [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hmatch
  · have hne : v ≠ .field c := by
      intro hveq; subst hveq
      simp [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hnomatch
    rcases selectArm_cons_inv hsel2 with ⟨hmatch2, rfl⟩ | ⟨hnomatch2, hsel3⟩
    · simp only [World.matchPattern, matchPatternWith, pure, Except.pure, Except.ok.injEq,
        Option.some.injEq] at hmatch2
      subst hmatch2
      exact ⟨v, hm, hscr, .inr ⟨hne, by simpa using hbody⟩⟩
    · exact False.elim (selectArm_nil_inv hsel3)

theorem binop_add {x y : F} {r : SourceValue F}
    (h : evalBinOp .add (.field x : SourceValue F) (.field y) = .ok r) : r = .field (x + y) :=
  (Except.ok.inj h).symm

theorem binop_sub {x y : F} {r : SourceValue F}
    (h : evalBinOp .sub (.field x : SourceValue F) (.field y) = .ok r) : r = .field (x - y) :=
  (Except.ok.inj h).symm

theorem binop_mul {x y : F} {r : SourceValue F}
    (h : evalBinOp .mul (.field x : SourceValue F) (.field y) = .ok r) : r = .field (x * y) :=
  (Except.ok.inj h).symm

theorem binop_div {x y : F} {r : SourceValue F} (hy : y ≠ 0)
    (h : evalBinOp .div (.field x : SourceValue F) (.field y) = .ok r) : r = .field (x / y) := by
  have e : evalBinOp .div (.field x : SourceValue F) (.field y) = .ok (.field (x / y)) := by
    simp [evalBinOp, hy]
  rw [e] at h
  exact (Except.ok.inj h).symm

end EvalHelpers

/-! ## Section 2: Value Representations, Streams, Layer Stacks, and Field Lemmas -/

section Representations

variable {F : Type} [Field F]

/-- Canonical monomorphized enum name for `Bytes::Stream = Lists::List<UInt8::U8>`. -/
def byteStreamEnum : String :=
  (Aiur.Generic.Instance.mk "Lists::Node" [.field]).symbol

theorem byteStreamEnum_ctor :
    constructorName [] (.named "Lists::Node" [.field]) = byteStreamEnum := by
  simp [constructorName, Generic.Ty.toCore, byteStreamEnum]

theorem byteStreamEnum_inst :
    instanceName [] "Lists::Node" (some [.field]) = byteStreamEnum := by
  simp [instanceName, byteStreamEnum]

/-- A checked byte (`UInt8::U8`) as a source value. -/
abbrev bv (b : UInt8) : SourceValue F := .field (b.toNat : F)

/-- A 32-bit word from its four little-endian bytes (`UInt32::U32 = [U8; 4]`). -/
def w4 (b0 b1 b2 b3 : UInt8) : SourceValue F := .tuple [bv b0, bv b1, bv b2, bv b3]

/-- A 32-bit word as a source value (four little-endian bytes). -/
def wv (w : UInt32) : SourceValue F :=
  w4 (Blake3.Pure.wordBytes w)[0] (Blake3.Pure.wordBytes w)[1]
    (Blake3.Pure.wordBytes w)[2] (Blake3.Pure.wordBytes w)[3]

/-- A vector of 32-bit words (chaining value `[U32; 8]` or block `[U32; 16]`). -/
def vecV {n : Nat} (v : Vector UInt32 n) : SourceValue F :=
  .tuple (List.ofFn fun k : Fin n => wv v[k])

/-- The 32-word list inside `Blake3::compress`'s state `[U32; 32]`. -/
def stateL (s m : Blake3.Pure.Block) : List (SourceValue F) :=
  List.ofFn (fun k : Fin 16 => (wv s[k] : SourceValue F)) ++
    List.ofFn (fun k : Fin 16 => (wv m[k] : SourceValue F))

/-- `Blake3::compress`'s `[U32; 32]` state: 16 state words followed by 16 message words. -/
def stateV (s m : Blake3.Pure.Block) : SourceValue F := .tuple (stateL s m)

/-- Byte `i` (little-endian) of a 64-bit chunk counter. -/
def u64b (c : UInt64) (i : Nat) : UInt8 := (c.toNat / 256 ^ i).toUInt8

/-- A 64-bit counter (`UInt64::U64 = [U8; 8]`) as a source value. -/
def u64v (c : UInt64) : SourceValue F :=
  .tuple (List.ofFn fun i : Fin 8 => bv (u64b c i))

/-- A 32-byte digest or address (`[U8; 32]`), matching `Aiur.Library.Bytes.RepAddress`. -/
def digestV (d : Vector UInt8 32) : SourceValue F := .tuple (d.toList.map bv)

/-- A `Blake3::MaybeDigest` value. -/
def maybeV : Option Blake3.Pure.CV → SourceValue F
  | none => .construct "Blake3::MaybeDigest" "None" []
  | some d => .construct "Blake3::MaybeDigest" "Some" [vecV d]

/-- The `root` field flag passed to `Blake3::next_layer`. -/
def rootF : Bool → F
  | true => 1
  | false => 0

/-- A byte stream (`Bytes::Stream = &Lists::Node<UInt8::U8>`) holding `bytes` in `h`. -/
abbrev Stream (h : Heap F) (bytes : List UInt8) (ptr : SourceValue F) : Prop :=
  Aiur.Library.Bytes.RepByteStream byteStreamEnum h bytes ptr

/-- The layer stack (`Blake3::Layer = &Blake3::LayerNode`) holding chaining values `st`
(top first: `LayerNode::Push(rest, cv)` represents `cv :: rest`). -/
inductive Stack (h : Heap F) : List Blake3.Pure.CV → SourceValue F → Prop where
  | nil {addr : Nat} (cell : h[addr]? = some (.construct "Blake3::LayerNode" "Nil" [])) :
      Stack h [] (.ptr (.enum "Blake3::LayerNode") addr)
  | push {addr : Nat} {cv : Blake3.Pure.CV} {st : List Blake3.Pure.CV} {p : SourceValue F}
      (cell : h[addr]? = some (.construct "Blake3::LayerNode" "Push" [p, vecV cv]))
      (rest : Stack h st p) : Stack h (cv :: st) (.ptr (.enum "Blake3::LayerNode") addr)

/-! ### Field Compatibility & Bridge Lemmas -/

theorem u32Compat_natCast_inj (hc : U32.Compatible F) {a b : Nat}
    (ha : a < 3 * U32.base) (hb : b < 3 * U32.base) (h : (a : F) = (b : F)) : a = b :=
  hc ha hb h

theorem u32Compat_byte_inj (hc : U32.Compatible F) {a b : Nat}
    (ha : a < 256) (hb : b < 256) (h : (a : F) = (b : F)) : a = b :=
  hc (lt_trans ha (by decide)) (lt_trans hb (by decide)) h

theorem u32Compat_small_inj (hc : U32.Compatible F) {a b : Nat}
    (ha : a < 1024) (hb : b < 1024) (h : (a : F) = (b : F)) : a = b :=
  hc (lt_trans ha (by decide)) (lt_trans hb (by decide)) h

theorem u32Compat_ne_zero (hc : U32.Compatible F) {k : Nat} (hk : k < 1024) (h0 : k ≠ 0) :
    (0 : F) ≠ (k : F) := by
  intro e
  exact h0 (u32Compat_small_inj hc hk (by omega) (by simpa using e.symm))

theorem u32Compat_of_fieldCompatible (fc : FieldCompatible F) : U32.Compatible F := by
  intro a ha b hb h
  exact fc (lt_trans ha (by decide : 3 * U32.base < 2 ^ 57))
    (lt_trans hb (by decide : 3 * U32.base < 2 ^ 57)) h

theorem u32Compat_of_zmod (p : Nat) [Fact (Nat.Prime p)] (hp : 3 * U32.base ≤ p) :
    U32.Compatible (ZMod p) :=
  U32.compatible_of_charP (ZMod p) p hp

theorem toNat_ofNat_lt {x : Nat} (hx : x < 256) : (UInt8.ofNat x).toNat = x := by
  rw [UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt hx

theorem bv_ofNat {x : Nat} (hx : x < 256) : (bv (UInt8.ofNat x) : SourceValue F) = .field (x : F) := by
  simp only [bv, toNat_ofNat_lt hx]

theorem byte_lt (b : UInt8) : b.toNat < 256 := b.toNat_lt

theorem bv_inj (hc : U32.Compatible F) {a b : UInt8} (h : (bv a : SourceValue F) = bv b) : a = b :=
  UInt8.ext (u32Compat_byte_inj hc (byte_lt a) (byte_lt b) (Value.field.inj h))

theorem wv_wordOfBytes (b0 b1 b2 b3 : UInt8) :
    (wv (Aiur.Library.Blake3.wordOfBytes b0 b1 b2 b3) : SourceValue F) = w4 b0 b1 b2 b3 := by
  rw [wv, Aiur.Library.Blake3.wordBytes_wordOfBytes]
  rfl

theorem wv_bytes (w : UInt32) :
    Aiur.Library.Blake3.wordOfBytes (Blake3.Pure.wordBytes w)[0] (Blake3.Pure.wordBytes w)[1]
      (Blake3.Pure.wordBytes w)[2] (Blake3.Pure.wordBytes w)[3] = w :=
  Aiur.Library.Blake3.wordOfBytes_wordBytes w

theorem word_lt (w : UInt32) : w.toNat < U32.base := w.toNat_lt

theorem w4_eq_wv {c0 c1 c2 c3 : UInt8} {w : UInt32}
    (hw : (Aiur.Library.Blake3.wordOfBytes c0 c1 c2 c3).toNat = w.toNat) :
    (w4 c0 c1 c2 c3 : SourceValue F) = wv w := by
  have e : Aiur.Library.Blake3.wordOfBytes c0 c1 c2 c3 = w := UInt32.ext hw
  rw [← e, wv_wordOfBytes]

/-- Bridge between `wv w` and `TypedGadgets.isU32Val w.toNat`. -/
theorem isU32Val_wv (w : UInt32) : isU32Val w.toNat (wv w : SourceValue F) := by
  refine ⟨(Blake3.Pure.wordBytes w)[0].toNat, (Blake3.Pure.wordBytes w)[1].toNat,
    (Blake3.Pure.wordBytes w)[2].toNat, (Blake3.Pure.wordBytes w)[3].toNat,
    byte_lt _, byte_lt _, byte_lt _, byte_lt _, ?_, rfl⟩
  have h := congrArg UInt32.toNat (wv_bytes w)
  rw [Aiur.Library.Blake3.wordOfBytes_toNat] at h
  exact h.symm

/-- Bridge from `TypedGadgets.isU32Val` to `wv`. -/
theorem wv_of_isU32Val {n : Nat} {v : SourceValue F} (hv : isU32Val n v) :
    v = wv (UInt32.ofNat n) := by
  obtain ⟨b0, b1, b2, b3, h0, h1, h2, h3, rfl, rfl⟩ := hv
  have hw : (Aiur.Library.Blake3.wordOfBytes (UInt8.ofNat b0) (UInt8.ofNat b1)
      (UInt8.ofNat b2) (UInt8.ofNat b3)).toNat = (UInt32.ofNat (U32.pack b0 b1 b2 b3)).toNat := by
    rw [Aiur.Library.Blake3.wordOfBytes_toNat, toNat_ofNat_lt h0, toNat_ofNat_lt h1,
      toNat_ofNat_lt h2, toNat_ofNat_lt h3, UInt32.toNat_ofNat']
    exact (Nat.mod_eq_of_lt (U32.pack_lt h0 h1 h2 h3)).symm
  rw [← w4_eq_wv hw, w4, bv_ofNat h0, bv_ofNat h1, bv_ofNat h2, bv_ofNat h3]

theorem u64b_toNat (c : UInt64) (i : Nat) : (u64b c i).toNat = c.toNat / 256 ^ i % 256 := by
  simp [u64b, Nat.toUInt8_eq, UInt8.toNat_ofNat']

theorem u64v_eq (c : UInt64) : (u64v c : SourceValue F) =
    .tuple [bv (u64b c 0), bv (u64b c 1), bv (u64b c 2), bv (u64b c 3),
            bv (u64b c 4), bv (u64b c 5), bv (u64b c 6), bv (u64b c 7)] := rfl

theorem u64_pack (c : UInt64) :
    U64.pack (u64b c 0).toNat (u64b c 1).toNat (u64b c 2).toNat (u64b c 3).toNat
      (u64b c 4).toNat (u64b c 5).toNat (u64b c 6).toNat (u64b c 7).toNat = c.toNat := by
  have hn : c.toNat < 18446744073709551616 := c.toNat_lt
  simp only [u64b_toNat]
  unfold U64.pack
  omega

/-- Bridge between `u64v c` and `Gadgets.isU64Val c.toNat`. -/
theorem isU64Val_u64v (c : UInt64) : isU64Val c.toNat (u64v c : SourceValue F) :=
  ⟨(u64b c 0).toNat, (u64b c 1).toNat, (u64b c 2).toNat, (u64b c 3).toNat,
   (u64b c 4).toNat, (u64b c 5).toNat, (u64b c 6).toNat, (u64b c 7).toNat,
   byte_lt _, byte_lt _, byte_lt _, byte_lt _, byte_lt _, byte_lt _, byte_lt _, byte_lt _,
   (u64_pack c).symm, rfl⟩

theorem u64v_zero : (u64v 0 : SourceValue F) = .tuple (List.replicate 8 (.field 0)) := by
  rw [u64v_eq]; simp [u64b, bv]

/-! ### Heap, Stream, and Stack Lemmas -/

omit [Field F] in
@[simp] theorem type_construct (name ctor : String) (args : List (SourceValue F)) :
    (Value.construct name ctor args : SourceValue F).type = .enum name := by
  rw [Value.type]

omit [Field F] in
@[simp] theorem type_tuple (xs : List (SourceValue F)) :
    (Value.tuple xs : SourceValue F).type = .tuple (xs.map Value.type) := by
  rw [Value.type]

omit [Field F] in
theorem load_cell {h : Heap F} {addr : Nat} {name ctor : String} {args : List (SourceValue F)}
    (cell : h[addr]? = some (.construct name ctor args)) :
    loadValue h (.ptr (.enum name) addr) = .ok (.construct name ctor args) := by
  simp [loadValue, cell, bind, Except.bind, pure, Except.pure]

omit [Field F] in
theorem loadValue_snoc (h : Heap F) (v : SourceValue F) :
    loadValue (h ++ [v]) (.ptr v.type h.length) = .ok v := by
  simp [loadValue, bind, Except.bind, pure, Except.pure]

omit [Field F] in
theorem cell_extend {h h' : Heap F} (ext : Heap.Extends h h') {a : Nat} {v : SourceValue F}
    (cell : h[a]? = some v) : h'[a]? = some v := by
  obtain ⟨s, rfl⟩ := ext
  have ha : a < h.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at cell
    cases cell
  rw [List.getElem?_append_left ha, cell]

omit [Field F] in
theorem loadValue_extend {h h' : Heap F} (ext : Heap.Extends h h') {p v : SourceValue F}
    (hl : loadValue h p = .ok v) : loadValue h' p = .ok v := by
  cases p with
  | ptr t a =>
    cases hc : h[a]? with
    | none => simp [loadValue, hc] at hl
    | some w =>
      have hw' := cell_extend ext hc
      simp only [loadValue, hc] at hl
      simp only [loadValue, hw']
      exact hl
  | _ => simp [loadValue] at hl

omit [Field F] in
theorem extends3 (h : Heap F) (a b d : SourceValue F) :
    Heap.Extends h (h ++ [a] ++ [b] ++ [d]) :=
  ⟨[a, b, d], by simp⟩

theorem Stream.mono {h h' : Heap F} (ext : Heap.Extends h h') {bytes : List UInt8}
    {ptr : SourceValue F} (hs : Stream h bytes ptr) : Stream h' bytes ptr :=
  Aiur.Library.Bytes.repByteStream_heapMono₂ byteStreamEnum ext hs

theorem stream_inv {h : Heap F} {bytes : List UInt8} {ptr v : SourceValue F}
    (hs : Stream h bytes ptr) (hl : loadValue h ptr = .ok v) :
    (bytes = [] ∧ v = .construct byteStreamEnum "Nil" []) ∨
    (∃ x xs tail, bytes = x :: xs ∧ v = .construct byteStreamEnum "Cons" [bv x, tail] ∧
      Stream h xs tail) := by
  cases hs with
  | nil cell =>
    rw [load_cell cell] at hl; cases hl; exact .inl ⟨rfl, rfl⟩
  | cons cell headRep tailRep =>
    rw [load_cell cell] at hl; cases hl
    refine .inr ⟨_, _, _, rfl, ?_, tailRep⟩
    rw [headRep]

theorem stream_nil_snoc (h : Heap F) :
    Stream (h ++ [.construct byteStreamEnum "Nil" []]) []
      (.ptr (.enum byteStreamEnum) h.length) :=
  .nil (by simp)

theorem stream_cons_snoc {h : Heap F} {x : UInt8} {xs : List UInt8} {tail : SourceValue F}
    (hs : Stream h xs tail) :
    Stream (h ++ [.construct byteStreamEnum "Cons" [bv x, tail]]) (x :: xs)
      (.ptr (.enum byteStreamEnum) h.length) :=
  .cons (by simp) rfl (hs.mono (Heap.Extends.snoc h _))

theorem Stack.mono {h h' : Heap F} (ext : Heap.Extends h h') :
    ∀ {st : List Blake3.Pure.CV} {p : SourceValue F}, Stack h st p → Stack h' st p
  | _, _, .nil cell => .nil (cell_extend ext cell)
  | _, _, .push cell rest => .push (cell_extend ext cell) (rest.mono ext)

theorem stack_inv {h : Heap F} {st : List Blake3.Pure.CV} {p v : SourceValue F}
    (hs : Stack h st p) (hl : loadValue h p = .ok v) :
    (st = [] ∧ v = .construct "Blake3::LayerNode" "Nil" []) ∨
    (∃ cv st' q, st = cv :: st' ∧ v = .construct "Blake3::LayerNode" "Push" [q, vecV cv] ∧
      Stack h st' q) := by
  cases hs with
  | nil cell =>
    rw [load_cell cell] at hl; cases hl; exact .inl ⟨rfl, rfl⟩
  | push cell rest =>
    rw [load_cell cell] at hl; cases hl; exact .inr ⟨_, _, _, rfl, rfl, rest⟩

theorem stack_nil_snoc (h : Heap F) :
    Stack (h ++ [.construct "Blake3::LayerNode" "Nil" []]) []
      (.ptr (.enum "Blake3::LayerNode") h.length) :=
  .nil (by simp)

theorem stack_push_snoc {h : Heap F} {cv : Blake3.Pure.CV} {st : List Blake3.Pure.CV}
    {p : SourceValue F} (hs : Stack h st p) :
    Stack (h ++ [.construct "Blake3::LayerNode" "Push" [p, vecV cv]]) (cv :: st)
      (.ptr (.enum "Blake3::LayerNode") h.length) :=
  .push (by simp) (hs.mono (Heap.Extends.snoc h _))

omit [Field F] in
theorem proj_getElem (items : List (SourceValue F)) (i : Nat) (hi : i < items.length) :
    projectValue (.tuple items) i = .ok items[i] := by
  simp [projectValue, List.getElem?_eq_getElem hi]

omit [Field F] in
theorem proj_inv {items : List (SourceValue F)} {i : Nat} {v : SourceValue F}
    (hi : i < items.length) (h : projectValue (.tuple items) i = .ok v) : v = items[i] :=
  (Except.ok.inj ((proj_getElem items i hi).symm.trans h)).symm

theorem proj_vecV {n : Nat} (v : Vector UInt32 n) (i : Nat) (hi : i < n) :
    projectValue (vecV v : SourceValue F) i = .ok (wv v[i]) := by
  have hl : i < (List.ofFn fun k : Fin n => (wv v[k] : SourceValue F)).length := by simpa using hi
  rw [vecV, proj_getElem _ _ hl]
  simp

theorem proj_digestV (d : Vector UInt8 32) (i : Nat) (hi : i < 32) :
    projectValue (digestV d : SourceValue F) i = .ok (bv d[i]) := by
  have hl : i < (d.toList.map bv : List (SourceValue F)).length := by simpa using hi
  rw [digestV, proj_getElem _ _ hl]
  simp

theorem proj_w4_0 (b0 b1 b2 b3 : UInt8) : projectValue (w4 b0 b1 b2 b3 : SourceValue F) 0 = .ok (bv b0) := rfl
theorem proj_w4_1 (b0 b1 b2 b3 : UInt8) : projectValue (w4 b0 b1 b2 b3 : SourceValue F) 1 = .ok (bv b1) := rfl
theorem proj_w4_2 (b0 b1 b2 b3 : UInt8) : projectValue (w4 b0 b1 b2 b3 : SourceValue F) 2 = .ok (bv b2) := rfl
theorem proj_w4_3 (b0 b1 b2 b3 : UInt8) : projectValue (w4 b0 b1 b2 b3 : SourceValue F) 3 = .ok (bv b3) := rfl

end Representations

/-! ## Section 3: Static Tables, Elaborated ASTs, `Blake3LibraryWorld`, and `checkBlake3World` -/

section WorldAndChecker

variable {F : Type} [Field F] [DecidableEq F]

/-- The 65,536 byte-pair inputs `(a, b)` for `0 ≤ a, b < 256`. -/
def bytePairInputs : List (Nat × Nat) :=
  (List.range 256).flatMap fun a => (List.range 256).map fun b => (a, b)

def byteInputsRows (F : Type) [Field F] : List (Constant F) :=
  (List.range 256).map fun (x : Nat) => .tuple [.field (x : F)]

def byteValuesRows (F : Type) [Field F] : List (Constant F) :=
  (List.range 256).map fun (x : Nat) => .field (x : F)

def pairInputsRows (F : Type) [Field F] : List (Constant F) :=
  bytePairInputs.map fun (a, b) => .tuple [.field (a : F), .field (b : F)]

def pairUnitsRows (F : Type) [Field F] : List (Constant F) :=
  bytePairInputs.map fun _ => .tuple []

def pairXorsRows (F : Type) [Field F] : List (Constant F) :=
  bytePairInputs.map fun (a, b) => .field ((Nat.xor a b : Nat) : F)

def pairXorParts4Rows (F : Type) [Field F] : List (Constant F) :=
  bytePairInputs.map fun (a, b) =>
    .tuple [.field ((Nat.xor a b / 16 : Nat) : F), .field (((Nat.xor a b % 16) * 16 : Nat) : F)]

def pairXorParts7Rows (F : Type) [Field F] : List (Constant F) :=
  bytePairInputs.map fun (a, b) =>
    .tuple [.field ((Nat.xor a b / 128 : Nat) : F), .field (((Nat.xor a b % 128) * 2 : Nat) : F)]

/-- Behavioral contracts for the 5 `UInt8` lookup maps used by `Aiur.Library.Blake3`. -/
structure Blake3MapSpec (world : World F) : Prop where
  from_field : ∀ v h r h',
    EvalFn world "UInt8::from_field" [v] h r h' →
    r = v ∧ h' = h ∧ ∃ x : Nat, x < 256 ∧ v = .field (x : F)
  range_pair : ∀ v1 v2 h r h',
    EvalFn world "UInt8::range_pair" [v1, v2] h r h' →
    r = .tuple [] ∧ h' = h ∧
      ∃ a b : Nat, a < 256 ∧ b < 256 ∧ v1 = .field (a : F) ∧ v2 = .field (b : F)
  raw_xor : ∀ v1 v2 h r h',
    EvalFn world "UInt8::raw_xor" [v1, v2] h r h' →
    h' = h ∧ ∃ a b : Nat, a < 256 ∧ b < 256 ∧
      v1 = .field (a : F) ∧ v2 = .field (b : F) ∧ r = .field ((Nat.xor a b : Nat) : F)
  raw_xor_split4 : ∀ v1 v2 h r h',
    EvalFn world "UInt8::raw_xor_split4" [v1, v2] h r h' →
    h' = h ∧ ∃ a b : Nat, a < 256 ∧ b < 256 ∧
      v1 = .field (a : F) ∧ v2 = .field (b : F) ∧
      r = .tuple [.field ((Nat.xor a b / 16 : Nat) : F),
                  .field (((Nat.xor a b % 16) * 16 : Nat) : F)]
  raw_xor_split7 : ∀ v1 v2 h r h',
    EvalFn world "UInt8::raw_xor_split7" [v1, v2] h r h' →
    h' = h ∧ ∃ a b : Nat, a < 256 ∧ b < 256 ∧
      v1 = .field (a : F) ∧ v2 = .field (b : F) ∧
      r = .tuple [.field ((Nat.xor a b / 128 : Nat) : F),
                  .field (((Nat.xor a b % 128) * 2 : Nat) : F)]

/-- Symbolic table specification for the 5 maps and 7 backing tables used by BLAKE3. -/
structure Blake3TablesMatch (s : Generic.Source F) : Prop where
  noFn_from_field : s.program.sourceFunction? "UInt8::from_field" = none
  noFn_range_pair : s.program.sourceFunction? "UInt8::range_pair" = none
  noFn_raw_xor : s.program.sourceFunction? "UInt8::raw_xor" = none
  noFn_raw_xor_split4 : s.program.sourceFunction? "UInt8::raw_xor_split4" = none
  noFn_raw_xor_split7 : s.program.sourceFunction? "UInt8::raw_xor_split7" = none
  map_from_field : ∃ m, s.tables.findMap? "UInt8::from_field" = some m ∧
    m.input = "UInt8::byte_inputs" ∧ m.output = "UInt8::byte_values"
  map_range_pair : ∃ m, s.tables.findMap? "UInt8::range_pair" = some m ∧
    m.input = "UInt8::pair_inputs" ∧ m.output = "UInt8::pair_units"
  map_raw_xor : ∃ m, s.tables.findMap? "UInt8::raw_xor" = some m ∧
    m.input = "UInt8::pair_inputs" ∧ m.output = "UInt8::pair_xors"
  map_raw_xor_split4 : ∃ m, s.tables.findMap? "UInt8::raw_xor_split4" = some m ∧
    m.input = "UInt8::pair_inputs" ∧ m.output = "UInt8::pair_xor_parts4"
  map_raw_xor_split7 : ∃ m, s.tables.findMap? "UInt8::raw_xor_split7" = some m ∧
    m.input = "UInt8::pair_inputs" ∧ m.output = "UInt8::pair_xor_parts7"
  tbl_byte_inputs : ∃ t, s.tables.findTable? "UInt8::byte_inputs" = some t ∧
    t.rows = byteInputsRows F
  tbl_byte_values : ∃ t, s.tables.findTable? "UInt8::byte_values" = some t ∧
    t.rows = byteValuesRows F
  tbl_pair_inputs : ∃ t, s.tables.findTable? "UInt8::pair_inputs" = some t ∧
    t.rows = pairInputsRows F
  tbl_pair_units : ∃ t, s.tables.findTable? "UInt8::pair_units" = some t ∧
    t.rows = pairUnitsRows F
  tbl_pair_xors : ∃ t, s.tables.findTable? "UInt8::pair_xors" = some t ∧
    t.rows = pairXorsRows F
  tbl_pair_xor_parts4 : ∃ t, s.tables.findTable? "UInt8::pair_xor_parts4" = some t ∧
    t.rows = pairXorParts4Rows F
  tbl_pair_xor_parts7 : ∃ t, s.tables.findTable? "UInt8::pair_xor_parts7" = some t ∧
    t.rows = pairXorParts7Rows F

/-- Executable check for the 5 `UInt8` maps and 7 tables required by `Aiur.Library.Blake3`. -/
def checkBlake3Tables (s : Generic.Source F) : Bool :=
  checkNoFunction s "UInt8::from_field" &&
  checkNoFunction s "UInt8::range_pair" &&
  checkNoFunction s "UInt8::raw_xor" &&
  checkNoFunction s "UInt8::raw_xor_split4" &&
  checkNoFunction s "UInt8::raw_xor_split7" &&
  checkMap s "UInt8::from_field" "UInt8::byte_inputs" "UInt8::byte_values" &&
  checkMap s "UInt8::range_pair" "UInt8::pair_inputs" "UInt8::pair_units" &&
  checkMap s "UInt8::raw_xor" "UInt8::pair_inputs" "UInt8::pair_xors" &&
  checkMap s "UInt8::raw_xor_split4" "UInt8::pair_inputs" "UInt8::pair_xor_parts4" &&
  checkMap s "UInt8::raw_xor_split7" "UInt8::pair_inputs" "UInt8::pair_xor_parts7" &&
  checkTable s "UInt8::byte_inputs" (byteInputsRows F) &&
  checkTable s "UInt8::byte_values" (byteValuesRows F) &&
  checkTable s "UInt8::pair_inputs" (pairInputsRows F) &&
  checkTable s "UInt8::pair_units" (pairUnitsRows F) &&
  checkTable s "UInt8::pair_xors" (pairXorsRows F) &&
  checkTable s "UInt8::pair_xor_parts4" (pairXorParts4Rows F) &&
  checkTable s "UInt8::pair_xor_parts7" (pairXorParts7Rows F)

private theorem mem_zip_map_iff {α β γ : Type*} {f : α → β} {g : α → γ} {l : List α}
    {x : β} {y : γ} :
    (x, y) ∈ (l.map f).zip (l.map g) ↔ ∃ a ∈ l, f a = x ∧ g a = y := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq, ih]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨a, ha, h1, h2⟩)
      · exact ⟨hd, Or.inl rfl, rfl, rfl⟩
      · exact ⟨a, Or.inr ha, h1, h2⟩
    · rintro ⟨a, rfl | ha, h1, h2⟩
      · exact Or.inl ⟨h1.symm, h2.symm⟩
      · exact Or.inr ⟨a, ha, h1, h2⟩

private theorem evalExpr_constantExpr_inv {world : World F} {types : Types}
    {locals : Environment F Nat} :
    ∀ (c : Constant F) {h h' : Heap F} {r : SourceValue F},
      EvalExpr world types locals (Generic.constantExpr c) h r h' →
      r = c.toValue ∧ h' = h
  | .field _, _, _, _, ev => by
    simp only [Generic.constantExpr] at ev
    cases ev
    exact ⟨by simp [Constant.toValue, Value.mapAddress], rfl⟩
  | .tuple xs, h, h', _, ev => by
    simp only [Generic.constantExpr] at ev
    cases ev with
    | tuple hargs =>
      have aux : ∀ (ys : List (Constant F)) (h1 h2 : Heap F) (vs : List (SourceValue F)),
          (∀ y ∈ ys, ∀ h1 h2 r, EvalExpr world types locals (Generic.constantExpr y) h1 r h2 →
            r = y.toValue ∧ h2 = h1) →
          EvalArgs world types locals (ys.map Generic.constantExpr) h1 vs h2 →
          vs = ys.map Constant.toValue ∧ h2 = h1 := by
        intro ys
        induction ys with
        | nil => intro _ _ _ _ ha; cases ha; exact ⟨rfl, rfl⟩
        | cons y yt ih =>
          intro _ _ _ hrec ha
          cases ha with
          | cons hd tl =>
            obtain ⟨rfl, rfl⟩ := hrec y List.mem_cons_self _ _ _ hd
            obtain ⟨rfl, rfl⟩ := ih _ _ _ (fun z hz => hrec z (List.mem_cons_of_mem _ hz)) tl
            exact ⟨rfl, rfl⟩
      obtain ⟨rfl, rfl⟩ := aux xs h h' _ (fun y hy => by
        have : sizeOf y < sizeOf (Value.tuple xs) := by
          have := List.sizeOf_lt_of_mem hy
          simp [Value.tuple.sizeOf_spec]; omega
        exact fun _ _ _ ev => evalExpr_constantExpr_inv y ev) hargs
      exact ⟨by simp [Constant.toValue, Value.mapAddress], rfl⟩
  | .construct n ctor xs, h, h', _, ev => by
    simp only [Generic.constantExpr] at ev
    cases ev with
    | construct hargs =>
      have aux : ∀ (ys : List (Constant F)) (h1 h2 : Heap F) (vs : List (SourceValue F)),
          (∀ y ∈ ys, ∀ h1 h2 r, EvalExpr world types locals (Generic.constantExpr y) h1 r h2 →
            r = y.toValue ∧ h2 = h1) →
          EvalArgs world types locals (ys.map Generic.constantExpr) h1 vs h2 →
          vs = ys.map Constant.toValue ∧ h2 = h1 := by
        intro ys
        induction ys with
        | nil => intro _ _ _ _ ha; cases ha; exact ⟨rfl, rfl⟩
        | cons y yt ih =>
          intro _ _ _ hrec ha
          cases ha with
          | cons hd tl =>
            obtain ⟨rfl, rfl⟩ := hrec y List.mem_cons_self _ _ _ hd
            obtain ⟨rfl, rfl⟩ := ih _ _ _ (fun z hz => hrec z (List.mem_cons_of_mem _ hz)) tl
            exact ⟨rfl, rfl⟩
      obtain ⟨rfl, rfl⟩ := aux xs h h' _ (fun y hy => by
        have : sizeOf y < sizeOf (Value.construct n ctor xs) := by
          have := List.sizeOf_lt_of_mem hy
          simp [Value.construct.sizeOf_spec]; omega
        exact fun _ _ _ ev => evalExpr_constantExpr_inv y ev) hargs
      exact ⟨by simp [instanceName, Instance.symbol, Constant.toValue, Value.mapAddress], rfl⟩
  | .ptr _ a, _, _, _, _ => Empty.elim a
termination_by c => sizeOf c

omit [Field F] [DecidableEq F] in
private theorem hasNoControl_constantExpr :
    ∀ (c : Constant F), hasNoControl (Generic.constantExpr c) = true
  | .field _ => by simp [Generic.constantExpr, hasNoControl]
  | .tuple xs => by
    simp only [Generic.constantExpr, hasNoControl, hasNoControlList_iff, List.mem_map]
    rintro _ ⟨y, hy, rfl⟩
    have : sizeOf y < sizeOf (Value.tuple xs) := by
      have := List.sizeOf_lt_of_mem hy
      simp [Value.tuple.sizeOf_spec]; omega
    exact hasNoControl_constantExpr y
  | .construct n ctor xs => by
    simp only [Generic.constantExpr, hasNoControl, hasNoControlList_iff, List.mem_map]
    rintro _ ⟨y, hy, rfl⟩
    have : sizeOf y < sizeOf (Value.construct n ctor xs) := by
      have := List.sizeOf_lt_of_mem hy
      simp [Value.construct.sizeOf_spec]; omega
    exact hasNoControl_constantExpr y
  | .ptr _ a => Empty.elim a
termination_by c => sizeOf c

private theorem evalFn_map_inv (s : Generic.Source F) {name : String}
    (hnone : s.program.sourceFunction? name = none)
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn s.world name args h r h') :
    ∃ row : Constant F, lookupMap s.tables name args = .ok row ∧ r = row.toValue ∧ h' = h := by
  cases ev with
  | intro prep b =>
    simp only [Generic.Source.world, sourceWorld, hnone, bind, Except.bind, pure, Except.pure] at prep
    cases hl : lookupMap s.tables name args with
    | error _ => simp [hl] at prep
    | ok row =>
      simp only [hl, Except.ok.injEq, Prod.mk.injEq] at prep
      obtain ⟨rfl, rfl, rfl⟩ := prep
      obtain ⟨rfl, rfl⟩ := evalExpr_constantExpr_inv row b
      exact ⟨row, rfl, rfl, rfl⟩
  | returned prep b =>
    simp only [Generic.Source.world, sourceWorld, hnone, bind, Except.bind, pure, Except.pure] at prep
    cases hl : lookupMap s.tables name args with
    | error _ => simp [hl] at prep
    | ok row =>
      simp only [hl, Except.ok.injEq, Prod.mk.injEq] at prep
      obtain ⟨rfl, rfl, rfl⟩ := prep
      exact False.elim (no_evalExit_of_noControl (hasNoControl_constantExpr row) b)

theorem blake3TablesMatch_of_check {s : Generic.Source F} (h : checkBlake3Tables s = true) :
    Blake3TablesMatch s := by
  simp only [checkBlake3Tables, Bool.and_eq_true, and_assoc] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := h
  exact
    { noFn_from_field := checkNoFunction_sound h1
      noFn_range_pair := checkNoFunction_sound h2
      noFn_raw_xor := checkNoFunction_sound h3
      noFn_raw_xor_split4 := checkNoFunction_sound h4
      noFn_raw_xor_split7 := checkNoFunction_sound h5
      map_from_field := checkMap_sound h6
      map_range_pair := checkMap_sound h7
      map_raw_xor := checkMap_sound h8
      map_raw_xor_split4 := checkMap_sound h9
      map_raw_xor_split7 := checkMap_sound h10
      tbl_byte_inputs := checkTable_sound h11
      tbl_byte_values := checkTable_sound h12
      tbl_pair_inputs := checkTable_sound h13
      tbl_pair_units := checkTable_sound h14
      tbl_pair_xors := checkTable_sound h15
      tbl_pair_xor_parts4 := checkTable_sound h16
      tbl_pair_xor_parts7 := checkTable_sound h17 }

/-- Symbolic soundness of the 5 `UInt8` maps required by BLAKE3 (zero table expansion). -/
theorem blake3MapSpec_of_source (s : Generic.Source F) (ht : Blake3TablesMatch s) :
    Blake3MapSpec s.world := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v h r h' ev
    obtain ⟨row, hlook, rfl, rfl⟩ := evalFn_map_inv s ht.noFn_from_field ev
    obtain ⟨map, key, hfm, _, _, hkey, hmem, _⟩ := Aiur.lookupMap_spec hlook
    obtain ⟨m0, hm0, hin, hout⟩ := ht.map_from_field
    rw [hm0, Option.some.injEq] at hfm; subst hfm
    obtain ⟨ti, hti, hti_rows⟩ := ht.tbl_byte_inputs
    obtain ⟨to_, hto, hto_rows⟩ := ht.tbl_byte_values
    simp only [Aiur.Program.mapRows, hin, hout, hti, hto, hti_rows, hto_rows,
      byteInputsRows, byteValuesRows] at hmem
    obtain ⟨x, hx, hkeq, hreq⟩ := (mem_zip_map_iff (l := List.range 256)).mp hmem
    have hxlt : x < 256 := List.mem_range.mp hx
    subst hkeq hreq
    have hv := Aiur.Value.toConstant_spec hkey
    simp only [Constant.toValue, Value.mapAddress, List.map, Value.tuple.injEq,
      List.cons.injEq, and_true] at hv
    exact ⟨by simp [Constant.toValue, Value.mapAddress, hv], rfl, x, hxlt, hv.symm⟩
  · intro v1 v2 h r h' ev
    obtain ⟨row, hlook, rfl, rfl⟩ := evalFn_map_inv s ht.noFn_range_pair ev
    obtain ⟨map, key, hfm, _, _, hkey, hmem, _⟩ := Aiur.lookupMap_spec hlook
    obtain ⟨m0, hm0, hin, hout⟩ := ht.map_range_pair
    rw [hm0, Option.some.injEq] at hfm; subst hfm
    obtain ⟨ti, hti, hti_rows⟩ := ht.tbl_pair_inputs
    obtain ⟨to_, hto, hto_rows⟩ := ht.tbl_pair_units
    simp only [Aiur.Program.mapRows, hin, hout, hti, hto, hti_rows, hto_rows,
      pairInputsRows, pairUnitsRows] at hmem
    obtain ⟨⟨a, b⟩, hab, hkeq, hreq⟩ := (mem_zip_map_iff (l := bytePairInputs)).mp hmem
    simp only [bytePairInputs, List.mem_flatMap, List.mem_map, List.mem_range,
      Prod.mk.injEq] at hab
    obtain ⟨a', ha', b', hb', rfl, rfl⟩ := hab
    subst hkeq hreq
    have hv := Aiur.Value.toConstant_spec hkey
    simp only [Constant.toValue, Value.mapAddress, List.map, Value.tuple.injEq,
      List.cons.injEq, and_true] at hv
    exact ⟨by simp [Constant.toValue, Value.mapAddress], rfl, a', b', ha', hb', hv.1.symm, hv.2.symm⟩
  · intro v1 v2 h r h' ev
    obtain ⟨row, hlook, rfl, rfl⟩ := evalFn_map_inv s ht.noFn_raw_xor ev
    obtain ⟨map, key, hfm, _, _, hkey, hmem, _⟩ := Aiur.lookupMap_spec hlook
    obtain ⟨m0, hm0, hin, hout⟩ := ht.map_raw_xor
    rw [hm0, Option.some.injEq] at hfm; subst hfm
    obtain ⟨ti, hti, hti_rows⟩ := ht.tbl_pair_inputs
    obtain ⟨to_, hto, hto_rows⟩ := ht.tbl_pair_xors
    simp only [Aiur.Program.mapRows, hin, hout, hti, hto, hti_rows, hto_rows,
      pairInputsRows, pairXorsRows] at hmem
    obtain ⟨⟨a, b⟩, hab, hkeq, hreq⟩ := (mem_zip_map_iff (l := bytePairInputs)).mp hmem
    simp only [bytePairInputs, List.mem_flatMap, List.mem_map, List.mem_range,
      Prod.mk.injEq] at hab
    obtain ⟨a', ha', b', hb', rfl, rfl⟩ := hab
    subst hkeq hreq
    have hv := Aiur.Value.toConstant_spec hkey
    simp only [Constant.toValue, Value.mapAddress, List.map, Value.tuple.injEq,
      List.cons.injEq, and_true] at hv
    exact ⟨rfl, a', b', ha', hb', hv.1.symm, hv.2.symm, by simp [Constant.toValue, Value.mapAddress]⟩
  · intro v1 v2 h r h' ev
    obtain ⟨row, hlook, rfl, rfl⟩ := evalFn_map_inv s ht.noFn_raw_xor_split4 ev
    obtain ⟨map, key, hfm, _, _, hkey, hmem, _⟩ := Aiur.lookupMap_spec hlook
    obtain ⟨m0, hm0, hin, hout⟩ := ht.map_raw_xor_split4
    rw [hm0, Option.some.injEq] at hfm; subst hfm
    obtain ⟨ti, hti, hti_rows⟩ := ht.tbl_pair_inputs
    obtain ⟨to_, hto, hto_rows⟩ := ht.tbl_pair_xor_parts4
    simp only [Aiur.Program.mapRows, hin, hout, hti, hto, hti_rows, hto_rows,
      pairInputsRows, pairXorParts4Rows] at hmem
    obtain ⟨⟨a, b⟩, hab, hkeq, hreq⟩ := (mem_zip_map_iff (l := bytePairInputs)).mp hmem
    simp only [bytePairInputs, List.mem_flatMap, List.mem_map, List.mem_range,
      Prod.mk.injEq] at hab
    obtain ⟨a', ha', b', hb', rfl, rfl⟩ := hab
    subst hkeq hreq
    have hv := Aiur.Value.toConstant_spec hkey
    simp only [Constant.toValue, Value.mapAddress, List.map, Value.tuple.injEq,
      List.cons.injEq, and_true] at hv
    exact ⟨rfl, a', b', ha', hb', hv.1.symm, hv.2.symm, by simp [Constant.toValue, Value.mapAddress]⟩
  · intro v1 v2 h r h' ev
    obtain ⟨row, hlook, rfl, rfl⟩ := evalFn_map_inv s ht.noFn_raw_xor_split7 ev
    obtain ⟨map, key, hfm, _, _, hkey, hmem, _⟩ := Aiur.lookupMap_spec hlook
    obtain ⟨m0, hm0, hin, hout⟩ := ht.map_raw_xor_split7
    rw [hm0, Option.some.injEq] at hfm; subst hfm
    obtain ⟨ti, hti, hti_rows⟩ := ht.tbl_pair_inputs
    obtain ⟨to_, hto, hto_rows⟩ := ht.tbl_pair_xor_parts7
    simp only [Aiur.Program.mapRows, hin, hout, hti, hto, hti_rows, hto_rows,
      pairInputsRows, pairXorParts7Rows] at hmem
    obtain ⟨⟨a, b⟩, hab, hkeq, hreq⟩ := (mem_zip_map_iff (l := bytePairInputs)).mp hmem
    simp only [bytePairInputs, List.mem_flatMap, List.mem_map, List.mem_range,
      Prod.mk.injEq] at hab
    obtain ⟨a', ha', b', hb', rfl, rfl⟩ := hab
    subst hkeq hreq
    have hv := Aiur.Value.toConstant_spec hkey
    simp only [Constant.toValue, Value.mapAddress, List.map, Value.tuple.injEq,
      List.cons.injEq, and_true] at hv
    exact ⟨rfl, a', b', ha', hb', hv.1.symm, hv.2.symm, by simp [Constant.toValue, Value.mapAddress]⟩

/-! ### Expected Elaborated ASTs for `UInt8`, `UInt32`, `UInt64`, `Fields`, and `Blake3` -/

/-- All byte constant indices referenced in `Blake3` (`BYTE_0` plus the 31 IV byte constants). -/
def ivByteNums : List Nat :=
  [0, 103, 230, 9, 106, 133, 174, 187, 114, 243, 110, 60, 58, 245, 79, 165,
   127, 82, 14, 81, 140, 104, 5, 155, 171, 217, 131, 31, 25, 205, 224, 91]

/-- The 8 little-endian byte quadruples of BLAKE3's `iv()`. -/
def ivWordBytes : List (Nat × Nat × Nat × Nat) :=
  [(103, 230, 9, 106), (133, 174, 103, 187), (114, 243, 110, 60), (58, 245, 79, 165),
   (127, 82, 14, 81), (140, 104, 5, 155), (171, 217, 131, 31), (25, 205, 224, 91)]

private abbrev gByte (n : Nat) : Aiur.Generic.Expr F :=
  .global s!"UInt8::BYTE_{n}" (some .field)

private abbrev u8f (e : Aiur.Generic.Expr F) : Aiur.Generic.Expr F :=
  .call "UInt8::to_field" (some []) [e]

private def u8ToFieldBody : Aiur.Generic.Expr F := .var "byte"

private def u8FromFieldsBody : Aiur.Generic.Expr F :=
  .letValue .wildcard (.call "UInt8::range_pair" (some []) [.var "a", .var "b"])
    (.tuple [.var "a", .var "b"])

private def u8XorBody : Aiur.Generic.Expr F :=
  .call "UInt8::raw_xor" (some []) [.var "a", .var "b"]

private def u8XorSplit4Body : Aiur.Generic.Expr F :=
  .call "UInt8::raw_xor_split4" (some []) [.var "a", .var "b"]

private def u8XorSplit7Body : Aiur.Generic.Expr F :=
  .call "UInt8::raw_xor_split7" (some []) [.var "a", .var "b"]

private def u8XorCheckRightBody : Aiur.Generic.Expr F :=
  .tuple [.call "UInt8::raw_xor" (some []) [.var "a", .var "b"], .var "b"]

private def u8XorSplit4CheckRightBody : Aiur.Generic.Expr F :=
  .tuple [.call "UInt8::raw_xor_split4" (some []) [.var "a", .var "b"], .var "b"]

private def u8XorSplit7CheckRightBody : Aiur.Generic.Expr F :=
  .tuple [.call "UInt8::raw_xor_split7" (some []) [.var "a", .var "b"], .var "b"]

private def u8JoinBody : Aiur.Generic.Expr F :=
  .binary .add (.project (.var "high") 0) (.project (.var "low") 1)

private def u32FromBytesBody : Aiur.Generic.Expr F := .var "bytes"
private def u32ToBytesBody : Aiur.Generic.Expr F := .var "word"
private def u32CompactFieldBody : Aiur.Generic.Expr F := .var "word"

private def u32CompactBody : Aiur.Generic.Expr F :=
  .binary .add
    (.binary .add
      (.binary .add (u8f (.index (.var "word") 0))
        (.binary .mul (.literal (256 : F)) (u8f (.index (.var "word") 1))))
      (.binary .mul (.literal (65536 : F)) (u8f (.index (.var "word") 2))))
    (.binary .mul (.literal (16777216 : F)) (u8f (.index (.var "word") 3)))

private def u32FromFieldsBody : Aiur.Generic.Expr F :=
  .letValue (.tuple [.bind "b0", .bind "b1"])
    (.call "UInt8::from_fields" (some []) [.index (.var "raw") 0, .index (.var "raw") 1]) <|
  .letValue (.tuple [.bind "b2", .bind "b3"])
    (.call "UInt8::from_fields" (some []) [.index (.var "raw") 2, .index (.var "raw") 3]) <|
  .array [.var "b0", .var "b1", .var "b2", .var "b3"]

private def u32WordFieldsExpr (v : String) : Aiur.Generic.Expr F :=
  .array [u8f (.index (.var v) 0), u8f (.index (.var v) 1),
          u8f (.index (.var v) 2), u8f (.index (.var v) 3)]

private def u32AddBody : Aiur.Generic.Expr F :=
  .letValue (.bind "raw")
    (.hint (.array .field 4) (.tuple [u32WordFieldsExpr "a", u32WordFieldsExpr "b"]) "u32.add") <|
  .letValue (.bind "result") (.call "UInt32::from_fields" (some []) [.var "raw"]) <|
  .letValue (.bind "carry")
    (.binary .div
      (.binary .sub
        (.binary .add (.call "UInt32::compact" (some []) [.var "a"])
                      (.call "UInt32::compact" (some []) [.var "b"]))
        (.call "UInt32::compact" (some []) [.var "result"]))
      (.literal (4294967296 : F))) <|
  .letValue .wildcard
    (.builtin (.assertEq { message := some "u32 add carry", runtimeCheck := false })
      [.binary .mul (.var "carry") (.binary .sub (.var "carry") (.literal (1 : F))),
       .literal (0 : F)]) <|
  .var "result"

private def u32Add3Body : Aiur.Generic.Expr F :=
  .letValue (.bind "raw")
    (.hint (.array .field 4)
      (.tuple [u32WordFieldsExpr "a", u32WordFieldsExpr "b", u32WordFieldsExpr "c"]) "u32.add3") <|
  .letValue (.bind "result") (.call "UInt32::from_fields" (some []) [.var "raw"]) <|
  .letValue (.bind "carry")
    (.binary .div
      (.binary .sub
        (.binary .add
          (.binary .add (.call "UInt32::compact" (some []) [.var "a"])
                        (.call "UInt32::compact" (some []) [.var "b"]))
          (.call "UInt32::compact" (some []) [.var "c"]))
        (.call "UInt32::compact" (some []) [.var "result"]))
      (.literal (4294967296 : F))) <|
  .letValue .wildcard
    (.builtin (.assertEq { message := some "u32 add3 carry", runtimeCheck := false })
      [.binary .mul
         (.binary .mul (.var "carry") (.binary .sub (.var "carry") (.literal (1 : F))))
         (.binary .sub (.var "carry") (.literal (2 : F))),
       .literal (0 : F)]) <|
  .var "result"

private def u32XorBody : Aiur.Generic.Expr F :=
  .array
    [.call "UInt8::xor" (some []) [.index (.var "a") 0, .index (.var "b") 0],
     .call "UInt8::xor" (some []) [.index (.var "a") 1, .index (.var "b") 1],
     .call "UInt8::xor" (some []) [.index (.var "a") 2, .index (.var "b") 2],
     .call "UInt8::xor" (some []) [.index (.var "a") 3, .index (.var "b") 3]]

private def u32Rotr8Body : Aiur.Generic.Expr F :=
  .array [.index (.var "a") 1, .index (.var "a") 2, .index (.var "a") 3, .index (.var "a") 0]

private def u32Rotr16Body : Aiur.Generic.Expr F :=
  .array [.index (.var "a") 2, .index (.var "a") 3, .index (.var "a") 0, .index (.var "a") 1]

private def u32XorRotr7Body : Aiur.Generic.Expr F :=
  .letValue (.bind "p0") (.call "UInt8::xor_split7" (some []) [.index (.var "a") 0, .index (.var "b") 0]) <|
  .letValue (.bind "p1") (.call "UInt8::xor_split7" (some []) [.index (.var "a") 1, .index (.var "b") 1]) <|
  .letValue (.bind "p2") (.call "UInt8::xor_split7" (some []) [.index (.var "a") 2, .index (.var "b") 2]) <|
  .letValue (.bind "p3") (.call "UInt8::xor_split7" (some []) [.index (.var "a") 3, .index (.var "b") 3]) <|
  .array
    [.call "UInt8::join7" (some []) [.var "p0", .var "p1"],
     .call "UInt8::join7" (some []) [.var "p1", .var "p2"],
     .call "UInt8::join7" (some []) [.var "p2", .var "p3"],
     .call "UInt8::join7" (some []) [.var "p3", .var "p0"]]

private def u32XorRotr12Body : Aiur.Generic.Expr F :=
  .letValue (.bind "p0") (.call "UInt8::xor_split4" (some []) [.index (.var "a") 0, .index (.var "b") 0]) <|
  .letValue (.bind "p1") (.call "UInt8::xor_split4" (some []) [.index (.var "a") 1, .index (.var "b") 1]) <|
  .letValue (.bind "p2") (.call "UInt8::xor_split4" (some []) [.index (.var "a") 2, .index (.var "b") 2]) <|
  .letValue (.bind "p3") (.call "UInt8::xor_split4" (some []) [.index (.var "a") 3, .index (.var "b") 3]) <|
  .array
    [.call "UInt8::join4" (some []) [.var "p1", .var "p2"],
     .call "UInt8::join4" (some []) [.var "p2", .var "p3"],
     .call "UInt8::join4" (some []) [.var "p3", .var "p0"],
     .call "UInt8::join4" (some []) [.var "p0", .var "p1"]]

private def u32Add3XorRotrBody (o0 o1 o2 o3 : String) : Aiur.Generic.Expr F :=
  .letValue (.bind "raw")
    (.hint (.array .field 4)
      (.tuple [u32WordFieldsExpr "a", u32WordFieldsExpr "b", u32WordFieldsExpr "c"]) "u32.add3") <|
  .letValue (.tuple [.bind "x0", .bind "r0"])
    (.call "UInt8::xor_check_right" (some []) [.index (.var "d") 0, .index (.var "raw") 0]) <|
  .letValue (.tuple [.bind "x1", .bind "r1"])
    (.call "UInt8::xor_check_right" (some []) [.index (.var "d") 1, .index (.var "raw") 1]) <|
  .letValue (.tuple [.bind "x2", .bind "r2"])
    (.call "UInt8::xor_check_right" (some []) [.index (.var "d") 2, .index (.var "raw") 2]) <|
  .letValue (.tuple [.bind "x3", .bind "r3"])
    (.call "UInt8::xor_check_right" (some []) [.index (.var "d") 3, .index (.var "raw") 3]) <|
  .letValue (.bind "result") (.array [.var "r0", .var "r1", .var "r2", .var "r3"]) <|
  .letValue (.bind "carry")
    (.binary .div
      (.binary .sub
        (.binary .add
          (.binary .add (.call "UInt32::compact" (some []) [.var "a"])
                        (.call "UInt32::compact" (some []) [.var "b"]))
          (.call "UInt32::compact" (some []) [.var "c"]))
        (.call "UInt32::compact" (some []) [.var "result"]))
      (.literal (4294967296 : F))) <|
  .letValue .wildcard
    (.builtin (.assertEq { message := some "u32 add3 carry", runtimeCheck := false })
      [.binary .mul
         (.binary .mul (.var "carry") (.binary .sub (.var "carry") (.literal (1 : F))))
         (.binary .sub (.var "carry") (.literal (2 : F))),
       .literal (0 : F)]) <|
  .tuple [.var "result", .array [.var o0, .var o1, .var o2, .var o3]]

private def u32Add3XorRotr16Body : Aiur.Generic.Expr F :=
  u32Add3XorRotrBody "x2" "x3" "x0" "x1"

private def u32Add3XorRotr8Body : Aiur.Generic.Expr F :=
  u32Add3XorRotrBody "x1" "x2" "x3" "x0"

private def u32AddXorRotr12Body : Aiur.Generic.Expr F :=
  .letValue (.bind "raw")
    (.hint (.array .field 4) (.tuple [u32WordFieldsExpr "c", u32WordFieldsExpr "d"]) "u32.add") <|
  .letValue (.tuple [.bind "p0", .bind "r0"])
    (.call "UInt8::xor_split4_check_right" (some []) [.index (.var "b") 0, .index (.var "raw") 0]) <|
  .letValue (.tuple [.bind "p1", .bind "r1"])
    (.call "UInt8::xor_split4_check_right" (some []) [.index (.var "b") 1, .index (.var "raw") 1]) <|
  .letValue (.tuple [.bind "p2", .bind "r2"])
    (.call "UInt8::xor_split4_check_right" (some []) [.index (.var "b") 2, .index (.var "raw") 2]) <|
  .letValue (.tuple [.bind "p3", .bind "r3"])
    (.call "UInt8::xor_split4_check_right" (some []) [.index (.var "b") 3, .index (.var "raw") 3]) <|
  .letValue (.bind "result") (.array [.var "r0", .var "r1", .var "r2", .var "r3"]) <|
  .letValue (.bind "carry")
    (.binary .div
      (.binary .sub
        (.binary .add (.call "UInt32::compact" (some []) [.var "c"])
                      (.call "UInt32::compact" (some []) [.var "d"]))
        (.call "UInt32::compact" (some []) [.var "result"]))
      (.literal (4294967296 : F))) <|
  .letValue .wildcard
    (.builtin (.assertEq { message := some "u32 add carry", runtimeCheck := false })
      [.binary .mul (.var "carry") (.binary .sub (.var "carry") (.literal (1 : F))),
       .literal (0 : F)]) <|
  .tuple [.var "result",
    .array
      [.call "UInt8::join4" (some []) [.var "p1", .var "p2"],
       .call "UInt8::join4" (some []) [.var "p2", .var "p3"],
       .call "UInt8::join4" (some []) [.var "p3", .var "p0"],
       .call "UInt8::join4" (some []) [.var "p0", .var "p1"]]]

private def u32AddXorRotr7Body : Aiur.Generic.Expr F :=
  .letValue (.bind "raw")
    (.hint (.array .field 4) (.tuple [u32WordFieldsExpr "c", u32WordFieldsExpr "d"]) "u32.add") <|
  .letValue (.tuple [.bind "p0", .bind "r0"])
    (.call "UInt8::xor_split7_check_right" (some []) [.index (.var "b") 0, .index (.var "raw") 0]) <|
  .letValue (.tuple [.bind "p1", .bind "r1"])
    (.call "UInt8::xor_split7_check_right" (some []) [.index (.var "b") 1, .index (.var "raw") 1]) <|
  .letValue (.tuple [.bind "p2", .bind "r2"])
    (.call "UInt8::xor_split7_check_right" (some []) [.index (.var "b") 2, .index (.var "raw") 2]) <|
  .letValue (.tuple [.bind "p3", .bind "r3"])
    (.call "UInt8::xor_split7_check_right" (some []) [.index (.var "b") 3, .index (.var "raw") 3]) <|
  .letValue (.bind "result") (.array [.var "r0", .var "r1", .var "r2", .var "r3"]) <|
  .letValue (.bind "carry")
    (.binary .div
      (.binary .sub
        (.binary .add (.call "UInt32::compact" (some []) [.var "c"])
                      (.call "UInt32::compact" (some []) [.var "d"]))
        (.call "UInt32::compact" (some []) [.var "result"]))
      (.literal (4294967296 : F))) <|
  .letValue .wildcard
    (.builtin (.assertEq { message := some "u32 add carry", runtimeCheck := false })
      [.binary .mul (.var "carry") (.binary .sub (.var "carry") (.literal (1 : F))),
       .literal (0 : F)]) <|
  .tuple [.var "result",
    .array
      [.call "UInt8::join7" (some []) [.var "p0", .var "p1"],
       .call "UInt8::join7" (some []) [.var "p1", .var "p2"],
       .call "UInt8::join7" (some []) [.var "p2", .var "p3"],
       .call "UInt8::join7" (some []) [.var "p3", .var "p0"]]]

private def u64IsZeroBody : Aiur.Generic.Expr F :=
  .matchValue (.var "x")
    [(.array (List.replicate 8 (.global "UInt8::BYTE_0" (some .field))), .literal (1 : F)),
     (.wildcard, .literal (0 : F))]

private def wrappingSuccArm (i : Nat) : Aiur.Generic.Expr F :=
  .array ((List.range 8).map fun j =>
    if j < i then gByte 0
    else if j == i then
      .call "UInt8::from_field" (some []) [.binary .add (u8f (.var s!"b{i}")) (.literal (1 : F))]
    else .var s!"b{j}")

private def wrappingSuccMatch : Nat → Aiur.Generic.Expr F
  | 0 => .array (List.replicate 8 (gByte 0))
  | k + 1 =>
    let idx := 8 - (k + 1)
    .matchValue (u8f (.var s!"b{idx}"))
      [(.literal (255 : F), wrappingSuccMatch k),
       (.wildcard, wrappingSuccArm idx)]

private def u64WrappingSuccBody : Aiur.Generic.Expr F :=
  .letValue (.array [.bind "b0", .bind "b1", .bind "b2", .bind "b3",
                     .bind "b4", .bind "b5", .bind "b6", .bind "b7"]) (.var "bytes")
    (wrappingSuccMatch 8)

private def fieldsIsZeroBody : Aiur.Generic.Expr F :=
  .matchValue (.var "x") [(.literal (0 : F), .literal (1 : F)), (.wildcard, .literal (0 : F))]

private def blake3IvBody : Aiur.Generic.Expr F :=
  .array (ivWordBytes.map fun (a, b, c, d) =>
    .call "UInt32::from_bytes" (some []) [.array [gByte a, gByte b, gByte c, gByte d]])

private def blake3GFunctionBody : Aiur.Generic.Expr F :=
  .letValue (.tuple [.bind "a", .bind "d"])
    (.call "UInt32::add3_xor_rotr16" (some []) [.var "a", .var "b", .var "x", .var "d"]) <|
  .letValue (.tuple [.bind "c", .bind "b"])
    (.call "UInt32::add_xor_rotr12" (some []) [.var "c", .var "d", .var "b"]) <|
  .letValue (.tuple [.bind "a", .bind "d"])
    (.call "UInt32::add3_xor_rotr8" (some []) [.var "a", .var "b", .var "y", .var "d"]) <|
  .letValue (.tuple [.bind "c", .bind "b"])
    (.call "UInt32::add_xor_rotr7" (some []) [.var "c", .var "d", .var "b"]) <|
  .array [.var "a", .var "b", .var "c", .var "d"]

/-- One `g` step inside `Blake3::compress_inner_j`. -/
def gStep (a b c d : Fin 16) (jx jy : Nat) (rest : Aiur.Generic.Expr F) : Aiur.Generic.Expr F :=
  .letValue (.array [.bind "a", .bind "b", .bind "c", .bind "d"])
    (.call "Blake3::g_function" (some [])
      [.index (.var "state") a.val, .index (.var "state") b.val,
       .index (.var "state") c.val, .index (.var "state") d.val,
       .index (.var "state") (16 + jx), .index (.var "state") (16 + jy)]) <|
  .letValue (.bind "state") (.update [[.index a.val 32]] [.var "state", .var "a"]) <|
  .letValue (.bind "state") (.update [[.index b.val 32]] [.var "state", .var "b"]) <|
  .letValue (.bind "state") (.update [[.index c.val 32]] [.var "state", .var "c"]) <|
  .letValue (.bind "state") (.update [[.index d.val 32]] [.var "state", .var "d"]) <|
  rest

private def blake3CijBody : Aiur.Generic.Expr F :=
  gStep 0 4 8 12 0 1 <|
  gStep 1 5 9 13 2 3 <|
  gStep 2 6 10 14 4 5 <|
  gStep 3 7 11 15 6 7 <|
  gStep 0 5 10 15 8 9 <|
  gStep 1 6 11 12 10 11 <|
  gStep 2 7 8 13 12 13 <|
  gStep 3 4 9 14 14 15 <|
  .var "state"

/-- The 32 word indices emitted by `Blake3::permute_state`. -/
private def permuteStateIndices : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
   18, 22, 19, 26, 23, 16, 20, 29, 17, 27, 28, 21, 25, 30, 31, 24]

private def blake3PermuteStateBody : Aiur.Generic.Expr F :=
  .array (permuteStateIndices.map fun i => .index (.var "state") i)

private def blake3CompressInitBody : Aiur.Generic.Expr F :=
  .call "Blake3::compress" (some [])
    [.var "chaining_value", .var "block_words", .var "counter", .var "block_len", .var "flags"]

/-- The 16 message-word permutation index pairs `(dst_slot, src_slot)` in BLAKE3. -/
def permutePairs : List (Fin 16 × Fin 16) :=
  [(0, 2), (1, 6), (2, 3), (3, 10), (4, 7), (5, 0), (6, 4), (7, 13),
   (8, 1), (9, 11), (10, 12), (11, 5), (12, 9), (13, 14), (14, 15), (15, 8)]

private def finalizeOutputsExpr : Nat → Aiur.Generic.Expr F
  | 0 => .array ((List.range 8).map fun i => .var s!"output{i}")
  | k + 1 =>
    let idx := 8 - (k + 1)
    .letValue (.bind s!"output{idx}")
      (.call "UInt32::xor" (some []) [.index (.var "s7") idx, .index (.var "s7") (idx + 8)])
      (finalizeOutputsExpr k)

private def blake3CompressBody : Aiur.Generic.Expr F :=
  .letValue (.bind "IV") (.call "Blake3::iv" (some []) []) <|
  .letValue (.bind "IV0") (.index (.var "IV") 0) <|
  .letValue (.bind "IV1") (.index (.var "IV") 1) <|
  .letValue (.bind "IV2") (.index (.var "IV") 2) <|
  .letValue (.bind "IV3") (.index (.var "IV") 3) <|
  .letValue (.bind "counter_low")
    (.call "UInt32::from_bytes" (some []) [.slice (.var "counter") 0 (some 4)]) <|
  .letValue (.bind "counter_high")
    (.call "UInt32::from_bytes" (some []) [.slice (.var "counter") 4 (some 8)]) <|
  .letValue (.bind "block_len_u32")
    (.call "UInt32::from_bytes" (some [])
      [.array [.call "UInt8::from_field" (some []) [.var "block_len"], gByte 0, gByte 0, gByte 0]]) <|
  .letValue (.bind "flags_u32")
    (.call "UInt32::from_bytes" (some [])
      [.array [.call "UInt8::from_field" (some []) [.var "flags"], gByte 0, gByte 0, gByte 0]]) <|
  .letValue (.bind "s0")
    (.builtin (.ascribe (.array (.array .field 4) 32))
      [.array
        ((List.range 8).map (fun i => .index (.var "chaining_value") i) ++
         [.var "IV0", .var "IV1", .var "IV2", .var "IV3",
          .var "counter_low", .var "counter_high", .var "block_len_u32", .var "flags_u32"] ++
         (List.range 16).map (fun i => .index (.var "block_words") i))]) <|
  .letValue (.bind "s1")
    (.call "Blake3::permute_state" (some []) [.call "Blake3::compress_inner_j" (some []) [.var "s0"]]) <|
  .letValue (.bind "s2")
    (.call "Blake3::permute_state" (some []) [.call "Blake3::compress_inner_j" (some []) [.var "s1"]]) <|
  .letValue (.bind "s3")
    (.call "Blake3::permute_state" (some []) [.call "Blake3::compress_inner_j" (some []) [.var "s2"]]) <|
  .letValue (.bind "s4")
    (.call "Blake3::permute_state" (some []) [.call "Blake3::compress_inner_j" (some []) [.var "s3"]]) <|
  .letValue (.bind "s5")
    (.call "Blake3::permute_state" (some []) [.call "Blake3::compress_inner_j" (some []) [.var "s4"]]) <|
  .letValue (.bind "s6")
    (.call "Blake3::permute_state" (some []) [.call "Blake3::compress_inner_j" (some []) [.var "s5"]]) <|
  .letValue (.bind "s7")
    (.call "Blake3::compress_inner_j" (some []) [.var "s6"]) <|
  finalizeOutputsExpr 8

/-- The 64 byte binder names `b0 .. b63` used in `Blake3::take_block` and `bytes_to_block`. -/
def bNames : List String := (List.range 64).map fun i => s!"b{i}"

/-- Reversed byte binder names `b63 .. b0`. -/
def bNamesRev : List String := bNames.reverse

private def fbCalls : List String → List (Aiur.Generic.Expr F)
  | a :: b :: c :: d :: rest =>
    .call "UInt32::from_bytes" (some []) [.array [.var a, .var b, .var c, .var d]] :: fbCalls rest
  | _ => []

private def nilPat : Aiur.Generic.Pattern F :=
  .construct (.named "Lists::Node" [.field]) "Nil" []

private def consPat (b l : String) : Aiur.Generic.Pattern F :=
  .construct (.named "Lists::Node" [.field]) "Cons" [.bind b, .bind l]

private def conswPat (b : String) : Aiur.Generic.Pattern F :=
  .construct (.named "Lists::Node" [.field]) "Cons" [.bind b, .wildcard]

private def tbFull : Aiur.Generic.Expr F :=
  .construct "Blake3::BlockRead" (some []) "Full" [.array (fbCalls bNames), .var "l"]

private def tbFrom : List String → String → Aiur.Generic.Expr F
  | [], _ => tbFull
  | b :: bs, scr =>
    .matchValue (.load (.var scr))
      [(nilPat, .construct "Blake3::BlockRead" (some []) "Short" []),
       (consPat b "l", tbFrom bs "l")]

private def blake3TakeBlockBody : Aiur.Generic.Expr F := tbFrom bNames "input"

private def bbFrom : List String → String → Aiur.Generic.Expr F
  | [], _ => .array (fbCalls bNames)
  | b :: bs, scr =>
    match bs with
    | [] => .letValue (conswPat b) (.load (.var scr)) (.array (fbCalls bNames))
    | _ :: _ => .letValue (consPat b "l") (.load (.var scr)) (bbFrom bs "l")

private def blake3BytesToBlockBody : Aiur.Generic.Expr F := bbFrom bNamesRev "byte_acc"

private def blake3PadBlockBody : Aiur.Generic.Expr F :=
  .matchValue (.var "n")
    [(.literal (0 : F), .var "acc"),
     (.wildcard,
       .call "Blake3::pad_block" (some [])
         [.store (.construct "Lists::Node" (some [.field]) "Cons" [gByte 0, .var "acc"]),
          .binary .sub (.var "n") (.literal (1 : F))])]

private def blake3FinishArm1 : Aiur.Generic.Expr F :=
  .matchValue (.load (.var "chunk_count"))
    [(.array (List.replicate 8 (.global "UInt8::BYTE_0" (some .field))),
       .letValue (.bind "flags")
         (.binary .add (.binary .add (.var "ROOT") (.var "CHUNK_START")) (.var "CHUNK_END"))
         (.store (.construct "Blake3::LayerNode" (some []) "Push"
           [.var "layer",
            .call "Blake3::compress_init" (some [])
              [.load (.var "block_digest"),
               .repeat (.global "UInt32::ZERO" (some (.array .field 4))) 16,
               .load (.var "chunk_count"), .literal (0 : F), .var "flags"]]))),
     (.wildcard, .var "layer")]

private def blake3FinishArm2 : Aiur.Generic.Expr F :=
  .store (.construct "Blake3::LayerNode" (some []) "Push"
    [.var "layer", .load (.var "block_digest")])

private def blake3FinishArm3 : Aiur.Generic.Expr F :=
  .letValue (.bind "flags")
    (.binary .add
      (.binary .add (.var "CHUNK_END")
        (.binary .mul (.call "UInt64::is_zero" (some []) [.load (.var "chunk_count")]) (.var "ROOT")))
      (.binary .mul
        (.call "Fields::is_zero" (some []) [.binary .sub (.var "chunk_index") (.var "block_index")])
        (.var "CHUNK_START"))) <|
  .letValue (.bind "block")
    (.call "Blake3::bytes_to_block" (some [])
      [.call "Blake3::pad_block" (some [])
        [.var "byte_acc", .binary .sub (.literal (64 : F)) (.var "block_index")]]) <|
  .store (.construct "Blake3::LayerNode" (some []) "Push"
    [.var "layer",
     .call "Blake3::compress_init" (some [])
       [.load (.var "block_digest"), .var "block", .load (.var "chunk_count"),
        .var "block_index", .var "flags"]])

private def blake3FinishBody : Aiur.Generic.Expr F :=
  .letValue (.bind "CHUNK_START") (.literal (1 : F)) <|
  .letValue (.bind "CHUNK_END") (.literal (2 : F)) <|
  .letValue (.bind "ROOT") (.literal (8 : F)) <|
  .matchValue (.tuple [.var "block_index", .var "chunk_index"])
    [(.tuple [.literal (0 : F), .literal (0 : F)], blake3FinishArm1),
     (.tuple [.literal (0 : F), .wildcard], blake3FinishArm2),
     (.tuple [.wildcard, .wildcard], blake3FinishArm3)]

private def blake3CompressChunksBody : Aiur.Generic.Expr F :=
  .matchValue (.load (.var "input"))
    [(nilPat,
       .call "Blake3::finish" (some [])
         [.var "byte_acc", .var "block_index", .var "chunk_index",
          .var "chunk_count", .var "block_digest", .var "layer"]),
     (consPat "head" "input",
       .letValue (.bind "byte_acc")
         (.store (.construct "Lists::Node" (some [.field]) "Cons" [.var "head", .var "byte_acc"])) <|
       .matchValue (.var "block_index")
         [(.literal (63 : F),
            .call "Blake3::compress_block" (some [])
              [.var "input", .var "byte_acc", .var "chunk_index",
               .var "chunk_count", .var "block_digest", .var "layer"]),
          (.wildcard,
            .call "Blake3::compress_chunks" (some [])
              [.var "input", .var "byte_acc",
               .binary .add (.var "block_index") (.literal (1 : F)),
               .binary .add (.var "chunk_index") (.literal (1 : F)),
               .var "chunk_count", .var "block_digest", .var "layer"])])]

private def blake3HashBlocksBody : Aiur.Generic.Expr F :=
  .matchValue (.call "Blake3::take_block" (some []) [.var "input"])
    [(.construct (.named "Blake3::BlockRead" []) "Short" [],
       .call "Blake3::compress_chunks" (some [])
         [.var "input",
          .store (.construct "Lists::Node" (some [.field]) "Nil" []),
          .literal (0 : F),
          .binary .mul (.literal (64 : F)) (.var "block_no"),
          .var "chunk_count", .var "cv", .var "layer"]),
     (.construct (.named "Blake3::BlockRead" []) "Full" [.bind "block", .bind "rest"],
       .letValue (.bind "CHUNK_START") (.literal (1 : F)) <|
       .letValue (.bind "CHUNK_END") (.literal (2 : F)) <|
       .letValue (.bind "ROOT") (.literal (8 : F)) <|
       .letValue (.bind "empty")
         (.matchValue (.load (.var "rest"))
           [(nilPat, .literal (1 : F)), (.wildcard, .literal (0 : F))]) <|
       .letValue (.bind "at15")
         (.call "Fields::is_zero" (some []) [.binary .sub (.var "block_no") (.literal (15 : F))]) <|
       .letValue (.bind "start_flag")
         (.call "Fields::is_zero" (some []) [.var "block_no"]) <|
       .letValue (.bind "end_flag")
         (.binary .sub (.binary .add (.var "empty") (.var "at15"))
                       (.binary .mul (.var "empty") (.var "at15"))) <|
       .letValue (.bind "root_flag")
         (.binary .mul (.var "empty")
           (.call "UInt64::is_zero" (some []) [.load (.var "chunk_count")])) <|
       .letValue (.bind "flags")
         (.binary .add
           (.binary .add (.binary .mul (.var "CHUNK_START") (.var "start_flag"))
                         (.binary .mul (.var "CHUNK_END") (.var "end_flag")))
           (.binary .mul (.var "ROOT") (.var "root_flag"))) <|
       .letValue (.bind "digest")
         (.call "Blake3::compress_init" (some [])
           [.load (.var "cv"), .var "block", .load (.var "chunk_count"),
            .literal (64 : F), .var "flags"]) <|
       .matchValue (.tuple [.var "empty", .var "at15"])
         [(.tuple [.literal (1 : F), .wildcard],
            .store (.construct "Blake3::LayerNode" (some []) "Push" [.var "layer", .var "digest"])),
          (.tuple [.wildcard, .literal (1 : F)],
            .letValue (.bind "IV") (.call "Blake3::iv" (some []) []) <|
            .call "Blake3::hash_blocks" (some [])
              [.var "rest", .literal (0 : F),
               .store (.call "UInt64::wrapping_succ" (some []) [.load (.var "chunk_count")]),
               .store (.var "IV"),
               .store (.construct "Blake3::LayerNode" (some []) "Push" [.var "layer", .var "digest"])]),
          (.tuple [.wildcard, .wildcard],
            .call "Blake3::hash_blocks" (some [])
              [.var "rest",
               .binary .add (.var "block_no") (.literal (1 : F)),
               .var "chunk_count",
               .store (.var "digest"),
               .var "layer"])])]

private def blake3NextLayerBody : Aiur.Generic.Expr F :=
  .matchValue (.load (.var "layer"))
    [(.construct (.named "Blake3::LayerNode" []) "Nil" [],
       .tuple [.construct "Blake3::MaybeDigest" (some []) "Some" [.var "digest"], .var "layer"]),
     (.construct (.named "Blake3::LayerNode" []) "Push" [.bind "layer", .bind "other"],
       .letValue (.tuple [.bind "last", .bind "new_layer"])
         (.call "Blake3::next_layer" (some []) [.var "layer", .var "other", .literal (0 : F)]) <|
       .matchValue (.var "last")
         [(.construct (.named "Blake3::MaybeDigest" []) "None" [],
            .tuple [.construct "Blake3::MaybeDigest" (some []) "Some" [.var "digest"], .var "new_layer"]),
          (.construct (.named "Blake3::MaybeDigest" []) "Some" [.bind "last"],
            .letValue (.bind "PARENT") (.literal (4 : F)) <|
            .letValue (.bind "ROOT") (.literal (8 : F)) <|
            .letValue (.bind "IV") (.call "Blake3::iv" (some []) []) <|
            .letValue (.array [.bind "x0", .bind "x1", .bind "x2", .bind "x3",
                               .bind "x4", .bind "x5", .bind "x6", .bind "x7"]) (.var "last") <|
            .letValue (.array [.bind "x8", .bind "x9", .bind "x10", .bind "x11",
                               .bind "x12", .bind "x13", .bind "x14", .bind "x15"]) (.var "digest") <|
            .letValue (.bind "blocks")
              (.array ((List.range 16).map fun i => .var s!"x{i}")) <|
            .matchValue (.load (.var "new_layer"))
              [(.construct (.named "Blake3::LayerNode" []) "Nil" [],
                 .letValue (.bind "flags")
                   (.binary .add (.var "PARENT") (.binary .mul (.var "ROOT") (.var "root"))) <|
                 .letValue (.bind "digest")
                   (.call "Blake3::compress_init" (some [])
                     [.var "IV", .var "blocks", .repeat (gByte 0) 8, .literal (64 : F), .var "flags"]) <|
                 .tuple [.construct "Blake3::MaybeDigest" (some []) "None" [],
                         .store (.construct "Blake3::LayerNode" (some []) "Push"
                           [.var "new_layer", .var "digest"])]),
               (.wildcard,
                 .letValue (.bind "flags") (.var "PARENT") <|
                 .letValue (.bind "digest")
                   (.call "Blake3::compress_init" (some [])
                     [.var "IV", .var "blocks", .repeat (gByte 0) 8, .literal (64 : F), .var "flags"]) <|
                 .tuple [.construct "Blake3::MaybeDigest" (some []) "None" [],
                         .store (.construct "Blake3::LayerNode" (some []) "Push"
                           [.var "new_layer", .var "digest"])])])])]

private def blake3CompressLayerBody : Aiur.Generic.Expr F :=
  .letValue (.construct (.named "Blake3::LayerNode" []) "Push" [.bind "rest", .bind "digest"])
    (.load (.var "layer")) <|
  .matchValue (.load (.var "rest"))
    [(.construct (.named "Blake3::LayerNode" []) "Nil" [], .var "digest"),
     (.wildcard,
       .letValue (.tuple [.bind "last", .bind "new_merkle"])
         (.call "Blake3::next_layer" (some []) [.var "rest", .var "digest", .literal (1 : F)]) <|
       .matchValue (.var "last")
         [(.construct (.named "Blake3::MaybeDigest" []) "None" [],
            .call "Blake3::compress_layer" (some []) [.var "new_merkle"]),
          (.construct (.named "Blake3::MaybeDigest" []) "Some" [.bind "last"],
            .call "Blake3::compress_layer" (some [])
              [.store (.construct "Blake3::LayerNode" (some []) "Push"
                [.var "new_merkle", .var "last"])])])]

private def blake3HashBody : Aiur.Generic.Expr F :=
  .letValue (.bind "IV") (.call "Blake3::iv" (some []) []) <|
  .call "Blake3::compress_layer" (some [])
    [.call "Blake3::hash_blocks" (some [])
      [.var "input", .literal (0 : F),
       .store (.repeat (gByte 0) 8),
       .store (.var "IV"),
       .store (.construct "Blake3::LayerNode" (some []) "Nil" [])]]

private def digestBytesGo : Nat → Aiur.Generic.Expr F
  | 0 => .array ((List.range 32).map fun i => .index (.var s!"b{i / 4}") (i % 4))
  | k + 1 =>
    let idx := 8 - (k + 1)
    .letValue (.bind s!"b{idx}")
      (.call "UInt32::to_bytes" (some []) [.index (.var "digest") idx])
      (digestBytesGo k)

private def blake3DigestBytesBody : Aiur.Generic.Expr F := digestBytesGo 8

private def blake3AddressToFieldsBody : Aiur.Generic.Expr F :=
  .array ((List.range 32).map fun i => u8f (.index (.var "bytes") i))

private def addrFromFieldsGo : Nat → Aiur.Generic.Expr F
  | 0 => .array ((List.range 32).map fun i => .var s!"b{i}")
  | k + 1 =>
    let idx := 16 - (k + 1)
    let i0 := 2 * idx
    let i1 := 2 * idx + 1
    .letValue (.tuple [.bind s!"b{i0}", .bind s!"b{i1}"])
      (.call "UInt8::from_fields" (some []) [.index (.var "raw") i0, .index (.var "raw") i1])
      (addrFromFieldsGo k)

private def blake3AddressFromFieldsBody : Aiur.Generic.Expr F := addrFromFieldsGo 16

private def blake3VerifyBytesAgainstBody : Aiur.Generic.Expr F :=
  .letValue (.bind "h") (.call "Blake3::hash" (some []) [.var "bytes"]) <|
  .letValue .wildcard
    (.builtin (.assertEq
      { message := some "hash of the supplied bytes != the address they were fetched under",
        runtimeCheck := true })
      [.call "Blake3::address_to_fields" (some [])
         [.call "Blake3::digest_bytes" (some []) [.var "h"]],
       .call "Blake3::address_to_fields" (some []) [.var "expected"]]) <|
  .tuple []

private def blake3BytesToAddrBody : Aiur.Generic.Expr F :=
  .letValue (.bind "h") (.call "Blake3::hash" (some []) [.var "bytes"]) <|
  .store (.call "Blake3::digest_bytes" (some []) [.var "h"])

private def blake3PackWordBody : Aiur.Generic.Expr F :=
  .call "UInt32::compact_field" (some []) [.call "UInt32::compact" (some []) [.var "w"]]

private def blake3PackDigestBody : Aiur.Generic.Expr F :=
  .array ((List.range 8).map fun i =>
    .call "Blake3::pack_word" (some []) [.index (.var "h") i])

/-- World hypothesis for a Formal Aiur world containing `Aiur.Library.Blake3`
(with its `UInt8`, `UInt32`, `UInt64`, and `Fields` dependencies). -/
structure Blake3LibraryWorld (world : World F) : Prop where
  maps : Blake3MapSpec world
  constDepth_pos : 0 < world.constDepth
  const_bytes : ∀ n ∈ ivByteNums, world.constant s!"UInt8::BYTE_{n}" .field = .ok (.literal (n : F))
  const_u32_zero : world.constant "UInt32::ZERO" (.array .field 4) =
    .ok (.repeat (.global "UInt8::BYTE_0" (some .field)) 4)
  u8_to_field : WorldHasFn world "UInt8::to_field" ["byte"] u8ToFieldBody
  u8_from_fields : WorldHasFn world "UInt8::from_fields" ["a", "b"] u8FromFieldsBody
  u8_xor : WorldHasFn world "UInt8::xor" ["a", "b"] u8XorBody
  u8_xor_split4 : WorldHasFn world "UInt8::xor_split4" ["a", "b"] u8XorSplit4Body
  u8_xor_split7 : WorldHasFn world "UInt8::xor_split7" ["a", "b"] u8XorSplit7Body
  u8_xor_check_right : WorldHasFn world "UInt8::xor_check_right" ["a", "b"] u8XorCheckRightBody
  u8_xor_split4_check_right : WorldHasFn world "UInt8::xor_split4_check_right" ["a", "b"] u8XorSplit4CheckRightBody
  u8_xor_split7_check_right : WorldHasFn world "UInt8::xor_split7_check_right" ["a", "b"] u8XorSplit7CheckRightBody
  u8_join4 : WorldHasFn world "UInt8::join4" ["high", "low"] u8JoinBody
  u8_join7 : WorldHasFn world "UInt8::join7" ["high", "low"] u8JoinBody
  u32_from_bytes : WorldHasFn world "UInt32::from_bytes" ["bytes"] u32FromBytesBody
  u32_to_bytes : WorldHasFn world "UInt32::to_bytes" ["word"] u32ToBytesBody
  u32_compact_field : WorldHasFn world "UInt32::compact_field" ["word"] u32CompactFieldBody
  u32_compact : WorldHasFn world "UInt32::compact" ["word"] u32CompactBody
  u32_from_fields : WorldHasFn world "UInt32::from_fields" ["raw"] u32FromFieldsBody
  u32_add : WorldHasFn world "UInt32::add" ["a", "b"] u32AddBody
  u32_add3 : WorldHasFn world "UInt32::add3" ["a", "b", "c"] u32Add3Body
  u32_xor : WorldHasFn world "UInt32::xor" ["a", "b"] u32XorBody
  u32_rotr8 : WorldHasFn world "UInt32::rotr8" ["a"] u32Rotr8Body
  u32_rotr16 : WorldHasFn world "UInt32::rotr16" ["a"] u32Rotr16Body
  u32_xor_rotr7 : WorldHasFn world "UInt32::xor_rotr7" ["a", "b"] u32XorRotr7Body
  u32_xor_rotr12 : WorldHasFn world "UInt32::xor_rotr12" ["a", "b"] u32XorRotr12Body
  u32_add3_xor_rotr16 : WorldHasFn world "UInt32::add3_xor_rotr16" ["a", "b", "c", "d"] u32Add3XorRotr16Body
  u32_add3_xor_rotr8 : WorldHasFn world "UInt32::add3_xor_rotr8" ["a", "b", "c", "d"] u32Add3XorRotr8Body
  u32_add_xor_rotr12 : WorldHasFn world "UInt32::add_xor_rotr12" ["c", "d", "b"] u32AddXorRotr12Body
  u32_add_xor_rotr7 : WorldHasFn world "UInt32::add_xor_rotr7" ["c", "d", "b"] u32AddXorRotr7Body
  u64_is_zero : WorldHasFn world "UInt64::is_zero" ["x"] u64IsZeroBody
  u64_wrapping_succ : WorldHasFn world "UInt64::wrapping_succ" ["bytes"] u64WrappingSuccBody
  fields_is_zero : WorldHasFn world "Fields::is_zero" ["x"] fieldsIsZeroBody
  blake3_iv : WorldHasFn world "Blake3::iv" [] blake3IvBody
  blake3_g_function : WorldHasFn world "Blake3::g_function" ["a", "b", "c", "d", "x", "y"] blake3GFunctionBody
  blake3_compress_inner_j : WorldHasFn world "Blake3::compress_inner_j" ["state"] blake3CijBody
  blake3_permute_state : WorldHasFn world "Blake3::permute_state" ["state"] blake3PermuteStateBody
  blake3_compress_init : WorldHasFn world "Blake3::compress_init"
    ["chaining_value", "block_words", "counter", "block_len", "flags"] blake3CompressInitBody
  blake3_compress : WorldHasFn world "Blake3::compress"
    ["chaining_value", "block_words", "counter", "block_len", "flags"] blake3CompressBody
  blake3_take_block : WorldHasFn world "Blake3::take_block" ["input"] blake3TakeBlockBody
  blake3_bytes_to_block : WorldHasFn world "Blake3::bytes_to_block" ["byte_acc"] blake3BytesToBlockBody
  blake3_pad_block : WorldHasFn world "Blake3::pad_block" ["acc", "n"] blake3PadBlockBody
  blake3_finish : WorldHasFn world "Blake3::finish"
    ["byte_acc", "block_index", "chunk_index", "chunk_count", "block_digest", "layer"] blake3FinishBody
  blake3_compress_chunks : WorldHasFn world "Blake3::compress_chunks"
    ["input", "byte_acc", "block_index", "chunk_index", "chunk_count", "block_digest", "layer"] blake3CompressChunksBody
  blake3_hash_blocks : WorldHasFn world "Blake3::hash_blocks"
    ["input", "block_no", "chunk_count", "cv", "layer"] blake3HashBlocksBody
  blake3_next_layer : WorldHasFn world "Blake3::next_layer"
    ["layer", "digest", "root"] blake3NextLayerBody
  blake3_compress_layer : WorldHasFn world "Blake3::compress_layer" ["layer"] blake3CompressLayerBody
  blake3_hash : WorldHasFn world "Blake3::hash" ["input"] blake3HashBody
  blake3_digest_bytes : WorldHasFn world "Blake3::digest_bytes" ["digest"] blake3DigestBytesBody
  blake3_address_to_fields : WorldHasFn world "Blake3::address_to_fields" ["bytes"] blake3AddressToFieldsBody
  blake3_address_from_fields : WorldHasFn world "Blake3::address_from_fields" ["raw"] blake3AddressFromFieldsBody
  blake3_verify_bytes_against : WorldHasFn world "Blake3::verify_bytes_against"
    ["bytes", "expected"] blake3VerifyBytesAgainstBody
  blake3_bytes_to_addr : WorldHasFn world "Blake3::bytes_to_addr" ["bytes"] blake3BytesToAddrBody
  blake3_pack_word : WorldHasFn world "Blake3::pack_word" ["w"] blake3PackWordBody
  blake3_pack_digest : WorldHasFn world "Blake3::pack_digest" ["h"] blake3PackDigestBody

/-- Computable checker verifying that `s` contains all constants and exact elaborated
functions required by `Blake3LibraryWorld`. -/
def checkBlake3Functions (s : Generic.Source F) : Bool :=
  let checkFn (nm : String) (ps : List String) (body : Aiur.Generic.Expr F) : Bool :=
    match s.program.findFunction? nm with
    | some f => f.typeParams.isEmpty && (f.params.map Prod.fst == ps) && (f.body == body)
    | none => false
  let checkBytes : Bool :=
    ivByteNums.all fun n =>
      match elaborateConst s.program s!"UInt8::BYTE_{n}" .field with
      | .ok p => p == .literal (n : F)
      | .error _ => false
  let checkU32Zero : Bool :=
    match elaborateConst s.program "UInt32::ZERO" (.array .field 4) with
    | .ok p => p == .repeat (.global "UInt8::BYTE_0" (some .field)) 4
    | .error _ => false
  checkBytes && checkU32Zero &&
  checkFn "UInt8::to_field" ["byte"] u8ToFieldBody &&
  checkFn "UInt8::from_fields" ["a", "b"] u8FromFieldsBody &&
  checkFn "UInt8::xor" ["a", "b"] u8XorBody &&
  checkFn "UInt8::xor_split4" ["a", "b"] u8XorSplit4Body &&
  checkFn "UInt8::xor_split7" ["a", "b"] u8XorSplit7Body &&
  checkFn "UInt8::xor_check_right" ["a", "b"] u8XorCheckRightBody &&
  checkFn "UInt8::xor_split4_check_right" ["a", "b"] u8XorSplit4CheckRightBody &&
  checkFn "UInt8::xor_split7_check_right" ["a", "b"] u8XorSplit7CheckRightBody &&
  checkFn "UInt8::join4" ["high", "low"] u8JoinBody &&
  checkFn "UInt8::join7" ["high", "low"] u8JoinBody &&
  checkFn "UInt32::from_bytes" ["bytes"] u32FromBytesBody &&
  checkFn "UInt32::to_bytes" ["word"] u32ToBytesBody &&
  checkFn "UInt32::compact_field" ["word"] u32CompactFieldBody &&
  checkFn "UInt32::compact" ["word"] u32CompactBody &&
  checkFn "UInt32::from_fields" ["raw"] u32FromFieldsBody &&
  checkFn "UInt32::add" ["a", "b"] u32AddBody &&
  checkFn "UInt32::add3" ["a", "b", "c"] u32Add3Body &&
  checkFn "UInt32::xor" ["a", "b"] u32XorBody &&
  checkFn "UInt32::rotr8" ["a"] u32Rotr8Body &&
  checkFn "UInt32::rotr16" ["a"] u32Rotr16Body &&
  checkFn "UInt32::xor_rotr7" ["a", "b"] u32XorRotr7Body &&
  checkFn "UInt32::xor_rotr12" ["a", "b"] u32XorRotr12Body &&
  checkFn "UInt32::add3_xor_rotr16" ["a", "b", "c", "d"] u32Add3XorRotr16Body &&
  checkFn "UInt32::add3_xor_rotr8" ["a", "b", "c", "d"] u32Add3XorRotr8Body &&
  checkFn "UInt32::add_xor_rotr12" ["c", "d", "b"] u32AddXorRotr12Body &&
  checkFn "UInt32::add_xor_rotr7" ["c", "d", "b"] u32AddXorRotr7Body &&
  checkFn "UInt64::is_zero" ["x"] u64IsZeroBody &&
  checkFn "UInt64::wrapping_succ" ["bytes"] u64WrappingSuccBody &&
  checkFn "Fields::is_zero" ["x"] fieldsIsZeroBody &&
  checkFn "Blake3::iv" [] blake3IvBody &&
  checkFn "Blake3::g_function" ["a", "b", "c", "d", "x", "y"] blake3GFunctionBody &&
  checkFn "Blake3::compress_inner_j" ["state"] blake3CijBody &&
  checkFn "Blake3::permute_state" ["state"] blake3PermuteStateBody &&
  checkFn "Blake3::compress_init"
    ["chaining_value", "block_words", "counter", "block_len", "flags"] blake3CompressInitBody &&
  checkFn "Blake3::compress"
    ["chaining_value", "block_words", "counter", "block_len", "flags"] blake3CompressBody &&
  checkFn "Blake3::take_block" ["input"] blake3TakeBlockBody &&
  checkFn "Blake3::bytes_to_block" ["byte_acc"] blake3BytesToBlockBody &&
  checkFn "Blake3::pad_block" ["acc", "n"] blake3PadBlockBody &&
  checkFn "Blake3::finish"
    ["byte_acc", "block_index", "chunk_index", "chunk_count", "block_digest", "layer"] blake3FinishBody &&
  checkFn "Blake3::compress_chunks"
    ["input", "byte_acc", "block_index", "chunk_index", "chunk_count", "block_digest", "layer"] blake3CompressChunksBody &&
  checkFn "Blake3::hash_blocks"
    ["input", "block_no", "chunk_count", "cv", "layer"] blake3HashBlocksBody &&
  checkFn "Blake3::next_layer" ["layer", "digest", "root"] blake3NextLayerBody &&
  checkFn "Blake3::compress_layer" ["layer"] blake3CompressLayerBody &&
  checkFn "Blake3::hash" ["input"] blake3HashBody &&
  checkFn "Blake3::digest_bytes" ["digest"] blake3DigestBytesBody &&
  checkFn "Blake3::address_to_fields" ["bytes"] blake3AddressToFieldsBody &&
  checkFn "Blake3::address_from_fields" ["raw"] blake3AddressFromFieldsBody &&
  checkFn "Blake3::verify_bytes_against" ["bytes", "expected"] blake3VerifyBytesAgainstBody &&
  checkFn "Blake3::bytes_to_addr" ["bytes"] blake3BytesToAddrBody &&
  checkFn "Blake3::pack_word" ["w"] blake3PackWordBody &&
  checkFn "Blake3::pack_digest" ["h"] blake3PackDigestBody

/-- **Complete executable world check for `Aiur.Library.Blake3`**: checks both the
5 `UInt8` static maps / 7 backing tables and all 51 elaborated library functions & constants. -/
def checkBlake3World (s : Generic.Source F) : Bool :=
  checkBlake3Tables s && checkBlake3Functions s

local macro "b3_lib_name" : tactic => `(tactic| first | decide | simp)

/-- **Soundness of `checkBlake3World`**: any prepared `Generic.Source` passing
`checkBlake3World` satisfies `Blake3LibraryWorld s.world`. -/
theorem blake3LibraryWorld_of_check {s : Generic.Source F}
    (h : checkBlake3World s = true) : Blake3LibraryWorld s.world := by
  simp only [checkBlake3World, Bool.and_eq_true] at h
  obtain ⟨htables, hfuncs⟩ := h
  have tables := blake3TablesMatch_of_check htables
  simp only [checkBlake3Functions, Bool.and_eq_true, and_assoc] at hfuncs
  obtain ⟨hBytes, hU32Z,
    h1, h2, h3, h4, h5, h5a, h5b, h5c, h6, h7,
    h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h19a, h19b, h19c, h19d,
    h20, h21, h22,
    h23, h24, h25, h25a, h26, h27, h28, h29, h30, h31, h32, h33,
    h34, h35, h36, h37, h38, h39, h40, h41, h42, h43⟩ := hfuncs
  have constBytes : ∀ n ∈ ivByteNums,
      s.world.constant s!"UInt8::BYTE_{n}" .field = .ok (.literal (n : F)) := by
    intro n hn
    have hall := List.all_eq_true.mp hBytes n hn
    cases hc : elaborateConst s.program s!"UInt8::BYTE_{n}" .field with
    | error _ => rw [hc] at hall; simp at hall
    | ok p =>
      rw [hc] at hall
      simp only [beq_iff_eq] at hall
      rw [Generic.Source.world, sourceWorld]
      simp only [hc, hall, Except.mapError]
  have constU32Zero : s.world.constant "UInt32::ZERO" (.array .field 4) =
      .ok (.repeat (.global "UInt8::BYTE_0" (some .field)) 4) := by
    cases hc : elaborateConst s.program "UInt32::ZERO" (.array .field 4) with
    | error _ => rw [hc] at hU32Z; simp at hU32Z
    | ok p =>
      rw [hc] at hU32Z
      simp only [beq_iff_eq] at hU32Z
      simp [Generic.Source.world, sourceWorld, hc, hU32Z, Except.mapError]
  exact
    { maps := blake3MapSpec_of_source s tables
      constDepth_pos := Nat.succ_pos _
      const_bytes := constBytes
      const_u32_zero := constU32Zero
      u8_to_field := worldHasFn_of_check s (by b3_lib_name) h1
      u8_from_fields := worldHasFn_of_check s (by b3_lib_name) h2
      u8_xor := worldHasFn_of_check s (by b3_lib_name) h3
      u8_xor_split4 := worldHasFn_of_check s (by b3_lib_name) h4
      u8_xor_split7 := worldHasFn_of_check s (by b3_lib_name) h5
      u8_xor_check_right := worldHasFn_of_check s (by b3_lib_name) h5a
      u8_xor_split4_check_right := worldHasFn_of_check s (by b3_lib_name) h5b
      u8_xor_split7_check_right := worldHasFn_of_check s (by b3_lib_name) h5c
      u8_join4 := worldHasFn_of_check s (by b3_lib_name) h6
      u8_join7 := worldHasFn_of_check s (by b3_lib_name) h7
      u32_from_bytes := worldHasFn_of_check s (by b3_lib_name) h8
      u32_to_bytes := worldHasFn_of_check s (by b3_lib_name) h9
      u32_compact_field := worldHasFn_of_check s (by b3_lib_name) h10
      u32_compact := worldHasFn_of_check s (by b3_lib_name) h11
      u32_from_fields := worldHasFn_of_check s (by b3_lib_name) h12
      u32_add := worldHasFn_of_check s (by b3_lib_name) h13
      u32_add3 := worldHasFn_of_check s (by b3_lib_name) h14
      u32_xor := worldHasFn_of_check s (by b3_lib_name) h15
      u32_rotr8 := worldHasFn_of_check s (by b3_lib_name) h16
      u32_rotr16 := worldHasFn_of_check s (by b3_lib_name) h17
      u32_xor_rotr7 := worldHasFn_of_check s (by b3_lib_name) h18
      u32_xor_rotr12 := worldHasFn_of_check s (by b3_lib_name) h19
      u32_add3_xor_rotr16 := worldHasFn_of_check s (by b3_lib_name) h19a
      u32_add3_xor_rotr8 := worldHasFn_of_check s (by b3_lib_name) h19b
      u32_add_xor_rotr12 := worldHasFn_of_check s (by b3_lib_name) h19c
      u32_add_xor_rotr7 := worldHasFn_of_check s (by b3_lib_name) h19d
      u64_is_zero := worldHasFn_of_check s (by b3_lib_name) h20
      u64_wrapping_succ := worldHasFn_of_check s (by b3_lib_name) h21
      fields_is_zero := worldHasFn_of_check s (by b3_lib_name) h22
      blake3_iv := worldHasFn_of_check s (by b3_lib_name) h23
      blake3_g_function := worldHasFn_of_check s (by b3_lib_name) h24
      blake3_compress_inner_j := worldHasFn_of_check s (by b3_lib_name) h25
      blake3_permute_state := worldHasFn_of_check s (by b3_lib_name) h25a
      blake3_compress_init := worldHasFn_of_check s (by b3_lib_name) h26
      blake3_compress := worldHasFn_of_check s (by b3_lib_name) h27
      blake3_take_block := worldHasFn_of_check s (by b3_lib_name) h28
      blake3_bytes_to_block := worldHasFn_of_check s (by b3_lib_name) h29
      blake3_pad_block := worldHasFn_of_check s (by b3_lib_name) h30
      blake3_finish := worldHasFn_of_check s (by b3_lib_name) h31
      blake3_compress_chunks := worldHasFn_of_check s (by b3_lib_name) h32
      blake3_hash_blocks := worldHasFn_of_check s (by b3_lib_name) h33
      blake3_next_layer := worldHasFn_of_check s (by b3_lib_name) h34
      blake3_compress_layer := worldHasFn_of_check s (by b3_lib_name) h35
      blake3_hash := worldHasFn_of_check s (by b3_lib_name) h36
      blake3_digest_bytes := worldHasFn_of_check s (by b3_lib_name) h37
      blake3_address_to_fields := worldHasFn_of_check s (by b3_lib_name) h38
      blake3_address_from_fields := worldHasFn_of_check s (by b3_lib_name) h39
      blake3_verify_bytes_against := worldHasFn_of_check s (by b3_lib_name) h40
      blake3_bytes_to_addr := worldHasFn_of_check s (by b3_lib_name) h41
      blake3_pack_word := worldHasFn_of_check s (by b3_lib_name) h42
      blake3_pack_digest := worldHasFn_of_check s (by b3_lib_name) h43 }

end WorldAndChecker


section U8ToFieldCore

variable {F : Type} [Field F] [DecidableEq F]
variable {world : World F} (lib : Blake3LibraryWorld world)

include lib in
theorem eval_u8_to_field {v r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt8::to_field" [v] h r h') : r = v ∧ h' = h := by
  obtain ⟨_, b⟩ := evalFn_noControl_inv lib.u8_to_field rfl ev
  exact evalExpr_var_eq (by simp) b


end U8ToFieldCore

end IxCC.AiurBackend.Blake3Spec

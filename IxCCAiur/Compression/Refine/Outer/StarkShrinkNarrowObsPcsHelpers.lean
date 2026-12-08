import IxCCAiur.Compression.Refine.Outer.StarkShrinkNarrowCore
import IxCCAiur.Compression.Refine.Outer.Transfer

/-! # `PcsMultiArity` helper `.obs` lemmas, `NarrowRec.W → Aggregate.W` transfer, and `Blake3Narrow` delta

Parallel shard 1 of 3 alongside `StarkShrinkNarrowObsPcsEntry` and `StarkShrinkNarrowObsSv`:
* Derives `«f».Path` and `«f».obs` for the 13 `PcsMultiArity` helper functions
  (`Refine.Outer.NarrowRecElab.narrowObsPcsHelpers`).
* Proves `Refine.Outer.narrow_to_aggr_subWorld` / `narrow_to_aggr_obs` (using byte tries for
  O(|name|) global/callee checks and 8-way parallel `narrow_exprOk_all`, with zero
  `narrow_globals_ok` `elaborateConst` replay).
* Proves `Refine.Outer.obsExpr_transferSub`, `obsArgs_transferSub`, and
  `Refine.Outer.narrow_blake3_hash_to_aggr`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.Outer.NarrowRecDerive
open Lean Elab Command
open Aiur.Generic

elab "#narrow_obs_pcs_helpers" : command =>
  @elabNarrowObsBucket narrowTarget "pcs helpers" Refine.Outer.NarrowRecElab.narrowObsPcsHelpers

/-- Emits `Refine.Outer.NarrowRec.recLookupMems` proving `f ∈ MultiStarkSource.Recursion.functions`
for the 5 `Blake3` delta functions in a single O(N) `let`-shared suffix peel. -/
private def emitRecLookupMems (targets : List (String × String)) :
    CommandElabM (Array (String × String)) := do
  let rFns := MultiStarkSource.Recursion.functions
  let fieldType := mkConst ``MultiStark.F
  let fnType := mkApp (mkConst ``Aiur.Generic.Function) fieldType
  let fnListType := mkApp (mkConst ``List [0]) fnType
  let fnsConst := mkConst ``MultiStarkSource.Recursion.functions
  let mkArr (a b : Lean.Expr) : Lean.Expr := Lean.Expr.forallE `_ a b .default
  let mkMem (x : Lean.Expr) : Lean.Expr :=
    mkAppN (mkConst ``Membership.mem [0, 0])
      #[fnType, fnListType, mkApp (mkConst ``List.instMembership [0]) fnType, fnsConst, x]
  let mkAllMem (curList : Lean.Expr) : Lean.Expr :=
    Lean.Expr.forallE `x fnType
      (mkArr
        (mkAppN (mkConst ``Membership.mem [0, 0])
          #[fnType, fnListType, mkApp (mkConst ``List.instMembership [0]) fnType, curList, mkBVar 0])
        (mkMem (mkBVar 1)))
      .default
  let rConsts : Array Lean.Expr := rFns.toArray.map fun r =>
    mkConst (MultiStarkSource.Elab.functionName `MultiStarkSource.Recursion r.name)
  let mut rSuf : Array Lean.Expr :=
    Array.replicate (rConsts.size + 1) (mkApp (mkConst ``List.nil [0]) fnType)
  for i in [0:rConsts.size] do
    let j := rConsts.size - 1 - i
    rSuf := rSuf.set! j (mkApp3 (mkConst ``List.cons [0]) fnType rConsts[j]! rSuf[j + 1]!)
  let mut pickedIdx : Array Nat := #[]
  let mut picked : Array (String × String) := #[]
  let mut idx := 0
  for r in rFns do
    if let some (_, aggrName) := targets.find? (·.1 == r.name) then
      pickedIdx := pickedIdx.push idx
      picked := picked.push (r.name, aggrName)
    idx := idx + 1
  let thmType : Lean.Expr := pickedIdx.foldr
    (fun k tail => mkApp2 (mkConst ``And) (mkMem rConsts[k]!) tail)
    (mkConst ``True)
  let proofVal : Lean.Expr ← liftTermElabM do
    let rec buildLets (i : Nat) (curH : Lean.Expr) (mems : Array Lean.Expr) :
        MetaM Lean.Expr := do
      if h : i < rConsts.size then
        let a := rConsts[i]
        let tail := rSuf[i + 1]!
        let stepVal := mkAppN (mkConst ``Refine.Outer.mem_step)
          #[fnType, a, tail, fnsConst, curH]
        let stepTy := mkApp2 (mkConst ``And) (mkMem a) (mkAllMem tail)
        Meta.withLetDecl (`rp ++ Name.mkNum .anonymous i) stepTy stepVal fun p => do
          let memA := mkAppN (mkConst ``And.left) #[mkMem a, mkAllMem tail, p]
          let nextH := mkAppN (mkConst ``And.right) #[mkMem a, mkAllMem tail, p]
          let body ← buildLets (i + 1) nextH (mems.push memA)
          Meta.mkLetFVars #[p] body
      else
        let mut accProof : Lean.Expr := mkConst ``True.intro
        let mut accTy : Lean.Expr := mkConst ``True
        for k in pickedIdx.reverse do
          let mTy := mkMem rConsts[k]!
          accProof := mkAppN (mkConst ``And.intro) #[mTy, accTy, mems[k]!, accProof]
          accTy := mkApp2 (mkConst ``And) mTy accTy
        return accProof
    let idH := Lean.Expr.lam `x fnType
      (Lean.Expr.lam `hx (mkMem (mkBVar 0)) (mkBVar 0) .default)
      .default
    buildLets 0 idH #[]
  liftCoreM <| addDecl (.thmDecl {
    name := `Refine.Outer.NarrowRec.recLookupMems
    levelParams := []
    type := thmType
    value := proofVal
  })
  return picked

private def recursionNodupText (prog : Program MultiStark.F)
    (picked : Array (String × String)) : String := Id.run do
  let fnNames := prog.functions.map (·.name)
  let mut facts : List String := []
  let mut proj := "recLookupMems"
  for (name, aggrName) in picked do
    let shortName := (MultiStarkSource.Elab.functionName .anonymous name).toString
    facts := facts ++ [
      s!"theorem rec_{shortName.replace "." "_"}_lookup :\n" ++
      s!"    MultiStarkSource.Recursion.program.sourceFunction? {Derive.q name} =\n" ++
      s!"      some \{ types := [], params := {aggrName}.params.map fun (n, t) => (n, (t.subst []).toCore),\n" ++
      s!"             body := {aggrName}.body } :=\n" ++
      s!"  Program.sourceFunction?_of_mem (f := {aggrName}) recFunctionNames_nodup\n" ++
      s!"    {proj}.1 (head_ne_of_bytes (by decide +kernel)) rfl\n"]
    proj := proj ++ ".2"
  return "namespace Refine.Outer.NarrowRec\nopen Aiur.Generic\n\nset_option maxRecDepth 100000\nset_option cbv.maxSteps 1000000\n\n" ++
    s!"def recFunctionKeys : List Nat := {Derive.listLines (fnNames.map fun n => toString (Aiur.Generic.nameKey n))}\n\n" ++
    "theorem recFunctionKeys_eq : MultiStarkSource.Recursion.functions.map (fun f => nameKey f.name) = recFunctionKeys := by decide +kernel\n\n" ++
    "theorem recFunctionKeys_nodup : recFunctionKeys.Nodup :=\n" ++
    "  nodup_of_sortedKeys (by cbv; decide +kernel)\n\n" ++
    "theorem recFunctionNames_nodup : (MultiStarkSource.Recursion.functions.map (·.name)).Nodup :=\n" ++
    "  nodup_of_nameKeys (by simpa only [List.map_map, Function.comp_def, recFunctionKeys_eq] using recFunctionKeys_nodup)\n\n" ++
    "\n".intercalate facts ++
    "\nend Refine.Outer.NarrowRec\n"

elab "#recursion_nodup" : command => do
  let b3Targets : List (String × String) := [
    ("Blake3::take_block", "MultiStarkSource.Aggregate.Blake3.take_block"),
    ("Blake3::compress", "MultiStarkSource.Aggregate.Blake3.compress"),
    ("Blake3::finish", "MultiStarkSource.Aggregate.Blake3.finish"),
    ("Blake3::compress_chunks", "MultiStarkSource.Aggregate.Blake3.compress_chunks"),
    ("Blake3::compress_block", "MultiStarkSource.Aggregate.Blake3.compress_block"),
    ("Blake3::hash_blocks", "MultiStarkSource.Aggregate.Blake3.hash_blocks"),
    ("Blake3::hash", "MultiStarkSource.Aggregate.Blake3.hash")
  ]
  let picked ← emitRecLookupMems b3Targets
  Derive.elabText "recursion nodup"
    (recursionNodupText MultiStarkSource.Recursion.program picked)

end Refine.Outer.NarrowRecDerive

#recursion_nodup

/-! ## Global constant table agreement `NarrowRec.W ↔ MultiStarkSource.Recursion.W` -/

namespace Refine.Outer.NarrowRecElab
open Lean Elab Command
open Aiur.Generic

private abbrev GlobalAcc :=
  Array (String × Aiur.Generic.Ty) × Std.HashMap String (List Aiur.Generic.Ty)

private def pushGlobal (acc : GlobalAcc) (k : String × Aiur.Generic.Ty) : GlobalAcc :=
  let prev := acc.2.getD k.1 []
  if prev.contains k.2 then acc
  else (acc.1.push k, acc.2.insert k.1 (k.2 :: prev))

mutual
private def collectPatGlobals (acc : GlobalAcc) : Aiur.Generic.Pattern MultiStark.F → GlobalAcc
  | .global n (some t) => pushGlobal acc (n, t)
  | .load p | .repeat p _ => collectPatGlobals acc p
  | .tuple ps | .array ps | .construct _ _ ps | .constructAs _ _ _ ps | .record _ ps =>
      collectPatListGlobals acc ps
  | .orElse l r _ => collectPatGlobals (collectPatGlobals acc l) r
  | _ => acc

private def collectPatListGlobals (acc : GlobalAcc) :
    List (Aiur.Generic.Pattern MultiStark.F) → GlobalAcc
  | [] => acc
  | p :: ps => collectPatListGlobals (collectPatGlobals acc p) ps
end

mutual
private def collectExprGlobals (acc : GlobalAcc) : Aiur.Generic.Expr MultiStark.F → GlobalAcc
  | .global n (some t) => pushGlobal acc (n, t)
  | .tuple es | .array es | .construct _ _ _ es | .constructAs _ _ _ es | .record _ es
  | .update _ es | .builtin _ es | .call _ _ es => collectExprListGlobals acc es
  | .repeat e _ | .index e _ | .slice e _ _ | .member e _ | .project e _ | .store e | .load e
  | .hint _ e _ | .neg e | .control _ e => collectExprGlobals acc e
  | .letValue p e b => collectExprGlobals (collectExprGlobals (collectPatGlobals acc p) e) b
  | .binary _ l r => collectExprGlobals (collectExprGlobals acc l) r
  | .matchValue e arms => collectArmGlobals (collectExprGlobals acc e) arms
  | _ => acc

private def collectExprListGlobals (acc : GlobalAcc) :
    List (Aiur.Generic.Expr MultiStark.F) → GlobalAcc
  | [] => acc
  | e :: es => collectExprListGlobals (collectExprGlobals acc e) es

private def collectArmGlobals (acc : GlobalAcc) :
    List (Aiur.Generic.Pattern MultiStark.F × Aiur.Generic.Expr MultiStark.F) → GlobalAcc
  | [] => acc
  | (p, b) :: arms => collectArmGlobals (collectExprGlobals (collectPatGlobals acc p) b) arms
end

elab "#narrow_globals" : command => do
  let mut acc : GlobalAcc := (#[], {})
  for f in Refine.Outer.NarrowRec.functions do
    acc := collectExprGlobals acc f.body
  let mut i := 0
  while i < acc.1.size do
    let (n, t) := acc.1[i]!
    if let .ok pat := Refine.Outer.NarrowRec.W.constant n t then
      acc := collectPatGlobals acc pat
    i := i + 1
  let pairTy := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``String) (mkConst ``Aiur.Generic.Ty)
  let listTy := mkApp (mkConst ``List [0]) pairTy
  let val := toExpr acc.1.toList
  liftCoreM <| addAndCompile (.defnDecl {
    name := `Refine.Outer.NarrowRec.narrowGlobals
    levelParams := []
    type := listTy
    value := val
    hints := .regular 0
    safety := .safe
  })

end Refine.Outer.NarrowRecElab

#narrow_globals

namespace Refine.Outer

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStarkSource.Transfer (PatAgree selectArm_agree selectArm_mem)

/-! ## Callee predicate, byte-trie constant/expression checks, and `SubClosed` lift -/

/-- A callee symbol whose underlying function name is not in `NarrowRecElab.narrowExcluded`. -/
def IsNarrowShared (name : String) : Prop :=
  match (Instance.ofSymbol name).toOption with
  | some k => k.name ∉ NarrowRecElab.narrowExcluded
  | none => True

theorem isNarrowShared_instanceName {name : String} {types : Types}
    {typeArgs : Option (List Generic.Ty)}
    (hne : name ∉ NarrowRecElab.narrowExcluded) (hhead : name.toList.head? ≠ some '$') :
    IsNarrowShared (instanceName types name typeArgs) := by
  unfold IsNarrowShared instanceName
  have hsym := Instance.ofSymbol_symbol ⟨name, (typeArgs.getD []).map (Generic.Ty.subst types)⟩
    (fun _ => hhead)
  rw [hsym]
  exact hne

theorem isNarrowShared_plain {name : String}
    (hne : name ∉ NarrowRecElab.narrowExcluded)
    (hh : name.toByteArray.data.toList.head? ≠ some 36) :
    IsNarrowShared name := by
  have h := isNarrowShared_instanceName (types := []) (typeArgs := none) hne (head_ne_of_bytes hh)
  simpa [instanceName, Instance.symbol] using h

theorem isNarrowShared_of_contains (name : String)
    (hne : NarrowRecElab.narrowExcluded.contains name = false)
    (hh : name.toByteArray.data.toList.head? ≠ some 36) :
    IsNarrowShared name :=
  isNarrowShared_plain (fun hm => Bool.noConfusion (hne.symm.trans (List.contains_iff_mem.mpr hm))) hh

theorem isNarrowShared_generic (name : String) (args : List Generic.Ty)
    (hne : NarrowRecElab.narrowExcluded.contains name = false)
    (hh : name.toByteArray.data.toList.head? ≠ some 36) :
    IsNarrowShared (Instance.mk name args).symbol := by
  unfold IsNarrowShared
  have hsym := Instance.ofSymbol_symbol ⟨name, args⟩ (fun _ => head_ne_of_bytes hh)
  rw [hsym]
  exact fun hm => Bool.noConfusion (hne.symm.trans (List.contains_iff_mem.mpr hm))

theorem isRecCallee_of_isNarrowShared {name : String} (h : IsNarrowShared name) :
    IsRecCallee name := by
  unfold IsNarrowShared at h
  unfold IsRecCallee NotExcluded
  cases hsym : (Instance.ofSymbol name).toOption with
  | none => trivial
  | some k =>
    rw [hsym] at h
    intro heq
    apply h
    rw [heq]
    decide +kernel

attribute [irreducible] IsNarrowShared

private theorem list_map_congr_id' {α : Type} {f : α → α} :
    ∀ {l : List α}, (∀ x ∈ l, f x = x) → l.map f = l
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.map_cons, h x List.mem_cons_self,
      list_map_congr_id' (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem ty_subst_of_concrete' (env : Types) :
    ∀ t : Generic.Ty, t.concrete = true → t.subst env = t
  | .field, _ => by simp [Generic.Ty.subst]
  | .param _, h => by simp [Generic.Ty.concrete, Generic.Ty.parameters] at h
  | .ptr target, h => by
    simp only [Generic.Ty.subst]; congr 1
    exact ty_subst_of_concrete' env target
      (by simpa [Generic.Ty.concrete, Generic.Ty.parameters] using h)
  | .array target _, h => by
    simp only [Generic.Ty.subst]; congr 1
    exact ty_subst_of_concrete' env target
      (by simpa [Generic.Ty.concrete, Generic.Ty.parameters] using h)
  | .tuple items, h => by
    simp only [Generic.Ty.concrete, Generic.Ty.parameters, List.isEmpty_iff,
      List.flatMap_eq_nil_iff] at h
    simp only [Generic.Ty.subst]; congr 1
    exact list_map_congr_id' fun x hx =>
      ty_subst_of_concrete' env x (by simp [Generic.Ty.concrete, h x hx])
  | .named _ args, h => by
    simp only [Generic.Ty.concrete, Generic.Ty.parameters, List.isEmpty_iff,
      List.flatMap_eq_nil_iff] at h
    simp only [Generic.Ty.subst]; congr 1
    exact list_map_congr_id' fun x hx =>
      ty_subst_of_concrete' env x (by simp [Generic.Ty.concrete, h x hx])
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals try omega
  all_goals have := List.sizeOf_lt_of_mem hx; omega

/-! ### Fast byte trie for global constants and excluded callees -/

private inductive NarrowByteTrie (α : Type) where
  | node (val : Option α) (children : List (UInt8 × NarrowByteTrie α))

private def NarrowByteTrie.findChild {α : Type} (b : UInt8) :
    List (UInt8 × NarrowByteTrie α) → Option (NarrowByteTrie α)
  | [] => none
  | (k, ch) :: rest => if k == b then some ch else NarrowByteTrie.findChild b rest

private def NarrowByteTrie.lookup {α : Type} : NarrowByteTrie α → List UInt8 → Option α
  | .node val _, [] => val
  | .node _ children, b :: bs =>
    match NarrowByteTrie.findChild b children with
    | some ch => ch.lookup bs
    | none => none

private inductive NarrowByteTrie.Forall {α : Type} (P : List UInt8 → α → Prop) :
    List UInt8 → NarrowByteTrie α → Prop where
  | node {acc : List UInt8} {val : Option α} {children : List (UInt8 × NarrowByteTrie α)}
      (hv : ∀ v, val = some v → P acc.reverse v)
      (hc : ∀ p ∈ children, NarrowByteTrie.Forall P (p.1 :: acc) p.2) :
      NarrowByteTrie.Forall P acc (.node val children)

private theorem NarrowByteTrie.findChild_mem {α : Type} {b : UInt8}
    {children : List (UInt8 × NarrowByteTrie α)} {ch : NarrowByteTrie α}
    (h : NarrowByteTrie.findChild b children = some ch) : (b, ch) ∈ children := by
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

private theorem NarrowByteTrie.lookup_sound {α : Type} {P : List UInt8 → α → Prop} :
    ∀ {bs acc : List UInt8} {t : NarrowByteTrie α} {v : α},
      t.Forall P acc → t.lookup bs = some v → P (acc.reverse ++ bs) v
  | [], acc, .node val _, v, .node hv _, hlu => by
    simp only [lookup] at hlu
    simpa using hv v hlu
  | b :: bs, acc, .node _ children, v, .node _ hc, hlu => by
    simp only [lookup] at hlu
    cases hfc : NarrowByteTrie.findChild b children with
    | none => simp [hfc] at hlu
    | some ch =>
      rw [hfc] at hlu
      have hrec := NarrowByteTrie.lookup_sound (hc (b, ch) (NarrowByteTrie.findChild_mem hfc)) hlu
      simpa [List.reverse_cons, List.append_assoc] using hrec

private theorem narrowTrie_forall_node {α : Type} {P : List UInt8 → α → Prop}
    {acc : List UInt8} {val : Option α} {children : List (UInt8 × NarrowByteTrie α)}
    (hv : ∀ v, val = some v → P acc.reverse v)
    (hc : ∀ p ∈ children, NarrowByteTrie.Forall P (p.1 :: acc) p.2) :
    NarrowByteTrie.Forall P acc (.node val children) :=
  .node hv hc

private theorem narrowTrie_val_none {α : Type} {P : α → Prop} :
    ∀ v, (none : Option α) = some v → P v :=
  fun _ h => nomatch h

private theorem narrowTrie_val_some {α : Type} {P : α → Prop} {v₀ : α} (h : P v₀) :
    ∀ v, some v₀ = some v → P v :=
  fun _ heq => Option.some.inj heq ▸ h

private theorem narrowTrie_leaf_ok {P : String → Generic.Ty × Bool → Prop}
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
private def narrowPatOkRank0 (trie : NarrowByteTrie (Generic.Ty × Bool)) : Generic.Pattern F → Bool
  | .literal _ | .wildcard | .bind _ => true
  | .global name (some type) =>
    match trie.lookup name.toByteArray.data.toList with
    | some (ty', true) => ty' == type
    | _ => false
  | .global _ none => false
  | .load p | .repeat p _ => narrowPatOkRank0 trie p
  | .tuple ps | .array ps | .construct _ _ ps | .constructAs _ _ _ ps | .record _ ps =>
    narrowPatOkRank0List trie ps
  | .orElse l r _ => narrowPatOkRank0 trie l && narrowPatOkRank0 trie r

private def narrowPatOkRank0List (trie : NarrowByteTrie (Generic.Ty × Bool)) :
    List (Generic.Pattern F) → Bool
  | [] => true
  | p :: ps => narrowPatOkRank0 trie p && narrowPatOkRank0List trie ps
end

private theorem narrowPatOkRank0List_iff {trie : NarrowByteTrie (Generic.Ty × Bool)}
    {ps : List (Generic.Pattern F)} :
    narrowPatOkRank0List trie ps = true ↔ ∀ p ∈ ps, narrowPatOkRank0 trie p = true := by
  induction ps with
  | nil => simp [narrowPatOkRank0List]
  | cons p ps ih =>
    simp only [narrowPatOkRank0List, Bool.and_eq_true, ih, List.mem_cons, forall_eq_or_imp]

mutual
private def narrowPatOk (trie : NarrowByteTrie (Generic.Ty × Bool)) : Generic.Pattern F → Bool
  | .literal _ | .wildcard | .bind _ => true
  | .global name (some type) =>
    match trie.lookup name.toByteArray.data.toList with
    | some (ty', _) => ty' == type
    | none => false
  | .global _ none => false
  | .load p | .repeat p _ => narrowPatOk trie p
  | .tuple ps | .array ps | .construct _ _ ps | .constructAs _ _ _ ps | .record _ ps =>
    narrowPatOkList trie ps
  | .orElse l r _ => narrowPatOk trie l && narrowPatOk trie r

private def narrowPatOkList (trie : NarrowByteTrie (Generic.Ty × Bool)) :
    List (Generic.Pattern F) → Bool
  | [] => true
  | p :: ps => narrowPatOk trie p && narrowPatOkList trie ps
end

private theorem narrowPatOkList_iff {trie : NarrowByteTrie (Generic.Ty × Bool)}
    {ps : List (Generic.Pattern F)} :
    narrowPatOkList trie ps = true ↔ ∀ p ∈ ps, narrowPatOk trie p = true := by
  induction ps with
  | nil => simp [narrowPatOkList]
  | cons p ps ih =>
    simp only [narrowPatOkList, Bool.and_eq_true, ih, List.mem_cons, forall_eq_or_imp]

private theorem narrowPatOk_of_rank0 {trie : NarrowByteTrie (Generic.Ty × Bool)} :
    ∀ p : Generic.Pattern F, narrowPatOkRank0 trie p = true → narrowPatOk trie p = true
  | .literal _, _ | .wildcard, _ | .bind _, _ => rfl
  | .global name (some type), h => by
    simp only [narrowPatOkRank0] at h
    simp only [narrowPatOk]
    cases hlu : trie.lookup name.toByteArray.data.toList with
    | none => simp [hlu] at h
    | some pair =>
      rcases pair with ⟨ty', isLit⟩
      cases isLit with
      | false => simp [hlu] at h
      | true => simpa [hlu] using h
  | .global _ none, h => by simp [narrowPatOkRank0] at h
  | .load p, h => narrowPatOk_of_rank0 p h
  | .repeat p _, h => narrowPatOk_of_rank0 p h
  | .tuple ps, h | .array ps, h | .construct _ _ ps, h | .constructAs _ _ _ ps, h
  | .record _ ps, h => by
    rw [narrowPatOkRank0, narrowPatOkRank0List_iff] at h
    rw [narrowPatOk, narrowPatOkList_iff]
    exact fun q hq => narrowPatOk_of_rank0 q (h q hq)
  | .orElse l r _, h => by
    simp only [narrowPatOkRank0, Bool.and_eq_true] at h
    simp only [narrowPatOk, Bool.and_eq_true]
    exact ⟨narrowPatOk_of_rank0 l h.1, narrowPatOk_of_rank0 r h.2⟩
termination_by p => sizeOf p
decreasing_by
  all_goals simp_wf
  all_goals first | omega | (have := List.sizeOf_lt_of_mem hq; omega)

private theorem narrow_elaborateConst_literal_field (p : Generic.Program F) (name : String) (v : F)
    (hfind : Consts.lookup p.consts name = .ok (.literal v)) :
    elaborateConst p name .field = .ok (.literal v) := by
  unfold elaborateConst
  rw [hfind]
  with_unfolding_all rfl

private theorem narrow_world_constant_literal_field (s : Generic.Source F) (name : String) (v : F)
    (hfind : Consts.lookup s.program.consts name = .ok (.literal v)) :
    s.world.constant name .field = .ok (.literal v) := by
  simp only [Source.world, sourceWorld,
    narrow_elaborateConst_literal_field s.program name v hfind, Except.mapError]

private def tinyNarrowConstProg (fns : List (Generic.Function F))
    (tabs : List (Generic.Table F)) (mps : List Generic.MapDecl) : Generic.Program F :=
  ⟨fns,
   MultiStarkSource.Recursion.enums,
   MultiStarkSource.Recursion.structs,
   tabs,
   mps,
   MultiStarkSource.Recursion.aliases,
   MultiStarkSource.Recursion.consts⟩

private def NarrowGlobalOk (trie : NarrowByteTrie (Generic.Ty × Bool)) (name : String) :
    Generic.Ty × Bool → Prop
  | (ty, true) =>
    ty.concrete = true ∧
    ∃ v : F,
      NarrowRec.W.constant name ty = .ok (.literal v) ∧
      MultiStarkSource.Recursion.W.constant name ty = .ok (.literal v)
  | (ty, false) =>
    ty.concrete = true ∧
    ∃ pat,
      NarrowRec.W.constant name ty = .ok pat ∧
      MultiStarkSource.Recursion.W.constant name ty = .ok pat ∧
      narrowPatOkRank0 trie pat = true

private theorem narrowGlobalOk_nonLit_of_tiny (trie : NarrowByteTrie (Generic.Ty × Bool))
    (name : String) (ty : Generic.Ty) (pat : Generic.Pattern F)
    (hconc : ty.concrete = true)
    (hpat : narrowPatOkRank0 trie pat = true)
    (hElab : ∀ (fns : List (Generic.Function F)) (tabs : List (Generic.Table F))
        (mps : List Generic.MapDecl),
        elaborateConst (tinyNarrowConstProg fns tabs mps) name ty = .ok pat) :
    NarrowGlobalOk trie name (ty, false) := by
  refine ⟨hconc, pat, ?_, ?_, hpat⟩
  · have h1 : elaborateConst NarrowRec.program name ty = .ok pat :=
      hElab NarrowRec.functions IxVM.genericTables MultiStarkSource.Recursion.maps
    simp only [NarrowRec.W, NarrowRec.source, Source.world, sourceWorld, h1, Except.mapError]
  · have h2 : elaborateConst MultiStarkSource.Recursion.program name ty = .ok pat :=
      hElab MultiStarkSource.Recursion.functions MultiStarkSource.Recursion.program.tables
        MultiStarkSource.Recursion.maps
    simp only [MultiStarkSource.Recursion.W, MultiStarkSource.Recursion.source,
      Source.world, sourceWorld, h2, Except.mapError]

section NarrowTrieElab
open Lean Elab Command

private def narrowTrieInsert {α : Type} :
    NarrowByteTrie α → List UInt8 → α → NarrowByteTrie α
  | .node _ children, [], v => .node (some v) children
  | .node val children, b :: bs, v =>
    let rec go : List (UInt8 × NarrowByteTrie α) → List (UInt8 × NarrowByteTrie α)
      | [] => [(b, narrowTrieInsert (.node none []) bs v)]
      | (k, ch) :: rest =>
        if k == b then (k, narrowTrieInsert ch bs v) :: rest
        else (k, ch) :: go rest
    .node val (go children)

private partial def narrowTrieToExpr {α : Type} (αExpr : Lean.Expr) (valToExpr : α → Lean.Expr) :
    NarrowByteTrie α → Lean.Expr
  | .node val children =>
    let optVal := match val with
      | none => mkApp (mkConst ``Option.none [0]) αExpr
      | some v => mkApp2 (mkConst ``Option.some [0]) αExpr (valToExpr v)
    let pairTy := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``UInt8)
      (mkApp (mkConst ``NarrowByteTrie) αExpr)
    let chExpr := children.foldr
      (fun (k, ch) tail =>
        let p := mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``UInt8)
          (mkApp (mkConst ``NarrowByteTrie) αExpr) (toExpr k) (narrowTrieToExpr αExpr valToExpr ch)
        mkApp3 (mkConst ``List.cons [0]) pairTy p tail)
      (mkApp (mkConst ``List.nil [0]) pairTy)
    mkApp3 (mkConst ``NarrowByteTrie.node) αExpr optVal chExpr

private partial def narrowUnpackListExpr (e : Lean.Expr) (acc : Array Lean.Expr := #[]) :
    Array Lean.Expr :=
  if e.isAppOfArity ``List.cons 3 then
    narrowUnpackListExpr (e.getArg! 2) (acc.push (e.getArg! 1))
  else acc

elab "#narrow_const_keys_and_tries" : command => do
  let rKeys := MultiStarkSource.Recursion.consts.map (fun c => nameKey c.name)
  let natListTy := mkApp (mkConst ``List [0]) (mkConst ``Nat)
  let kPriv := mkPrivateName (← getEnv) `Refine.Outer.narrowConstKeys
  liftCoreM <| addAndCompile (.defnDecl {
    name := kPriv, levelParams := [], type := natListTy, value := toExpr rKeys,
    hints := .regular 0, safety := .safe
  })
  let mut gTrie : NarrowByteTrie (Generic.Ty × Bool) := .node none []
  for (n, t) in NarrowRec.narrowGlobals do
    let isLit : Bool :=
      t == .field &&
      match Consts.lookup MultiStarkSource.Recursion.consts n with
      | .ok (.literal _) => true
      | _ => false
    gTrie := narrowTrieInsert gTrie n.toByteArray.data.toList (t, isLit)
  let valTy := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Generic.Ty) (mkConst ``Bool)
  let gTrieTy := mkApp (mkConst ``NarrowByteTrie) valTy
  let valToExpr : Generic.Ty × Bool → Lean.Expr := fun (t, b) =>
    mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``Generic.Ty) (mkConst ``Bool) (toExpr t) (toExpr b)
  let privGTrie := mkPrivateName (← getEnv) `Refine.Outer.narrowGlobalTrie
  liftCoreM <| addAndCompile (.defnDecl {
    name := privGTrie, levelParams := [], type := gTrieTy,
    value := narrowTrieToExpr valTy valToExpr gTrie,
    hints := .regular 0, safety := .safe
  })
  let mut exTrie : NarrowByteTrie Unit := .node none []
  for s in NarrowRecElab.narrowExcluded do
    exTrie := narrowTrieInsert exTrie s.toByteArray.data.toList ()
  let unitTy := mkConst ``Unit
  let exTrieTy := mkApp (mkConst ``NarrowByteTrie) unitTy
  let privExTrie := mkPrivateName (← getEnv) `Refine.Outer.narrowExcludedTrie
  liftCoreM <| addAndCompile (.defnDecl {
    name := privExTrie, levelParams := [], type := exTrieTy,
    value := narrowTrieToExpr unitTy (fun _ => mkConst ``Unit.unit) exTrie,
    hints := .regular 0, safety := .safe
  })

end NarrowTrieElab

#narrow_const_keys_and_tries

private theorem narrowConstKeys_eq :
    MultiStarkSource.Recursion.consts.map (fun c => nameKey c.name) = narrowConstKeys := by
  decide +kernel

set_option cbv.maxSteps 1000000 in
private theorem narrowConstKeys_nodup : narrowConstKeys.Nodup :=
  nodup_of_sortedKeys (by cbv; decide +kernel)

private theorem narrowConstNames_nodup :
    (MultiStarkSource.Recursion.consts.map (·.name)).Nodup :=
  nodup_of_nameKeys (by simpa only [List.map_map, Function.comp_def, narrowConstKeys_eq] using narrowConstKeys_nodup)

private theorem narrowGlobalOk_lit (name : String) (v : F)
    {d : Generic.ConstDecl F}
    (h1 : d ∈ MultiStarkSource.Recursion.consts)
    (hn : d.name = name) (hv : d.value = .literal v) :
    NarrowGlobalOk narrowGlobalTrie name (.field, true) := by
  have hl : Consts.lookup MultiStarkSource.Recursion.consts name = .ok (.literal v) := by
    have h := Consts.lookup_of_mem narrowConstNames_nodup h1
    rwa [hn, hv] at h
  refine ⟨by simp [Generic.Ty.concrete, Generic.Ty.parameters], v, ?_, ?_⟩
  · exact narrow_world_constant_literal_field NarrowRec.source name v hl
  · exact narrow_world_constant_literal_field MultiStarkSource.Recursion.source name v hl

section NarrowTrieProofElab
open Lean Elab Command

private partial def buildNarrowTrieProof [ToExpr F]
    (rExprs rMems : Array Lean.Expr)
    (rIdx : Std.HashMap String Nat)
    (bytesToName : Std.HashMap (List UInt8) String)
    (PExpr : Lean.Expr)
    (acc : List UInt8) (accExpr : Lean.Expr)
    (t : NarrowByteTrie (Generic.Ty × Bool)) : MetaM Lean.Expr := do
  let fieldType := mkConst ``MultiStark.F
  let patType := mkApp (mkConst ``Generic.Pattern) fieldType
  let fnListTy := mkApp (mkConst ``List [0]) (mkApp (mkConst ``Generic.Function) fieldType)
  let tabListTy := mkApp (mkConst ``List [0]) (mkApp (mkConst ``Generic.Table) fieldType)
  let mapListTy := mkApp (mkConst ``List [0]) (mkConst ``Generic.MapDecl)
  let excPatTy := mkApp2 (mkConst ``Except [0, 0]) (mkConst ``String) patType
  let valTy := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Generic.Ty) (mkConst ``Bool)
  let trieTy := mkApp (mkConst ``NarrowByteTrie) valTy
  let pairChTy := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``UInt8) trieTy
  let u8ListTy := mkApp (mkConst ``List [0]) (mkConst ``UInt8)
  let trieConst := mkConst ``narrowGlobalTrie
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
          (mkApp3 (mkConst ``NarrowGlobalOk) trieConst (mkBVar 1) (mkBVar 2)))
        .default)
      .default
    let hv : Lean.Expr ← match val with
      | none => pure (mkApp2 (mkConst ``narrowTrie_val_none) valTy pAtRev)
      | some (ty, isLit) =>
        let bs := acc.reverse
        let some name₀ := bytesToName[bs]?
          | throwError "no const name for trie bytes {bs}"
        let nameExpr := toExpr name₀
        let vExpr := valToExpr (ty, isLit)
        let hOk : Lean.Expr ←
          if isLit then
            let some rk := rIdx[name₀]? | throwError "const {name₀} not in Recursion.consts"
            let d := rExprs[rk]!
            let litVal := (d.getArg! 2).getArg! 1
            pure <| mkAppN (mkConst ``narrowGlobalOk_lit)
              #[nameExpr, litVal, d, rMems[rk]!,
                mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``String) nameExpr,
                mkApp2 (mkConst ``Eq.refl [1]) patType (d.getArg! 2)]
          else
            let .ok pat := elaborateConst NarrowRec.program name₀ ty
              | throwError "failed to elaborate non-lit const {name₀}"
            let patExpr := toExpr pat
            let okPat := mkApp3 (mkConst ``Except.ok [0, 0]) (mkConst ``String) patType patExpr
            let hElab :=
              Lean.Expr.lam `fns fnListTy
                (Lean.Expr.lam `tabs tabListTy
                  (Lean.Expr.lam `mps mapListTy
                    (mkApp2 (mkConst ``Eq.refl [1]) excPatTy okPat) .default) .default)
                .default
            pure <| mkAppN (mkConst ``narrowGlobalOk_nonLit_of_tiny)
              #[trieConst, nameExpr, toExpr ty, patExpr,
                mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true),
                mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true),
                hElab]
        let hLeaf := mkAppN (mkConst ``narrowTrie_leaf_ok)
          #[mkApp (mkConst ``NarrowGlobalOk) trieConst, revExpr, vExpr, nameExpr,
            mkApp2 (mkConst ``Eq.refl [1]) u8ListTy revExpr, hOk]
        pure <| mkAppN (mkConst ``narrowTrie_val_some) #[valTy, pAtRev, vExpr, hLeaf]
    let childPred := Lean.Expr.lam `p pairChTy
      (mkAppN (mkConst ``NarrowByteTrie.Forall)
        #[valTy, PExpr,
          mkApp3 (mkConst ``List.cons [0]) (mkConst ``UInt8)
            (mkProj ``Prod 0 (mkBVar 0)) accExpr,
          mkProj ``Prod 1 (mkBVar 0)])
      .default
    let mut chTailList := mkApp (mkConst ``List.nil [0]) pairChTy
    let mut chTailProof := mkApp2 (mkConst ``forall_mem_nil_intro) pairChTy childPred
    for (b, ch) in children.reverse do
      let bExpr := toExpr b
      let chAccExpr := mkApp3 (mkConst ``List.cons [0]) (mkConst ``UInt8) bExpr accExpr
      let chProof ← buildNarrowTrieProof rExprs rMems rIdx bytesToName PExpr
        (b :: acc) chAccExpr ch
      let chExpr := narrowTrieToExpr valTy valToExpr ch
      let pairExpr := mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``UInt8) trieTy bExpr chExpr
      chTailProof := mkAppN (mkConst ``forall_mem_cons_intro)
        #[pairChTy, childPred, pairExpr, chTailList, chProof, chTailProof]
      chTailList := mkApp3 (mkConst ``List.cons [0]) pairChTy pairExpr chTailList
    let optVal := match val with
      | none => mkApp (mkConst ``Option.none [0]) valTy
      | some v => mkApp2 (mkConst ``Option.some [0]) valTy (valToExpr v)
    return mkAppN (mkConst ``narrowTrie_forall_node)
      #[valTy, PExpr, accExpr, optVal, chTailList, hv, chTailProof]

elab "#narrow_global_trie_sound" : command => do
  let env ← getEnv
  let some (.defnInfo rInfo) := env.find? ``MultiStarkSource.Recursion.consts
    | throwError "MultiStarkSource.Recursion.consts not found"
  let rExprs := narrowUnpackListExpr rInfo.value
  let rConsts := MultiStarkSource.Recursion.consts
  unless rExprs.size == rConsts.length do
    throwError "const list expression length mismatch"
  let mut rIdx : Std.HashMap String Nat := {}
  for i in [0:rConsts.length] do
    rIdx := rIdx.insert rConsts[i]!.name i
  let mut bytesToName : Std.HashMap (List UInt8) String := {}
  for c in rConsts do
    bytesToName := bytesToName.insert c.name.toByteArray.data.toList c.name
  let fieldType := mkConst ``MultiStark.F
  let cdType := mkApp (mkConst ``Generic.ConstDecl) fieldType
  let cdListType := mkApp (mkConst ``List [0]) cdType
  let rConstsConst := mkConst ``MultiStarkSource.Recursion.consts
  let valTy := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Generic.Ty) (mkConst ``Bool)
  let u8ListTy := mkApp (mkConst ``List [0]) (mkConst ``UInt8)
  let trieConst := mkConst ``narrowGlobalTrie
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
  let bytesExprOfName (nExpr : Lean.Expr) : Lean.Expr :=
    mkApp2 (mkConst ``Array.toList [0]) (mkConst ``UInt8)
      (mkApp (mkConst ``ByteArray.data) (mkApp (mkConst ``String.toByteArray) nExpr))
  let PExpr : Lean.Expr :=
    Lean.Expr.lam `bs u8ListTy
      (Lean.Expr.lam `v valTy
        (Lean.Expr.forallE `name (mkConst ``String)
          (mkArr
            (mkApp3 (mkConst ``Eq [1]) u8ListTy (bytesExprOfName (mkBVar 0)) (mkBVar 2))
            (mkApp3 (mkConst ``NarrowGlobalOk) trieConst (mkBVar 1) (mkBVar 2)))
          .default)
        .default)
      .default
  let quoteField ← liftTermElabM
    (Modules.numeralQuoter (mkConst ``MultiStark.F) (fun x : F => x.val))
  let proofVal : Lean.Expr ← liftTermElabM do
    let rec buildRLets (i : Nat) (curH : Lean.Expr) (rMems : Array Lean.Expr) :
        MetaM Lean.Expr := do
      if h : i < rExprs.size then
        let a := rExprs[i]
        let tail := rSuf[i + 1]!
        let stepVal := mkAppN (mkConst ``mem_step)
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
        @buildNarrowTrieProof quoteField rExprs rMems rIdx bytesToName PExpr
          [] (mkApp (mkConst ``List.nil [0]) (mkConst ``UInt8)) narrowGlobalTrie
    let rId := Lean.Expr.lam `x cdType
      (Lean.Expr.lam `hx (mkMem cdType cdListType rConstsConst (mkBVar 0)) (mkBVar 0) .default)
      .default
    buildRLets 0 rId #[]
  let thmType := mkAppN (mkConst ``NarrowByteTrie.Forall)
    #[valTy, PExpr, mkApp (mkConst ``List.nil [0]) (mkConst ``UInt8), trieConst]
  let privName := mkPrivateName (← getEnv) `Refine.Outer.narrowGlobalTrie_forall
  liftCoreM <| addDecl (.thmDecl {
    name := privName
    levelParams := []
    type := thmType
    value := proofVal
  })

end NarrowTrieProofElab

#narrow_global_trie_sound

private theorem narrowGlobalTrie_lookup_ok {name : String} {v : Generic.Ty × Bool}
    (h : narrowGlobalTrie.lookup name.toByteArray.data.toList = some v) :
    NarrowGlobalOk narrowGlobalTrie name v :=
  NarrowByteTrie.lookup_sound narrowGlobalTrie_forall h name rfl

private theorem narrowExcluded_in_trie :
    NarrowRecElab.narrowExcluded.all (fun s =>
      (narrowExcludedTrie.lookup s.toByteArray.data.toList).isSome) = true := by
  decide +kernel

private theorem not_mem_narrowExcluded_of_trie_isNone {name : String}
    (h : (narrowExcludedTrie.lookup name.toByteArray.data.toList).isNone = true) :
    name ∉ NarrowRecElab.narrowExcluded := by
  intro hmem
  have hs := List.all_eq_true.mp narrowExcluded_in_trie name hmem
  cases hlu : narrowExcludedTrie.lookup name.toByteArray.data.toList <;> simp [hlu] at h hs

private theorem narrowGlobals_in_trie :
    NarrowRec.narrowGlobals.all (fun e =>
      match narrowGlobalTrie.lookup e.1.toByteArray.data.toList with
      | some (ty', _) => ty' == e.2
      | none => false) = true := by
  decide +kernel

private theorem narrow_constDepth_ge2 : 2 ≤ MultiStarkSource.Recursion.W.constDepth := by
  decide

private theorem matchListWith_congr' {α : Type}
    {f₁ f₂ : α → SourceValue F → Except EvalError (Option (Environment F Nat))}
    (hf : ∀ a b, f₁ a b = f₂ a b) :
    ∀ (xs : List α) (ys : List (SourceValue F)),
      matchListWith f₁ xs ys = matchListWith f₂ xs ys
  | [], [] => rfl
  | a :: xs, b :: ys => by simp only [matchListWith, hf a b, matchListWith_congr' hf xs ys]
  | [], _ :: _ | _ :: _, [] => rfl

private theorem matchPatternWith_narrow_rank0 (d : Nat) (hd : 1 ≤ d) (types : Types) :
    ∀ p : Generic.Pattern F, narrowPatOkRank0 narrowGlobalTrie p = true → ∀ heap v,
      matchPatternWith NarrowRec.W.constant d types heap p v =
        matchPatternWith MultiStarkSource.Recursion.W.constant d types heap p v
  | .literal _, _, _, _ | .wildcard, _, _, _ | .bind _, _, _, _ => by simp only [matchPatternWith]
  | .global name (some ty), h, heap, v => by
    simp only [narrowPatOkRank0] at h
    cases hlu : narrowGlobalTrie.lookup name.toByteArray.data.toList with
    | none => simp [hlu] at h
    | some pair =>
      rcases pair with ⟨ty', isLit⟩
      cases isLit with
      | false => simp [hlu] at h
      | true =>
        simp only [hlu, beq_iff_eq] at h
        subst h
        obtain ⟨hconc, val, h1, h2⟩ := narrowGlobalTrie_lookup_ok hlu
        obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
        simp only [matchPatternWith, ty_subst_of_concrete' types ty' hconc, h1, h2, bind, Except.bind]
  | .global _ none, h, _, _ => by simp [narrowPatOkRank0] at h
  | .load p, h, heap, v => by
    simp only [narrowPatOkRank0] at h
    simp only [matchPatternWith, matchPatternWith_narrow_rank0 d hd types p h]
  | .repeat p _, h, heap, v => by
    simp only [narrowPatOkRank0] at h
    have ih := matchPatternWith_narrow_rank0 d hd types p h heap
    cases v <;> simp only [matchPatternWith, ih]
  | .tuple ps, h, heap, v => by
    rw [narrowPatOkRank0, narrowPatOkRank0List_iff] at h
    have hf : ∀ (q : {x // x ∈ ps}) (u : SourceValue F),
        matchPatternWith NarrowRec.W.constant d types heap q.1 u =
          matchPatternWith MultiStarkSource.Recursion.W.constant d types heap q.1 u :=
      fun q u => matchPatternWith_narrow_rank0 d hd types q.1 (h q.1 q.2) heap u
    cases v <;> simp only [matchPatternWith, hf]
  | .array ps, h, heap, v => by
    rw [narrowPatOkRank0, narrowPatOkRank0List_iff] at h
    have hf : ∀ (q : {x // x ∈ ps}) (u : SourceValue F),
        matchPatternWith NarrowRec.W.constant d types heap q.1 u =
          matchPatternWith MultiStarkSource.Recursion.W.constant d types heap q.1 u :=
      fun q u => matchPatternWith_narrow_rank0 d hd types q.1 (h q.1 q.2) heap u
    cases v <;> simp only [matchPatternWith, hf]
  | .construct _ _ ps, h, heap, v => by
    rw [narrowPatOkRank0, narrowPatOkRank0List_iff] at h
    have hf : ∀ (q : {x // x ∈ ps}) (u : SourceValue F),
        matchPatternWith NarrowRec.W.constant d types heap q.1 u =
          matchPatternWith MultiStarkSource.Recursion.W.constant d types heap q.1 u :=
      fun q u => matchPatternWith_narrow_rank0 d hd types q.1 (h q.1 q.2) heap u
    cases v <;> simp only [matchPatternWith, hf]
  | .constructAs _ _ _ ps, h, heap, v => by
    rw [narrowPatOkRank0, narrowPatOkRank0List_iff] at h
    have hf : ∀ (q : {x // x ∈ ps}) (u : SourceValue F),
        matchPatternWith NarrowRec.W.constant d types heap q.1 u =
          matchPatternWith MultiStarkSource.Recursion.W.constant d types heap q.1 u :=
      fun q u => matchPatternWith_narrow_rank0 d hd types q.1 (h q.1 q.2) heap u
    cases v <;> simp only [matchPatternWith, hf]
  | .record head ps, h, heap, v => by
    rw [narrowPatOkRank0, narrowPatOkRank0List_iff] at h
    cases v with
    | construct name ctor vs =>
      simp only [matchPatternWith]
      refine ite_congr rfl (fun _ => rfl) fun _ => ?_
      simp only [bind, Except.bind, pure, Except.pure]
      refine ite_congr rfl (fun _ => rfl) fun _ => ?_
      exact matchListWith_congr'
        (fun child u => by
          cases child with
          | none => rfl
          | some q => exact matchPatternWith_narrow_rank0 d hd types q.1 (h q.1 q.2) heap u)
        _ vs
    | field _ | tuple _ | ptr _ _ => simp only [matchPatternWith]
  | .orElse l r _, h, heap, v => by
    simp only [narrowPatOkRank0, Bool.and_eq_true] at h
    have ihl := matchPatternWith_narrow_rank0 d hd types l h.1 heap v
    have ihr := matchPatternWith_narrow_rank0 d hd types r h.2 heap v
    simp only [matchPatternWith, ihl, ihr]
termination_by p => sizeOf p
decreasing_by
  all_goals simp_wf
  all_goals first | omega | (have := List.sizeOf_lt_of_mem q.2; omega)

private theorem matchPatternWith_narrow_fast (d : Nat) (hd : 2 ≤ d) (types : Types) :
    ∀ p : Generic.Pattern F, narrowPatOk narrowGlobalTrie p = true → ∀ heap v,
      matchPatternWith NarrowRec.W.constant d types heap p v =
        matchPatternWith MultiStarkSource.Recursion.W.constant d types heap p v
  | .literal _, _, _, _ | .wildcard, _, _, _ | .bind _, _, _, _ => by simp only [matchPatternWith]
  | .global name (some ty), h, heap, v => by
    simp only [narrowPatOk] at h
    cases hlu : narrowGlobalTrie.lookup name.toByteArray.data.toList with
    | none => simp [hlu] at h
    | some pair =>
      rcases pair with ⟨ty', isLit⟩
      simp only [hlu, beq_iff_eq] at h
      subst h
      obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
      cases isLit with
      | true =>
        obtain ⟨hconc, val, h1, h2⟩ := narrowGlobalTrie_lookup_ok hlu
        simp only [matchPatternWith, ty_subst_of_concrete' types ty' hconc, h1, h2, bind, Except.bind]
      | false =>
        obtain ⟨hconc, pat, h1, h2, hpat⟩ := narrowGlobalTrie_lookup_ok hlu
        simp only [matchPatternWith, ty_subst_of_concrete' types ty' hconc, h1, h2, bind, Except.bind]
        exact matchPatternWith_narrow_rank0 d' (by omega) [] pat hpat heap v
  | .global _ none, h, _, _ => by simp [narrowPatOk] at h
  | .load p, h, heap, v => by
    simp only [narrowPatOk] at h
    simp only [matchPatternWith, matchPatternWith_narrow_fast d hd types p h]
  | .repeat p _, h, heap, v => by
    simp only [narrowPatOk] at h
    have ih := matchPatternWith_narrow_fast d hd types p h heap
    cases v <;> simp only [matchPatternWith, ih]
  | .tuple ps, h, heap, v => by
    rw [narrowPatOk, narrowPatOkList_iff] at h
    have hf : ∀ (q : {x // x ∈ ps}) (u : SourceValue F),
        matchPatternWith NarrowRec.W.constant d types heap q.1 u =
          matchPatternWith MultiStarkSource.Recursion.W.constant d types heap q.1 u :=
      fun q u => matchPatternWith_narrow_fast d hd types q.1 (h q.1 q.2) heap u
    cases v <;> simp only [matchPatternWith, hf]
  | .array ps, h, heap, v => by
    rw [narrowPatOk, narrowPatOkList_iff] at h
    have hf : ∀ (q : {x // x ∈ ps}) (u : SourceValue F),
        matchPatternWith NarrowRec.W.constant d types heap q.1 u =
          matchPatternWith MultiStarkSource.Recursion.W.constant d types heap q.1 u :=
      fun q u => matchPatternWith_narrow_fast d hd types q.1 (h q.1 q.2) heap u
    cases v <;> simp only [matchPatternWith, hf]
  | .construct _ _ ps, h, heap, v => by
    rw [narrowPatOk, narrowPatOkList_iff] at h
    have hf : ∀ (q : {x // x ∈ ps}) (u : SourceValue F),
        matchPatternWith NarrowRec.W.constant d types heap q.1 u =
          matchPatternWith MultiStarkSource.Recursion.W.constant d types heap q.1 u :=
      fun q u => matchPatternWith_narrow_fast d hd types q.1 (h q.1 q.2) heap u
    cases v <;> simp only [matchPatternWith, hf]
  | .constructAs _ _ _ ps, h, heap, v => by
    rw [narrowPatOk, narrowPatOkList_iff] at h
    have hf : ∀ (q : {x // x ∈ ps}) (u : SourceValue F),
        matchPatternWith NarrowRec.W.constant d types heap q.1 u =
          matchPatternWith MultiStarkSource.Recursion.W.constant d types heap q.1 u :=
      fun q u => matchPatternWith_narrow_fast d hd types q.1 (h q.1 q.2) heap u
    cases v <;> simp only [matchPatternWith, hf]
  | .record head ps, h, heap, v => by
    rw [narrowPatOk, narrowPatOkList_iff] at h
    cases v with
    | construct name ctor vs =>
      simp only [matchPatternWith]
      refine ite_congr rfl (fun _ => rfl) fun _ => ?_
      simp only [bind, Except.bind, pure, Except.pure]
      refine ite_congr rfl (fun _ => rfl) fun _ => ?_
      exact matchListWith_congr'
        (fun child u => by
          cases child with
          | none => rfl
          | some q => exact matchPatternWith_narrow_fast d hd types q.1 (h q.1 q.2) heap u)
        _ vs
    | field _ | tuple _ | ptr _ _ => simp only [matchPatternWith]
  | .orElse l r _, h, heap, v => by
    simp only [narrowPatOk, Bool.and_eq_true] at h
    have ihl := matchPatternWith_narrow_fast d hd types l h.1 heap v
    have ihr := matchPatternWith_narrow_fast d hd types r h.2 heap v
    simp only [matchPatternWith, ihl, ihr]
termination_by p => sizeOf p
decreasing_by
  all_goals simp_wf
  all_goals first | omega | (have := List.sizeOf_lt_of_mem q.2; omega)

private theorem patAgree_narrow_of_rec_fast {types : Types} {p : Generic.Pattern F}
    (hrec : PatAgree MultiStarkSource.Recursion.W MultiStarkSource.Aggregate.W types p)
    (hp : narrowPatOk narrowGlobalTrie p = true) :
    PatAgree NarrowRec.W MultiStarkSource.Aggregate.W types p := by
  intro heap v
  show matchPatternWith NarrowRec.W.constant NarrowRec.W.constDepth types heap p v = _
  rw [NarrowRec.world_constDepth_eq_rec,
    matchPatternWith_narrow_fast MultiStarkSource.Recursion.W.constDepth narrow_constDepth_ge2
      types p hp heap v]
  exact hrec heap v

mutual
private def narrowFastExprOk (gTrie : NarrowByteTrie (Generic.Ty × Bool))
    (exTrie : NarrowByteTrie Unit) : Generic.Expr F → Bool
  | .literal _ | .var _ | .global _ none => true
  | .global name (some type) =>
    match gTrie.lookup name.toByteArray.data.toList with
    | some (ty', _) => ty' == type
    | none => false
  | .tuple es | .array es | .construct _ _ _ es | .constructAs _ _ _ es | .record _ es
  | .update _ es | .builtin _ es => narrowFastExprOkList gTrie exTrie es
  | .repeat e _ | .index e _ | .slice e _ _ | .member e _ | .project e _ | .store e | .load e
  | .hint _ e _ | .neg e | .control _ e => narrowFastExprOk gTrie exTrie e
  | .letValue p e b =>
    narrowPatOk gTrie p && narrowFastExprOk gTrie exTrie e && narrowFastExprOk gTrie exTrie b
  | .binary _ l r => narrowFastExprOk gTrie exTrie l && narrowFastExprOk gTrie exTrie r
  | .call name _ es =>
    let bs := name.toByteArray.data.toList
    (bs.head? != some 36) && (exTrie.lookup bs).isNone && narrowFastExprOkList gTrie exTrie es
  | .matchValue e arms =>
    narrowFastExprOk gTrie exTrie e && narrowFastExprOkArms gTrie exTrie arms

private def narrowFastExprOkList (gTrie : NarrowByteTrie (Generic.Ty × Bool))
    (exTrie : NarrowByteTrie Unit) : List (Generic.Expr F) → Bool
  | [] => true
  | e :: es => narrowFastExprOk gTrie exTrie e && narrowFastExprOkList gTrie exTrie es

private def narrowFastExprOkArms (gTrie : NarrowByteTrie (Generic.Ty × Bool))
    (exTrie : NarrowByteTrie Unit) : List (Generic.Pattern F × Generic.Expr F) → Bool
  | [] => true
  | (p, b) :: arms =>
    narrowPatOk gTrie p && narrowFastExprOk gTrie exTrie b && narrowFastExprOkArms gTrie exTrie arms
end

private theorem narrowFastExprOkList_iff {gTrie : NarrowByteTrie (Generic.Ty × Bool)}
    {exTrie : NarrowByteTrie Unit} {es : List (Generic.Expr F)} :
    narrowFastExprOkList gTrie exTrie es = true ↔
      ∀ e ∈ es, narrowFastExprOk gTrie exTrie e = true := by
  induction es with
  | nil => simp [narrowFastExprOkList]
  | cons e es ih =>
    simp only [narrowFastExprOkList, Bool.and_eq_true, ih, List.mem_cons, forall_eq_or_imp]

private theorem narrowFastExprOkArms_iff {gTrie : NarrowByteTrie (Generic.Ty × Bool)}
    {exTrie : NarrowByteTrie Unit} {arms : List (Generic.Pattern F × Generic.Expr F)} :
    narrowFastExprOkArms gTrie exTrie arms = true ↔
      ∀ a ∈ arms, narrowPatOk gTrie a.1 = true ∧ narrowFastExprOk gTrie exTrie a.2 = true := by
  induction arms with
  | nil => simp [narrowFastExprOkArms]
  | cons a arms ih =>
    rcases a with ⟨p, b⟩
    simp only [narrowFastExprOkArms, Bool.and_eq_true, ih, List.mem_cons, forall_eq_or_imp]

private theorem narrowFastExprOk_toExpr {gTrie : NarrowByteTrie (Generic.Ty × Bool)}
    {exTrie : NarrowByteTrie Unit} :
    ∀ (p : Generic.Pattern F) (e : Generic.Expr F),
      narrowPatOk gTrie p = true → Consts.toExpr p = .ok e →
      narrowFastExprOk gTrie exTrie e = true
  | .literal _, e, _, h => by
    simp only [Consts.toExpr, pure, Except.pure, Except.ok.injEq] at h; subst h; rfl
  | .global n (some t), e, hp, h => by
    simp only [Consts.toExpr, pure, Except.pure, Except.ok.injEq] at h; subst h
    simpa [narrowPatOk, narrowFastExprOk] using hp
  | .global _ none, _, hp, _ => by simp [narrowPatOk] at hp
  | .load p, e, hp, h => by
    simp only [narrowPatOk] at hp
    simp only [Consts.toExpr, bind, Except.bind] at h
    cases hpe : Consts.toExpr p with
    | error _ => simp [hpe] at h
    | ok e' =>
      rw [hpe] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      exact narrowFastExprOk_toExpr p e' hp hpe
  | .repeat p _, e, hp, h => by
    simp only [narrowPatOk] at hp
    simp only [Consts.toExpr, bind, Except.bind] at h
    cases hpe : Consts.toExpr p with
    | error _ => simp [hpe] at h
    | ok e' =>
      rw [hpe] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      exact narrowFastExprOk_toExpr p e' hp hpe
  | .tuple ps, e, hp, h => by
    simp only [narrowPatOk] at hp
    simp only [Consts.toExpr, bind, Except.bind] at h
    cases hm : ps.mapM Consts.toExpr with
    | error _ => simp [hm] at h
    | ok es =>
      rw [hm] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      rw [narrowFastExprOk, narrowFastExprOkList_iff]
      exact narrowFastExprOk_toExpr_list ps es hp hm
  | .array ps, e, hp, h => by
    simp only [narrowPatOk] at hp
    simp only [Consts.toExpr, bind, Except.bind] at h
    cases hm : ps.mapM Consts.toExpr with
    | error _ => simp [hm] at h
    | ok es =>
      rw [hm] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      rw [narrowFastExprOk, narrowFastExprOkList_iff]
      exact narrowFastExprOk_toExpr_list ps es hp hm
  | .record _ ps, e, hp, h => by
    simp only [narrowPatOk] at hp
    simp only [Consts.toExpr, bind, Except.bind] at h
    cases hm : ps.mapM Consts.toExpr with
    | error _ => simp [hm] at h
    | ok es =>
      rw [hm] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      rw [narrowFastExprOk, narrowFastExprOkList_iff]
      exact narrowFastExprOk_toExpr_list ps es hp hm
  | .construct (.named _ _) _ ps, e, hp, h => by
    simp only [narrowPatOk] at hp
    simp only [Consts.toExpr, bind, Except.bind] at h
    cases hm : ps.mapM Consts.toExpr with
    | error _ => simp [hm] at h
    | ok es =>
      rw [hm] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      rw [narrowFastExprOk, narrowFastExprOkList_iff]
      exact narrowFastExprOk_toExpr_list ps es hp hm
  | .constructAs _ _ _ ps, e, hp, h => by
    simp only [narrowPatOk] at hp
    simp only [Consts.toExpr, bind, Except.bind] at h
    cases hm : ps.mapM Consts.toExpr with
    | error _ => simp [hm] at h
    | ok es =>
      rw [hm] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      rw [narrowFastExprOk, narrowFastExprOkList_iff]
      exact narrowFastExprOk_toExpr_list ps es hp hm
  | .construct .field _ _, _, _, h | .construct (.param _) _ _, _, _, h
  | .construct (.ptr _) _ _, _, _, h | .construct (.array _ _) _ _, _, _, h
  | .construct (.tuple _) _ _, _, _, h | .orElse .., _, _, h | .wildcard, _, _, h
  | .bind _, _, _, h => by
    simp [Consts.toExpr, throw, throwThe, MonadExceptOf.throw] at h
termination_by p => sizeOf p
where
  narrowFastExprOk_toExpr_list :
      ∀ (ps : List (Generic.Pattern F)) (es : List (Generic.Expr F)),
        narrowPatOkList gTrie ps = true → ps.mapM Consts.toExpr = .ok es →
        ∀ e ∈ es, narrowFastExprOk gTrie exTrie e = true
    | [], es, _, h => by
      simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h; subst h; simp
    | p :: ps, es, hp, h => by
      simp only [narrowPatOkList, Bool.and_eq_true] at hp
      simp only [List.mapM_cons, bind, Except.bind] at h
      cases hpe : Consts.toExpr p with
      | error _ => simp [hpe] at h
      | ok e =>
        rw [hpe] at h
        cases hps : ps.mapM Consts.toExpr with
        | error _ => simp [hps] at h
        | ok rest =>
          rw [hps] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact narrowFastExprOk_toExpr p x hp.1 hpe
          · exact narrowFastExprOk_toExpr_list ps rest hp.2 hps x hx
termination_by ps => sizeOf ps

private theorem subClosed_narrow_of_rec_fast {types : Types} {e : Generic.Expr F}
    (hrec : SubClosed MultiStarkSource.Recursion.W MultiStarkSource.Aggregate.W IsRecCallee types e)
    (hno : narrowFastExprOk narrowGlobalTrie narrowExcludedTrie e = true) :
    SubClosed NarrowRec.W MultiStarkSource.Aggregate.W IsNarrowShared types e := by
  induction hrec with
  | literal => exact .literal
  | var => exact .var
  | @global types' name ty agree _ ih =>
    simp only [narrowFastExprOk] at hno
    cases hlu : narrowGlobalTrie.lookup name.toByteArray.data.toList with
    | none => simp [hlu] at hno
    | some pair =>
      rcases pair with ⟨ty', isLit⟩
      simp only [hlu, beq_iff_eq] at hno
      subst hno
      cases isLit with
      | true =>
        obtain ⟨hconc, val, h1, h2⟩ := narrowGlobalTrie_lookup_ok hlu
        have hsub := ty_subst_of_concrete' types' ty' hconc
        refine .global (fun p hp => ?_) (fun p b hp hb => ?_)
        · rw [hsub] at hp ⊢
          rw [h1, Except.ok.injEq] at hp; subst hp
          simpa only [hsub] using agree _ (by rw [hsub]; exact h2)
        · rw [hsub] at hp
          rw [h1, Except.ok.injEq] at hp; subst hp
          simp only [Consts.toExpr, pure, Except.pure, Except.ok.injEq] at hb; subst hb
          exact .literal
      | false =>
        obtain ⟨hconc, pat, h1, h2, hpat⟩ := narrowGlobalTrie_lookup_ok hlu
        have hsub := ty_subst_of_concrete' types' ty' hconc
        refine .global (fun p hp => ?_) (fun p b hp hb => ?_)
        · rw [hsub] at hp ⊢
          rw [h1, Except.ok.injEq] at hp; subst hp
          simpa only [hsub] using agree _ (by rw [hsub]; exact h2)
        · rw [hsub] at hp
          rw [h1, Except.ok.injEq] at hp; subst hp
          exact ih pat b (by rw [hsub]; exact h2) hb
            (narrowFastExprOk_toExpr pat b (narrowPatOk_of_rank0 pat hpat) hb)
  | globalNone => exact .globalNone
  | tuple _ ih =>
    rw [narrowFastExprOk, narrowFastExprOkList_iff] at hno
    exact .tuple fun e he => ih e he (hno e he)
  | array _ ih =>
    rw [narrowFastExprOk, narrowFastExprOkList_iff] at hno
    exact .array fun e he => ih e he (hno e he)
  | «repeat» _ ih => exact .«repeat» (ih hno)
  | index _ ih => exact .index (ih hno)
  | slice _ ih => exact .slice (ih hno)
  | construct _ ih =>
    rw [narrowFastExprOk, narrowFastExprOkList_iff] at hno
    exact .construct fun e he => ih e he (hno e he)
  | constructAs _ ih =>
    rw [narrowFastExprOk, narrowFastExprOkList_iff] at hno
    exact .constructAs fun e he => ih e he (hno e he)
  | record _ ih =>
    rw [narrowFastExprOk, narrowFastExprOkList_iff] at hno
    exact .record fun e he => ih e he (hno e he)
  | member _ ih => exact .member (ih hno)
  | update _ ih =>
    rw [narrowFastExprOk, narrowFastExprOkList_iff] at hno
    exact .update fun e he => ih e he (hno e he)
  | builtin _ ih =>
    rw [narrowFastExprOk, narrowFastExprOkList_iff] at hno
    exact .builtin fun e he => ih e he (hno e he)
  | project _ ih => exact .project (ih hno)
  | letValue pat _ _ ih₁ ih₂ =>
    simp only [narrowFastExprOk, Bool.and_eq_true] at hno
    exact .letValue (patAgree_narrow_of_rec_fast pat hno.1.1) (ih₁ hno.1.2) (ih₂ hno.2)
  | store _ ih => exact .store (ih hno)
  | load _ ih => exact .load (ih hno)
  | hint _ ih => exact .hint (ih hno)
  | neg _ ih => exact .neg (ih hno)
  | binary _ _ ih₁ ih₂ =>
    simp only [narrowFastExprOk, Bool.and_eq_true] at hno
    exact .binary (ih₁ hno.1) (ih₂ hno.2)
  | @call _ name _ _ _ _ ih =>
    simp only [narrowFastExprOk, Bool.and_eq_true, bne_iff_ne, narrowFastExprOkList_iff] at hno
    exact .call
      (isNarrowShared_instanceName (not_mem_narrowExcluded_of_trie_isNone hno.1.2)
        (head_ne_of_bytes hno.1.1))
      (fun e he => ih e he (hno.2 e he))
  | matchValue _ pats _ ih₁ ih₂ =>
    simp only [narrowFastExprOk, Bool.and_eq_true, narrowFastExprOkArms_iff] at hno
    exact .matchValue (ih₁ hno.1)
      (fun a ha => patAgree_narrow_of_rec_fast (pats a ha) (hno.2 a ha).1)
      (fun a ha => ih₂ a ha (hno.2 a ha).2)
  | control _ ih => exact .control (ih hno)

/-! ### Public syntactic predicate compatibility (`patGlobalsOk`, `exprOk`, `patAgree_narrow_of_rec`, `subClosed_narrow_of_rec`) -/

mutual
/-- Pure syntactic check that every global constant in a pattern is concrete and in `gs`. -/
def patGlobalsOk (gs : List (String × Generic.Ty)) : Generic.Pattern F → Bool
  | .literal _ | .wildcard | .bind _ => true
  | .global name (some type) => type.concrete && gs.contains (name, type)
  | .global _ none => false
  | .load p | .repeat p _ => patGlobalsOk gs p
  | .tuple ps | .array ps | .construct _ _ ps | .constructAs _ _ _ ps | .record _ ps =>
      patGlobalsOkList gs ps
  | .orElse l r _ => patGlobalsOk gs l && patGlobalsOk gs r

def patGlobalsOkList (gs : List (String × Generic.Ty)) : List (Generic.Pattern F) → Bool
  | [] => true
  | p :: ps => patGlobalsOk gs p && patGlobalsOkList gs ps
end

private theorem patGlobalsOkList_iff {gs : List (String × Generic.Ty)}
    {ps : List (Generic.Pattern F)} :
    patGlobalsOkList gs ps = true ↔ ∀ p ∈ ps, patGlobalsOk gs p = true := by
  induction ps with
  | nil => simp [patGlobalsOkList]
  | cons p ps ih =>
    simp only [patGlobalsOkList, Bool.and_eq_true, ih, List.mem_cons, forall_eq_or_imp]

private theorem narrowPatOk_of_patGlobalsOk :
    ∀ p : Generic.Pattern F, patGlobalsOk NarrowRec.narrowGlobals p = true →
      narrowPatOk narrowGlobalTrie p = true
  | .literal _, _ | .wildcard, _ | .bind _, _ => rfl
  | .global name (some type), h => by
    simp only [patGlobalsOk, Bool.and_eq_true, List.contains_iff_mem] at h
    have ht := List.all_eq_true.mp narrowGlobals_in_trie (name, type) h.2
    simpa [narrowPatOk] using ht
  | .global _ none, h => by simp [patGlobalsOk] at h
  | .load p, h => narrowPatOk_of_patGlobalsOk p h
  | .repeat p _, h => narrowPatOk_of_patGlobalsOk p h
  | .tuple ps, h | .array ps, h | .construct _ _ ps, h | .constructAs _ _ _ ps, h
  | .record _ ps, h => by
    rw [patGlobalsOk, patGlobalsOkList_iff] at h
    rw [narrowPatOk, narrowPatOkList_iff]
    exact fun q hq => narrowPatOk_of_patGlobalsOk q (h q hq)
  | .orElse l r _, h => by
    simp only [patGlobalsOk, Bool.and_eq_true] at h
    simp only [narrowPatOk, Bool.and_eq_true]
    exact ⟨narrowPatOk_of_patGlobalsOk l h.1, narrowPatOk_of_patGlobalsOk r h.2⟩
termination_by p => sizeOf p
decreasing_by
  all_goals simp_wf
  all_goals first | omega | (have := List.sizeOf_lt_of_mem hq; omega)

theorem patAgree_narrow_of_rec {types : Types} {p : Generic.Pattern F}
    (hrec : PatAgree MultiStarkSource.Recursion.W MultiStarkSource.Aggregate.W types p)
    (hp : patGlobalsOk NarrowRec.narrowGlobals p = true) :
    PatAgree NarrowRec.W MultiStarkSource.Aggregate.W types p :=
  patAgree_narrow_of_rec_fast hrec (narrowPatOk_of_patGlobalsOk p hp)

mutual
/-- Pure syntactic check that an expression makes no excluded/`$` calls and only references
concrete globals in `gs` (both in expression and pattern position). -/
def exprOk (excluded : List String) (gs : List (String × Generic.Ty)) : Generic.Expr F → Bool
  | .literal _ | .var _ | .global _ none => true
  | .global name (some type) => type.concrete && gs.contains (name, type)
  | .tuple es | .array es | .construct _ _ _ es | .constructAs _ _ _ es | .record _ es
  | .update _ es | .builtin _ es => exprOkList excluded gs es
  | .repeat e _ | .index e _ | .slice e _ _ | .member e _ | .project e _ | .store e | .load e
  | .hint _ e _ | .neg e | .control _ e => exprOk excluded gs e
  | .letValue p e b => patGlobalsOk gs p && exprOk excluded gs e && exprOk excluded gs b
  | .binary _ l r => exprOk excluded gs l && exprOk excluded gs r
  | .call name _ es =>
    !(excluded.contains name) && (name.toList.head? != some '$') && exprOkList excluded gs es
  | .matchValue e arms => exprOk excluded gs e && exprOkArms excluded gs arms

def exprOkList (excluded : List String) (gs : List (String × Generic.Ty)) :
    List (Generic.Expr F) → Bool
  | [] => true
  | e :: es => exprOk excluded gs e && exprOkList excluded gs es

def exprOkArms (excluded : List String) (gs : List (String × Generic.Ty)) :
    List (Generic.Pattern F × Generic.Expr F) → Bool
  | [] => true
  | (p, b) :: arms => patGlobalsOk gs p && exprOk excluded gs b && exprOkArms excluded gs arms
end

private theorem exprOkList_iff {excluded : List String} {gs : List (String × Generic.Ty)}
    {es : List (Generic.Expr F)} :
    exprOkList excluded gs es = true ↔ ∀ e ∈ es, exprOk excluded gs e = true := by
  induction es with
  | nil => simp [exprOkList]
  | cons e es ih =>
    simp only [exprOkList, Bool.and_eq_true, ih, List.mem_cons, forall_eq_or_imp]

private theorem exprOkArms_iff {excluded : List String} {gs : List (String × Generic.Ty)}
    {arms : List (Generic.Pattern F × Generic.Expr F)} :
    exprOkArms excluded gs arms = true ↔
      ∀ a ∈ arms, patGlobalsOk gs a.1 = true ∧ exprOk excluded gs a.2 = true := by
  induction arms with
  | nil => simp [exprOkArms]
  | cons a arms ih =>
    rcases a with ⟨p, b⟩
    simp only [exprOkArms, Bool.and_eq_true, ih, List.mem_cons, forall_eq_or_imp]

/-- Any expression `SubClosed` from `Recursion.W` to `Aggregate.W` that passes `exprOk`
(no excluded calls, concrete globals in `narrowGlobals`) is `SubClosed` from `NarrowRec.W` to
`Aggregate.W` over `IsNarrowShared`. -/
theorem subClosed_narrow_of_rec {types : Types} {e : Generic.Expr F}
    (hrec : SubClosed MultiStarkSource.Recursion.W MultiStarkSource.Aggregate.W IsRecCallee types e)
    (hno : exprOk NarrowRecElab.narrowExcluded NarrowRec.narrowGlobals e = true) :
    SubClosed NarrowRec.W MultiStarkSource.Aggregate.W IsNarrowShared types e := by
  induction hrec with
  | literal => exact .literal
  | var => exact .var
  | @global types' name ty agree body _ =>
    simp only [exprOk, Bool.and_eq_true, List.contains_iff_mem] at hno
    have ht := List.all_eq_true.mp narrowGlobals_in_trie (name, ty) hno.2
    cases hlu : narrowGlobalTrie.lookup name.toByteArray.data.toList with
    | none => simp [hlu] at ht
    | some pair =>
      rcases pair with ⟨ty', isLit⟩
      simp only [hlu, beq_iff_eq] at ht
      subst ht
      cases isLit with
      | true =>
        obtain ⟨hconc, val, h1, h2⟩ := narrowGlobalTrie_lookup_ok hlu
        have hsub := ty_subst_of_concrete' types' ty' hconc
        refine .global (fun p hp => ?_) (fun p b hp hb => ?_)
        · rw [hsub] at hp ⊢
          rw [h1, Except.ok.injEq] at hp; subst hp
          simpa only [hsub] using agree _ (by rw [hsub]; exact h2)
        · rw [hsub] at hp
          rw [h1, Except.ok.injEq] at hp; subst hp
          simp only [Consts.toExpr, pure, Except.pure, Except.ok.injEq] at hb; subst hb
          exact .literal
      | false =>
        obtain ⟨hconc, pat, h1, h2, hpat⟩ := narrowGlobalTrie_lookup_ok hlu
        have hsub := ty_subst_of_concrete' types' ty' hconc
        refine .global (fun p hp => ?_) (fun p b hp hb => ?_)
        · rw [hsub] at hp ⊢
          rw [h1, Except.ok.injEq] at hp; subst hp
          simpa only [hsub] using agree _ (by rw [hsub]; exact h2)
        · rw [hsub] at hp
          rw [h1, Except.ok.injEq] at hp; subst hp
          exact subClosed_narrow_of_rec_fast (body pat b (by rw [hsub]; exact h2) hb)
            (narrowFastExprOk_toExpr pat b (narrowPatOk_of_rank0 pat hpat) hb)
  | globalNone => exact .globalNone
  | tuple _ ih =>
    rw [exprOk, exprOkList_iff] at hno
    exact .tuple fun e he => ih e he (hno e he)
  | array _ ih =>
    rw [exprOk, exprOkList_iff] at hno
    exact .array fun e he => ih e he (hno e he)
  | «repeat» _ ih => exact .«repeat» (ih hno)
  | index _ ih => exact .index (ih hno)
  | slice _ ih => exact .slice (ih hno)
  | construct _ ih =>
    rw [exprOk, exprOkList_iff] at hno
    exact .construct fun e he => ih e he (hno e he)
  | constructAs _ ih =>
    rw [exprOk, exprOkList_iff] at hno
    exact .constructAs fun e he => ih e he (hno e he)
  | record _ ih =>
    rw [exprOk, exprOkList_iff] at hno
    exact .record fun e he => ih e he (hno e he)
  | member _ ih => exact .member (ih hno)
  | update _ ih =>
    rw [exprOk, exprOkList_iff] at hno
    exact .update fun e he => ih e he (hno e he)
  | builtin _ ih =>
    rw [exprOk, exprOkList_iff] at hno
    exact .builtin fun e he => ih e he (hno e he)
  | project _ ih => exact .project (ih hno)
  | letValue pat _ _ ih₁ ih₂ =>
    simp only [exprOk, Bool.and_eq_true] at hno
    exact .letValue (patAgree_narrow_of_rec pat hno.1.1) (ih₁ hno.1.2) (ih₂ hno.2)
  | store _ ih => exact .store (ih hno)
  | load _ ih => exact .load (ih hno)
  | hint _ ih => exact .hint (ih hno)
  | neg _ ih => exact .neg (ih hno)
  | binary _ _ ih₁ ih₂ =>
    simp only [exprOk, Bool.and_eq_true] at hno
    exact .binary (ih₁ hno.1) (ih₂ hno.2)
  | @call _ name _ _ _ _ ih =>
    simp only [exprOk, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, exprOkList_iff] at hno
    have hnotMem : name ∉ NarrowRecElab.narrowExcluded := by
      intro hm; exact Bool.noConfusion (hno.1.1.symm.trans (List.contains_iff_mem.mpr hm))
    exact .call (isNarrowShared_instanceName hnotMem hno.1.2) (fun e he => ih e he (hno.2 e he))
  | matchValue _ pats _ ih₁ ih₂ =>
    simp only [exprOk, Bool.and_eq_true, exprOkArms_iff] at hno
    exact .matchValue (ih₁ hno.1)
      (fun a ha => patAgree_narrow_of_rec (pats a ha) (hno.2 a ha).1)
      (fun a ha => ih₂ a ha (hno.2 a ha).2)
  | control _ ih => exact .control (ih hno)

/-! ## Shared function correspondence `NarrowRec ↔ Recursion` (O(N), zero AST `BEq`) -/

/-- A function of `NarrowRec` is either excluded, semantically overridden (`blake3Overrides`),
or agrees in `(name, typeParams, params, body)` with a function in
`MultiStarkSource.Recursion.functions`. -/
def FnSharedWithRec (f : Generic.Function F) : Prop :=
  f.name ∈ NarrowRecElab.narrowExcluded ∨
  f.name ∈ NarrowRecElab.blake3Overrides ∨
  ∃ r ∈ MultiStarkSource.Recursion.functions,
    f.name = r.name ∧ f.typeParams = r.typeParams ∧ f.params = r.params ∧ f.body = r.body

theorem fnShared_of_mem {f r : Generic.Function F}
    (hr : r ∈ MultiStarkSource.Recursion.functions)
    (hn : f.name = r.name) (htp : f.typeParams = r.typeParams)
    (hp : f.params = r.params) (hb : f.body = r.body) :
    FnSharedWithRec f :=
  .inr (.inr ⟨r, hr, hn, htp, hp, hb⟩)

theorem fnShared_of_excluded {f : Generic.Function F} {s : String}
    (hs : s ∈ NarrowRecElab.narrowExcluded) (hn : f.name = s) :
    FnSharedWithRec f :=
  .inl (hn ▸ hs)

theorem fnShared_of_override {f : Generic.Function F} {s : String}
    (hs : s ∈ NarrowRecElab.blake3Overrides) (hn : f.name = s) :
    FnSharedWithRec f :=
  .inr (.inl (hn ▸ hs))

end Refine.Outer

namespace Refine.Outer.NarrowRecElab
open Lean Elab Command

/-- Emits `Refine.Outer.narrow_shared_with_rec : ∀ f ∈ NarrowRec.functions, FnSharedWithRec f`
in O(N) kernel steps using `let`-shared suffix peeling and `rfl` on pointer-shared function
constants (zero `GetElem`, zero `decide +kernel`, zero AST `BEq` traversal). -/
elab "#narrow_shared_facts" : command => do
  let nFns := Refine.Outer.NarrowRec.functions
  let rFns := MultiStarkSource.Recursion.functions
  let mut rIdx : Std.HashMap String Nat := {}
  let mut idx := 0
  for r in rFns do
    rIdx := rIdx.insert r.name idx
    idx := idx + 1
  let mut exIdx : Std.HashMap String Nat := {}
  let mut eidx := 0
  for s in narrowExcluded do
    exIdx := exIdx.insert s eidx
    eidx := eidx + 1
  let mut ovIdx : Std.HashMap String Nat := {}
  let mut oidx := 0
  for s in blake3Overrides do
    ovIdx := ovIdx.insert s oidx
    oidx := oidx + 1
  let mut missing : List String := []
  for f in nFns do
    if !exIdx.contains f.name && !ovIdx.contains f.name then
      match rIdx[f.name]? with
      | none => missing := missing ++ [s!"{f.name} (not in Recursion)"]
      | some k =>
        let r := rFns[k]!
        if !(f.name == r.name && f.typeParams == r.typeParams && f.params == r.params && f.body == r.body) then
          missing := missing ++ [s!"{f.name} (differs from Recursion)"]
  unless missing.isEmpty do
    throwError m!"narrowExcluded is incomplete or mismatched:\n{"\n".intercalate missing}"
  let fieldType := mkConst ``MultiStark.F
  let fnType := mkApp (mkConst ``Aiur.Generic.Function) fieldType
  let strType := mkConst ``String
  let fnListType := mkApp (mkConst ``List [0]) fnType
  let strListType := mkApp (mkConst ``List [0]) strType
  let pred := mkConst ``Refine.Outer.FnSharedWithRec
  let recFnsConst := mkConst ``MultiStarkSource.Recursion.functions
  let exListConst := mkConst ``Refine.Outer.NarrowRecElab.narrowExcluded
  let ovListConst := mkConst ``Refine.Outer.NarrowRecElab.blake3Overrides
  let mkArr (a b : Lean.Expr) : Lean.Expr := Lean.Expr.forallE `_ a b .default
  let mkMem (ty listTy listVal x : Lean.Expr) : Lean.Expr :=
    mkAppN (mkConst ``Membership.mem [0, 0])
      #[ty, listTy, mkApp (mkConst ``List.instMembership [0]) ty, listVal, x]
  let mkAllMem (ty listTy curList targetList : Lean.Expr) : Lean.Expr :=
    Lean.Expr.forallE `x ty
      (mkArr (mkMem ty listTy curList (mkBVar 0)) (mkMem ty listTy targetList (mkBVar 1)))
      .default
  let rConsts : Array Lean.Expr := rFns.toArray.map fun r =>
    mkConst (MultiStarkSource.Elab.functionName `MultiStarkSource.Recursion r.name)
  let mut rSuf : Array Lean.Expr := Array.replicate (rConsts.size + 1) (mkApp (mkConst ``List.nil [0]) fnType)
  for i in [0:rConsts.size] do
    let j := rConsts.size - 1 - i
    rSuf := rSuf.set! j (mkApp3 (mkConst ``List.cons [0]) fnType rConsts[j]! rSuf[j + 1]!)
  let exConsts : Array Lean.Expr := narrowExcluded.toArray.map fun s => Lean.toExpr s
  let mut exSuf : Array Lean.Expr := Array.replicate (exConsts.size + 1) (mkApp (mkConst ``List.nil [0]) strType)
  for i in [0:exConsts.size] do
    let j := exConsts.size - 1 - i
    exSuf := exSuf.set! j (mkApp3 (mkConst ``List.cons [0]) strType exConsts[j]! exSuf[j + 1]!)
  let ovConsts : Array Lean.Expr := blake3Overrides.toArray.map fun s => Lean.toExpr s
  let mut ovSuf : Array Lean.Expr := Array.replicate (ovConsts.size + 1) (mkApp (mkConst ``List.nil [0]) strType)
  for i in [0:ovConsts.size] do
    let j := ovConsts.size - 1 - i
    ovSuf := ovSuf.set! j (mkApp3 (mkConst ``List.cons [0]) strType ovConsts[j]! ovSuf[j + 1]!)
  let proofVal : Lean.Expr ← liftTermElabM do
    let rec buildRecLets (i : Nat) (curH : Lean.Expr) (rMems : Array Lean.Expr) :
        MetaM Lean.Expr := do
      if h : i < rConsts.size then
        let a := rConsts[i]
        let tail := rSuf[i + 1]!
        let stepVal := mkAppN (mkConst ``Refine.Outer.mem_step)
          #[fnType, a, tail, recFnsConst, curH]
        let stepTy := mkApp2 (mkConst ``And)
          (mkMem fnType fnListType recFnsConst a)
          (mkAllMem fnType fnListType tail recFnsConst)
        Meta.withLetDecl (`rp ++ Name.mkNum .anonymous i) stepTy stepVal fun p => do
          let memA := mkAppN (mkConst ``And.left)
            #[mkMem fnType fnListType recFnsConst a,
              mkAllMem fnType fnListType tail recFnsConst, p]
          let nextH := mkAppN (mkConst ``And.right)
            #[mkMem fnType fnListType recFnsConst a,
              mkAllMem fnType fnListType tail recFnsConst, p]
          let body ← buildRecLets (i + 1) nextH (rMems.push memA)
          Meta.mkLetFVars #[p] body
      else
        let rec buildExLets (j : Nat) (curE : Lean.Expr) (eMems : Array Lean.Expr) :
            MetaM Lean.Expr := do
          if h' : j < exConsts.size then
            let s := exConsts[j]
            let tail := exSuf[j + 1]!
            let stepVal := mkAppN (mkConst ``Refine.Outer.mem_step)
              #[strType, s, tail, exListConst, curE]
            let stepTy := mkApp2 (mkConst ``And)
              (mkMem strType strListType exListConst s)
              (mkAllMem strType strListType tail exListConst)
            Meta.withLetDecl (`ep ++ Name.mkNum .anonymous j) stepTy stepVal fun p => do
              let memS := mkAppN (mkConst ``And.left)
                #[mkMem strType strListType exListConst s,
                  mkAllMem strType strListType tail exListConst, p]
              let nextE := mkAppN (mkConst ``And.right)
                #[mkMem strType strListType exListConst s,
                  mkAllMem strType strListType tail exListConst, p]
              let body ← buildExLets (j + 1) nextE (eMems.push memS)
              Meta.mkLetFVars #[p] body
          else
            let rec buildOvLets (k : Nat) (curO : Lean.Expr) (oMems : Array Lean.Expr) :
                MetaM Lean.Expr := do
              if h'' : k < ovConsts.size then
                let s := ovConsts[k]
                let tail := ovSuf[k + 1]!
                let stepVal := mkAppN (mkConst ``Refine.Outer.mem_step)
                  #[strType, s, tail, ovListConst, curO]
                let stepTy := mkApp2 (mkConst ``And)
                  (mkMem strType strListType ovListConst s)
                  (mkAllMem strType strListType tail ovListConst)
                Meta.withLetDecl (`op ++ Name.mkNum .anonymous k) stepTy stepVal fun p => do
                  let memS := mkAppN (mkConst ``And.left)
                    #[mkMem strType strListType ovListConst s,
                      mkAllMem strType strListType tail ovListConst, p]
                  let nextO := mkAppN (mkConst ``And.right)
                    #[mkMem strType strListType ovListConst s,
                      mkAllMem strType strListType tail ovListConst, p]
                  let body ← buildOvLets (k + 1) nextO (oMems.push memS)
                  Meta.mkLetFVars #[p] body
              else
                let mut tailList := mkApp (mkConst ``List.nil [0]) fnType
                let mut tailProof := mkApp2 (mkConst ``Refine.Outer.forall_mem_nil_intro) fnType pred
                for f in nFns.reverse do
                  let fConst := mkConst (MultiStarkSource.Elab.functionName `Refine.Outer.NarrowRec f.name)
                  let fProof : Lean.Expr :=
                    match exIdx[f.name]? with
                    | some ej =>
                      let sExpr := exConsts[ej]!
                      mkAppN (mkConst ``Refine.Outer.fnShared_of_excluded)
                        #[fConst, sExpr, eMems[ej]!,
                          mkApp2 (mkConst ``Eq.refl [1]) strType sExpr]
                    | none =>
                      match ovIdx[f.name]? with
                      | some oj =>
                        let sExpr := ovConsts[oj]!
                        mkAppN (mkConst ``Refine.Outer.fnShared_of_override)
                          #[fConst, sExpr, oMems[oj]!,
                            mkApp2 (mkConst ``Eq.refl [1]) strType sExpr]
                      | none =>
                        let rk := rIdx[f.name]!
                        let rConst := rConsts[rk]!
                        mkAppN (mkConst ``Refine.Outer.fnShared_of_mem)
                          #[fConst, rConst, rMems[rk]!,
                            mkApp2 (mkConst ``Eq.refl [1]) strType (mkProj ``Aiur.Generic.Function 0 rConst),
                            mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``List [0]) strType)
                              (mkProj ``Aiur.Generic.Function 1 rConst),
                            mkApp2 (mkConst ``Eq.refl [1])
                              (mkApp (mkConst ``List [0]) (mkApp2 (mkConst ``Prod [0, 0]) strType (mkConst ``Aiur.Generic.Ty)))
                              (mkProj ``Aiur.Generic.Function 2 rConst),
                            mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``Aiur.Generic.Expr) fieldType)
                              (mkProj ``Aiur.Generic.Function 4 rConst)]
                  tailProof := mkAppN (mkConst ``Refine.Outer.forall_mem_cons_intro)
                    #[fnType, pred, fConst, tailList, fProof, tailProof]
                  tailList := mkApp3 (mkConst ``List.cons [0]) fnType fConst tailList
                return tailProof
            let ovId := Lean.Expr.lam `x strType
              (Lean.Expr.lam `hx (mkMem strType strListType ovListConst (mkBVar 0)) (mkBVar 0) .default)
              .default
            buildOvLets 0 ovId #[]
        let exId := Lean.Expr.lam `x strType
          (Lean.Expr.lam `hx (mkMem strType strListType exListConst (mkBVar 0)) (mkBVar 0) .default)
          .default
        buildExLets 0 exId #[]
    let recId := Lean.Expr.lam `x fnType
      (Lean.Expr.lam `hx (mkMem fnType fnListType recFnsConst (mkBVar 0)) (mkBVar 0) .default)
      .default
    buildRecLets 0 recId #[]
  let thmType : Lean.Expr :=
    Lean.Expr.forallE `f fnType
      (mkArr (mkMem fnType fnListType (mkConst ``Refine.Outer.NarrowRec.functions) (mkBVar 0))
        (mkApp pred (mkBVar 1)))
      .default
  liftCoreM <| addDecl (.thmDecl {
    name := `Refine.Outer.narrow_shared_with_rec
    levelParams := []
    type := thmType
    value := proofVal
  })

end Refine.Outer.NarrowRecElab

#narrow_shared_facts

namespace Refine.Outer

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStarkSource.Transfer (PatAgree selectArm_agree selectArm_mem)

/-! ## Sub-world embedding `NarrowRec.W → MultiStarkSource.Aggregate.W` -/

private theorem list_find?_eq_some_unique {α β : Type} [DecidableEq β] (key : α → β)
    {l : List α} (hnodup : (l.map key).Nodup) {x : α} (hmem : x ∈ l) :
    l.find? (fun y => key y == key x) = some x := by
  induction l with
  | nil => cases hmem
  | cons a l ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · simp [List.find?]
    · have hne : key a ≠ key x := fun h => hnodup.1 (h ▸ List.mem_map.mpr ⟨x, hmem', rfl⟩)
      have hbf : (key a == key x) = false := beq_false_of_ne hne
      simp only [List.find?, hbf]
      exact ih hnodup.2 hmem'

private theorem findFunction?_of_mem' {p : Generic.Program F}
    (hnodup : (p.functions.map (·.name)).Nodup)
    {f : Generic.Function F} (hmem : f ∈ p.functions) :
    p.findFunction? f.name = some f := by
  unfold Generic.Program.findFunction?
  exact list_find?_eq_some_unique (·.name) hnodup hmem

private def narrowFnExprOk (f : Generic.Function F) : Bool :=
  NarrowRecElab.narrowExcluded.contains f.name ||
    NarrowRecElab.blake3Overrides.contains f.name ||
    narrowFastExprOk narrowGlobalTrie narrowExcludedTrie f.body

private theorem list_all_take_drop {α : Type} {p : α → Bool} {l : List α} {k : Nat}
    (h1 : (l.take k).all p = true) (h2 : (l.drop k).all p = true) : l.all p = true := by
  rw [← List.take_append_drop k l, List.all_append, h1, h2]
  rfl

private theorem list_all_drop_step {α : Type} {p : α → Bool} {l : List α} {a k : Nat}
    (h1 : ((l.drop a).take k).all p = true) (h2 : (l.drop (a + k)).all p = true) :
    (l.drop a).all p = true :=
  list_all_take_drop h1 (by simpa [List.drop_drop, Nat.add_comm] using h2)

private theorem narrow_exprOk_c0 :
    ((NarrowRec.functions.drop 0).take 54).all narrowFnExprOk = true := by
  decide +kernel

private theorem narrow_exprOk_c1 :
    ((NarrowRec.functions.drop 54).take 54).all narrowFnExprOk = true := by
  decide +kernel

private theorem narrow_exprOk_c2 :
    ((NarrowRec.functions.drop 108).take 54).all narrowFnExprOk = true := by
  decide +kernel

private theorem narrow_exprOk_c3 :
    ((NarrowRec.functions.drop 162).take 54).all narrowFnExprOk = true := by
  decide +kernel

private theorem narrow_exprOk_c4 :
    ((NarrowRec.functions.drop 216).take 54).all narrowFnExprOk = true := by
  decide +kernel

private theorem narrow_exprOk_c5 :
    ((NarrowRec.functions.drop 270).take 54).all narrowFnExprOk = true := by
  decide +kernel

private theorem narrow_exprOk_c6 :
    ((NarrowRec.functions.drop 324).take 54).all narrowFnExprOk = true := by
  decide +kernel

private theorem narrow_exprOk_c7 :
    (NarrowRec.functions.drop 378).all narrowFnExprOk = true := by
  decide +kernel

private theorem narrow_exprOk_all :
    NarrowRec.functions.all narrowFnExprOk = true := by
  have h0 : (NarrowRec.functions.drop 0).all narrowFnExprOk = true :=
    list_all_drop_step narrow_exprOk_c0
      (list_all_drop_step narrow_exprOk_c1
        (list_all_drop_step narrow_exprOk_c2
          (list_all_drop_step narrow_exprOk_c3
            (list_all_drop_step narrow_exprOk_c4
              (list_all_drop_step narrow_exprOk_c5
                (list_all_drop_step narrow_exprOk_c6 narrow_exprOk_c7))))))
  simpa using h0

private theorem narrow_maps_not_rec :
    NarrowRec.source.tables.maps.all
      (fun m => m.name.toByteArray.data.toList.head? != some 36 &&
        !(NarrowRec.recFunctionKeys.contains (nameKey m.name))) = true := by
  decide +kernel

private theorem findFunction?_none_of_key_not_mem {name : String}
    (h : NarrowRec.recFunctionKeys.contains (nameKey name) = false) :
    MultiStarkSource.Recursion.program.findFunction? name = none := by
  cases hf : MultiStarkSource.Recursion.program.findFunction? name with
  | none => rfl
  | some f =>
    have hmem : f ∈ MultiStarkSource.Recursion.functions := List.mem_of_find?_eq_some hf
    have hname : f.name = name := by simpa using List.find?_some hf
    have hkeyMem : nameKey name ∈ NarrowRec.recFunctionKeys := by
      rw [← NarrowRec.recFunctionKeys_eq]
      exact List.mem_map.mpr ⟨f, hmem, by rw [hname]⟩
    exact Bool.noConfusion (h.symm.trans (List.contains_iff_mem.mpr hkeyMem))

private theorem narrowFastExprOk_constantExpr {gTrie : NarrowByteTrie (Generic.Ty × Bool)}
    {exTrie : NarrowByteTrie Unit} :
    ∀ c : Constant F, narrowFastExprOk gTrie exTrie (constantExpr c) = true
  | .field _ => by simp only [constantExpr, narrowFastExprOk]
  | .ptr _ a => Empty.elim a
  | .tuple vs => by
    rw [constantExpr, narrowFastExprOk, narrowFastExprOkList_iff]
    intro e he
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp he
    exact narrowFastExprOk_constantExpr v
  | .construct _ _ vs => by
    rw [constantExpr, narrowFastExprOk, narrowFastExprOkList_iff]
    intro e he
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp he
    exact narrowFastExprOk_constantExpr v
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals have := List.sizeOf_lt_of_mem hv; omega

/-- The two `Blake3Narrow` functions whose bodies differ from `MultiStarkSource.Recursion`
and are bridged semantically (`cs' ⊆ cs`): `Blake3::take_block` and `Blake3::compress`. -/
private def IsBlake3Override (name : String) : Prop :=
  match (Instance.ofSymbol name).toOption with
  | some k => k.name ∈ NarrowRecElab.blake3Overrides
  | none => False

private theorem narrow_to_aggr_func_to_rec (name : String) (sf : SourceFunction F)
    (hS : IsNarrowShared name) (hNO : ¬ IsBlake3Override name)
    (h1 : NarrowRec.program.sourceFunction? name = some sf) :
    MultiStarkSource.Recursion.program.sourceFunction? name = some sf ∧
      ∃ f ∈ NarrowRec.functions,
        f.name ∉ NarrowRecElab.narrowExcluded ∧
        f.name ∉ NarrowRecElab.blake3Overrides ∧
        f.body = sf.body := by
  simp only [Generic.Program.sourceFunction?, bind, Option.bind] at h1 ⊢
  cases hsym : (Instance.ofSymbol name).toOption with
  | none => simp [hsym] at h1
  | some key =>
    simp only [IsNarrowShared, hsym] at hS
    simp only [IsBlake3Override, hsym] at hNO
    simp only [hsym] at h1 ⊢
    cases hff : NarrowRec.program.findFunction? key.name with
    | none => simp [hff] at h1
    | some f =>
      have hmem : f ∈ NarrowRec.functions := List.mem_of_find?_eq_some hff
      have hfName : f.name = key.name := by simpa using List.find?_some hff
      have hNotEx : f.name ∉ NarrowRecElab.narrowExcluded := by rw [hfName]; exact hS
      have hNotOv : f.name ∉ NarrowRecElab.blake3Overrides := by rw [hfName]; exact hNO
      have hSh := ((narrow_shared_with_rec f hmem).resolve_left hNotEx).resolve_left hNotOv
      obtain ⟨r, hrMem, hfn, hftp, hfp, hfb⟩ := hSh
      have hffR : MultiStarkSource.Recursion.program.findFunction? key.name = some r := by
        rw [← hfName, hfn]
        exact findFunction?_of_mem' NarrowRec.recFunctionNames_nodup hrMem
      simp only [hff, hffR, ← hftp, ← hfp, ← hfb] at h1 ⊢
      cases hargs : (arguments f.typeParams key.types).toOption with
      | none => simp [hargs] at h1
      | some types =>
        simp only [hargs] at h1 ⊢
        have hsf : sf = SourceFunction.mk types
            (List.map (fun x => (x.1, (Generic.Ty.subst types x.2).toCore)) f.params) f.body := by
          simp only [pure, Option.some.injEq] at h1
          exact h1.symm
        exact ⟨h1, f, hmem, hNotEx, hNotOv, by rw [hsf]⟩

private theorem narrow_to_rec_prepare (name : String)
    (hS : IsNarrowShared name) (hNO : ¬ IsBlake3Override name)
    (args : List (SourceValue F)) (triple : Types × Environment F Nat × Generic.Expr F)
    (hprep : NarrowRec.W.prepare name args = .ok triple) :
    MultiStarkSource.Recursion.W.prepare name args = .ok triple := by
  simp only [NarrowRec.W, MultiStarkSource.Recursion.W, NarrowRec.source,
    MultiStarkSource.Recursion.source, Source.world, sourceWorld] at hprep ⊢
  cases h1 : NarrowRec.program.sourceFunction? name with
  | some sf =>
    obtain ⟨h2, -⟩ := narrow_to_aggr_func_to_rec name sf hS hNO h1
    simpa only [h1, h2, NarrowRec.enum_eq_rec] using hprep
  | none =>
    rw [h1] at hprep
    cases hl : lookupMap IxVM.coreTables name args with
    | error _ => simp [hl, bind, Except.bind] at hprep
    | ok c =>
      have hfm : ∃ m ∈ NarrowRec.source.tables.maps, m.name = name := by
        unfold lookupMap at hl
        cases hm : IxVM.coreTables.findMap? name with
        | none => simp [hm, throw, throwThe, MonadExceptOf.throw] at hl
        | some m =>
          exact ⟨m, List.mem_of_find?_eq_some hm, by simpa using List.find?_some hm⟩
      obtain ⟨m, hmMem, rfl⟩ := hfm
      have hmChk := List.all_eq_true.mp narrow_maps_not_rec m hmMem
      simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hmChk
      have hsym : Instance.ofSymbol m.name = .ok ⟨m.name, []⟩ :=
        Instance.ofSymbol_symbol ⟨m.name, []⟩ (fun _ => head_ne_of_bytes hmChk.1)
      have hnone := findFunction?_none_of_key_not_mem hmChk.2
      have h2 : MultiStarkSource.Recursion.program.sourceFunction? m.name = none := by
        simp [Generic.Program.sourceFunction?, hsym, Except.toOption, hnone]
      rw [h2]
      simpa [hl] using hprep

private theorem narrow_to_aggr_prepare (name : String)
    (hS : IsNarrowShared name) (hNO : ¬ IsBlake3Override name)
    (args : List (SourceValue F)) (triple : Types × Environment F Nat × Generic.Expr F)
    (hprep : NarrowRec.W.prepare name args = .ok triple) :
    MultiStarkSource.Aggregate.W.prepare name args = .ok triple :=
  rec_to_aggr_subWorld.prepare name (isRecCallee_of_isNarrowShared hS) args triple
    (narrow_to_rec_prepare name hS hNO args triple hprep)

private theorem narrow_to_aggr_typed (T : Aiur.Ty) (c : Constant F)
    (ht : NarrowRec.W.typed T c = true) :
    MultiStarkSource.Aggregate.W.typed T c = true :=
  rec_to_aggr_subWorld.typed T c ht

private theorem narrow_to_aggr_closed (name : String)
    (hS : IsNarrowShared name) (hNO : ¬ IsBlake3Override name)
    (args : List (SourceValue F)) (types : Types) (locals : Environment F Nat)
    (expr : Generic.Expr F) (hprep : NarrowRec.W.prepare name args = .ok (types, locals, expr)) :
    SubClosed NarrowRec.W MultiStarkSource.Aggregate.W IsNarrowShared types expr := by
  have hRecPrep := narrow_to_rec_prepare name hS hNO args (types, locals, expr) hprep
  have hRecClosed := rec_to_aggr_subWorld.closed name (isRecCallee_of_isNarrowShared hS)
    args types locals expr hRecPrep
  cases h1 : NarrowRec.program.sourceFunction? name with
  | some sf =>
    obtain ⟨rfl, -, rfl⟩ := Source.world_prepare_of_sourceFunction h1 hprep
    obtain ⟨-, f, hmem, hNotEx, hNotOv, hbodyEq⟩ := narrow_to_aggr_func_to_rec name sf hS hNO h1
    have hnoAll := List.all_eq_true.mp narrow_exprOk_all f hmem
    simp only [narrowFnExprOk, Bool.or_eq_true] at hnoAll
    have hno : narrowFastExprOk narrowGlobalTrie narrowExcludedTrie f.body = true :=
      (hnoAll.resolve_left (fun hc =>
        hc.elim (fun h1 => hNotEx (List.contains_iff_mem.mp h1))
                (fun h2 => hNotOv (List.contains_iff_mem.mp h2))))
    rw [← hbodyEq] at hRecClosed ⊢
    exact subClosed_narrow_of_rec_fast hRecClosed hno
  | none =>
    simp only [NarrowRec.W, NarrowRec.source, Source.world, sourceWorld, h1] at hprep
    cases hl : lookupMap IxVM.coreTables name args with
    | error _ => simp [hl, bind, Except.bind] at hprep
    | ok c =>
      simp [hl, bind, Except.bind, pure, Except.pure] at hprep
      obtain ⟨rfl, rfl, rfl⟩ := hprep
      exact subClosed_narrow_of_rec_fast hRecClosed (narrowFastExprOk_constantExpr c)

/-! ## Step-wise expression/argument transfer with call-subset preservation -/

private theorem subClosed_head' {w₁ w₂ : World F} {S : String → Prop} {types : Types}
    {e : Generic.Expr F} {es : List (Generic.Expr F)}
    (h : ∀ x ∈ e :: es, SubClosed w₁ w₂ S types x) : SubClosed w₁ w₂ S types e :=
  h e List.mem_cons_self

private theorem subClosed_tail' {w₁ w₂ : World F} {S : String → Prop} {types : Types}
    {e : Generic.Expr F} {es : List (Generic.Expr F)}
    (h : ∀ x ∈ e :: es, SubClosed w₁ w₂ S types x) : ∀ x ∈ es, SubClosed w₁ w₂ S types x :=
  fun x hx => h x (List.mem_cons_of_mem _ hx)

private theorem subArm_closed' {w₁ w₂ : World F} {S : String → Prop} {types : Types}
    {arms : List (Generic.Pattern F × Generic.Expr F)} {body : Generic.Expr F}
    {w : World F} {heap : Heap F} {v : SourceValue F} {bindings : Environment F Nat}
    (h : ∀ a ∈ arms, SubClosed w₁ w₂ S types a.2)
    (sel : SourceSemantics.selectArm w types heap v arms = .ok (some (bindings, body))) :
    SubClosed w₁ w₂ S types body := by
  obtain ⟨p, hp⟩ := MultiStarkSource.Transfer.selectArm_mem sel
  exact h _ hp

private theorem subset_append_both {α : Type} {a a' b b' : List α}
    (ha : a' ⊆ a) (hb : b' ⊆ b) : a' ++ b' ⊆ a ++ b := fun _ hx => by
  simp only [List.mem_append] at hx ⊢
  exact hx.elim (fun h => .inl (ha h)) (fun h => .inr (hb h))

private theorem subset_call_append {α : Type} {x : α} {a a' b b' : List α}
    (ha : a' ⊆ a) (hb : b' ⊆ b) : a' ++ x :: b' ⊆ a ++ x :: b := fun _ hx => by
  simp only [List.mem_append, List.mem_cons] at hx ⊢
  rcases hx with h1 | rfl | h2
  · exact .inl (ha h1)
  · exact .inr (.inl rfl)
  · exact .inr (.inr (hb h2))

private theorem obsExpr_transfer_step {n : Nat}
    (ihFn : ∀ {name args h r h' cs}, cs.length < n → IsNarrowShared name →
      ObsFn NarrowRec.W name args h r h' cs →
      ∃ cs', ObsFn MultiStarkSource.Aggregate.W name args h r h' cs' ∧ cs' ⊆ cs)
    {types : Types} {locals : Environment F Nat}
    {expr : Generic.Expr F} {before after : Heap F} {result : SourceValue F}
    {calls : List (Call F)}
    (hlen : calls.length ≤ n)
    (ev : ObsExpr NarrowRec.W types locals expr before result after calls)
    (hc : SubClosed NarrowRec.W MultiStarkSource.Aggregate.W IsNarrowShared types expr) :
    ∃ calls', ObsExpr MultiStarkSource.Aggregate.W types locals expr before result after calls' ∧
      calls' ⊆ calls := by
  revert hlen hc
  induction ev using ObsExpr.rec
    (motive_2 := fun types locals exprs before values after calls _ =>
      calls.length ≤ n →
      (∀ e ∈ exprs, SubClosed NarrowRec.W MultiStarkSource.Aggregate.W IsNarrowShared types e) →
      ∃ calls', ObsArgs MultiStarkSource.Aggregate.W types locals exprs before values after calls' ∧
        calls' ⊆ calls)
    (motive_3 := fun _ _ _ _ _ _ _ => True)
    (motive_4 := fun types locals expr before target result after calls _ =>
      calls.length ≤ n →
      SubClosed NarrowRec.W MultiStarkSource.Aggregate.W IsNarrowShared types expr →
      ∃ calls', ObsExit MultiStarkSource.Aggregate.W types locals expr before target result after calls' ∧
        calls' ⊆ calls)
    (motive_5 := fun types locals exprs before target result after calls _ =>
      calls.length ≤ n →
      (∀ e ∈ exprs, SubClosed NarrowRec.W MultiStarkSource.Aggregate.W IsNarrowShared types e) →
      ∃ calls', ObsArgsExit MultiStarkSource.Aggregate.W types locals exprs before target result after calls' ∧
        calls' ⊆ calls) with
  | block _ ih => intro hlen hc; cases hc with | control h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .block d', hs⟩
  | blockExit _ ih => intro hlen hc; cases hc with | control h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .blockExit d', hs⟩
  | literal => intro _ _; exact ⟨[], .literal, List.Subset.refl _⟩
  | var lookup => intro _ _; exact ⟨[], .var lookup, List.Subset.refl _⟩
  | global lookup interpreted _ ih =>
    intro hlen hc; cases hc with
    | global agree body =>
      obtain ⟨cs', d', hs⟩ := ih hlen (body _ _ lookup interpreted)
      exact ⟨cs', .global (agree _ lookup) interpreted d', hs⟩
  | tuple _ ih => intro hlen hc; cases hc with | tuple h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .tuple d', hs⟩
  | array _ ih => intro hlen hc; cases hc with | array h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .array d', hs⟩
  | «repeat» _ ih => intro hlen hc; cases hc with | «repeat» h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .«repeat» d', hs⟩
  | index _ projected ih => intro hlen hc; cases hc with | index h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .index d' projected, hs⟩
  | slice _ sliced ih => intro hlen hc; cases hc with | slice h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .slice d' sliced, hs⟩
  | builtin _ applied ih => intro hlen hc; cases hc with | builtin h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .builtin d' applied, hs⟩
  | update _ updated ih => intro hlen hc; cases hc with | update h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .update d' updated, hs⟩
  | record _ ih => intro hlen hc; cases hc with | record h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .record d', hs⟩
  | member _ projected ih => intro hlen hc; cases hc with | member h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .member d' projected, hs⟩
  | construct _ ih => intro hlen hc; cases hc with | construct h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .construct d', hs⟩
  | constructAs _ ih => intro hlen hc; cases hc with | constructAs h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .constructAs d', hs⟩
  | project _ projected ih => intro hlen hc; cases hc with | project h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .project d' projected, hs⟩
  | letValue _ matched _ ih₁ ih₂ =>
    intro hlen hc; cases hc with
    | letValue pat value body =>
      simp only [List.length_append] at hlen
      obtain ⟨c1', d1', hs1⟩ := ih₁ (by omega) value
      obtain ⟨c2', d2', hs2⟩ := ih₂ (by omega) body
      exact ⟨c1' ++ c2', .letValue d1' ((pat _ _).symm.trans matched) d2', subset_append_both hs1 hs2⟩
  | store _ ih => intro hlen hc; cases hc with | store h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .store d', hs⟩
  | load _ loaded ih => intro hlen hc; cases hc with | load h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .load d' loaded, hs⟩
  | hint _ typed ih => intro hlen hc; cases hc with | hint key =>
    obtain ⟨cs', d', hs⟩ := ih hlen key; exact ⟨cs', .hint d' (narrow_to_aggr_typed _ _ typed), hs⟩
  | neg _ operation ih => intro hlen hc; cases hc with | neg h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .neg d' operation, hs⟩
  | binary _ _ operation ih₁ ih₂ =>
    intro hlen hc; cases hc with | binary l r =>
      simp only [List.length_append] at hlen
      obtain ⟨c1', d1', hs1⟩ := ih₁ (by omega) l
      obtain ⟨c2', d2', hs2⟩ := ih₂ (by omega) r
      exact ⟨c1' ++ c2', .binary d1' d2' operation, subset_append_both hs1 hs2⟩
  | call _ evCallee ih₁ _ =>
    intro hlen hc; cases hc with | call callee items =>
      simp only [List.length_append, List.length_cons] at hlen
      obtain ⟨c1', d1', hs1⟩ := ih₁ (by omega) items
      obtain ⟨c2', d2', hs2⟩ := ihFn (by omega) callee evCallee
      exact ⟨c1' ++ _ :: c2', .call d1' d2', subset_call_append hs1 hs2⟩
  | matchValue _ selected _ ih₁ ih₂ =>
    intro hlen hc; cases hc with
    | matchValue value pats bodies =>
      simp only [List.length_append] at hlen
      obtain ⟨c1', d1', hs1⟩ := ih₁ (by omega) value
      obtain ⟨c2', d2', hs2⟩ := ih₂ (by omega) (subArm_closed' bodies selected)
      exact ⟨c1' ++ c2', .matchValue d1' ((selectArm_agree pats).symm.trans selected) d2',
        subset_append_both hs1 hs2⟩
  | nil => rename_i hlen hc; exact ⟨[], .nil, List.Subset.refl _⟩
  | cons _ _ ih₁ ih₂ =>
    rename_i hlen hc
    simp only [List.length_append] at hlen
    obtain ⟨c1', d1', hs1⟩ := ih₁ (by omega) (subClosed_head' hc)
    obtain ⟨c2', d2', hs2⟩ := ih₂ (by omega) (subClosed_tail' hc)
    exact ⟨c1' ++ c2', .cons d1' d2', subset_append_both hs1 hs2⟩
  | intro _ _ _ => trivial
  | returned _ _ _ => trivial
  | exit _ ih => rename_i hlen hc; cases hc with | control h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .exit d', hs⟩
  | exitPayload _ ih => rename_i hlen hc; cases hc with | control h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .exitPayload d', hs⟩
  | fromBlock different _ ih => rename_i hlen hc; cases hc with | control h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromBlock different d', hs⟩
  | fromGlobal lookup interpreted _ ih =>
    rename_i hlen hc; cases hc with
    | global agree body =>
      obtain ⟨cs', d', hs⟩ := ih hlen (body _ _ lookup interpreted)
      exact ⟨cs', .fromGlobal (agree _ lookup) interpreted d', hs⟩
  | fromTuple _ ih => rename_i hlen hc; cases hc with | tuple h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromTuple d', hs⟩
  | fromArray _ ih => rename_i hlen hc; cases hc with | array h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromArray d', hs⟩
  | fromRepeat _ ih => rename_i hlen hc; cases hc with | «repeat» h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromRepeat d', hs⟩
  | fromIndex _ ih => rename_i hlen hc; cases hc with | index h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromIndex d', hs⟩
  | fromSlice _ ih => rename_i hlen hc; cases hc with | slice h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromSlice d', hs⟩
  | fromBuiltin _ ih => rename_i hlen hc; cases hc with | builtin h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromBuiltin d', hs⟩
  | fromUpdate _ ih => rename_i hlen hc; cases hc with | update h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromUpdate d', hs⟩
  | fromRecord _ ih => rename_i hlen hc; cases hc with | record h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromRecord d', hs⟩
  | fromMember _ ih => rename_i hlen hc; cases hc with | member h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromMember d', hs⟩
  | fromConstruct _ ih => rename_i hlen hc; cases hc with | construct h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromConstruct d', hs⟩
  | fromConstructAs _ ih => rename_i hlen hc; cases hc with | constructAs h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromConstructAs d', hs⟩
  | fromProject _ ih => rename_i hlen hc; cases hc with | project h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromProject d', hs⟩
  | fromLetValue _ ih => rename_i hlen hc; cases hc with | letValue _ h _ =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromLetValue d', hs⟩
  | letBody _ matched _ ih₁ ih₂ =>
    rename_i hlen hc; cases hc with
    | letValue pat value body =>
      simp only [List.length_append] at hlen
      obtain ⟨c1', d1', hs1⟩ := ih₁ (by omega) value
      obtain ⟨c2', d2', hs2⟩ := ih₂ (by omega) body
      exact ⟨c1' ++ c2', .letBody d1' ((pat _ _).symm.trans matched) d2', subset_append_both hs1 hs2⟩
  | fromStore _ ih => rename_i hlen hc; cases hc with | store h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromStore d', hs⟩
  | fromLoad _ ih => rename_i hlen hc; cases hc with | load h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromLoad d', hs⟩
  | fromHint _ ih => rename_i hlen hc; cases hc with | hint h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromHint d', hs⟩
  | fromNeg _ ih => rename_i hlen hc; cases hc with | neg h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromNeg d', hs⟩
  | binaryLeft _ ih => rename_i hlen hc; cases hc with | binary l _ =>
    obtain ⟨cs', d', hs⟩ := ih hlen l; exact ⟨cs', .binaryLeft d', hs⟩
  | binaryRight _ _ ih₁ ih₂ =>
    rename_i hlen hc; cases hc with | binary l r =>
      simp only [List.length_append] at hlen
      obtain ⟨c1', d1', hs1⟩ := ih₁ (by omega) l
      obtain ⟨c2', d2', hs2⟩ := ih₂ (by omega) r
      exact ⟨c1' ++ c2', .binaryRight d1' d2', subset_append_both hs1 hs2⟩
  | fromCall _ ih => rename_i hlen hc; cases hc with | call _ items =>
    obtain ⟨cs', d', hs⟩ := ih hlen items; exact ⟨cs', .fromCall d', hs⟩
  | fromMatchValue _ ih => rename_i hlen hc; cases hc with | matchValue value _ _ =>
    obtain ⟨cs', d', hs⟩ := ih hlen value; exact ⟨cs', .fromMatchValue d', hs⟩
  | matchBody _ selected _ ih₁ ih₂ =>
    rename_i hlen hc; cases hc with
    | matchValue value pats bodies =>
      simp only [List.length_append] at hlen
      obtain ⟨c1', d1', hs1⟩ := ih₁ (by omega) value
      obtain ⟨c2', d2', hs2⟩ := ih₂ (by omega) (subArm_closed' bodies selected)
      exact ⟨c1' ++ c2', .matchBody d1' ((selectArm_agree pats).symm.trans selected) d2',
        subset_append_both hs1 hs2⟩
  | head _ ih => rename_i hlen hc; obtain ⟨cs', d', hs⟩ := ih hlen (subClosed_head' hc); exact ⟨cs', .head d', hs⟩
  | tail _ _ ih₁ ih₂ =>
    rename_i hlen hc
    simp only [List.length_append] at hlen
    obtain ⟨c1', d1', hs1⟩ := ih₁ (by omega) (subClosed_head' hc)
    obtain ⟨c2', d2', hs2⟩ := ih₂ (by omega) (subClosed_tail' hc)
    exact ⟨c1' ++ c2', .tail d1' d2', subset_append_both hs1 hs2⟩

private theorem obsArgs_transfer_step {n : Nat}
    (ihFn : ∀ {name args h r h' cs}, cs.length < n → IsNarrowShared name →
      ObsFn NarrowRec.W name args h r h' cs →
      ∃ cs', ObsFn MultiStarkSource.Aggregate.W name args h r h' cs' ∧ cs' ⊆ cs)
    {types : Types} {locals : Environment F Nat}
    {exprs : List (Generic.Expr F)} {before after : Heap F} {values : List (SourceValue F)}
    {calls : List (Call F)}
    (hlen : calls.length ≤ n)
    (ev : ObsArgs NarrowRec.W types locals exprs before values after calls)
    (hc : ∀ e ∈ exprs, SubClosed NarrowRec.W MultiStarkSource.Aggregate.W IsNarrowShared types e) :
    ∃ calls', ObsArgs MultiStarkSource.Aggregate.W types locals exprs before values after calls' ∧
      calls' ⊆ calls := by
  obtain ⟨cs', ht, hs⟩ := obsExpr_transfer_step ihFn hlen (.tuple ev) (.tuple hc)
  cases ht with | tuple items => exact ⟨cs', items, hs⟩

private theorem obsExit_transfer_step {n : Nat}
    (ihFn : ∀ {name args h r h' cs}, cs.length < n → IsNarrowShared name →
      ObsFn NarrowRec.W name args h r h' cs →
      ∃ cs', ObsFn MultiStarkSource.Aggregate.W name args h r h' cs' ∧ cs' ⊆ cs)
    {types : Types} {locals : Environment F Nat}
    {expr : Generic.Expr F} {before after : Heap F} {target : ExitTarget} {result : SourceValue F}
    {calls : List (Call F)}
    (hlen : calls.length ≤ n)
    (ev : ObsExit NarrowRec.W types locals expr before target result after calls)
    (hc : SubClosed NarrowRec.W MultiStarkSource.Aggregate.W IsNarrowShared types expr) :
    ∃ calls', ObsExit MultiStarkSource.Aggregate.W types locals expr before target result after calls' ∧
      calls' ⊆ calls := by
  revert hlen hc
  induction ev using ObsExit.rec
    (motive_1 := fun _ _ _ _ _ _ _ _ => True)
    (motive_2 := fun _ _ _ _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ _ _ => True)
    (motive_5 := fun types locals exprs before target result after calls _ =>
      calls.length ≤ n →
      (∀ e ∈ exprs, SubClosed NarrowRec.W MultiStarkSource.Aggregate.W IsNarrowShared types e) →
      ∃ calls', ObsArgsExit MultiStarkSource.Aggregate.W types locals exprs before target result after calls' ∧
        calls' ⊆ calls) with
  | block _ _ | blockExit _ _ | literal | var _ | global _ _ _ _ | tuple _ _ | array _ _
  | «repeat» _ _ | index _ _ _ | slice _ _ _ | builtin _ _ _ | update _ _ _ | record _ _
  | member _ _ _ | construct _ _ | constructAs _ _ | project _ _ _ | letValue _ _ _ _ _
  | store _ _ | load _ _ _ | hint _ _ _ | neg _ _ _ | binary _ _ _ _ _ | call _ _ _ _
  | matchValue _ _ _ _ _ | nil | cons _ _ _ _ | intro _ _ _ | returned _ _ _ => trivial
  | exit ev _ => intro hlen hc; cases hc with | control h =>
    obtain ⟨cs', d', hs⟩ := obsExpr_transfer_step ihFn hlen ev h; exact ⟨cs', .exit d', hs⟩
  | exitPayload _ ih => intro hlen hc; cases hc with | control h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .exitPayload d', hs⟩
  | fromBlock different _ ih => intro hlen hc; cases hc with | control h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromBlock different d', hs⟩
  | fromGlobal lookup interpreted _ ih =>
    intro hlen hc; cases hc with
    | global agree body =>
      obtain ⟨cs', d', hs⟩ := ih hlen (body _ _ lookup interpreted)
      exact ⟨cs', .fromGlobal (agree _ lookup) interpreted d', hs⟩
  | fromTuple _ ih => intro hlen hc; cases hc with | tuple h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromTuple d', hs⟩
  | fromArray _ ih => intro hlen hc; cases hc with | array h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromArray d', hs⟩
  | fromRepeat _ ih => intro hlen hc; cases hc with | «repeat» h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromRepeat d', hs⟩
  | fromIndex _ ih => intro hlen hc; cases hc with | index h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromIndex d', hs⟩
  | fromSlice _ ih => intro hlen hc; cases hc with | slice h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromSlice d', hs⟩
  | fromBuiltin _ ih => intro hlen hc; cases hc with | builtin h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromBuiltin d', hs⟩
  | fromUpdate _ ih => intro hlen hc; cases hc with | update h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromUpdate d', hs⟩
  | fromRecord _ ih => intro hlen hc; cases hc with | record h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromRecord d', hs⟩
  | fromMember _ ih => intro hlen hc; cases hc with | member h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromMember d', hs⟩
  | fromConstruct _ ih => intro hlen hc; cases hc with | construct h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromConstruct d', hs⟩
  | fromConstructAs _ ih => intro hlen hc; cases hc with | constructAs h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromConstructAs d', hs⟩
  | fromProject _ ih => intro hlen hc; cases hc with | project h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromProject d', hs⟩
  | fromLetValue _ ih => intro hlen hc; cases hc with | letValue _ h _ =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromLetValue d', hs⟩
  | letBody ev1 matched _ _ ih₂ =>
    intro hlen hc; cases hc with
    | letValue pat value body =>
      simp only [List.length_append] at hlen
      obtain ⟨c1', d1', hs1⟩ := obsExpr_transfer_step ihFn (by omega) ev1 value
      obtain ⟨c2', d2', hs2⟩ := ih₂ (by omega) body
      exact ⟨c1' ++ c2', .letBody d1' ((pat _ _).symm.trans matched) d2', subset_append_both hs1 hs2⟩
  | fromStore _ ih => intro hlen hc; cases hc with | store h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromStore d', hs⟩
  | fromLoad _ ih => intro hlen hc; cases hc with | load h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromLoad d', hs⟩
  | fromHint _ ih => intro hlen hc; cases hc with | hint h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromHint d', hs⟩
  | fromNeg _ ih => intro hlen hc; cases hc with | neg h =>
    obtain ⟨cs', d', hs⟩ := ih hlen h; exact ⟨cs', .fromNeg d', hs⟩
  | binaryLeft _ ih => intro hlen hc; cases hc with | binary l _ =>
    obtain ⟨cs', d', hs⟩ := ih hlen l; exact ⟨cs', .binaryLeft d', hs⟩
  | binaryRight ev1 _ _ ih₂ =>
    intro hlen hc; cases hc with | binary l r =>
      simp only [List.length_append] at hlen
      obtain ⟨c1', d1', hs1⟩ := obsExpr_transfer_step ihFn (by omega) ev1 l
      obtain ⟨c2', d2', hs2⟩ := ih₂ (by omega) r
      exact ⟨c1' ++ c2', .binaryRight d1' d2', subset_append_both hs1 hs2⟩
  | fromCall _ ih => intro hlen hc; cases hc with | call _ items =>
    obtain ⟨cs', d', hs⟩ := ih hlen items; exact ⟨cs', .fromCall d', hs⟩
  | fromMatchValue _ ih => intro hlen hc; cases hc with | matchValue value _ _ =>
    obtain ⟨cs', d', hs⟩ := ih hlen value; exact ⟨cs', .fromMatchValue d', hs⟩
  | matchBody ev1 selected _ _ ih₂ =>
    intro hlen hc; cases hc with
    | matchValue value pats bodies =>
      simp only [List.length_append] at hlen
      obtain ⟨c1', d1', hs1⟩ := obsExpr_transfer_step ihFn (by omega) ev1 value
      obtain ⟨c2', d2', hs2⟩ := ih₂ (by omega) (subArm_closed' bodies selected)
      exact ⟨c1' ++ c2', .matchBody d1' ((selectArm_agree pats).symm.trans selected) d2',
        subset_append_both hs1 hs2⟩
  | head _ ih => rename_i hlen hc; obtain ⟨cs', d', hs⟩ := ih hlen (subClosed_head' hc); exact ⟨cs', .head d', hs⟩
  | tail ev1 _ _ ih₂ =>
    rename_i hlen hc
    simp only [List.length_append] at hlen
    obtain ⟨c1', d1', hs1⟩ := obsExpr_transfer_step ihFn (by omega) ev1 (subClosed_head' hc)
    obtain ⟨c2', d2', hs2⟩ := ih₂ (by omega) (subClosed_tail' hc)
    exact ⟨c1' ++ c2', .tail d1' d2', subset_append_both hs1 hs2⟩

/-! ## Constant evaluation for `UInt32::ZERO` preserves heap and records no calls -/

private theorem narrow_u32_zero_const :
    ∀ fns tabs mps,
      elaborateConst (tinyNarrowConstProg fns tabs mps) "UInt32::ZERO" (.array .field 4) =
        .ok (.repeat (.global "UInt8::BYTE_0" (some .field)) 4) := by
  intro fns tabs mps; with_unfolding_all rfl

private theorem narrow_u8_byte0_inv {locals : Environment F Nat} {h h' : Heap F}
    {r : SourceValue F} {cs : List (Call F)}
    (ev : ObsExpr NarrowRec.W [] locals (.global "UInt8::BYTE_0" (some .field)) h r h' cs) :
    h' = h ∧ cs = [] := by
  have hok := narrowGlobalTrie_lookup_ok (name := "UInt8::BYTE_0") (v := (.field, true)) (by decide +kernel)
  obtain ⟨-, v, hlu, -⟩ := hok
  cases ev with
  | global hl hi dv =>
    simp only [Generic.Ty.subst, hlu] at hl; cases hl
    simp [Consts.toExpr, pure, Except.pure] at hi; subst hi
    obtain ⟨-, hh, hc⟩ := dv.literal_inv
    exact ⟨hh, hc⟩

private theorem narrow_u32_zero_inv {locals : Environment F Nat} {h h' : Heap F}
    {r : SourceValue F} {cs : List (Call F)}
    (ev : ObsExpr NarrowRec.W [] locals (.global "UInt32::ZERO" (some (.array .field 4))) h r h' cs) :
    h' = h ∧ cs = [] := by
  have h1 : elaborateConst NarrowRec.program "UInt32::ZERO" (.array .field 4) =
      .ok (.repeat (.global "UInt8::BYTE_0" (some .field)) 4) :=
    narrow_u32_zero_const NarrowRec.functions IxVM.genericTables MultiStarkSource.Recursion.maps
  have hlu : NarrowRec.W.constant "UInt32::ZERO" (.array .field 4) =
      .ok (.repeat (.global "UInt8::BYTE_0" (some .field)) 4) := by
    simp only [NarrowRec.W, NarrowRec.source, Source.world, sourceWorld, h1, Except.mapError]
  cases ev with
  | global hl hi dv =>
    simp only [Generic.Ty.subst, hlu] at hl; cases hl
    simp [Consts.toExpr, bind, Except.bind, pure, Except.pure] at hi; subst hi
    obtain ⟨_, d0, rfl⟩ := dv.repeat_inv
    exact narrow_u8_byte0_inv d0

/-! ## Semantic bridge for `Blake3::take_block` (`take_u32` → `take4_u32` → `take_block`) -/

private theorem function_inv_prep {s : Source F} {name : String} {sf : SourceFunction F}
    (hfn : s.program.sourceFunction? name = some sf)
    (free : ControlLower.hasControl sf.body = false)
    {args : List (SourceValue F)} {before after : Heap F} {result : SourceValue F}
    {calls : List (Call F)}
    (h : ObsFn s.world name args before result after calls) :
    s.world.prepare name args = .ok (sf.types, (sf.params.map Prod.fst).zip args, sf.body) ∧
    ObsExpr s.world sf.types ((sf.params.map Prod.fst).zip args) sf.body before result after calls := by
  cases h with
  | intro prepared body =>
    obtain ⟨rfl, rfl, rfl⟩ := Source.world_prepare_of_sourceFunction hfn prepared
    exact ⟨prepared, body⟩
  | returned prepared body =>
    obtain ⟨-, -, rfl⟩ := Source.world_prepare_of_sourceFunction hfn prepared
    exact (body.hasControl free).elim

private theorem prepare_narrow_to_rec_sameParams {name : String}
    {fnN fnR : Generic.Function F}
    (hN : NarrowRec.program.sourceFunction? name =
      some ⟨[], fnN.params.map (fun p => (p.1, (p.2.subst []).toCore)), fnN.body⟩)
    (hR : MultiStarkSource.Recursion.program.sourceFunction? name =
      some ⟨[], fnR.params.map (fun p => (p.1, (p.2.subst []).toCore)), fnR.body⟩)
    (hp : fnN.params = fnR.params)
    {args : List (SourceValue F)} {locals : Environment F Nat}
    (hprep : NarrowRec.W.prepare name args = .ok ([], locals, fnN.body)) :
    MultiStarkSource.Recursion.W.prepare name args = .ok ([], locals, fnR.body) := by
  simp only [NarrowRec.W, MultiStarkSource.Recursion.W, NarrowRec.source,
    MultiStarkSource.Recursion.source, Source.world, sourceWorld, hN, hR] at hprep ⊢
  unfold SourceFunction.prepare at hprep ⊢
  simp only [hp, NarrowRec.enum_eq_rec] at hprep ⊢
  split at hprep
  · rename_i hok
    simp only [Except.ok.injEq, Prod.mk.injEq] at hprep
    rw [ite_eq_left hok, hprep.2.1]
  · cases hprep

private theorem matchPattern_literal_eq {w : World F} {types : Types} {heap : Heap F}
    {x : F} {v : SourceValue F} {bs : Environment F Nat}
    (h : w.matchPattern types heap (.literal x) v = .ok (some bs)) :
    v = .field x ∧ bs = [] := by
  cases v <;> simp [SourceSemantics.World.matchPattern, matchPatternWith,
    Aiur.Pattern.bindings] at h
  exact ⟨congrArg Value.field h.1.symm, h.2⟩

private theorem isRec_b3 (name : String)
    (hneq : name.toByteArray.data.toList.head? ≠
      "MultiStark::verify_multi_stark_proof".toByteArray.data.toList.head?)
    (hh : name.toByteArray.data.toList.head? ≠ some 36) :
    IsRecCallee name :=
  isRecCallee_plain (fun e => hneq (congrArg (fun s => s.toByteArray.data.toList.head?) e)) hh

private theorem isNarrow_u32_from_bytes : IsNarrowShared "UInt32::from_bytes" :=
  isNarrowShared_of_contains "UInt32::from_bytes" (by decide +kernel) (by decide +kernel)

private theorem aggr_u32_from_bytes_inv {v r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn MultiStarkSource.Aggregate.W "UInt32::from_bytes" [v] h r h' cs) :
    r = v ∧ h' = h ∧ cs = [] := by
  have body := ev.function_inv MultiStarkSource.Aggregate.UInt32.from_bytes.lookup (by decide +kernel)
  dsimp only [MultiStarkSource.Aggregate.UInt32.from_bytes] at body
  obtain ⟨lv, rfl, rfl⟩ := body.var_inv
  simp at lv
  exact ⟨lv.symm, rfl, rfl⟩

private theorem aggr_u32_from_bytes_intro {v : SourceValue F} {h : Heap F} {cs : List (Call F)}
    (ev : ObsFn MultiStarkSource.Aggregate.W "UInt32::from_bytes" [v] h v h cs) :
    ObsFn MultiStarkSource.Aggregate.W "UInt32::from_bytes" [v] h v h [] := by
  obtain ⟨-, -, rfl⟩ := aggr_u32_from_bytes_inv ev
  exact ev

/-- Result of reading `n` bytes from a linked `Lists::Node` stream in heap `h`. -/
private inductive TakeBytes (h : Heap F) :
    Nat → SourceValue F → Option (List (SourceValue F) × SourceValue F) → Prop where
  | zero {p : SourceValue F} : TakeBytes h 0 p (some ([], p))
  | nil {n : Nat} {p : SourceValue F}
      (hld : loadValue h p = .ok (.construct IxVM.Refinement.byteStreamEnum "Nil" [])) :
      TakeBytes h (n + 1) p none
  | consNone {n : Nat} {p b l : SourceValue F}
      (hld : loadValue h p = .ok (.construct IxVM.Refinement.byteStreamEnum "Cons" [b, l]))
      (ht : TakeBytes h n l none) :
      TakeBytes h (n + 1) p none
  | consSome {n : Nat} {p b l tail : SourceValue F} {bs : List (SourceValue F)}
      (hld : loadValue h p = .ok (.construct IxVM.Refinement.byteStreamEnum "Cons" [b, l]))
      (ht : TakeBytes h n l (some (bs, tail))) :
      TakeBytes h (n + 1) p (some (b :: bs, tail))

private theorem TakeBytes.append_none {h : Heap F} {m k : Nat} {p mid : SourceValue F}
    {bs : List (SourceValue F)}
    (h1 : TakeBytes h m p (some (bs, mid))) (h2 : TakeBytes h k mid none) :
    TakeBytes h (m + k) p none := by
  induction m generalizing p bs with
  | zero =>
    cases h1
    simpa using h2
  | succ m ih =>
    cases h1 with
    | consSome hld ht =>
      rw [Nat.succ_add]
      exact .consNone hld (ih ht)

private theorem TakeBytes.append_some {h : Heap F} {m k : Nat} {p mid tail : SourceValue F}
    {bs1 bs2 : List (SourceValue F)}
    (h1 : TakeBytes h m p (some (bs1, mid))) (h2 : TakeBytes h k mid (some (bs2, tail))) :
    TakeBytes h (m + k) p (some (bs1 ++ bs2, tail)) := by
  induction m generalizing p bs1 with
  | zero =>
    cases h1
    simpa using h2
  | succ m ih =>
    cases h1 with
    | consSome hld ht =>
      rw [Nat.succ_add, List.cons_append]
      exact .consSome hld (ih ht)

private theorem byteStream_match_step {locals : Environment F Nat}
    {vName bName : String} {ptr r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    {nodeTy : Generic.Ty} {eNil eCons : Generic.Expr F}
    (ev : ObsExpr NarrowRec.W [] locals
      (.matchValue (.load (.var vName))
        [(.construct nodeTy "Nil" [], eNil),
         (.construct nodeTy "Cons" [.bind bName, .bind "l"], eCons)]) h r h' cs)
    (hNode : constructorName [] nodeTy = IxVM.Refinement.byteStreamEnum)
    (hv : locals.find? (·.1 == vName) = some (vName, ptr)) :
    (loadValue h ptr = .ok (.construct IxVM.Refinement.byteStreamEnum "Nil" []) ∧
      ObsExpr NarrowRec.W [] locals eNil h r h' cs) ∨
    (∃ b l, loadValue h ptr = .ok (.construct IxVM.Refinement.byteStreamEnum "Cons" [b, l]) ∧
      ObsExpr NarrowRec.W [] ((bName, b) :: ("l", l) :: locals) eCons h r h' cs) := by
  obtain ⟨_, _, bs, _, _, _, dscr, sel, dbr, hcs⟩ := ev.matchValue_inv
  obtain ⟨_, dv, hld⟩ := dscr.load_inv
  obtain ⟨lv, rfl, rfl⟩ := dv.var_inv
  rw [hv] at lv; cases lv
  simp only [List.nil_append] at hcs; subst hcs
  rcases selectArm_cons_inv sel with ⟨hm0, rfl⟩ | ⟨-, sel1⟩
  · obtain ⟨ys, hys, hlen, ml⟩ := matchPattern_construct_inv hm0
    rcases ys with _ | ⟨_, _⟩ <;> simp at hlen
    simp [matchListWith, pure, Except.pure] at ml; subst ml
    rw [hNode] at hys; subst hys
    exact .inl ⟨hld, dbr⟩
  · rcases selectArm_cons_inv sel1 with ⟨hm1, rfl⟩ | ⟨-, sel2⟩
    · obtain ⟨ys, hys, hlen, ml⟩ := matchPattern_construct_inv hm1
      rcases ys with _ | ⟨b, _ | ⟨l, _ | ⟨_, _⟩⟩⟩ <;> simp at hlen
      simp [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure] at ml
      subst ml
      rw [hNode] at hys; subst hys
      exact .inr ⟨b, l, hld, dbr⟩
    · exact (selectArm_nil_inv sel2).elim

private theorem take_u32_short_inv {locals : Environment F Nat} {inp r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsExpr NarrowRec.W [] locals
      (.tuple [.literal 0, .global "UInt32::ZERO" (some (.array .field 4)), .var "input"]) h r h' cs)
    (hv : locals.find? (·.1 == "input") = some ("input", inp)) :
    ∃ z, r = .tuple [.field 0, z, inp] ∧ h' = h ∧ cs = [] := by
  obtain ⟨_, dargs, rfl⟩ := ev.tuple_inv
  obtain ⟨_, _, _, _, _, rfl, d0, da1, rfl⟩ := dargs.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := d0.literal_inv
  obtain ⟨z, _, _, _, _, rfl, dz, da2, rfl⟩ := da1.cons_inv
  obtain ⟨rfl, rfl⟩ := narrow_u32_zero_inv dz
  obtain ⟨_, _, _, _, _, rfl, di, da3, rfl⟩ := da2.cons_inv
  obtain ⟨li, rfl, rfl⟩ := di.var_inv
  rw [hv] at li; cases li
  obtain ⟨rfl, rfl, rfl⟩ := da3.nil_inv
  exact ⟨z, rfl, rfl, rfl⟩

private theorem narrow_take_u32_inv {n : Nat}
    (ihFn : ∀ {name args h r h' cs}, cs.length < n → IsNarrowShared name →
      ObsFn NarrowRec.W name args h r h' cs →
      ∃ cs', ObsFn MultiStarkSource.Aggregate.W name args h r h' cs' ∧ cs' ⊆ cs)
    {inp r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hlen : cs.length ≤ n)
    (ob : ObsFn NarrowRec.W "Blake3::take_u32" [inp] h r h' cs) :
    (∃ z, r = .tuple [.field 0, z, inp] ∧ h' = h ∧ TakeBytes h 4 inp none) ∨
    (∃ b0 b1 b2 b3 tail,
      r = .tuple [.field 1, .tuple [b0, b1, b2, b3], tail] ∧ h' = h ∧
      TakeBytes h 4 inp (some ([b0, b1, b2, b3], tail)) ∧
      ObsFn MultiStarkSource.Aggregate.W "UInt32::from_bytes"
        [.tuple [b0, b1, b2, b3]] h (.tuple [b0, b1, b2, b3]) h [] ∧
      ⟨"UInt32::from_bytes", [.tuple [b0, b1, b2, b3]], h⟩ ∈ cs) := by
  obtain ⟨-, body⟩ := function_inv_prep NarrowRec.Blake3.take_u32.lookup (by decide +kernel) ob
  change ObsExpr NarrowRec.W [] [("input", inp)] NarrowRec.Blake3.take_u32.body h r h' cs at body
  dsimp only [NarrowRec.Blake3.take_u32] at body
  rcases byteStream_match_step body (by decide +kernel) (by rfl) with ⟨hld0, d0⟩ | ⟨b0, l0, hld0, d0⟩
  · obtain ⟨z, rfl, rfl, -⟩ := take_u32_short_inv d0 (by rfl)
    exact .inl ⟨z, rfl, rfl, .nil hld0⟩
  · rcases byteStream_match_step d0 (by decide +kernel) (by rfl) with ⟨hld1, d1⟩ | ⟨b1, l1, hld1, d1⟩
    · obtain ⟨z, rfl, rfl, -⟩ := take_u32_short_inv d1 (by rfl)
      exact .inl ⟨z, rfl, rfl, .consNone hld0 (.nil hld1)⟩
    · rcases byteStream_match_step d1 (by decide +kernel) (by rfl) with ⟨hld2, d2⟩ | ⟨b2, l2, hld2, d2⟩
      · obtain ⟨z, rfl, rfl, -⟩ := take_u32_short_inv d2 (by rfl)
        exact .inl ⟨z, rfl, rfl, .consNone hld0 (.consNone hld1 (.nil hld2))⟩
      · rcases byteStream_match_step d2 (by decide +kernel) (by rfl) with ⟨hld3, d3⟩ | ⟨b3, l3, hld3, d3⟩
        · obtain ⟨z, rfl, rfl, -⟩ := take_u32_short_inv d3 (by rfl)
          exact .inl ⟨z, rfl, rfl, .consNone hld0 (.consNone hld1 (.consNone hld2 (.nil hld3)))⟩
        · obtain ⟨_, dargs, rfl⟩ := d3.tuple_inv
          obtain ⟨_, _, _, _, _, rfl, d1v, da1, rfl⟩ := dargs.cons_inv
          obtain ⟨rfl, rfl, rfl⟩ := d1v.literal_inv
          obtain ⟨w, _, _, cfb, _, rfl, dfb, da2, rfl⟩ := da1.cons_inv
          obtain ⟨vs, _, cfa, cfc, dfa, evFb, hcf⟩ := dfb.call_inv
          obtain ⟨arr, _, _, _, _, rfl, darr, daNil, rfl⟩ := dfa.cons_inv
          obtain ⟨rfl, rfl, rfl⟩ := daNil.nil_inv
          obtain ⟨_, daB, rfl⟩ := darr.array_inv
          obtain ⟨_, _, _, _, _, rfl, db0, daB1, rfl⟩ := daB.cons_inv
          obtain ⟨lb0, rfl, rfl⟩ := db0.var_inv; simp at lb0; subst lb0
          obtain ⟨_, _, _, _, _, rfl, db1, daB2, rfl⟩ := daB1.cons_inv
          obtain ⟨lb1, rfl, rfl⟩ := db1.var_inv; simp at lb1; subst lb1
          obtain ⟨_, _, _, _, _, rfl, db2, daB3, rfl⟩ := daB2.cons_inv
          obtain ⟨lb2, rfl, rfl⟩ := db2.var_inv; simp at lb2; subst lb2
          obtain ⟨_, _, _, _, _, rfl, db3, daB4, rfl⟩ := daB3.cons_inv
          obtain ⟨lb3, rfl, rfl⟩ := db3.var_inv; simp at lb3; subst lb3
          obtain ⟨rfl, rfl, rfl⟩ := daB4.nil_inv
          rw [instanceName_plain_some] at evFb hcf
          simp only [List.nil_append] at hcf; subst hcf
          obtain ⟨cfb', evFbA, -⟩ := ihFn (by simp at hlen; omega) isNarrow_u32_from_bytes evFb
          obtain ⟨rfl, rfl, rfl⟩ := aggr_u32_from_bytes_inv evFbA
          obtain ⟨_, _, _, _, _, rfl, dl3, da3, rfl⟩ := da2.cons_inv
          obtain ⟨ll3, rfl, rfl⟩ := dl3.var_inv; simp at ll3; subst ll3
          obtain ⟨rfl, rfl, rfl⟩ := da3.nil_inv
          exact .inr ⟨b0, b1, b2, b3, l3, rfl, rfl,
            .consSome hld0 (.consSome hld1 (.consSome hld2 (.consSome hld3 .zero))),
            evFbA, by simp⟩

private theorem take4_short_inv {locals : Environment F Nat} {inp r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsExpr NarrowRec.W [] locals
      (.tuple [.literal 0, .repeat (.global "UInt32::ZERO" (some (.array .field 4))) 4, .var "input"]) h r h' cs)
    (hv : locals.find? (·.1 == "input") = some ("input", inp)) :
    ∃ z, r = .tuple [.field 0, z, inp] ∧ h' = h ∧ cs = [] := by
  obtain ⟨_, dargs, rfl⟩ := ev.tuple_inv
  obtain ⟨_, _, _, _, _, rfl, d0, da1, rfl⟩ := dargs.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := d0.literal_inv
  obtain ⟨z, _, _, _, _, rfl, dz, da2, rfl⟩ := da1.cons_inv
  obtain ⟨_, dz0, rfl⟩ := dz.repeat_inv
  obtain ⟨rfl, rfl⟩ := narrow_u32_zero_inv dz0
  obtain ⟨_, _, _, _, _, rfl, di, da3, rfl⟩ := da2.cons_inv
  obtain ⟨li, rfl, rfl⟩ := di.var_inv
  rw [hv] at li; cases li
  obtain ⟨rfl, rfl, rfl⟩ := da3.nil_inv
  exact ⟨_, rfl, rfl, rfl⟩

private theorem take_u32_let_match_step {n : Nat}
    (ihFn : ∀ {name args h r h' cs}, cs.length < n → IsNarrowShared name →
      ObsFn NarrowRec.W name args h r h' cs →
      ∃ cs', ObsFn MultiStarkSource.Aggregate.W name args h r h' cs' ∧ cs' ⊆ cs)
    {locals : Environment F Nat} {vName okName wName : String}
    {ptr r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    {eZero eSucc : Generic.Expr F}
    (ev : ObsExpr NarrowRec.W [] locals
      (.letValue (.tuple [.bind okName, .bind wName, .bind "l"])
        (.call "Blake3::take_u32" (some []) [.var vName])
        (.matchValue (.var okName) [(.literal 0, eZero), (.wildcard, eSucc)])) h r h' cs)
    (hlen : cs.length ≤ n)
    (hv : locals.find? (·.1 == vName) = some (vName, ptr)) :
    (∃ z c1 c2, TakeBytes h 4 ptr none ∧
      ObsExpr NarrowRec.W [] ((okName, .field 0) :: (wName, z) :: ("l", ptr) :: locals) eZero h r h' c2 ∧
      cs = c1 ++ c2) ∨
    (∃ b0 b1 b2 b3 tail c1 c2,
      TakeBytes h 4 ptr (some ([b0, b1, b2, b3], tail)) ∧
      ObsFn MultiStarkSource.Aggregate.W "UInt32::from_bytes"
        [.tuple [b0, b1, b2, b3]] h (.tuple [b0, b1, b2, b3]) h [] ∧
      ⟨"UInt32::from_bytes", [.tuple [b0, b1, b2, b3]], h⟩ ∈ c1 ∧
      ObsExpr NarrowRec.W []
        ((okName, .field 1) :: (wName, .tuple [b0, b1, b2, b3]) :: ("l", tail) :: locals)
        eSucc h r h' c2 ∧
      cs = c1 ++ c2) := by
  obtain ⟨vtu, mtu, bs, c1, c2, dtu, hmt, dm, hcs⟩ := ev.letValue_inv
  obtain ⟨vs, _, cfa, cfc, dfa, evTu, hctu⟩ := dtu.call_inv
  obtain ⟨_, _, _, _, _, rfl, dv, daNil, rfl⟩ := dfa.cons_inv
  obtain ⟨lv, rfl, rfl⟩ := dv.var_inv
  rw [hv] at lv; cases lv
  obtain ⟨rfl, rfl, rfl⟩ := daNil.nil_inv
  rw [instanceName_plain_some] at evTu hctu
  simp only [List.nil_append] at hctu; subst hctu
  obtain ⟨ys, hys, hlen3, ml⟩ := matchPattern_tuple_inv hmt
  rcases ys with _ | ⟨y0, _ | ⟨y1, _ | ⟨y2, _ | ⟨_, _⟩⟩⟩⟩ <;> simp at hlen3
  simp [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure] at ml
  subst hys ml
  have hlenCfc : cfc.length < n := by rw [hcs] at hlen; simp at hlen; omega
  rcases narrow_take_u32_inv ihFn (Nat.le_of_lt hlenCfc) evTu with
    ⟨z, hz, hmEq, htb⟩ | ⟨b0, b1, b2, b3, tail, hw, hmEq, htb, evFb, hmemFb⟩
  · subst hmEq
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hz
    obtain ⟨rfl, hy1, rfl⟩ := hz; subst hy1
    obtain ⟨_, _, bsM, _, _, _, dok, sel, dbr, hcm⟩ := dm.matchValue_inv
    obtain ⟨lok, rfl, rfl⟩ := dok.var_inv; simp at lok; subst lok
    rcases selectArm_cons_inv sel with ⟨hm0, rfl⟩ | ⟨hno0, _⟩
    · have hbs0 := (matchPattern_literal_eq hm0).2; subst hbs0
      simp only [List.nil_append] at hcm; subst hcm
      exact .inl ⟨y1, _, _, htb, dbr, hcs⟩
    · have h0 : ∀ m, NarrowRec.W.matchPattern [] m (.literal 0) (.field 0) = .ok (some []) := fun _ => by
        simp [SourceSemantics.World.matchPattern, matchPatternWith, Aiur.Pattern.bindings]
      rw [h0] at hno0; cases hno0
  · subst hmEq
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hw
    obtain ⟨rfl, hy1, hy2⟩ := hw; subst hy1 hy2
    obtain ⟨_, _, bsM, _, _, _, dok, sel, dbr, hcm⟩ := dm.matchValue_inv
    obtain ⟨lok, rfl, rfl⟩ := dok.var_inv; simp at lok; subst lok
    rcases selectArm_cons_inv sel with ⟨hm0, -⟩ | ⟨-, sel1⟩
    · have h10 := Value.field.inj (matchPattern_literal_eq hm0).1
      exact absurd h10 one_ne_zero
    · rcases selectArm_cons_inv sel1 with ⟨hmW, rfl⟩ | ⟨-, sel2⟩
      · have hbsW := matchPattern_wildcard_inv hmW; subst hbsW
        simp only [List.nil_append] at hcm; subst hcm
        exact .inr ⟨b0, b1, b2, b3, y2, _, _, htb, evFb, List.mem_cons_of_mem _ hmemFb, dbr, hcs⟩
      · exact (selectArm_nil_inv sel2).elim

private theorem narrow_take4_u32_inv {n : Nat}
    (ihFn : ∀ {name args h r h' cs}, cs.length < n → IsNarrowShared name →
      ObsFn NarrowRec.W name args h r h' cs →
      ∃ cs', ObsFn MultiStarkSource.Aggregate.W name args h r h' cs' ∧ cs' ⊆ cs)
    {inp r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hlen : cs.length ≤ n)
    (ob : ObsFn NarrowRec.W "Blake3::take4_u32" [inp] h r h' cs) :
    (∃ z, r = .tuple [.field 0, z, inp] ∧ h' = h ∧ TakeBytes h 16 inp none) ∨
    (∃ (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 tail : SourceValue F),
      let w0 : SourceValue F := .tuple [b0, b1, b2, b3]
      let w1 : SourceValue F := .tuple [b4, b5, b6, b7]
      let w2 : SourceValue F := .tuple [b8, b9, b10, b11]
      let w3 : SourceValue F := .tuple [b12, b13, b14, b15]
      r = .tuple [.field 1, .tuple [w0, w1, w2, w3], tail] ∧ h' = h ∧
      TakeBytes h 16 inp (some ([b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15], tail)) ∧
      (∀ w ∈ [w0, w1, w2, w3],
        ObsFn MultiStarkSource.Aggregate.W "UInt32::from_bytes" [w] h w h [] ∧
        ⟨"UInt32::from_bytes", [w], h⟩ ∈ cs)) := by
  obtain ⟨-, body⟩ := function_inv_prep NarrowRec.Blake3.take4_u32.lookup (by decide +kernel) ob
  change ObsExpr NarrowRec.W [] [("input", inp)] NarrowRec.Blake3.take4_u32.body h r h' cs at body
  dsimp only [NarrowRec.Blake3.take4_u32] at body
  rcases take_u32_let_match_step ihFn body hlen (by rfl) with
    ⟨_, _, _, htb0, dz0, _⟩ | ⟨b0, b1, b2, b3, l0, c0a, c0b, htb0, ev0, hm0, d1, hc0⟩
  · obtain ⟨z, rfl, rfl, -⟩ := take4_short_inv dz0 (by rfl)
    exact .inl ⟨z, rfl, rfl, by
      cases htb0 with
      | nil hld => exact .nil hld
      | consNone hld ht =>
        cases ht with
        | nil hld1 => exact .consNone hld (.nil hld1)
        | consNone hld1 ht1 =>
          cases ht1 with
          | nil hld2 => exact .consNone hld (.consNone hld1 (.nil hld2))
          | consNone hld2 ht2 =>
            cases ht2 with
            | nil hld3 => exact .consNone hld (.consNone hld1 (.consNone hld2 (.nil hld3)))
            | consNone _ ht3 => cases ht3⟩
  · have hlen1 : c0b.length ≤ n := by rw [hc0] at hlen; simp at hlen; omega
    rcases take_u32_let_match_step ihFn d1 hlen1 (by rfl) with
      ⟨_, _, _, htb1, dz1, _⟩ | ⟨b4, b5, b6, b7, l1, c1a, c1b, htb1, ev1, hm1, d2, hc1⟩
    · obtain ⟨z, rfl, rfl, -⟩ := take4_short_inv dz1 (by rfl)
      have h12 : TakeBytes h' 12 l0 none := by
        cases htb1 with
        | nil hld => exact .nil hld
        | consNone hld ht =>
          cases ht with
          | nil hld1 => exact .consNone hld (.nil hld1)
          | consNone hld1 ht1 =>
            cases ht1 with
            | nil hld2 => exact .consNone hld (.consNone hld1 (.nil hld2))
            | consNone hld2 ht2 =>
              cases ht2 with
              | nil hld3 => exact .consNone hld (.consNone hld1 (.consNone hld2 (.nil hld3)))
              | consNone _ ht3 => cases ht3
      exact .inl ⟨z, rfl, rfl, htb0.append_none h12⟩
    · have hlen2 : c1b.length ≤ n := by rw [hc1] at hlen1; simp at hlen1; omega
      rcases take_u32_let_match_step ihFn d2 hlen2 (by rfl) with
        ⟨_, _, _, htb2, dz2, _⟩ | ⟨b8, b9, b10, b11, l2, c2a, c2b, htb2, ev2, hm2, d3, hc2⟩
      · obtain ⟨z, rfl, rfl, -⟩ := take4_short_inv dz2 (by rfl)
        have h8 : TakeBytes h' 8 l1 none := by
          cases htb2 with
          | nil hld => exact .nil hld
          | consNone hld ht =>
            cases ht with
            | nil hld1 => exact .consNone hld (.nil hld1)
            | consNone hld1 ht1 =>
              cases ht1 with
              | nil hld2 => exact .consNone hld (.consNone hld1 (.nil hld2))
              | consNone hld2 ht2 =>
                cases ht2 with
                | nil hld3 => exact .consNone hld (.consNone hld1 (.consNone hld2 (.nil hld3)))
                | consNone _ ht3 => cases ht3
        exact .inl ⟨z, rfl, rfl, (htb0.append_some htb1).append_none h8⟩
      · have hlen3 : c2b.length ≤ n := by rw [hc2] at hlen2; simp at hlen2; omega
        rcases take_u32_let_match_step ihFn d3 hlen3 (by rfl) with
          ⟨_, _, _, htb3, dz3, _⟩ | ⟨b12, b13, b14, b15, l3, c3a, c3b, htb3, ev3, hm3, d4, hc3⟩
        · obtain ⟨z, rfl, rfl, -⟩ := take4_short_inv dz3 (by rfl)
          exact .inl ⟨z, rfl, rfl, ((htb0.append_some htb1).append_some htb2).append_none htb3⟩
        · obtain ⟨_, dargs, rfl⟩ := d4.tuple_inv
          obtain ⟨_, _, _, _, _, rfl, d1v, da1, rfl⟩ := dargs.cons_inv
          obtain ⟨rfl, rfl, rfl⟩ := d1v.literal_inv
          obtain ⟨_, _, _, _, _, rfl, darr, da2, rfl⟩ := da1.cons_inv
          obtain ⟨_, daW, rfl⟩ := darr.array_inv
          obtain ⟨_, _, _, _, _, rfl, dw0, daW1, rfl⟩ := daW.cons_inv
          obtain ⟨lw0, rfl, rfl⟩ := dw0.var_inv; simp at lw0; subst lw0
          obtain ⟨_, _, _, _, _, rfl, dw1, daW2, rfl⟩ := daW1.cons_inv
          obtain ⟨lw1, rfl, rfl⟩ := dw1.var_inv; simp at lw1; subst lw1
          obtain ⟨_, _, _, _, _, rfl, dw2, daW3, rfl⟩ := daW2.cons_inv
          obtain ⟨lw2, rfl, rfl⟩ := dw2.var_inv; simp at lw2; subst lw2
          obtain ⟨_, _, _, _, _, rfl, dw3, daW4, rfl⟩ := daW3.cons_inv
          obtain ⟨lw3, rfl, rfl⟩ := dw3.var_inv; simp at lw3; subst lw3
          obtain ⟨rfl, rfl, rfl⟩ := daW4.nil_inv
          obtain ⟨_, _, _, _, _, rfl, dl3, da3, rfl⟩ := da2.cons_inv
          obtain ⟨ll3, rfl, rfl⟩ := dl3.var_inv; simp at ll3; subst ll3
          obtain ⟨rfl, rfl, rfl⟩ := da3.nil_inv
          refine .inr ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, l3,
            rfl, rfl, ?_, ?_⟩
          · exact ((htb0.append_some htb1).append_some htb2).append_some htb3
          · intro w hw
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl | rfl | rfl
            · exact ⟨ev0, by rw [hc0]; simp [hm0]⟩
            · exact ⟨ev1, by rw [hc0, hc1]; simp [hm1]⟩
            · exact ⟨ev2, by rw [hc0, hc1, hc2]; simp [hm2]⟩
            · exact ⟨ev3, by rw [hc0, hc1, hc2, hc3]; simp [hm3]⟩

private theorem TakeBytes.weaken_none {h : Heap F} {m k : Nat} {p : SourceValue F}
    (hle : m ≤ k) (ht : TakeBytes h m p none) : TakeBytes h k p none := by
  induction m generalizing p k with
  | zero => cases ht
  | succ m ih =>
    cases ht with
    | nil hld =>
      cases k with
      | zero => omega
      | succ _ => exact .nil hld
    | consNone hld ht' =>
      cases k with
      | zero => omega
      | succ k' => exact .consNone hld (ih (by omega) ht')

private theorem take4_u32_let_match_step {n : Nat}
    (ihFn : ∀ {name args h r h' cs}, cs.length < n → IsNarrowShared name →
      ObsFn NarrowRec.W name args h r h' cs →
      ∃ cs', ObsFn MultiStarkSource.Aggregate.W name args h r h' cs' ∧ cs' ⊆ cs)
    {locals : Environment F Nat} {vName okName qName : String}
    {ptr r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    {eZero eSucc : Generic.Expr F}
    (ev : ObsExpr NarrowRec.W [] locals
      (.letValue (.tuple [.bind okName, .bind qName, .bind "l"])
        (.call "Blake3::take4_u32" (some []) [.var vName])
        (.matchValue (.var okName) [(.literal 0, eZero), (.wildcard, eSucc)])) h r h' cs)
    (hlen : cs.length ≤ n)
    (hv : locals.find? (·.1 == vName) = some (vName, ptr)) :
    (∃ z c1 c2, TakeBytes h 16 ptr none ∧
      ObsExpr NarrowRec.W [] ((okName, .field 0) :: (qName, z) :: ("l", ptr) :: locals) eZero h r h' c2 ∧
      cs = c1 ++ c2) ∨
    (∃ (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 tail : SourceValue F)
      (c1 c2 : List (Call F)),
      let w0 : SourceValue F := .tuple [b0, b1, b2, b3]
      let w1 : SourceValue F := .tuple [b4, b5, b6, b7]
      let w2 : SourceValue F := .tuple [b8, b9, b10, b11]
      let w3 : SourceValue F := .tuple [b12, b13, b14, b15]
      TakeBytes h 16 ptr (some ([b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15], tail)) ∧
      (∀ w ∈ [w0, w1, w2, w3],
        ObsFn MultiStarkSource.Aggregate.W "UInt32::from_bytes" [w] h w h [] ∧
        ⟨"UInt32::from_bytes", [w], h⟩ ∈ c1) ∧
      ObsExpr NarrowRec.W []
        ((okName, .field 1) :: (qName, .tuple [w0, w1, w2, w3]) :: ("l", tail) :: locals)
        eSucc h r h' c2 ∧
      cs = c1 ++ c2) := by
  obtain ⟨vq, mq, bs, c1, c2, dq, hmt, dm, hcs⟩ := ev.letValue_inv
  obtain ⟨vs, _, cfa, cfc, dfa, evQ, hcq⟩ := dq.call_inv
  obtain ⟨_, _, _, _, _, rfl, dv, daNil, rfl⟩ := dfa.cons_inv
  obtain ⟨lv, rfl, rfl⟩ := dv.var_inv
  rw [hv] at lv; cases lv
  obtain ⟨rfl, rfl, rfl⟩ := daNil.nil_inv
  rw [instanceName_plain_some] at evQ hcq
  simp only [List.nil_append] at hcq; subst hcq
  obtain ⟨ys, hys, hlen3, ml⟩ := matchPattern_tuple_inv hmt
  rcases ys with _ | ⟨y0, _ | ⟨y1, _ | ⟨y2, _ | ⟨_, _⟩⟩⟩⟩ <;> simp at hlen3
  simp [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure] at ml
  subst hys ml
  have hlenCfc : cfc.length < n := by rw [hcs] at hlen; simp at hlen; omega
  rcases narrow_take4_u32_inv ihFn (Nat.le_of_lt hlenCfc) evQ with
    ⟨z, hz, hmEq, htb⟩ |
    ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, tail, hw, hmEq, htb, hfb⟩
  · subst hmEq
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hz
    obtain ⟨rfl, hy1, rfl⟩ := hz; subst hy1
    obtain ⟨_, _, bsM, _, _, _, dok, sel, dbr, hcm⟩ := dm.matchValue_inv
    obtain ⟨lok, rfl, rfl⟩ := dok.var_inv; simp at lok; subst lok
    rcases selectArm_cons_inv sel with ⟨hm0, rfl⟩ | ⟨hno0, _⟩
    · have hbs0 := (matchPattern_literal_eq hm0).2; subst hbs0
      simp only [List.nil_append] at hcm; subst hcm
      exact .inl ⟨y1, _, _, htb, dbr, hcs⟩
    · have h0 : ∀ m, NarrowRec.W.matchPattern [] m (.literal 0) (.field 0) = .ok (some []) := fun _ => by
        simp [SourceSemantics.World.matchPattern, matchPatternWith, Aiur.Pattern.bindings]
      rw [h0] at hno0; cases hno0
  · subst hmEq
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hw
    obtain ⟨rfl, hy1, hy2⟩ := hw; subst hy1 hy2
    obtain ⟨_, _, bsM, _, _, _, dok, sel, dbr, hcm⟩ := dm.matchValue_inv
    obtain ⟨lok, rfl, rfl⟩ := dok.var_inv; simp at lok; subst lok
    rcases selectArm_cons_inv sel with ⟨hm0, -⟩ | ⟨-, sel1⟩
    · exact absurd (Value.field.inj (matchPattern_literal_eq hm0).1) one_ne_zero
    · rcases selectArm_cons_inv sel1 with ⟨hmW, rfl⟩ | ⟨-, sel2⟩
      · have hbsW := matchPattern_wildcard_inv hmW; subst hbsW
        simp only [List.nil_append] at hcm; subst hcm
        exact .inr ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, y2,
          _, _, htb, fun w hw => let ⟨e, m⟩ := hfb w hw; ⟨e, List.mem_cons_of_mem _ m⟩, dbr, hcs⟩
      · exact (selectArm_nil_inv sel2).elim

private theorem take_block_short_expr_inv {locals : Environment F Nat} {r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsExpr NarrowRec.W [] locals (.construct "Blake3::BlockRead" (some []) "Short" []) h r h' cs) :
    r = .construct "Blake3::BlockRead" "Short" [] ∧ h' = h ∧ cs = [] := by
  obtain ⟨_, dargs, rfl⟩ := ev.construct_inv
  obtain ⟨rfl, rfl, rfl⟩ := dargs.nil_inv
  exact ⟨by rw [instanceName_plain_some], rfl, rfl⟩

private theorem take_block_build_short_step {locals : Environment F Nat}
    {vName bName : String} {ptr : SourceValue F} {h : Heap F} {m : Nat}
    {nodeTy : Generic.Ty} {next : Generic.Expr F}
    (hNode : constructorName [] nodeTy = IxVM.Refinement.byteStreamEnum)
    (hv : locals.find? (·.1 == vName) = some (vName, ptr))
    (htb : TakeBytes h (m + 1) ptr none)
    (hCons : ∀ b l, TakeBytes h m l none →
      ObsExpr MultiStarkSource.Aggregate.W [] ((bName, b) :: ("l", l) :: locals) next h
        (.construct "Blake3::BlockRead" "Short" []) h []) :
    ObsExpr MultiStarkSource.Aggregate.W [] locals
      (.matchValue (.load (.var vName))
        [(.construct nodeTy "Nil" [], .construct "Blake3::BlockRead" (some []) "Short" []),
         (.construct nodeTy "Cons" [.bind bName, .bind "l"], next)]) h
      (.construct "Blake3::BlockRead" "Short" []) h [] := by
  cases htb with
  | nil hld =>
    have hsel : SourceSemantics.selectArm MultiStarkSource.Aggregate.W [] h
        (.construct IxVM.Refinement.byteStreamEnum "Nil" [])
        [(.construct nodeTy "Nil" [], .construct "Blake3::BlockRead" (some []) "Short" []),
         (.construct nodeTy "Cons" [.bind bName, .bind "l"], next)] =
        .ok (some ([], .construct "Blake3::BlockRead" (some []) "Short" [])) := by
      simp [SourceSemantics.selectArm, SourceSemantics.World.matchPattern, matchPatternWith, hNode, matchListWith,
        bind, Except.bind, pure, Except.pure]
    refine .matchValue (.load (.var hv) hld) hsel ?_
    simpa [instanceName_plain_some] using
      (ObsExpr.construct (world := MultiStarkSource.Aggregate.W) (types := [])
        (locals := locals) (name := "Blake3::BlockRead") (args := some []) (ctor := "Short") .nil)
  | @consNone _ _ b l hld ht =>
    have hsel : SourceSemantics.selectArm MultiStarkSource.Aggregate.W [] h
        (.construct IxVM.Refinement.byteStreamEnum "Cons" [b, l])
        [(.construct nodeTy "Nil" [], .construct "Blake3::BlockRead" (some []) "Short" []),
         (.construct nodeTy "Cons" [.bind bName, .bind "l"], next)] =
        .ok (some ([(bName, b), ("l", l)], next)) := by
      simp [SourceSemantics.selectArm, SourceSemantics.World.matchPattern, matchPatternWith, hNode, matchListWith,
        bind, Except.bind, pure, Except.pure]
    exact .matchValue (.load (.var hv) hld) hsel (hCons b l ht)

private theorem u32_from_bytes_call_expr {locals : Environment F Nat}
    {n0 n1 n2 n3 : String} {b0 b1 b2 b3 : SourceValue F} {h : Heap F}
    (h0 : locals.find? (·.1 == n0) = some (n0, b0))
    (h1 : locals.find? (·.1 == n1) = some (n1, b1))
    (h2 : locals.find? (·.1 == n2) = some (n2, b2))
    (h3 : locals.find? (·.1 == n3) = some (n3, b3))
    (ev : ObsFn MultiStarkSource.Aggregate.W "UInt32::from_bytes"
      [.tuple [b0, b1, b2, b3]] h (.tuple [b0, b1, b2, b3]) h []) :
    ObsExpr MultiStarkSource.Aggregate.W [] locals
      (.call "UInt32::from_bytes" (some []) [.array [.var n0, .var n1, .var n2, .var n3]])
      h (.tuple [b0, b1, b2, b3]) h [⟨"UInt32::from_bytes", [.tuple [b0, b1, b2, b3]], h⟩] := by
  have dArr : ObsExpr MultiStarkSource.Aggregate.W [] locals
      (.array [.var n0, .var n1, .var n2, .var n3]) h (.tuple [b0, b1, b2, b3]) h [] :=
    .array (.cons (.var h0) (.cons (.var h1) (.cons (.var h2) (.cons (.var h3) .nil))))
  have hc := ObsExpr.call (types := []) (args := [.array [.var n0, .var n1, .var n2, .var n3]])
    (name := "UInt32::from_bytes") (typeArgs := some [])
    (.cons dArr .nil) (by rw [instanceName_plain_some]; exact ev)
  rw [instanceName_plain_some] at hc
  simpa using hc

private theorem idx_var_inv {locals : Environment F Nat} {vName : String} {i : Nat}
    {val r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsExpr NarrowRec.W [] locals (.index (.var vName) i) h r h' cs)
    (hv : locals.find? (·.1 == vName) = some (vName, val)) :
    projectValue val i = .ok r ∧ h' = h ∧ cs = [] := by
  cases ev with
  | index dv hproj =>
    obtain ⟨lv, rfl, rfl⟩ := dv.var_inv
    rw [hv] at lv; cases lv
    exact ⟨hproj, rfl, rfl⟩

private theorem take_block_build_some_step {locals : Environment F Nat}
    {vName bName : String} {ptr b tail r : SourceValue F} {bs : List (SourceValue F)}
    {h : Heap F} {m : Nat} {nodeTy : Generic.Ty} {next : Generic.Expr F} {cs : List (Call F)}
    (hNode : constructorName [] nodeTy = IxVM.Refinement.byteStreamEnum)
    (hv : locals.find? (·.1 == vName) = some (vName, ptr))
    (htb : TakeBytes h (m + 1) ptr (some (b :: bs, tail)))
    (hCons : ∀ l, TakeBytes h m l (some (bs, tail)) →
      ObsExpr MultiStarkSource.Aggregate.W [] ((bName, b) :: ("l", l) :: locals) next h r h cs) :
    ObsExpr MultiStarkSource.Aggregate.W [] locals
      (.matchValue (.load (.var vName))
        [(.construct nodeTy "Nil" [], .construct "Blake3::BlockRead" (some []) "Short" []),
         (.construct nodeTy "Cons" [.bind bName, .bind "l"], next)]) h r h cs := by
  cases htb with
  | @consSome _ _ _ l _ _ hld ht =>
    have hsel : SourceSemantics.selectArm MultiStarkSource.Aggregate.W [] h
        (.construct IxVM.Refinement.byteStreamEnum "Cons" [b, l])
        [(.construct nodeTy "Nil" [], .construct "Blake3::BlockRead" (some []) "Short" []),
         (.construct nodeTy "Cons" [.bind bName, .bind "l"], next)] =
        .ok (some ([(bName, b), ("l", l)], next)) := by
      simp [SourceSemantics.selectArm, SourceSemantics.World.matchPattern, matchPatternWith, hNode, matchListWith,
        bind, Except.bind, pure, Except.pure]
    exact .matchValue (.load (.var hv) hld) hsel (hCons l ht)

set_option maxHeartbeats 2400000 in
private theorem narrow_take_block_step {n : Nat}
    (ihFn : ∀ {name args h r h' cs}, cs.length < n → IsNarrowShared name →
      ObsFn NarrowRec.W name args h r h' cs →
      ∃ cs', ObsFn MultiStarkSource.Aggregate.W name args h r h' cs' ∧ cs' ⊆ cs)
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (hlen : cs.length ≤ n)
    (ob : ObsFn NarrowRec.W "Blake3::take_block" args h r h' cs) :
    ∃ cs', ObsFn MultiStarkSource.Aggregate.W "Blake3::take_block" args h r h' cs' ∧ cs' ⊆ cs := by
  obtain ⟨hprep, body⟩ := function_inv_prep NarrowRec.Blake3.take_block.lookup (by decide +kernel) ob
  have hRecPrep := prepare_narrow_to_rec_sameParams NarrowRec.Blake3.take_block.lookup
    NarrowRec.rec_Blake3_take_block_lookup rfl hprep
  have hIsRec := isRec_b3 "Blake3::take_block" (by decide +kernel) (by decide +kernel)
  have hAggrPrep := rec_to_aggr_subWorld.prepare _ hIsRec _ _ hRecPrep
  have hArgsLen : args.length = 1 := by
    simp only [NarrowRec.source, Source.world, sourceWorld,
      NarrowRec.Blake3.take_block.lookup] at hprep
    have hty := (SourceFunction.prepare_iff.mp hprep).1
    have hlenEq := congrArg List.length hty
    simp [NarrowRec.Blake3.take_block] at hlenEq
    omega
  rcases args with _ | ⟨inp, _ | ⟨_, _⟩⟩ <;> simp at hArgsLen
  change ObsExpr NarrowRec.W [] [("input", inp)] NarrowRec.Blake3.take_block.body h r h' cs at body
  dsimp only [NarrowRec.Blake3.take_block] at body
  have hNode : constructorName [] (.named "Lists::Node" [.field]) =
      IxVM.Refinement.byteStreamEnum := by decide +kernel
  have hBuildShort : ∀ (htb : TakeBytes h 64 inp none),
      ObsExpr MultiStarkSource.Aggregate.W [] [("input", inp)]
        MultiStarkSource.Aggregate.Blake3.take_block.body h
        (.construct "Blake3::BlockRead" "Short" []) h [] := by
    intro htb
    dsimp only [MultiStarkSource.Aggregate.Blake3.take_block]
    repeat
      refine take_block_build_short_step hNode (by simp) htb fun _ _ htb' => ?_
      clear htb
      have htb := htb'; clear htb'
    cases htb
  rcases take4_u32_let_match_step ihFn body hlen (by rfl) with
    ⟨_, _, _, htb0, dz0, _⟩ |
    ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, l0, c0a, c0b, htb0, hfb0, d1, hc0⟩
  · obtain ⟨rfl, rfl, -⟩ := take_block_short_expr_inv dz0
    exact ⟨[], .intro hAggrPrep (hBuildShort (htb0.weaken_none (k := 64) (by omega))), List.nil_subset _⟩
  · have hlen1 : c0b.length ≤ n := by rw [hc0] at hlen; simp at hlen; omega
    rcases take4_u32_let_match_step ihFn d1 hlen1 (by rfl) with
      ⟨_, _, _, htb1, dz1, _⟩ |
      ⟨b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, l1, c1a, c1b, htb1, hfb1, d2, hc1⟩
    · obtain ⟨rfl, rfl, -⟩ := take_block_short_expr_inv dz1
      exact ⟨[], .intro hAggrPrep (hBuildShort (htb0.append_none (htb1.weaken_none (k := 48) (by omega)))),
        List.nil_subset _⟩
    · have hlen2 : c1b.length ≤ n := by rw [hc1] at hlen1; simp at hlen1; omega
      rcases take4_u32_let_match_step ihFn d2 hlen2 (by rfl) with
        ⟨_, _, _, htb2, dz2, _⟩ |
        ⟨b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47, l2, c2a, c2b, htb2, hfb2, d3, hc2⟩
      · obtain ⟨rfl, rfl, -⟩ := take_block_short_expr_inv dz2
        exact ⟨[], .intro hAggrPrep (hBuildShort ((htb0.append_some htb1).append_none (htb2.weaken_none (k := 32) (by omega)))),
          List.nil_subset _⟩
      · have hlen3 : c2b.length ≤ n := by rw [hc2] at hlen2; simp at hlen2; omega
        rcases take4_u32_let_match_step ihFn d3 hlen3 (by rfl) with
          ⟨_, _, _, htb3, dz3, _⟩ |
          ⟨b48, b49, b50, b51, b52, b53, b54, b55, b56, b57, b58, b59, b60, b61, b62, b63, l3, c3a, c3b, htb3, hfb3, d4, hc3⟩
        · obtain ⟨rfl, rfl, -⟩ := take_block_short_expr_inv dz3
          exact ⟨[], .intro hAggrPrep (hBuildShort (((htb0.append_some htb1).append_some htb2).append_none htb3)),
            List.nil_subset _⟩
        · obtain ⟨_, dC, rfl⟩ := d4.construct_inv
          obtain ⟨_, _, _, _, _, rfl, dArr, da1, rfl⟩ := dC.cons_inv
          obtain ⟨_, _, _, _, _, rfl, dL, da2, rfl⟩ := da1.cons_inv
          obtain ⟨rfl, rfl, rfl⟩ := da2.nil_inv
          obtain ⟨lL, rfl, rfl⟩ := dL.var_inv; simp at lL; subst lL
          obtain ⟨_, daE0, rfl⟩ := dArr.array_inv
          obtain ⟨_, _, _, _, _, rfl, e0, daE1, rfl⟩ := daE0.cons_inv
          obtain ⟨p0, rfl, rfl⟩ := idx_var_inv e0 (by rfl); simp [projectValue, pure, Except.pure] at p0; subst p0
          obtain ⟨_, _, _, _, _, rfl, e1, daE2, rfl⟩ := daE1.cons_inv
          obtain ⟨p1, rfl, rfl⟩ := idx_var_inv e1 (by rfl); simp [projectValue, pure, Except.pure] at p1; subst p1
          obtain ⟨_, _, _, _, _, rfl, e2, daE3, rfl⟩ := daE2.cons_inv
          obtain ⟨p2, rfl, rfl⟩ := idx_var_inv e2 (by rfl); simp [projectValue, pure, Except.pure] at p2; subst p2
          obtain ⟨_, _, _, _, _, rfl, e3, daE4, rfl⟩ := daE3.cons_inv
          obtain ⟨p3, rfl, rfl⟩ := idx_var_inv e3 (by rfl); simp [projectValue, pure, Except.pure] at p3; subst p3
          obtain ⟨_, _, _, _, _, rfl, e4, daE5, rfl⟩ := daE4.cons_inv
          obtain ⟨p4, rfl, rfl⟩ := idx_var_inv e4 (by rfl); simp [projectValue, pure, Except.pure] at p4; subst p4
          obtain ⟨_, _, _, _, _, rfl, e5, daE6, rfl⟩ := daE5.cons_inv
          obtain ⟨p5, rfl, rfl⟩ := idx_var_inv e5 (by rfl); simp [projectValue, pure, Except.pure] at p5; subst p5
          obtain ⟨_, _, _, _, _, rfl, e6, daE7, rfl⟩ := daE6.cons_inv
          obtain ⟨p6, rfl, rfl⟩ := idx_var_inv e6 (by rfl); simp [projectValue, pure, Except.pure] at p6; subst p6
          obtain ⟨_, _, _, _, _, rfl, e7, daE8, rfl⟩ := daE7.cons_inv
          obtain ⟨p7, rfl, rfl⟩ := idx_var_inv e7 (by rfl); simp [projectValue, pure, Except.pure] at p7; subst p7
          obtain ⟨_, _, _, _, _, rfl, e8, daE9, rfl⟩ := daE8.cons_inv
          obtain ⟨p8, rfl, rfl⟩ := idx_var_inv e8 (by rfl); simp [projectValue, pure, Except.pure] at p8; subst p8
          obtain ⟨_, _, _, _, _, rfl, e9, daE10, rfl⟩ := daE9.cons_inv
          obtain ⟨p9, rfl, rfl⟩ := idx_var_inv e9 (by rfl); simp [projectValue, pure, Except.pure] at p9; subst p9
          obtain ⟨_, _, _, _, _, rfl, e10, daE11, rfl⟩ := daE10.cons_inv
          obtain ⟨p10, rfl, rfl⟩ := idx_var_inv e10 (by rfl); simp [projectValue, pure, Except.pure] at p10; subst p10
          obtain ⟨_, _, _, _, _, rfl, e11, daE12, rfl⟩ := daE11.cons_inv
          obtain ⟨p11, rfl, rfl⟩ := idx_var_inv e11 (by rfl); simp [projectValue, pure, Except.pure] at p11; subst p11
          obtain ⟨_, _, _, _, _, rfl, e12, daE13, rfl⟩ := daE12.cons_inv
          obtain ⟨p12, rfl, rfl⟩ := idx_var_inv e12 (by rfl); simp [projectValue, pure, Except.pure] at p12; subst p12
          obtain ⟨_, _, _, _, _, rfl, e13, daE14, rfl⟩ := daE13.cons_inv
          obtain ⟨p13, rfl, rfl⟩ := idx_var_inv e13 (by rfl); simp [projectValue, pure, Except.pure] at p13; subst p13
          obtain ⟨_, _, _, _, _, rfl, e14, daE15, rfl⟩ := daE14.cons_inv
          obtain ⟨p14, rfl, rfl⟩ := idx_var_inv e14 (by rfl); simp [projectValue, pure, Except.pure] at p14; subst p14
          obtain ⟨_, _, _, _, _, rfl, e15, daE16, rfl⟩ := daE15.cons_inv
          obtain ⟨p15, rfl, rfl⟩ := idx_var_inv e15 (by rfl); simp [projectValue, pure, Except.pure] at p15; subst p15
          obtain ⟨rfl, rfl, rfl⟩ := daE16.nil_inv
          have htb64 := ((htb0.append_some htb1).append_some htb2).append_some htb3
          simp only [List.cons_append, List.nil_append] at htb64
          obtain ⟨ev0, hm0⟩ := hfb0 (.tuple [b0, b1, b2, b3]) (by simp)
          obtain ⟨ev1, hm1⟩ := hfb0 (.tuple [b4, b5, b6, b7]) (by simp)
          obtain ⟨ev2, hm2⟩ := hfb0 (.tuple [b8, b9, b10, b11]) (by simp)
          obtain ⟨ev3, hm3⟩ := hfb0 (.tuple [b12, b13, b14, b15]) (by simp)
          obtain ⟨ev4, hm4⟩ := hfb1 (.tuple [b16, b17, b18, b19]) (by simp)
          obtain ⟨ev5, hm5⟩ := hfb1 (.tuple [b20, b21, b22, b23]) (by simp)
          obtain ⟨ev6, hm6⟩ := hfb1 (.tuple [b24, b25, b26, b27]) (by simp)
          obtain ⟨ev7, hm7⟩ := hfb1 (.tuple [b28, b29, b30, b31]) (by simp)
          obtain ⟨ev8, hm8⟩ := hfb2 (.tuple [b32, b33, b34, b35]) (by simp)
          obtain ⟨ev9, hm9⟩ := hfb2 (.tuple [b36, b37, b38, b39]) (by simp)
          obtain ⟨ev10, hm10⟩ := hfb2 (.tuple [b40, b41, b42, b43]) (by simp)
          obtain ⟨ev11, hm11⟩ := hfb2 (.tuple [b44, b45, b46, b47]) (by simp)
          obtain ⟨ev12, hm12⟩ := hfb3 (.tuple [b48, b49, b50, b51]) (by simp)
          obtain ⟨ev13, hm13⟩ := hfb3 (.tuple [b52, b53, b54, b55]) (by simp)
          obtain ⟨ev14, hm14⟩ := hfb3 (.tuple [b56, b57, b58, b59]) (by simp)
          obtain ⟨ev15, hm15⟩ := hfb3 (.tuple [b60, b61, b62, b63]) (by simp)
          let calls16 : List (Call F) :=
            [⟨"UInt32::from_bytes", [.tuple [b0, b1, b2, b3]], h'⟩,
             ⟨"UInt32::from_bytes", [.tuple [b4, b5, b6, b7]], h'⟩,
             ⟨"UInt32::from_bytes", [.tuple [b8, b9, b10, b11]], h'⟩,
             ⟨"UInt32::from_bytes", [.tuple [b12, b13, b14, b15]], h'⟩,
             ⟨"UInt32::from_bytes", [.tuple [b16, b17, b18, b19]], h'⟩,
             ⟨"UInt32::from_bytes", [.tuple [b20, b21, b22, b23]], h'⟩,
             ⟨"UInt32::from_bytes", [.tuple [b24, b25, b26, b27]], h'⟩,
             ⟨"UInt32::from_bytes", [.tuple [b28, b29, b30, b31]], h'⟩,
             ⟨"UInt32::from_bytes", [.tuple [b32, b33, b34, b35]], h'⟩,
             ⟨"UInt32::from_bytes", [.tuple [b36, b37, b38, b39]], h'⟩,
             ⟨"UInt32::from_bytes", [.tuple [b40, b41, b42, b43]], h'⟩,
             ⟨"UInt32::from_bytes", [.tuple [b44, b45, b46, b47]], h'⟩,
             ⟨"UInt32::from_bytes", [.tuple [b48, b49, b50, b51]], h'⟩,
             ⟨"UInt32::from_bytes", [.tuple [b52, b53, b54, b55]], h'⟩,
             ⟨"UInt32::from_bytes", [.tuple [b56, b57, b58, b59]], h'⟩,
             ⟨"UInt32::from_bytes", [.tuple [b60, b61, b62, b63]], h'⟩]
          refine ⟨calls16, .intro hAggrPrep ?_, ?_⟩
          · change ObsExpr MultiStarkSource.Aggregate.W [] [("input", inp)]
              MultiStarkSource.Aggregate.Blake3.take_block.body h' _ h' calls16
            dsimp only [MultiStarkSource.Aggregate.Blake3.take_block]
            repeat
              refine take_block_build_some_step hNode (by simp) htb64 fun _ htb' => ?_
              clear htb64
              have htb64 := htb'; clear htb'
            cases htb64
            rw [← List.append_nil calls16]
            refine ObsExpr.construct (ObsArgs.cons (ObsExpr.array
              (.cons (u32_from_bytes_call_expr (by simp) (by simp) (by simp) (by simp) ev0)
              (.cons (u32_from_bytes_call_expr (by simp) (by simp) (by simp) (by simp) ev1)
              (.cons (u32_from_bytes_call_expr (by simp) (by simp) (by simp) (by simp) ev2)
              (.cons (u32_from_bytes_call_expr (by simp) (by simp) (by simp) (by simp) ev3)
              (.cons (u32_from_bytes_call_expr (by simp) (by simp) (by simp) (by simp) ev4)
              (.cons (u32_from_bytes_call_expr (by simp) (by simp) (by simp) (by simp) ev5)
              (.cons (u32_from_bytes_call_expr (by simp) (by simp) (by simp) (by simp) ev6)
              (.cons (u32_from_bytes_call_expr (by simp) (by simp) (by simp) (by simp) ev7)
              (.cons (u32_from_bytes_call_expr (by simp) (by simp) (by simp) (by simp) ev8)
              (.cons (u32_from_bytes_call_expr (by simp) (by simp) (by simp) (by simp) ev9)
              (.cons (u32_from_bytes_call_expr (by simp) (by simp) (by simp) (by simp) ev10)
              (.cons (u32_from_bytes_call_expr (by simp) (by simp) (by simp) (by simp) ev11)
              (.cons (u32_from_bytes_call_expr (by simp) (by simp) (by simp) (by simp) ev12)
              (.cons (u32_from_bytes_call_expr (by simp) (by simp) (by simp) (by simp) ev13)
              (.cons (u32_from_bytes_call_expr (by simp) (by simp) (by simp) (by simp) ev14)
              (.cons (u32_from_bytes_call_expr (by simp) (by simp) (by simp) (by simp) ev15)
              .nil)))))))))))))))))
              (.cons (.var (by simp)) .nil))
          · intro c hc
            simp only [calls16, List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · rw [hc0]; simp [hm0]
            · rw [hc0]; simp [hm1]
            · rw [hc0]; simp [hm2]
            · rw [hc0]; simp [hm3]
            · rw [hc0, hc1]; simp [hm4]
            · rw [hc0, hc1]; simp [hm5]
            · rw [hc0, hc1]; simp [hm6]
            · rw [hc0, hc1]; simp [hm7]
            · rw [hc0, hc1, hc2]; simp [hm8]
            · rw [hc0, hc1, hc2]; simp [hm9]
            · rw [hc0, hc1, hc2]; simp [hm10]
            · rw [hc0, hc1, hc2]; simp [hm11]
            · rw [hc0, hc1, hc2, hc3]; simp [hm12]
            · rw [hc0, hc1, hc2, hc3]; simp [hm13]
            · rw [hc0, hc1, hc2, hc3]; simp [hm14]
            · rw [hc0, hc1, hc2, hc3]; simp [hm15]

/-! ## Semantic bridge for `Blake3::compress` (`compress_rounds` → 7 unrolled rounds) -/

private theorem isNarrow_compress_inner_j : IsNarrowShared "Blake3::compress_inner_j" :=
  isNarrowShared_of_contains "Blake3::compress_inner_j" (by decide +kernel) (by decide +kernel)

private theorem isNarrow_permute_state : IsNarrowShared "Blake3::permute_state" :=
  isNarrowShared_of_contains "Blake3::permute_state" (by decide +kernel) (by decide +kernel)

private theorem isNarrow_u32_xor : IsNarrowShared "UInt32::xor" :=
  isNarrowShared_of_contains "UInt32::xor" (by decide +kernel) (by decide +kernel)

private theorem nat_pos_le6_ne0 {k : Nat} (h1 : 1 ≤ k) (h6 : k ≤ 6) : (k : F) ≠ (0 : F) := by
  intro h
  have h' : (k : F) = ((0 : Nat) : F) := by simpa using h
  have hp : Refine.p = 18446744069414584321 := rfl
  have hk0 : k = 0 := Refine.natCast_inj (by unfold Refine.Canon; omega)
    (by unfold Refine.Canon; omega) h'
  omega

private theorem narrow_compress_rounds_zero {n : Nat}
    (ihFn : ∀ {name args h r h' cs}, cs.length < n → IsNarrowShared name →
      ObsFn NarrowRec.W name args h r h' cs →
      ∃ cs', ObsFn MultiStarkSource.Aggregate.W name args h r h' cs' ∧ cs' ⊆ cs)
    {s r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ob : ObsFn NarrowRec.W "Blake3::compress_rounds" [s, .field 0] h r h' cs)
    (hlen : cs.length ≤ n) :
    ∃ (s1 : SourceValue F) (c1' : List (Call F)) (vs : List (SourceValue F)) (hvs : vs.length = 16),
      ObsFn MultiStarkSource.Aggregate.W "Blake3::compress_inner_j" [s] h s1 h' c1' ∧
      ⟨"Blake3::compress_inner_j", [s], h⟩ :: c1' ⊆ cs ∧
      r = .tuple vs ∧
      (∀ (i : Nat) (hi : i < 16), projectValue s1 i = .ok (vs[i]'(by omega))) := by
  obtain ⟨-, body⟩ := function_inv_prep NarrowRec.Blake3.compress_rounds.lookup (by decide +kernel) ob
  change ObsExpr NarrowRec.W [] [("state", s), ("rem", .field 0)]
    NarrowRec.Blake3.compress_rounds.body h r h' cs at body
  dsimp only [NarrowRec.Blake3.compress_rounds] at body
  obtain ⟨s1, m1, bs1, c1, c2, d1, mt1, d2, hcs⟩ := body.letValue_inv
  have hbs1 := matchPattern_bind_inv mt1; subst hbs1
  obtain ⟨vs1, _, ca1, cc1, da1, evInner, hc1⟩ := d1.call_inv
  obtain ⟨_, _, _, _, _, rfl, ds, daNil, rfl⟩ := da1.cons_inv
  obtain ⟨ls, rfl, rfl⟩ := ds.var_inv; simp at ls; subst ls
  obtain ⟨rfl, rfl, rfl⟩ := daNil.nil_inv
  rw [instanceName_plain_some] at evInner hc1
  simp only [List.nil_append] at hc1; subst hc1
  obtain ⟨c1', evInnerA, hsub1⟩ :=
    ihFn (by rw [hcs] at hlen; simp at hlen; omega) isNarrow_compress_inner_j evInner
  obtain ⟨_, _, bsM, _, _, _, drem, sel, dbr, hcm⟩ := d2.matchValue_inv
  obtain ⟨lrem, rfl, rfl⟩ := drem.var_inv; simp at lrem; subst lrem
  simp only [List.nil_append] at hcm; subst hcm
  rcases selectArm_cons_inv sel with ⟨hm0, rfl⟩ | ⟨hno0, _⟩
  · have hbs0 := (matchPattern_literal_eq hm0).2; subst hbs0
    obtain ⟨_, daOut0, rfl⟩ := dbr.array_inv
    obtain ⟨v0, _, _, _, _, rfl, e0, daOut1, rfl⟩ := daOut0.cons_inv
    obtain ⟨p0, rfl, rfl⟩ := idx_var_inv e0 (by rfl)
    obtain ⟨v1, _, _, _, _, rfl, e1, daOut2, rfl⟩ := daOut1.cons_inv
    obtain ⟨p1, rfl, rfl⟩ := idx_var_inv e1 (by rfl)
    obtain ⟨v2, _, _, _, _, rfl, e2, daOut3, rfl⟩ := daOut2.cons_inv
    obtain ⟨p2, rfl, rfl⟩ := idx_var_inv e2 (by rfl)
    obtain ⟨v3, _, _, _, _, rfl, e3, daOut4, rfl⟩ := daOut3.cons_inv
    obtain ⟨p3, rfl, rfl⟩ := idx_var_inv e3 (by rfl)
    obtain ⟨v4, _, _, _, _, rfl, e4, daOut5, rfl⟩ := daOut4.cons_inv
    obtain ⟨p4, rfl, rfl⟩ := idx_var_inv e4 (by rfl)
    obtain ⟨v5, _, _, _, _, rfl, e5, daOut6, rfl⟩ := daOut5.cons_inv
    obtain ⟨p5, rfl, rfl⟩ := idx_var_inv e5 (by rfl)
    obtain ⟨v6, _, _, _, _, rfl, e6, daOut7, rfl⟩ := daOut6.cons_inv
    obtain ⟨p6, rfl, rfl⟩ := idx_var_inv e6 (by rfl)
    obtain ⟨v7, _, _, _, _, rfl, e7, daOut8, rfl⟩ := daOut7.cons_inv
    obtain ⟨p7, rfl, rfl⟩ := idx_var_inv e7 (by rfl)
    obtain ⟨v8, _, _, _, _, rfl, e8, daOut9, rfl⟩ := daOut8.cons_inv
    obtain ⟨p8, rfl, rfl⟩ := idx_var_inv e8 (by rfl)
    obtain ⟨v9, _, _, _, _, rfl, e9, daOut10, rfl⟩ := daOut9.cons_inv
    obtain ⟨p9, rfl, rfl⟩ := idx_var_inv e9 (by rfl)
    obtain ⟨v10, _, _, _, _, rfl, e10, daOut11, rfl⟩ := daOut10.cons_inv
    obtain ⟨p10, rfl, rfl⟩ := idx_var_inv e10 (by rfl)
    obtain ⟨v11, _, _, _, _, rfl, e11, daOut12, rfl⟩ := daOut11.cons_inv
    obtain ⟨p11, rfl, rfl⟩ := idx_var_inv e11 (by rfl)
    obtain ⟨v12, _, _, _, _, rfl, e12, daOut13, rfl⟩ := daOut12.cons_inv
    obtain ⟨p12, rfl, rfl⟩ := idx_var_inv e12 (by rfl)
    obtain ⟨v13, _, _, _, _, rfl, e13, daOut14, rfl⟩ := daOut13.cons_inv
    obtain ⟨p13, rfl, rfl⟩ := idx_var_inv e13 (by rfl)
    obtain ⟨v14, _, _, _, _, rfl, e14, daOut15, rfl⟩ := daOut14.cons_inv
    obtain ⟨p14, rfl, rfl⟩ := idx_var_inv e14 (by rfl)
    obtain ⟨v15, _, _, _, _, rfl, e15, daOut16, rfl⟩ := daOut15.cons_inv
    obtain ⟨p15, rfl, rfl⟩ := idx_var_inv e15 (by rfl)
    obtain ⟨rfl, rfl, rfl⟩ := daOut16.nil_inv
    refine ⟨s1, c1', [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15], rfl,
      evInnerA, ?_, rfl, ?_⟩
    · intro c hc
      rw [hcs]; simp only [List.append_nil, List.mem_cons] at hc ⊢
      exact hc.elim .inl (fun h' => .inr (hsub1 h'))
    · intro i hi
      match i with
      | 0 => exact p0 | 1 => exact p1 | 2 => exact p2 | 3 => exact p3
      | 4 => exact p4 | 5 => exact p5 | 6 => exact p6 | 7 => exact p7
      | 8 => exact p8 | 9 => exact p9 | 10 => exact p10 | 11 => exact p11
      | 12 => exact p12 | 13 => exact p13 | 14 => exact p14 | 15 => exact p15
      | _ + 16 => omega
  · have h0 : ∀ m, NarrowRec.W.matchPattern [] m (.literal 0) (.field 0) = .ok (some []) := fun _ => by
      simp [SourceSemantics.World.matchPattern, matchPatternWith, Aiur.Pattern.bindings]
    rw [h0] at hno0; cases hno0

private theorem narrow_compress_rounds_succ {n k : Nat}
    (ihFn : ∀ {name args h r h' cs}, cs.length < n → IsNarrowShared name →
      ObsFn NarrowRec.W name args h r h' cs →
      ∃ cs', ObsFn MultiStarkSource.Aggregate.W name args h r h' cs' ∧ cs' ⊆ cs)
    (hk1 : 1 ≤ k) (hk6 : k ≤ 6)
    {s r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ob : ObsFn NarrowRec.W "Blake3::compress_rounds" [s, .field (k : F)] h r h' cs)
    (hlen : cs.length ≤ n) :
    ∃ s1 p1 m1 m2 c1' c2' c3,
      ObsFn MultiStarkSource.Aggregate.W "Blake3::compress_inner_j" [s] h s1 m1 c1' ∧
      ObsFn MultiStarkSource.Aggregate.W "Blake3::permute_state" [s1] m1 p1 m2 c2' ∧
      ObsFn NarrowRec.W "Blake3::compress_rounds" [p1, .field ((k - 1 : Nat) : F)] m2 r h' c3 ∧
      c3.length < cs.length ∧
      ⟨"Blake3::compress_inner_j", [s], h⟩ :: c1' ⊆ cs ∧
      ⟨"Blake3::permute_state", [s1], m1⟩ :: c2' ⊆ cs ∧
      c3 ⊆ cs := by
  obtain ⟨-, body⟩ := function_inv_prep NarrowRec.Blake3.compress_rounds.lookup (by decide +kernel) ob
  change ObsExpr NarrowRec.W [] [("state", s), ("rem", .field (k : F))]
    NarrowRec.Blake3.compress_rounds.body h r h' cs at body
  dsimp only [NarrowRec.Blake3.compress_rounds] at body
  obtain ⟨s1, m1, bs1, c1, c2, d1, mt1, d2, hcs⟩ := body.letValue_inv
  have hbs1 := matchPattern_bind_inv mt1; subst hbs1
  obtain ⟨vs1, m0, ca1, cc1, da1, evInner, hc1⟩ := d1.call_inv
  obtain ⟨_, _, m0', _, _, rfl, ds, daNil, rfl⟩ := da1.cons_inv
  obtain ⟨ls, hm0', rfl⟩ := ds.var_inv; simp at ls; subst ls; subst m0'
  obtain ⟨rfl, hm0, rfl⟩ := daNil.nil_inv; subst m0
  rw [instanceName_plain_some] at evInner hc1
  simp only [List.nil_append] at hc1; subst hc1
  obtain ⟨c1', evInnerA, hsub1⟩ :=
    ihFn (by rw [hcs] at hlen; simp at hlen; omega) isNarrow_compress_inner_j evInner
  obtain ⟨_, mRem, bsM, _, _, _, drem, sel, dbr, hcm⟩ := d2.matchValue_inv
  obtain ⟨lrem, hmRem, rfl⟩ := drem.var_inv; simp at lrem; subst lrem; subst mRem
  simp only [List.nil_append] at hcm; subst hcm
  rcases selectArm_cons_inv sel with ⟨hm0, -⟩ | ⟨-, sel1⟩
  · exact absurd (Value.field.inj (matchPattern_literal_eq hm0).1) (nat_pos_le6_ne0 hk1 hk6)
  · rcases selectArm_cons_inv sel1 with ⟨hmW, rfl⟩ | ⟨-, sel2⟩
    · have hbsW := matchPattern_wildcard_inv hmW; subst hbsW
      obtain ⟨_, mRecArgs, caRec, c3, dRecArgs, evRec, hcRec⟩ := dbr.call_inv
      obtain ⟨p1, _, mP, _, _, rfl, dPerm, daRec1, rfl⟩ := dRecArgs.cons_inv
      obtain ⟨_, mP0, caP, ccP, daP, evPerm, hcP⟩ := dPerm.call_inv
      obtain ⟨_, _, mP0', _, _, rfl, ds1, daPNil, rfl⟩ := daP.cons_inv
      obtain ⟨ls1, hmP0', rfl⟩ := ds1.var_inv; simp at ls1; subst ls1; subst mP0'
      obtain ⟨rfl, hmP0, rfl⟩ := daPNil.nil_inv; subst mP0
      rw [instanceName_plain_some] at evPerm hcP
      simp only [List.nil_append] at hcP; subst hcP
      obtain ⟨_, _, mSub, _, _, rfl, dSub, daRecNil, rfl⟩ := daRec1.cons_inv
      obtain ⟨_, _, mRemL, _, _, dRemL, dOneR, hOp, rfl⟩ := dSub.binary_inv
      obtain ⟨lRemL, hmRL, rfl⟩ := dRemL.var_inv; simp at lRemL; subst lRemL; subst mRemL
      obtain ⟨rfl, hm1R, rfl⟩ := dOneR.literal_inv; subst mSub
      simp only [evalBinOp, Except.ok.injEq] at hOp; subst hOp
      obtain ⟨rfl, hmRecNil, rfl⟩ := daRecNil.nil_inv; subst mRecArgs
      rw [instanceName_plain_some] at evRec hcRec
      have hSubCast : ((k : F) - 1) = ((k - 1 : Nat) : F) := by
        cases k with
        | zero => omega
        | succ k' => simp
      rw [hSubCast] at evRec
      obtain ⟨c2', evPermA, hsub2⟩ :=
        ihFn (by rw [hcs, hcRec] at hlen; simp at hlen; omega) isNarrow_permute_state evPerm
      refine ⟨s1, p1, m1, mP, c1', c2', c3, evInnerA, evPermA, evRec,
        by rw [hcs, hcRec]; simp; omega, ?_, ?_, ?_⟩
      · intro c hc
        rw [hcs]
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact List.mem_append_left _ List.mem_cons_self
        · exact List.mem_append_left _ (List.mem_cons_of_mem _ (hsub1 hc'))
      · intro c hc
        rw [hcs, hcRec]
        apply List.mem_append_right
        apply List.mem_append_left
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact List.mem_append_left _ List.mem_cons_self
        · exact List.mem_append_left _ (List.mem_cons_of_mem _ (hsub2 hc'))
      · intro c hc
        rw [hcs, hcRec]
        exact List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _ hc))
    · exact (selectArm_nil_inv sel2).elim

private theorem compress_round_let_aggr {locals : Environment F Nat}
    {srcName dstName : String} {sVal s1 p1 r : SourceValue F}
    {h m1 m2 h' : Heap F} {c1 c2 cRest : List (Call F)} {rest : Generic.Expr F}
    (hSrc : locals.find? (·.1 == srcName) = some (srcName, sVal))
    (evInner : ObsFn MultiStarkSource.Aggregate.W "Blake3::compress_inner_j" [sVal] h s1 m1 c1)
    (evPerm : ObsFn MultiStarkSource.Aggregate.W "Blake3::permute_state" [s1] m1 p1 m2 c2)
    (dRest : ObsExpr MultiStarkSource.Aggregate.W [] ((dstName, p1) :: locals) rest m2 r h' cRest) :
    ObsExpr MultiStarkSource.Aggregate.W [] locals
      (.letValue (.bind dstName)
        (.call "Blake3::permute_state" (some []) [.call "Blake3::compress_inner_j" (some []) [.var srcName]])
        rest)
      h r h' ((⟨"Blake3::compress_inner_j", [sVal], h⟩ :: c1) ++
        (⟨"Blake3::permute_state", [s1], m1⟩ :: c2) ++ cRest) := by
  have dInner : ObsExpr MultiStarkSource.Aggregate.W [] locals
      (.call "Blake3::compress_inner_j" (some []) [.var srcName]) h s1 m1
      (⟨"Blake3::compress_inner_j", [sVal], h⟩ :: c1) := by
    have hc := ObsExpr.call (types := []) (name := "Blake3::compress_inner_j") (typeArgs := some [])
      (.cons (.var hSrc) .nil) (by rw [instanceName_plain_some]; exact evInner)
    rw [instanceName_plain_some] at hc
    simpa using hc
  have dPerm : ObsExpr MultiStarkSource.Aggregate.W [] locals
      (.call "Blake3::permute_state" (some []) [.call "Blake3::compress_inner_j" (some []) [.var srcName]])
      h p1 m2 ((⟨"Blake3::compress_inner_j", [sVal], h⟩ :: c1) ++ ⟨"Blake3::permute_state", [s1], m1⟩ :: c2) := by
    have hc := ObsExpr.call (types := []) (name := "Blake3::permute_state") (typeArgs := some [])
      (.cons dInner .nil) (by rw [instanceName_plain_some]; exact evPerm)
    rw [instanceName_plain_some] at hc
    simpa [List.append_nil] using hc
  have hmt : MultiStarkSource.Aggregate.W.matchPattern [] m2 (.bind dstName) p1 =
      .ok (some [(dstName, p1)]) := by
    simp [SourceSemantics.World.matchPattern, matchPatternWith]
  exact .letValue dPerm hmt dRest

private theorem compress_xor_let_step {n : Nat}
    (ihFn : ∀ {name args h r h' cs}, cs.length < n → IsNarrowShared name →
      ObsFn NarrowRec.W name args h r h' cs →
      ∃ cs', ObsFn MultiStarkSource.Aggregate.W name args h r h' cs' ∧ cs' ⊆ cs)
    {localsN localsA : Environment F Nat}
    {outName : String} {i j : Nat} {s7N s7A r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} {rest : Generic.Expr F}
    (hlen : cs.length ≤ n)
    (hLN : localsN.find? (·.1 == "s7") = some ("s7", s7N))
    (hLA : localsA.find? (·.1 == "s7") = some ("s7", s7A))
    (hProjI : ∀ v, projectValue s7N i = .ok v → projectValue s7A i = .ok v)
    (hProjJ : ∀ v, projectValue s7N j = .ok v → projectValue s7A j = .ok v)
    (ev : ObsExpr NarrowRec.W [] localsN
      (.letValue (.bind outName) (.call "UInt32::xor" (some []) [.index (.var "s7") i, .index (.var "s7") j]) rest)
      h r h' cs)
    (hRest : ∀ (v : SourceValue F) (m : Heap F) (cRest : List (Call F)),
      cRest.length ≤ n → cRest ⊆ cs →
      ObsExpr NarrowRec.W [] ((outName, v) :: localsN) rest m r h' cRest →
      ∃ cRest', ObsExpr MultiStarkSource.Aggregate.W [] ((outName, v) :: localsA) rest m r h' cRest' ∧
        cRest' ⊆ cRest) :
    ∃ cs', ObsExpr MultiStarkSource.Aggregate.W [] localsA
      (.letValue (.bind outName) (.call "UInt32::xor" (some []) [.index (.var "s7") i, .index (.var "s7") j]) rest)
      h r h' cs' ∧ cs' ⊆ cs := by
  obtain ⟨v, m, bs, c1, c2, dx, mt, dRest, hcs⟩ := ev.letValue_inv
  have hbs := matchPattern_bind_inv mt; subst hbs
  obtain ⟨_, mA, _, cX, daX, evXor, hcX⟩ := dx.call_inv
  obtain ⟨vi, _, mI, _, _, rfl, di, daX1, rfl⟩ := daX.cons_inv
  obtain ⟨pi, hmI, rfl⟩ := idx_var_inv di hLN; subst mI
  obtain ⟨vj, _, mJ, _, _, rfl, dj, daX2, rfl⟩ := daX1.cons_inv
  obtain ⟨pj, hmJ, rfl⟩ := idx_var_inv dj hLN; subst mJ
  obtain ⟨rfl, hmA, rfl⟩ := daX2.nil_inv; subst mA
  rw [instanceName_plain_some] at evXor hcX
  simp only [List.nil_append] at hcX; subst hcX
  obtain ⟨cX', evXorA, hsubX⟩ :=
    ihFn (by rw [hcs] at hlen; simp at hlen; omega) isNarrow_u32_xor evXor
  obtain ⟨c2', dRestA, hsub2⟩ := hRest v m c2
    (by rw [hcs] at hlen; simp at hlen; omega)
    (fun c hc => by rw [hcs]; exact List.mem_append_right _ hc) dRest
  have dXorA : ObsExpr MultiStarkSource.Aggregate.W [] localsA
      (.call "UInt32::xor" (some []) [.index (.var "s7") i, .index (.var "s7") j])
      h v m (⟨"UInt32::xor", [vi, vj], h⟩ :: cX') := by
    have hc := ObsExpr.call (types := []) (name := "UInt32::xor") (typeArgs := some [])
      (.cons (.index (.var hLA) (hProjI vi pi))
        (.cons (.index (.var hLA) (hProjJ vj pj)) .nil))
      (by rw [instanceName_plain_some]; exact evXorA)
    rw [instanceName_plain_some] at hc
    simpa using hc
  have hmtA : MultiStarkSource.Aggregate.W.matchPattern [] m (.bind outName) v =
      .ok (some [(outName, v)]) := by
    simp [SourceSemantics.World.matchPattern, matchPatternWith]
  refine ⟨(⟨"UInt32::xor", [vi, vj], h⟩ :: cX') ++ c2', .letValue dXorA hmtA dRestA, ?_⟩
  intro c hc
  rw [hcs]; simp only [List.mem_append, List.mem_cons] at hc ⊢
  rcases hc with (rfl | hx) | h2
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inr (hsubX hx))
  · exact Or.inr (hsub2 h2)

private theorem transfer_let_step_n {n : Nat}
    (ihFn : ∀ {name args h r h' cs}, cs.length < n → IsNarrowShared name →
      ObsFn NarrowRec.W name args h r h' cs →
      ∃ cs', ObsFn MultiStarkSource.Aggregate.W name args h r h' cs' ∧ cs' ⊆ cs)
    {p : Generic.Pattern F} {e b : Generic.Expr F}
    {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (hlen : cs.length ≤ n)
    (hRec : SubClosed MultiStarkSource.Recursion.W MultiStarkSource.Aggregate.W IsRecCallee []
      (.letValue p e b))
    (hp : narrowPatOk narrowGlobalTrie p = true)
    (he : narrowFastExprOk narrowGlobalTrie narrowExcludedTrie e = true)
    (ev : ObsExpr NarrowRec.W [] locals (.letValue p e b) h r h' cs)
    (hBody : ∀ {v m bs c1 c2},
      ObsExpr NarrowRec.W [] locals e h v m c1 →
      NarrowRec.W.matchPattern [] m p v = .ok (some bs) →
      ObsExpr NarrowRec.W [] (bs ++ locals) b m r h' c2 →
      cs = c1 ++ c2 → c2.length ≤ n →
      SubClosed MultiStarkSource.Recursion.W MultiStarkSource.Aggregate.W IsRecCallee [] b →
      ∃ c2', ObsExpr MultiStarkSource.Aggregate.W [] (bs ++ locals) b m r h' c2' ∧ c2' ⊆ c2) :
    ∃ cs', ObsExpr MultiStarkSource.Aggregate.W [] locals (.letValue p e b) h r h' cs' ∧ cs' ⊆ cs := by
  cases hRec with
  | letValue pat hRecE hRecB =>
    obtain ⟨v, m, bs, c1, c2, evE, hmt, evB, hcs⟩ := ev.letValue_inv
    subst hcs
    simp only [List.length_append] at hlen
    obtain ⟨c1', evE', hsub1⟩ := obsExpr_transfer_step ihFn (by omega) evE
      (subClosed_narrow_of_rec_fast hRecE he)
    have hmt' := (patAgree_narrow_of_rec_fast pat hp m v).symm.trans hmt
    obtain ⟨c2', evB', hsub2⟩ := hBody evE hmt evB rfl (by omega) hRecB
    exact ⟨c1' ++ c2', .letValue evE' hmt' evB', subset_append_both hsub1 hsub2⟩

private theorem transfer_let_step_n_aggr {n : Nat}
    (ihFn : ∀ {name args h r h' cs}, cs.length < n → IsNarrowShared name →
      ObsFn NarrowRec.W name args h r h' cs →
      ∃ cs', ObsFn MultiStarkSource.Aggregate.W name args h r h' cs' ∧ cs' ⊆ cs)
    {p : Generic.Pattern F} {e bN bA : Generic.Expr F}
    {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (hlen : cs.length ≤ n)
    (hRec : SubClosed MultiStarkSource.Recursion.W MultiStarkSource.Aggregate.W IsRecCallee []
      (.letValue p e bA))
    (hp : narrowPatOk narrowGlobalTrie p = true)
    (he : narrowFastExprOk narrowGlobalTrie narrowExcludedTrie e = true)
    (ev : ObsExpr NarrowRec.W [] locals (.letValue p e bN) h r h' cs)
    (hBody : ∀ {v m bs c1 c2},
      ObsExpr NarrowRec.W [] locals e h v m c1 →
      NarrowRec.W.matchPattern [] m p v = .ok (some bs) →
      ObsExpr NarrowRec.W [] (bs ++ locals) bN m r h' c2 →
      cs = c1 ++ c2 → c2.length ≤ n →
      SubClosed MultiStarkSource.Recursion.W MultiStarkSource.Aggregate.W IsRecCallee [] bA →
      ∃ c2', ObsExpr MultiStarkSource.Aggregate.W [] (bs ++ locals) bA m r h' c2' ∧ c2' ⊆ c2) :
    ∃ cs', ObsExpr MultiStarkSource.Aggregate.W [] locals (.letValue p e bA) h r h' cs' ∧ cs' ⊆ cs := by
  cases hRec with
  | letValue pat hRecE hRecB =>
    obtain ⟨v, m, bs, c1, c2, evE, hmt, evB, hcs⟩ := ev.letValue_inv
    subst hcs
    simp only [List.length_append] at hlen
    obtain ⟨c1', evE', hsub1⟩ := obsExpr_transfer_step ihFn (by omega) evE
      (subClosed_narrow_of_rec_fast hRecE he)
    have hmt' := (patAgree_narrow_of_rec_fast pat hp m v).symm.trans hmt
    obtain ⟨c2', evB', hsub2⟩ := hBody evE hmt evB rfl (by omega) hRecB
    exact ⟨c1' ++ c2', .letValue evE' hmt' evB', subset_append_both hsub1 hsub2⟩

set_option maxHeartbeats 2400000 in
private theorem narrow_compress_step {n : Nat}
    (ihFn : ∀ {name args h r h' cs}, cs.length < n → IsNarrowShared name →
      ObsFn NarrowRec.W name args h r h' cs →
      ∃ cs', ObsFn MultiStarkSource.Aggregate.W name args h r h' cs' ∧ cs' ⊆ cs)
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (hlen : cs.length ≤ n)
    (ob : ObsFn NarrowRec.W "Blake3::compress" args h r h' cs) :
    ∃ cs', ObsFn MultiStarkSource.Aggregate.W "Blake3::compress" args h r h' cs' ∧ cs' ⊆ cs := by
  obtain ⟨hprep, body⟩ := function_inv_prep NarrowRec.Blake3.compress.lookup (by decide +kernel) ob
  have hRecPrep := prepare_narrow_to_rec_sameParams NarrowRec.Blake3.compress.lookup
    NarrowRec.rec_Blake3_compress_lookup rfl hprep
  have hIsRec := isRec_b3 "Blake3::compress" (by decide +kernel) (by decide +kernel)
  have hAggrPrep := rec_to_aggr_subWorld.prepare _ hIsRec _ _ hRecPrep
  have hRecClosed := rec_to_aggr_subWorld.closed _ hIsRec _ _ _ _ hRecPrep
  suffices ∃ cs', ObsExpr MultiStarkSource.Aggregate.W [] _
      MultiStarkSource.Aggregate.Blake3.compress.body h r h' cs' ∧ cs' ⊆ cs by
    obtain ⟨cs', dA, hsub⟩ := this
    exact ⟨cs', .intro hAggrPrep dA, hsub⟩
  dsimp only [NarrowRec.Blake3.compress] at body
  dsimp only [MultiStarkSource.Aggregate.Blake3.compress] at hRecClosed ⊢
  simp only [List.map, List.zip] at body ⊢
  -- Transfer the 10 identical prefix let-bindings: IV, IV0..IV3, counter_low, counter_high, block_len_u32, flags_u32, s0
  refine transfer_let_step_n_aggr ihFn hlen hRecClosed (by decide +kernel) (by decide +kernel) body fun _ mt1 d1 _ hlen1 hRC1 => ?_
  have hbs := matchPattern_bind_inv mt1; subst hbs
  refine transfer_let_step_n_aggr ihFn hlen1 hRC1 (by decide +kernel) (by decide +kernel) d1 fun _ mt2 d2 _ hlen2 hRC2 => ?_
  have hbs := matchPattern_bind_inv mt2; subst hbs
  refine transfer_let_step_n_aggr ihFn hlen2 hRC2 (by decide +kernel) (by decide +kernel) d2 fun _ mt3 d3 _ hlen3 hRC3 => ?_
  have hbs := matchPattern_bind_inv mt3; subst hbs
  refine transfer_let_step_n_aggr ihFn hlen3 hRC3 (by decide +kernel) (by decide +kernel) d3 fun _ mt4 d4 _ hlen4 hRC4 => ?_
  have hbs := matchPattern_bind_inv mt4; subst hbs
  refine transfer_let_step_n_aggr ihFn hlen4 hRC4 (by decide +kernel) (by decide +kernel) d4 fun _ mt5 d5 _ hlen5 hRC5 => ?_
  have hbs := matchPattern_bind_inv mt5; subst hbs
  refine transfer_let_step_n_aggr ihFn hlen5 hRC5 (by decide +kernel) (by decide +kernel) d5 fun _ mt6 d6 _ hlen6 hRC6 => ?_
  have hbs := matchPattern_bind_inv mt6; subst hbs
  refine transfer_let_step_n_aggr ihFn hlen6 hRC6 (by decide +kernel) (by decide +kernel) d6 fun _ mt7 d7 _ hlen7 hRC7 => ?_
  have hbs := matchPattern_bind_inv mt7; subst hbs
  refine transfer_let_step_n_aggr ihFn hlen7 hRC7 (by decide +kernel) (by decide +kernel) d7 fun _ mt8 d8 _ hlen8 hRC8 => ?_
  have hbs := matchPattern_bind_inv mt8; subst hbs
  refine transfer_let_step_n_aggr ihFn hlen8 hRC8 (by decide +kernel) (by decide +kernel) d8 fun _ mt9 d9 _ hlen9 hRC9 => ?_
  have hbs := matchPattern_bind_inv mt9; subst hbs
  refine transfer_let_step_n_aggr ihFn hlen9 hRC9 (by decide +kernel) (by decide +kernel) d9 fun _ mt10 d10 _ hlen10 _ => ?_
  have hbs := matchPattern_bind_inv mt10; subst hbs
  -- Invert `let s7 = compress_rounds(s0, 6);`
  obtain ⟨s7N, m7, bs7, cR, cTail, dRounds, mtR, dTail, hcR⟩ := d10.letValue_inv
  have hbs7 := matchPattern_bind_inv mtR; subst hbs7
  obtain ⟨_, _, _, cRBody, daR, evR6, hcaR⟩ := dRounds.call_inv
  obtain ⟨_, _, _, _, _, rfl, ds0, daR1, rfl⟩ := daR.cons_inv
  obtain ⟨ls0, rfl, rfl⟩ := ds0.var_inv; simp at ls0; subst ls0
  obtain ⟨_, _, _, _, _, rfl, d6, daRNil, rfl⟩ := daR1.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := d6.literal_inv
  obtain ⟨rfl, rfl, rfl⟩ := daRNil.nil_inv
  rw [instanceName_plain_some] at evR6 hcaR
  simp only [List.nil_append] at hcaR; subst hcaR
  -- Unroll the 7 rounds: k = 6, 5, 4, 3, 2, 1, 0
  have hlenR6 : cRBody.length ≤ n := by rw [hcR] at hlen10; simp at hlen10; omega
  obtain ⟨s1, p1, m1a, m1, c1a, c1b, cR5, evI1, evP1, evR5, hlt5, hsubI1, hsubP1, hsubR5⟩ :=
    narrow_compress_rounds_succ ihFn (k := 6) (by decide) (by decide) (by simpa using evR6) hlenR6
  obtain ⟨s2, p2, m2a, m2, c2a, c2b, cR4, evI2, evP2, evR4, hlt4, hsubI2, hsubP2, hsubR4⟩ :=
    narrow_compress_rounds_succ ihFn (k := 5) (by decide) (by decide) evR5 (by omega)
  obtain ⟨s3, p3, m3a, m3, c3a, c3b, cR3, evI3, evP3, evR3, hlt3, hsubI3, hsubP3, hsubR3⟩ :=
    narrow_compress_rounds_succ ihFn (k := 4) (by decide) (by decide) evR4 (by omega)
  obtain ⟨s4, p4, m4a, m4, c4a, c4b, cR2, evI4, evP4, evR2, hlt2, hsubI4, hsubP4, hsubR2⟩ :=
    narrow_compress_rounds_succ ihFn (k := 3) (by decide) (by decide) evR3 (by omega)
  obtain ⟨s5, p5, m5a, m5, c5a, c5b, cR1, evI5, evP5, evR1, hlt1, hsubI5, hsubP5, hsubR1⟩ :=
    narrow_compress_rounds_succ ihFn (k := 2) (by decide) (by decide) evR2 (by omega)
  obtain ⟨s6, p6, m6a, m6, c6a, c6b, cR0, evI6, evP6, evR0, hlt0, hsubI6, hsubP6, hsubR0⟩ :=
    narrow_compress_rounds_succ ihFn (k := 1) (by decide) (by decide) evR1 (by omega)
  obtain ⟨s7A, c7a, vs7, hlenVs7, evI7, hsubI7, rfl, hProj7⟩ :=
    narrow_compress_rounds_zero ihFn (by simpa using evR0) (by omega)
  have hProjAgree : ∀ (i : Nat), i < 16 → ∀ v,
      projectValue (.tuple vs7) i = .ok v → projectValue s7A i = .ok v := by
    intro i hi v hp
    simp only [projectValue] at hp
    have hgi : vs7[i]? = some (vs7[i]'(by omega)) := List.getElem?_eq_getElem (by omega)
    rw [hgi] at hp
    simp only [pure, Except.pure, Except.ok.injEq] at hp
    subst hp
    exact hProj7 i hi
  -- Transfer the 8 final XOR let-bindings + output array
  have hTailLen : cTail.length ≤ n := by rw [hcR] at hlen10; simp at hlen10; omega
  have hTail : ∀ (localsA : Environment F Nat),
      localsA.find? (·.1 == "s7") = some ("s7", s7A) →
      ∃ cTail', ObsExpr MultiStarkSource.Aggregate.W [] localsA
        (.letValue (.bind "output0") (.call "UInt32::xor" (some []) [.index (.var "s7") 0, .index (.var "s7") 8])
        (.letValue (.bind "output1") (.call "UInt32::xor" (some []) [.index (.var "s7") 1, .index (.var "s7") 9])
        (.letValue (.bind "output2") (.call "UInt32::xor" (some []) [.index (.var "s7") 2, .index (.var "s7") 10])
        (.letValue (.bind "output3") (.call "UInt32::xor" (some []) [.index (.var "s7") 3, .index (.var "s7") 11])
        (.letValue (.bind "output4") (.call "UInt32::xor" (some []) [.index (.var "s7") 4, .index (.var "s7") 12])
        (.letValue (.bind "output5") (.call "UInt32::xor" (some []) [.index (.var "s7") 5, .index (.var "s7") 13])
        (.letValue (.bind "output6") (.call "UInt32::xor" (some []) [.index (.var "s7") 6, .index (.var "s7") 14])
        (.letValue (.bind "output7") (.call "UInt32::xor" (some []) [.index (.var "s7") 7, .index (.var "s7") 15])
        (.array [.var "output0", .var "output1", .var "output2", .var "output3",
                 .var "output4", .var "output5", .var "output6", .var "output7"])))))))))
        m7 r h' cTail' ∧ cTail' ⊆ cTail := by
    intro localsA hLA
    refine compress_xor_let_step ihFn hTailLen (by rfl) hLA (hProjAgree 0 (by decide)) (hProjAgree 8 (by decide)) dTail fun _ _ _ hl1 _ dT1 => ?_
    refine compress_xor_let_step ihFn hl1 (by rfl) (by simp [hLA]) (hProjAgree 1 (by decide)) (hProjAgree 9 (by decide)) dT1 fun _ _ _ hl2 _ dT2 => ?_
    refine compress_xor_let_step ihFn hl2 (by rfl) (by simp [hLA]) (hProjAgree 2 (by decide)) (hProjAgree 10 (by decide)) dT2 fun _ _ _ hl3 _ dT3 => ?_
    refine compress_xor_let_step ihFn hl3 (by rfl) (by simp [hLA]) (hProjAgree 3 (by decide)) (hProjAgree 11 (by decide)) dT3 fun _ _ _ hl4 _ dT4 => ?_
    refine compress_xor_let_step ihFn hl4 (by rfl) (by simp [hLA]) (hProjAgree 4 (by decide)) (hProjAgree 12 (by decide)) dT4 fun _ _ _ hl5 _ dT5 => ?_
    refine compress_xor_let_step ihFn hl5 (by rfl) (by simp [hLA]) (hProjAgree 5 (by decide)) (hProjAgree 13 (by decide)) dT5 fun _ _ _ hl6 _ dT6 => ?_
    refine compress_xor_let_step ihFn hl6 (by rfl) (by simp [hLA]) (hProjAgree 6 (by decide)) (hProjAgree 14 (by decide)) dT6 fun _ _ _ hl7 _ dT7 => ?_
    refine compress_xor_let_step ihFn hl7 (by rfl) (by simp [hLA]) (hProjAgree 7 (by decide)) (hProjAgree 15 (by decide)) dT7 fun _ _ _ _ _ dT8 => ?_
    obtain ⟨_, daF0, rfl⟩ := dT8.array_inv
    obtain ⟨_, _, _, _, _, rfl, f0, daF1, rfl⟩ := daF0.cons_inv; obtain ⟨lf0, rfl, rfl⟩ := f0.var_inv; simp at lf0; subst lf0
    obtain ⟨_, _, _, _, _, rfl, f1, daF2, rfl⟩ := daF1.cons_inv; obtain ⟨lf1, rfl, rfl⟩ := f1.var_inv; simp at lf1; subst lf1
    obtain ⟨_, _, _, _, _, rfl, f2, daF3, rfl⟩ := daF2.cons_inv; obtain ⟨lf2, rfl, rfl⟩ := f2.var_inv; simp at lf2; subst lf2
    obtain ⟨_, _, _, _, _, rfl, f3, daF4, rfl⟩ := daF3.cons_inv; obtain ⟨lf3, rfl, rfl⟩ := f3.var_inv; simp at lf3; subst lf3
    obtain ⟨_, _, _, _, _, rfl, f4, daF5, rfl⟩ := daF4.cons_inv; obtain ⟨lf4, rfl, rfl⟩ := f4.var_inv; simp at lf4; subst lf4
    obtain ⟨_, _, _, _, _, rfl, f5, daF6, rfl⟩ := daF5.cons_inv; obtain ⟨lf5, rfl, rfl⟩ := f5.var_inv; simp at lf5; subst lf5
    obtain ⟨_, _, _, _, _, rfl, f6, daF7, rfl⟩ := daF6.cons_inv; obtain ⟨lf6, rfl, rfl⟩ := f6.var_inv; simp at lf6; subst lf6
    obtain ⟨_, _, _, _, _, rfl, f7, daF8, rfl⟩ := daF7.cons_inv; obtain ⟨lf7, rfl, rfl⟩ := f7.var_inv; simp at lf7; subst lf7
    obtain ⟨rfl, rfl, rfl⟩ := daF8.nil_inv
    exact ⟨[], .array (.cons (.var (by rfl)) (.cons (.var (by rfl)) (.cons (.var (by rfl))
      (.cons (.var (by rfl)) (.cons (.var (by rfl)) (.cons (.var (by rfl))
      (.cons (.var (by rfl)) (.cons (.var (by rfl)) .nil)))))))), List.Subset.refl _⟩
  suffices hGoal : ∀ (locals0 : Environment F Nat),
      locals0.find? (·.1 == "s0") = some ("s0", _) →
      ∃ cs', ObsExpr MultiStarkSource.Aggregate.W [] locals0
        (.letValue (.bind "s1") (.call "Blake3::permute_state" (some []) [.call "Blake3::compress_inner_j" (some []) [.var "s0"]])
        (.letValue (.bind "s2") (.call "Blake3::permute_state" (some []) [.call "Blake3::compress_inner_j" (some []) [.var "s1"]])
        (.letValue (.bind "s3") (.call "Blake3::permute_state" (some []) [.call "Blake3::compress_inner_j" (some []) [.var "s2"]])
        (.letValue (.bind "s4") (.call "Blake3::permute_state" (some []) [.call "Blake3::compress_inner_j" (some []) [.var "s3"]])
        (.letValue (.bind "s5") (.call "Blake3::permute_state" (some []) [.call "Blake3::compress_inner_j" (some []) [.var "s4"]])
        (.letValue (.bind "s6") (.call "Blake3::permute_state" (some []) [.call "Blake3::compress_inner_j" (some []) [.var "s5"]])
        (.letValue (.bind "s7") (.call "Blake3::compress_inner_j" (some []) [.var "s6"])
        (.letValue (.bind "output0") (.call "UInt32::xor" (some []) [.index (.var "s7") 0, .index (.var "s7") 8])
        (.letValue (.bind "output1") (.call "UInt32::xor" (some []) [.index (.var "s7") 1, .index (.var "s7") 9])
        (.letValue (.bind "output2") (.call "UInt32::xor" (some []) [.index (.var "s7") 2, .index (.var "s7") 10])
        (.letValue (.bind "output3") (.call "UInt32::xor" (some []) [.index (.var "s7") 3, .index (.var "s7") 11])
        (.letValue (.bind "output4") (.call "UInt32::xor" (some []) [.index (.var "s7") 4, .index (.var "s7") 12])
        (.letValue (.bind "output5") (.call "UInt32::xor" (some []) [.index (.var "s7") 5, .index (.var "s7") 13])
        (.letValue (.bind "output6") (.call "UInt32::xor" (some []) [.index (.var "s7") 6, .index (.var "s7") 14])
        (.letValue (.bind "output7") (.call "UInt32::xor" (some []) [.index (.var "s7") 7, .index (.var "s7") 15])
        (.array [.var "output0", .var "output1", .var "output2", .var "output3",
                 .var "output4", .var "output5", .var "output6", .var "output7"]))))))))))))))))
        _ r h' cs' ∧ cs' ⊆ _ by
    exact hGoal _ (by rfl)
  intro locals0 hs0
  obtain ⟨cTail', dTailA, hsubTail⟩ := hTail
    (("s7", s7A) :: ("s6", p6) :: ("s5", p5) :: ("s4", p4) :: ("s3", p3) :: ("s2", p2) :: ("s1", p1) :: locals0)
    (by simp)
  have dCall7 : ObsExpr MultiStarkSource.Aggregate.W []
      (("s6", p6) :: ("s5", p5) :: ("s4", p4) :: ("s3", p3) :: ("s2", p2) :: ("s1", p1) :: locals0)
      (.call "Blake3::compress_inner_j" (some []) [.var "s6"])
      m6 s7A m7 (⟨"Blake3::compress_inner_j", [p6], m6⟩ :: c7a) := by
    have hc := ObsExpr.call (types := []) (name := "Blake3::compress_inner_j") (typeArgs := some [])
      (locals := ("s6", p6) :: ("s5", p5) :: ("s4", p4) :: ("s3", p3) :: ("s2", p2) :: ("s1", p1) :: locals0)
      (.cons (ObsExpr.var (name := "s6") (by rfl)) .nil)
      (by rw [instanceName_plain_some]; exact evI7)
    rw [instanceName_plain_some] at hc
    simpa using hc
  have hmt7 : MultiStarkSource.Aggregate.W.matchPattern [] m7 (.bind "s7") s7A =
      .ok (some [("s7", s7A)]) := by
    simp [SourceSemantics.World.matchPattern, matchPatternWith]
  have dS7A := ObsExpr.letValue dCall7 hmt7 dTailA
  have dAll :=
    compress_round_let_aggr (srcName := "s0") (dstName := "s1") hs0 evI1 evP1
      (compress_round_let_aggr (srcName := "s1") (dstName := "s2") (by rfl) evI2 evP2
        (compress_round_let_aggr (srcName := "s2") (dstName := "s3") (by rfl) evI3 evP3
          (compress_round_let_aggr (srcName := "s3") (dstName := "s4") (by rfl) evI4 evP4
            (compress_round_let_aggr (srcName := "s4") (dstName := "s5") (by rfl) evI5 evP5
              (compress_round_let_aggr (srcName := "s5") (dstName := "s6") (by rfl) evI6 evP6 dS7A)))))
  refine ⟨_, dAll, ?_⟩
  have hInR : ∀ {head : Call F} {l : List (Call F)}, l ⊆ cRBody → l ⊆ (head :: cRBody) ++ cTail :=
    fun hl c hc => List.mem_append_left _ (List.mem_cons_of_mem _ (hl hc))
  intro c hc
  rw [hcR]
  simp only [List.mem_append, or_assoc] at hc
  rcases hc with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14
  · exact hInR hsubI1 h1
  · exact hInR hsubP1 h2
  · exact hInR (fun _ hx => hsubR5 (hsubI2 hx)) h3
  · exact hInR (fun _ hx => hsubR5 (hsubP2 hx)) h4
  · exact hInR (fun _ hx => hsubR5 (hsubR4 (hsubI3 hx))) h5
  · exact hInR (fun _ hx => hsubR5 (hsubR4 (hsubP3 hx))) h6
  · exact hInR (fun _ hx => hsubR5 (hsubR4 (hsubR3 (hsubI4 hx)))) h7
  · exact hInR (fun _ hx => hsubR5 (hsubR4 (hsubR3 (hsubP4 hx)))) h8
  · exact hInR (fun _ hx => hsubR5 (hsubR4 (hsubR3 (hsubR2 (hsubI5 hx))))) h9
  · exact hInR (fun _ hx => hsubR5 (hsubR4 (hsubR3 (hsubR2 (hsubP5 hx))))) h10
  · exact hInR (fun _ hx => hsubR5 (hsubR4 (hsubR3 (hsubR2 (hsubR1 (hsubI6 hx)))))) h11
  · exact hInR (fun _ hx => hsubR5 (hsubR4 (hsubR3 (hsubR2 (hsubR1 (hsubP6 hx)))))) h12
  · exact hInR (fun _ hx => hsubR5 (hsubR4 (hsubR3 (hsubR2 (hsubR1 (hsubR0 (hsubI7 hx))))))) h13
  · exact List.mem_append_right _ (hsubTail h14)

/-! ## Master transfer `NarrowRec.W → MultiStarkSource.Aggregate.W` (with `cs' ⊆ cs`) -/

private theorem findFunction?_of_sourceFunction?_plain {p : Generic.Program F}
    {target : String} {sf : SourceFunction F}
    (htarg : (Instance.ofSymbol target).toOption = some ⟨target, []⟩)
    (hSF : p.sourceFunction? target = some sf) :
    ∃ f, p.findFunction? target = some f ∧ f.typeParams = [] := by
  simp only [Generic.Program.sourceFunction?, htarg, bind, Option.bind] at hSF
  cases hf : p.findFunction? target with
  | none => simp [hf] at hSF
  | some f =>
    simp only [hf] at hSF
    cases ha : (arguments f.typeParams []).toOption with
    | none => simp [ha] at hSF
    | some _ =>
      have hlen : f.typeParams.length = 0 := by
        cases htp : f.typeParams with
        | nil => rfl
        | cons _ _ =>
          simp [htp, arguments, throw, throwThe, MonadExceptOf.throw, Except.toOption] at ha
      exact ⟨f, rfl, List.eq_nil_of_length_eq_zero hlen⟩

private theorem arguments_nil_eq_ok {ts : List Generic.Ty} {types : Types}
    (h : (arguments [] ts).toOption = some types) : ts = [] := by
  cases ts with
  | nil => rfl
  | cons _ _ =>
    simp [arguments, throw, throwThe, MonadExceptOf.throw, Except.toOption] at h

private theorem override_obs_to {name target : String} {args : List (SourceValue F)}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)} {sfN : SourceFunction F}
    (hsym : (Instance.ofSymbol name).toOption = some ⟨target, []⟩)
    (htarg : (Instance.ofSymbol target).toOption = some ⟨target, []⟩)
    (hN : NarrowRec.program.sourceFunction? target = some sfN)
    (ob : ObsFn NarrowRec.W name args h r h' cs) :
    ObsFn NarrowRec.W target args h r h' cs := by
  have hSFN : NarrowRec.program.sourceFunction? name = some sfN := by
    rw [Generic.Program.sourceFunction?, hsym]
    simpa [Generic.Program.sourceFunction?, htarg] using hN
  have hPN : NarrowRec.W.prepare name args = NarrowRec.W.prepare target args := by
    simp [NarrowRec.W, NarrowRec.source, Source.world, sourceWorld, hSFN, hN]
  cases ob with
  | intro hp hb => exact .intro (hPN ▸ hp) hb
  | returned hp hb => exact .returned (hPN ▸ hp) hb

private theorem override_obs_from {name target : String} {args : List (SourceValue F)}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)} {sfA : SourceFunction F}
    (hsym : (Instance.ofSymbol name).toOption = some ⟨target, []⟩)
    (htarg : (Instance.ofSymbol target).toOption = some ⟨target, []⟩)
    (hA : MultiStarkSource.Aggregate.program.sourceFunction? target = some sfA)
    (ob : ObsFn MultiStarkSource.Aggregate.W target args h r h' cs) :
    ObsFn MultiStarkSource.Aggregate.W name args h r h' cs := by
  have hSFA : MultiStarkSource.Aggregate.program.sourceFunction? name = some sfA := by
    rw [Generic.Program.sourceFunction?, hsym]
    simpa [Generic.Program.sourceFunction?, htarg] using hA
  have hPA : MultiStarkSource.Aggregate.W.prepare name args =
      MultiStarkSource.Aggregate.W.prepare target args := by
    simp [MultiStarkSource.Aggregate.W, MultiStarkSource.Aggregate.source, Source.world, sourceWorld,
      hSFA, hA]
  cases ob with
  | intro hp hb => exact .intro (hPA.symm ▸ hp) hb
  | returned hp hb => exact .returned (hPA.symm ▸ hp) hb

private theorem override_types_nil {name target : String} {args : List (SourceValue F)}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)} {ts : List Generic.Ty}
    {sfN sfR : SourceFunction F}
    (hsym : (Instance.ofSymbol name).toOption = some ⟨target, ts⟩)
    (htarg : (Instance.ofSymbol target).toOption = some ⟨target, []⟩)
    (hN : NarrowRec.program.sourceFunction? target = some sfN)
    (hR : MultiStarkSource.Recursion.program.sourceFunction? target = some sfR)
    (ob : ObsFn NarrowRec.W name args h r h' cs) : ts = [] := by
  have hPrepOk : ∃ t, NarrowRec.W.prepare name args = .ok t := by
    cases ob with | intro hp _ => exact ⟨_, hp⟩ | returned hp _ => exact ⟨_, hp⟩
  obtain ⟨t, hp⟩ := hPrepOk
  simp only [NarrowRec.W, NarrowRec.source, Source.world, sourceWorld] at hp
  cases hsf : NarrowRec.program.sourceFunction? name with
  | some sf =>
    obtain ⟨f, hff, htp⟩ := findFunction?_of_sourceFunction?_plain htarg hN
    simp only [Generic.Program.sourceFunction?, hsym, hff, htp, bind, Option.bind] at hsf
    cases ha : (arguments [] ts).toOption with
    | none => simp [ha] at hsf
    | some _ => exact arguments_nil_eq_ok ha
  | none =>
    rw [hsf] at hp
    cases hl : lookupMap IxVM.coreTables name args with
    | error _ => simp [hl, bind, Except.bind] at hp
    | ok c =>
      have hfm : ∃ m ∈ NarrowRec.source.tables.maps, m.name = name := by
        unfold lookupMap at hl
        cases hm : IxVM.coreTables.findMap? name with
        | none => simp [hm, throw, throwThe, MonadExceptOf.throw] at hl
        | some m => exact ⟨m, List.mem_of_find?_eq_some hm, by simpa using List.find?_some hm⟩
      obtain ⟨m, hmMem, rfl⟩ := hfm
      have hmChk := List.all_eq_true.mp narrow_maps_not_rec m hmMem
      simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hmChk
      have hmSym : (Instance.ofSymbol m.name).toOption = some ⟨m.name, []⟩ := by
        have hEq := Instance.ofSymbol_symbol ⟨m.name, []⟩ (fun _ => head_ne_of_bytes hmChk.1)
        simp only [Instance.symbol, List.isEmpty_nil, ↓reduceIte] at hEq
        rw [hEq]; rfl
      rw [hmSym] at hsym
      cases hsym
      have hnone := findFunction?_none_of_key_not_mem hmChk.2
      simp [Generic.Program.sourceFunction?, htarg, hnone] at hR

private theorem narrow_to_aggr_obs_sub_le :
    ∀ n : Nat, ∀ {name : String} {args : List (SourceValue F)}
      {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)},
      cs.length ≤ n → IsNarrowShared name →
      ObsFn NarrowRec.W name args h r h' cs →
      ∃ cs', ObsFn MultiStarkSource.Aggregate.W name args h r h' cs' ∧ cs' ⊆ cs := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have ihFn : ∀ {name args h r h' cs}, cs.length < n → IsNarrowShared name →
        ObsFn NarrowRec.W name args h r h' cs →
        ∃ cs', ObsFn MultiStarkSource.Aggregate.W name args h r h' cs' ∧ cs' ⊆ cs :=
      fun hlt hS ob => ih _ hlt (le_refl _) hS ob
    intro name args h h' r cs hlen hS ob
    by_cases hOv : IsBlake3Override name
    · cases hsym : (Instance.ofSymbol name).toOption with
      | none => simp [IsBlake3Override, hsym] at hOv
      | some key =>
        simp only [IsBlake3Override, hsym, NarrowRecElab.blake3Overrides, List.mem_cons,
          List.not_mem_nil, or_false] at hOv
        rcases key with ⟨kname, ktypes⟩
        simp only at hOv
        rcases hOv with rfl | rfl
        · have htarg : (Instance.ofSymbol "Blake3::take_block").toOption =
              some ⟨"Blake3::take_block", []⟩ := by
            have hEq := Instance.ofSymbol_symbol ⟨"Blake3::take_block", []⟩
              (fun _ => head_ne_of_bytes (by decide +kernel))
            simp only [Instance.symbol, List.isEmpty_nil, ↓reduceIte] at hEq
            rw [hEq]; rfl
          have htnil := override_types_nil hsym htarg NarrowRec.Blake3.take_block.lookup
            NarrowRec.rec_Blake3_take_block_lookup ob
          subst htnil
          have hAggrSF : MultiStarkSource.Aggregate.program.sourceFunction? "Blake3::take_block" =
              some ⟨[], MultiStarkSource.Aggregate.Blake3.take_block.params.map
                (fun p => (p.1, (p.2.subst []).toCore)),
                MultiStarkSource.Aggregate.Blake3.take_block.body⟩ :=
            MultiStarkSource.Aggregate.Blake3.take_block.lookup
          obtain ⟨cs', evA, hsub⟩ := narrow_take_block_step ihFn hlen
            (override_obs_to hsym htarg NarrowRec.Blake3.take_block.lookup ob)
          exact ⟨cs', override_obs_from hsym htarg hAggrSF evA, hsub⟩
        · have htarg : (Instance.ofSymbol "Blake3::compress").toOption =
              some ⟨"Blake3::compress", []⟩ := by
            have hEq := Instance.ofSymbol_symbol ⟨"Blake3::compress", []⟩
              (fun _ => head_ne_of_bytes (by decide +kernel))
            simp only [Instance.symbol, List.isEmpty_nil, ↓reduceIte] at hEq
            rw [hEq]; rfl
          have htnil := override_types_nil hsym htarg NarrowRec.Blake3.compress.lookup
            NarrowRec.rec_Blake3_compress_lookup ob
          subst htnil
          have hAggrSF : MultiStarkSource.Aggregate.program.sourceFunction? "Blake3::compress" =
              some ⟨[], MultiStarkSource.Aggregate.Blake3.compress.params.map
                (fun p => (p.1, (p.2.subst []).toCore)),
                MultiStarkSource.Aggregate.Blake3.compress.body⟩ :=
            MultiStarkSource.Aggregate.Blake3.compress.lookup
          obtain ⟨cs', evA, hsub⟩ := narrow_compress_step ihFn hlen
            (override_obs_to hsym htarg NarrowRec.Blake3.compress.lookup ob)
          exact ⟨cs', override_obs_from hsym htarg hAggrSF evA, hsub⟩
    · cases ob with
      | intro prepared body =>
        obtain ⟨cs', d', hsub⟩ := obsExpr_transfer_step ihFn hlen body
          (narrow_to_aggr_closed name hS hOv _ _ _ _ prepared)
        exact ⟨cs', .intro (narrow_to_aggr_prepare name hS hOv _ _ prepared) d', hsub⟩
      | returned prepared body =>
        obtain ⟨cs', d', hsub⟩ := obsExit_transfer_step ihFn hlen body
          (narrow_to_aggr_closed name hS hOv _ _ _ _ prepared)
        exact ⟨cs', .returned (narrow_to_aggr_prepare name hS hOv _ _ prepared) d', hsub⟩

/-- Transfer any observed derivation of a shared function (`IsNarrowShared`, including
`Blake3::take_block`, `Blake3::compress`, and all of `StarkHash`/`Mmcs`/`Transcript`/`Pcs`)
from `NarrowRec.W` into `MultiStarkSource.Aggregate.W` with a subset call trace `cs' ⊆ cs`. -/
theorem narrow_to_aggr_obs_sub {name : String} {args : List (SourceValue F)}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (ob : ObsFn NarrowRec.W name args h r h' cs) (hc : IsNarrowShared name) :
    ∃ cs', ObsFn MultiStarkSource.Aggregate.W name args h r h' cs' ∧ cs' ⊆ cs :=
  narrow_to_aggr_obs_sub_le cs.length (le_refl _) hc ob

/-- The transferred `MultiStarkSource.Aggregate.W` call trace chosen for `ob`. -/
noncomputable def narrowToAggrCalls {name : String} {args : List (SourceValue F)}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (ob : ObsFn NarrowRec.W name args h r h' cs) (hc : IsNarrowShared name) : List (Call F) :=
  (narrow_to_aggr_obs_sub ob hc).choose

/-- Transfer any observed derivation of a shared function (`IsNarrowShared`) from `NarrowRec.W`
into `MultiStarkSource.Aggregate.W`. -/
theorem narrow_to_aggr_obs {name : String} {args : List (SourceValue F)}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (ob : ObsFn NarrowRec.W name args h r h' cs) (hc : IsNarrowShared name) :
    ObsFn MultiStarkSource.Aggregate.W name args h r h' (narrowToAggrCalls ob hc) :=
  (narrow_to_aggr_obs_sub ob hc).choose_spec.1

/-- Every call in `narrowToAggrCalls ob hc` was already recorded in `cs`. -/
theorem narrow_to_aggr_obs_subset {name : String} {args : List (SourceValue F)}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (ob : ObsFn NarrowRec.W name args h r h' cs) (hc : IsNarrowShared name) :
    narrowToAggrCalls ob hc ⊆ cs :=
  (narrow_to_aggr_obs_sub ob hc).choose_spec.2

private theorem obsExpr_transferSub_narrow {types : Types} {locals : Environment F Nat}
    {expr : Generic.Expr F} {before after : Heap F} {result : SourceValue F}
    {calls : List (Call F)}
    (ev : ObsExpr NarrowRec.W types locals expr before result after calls)
    (hc : SubClosed NarrowRec.W MultiStarkSource.Aggregate.W IsNarrowShared types expr) :
    ∃ calls', ObsExpr MultiStarkSource.Aggregate.W types locals expr before result after calls' ∧
      calls' ⊆ calls :=
  obsExpr_transfer_step (fun _ hS ob => narrow_to_aggr_obs_sub ob hS) (le_refl _) ev hc

private theorem obsArgs_transferSub_narrow {types : Types} {locals : Environment F Nat}
    {exprs : List (Generic.Expr F)} {before after : Heap F} {values : List (SourceValue F)}
    {calls : List (Call F)}
    (ev : ObsArgs NarrowRec.W types locals exprs before values after calls)
    (hc : ∀ e ∈ exprs, SubClosed NarrowRec.W MultiStarkSource.Aggregate.W IsNarrowShared types e) :
    ∃ calls', ObsArgs MultiStarkSource.Aggregate.W types locals exprs before values after calls' ∧
      calls' ⊆ calls :=
  obsArgs_transfer_step (fun _ hS ob => narrow_to_aggr_obs_sub ob hS) (le_refl _) ev hc

section Blake3NarrowDelta

private theorem transfer_let_step {p : Generic.Pattern F} {e b : Generic.Expr F}
    {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (hRec : SubClosed MultiStarkSource.Recursion.W MultiStarkSource.Aggregate.W IsRecCallee []
      (.letValue p e b))
    (hp : narrowPatOk narrowGlobalTrie p = true)
    (he : narrowFastExprOk narrowGlobalTrie narrowExcludedTrie e = true)
    (ev : ObsExpr NarrowRec.W [] locals (.letValue p e b) h r h' cs)
    (hBody : ∀ {v m bs c1 c2},
      ObsExpr NarrowRec.W [] locals e h v m c1 →
      NarrowRec.W.matchPattern [] m p v = .ok (some bs) →
      ObsExpr NarrowRec.W [] (bs ++ locals) b m r h' c2 →
      cs = c1 ++ c2 →
      SubClosed MultiStarkSource.Recursion.W MultiStarkSource.Aggregate.W IsRecCallee [] b →
      ∃ c2', ObsExpr MultiStarkSource.Aggregate.W [] (bs ++ locals) b m r h' c2' ∧ c2' ⊆ c2) :
    ∃ cs', ObsExpr MultiStarkSource.Aggregate.W [] locals (.letValue p e b) h r h' cs' ∧ cs' ⊆ cs := by
  cases hRec with
  | letValue pat hRecE hRecB =>
    obtain ⟨v, m, bs, c1, c2, evE, hmt, evB, hcs⟩ := ev.letValue_inv
    subst hcs
    obtain ⟨c1', evE', hs1⟩ := obsExpr_transferSub_narrow evE
      (subClosed_narrow_of_rec_fast hRecE he)
    have hmt' := (patAgree_narrow_of_rec_fast pat hp m v).symm.trans hmt
    obtain ⟨c2', evB', hs2⟩ := hBody evE hmt evB rfl hRecB
    exact ⟨c1' ++ c2', .letValue evE' hmt' evB', subset_append_both hs1 hs2⟩

private theorem transfer_tail_call {name : String} {ta : Option (List Generic.Ty)}
    {argEs : List (Generic.Expr F)} {locals : Environment F Nat}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (hRec : SubClosed MultiStarkSource.Recursion.W MultiStarkSource.Aggregate.W IsRecCallee []
      (.call name ta argEs))
    (hArgsOk : narrowFastExprOkList narrowGlobalTrie narrowExcludedTrie argEs = true)
    (ev : ObsExpr NarrowRec.W [] locals (.call name ta argEs) h r h' cs)
    (hCallee : ∀ {vs m c1 c2},
      ObsArgs NarrowRec.W [] locals argEs h vs m c1 →
      ObsFn NarrowRec.W (instanceName [] name ta) vs m r h' c2 →
      cs = c1 ++ ⟨instanceName [] name ta, vs, m⟩ :: c2 →
      c2.length < cs.length →
      ∃ c2', ObsFn MultiStarkSource.Aggregate.W (instanceName [] name ta) vs m r h' c2' ∧ c2' ⊆ c2) :
    ∃ cs', ObsExpr MultiStarkSource.Aggregate.W [] locals (.call name ta argEs) h r h' cs' ∧ cs' ⊆ cs := by
  cases hRec with
  | call _ hRecItems =>
    obtain ⟨vs, m, c1, c2, evArgs, evCallee, hcs⟩ := ev.call_inv
    rw [narrowFastExprOkList_iff] at hArgsOk
    obtain ⟨c1', evArgs', hs1⟩ := obsArgs_transferSub_narrow evArgs
      (fun e he => subClosed_narrow_of_rec_fast (hRecItems e he) (hArgsOk e he))
    have hlt : c2.length < cs.length := by rw [hcs]; simp; omega
    subst hcs
    obtain ⟨c2', evCallee', hs2⟩ := hCallee evArgs evCallee rfl hlt
    exact ⟨c1' ++ _ :: c2', .call evArgs' evCallee', subset_call_append hs1 hs2⟩

/-- **`Blake3::finish` transfers from `NarrowRec.W` to `MultiStarkSource.Aggregate.W`** whenever
`block_index ≠ 255` (the unreachable `(255, _) => g_channel_carrier()` arm is skipped). -/
theorem narrow_blake3_finish_to_aggr
    {ba ci cc bd lay r : SourceValue F} {bi : F} {h h' : Heap F} {cs : List (Call F)}
    (hbi : bi ≠ (255 : F))
    (ob : ObsFn NarrowRec.W "Blake3::finish" [ba, .field bi, ci, cc, bd, lay] h r h' cs) :
    ∃ cs', ObsFn MultiStarkSource.Aggregate.W "Blake3::finish" [ba, .field bi, ci, cc, bd, lay] h r h' cs' ∧
      cs' ⊆ cs := by
  obtain ⟨hprep, body⟩ := function_inv_prep NarrowRec.Blake3.finish.lookup (by decide +kernel) ob
  have hRecPrep := prepare_narrow_to_rec_sameParams NarrowRec.Blake3.finish.lookup
    NarrowRec.rec_Blake3_finish_lookup rfl hprep
  have hIsRec := isRec_b3 "Blake3::finish" (by decide +kernel) (by decide +kernel)
  have hAggrPrep := rec_to_aggr_subWorld.prepare _ hIsRec _ _ hRecPrep
  have hRecClosed := rec_to_aggr_subWorld.closed _ hIsRec _ _ _ _ hRecPrep
  have hRestOk : narrowFastExprOk narrowGlobalTrie narrowExcludedTrie
      MultiStarkSource.Aggregate.Blake3.finish.body = true := by decide +kernel
  change ObsExpr NarrowRec.W []
    [("byte_acc", ba), ("block_index", .field bi), ("chunk_index", ci),
     ("chunk_count", cc), ("block_digest", bd), ("layer", lay)]
    NarrowRec.Blake3.finish.body h r h' cs at body
  dsimp only [NarrowRec.Blake3.finish] at body
  dsimp only [MultiStarkSource.Aggregate.Blake3.finish] at hRecClosed hRestOk
  obtain ⟨v1, m1, bs1, c1a, c1b, d1, mt1, body1, hc1⟩ := body.letValue_inv
  obtain ⟨rfl, rfl, rfl⟩ := d1.literal_inv
  have hbs1 := matchPattern_bind_inv mt1; subst hbs1
  obtain ⟨v2, m2, bs2, c2a, c2b, d2, mt2, body2, hc2⟩ := body1.letValue_inv
  obtain ⟨rfl, rfl, rfl⟩ := d2.literal_inv
  have hbs2 := matchPattern_bind_inv mt2; subst hbs2
  obtain ⟨v3, m3, bs3, c3a, c3b, d3, mt3, body3, hc3⟩ := body2.letValue_inv
  obtain ⟨rfl, rfl, rfl⟩ := d3.literal_inv
  have hbs3 := matchPattern_bind_inv mt3; subst hbs3
  cases hRecClosed with | letValue _ _ hRC1 =>
  cases hRC1 with | letValue _ _ hRC2 =>
  cases hRC2 with | letValue _ _ hRC3 =>
  cases hRC3 with | matchValue _ hPatsRec hBodiesRec =>
  simp only [narrowFastExprOk, narrowPatOk, Bool.and_eq_true, Bool.true_and,
    narrowFastExprOkArms_iff] at hRestOk
  obtain ⟨vscr, mscr, bs4, bd4, cm1, cm2, dscr, sel, dbr, hcm⟩ := body3.matchValue_inv
  obtain ⟨vs, dargs, rfl⟩ := dscr.tuple_inv
  obtain ⟨_, _, _, _, _, rfl, dbi, da1, rfl⟩ := dargs.cons_inv
  obtain ⟨lbi, rfl, rfl⟩ := dbi.var_inv; simp at lbi; subst lbi
  obtain ⟨_, _, _, _, _, rfl, dci, da2, rfl⟩ := da1.cons_inv
  obtain ⟨lci, rfl, rfl⟩ := dci.var_inv; simp at lci; subst lci
  obtain ⟨rfl, rfl, rfl⟩ := da2.nil_inv
  rcases selectArm_cons_inv sel with ⟨hm0, -⟩ | ⟨-, selRest⟩
  · obtain ⟨ys, hys, hlen, ml⟩ := matchPattern_tuple_inv hm0
    rcases ys with _ | ⟨y0, _ | ⟨y1, _ | ⟨_, _⟩⟩⟩ <;> simp at hlen
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hys
    obtain ⟨rfl, rfl⟩ := hys
    obtain ⟨_, _, hlit, -, -⟩ := matchListWith_cons_cons_inv ml
    have h255 := matchPattern_literal_eq hlit
    exact absurd (Value.field.inj h255.1) hbi
  have hPats : ∀ (a : Generic.Pattern F × Generic.Expr F), a ∈ _ →
        PatAgree NarrowRec.W MultiStarkSource.Aggregate.W [] a.1 :=
    fun a ha => patAgree_narrow_of_rec_fast (hPatsRec a ha) (hRestOk.2 a ha).1
  have hBodies : ∀ (a : Generic.Pattern F × Generic.Expr F), a ∈ _ →
      SubClosed NarrowRec.W MultiStarkSource.Aggregate.W IsNarrowShared [] a.2 :=
    fun a ha => subClosed_narrow_of_rec_fast (hBodiesRec a ha) (hRestOk.2 a ha).2
  have selAggr := (selectArm_agree hPats).symm.trans selRest
  obtain ⟨cs', dbrAggr, hsub⟩ := obsExpr_transferSub_narrow dbr (subArm_closed' hBodies selRest)
  subst hc1 hc2 hc3 hcm
  have hmt1' : MultiStarkSource.Aggregate.W.matchPattern [] mscr (.bind "CHUNK_START") (.field 1) =
      .ok (some [("CHUNK_START", .field 1)]) := by
    simp [SourceSemantics.World.matchPattern, matchPatternWith]
  have hmt2' : MultiStarkSource.Aggregate.W.matchPattern [] mscr (.bind "CHUNK_END") (.field 2) =
      .ok (some [("CHUNK_END", .field 2)]) := by
    simp [SourceSemantics.World.matchPattern, matchPatternWith]
  have hmt3' : MultiStarkSource.Aggregate.W.matchPattern [] mscr (.bind "ROOT") (.field 8) =
      .ok (some [("ROOT", .field 8)]) := by
    simp [SourceSemantics.World.matchPattern, matchPatternWith]
  refine ⟨cs', .intro hAggrPrep ?_, by simpa using hsub⟩
  change ObsExpr MultiStarkSource.Aggregate.W []
    [("byte_acc", ba), ("block_index", .field bi), ("chunk_index", ci),
     ("chunk_count", cc), ("block_digest", bd), ("layer", lay)]
    MultiStarkSource.Aggregate.Blake3.finish.body mscr r h' cs'
  dsimp only [MultiStarkSource.Aggregate.Blake3.finish]
  refine .letValue .literal hmt1' (.letValue .literal hmt2' (.letValue .literal hmt3' ?_))
  exact .matchValue (.tuple (.cons (.var (by simp)) (.cons (.var (by simp)) .nil))) selAggr dbrAggr

private theorem nat_le63_ne255 {k : Nat} (hk : k ≤ 63) : (k : F) ≠ (255 : F) := by
  intro h
  have h' : (k : F) = ((255 : Nat) : F) := by simpa using h
  have hp : Refine.p = 18446744069414584321 := rfl
  have hk255 : k = 255 := Refine.natCast_inj (by unfold Refine.Canon; omega)
    (by unfold Refine.Canon; omega) h'
  omega

private theorem nat_le63_ne63 {k : Nat} (hk : k ≤ 63) (hne : (k : F) ≠ (63 : F)) : k + 1 ≤ 63 := by
  have : k ≠ 63 := fun h => hne (by subst h; simp)
  omega

private theorem narrow_blake3_chunks_block_to_aggr :
    ∀ n : Nat,
      (∀ {inp ba ci cc bd lay r : SourceValue F} {k : Nat} {h h' : Heap F} {cs : List (Call F)},
        cs.length ≤ n → k ≤ 63 →
        ObsFn NarrowRec.W "Blake3::compress_chunks" [inp, ba, .field (k : F), ci, cc, bd, lay]
          h r h' cs →
        ∃ cs', ObsFn MultiStarkSource.Aggregate.W "Blake3::compress_chunks"
          [inp, ba, .field (k : F), ci, cc, bd, lay] h r h' cs' ∧ cs' ⊆ cs) ∧
      (∀ {inp ba ci cc bd lay r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
        cs.length ≤ n →
        ObsFn NarrowRec.W "Blake3::compress_block" [inp, ba, ci, cc, bd, lay] h r h' cs →
        ∃ cs', ObsFn MultiStarkSource.Aggregate.W "Blake3::compress_block" [inp, ba, ci, cc, bd, lay]
          h r h' cs' ∧ cs' ⊆ cs) := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro inp ba ci cc bd lay r k h h' cs hlen _ ob
      have hcs0 : cs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
      obtain ⟨-, body⟩ := function_inv_prep NarrowRec.Blake3.compress_chunks.lookup (by decide +kernel) ob
      dsimp only [NarrowRec.Blake3.compress_chunks, MultiStarkSource.Aggregate.Blake3.compress_chunks] at body
      obtain ⟨_, _, _, _, _, _, _, sel, dbr, hcm⟩ := body.matchValue_inv
      rcases selectArm_cons_inv sel with ⟨-, rfl⟩ | ⟨-, sel1⟩
      · obtain ⟨_, _, _, _, _, _, hcal⟩ := dbr.call_inv
        rw [hcal] at hcm; simp [hcs0] at hcm
      · rcases selectArm_cons_inv sel1 with ⟨-, rfl⟩ | ⟨-, sel2⟩
        · obtain ⟨_, _, _, _, _, _, _, dbr2, hlet⟩ := dbr.letValue_inv
          obtain ⟨_, _, _, _, _, _, _, sel3, dbr3, hcm2⟩ := dbr2.matchValue_inv
          rcases selectArm_cons_inv sel3 with ⟨-, rfl⟩ | ⟨-, sel4⟩
          · obtain ⟨_, _, _, _, _, _, hcal⟩ := dbr3.call_inv
            rw [hcal] at hcm2; rw [hcm2] at hlet; rw [hlet] at hcm; simp [hcs0] at hcm
          · rcases selectArm_cons_inv sel4 with ⟨-, rfl⟩ | ⟨-, sel5⟩
            · obtain ⟨_, _, _, _, _, _, hcal⟩ := dbr3.call_inv
              rw [hcal] at hcm2; rw [hcm2] at hlet; rw [hlet] at hcm; simp [hcs0] at hcm
            · exact (selectArm_nil_inv sel5).elim
        · exact (selectArm_nil_inv sel2).elim
    · intro inp ba ci cc bd lay r h h' cs hlen ob
      have hcs0 : cs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
      obtain ⟨-, body⟩ := function_inv_prep NarrowRec.Blake3.compress_block.lookup (by decide +kernel) ob
      dsimp only [NarrowRec.Blake3.compress_block, MultiStarkSource.Aggregate.Blake3.compress_block] at body
      obtain ⟨_, _, _, _, _, _, _, d1, h1⟩ := body.letValue_inv
      obtain ⟨_, _, _, _, _, _, _, d2, h2⟩ := d1.letValue_inv
      obtain ⟨_, _, _, _, _, _, _, d3, h3⟩ := d2.letValue_inv
      obtain ⟨_, _, _, _, _, d4, _, _, h4⟩ := d3.letValue_inv
      obtain ⟨_, _, _, _, _, _, hcal⟩ := d4.call_inv
      rw [h1, h2, h3, h4, hcal] at hcs0; simp at hcs0
  | succ n ih =>
    refine ⟨?_, ?_⟩
    · intro inp ba ci cc bd lay r k h h' cs hlen hk ob
      obtain ⟨hprep, body⟩ := function_inv_prep NarrowRec.Blake3.compress_chunks.lookup (by decide +kernel) ob
      have hRecPrep := prepare_narrow_to_rec_sameParams NarrowRec.Blake3.compress_chunks.lookup
        NarrowRec.rec_Blake3_compress_chunks_lookup rfl hprep
      have hIsRec := isRec_b3 "Blake3::compress_chunks" (by decide +kernel) (by decide +kernel)
      have hAggrPrep := rec_to_aggr_subWorld.prepare _ hIsRec _ _ hRecPrep
      have hRecClosed := rec_to_aggr_subWorld.closed _ hIsRec _ _ _ _ hRecPrep
      suffices ∃ cs', ObsExpr MultiStarkSource.Aggregate.W []
          [("input", inp), ("byte_acc", ba), ("block_index", .field (k : F)),
           ("chunk_index", ci), ("chunk_count", cc), ("block_digest", bd), ("layer", lay)]
          MultiStarkSource.Aggregate.Blake3.compress_chunks.body h r h' cs' ∧ cs' ⊆ cs by
        obtain ⟨cs', dA, hs⟩ := this
        exact ⟨cs', .intro hAggrPrep dA, hs⟩
      change ObsExpr NarrowRec.W []
        [("input", inp), ("byte_acc", ba), ("block_index", .field (k : F)),
         ("chunk_index", ci), ("chunk_count", cc), ("block_digest", bd), ("layer", lay)]
        MultiStarkSource.Aggregate.Blake3.compress_chunks.body h r h' cs at body
      dsimp only [MultiStarkSource.Aggregate.Blake3.compress_chunks] at body hRecClosed ⊢
      cases hRecClosed with | matchValue hRecScrut hPatsRec hBodiesRec =>
      obtain ⟨vscr, mscr, bs, bd', cm1, cm2, dscr, sel, dbr, hcm⟩ := body.matchValue_inv
      obtain ⟨cm1', dscr', hsub1⟩ := obsExpr_transferSub_narrow dscr
        (subClosed_narrow_of_rec_fast hRecScrut (by decide +kernel))
      have hPats : ∀ (a : Generic.Pattern F × Generic.Expr F), a ∈ _ →
        PatAgree NarrowRec.W MultiStarkSource.Aggregate.W [] a.1 :=
        fun a ha => patAgree_narrow_of_rec_fast (hPatsRec a ha) (by
          rcases List.mem_cons.mp ha with rfl | ha
          · decide +kernel
          · rcases List.mem_cons.mp ha with rfl | ha
            · decide +kernel
            · cases ha)
      have sel' := (selectArm_agree hPats).symm.trans sel
      subst hcm
      suffices ∃ cm2', ObsExpr MultiStarkSource.Aggregate.W [] _ bd' mscr r h' cm2' ∧ cm2' ⊆ cm2 by
        obtain ⟨cm2', dbr', hsub2⟩ := this
        exact ⟨cm1' ++ cm2', .matchValue dscr' sel' dbr', subset_append_both hsub1 hsub2⟩
      rcases selectArm_cons_inv sel with ⟨hm0, rfl⟩ | ⟨-, sel1⟩
      · have hmt0 : bs = [] := by
          obtain ⟨ys, -, hly, ml⟩ := matchPattern_construct_inv hm0
          cases ys with
          | nil => simpa [matchListWith, pure, Except.pure] using ml
          | cons _ _ => simp at hly
        subst hmt0
        have hRecArm := hBodiesRec _ List.mem_cons_self
        refine transfer_tail_call hRecArm (by decide +kernel) dbr fun evArgs evCallee _ _ => ?_
        obtain ⟨_, _, _, _, _, rfl, _, da1, rfl⟩ := evArgs.cons_inv
        obtain ⟨_, _, _, _, _, rfl, dbi, da2, rfl⟩ := da1.cons_inv
        obtain ⟨lbi, rfl, rfl⟩ := dbi.var_inv; simp at lbi; subst lbi
        obtain ⟨_, _, _, _, _, rfl, _, da3, rfl⟩ := da2.cons_inv
        obtain ⟨_, _, _, _, _, rfl, _, da4, rfl⟩ := da3.cons_inv
        obtain ⟨_, _, _, _, _, rfl, _, da5, rfl⟩ := da4.cons_inv
        obtain ⟨_, _, _, _, _, rfl, _, da6, rfl⟩ := da5.cons_inv
        obtain ⟨rfl, rfl, rfl⟩ := da6.nil_inv
        rw [instanceName_plain_some] at evCallee ⊢
        exact narrow_blake3_finish_to_aggr (nat_le63_ne255 hk) evCallee
      · rcases selectArm_cons_inv sel1 with ⟨hm1, rfl⟩ | ⟨-, sel2⟩
        · obtain ⟨ys, -, hly, ml⟩ := matchPattern_construct_inv hm1
          rcases ys with _ | ⟨yh, _ | ⟨yi, _ | ⟨_, _⟩⟩⟩ <;> simp at hly
          simp [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure] at ml
          subst ml
          have hRecArm := hBodiesRec _ (List.mem_cons_of_mem _ List.mem_cons_self)
          refine transfer_let_step hRecArm (by decide +kernel) (by decide +kernel) dbr
            fun _ hmtB dbr2 hcsB hRecM => ?_
          have hbsB := matchPattern_bind_inv hmtB; subst hbsB
          cases hRecM with | matchValue hRecBi hPatsBi hBodiesBi =>
          obtain ⟨vbi, mbi, bsBi, bdBi, cbi1, cbi2, dbi, selBi, dbrBi, hcbi⟩ := dbr2.matchValue_inv
          obtain ⟨lbi, rfl, rfl⟩ := dbi.var_inv; simp at lbi; subst lbi
          have hPatsBi' : ∀ (a : Generic.Pattern F × Generic.Expr F), a ∈ _ →
              PatAgree NarrowRec.W MultiStarkSource.Aggregate.W [] a.1 :=
            fun a ha => patAgree_narrow_of_rec_fast (hPatsBi a ha) (by
              rcases List.mem_cons.mp ha with rfl | ha
              · decide +kernel
              · rcases List.mem_cons.mp ha with rfl | ha
                · decide +kernel
                · cases ha)
          have selBi' := (selectArm_agree hPatsBi').symm.trans selBi
          suffices ∃ cbi2', ObsExpr MultiStarkSource.Aggregate.W [] _ bdBi mbi r h' cbi2' ∧ cbi2' ⊆ cbi2 by
            obtain ⟨cbi2', dbrBi', hsubBi⟩ := this
            exact ⟨cbi2', .matchValue (.var (by simp)) selBi' dbrBi', by rw [hcbi]; simpa using hsubBi⟩
          rcases selectArm_cons_inv selBi with ⟨hm63, rfl⟩ | ⟨hno63, selW⟩
          · have hbs63 := (matchPattern_literal_eq hm63).2; subst hbs63
            have hRec63 := hBodiesBi _ List.mem_cons_self
            refine transfer_tail_call hRec63 (by decide +kernel) dbrBi fun {_ _ _ c2} evArgs evCallee _ hlt => ?_
            obtain ⟨_, _, _, _, _, rfl, _, da1, rfl⟩ := evArgs.cons_inv
            obtain ⟨_, _, _, _, _, rfl, _, da2, rfl⟩ := da1.cons_inv
            obtain ⟨_, _, _, _, _, rfl, _, da3, rfl⟩ := da2.cons_inv
            obtain ⟨_, _, _, _, _, rfl, _, da4, rfl⟩ := da3.cons_inv
            obtain ⟨_, _, _, _, _, rfl, _, da5, rfl⟩ := da4.cons_inv
            obtain ⟨_, _, _, _, _, rfl, _, da6, rfl⟩ := da5.cons_inv
            obtain ⟨rfl, rfl, rfl⟩ := da6.nil_inv
            rw [instanceName_plain_some] at evCallee ⊢
            have hlen' : c2.length ≤ n := by
              rw [hcsB, hcbi] at hlen
              simp only [List.length_append, List.length_nil] at hlen hlt
              omega
            exact ih.2 hlen' evCallee
          · rcases selectArm_cons_inv selW with ⟨hmW, rfl⟩ | ⟨-, selN⟩
            · have hbsW := matchPattern_wildcard_inv hmW; subst hbsW
              have hne63 : (k : F) ≠ (63 : F) := by
                intro heq
                have hlit : NarrowRec.W.matchPattern [] mbi (.literal (63 : F)) (.field (k : F)) =
                    .ok (some []) := by rw [heq]; simp [SourceSemantics.World.matchPattern, matchPatternWith, Aiur.Pattern.bindings]
                rw [hlit] at hno63; cases hno63
              have hk1 : k + 1 ≤ 63 := nat_le63_ne63 hk hne63
              have hRecW := hBodiesBi _ (List.mem_cons_of_mem _ List.mem_cons_self)
              refine transfer_tail_call hRecW (by decide +kernel) dbrBi fun {_ _ _ c2} evArgs evCallee _ hlt => ?_
              obtain ⟨_, _, _, _, _, rfl, _, da1, rfl⟩ := evArgs.cons_inv
              obtain ⟨_, _, _, _, _, rfl, _, da2, rfl⟩ := da1.cons_inv
              obtain ⟨vbi1, _, _, _, _, rfl, dbi1, da3, rfl⟩ := da2.cons_inv
              obtain ⟨_, _, _, _, _, dbiL, dbiR, hop, rfl⟩ := dbi1.binary_inv
              obtain ⟨lbiL, rfl, rfl⟩ := dbiL.var_inv; simp at lbiL; subst lbiL
              obtain ⟨rfl, rfl, rfl⟩ := dbiR.literal_inv
              simp only [evalBinOp, Except.ok.injEq] at hop; subst hop
              obtain ⟨_, _, _, _, _, rfl, _, da4, rfl⟩ := da3.cons_inv
              obtain ⟨_, _, _, _, _, rfl, _, da5, rfl⟩ := da4.cons_inv
              obtain ⟨_, _, _, _, _, rfl, _, da6, rfl⟩ := da5.cons_inv
              obtain ⟨_, _, _, _, _, rfl, _, da7, rfl⟩ := da6.cons_inv
              obtain ⟨rfl, rfl, rfl⟩ := da7.nil_inv
              rw [instanceName_plain_some] at evCallee ⊢
              have hcast : ((k : F) + 1) = ((k + 1 : Nat) : F) := by push_cast; rfl
              rw [hcast] at evCallee ⊢
              have hlen' : c2.length ≤ n := by
                rw [hcsB, hcbi] at hlen
                simp only [List.length_append, List.length_nil] at hlen hlt
                omega
              exact ih.1 hlen' hk1 evCallee
            · exact (selectArm_nil_inv selN).elim
        · exact (selectArm_nil_inv sel2).elim
    · intro inp ba ci cc bd lay r h h' cs hlen ob
      obtain ⟨hprep, body⟩ := function_inv_prep NarrowRec.Blake3.compress_block.lookup (by decide +kernel) ob
      have hRecPrep := prepare_narrow_to_rec_sameParams NarrowRec.Blake3.compress_block.lookup
        NarrowRec.rec_Blake3_compress_block_lookup rfl hprep
      have hIsRec := isRec_b3 "Blake3::compress_block" (by decide +kernel) (by decide +kernel)
      have hAggrPrep := rec_to_aggr_subWorld.prepare _ hIsRec _ _ hRecPrep
      have hRecClosed := rec_to_aggr_subWorld.closed _ hIsRec _ _ _ _ hRecPrep
      suffices ∃ cs', ObsExpr MultiStarkSource.Aggregate.W [] _
          MultiStarkSource.Aggregate.Blake3.compress_block.body h r h' cs' ∧ cs' ⊆ cs by
        obtain ⟨cs', dA, hs⟩ := this
        exact ⟨cs', .intro hAggrPrep dA, hs⟩
      change ObsExpr NarrowRec.W [] _ MultiStarkSource.Aggregate.Blake3.compress_block.body h r h' cs at body
      dsimp only [MultiStarkSource.Aggregate.Blake3.compress_block] at body hRecClosed ⊢
      refine transfer_let_step hRecClosed (by decide +kernel) (by decide +kernel) body fun _ _ d1 h1 hRC1 => ?_
      refine transfer_let_step hRC1 (by decide +kernel) (by decide +kernel) d1 fun _ _ d2 h2 hRC2 => ?_
      refine transfer_let_step hRC2 (by decide +kernel) (by decide +kernel) d2 fun _ _ d3 h3 hRC3 => ?_
      refine transfer_let_step hRC3 (by decide +kernel) (by decide +kernel) d3 fun _ _ d4 h4 hRC4 => ?_
      cases hRC4 with | matchValue hRecCi hPatsCi hBodiesCi =>
      obtain ⟨vci, mci, bsCi, bdCi, cci1, cci2, dci, selCi, dbrCi, hcci⟩ := d4.matchValue_inv
      obtain ⟨cci1', dci', hsubCi⟩ := obsExpr_transferSub_narrow dci
        (subClosed_narrow_of_rec_fast hRecCi (by decide +kernel))
      have hPatsCi' : ∀ (a : Generic.Pattern F × Generic.Expr F), a ∈ _ →
          PatAgree NarrowRec.W MultiStarkSource.Aggregate.W [] a.1 :=
        fun a ha => patAgree_narrow_of_rec_fast (hPatsCi a ha) (by
          rcases List.mem_cons.mp ha with rfl | ha
          · decide +kernel
          · rcases List.mem_cons.mp ha with rfl | ha
            · decide +kernel
            · cases ha)
      have selCi' := (selectArm_agree hPatsCi').symm.trans selCi
      subst hcci
      suffices ∃ cci2', ObsExpr MultiStarkSource.Aggregate.W [] _ bdCi mci r h' cci2' ∧ cci2' ⊆ cci2 by
        obtain ⟨cci2', dbrCi', hsubBr⟩ := this
        exact ⟨cci1' ++ cci2', .matchValue dci' selCi' dbrCi', subset_append_both hsubCi hsubBr⟩
      rcases selectArm_cons_inv selCi with ⟨-, rfl⟩ | ⟨-, selW⟩
      · have hRCa := hBodiesCi _ List.mem_cons_self
        refine transfer_let_step hRCa (by decide +kernel) (by decide +kernel) dbrCi fun _ _ e1 he1 hRCa1 => ?_
        refine transfer_let_step hRCa1 (by decide +kernel) (by decide +kernel) e1 fun _ _ e2 he2 hRCa2 => ?_
        refine transfer_let_step hRCa2 (by decide +kernel) (by decide +kernel) e2 fun _ _ e3 he3 hRCa3 => ?_
        refine transfer_tail_call hRCa3 (by decide +kernel) e3 fun {_ _ _ c2} evArgs evCallee _ hlt => ?_
        obtain ⟨_, _, _, _, _, rfl, _, da1, rfl⟩ := evArgs.cons_inv
        obtain ⟨_, _, _, _, _, rfl, _, da2, rfl⟩ := da1.cons_inv
        obtain ⟨_, _, _, _, _, rfl, d0, da3, rfl⟩ := da2.cons_inv
        obtain ⟨rfl, rfl, rfl⟩ := d0.literal_inv
        obtain ⟨_, _, _, _, _, rfl, _, da4, rfl⟩ := da3.cons_inv
        obtain ⟨_, _, _, _, _, rfl, _, da5, rfl⟩ := da4.cons_inv
        obtain ⟨_, _, _, _, _, rfl, _, da6, rfl⟩ := da5.cons_inv
        obtain ⟨_, _, _, _, _, rfl, _, da7, rfl⟩ := da6.cons_inv
        obtain ⟨rfl, rfl, rfl⟩ := da7.nil_inv
        rw [instanceName_plain_some] at evCallee ⊢
        have hlen' : c2.length ≤ n := by
          rw [h1, h2, h3, h4] at hlen; rw [he1, he2, he3] at hlen
          simp only [List.length_append] at hlen hlt ⊢; omega
        exact ih.1 hlen' (by decide) (by simpa using evCallee)
      · rcases selectArm_cons_inv selW with ⟨-, rfl⟩ | ⟨-, selN⟩
        · have hRCb := hBodiesCi _ (List.mem_cons_of_mem _ List.mem_cons_self)
          refine transfer_let_step hRCb (by decide +kernel) (by decide +kernel) dbrCi fun _ _ e1 he1 hRCb1 => ?_
          refine transfer_let_step hRCb1 (by decide +kernel) (by decide +kernel) e1 fun _ _ e2 he2 hRCb2 => ?_
          refine transfer_let_step hRCb2 (by decide +kernel) (by decide +kernel) e2 fun _ _ e3 he3 hRCb3 => ?_
          refine transfer_let_step hRCb3 (by decide +kernel) (by decide +kernel) e3 fun _ _ e4 he4 hRCb4 => ?_
          refine transfer_let_step hRCb4 (by decide +kernel) (by decide +kernel) e4 fun _ _ e5 he5 hRCb5 => ?_
          refine transfer_tail_call hRCb5 (by decide +kernel) e5 fun {_ _ _ c2} evArgs evCallee _ hlt => ?_
          obtain ⟨_, _, _, _, _, rfl, _, da1, rfl⟩ := evArgs.cons_inv
          obtain ⟨_, _, _, _, _, rfl, _, da2, rfl⟩ := da1.cons_inv
          obtain ⟨_, _, _, _, _, rfl, d0, da3, rfl⟩ := da2.cons_inv
          obtain ⟨rfl, rfl, rfl⟩ := d0.literal_inv
          obtain ⟨_, _, _, _, _, rfl, _, da4, rfl⟩ := da3.cons_inv
          obtain ⟨_, _, _, _, _, rfl, _, da5, rfl⟩ := da4.cons_inv
          obtain ⟨_, _, _, _, _, rfl, _, da6, rfl⟩ := da5.cons_inv
          obtain ⟨_, _, _, _, _, rfl, _, da7, rfl⟩ := da6.cons_inv
          obtain ⟨rfl, rfl, rfl⟩ := da7.nil_inv
          rw [instanceName_plain_some] at evCallee ⊢
          have hlen' : c2.length ≤ n := by
            rw [h1, h2, h3, h4] at hlen; rw [he1, he2, he3, he4, he5] at hlen
            simp only [List.length_append] at hlen hlt ⊢; omega
          exact ih.1 hlen' (by decide) (by simpa using evCallee)
        · exact (selectArm_nil_inv selN).elim

theorem narrow_blake3_compress_chunks_to_aggr
    {inp ba ci cc bd lay r : SourceValue F} {k : Nat} {h h' : Heap F} {cs : List (Call F)}
    (hk : k ≤ 63)
    (ob : ObsFn NarrowRec.W "Blake3::compress_chunks" [inp, ba, .field (k : F), ci, cc, bd, lay]
      h r h' cs) :
    ∃ cs', ObsFn MultiStarkSource.Aggregate.W "Blake3::compress_chunks"
      [inp, ba, .field (k : F), ci, cc, bd, lay] h r h' cs' ∧ cs' ⊆ cs :=
  (narrow_blake3_chunks_block_to_aggr cs.length).1 (le_refl _) hk ob

private theorem narrow_blake3_hash_blocks_to_aggr_le :
    ∀ (n : Nat) {inp bno cc cv lay r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      cs.length ≤ n →
      ObsFn NarrowRec.W "Blake3::hash_blocks" [inp, bno, cc, cv, lay] h r h' cs →
      ∃ cs', ObsFn MultiStarkSource.Aggregate.W "Blake3::hash_blocks" [inp, bno, cc, cv, lay] h r h' cs' ∧
        cs' ⊆ cs := by
  intro n
  induction n with
  | zero =>
    intro inp bno cc cv lay r h h' cs hlen ob
    have hcs0 : cs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    obtain ⟨-, body⟩ := function_inv_prep NarrowRec.Blake3.hash_blocks.lookup (by decide +kernel) ob
    dsimp only [NarrowRec.Blake3.hash_blocks, MultiStarkSource.Aggregate.Blake3.hash_blocks] at body
    obtain ⟨_, _, _, _, _, _, dscr, _, _, hcm⟩ := body.matchValue_inv
    obtain ⟨_, _, _, _, _, _, hcal⟩ := dscr.call_inv
    rw [hcal] at hcm; simp [hcs0] at hcm
  | succ n ih =>
    intro inp bno cc cv lay r h h' cs hlen ob
    obtain ⟨hprep, body⟩ := function_inv_prep NarrowRec.Blake3.hash_blocks.lookup (by decide +kernel) ob
    have hRecPrep := prepare_narrow_to_rec_sameParams NarrowRec.Blake3.hash_blocks.lookup
      NarrowRec.rec_Blake3_hash_blocks_lookup rfl hprep
    have hIsRec := isRec_b3 "Blake3::hash_blocks" (by decide +kernel) (by decide +kernel)
    have hAggrPrep := rec_to_aggr_subWorld.prepare _ hIsRec _ _ hRecPrep
    have hRecClosed := rec_to_aggr_subWorld.closed _ hIsRec _ _ _ _ hRecPrep
    suffices ∃ cs', ObsExpr MultiStarkSource.Aggregate.W [] _
        MultiStarkSource.Aggregate.Blake3.hash_blocks.body h r h' cs' ∧ cs' ⊆ cs by
      obtain ⟨cs', dA, hs⟩ := this
      exact ⟨cs', .intro hAggrPrep dA, hs⟩
    change ObsExpr NarrowRec.W [] _ MultiStarkSource.Aggregate.Blake3.hash_blocks.body h r h' cs at body
    dsimp only [MultiStarkSource.Aggregate.Blake3.hash_blocks] at body hRecClosed ⊢
    cases hRecClosed with | matchValue hRecScrut hPatsRec hBodiesRec =>
    obtain ⟨vscr, mscr, bs, bd', cm1, cm2, dscr, sel, dbr, hcm⟩ := body.matchValue_inv
    obtain ⟨cm1', dscr', hsub1⟩ := obsExpr_transferSub_narrow dscr
      (subClosed_narrow_of_rec_fast hRecScrut (by decide +kernel))
    have hPats : ∀ (a : Generic.Pattern F × Generic.Expr F), a ∈ _ →
        PatAgree NarrowRec.W MultiStarkSource.Aggregate.W [] a.1 :=
      fun a ha => patAgree_narrow_of_rec_fast (hPatsRec a ha) (by
        rcases List.mem_cons.mp ha with rfl | ha
        · decide +kernel
        · rcases List.mem_cons.mp ha with rfl | ha
          · decide +kernel
          · cases ha)
    have sel' := (selectArm_agree hPats).symm.trans sel
    subst hcm
    suffices ∃ cm2', ObsExpr MultiStarkSource.Aggregate.W [] _ bd' mscr r h' cm2' ∧ cm2' ⊆ cm2 by
      obtain ⟨cm2', dbr', hsub2⟩ := this
      exact ⟨cm1' ++ cm2', .matchValue dscr' sel' dbr', subset_append_both hsub1 hsub2⟩
    rcases selectArm_cons_inv sel with ⟨-, rfl⟩ | ⟨-, sel1⟩
    · have hRC0 := hBodiesRec _ List.mem_cons_self
      refine transfer_tail_call hRC0 (by decide +kernel) dbr fun evArgs evCallee _ _ => ?_
      obtain ⟨_, _, _, _, _, rfl, _, da1, rfl⟩ := evArgs.cons_inv
      obtain ⟨_, _, _, _, _, rfl, _, da2, rfl⟩ := da1.cons_inv
      obtain ⟨_, _, _, _, _, rfl, d0, da3, rfl⟩ := da2.cons_inv
      obtain ⟨rfl, rfl, rfl⟩ := d0.literal_inv
      obtain ⟨_, _, _, _, _, rfl, _, da4, rfl⟩ := da3.cons_inv
      obtain ⟨_, _, _, _, _, rfl, _, da5, rfl⟩ := da4.cons_inv
      obtain ⟨_, _, _, _, _, rfl, _, da6, rfl⟩ := da5.cons_inv
      obtain ⟨_, _, _, _, _, rfl, _, da7, rfl⟩ := da6.cons_inv
      obtain ⟨rfl, rfl, rfl⟩ := da7.nil_inv
      rw [instanceName_plain_some] at evCallee ⊢
      exact narrow_blake3_compress_chunks_to_aggr (k := 0) (by decide) (by simpa using evCallee)
    · rcases selectArm_cons_inv sel1 with ⟨-, rfl⟩ | ⟨-, sel2⟩
      · have hRC1 := hBodiesRec _ (List.mem_cons_of_mem _ List.mem_cons_self)
        refine transfer_let_step hRC1 (by decide +kernel) (by decide +kernel) dbr fun _ _ d1 h1 hR1 => ?_
        refine transfer_let_step hR1 (by decide +kernel) (by decide +kernel) d1 fun _ _ d2 h2 hR2 => ?_
        refine transfer_let_step hR2 (by decide +kernel) (by decide +kernel) d2 fun _ _ d3 h3 hR3 => ?_
        refine transfer_let_step hR3 (by decide +kernel) (by decide +kernel) d3 fun _ _ d4 h4 hR4 => ?_
        refine transfer_let_step hR4 (by decide +kernel) (by decide +kernel) d4 fun _ _ d5 h5 hR5 => ?_
        refine transfer_let_step hR5 (by decide +kernel) (by decide +kernel) d5 fun _ _ d6 h6 hR6 => ?_
        refine transfer_let_step hR6 (by decide +kernel) (by decide +kernel) d6 fun _ _ d7 h7 hR7 => ?_
        refine transfer_let_step hR7 (by decide +kernel) (by decide +kernel) d7 fun _ _ d8 h8 hR8 => ?_
        refine transfer_let_step hR8 (by decide +kernel) (by decide +kernel) d8 fun _ _ d9 h9 hR9 => ?_
        refine transfer_let_step hR9 (by decide +kernel) (by decide +kernel) d9 fun _ _ d10 h10 hR10 => ?_
        cases hR10 with | matchValue hRecM hPatsM hBodiesM =>
        obtain ⟨vm, mm, bsm, bdm, cm1m, cm2m, dm, selM, dbrM, hcm'⟩ := d10.matchValue_inv
        obtain ⟨cm1m', dm', hsubM1⟩ := obsExpr_transferSub_narrow dm
          (subClosed_narrow_of_rec_fast hRecM (by decide +kernel))
        have hPatsM' : ∀ (a : Generic.Pattern F × Generic.Expr F), a ∈ _ →
            PatAgree NarrowRec.W MultiStarkSource.Aggregate.W [] a.1 :=
          fun a ha => patAgree_narrow_of_rec_fast (hPatsM a ha) (by
            rcases List.mem_cons.mp ha with rfl | ha
            · decide +kernel
            · rcases List.mem_cons.mp ha with rfl | ha
              · decide +kernel
              · rcases List.mem_cons.mp ha with rfl | ha
                · decide +kernel
                · cases ha)
        have selM' := (selectArm_agree hPatsM').symm.trans selM
        subst hcm'
        suffices ∃ cm2m', ObsExpr MultiStarkSource.Aggregate.W [] _ bdm mm r h' cm2m' ∧ cm2m' ⊆ cm2m by
          obtain ⟨cm2m', dbrM', hsubM2⟩ := this
          exact ⟨cm1m' ++ cm2m', .matchValue dm' selM' dbrM', subset_append_both hsubM1 hsubM2⟩
        rcases selectArm_cons_inv selM with ⟨-, rfl⟩ | ⟨-, selM1⟩
        · exact obsExpr_transferSub_narrow dbrM
            (subClosed_narrow_of_rec_fast (hBodiesM _ List.mem_cons_self) (by decide +kernel))
        · rcases selectArm_cons_inv selM1 with ⟨-, rfl⟩ | ⟨-, selM2⟩
          · have hRCa := hBodiesM _ (List.mem_cons_of_mem _ List.mem_cons_self)
            refine transfer_let_step hRCa (by decide +kernel) (by decide +kernel) dbrM fun _ _ e1 he1 hRCa1 => ?_
            refine transfer_tail_call hRCa1 (by decide +kernel) e1 fun {_ _ _ c2} evArgs evCallee _ hlt => ?_
            obtain ⟨_, _, _, _, _, rfl, _, da1, rfl⟩ := evArgs.cons_inv
            obtain ⟨_, _, _, _, _, rfl, _, da2, rfl⟩ := da1.cons_inv
            obtain ⟨_, _, _, _, _, rfl, _, da3, rfl⟩ := da2.cons_inv
            obtain ⟨_, _, _, _, _, rfl, _, da4, rfl⟩ := da3.cons_inv
            obtain ⟨_, _, _, _, _, rfl, _, da5, rfl⟩ := da4.cons_inv
            obtain ⟨rfl, rfl, rfl⟩ := da5.nil_inv
            rw [instanceName_plain_some] at evCallee ⊢
            have hlen' : c2.length ≤ n := by
              rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, he1] at hlen
              simp only [List.length_append] at hlen hlt ⊢; omega
            exact ih hlen' evCallee
          · rcases selectArm_cons_inv selM2 with ⟨-, rfl⟩ | ⟨-, selM3⟩
            · have hRCb := hBodiesM _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
              refine transfer_tail_call hRCb (by decide +kernel) dbrM fun {_ _ _ c2} evArgs evCallee _ hlt => ?_
              obtain ⟨_, _, _, _, _, rfl, _, da1, rfl⟩ := evArgs.cons_inv
              obtain ⟨_, _, _, _, _, rfl, _, da2, rfl⟩ := da1.cons_inv
              obtain ⟨_, _, _, _, _, rfl, _, da3, rfl⟩ := da2.cons_inv
              obtain ⟨_, _, _, _, _, rfl, _, da4, rfl⟩ := da3.cons_inv
              obtain ⟨_, _, _, _, _, rfl, _, da5, rfl⟩ := da4.cons_inv
              obtain ⟨rfl, rfl, rfl⟩ := da5.nil_inv
              rw [instanceName_plain_some] at evCallee ⊢
              have hlen' : c2.length ≤ n := by
                rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10] at hlen
                simp only [List.length_append] at hlen hlt ⊢; omega
              exact ih hlen' evCallee
            · exact (selectArm_nil_inv selM3).elim
      · exact (selectArm_nil_inv sel2).elim

theorem narrow_blake3_hash_blocks_to_aggr
    {inp bno cc cv lay r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ob : ObsFn NarrowRec.W "Blake3::hash_blocks" [inp, bno, cc, cv, lay] h r h' cs) :
    ∃ cs', ObsFn MultiStarkSource.Aggregate.W "Blake3::hash_blocks" [inp, bno, cc, cv, lay] h r h' cs' ∧
      cs' ⊆ cs :=
  narrow_blake3_hash_blocks_to_aggr_le cs.length (le_refl _) ob

private theorem isNarrow_compress_layer : IsNarrowShared "Blake3::compress_layer" :=
  isNarrowShared_of_contains "Blake3::compress_layer" (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 800000 in
/-- **`Blake3::hash` transfers directly from `NarrowRec.W` to `MultiStarkSource.Aggregate.W`**
with a subset call trace `cs' ⊆ cs`, closing the entire `Blake3Narrow` delta. -/
theorem narrow_blake3_hash_to_aggr_sub
    {inp r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ob : ObsFn NarrowRec.W "Blake3::hash" [inp] h r h' cs) :
    ∃ cs', ObsFn MultiStarkSource.Aggregate.W "Blake3::hash" [inp] h r h' cs' ∧ cs' ⊆ cs := by
  obtain ⟨hprep, body⟩ := function_inv_prep NarrowRec.Blake3.hash.lookup (by decide +kernel) ob
  have hRecPrep := prepare_narrow_to_rec_sameParams NarrowRec.Blake3.hash.lookup
    NarrowRec.rec_Blake3_hash_lookup rfl hprep
  have hIsRec := isRec_b3 "Blake3::hash" (by decide +kernel) (by decide +kernel)
  have hAggrPrep := rec_to_aggr_subWorld.prepare _ hIsRec _ _ hRecPrep
  have hRecClosed := rec_to_aggr_subWorld.closed _ hIsRec _ _ _ _ hRecPrep
  suffices ∃ cs', ObsExpr MultiStarkSource.Aggregate.W [] _
      MultiStarkSource.Aggregate.Blake3.hash.body h r h' cs' ∧ cs' ⊆ cs by
    obtain ⟨cs', dA, hs⟩ := this
    exact ⟨cs', .intro hAggrPrep dA, hs⟩
  change ObsExpr NarrowRec.W [] _ MultiStarkSource.Aggregate.Blake3.hash.body h r h' cs at body
  dsimp only [MultiStarkSource.Aggregate.Blake3.hash] at body hRecClosed ⊢
  refine transfer_let_step hRecClosed (by decide +kernel) (by decide +kernel) body fun _ _ d1 _ hRC1 => ?_
  cases hRC1 with | call _ hRecCL =>
  obtain ⟨vs, m, c1, c2, dArgs, evCL, hcc⟩ := d1.call_inv
  obtain ⟨vhb, _, _, _, _, rfl, dhb, daNil, rfl⟩ := dArgs.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := daNil.nil_inv
  have hRecHB := hRecCL _ List.mem_cons_self
  obtain ⟨c1', dhb', hs1⟩ := transfer_tail_call hRecHB (by decide +kernel) dhb fun evArgs evHB _ _ => by
    obtain ⟨_, _, _, _, _, rfl, _, da1, rfl⟩ := evArgs.cons_inv
    obtain ⟨_, _, _, _, _, rfl, _, da2, rfl⟩ := da1.cons_inv
    obtain ⟨_, _, _, _, _, rfl, _, da3, rfl⟩ := da2.cons_inv
    obtain ⟨_, _, _, _, _, rfl, _, da4, rfl⟩ := da3.cons_inv
    obtain ⟨_, _, _, _, _, rfl, _, da5, rfl⟩ := da4.cons_inv
    obtain ⟨rfl, rfl, rfl⟩ := da5.nil_inv
    rw [instanceName_plain_some] at evHB ⊢
    exact narrow_blake3_hash_blocks_to_aggr evHB
  rw [instanceName_plain_some] at evCL
  obtain ⟨c2', evCL', hs2⟩ := narrow_to_aggr_obs_sub evCL isNarrow_compress_layer
  subst hcc
  have hCallA := ObsExpr.call (name := "Blake3::compress_layer") (typeArgs := some [])
    (.cons dhb' .nil) (by rw [instanceName_plain_some]; exact evCL')
  rw [instanceName_plain_some, List.append_nil] at hCallA
  refine ⟨c1' ++ _ :: c2', hCallA, ?_⟩
  simpa using subset_call_append hs1 hs2

noncomputable def narrowBlake3HashCalls
    {inp r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ob : ObsFn NarrowRec.W "Blake3::hash" [inp] h r h' cs) : List (Call F) :=
  (narrow_blake3_hash_to_aggr_sub ob).choose

theorem narrow_blake3_hash_to_aggr
    {inp r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ob : ObsFn NarrowRec.W "Blake3::hash" [inp] h r h' cs) :
    ObsFn MultiStarkSource.Aggregate.W "Blake3::hash" [inp] h r h' (narrowBlake3HashCalls ob) :=
  (narrow_blake3_hash_to_aggr_sub ob).choose_spec.1

theorem narrow_blake3_hash_to_aggr_subset
    {inp r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ob : ObsFn NarrowRec.W "Blake3::hash" [inp] h r h' cs) :
    narrowBlake3HashCalls ob ⊆ cs :=
  (narrow_blake3_hash_to_aggr_sub ob).choose_spec.2

end Blake3NarrowDelta

/-- info: 'Refine.Outer.narrow_to_aggr_obs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms narrow_to_aggr_obs

/-- info: 'Refine.Outer.narrow_blake3_hash_to_aggr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms narrow_blake3_hash_to_aggr

end Refine.Outer

#narrow_obs_pcs_helpers

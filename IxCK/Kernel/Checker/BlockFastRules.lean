module

public import IxCK.Kernel.Checker.BlockFastRec
public import IxCK.Kernel.Checker.Indexed

@[expose] public section

/-!
# First-order uniform installer: the generated rules

A concrete `SilentM md` copy of `classRecsRulesOk` (`IxCK/Kernel/Inductives/GenRec.lean`) at the
plain walkers and the fast operations.  Two tries: `trieT`, the constructors' environment's, for
the rule domains' constant resolution; `trieR`, that trie with the rule-less generated recursors
overlaid (`consBareRecsTrieFO`), for the rule's own resolution and every core call, all at the
recursor prefix's depth.  The equalities are in `IxCK/Kernel/Verify/BlockFastRules.lean`.
-/

namespace Ix.Kernel

variable {md : Mode}

/-- The rule-less recursors' entries: each generated recursor with its class's index count. -/
def bareRecsFO (Ms : List (TargetMajor md)) :
    List (ConstantVal md) → List Nat → List (ConstantVal md × Nat)
  | cv :: cvs, c :: cs => (cv, (Ms.getD c default).nIdx) :: bareRecsFO Ms cvs cs
  | _, _ => []

/-- `consBlockRecsBare` on a trie: the rule-less recursors overlaid, one insert each. -/
def consBareRecsTrieFO (p : BlockShape md) :
    Nat → List (ConstantVal md × Nat) → FinalTrie md → FinalTrie md
  | _, [], t => t
  | m, (cvRa, _) :: rest, t =>
    consBareRecsTrieFO p (m + 1) rest (t.overlay (.recInfo cvRa (p.majorIdxAt m) (p.rulePrefixAt m) []))

/-- `headTypePW` with no constant found: an fvar head's declared type, its `n` syntactic Πs peeled,
read by `residualPW`. -/
def headTypePWLocalFO : Expr md → Nat → Option PropWhen
  | .fvar _ ty, n => residualPW (ty.peelNeverPis n)
  | .bvar _, _ => none | .sort _, _ => none | .const _ _, _ => none | .app _ _, _ => none
  | .lam _ _ _, _ => none | .forallE _ _ _, _ => none | .letE _ _ _ _, _ => none
  | .lit _, _ => none | .proj _ _ _, _ => none

/-- First-order `typeSortPW (fun _ => none)`: the datum of the sort of `T` read off `T` alone. -/
def typeSortPWLocalFO : Expr md → Option PropWhen
  | .forallE _ _ m => some m.pw
  | .sort _ => some .never
  | .fvar i ty => headTypePWLocalFO (.fvar i ty) 0
  | .app f _ => headTypePWLocalFO f.getAppFn (f.numArgs + 1)
  | .bvar _ => none | .const _ _ => none | .lam _ _ _ => none | .letE _ _ _ _ => none
  | .lit _ => none | .proj _ _ _ => none

/-- First-order `classRuleDatumOk` at the rule-less recursors' trie `trieR`. -/
def classRuleDatumOkFO (natOps : Bool) (trieR : FinalTrie md) (pw : PropWhen) (rP : Nat)
    (rest ty : Expr md) : SilentM md Unit :=
  if rP == 0 then .ok ()
  else
    match rest.lamPw with
    | some pwI => if pw == pwI then .ok () else .error ()
    | none =>
      if typeSortPWLocalFO ty == some pw then .ok ()
      else
        match inferFinal fastCheckFuel (mkFinalEnvAt0With natOps trieR) rP ty with
        | .error _ => .error ()
        | .ok tt =>
          match ensureSortFinal fastCheckFuel (mkFinalEnvAt0With natOps trieR) rP tt with
          | .error _ => .error ()
          | .ok v => if Level.zeronessOf v == pw then .ok () else .error ()

/-- First-order `rbs.all fun b => b.1.constsResolve env`, at the lookup of `trie`. -/
def ruleDomsResolveFO (trie : FinalTrie md) : List (Expr md × BinderMeta) → Bool
  | [] => true
  | b :: rest => constsResolveIdx trie 0 b.1 && ruleDomsResolveFO trie rest

/-- First-order `rbs.all fun b => b.2.pw == pw`. -/
def ruleDomsPwFO (pw : PropWhen) : List (Expr md × BinderMeta) → Bool
  | [] => true
  | b :: rest => pwEqFO b.2.pw pw && ruleDomsPwFO pw rest

/-- First-order `classRuleOk` at the plain walkers, `trieT` the constructors' environment's trie
and `trieR` the rule-less recursors'. -/
def classRuleOkFO (natOps : Bool) (trieT trieR : FinalTrie md) (cvR : ConstantVal md)
    (pw : PropWhen) (rP n : Nat) (gen : Expr md) : SilentM md (Expr md) :=
  if !(looseBVarsBoundedFO 0 gen && !hasFvarFO gen) then .error ()
  else if !exprAllLevelParamsDefinedFO cvR.levelParams gen then .error ()
  else if !constsResolveIdx trieR 0 gen then .error ()
  else
    match openLamsAtFvars rP gen 0 with
    | none => .error ()
    | some q =>
      match inferFinal fastCheckFuel (mkFinalEnvAt0With natOps trieR) rP q.2 with
      | .error _ => .error ()
      | .ok ty =>
        match classRuleDatumOkFO natOps trieR pw rP q.2 ty with
        | .error _ => .error ()
        | .ok _ =>
          match stripLamsFO n gen with
          | none => .error ()
          | some q' =>
            if !ruleDomsResolveFO trieT q'.1 then .error ()
            else if !ruleDomsPwFO pw q'.1 then .error ()
            else .ok gen

/-- First-order `classRulesOk`, the recursor calls named through `classRecOf recCls cvGs`. -/
def classRulesOkFO (natOps : Bool) (trieT trieR : FinalTrie md) (g : ClassGen md)
    (recCls : List Nat) (cvGs : List (ConstantVal md)) (cvR : ConstantVal md) (pw : PropWhen)
    (c : Nat) : List (ClassCtor md) → SilentM md (List (Expr md))
  | [] => .ok []
  | x :: xs =>
    match classGenRuleFO g recCls cvGs (levelParamsToLevels cvR.levelParams) c x with
    | none => .error ()
    | some gen =>
      match classRuleOkFO natOps trieT trieR cvR pw (g.nP + g.slots.length + x.nF)
          (g.nP + g.slots.length + x.nF) gen with
      | .error _ => .error ()
      | .ok r =>
        match classRulesOkFO natOps trieT trieR g recCls cvGs cvR pw c xs with
        | .error _ => .error ()
        | .ok rs => .ok (r :: rs)

/-- First-order `classRecsRulesOk`, the recursor calls named through `classRecOf recCls cvGs`. -/
def classRecsRulesOkFO (natOps : Bool) (trieT trieR : FinalTrie md) (g : ClassGen md)
    (recCls : List Nat) (cvGs : List (ConstantVal md)) (pw : PropWhen) :
    List (ConstantVal md) → List Nat →
      SilentM md (List (ConstantVal md × TargetMajor md × List (Expr md)))
  | cvG :: cvs, c :: cs =>
    match classRulesOkFO natOps trieT trieR g recCls cvGs cvG pw c (g.ctors.getD c []) with
    | .error _ => .error ()
    | .ok rhss =>
      match classRecsRulesOkFO natOps trieT trieR g recCls cvGs pw cvs cs with
      | .error _ => .error ()
      | .ok xs => .ok ((cvG, g.cls.getD c default, rhss) :: xs)
  | [], [] => .ok []
  | _ :: _, [] => .error ()
  | [], _ :: _ => .error ()

end Ix.Kernel

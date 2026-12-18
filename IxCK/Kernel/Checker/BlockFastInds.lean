module

public import IxCK.Kernel.Checker.NativeFast
public import IxCK.Kernel.Inductives.BlockGateLean

@[expose] public section

/-!
# First-order uniform installer: list helpers, the formers and the constructors

Concrete `SilentM md` copies of the uniform installer's former and constructor stages
(`checkBlockInds`, `checkBlockCtors`, `checkBlockIdxSorts`,
`IxCK/Kernel/Inductives/BlockInstall.lean`) for the circuit compiler: every checker operation
is a direct `CoreFinal` call at `fastCheckFuel` over the environment's trie, every bind is a
`match`, every list traversal a named recursion.  Each function is the monadic original at
`fastOpsSilentNat natOps fastCheckFuel false`; the equalities are in
`IxCK/Kernel/Verify/BlockFastInds.lean`.

In `SilentM` every refusal is the one error `.error ()`, so the members' parameter-domain
agreement (`checkBlockDomsAt`, which rejects) and the constructors' parameter pins
(`checkStructDomsAt`, which declines) are both `checkStructDomsAtFast`.
-/

namespace Ix.Kernel

variable {md : Mode}

/-! ## First-order list helpers -/

/-- First-order `xs.map Prod.fst`. -/
def listMapFst {α β : Type} : List (α × β) → List α
  | [] => []
  | p :: rest => p.1 :: listMapFst rest

/-- First-order `xs.map Prod.snd`. -/
def listMapSnd {α β : Type} : List (α × β) → List β
  | [] => []
  | p :: rest => p.2 :: listMapSnd rest

/-- `Level.isEquiv l .zero == some true`, without the `Option` comparison. -/
@[inline] def levelIsEquivZeroFO (l : Level) : Bool :=
  match Level.isEquiv l .zero with
  | some b => b
  | none => false

/-! ## Stage 1: the formers -/

/-- First-order `checkBlockTele` over `trie` (the environment's). -/
def checkBlockTeleFO (trie : FinalTrie md) (nP : Nat) (ms : MemberShape md) (natOps : Bool) :
    SilentM md (ConstantVal md × Level) :=
  match checkConstantValFast trie ms.cvT natOps with
  | .error _ => .error ()
  | .ok cvTa₀ =>
    match checkSumTeleFast trie ms.cvT (nP + ms.nIdx) cvTa₀ natOps with
    | .error _ => .error ()
    | .ok (cvTa, s) =>
      match stripPisFO (nP + ms.nIdx) cvTa.type with
      | none => .error ()
      | some (_, tbody) => if exprEqFO tbody (.sort s) then .ok (cvTa, s) else .error ()

/-- First-order `checkBlockTeles`. -/
def checkBlockTelesFO (trie : FinalTrie md) (nP : Nat) (natOps : Bool) :
    List (MemberShape md) → SilentM md (List (ConstantVal md × Level))
  | [] => .ok []
  | ms :: rest =>
    match checkBlockTeleFO trie nP ms natOps with
    | .error _ => .error ()
    | .ok r =>
      match checkBlockTelesFO trie nP natOps rest with
      | .error _ => .error ()
      | .ok rs => .ok (r :: rs)

/-- First-order `checkBlockAgree`. -/
def checkBlockAgreeFO (trie : FinalTrie md) (nP : Nat) (cvTa0 : ConstantVal md) (s0 : Level)
    (natOps : Bool) : List (ConstantVal md × Level) → SilentM md Unit
  | [] => .ok ()
  | (cvTa, s) :: rest =>
    match openPisAtFvarsFO nP cvTa0.type 0 with
    | none => .error ()
    | some tq0 =>
      match openPisAtFvarsFO nP cvTa.type 0 with
      | none => .error ()
      | some tq =>
        if !Nat.beq tq.1.length tq0.1.length then .error ()
        else
          match checkStructDomsAtFast trie 0 tq.1 (mapFvarTypeD tq0.1) natOps nP with
          | .error _ => .error ()
          | .ok _ =>
            match Level.isEquiv s s0 with
            | none => .error ()
            | some b =>
              if !b then .error ()
              else if !boolEqFO (levelIsEquivZeroFO s) (levelIsEquivZeroFO s0) then .error ()
              else checkBlockAgreeFO trie nP cvTa0 s0 natOps rest

/-- First-order `checkBlockInds`: the formers checked at `env`, agreed and consed. -/
def checkBlockIndsFO (env : Env md) (p : BlockParts md) (isRec : Bool) (natOps : Bool) :
    SilentM md (Env md × List (ConstantVal md) × BlockShape md) :=
  match p.members with
  | [] => .error ()
  | ms0 :: rest =>
    let trie := mkTrieOfEnv env
    match checkBlockTeleFO trie p.nP ms0 natOps with
    | .error _ => .error ()
    | .ok (cvTa0, s0) =>
      match checkBlockTelesFO trie p.nP natOps rest with
      | .error _ => .error ()
      | .ok cvs =>
        match checkBlockAgreeFO trie p.nP cvTa0 s0 natOps cvs with
        | .error _ => .error ()
        | .ok _ =>
          let p₁ := p.toBlockShape.withSorts s0 (s0 :: listMapSnd cvs)
          let cvTas := cvTa0 :: listMapFst cvs
          .ok (consBlockInds p₁ isRec cvTas 0 env, cvTas, p₁)

/-! ## Stage 1b: the constructors -/

/-- First-order `checkDeclCtor` over `(trie₀, trie)`: `checkSumCtorFast` without the
field-domain normalisation. -/
def checkDeclCtorFO (trie₀ trie : FinalTrie md) (T : Key md) (lps : List LevelParam)
    (nP nIdx : Nat) (resSort : Level) (isProp large : Bool) (cvC : ConstantVal md) (nF : Nat)
    (cvTa : ConstantVal md) (natOps : Bool) : SilentM md (ConstantVal md × List Level) :=
  match checkConstantValFast trie cvC natOps with
  | .error _ => .error ()
  | .ok cvCa =>
    match stripPisFO (nP + nF) cvCa.type with
    | none => .error ()
    | some (_, cbody) =>
      if !structCtorResidOkFO T lps nP nF nIdx cbody then .error ()
      else
        match openPisAtFvarsFO nP cvCa.type 0 with
        | none => .error ()
        | some cq =>
          match openPisAtFvarsFO nP cvTa.type 0 with
          | none => .error ()
          | some tq =>
            match checkStructDomsAtFast trie 0 cq.1 (mapFvarTypeD tq.1) natOps nP with
            | .error _ => .error ()
            | .ok _ =>
              match openPisAtFvarsFO nF cq.2 nP with
              | none => .error ()
              | some xq =>
                let rArgs := xq.2.getAppArgsFast
                if !(exprEqFO xq.2.getAppFn (Expr.const T (levelParamsToLevels lps)) &&
                    exprListEqFO (rArgs.take nP) cq.1 &&
                    Nat.beq rArgs.length (nP + nIdx)) then .error ()
                else if !allFvarTypeDResolveIdx trie₀ xq.1 then .error ()
                else if !allExprResolveIdx trie₀ (rArgs.drop nP) then .error ()
                else
                  match checkStructFieldSortsIFast trie isProp large resSort nP xq.1
                      (rArgs.drop nP) natOps nF with
                  | .error _ => .error ()
                  | .ok sorts => .ok (cvCa, sorts)

/-- First-order `checkDeclCtors`. -/
def checkDeclCtorsFO (trie₀ trie : FinalTrie md) (T : Key md) (lps : List LevelParam)
    (nP nIdx : Nat) (resSort : Level) (isProp large : Bool) (cvTa : ConstantVal md)
    (natOps : Bool) :
    List (ConstantVal md × Nat) → SilentM md (List (ConstantVal md × Nat) × List (List Level))
  | [] => .ok ([], [])
  | c :: cs =>
    match checkDeclCtorFO trie₀ trie T lps nP nIdx resSort isProp large c.1 c.2 cvTa natOps with
    | .error _ => .error ()
    | .ok (cvCa, sorts) =>
      match checkDeclCtorsFO trie₀ trie T lps nP nIdx resSort isProp large cvTa natOps cs with
      | .error _ => .error ()
      | .ok (rest, srest) => .ok ((cvCa, c.2) :: rest, sorts :: srest)

/-- First-order `checkBlockCtors` over `(trie₀, trie)`. -/
def checkBlockCtorsFO (trie₀ trie : FinalTrie md) (p : BlockShape md) (natOps : Bool) :
    List (MemberShape md × ConstantVal md) →
      SilentM md (List (List (ConstantVal md × Nat)) × List (List (List Level)))
  | [] => .ok ([], [])
  | (ms, cvTa) :: rest =>
    match checkDeclCtorsFO trie₀ trie ms.cvT.name p.lps p.nP ms.nIdx p.resSort p.isProp p.large
        cvTa natOps ms.ctors with
    | .error _ => .error ()
    | .ok (ctorsA, sortss) =>
      match checkBlockCtorsFO trie₀ trie p natOps rest with
      | .error _ => .error ()
      | .ok (restC, restS) => .ok (ctorsA :: restC, sortss :: restS)

/-! ## Stage 2: the index sorts -/

/-- First-order `checkBlockIdxSorts` over `trie` (the formers' environment's). -/
def checkBlockIdxSortsFO (trie : FinalTrie md) (p : BlockShape md) (natOps : Bool) :
    List (MemberShape md × ConstantVal md) → SilentM md (List (List Level))
  | [] => .ok []
  | (ms, cvTa) :: rest =>
    match openPisAtFvarsFO (p.nP + ms.nIdx) cvTa.type 0 with
    | none => .error ()
    | some tq =>
      match checkStructFieldSortsIFast trie true false p.resSort p.nP (tq.1.drop p.nP) []
          natOps ms.nIdx with
      | .error _ => .error ()
      | .ok isorts =>
        match checkBlockIdxSortsFO trie p natOps rest with
        | .error _ => .error ()
        | .ok rest' => .ok (isorts :: rest')

end Ix.Kernel

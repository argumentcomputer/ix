module

public import IxCK.Kernel.Checker.BlockFastPos
public import IxCK.Kernel.Checker.Indexed

@[expose] public section

/-!
# First-order uniform installer: the entry

`checkBlockFO` is `checkBlock recs? (fastOpsSilentNat natOps fastCheckFuel false)` (the gated
uniform installer, `IxCK/Kernel/Inductives/BlockGateLean.lean`) with `checkBlockGated`,
`checkBlockPass` and `checkBlockTail` unfolded into one `match` chain over `SilentM md`, so that
every stage sits at its position.  The declaration gates (`gateDeclaredFO`, `gateRawRecFO`,
`blockRawRecFO`) are first-order copies here; the formers, constructors and index sorts run
their first-order copies (`IxCK/Kernel/Checker/BlockFastInds.lean`), and so do the walk's
context, the classes (`IxCK/Kernel/Checker/BlockFastClasses.lean`), positivity and the seeds
(`IxCK/Kernel/Checker/BlockFastPos.lean`), the stored recursors, the rule cons, the tables and
the installed-former check (`IxCK/Kernel/Checker/BlockFastTail.lean`); the pass gate and the
recursor check run the monadic code at `blockFastOps natOps`.
-/

namespace Ix.Kernel

variable {md : Mode}

/-- The checker operations the uniform installer's first-order copy agrees with. -/
abbrev blockFastOps (natOps : Bool) : CheckerOps md (SilentM md) :=
  fastOpsSilentNat natOps fastCheckFuel false

/-- First-order `xs.Nodup` on keys. -/
def keyListNodupFO : List (Key md) → Bool
  | [] => true
  | k :: ks => !keyListContainsFO ks k && keyListNodupFO ks

/-- First-order `cs.map (·.1.name)`. -/
def ctorNamesOfFO : List (ConstantVal md × Nat) → List (Key md)
  | [] => []
  | c :: rest => c.1.name :: ctorNamesOfFO rest

/-- First-order `p.allCtors.map (·.1.name)`. -/
def ctorNamesFO : List (MemberShape md) → List (Key md)
  | [] => []
  | ms :: rest => ctorNamesOfFO ms.ctors ++ ctorNamesFO rest

/-- First-order `gateDeclared`: G2 on the declared constructor types, then the syntactic
parameter reading on the first former's type and the constructor types. -/
def gateDeclaredFO (p₀ : BlockParts md) : SilentM md Unit :=
  let ctorTys := ctorTypesFO p₀.members
  match Inductives.Gate.uniformOccs (memberNamesFO p₀.members) (blockLpsFO p₀.members).length
      p₀.nP ctorTys with
  | .ok =>
    match p₀.members with
    | [] => .error ()
    | ms0 :: _ =>
      match Inductives.Gate.paramsSyntactic p₀.nP ms0.cvT.type ctorTys with
      | .ok => .ok ()
      | _ => .error ()
  | _ => .error ()

/-- First-order `gateRawRec`: the installer's `is_rec` against Lean's. -/
def gateRawRecFO (p₀ : BlockParts md) (isRec : Bool) : SilentM md Unit :=
  if isRec == Inductives.Gate.rawIsRec (memberNamesFO p₀.members) (ctorTypesFO p₀.members) then
    .ok ()
  else .error ()

/-- First-order `cs.any fun c => c.1.type.piDomsMentionAny names`. -/
def rawRecCtorsFO (names : List (Key md)) : List (ConstantVal md × Nat) → Bool
  | [] => false
  | c :: rest => c.1.type.piDomsMentionAny names || rawRecCtorsFO names rest

/-- First-order `ms.any fun m => m.ctors.any fun c => c.1.type.piDomsMentionAny names`. -/
def rawRecMembersFO (names : List (Key md)) : List (MemberShape md) → Bool
  | [] => false
  | m :: rest => rawRecCtorsFO names m.ctors || rawRecMembersFO names rest

/-- First-order `blockRawRec`. -/
def blockRawRecFO (p : BlockParts md) : Bool :=
  rawRecMembersFO (memberNamesFO p.members) p.members

/-- First-order `checkBlockGated (leanGate recs?) (blockFastOps natOps) env block p₀`. -/
def checkBlockFO (recs? : Option (BlockRecords md)) (natOps : Bool) (env : Env md)
    (block : List (ConstantInfo md)) (p₀ : BlockParts md) : SilentM md (Env md) :=
  if !(keyListNodupFO (ctorNamesFO p₀.members) && keyListNodupFO (memberNamesFO p₀.members)) then
    .error ()
  else
  match gateDeclaredFO p₀ with
  | .error _ => .error ()
  | .ok _ =>
  let isRec := blockRawRecFO p₀
  match gateRawRecFO p₀ isRec with
  | .error _ => .error ()
  | .ok _ =>
  -- the pass
  match checkBlockIndsFO env p₀ isRec natOps with
  | .error _ => .error ()
  | .ok (env₁, cvTas, p₁) =>
  let pC := p₀.complete p₁
  let trie₁ := mkTrieOfEnv env₁
  match checkBlockCtorsFO trie₁ trie₁ pC.toBlockShape natOps (pC.members.zip cvTas) with
  | .error _ => .error ()
  | .ok (ctorsAs, sortsss) =>
  match blockNestCtxFO trie₁ pC.toBlockShape cvTas with
  | .error _ => .error ()
  | .ok (cf, holes) =>
  match checkBlockClassesFO trie₁ pC.toBlockShape cf.params ctorsAs natOps with
  | .error _ => .error ()
  | .ok (rd, Ms) =>
  match checkBlockPositivityFO trie₁ natOps pC cvTas ctorsAs with
  | .error _ => .error ()
  | .ok (kinds, nfs, pos) =>
  match nestSeedsFO cf natOps (classSeedsFO cf holes Ms) pos with
  | .error _ => .error ()
  | .ok st =>
  let q : BlockPass md (Env md) :=
    ⟨env₁, cvTas, pC, ctorsAs, sortsss, kinds, nfs, cf.params, rd, Ms, st.ctorNfs⟩
  match gatePass recs? (blockFastOps natOps) block q with
  | .error _ => .error ()
  | .ok _ =>
  -- the tail
  let p := q.p
  match checkBlockIdxSortsFO trie₁ p.toBlockShape natOps (p.members.zip q.cvTas) with
  | .error _ => .error ()
  | .ok _ =>
  let env₂ := consBlockCtors p.nP q.ctorsAs q.env₁
  match checkBlockRec (blockFastOps natOps) env₂ p (blockNestedBit p.toBlockShape q.kinds)
      q.params q.tbl.toList q.rd q.cls block q.cvTas with
  | .error _ => .error ()
  | .ok out =>
  let trie₂ := mkTrieOfEnv env₂
  match checkStoredRecsFO trie₂ p.toBlockShape q.rd block out with
  | .error _ => .error ()
  | .ok out' =>
  match checkTgtRulesFireFO trie₂ p.toBlockShape 0 out' with
  | .error _ => .error ()
  | .ok _ =>
  let env₃ := consBlockRecsTFO trie₂ p.toBlockShape 0 out' env₂
  match checkBlockTablesFO (blockLpsFO p.members) p.nP
      (p.members.zip (q.ctorsAs.zip (q.sortsss.zip p.memberSorts))) env₃ with
  | .error _ => .error ()
  | .ok env' =>
  match gateInstalledFO p.toBlockShape (mkTrieOfEnv env') with
  | .error _ => .error ()
  | .ok _ => .ok env'

end Ix.Kernel

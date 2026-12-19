module

public import IxCK.Kernel.Inductives.Positivity

@[expose] public section

/-!
# The k-ary block: record and recogniser (`BlockParts`)

Ported from `con-leche` `7efab4142:ConLeche/Kernel/Inductives/BlockParts.lean`,
adapted to IxCK's `Mode`-indexed `Key md`, `LevelParam`, and Gate G1 / syntactic parameter guards:
* `RecShape md` preserves the stream's full `List (RecRule md)` (for Gate G1 & G6).
* `blockCounts?` enforces syntactic leading parameters (`ind_defhead_param_bad`): even a def-headed
  former must expose `nP` syntactic leading `∀` binders (`cvT.type.stripPis nPd`).
* Mode-polymorphic (`Key md`, zero `.str` name assumptions).
-/

set_option linter.unusedSimpArgs false

namespace Ix.Kernel

/-- One member of a uniform inductive block. -/
structure MemberShape (md : Mode) where
  cvT : ConstantVal md
  nIdx : Nat
  ctors : List (ConstantVal md × Nat)
  deriving Repr, Inhabited

/-- One recursor of a block as carried by the stream (preserving full `rules`
for Gate G1 field pins, Gate G6 comparison, and `#645` bare-rec check). -/
structure RecShape (md : Mode) where
  cvR : ConstantVal md
  rP : Nat
  mI : Nat
  tgt : Nat
  rules : List (RecRule md)
  deriving Repr, Inhabited

namespace RecShape

def rhss (rc : RecShape md) : List (Expr md) := rc.rules.map RecRule.rhs

end RecShape

/-- The parsed shape of a `k`-member uniform inductive block. -/
structure BlockShape (md : Mode) where
  members : List (MemberShape md)
  recs : List (RecShape md)
  nP : Nat
  elim : LevelParam
  resSort : Level
  large : Bool
  isProp : Bool
  deriving Repr, Inhabited

/-- Count constructors across members (structurally recursive so 1-member simplifies). -/
def numCtorsOf : List (MemberShape md) → Nat
  | [] => 0
  | ms :: rest => ms.ctors.length + numCtorsOf rest

namespace BlockShape

def k (p : BlockShape md) : Nat := p.members.length
def numCtors (p : BlockShape md) : Nat := numCtorsOf p.members
def offs (p : BlockShape md) (m : Nat) : Nat := numCtorsOf (p.members.take m)
def memberNames (p : BlockShape md) : List (Key md) := p.members.map (·.cvT.name)
def nIdxs (p : BlockShape md) : List Nat := p.members.map (·.nIdx)
def lps (p : BlockShape md) : List LevelParam :=
  (p.members.head?.map (·.cvT.levelParams)).getD []
def allCtors (p : BlockShape md) : List (ConstantVal md × Nat) :=
  (p.members.map (·.ctors)).flatten
def recTgtAt (p : BlockShape md) (r : Nat) : Nat := (p.recs.getD r default).tgt
def rulePrefixAt (p : BlockShape md) (r : Nat) : Nat := (p.recs.getD r default).rP
def majorIdxAt (p : BlockShape md) (r : Nat) : Nat := (p.recs.getD r default).mI

def withSort (p : BlockShape md) (s : Level) : BlockShape md :=
  { p with resSort := s, isProp := Level.isZero s }

@[simp] theorem withSort_members (p : BlockShape md) (s : Level) :
    (p.withSort s).members = p.members := rfl
@[simp] theorem withSort_recs (p : BlockShape md) (s : Level) :
    (p.withSort s).recs = p.recs := rfl
@[simp] theorem withSort_nP (p : BlockShape md) (s : Level) :
    (p.withSort s).nP = p.nP := rfl
@[simp] theorem withSort_elim (p : BlockShape md) (s : Level) :
    (p.withSort s).elim = p.elim := rfl
@[simp] theorem withSort_resSort (p : BlockShape md) (s : Level) :
    (p.withSort s).resSort = s := rfl
@[simp] theorem withSort_large (p : BlockShape md) (s : Level) :
    (p.withSort s).large = p.large := rfl
@[simp] theorem withSort_isProp (p : BlockShape md) (s : Level) :
    (p.withSort s).isProp = (Level.isEquiv s .zero == some true) :=
  (Level.isEquiv_zero_beq_true s).symm
@[simp] theorem withSort_k (p : BlockShape md) (s : Level) : (p.withSort s).k = p.k := rfl
@[simp] theorem withSort_numCtors (p : BlockShape md) (s : Level) :
    (p.withSort s).numCtors = p.numCtors := rfl
@[simp] theorem withSort_memberNames (p : BlockShape md) (s : Level) :
    (p.withSort s).memberNames = p.memberNames := rfl
@[simp] theorem withSort_nIdxs (p : BlockShape md) (s : Level) :
    (p.withSort s).nIdxs = p.nIdxs := rfl
@[simp] theorem withSort_lps (p : BlockShape md) (s : Level) :
    (p.withSort s).lps = p.lps := rfl
@[simp] theorem withSort_allCtors (p : BlockShape md) (s : Level) :
    (p.withSort s).allCtors = p.allCtors := rfl

def nestCtx (p : BlockShape md) (params : List (Expr md))
    (find? : Key md → Option (ConstantInfo md)) : NestCtx md :=
  ⟨p.memberNames, p.lps, p.nP, p.nIdxs, params, p.resSort, find?⟩

end BlockShape

/-- Wrapper matching `BlockParts` in `con-leche` (keeps `complete` clean for proofs). -/
structure BlockParts (md : Mode) extends BlockShape md where
  deriving Repr, Inhabited

def BlockParts.complete (_p₀ : BlockParts md) (p₁ : BlockShape md) : BlockParts md :=
  ⟨p₁⟩

/-! ## The block splitter and recogniser -/

/-- Split an inductive block into `(formers, constructors, recursors)`.
Returns `none` if any unexpected constant kind occurs or order is invalid. -/
def blockSplit :
    List (ConstantInfo md) →
      Option (List (ConstantVal md) × List (ConstantVal md × Nat × Nat) ×
        List (ConstantVal md × Nat × Nat × List (RecRule md)))
  | [] => some ([], [], [])
  | .indInfo cv _ :: rest => do
    let (ts, cs, rs) ← blockSplit rest
    pure (cv :: ts, cs, rs)
  | .ctorInfo cv nP nF :: rest => do
    let (ts, cs, rs) ← blockSplit rest
    pure (ts, (cv, nP, nF) :: cs, rs)
  | .recInfo cv mI rP rules :: rest => do
    let (ts, cs, rs) ← blockSplit rest
    pure (ts, cs, (cv, mI, rP, rules) :: rs)
  | _ :: _ => none

/-- The member whose type former recursor `ty` eliminates at binder `mI`
(`names.length` when the major is an outside container inductive). -/
def recTargetOf (names : List (Key md)) (mI : Nat) (ty : Expr md) : Nat :=
  match ty.stripPis mI with
  | some (_, .forallE dom _ _) =>
    (match dom.getAppFn with
     | .const n _ => names.findIdx? (· == n)
     | _ => none).getD names.length
  | _ => names.length

/-- Read one member's `(nP, nIdx)`.
Enforces syntactic leading parameters (`ind_defhead_param_bad`): even when a former's index
telescope is behind a definition, its first `nPd` parameter binders MUST be
syntactic `∀` binders (`cvT.type.stripPis nPd = some _`). -/
def blockCounts? (nPd k nC nR : Nat) (cvT : ConstantVal md) (r : Option (Nat × Nat)) :
    Option (Nat × Nat) :=
  if (cvT.type.stripPis nPd).isNone then none
  else
    match cvT.type.piBinders with
    | (bs, .sort _) => if nPd ≤ bs.length then some (nPd, bs.length - nPd) else none
    | _ =>
      match r with
      | none => none
      | some (mI, rP) =>
        if rP < nC + k || mI < rP then none
        else if rP - (nC + k) == nPd then some (nPd, mI - rP)
        else if k < nR && nPd + nR + nC ≤ rP then some (nPd, mI - rP)
        else none

/-- The member a constructor belongs to (by its result head at block levels). -/
def ctorMember? (names : List (Key md)) (lps : List LevelParam) (nP : Nat)
    (c : ConstantVal md × Nat) : Option Nat :=
  match c.1.type.stripPis (nP + c.2) with
  | some (_, cbody) => memberIdxAt? names (lps.map .param) cbody.getAppFn
  | none => none

/-- Group constructors by member in block order. -/
def blockGroups (names : List (Key md)) (lps : List LevelParam) (nP k : Nat)
    (cs : List (ConstantVal md × Nat)) : List (List (ConstantVal md × Nat)) :=
  if k == 1 then [cs]
  else (List.range k).map fun m => cs.filter fun c => ctorMember? names lps nP c == some m

/-- Level-parameter pin across every recursor record of the block. -/
def blockRecLpsOk (p : BlockShape md) : Bool :=
  p.recs.all fun rc =>
    if p.large then rc.cvR.levelParams == p.elim :: p.lps
    else rc.cvR.levelParams == p.lps

/-- Keys that no recursor may collide with (basis pins, literal-guard slots,
certified Nat ops). -/
def reservedRecKey (k : Key md) : Bool :=
  reservedBasisNames.contains k ||
  natOpNames.contains k ||
  natDivModNames.contains k ||
  k == boolName || k == boolTrueName || k == boolFalseName ||
  k == stringName || k == stringOfListName ||
  k == listName || k == listNilName || k == listConsName ||
  k == charName || k == charOfNatName

def blockRecNamesUnreserved (p : BlockShape md) : Bool :=
  p.recs.all fun rc => reservedRecKey rc.cvR.name == false

/-- Read each member's index count in block order. -/
def blockMemberCounts? (nPd k nC : Nat) (names : List (Key md))
    (rs : List (ConstantVal md × Nat × Nat × List (RecRule md))) :
    Nat → List (ConstantVal md) → Option (List Nat)
  | _, [] => some []
  | m, cvT :: ts =>
    let r := (rs.find? fun q => recTargetOf names q.2.1 q.1.type == m).map
      fun q => (q.2.1, q.2.2.1)
    match blockCounts? nPd k nC rs.length cvT r with
    | some c => (blockMemberCounts? nPd k nC names rs (m + 1) ts).map fun ns => c.2 :: ns
    | none => none

/-- Parse an `.indDecl` block into its `BlockShape md`.
Returns `none` only if the block fails basic structural recognition (wrong
constant kinds, empty formers/recursors, reserved names, mismatched `nP` or
`lps`, or a def-headed former missing `nP` syntactic parameter binders). -/
def blockShape? (nPd : Nat) (block : List (ConstantInfo md)) : Option (BlockShape md) :=
  match blockSplit block with
  | some (cvTs, cs, rs) =>
    match cvTs, rs with
    | cvT0 :: _, (cvR0, _, _, _) :: _ =>
      let lps := cvT0.levelParams
      let names := cvTs.map (·.name)
      let k := cvTs.length
      match blockMemberCounts? nPd k cs.length names rs 0 cvTs with
      | none => none
      | some nIdxs =>
        let nP := nPd
        if (cvTs.all fun c => reservedBasisNames.contains c.name == false) &&
            (rs.all fun r => reservedBasisNames.contains r.1.name == false) &&
            (cvTs.all fun c => c.levelParams == lps) &&
            cs.all (fun c => c.2.1 == nP && c.1.levelParams == lps &&
              reservedBasisNames.contains c.1.name == false) then
          let s : Level := match cvT0.type.stripPis (nP + nIdxs.headD 0) with
            | some (_, .sort s) => s
            | _ => .zero
          let isProp := Level.isZero s
          let ctors : List (ConstantVal md × Nat) :=
            cs.map fun (c : ConstantVal md × Nat × Nat) => (c.1, c.2.2)
          let groups := blockGroups names lps nP k ctors
          let members := ((cvTs.zip nIdxs).zip groups).map
            fun (a : (ConstantVal md × Nat) × List (ConstantVal md × Nat)) =>
              (⟨a.1.1, a.1.2, a.2⟩ : MemberShape md)
          let recsL := rs.map
            fun (r : ConstantVal md × Nat × Nat × List (RecRule md)) =>
              (⟨r.1, r.2.2.1, r.2.1, recTargetOf names r.2.1 r.1.type, r.2.2.2⟩ : RecShape md)
          let large? : Option LevelParam :=
            match cvR0.levelParams with
            | elim :: relps => if relps == lps && !lps.contains elim then some elim else none
            | [] => none
          match large? with
          | some elim => some ⟨members, recsL, nP, elim, s, true, isProp⟩
          | none => some ⟨members, recsL, nP, 0, s, false, isProp⟩
        else none
    | _, _ => none
  | none => none

/-- Recognise a block for the uniform inductive installer. -/
def blockParts? (nPd : Nat) (block : List (ConstantInfo md)) : Option (BlockParts md) :=
  (blockShape? nPd block).map BlockParts.mk

end Ix.Kernel

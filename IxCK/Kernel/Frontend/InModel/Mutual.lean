module

public import IxCK.Kernel.Frontend.InModel.Kit
public import IxCK.Kernel.Frontend.ProjRec

@[expose] public section

/-!
# In-process models of a MUTUAL inductive block (task #200, B1: index-free)

lean-inductive-models' mutual rung (`Mutual.lean` there), on
`Ix.Kernel.Expr`, without the tool: a mutual block `T_1 … T_k` over one
parameter telescope `p⃗` becomes

* a **tag** enumeration `T_1._model._impl.tag : ∀ p⃗, Type` with one
  constructor `tag.m p⃗` per member (B2 puts the member's index
  telescope on it);
* an **auxiliary family** `T_1._model._impl.aux : ∀ p⃗ (t : tag p⃗), Sort u`
  — one indexed recursive family; member `m`'s constructor `C` becomes
  `aux.m.C : ∀ p⃗ f⃗', aux p⃗ (tag.m p⃗)` with every field `T_{m'} p⃗`
  rewritten to `aux p⃗ (tag.m' p⃗)` (`specFam`) — under a REFLEXIVE
  field's own binders too, `∀ a⃗, T_{m'} p⃗ e⃗` becoming
  `∀ a⃗, aux p⃗ (tag.m' p⃗ e⃗)` — and the recursor is the kernel-shape
  one with inductive hypotheses (`Kit.recTy`, the fixpoint route's
  generators: a reflexive field's hypothesis is `∀ a⃗, Mot … (f a⃗)`);
* the **public slots** the modeled install consumes
  (`IxCK/Kernel/Inductives/Modeled.lean`): `T_m._model := λ p⃗, aux p⃗ (tag.m p⃗)`,
  `C._model := λ p⃗ f⃗, aux.m.C p⃗ f⃗`, and
  `T_m.rec._model := λ p⃗ M⃗ S⃗ t, aux.rec p⃗ Mot S⃗ (tag.m p⃗) t` with
  `Mot i s := tag.rec p⃗ (λ i', aux p⃗ i' → Sort ℓ) M⃗ i s` — the
  minors pass through unchanged (`Mot (tag.m p⃗) ≡ M_m` by δι), so
  every `iota_j` theorem holds by `Eq.refl`;
* for a structure-like non-`Prop` member, `T_m._model.proj_i` (the
  recursor at a constant motive, the other motives `PUnit`) and
  `proj_i.iota` (by `Eq.refl`: the projection reduces on the modeled
  constructor by δι) — consumed only through the `Eq` level the
  projection rewrite reads (`IxCK/Kernel/Frontend/ProjRec.lean`).

The two generated blocks are ordinary inductive records: the tag is
the direct sum route's, the auxiliary family the direct fixpoint
route's (task #188, at indices).  Every record below is checked by the
fold as a stream declaration; a wrong one rejects or declines, never
accepts.  Declines (`.error`) name the residual: nested members (B3),
a field mentioning the block other than as a member application under
the field's own block-free binders (a nested or non-positive
occurrence), a `Prop` block with a large eliminator (the auxiliary
family has ≥ 2 constructors, so it eliminates into `Prop` only).

**Recursive fields are Lean's**: Lean's
kernel tests positivity after whnf, so a field whose member occurrence a
reducible alias hides (`Id' B` with `Id' α := α`) is recursive and its
minor premise carries a hypothesis. The rung reads such fields off the
first recursor's minor premises (`minorIH?`) and builds the auxiliary
constructor and the iota hypotheses over the normal form the hypothesis
names (`MCtor.nty`); the public models keep the declared types.

**Reflexive members are this rung's** (2026-09-21).  The export's
`isReflexive` flag used to be a decline here, a shortcut of the port:
lean-inductive-models never looked at the flag — it handed the
auxiliary family to Lean's kernel, which minted the recursor with the
reflexive hypotheses itself — and the port's private recursor
generator (`Kit.lean`) had no field telescopes.  It now emits the
fixpoint route's own generators (`structRecTyR`/`structRecRhsR`), and
the iota theorems pass `λ a⃗, T_{m'}.rec._model p⃗ M⃗ S⃗ e⃗(a⃗) (f a⃗)` at
a reflexive field.  The block this declined was the checker's own
rules tier (`Ix.Kernel.Rules.Red`, whose premises are guarded,
`(g = .full → Infer …)`), i.e. the self-check (`scripts/selfcheck.sh`).

**Members' parameter telescopes and sorts are NOT compared here**
(task #218).  Official compares the members' parameter domains with
`is_def_eq` and their sorts with `is_equivalent`; the modeller runs
before any environment exists, so it builds the tag and the auxiliary
family over the FIRST member's telescope and sort (`overFirstParams`
on every generated constructor) and emits the public slots at each
member's own declared type.  The fold's typing of those slots is
official's check: `T_m._model := λ p⃗_m ı⃗, aux p⃗ (tag.m p⃗ ı⃗)` applies
`aux` (the first's domains) to variables bound at `T_m`'s domains, and
its declared residual `Sort u_m` must match the value's `Sort u_1`.  A
genuinely different telescope or sort makes that record ill-typed and
the fold rejects it (exit 1, as official does) — by the user's ruling
the modeller may be "yolo-like"; invalid input is caught in the
checked code.
-/

namespace Ix.Kernel.Frontend.InModel

open Ix.Kernel

/-- One inductive type of a parsed block, with the export's shape data. -/
structure IndTypeRec (md : Mode) where
  cv : ConstantVal md
  nP : Nat
  nIdx : Nat
  ctors : List (Key md)
  isRec : Bool
  isReflexive : Bool
  numNested : Nat
  deriving DecidableEq, Repr, Inhabited

/-- One constructor of a parsed block. -/
structure IndCtorRec (md : Mode) where
  cv : ConstantVal md
  nP : Nat
  nF : Nat
  deriving DecidableEq, Repr, Inhabited

/-- One recursor of a parsed block (`numParams`, `numMotives`,
`numMinors`, `numIndices` as exported). -/
structure IndRecRec (md : Mode) where
  cv : ConstantVal md
  nP : Nat
  nM : Nat
  nm : Nat
  nI : Nat
  rules : List (RecRule md)
  deriving DecidableEq, Repr, Inhabited

/-- A parsed inductive block. -/
structure BlockRec (md : Mode) where
  types : List (IndTypeRec md)
  ctors : List (IndCtorRec md)
  recs : List (IndRecRec md)
  deriving DecidableEq, Repr, Inhabited

/-- What the generator reads besides the block: the declared types of
the constants so far, and the definitional heights. -/
structure Ctx (md : Mode) where
  tbl : ConstTable md
  heights : Key md → Nat
  /-- the parsed inductive blocks so far, by member type name (the
  nested rung reads a container's shape off it) -/
  blocks : Key md → Option (BlockRec md) := fun _ => none
  /-- the definitions so far, by name: level parameters and value (a former
  declared at a definition is read at its unfolding, `formerTele`) -/
  values : ConstTable md := fun _ => none

/-- The definition values a front end gives the modeller (`Ctx.values`): its own
table's, except at a derived key (a generated record's name), which no former is
declared at. -/
def valuesOff (vals : ConstTable md) : ConstTable md := fun n =>
  match n with
  | .aux _ _ => none
  | n => vals n

/-- A constructor of member `m`, classified: its record, its recursive
field positions with the target member of each. -/
structure MCtor (md : Mode) where
  m : Nat
  /-- its position among member `m`'s constructors -/
  j : Nat
  c : IndCtorRec md
  recFields : List (Nat × Nat)
  /-- the constructor's type with each recursive field Lean recognises only
  after whnf (`minorIH?`) at its normal form `T_{m'} p⃗ e⃗`: the auxiliary
  constructor and the iota hypotheses are built over it; the public models
  keep the declared type (definitionally equal) -/
  nty : Expr md
  deriving Repr, Inhabited

/-- Replace the domain of the `n`-th leading `∀` binder. -/
def replacePiDomAt : Nat → Expr md → Expr md → Option (Expr md)
  | 0, .forallE _ b mt, d => some (.forallE d b mt)
  | n + 1, .forallE t b mt, d => (replacePiDomAt n b d).map (.forallE t · mt)
  | _, _, _ => none

/-- No loose `bvar` in `[lo, lo + n)`: the `lowerBVars`/`liftLooseBVars`
roundtrip (`IxCK/Kernel/ExprOps.lean`). -/
def noBVarsIn (e : Expr md) (lo n : Nat) : Bool :=
  (e.lowerBVars n lo).liftLooseBVars n lo == e

/-- **Lean's own verdict on a constructor field** (Lean's kernel tests
positivity after whnf, so a recursive occurrence behind a reducible alias,
`Id' B`, is one; `mk_rec_infos` then gives it an inductive hypothesis).
`minor` is the constructor's minor premise in the block's first recursor
(at its binder: the parameters, the `k` motives and the `J` earlier minors
above it), `∀ f⃗ ih⃗, motive …`: if one hypothesis is `motive_{m'} e⃗ f_i`
(a finitary one, no telescope), field `i` is recursive into member `m'`,
and its index expressions `e⃗` are returned at the field's frame (the
parameters and the `i` earlier fields), or none if they mention anything
else. -/
def minorIH? (k J nF i : Nat) (minor : Expr md) : Option (Nat × List (Expr md)) :=
  let (bs, _) := minor.piBinders
  if bs.length < nF || i ≥ nF then none else
  (bs.drop nF).zipIdx.findSome? fun ((ty, _), k') =>
    let (tele, body) := ty.piBinders
    if !tele.isEmpty then none else
    match body.getAppFn, body.getAppArgs.getLast? with
    | .bvar mv, some (.bvar fv) =>
      if fv != k' + (nF - 1 - i) then none
      else if mv < k' + nF + J || mv ≥ k' + nF + J + k then none
      else
        let m' := k - 1 - (mv - k' - nF - J)
        let idx := body.getAppArgs.take (body.getAppArgs.length - 1)
        -- the index expressions mention neither a hypothesis, nor field `i`
        -- or a later one, nor a motive or minor
        if idx.all fun e => noBVarsIn e 0 (k' + nF - i) && noBVarsIn e (k' + nF) (k + J) then
          some (m', idx.map fun e =>
            ((e.lowerBVars k' 0).lowerBVars (nF - i) 0).lowerBVars (k + J) i)
        else none
    | _, _ => none

/-- Is `e` member `m'` of the block applied to the parameter variables
(`o` binders below the parameter frame) and `nIdx_{m'}` index
expressions?  Returns the member. -/
def memberApp? (members : List (Key md × Nat × Nat)) (lps : List LevelParam) (nP o : Nat)
    (e : Expr md) : Option Nat :=
  match e.getAppFn with
  | .const x us =>
    match members.find? (·.1 == x) with
    | some (_, m', nIdx) =>
      let args := e.getAppArgs
      if us == lps.map .param && args.length == nP + nIdx && args.take nP == varsAt o nP
      then some m' else none
    | none => none
  | _ => none

/-- Classify one constructor's fields: each domain is ordinary (no
member mentioned, or none once its member applications are rewritten into
the auxiliary family, `specFam`: an occurrence that whnf may remove, which
the fold's install of the auxiliary family decides) or, under its own
`∀`-telescope whose domains do not
mention the block (empty at a finitary field), exactly a member at the
parameters and some index expressions (`∀ a⃗, T_{m'} p⃗ e⃗`) — official
`check_positivity`'s telescope walk, syntactically; anything else is
not this rung's (nested, non-positive).  `members` lists
`(T, m, nIdx)`.  A recursive field is recorded by position and target
member; its telescope is read off the constructor's type again where it
is needed (`structFieldTeleOf`, the iota right-hand sides).  A field that
is not syntactically a member application but that Lean's recursor gives
an inductive hypothesis (`minorIH?`: a member behind a reducible alias,
which Lean's kernel sees after whnf) is recursive too, at the normal form
the hypothesis names (`MCtor.nty`). -/
def classifyCtor (T : Key md) (members : List (Key md × Nat × Nat)) (lps : List LevelParam)
    (nP k J : Nat) (minor : Option (Expr md)) (m j : Nat) (c : IndCtorRec md) :
    Except String (MCtor md) := do
  let memberNames := members.map (·.1)
  let some (bs, resid) := c.cv.type.stripPis (nP + c.nF)
    | throw s!"constructor {c.cv.name} is not a telescope"
  unless memberApp? members lps nP c.nF resid == some m do
    throw s!"constructor {c.cv.name} does not return its member at the parameters"
  let mut recFields : List (Nat × Nat) := []
  let mut nty := c.cv.type
  for i in List.range c.nF do
    let d := (bs.getD (nP + i) default).1
    if mentionsAny memberNames d then
      let (tele, body) := d.piBinders
      if tele.any (fun b => mentionsAny memberNames b.1) then
        throw s!"field {i} of {c.cv.name}: non-positive occurrence (the block in the \
          domain of the field's own binder)"
      -- the parameters sit `i + tele.length` binders up at the residual
      match memberApp? members lps nP (i + tele.length) body with
      | some m' => recFields := recFields ++ [(i, m')]
      | none =>
        -- not syntactically a recursive field: an ordinary one if the
        -- auxiliary rewrite of its member applications (`specFam`, as the
        -- auxiliary constructors' types are rewritten) leaves no member.
        -- Lean's kernel tests positivity after whnf, so an occurrence that
        -- reduces away (`K True T` with `K a _ := a`) is not one, and the
        -- fold's install of the auxiliary family tests the field after whnf
        if mentionsAny memberNames (specFam T lps nP members d) then
          throw s!"field {i} of {c.cv.name} mentions the block other than as a plain \
            member application under the field's own binders (nested or non-positive \
            occurrence)"
        -- ... and one that whnf turns INTO a member application (`Id' B`
        -- with `Id' α := α`) is recursive: Lean's recursor says so with an
        -- inductive hypothesis, whose motive and index expressions give the
        -- field's normal form, the domain the auxiliary constructor takes
        -- (the fold's install of the auxiliary family generates the
        -- hypothesis from it, as Lean's `mk_rec_infos` does after whnf)
        if tele.isEmpty then
          if let some (m', idx) := minor.bind (minorIH? k J c.nF i) then
            let some (x, _, _) := members[m']?
              | throw s!"field {i} of {c.cv.name}: hypothesis on no member"
            let dom := Expr.mkAppN (.const x (lps.map .param)) (varsAt i nP ++ idx)
            let some nty' := replacePiDomAt (nP + i) nty dom
              | throw s!"constructor {c.cv.name} is not a telescope"
            nty := nty'
            recFields := recFields ++ [(i, m')]
  pure ⟨m, j, c, recFields, nty⟩

/-- Unwrap a generator step that cannot fail on a well-formed block. -/
def need (what : String) : Option α → Except String α
  | some a => pure a
  | none => throw s!"internal shape failure: {what}"

/-- **The mutual rung** (B1 index-free, B2 indexed).  The records, in stream order:
the tag block, the auxiliary block, the member/constructor/recursor
models, the iota theorems, the projection artifacts. -/
def genMutual (ctx : Ctx md) (b : BlockRec md) : Except String (List (Declaration md)) := do
  let t0 :: _ := b.types | throw "empty block"
  let T := t0.cv.name
  let lps := t0.cv.levelParams
  let nP := t0.nP
  let k := b.types.length
  unless k ≥ 2 do throw "not a mutual block"
  for t in b.types do
    unless t.numNested == 0 do throw s!"nested member {t.cv.name} (B3)"
    unless t.cv.levelParams == lps && t.nP == nP do
      throw s!"member {t.cv.name}: level parameters or parameter count differ"
  let some (pbs, .sort u) := t0.cv.type.stripPis (nP + t0.nIdx)
    | throw s!"former {T} is not a telescope ending in a sort"
  -- the first member's parameter binders: the telescope of the tag,
  -- the auxiliary family and all their constructors (task #218: the
  -- other members' telescopes and sorts are not compared here — the
  -- fold's typing of the public slots is official's `is_def_eq` /
  -- `is_equivalent` check; see the module header)
  let pbs := piBinders (pbs.take nP)
  for t in b.types do
    match t.cv.type.stripPis (nP + t.nIdx) with
    | some (_, .sort _) => pure ()
    | _ => throw s!"former {t.cv.name} is not a telescope ending in a sort"
  let memberNames := b.types.map (·.cv.name)
  let members : List (Key md × Nat × Nat) :=
    b.types.zipIdx.map fun (t, m) => (t.cv.name, m, t.nIdx)
  let nIdxOf : Nat → Nat := fun m => (b.types.getD m default).nIdx
  -- Lean's minor premises, off the first recursor's type, in constructor
  -- order (members in block order, each member's constructors in order):
  -- `classifyCtor` reads Lean's own recursive fields off them
  let minors : List (Expr md) :=
    match b.recs.head? with
    | some r =>
      match r.cv.type.stripPis (nP + k + b.ctors.length) with
      | some (rbs, _) => (rbs.drop (nP + k)).map (·.1)
      | none => []
    | none => []
  -- the constructors, per member, classified
  let mut mctors : List (MCtor md) := []
  for m in List.range k do
    let t := b.types.getD m default
    for (cn, j) in t.ctors.zipIdx do
      let some c := b.ctors.find? (·.cv.name == cn)
        | throw s!"constructor {cn} of {t.cv.name} is not in the block"
      unless c.nP == nP && c.cv.levelParams == lps do
        throw s!"constructor {cn}: parameter count or level parameters differ"
      let J := mctors.length
      mctors := mctors ++ [← classifyCtor T members lps nP k J minors[J]? m j c]
  let n := mctors.length
  unless b.ctors.length == n do throw "constructors not all owned by a member"
  -- the recursors: one per member, `k` motives, `n` minors, no indices,
  -- one eliminator shape
  unless b.recs.length == k do throw "recursor count differs from member count"
  -- the member's recursor, by motive position: the front ends list a
  -- block's recursors in motive order, member `m`'s at `m`
  let recOf : Nat → Except String (IndRecRec md) := fun m => do
    match b.recs[m]? with
    | some r => pure r
    | none => throw s!"member {(b.types.getD m default).cv.name} has no recursor"
  let large? : Option LevelParam :=
    match (← recOf 0).cv.levelParams with
    | e :: rest => if rest == lps && !lps.contains e then some e else none
    | [] => none
  let large := large?.isSome
  let elim := large?.getD (freshLevelParam lps)
  let rlps := if large then elim :: lps else lps
  for m in List.range k do
    let r ← recOf m
    unless r.nP == nP && r.nM == k && r.nm == n && r.nI == nIdxOf m do
      throw s!"recursor {r.cv.name}: unexpected telescope"
    unless r.cv.levelParams == rlps do throw s!"recursor {r.cv.name}: eliminator shape differs"
    let own := mctors.filter (·.m == m)
    unless r.rules.length == own.length &&
        (List.range own.length).all (fun j =>
          (r.rules.getD j default).ctor == (own.getD j default).c.cv.name) do
      throw s!"recursor {r.cv.name}: rules do not list the member's constructors"
  let isProp := Level.isEquiv u .zero == some true
  if isProp && large then
    throw "Prop block with a large eliminator (the auxiliary family eliminates into Prop only)"
  let ℓ := structElimLevel elim large
  let rlvls : List Level := if large then ℓ :: lps.map .param else lps.map .param
  let elimTag := if large then elim else freshLevelParam lps
  -- the block renaming of the modeled install (types, constructors, recursors)
  let blockNames := memberNames ++ b.ctors.map (·.cv.name) ++ b.recs.map (·.cv.name)
  let rn : Expr md → Expr md := Expr.renameConsts fun x =>
    if blockNames.contains x then modelName x else x
  let tag := tagName T
  let aux := auxName T
  let ps0 := varsAt 0 nP
  let mut out : Array (Declaration md) := #[]
  let mut heights : List (Key md × Nat) := []
  let hOf : List (Key md × Nat) → Key md → Nat := fun hs x =>
    match hs.find? (·.1 == x) with
    | some (_, h) => h
    | none => ctx.heights x
  -- 1. the tag block: `tag : ∀ p⃗, Sort W`, `tag.m : ∀ p⃗ ı⃗_m, tag p⃗`
  -- with `W = max 1 (the sorts of the index domains)` (B2; `Type` at an
  -- index-free block)
  let mut W : Level := .succ .zero
  for t in b.types do
    let some (ibs, _) := t.cv.type.stripPis (nP + t.nIdx) | throw "unreachable"
    -- the member's index binders at the FIRST member's parameter
    -- binders (the tag constructor's own telescope, below)
    let idxBs := piBinders (ibs.drop nP)
    for j in List.range t.nIdx do
      let ctxJ := (pbs ++ idxBs.take j).reverse
      let dom := idxBs.getD j default
      let some ℓj ← idxSort ctx.tbl ctxJ dom
        | throw s!"cannot bound the sort of index {j} of {t.cv.name} (the tag's universe)"
      W := .max W ℓj
  let tagTy ← need "tag type" (Expr.replacePiBody nP t0.cv.type (.sort W))
  let tagCtors : List (Key md × Nat × Expr md × List Nat) ←
    (List.range k).mapM fun m => do
      let t := b.types.getD m default
      -- `tag.m : ∀ p⃗_1 ı⃗_m, tag p⃗` — the member's index telescope
      -- over the first member's parameter binders
      let ty ← need "tag constructor type"
        ((overFirstParams nP t0.cv.type t.cv.type).bind fun ty' =>
          Expr.replacePiBody (nP + t.nIdx) ty'
            (Expr.mkAppN (constP tag lps) (varsAt t.nIdx nP)))
      pure (tagCtorName T m, t.nIdx, ty, [])
  let tagRecTy ← need "tag recursor type" (recTy tag lps elimTag true nP 0 tagTy tagCtors)
  let tagRules ← (List.range k).mapM fun m => do
    let rhs ← need "tag rule"
      (recRhs tag lps elimTag true nP 0 tagTy tagCtors (auxKey tag .recursor) (.param elimTag :: lps.map .param) m)
    pure (RecRule.mk (tagCtorName T m) (nIdxOf m) 0 .inert rhs false false false)
  out := out.push (.indDecl
    ([.indInfo ⟨tag, lps, tagTy⟩ {}] ++
     tagCtors.map (fun (c, nF, ty, _) => ConstantInfo.ctorInfo ⟨c, lps, ty⟩ nP nF) ++
     [.recInfo ⟨auxKey tag .recursor, elimTag :: lps, tagRecTy⟩ (nP + 1 + k) (nP + 1 + k) tagRules])
    nP)
  -- 2. the auxiliary family
  let auxTy ← need "aux type" (Expr.replacePiBody nP t0.cv.type
    (.forallE (Expr.mkAppN (constP tag lps) ps0) (.sort u) bm))
  -- `aux.m.C : ∀ p⃗_1 f⃗', aux p⃗ (tag.m p⃗ e⃗)` — the constructor's
  -- telescope over the first member's parameter binders, every member
  -- occurrence rewritten to the auxiliary family
  let auxCtors : List (Key md × Nat × Expr md × List Nat) ← mctors.mapM fun mc => do
    let ty ← need "aux constructor type"
      (overFirstParams nP t0.cv.type (specFam T lps nP members mc.nty))
    pure (auxCtorName T mc.m mc.j, mc.c.nF, ty, mc.recFields.map (·.1))
  let auxRecTy ← need "aux recursor type" (recTy aux lps elim large nP 1 auxTy auxCtors)
  let auxRules ← (List.range n).mapM fun j => do
    let rhs ← need "aux rule"
      (recRhs aux lps elim large nP 1 auxTy auxCtors (auxKey aux .recursor) rlvls j)
    pure (RecRule.mk (auxCtors.getD j default).1
      (auxCtors.getD j default).2.1 0 .inert rhs false false false)
  out := out.push (.indDecl
    ([.indInfo ⟨aux, lps, auxTy⟩ {}] ++
     auxCtors.map (fun (c, nF, ty, _) => ConstantInfo.ctorInfo ⟨c, lps, ty⟩ nP nF) ++
     [.recInfo ⟨auxKey aux .recursor, rlps, auxRecTy⟩ (nP + 1 + n + 1) (nP + 1 + n) auxRules])
    nP)
  -- 3. the member models `T_m._model := λ p⃗ ı⃗, aux p⃗ (tag.m p⃗ ı⃗)`
  for m in List.range k do
    let t := b.types.getD m default
    let nI := t.nIdx
    let value ← need "member model" (Expr.pisToLams (nP + nI) t.cv.type
      (Expr.mkAppN (constP aux lps) (varsAt nI nP ++
        [Expr.mkAppN (constP (tagCtorName T m) lps) (varsAt nI nP ++ varsAt 0 nI)])))
    let h := hintFor (hOf heights) value
    heights := (modelName t.cv.name, hintHeight h) :: heights
    out := out.push (.defnDecl ⟨modelName t.cv.name, lps, t.cv.type⟩ value h)
  -- 4. the constructor models `C._model := λ p⃗ f⃗, aux.m.C p⃗ f⃗`
  for mc in mctors do
    let nF := mc.c.nF
    let ty := rn mc.c.cv.type
    let value ← need "constructor model" (Expr.pisToLams (nP + nF) ty
      (Expr.mkAppN (constP (auxCtorName T mc.m mc.j) lps)
        (varsAt nF nP ++ (List.range nF).map fun i => Expr.bvar (nF - 1 - i))))
    let h := hintFor (hOf heights) value
    heights := (modelName mc.c.cv.name, hintHeight h) :: heights
    out := out.push (.defnDecl ⟨modelName mc.c.cv.name, lps, ty⟩ value h)
  -- 5. the recursor models
  let rP := nP + k + n
  let ℓ' : Level := .imax u (.succ ℓ)
  for m in List.range k do
    let r ← recOf m
    let ty := rn r.cv.type
    let nI := nIdxOf m
    -- the body frame: `p⃗ M⃗ S⃗ ı⃗ t` — `rP + nI + 1` binders
    let D := rP + nI + 1
    let e := nI + 1
    -- `Mot := λ (i : tag p⃗) (s : aux p⃗ i), tag.rec p⃗ (λ i', ∀ s, aux p⃗ i' → Sort ℓ) M⃗ i s`
    let motTag : Expr md := .lam
      (Expr.mkAppN (constP tag lps) (varsAt (k + n + e + 2) nP))
      (.forallE
        (Expr.mkAppN (constP aux lps) (varsAt (k + n + e + 3) nP ++ [.bvar 0])) (.sort ℓ) bm) bm
    let tagRecApp := Expr.mkAppN (.const (auxKey tag .recursor) (ℓ' :: lps.map .param))
      (varsAt (k + n + e + 2) nP ++ [motTag] ++ varsAt (n + e + 2) k ++ [.bvar 1, .bvar 0])
    let mot : Expr md := .lam
      (Expr.mkAppN (constP tag lps) (varsAt (k + n + e) nP))
      (.lam
        (Expr.mkAppN (constP aux lps) (varsAt (k + n + e + 1) nP ++ [.bvar 0])) tagRecApp bm) bm
    let body := Expr.mkAppN (.const (auxKey aux .recursor) rlvls)
      (varsAt (k + n + e) nP ++ [mot] ++ varsAt e n ++
       [Expr.mkAppN (constP (tagCtorName T m) lps) (varsAt (k + n + e) nP ++ varsAt 1 nI),
        .bvar 0])
    let value ← need "recursor model" (Expr.pisToLams D ty body)
    let h := hintFor (hOf heights) value
    heights := (modelName r.cv.name, hintHeight h) :: heights
    out := out.push (.defnDecl ⟨modelName r.cv.name, rlps, ty⟩ value h)
  -- 6. the iota theorems, by `Eq.refl`
  for m in List.range k do
    let r ← recOf m
    let some (prefixBs, _) := (rn r.cv.type).stripPis rP
      | throw s!"recursor {r.cv.name}: type is not the expected telescope"
    let own := mctors.filter (·.m == m)
    for j in List.range own.length do
      let mc := own.getD j default
      let nF := mc.c.nF
      -- the constructor's global minor index
      let J := (mctors.findIdx? (·.c.cv.name == mc.c.cv.name)).getD 0
      let some (_, ctele) := (rn mc.c.cv.type).stripPis nP
        | throw s!"constructor {mc.c.cv.name}: type is not a telescope"
      -- the field telescope at the statement frame: the parameters
      -- sit above the `k + n` motive and minor binders
      let some (fieldBs, cresid) := (ctele.liftLooseBVars (k + n) 0).stripPis nF
        | throw s!"constructor {mc.c.cv.name}: field telescope"
      -- the recursive fields' domains at their normal form (`MCtor.nty`;
      -- the statement's binders keep the declared ones)
      let some (_, nctele) := (rn mc.nty).stripPis nP
        | throw s!"constructor {mc.c.cv.name}: type is not a telescope"
      let some (nfieldBs, _) := (nctele.liftLooseBVars (k + n) 0).stripPis nF
        | throw s!"constructor {mc.c.cv.name}: field telescope"
      let doms := nfieldBs.map (·.1)
      let fields := (List.range nF).map fun i => Expr.bvar (nF - 1 - i)
      let prefixVars := varsAt (nF + k + n) nP ++ varsAt (nF + n) k ++ varsAt nF n
      let ctorApp := Expr.mkAppN (constP (modelName mc.c.cv.name) lps) (varsAt (nF + k + n) nP ++ fields)
      -- the constructor's index expressions, at the statement frame
      let idxC := cresid.getAppArgs.drop nP
      let α : Expr md := Expr.mkAppN (.bvar (nF + n + k - 1 - m)) (idxC ++ [ctorApp])
      let lhs := Expr.mkAppN (.const (modelName r.cv.name) rlvls) (prefixVars ++ idxC ++ [ctorApp])
      let ihs ← mc.recFields.mapM fun (i, tgt) => do
          -- the recursive field's domain `∀ a⃗, T_tgt p⃗ e⃗(a⃗)`, lifted
          -- from its binder to the statement frame; the hypothesis'
          -- value is `λ a⃗, R_tgt._model p⃗ M⃗ S⃗ e⃗(a⃗) (f_i a⃗)` at member
          -- `tgt`'s recursor `R_tgt` (official `mk_rec_rules`; at a
          -- finitary field `a⃗` is empty and this is the recursor at the
          -- field)
          let (tele, body) := ((doms.getD i default).liftLooseBVars (nF - i) 0).piBinders
          let a := tele.length
          let rt ← recOf tgt
          pure <| Expr.mkLamsOf tele
            (Expr.mkAppN (.const (modelName rt.cv.name) rlvls)
              (prefixVars.map (·.liftLooseBVars a 0) ++ body.getAppArgs.drop nP ++
                [Expr.mkAppN (.bvar (nF - 1 - i + a)) (structTeleVars a)]))
      let rhs := Expr.mkAppN (.bvar (nF + n - 1 - J)) (fields ++ ihs)
      let stmt := mkPis (piBinders prefixBs ++ piBinders fieldBs)
        (Expr.mkAppN (.const eqName [ℓ]) [α, lhs, rhs])
      let value ← need "iota proof" (Expr.pisToLams (rP + nF) stmt
        (Expr.mkAppN (.const eqReflName [ℓ]) [α, lhs]))
      out := out.push (.thmDecl ⟨iotaName r.cv.name j, rlps, stmt⟩ value)
  -- 7. projection artifacts of structure-like non-`Prop` members —
  -- only under a LARGE eliminator: the artifact is the model recursor
  -- at the field's sort (`projRecValue` instantiates the elimination
  -- level), and a block at a possibly-zero sort (`Sort (max u v)`,
  -- task #218's sort fixture) eliminates into `Prop` only.  Nothing is
  -- lost: official's `is_structure_like` is single-type, so a mutual
  -- member never carries `.proj`; the artifacts only feed the
  -- projection rewrite's levels.
  let genTypes : List (Key md × List LevelParam × Expr md) :=
    (b.types.map fun t => (modelName t.cv.name, lps, t.cv.type)) ++
    (b.ctors.map fun c => (modelName c.cv.name, lps, rn c.cv.type))
  let tbl' : ConstTable md := fun x =>
    match genTypes.find? (·.1 == x) with
    | some (_, l, ty) => some (l, ty)
    | none => ctx.tbl x
  if !isProp && large then
    for m in List.range k do
      let t := b.types.getD m default
      let own := mctors.filter (·.m == m)
      let [mc] := own | continue
      if t.nIdx != 0 then continue
      let nF := mc.c.nF
      let cty := rn mc.c.cv.type
      let r ← recOf m
      let owner : ProjRecOwner md :=
        ⟨modelName t.cv.name, lps, nP, modelName mc.c.cv.name, nF, modelName r.cv.name,
         rlps, rn r.cv.type, k, n⟩
      let some (cbs, _) := cty.stripPis (nP + nF) | continue
      let mut stop := false
      for i in List.range nF do
        if stop then continue
        -- the field's sort, at the constructor frame
        let ctxI := ((cbs.take (nP + i)).map (·.1)).reverse
        let dom := (cbs.getD (nP + i) default).1
        let some ℓi ← sortOf tbl' ctxI dom | stop := true; continue
        -- the projection type `∀ p⃗ (x : T._model p⃗), F_i[f_j := proj_j p⃗ x]`
        let args := structProjPs nP ++ (List.range i).map fun j =>
          Expr.mkAppN (constP (projModelName t.cv.name j) lps) (structProjPs nP ++ [.bvar 0])
        let some (.forallE fdom _ _) := Expr.instPisAtLift args cty | stop := true; continue
        let some pty := Expr.replacePiBody nP t.cv.type
            (.forallE
              (Expr.mkAppN (constP (modelName t.cv.name) lps) ps0) fdom bm)
          | stop := true; continue
        let some (pbs', _) := pty.stripPis (nP + 1) | stop := true; continue
        let dummy := mkLams (piBinders pbs') (.proj (modelName t.cv.name) i (.bvar 0))
        let some pval := projRecValue owner ℓi pty dummy i | stop := true; continue
        let h := hintFor (hOf heights) pval
        heights := (projModelName t.cv.name i, hintHeight h) :: heights
        out := out.push (.defnDecl ⟨projModelName t.cv.name i, lps, pty⟩ pval h)
        -- `proj_i.iota : ∀ p⃗ f⃗, proj_i p⃗ (C._model p⃗ f⃗) = f_i`
        let fields := (List.range nF).map fun l => Expr.bvar (nF - 1 - l)
        let slot := dom.liftLooseBVars (nF - i) 0
        let lhs := Expr.mkAppN (constP (projModelName t.cv.name i) lps)
          (varsAt nF nP ++ [Expr.mkAppN (constP (modelName mc.c.cv.name) lps) (varsAt nF nP ++ fields)])
        let stmt := mkPis (piBinders cbs)
          (Expr.mkAppN (.const eqName [ℓi]) [slot, lhs, .bvar (nF - 1 - i)])
        let some pf := Expr.pisToLams (nP + nF) stmt
            (Expr.mkAppN (.const eqReflName [ℓi]) [slot, .bvar (nF - 1 - i)])
          | stop := true; continue
        out := out.push (.thmDecl ⟨auxKey (projModelName t.cv.name i) .projIota, lps, stmt⟩ pf)
  pure out.toList

end Ix.Kernel.Frontend.InModel

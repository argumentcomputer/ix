module

public import IxCK.Resource.Read
public import IxCK.Resource.Eval
public import IxCK.Resource.Oracle
public import IxCK.Kernel.Rules.Rel
public import IxCK.Kernel.Verify.Level

/-!
# The mode-safety statement

`ModeSafe lim env s` is the statement a modes claim would carry: the claim's records
read as a run program `P` at the oracle limits `lim` (`Reads`); for every seed with a run body, every input
heap meeting its declared modes (`InputsOk`), every extern behaving as its
declared modes allow (`ExternOk`) and every fuel, `runR` never ends in one of
its four violations. Runs that end `stuck` or out of fuel are not covered.

It is a definition. Nothing here, and nothing in this library, proves it of the
checker (`IxCK.Resource.check`): that theorem and the others the follow-up work
proves are stated below as definitions (`DefaultOk`).

**One reading for typing and modes.** `env` is the kernel environment the
consistency statement's reading installs (`IxVM.Consistency.ConsistentRead`'s
`env`), and `s.store` that reading's records; a claim carrying both conclusions
states them inside one existential, so typing and modes are answered from the
same bytes.

**Classes at stated limits.** The run program's classes are read with the
decidable class oracle (`oracleClassifier`) at the limits `lim` the claim
states, so the program the statement speaks of is the one the checker checks;
a decline at those limits is not a refusal of the program. The canonical
classes (`canonClassifier`: the kernel's rules, `Rules.Infer`, `Rules.Red`,
`ImmT`, `LeafT`) remain as the target of a separate lemma, "the oracle's
classes are the kernel's where it answers", which the bridge to compiled code
and adequacy need and which nothing here proves.
-/

@[expose] public section

namespace IxCK.Resource

open Ixon
open Ix.Kernel (Env Key)


/-! ## The canonical classes -/

/-- **The types of irrelevant terms**: `T`, opened at depth `d`, reduces to a
sort (its terms are types), to a ∀ whose body is again such a type (type
formers), or is a proposition (its terms are proofs). -/
inductive IrrType (env : Env .anon) : Nat → KExpr → Prop
  | sort {d : Nat} {T : KExpr} {u : Ix.Kernel.Level} :
      Ix.Kernel.Rules.Red env d T (.sort u) → IrrType env d T
  | former {d : Nat} {T A B : KExpr} {m : Ix.Kernel.BinderMeta} :
      Ix.Kernel.Rules.Red env d T (.forallE A B m) →
      IrrType env (d + 1) (B.instantiate1 (.fvar d A)) → IrrType env d T
  | prop {d : Nat} {T S : KExpr} {u : Ix.Kernel.Level} :
      Ix.Kernel.Rules.Infer env .full d T S → Ix.Kernel.Rules.Red env d S (.sort u) →
      (∀ φ, Ix.Kernel.Level.eval φ u = 0) → IrrType env d T

/-- A constructor type's kept fields (relevant and not erased), opened: the
field telescope of `T` with its erasure flags `er`, giving each kept field's
depth and type. -/
inductive KeptFields (env : Env .anon) : Nat → KExpr → List Bool → List (Nat × KExpr) → Prop
  | nil {d : Nat} {T : KExpr} : KeptFields env d T [] []
  | keep {d : Nat} {A B : KExpr} {m : Ix.Kernel.BinderMeta} {er : List Bool}
      {out : List (Nat × KExpr)} :
      ¬ IrrType env d A → KeptFields env (d + 1) (B.instantiate1 (.fvar d A)) er out →
      KeptFields env d (.forallE A B m) (false :: er) ((d, A) :: out)
  | drop {d : Nat} {A B : KExpr} {m : Ix.Kernel.BinderMeta} {e : Bool} {er : List Bool}
      {out : List (Nat × KExpr)} :
      (e = true ∨ IrrType env d A) → KeptFields env (d + 1) (B.instantiate1 (.fvar d A)) er out →
      KeptFields env d (.forallE A B m) (e :: er) out

mutual

/-- **Immediate types**, least: an enumeration (every constructor without a
kept field); `BitVec w` at a literal width `w ≤ 64` (by the role table's
`bitVec` role, and only where the type is already a leaf, so the role can only
refine a leaf); a trivial wrapper of an immediate; `Nat` if the class of `Nat`
is `imm`. -/
inductive ImmT (env : Env .anon) (sh : Key .anon → Option (List CtorShape)) : Nat → KExpr → Prop
  | nat {d : Nat} {T : KExpr} {us : List Ix.Kernel.Level} :
      natClass = .imm → Ix.Kernel.Rules.Red env d T (.const (.role .nat) us) → ImmT env sh d T
  | enum {d : Nat} {T : KExpr} {I : Key .anon} {us : List Ix.Kernel.Level} {args : List KExpr}
      {cs : List CtorShape} :
      Ix.Kernel.Rules.Red env d T (Ix.Kernel.Expr.mkAppN (.const I us) args) → sh I = some cs →
      (∀ c ∈ cs, ∃ T', instParams c.type (args.take c.nParams) = some T' ∧
        KeptFields env d T' c.erased []) →
      ImmT env sh d T
  | bitVec {d k : Nat} {T w : KExpr} {us : List Ix.Kernel.Level} :
      Ix.Kernel.Rules.Red env d T (.app (.const (.role .bitVec) us) w) →
      Ix.Kernel.Rules.Red env d w (.lit (.natVal k)) → k ≤ 64 → LeafT env sh d T → ImmT env sh d T
  | wrap {d d' : Nat} {T T' F : KExpr} {I : Key .anon} {us : List Ix.Kernel.Level}
      {args : List KExpr} {c : CtorShape} :
      Ix.Kernel.Rules.Red env d T (Ix.Kernel.Expr.mkAppN (.const I us) args) → sh I = some [c] →
      instParams c.type (args.take c.nParams) = some T' → KeptFields env d T' c.erased [(d', F)] →
      ImmT env sh d' F → ImmT env sh d T

/-- **Leaf types**, least: `Nat` if the class of `Nat` is `leaf`; a trivial
wrapper of a leaf. -/
inductive LeafT (env : Env .anon) (sh : Key .anon → Option (List CtorShape)) : Nat → KExpr → Prop
  | nat {d : Nat} {T : KExpr} {us : List Ix.Kernel.Level} :
      natClass = .leaf → Ix.Kernel.Rules.Red env d T (.const (.role .nat) us) → LeafT env sh d T
  | wrap {d d' : Nat} {T T' F : KExpr} {I : Key .anon} {us : List Ix.Kernel.Level}
      {args : List KExpr} {c : CtorShape} :
      Ix.Kernel.Rules.Red env d T (Ix.Kernel.Expr.mkAppN (.const I us) args) → sh I = some [c] →
      instParams c.type (args.take c.nParams) = some T' → KeptFields env d T' c.erased [(d', F)] →
      LeafT env sh d' F → LeafT env sh d T

end

/-- The class of the terms of type `T`. -/
noncomputable def typeClass (env : Env .anon) (sh : Key .anon → Option (List CtorShape))
    (d : Nat) (T : KExpr) : Cls := by
  classical
  exact if IrrType env d T then .irr else if ImmT env sh d T then .imm
    else if LeafT env sh d T then .leaf else .val

/-- The class of the term `e`. -/
noncomputable def nodeClass (env : Env .anon) (sh : Key .anon → Option (List CtorShape))
    (d : Nat) (e : KExpr) : Cls := by
  classical
  exact if ∃ T, Ix.Kernel.Rules.Infer env .full d e T ∧ IrrType env d T then .irr
    else if ∃ T, Ix.Kernel.Rules.Infer env .full d e T ∧ ImmT env sh d T then .imm
    else if ∃ T, Ix.Kernel.Rules.Infer env .full d e T ∧ LeafT env sh d T then .leaf
    else .val

/-- **The canonical classes**: the kernel's own judgements, over the environment
`env`. No longer what `ModeSafe` reads with (`Reads` uses the decidable oracle at
limits the claim states): it remains the target of a separate lemma, "the
oracle's classes are the kernel's where it answers", which the bridge to
compiled code and adequacy need and which nothing here proves. -/
noncomputable def canonClassifier (env : Env .anon) (s : Subject) : Classifier :=
  let sh := ctorShapes (Reading.make s)
  { type := fun d T => .ok (typeClass env sh d T), node := fun d e => .ok (nodeClass env sh d e) }

/-- The run program of a subject read with the canonical classes: what `Reads`
was before the reading moved to the decidable oracle (kept for that lemma and
for the other workstream's texts that name the canonical reading). -/
def ReadsCanon (env : Env .anon) (s : Subject) (P : Prog) : Prop :=
  readProg s (canonClassifier env s) = .ok P

/-- **The run program of a subject**, read with the decidable class oracle
(`oracleClassifier`) at the limits `lim`. The limits are part of what is
claimed: a claim of mode safety is a claim at stated oracle limits, and a
decline at those limits is not a refusal of the program. By definition this is
the program the checker checks (`check` reads the whole closure with the same
classifier), which is why the oracle declines at its depth limit instead of
inventing a class. Every source of a decline, in one place: the oracle's
kernel fuel, its depth limit and a level comparison out of fuel
(`Oracle.lean`), and the closure's walk cut at its step limit (`closureFuel`,
`Reading.complete`; `check` at `Limits.walk`), in which case no program is
read and `check` declines. -/
def Reads (lim : OracleLimits) (env : Env .anon) (s : Subject) (P : Prog) : Prop :=
  readProg s (oracleClassifier env (ctorShapes (Reading.make s)) lim) = .ok P

/-! ## Heaps meeting declared modes -/

/-- The values a cell holds. A closure holds its captures (the bindings of its
environment at `fvs`), not the rest of the environment it was formed in: those
are neither read nor confined by `formClosure`, nor seen by the checker (V5,
Gap A: as landed a closure held its whole environment, so `ExternOk` let an
extern given a closure return a borrowed binding the closure never captured). -/
def Cell.vals : Cell → List Val
  | .ctor _ fs => fs.toList
  | .num _ | .str _ => []
  | .clo env _ _ _ fvs _ => fvs.toList.filterMap fun i => env[i]?.map (·.val)
  | .pap _ as => as.toList
  | .once t _ => [t]

def Cell.isNum : Cell → Bool
  | .num _ => true
  | _ => false

/-- `l` is reachable from `v` in `h`. -/
inductive Reach (h : Heap) : Val → Nat → Prop
  | here {loc cap : Nat} {t : List Nat} : Reach h (.ref loc cap t) loc
  | step {loc cap : Nat} {t : List Nat} {o : Obj} {v : Val} {l : Nat} :
      h.objs[loc]? = some o → v ∈ o.cell.vals → Reach h v l → Reach h (.ref loc cap t) l

/-- `l` is in `v`'s ownership closure (`ownedSlots`; leaves excluded). -/
inductive OwnReach (P : Prog) (h : Heap) : Val → Nat → Prop
  | here {loc cap : Nat} {t : List Nat} {o : Obj} :
      h.objs[loc]? = some o → (o.cell.isNum = false ∨ natClass ≠ .leaf) →
      OwnReach P h (.ref loc cap t) loc
  | step {loc cap : Nat} {t : List Nat} {o : Obj} {i : Nat} {v : Val} {l : Nat} :
      h.objs[loc]? = some o → i ∈ ownedSlots P o.cell → o.cell.slot? i = some v →
      OwnReach P h v l → OwnReach P h (.ref loc cap t) l

/-- `v`'s ownership closure is a tree: no cell of it (a leaf excepted) is held
by two owned slots in it, nor reachable through any non-owned (`@[shared]`) field
of a constructor cell in it. -/
def OwnTree (P : Prog) (h : Heap) (v : Val) : Prop :=
  (∀ (p₁ p₂ i₁ i₂ l c₁ c₂ : Nat) (o₁ o₂ : Obj) (t₁ t₂ : List Nat),
    OwnReach P h v p₁ → OwnReach P h v p₂ → h.objs[p₁]? = some o₁ → h.objs[p₂]? = some o₂ →
    i₁ ∈ ownedSlots P o₁.cell → i₂ ∈ ownedSlots P o₂.cell →
    o₁.cell.slot? i₁ = some (.ref l c₁ t₁) → o₂.cell.slot? i₂ = some (.ref l c₂ t₂) →
    (∀ o, h.objs[l]? = some o → o.cell.isNum = false ∨ natClass ≠ .leaf) →
    p₁ = p₂ ∧ i₁ = i₂) ∧
  (∀ (p l i : Nat) (o : Obj) (r : Ref) (fs : Array Val) (w : Val),
    OwnReach P h v p → h.objs[p]? = some o → o.cell = .ctor r fs →
    i ∉ ownedSlots P o.cell → fs[i]? = some w → OwnReach P h v l → ¬ Reach h w l)

/-- A reference that is live and confined to no region. -/
def ValOk (h : Heap) : Val → Prop
  | .imm _ => True
  | .ref loc cap t => t = [] ∧ ∃ o, h.objs[loc]? = some o ∧ o.cap = cap

/-- A function type's skeleton from an interface: its parameters' arrows, the
last carrying the result mode. -/
def ifaceSkel : List Param → ResultMode → Skel → Skel
  | [], _, cod => cod
  | [p], r, cod => .arrow p.mode p.skel r cod
  | p :: ps, r, cod => .arrow p.mode p.skel .shared (ifaceSkel ps r cod)

/-- The skeleton of a partial application of `r` to `n` arguments (strictly fewer
than `r`'s arity). -/
def papSkel (P : Prog) (r : Ref) (n : Nat) : Option Skel :=
  match P.find? r with
  | some (.body ps res _ rs _) =>
    if n < ps.size then some (ifaceSkel (ps.toList.drop n) res rs) else none
  | some (.extern ps res _ rs) =>
    if n < ps.size then some (ifaceSkel (ps.toList.drop n) res rs) else none
  | _ => none

/-- A cell an input heap may hold: data, numbers, strings, and partial
applications of the program's constants; no closure of other code, no once view. -/
def InputCell (P : Prog) : Cell → Prop
  | .ctor _ _ | .num _ | .str _ => True
  | .pap r args => ∃ sk, papSkel P r args.size = some sk
  | .clo .. | .once .. => False

/-- An input heap: its cells are input cells; every value in it is a live,
unconfined reference or an immediate; it is acyclic. -/
def HeapOk (P : Prog) (h : Heap) : Prop :=
  ∀ (loc : Nat) (o : Obj), h.objs[loc]? = some o → InputCell P o.cell ∧ o.cap < h.nextCap ∧
    ∀ v ∈ o.cell.vals, ValOk h v ∧ ¬ Reach h v loc

/-- An argument a partial application in an input may hold: an immediate or a
number cell. -/
def PapArgOk (h : Heap) (v : Val) : Prop :=
  (∃ i, v = .imm i) ∨ ∃ loc cap o n, v = .ref loc cap [] ∧ h.objs[loc]? = some o ∧ o.cell = .num n

/-- An input at an arrow skeleton `s`: a partial application of a constant of
the program whose remaining interface `s` admits. A function value arriving
from outside the program is not admitted: a seed with a (non-erased) parameter
at an arrow skeleton that no constant's remaining interface matches has no
admissible input, and `ModeSafe` is vacuous for it. In whole-program
compilation the only function inputs are partial applications of the
program's own constants, which this admits. -/
def ClosureAt (P : Prog) (h : Heap) (s : Skel) (v : Val) : Prop :=
  ∃ loc cap r args o sk, v = .ref loc cap [] ∧ h.objs[loc]? = some o ∧ o.cell = .pap r args ∧
    (∀ a ∈ args.toList, PapArgOk h a) ∧ papSkel P r args.size = some sk ∧ s.admits sk = true

/-- Every partial application reachable from `v` has a default remaining interface. -/
def DefaultPaps (P : Prog) (h : Heap) (v : Val) : Prop :=
  ∀ (l : Nat) (o : Obj) (r : Ref) (args : Array Val), Reach h v l → h.objs[l]? = some o → o.cell = .pap r args →
    (∀ a ∈ args.toList, PapArgOk h a) ∧ ∃ sk, papSkel P r args.size = some sk ∧ sk.isDefault = true

/-- An argument meeting a parameter: an erased one `irr` (whatever its class and
skeleton: `runR` binds an erased parameter as `irr`, and as landed the class and
skeleton clauses applied too, so an erased parameter of class `leaf` or `imm` or
at an arrow skeleton had no admissible input and `ModeSafe` said nothing about
its seed); otherwise irrelevant ones `irr`, the class respected, a closure at an
arrow skeleton the skeleton admits, and only default closures elsewhere. -/
def ArgOk (P : Prog) (h : Heap) (p : Param) (a : Val) : Prop :=
  ValOk h a ∧
  (p.mode = .erased → a = .imm .irr) ∧
  (p.mode ≠ .erased →
    (p.cls = .irr → a = .imm .irr) ∧
    (p.cls = .imm → ∃ i, a = .imm i) ∧
    (p.cls = .leaf → ∃ loc cap o n, a = .ref loc cap [] ∧ h.objs[loc]? = some o ∧ o.cell = .num n) ∧
    (match p.skel with
      | .arrow .. => ClosureAt P h p.skel a
      | _ => DefaultPaps P h a))

/-- **Inputs meeting the declared modes**: one argument per parameter, each
meeting it, in an input heap; an argument at a unique parameter owns a tree
that no other argument reaches. -/
def InputsOk (P : Prog) (h : Heap) (params : Array Param) (args : List Val) : Prop :=
  args.length = params.size ∧ HeapOk P h ∧
  (∀ (i : Nat) (p : Param) (a : Val), params[i]? = some p → args[i]? = some a → ArgOk P h p a) ∧
  (∀ (i : Nat) (p : Param) (a : Val), params[i]? = some p → args[i]? = some a → p.mode.isUnique = true →
    OwnTree P h a ∧ ∀ (j : Nat) (b : Val) (l : Nat), j ≠ i → args[j]? = some b → OwnReach P h a l → ¬ Reach h b l)

/-! ## Externs -/

/-- `l` is reachable from `v` in `h` descending only through data (`.ctor`) cells. -/
inductive DataReach (h : Heap) : Val → Nat → Prop
  | here {loc cap : Nat} {t : List Nat} : DataReach h (.ref loc cap t) loc
  | step {loc cap : Nat} {t : List Nat} {o : Obj} {r : Ref} {fs : Array Val} {v : Val} {l : Nat} :
      h.objs[loc]? = some o → o.cell = .ctor r fs → v ∈ fs.toList →
      DataReach h v l → DataReach h (.ref loc cap t) l

/-- `v` is stored in a `.ctor` field reachable from `a` through `.ctor` cells
(strictly inside a constructor cell of `a`, never dissecting opaque `.clo`/`.pap`
environments). -/
def DataFieldOf (h : Heap) (a v : Val) : Prop :=
  ∃ l o r fs, DataReach h a l ∧ h.objs[l]? = some o ∧ o.cell = .ctor r fs ∧ v ∈ fs.toList

/-- A value an extern may store in a field of a newly allocated `.ctor` cell
(mirroring `anCtor`'s default-skeleton requirement for constructor fields): an
immediate; a fresh, unconfined reference to a cell of `h'` carrying that cell's
capability (with a default remaining interface if `.pap`); or a plain (`.many`)
argument with a default skeleton, or a data field strictly inside a `.ctor` of a
plain argument. -/
def ExternFieldVal (P : Prog) (ps : Array Param) (args : List Val) (h h' : Heap) (w : Val) : Prop :=
  (∃ i, w = .imm i) ∨
  (∃ loc cap o, w = .ref loc cap [] ∧ h.objs.size ≤ loc ∧ h'.objs[loc]? = some o ∧ o.cap = cap ∧
    ∀ r_p as_p, o.cell = .pap r_p as_p → ∃ sk, papSkel P r_p as_p.size = some sk ∧ sk.isDefault = true) ∨
  ∃ (i : Nat) (p : Param) (a : Val), ps[i]? = some p ∧ args[i]? = some a ∧ p.mode = .many ∧
    ((w = a ∧ p.skel.isDefault = true) ∨ DataFieldOf h a w)

/-- A value an extern may return at result skeleton `rs`: an immediate; a fresh,
unconfined reference to a cell of `h'` carrying that cell's capability (whose
remaining interface `rs` admits if `.pap`); or a plain (`.many`) argument whose
skeleton `rs` admits, or a data field strictly inside a `.ctor` of a plain
argument when `rs` is default. -/
def ExternRetVal (P : Prog) (ps : Array Param) (args : List Val) (rs : Skel) (h h' : Heap) (v : Val) :
    Prop :=
  (∃ i, v = .imm i) ∨
  (∃ loc cap o, v = .ref loc cap [] ∧ h.objs.size ≤ loc ∧ h'.objs[loc]? = some o ∧ o.cap = cap ∧
    ∀ r_p as_p, o.cell = .pap r_p as_p → ∃ sk, papSkel P r_p as_p.size = some sk ∧ rs.admits sk = true) ∨
  ∃ (i : Nat) (p : Param) (a : Val), ps[i]? = some p ∧ args[i]? = some a ∧ p.mode = .many ∧
    ((v = a ∧ rs.admits p.skel = true) ∨ (DataFieldOf h a v ∧ rs.isDefault = true))

/-- **Externs behave as their declared modes allow**: an extern changes no cell
it was given, except that it may kill the cells it received at a unique
parameter; it builds only input cells of values it may produce (data fields
meeting `ExternFieldVal` and partial-application arguments meeting `PapArgOk`
and `ValOk`), with capabilities below its new counter and acyclic; its result
meets `ExternRetVal` at `rs`, respects its class, and is fresh and unshared at a
unique result; it calls no closure (higher-order externs are not covered). -/
def ExternOk (P : Prog) (ext : ExternOracle) : Prop :=
  ∀ (r : Ref) (ps : Array Param) (res : ResultMode) (rc : Cls) (rs : Skel) (args : List Val)
    (h h' : Heap) (v : Val), P.find? r = some (.extern ps res rc rs) →
    ext r args h = some (h', v) →
    h.objs.size ≤ h'.objs.size ∧ h.nextCap ≤ h'.nextCap ∧
    (∀ (l : Nat) (o : Obj), h.objs[l]? = some o → ∃ o' : Obj, h'.objs[l]? = some o' ∧
      (o'.cell = o.cell ∧ o'.cap = o.cap ∨
        h.nextCap ≤ o'.cap ∧ o'.cap < h'.nextCap ∧
          ∃ (i : Nat) (p : Param) (a : Val), ps[i]? = some p ∧ args[i]? = some a ∧
            p.mode.isUnique = true ∧ OwnReach P h a l)) ∧
    (∀ (l : Nat) (o : Obj), h.objs.size ≤ l → h'.objs[l]? = some o →
      InputCell P o.cell ∧ o.cap < h'.nextCap ∧
      (match o.cell with
      | .ctor _ fs => ∀ w ∈ fs.toList, ExternFieldVal P ps args h h' w ∧ ¬ Reach h' w l
      | .pap _ as => ∀ w ∈ as.toList, PapArgOk h' w ∧ ValOk h' w ∧ ¬ Reach h' w l
      | _ => True)) ∧
    ExternRetVal P ps args rs h h' v ∧
    (rc = .irr → v = .imm .irr) ∧ (rc = .imm → ∃ i, v = .imm i) ∧
    (rc = .leaf → ∃ loc cap o n, v = .ref loc cap [] ∧ h'.objs[loc]? = some o ∧ o.cell = .num n) ∧
    (res.isUnique = true → rc = .val → ∃ loc cap, v = .ref loc cap [] ∧ h.objs.size ≤ loc ∧
      OwnTree P h' v ∧
      ∀ l, OwnReach P h' v l → h.objs.size ≤ l ∧
        ∀ l₂ o₂ w, h'.objs[l₂]? = some o₂ → ¬ OwnReach P h' v l₂ → w ∈ o₂.cell.vals → ¬ Reach h' w l)

/-! ## The statement -/

/-- `r` is a constant the seed `a` claims: the constant at `a`, or a member of
the block at `a`. -/
def SeedRef (s : Subject) (a : Address) (r : Ref) : Prop :=
  match s.store a with
  | some c =>
    match c.info with
    | .muts ms => ∃ i, i < ms.size ∧ r = .member a i
    | _ => Ix.Kernel.Reader.resolve s.store a = some r
  | none => False

/-- **Mode safety.** The subject reads as a run program (malformed modes, a bad
run table or a telescope mismatch make this false, not vacuous), and for every
seed with a run body, every extern behaving as declared, every input meeting the
declared modes and every fuel, the run of the seed never reads an erased value,
never uses a reference revoked by a unique transfer, never lets a borrowed value
outlive its scope, and never calls a once-closure twice. Runs that end `stuck`
or out of fuel are not covered. A seed with no input meeting `InputsOk` is
covered vacuously: one with a (non-erased) parameter at an arrow skeleton that
no constant of the program matches (`ClosureAt`). The program is the one read at
the oracle limits `lim` (`Reads`), which the claim states. -/
def ModeSafe (lim : OracleLimits) (env : Env .anon) (s : Subject) : Prop :=
  (∃ P, Reads lim env s P) ∧
  ∀ P, Reads lim env s P → ∀ a ∈ s.seeds, ∀ r, SeedRef s a r →
    ∀ params res rc rs t, P.find? r = some (.body params res rc rs t) →
    ∀ ext, ExternOk P ext → ∀ h args, InputsOk P h params args →
    ∀ fuel k, runR P ext fuel r h args ≠ .violation k

/-! ## Supplied run behaviours and erasure -/

/-- The argument positions a run behaviour **supplied other than by a run body**
reads, when `d` is one: a case rule its major premise, its alternatives and the
arguments past its arity (`Term.case`); a primitive its arguments; a
constructor its kept fields (`construct`); an extern its parameters that are not
erased (`callExtern` binds an erased one as `irr`) and the arguments past them.
A run body supplies none (what it reads is what `runR` runs, and an erased read
there is a violation `ModeSafe` excludes); an inductive type and a stuck
constant have no behaviour in `runR`. -/
def RunDef.suppliedReads : RunDef → Option (Nat → Bool)
  | .caseDef k => some fun i => i == k.major || k.alts.any (·.alt == i) || k.arity ≤ i
  | .prim p => some fun i => i < p.arity
  | .ctor _ _ nP fs => some fun i => nP ≤ i && (fs[i - nP]?.map Field.kept).getD false
  | .extern ps .. => some fun i => (ps[i]?.map (·.mode != .erased)).getD true
  | .body .. | .ind _ | .stuck .. => none

/-- **Supplied behaviours respect erasure** in `P`: none reads a position its
constant's record erases (`ifaceErased`). -/
def RespectsErasure (s : Subject) (P : Prog) : Prop :=
  ∀ (r : Ref) (d : RunDef) (reads : Nat → Bool) (es : List Nat) (i : Nat),
    P.find? r = some d → d.suppliedReads = some reads → ifaceErased s r = .ok es → i ∈ es →
    reads i = false

/-- **To prove: the reading gives it.** For a program that reads, no run
behaviour supplied other than by a run body (a case rule, a primitive, a
constructor, an extern) reads a position its interface erases. So it follows
from `ModeSafe`'s first conjunct alone (`Reads`; the reading is a function, so
the program is the one `ModeSafe`'s runs run), through the reading's rules:

* a case rule: `caseModes` (the major premise and the alternatives are not
  erased, a ∀ past the arity is default, a λ and its ∀ agree);
* a primitive: a role-bound constant's record carries only default modes
  (`Reading.readDef`);
* a constructor: `readCtorFields` gives each field its binder's mode, and
  `construct` keeps exactly the fields not erased (and relevant);
* an extern: its parameters are its type's binders (`readIface`), and
  `callExtern` binds an erased one as `irr`.

A constant with no run body (a recursor, a quotient, an axiom or opaque outside
the extern set, an unsafe or `partial` constant, a theorem) has no behaviour in
`runR`, and its interface erases nothing (`stuckAt`), so an implementation run
natively in its place reads no erased position either. For run bodies the
corresponding sentence is `ModeSafe`'s second conjunct: no run of a seed reads
an erased binding. -/
def ReadsRespectErasure : Prop :=
  ∀ lim env s P, Reads lim env s P → RespectsErasure s P

/-! ## Statements for the follow-up work (definitions; nothing is proved here) -/

/-- A run term with every mode default. -/
def Term.defaultModes : Nat → Term → Bool
  | 0, _ => false
  | n + 1, t =>
    match t with
    | .irr | .var .. | .const .. | .natLit _ | .strLit _ => true
    | .app f a _ => Term.defaultModes n f && Term.defaultModes n a
    | .lam p res _ _ b => p.mode == .many && res == .shared && Term.defaultModes n b
    | .letE m _ v b => m == .value .many && Term.defaultModes n v && Term.defaultModes n b
    | .proj _ _ e _ => Term.defaultModes n e
    | .case _ mj alts ex _ =>
      Term.defaultModes n mj && alts.all (Term.defaultModes n) && ex.all (Term.defaultModes n)

/-- A run definition with every mode default. -/
def RunDef.defaultModes : RunDef → Bool
  | .body ps res _ _ t => ps.all (·.mode == .many) && res == .shared && Term.defaultModes (1 <<< 20) t
  | .extern ps res _ _ | .stuck ps res _ _ => ps.all (·.mode == .many) && res == .shared
  | .ctor _ _ _ fs => fs.all fun f => f.mode == .many && f.fmode == .inherited
  | .ind _ | .caseDef _ | .prim _ => true

/-- **`default_ok`**, to prove: a run program with every mode default never
violates (no transfer, region, once view or erased binding ever exists). It
justifies the checker's fast path. -/
def DefaultOk : Prop :=
  ∀ (P : Prog) (ext : ExternOracle) (fuel : Nat) (r : Ref) (h : Heap) (params : Array Param)
    (res : ResultMode) (rc : Cls) (rs : Skel) (t : Term) (args : List Val) (k : Violation),
    (∀ r' d, P.find? r' = some d → d.defaultModes = true) → ExternOk P ext →
    P.find? r = some (.body params res rc rs t) → InputsOk P h params args →
    runR P ext fuel r h args ≠ .violation k

end IxCK.Resource

end

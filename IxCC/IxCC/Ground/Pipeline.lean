import Std.Data.HashSet
import IxCC.Src.Proof.NatMap
import IxCC.Lam.Erase.Proof.Correct
import IxCC.Recheck.Run
import IxCC.Recheck.Rc.Replay
import IxCC.Shape.Src.HookCore
import IxCC.Shape.Src.Produce
import IxCC.Ground.ExtraCheck
import IxCC.Ground.ArrayCheck
import IxCC.Ground.Claim
import IxCC.Shape.Src.ByteCheckTCore
import IxCC.Ground.NatEntryCheck

/-!
# Production `Denotes`-free pipeline grounding check (`IxCC.Ground.Pipeline`)

The decidable pipeline grounding and combined grounding+shape decisions (`groundCheck`,
`groundCheckRecheck`, `groundCheckRc`, `shapeRootB`, `groundShapeCheck`, `groundShapeCheckP`,
`groundShapeCheckRc`, `tier1Check`), moved from `IxCCCorrect.{GroundCheck,Compose,GroundShape}`
into production so `IxCC.Compile`, `IxCC.Exe.CertShaped`, and `IxCC.Cli` run the exact same
grounding checker that `IxCCCorrect` proves `Admits ∧ LayoutIs ∧ Tier1 ∧ Tier2` for.

Imports neither `IxCCGrounding`, `IxCCCorrect`, nor `IxCK.Kernel.Denotes`.
-/

set_option autoImplicit false

namespace IxCC.Correct

open IxCC.Src (Value Slot Term CId Program Levels)
open IxCC.Sem (Obs Lang)
open IxCC.Grounding

/-! ## The closure (a producer: the checks verify what it returns) -/

/-- The worklist of `reach`: at most `fuel` constants are expanded. -/
def reachGo (p : Program) : Nat → List CId → Std.HashSet CId → Array CId → Array CId
  | 0, _, _, sl => sl
  | _ + 1, [], _, sl => sl
  | fuel + 1, c :: todo, seen, sl =>
    let st := ((runTerms p c).flatMap constsOf).foldl
      (fun (st : Std.HashSet CId × Array CId × List CId) d =>
        if st.1.contains d then st else (st.1.insert d, st.2.1.push d, d :: st.2.2))
      (seen, sl, [])
    reachGo p fuel (todo ++ st.2.2.reverse) st.1 st.2.1

/-- The constants named by the terms SrcEval runs from `seeds`, in discovery order. -/
def reach (p : Program) (seeds : List CId) : List CId :=
  let seeds := seeds.eraseDups
  (reachGo p (p.size + seeds.length + 1) seeds
    (seeds.foldl (fun (s : Std.HashSet CId) c => s.insert c) {}) seeds.toArray).toList

/-- The constructors of the enumeration the root's declared type ends in (none at any other
result type). -/
def resultCtors (p : Program) (root : CId) : List CId :=
  match p.decl? root with
  | some d =>
    match (Src.Term.pis d.type).2 with
    | .const r [] => (enumCtors p r).getD []
    | _ => []
  | none => []

/-- The constants of a string literal's constructor form (`strPinsB` checks them in the closure). -/
def strLitPins (p : Program) : List CId :=
  [p.known.stringOfByteArray, p.known.byteArrayMk, p.wordCtor? .w8, p.known.bitVecOfFin,
    p.known.finMk, p.known.arrayMk, p.known.listNil, p.known.listCons].filterMap id

/-- **The closure the check runs on**, for one root: what the root and the enumeration pins reach,
and, where that holds a string literal, what the literal's constructor form reaches. -/
def closureOf (p : Program) (root : CId) : List CId :=
  let pins := [p.known.boolTrue, p.known.boolFalse].filterMap id ++ resultCtors p root
  let sl0 := reach p (root :: pins.filter (· != root))
  let sl := if (closureStrs p sl0).isEmpty then sl0
    else reach p (sl0 ++ (strLitPins p).filter (!sl0.contains ·))
  let refs := (sl.flatMap fun c => match p.table.resolveOf c with
    | some (.word ..) => (p.runtimeRefs c).map (·.1)
    | _ => []).eraseDups
  sl ++ refs.filter (!sl.contains ·)

/-- The fuel of the instance walk. -/
def instFuel : Nat := 1000000

/-! ## What the check reads off the artifact -/

/-- The kernel key of a Src constant under the reading (`Nat`'s where the reading has none). -/
def keyMap (rd : Src.KernelFront.Reading) : CId → KKey :=
  fun c => (rd.key? c).getD Ix.Kernel.natName

/-- The kernel level parameters of a Src constant, as stored. -/
def lpsMap (env : KEnv) (κ : CId → KKey) : CId → List Nat := fun c =>
  match env.find? (κ c) with
  | some ci => ci.toConstantVal.levelParams
  | none => []

/-- The constant a root's declared type ends in. -/
def resConst (p : Program) (root : CId) : Option CId :=
  match p.decl? root with
  | some d =>
    match (Src.Term.pis d.type).2 with
    | .const r [] => some r
    | _ => none
  | none => none

/-- **The root's first-order result type**, read off its declaration. -/
def resTy (p : Program) (root : CId) : Option FoTy :=
  (resConst p root).map fun r => if some r = p.known.nat then FoTy.nat else FoTy.enum r

/-- The number of parameters the root declares. -/
def arityOf (p : Program) (root : CId) : Nat :=
  match p.decl? root with
  | some d => (Src.Term.pis d.type).1.length
  | none => 0

/-! ## The view on the result enumeration's constructors -/

/-- A root's view: the compiler's reading of a source observation at the root's readback type. -/
abbrev View := Option Obs → Option (Option Obs)

/-- The compiler's observation of a SrcEval value (`Lang.obs` of the checked source). -/
def obsOf (I : Lam.Erase.Input) (v : Value) : Option Obs :=
  (Lam.Erase.eraseVal I v).bind Lam.Erase.Proof.obsV

/-- The index the root's view gives the field-less value of constructor `c`. -/
def viewTag (I : Lam.Erase.Input) (view : View) (c : CId) : Option Nat :=
  match view (obsOf I (.con c [] [] [])) with
  | some (some (.ctor t [])) => some t
  | _ => none

theorem viewTag_some {I : Lam.Erase.Input} {view : View} {c : CId} {t : Nat}
    (h : viewTag I view c = some t) :
    view (obsOf I (.con c [] [] [])) = some (some (.ctor t [])) := by
  unfold viewTag at h
  split at h
  · rename_i t' heq
    cases h
    exact heq
  · cases h

/-- **The claim's constructor list**: the listed constructors' addresses, by the index the view
gives each. -/
def enumAddrs (p : Program) (I : Lam.Erase.Input) (view : View) (cs : List CId) :
    List Ixon.Address :=
  (List.range cs.length).filterMap fun t =>
    (cs.find? fun c => viewTag I view c == some t).map p.addr

/-- A declaration of `c` as a constructor of `D` with no parameter and no field puts `c` in `cs`. -/
def ctorOfB (D : CId) (cs : List CId) (c : CId) : Src.Decl → Bool
  | .ctor _ _ D' _ 0 0 _ => decide (D' = D → c ∈ cs)
  | _ => true

/-- Every constructor the program declares for `D` with no parameter and no field is in `cs`. -/
def ctorsListedB (p : Program) (D : CId) (cs : List CId) : Bool :=
  p.consts.toList.all fun x => ctorOfB D cs x.1 x.2.decl

theorem ctorsListed_sound {p : Program} {D : CId} {cs : List CId}
    (h : ctorsListedB p D cs = true) {c : CId} {s : Bool} {lv i : Nat} {ty : Term}
    (hd : p.decl? c = some (.ctor s lv D i 0 0 ty)) : c ∈ cs := by
  unfold Program.decl? Program.entry? at hd
  cases he : p.consts.get? c with
  | none => rw [he] at hd; cases hd
  | some e =>
    rw [he] at hd
    simp only [Option.map_some, Option.some.injEq] at hd
    have hm := IxCC.Src.NatMap.mem_toList he
    have h1 : ctorOfB D cs c e.decl = true := List.all_eq_true.mp h (c, e) hm
    rw [hd] at h1
    have h2 : decide (D = D → c ∈ cs) = true := h1
    exact of_decide_eq_true h2 rfl

/-- **The result part of the check.** -/
def resultOkB (p : Program) (I : Lam.Erase.Input) (view : View)
    (key : Ixon.Address → Option KKey) (κ : CId → KKey) : FoTy → Bool
  | .nat => true
  | .enum D =>
    match enumCtors p D with
    | some cs =>
      decide ((enumAddrs p I view cs).length < 2 ^ 63) && ctorsListedB p D cs &&
        cs.all fun c => decide (I.lvls c = 0) &&
          match viewTag I view c with
          | some t => decide ((enumAddrs p I view cs)[t]? = some (p.addr c)) &&
              decide (key (p.addr c) = some (κ c))
          | none => false
    | none => false

/-- The claim's result type for a first-order result. -/
def resOf (p : Program) (I : Lam.Erase.Input) (view : View) : FoTy → ResTy
  | .nat => .nat
  | .enum D =>
    match enumCtors p D with
    | some cs => .enum (enumAddrs p I view cs)
    | none => .enum []

/-! ## The budget -/

/-- Whether the kernel terms in `todo` hold at most `fuel` nodes, counted as trees. -/
def kWithin : Nat → List KExpr → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | fuel + 1, e :: todo =>
    match e with
    | .app f a => kWithin fuel (f :: a :: todo)
    | .lam d b _ | .forallE d b _ => kWithin fuel (d :: b :: todo)
    | .letE t v b _ => kWithin fuel (t :: v :: b :: todo)
    | .proj _ _ e => kWithin fuel (e :: todo)
    | .fvar _ t => kWithin fuel (t :: todo)
    | _ => kWithin fuel todo

/-- The tree nodes the checks may walk: `2 ^ 24`. -/
def kBudget : Nat := 1 <<< 24

/-- The stored terms the checks read at a constant of the closure. -/
def storedTerms (p : Program) (env : KEnv) (κ : CId → KKey) (c : CId) : List KExpr :=
  let own := match env.find? (κ c) with
    | some (.defnInfo cv v _) => [cv.type, v]
    | some (.thmInfo cv v) => [cv.type, v]
    | some (.recInfo cv _ _ rules) => cv.type :: rules.map (·.rhs)
    | some ci => [ci.toConstantVal.type]
    | none => []
  let thm := match p.table.resolveOf c with
    | some (.eqn thm _) | some (.csimp _ _ thm) | some (.word _ _ thm) =>
      match env.find? (κ thm) with
      | some ci => [ci.toConstantVal.type]
      | none => []
    | _ => []
  own ++ thm

/-- **The budget**: the stored terms of the closure are within `kBudget` tree nodes. -/
def budgetB (p : Program) (env : KEnv) (κ : CId → KKey) (Sl : List CId) : Bool :=
  kWithin kBudget (Sl.flatMap (storedTerms p env κ))

/-! ## The grounding decision -/

/-- **The pipeline's grounding decision** on root `root` of `src`. -/
def groundOkB (src : Program) (ann : Src.Relevance.Ann) (I : Lam.Erase.Input) (view : View)
    (key : Ixon.Address → Option KKey) (target addr : Ixon.Address) (root : CId) (res : FoTy)
    (κ : CId → KKey) (lpsOf : CId → List Nat) (Sl : List CId) (env' : KEnv)
    (Inst : List (CId × Levels)) : Bool :=
  rootCheck src env' κ Sl ann root (List.replicate (arityOf src root) FoTy.nat) res &&
  groundCheckWPL src env' κ lpsOf ann Sl &&
  noCanonAB src env' κ Sl &&
  litDefsB env' &&
  instCheckB src env' κ lpsOf [root] Inst &&
  headRegimeSBL src env' κ lpsOf ann Sl &&
  decide (addr = target) &&
  decide (key target = some (κ root)) &&
  resultOkB src I view key κ res

theorem groundOkB_sound {src : Program} {ann : Src.Relevance.Ann} {I : Lam.Erase.Input}
    {view : View} {key : Ixon.Address → Option KKey} {target addr : Ixon.Address} {root : CId}
    {res : FoTy} {κ : CId → KKey} {lpsOf : CId → List Nat} {Sl : List CId} {env' : KEnv}
    {Inst : List (CId × Levels)}
    (h : groundOkB src ann I view key target addr root res κ lpsOf Sl env' Inst = true) :
    rootCheck src env' κ Sl ann root (List.replicate (arityOf src root) FoTy.nat) res = true ∧
    groundCheckWPL src env' κ lpsOf ann Sl = true ∧ noCanonAB src env' κ Sl = true ∧
    litDefsB env' = true ∧ instCheckB src env' κ lpsOf [root] Inst = true ∧
    headRegimeSBL src env' κ lpsOf ann Sl = true ∧ addr = target ∧
    key target = some (κ root) ∧ resultOkB src I view key κ res = true := by
  simp only [groundOkB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- **The first refusal, by name** (diagnostic: evaluated only when `groundOkB` is false). -/
def groundRefusal (src : Program) (ann : Src.Relevance.Ann) (I : Lam.Erase.Input) (view : View)
    (key : Ixon.Address → Option KKey) (target addr : Ixon.Address) (root : CId) (res : FoTy)
    (κ : CId → KKey) (lpsOf : CId → List Nat) (Sl : List CId) (env' : KEnv)
    (Inst : List (CId × Levels)) (walked : Bool) : String :=
  let args := List.replicate (arityOf src root) FoTy.nat
  let falseOf := fun (ps : List (String × Bool)) => ps.filterMap fun x => if x.2 then none else some x.1
  let parts : List (String × (Unit → Bool) × (Unit → String)) :=
    [("root", fun _ => rootCheck src env' κ Sl ann root args res,
        fun _ => ",".intercalate (falseOf (rootParts src env' κ Sl ann root args res))),
     ("check", fun _ => groundCheckWPL src env' κ lpsOf ann Sl,
        fun _ =>
          let bad := falseOf (checkPartsWPL src env' κ lpsOf ann Sl)
          ",".intercalate (if bad.isEmpty then ["punitSort"] else bad)),
     ("noCanon", fun _ => noCanonAB src env' κ Sl, fun _ => ""),
     ("litDefs", fun _ => litDefsB env', fun _ => ""),
     ("instCheck", fun _ => instCheckB src env' κ lpsOf [root] Inst,
        fun _ => if walked then "" else "the instance walk ran out of fuel"),
     ("headRegime", fun _ => headRegimeSBL src env' κ lpsOf ann Sl, fun _ => ""),
     ("target", fun _ => decide (addr = target) && decide (key target = some (κ root)),
        fun _ => if addr = target then "the reader's key for the target is not the reading's"
          else "root 0 is not the claimed address"),
     ("result", fun _ => resultOkB src I view key κ res, fun _ => "")]
  match parts.find? fun x => !x.2.1 () with
  | some (name, _, detail) =>
    let d := detail ()
    if d.isEmpty then name else s!"{name}: {d}"
  | none => "none"

/-- The claim's calling convention for a root the check accepts. -/
def abiOf (src : Program) (I : Lam.Erase.Input) (view : View) (root : CId) (res : FoTy) : Abi :=
  { params := List.replicate (arityOf src root) ArgTy.nat, result := resOf src I view res }

/-- **The pipeline's grounding check**: decides that the checked source agrees with the kernel's
reading of the admitted environment at `target`, returning the validated `Abi`. -/
def groundCheck (k : Src.KernelFront.Kernel) (src : Program) (checked : Src.Relevance.Checked)
    (ann : Src.Relevance.Ann) (view : View) (target : Ixon.Address) : Except String Abi :=
  match src.roots.head? with
  | none => .error "noRoot"
  | some (addr, root) =>
    match resTy src root with
    | none => .error "resultType: the root's declared type does not end in a constant"
    | some res =>
      let κ := keyMap k.rd
      let Sl := closureOf src root
      if budgetB src k.acc.env κ Sl then
        let lpsOf := lpsMap k.acc.env κ
        let env' := selEnv src k.acc.env κ Sl
        let walk := instWalk src [root] instFuel
        let Inst := walk.getD []
        let cx := k.acc.ctx
        let key : Ixon.Address → Option KKey :=
          fun a => (cx.keyAt (Src.KernelFront.kaddr a)).toOption
        let I := Lam.Erase.Input.ofProgram src checked
        if groundOkB src ann I view key target addr root res κ lpsOf Sl env' Inst then
          .ok (abiOf src I view root res)
        else
          .error (groundRefusal src ann I view key target addr root res κ lpsOf Sl env' Inst
            walk.isSome)
      else
        .error "budget: the kernel's stored terms of the root's closure exceed 2^24 tree nodes"

/-- **`groundCheck` on what `Recheck.run` checked** (immortal and zero-RC). -/
def groundCheckRecheck (inp : Recheck.Input) (c : Recheck.Cert) (a : Recheck.Artifact)
    (target : Ixon.Address) : Except String Abi :=
  groundCheck inp.kernel a.src a.checked c.relevance (a.front.view 0) target

/-- **`groundCheck` on what `RcReplay` checked** (plain-RC). -/
def groundCheckRc (inp : Recheck.Input) (c : Recheck.RcReplay.Cert) (a : Recheck.RcReplay.Artifact)
    (target : Ixon.Address) : Except String Abi :=
  groundCheck inp.kernel a.front.src a.front.checked c.base.relevance (a.front.view 0) target

/-! ## Combined grounding + shape check (`groundShapeCheck`, `groundShapeCheckRc`, `tier1Check`) -/

/-- **The shape side of the combined check** at root `root` of `n` parameters and first-order
result type `res`. -/
def shapeRootB (src : Program) (sc : SrcShape.Cert) (root : CId) (n : Nat) : FoTy → Bool
  | .nat =>
    decide ((root, ([] : Levels), Shape.arrows (List.replicate n .nat) .nat) ∈ sc.insts) &&
      decide (Recheck.resultTy src root = some .nat)
  | .enum D =>
    decide ((root, ([] : Levels), Shape.arrows (List.replicate n .nat) (.enum D)) ∈ sc.insts) &&
      (SrcShape.lookupEnum sc.enums D).isSome

/-- **The pipeline grounding check with the shape check (immortal / zero-RC)**:
`groundCheckRecheck` then `SrcShape.certOk` and `shapeRootB` at root 0. -/
def groundShapeCheck (inp : Recheck.Input) (c : Recheck.Cert) (a : Recheck.Artifact)
    (sc : SrcShape.Cert) (target : Ixon.Address) : Except String Abi :=
  match groundCheckRecheck inp c a target with
  | .error e => .error e
  | .ok abi =>
    match a.src.roots.head? with
    | none => .error "noRoot"
    | some (_, root) =>
      match resTy a.src root with
      | none => .error "resultType"
      | some res =>
        if SrcShape.certOk a.src sc then
          if shapeRootB a.src sc root (arityOf a.src root) res then .ok abi
          else .error "shape: the certificate does not list root 0 at its first-order type"
        else .error "shape: certOk refused the certificate"

/-- The same, with the certificate the untrusted producer proposes for root 0 (at most 4000
steps). -/
def groundShapeCheckP (inp : Recheck.Input) (c : Recheck.Cert) (a : Recheck.Artifact)
    (target : Ixon.Address) : Except String Abi :=
  match a.src.roots.head? with
  | none => .error "noRoot"
  | some (_, root) =>
    let sc := SrcShape.Produce.produce a.src root 400 4000
    if sc.insts.length < 4000 then groundShapeCheck inp c a sc target
    else .error "shape: the producer did not converge (4000 instances)"

/-- **The pipeline grounding check with the shape check (plain-RC)**:
`groundCheckRc` then `SrcShape.certOk` and `shapeRootB` at root 0 on `rc.front.src`. -/
def groundShapeCheckRc (inp : Recheck.Input) (c : Recheck.RcReplay.Cert)
    (rc : Recheck.RcReplay.Artifact) (sc : SrcShape.Cert) (target : Ixon.Address) :
    Except String Abi :=
  match groundCheckRc inp c rc target with
  | .error e => .error e
  | .ok abi =>
    match rc.front.src.roots.head? with
    | none => .error "noRoot"
    | some (_, root) =>
      match resTy rc.front.src root with
      | none => .error "resultType"
      | some res =>
        if SrcShape.certOk rc.front.src sc then
          if shapeRootB rc.front.src sc root (arityOf rc.front.src root) res then .ok abi
          else .error "shape: the certificate does not list root 0 at its first-order type"
        else .error "shape: certOk refused the certificate"

/-- **The plain-RC combined check on a replayed RC front**: `groundShapeCheckRc` reads only the
artifact's front and the certificate's relevance, so this is the same decision on a
`RcReplay.Front` alone. It grounds plain-RC `--opt` builds, whose replay (`runOptRc`) keeps the
front `RcReplay.runFrontUnified` produces for the certificate's RC part. -/
def groundShapeCheckRcFront (inp : Recheck.Input) (c : Recheck.RcReplay.Cert)
    (f : Recheck.RcReplay.Front) (sc : SrcShape.Cert) (target : Ixon.Address) :
    Except String Abi :=
  match groundCheck inp.kernel f.src f.checked c.base.relevance (f.view 0) target with
  | .error e => .error e
  | .ok abi =>
    match f.src.roots.head? with
    | none => .error "noRoot"
    | some (_, root) =>
      match resTy f.src root with
      | none => .error "resultType"
      | some res =>
        if SrcShape.certOk f.src sc then
          if shapeRootB f.src sc root (arityOf f.src root) res then .ok abi
          else .error "shape: the certificate does not list root 0 at its first-order type"
        else .error "shape: certOk refused the certificate"

/-- **The tier-1 check**: the committed environment the checker ingested has the claim's root and
role table, and the combined check accepts the claim's target at the claim's calling convention. -/
def tier1Check (claim : Claim) (inp : Recheck.Input) (c : Recheck.Cert) (a : Recheck.Artifact)
    (sc : SrcShape.Cert) : Bool :=
  decide (inp.env.root = claim.env) && decide (inp.env.bindingAddress = some claim.roleTable) &&
    match groundShapeCheck inp c a sc claim.target with
    | .ok abi => decide (abi = claim.abi)
    | .error _ => false

/-- **The tier-1 check on the plain-RC route**: `tier1Check` with the combined check on the
plain-RC artifact (`groundShapeCheckRc`). -/
def tier1CheckRc (claim : Claim) (inp : Recheck.Input) (c : Recheck.RcReplay.Cert)
    (rc : Recheck.RcReplay.Artifact) (sc : SrcShape.Cert) : Bool :=
  decide (inp.env.root = claim.env) && decide (inp.env.bindingAddress = some claim.roleTable) &&
    match groundShapeCheckRc inp c rc sc claim.target with
    | .ok abi => decide (abi = claim.abi)
    | .error _ => false

/-! ## Unified Extended Grounding Dispatchers (`S1-06`, `S1-07`)

Production `Denotes`-free extended grounding dispatchers unifying:
- **`FoTyExtP` / `ExtSchemaP` / `groundCheckExt` / `groundCheckExtRecheck` / `groundCheckExtFir`**:
  extended first-order root ABIs (`Nat`, `Enum`, `Word`, `Option`, `Prod`, `List`, `ByteArray`),
  mirroring `IxCCGrounding.RootCheckExt`'s decidable checks.
- **`groundCheckCsimpQuot`**: `.csimp` + `Quot` widened typed-let pipeline dispatcher.

Exact semantic equivalence and end-to-end soundness theorems over `Ix.Kernel.Model` are proved in
`IxCCCorrect.GroundExt` (preserving the strict import boundary: production `IxCC` imports neither
`IxCCGrounding`, `IxCCCorrect`, nor `IxCK.Kernel.Denotes`). -/

/-- Production extended first-order ABI types (mirror of `IxCC.Grounding.FoTyExt`). -/
inductive FoTyExtP where
  | nat
  | enum (ind : CId)
  | word (w : IxCC.Src.Width)
  | option (t : FoTyExtP)
  | pair (a b : FoTyExtP)
  | list (t : FoTyExtP)
  | byteArray
  | array (t : FoTyExtP)
  deriving DecidableEq, Repr

/-- Conservative embedding of `FoTy` into `FoTyExtP`. -/
def FoTy.toExtP : FoTy → FoTyExtP
  | .nat => .nat
  | .enum D => .enum D

/-- Production schema for one fixed-width word type. -/
structure WordSchemaP where
  ind : CId
  ofNat : CId
  deriving DecidableEq, Repr

/-- Production schema for polymorphic `Option`. -/
structure OptionSchemaP where
  ind : CId
  noneCtor : CId
  someCtor : CId
  deriving DecidableEq, Repr

/-- Production schema for polymorphic `Prod`. -/
structure PairSchemaP where
  ind : CId
  mkCtor : CId
  deriving DecidableEq, Repr

/-- Production schema for polymorphic `List`. -/
structure ListSchemaP where
  ind : CId
  nilCtor : CId
  consCtor : CId
  deriving DecidableEq, Repr

/-- Production schema for `ByteArray` and its underlying `Array` wrapper. -/
structure ByteArraySchemaP where
  ind : CId
  mkCtor : CId
  arrayInd : CId
  arrayMkCtor : CId
  deriving DecidableEq, Repr

/-- Production constant-ID schema for `FoTyExtP` (mirror of `IxCC.Grounding.ExtSchema`). -/
structure ExtSchemaP where
  word : IxCC.Src.Width → WordSchemaP
  opt : OptionSchemaP
  pair : PairSchemaP
  list : ListSchemaP
  byteArray : ByteArraySchemaP

/-- Kernel type expression of a production extended first-order type at universe level `0`. -/
def FoTyExtP.kexpr (sch : ExtSchemaP) (κ : CId → KKey) : FoTyExtP → KExpr
  | .nat => .const Ix.Kernel.natName []
  | .enum D => .const (κ D) []
  | .word w => .const (κ (sch.word w).ind) []
  | .option t => .app (.const (κ sch.opt.ind) [.zero]) (t.kexpr sch κ)
  | .pair a b => .app (.app (.const (κ sch.pair.ind) [.zero, .zero]) (a.kexpr sch κ)) (b.kexpr sch κ)
  | .list t => .app (.const (κ sch.list.ind) [.zero]) (t.kexpr sch κ)
  | .byteArray => .const (κ sch.byteArray.ind) []
  | .array t => .app (.const (κ sch.byteArray.arrayInd) [.zero]) (t.kexpr sch κ)

def natTypeStoredPB (env : KEnv) : Bool :=
  (match env.find? Ix.Kernel.natName with
   | some ci => ci.toConstantVal.levelParams == [] &&
       decide (ci.toConstantVal.type = .sort (.succ .zero))
   | none => false) &&
  (match env.find? Ix.Kernel.natZeroName with
   | some (.ctorInfo cv 0 0) =>
     cv.name == Ix.Kernel.natZeroName && cv.levelParams == [] && decide (cv.type = natK)
   | _ => false) &&
  (match env.find? Ix.Kernel.natSuccName with
   | some (.ctorInfo cv 0 1) =>
     cv.name == Ix.Kernel.natSuccName && cv.levelParams == [] &&
       decide (cv.type = .forallE natK natK bmN)
   | _ => false)

def enumTypeStoredPB (p : Program) (env : KEnv) (κ : CId → KKey) (Sl : List CId)
    (D : CId) : Bool :=
  enumStoredB p env κ Sl D &&
  match env.find? (κ D) with
  | some ci => ci.toConstantVal.levelParams == [] &&
      decide (ci.toConstantVal.type = .sort (.succ .zero))
  | none => false

def wordTypeStoredPB (env : KEnv) (κ : CId → KKey) (ws : WordSchemaP) : Bool :=
  (match env.find? (κ ws.ind) with
   | some ci => ci.toConstantVal.levelParams == [] &&
       decide (ci.toConstantVal.type = .sort (.succ .zero))
   | none => false) &&
  (match env.find? (κ ws.ofNat) with
   | some ci =>
     match ci.toConstantVal.type with
     | .forallE d b _ =>
       ci.toConstantVal.levelParams == [] &&
       decide (d = natK) && decide (b = .const (κ ws.ind) [])
     | _ => false
   | none => false)

def optionTypeStoredPB (env : KEnv) (κ : CId → KKey) (os : OptionSchemaP) : Bool :=
  (match env.find? (κ os.ind) with
   | some ci =>
     match ci.toConstantVal.levelParams, ci.toConstantVal.type with
     | [u], .forallE d b _ =>
       decide (d = .sort (.succ (.param u))) && decide (b = .sort (.succ (.param u)))
     | _, _ => false
   | none => false) &&
  (match env.find? (κ os.noneCtor) with
   | some ci =>
     match ci.toConstantVal.levelParams, ci.toConstantVal.type with
     | [u], .forallE d b _ =>
       decide (d = .sort (.succ (.param u))) &&
       decide (b = .app (.const (κ os.ind) [.param u]) (.bvar 0))
     | _, _ => false
   | none => false) &&
  (match env.find? (κ os.someCtor) with
   | some ci =>
     match ci.toConstantVal.levelParams, ci.toConstantVal.type with
     | [u], .forallE d1 (.forallE d2 b _) _ =>
       decide (d1 = .sort (.succ (.param u))) &&
       decide (d2 = .bvar 0) &&
       decide (b = .app (.const (κ os.ind) [.param u]) (.bvar 1))
     | _, _ => false
   | none => false)

def pairTypeStoredPB (env : KEnv) (κ : CId → KKey) (ps : PairSchemaP) : Bool :=
  (match env.find? (κ ps.ind) with
   | some ci =>
     match ci.toConstantVal.levelParams, ci.toConstantVal.type with
     | [u, v], .forallE d1 (.forallE d2 (.sort s) _) _ =>
       decide (d1 = .sort (.succ (.param u))) &&
       decide (d2 = .sort (.succ (.param v))) &&
       decide (levelEval (fun _ => 0) s = 1)
     | _, _ => false
   | none => false) &&
  (match env.find? (κ ps.mkCtor) with
   | some ci =>
     match ci.toConstantVal.levelParams, ci.toConstantVal.type with
     | [u, v], .forallE d1 (.forallE d2 (.forallE d3 (.forallE d4 b _) _) _) _ =>
       decide (d1 = .sort (.succ (.param u))) &&
       decide (d2 = .sort (.succ (.param v))) &&
       decide (d3 = .bvar 1) &&
       decide (d4 = .bvar 1) &&
       decide (b = .app (.app (.const (κ ps.ind) [.param u, .param v]) (.bvar 3)) (.bvar 2))
     | _, _ => false
   | none => false)

def listTypeStoredPB (env : KEnv) (κ : CId → KKey) (ls : ListSchemaP) : Bool :=
  (match env.find? (κ ls.ind) with
   | some ci =>
     match ci.toConstantVal.levelParams, ci.toConstantVal.type with
     | [u], .forallE d b _ =>
       decide (d = .sort (.succ (.param u))) && decide (b = .sort (.succ (.param u)))
     | _, _ => false
   | none => false) &&
  (match env.find? (κ ls.nilCtor) with
   | some ci =>
     match ci.toConstantVal.levelParams, ci.toConstantVal.type with
     | [u], .forallE d b _ =>
       decide (d = .sort (.succ (.param u))) &&
       decide (b = .app (.const (κ ls.ind) [.param u]) (.bvar 0))
     | _, _ => false
   | none => false) &&
  (match env.find? (κ ls.consCtor) with
   | some ci =>
     match ci.toConstantVal.levelParams, ci.toConstantVal.type with
     | [u], .forallE d1 (.forallE d2 (.forallE d3 b _) _) _ =>
       decide (d1 = .sort (.succ (.param u))) &&
       decide (d2 = .bvar 0) &&
       decide (d3 = .app (.const (κ ls.ind) [.param u]) (.bvar 1)) &&
       decide (b = .app (.const (κ ls.ind) [.param u]) (.bvar 2))
     | _, _ => false
   | none => false)

def byteArrayTypeStoredPB (env : KEnv) (κ : CId → KKey) (ls : ListSchemaP)
    (w8 : WordSchemaP) (bs : ByteArraySchemaP) : Bool :=
  wordTypeStoredPB env κ w8 &&
  listTypeStoredPB env κ ls &&
  (match env.find? (κ bs.arrayInd) with
   | some ci =>
     match ci.toConstantVal.levelParams, ci.toConstantVal.type with
     | [u], .forallE d b _ =>
       decide (d = .sort (.succ (.param u))) && decide (b = .sort (.succ (.param u)))
     | _, _ => false
   | none => false) &&
  (match env.find? (κ bs.arrayMkCtor) with
   | some ci =>
     match ci.toConstantVal.levelParams, ci.toConstantVal.type with
     | [u], .forallE d1 (.forallE d2 b _) _ =>
       decide (d1 = .sort (.succ (.param u))) &&
       decide (d2 = .app (.const (κ ls.ind) [.param u]) (.bvar 0)) &&
       decide (b = .app (.const (κ bs.arrayInd) [.param u]) (.bvar 1))
     | _, _ => false
   | none => false) &&
  (match env.find? (κ bs.ind) with
   | some ci => ci.toConstantVal.levelParams == [] &&
       decide (ci.toConstantVal.type = .sort (.succ .zero))
   | none => false) &&
  (match env.find? (κ bs.mkCtor) with
   | some ci =>
     match ci.toConstantVal.type with
     | .forallE d b _ =>
       ci.toConstantVal.levelParams == [] &&
       decide (d = .app (.const (κ bs.arrayInd) [.zero]) (.const (κ w8.ind) [])) &&
       decide (b = .const (κ bs.ind) [])
     | _ => false
   | none => false)

/-- The `Array` half of `byteArrayTypeStoredPB` (mirror of `IxCC.Grounding.arrayTypeStoredB`). -/
def arrayTypeStoredPB (env : KEnv) (κ : CId → KKey) (ls : ListSchemaP)
    (bs : ByteArraySchemaP) : Bool :=
  listTypeStoredPB env κ ls &&
  (match env.find? (κ bs.arrayInd) with
   | some ci =>
     match ci.toConstantVal.levelParams, ci.toConstantVal.type with
     | [u], .forallE d b _ =>
       decide (d = .sort (.succ (.param u))) && decide (b = .sort (.succ (.param u)))
     | _, _ => false
   | none => false) &&
  (match env.find? (κ bs.arrayMkCtor) with
   | some ci =>
     match ci.toConstantVal.levelParams, ci.toConstantVal.type with
     | [u], .forallE d1 (.forallE d2 b _) _ =>
       decide (d1 = .sort (.succ (.param u))) &&
       decide (d2 = .app (.const (κ ls.ind) [.param u]) (.bvar 0)) &&
       decide (b = .app (.const (κ bs.arrayInd) [.param u]) (.bvar 1))
     | _, _ => false
   | none => false)

def extTypeStoredPB (p : Program) (env : KEnv) (sch : ExtSchemaP) (κ : CId → KKey)
    (Sl : List CId) : FoTyExtP → Bool
  | .nat => natTypeStoredPB env
  | .enum D => enumTypeStoredPB p env κ Sl D
  | .word w => natTypeStoredPB env && wordTypeStoredPB env κ (sch.word w)
  | .option t => optionTypeStoredPB env κ sch.opt && extTypeStoredPB p env sch κ Sl t
  | .pair a b => pairTypeStoredPB env κ sch.pair &&
      extTypeStoredPB p env sch κ Sl a && extTypeStoredPB p env sch κ Sl b
  | .list t => listTypeStoredPB env κ sch.list && extTypeStoredPB p env sch κ Sl t
  | .byteArray => natTypeStoredPB env &&
      byteArrayTypeStoredPB env κ sch.list (sch.word .w8) sch.byteArray
  | .array t => arrayTypeStoredPB env κ sch.list sch.byteArray && extTypeStoredPB p env sch κ Sl t

/-- Production extended root check (mirror of `IxCC.Grounding.rootCheckExt`). -/
def rootCheckExtPB (p : Program) (env : KEnv) (sch : ExtSchemaP) (κ : CId → KKey)
    (Sl : List CId) (ann : Src.Relevance.Ann) (root : CId)
    (args : List FoTyExtP) (res : FoTyExtP) : Bool :=
  decide (root ∈ Sl) &&
  (lvlsOf p root == 0 &&
    match constClass ann root with
    | some r => r.irrAt [] == false
    | none => false) &&
  (match env.find? (κ root) with
   | some ci => ci.toConstantVal.levelParams == [] &&
       decide (ci.toConstantVal.type =
         piTele (args.map fun t => (t.kexpr sch κ, { pw := Ix.Kernel.PropWhen.never }))
           (res.kexpr sch κ))
   | none => false) &&
  args.all (extTypeStoredPB p env sch κ Sl) &&
  extTypeStoredPB p env sch κ Sl res

/-- Production extended first-order value check (mirror of `IxCC.Grounding.foValExtB`). -/
def foValExtPB (p : Program) (sch : ExtSchemaP) (κ : CId → KKey) :
    FoTyExtP → Value → KExpr → Bool
  | .nat, .lit n, e => decide (e = litE n)
  | .enum D, .con c _ [] [], e =>
    decide (e = .const (κ c) []) &&
    match enumCtors p D with
    | some cs => decide (c ∈ cs)
    | none => false
  | .word w,
      .con c [] [] [.con bv [] [.val (.lit b)] [.con fin [] [.val (.lit s)] [.lit n, .irr none [] []]]],
      .app (.const k []) (.lit (.natVal n')) =>
    decide (k = κ (sch.word w).ofNat) &&
    decide (n = n') &&
    decide (n < w.size) &&
    decide (p.wordCtor? w = some c) &&
    decide (p.known.bitVecOfFin = some bv) &&
    decide (p.known.finMk = some fin) &&
    decide (b = w.bits) &&
    decide (s = w.size)
  | .option t, .con c [0] [_] [], .app (.const k [.zero]) te =>
    decide (c = sch.opt.noneCtor) &&
    decide (k = κ sch.opt.noneCtor) &&
    decide (te = t.kexpr sch κ)
  | .option t, .con c [0] [_] [v], .app (.app (.const k [.zero]) te) e =>
    decide (c = sch.opt.someCtor) &&
    decide (k = κ sch.opt.someCtor) &&
    decide (te = t.kexpr sch κ) &&
    foValExtPB p sch κ t v e
  | .pair a b, .con c [0, 0] [_, _] [va, vb],
      .app (.app (.app (.app (.const k [.zero, .zero]) ta) tb) ea) eb =>
    decide (c = sch.pair.mkCtor) &&
    decide (k = κ sch.pair.mkCtor) &&
    decide (ta = a.kexpr sch κ) &&
    decide (tb = b.kexpr sch κ) &&
    foValExtPB p sch κ a va ea &&
    foValExtPB p sch κ b vb eb
  | .list t, .con c [0] [_] [], .app (.const k [.zero]) te =>
    decide (c = sch.list.nilCtor) &&
    decide (k = κ sch.list.nilCtor) &&
    decide (te = t.kexpr sch κ)
  | .list t, .con c [0] [_] [vh, vt],
      .app (.app (.app (.const k [.zero]) te) eh) et =>
    decide (c = sch.list.consCtor) &&
    decide (k = κ sch.list.consCtor) &&
    decide (te = t.kexpr sch κ) &&
    foValExtPB p sch κ t vh eh &&
    foValExtPB p sch κ (.list t) vt et
  | .byteArray,
      .con c1 [] [] [.con c2 [0] [_] [vList]],
      .app (.const k1 []) (.app (.app (.const k2 [.zero]) (.const kU8 [])) eList) =>
    decide (c1 = sch.byteArray.mkCtor) &&
    decide (c2 = sch.byteArray.arrayMkCtor) &&
    decide (k1 = κ sch.byteArray.mkCtor) &&
    decide (k2 = κ sch.byteArray.arrayMkCtor) &&
    decide (kU8 = κ (sch.word .w8).ind) &&
    foValExtPB p sch κ (.list (.word .w8)) vList eList
  | _, _, _ => false

/-- Production result-side reading (mirror of `IxCC.Grounding.FoValExtR`): `foValExtPB` with a
word read through `Program.asWord?`, so a returned word may carry any level lists, parameter slots
and proof field. Arguments keep the exact tower (`foValExtPB`). -/
def foValExtRPB (p : Program) (sch : ExtSchemaP) (κ : CId → KKey) :
    FoTyExtP → Value → KExpr → Bool
  | .nat, .lit n, e => decide (e = litE n)
  | .enum D, .con c _ [] [], e =>
    decide (e = .const (κ c) []) &&
    match enumCtors p D with
    | some cs => decide (c ∈ cs)
    | none => false
  | .word w, v, .app (.const k []) (.lit (.natVal n)) =>
    decide (k = κ (sch.word w).ofNat) &&
    decide (p.asWord? w v = some n)
  | .option t, .con c [0] [_] [], .app (.const k [.zero]) te =>
    decide (c = sch.opt.noneCtor) &&
    decide (k = κ sch.opt.noneCtor) &&
    decide (te = t.kexpr sch κ)
  | .option t, .con c [0] [_] [v], .app (.app (.const k [.zero]) te) e =>
    decide (c = sch.opt.someCtor) &&
    decide (k = κ sch.opt.someCtor) &&
    decide (te = t.kexpr sch κ) &&
    foValExtRPB p sch κ t v e
  | .pair a b, .con c [0, 0] [_, _] [va, vb],
      .app (.app (.app (.app (.const k [.zero, .zero]) ta) tb) ea) eb =>
    decide (c = sch.pair.mkCtor) &&
    decide (k = κ sch.pair.mkCtor) &&
    decide (ta = a.kexpr sch κ) &&
    decide (tb = b.kexpr sch κ) &&
    foValExtRPB p sch κ a va ea &&
    foValExtRPB p sch κ b vb eb
  | .list t, .con c [0] [_] [], .app (.const k [.zero]) te =>
    decide (c = sch.list.nilCtor) &&
    decide (k = κ sch.list.nilCtor) &&
    decide (te = t.kexpr sch κ)
  | .list t, .con c [0] [_] [vh, vt],
      .app (.app (.app (.const k [.zero]) te) eh) et =>
    decide (c = sch.list.consCtor) &&
    decide (k = κ sch.list.consCtor) &&
    decide (te = t.kexpr sch κ) &&
    foValExtRPB p sch κ t vh eh &&
    foValExtRPB p sch κ (.list t) vt et
  | .byteArray,
      .con c1 [] [] [.con c2 [0] [_] [vList]],
      .app (.const k1 []) (.app (.app (.const k2 [.zero]) (.const kU8 [])) eList) =>
    decide (c1 = sch.byteArray.mkCtor) &&
    decide (c2 = sch.byteArray.arrayMkCtor) &&
    decide (k1 = κ sch.byteArray.mkCtor) &&
    decide (k2 = κ sch.byteArray.arrayMkCtor) &&
    decide (kU8 = κ (sch.word .w8).ind) &&
    foValExtRPB p sch κ (.list (.word .w8)) vList eList
  | .array t, .con c [0] [_] [vList], .app (.app (.const k [.zero]) te) eList =>
    decide (c = sch.byteArray.arrayMkCtor) &&
    decide (k = κ sch.byteArray.arrayMkCtor) &&
    decide (te = t.kexpr sch κ) &&
    foValExtRPB p sch κ (.list t) vList eList
  | _, _, _ => false

/-- Production extended first-order arguments check (mirror of `IxCC.Grounding.foArgsExtB`). -/
def foArgsExtPB (p : Program) (sch : ExtSchemaP) (κ : CId → KKey) :
    List FoTyExtP → List Value → List KExpr → Bool
  | [], [], [] => true
  | t :: ts, x :: xs, e :: es => foValExtPB p sch κ t x e && foArgsExtPB p sch κ ts xs es
  | _, _, _ => false

/-- Production extended grounding decision over `FoTyExtP` (distinct name from
`IxCCCorrect.VerifySound.groundOkExtB`). -/
def groundOkExtProdB (src : Program) (sch : ExtSchemaP) (ann : Src.Relevance.Ann)
    (key : Ixon.Address → Option KKey) (target addr : Ixon.Address) (root : CId)
    (args : List FoTyExtP) (res : FoTyExtP)
    (κ : CId → KKey) (lpsOf : CId → List Nat) (Sl : List CId) (env' : KEnv)
    (Inst : List (CId × Levels)) : Bool :=
  rootCheckExtPB src env' sch κ Sl ann root args res &&
  groundCheckWPL src env' κ lpsOf ann Sl &&
  noCanonAB src env' κ Sl &&
  litDefsB env' &&
  instCheckB src env' κ lpsOf [root] Inst &&
  headRegimeSBL src env' κ lpsOf ann Sl &&
  decide (addr = target) &&
  decide (key target = some (κ root))

theorem groundOkExtProdB_sound {src : Program} {sch : ExtSchemaP} {ann : Src.Relevance.Ann}
    {key : Ixon.Address → Option KKey} {target addr : Ixon.Address} {root : CId}
    {args : List FoTyExtP} {res : FoTyExtP}
    {κ : CId → KKey} {lpsOf : CId → List Nat} {Sl : List CId} {env' : KEnv}
    {Inst : List (CId × Levels)}
    (h : groundOkExtProdB src sch ann key target addr root args res κ lpsOf Sl env' Inst = true) :
    rootCheckExtPB src env' sch κ Sl ann root args res = true ∧
    groundCheckWPL src env' κ lpsOf ann Sl = true ∧
    noCanonAB src env' κ Sl = true ∧
    litDefsB env' = true ∧
    instCheckB src env' κ lpsOf [root] Inst = true ∧
    headRegimeSBL src env' κ lpsOf ann Sl = true ∧
    addr = target ∧
    key target = some (κ root) := by
  simp only [groundOkExtProdB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- **Closure extended with `.csimp` redirect targets and container constructors** (untrusted
producer; verified by the checks). -/
def closureOfExt (p : Program) (root : CId) (extraSeeds : List CId := []) : List CId :=
  let base := closureOf p root
  let seeds := (base ++ extraSeeds).eraseDups
  let sl := reach p seeds
  let csimpTargets := (sl.filterMap fun c =>
    match p.table.resolveOf c with
    | some (.csimp g _ _) => some g
    | _ => none).eraseDups
  let sl2 := reach p (sl ++ csimpTargets.filter (!sl.contains ·))
  let refs := (sl2.flatMap fun c => match p.table.resolveOf c with
    | some (.word ..) => (p.runtimeRefs c).map (·.1)
    | _ => []).eraseDups
  sl2 ++ refs.filter (!sl2.contains ·)

/-- **Production unified extended grounding check (`groundCheckExt`)**: decides extended
first-order root grounding (`FoTyExtP`: `Nat`, `Enum`, `Word`, `Option`, `Prod`, `List`,
`ByteArray`) on root 0 of `src`. -/
def groundCheckExt (k : Src.KernelFront.Kernel) (src : Program) (ann : Src.Relevance.Ann)
    (sch : ExtSchemaP) (args : List FoTyExtP) (res : FoTyExtP) (target : Ixon.Address)
    (extraSeeds : List CId := []) : Except String (List FoTyExtP × FoTyExtP) :=
  match src.roots.head? with
  | none => .error "noRoot"
  | some (addr, root) =>
    let κ := keyMap k.rd
    let Sl := closureOfExt src root extraSeeds
    if budgetB src k.acc.env κ Sl then
      let lpsOf := lpsMap k.acc.env κ
      let env' := selEnv src k.acc.env κ Sl
      let Inst := (instWalk src [root] instFuel).getD []
      let cx := k.acc.ctx
      let key : Ixon.Address → Option KKey :=
        fun a => (cx.keyAt (Src.KernelFront.kaddr a)).toOption
      if groundOkExtProdB src sch ann key target addr root args res κ lpsOf Sl env' Inst then
        .ok (args, res)
      else
        .error "groundCheckExt: extended grounding check refused"
    else
      .error "budget: the kernel's stored terms of the root's closure exceed 2^24 tree nodes"

/-- **`groundCheckExt` on a `Recheck.Artifact`** (immortal / zero-RC checked artifact). -/
def groundCheckExtRecheck (inp : Recheck.Input) (c : Recheck.Cert) (a : Recheck.Artifact)
    (sch : ExtSchemaP) (args : List FoTyExtP) (res : FoTyExtP) (target : Ixon.Address)
    (extraSeeds : List CId := []) : Except String (List FoTyExtP × FoTyExtP) :=
  groundCheckExt inp.kernel a.src c.relevance sch args res target extraSeeds

/-- **`groundCheckExt` combined with FIR export arity validation (`groundCheckExtFir`)**:
verifies extended grounding on `a.src` and checks that `a.fir`'s exported root function matches
the extended ABI argument count. -/
def groundCheckExtFir (inp : Recheck.Input) (c : Recheck.Cert) (a : Recheck.Artifact)
    (sch : ExtSchemaP) (args : List FoTyExtP) (res : FoTyExtP) (target : Ixon.Address)
    (extraSeeds : List CId := []) : Except String (List FoTyExtP × FoTyExtP) :=
  match groundCheckExtRecheck inp c a sch args res target extraSeeds with
  | .error e => .error e
  | .ok sig =>
    match a.fir.exports.head? with
    | none => .error "groundCheckExtFir: no FIR export"
    | some fid =>
      match a.fir.fun? fid with
      | none => .error "groundCheckExtFir: missing FIR export function"
      | some fn =>
        if fn.params.length == args.length then .ok sig
        else .error "groundCheckExtFir: FIR root arity mismatch"

/-! ### `.csimp` + `Quot` widened pipeline dispatcher (`groundCheckCsimpQuot`) -/

/-- Production `.csimp` + `Quot` widened grounding decision. -/
def groundOkCsimpQuotB (src : Program) (ann : Src.Relevance.Ann)
    (key : Ixon.Address → Option KKey) (target addr : Ixon.Address) (root : CId)
    (κ : CId → KKey) (lpsOf : CId → List Nat) (Sl : List CId) (env' : KEnv)
    (Inst : List (CId × Levels)) : Bool :=
  groundCheckWPLCsimpQuot src env' κ lpsOf ann Sl &&
  noCanonAB src env' κ Sl &&
  litDefsB env' &&
  instCheckB src env' κ lpsOf [root] Inst &&
  headRegimeSBL src env' κ lpsOf ann Sl &&
  quotInstUniformB src Inst &&
  decide (root ∈ Sl) &&
  decide (addr = target) &&
  decide (key target = some (κ root))

/-- **Production `.csimp` + `Quot` widened pipeline dispatcher (`groundCheckCsimpQuot`)**. -/
def groundCheckCsimpQuot (k : Src.KernelFront.Kernel) (src : Program) (ann : Src.Relevance.Ann)
    (target : Ixon.Address) (extraSeeds : List CId := []) : Except String CId :=
  match src.roots.head? with
  | none => .error "noRoot"
  | some (addr, root) =>
    let κ := keyMap k.rd
    let Sl := closureOfExt src root extraSeeds
    if budgetB src k.acc.env κ Sl then
      let lpsOf := lpsMap k.acc.env κ
      let env' := selEnv src k.acc.env κ Sl
      let Inst := (instWalk src [root] instFuel).getD []
      let cx := k.acc.ctx
      let key : Ixon.Address → Option KKey :=
        fun a => (cx.keyAt (Src.KernelFront.kaddr a)).toOption
      if groundOkCsimpQuotB src ann key target addr root κ lpsOf Sl env' Inst then
        .ok root
      else
        .error "groundCheckCsimpQuot: csimp/Quot grounding check refused"
    else
      .error "budget: the kernel's stored terms of the root's closure exceed 2^24 tree nodes"

/-! ### Standard-input `ByteArray` Route M + Array pipeline dispatcher (`groundShapeCheckStdinA`) -/

/-- Production `ExtSchemaP` built from `ids : Exe.ByteArrayIds` and the pinned `UInt8.ofNat`
constant (`wordOpId src .w8 .ofNat`). Unused schema slots carry `ids.u8Ind` as a placeholder and
are never inspected by `.byteArray` / `FoTy` checks. -/
def byteSchemaOf? (src : Program) (ids : Exe.ByteArrayIds) : Option ExtSchemaP := do
  let u8OfNat ← wordOpId src .w8 .ofNat
  let w8 : WordSchemaP := { ind := ids.u8Ind, ofNat := u8OfNat }
  let dummy := ids.u8Ind
  pure {
    word := fun _ => w8
    opt := { ind := dummy, noneCtor := dummy, someCtor := dummy }
    pair := { ind := dummy, mkCtor := dummy }
    list := { ind := ids.listInd, nilCtor := ids.listNil, consCtor := ids.listCons }
    byteArray := { ind := ids.baInd, mkCtor := ids.baMk,
                   arrayInd := ids.arrInd, arrayMkCtor := ids.arrMk }
  }

/-- Boolean check that `env.find? k` is a constructor with `np` parameters and `nf` fields
(production `Denotes`-free mirror of `ByteRoot.ctorStoredB`). -/
def ctorStoredPB (env : KEnv) (k : KKey) (np nf : Nat) : Bool :=
  match env.find? k with
  | some (.ctorInfo _ np' nf') => np' == np && nf' == nf
  | _ => false

/-- Production `Denotes`-free check for `ByteArrayCtors` (mirror of `ByteRoot.byteArrayCtorsB`). -/
def byteArrayCtorsPB (p : Program) (env : KEnv) (sch : ExtSchemaP) (κ : CId → KKey)
    (lpsOf : CId → List Nat) (ann : Src.Relevance.Ann) (Sl : List CId)
    (Inst : List (CId × Levels)) : Bool :=
  eqBasisB env &&
  (match towKeys? p κ .w8 with
   | some tk =>
     widthB p env κ lpsOf Sl .w8 &&
     decide (tk.ofNat = κ (sch.word .w8).ofNat)
   | none => false) &&
  decide (sch.list.nilCtor ∈ Sl) &&
  ctorStoredPB env (κ sch.list.nilCtor) 1 0 &&
  (lpsOf sch.list.nilCtor == [] || okInCtorPB p ann Inst sch.list.nilCtor [0]) &&
  decide (sch.list.consCtor ∈ Sl) &&
  ctorStoredPB env (κ sch.list.consCtor) 1 2 &&
  (lpsOf sch.list.consCtor == [] || okInCtorPB p ann Inst sch.list.consCtor [0]) &&
  decide (sch.byteArray.arrayMkCtor ∈ Sl) &&
  ctorStoredPB env (κ sch.byteArray.arrayMkCtor) 1 1 &&
  (lpsOf sch.byteArray.arrayMkCtor == [] || okInCtorPB p ann Inst sch.byteArray.arrayMkCtor [0]) &&
  decide (sch.byteArray.mkCtor ∈ Sl) &&
  ctorStoredPB env (κ sch.byteArray.mkCtor) 0 1 &&
  (lpsOf sch.byteArray.mkCtor == [])

/-- Addresses of the constants forming a canonical `ByteArray` literal, read from `src` and
`sch`. -/
def bytesAddrsOfSchema (src : Program) (sch : ExtSchemaP) : BytesAddrs :=
  { byteArrayMk := src.addr sch.byteArray.mkCtor
    arrayMk := src.addr sch.byteArray.arrayMkCtor
    listNil := src.addr sch.list.nilCtor
    listCons := src.addr sch.list.consCtor
    uint8 := src.addr (sch.word .w8).ind
    uint8OfNat := src.addr (sch.word .w8).ofNat }

/-- Production check that `addrs` resolves under `key` to the exact `KKey`s of `sch` under `κ`. -/
def bytesAddrsMatchPB (addrs : BytesAddrs) (key : Ixon.Address → Option KKey)
    (sch : ExtSchemaP) (κ : CId → KKey) : Bool :=
  decide (key addrs.byteArrayMk = some (κ sch.byteArray.mkCtor)) &&
  decide (key addrs.arrayMk = some (κ sch.byteArray.arrayMkCtor)) &&
  decide (key addrs.listNil = some (κ sch.list.nilCtor)) &&
  decide (key addrs.listCons = some (κ sch.list.consCtor)) &&
  decide (key addrs.uint8 = some (κ (sch.word .w8).ind)) &&
  decide (key addrs.uint8OfNat = some (κ (sch.word .w8).ofNat))

/-- Production `Abi` for a `stdinBytes` root. -/
def abiOfStdinP (src : Program) (I : Lam.Erase.Input) (view : View)
    (addrs : BytesAddrs) (res : FoTy) : Abi :=
  { convention := .stdinBytes addrs, params := [], result := resOf src I view res }

/-- Production Route M + F6a (`Array`) grounding decision for a `ByteArray → res` stdin root
(production `Denotes`-free mirror of `VerifySoundStdinA.groundOkStdinBA`). -/
def groundOkStdinProdBA (src : Program) (ann : Src.Relevance.Ann) (I : Lam.Erase.Input)
    (view : View) (key : Ixon.Address → Option KKey)
    (target addr : Ixon.Address) (addrs : BytesAddrs) (root : CId)
    (sch : ExtSchemaP) (res : FoTy)
    (κ : CId → KKey) (lpsOf : CId → List Nat) (Sl : List CId) (env' : KEnv)
    (Inst : List (CId × Levels)) (aux : ArrayAuxKeys) : Bool :=
  rootCheckExtPB src env' sch κ Sl ann root [.byteArray] (FoTy.toExtP res) &&
  byteArrayCtorsPB src env' sch κ lpsOf ann Sl Inst &&
  groundCheckArrL src env' κ lpsOf ann Sl aux &&
  noCanonAB src env' κ Sl &&
  litDefsB env' &&
  instCheckB src env' κ lpsOf [root] Inst &&
  headRegimeSBL src env' κ lpsOf ann Sl &&
  arrOkCtorPB src ann Inst &&
  decide (addr = target) &&
  decide (key target = some (κ root)) &&
  bytesAddrsMatchPB addrs key sch κ &&
  resultOkB src I view key κ res

/-- First refusal diagnostic for `groundOkStdinProdBA` (evaluated only when it returns `false`). -/
def groundRefusalStdinA (src : Program) (ann : Src.Relevance.Ann) (I : Lam.Erase.Input)
    (view : View) (key : Ixon.Address → Option KKey)
    (target addr : Ixon.Address) (addrs : BytesAddrs) (root : CId)
    (sch : ExtSchemaP) (res : FoTy)
    (κ : CId → KKey) (lpsOf : CId → List Nat) (Sl : List CId) (env' : KEnv)
    (Inst : List (CId × Levels)) (aux : ArrayAuxKeys) (walked : Bool) : String :=
  let falseOf := fun (ps : List (String × Bool)) =>
    ps.filterMap fun x => if x.2 then none else some x.1
  let parts : List (String × (Unit → Bool) × (Unit → String)) :=
    [("rootExt", fun _ => rootCheckExtPB src env' sch κ Sl ann root [.byteArray] (FoTy.toExtP res), fun _ => ""),
     ("byteArrayCtors", fun _ => byteArrayCtorsPB src env' sch κ lpsOf ann Sl Inst,
        fun _ =>
          let ps : List (String × Bool) :=
            [("eqBasis", eqBasisB env'),
             ("towKeys", (towKeys? src κ .w8).isSome),
             ("bridgeKeys", (bridgeKeys? src κ .w8).isSome),
             ("widthB", widthB src env' κ lpsOf Sl .w8),
             ("nilMem", decide (sch.list.nilCtor ∈ Sl)),
             ("nilCtor", ctorStoredPB env' (κ sch.list.nilCtor) 1 0),
             ("nilOk", lpsOf sch.list.nilCtor == [] || okInCtorPB src ann Inst sch.list.nilCtor [0]),
             ("consMem", decide (sch.list.consCtor ∈ Sl)),
             ("consCtor", ctorStoredPB env' (κ sch.list.consCtor) 1 2),
             ("consOk", lpsOf sch.list.consCtor == [] || okInCtorPB src ann Inst sch.list.consCtor [0]),
             ("arrMem", decide (sch.byteArray.arrayMkCtor ∈ Sl)),
             ("arrCtor", ctorStoredPB env' (κ sch.byteArray.arrayMkCtor) 1 1),
             ("arrOk", lpsOf sch.byteArray.arrayMkCtor == [] || okInCtorPB src ann Inst sch.byteArray.arrayMkCtor [0]),
             ("baMem", decide (sch.byteArray.mkCtor ∈ Sl)),
             ("baCtor", ctorStoredPB env' (κ sch.byteArray.mkCtor) 0 1),
             ("baLps", lpsOf sch.byteArray.mkCtor == [])]
          ",".intercalate (falseOf ps)),
     ("checkArrL", fun _ => groundCheckArrL src env' κ lpsOf ann Sl aux,
        fun _ =>
          let bad := falseOf (checkPartsArrL src env' κ lpsOf ann Sl aux)
          ",".intercalate (if bad.isEmpty then ["punitSort"] else bad)),
     ("noCanon", fun _ => noCanonAB src env' κ Sl, fun _ => ""),
     ("litDefs", fun _ => litDefsB env', fun _ => ""),
     ("instCheck", fun _ => instCheckB src env' κ lpsOf [root] Inst,
        fun _ => if walked then "" else "the instance walk ran out of fuel"),
     ("headRegimeL", fun _ => headRegimeSBL src env' κ lpsOf ann Sl, fun _ => ""),
     ("arrOk", fun _ => arrOkCtorPB src ann Inst, fun _ => ""),
     ("target", fun _ => decide (addr = target) && decide (key target = some (κ root)),
        fun _ => if addr = target then "the reader's key for the target is not the reading's"
          else "root 0 is not the claimed address"),
     ("bytesAddrs", fun _ => bytesAddrsMatchPB addrs key sch κ, fun _ => ""),
     ("result", fun _ => resultOkB src I view key κ res, fun _ => "")]
  match parts.find? fun x => !x.2.1 () with
  | some (name, _, detail) =>
    let d := detail ()
    if d.isEmpty then name else s!"{name}: {d}"
  | none => "none"

/-- Closure for a `ByteArray`-input root: `closureOfExt` seeded with the `ByteArray` / `Array` /
`List` / `UInt8` tower constructors, plus `slWithArraysP` for F6a's materialized constructors. -/
def closureOfStdin (p : Program) (root : CId) (ids : Exe.ByteArrayIds) : List CId :=
  let extra :=
    [ids.baMk, ids.arrMk, ids.listNil, ids.listCons] ++
    [p.wordCtor? .w8, p.known.bitVecOfFin, p.known.finMk].filterMap id
  slWithArraysP p (closureOfExt p root extra)

/-- Instance list for a `ByteArray`-input root: `instWalk` extended with `List.{nil,cons}` and
`Array.mk` at `[0]` (and `instWithArraysP`). -/
def instOfStdin (p : Program) (ids : Exe.ByteArrayIds) (Inst : List (CId × Levels)) :
    List (CId × Levels) :=
  let extra : List (CId × Levels) :=
    [(ids.listNil, [0]), (ids.listCons, [0]), (ids.arrMk, [0])]
  instWithArraysP p (Inst ++ extra.filter (!Inst.contains ·))

/-- **Production Route M + F6a (`Array`) grounding check for standard-input `ByteArray` roots**:
decides `groundOkStdinProdBA` on root 0 of `src` and returns the validated `.stdinBytes` `Abi`. -/
def groundCheckStdinA (k : Src.KernelFront.Kernel) (src : Program)
    (checked : Src.Relevance.Checked) (ann : Src.Relevance.Ann) (view : View)
    (ids : Exe.ByteArrayIds) (target : Ixon.Address) : Except String Abi :=
  match src.roots.head? with
  | none => .error "noRoot"
  | some (addr, root) =>
    match resTy src root with
    | none => .error "resultType: the root's declared type does not end in a constant"
    | some res =>
      match byteSchemaOf? src ids with
      | none => .error "byteSchema: UInt8.ofNat pin not present in program"
      | some sch =>
        let κ := keyMap k.rd
        let Sl := closureOfStdin src root ids
        if budgetB src k.acc.env κ Sl then
          let lpsOf := lpsMap k.acc.env κ
          let env' := selEnv src k.acc.env κ Sl
          let walk := instWalk src [root] instFuel
          let Inst := instOfStdin src ids (walk.getD [])
          let cx := k.acc.ctx
          let key : Ixon.Address → Option KKey :=
            fun a => (cx.keyAt (Src.KernelFront.kaddr a)).toOption
          let I := Lam.Erase.Input.ofProgram src checked
          let addrs := bytesAddrsOfSchema src sch
          let aux := (arrayAuxOfEnv? k.acc.env key).getD arrayAuxDummy
          if groundOkStdinProdBA src ann I view key target addr addrs root sch res
              κ lpsOf Sl env' Inst aux then
            .ok (abiOfStdinP src I view addrs res)
          else
            .error (groundRefusalStdinA src ann I view key target addr addrs root sch res
              κ lpsOf Sl env' Inst aux walk.isSome)
        else
          .error "budget: the kernel's stored terms of the root's closure exceed 2^24 tree nodes"

/-- **Production combined grounding + shape check for standard-input `ByteArray → Nat | Enum`
roots (Route M `LetTyped` + F6a `Array`)**: validates `SrcShape.certOkT src sc`, locates a
`ByteArray → res` shape witness via `SrcShape.findByteRootShapeT?`, and runs `groundCheckStdinA`,
returning the validated `.stdinBytes` `Abi`. -/
def groundShapeCheckStdinA (k : Src.KernelFront.Kernel) (src : Program)
    (checked : Src.Relevance.Checked) (ann : Src.Relevance.Ann) (view : View)
    (ids : Exe.ByteArrayIds) (sc : SrcShape.Cert) (target : Ixon.Address) :
    Except String Abi :=
  match src.roots.head? with
  | none => .error "noRoot"
  | some (_, root) =>
    match resTy src root with
    | none => .error "resultType: the root's declared type does not end in a constant"
    | some res =>
      if !SrcShape.certOkT src sc then
        .error "shape: the trap-allowing shape certificate does not check"
      else
        let shapeOk :=
          match res with
          | .nat =>
            (SrcShape.findByteRootShapeT? src sc ids root .nat).isSome &&
            decide (Recheck.resultTy src root = some .nat)
          | .enum D =>
            (SrcShape.findByteRootShapeT? src sc ids root (.enum D)).isSome &&
            (SrcShape.lookupEnum sc.enums D).isSome
        if !shapeOk then
          .error "shape: root 0 does not match the ByteArray -> res shape certificate"
        else
          groundCheckStdinA k src checked ann view ids target

/-! ### Array programs at `Nat` arguments (`groundShapeCheckA`)

The grounding of a root of `Nat` parameters whose program uses `Array` entries: `groundOkB`'s
parts with the word family's check replaced by the Route M + F6a array check (`groundCheckArrL`,
`headRegimeSBL`, `arrOkCtorPB`, as on the standard-input route), the closure and instance witnesses
extended by the constructors F6a materializes, and the trap-allowing shape check (`certOkT`). -/

/-- **The array grounding decision** at root `root` of `Nat` parameters. -/
def groundOkBAL (src : Program) (ann : Src.Relevance.Ann) (I : Lam.Erase.Input) (view : View)
    (key : Ixon.Address → Option KKey) (target addr : Ixon.Address) (root : CId) (res : FoTy)
    (κ : CId → KKey) (lpsOf : CId → List Nat) (Sl : List CId) (env' : KEnv)
    (Inst : List (CId × Levels)) (aux : ArrayAuxKeys) : Bool :=
  rootCheck src env' κ Sl ann root (List.replicate (arityOf src root) FoTy.nat) res &&
  groundCheckArrL src env' κ lpsOf ann Sl aux &&
  noCanonAB src env' κ Sl &&
  litDefsB env' &&
  instCheckB src env' κ lpsOf [root] Inst &&
  headRegimeSBL src env' κ lpsOf ann Sl &&
  arrOkCtorPB src ann Inst &&
  decide (addr = target) &&
  decide (key target = some (κ root)) &&
  resultOkB src I view key κ res

theorem groundOkBAL_sound {src : Program} {ann : Src.Relevance.Ann} {I : Lam.Erase.Input}
    {view : View} {key : Ixon.Address → Option KKey} {target addr : Ixon.Address} {root : CId}
    {res : FoTy} {κ : CId → KKey} {lpsOf : CId → List Nat} {Sl : List CId} {env' : KEnv}
    {Inst : List (CId × Levels)} {aux : ArrayAuxKeys}
    (h : groundOkBAL src ann I view key target addr root res κ lpsOf Sl env' Inst aux = true) :
    rootCheck src env' κ Sl ann root (List.replicate (arityOf src root) FoTy.nat) res = true ∧
    groundCheckArrL src env' κ lpsOf ann Sl aux = true ∧ noCanonAB src env' κ Sl = true ∧
    litDefsB env' = true ∧ instCheckB src env' κ lpsOf [root] Inst = true ∧
    headRegimeSBL src env' κ lpsOf ann Sl = true ∧ arrOkCtorPB src ann Inst = true ∧
    addr = target ∧ key target = some (κ root) ∧ resultOkB src I view key κ res = true := by
  simp only [groundOkBAL, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

/-- **The first refusal of `groundOkBAL`, by name** (diagnostic). -/
def groundRefusalAL (src : Program) (ann : Src.Relevance.Ann) (I : Lam.Erase.Input) (view : View)
    (key : Ixon.Address → Option KKey) (target addr : Ixon.Address) (root : CId) (res : FoTy)
    (κ : CId → KKey) (lpsOf : CId → List Nat) (Sl : List CId) (env' : KEnv)
    (Inst : List (CId × Levels)) (aux : ArrayAuxKeys) (walked : Bool) : String :=
  let args := List.replicate (arityOf src root) FoTy.nat
  let falseOf := fun (ps : List (String × Bool)) => ps.filterMap fun x => if x.2 then none else some x.1
  let parts : List (String × (Unit → Bool) × (Unit → String)) :=
    [("root", fun _ => rootCheck src env' κ Sl ann root args res,
        fun _ => ",".intercalate (falseOf (rootParts src env' κ Sl ann root args res))),
     ("checkArrL", fun _ => groundCheckArrL src env' κ lpsOf ann Sl aux,
        fun _ =>
          let bad := falseOf (checkPartsArrL src env' κ lpsOf ann Sl aux)
          ",".intercalate (if bad.isEmpty then ["punitSort"] else bad)),
     ("noCanon", fun _ => noCanonAB src env' κ Sl, fun _ => ""),
     ("litDefs", fun _ => litDefsB env', fun _ => ""),
     ("instCheck", fun _ => instCheckB src env' κ lpsOf [root] Inst,
        fun _ => if walked then "" else "the instance walk ran out of fuel"),
     ("headRegimeL", fun _ => headRegimeSBL src env' κ lpsOf ann Sl, fun _ => ""),
     ("arrOk", fun _ => arrOkCtorPB src ann Inst, fun _ => ""),
     ("target", fun _ => decide (addr = target) && decide (key target = some (κ root)),
        fun _ => if addr = target then "the reader's key for the target is not the reading's"
          else "root 0 is not the claimed address"),
     ("result", fun _ => resultOkB src I view key κ res, fun _ => "")]
  match parts.find? fun x => !x.2.1 () with
  | some (name, _, detail) =>
    let d := detail ()
    if d.isEmpty then name else s!"{name}: {d}"
  | none => "none"

/-- **The array grounding check**: `groundCheck` with `groundOkBAL` on the closure and instance
witnesses extended by the constructors F6a materializes (`slWithArraysP`, `instWithArraysP`) and
the array clause's keys found by `arrayAuxOfEnv?` (untrusted; `groundCheckArrL` checks them). -/
def groundCheckA (k : Src.KernelFront.Kernel) (src : Program) (checked : Src.Relevance.Checked)
    (ann : Src.Relevance.Ann) (view : View) (target : Ixon.Address) : Except String Abi :=
  match src.roots.head? with
  | none => .error "noRoot"
  | some (addr, root) =>
    match resTy src root with
    | none => .error "resultType: the root's declared type does not end in a constant"
    | some res =>
      let κ := keyMap k.rd
      let Sl := slWithArraysP src (closureOf src root)
      if budgetB src k.acc.env κ Sl then
        let lpsOf := lpsMap k.acc.env κ
        let env' := selEnv src k.acc.env κ Sl
        let walk := instWalk src [root] instFuel
        let Inst := instWithArraysP src (walk.getD [])
        let cx := k.acc.ctx
        let key : Ixon.Address → Option KKey :=
          fun a => (cx.keyAt (Src.KernelFront.kaddr a)).toOption
        let I := Lam.Erase.Input.ofProgram src checked
        let aux := (arrayAuxOfEnv? k.acc.env key).getD arrayAuxDummy
        if groundOkBAL src ann I view key target addr root res κ lpsOf Sl env' Inst aux then
          .ok (abiOf src I view root res)
        else
          .error (groundRefusalAL src ann I view key target addr root res κ lpsOf Sl env' Inst aux
            walk.isSome)
      else
        .error "budget: the kernel's stored terms of the root's closure exceed 2^24 tree nodes"

/-- **The array grounding check with the trap-allowing shape check**, on a checked source and its
root view: `groundCheckA`, then `SrcShape.certOkT` and `shapeRootB` at root 0. Shared by the
immortal / zero-RC (`groundShapeCheckA`) and plain-RC (`groundShapeCheckRcFrontA`) routes. -/
def groundShapeCheckSrcA (k : Src.KernelFront.Kernel) (src : Program)
    (checked : Src.Relevance.Checked) (ann : Src.Relevance.Ann) (view : View)
    (sc : SrcShape.Cert) (target : Ixon.Address) : Except String Abi :=
  match groundCheckA k src checked ann view target with
  | .error e => .error e
  | .ok abi =>
    match src.roots.head? with
    | none => .error "noRoot"
    | some (_, root) =>
      match resTy src root with
      | none => .error "resultType"
      | some res =>
        if SrcShape.certOkT src sc then
          if shapeRootB src sc root (arityOf src root) res then .ok abi
          else .error "shape: the certificate does not list root 0 at its first-order type"
        else .error "shape: certOkT refused the certificate"

/-- **Array grounding + trap-allowing shape (immortal / zero-RC, with or without `--opt`)** on the
replayed artifact and the base certificate's relevance annotation. -/
def groundShapeCheckA (inp : Recheck.Input) (c : Recheck.Cert) (a : Recheck.Artifact)
    (sc : SrcShape.Cert) (target : Ixon.Address) : Except String Abi :=
  groundShapeCheckSrcA inp.kernel a.src a.checked c.relevance (a.front.view 0) sc target

/-- **Array grounding + trap-allowing shape (plain-RC, with or without `--opt`)** on a replayed RC
front and the RC certificate's relevance annotation. -/
def groundShapeCheckRcFrontA (inp : Recheck.Input) (c : Recheck.RcReplay.Cert)
    (f : Recheck.RcReplay.Front) (sc : SrcShape.Cert) (target : Ixon.Address) :
    Except String Abi :=
  groundShapeCheckSrcA inp.kernel f.src f.checked c.base.relevance (f.view 0) sc target


/-! ### The `Nat` library entries (`groundNatEntries`)

The grounding of the entries a counted-cells compile calls on its slow edges, each listed with
its primitive and the theorem stating its canonical equation: one run of the `BigNat` checker
over the closure the entries reach, with the entries as the instance walk's seeds, the array
check (`arrayB`) and no 64-bit limb entry (`noLimbPB`) as its array and limb clause, and for
each entry its stored equation (`natEntryStoredB`) and its first-order type (`rootCheck`). The
bases the proof of the entries' meaning reads are checked with them: `Eq`, `Bool` and its
constructors, and the recursors of `Nat` and `Bool`, which separate numerals and the two
`Bool` constructors in a model. -/

/-- **The closure the entries' grounding runs on**: what the entries and the enumeration pins of
the first entry's result reach, extended by F6a's materialized array/list constructors
(`slWithArraysP`) (untrusted: the checks verify what it returns). -/
def natEntryClosure (src : Program) : List (Lam.Prim × CId × CId) → List CId
  | [] => []
  | (_, e, _) :: rest => slWithArraysP src (closureOfExt src e (rest.map (·.2.1)))

/-- The first-order result type of an entry of `op`: the pinned `Bool` at a comparison, `Nat`
otherwise. -/
def natEntryResTy (src : Program) (op : Lam.Prim) : Option FoTy :=
  if Src.Table.natEntryBool op then src.known.bool.map FoTy.enum else some .nat

/-- **One entry's part of the check**: its stored equation, its root facts at
`Nat → … → Nat` (or `Bool`), and at a comparison the pinned `Bool` constructors declared as
constructors of the pinned `Bool` and keyed as the kernel's. -/
def natEntryOkB (src : Program) (ann : Src.Relevance.Ann) (κ : CId → KKey) (Sl : List CId)
    (env : KEnv) : Lam.Prim × CId × CId → Bool
  | (op, e, thm) =>
    natEntryStoredB env op (κ e) (κ thm) &&
      match natEntryResTy src op with
      | some .nat => rootCheck src env κ Sl ann e (List.replicate op.arity .nat) .nat
      | some (.enum D) =>
        rootCheck src env κ Sl ann e (List.replicate op.arity .nat) (.enum D) &&
          boolPinOkB src κ D Ix.Kernel.boolTrueName src.known.boolTrue &&
          boolPinOkB src κ D Ix.Kernel.boolFalseName src.known.boolFalse
      | none => false

/-- The array and limb clause of the entries' `BigNat` check: `arrayB` at the keys `aux`, and no
64-bit limb entry in the closure. -/
def natEntryArrLimbB (aux : ArrayAuxKeys) :
    Program → KEnv → (CId → KKey) → (CId → List Nat) → List CId → Bool :=
  fun p env κ lpsOf Sl => arrayB p env κ lpsOf Sl aux && noLimbPB p Sl

/-- The parts of the entries' grounding decision, by name. -/
def groundNatEntriesParts (src : Program) (ann : Src.Relevance.Ann)
    (E : List (Lam.Prim × CId × CId)) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (Sl : List CId) (env : KEnv) (Inst : List (CId × Levels)) (aux : ArrayAuxKeys) :
    List (String × (Unit → Bool)) :=
  [("check", fun _ => groundCheckNatLibCoreL src env κ lpsOf ann Sl (natEntryArrLimbB aux)),
   ("noCanon", fun _ => noCanonAB src env κ Sl),
   ("litDefs", fun _ => litDefsB env),
   ("instCheck", fun _ => instCheckB src env κ lpsOf (E.map (·.2.1)) Inst),
   ("headRegime", fun _ => headRegimeSBL src env κ lpsOf ann Sl),
   ("arrOk", fun _ => arrOkCtorPB src ann Inst),
   ("eqBasis", fun _ => eqBasisB env),
   ("boolBasis", fun _ => boolBasisPB env),
   ("natRec", fun _ => natRecPB env),
   ("boolRec", fun _ => boolRecPB env),
   ("entries", fun _ => E.all (natEntryOkB src ann κ Sl env))]

/-- **The entries' grounding decision.** -/
def groundOkNatEntriesB (src : Program) (ann : Src.Relevance.Ann)
    (E : List (Lam.Prim × CId × CId)) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (Sl : List CId) (env : KEnv) (Inst : List (CId × Levels)) (aux : ArrayAuxKeys) : Bool :=
  groundCheckNatLibCoreL src env κ lpsOf ann Sl (natEntryArrLimbB aux) &&
  noCanonAB src env κ Sl &&
  litDefsB env &&
  instCheckB src env κ lpsOf (E.map (·.2.1)) Inst &&
  headRegimeSBL src env κ lpsOf ann Sl &&
  arrOkCtorPB src ann Inst &&
  eqBasisB env &&
  boolBasisPB env &&
  natRecPB env &&
  boolRecPB env &&
  E.all (natEntryOkB src ann κ Sl env)

theorem groundOkNatEntriesB_sound {src : Program} {ann : Src.Relevance.Ann}
    {E : List (Lam.Prim × CId × CId)} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {Sl : List CId} {env : KEnv} {Inst : List (CId × Levels)} {aux : ArrayAuxKeys}
    (h : groundOkNatEntriesB src ann E κ lpsOf Sl env Inst aux = true) :
    groundCheckNatLibCoreL src env κ lpsOf ann Sl (natEntryArrLimbB aux) = true ∧
    noCanonAB src env κ Sl = true ∧ litDefsB env = true ∧
    instCheckB src env κ lpsOf (E.map (·.2.1)) Inst = true ∧
    headRegimeSBL src env κ lpsOf ann Sl = true ∧ arrOkCtorPB src ann Inst = true ∧
    eqBasisB env = true ∧ boolBasisPB env = true ∧ natRecPB env = true ∧
    boolRecPB env = true ∧ ∀ x ∈ E, natEntryOkB src ann κ Sl env x = true := by
  simp only [groundOkNatEntriesB, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

/-- Why `natRepB` refuses: the first failing step, from the width facts to the primitive's stored
equations (`toLimbsStoredB` or `ofLimbsStoredB`, by conjunct). -/
def natRepMiss (src : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (Sl : List CId) (aux : ArrayAuxKeys) (c : CId) (op : Src.ArrayOp) (thm : CId) : String :=
  if !widthB src env κ lpsOf Sl .w64 then "width"
  else match towKeys? src κ .w64 with
    | none => "towKeys"
    | some tk =>
      if !uint64BasisB env tk then "uint64Basis"
      else
        let ak := aux.ak
        match op with
        | .toLimbs =>
          match findThm0EnvP env 0 (fun _ => toZeroK tk ak (κ c)) with
          | none => s!"thmToZero (toLimbs {κ c})"
          | some tz =>
            let parts : List (String × Bool) :=
              [("toTy", const0TyB env (κ c) 1 (toTyK tk ak)),
               ("toZero", thm0B env tz 0 (fun _ => toZeroK tk ak (κ c))),
               (s!"toSucc ({κ thm})", thm0B env (κ thm) 1 (toSuccK tk ak (κ c))),
               ("primKeys", [IxCC.Src.PrimOp.mod, .div].all
                  (fun o => keyStoredB env (primKey o)))]
            match (parts.filter (!·.2)).map (·.1) with
            | [] => "natRep"
            | ms => s!"stored: {", ".intercalate ms}"
        | .ofLimbs =>
          match findThm0EnvP env 0 (fun _ => ofNilK tk ak (κ c)) with
          | none => s!"thmOfNil (ofLimbs {κ c})"
          | some on =>
            let parts : List (String × Bool) :=
              [("ofTy", const0TyB env (κ c) 1 (ofTyK tk ak)),
               ("ofNil", thm0B env on 0 (fun _ => ofNilK tk ak (κ c))),
               (s!"ofCons ({κ thm})", thm0B env (κ thm) 2 (ofConsK tk ak (κ c))),
               ("primKeys", [IxCC.Src.PrimOp.add, .mul, .mod].all
                  (fun o => keyStoredB env (primKey o)))]
            match (parts.filter (!·.2)).map (·.1) with
            | [] => "natRep"
            | ms => s!"stored: {", ".intercalate ms}"
        | _ => "notNatRep"

/-- The parts of `arrayB` that fail on `Sl`, by name, then the first `.array` entry it refuses
(Src index, operation, and whether the head, the representation check or the stored equation
fails). -/
def natEntryArrayMisses (src : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (Sl : List CId) (aux : ArrayAuxKeys) : List String :=
  let parts : List (String × Bool) :=
    [("eqBasis", eqBasisB env), ("listBasis", listBasisB env),
     ("arrayBasis", arrayBasisB env aux.ak), ("listCanon", listCanonB env aux.lc),
     ("listOpsStored", listOpsStoredB env aux.lo),
     ("arrayPins", arrayPinsOkB src env κ lpsOf Sl aux.ak)]
  let entry := Sl.findSome? fun c =>
    match src.table.resolveOf c with
    | some (.array op thm) =>
      if !arrayHeadB env (κ c) op then some s!"c{c}={κ c}:{repr op}: head"
      else if op.isNatRep then
        if natRepB src env κ lpsOf Sl aux c op thm then none
        else some s!"c{c}={κ c}:{repr op}: natRep: {natRepMiss src env κ lpsOf Sl aux c op thm}"
      else if arrayStmtOkB env aux.ak aux.lo (κ c) (κ thm) op || arrayMkOkB aux.ak (κ c) op then
        none
      else some s!"c{c}={κ c}:{repr op}: stmt"
    | _ => none
  (parts.filter (!·.2)).map (·.1) ++ entry.toList

/-- A Src term's head, for diagnostics. -/
def srcTermTag : Src.Term → String
  | .var i => s!"var {i}"
  | .sort _ => "sort"
  | .const c _ => s!"const c{c}"
  | .app .. => "app"
  | .lam .. => "lam"
  | .pi .. => "pi"
  | .letE .. => "let"
  | .proj s i _ => s!"proj c{s}.{i}"
  | .natLit n => s!"nat {n}"
  | .strLit _ => "str"

/-- A kernel term's head, for diagnostics. -/
def kExprTag : KExpr → String
  | .bvar i => s!"bvar {i}"
  | .fvar .. => "fvar"
  | .sort _ => "sort"
  | .const k _ => s!"const {k}"
  | .app .. => "app"
  | .lam .. => "lam"
  | .forallE .. => "forall"
  | .letE .. => "let"
  | .lit _ => "lit"
  | .proj k i _ => s!"proj {k}.{i}"

/-- **Where `corrLetSB` refuses** (diagnostic): the path to the first node at which the Src term
and the kernel term do not correspond, and the two heads there. -/
def corrLetMiss (κ : CId → KKey) (lps : List Nat) : Src.Term → Sig → KExpr → Option String
  | t@(.app f a _ _), σ, e =>
    if corrLetSB κ lps σ t e then none
    else match e with
      | .app f' a' =>
        if !corrLetSB κ lps σ f f' then (corrLetMiss κ lps f σ f').map ("app.f/" ++ ·)
        else (corrLetMiss κ lps a σ a').map ("app.a/" ++ ·)
      | _ => some s!"app ≠ {kExprTag e}"
  | t@(.lam _ d b), σ, e =>
    if corrLetSB κ lps σ t e then none
    else match e with
      | .lam d' b' _ =>
        if !corrLetSB κ lps σ d d' then (corrLetMiss κ lps d σ d').map ("lam.dom/" ++ ·)
        else (corrLetMiss κ lps b (liftσ σ) b').map ("lam.body/" ++ ·)
      | _ => some s!"lam ≠ {kExprTag e}"
  | t@(.pi _ d c), σ, e =>
    if corrLetSB κ lps σ t e then none
    else match e with
      | .forallE d' c' _ =>
        if !corrLetSB κ lps σ d d' then (corrLetMiss κ lps d σ d').map ("pi.dom/" ++ ·)
        else (corrLetMiss κ lps c (liftσ σ) c').map ("pi.cod/" ++ ·)
      | _ => some s!"pi ≠ {kExprTag e}"
  | t@(.proj _ _ x), σ, e =>
    if corrLetSB κ lps σ t e then none
    else match e with
      | .proj _ _ x' =>
        match corrLetMiss κ lps x σ x' with
        | some m => some ("proj/" ++ m)
        | none => some s!"{srcTermTag t} ≠ {kExprTag e}"
      | _ => some s!"{srcTermTag t} ≠ {kExprTag e}"
  | t@(.letE _ _ _ _ v b), σ, e =>
    if corrLetSB κ lps σ t e then none
    else match zcopy b e with
      | none => (corrLetMiss κ lps b (none :: σ) e).map ("let(unused)/" ++ ·)
      | some v' =>
        if !corrLetSB κ lps (some v' :: σ) b e then
          (corrLetMiss κ lps b (some v' :: σ) e).map ("let.body/" ++ ·)
        else some s!"let.val: {srcTermTag v} vs copy {kExprTag v'} (in {kExprTag e})"
  | t, σ, e =>
    if corrLetSB κ lps σ t e then none else some s!"{srcTermTag t} ≠ {kExprTag e}"

/-- The parts of the entries' `BigNat` core check that fail on `Sl`, by name: the failing parts of
`checkPartsNatLibCoreL` (with the first constant `valueCorrLetB` refuses and the first mismatch
`corrLetMiss` finds in it), `letTypedCheckB`, `arrayB` (with its failing parts,
`natEntryArrayMisses`), the `.limb` entries `noLimbPB` refuses (at most eight), and the first
constant `punitSortB` refuses. Constants are shown by their Src index. -/
def natEntryCoreMisses (src : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (ann : Src.Relevance.Ann) (Sl : List CId) (aux : ArrayAuxKeys) : List String :=
  let parts := ((checkPartsNatLibCoreL src env κ lpsOf ann Sl).filter (!·.2)).map fun x =>
    if x.1 = "valueCorrLet" then
      match Sl.find? fun c => !valueCorrLetB src env κ lpsOf c with
      | some c =>
        let site := match src.table.resolveOf c, src.decl? c, env.find? (κ c) with
          | none, some (.defn .defn .safe _ _ v), some (.defnInfo _ val _) =>
            (corrLetMiss κ (lpsOf c) v [] val).getD "?"
          | _, _, _ => "?"
        s!"valueCorrLet (c{c}={κ c}: {site})"
      | none => x.1
    else x.1
  let typed := if letTypedCheckB src env κ lpsOf ann Sl then [] else ["letTyped"]
  let arr := if arrayB src env κ lpsOf Sl aux then []
    else [s!"arrayB ({", ".intercalate (natEntryArrayMisses src env κ lpsOf Sl aux)})"]
  let limbs := Sl.filterMap fun c =>
    match src.table.resolveOf c with
    | some (.limb op _) => some s!"c{c}:{repr op}"
    | _ => none
  let limb := if limbs.isEmpty then [] else [s!"noLimb ({", ".intercalate (limbs.take 8)})"]
  let punit := match Sl.find? fun c => !punitSortB src env κ c with
    | some c => [s!"punitSort (c{c})"]
    | none => []
  parts ++ typed ++ arr ++ limb ++ punit

/-- One entry's refusal at the entries' part: its stored equation, its root facts, or (at a `Bool`
result) a pin. -/
def natEntryMiss (src : Program) (ann : Src.Relevance.Ann) (κ : CId → KKey) (Sl : List CId)
    (env : KEnv) : Lam.Prim × CId × CId → Option String
  | (op, e, thm) =>
    if natEntryOkB src ann κ Sl env (op, e, thm) then none
    else
      let why :=
        if !natEntryStoredB env op (κ e) (κ thm) then "stored"
        else match natEntryResTy src op with
          | some .nat => "root"
          | some (.enum D) =>
            if !rootCheck src env κ Sl ann e (List.replicate op.arity .nat) (.enum D) then "root"
            else "boolPin"
          | none => "resultType"
      some s!"{repr op} (c{e}): {why}"

/-- **The refusal of `groundOkNatEntriesB`, by name** (diagnostic: evaluated only when the decision
is false): every failing part, in order. At the core check: its failing parts on the whole
closure, then, per entry, those on the entry's own closure. At the entries' part: per entry,
`natEntryMiss`. -/
def groundNatEntriesRefusal (src : Program) (ann : Src.Relevance.Ann)
    (E : List (Lam.Prim × CId × CId)) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (Sl : List CId) (env : KEnv) (Inst : List (CId × Levels)) (aux : ArrayAuxKeys)
    (walked auxFound : Bool) : String :=
  let fails := (groundNatEntriesParts src ann E κ lpsOf Sl env Inst aux).filter fun x => !x.2 ()
  let shown := fails.map fun x =>
    match x.1 with
    | "check" =>
      let whole := natEntryCoreMisses src env κ lpsOf ann Sl aux
      let per := E.filterMap fun (op, e, _) =>
        match natEntryCoreMisses src env κ lpsOf ann (slWithArraysP src (closureOfExt src e)) aux with
        | [] => none
        | ms => some s!"{repr op} (c{e}): {", ".intercalate ms}"
      let keys := if auxFound then "" else " (no array keys found: `arrayAuxOfEnv?` failed)"
      s!"check{keys}: {", ".intercalate whole}; per entry: {"; ".intercalate per}"
    | "instCheck" =>
      if walked then "instCheck" else "instCheck: the instance walk ran out of fuel"
    | "entries" =>
      s!"entries: {"; ".intercalate (E.filterMap (natEntryMiss src ann κ Sl env))}"
    | name => name
  if shown.isEmpty then "natlib.ground" else s!"natlib.ground: {" | ".intercalate shown}"

/-- **The entries' grounding check**: `groundOkNatEntriesB` on the kernel's admitted environment,
over `natEntryClosure`, the instance walk from the entries, and the array keys `arrayAuxOfEnv?`
finds (untrusted; `arrayB` checks them). No entry: nothing to ground. -/
def groundNatEntries (k : Src.KernelFront.Kernel) (src : Program) (ann : Src.Relevance.Ann)
    (E : List (Lam.Prim × CId × CId)) : Except String Unit :=
  match E with
  | [] => .ok ()
  | _ :: _ =>
    let κ := keyMap k.rd
    let Sl := natEntryClosure src E
    if budgetB src k.acc.env κ Sl then
      let lpsOf := lpsMap k.acc.env κ
      let walk := instWalk src (E.map (·.2.1)) instFuel
      let Inst := instWithArraysP src (walk.getD [])
      let key : Ixon.Address → Option KKey :=
        fun a => (k.acc.ctx.keyAt (Src.KernelFront.kaddr a)).toOption
      let auxP := arrayAuxOfEnv? k.acc.env key
      let aux := auxP.getD arrayAuxDummy
      if groundOkNatEntriesB src ann E κ lpsOf Sl k.acc.env Inst aux then .ok ()
      else .error (groundNatEntriesRefusal src ann E κ lpsOf Sl k.acc.env Inst aux walk.isSome
        auxP.isSome)
    else
      .error "natlib.ground: budget: the kernel's stored terms of the entries' closure exceed \
        2^24 tree nodes"

end IxCC.Correct

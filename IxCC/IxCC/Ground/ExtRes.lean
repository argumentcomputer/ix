import IxCC.Ground.Pipeline
import IxCC.Ground.ArrayCheck
import IxCK.Kernel.Verify.Level

/-!
# Grounding of first-order data results (`IxCC.Ground.ExtRes`)

The extended grounding check `groundCheckExt` decides that root 0's SrcEval result denotes the
kernel application at an extended first-order type (`FoTyExtP`), given the result
canonicalization facts `ExtResCanon` about the environment. This module supplies, for the data
results the plain-RC shape check types (`Nat`, enumerations, pairs and lists of them):

* `extResOf?` / `extSchemaOf?`: the untrusted reading of root 0's declared result type and of
  the program's `Prod` / `List` constants (`groundCheckExt` checks both against the kernel's
  stored type of the root);
* `pairResFactsB` / `listResFactsB` / `extResCanonB`: decisions of the canonicalization facts,
  proved sound in `IxCCCorrect.GroundExtRes`;
* `groundCheckExtRes`: `groundCheckExt` on root 0 at `n` `Nat` parameters together with
  `extResCanonB` on the environment `groundCheckExt` grounds against.
-/

set_option autoImplicit false

namespace IxCC.Correct

open Ix.Kernel
open IxCC.Src (Value Term CId Program Levels)
open IxCC.Grounding

/-! ## Reading the result type (untrusted) -/

/-- The inductive of a constructor. -/
def ctorInd? (p : Program) (c : CId) : Option CId :=
  match p.decl? c with
  | some (.ctor _ _ ind _ _ _ _) => some ind
  | _ => none

/-- A source type as an extended first-order type: `Nat`, a constant (an enumeration), and
`Prod a b` / `List a` at the program's `Prod` and `List`. -/
def extTyOf? (p : Program) : Nat → Term → Option FoTyExtP
  | 0, _ => none
  | fuel + 1, t =>
    match t with
    | .const r [] => some (if some r = p.known.nat then .nat else .enum r)
    | .app (.app (.const r _) a _ _) b _ _ =>
      if (p.known.prodMk.bind (ctorInd? p)) = some r then
        (extTyOf? p fuel a).bind fun a' => (extTyOf? p fuel b).map fun b' => .pair a' b'
      else none
    | .app (.const r _) a _ _ =>
      if (p.known.listCons.bind (ctorInd? p)) = some r then
        (extTyOf? p fuel a).map .list
      else none
    | _ => none

/-- Root `root`'s declared result type as an extended first-order type. -/
def extResOf? (p : Program) (root : CId) : Option FoTyExtP :=
  match p.decl? root with
  | some d => extTyOf? p 64 (Src.Term.pis d.type).2
  | none => none

/-- The schema of the program's `Prod` and `List`; the word, `Option` and `ByteArray` slots are
unused by the results `extResOf?` reads and filled with `Prod`'s inductive. -/
def extSchemaOf? (p : Program) : Option ExtSchemaP := do
  let mk ← p.known.prodMk
  let prod ← ctorInd? p mk
  let list : ListSchemaP :=
    match p.known.listNil, p.known.listCons with
    | some nil, some cons => { ind := (ctorInd? p cons).getD prod, nilCtor := nil, consCtor := cons }
    | _, _ => { ind := prod, nilCtor := prod, consCtor := prod }
  pure {
    word := fun _ => { ind := prod, ofNat := prod }
    opt := { ind := prod, noneCtor := prod, someCtor := prod }
    pair := { ind := prod, mkCtor := mk }
    list := list
    byteArray := { ind := prod, mkCtor := prod, arrayInd := prod, arrayMkCtor := prod } }

/-! ## The canonicalization facts, decided -/

/-- A level of a `Prod` projection's structure sort is nonzero at universe `0`. -/
def projSortPos (e : ProjEntry .anon) : Bool :=
  Level.eval (Level.substFn (fun _ => 0) e.levelParams [.zero, .zero]) e.structSort != 0

/-- `PairResFacts`, decided. -/
def pairResFactsB (env : KEnv) (ps : PairSchemaP) (κ : CId → KKey) (lpsOf : CId → List Nat) :
    Bool :=
  (match env.find? (κ ps.ind) with
   | some (.indInfo _ _) => true
   | _ => false) &&
  (match env.find? (κ ps.mkCtor) with
   | some (.ctorInfo cvM 2 2) =>
     match cvM.levelParams with
     | [u, v] => decide (lpsOf ps.mkCtor = [u, v])
     | _ => false
   | _ => false) &&
  (match env.findProj? (κ ps.ind) 0 with
   | some e0 =>
     decide (e0.ctor = κ ps.mkCtor) && e0.numParams == 2 && e0.numFields == 2 &&
     decide (e0.off ≤ 1) && projSortPos e0 && decide (e0.body = .bvar 2) &&
     match env.findProj? (κ ps.ind) 1 with
     | some e1 =>
       decide (e1.ctor = κ ps.mkCtor) && e1.numParams == 2 && e1.numFields == 2 &&
       e1.off == e0.off && projSortPos e1 && decide (e1.body = .bvar 1)
     | none => false
   | none => false)

/-- `ListResFacts`, decided, at the list canonicalization keys `lc` (untrusted). -/
def listResFactsB (p : Program) (env : KEnv) (ls : ListSchemaP) (κ : CId → KKey)
    (lpsOf : CId → List Nat) (lc : ListCanonKeys) : Bool :=
  eqBasisB env && listBasisB env && listCanonB env lc &&
  decide (κ ls.ind = listName) && decide (κ ls.nilCtor = listNilName) &&
  decide (κ ls.consCtor = listConsName) &&
  decide (p.known.listNil = some ls.nilCtor) && decide (p.known.listCons = some ls.consCtor) &&
  (match env.find? listNilName with
   | some ci => decide (lpsOf ls.nilCtor = ci.toConstantVal.levelParams)
   | none => false) &&
  (match env.find? listConsName with
   | some ci => decide (lpsOf ls.consCtor = ci.toConstantVal.levelParams)
   | none => false)

/-- The first conjunct of `listResFactsB` that fails, by name (untrusted, for the refusal
message only). -/
def listResRefusal (p : Program) (env : KEnv) (ls : ListSchemaP) (κ : CId → KKey)
    (lpsOf : CId → List Nat) : Option ListCanonKeys → String
  | none => "listCanonKeys"
  | some lc =>
    let parts : List (String × (Unit → Bool)) :=
      [("eqBasis", fun _ => eqBasisB env), ("listBasis", fun _ => listBasisB env),
       ("listCanon", fun _ => listCanonB env lc),
       ("keys", fun _ => decide (κ ls.ind = listName) && decide (κ ls.nilCtor = listNilName) &&
          decide (κ ls.consCtor = listConsName)),
       ("known", fun _ => decide (p.known.listNil = some ls.nilCtor) &&
          decide (p.known.listCons = some ls.consCtor)),
       ("levels", fun _ => listResFactsB p env ls κ lpsOf lc)]
    match parts.find? fun x => !x.2 () with
    | some (name, _) => name
    | none => "none"

/-- `ExtResCanon` on the results `extResOf?` reads, decided; `false` on the other shapes. -/
def extResCanonB (p : Program) (env : KEnv) (sch : ExtSchemaP) (κ : CId → KKey)
    (lpsOf : CId → List Nat) (lc? : Option ListCanonKeys) : FoTyExtP → Bool
  | .nat => true
  | .enum _ => true
  | .pair a b => pairResFactsB env sch.pair κ lpsOf &&
      extResCanonB p env sch κ lpsOf lc? a && extResCanonB p env sch κ lpsOf lc? b
  | .list t =>
    (match lc? with
     | some lc => listResFactsB p env sch.list κ lpsOf lc
     | none => false) && extResCanonB p env sch κ lpsOf lc? t
  | _ => false

/-- The first conjunct of `groundOkExtProdB` that fails, by name (untrusted, for the refusal
message only). -/
def groundRefusalExt (src : Program) (sch : ExtSchemaP) (ann : Src.Relevance.Ann)
    (key : Ixon.Address → Option KKey) (target addr : Ixon.Address) (root : CId)
    (args : List FoTyExtP) (res : FoTyExtP) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (Sl : List CId) (env' : KEnv) (Inst : List (CId × Levels)) : String :=
  let parts : List (String × (Unit → Bool)) :=
    [("root.inClosure", fun _ => decide (root ∈ Sl)),
     ("root.levels", fun _ => lvlsOf src root == 0),
     ("root.relevant", fun _ => match constClass ann root with
        | some r => r.irrAt [] == false
        | none => false),
     ("root.type", fun _ => match env'.find? (κ root) with
        | some ci => ci.toConstantVal.levelParams == [] &&
            decide (ci.toConstantVal.type =
              piTele (args.map fun t => (t.kexpr sch κ, { pw := Ix.Kernel.PropWhen.never }))
                (res.kexpr sch κ))
        | none => false),
     ("root.argTypes", fun _ => args.all (extTypeStoredPB src env' sch κ Sl)),
     ("root.resType", fun _ => extTypeStoredPB src env' sch κ Sl res),
     ("check", fun _ => groundCheckWPP src env' κ lpsOf ann Sl),
     ("noCanon", fun _ => noCanonAB src env' κ Sl),
     ("litDefs", fun _ => litDefsB env'),
     ("instCheck", fun _ => instCheckB src env' κ lpsOf [root] Inst),
     ("headRegime", fun _ => headRegimeSB src env' κ lpsOf ann Sl),
     ("target", fun _ => decide (addr = target) && decide (key target = some (κ root)))]
  match parts.find? fun x => !x.2 () with
  | some (name, _) => name
  | none => "none"

/-! ## The gate -/

/-- **Grounding of a data root at `n` `Nat` parameters**: `groundCheckExt` at the result type
`extResOf?` reads and the program's schema, with `extResCanonB` on the environment and keys
`groundCheckExt` grounds against. Returns the validated `(args, res)`. -/
def groundCheckExtRes (k : Src.KernelFront.Kernel) (src : Program) (ann : Src.Relevance.Ann)
    (n : Nat) (target : Ixon.Address) : Except String (List FoTyExtP × FoTyExtP) :=
  match src.roots.head? with
  | none => .error "noRoot"
  | some (addr, root) =>
    match extResOf? src root, extSchemaOf? src with
    | some res, some sch =>
      let κ := keyMap k.rd
      let Sl := closureOfExt src root []
      let lpsOf := lpsMap k.acc.env κ
      let env' := selEnv src k.acc.env κ Sl
      let keyAt : Ixon.Address → Option KKey :=
        fun a => (k.acc.ctx.keyAt (Src.KernelFront.kaddr a)).toOption
      let lc? := (arrayAuxOfEnv? k.acc.env keyAt).map (·.lc)
      if extResCanonB src env' sch κ lpsOf lc? res then
        (groundCheckExt k src ann sch (List.replicate n .nat) res target).mapError fun e =>
          s!"{e} ({groundRefusalExt src sch ann keyAt target addr root (List.replicate n .nat)
            res κ lpsOf Sl env' ((instWalk src [root] instFuel).getD [])})"
      else
        .error s!"resultCanon: the environment does not store the result type's canonical facts \
          ({listResRefusal src env' sch.list κ lpsOf lc?})"
    | none, _ => .error "resultType: the root's declared result is not a first-order data type"
    | _, none => .error "resultType: the program has no Prod constructor"

/-- An `Except.mapError` that succeeds is the success it maps. -/
theorem mapError_eq_ok {ε ε' α : Type} {f : ε → ε'} {x : Except ε α} {a : α}
    (h : x.mapError f = .ok a) : x = .ok a := by
  cases x with
  | error e => simp [Except.mapError] at h
  | ok b => simp only [Except.mapError, Except.ok.injEq] at h; rw [h]

end IxCC.Correct

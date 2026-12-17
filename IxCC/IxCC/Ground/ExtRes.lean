import IxCC.Ground.Pipeline
import IxCC.Ground.ArrayCheck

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

/-- The width whose word inductive (the inductive of `Program.wordCtor?`) is `r`. -/
def wordWidthOf? (p : Program) (r : CId) : Option IxCC.Src.Width :=
  [IxCC.Src.Width.w8, .w16, .w32, .w64].find? fun w => (p.wordCtor? w).bind (ctorInd? p) == some r

/-- A source type as an extended first-order type: `Nat`, a word inductive (`wordWidthOf?`), a
constant of the shape of `ByteArray` (`Exe.byteArrayIds?`), any other constant (an enumeration),
and `Prod a b` / `List a` / `Array a` at the program's `Prod`, `List` and `Array`. -/
def extTyOf? (p : Program) : Nat → Term → Option FoTyExtP
  | 0, _ => none
  | fuel + 1, t =>
    match t with
    | .const r [] =>
      some (if some r = p.known.nat then .nat
        else if let some w := wordWidthOf? p r then .word w
        else if (Exe.byteArrayIds? p (.const r [])).isSome then .byteArray
        else .enum r)
    | .app (.app (.const r _) a _ _) b _ _ =>
      if (p.known.prodMk.bind (ctorInd? p)) = some r then
        (extTyOf? p fuel a).bind fun a' => (extTyOf? p fuel b).map fun b' => .pair a' b'
      else none
    | .app (.const r _) a _ _ =>
      if (p.known.listCons.bind (ctorInd? p)) = some r then
        (extTyOf? p fuel a).map .list
      else if (p.known.arrayMk.bind (ctorInd? p)) = some r then
        (extTyOf? p fuel a).map .array
      else none
    | _ => none

/-- Root `root`'s declared result type (after its binders); a literal, which reads as no type,
when the root is not declared. -/
def resTermOf (p : Program) (root : CId) : Term :=
  match p.decl? root with
  | some d => (Src.Term.pis d.type).2
  | none => .natLit 0

/-- Root `root`'s declared result type as an extended first-order type. -/
def extResOf? (p : Program) (root : CId) : Option FoTyExtP :=
  match p.decl? root with
  | some d => extTyOf? p 64 (Src.Term.pis d.type).2
  | none => none

/-- The schema of the program's `Prod`, `List`, words and, when `resTy` has the shape of
`ByteArray`, of that `ByteArray` and its `Array`. Without a `ByteArray` result the `Array` slots
are the program's `Array.mk` and its inductive.

The `Option` slot and the slots the program does not have hold a placeholder constant: `Prod`'s
inductive, else `ByteArray`'s, else `Array`'s, else `Nat`'s. Any constant works. Every use of a
slot is directed by a type: the kernel type `FoTyExtP.kexpr`, the stored-type checks
(`extTypeStoredPB`), the canonical facts (`extResCanonB`), the reading facts (`extReadFactsB`)
and the shape reading (`resShapeB`) read a slot only at a parameter or result type whose kernel
type names it. A slot that no such type names is never read, so its placeholder constrains
nothing and is never trusted. -/
def extSchemaOf? (p : Program) (resTy : Term) : Option ExtSchemaP := do
  let ba? := Exe.byteArrayIds? p resTy
  let pair? : Option PairSchemaP :=
    p.known.prodMk.bind fun mk => (ctorInd? p mk).map fun prod => { ind := prod, mkCtor := mk }
  let arrMk? := p.known.arrayMk
  let fill ← (((pair?.map (·.ind)).orElse fun _ => ba?.map (·.baInd)).orElse fun _ =>
    arrMk?.bind (ctorInd? p)).orElse fun _ => p.known.nat
  let list : ListSchemaP :=
    match p.known.listNil, p.known.listCons with
    | some nil, some cons => { ind := (ctorInd? p cons).getD fill, nilCtor := nil, consCtor := cons }
    | _, _ => { ind := fill, nilCtor := fill, consCtor := fill }
  let word : IxCC.Src.Width → WordSchemaP := fun w =>
    match (p.wordCtor? w).bind (ctorInd? p), wordOpId p w .ofNat with
    | some ind, some ofNat => { ind, ofNat }
    | _, _ => { ind := fill, ofNat := fill }
  pure {
    word
    opt := { ind := fill, noneCtor := fill, someCtor := fill }
    pair := pair?.getD { ind := fill, mkCtor := fill }
    list
    byteArray := match ba? with
      | some ids => { ind := ids.baInd, mkCtor := ids.baMk, arrayInd := ids.arrInd,
                      arrayMkCtor := ids.arrMk }
      | none =>
        match arrMk? with
        | some mk => { ind := fill, mkCtor := fill, arrayInd := (ctorInd? p mk).getD fill,
                       arrayMkCtor := mk }
        | none => { ind := fill, mkCtor := fill, arrayInd := fill, arrayMkCtor := fill } }

/-! ## The canonicalization facts, decided -/

/-- A level of a `Prod` projection's structure sort is nonzero at universe `0`. -/
def projSortPos (e : ProjEntry .anon) : Bool :=
  levelEval (levelSubstFn (fun _ => 0) e.levelParams [.zero, .zero]) e.structSort != 0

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

/-- `WordCanonFacts` at width `w`, decided: the equality basis, the width's stored bridge and
tower with its constructors in the closure (`widthB`), and the schema's `ofNat` at the tower's. -/
def wordResFactsB (p : Program) (env : KEnv) (sch : ExtSchemaP) (κ : CId → KKey)
    (lpsOf : CId → List Nat) (Sl : List CId) (w : IxCC.Src.Width) : Bool :=
  eqBasisB env && widthB p env κ lpsOf Sl w &&
  match towKeys? p κ w with
  | some tk => decide (tk.ofNat = κ (sch.word w).ofNat)
  | none => false

/-- `ByteArrayResFacts`, decided at the array keys `aux` (untrusted): the `UInt8` facts, the
`List` facts, the stored `Array` basis and pins at the schema's `Array` and `Array.mk`, and the
program's `Array.mk` pin at the schema's. -/
def byteArrayResFactsB (p : Program) (env : KEnv) (sch : ExtSchemaP) (κ : CId → KKey)
    (lpsOf : CId → List Nat) (Sl : List CId) (aux : ArrayAuxKeys) : Bool :=
  wordResFactsB p env sch κ lpsOf Sl .w8 &&
  listResFactsB p env sch.list κ lpsOf aux.lc &&
  arrayBasisB env aux.ak && listCanonB env aux.lc && arrayPinsOkB p env κ lpsOf Sl aux.ak &&
  decide (κ sch.byteArray.arrayInd = aux.ak.array) &&
  decide (κ sch.byteArray.arrayMkCtor = aux.ak.arrayMk) &&
  decide (p.known.arrayMk = some sch.byteArray.arrayMkCtor)

/-- `ArrayResFacts`, decided at the array keys `aux` (untrusted): the `Array` half of
`byteArrayResFactsB`. -/
def arrayResFactsB (p : Program) (env : KEnv) (sch : ExtSchemaP) (κ : CId → KKey)
    (lpsOf : CId → List Nat) (Sl : List CId) (aux : ArrayAuxKeys) : Bool :=
  listResFactsB p env sch.list κ lpsOf aux.lc &&
  arrayBasisB env aux.ak && listCanonB env aux.lc && arrayPinsOkB p env κ lpsOf Sl aux.ak &&
  decide (κ sch.byteArray.arrayInd = aux.ak.array) &&
  decide (κ sch.byteArray.arrayMkCtor = aux.ak.arrayMk) &&
  decide (p.known.arrayMk = some sch.byteArray.arrayMkCtor)

/-- `ExtResCanon` on the results `extResOf?` reads, decided at the array keys `aux?`
(untrusted); `false` on the other shapes. -/
def extResCanonB (p : Program) (env : KEnv) (sch : ExtSchemaP) (κ : CId → KKey)
    (lpsOf : CId → List Nat) (Sl : List CId) (aux? : Option ArrayAuxKeys) : FoTyExtP → Bool
  | .nat => true
  | .enum _ => true
  | .word w => wordResFactsB p env sch κ lpsOf Sl w
  | .pair a b => pairResFactsB env sch.pair κ lpsOf &&
      extResCanonB p env sch κ lpsOf Sl aux? a && extResCanonB p env sch κ lpsOf Sl aux? b
  | .list t =>
    (match aux? with
     | some aux => listResFactsB p env sch.list κ lpsOf aux.lc
     | none => false) && extResCanonB p env sch κ lpsOf Sl aux? t
  | .byteArray =>
    match aux? with
    | some aux => byteArrayResFactsB p env sch κ lpsOf Sl aux
    | none => false
  | .array t =>
    (match aux? with
     | some aux => arrayResFactsB p env sch κ lpsOf Sl aux
     | none => false) && extResCanonB p env sch κ lpsOf Sl aux? t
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
     ("check", fun _ => groundCheckWPL src env' κ lpsOf ann Sl),
     ("noCanon", fun _ => noCanonAB src env' κ Sl),
     ("litDefs", fun _ => litDefsB env'),
     ("instCheck", fun _ => instCheckB src env' κ lpsOf [root] Inst),
     ("headRegime", fun _ => headRegimeSBL src env' κ lpsOf ann Sl),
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
    match extResOf? src root, extSchemaOf? src (resTermOf src root) with
    | some res, some sch =>
      let κ := keyMap k.rd
      let Sl := closureOfExt src root []
      let lpsOf := lpsMap k.acc.env κ
      let env' := selEnv src k.acc.env κ Sl
      let keyAt : Ixon.Address → Option KKey :=
        fun a => (k.acc.ctx.keyAt (Src.KernelFront.kaddr a)).toOption
      let aux? := arrayAuxOfEnv? k.acc.env keyAt
      if extResCanonB src env' sch κ lpsOf Sl aux? res then
        (groundCheckExt k src ann sch (List.replicate n .nat) res target).mapError fun e =>
          s!"{e} ({groundRefusalExt src sch ann keyAt target addr root (List.replicate n .nat)
            res κ lpsOf Sl env' ((instWalk src [root] instFuel).getD [])})"
      else
        .error s!"resultCanon: the environment does not store the result type's canonical facts \
          ({listResRefusal src env' sch.list κ lpsOf (aux?.map (·.lc))})"
    | none, _ => .error "resultType: the root's declared result is not a first-order data type"
    | _, none => .error "resultType: the program has no Nat, Prod, ByteArray or Array constant to build the result schema from"

/-- The decided hypotheses of the array check at `n` `Nat` parameters and an extended result
type `res` (`GroundedNatALExt`), with the root's key at `target`. -/
def groundOkBALExt (src : Program) (sch : ExtSchemaP) (ann : Src.Relevance.Ann)
    (key : Ixon.Address → Option KKey) (target addr : Ixon.Address) (root : CId) (n : Nat)
    (res : FoTyExtP) (κ : CId → KKey) (lpsOf : CId → List Nat) (Sl : List CId) (env' : KEnv)
    (Inst : List (CId × Levels)) (aux : ArrayAuxKeys) : Bool :=
  rootCheckExtPB src env' sch κ Sl ann root (List.replicate n .nat) res &&
  groundCheckArrL src env' κ lpsOf ann Sl aux &&
  noCanonAB src env' κ Sl &&
  litDefsB env' &&
  instCheckB src env' κ lpsOf [root] Inst &&
  headRegimeSBL src env' κ lpsOf ann Sl &&
  arrOkCtorPB src ann Inst &&
  extResCanonB src env' sch κ lpsOf Sl (some aux) res &&
  decide (addr = target) &&
  decide (key target = some (κ root))

/-- The constructors a word, `ByteArray` or `Array` result is built from (the word towers,
`ByteArray.mk`, `Array.mk` and the `List` constructors), seeded into the closure so that the
result's canonical facts can name them; none for other results. -/
def resultSeeds (p : Program) (sch : ExtSchemaP) : FoTyExtP → List CId
  | .word w => [p.wordCtor? w, p.known.bitVecOfFin, p.known.finMk].filterMap id
  | .array t =>
    [sch.byteArray.arrayMkCtor, sch.list.nilCtor, sch.list.consCtor] ++ resultSeeds p sch t
  | .byteArray =>
    [sch.byteArray.mkCtor, sch.byteArray.arrayMkCtor, sch.list.nilCtor, sch.list.consCtor] ++
      [p.wordCtor? .w8, p.known.bitVecOfFin, p.known.finMk].filterMap id
  | _ => []

/-- **Grounding of an array program's data root at `n` `Nat` parameters**: the array check
(`groundCheckArrL` and its companions, as `groundCheckA`) at the extended result type
`extResOf?` reads, with `extResCanonB` at the environment's array keys. Returns the result
type. -/
def groundCheckAExtRes (k : Src.KernelFront.Kernel) (src : Program) (ann : Src.Relevance.Ann)
    (n : Nat) (target : Ixon.Address) : Except String FoTyExtP :=
  match src.roots.head? with
  | none => .error "noRoot"
  | some (addr, root) =>
    match extResOf? src root, extSchemaOf? src (resTermOf src root) with
    | some res, some sch =>
      let κ := keyMap k.rd
      let Sl := slWithArraysP src (closureOfExt src root (resultSeeds src sch res))
      if budgetB src k.acc.env κ Sl then
        let lpsOf := lpsMap k.acc.env κ
        let env' := selEnv src k.acc.env κ Sl
        let Inst := instWithArraysP src ((instWalk src [root] instFuel).getD [])
        let keyAt : Ixon.Address → Option KKey :=
          fun a => (k.acc.ctx.keyAt (Src.KernelFront.kaddr a)).toOption
        match arrayAuxOfEnv? k.acc.env keyAt with
        | some aux =>
          if groundOkBALExt src sch ann keyAt target addr root n res κ lpsOf Sl env' Inst aux then
            .ok res
          else if extResCanonB src env' sch κ lpsOf Sl (some aux) res then
            .error "groundCheckAExt: the array grounding check refused"
          else
            .error "resultCanon: the environment does not store the result type's canonical facts"
        | none => .error "resultCanon: the environment has no Array keys"
      else
        .error "budget: the kernel's stored terms of the root's closure exceed 2^24 tree nodes"
    | none, _ => .error "resultType: the root's declared result is not a first-order data type"
    | _, none => .error "resultType: the program has no Nat, Prod, ByteArray or Array constant to build the result schema from"

/-- An `Except.mapError` that succeeds is the success it maps. -/
theorem mapError_eq_ok {ε ε' α : Type} {f : ε → ε'} {x : Except ε α} {a : α}
    (h : x.mapError f = .ok a) : x = .ok a := by
  cases x with
  | error e => simp [Except.mapError] at h
  | ok b => simp only [Except.mapError, Except.ok.injEq] at h; rw [h]

end IxCC.Correct

import IxCCAiur.IxVM.ClaimVerify

/-! # A modeled one-field structure and its projection function

The block `structure S where mk :: (a : Nat)` (type former, constructor, recursor), written as
`.anon` kernel declarations with hand-built addresses, together with its model advice:
`S._model := Nat`, `S.mk._model := fun a => a`, `S.rec._model := fun motive mk t => mk t` with its
`iota_0` theorem, the field model `S._model.proj_0 := fun s => s` with its `iota` theorem, and the
optional structural eta theorem, every theorem proved by `Eq.refl`.

Two checkers read these declarations:

* the trie-final checker behind the claim verifier (`runCertifiedKernelTrie`), which takes the
  modeled route whenever `S._model` is installed;
* the reference checker `checkDeclsPure`, whose dispatcher sends a block to `checkModeled` only when
  the native recogniser declines it. `blockTwoRec` carries a second copy of the recursor, which the
  recogniser declines, so the reference checker reaches `checkModeled` and its projection phase.

The `#guard`s pin the behaviour on the honest advice, whose field model is typed
`S._model → Nat`: both checkers accept, and `checkModeled` installs the projection function
`projFnName S 0` at type `S → Nat`. -/

open Ix.Kernel Ix.Kernel.BasisDSL
open IxCCAiur.IxVM.ClaimVerify

namespace IxCCAiur.IxVM.ModeledProjFixture

abbrev E := Expr .anon
abbrev K := Key .anon

/-- A 32-byte address whose first byte is `n`. -/
def addrOf (n : Nat) : Address :=
  ⟨ByteArray.mk (((List.replicate 32 (0 : UInt8)).set 0 n.toUInt8).set 1 0xAB).toArray⟩

def kid (n : Nat) : K := .id (addrOf n)
def kS : K := kid 1
def kMk : K := kid 2
def kRec : K := kid 3
def kRec2 : K := kid 4
def mdl (k : K) : K := auxKey k .model
def lvl1 : Level := .succ .zero
def natE : E := cnst natName
def sE : E := cnst kS
def smE : E := cnst (mdl kS)
def pm0 : K := projModelName kS 0
def pf0 : K := projFnName kS 0

/-! ## The block -/

def motTy : E := pi "t" sE (srt u)
def minTy : E := pi "a" natE (.app (bv 1) (.app (cnst kMk) (bv 0)))
/-- `S.rec.{u} : (motive : S → Sort u) → ((a : Nat) → motive (S.mk a)) → (t : S) → motive t` -/
def recTy : E := pi "motive" motTy <| pi "mk" minTy <| pi "t" sE (.app (bv 2) (bv 0))
def ruleRhs : E := lm "motive" motTy <| lm "mk" minTy <| lm "a" natE (.app (bv 1) (bv 0))

def block : List (ConstantInfo .anon) :=
  [ .indInfo ⟨kS, [], type1⟩ {},
    .ctorInfo ⟨kMk, [], piA natE sE⟩ 0 1,
    .recInfo ⟨kRec, [uN], recTy⟩ 2 2 [rule kMk 1 ruleRhs] ]

/-- `block` with a second recursor `kRec2` of the same type and rule. -/
def blockTwoRec : List (ConstantInfo .anon) :=
  block ++ [.recInfo ⟨kRec2, [uN], recTy⟩ 2 2 [rule kMk 1 ruleRhs]]

def blockNames : List K := [kS, kMk, kRec, kRec2]
/-- The public-to-model renaming of the block's names. -/
def ren (n : K) : K := if blockNames.contains n then mdl n else n

/-! ## The model advice -/

def motM : E := motTy.renameConsts ren
def minM : E := minTy.renameConsts ren
def recModel : E := lm "motive" motM <| lm "mk" minM <| lm "t" smE (.app (bv 1) (bv 0))

/-- `∀ motive mk a, @Eq (motive (S.mk._model a)) (R._model motive mk (S.mk._model a)) (mk a)` -/
def iotaStmt (kR : K) : E :=
  let slot : E := .app (bv 2) (.app (cnst (mdl kMk)) (bv 0))
  pi "motive" motM <| pi "mk" minM <| pi "a" natE <|
    ap3 (cnst eqName [u]) slot
      (ap3 (cnst (mdl kR) [u]) (bv 2) (bv 1) (.app (cnst (mdl kMk)) (bv 0)))
      (.app (bv 1) (bv 0))
def iotaPrf : E :=
  lm "motive" motM <| lm "mk" minM <| lm "a" natE <|
    ap2 (cnst eqReflName [u]) (.app (bv 2) (.app (cnst (mdl kMk)) (bv 0))) (.app (bv 1) (bv 0))

/-- `∀ a : Nat, @Eq Nat (S._model.proj_0 (S.mk._model a)) a` -/
def projIotaStmt : E :=
  pi "a" natE <| ap3 (cnst eqName [lvl1]) natE
    (.app (cnst pm0) (.app (cnst (mdl kMk)) (bv 0))) (bv 0)
def projIotaPrf : E := lm "a" natE (ap2 (cnst eqReflName [lvl1]) natE (bv 0))

/-- `∀ x : S._model, @Eq S._model x (S.mk._model (S._model.proj_0 x))` -/
def etaStmt : E :=
  pi "x" smE <| ap3 (cnst eqName [lvl1]) smE (bv 0)
    (.app (cnst (mdl kMk)) (.app (cnst pm0) (bv 0)))
def etaPrf : E := lm "x" smE (ap2 (cnst eqReflName [lvl1]) smE (bv 0))

/-- The model advice for `block`, with the field model `S._model.proj_0` at type
`S._model → projCod`, optionally followed by the structural eta theorem. -/
def modelDecls (projCod : E) (withEta : Bool) : List (Declaration .anon) :=
  [ .defnDecl ⟨mdl kS, [], type1⟩ natE (.regular 1),
    .defnDecl ⟨mdl kMk, [], piA natE smE⟩ (lm "a" natE (bv 0)) (.regular 2),
    .defnDecl ⟨mdl kRec, [uN], recTy.renameConsts ren⟩ recModel (.regular 3),
    .thmDecl ⟨auxKey (mdl kRec) (.iota 0), [uN], iotaStmt kRec⟩ iotaPrf,
    .defnDecl ⟨pm0, [], piA smE projCod⟩ (lm "s" smE (bv 0)) (.regular 2),
    .thmDecl ⟨auxKey pm0 .projIota, [], projIotaStmt⟩ projIotaPrf ] ++
  (if withEta then [.thmDecl ⟨auxKey (mdl kS) .eta, [], etaStmt⟩ etaPrf] else [])

/-- `modelDecls` plus the model of `kRec2` and its `iota_0` theorem. -/
def modelDeclsTwoRec (projCod : E) (withEta : Bool) : List (Declaration .anon) :=
  modelDecls projCod withEta ++
  [ .defnDecl ⟨mdl kRec2, [uN], recTy.renameConsts ren⟩ recModel (.regular 3),
    .thmDecl ⟨auxKey (mdl kRec2) (.iota 0), [uN], iotaStmt kRec2⟩ iotaPrf ]

def basis : List (Declaration .anon) := [.basisDecl .eqK, .basisDecl .natK]

/-- The honest stream: the field model is typed `S._model → Nat`. -/
def honestDecls : List (Declaration .anon) :=
  basis ++ modelDecls natE true ++ [.indDecl block 0]

/-- The honest stream over `blockTwoRec`. -/
def honestDeclsTwoRec : List (Declaration .anon) :=
  basis ++ modelDeclsTwoRec natE true ++ [.indDecl blockTwoRec 0]

/-- The stream over `blockTwoRec` whose field model is typed `S._model → S._model` (still the
identity, so its `iota` and eta theorems hold by `Eq.refl` because `S._model` unfolds to `Nat`),
while the public field type is `Nat`. `checkModeled` copies the projection function's type from
the field model renamed to public names, so it installs `projFnName S 0 : S → S` while the
function's rule reduces `projFnName S 0 (S.mk a)` to `a : Nat`. -/
def adversarialDeclsTwoRec : List (Declaration .anon) :=
  basis ++ modelDeclsTwoRec smE true ++ [.indDecl blockTwoRec 0]

/-! ## Checks -/

def fuel : Nat := 64

def specRun (ds : List (Declaration .anon)) : Except (CheckError .anon) (Env .anon) :=
  checkDeclsPure .verified (fueledOps .verified fuel) [] ds

/-- Is `ty` syntactically `S → cod`? -/
def isArrowFromS (cod ty : E) : Bool :=
  match ty with
  | .forallE d c _ => d == sE && c == cod
  | _ => false

/-- Does `env` store `projFnName S 0` as a projection function of type `S → cod`? -/
def projFnTypeIs (cod : E) (env : Env .anon) : Bool :=
  match env.find? pf0 with
  | some (.recInfo cv _ _ _) => isArrowFromS cod cv.type
  | _ => false

/-- `checkModeled` run on `block` at the environment the honest advice builds. -/
def directHonest : Option (Env .anon) :=
  match specRun (basis ++ modelDecls natE true) with
  | .error _ => none
  | .ok envAdv =>
    match checkModeled (m := CheckM .anon) .verified (fueledOps .verified fuel) envAdv block with
    | .error _ => none
    | .ok env => some env

#guard (runCertifiedKernelTrie false [] honestDecls).isSome

#guard match directHonest with
  | some env => projFnTypeIs natE env
  | none => false

#guard match specRun honestDeclsTwoRec with
  | .ok env => projFnTypeIs natE env
  | .error _ => false

end IxCCAiur.IxVM.ModeledProjFixture

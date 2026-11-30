import IxCCGrounding.RootCheck
import IxCCGrounding.WordBridge
import IxCCGrounding.StrLit

/-!
# Structured, Fixed-Width Word, and `ByteArray` First-Order Root ABI (`IxCCGrounding.RootCheckExt`)

Conservative extension of `IxCCGrounding.RootCheck` widening first-order root types and values
from `{Nat, Enum}` (`FoTy`, `FoVal`) to structured container and byte-buffer ABIs (`FoTyExt`,
`FoValExt`):

- `.nat` — arbitrary-precision `Nat`;
- `.enum (ind : CId)` — field-less enumerations without parameters, indices, or level params;
- `.word (w : Src.Width)` — fixed-width unsigned words (`UInt8`, `UInt16`, `UInt32`, `UInt64`);
- `.option (t : FoTyExt)` — polymorphic `Option.{0} t`;
- `.pair (a b : FoTyExt)` — polymorphic `Prod.{0, 0} a b` (supporting arbitrarily nested tuples
  and flat structs such as `Option (Prod Nat (Prod UInt64 ...))`);
- `.list (t : FoTyExt)` — polymorphic `List.{0} t`;
- `.byteArray` — canonical `ByteArray` ↔ `Array.{0} UInt8` ↔ `List.{0} UInt8` representation.

Main theorems proved directly in every `Ix.Kernel.Model V env` (zero `sorry`, standard axioms only):

- `foTyExt_kexpr_of_foTy` & `foValExt_of_foVal` & `foArgsExt_of_foArgs`: conservative extension of
  `RootCheck.FoTy`, `RootCheck.FoVal`, and `RootCheck.FoArgs`.
- `foTyExt_denotes`: every stored `FoTyExt` denotes a `Type 0` set (`T ∈ˢ univ 1`) in every model.
- `foValExt_denotes`: every `FoValExt` value/term pair `(v, e)` at type `t` denotes an element
  `X ∈ˢ T` where `e` denotes `X` and `t.kexpr sch κ` denotes `T`.
- `foArgsExt_denotes`: list-lifted argument denotation and membership.
- `foValExt_word_tow`: under `BridgeStored`, a `.word w` value denotes the canonical `WordBridge.towV`
  tower for `n < w.size`.
- `foValExt_byteArray_of_bytes` & `foValExt_byteArray_canonical`: every `FoValExt` at `.byteArray`
  uniquely corresponds to a canonical `List UInt8` / `ByteArray` value and denotes `byteArraySet`.
- Decidable Boolean checks (`extTypeStoredB`, `foValExtB`, `foArgsExtB`, `rootCheckExt`) with
  proved soundness (`extTypeStored_of_check`, `foValExt_of_check`, `foArgsExt_of_check`,
  `rootFactsExt_of_check`).
-/

namespace IxCC.Grounding

open Ix.Kernel
open Ix.Kernel.SetTheory
open Ix.Kernel.SetModel
open IxCC.Src (Value Slot Term CId Program Levels Width)

universe w

/-! ## Extended First-Order ABI Types and Schema -/

/-- Alias for `IxCC.Src.Width` (`w8 | w16 | w32 | w64`). -/
abbrev WordWidth := IxCC.Src.Width

/-- Extended first-order root ABI types: `Nat`, field-less enumerations, fixed-width words,
polymorphic `Option`, `Prod`, `List`, and canonical `ByteArray`. -/
inductive FoTyExt where
  | nat
  | enum (ind : CId)
  | word (w : WordWidth)
  | option (t : FoTyExt)
  | pair (a b : FoTyExt)
  | list (t : FoTyExt)
  | byteArray
  deriving DecidableEq, Repr

/-- Conservative embedding of `RootCheck.FoTy` into `FoTyExt`. -/
def FoTy.toExt : FoTy → FoTyExt
  | .nat => .nat
  | .enum D => .enum D

/-- Schema for one fixed-width word type (`UInt8`/`16`/`32`/`64`). -/
structure WordSchema where
  /-- Inductive type constant (`UIntN`). -/
  ind : CId
  /-- Conversion constructor (`UIntN.ofNat : Nat → UIntN`). -/
  ofNat : CId
  deriving DecidableEq, Repr

/-- Schema for polymorphic `Option`. -/
structure OptionSchema where
  ind : CId
  noneCtor : CId
  someCtor : CId
  deriving DecidableEq, Repr

/-- Schema for polymorphic `Prod`. -/
structure PairSchema where
  ind : CId
  mkCtor : CId
  deriving DecidableEq, Repr

/-- Schema for polymorphic `List`. -/
structure ListSchema where
  ind : CId
  nilCtor : CId
  consCtor : CId
  deriving DecidableEq, Repr

/-- Schema for `ByteArray` and its underlying `Array` wrapper (`ByteArray.mk (Array.mk xs)`). -/
structure ByteArraySchema where
  ind : CId
  mkCtor : CId
  arrayInd : CId
  arrayMkCtor : CId
  deriving DecidableEq, Repr

/-- Constant-ID schema supplying the container and word constants for `FoTyExt`. -/
structure ExtSchema where
  word : WordWidth → WordSchema
  opt : OptionSchema
  pair : PairSchema
  list : ListSchema
  byteArray : ByteArraySchema

/-- Kernel type expression of an extended first-order type at universe level `0`. -/
def FoTyExt.kexpr (sch : ExtSchema) (κ : CId → KKey) : FoTyExt → KExpr
  | .nat => .const natName []
  | .enum D => .const (κ D) []
  | .word w => .const (κ (sch.word w).ind) []
  | .option t => .app (.const (κ sch.opt.ind) [.zero]) (t.kexpr sch κ)
  | .pair a b => .app (.app (.const (κ sch.pair.ind) [.zero, .zero]) (a.kexpr sch κ)) (b.kexpr sch κ)
  | .list t => .app (.const (κ sch.list.ind) [.zero]) (t.kexpr sch κ)
  | .byteArray => .const (κ sch.byteArray.ind) []

/-- Conservative agreement of `FoTyExt.kexpr` with `FoTy.kexpr`. -/
theorem foTyExt_kexpr_of_foTy (sch : ExtSchema) (κ : CId → KKey) (t : FoTy) :
    t.toExt.kexpr sch κ = t.kexpr κ := by
  cases t <;> rfl

/-! ## Extended First-Order Values (`FoValExt`, `FoArgsExt`) -/

/-- Canonical kernel term for a `List UInt8` encoded by `bs : List UInt8`. -/
def byteListE (sch : ExtSchema) (κ : CId → KKey) : List UInt8 → KExpr
  | [] => .app (.const (κ sch.list.nilCtor) [.zero]) (.const (κ (sch.word .w8).ind) [])
  | b :: bs =>
    .app (.app (.app (.const (κ sch.list.consCtor) [.zero]) (.const (κ (sch.word .w8).ind) []))
      (.app (.const (κ (sch.word .w8).ofNat) []) (litE b.toNat)))
      (byteListE sch κ bs)

/-- Canonical kernel term for a `ByteArray` (`ByteArray.mk (Array.mk (byteListE bs))`). -/
def byteArrayE (sch : ExtSchema) (κ : CId → KKey) (bs : List UInt8) : KExpr :=
  .app (.const (κ sch.byteArray.mkCtor) [])
    (.app (.app (.const (κ sch.byteArray.arrayMkCtor) [.zero]) (.const (κ (sch.word .w8).ind) []))
      (byteListE sch κ bs))

/-- Canonical `Src.Value` for a `List UInt8` (at type-parameter slot `pα`). -/
def byteListVal? (p : Program) (sch : ExtSchema) (pα : Slot) : List UInt8 → Option Value
  | [] => some (.con sch.list.nilCtor [0] [pα] [])
  | b :: bs => do
    let vb ← p.mkWord? .w8 b.toNat
    let vt ← byteListVal? p sch pα bs
    pure (.con sch.list.consCtor [0] [pα] [vb, vt])

/-- Canonical `Src.Value` for a `ByteArray` (`ByteArray.mk (Array.mk (byteListVal? bs))`). -/
def byteArrayVal? (p : Program) (sch : ExtSchema) (pArr pList : Slot) (bs : List UInt8) :
    Option Value := do
  let vl ← byteListVal? p sch pList bs
  pure (.con sch.byteArray.mkCtor [] [] [.con sch.byteArray.arrayMkCtor [0] [pArr] [vl]])

/-- **Extended first-order value relation** between `Src.Value` and kernel `KExpr` across all
`FoTyExt` shapes (`Nat`, enums, fixed-width words, `Option`, `Prod`, `List`, and `ByteArray`). -/
inductive FoValExt (p : Program) (sch : ExtSchema) (κ : CId → KKey) :
    FoTyExt → Value → KExpr → Prop where
  | nat (n : Nat) : FoValExt p sch κ .nat (.lit n) (litE n)
  | enum {D c : CId} {i : Nat} {safe : Bool} {cs : List CId} {ty : Term} :
      p.decl? D = some (.induct safe 0 0 0 ty cs) → cs[i]? = some c →
      FoValExt p sch κ (.enum D) (.con c [] [] []) (.const (κ c) [])
  | word {w : WordWidth} {n : Nat} {v : Value} :
      n < w.size → p.mkWord? w n = some v →
      FoValExt p sch κ (.word w) v (.app (.const (κ (sch.word w).ofNat) []) (litE n))
  | optionNone {t : FoTyExt} (pα : Slot) :
      FoValExt p sch κ (.option t)
        (.con sch.opt.noneCtor [0] [pα] [])
        (.app (.const (κ sch.opt.noneCtor) [.zero]) (t.kexpr sch κ))
  | optionSome {t : FoTyExt} (pα : Slot) {v : Value} {e : KExpr} :
      FoValExt p sch κ t v e →
      FoValExt p sch κ (.option t)
        (.con sch.opt.someCtor [0] [pα] [v])
        (.app (.app (.const (κ sch.opt.someCtor) [.zero]) (t.kexpr sch κ)) e)
  | pair {a b : FoTyExt} (pα pβ : Slot) {va vb : Value} {ea eb : KExpr} :
      FoValExt p sch κ a va ea →
      FoValExt p sch κ b vb eb →
      FoValExt p sch κ (.pair a b)
        (.con sch.pair.mkCtor [0, 0] [pα, pβ] [va, vb])
        (.app (.app (.app (.app (.const (κ sch.pair.mkCtor) [.zero, .zero])
          (a.kexpr sch κ)) (b.kexpr sch κ)) ea) eb)
  | listNil {t : FoTyExt} (pα : Slot) :
      FoValExt p sch κ (.list t)
        (.con sch.list.nilCtor [0] [pα] [])
        (.app (.const (κ sch.list.nilCtor) [.zero]) (t.kexpr sch κ))
  | listCons {t : FoTyExt} (pα : Slot) {vh vt : Value} {eh et : KExpr} :
      FoValExt p sch κ t vh eh →
      FoValExt p sch κ (.list t) vt et →
      FoValExt p sch κ (.list t)
        (.con sch.list.consCtor [0] [pα] [vh, vt])
        (.app (.app (.app (.const (κ sch.list.consCtor) [.zero]) (t.kexpr sch κ)) eh) et)
  | byteArray (pα : Slot) {vList : Value} {eList : KExpr} :
      FoValExt p sch κ (.list (.word .w8)) vList eList →
      FoValExt p sch κ .byteArray
        (.con sch.byteArray.mkCtor [] [] [.con sch.byteArray.arrayMkCtor [0] [pα] [vList]])
        (.app (.const (κ sch.byteArray.mkCtor) [])
          (.app (.app (.const (κ sch.byteArray.arrayMkCtor) [.zero])
            (.const (κ (sch.word .w8).ind) [])) eList))

/-- List-lifted extended first-order argument relation. -/
inductive FoArgsExt (p : Program) (sch : ExtSchema) (κ : CId → KKey) :
    List FoTyExt → List Value → List KExpr → Prop where
  | nil : FoArgsExt p sch κ [] [] []
  | cons {t : FoTyExt} {ts : List FoTyExt} {x : Value} {xs : List Value}
      {e : KExpr} {es : List KExpr} :
      FoValExt p sch κ t x e → FoArgsExt p sch κ ts xs es →
      FoArgsExt p sch κ (t :: ts) (x :: xs) (e :: es)

/-- **Conservative extension of `RootCheck.FoVal`**: every `FoVal` is a `FoValExt` at `t.toExt`. -/
theorem foValExt_of_foVal {p : Program} {sch : ExtSchema} {κ : CId → KKey}
    {t : FoTy} {v : Value} {e : KExpr} (h : FoVal p κ t v e) :
    FoValExt p sch κ t.toExt v e := by
  cases h with
  | nat n => exact .nat n
  | enum hd hc => exact .enum hd hc

/-- **Conservative extension of `RootCheck.FoArgs`**. -/
theorem foArgsExt_of_foArgs {p : Program} {sch : ExtSchema} {κ : CId → KKey}
    {ts : List FoTy} {xs : List Value} {es : List KExpr} (h : FoArgs p κ ts xs es) :
    FoArgsExt p sch κ (ts.map FoTy.toExt) xs es := by
  induction h with
  | nil => exact .nil
  | cons hv _ ih => exact .cons (foValExt_of_foVal hv) ih

/-! ## Stored Kernel Environment Clauses (`ExtTypeStored`, `RootFactsExt`) -/

/-- `Nat` stored with its basis and `Type 0` sort (`Sort 1`), allowing `Nat` inside polymorphic
`Option`/`Prod`/`List` types. -/
def NatTypeStored (env : KEnv) : Prop :=
  NatBasis env ∧
  ∃ ci : ConstantInfo .anon,
    env.find? natName = some ci ∧
    ci.toConstantVal.levelParams = [] ∧
    ci.toConstantVal.type = .sort (.succ .zero)

/-- Enumeration stored as in `RootCheck.EnumStored`, additionally recording `D : Type 0`. -/
def EnumTypeStored (p : Program) (env : KEnv) (κ : CId → KKey) (S : CId → Prop) (D : CId) : Prop :=
  EnumStored p env κ S D ∧
  ∃ ci : ConstantInfo .anon,
    env.find? (κ D) = some ci ∧
    ci.toConstantVal.levelParams = [] ∧
    ci.toConstantVal.type = .sort (.succ .zero)

/-- Fixed-width word type `UIntN : Type 0` and `UIntN.ofNat : Nat → UIntN` stored in `env`. -/
structure WordTypeStored (env : KEnv) (κ : CId → KKey) (ws : WordSchema) : Prop where
  ty : ∃ ci : ConstantInfo .anon,
    env.find? (κ ws.ind) = some ci ∧
    ci.toConstantVal.levelParams = [] ∧
    ci.toConstantVal.type = .sort (.succ .zero)
  ofNat : ∃ (ci : ConstantInfo .anon) (mb : BinderMeta),
    env.find? (κ ws.ofNat) = some ci ∧
    ci.toConstantVal.levelParams = [] ∧
    ci.toConstantVal.type = .forallE natK (.const (κ ws.ind) []) mb

/-- Polymorphic `Option.{u}` and its `none`/`some` constructors stored in `env`. -/
structure OptionTypeStored (env : KEnv) (κ : CId → KKey) (os : OptionSchema) : Prop where
  ind : ∃ (ci : ConstantInfo .anon) (u : LevelParam) (mb : BinderMeta),
    env.find? (κ os.ind) = some ci ∧
    ci.toConstantVal.levelParams = [u] ∧
    ci.toConstantVal.type = .forallE (.sort (.succ (.param u))) (.sort (.succ (.param u))) mb
  noneCtor : ∃ (ci : ConstantInfo .anon) (u : LevelParam) (mb : BinderMeta),
    env.find? (κ os.noneCtor) = some ci ∧
    ci.toConstantVal.levelParams = [u] ∧
    ci.toConstantVal.type =
      .forallE (.sort (.succ (.param u))) (.app (.const (κ os.ind) [.param u]) (.bvar 0)) mb
  someCtor : ∃ (ci : ConstantInfo .anon) (u : LevelParam) (m1 m2 : BinderMeta),
    env.find? (κ os.someCtor) = some ci ∧
    ci.toConstantVal.levelParams = [u] ∧
    ci.toConstantVal.type =
      .forallE (.sort (.succ (.param u)))
        (.forallE (.bvar 0) (.app (.const (κ os.ind) [.param u]) (.bvar 1)) m2) m1

/-- Polymorphic `Prod.{u, v}` and `Prod.mk.{u, v}` stored in `env`. -/
structure PairTypeStored (env : KEnv) (κ : CId → KKey) (ps : PairSchema) : Prop where
  ind : ∃ (ci : ConstantInfo .anon) (u v : LevelParam) (m1 m2 : BinderMeta),
    env.find? (κ ps.ind) = some ci ∧
    ci.toConstantVal.levelParams = [u, v] ∧
    ci.toConstantVal.type =
      .forallE (.sort (.succ (.param u)))
        (.forallE (.sort (.succ (.param v))) (.sort (.succ (.max (.param u) (.param v)))) m2) m1
  mkCtor : ∃ (ci : ConstantInfo .anon) (u v : LevelParam) (m1 m2 m3 m4 : BinderMeta),
    env.find? (κ ps.mkCtor) = some ci ∧
    ci.toConstantVal.levelParams = [u, v] ∧
    ci.toConstantVal.type =
      .forallE (.sort (.succ (.param u)))
        (.forallE (.sort (.succ (.param v)))
          (.forallE (.bvar 1)
            (.forallE (.bvar 1)
              (.app (.app (.const (κ ps.ind) [.param u, .param v]) (.bvar 3)) (.bvar 2))
              m4) m3) m2) m1

/-- Polymorphic `List.{u}` and `List.nil` / `List.cons` stored in `env`. -/
structure ListTypeStored (env : KEnv) (κ : CId → KKey) (ls : ListSchema) : Prop where
  ind : ∃ (ci : ConstantInfo .anon) (u : LevelParam) (mb : BinderMeta),
    env.find? (κ ls.ind) = some ci ∧
    ci.toConstantVal.levelParams = [u] ∧
    ci.toConstantVal.type = .forallE (.sort (.succ (.param u))) (.sort (.succ (.param u))) mb
  nilCtor : ∃ (ci : ConstantInfo .anon) (u : LevelParam) (mb : BinderMeta),
    env.find? (κ ls.nilCtor) = some ci ∧
    ci.toConstantVal.levelParams = [u] ∧
    ci.toConstantVal.type =
      .forallE (.sort (.succ (.param u))) (.app (.const (κ ls.ind) [.param u]) (.bvar 0)) mb
  consCtor : ∃ (ci : ConstantInfo .anon) (u : LevelParam) (m1 m2 m3 : BinderMeta),
    env.find? (κ ls.consCtor) = some ci ∧
    ci.toConstantVal.levelParams = [u] ∧
    ci.toConstantVal.type =
      .forallE (.sort (.succ (.param u)))
        (.forallE (.bvar 0)
          (.forallE (.app (.const (κ ls.ind) [.param u]) (.bvar 1))
            (.app (.const (κ ls.ind) [.param u]) (.bvar 2)) m3) m2) m1

/-- `Array.{u}`, `Array.mk.{u}`, `ByteArray`, and `ByteArray.mk` stored in `env`. -/
structure ByteArrayTypeStored (env : KEnv) (κ : CId → KKey) (ls : ListSchema)
    (w8 : WordSchema) (bs : ByteArraySchema) : Prop where
  u8 : WordTypeStored env κ w8
  list : ListTypeStored env κ ls
  arrayInd : ∃ (ci : ConstantInfo .anon) (u : LevelParam) (mb : BinderMeta),
    env.find? (κ bs.arrayInd) = some ci ∧
    ci.toConstantVal.levelParams = [u] ∧
    ci.toConstantVal.type = .forallE (.sort (.succ (.param u))) (.sort (.succ (.param u))) mb
  arrayMk : ∃ (ci : ConstantInfo .anon) (u : LevelParam) (m1 m2 : BinderMeta),
    env.find? (κ bs.arrayMkCtor) = some ci ∧
    ci.toConstantVal.levelParams = [u] ∧
    ci.toConstantVal.type =
      .forallE (.sort (.succ (.param u)))
        (.forallE (.app (.const (κ ls.ind) [.param u]) (.bvar 0))
          (.app (.const (κ bs.arrayInd) [.param u]) (.bvar 1)) m2) m1
  baInd : ∃ ci : ConstantInfo .anon,
    env.find? (κ bs.ind) = some ci ∧
    ci.toConstantVal.levelParams = [] ∧
    ci.toConstantVal.type = .sort (.succ .zero)
  baMk : ∃ (ci : ConstantInfo .anon) (mb : BinderMeta),
    env.find? (κ bs.mkCtor) = some ci ∧
    ci.toConstantVal.levelParams = [] ∧
    ci.toConstantVal.type =
      .forallE (.app (.const (κ bs.arrayInd) [.zero]) (.const (κ w8.ind) []))
        (.const (κ bs.ind) []) mb

/-- Recursive stored-environment predicate for every extended first-order ABI type. -/
def ExtTypeStored (p : Program) (env : KEnv) (sch : ExtSchema) (κ : CId → KKey)
    (S : CId → Prop) : FoTyExt → Prop
  | .nat => NatTypeStored env
  | .enum D => EnumTypeStored p env κ S D
  | .word w => NatTypeStored env ∧ WordTypeStored env κ (sch.word w)
  | .option t => OptionTypeStored env κ sch.opt ∧ ExtTypeStored p env sch κ S t
  | .pair a b => PairTypeStored env κ sch.pair ∧
      ExtTypeStored p env sch κ S a ∧ ExtTypeStored p env sch κ S b
  | .list t => ListTypeStored env κ sch.list ∧ ExtTypeStored p env sch κ S t
  | .byteArray => NatTypeStored env ∧
      ByteArrayTypeStored env κ sch.list (sch.word .w8) sch.byteArray

/-- Extended root facts generalizing `RootCheck.RootFacts` to `FoTyExt` argument/result ABIs. -/
structure RootFactsExt (p : Program) (env : KEnv) (sch : ExtSchema) (κ : CId → KKey)
    (ann : IxCC.Src.Relevance.Ann) (S : CId → Prop) (root : CId)
    (args : List FoTyExt) (res : FoTyExt) : Prop where
  mem : S root
  ok : Ok p ann root []
  stored : ∃ ci : ConstantInfo .anon, env.find? (κ root) = some ci ∧
    ci.toConstantVal.levelParams = [] ∧
    ci.toConstantVal.type =
      piTele (args.map fun t => (t.kexpr sch κ, { pw := PropWhen.never })) (res.kexpr sch κ)
  argTypes : ∀ t ∈ args, ExtTypeStored p env sch κ S t
  resType : ExtTypeStored p env sch κ S res

/-- Conservative lifting of `RootCheck.RootFacts` to `RootFactsExt`. -/
theorem rootFactsExt_of_rootFacts {p : Program} {env : KEnv} {sch : ExtSchema} {κ : CId → KKey}
    {ann : IxCC.Src.Relevance.Ann} {S : CId → Prop} {root : CId}
    {args : List FoTy} {res : FoTy}
    (hR : RootFacts p env κ ann S root args res)
    (hNat : NatTypeStored env)
    (hEnumTy : ∀ D, (FoTy.enum D ∈ args ∨ res = .enum D) →
      ∃ ci : ConstantInfo .anon, env.find? (κ D) = some ci ∧
        ci.toConstantVal.levelParams = [] ∧ ci.toConstantVal.type = .sort (.succ .zero)) :
    RootFactsExt p env sch κ ann S root (args.map FoTy.toExt) res.toExt := by
  refine ⟨hR.mem, hR.ok, ?_, ?_, ?_⟩
  · obtain ⟨ci, hf, hlp, hty⟩ := hR.stored
    refine ⟨ci, hf, hlp, ?_⟩
    rw [hty, foTyExt_kexpr_of_foTy, List.map_map]
    congr 1
    apply List.map_congr_left
    intro t _
    simp [Function.comp, foTyExt_kexpr_of_foTy]
  · intro t ht
    obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp ht
    cases t0 with
    | nat => exact hNat
    | enum D => exact ⟨hR.enums D (.inl ht0), hEnumTy D (.inl ht0)⟩
  · cases hres : res with
    | nat => exact hNat
    | enum D => exact ⟨hR.enums D (.inr hres), hEnumTy D (.inr hres)⟩

/-! ## Grounding Soundness in Every `Ix.Kernel.Model V env` -/

section Semantics

variable {V : Type w} [Ix.Kernel.SetTheory V] {env : KEnv}

/-- A constant with two level parameters `[u, v]`, instantiated at `[.zero, .zero]`, denotes
`M.cval n (fun _ => 0)` (by `CvalParams`). -/
theorem den_const_zero2 {M : Model V env} (hcv : CvalParams M) {φ : LevelParam → Nat}
    {ρ : BVarIdx → V} {n : KKey} {ci : ConstantInfo .anon} {u v : LevelParam} {X : V}
    (hf : env.find? n = some ci) (hl : ci.toConstantVal.levelParams = [u, v]) :
    Denotes M.cval env φ ρ (.const n [.zero, .zero]) X ↔ X = M.cval n (fun _ => 0) := by
  have heq : M.cval n (Level.substFn φ [u, v] [.zero, .zero]) = M.cval n (fun _ => 0) :=
    hcv n ci hf _ _ fun q hq => by
      rw [hl] at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · simp [Level.substFn, Level.eval]
      · simp only [Level.substFn, Level.eval]
        split <;> simp
  constructor
  · intro h
    cases h with
    | const hf' _ =>
      rw [hf] at hf'; cases hf'
      rw [hl]
      exact heq
  · rintro rfl
    rw [← heq]
    have h' := Denotes.const (cval := M.cval) (env := env) (φ := φ) (ρ := ρ) (us := [.zero, .zero])
      hf (by rw [hl]; rfl)
    rwa [hl] at h'

/-- A constant with one level parameter `[p]`, instantiated at `[.param q]` under `fun _ => 0`,
denotes `M.cval n (fun _ => 0)`. -/
private theorem den_const_param1_zero {M : Model V env} (hcv : CvalParams M)
    {ρ : BVarIdx → V} {n : KKey} {ci : ConstantInfo .anon} {p q : LevelParam}
    (hf : env.find? n = some ci) (hl : ci.toConstantVal.levelParams = [p]) :
    Denotes M.cval env (fun _ => 0) ρ (.const n [.param q]) (M.cval n (fun _ => 0)) := by
  have hc := Denotes.const (cval := M.cval) (env := env) (φ := fun _ => 0) (ρ := ρ)
    (us := [.param q]) hf (by rw [hl]; rfl)
  have heq : M.cval n (Level.substFn (fun _ => 0) ci.toConstantVal.levelParams [.param q]) =
      M.cval n (fun _ => 0) :=
    hcv n ci hf _ _ fun r hr => by
      rw [hl, List.mem_singleton] at hr; subst hr
      rw [hl]; simp [Level.substFn, Level.eval]
  rwa [heq] at hc

/-- A constant with two level parameters `[u, v]`, instantiated at `[.param u', .param v']` under
`fun _ => 0`, denotes `M.cval n (fun _ => 0)`. -/
private theorem den_const_param2_zero {M : Model V env} (hcv : CvalParams M)
    {ρ : BVarIdx → V} {n : KKey} {ci : ConstantInfo .anon} {u v u' v' : LevelParam}
    (hf : env.find? n = some ci) (hl : ci.toConstantVal.levelParams = [u, v]) :
    Denotes M.cval env (fun _ => 0) ρ (.const n [.param u', .param v']) (M.cval n (fun _ => 0)) := by
  have hc := Denotes.const (cval := M.cval) (env := env) (φ := fun _ => 0) (ρ := ρ)
    (us := [.param u', .param v']) hf (by rw [hl]; rfl)
  have heq : M.cval n (Level.substFn (fun _ => 0) ci.toConstantVal.levelParams
      [.param u', .param v']) = M.cval n (fun _ => 0) :=
    hcv n ci hf _ _ fun r hr => by
      rw [hl] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rw [hl]
      rcases hr with rfl | rfl
      · simp [Level.substFn, Level.eval]
      · simp only [Level.substFn, Level.eval]
        split <;> simp
  rwa [heq] at hc

/-- Any constant stored with `levelParams = []` and `type = Sort 1` denotes a member of `univ 1`. -/
private theorem const0_mem_univ1 (M : Model V env) {n : KKey} {ci : ConstantInfo .anon}
    (hf : env.find? n = some ci) (hl : ci.toConstantVal.levelParams = [])
    (hty : ci.toConstantVal.type = .sort (.succ .zero))
    (φ : LevelParam → Nat) (ρ : BVarIdx → V) :
    Denotes M.cval env φ ρ (.const n []) (M.cval n φ) ∧ M.cval n φ ∈ˢ (univ 1 : V) := by
  refine ⟨(den_const0 hf hl).mpr rfl, ?_⟩
  obtain ⟨T, hT, hm⟩ := mem_key M hf φ (fun _ => empty)
  rw [hty] at hT
  have hTe := den_sort.mp hT
  simpa [Level.eval] using hTe ▸ hm

/-- **Type denotation soundness (`foTyExt_denotes`)**: every stored `FoTyExt` denotes a `Type 0`
set (`T ∈ˢ univ 1`) in every `Ix.Kernel.Model V env`, independent of `ρ`. -/
theorem foTyExt_denotes (M : Model V env) (hcv : CvalParams M)
    {p : Program} {sch : ExtSchema} {κ : CId → KKey} {S : CId → Prop}
    (φ : LevelParam → Nat) :
    ∀ {t : FoTyExt}, ExtTypeStored p env sch κ S t →
      ∃ T : V, (∀ ρ, Denotes M.cval env φ ρ (t.kexpr sch κ) T) ∧ T ∈ˢ (univ 1 : V)
  | .nat, h => by
    obtain ⟨_, ci, hf, hl, hty⟩ := h
    refine ⟨M.cval natName φ, fun ρ => (const0_mem_univ1 M hf hl hty φ ρ).1,
      (const0_mem_univ1 M hf hl hty φ (fun _ => empty)).2⟩
  | .enum D, h => by
    obtain ⟨_, ci, hf, hl, hty⟩ := h
    refine ⟨M.cval (κ D) φ, fun ρ => (const0_mem_univ1 M hf hl hty φ ρ).1,
      (const0_mem_univ1 M hf hl hty φ (fun _ => empty)).2⟩
  | .word w, h => by
    obtain ⟨_, hW⟩ := h
    obtain ⟨ci, hf, hl, hty⟩ := hW.ty
    refine ⟨M.cval (κ (sch.word w).ind) φ, fun ρ => (const0_mem_univ1 M hf hl hty φ ρ).1,
      (const0_mem_univ1 M hf hl hty φ (fun _ => empty)).2⟩
  | .option t, h => by
    obtain ⟨hOpt, ht⟩ := h
    obtain ⟨T, hTD, hTU⟩ := foTyExt_denotes M hcv φ ht
    obtain ⟨ci, u, mb, hf, hl, hty⟩ := hOpt.ind
    refine ⟨app (M.cval (κ sch.opt.ind) (fun _ => 0)) T, ?_, ?_⟩
    · intro ρ
      exact .app ((den_const_zero1 hcv hf hl).mpr rfl) (hTD ρ)
    · obtain ⟨Tpi, hTpi, hm⟩ := mem_key M hf (fun _ => 0) (fun _ => empty)
      rw [hty] at hTpi
      have hU : Denotes M.cval env (fun _ => 0) (fun _ => empty)
          (.sort (.succ (.param u))) (univ 1) := by
        rw [den_sort]; simp [Level.eval]
      obtain ⟨B, hB, hmem⟩ := app_mem_den_pi hTpi hU hm hTU
      have hBe : B = univ 1 := by simpa [Level.eval] using den_sort.mp hB
      rwa [hBe] at hmem
  | .pair a b, h => by
    obtain ⟨hPr, ha, hb⟩ := h
    obtain ⟨Ta, hTaD, hTaU⟩ := foTyExt_denotes M hcv φ ha
    obtain ⟨Tb, hTbD, hTbU⟩ := foTyExt_denotes M hcv φ hb
    obtain ⟨ci, u, v, m1, m2, hf, hl, hty⟩ := hPr.ind
    refine ⟨app (app (M.cval (κ sch.pair.ind) (fun _ => 0)) Ta) Tb, ?_, ?_⟩
    · intro ρ
      exact .app (.app ((den_const_zero2 hcv hf hl).mpr rfl) (hTaD ρ)) (hTbD ρ)
    · obtain ⟨Tpi, hTpi, hm⟩ := mem_key M hf (fun _ => 0) (fun _ => empty)
      rw [hty] at hTpi
      have hU1 : Denotes M.cval env (fun _ => 0) (fun _ => empty)
          (.sort (.succ (.param u))) (univ 1) := by
        rw [den_sort]; simp [Level.eval]
      obtain ⟨B1, hB1, hm1⟩ := app_mem_den_pi hTpi hU1 hm hTaU
      have hU2 : Denotes M.cval env (fun _ => 0) (push Ta (fun _ => empty))
          (.sort (.succ (.param v))) (univ 1) := by
        rw [den_sort]; simp [Level.eval]
      obtain ⟨B2, hB2, hm2⟩ := app_mem_den_pi hB1 hU2 hm1 hTbU
      have hB2e : B2 = univ 1 := by simpa [Level.eval] using den_sort.mp hB2
      rwa [hB2e] at hm2
  | .list t, h => by
    obtain ⟨hL, ht⟩ := h
    obtain ⟨T, hTD, hTU⟩ := foTyExt_denotes M hcv φ ht
    obtain ⟨ci, u, mb, hf, hl, hty⟩ := hL.ind
    refine ⟨app (M.cval (κ sch.list.ind) (fun _ => 0)) T, ?_, ?_⟩
    · intro ρ
      exact .app ((den_const_zero1 hcv hf hl).mpr rfl) (hTD ρ)
    · obtain ⟨Tpi, hTpi, hm⟩ := mem_key M hf (fun _ => 0) (fun _ => empty)
      rw [hty] at hTpi
      have hU : Denotes M.cval env (fun _ => 0) (fun _ => empty)
          (.sort (.succ (.param u))) (univ 1) := by
        rw [den_sort]; simp [Level.eval]
      obtain ⟨B, hB, hmem⟩ := app_mem_den_pi hTpi hU hm hTU
      have hBe : B = univ 1 := by simpa [Level.eval] using den_sort.mp hB
      rwa [hBe] at hmem
  | .byteArray, h => by
    obtain ⟨_, hBA⟩ := h
    obtain ⟨ci, hf, hl, hty⟩ := hBA.baInd
    refine ⟨M.cval (κ sch.byteArray.ind) φ, fun ρ => (const0_mem_univ1 M hf hl hty φ ρ).1,
      (const0_mem_univ1 M hf hl hty φ (fun _ => empty)).2⟩

/-- Helper: `Denotes` of a type expression does not depend on `φ` when `t` is stored,
Wait — we only need `foTyExt_denotes` at the caller's `φ`! Here we prove **`foValExt_denotes`**:
for every `FoValExt p sch κ t v e`, in every `Ix.Kernel.Model V env` with `CvalParams M`,
`e` denotes some `X`, `t.kexpr sch κ` denotes some `T`, and `X ∈ˢ T`. -/
theorem foValExt_denotes (M : Model V env) (hcv : CvalParams M)
    {p : Program} {sch : ExtSchema} {κ : CId → KKey} {S : CId → Prop}
    (φ : LevelParam → Nat) (ρ : BVarIdx → V) :
    ∀ {t : FoTyExt} {v : Value} {e : KExpr},
      ExtTypeStored p env sch κ S t →
      FoValExt p sch κ t v e →
      ∃ X T : V,
        Denotes M.cval env φ ρ e X ∧
        Denotes M.cval env φ ρ (t.kexpr sch κ) T ∧
        X ∈ˢ T
  | .nat, _, _, hSt, .nat n => by
    have hF := natFacts M hSt.1 φ
    exact ⟨litSet M φ n, M.cval natName φ,
      (lit_den M hF ρ n _).mpr rfl, (hF.natD ρ _).mpr rfl, lit_mem M hF n⟩
  | .enum D, _, _, hSt, .enum (c := c) (i := i) hd hc => by
    obtain ⟨⟨safe', ty', cs', hd', ⟨ciD, hfD, hlD⟩, hcs, _⟩, _⟩ := hSt
    rw [hd] at hd'
    injection hd' with hd''
    injection hd'' with _ _ _ _ _ hcsEq
    subst hcsEq
    obtain ⟨_, -, cv, hfc, hlc, htc⟩ := hcs i c hc
    refine ⟨M.cval (κ c) φ, M.cval (κ D) φ,
      (den_const0 hfc hlc).mpr rfl, (den_const0 hfD hlD).mpr rfl, ?_⟩
    obtain ⟨T, hT, hm⟩ := mem_key M hfc φ ρ
    simp only [ConstantInfo.toConstantVal, htc] at hT
    rwa [(den_const0 hfD hlD).mp hT] at hm
  | .word w, _, _, hSt, .word (n := n) _ _ => by
    obtain ⟨hNat, hW⟩ := hSt
    have hF := natFacts M hNat.1 φ
    obtain ⟨ciT, hfT, hlT, _⟩ := hW.ty
    obtain ⟨ciO, mbO, hfO, hlO, htyO⟩ := hW.ofNat
    refine ⟨app (M.cval (κ (sch.word w).ofNat) φ) (litSet M φ n),
      M.cval (κ (sch.word w).ind) φ,
      .app ((den_const0 hfO hlO).mpr rfl) ((lit_den M hF ρ n _).mpr rfl),
      (den_const0 hfT hlT).mpr rfl, ?_⟩
    obtain ⟨Tpi, hTpi, hm⟩ := mem_key M hfO φ (fun _ => empty)
    rw [htyO] at hTpi
    obtain ⟨B, hB, hmem⟩ := app_mem_den_pi hTpi ((hF.natD _ _).mpr rfl) hm (lit_mem M hF n)
    rwa [(den_const0 hfT hlT).mp hB] at hmem
  | .option t, _, _, hSt, .optionNone _ => by
    obtain ⟨hOpt, htSt⟩ := hSt
    obtain ⟨T, hTD, hTU⟩ := foTyExt_denotes M hcv φ htSt
    obtain ⟨ciI, uI, _, hfI, hlI, _⟩ := hOpt.ind
    obtain ⟨ciN, uN, _, hfN, hlN, htyN⟩ := hOpt.noneCtor
    refine ⟨app (M.cval (κ sch.opt.noneCtor) (fun _ => 0)) T,
      app (M.cval (κ sch.opt.ind) (fun _ => 0)) T,
      .app ((den_const_zero1 hcv hfN hlN).mpr rfl) (hTD ρ),
      .app ((den_const_zero1 hcv hfI hlI).mpr rfl) (hTD ρ), ?_⟩
    obtain ⟨Tpi, hTpi, hm⟩ := mem_key M hfN (fun _ => 0) (fun _ => empty)
    rw [htyN] at hTpi
    have hU : Denotes M.cval env (fun _ => 0) (fun _ => empty)
        (.sort (.succ (.param uN))) (univ 1) := by
      rw [den_sort]; simp [Level.eval]
    obtain ⟨B, hB, hmem⟩ := app_mem_den_pi hTpi hU hm hTU
    have hB' : Denotes M.cval env (fun _ => 0) (push T (fun _ => empty))
        (.app (.const (κ sch.opt.ind) [.param uN]) (.bvar 0))
        (app (M.cval (κ sch.opt.ind) (fun _ => 0)) T) :=
      .app (den_const_param1_zero hcv hfI hlI) .bvar
    rwa [Denotes_functional hB hB'] at hmem
  | .option t, _, _, hSt, .optionSome _ hv => by
    obtain ⟨hOpt, htSt⟩ := hSt
    obtain ⟨X, T, hXD, hTD, hXmem⟩ := foValExt_denotes M hcv φ ρ htSt hv
    obtain ⟨T0, hT0D, hT0U⟩ := foTyExt_denotes M hcv φ htSt
    have hTeq : T = T0 := Denotes_functional hTD (hT0D ρ)
    subst hTeq
    obtain ⟨ciI, uI, _, hfI, hlI, _⟩ := hOpt.ind
    obtain ⟨ciS, uS, _, _, hfS, hlS, htyS⟩ := hOpt.someCtor
    refine ⟨app (app (M.cval (κ sch.opt.someCtor) (fun _ => 0)) T) X,
      app (M.cval (κ sch.opt.ind) (fun _ => 0)) T,
      .app (.app ((den_const_zero1 hcv hfS hlS).mpr rfl) hTD) hXD,
      .app ((den_const_zero1 hcv hfI hlI).mpr rfl) hTD, ?_⟩
    obtain ⟨Tpi, hTpi, hm⟩ := mem_key M hfS (fun _ => 0) (fun _ => empty)
    rw [htyS] at hTpi
    have hU : Denotes M.cval env (fun _ => 0) (fun _ => empty)
        (.sort (.succ (.param uS))) (univ 1) := by
      rw [den_sort]; simp [Level.eval]
    obtain ⟨B1, hB1, hm1⟩ := app_mem_den_pi hTpi hU hm hT0U
    obtain ⟨B2, hB2, hm2⟩ := app_mem_den_pi hB1 .bvar hm1 hXmem
    have hB2' : Denotes M.cval env (fun _ => 0) (push X (push T (fun _ => empty)))
        (.app (.const (κ sch.opt.ind) [.param uS]) (.bvar 1))
        (app (M.cval (κ sch.opt.ind) (fun _ => 0)) T) :=
      .app (den_const_param1_zero hcv hfI hlI) (den_bvar.mpr rfl)
    rwa [Denotes_functional hB2 hB2'] at hm2
  | .pair a b, _, _, hSt, .pair _ _ hva hvb => by
    obtain ⟨hPr, haSt, hbSt⟩ := hSt
    obtain ⟨Xa, Ta, hXaD, hTaD, hXaMem⟩ := foValExt_denotes M hcv φ ρ haSt hva
    obtain ⟨Xb, Tb, hXbD, hTbD, hXbMem⟩ := foValExt_denotes M hcv φ ρ hbSt hvb
    obtain ⟨Ta0, hTa0D, hTa0U⟩ := foTyExt_denotes M hcv φ haSt
    obtain ⟨Tb0, hTb0D, hTb0U⟩ := foTyExt_denotes M hcv φ hbSt
    have hTaeq : Ta = Ta0 := Denotes_functional hTaD (hTa0D ρ)
    have hTbeq : Tb = Tb0 := Denotes_functional hTbD (hTb0D ρ)
    subst hTaeq; subst hTbeq
    obtain ⟨ciI, uI, vI, _, _, hfI, hlI, _⟩ := hPr.ind
    obtain ⟨ciM, uM, vM, _, _, _, _, hfM, hlM, htyM⟩ := hPr.mkCtor
    refine ⟨app (app (app (app (M.cval (κ sch.pair.mkCtor) (fun _ => 0)) Ta) Tb) Xa) Xb,
      app (app (M.cval (κ sch.pair.ind) (fun _ => 0)) Ta) Tb,
      .app (.app (.app (.app ((den_const_zero2 hcv hfM hlM).mpr rfl) hTaD) hTbD) hXaD) hXbD,
      .app (.app ((den_const_zero2 hcv hfI hlI).mpr rfl) hTaD) hTbD, ?_⟩
    obtain ⟨Tpi, hTpi, hm⟩ := mem_key M hfM (fun _ => 0) (fun _ => empty)
    rw [htyM] at hTpi
    have hU1 : Denotes M.cval env (fun _ => 0) (fun _ => empty)
        (.sort (.succ (.param uM))) (univ 1) := by
      rw [den_sort]; simp [Level.eval]
    obtain ⟨B1, hB1, hm1⟩ := app_mem_den_pi hTpi hU1 hm hTa0U
    have hU2 : Denotes M.cval env (fun _ => 0) (push Ta (fun _ => empty))
        (.sort (.succ (.param vM))) (univ 1) := by
      rw [den_sort]; simp [Level.eval]
    obtain ⟨B2, hB2, hm2⟩ := app_mem_den_pi hB1 hU2 hm1 hTb0U
    obtain ⟨B3, hB3, hm3⟩ := app_mem_den_pi hB2 (den_bvar.mpr rfl) hm2 hXaMem
    obtain ⟨B4, hB4, hm4⟩ := app_mem_den_pi hB3 (den_bvar.mpr rfl) hm3 hXbMem
    have hB4' : Denotes M.cval env (fun _ => 0)
        (push Xb (push Xa (push Tb (push Ta (fun _ => empty)))))
        (.app (.app (.const (κ sch.pair.ind) [.param uM, .param vM]) (.bvar 3)) (.bvar 2))
        (app (app (M.cval (κ sch.pair.ind) (fun _ => 0)) Ta) Tb) :=
      .app (.app (den_const_param2_zero hcv hfI hlI) (den_bvar.mpr rfl)) (den_bvar.mpr rfl)
    rwa [Denotes_functional hB4 hB4'] at hm4
  | .list t, _, _, hSt, .listNil _ => by
    obtain ⟨hL, htSt⟩ := hSt
    obtain ⟨T, hTD, hTU⟩ := foTyExt_denotes M hcv φ htSt
    obtain ⟨ciI, uI, _, hfI, hlI, _⟩ := hL.ind
    obtain ⟨ciN, uN, _, hfN, hlN, htyN⟩ := hL.nilCtor
    refine ⟨app (M.cval (κ sch.list.nilCtor) (fun _ => 0)) T,
      app (M.cval (κ sch.list.ind) (fun _ => 0)) T,
      .app ((den_const_zero1 hcv hfN hlN).mpr rfl) (hTD ρ),
      .app ((den_const_zero1 hcv hfI hlI).mpr rfl) (hTD ρ), ?_⟩
    obtain ⟨Tpi, hTpi, hm⟩ := mem_key M hfN (fun _ => 0) (fun _ => empty)
    rw [htyN] at hTpi
    have hU : Denotes M.cval env (fun _ => 0) (fun _ => empty)
        (.sort (.succ (.param uN))) (univ 1) := by
      rw [den_sort]; simp [Level.eval]
    obtain ⟨B, hB, hmem⟩ := app_mem_den_pi hTpi hU hm hTU
    have hB' : Denotes M.cval env (fun _ => 0) (push T (fun _ => empty))
        (.app (.const (κ sch.list.ind) [.param uN]) (.bvar 0))
        (app (M.cval (κ sch.list.ind) (fun _ => 0)) T) :=
      .app (den_const_param1_zero hcv hfI hlI) .bvar
    rwa [Denotes_functional hB hB'] at hmem
  | .list t, _, _, hSt, .listCons _ hvh hvt => by
    obtain ⟨hL, htSt⟩ := hSt
    have hListSt : ExtTypeStored p env sch κ S (.list t) := ⟨hL, htSt⟩
    obtain ⟨Xh, T, hXhD, hTD, hXhMem⟩ := foValExt_denotes M hcv φ ρ htSt hvh
    obtain ⟨Xt, TL, hXtD, hTLD, hXtMem⟩ := foValExt_denotes M hcv φ ρ hListSt hvt
    obtain ⟨T0, hT0D, hT0U⟩ := foTyExt_denotes M hcv φ htSt
    have hTeq : T = T0 := Denotes_functional hTD (hT0D ρ)
    subst hTeq
    obtain ⟨ciI, uI, _, hfI, hlI, _⟩ := hL.ind
    have hTLD' : Denotes M.cval env φ ρ (.app (.const (κ sch.list.ind) [.zero]) (t.kexpr sch κ))
        (app (M.cval (κ sch.list.ind) (fun _ => 0)) T) :=
      .app ((den_const_zero1 hcv hfI hlI).mpr rfl) hTD
    have hTLeq : TL = app (M.cval (κ sch.list.ind) (fun _ => 0)) T :=
      Denotes_functional hTLD hTLD'
    subst hTLeq
    obtain ⟨ciC, uC, _, _, _, hfC, hlC, htyC⟩ := hL.consCtor
    refine ⟨app (app (app (M.cval (κ sch.list.consCtor) (fun _ => 0)) T) Xh) Xt,
      app (M.cval (κ sch.list.ind) (fun _ => 0)) T,
      .app (.app (.app ((den_const_zero1 hcv hfC hlC).mpr rfl) hTD) hXhD) hXtD,
      hTLD', ?_⟩
    obtain ⟨Tpi, hTpi, hm⟩ := mem_key M hfC (fun _ => 0) (fun _ => empty)
    rw [htyC] at hTpi
    have hU : Denotes M.cval env (fun _ => 0) (fun _ => empty)
        (.sort (.succ (.param uC))) (univ 1) := by
      rw [den_sort]; simp [Level.eval]
    obtain ⟨B1, hB1, hm1⟩ := app_mem_den_pi hTpi hU hm hT0U
    obtain ⟨B2, hB2, hm2⟩ := app_mem_den_pi hB1 .bvar hm1 hXhMem
    have hListT : ∀ (i : Nat) (ρ' : BVarIdx → V), ρ' i = T →
        Denotes M.cval env (fun _ => 0) ρ'
          (.app (.const (κ sch.list.ind) [.param uC]) (.bvar i))
          (app (M.cval (κ sch.list.ind) (fun _ => 0)) T) := fun i ρ' hi =>
      .app (den_const_param1_zero hcv hfI hlI) (den_bvar.mpr hi.symm)
    obtain ⟨B3, hB3, hm3⟩ := app_mem_den_pi hB2 (hListT 1 _ rfl) hm2 hXtMem
    rwa [Denotes_functional hB3 (hListT 2 _ rfl)] at hm3
  | .byteArray, _, _, hSt, .byteArray _ hList => by
    obtain ⟨hNat, hBA⟩ := hSt
    have hListSt : ExtTypeStored p env sch κ S (.list (.word .w8)) := ⟨hBA.list, ⟨hNat, hBA.u8⟩⟩
    obtain ⟨XL, TL, hXLD, hTLD, hXLMem⟩ := foValExt_denotes M hcv φ ρ hListSt hList
    obtain ⟨ciU8, hfU8, hlU8, htyU8⟩ := hBA.u8.ty
    obtain ⟨ciLI, uLI, _, hfLI, hlLI, _⟩ := hBA.list.ind
    obtain ⟨ciAI, uAI, _, hfAI, hlAI, _⟩ := hBA.arrayInd
    obtain ⟨ciAM, uAM, _, _, hfAM, hlAM, htyAM⟩ := hBA.arrayMk
    obtain ⟨ciBI, hfBI, hlBI, _⟩ := hBA.baInd
    obtain ⟨ciBM, _, hfBM, hlBM, htyBM⟩ := hBA.baMk
    have ⟨hU8D, hU8U⟩ := const0_mem_univ1 M hfU8 hlU8 htyU8 φ ρ
    have hTLD' : Denotes M.cval env φ ρ
        (.app (.const (κ sch.list.ind) [.zero]) (.const (κ (sch.word .w8).ind) []))
        (app (M.cval (κ sch.list.ind) (fun _ => 0)) (M.cval (κ (sch.word .w8).ind) φ)) :=
      .app ((den_const_zero1 hcv hfLI hlLI).mpr rfl) hU8D
    have hTLeq : TL = app (M.cval (κ sch.list.ind) (fun _ => 0)) (M.cval (κ (sch.word .w8).ind) φ) :=
      Denotes_functional hTLD hTLD'
    subst hTLeq
    -- Step 1: `Array.mk.{0} UInt8 eList ∈ˢ Array.{0} UInt8`
    let XArr := app (app (M.cval (κ sch.byteArray.arrayMkCtor) (fun _ => 0))
      (M.cval (κ (sch.word .w8).ind) φ)) XL
    have hXArrMem : XArr ∈ˢ
        app (M.cval (κ sch.byteArray.arrayInd) (fun _ => 0)) (M.cval (κ (sch.word .w8).ind) φ) := by
      obtain ⟨Tpi, hTpi, hm⟩ := mem_key M hfAM (fun _ => 0) (fun _ => empty)
      rw [htyAM] at hTpi
      have hU : Denotes M.cval env (fun _ => 0) (fun _ => empty)
          (.sort (.succ (.param uAM))) (univ 1) := by
        rw [den_sort]; simp [Level.eval]
      obtain ⟨B1, hB1, hm1⟩ := app_mem_den_pi hTpi hU hm hU8U
      have hDomL : Denotes M.cval env (fun _ => 0)
          (push (M.cval (κ (sch.word .w8).ind) φ) (fun _ => empty))
          (.app (.const (κ sch.list.ind) [.param uAM]) (.bvar 0))
          (app (M.cval (κ sch.list.ind) (fun _ => 0)) (M.cval (κ (sch.word .w8).ind) φ)) :=
        .app (den_const_param1_zero hcv hfLI hlLI) .bvar
      obtain ⟨B2, hB2, hm2⟩ := app_mem_den_pi hB1 hDomL hm1 hXLMem
      have hCodA : Denotes M.cval env (fun _ => 0)
          (push XL (push (M.cval (κ (sch.word .w8).ind) φ) (fun _ => empty)))
          (.app (.const (κ sch.byteArray.arrayInd) [.param uAM]) (.bvar 1))
          (app (M.cval (κ sch.byteArray.arrayInd) (fun _ => 0)) (M.cval (κ (sch.word .w8).ind) φ)) :=
        .app (den_const_param1_zero hcv hfAI hlAI) (den_bvar.mpr rfl)
      rwa [Denotes_functional hB2 hCodA] at hm2
    -- Step 2: `ByteArray.mk XArr ∈ˢ ByteArray`
    refine ⟨app (M.cval (κ sch.byteArray.mkCtor) φ) XArr,
      M.cval (κ sch.byteArray.ind) φ,
      .app ((den_const0 hfBM hlBM).mpr rfl)
        (.app (.app ((den_const_zero1 hcv hfAM hlAM).mpr rfl) hU8D) hXLD),
      (den_const0 hfBI hlBI).mpr rfl, ?_⟩
    obtain ⟨Tpi, hTpi, hm⟩ := mem_key M hfBM φ (fun _ => empty)
    rw [htyBM] at hTpi
    have hDomA : Denotes M.cval env φ (fun _ => empty)
        (.app (.const (κ sch.byteArray.arrayInd) [.zero]) (.const (κ (sch.word .w8).ind) []))
        (app (M.cval (κ sch.byteArray.arrayInd) (fun _ => 0)) (M.cval (κ (sch.word .w8).ind) φ)) :=
      .app ((den_const_zero1 hcv hfAI hlAI).mpr rfl) ((den_const0 hfU8 hlU8).mpr rfl)
    obtain ⟨B, hB, hmem⟩ := app_mem_den_pi hTpi hDomA hm hXArrMem
    rwa [(den_const0 hfBI hlBI).mp hB] at hmem

/-- List-lifted argument denotation and membership soundness. -/
theorem foArgsExt_denotes (M : Model V env) (hcv : CvalParams M)
    {p : Program} {sch : ExtSchema} {κ : CId → KKey} {S : CId → Prop}
    (φ : LevelParam → Nat) (ρ : BVarIdx → V) :
    ∀ {ts : List FoTyExt} {vs : List Value} {es : List KExpr},
      (∀ t ∈ ts, ExtTypeStored p env sch κ S t) →
      FoArgsExt p sch κ ts vs es →
      ∃ Xs Ts : List V,
        Xs.length = ts.length ∧ Ts.length = ts.length ∧
        (∀ i, i < ts.length →
          ∃ (e : KExpr) (t : FoTyExt) (X T : V),
            es[i]? = some e ∧ ts[i]? = some t ∧ Xs[i]? = some X ∧ Ts[i]? = some T ∧
            Denotes M.cval env φ ρ e X ∧
            Denotes M.cval env φ ρ (t.kexpr sch κ) T ∧ X ∈ˢ T)
  | [], [], [], _, .nil => ⟨[], [], rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | t :: ts, v :: vs, e :: es, hSt, .cons hv hrest => by
    obtain ⟨X, T, hXD, hTD, hXmem⟩ := foValExt_denotes M hcv φ ρ (hSt t (by simp)) hv
    obtain ⟨Xs, Ts, hXlen, hTlen, hRest⟩ :=
      foArgsExt_denotes M hcv φ ρ (fun t' ht' => hSt t' (by simp [ht'])) hrest
    refine ⟨X :: Xs, T :: Ts, by simp [hXlen], by simp [hTlen], fun i hi => ?_⟩
    cases i with
    | zero => exact ⟨e, t, X, T, rfl, rfl, rfl, rfl, hXD, hTD, hXmem⟩
    | succ i => exact hRest i (Nat.lt_of_succ_lt_succ hi)

/-- **Word tower grounding bridge (`foValExt_word_tow`)**: under `BridgeStored`, a `.word w`
`FoValExt` with `n < w.size` denotes the canonical `WordBridge.towV` tower of `n` in every model. -/
theorem foValExt_word_tow (M : Model V env) (hacc : NatAccel M) (hE : EqBasis env)
    {p : Program} {sch : ExtSchema} {κ : CId → KKey} {S : CId → Prop}
    {w : WordWidth} {n : Nat} {v : Value}
    {tk : TowKeys} {kThm kR kS : KKey}
    (hSt : ExtTypeStored p env sch κ S (.word w))
    (hB : BridgeStored env tk w.bits w.size kThm kR kS)
    (hofNat : tk.ofNat = κ (sch.word w).ofNat)
    (hn : n < w.size) (_hmk : p.mkWord? w n = some v)
    (φ : LevelParam → Nat) (ρ : BVarIdx → V) :
    Denotes M.cval env φ ρ
      (.app (.const (κ (sch.word w).ofNat) []) (litE n))
      (towV M tk w.bits w.size φ n) := by
  obtain ⟨hNat, hW⟩ := hSt
  have hF := natFacts M hNat.1 φ
  obtain ⟨ciO, _, hfO, hlO, _⟩ := hW.ofNat
  have hden : Denotes M.cval env φ ρ
      (.app (.const (κ (sch.word w).ofNat) []) (litE n))
      (app (M.cval (κ (sch.word w).ofNat) φ) (litSet M φ n)) :=
    .app ((den_const0 hfO hlO).mpr rfl) ((lit_den M hF ρ n _).mpr rfl)
  have htow := ofNat_tow M hacc hNat.1 hE hB φ n
  rw [Nat.mod_eq_of_lt hn, hofNat] at htow
  rwa [htow] at hden

/-! ## Canonical `ByteArray` ↔ `List UInt8` / `Array UInt8` Representation -/

/-- Canonical model element for `List UInt8` (`byteListSet`). -/
noncomputable def byteListSet (M : Model V env) (sch : ExtSchema) (κ : CId → KKey)
    (φ : LevelParam → Nat) : List UInt8 → V
  | [] => app (M.cval (κ sch.list.nilCtor) (fun _ => 0)) (M.cval (κ (sch.word .w8).ind) φ)
  | b :: bs =>
    app (app (app (M.cval (κ sch.list.consCtor) (fun _ => 0)) (M.cval (κ (sch.word .w8).ind) φ))
      (app (M.cval (κ (sch.word .w8).ofNat) φ) (litSet M φ b.toNat)))
      (byteListSet M sch κ φ bs)

/-- Canonical model element for `ByteArray` (`ByteArray.mk (Array.mk (byteListSet bs))`). -/
noncomputable def byteArraySet (M : Model V env) (sch : ExtSchema) (κ : CId → KKey)
    (φ : LevelParam → Nat) (bs : List UInt8) : V :=
  app (M.cval (κ sch.byteArray.mkCtor) φ)
    (app (app (M.cval (κ sch.byteArray.arrayMkCtor) (fun _ => 0))
      (M.cval (κ (sch.word .w8).ind) φ))
      (byteListSet M sch κ φ bs))

/-- Building a canonical `FoValExt` at `.list (.word .w8)` from any `bs : List UInt8`. -/
theorem foValExt_byteList_of_bytes {p : Program} {sch : ExtSchema} {κ : CId → KKey}
    (pα : Slot) :
    ∀ {bs : List UInt8} {v : Value},
      byteListVal? p sch pα bs = some v →
      FoValExt p sch κ (.list (.word .w8)) v (byteListE sch κ bs)
  | [], v, h => by
    simp only [byteListVal?, Option.some.injEq] at h
    subst h
    exact .listNil pα
  | b :: bs, v, h => by
    simp only [byteListVal?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨vb, hvb, vt, hvt, rfl⟩ := h
    have hlt : b.toNat < Width.w8.size := b.toBitVec.isLt
    exact .listCons pα (.word hlt hvb) (foValExt_byteList_of_bytes pα hvt)

/-- Building a canonical `FoValExt` at `.byteArray` from any `bs : List UInt8` (or `ByteArray`). -/
theorem foValExt_byteArray_of_bytes {p : Program} {sch : ExtSchema} {κ : CId → KKey}
    (pArr pList : Slot) {bs : List UInt8} {v : Value}
    (h : byteArrayVal? p sch pArr pList bs = some v) :
    FoValExt p sch κ .byteArray v (byteArrayE sch κ bs) := by
  simp only [byteArrayVal?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨vl, hvl, rfl⟩ := h
  exact .byteArray pArr (foValExt_byteList_of_bytes pList hvl)

/-- Exact denotation of `byteListE` in every model. -/
theorem byteListE_den (M : Model V env) (hcv : CvalParams M)
    {sch : ExtSchema} {κ : CId → KKey}
    (hNat : NatTypeStored env)
    (hBA : ByteArrayTypeStored env κ sch.list (sch.word .w8) sch.byteArray)
    (φ : LevelParam → Nat) (ρ : BVarIdx → V) :
    ∀ (bs : List UInt8) (X : V),
      Denotes M.cval env φ ρ (byteListE sch κ bs) X ↔ X = byteListSet M sch κ φ bs
  | [], X => by
    obtain ⟨ciN, _, _, hfN, hlN, _⟩ := hBA.list.nilCtor
    obtain ⟨ciU, hfU, hlU, _⟩ := hBA.u8.ty
    simp only [byteListE, byteListSet, den_app]
    constructor
    · rintro ⟨F, A, hF, hA, rfl⟩
      rw [(den_const_zero1 hcv hfN hlN).mp hF, (den_const0 hfU hlU).mp hA]
    · rintro rfl
      exact ⟨_, _, (den_const_zero1 hcv hfN hlN).mpr rfl, (den_const0 hfU hlU).mpr rfl, rfl⟩
  | b :: bs, X => by
    obtain ⟨ciC, _, _, _, _, hfC, hlC, _⟩ := hBA.list.consCtor
    obtain ⟨ciU, hfU, hlU, _⟩ := hBA.u8.ty
    obtain ⟨ciO, _, hfO, hlO, _⟩ := hBA.u8.ofNat
    have hF := natFacts M hNat.1 φ
    simp only [byteListE, byteListSet]
    constructor
    · intro h
      obtain ⟨F3, A3, hF3, hA3, rfl⟩ := den_app.mp h
      obtain ⟨F2, A2, hF2, hA2, rfl⟩ := den_app.mp hF3
      obtain ⟨F1, A1, hF1, hA1, rfl⟩ := den_app.mp hF2
      obtain ⟨FO, AO, hFO, hAO, rfl⟩ := den_app.mp hA2
      rw [(den_const_zero1 hcv hfC hlC).mp hF1, (den_const0 hfU hlU).mp hA1,
        (den_const0 hfO hlO).mp hFO, (lit_den M hF ρ b.toNat AO).mp hAO,
        (byteListE_den M hcv hNat hBA φ ρ bs A3).mp hA3]
    · rintro rfl
      exact .app (.app (.app ((den_const_zero1 hcv hfC hlC).mpr rfl)
        ((den_const0 hfU hlU).mpr rfl))
        (.app ((den_const0 hfO hlO).mpr rfl) ((lit_den M hF ρ b.toNat _).mpr rfl)))
        ((byteListE_den M hcv hNat hBA φ ρ bs _).mpr rfl)

/-- Extract the unique `List UInt8` from any `FoValExt` at `.list (.word .w8)`. -/
private theorem foValExt_byteList_extract {p : Program} {sch : ExtSchema} {κ : CId → KKey} :
    ∀ {v : Value} {e : KExpr},
      FoValExt p sch κ (.list (.word .w8)) v e →
      ∃ bs : List UInt8, e = byteListE sch κ bs := by
  intro v e h
  generalize ht : FoTyExt.list (.word .w8) = t at h
  induction h with
  | listNil _ => cases ht; exact ⟨[], rfl⟩
  | listCons _ hvh _ _ iht =>
    cases ht
    cases hvh with
    | @word _ n _ hlt _ =>
      obtain ⟨bs, rfl⟩ := iht rfl
      let b : UInt8 := UInt8.ofNat n
      have hb : b.toNat = n := Nat.mod_eq_of_lt hlt
      exact ⟨b :: bs, by simp [byteListE, FoTyExt.kexpr, hb]⟩
  | _ => cases ht

/-- **Canonical `ByteArray` ↔ `List UInt8` / `Array UInt8` Grounding Theorem
(`foValExt_byteArray_canonical`)**: every `FoValExt` at `.byteArray` corresponds to a concrete
`ByteArray` (`ba.data.toList : List UInt8`) such that `e = byteArrayE sch κ ba.data.toList`,
and in every `Ix.Kernel.Model V env`, `e` denotes `byteArraySet M sch κ φ ba.data.toList ∈ˢ ByteArray`. -/
theorem foValExt_byteArray_canonical (M : Model V env) (hcv : CvalParams M)
    {p : Program} {sch : ExtSchema} {κ : CId → KKey} {S : CId → Prop}
    {v : Value} {e : KExpr}
    (hSt : ExtTypeStored p env sch κ S .byteArray)
    (hv : FoValExt p sch κ .byteArray v e)
    (φ : LevelParam → Nat) (ρ : BVarIdx → V) :
    ∃ ba : ByteArray,
      e = byteArrayE sch κ ba.data.toList ∧
      Denotes M.cval env φ ρ e (byteArraySet M sch κ φ ba.data.toList) ∧
      byteArraySet M sch κ φ ba.data.toList ∈ˢ M.cval (κ sch.byteArray.ind) φ := by
  cases hv with
  | byteArray pα hList =>
    obtain ⟨bs, heList⟩ := foValExt_byteList_extract hList
    let ba : ByteArray := ByteArray.mk ⟨bs⟩
    have hbs : ba.data.toList = bs := rfl
    obtain ⟨X, T, hXD, hTD, hXmem⟩ := foValExt_denotes M hcv φ ρ hSt (.byteArray pα hList)
    obtain ⟨hNat, hBA⟩ := hSt
    obtain ⟨ciU, hfU, hlU, _⟩ := hBA.u8.ty
    obtain ⟨ciAM, _, _, _, hfAM, hlAM, _⟩ := hBA.arrayMk
    obtain ⟨ciBI, hfBI, hlBI, _⟩ := hBA.baInd
    obtain ⟨ciBM, _, hfBM, hlBM, _⟩ := hBA.baMk
    have hDenSet : Denotes M.cval env φ ρ (byteArrayE sch κ bs) (byteArraySet M sch κ φ bs) :=
      .app ((den_const0 hfBM hlBM).mpr rfl)
        (.app (.app ((den_const_zero1 hcv hfAM hlAM).mpr rfl) ((den_const0 hfU hlU).mpr rfl))
          ((byteListE_den M hcv hNat hBA φ ρ bs _).mpr rfl))
    have hXeq : X = byteArraySet M sch κ φ bs := by
      rw [heList] at hXD
      exact Denotes_functional hXD hDenSet
    have hTeq : T = M.cval (κ sch.byteArray.ind) φ := (den_const0 hfBI hlBI).mp hTD
    refine ⟨ba, ?_, ?_, ?_⟩
    · rw [heList, hbs]; rfl
    · rw [heList]; exact hDenSet
    · rw [← hXeq, ← hTeq]; exact hXmem

end Semantics

/-! ## Decidable Boolean Checkers and Proved Soundness -/

section Checks

variable (p : Program) (env : KEnv) (sch : ExtSchema) (κ : CId → KKey) (Sl : List CId)

/-- Boolean check for `NatTypeStored env` (given `NatBasis` already checked or checked directly). -/
def natTypeStoredB : Bool :=
  (match env.find? natName with
   | some ci => ci.toConstantVal.levelParams == [] &&
       decide (ci.toConstantVal.type = .sort (.succ .zero))
   | none => false) &&
  (match env.find? natZeroName with
   | some (.ctorInfo cv 0 0) =>
     cv.name == natZeroName && cv.levelParams == [] && decide (cv.type = natK)
   | _ => false) &&
  (match env.find? natSuccName with
   | some (.ctorInfo cv 0 1) =>
     cv.name == natSuccName && cv.levelParams == [] && decide (cv.type = .forallE natK natK bmN)
   | _ => false)

/-- Boolean check for `EnumTypeStored p env κ (· ∈ Sl) D`. -/
def enumTypeStoredB (D : CId) : Bool :=
  enumStoredB p env κ Sl D &&
  match env.find? (κ D) with
  | some ci => ci.toConstantVal.levelParams == [] &&
      decide (ci.toConstantVal.type = .sort (.succ .zero))
  | none => false

/-- Boolean check for `WordTypeStored env κ ws`. -/
def wordTypeStoredB (ws : WordSchema) : Bool :=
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

/-- Boolean check for `OptionTypeStored env κ os`. -/
def optionTypeStoredB (os : OptionSchema) : Bool :=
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

/-- Boolean check for `PairTypeStored env κ ps`. -/
def pairTypeStoredB (ps : PairSchema) : Bool :=
  (match env.find? (κ ps.ind) with
   | some ci =>
     match ci.toConstantVal.levelParams, ci.toConstantVal.type with
     | [u, v], .forallE d1 (.forallE d2 b _) _ =>
       decide (d1 = .sort (.succ (.param u))) &&
       decide (d2 = .sort (.succ (.param v))) &&
       decide (b = .sort (.succ (.max (.param u) (.param v))))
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

/-- Boolean check for `ListTypeStored env κ ls`. -/
def listTypeStoredB (ls : ListSchema) : Bool :=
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

/-- Boolean check for `ByteArrayTypeStored env κ ls w8 bs`. -/
def byteArrayTypeStoredB (ls : ListSchema) (w8 : WordSchema) (bs : ByteArraySchema) : Bool :=
  wordTypeStoredB env κ w8 &&
  listTypeStoredB env κ ls &&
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

/-- Recursive Boolean check for `ExtTypeStored p env sch κ (· ∈ Sl) t`. -/
def extTypeStoredB : FoTyExt → Bool
  | .nat => natTypeStoredB env
  | .enum D => enumTypeStoredB p env κ Sl D
  | .word w => natTypeStoredB env && wordTypeStoredB env κ (sch.word w)
  | .option t => optionTypeStoredB env κ sch.opt && extTypeStoredB t
  | .pair a b => pairTypeStoredB env κ sch.pair && extTypeStoredB a && extTypeStoredB b
  | .list t => listTypeStoredB env κ sch.list && extTypeStoredB t
  | .byteArray => natTypeStoredB env &&
      byteArrayTypeStoredB env κ sch.list (sch.word .w8) sch.byteArray

/-- Boolean check for `RootFactsExt`. -/
def rootCheckExt (ann : IxCC.Src.Relevance.Ann) (root : CId)
    (args : List FoTyExt) (res : FoTyExt) : Bool :=
  decide (root ∈ Sl) &&
  (lvlsOf p root == 0 &&
    match constClass ann root with
    | some r => r.irrAt [] == false
    | none => false) &&
  (match env.find? (κ root) with
   | some ci => ci.toConstantVal.levelParams == [] &&
       decide (ci.toConstantVal.type =
         piTele (args.map fun t => (t.kexpr sch κ, { pw := PropWhen.never })) (res.kexpr sch κ))
   | none => false) &&
  args.all (extTypeStoredB p env sch κ Sl) &&
  extTypeStoredB p env sch κ Sl res

/-- Recursive Boolean check for `FoValExt p sch κ t v e`. -/
def foValExtB : FoTyExt → Value → KExpr → Bool
  | .nat, .lit n, e => decide (e = litE n)
  | .enum D, .con c [] [] [], e =>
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
    foValExtB t v e
  | .pair a b, .con c [0, 0] [_, _] [va, vb],
      .app (.app (.app (.app (.const k [.zero, .zero]) ta) tb) ea) eb =>
    decide (c = sch.pair.mkCtor) &&
    decide (k = κ sch.pair.mkCtor) &&
    decide (ta = a.kexpr sch κ) &&
    decide (tb = b.kexpr sch κ) &&
    foValExtB a va ea &&
    foValExtB b vb eb
  | .list t, .con c [0] [_] [], .app (.const k [.zero]) te =>
    decide (c = sch.list.nilCtor) &&
    decide (k = κ sch.list.nilCtor) &&
    decide (te = t.kexpr sch κ)
  | .list t, .con c [0] [_] [vh, vt],
      .app (.app (.app (.const k [.zero]) te) eh) et =>
    decide (c = sch.list.consCtor) &&
    decide (k = κ sch.list.consCtor) &&
    decide (te = t.kexpr sch κ) &&
    foValExtB t vh eh &&
    foValExtB (.list t) vt et
  | .byteArray,
      .con c1 [] [] [.con c2 [0] [_] [vList]],
      .app (.const k1 []) (.app (.app (.const k2 [.zero]) (.const kU8 [])) eList) =>
    decide (c1 = sch.byteArray.mkCtor) &&
    decide (c2 = sch.byteArray.arrayMkCtor) &&
    decide (k1 = κ sch.byteArray.mkCtor) &&
    decide (k2 = κ sch.byteArray.arrayMkCtor) &&
    decide (kU8 = κ (sch.word .w8).ind) &&
    foValExtB (.list (.word .w8)) vList eList
  | _, _, _ => false

/-- Boolean check for `FoArgsExt p sch κ ts xs es`. -/
def foArgsExtB : List FoTyExt → List Value → List KExpr → Bool
  | [], [], [] => true
  | t :: ts, x :: xs, e :: es => foValExtB p sch κ t x e && foArgsExtB ts xs es
  | _, _, _ => false

end Checks

/-! ## Soundness of the Boolean Checkers -/

section CheckSound

variable {p : Program} {env : KEnv} {sch : ExtSchema} {κ : CId → KKey} {Sl : List CId}

theorem natTypeStored_of_check (h : natTypeStoredB env = true) : NatTypeStored env := by
  unfold natTypeStoredB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hN, hZ⟩, hS⟩ := h
  have hNat : ∃ ci : ConstantInfo .anon, env.find? natName = some ci ∧
      ci.toConstantVal.levelParams = [] ∧ ci.toConstantVal.type = .sort (.succ .zero) := by
    split at hN
    · rename_i ci hf
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hN
      exact ⟨ci, hf, hN.1, hN.2⟩
    · cases hN
  have hZero : ∃ cv : ConstantVal .anon, env.find? natZeroName = some (.ctorInfo cv 0 0) ∧
      cv.name = natZeroName ∧ cv.type = natK ∧ cv.levelParams = [] := by
    split at hZ
    · rename_i cv hf
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hZ
      exact ⟨cv, hf, hZ.1.1, hZ.2, hZ.1.2⟩
    · cases hZ
  have hSucc : ∃ cv : ConstantVal .anon, env.find? natSuccName = some (.ctorInfo cv 0 1) ∧
      cv.name = natSuccName ∧ cv.type = .forallE natK natK bmN ∧ cv.levelParams = [] := by
    split at hS
    · rename_i cv hf
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hS
      exact ⟨cv, hf, hS.1.1, hS.2, hS.1.2⟩
    · cases hS
  obtain ⟨ci, hf, hl, hty⟩ := hNat
  exact ⟨⟨⟨ci, hf, hl⟩, hZero, hSucc⟩, ⟨ci, hf, hl, hty⟩⟩

theorem enumTypeStored_of_check {D : CId} (h : enumTypeStoredB p env κ Sl D = true) :
    EnumTypeStored p env κ (· ∈ Sl) D := by
  unfold enumTypeStoredB at h
  simp only [Bool.and_eq_true] at h
  refine ⟨enumStored_of_check h.1, ?_⟩
  have h2 := h.2
  split at h2
  · rename_i ci hf
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
    exact ⟨ci, hf, h2.1, h2.2⟩
  · cases h2

theorem wordTypeStored_of_check {ws : WordSchema} (h : wordTypeStoredB env κ ws = true) :
    WordTypeStored env κ ws := by
  unfold wordTypeStoredB at h
  simp only [Bool.and_eq_true] at h
  refine ⟨?_, ?_⟩
  · have h1 := h.1
    split at h1
    · rename_i ci hf
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
      exact ⟨ci, hf, h1.1, h1.2⟩
    · cases h1
  · have h2 := h.2
    split at h2
    · rename_i ci hf
      split at h2
      · rename_i d b mb hty
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
        obtain ⟨⟨hl, rfl⟩, rfl⟩ := h2
        exact ⟨ci, mb, hf, hl, hty⟩
      · cases h2
    · cases h2

theorem optionTypeStored_of_check {os : OptionSchema} (h : optionTypeStoredB env κ os = true) :
    OptionTypeStored env κ os := by
  unfold optionTypeStoredB at h
  simp only [Bool.and_eq_true] at h
  refine ⟨?_, ?_, ?_⟩
  · have h1 := h.1.1
    split at h1
    · rename_i ci hf
      split at h1
      · rename_i u d b mb hl hty
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        exact ⟨ci, u, mb, hf, hl, hty⟩
      · cases h1
    · cases h1
  · have h2 := h.1.2
    split at h2
    · rename_i ci hf
      split at h2
      · rename_i u d b mb hl hty
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
        obtain ⟨rfl, rfl⟩ := h2
        exact ⟨ci, u, mb, hf, hl, hty⟩
      · cases h2
    · cases h2
  · have h3 := h.2
    split at h3
    · rename_i ci hf
      split at h3
      · rename_i u d1 d2 b m2 m1 hl hty
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h3
        exact ⟨ci, u, m1, m2, hf, hl, hty⟩
      · cases h3
    · cases h3

theorem pairTypeStored_of_check {ps : PairSchema} (h : pairTypeStoredB env κ ps = true) :
    PairTypeStored env κ ps := by
  unfold pairTypeStoredB at h
  simp only [Bool.and_eq_true] at h
  refine ⟨?_, ?_⟩
  · have h1 := h.1
    split at h1
    · rename_i ci hf
      split at h1
      · rename_i u v d1 d2 b m2 m1 hl hty
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h1
        exact ⟨ci, u, v, m1, m2, hf, hl, hty⟩
      · cases h1
    · cases h1
  · have h2 := h.2
    split at h2
    · rename_i ci hf
      split at h2
      · rename_i u v d1 d2 d3 d4 b m4 m3 m2 m1 hl hty
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
        obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h2
        exact ⟨ci, u, v, m1, m2, m3, m4, hf, hl, hty⟩
      · cases h2
    · cases h2

theorem listTypeStored_of_check {ls : ListSchema} (h : listTypeStoredB env κ ls = true) :
    ListTypeStored env κ ls := by
  unfold listTypeStoredB at h
  simp only [Bool.and_eq_true] at h
  refine ⟨?_, ?_, ?_⟩
  · have h1 := h.1.1
    split at h1
    · rename_i ci hf
      split at h1
      · rename_i u d b mb hl hty
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        exact ⟨ci, u, mb, hf, hl, hty⟩
      · cases h1
    · cases h1
  · have h2 := h.1.2
    split at h2
    · rename_i ci hf
      split at h2
      · rename_i u d b mb hl hty
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
        obtain ⟨rfl, rfl⟩ := h2
        exact ⟨ci, u, mb, hf, hl, hty⟩
      · cases h2
    · cases h2
  · have h3 := h.2
    split at h3
    · rename_i ci hf
      split at h3
      · rename_i u d1 d2 d3 b m3 m2 m1 hl hty
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
        obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h3
        exact ⟨ci, u, m1, m2, m3, hf, hl, hty⟩
      · cases h3
    · cases h3

theorem byteArrayTypeStored_of_check {ls : ListSchema} {w8 : WordSchema} {bs : ByteArraySchema}
    (h : byteArrayTypeStoredB env κ ls w8 bs = true) :
    ByteArrayTypeStored env κ ls w8 bs := by
  unfold byteArrayTypeStoredB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hU, hL⟩, hAI⟩, hAM⟩, hBI⟩, hBM⟩ := h
  refine ⟨wordTypeStored_of_check hU, listTypeStored_of_check hL, ?_, ?_, ?_, ?_⟩
  · split at hAI
    · rename_i ci hf
      split at hAI
      · rename_i u d b mb hl hty
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hAI
        obtain ⟨rfl, rfl⟩ := hAI
        exact ⟨ci, u, mb, hf, hl, hty⟩
      · cases hAI
    · cases hAI
  · split at hAM
    · rename_i ci hf
      split at hAM
      · rename_i u d1 d2 b m2 m1 hl hty
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hAM
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hAM
        exact ⟨ci, u, m1, m2, hf, hl, hty⟩
      · cases hAM
    · cases hAM
  · split at hBI
    · rename_i ci hf
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hBI
      exact ⟨ci, hf, hBI.1, hBI.2⟩
    · cases hBI
  · split at hBM
    · rename_i ci hf
      split at hBM
      · rename_i d b mb hty
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hBM
        obtain ⟨⟨hl, rfl⟩, rfl⟩ := hBM
        exact ⟨ci, mb, hf, hl, hty⟩
      · cases hBM
    · cases hBM

theorem extTypeStored_of_check : ∀ {t : FoTyExt},
    extTypeStoredB p env sch κ Sl t = true → ExtTypeStored p env sch κ (· ∈ Sl) t
  | .nat, h => natTypeStored_of_check h
  | .enum _, h => enumTypeStored_of_check h
  | .word _, h => by
    simp only [extTypeStoredB, Bool.and_eq_true] at h
    exact ⟨natTypeStored_of_check h.1, wordTypeStored_of_check h.2⟩
  | .option t, h => by
    simp only [extTypeStoredB, Bool.and_eq_true] at h
    exact ⟨optionTypeStored_of_check h.1, extTypeStored_of_check h.2⟩
  | .pair a b, h => by
    simp only [extTypeStoredB, Bool.and_eq_true] at h
    exact ⟨pairTypeStored_of_check h.1.1, extTypeStored_of_check h.1.2, extTypeStored_of_check h.2⟩
  | .list t, h => by
    simp only [extTypeStoredB, Bool.and_eq_true] at h
    exact ⟨listTypeStored_of_check h.1, extTypeStored_of_check h.2⟩
  | .byteArray, h => by
    simp only [extTypeStoredB, Bool.and_eq_true] at h
    exact ⟨natTypeStored_of_check h.1, byteArrayTypeStored_of_check h.2⟩

theorem rootFactsExt_of_check {ann : IxCC.Src.Relevance.Ann} {root : CId}
    {args : List FoTyExt} {res : FoTyExt}
    (h : rootCheckExt p env sch κ Sl ann root args res = true) :
    RootFactsExt p env sch κ ann (· ∈ Sl) root args res := by
  unfold rootCheckExt at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hm, ho⟩, hs⟩, hargs⟩, hres⟩ := h
  refine ⟨hm, ?_, ?_, fun t ht => extTypeStored_of_check (hargs t ht), extTypeStored_of_check hres⟩
  · simp only [beq_iff_eq] at ho
    obtain ⟨hl, hr⟩ := ho
    split at hr
    · rename_i r hc
      exact ⟨by simp [hl], r, hc, by simpa using hr⟩
    · cases hr
  · split at hs
    · rename_i ci hf
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hs
      exact ⟨ci, hf, hs.1, hs.2⟩
    · cases hs

theorem foValExt_of_check {t : FoTyExt} {v : Value} {e : KExpr}
    (h : foValExtB p sch κ t v e = true) : FoValExt p sch κ t v e := by
  unfold foValExtB at h
  split at h
  · simp only [decide_eq_true_eq] at h
    subst h; exact .nat _
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, hcs⟩ := h
    unfold enumCtors at hcs
    split at hcs
    · rename_i cs hmatch
      split at hmatch
      · rename_i safe ty cs' hd
        simp only [Option.some.injEq] at hmatch
        subst hmatch
        obtain ⟨i, hi, hget⟩ := List.getElem_of_mem (of_decide_eq_true hcs)
        exact .enum hd (by rw [List.getElem?_eq_getElem hi, hget])
      · cases hmatch
    · cases hcs
  · rename_i w c bv b fin s n k n'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hlt⟩, hwc⟩, hbv⟩, hfin⟩, rfl⟩, rfl⟩ := h
    have hmk : p.mkWord? w n = some (.con c [] []
        [.con bv [] [.val (.lit w.bits)] [.con fin [] [.val (.lit w.size)] [.lit n, .irr none [] []]]]) := by
      simp [Program.mkWord?, hwc, hbv, hfin]
    exact .word hlt hmk
  · rename_i t' c pα k te
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact .optionNone pα
  · rename_i t' c pα v' k te e'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hv⟩ := h
    exact .optionSome pα (foValExt_of_check hv)
  · rename_i a b c pα pβ va vb k ta tb ea eb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hva⟩, hvb⟩ := h
    exact .pair pα pβ (foValExt_of_check hva) (foValExt_of_check hvb)
  · rename_i t' c pα k te
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact .listNil pα
  · rename_i t' c pα vh vt k te eh et
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hvh⟩, hvt⟩ := h
    exact .listCons pα (foValExt_of_check hvh) (foValExt_of_check hvt)
  · rename_i c1 c2 pα vList k1 k2 kU8 eList
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hL⟩ := h
    exact .byteArray pα (foValExt_of_check hL)
  · cases h
termination_by sizeOf v

theorem foArgsExt_of_check : ∀ {ts : List FoTyExt} {xs : List Value} {es : List KExpr},
    foArgsExtB p sch κ ts xs es = true → FoArgsExt p sch κ ts xs es
  | [], [], [], _ => .nil
  | _ :: _, _ :: _, _ :: _, h => by
    simp only [foArgsExtB, Bool.and_eq_true] at h
    exact .cons (foValExt_of_check h.1) (foArgsExt_of_check h.2)
  | [], [], _ :: _, h | [], _ :: _, _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by
    cases h

end CheckSound

/-! ## Axiom Pins (`IxCCGrounding.RootCheckExt`) -/

/-- info: 'IxCC.Grounding.foTyExt_kexpr_of_foTy' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Grounding.foTyExt_kexpr_of_foTy

/-- info: 'IxCC.Grounding.foValExt_of_foVal' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Grounding.foValExt_of_foVal

/-- info: 'IxCC.Grounding.foArgsExt_of_foArgs' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Grounding.foArgsExt_of_foArgs

/-- info: 'IxCC.Grounding.rootFactsExt_of_rootFacts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.rootFactsExt_of_rootFacts

/-- info: 'IxCC.Grounding.foTyExt_denotes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.foTyExt_denotes

/-- info: 'IxCC.Grounding.foValExt_denotes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.foValExt_denotes

/-- info: 'IxCC.Grounding.foArgsExt_denotes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.foArgsExt_denotes

/-- info: 'IxCC.Grounding.foValExt_word_tow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.foValExt_word_tow

/-- info: 'IxCC.Grounding.foValExt_byteArray_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.foValExt_byteArray_canonical

/-- info: 'IxCC.Grounding.extTypeStored_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.extTypeStored_of_check

/-- info: 'IxCC.Grounding.foValExt_of_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.foValExt_of_check

/-- info: 'IxCC.Grounding.rootFactsExt_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.rootFactsExt_of_check

end IxCC.Grounding

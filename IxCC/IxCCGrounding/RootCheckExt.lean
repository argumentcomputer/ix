import IxCCGrounding.RootCheck
import IxCCGrounding.WordBridge
import IxCCGrounding.StrLit
import IxCCGrounding.PcProp
import IxCCGrounding.ArrayFire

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
  | array (t : FoTyExt)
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
  | .array t => .app (.const (κ sch.byteArray.arrayInd) [.zero]) (t.kexpr sch κ)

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
  | enum {D c : CId} {i : Nat} {safe : Bool} {cs : List CId} {ty : Term} {ls : Levels} :
      p.decl? D = some (.induct safe 0 0 0 ty cs) → cs[i]? = some c →
      FoValExt p sch κ (.enum D) (.con c ls [] []) (.const (κ c) [])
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

/-- **Result-side first-order value relation**: `FoValExt` with the word case read through
`Program.asWord?` instead of the exact `Program.mkWord?` tower, so a returned word may carry any
level lists, parameter slots and proof field. Only the output direction uses it: the argument
direction (`foValExt_relV`) builds a related value from the canonical tower and keeps
`FoValExt`. -/
inductive FoValExtR (p : Program) (sch : ExtSchema) (κ : CId → KKey) :
    FoTyExt → Value → KExpr → Prop where
  | nat (n : Nat) : FoValExtR p sch κ .nat (.lit n) (litE n)
  | enum {D c : CId} {i : Nat} {safe : Bool} {cs : List CId} {ty : Term} {ls : Levels} :
      p.decl? D = some (.induct safe 0 0 0 ty cs) → cs[i]? = some c →
      FoValExtR p sch κ (.enum D) (.con c ls [] []) (.const (κ c) [])
  | word {w : WordWidth} {n : Nat} {v : Value} :
      n < w.size → p.asWord? w v = some n →
      FoValExtR p sch κ (.word w) v (.app (.const (κ (sch.word w).ofNat) []) (litE n))
  | optionNone {t : FoTyExt} (pα : Slot) :
      FoValExtR p sch κ (.option t)
        (.con sch.opt.noneCtor [0] [pα] [])
        (.app (.const (κ sch.opt.noneCtor) [.zero]) (t.kexpr sch κ))
  | optionSome {t : FoTyExt} (pα : Slot) {v : Value} {e : KExpr} :
      FoValExtR p sch κ t v e →
      FoValExtR p sch κ (.option t)
        (.con sch.opt.someCtor [0] [pα] [v])
        (.app (.app (.const (κ sch.opt.someCtor) [.zero]) (t.kexpr sch κ)) e)
  | pair {a b : FoTyExt} (pα pβ : Slot) {va vb : Value} {ea eb : KExpr} :
      FoValExtR p sch κ a va ea →
      FoValExtR p sch κ b vb eb →
      FoValExtR p sch κ (.pair a b)
        (.con sch.pair.mkCtor [0, 0] [pα, pβ] [va, vb])
        (.app (.app (.app (.app (.const (κ sch.pair.mkCtor) [.zero, .zero])
          (a.kexpr sch κ)) (b.kexpr sch κ)) ea) eb)
  | listNil {t : FoTyExt} (pα : Slot) :
      FoValExtR p sch κ (.list t)
        (.con sch.list.nilCtor [0] [pα] [])
        (.app (.const (κ sch.list.nilCtor) [.zero]) (t.kexpr sch κ))
  | listCons {t : FoTyExt} (pα : Slot) {vh vt : Value} {eh et : KExpr} :
      FoValExtR p sch κ t vh eh →
      FoValExtR p sch κ (.list t) vt et →
      FoValExtR p sch κ (.list t)
        (.con sch.list.consCtor [0] [pα] [vh, vt])
        (.app (.app (.app (.const (κ sch.list.consCtor) [.zero]) (t.kexpr sch κ)) eh) et)
  | byteArray (pα : Slot) {vList : Value} {eList : KExpr} :
      FoValExtR p sch κ (.list (.word .w8)) vList eList →
      FoValExtR p sch κ .byteArray
        (.con sch.byteArray.mkCtor [] [] [.con sch.byteArray.arrayMkCtor [0] [pα] [vList]])
        (.app (.const (κ sch.byteArray.mkCtor) [])
          (.app (.app (.const (κ sch.byteArray.arrayMkCtor) [.zero])
            (.const (κ (sch.word .w8).ind) [])) eList))
  | array {t : FoTyExt} (pα : Slot) {vList : Value} {eList : KExpr} :
      FoValExtR p sch κ (.list t) vList eList →
      FoValExtR p sch κ (.array t)
        (.con sch.byteArray.arrayMkCtor [0] [pα] [vList])
        (.app (.app (.const (κ sch.byteArray.arrayMkCtor) [.zero]) (t.kexpr sch κ)) eList)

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
  ind : ∃ (ci : ConstantInfo .anon) (u v : LevelParam) (m1 m2 : BinderMeta) (s : Level),
    env.find? (κ ps.ind) = some ci ∧
    ci.toConstantVal.levelParams = [u, v] ∧
    ci.toConstantVal.type =
      .forallE (.sort (.succ (.param u)))
        (.forallE (.sort (.succ (.param v))) (.sort s) m2) m1 ∧
    Level.eval (fun _ => 0) s = 1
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

/-- `Array.{u}` and `Array.mk.{u}` stored in `env` (the `Array` half of `ByteArrayTypeStored`). -/
structure ArrayTypeStored (env : KEnv) (κ : CId → KKey) (ls : ListSchema)
    (bs : ByteArraySchema) : Prop where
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
  | .array t => ArrayTypeStored env κ sch.list sch.byteArray ∧ ExtTypeStored p env sch κ S t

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
    obtain ⟨ci, u, v, m1, m2, s, hf, hl, hty, hs⟩ := hPr.ind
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
      have hB2e : B2 = univ 1 := by simpa [hs] using den_sort.mp hB2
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
  | .array t, h => by
    obtain ⟨hA, ht⟩ := h
    obtain ⟨T, hTD, hTU⟩ := foTyExt_denotes M hcv φ ht
    obtain ⟨ci, u, mb, hf, hl, hty⟩ := hA.arrayInd
    refine ⟨app (M.cval (κ sch.byteArray.arrayInd) (fun _ => 0)) T, ?_, ?_⟩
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
    obtain ⟨ciI, uI, vI, _, _, _, hfI, hlI, _, _⟩ := hPr.ind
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
  | .array _, _, _, _, h => nomatch h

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

/-- The kernel word literal `ofNat n` below the width's size denotes the canonical
`WordBridge.towV` tower of `n` in every model. -/
theorem word_tow_den (M : Model V env) (hacc : NatAccel M) (hE : EqBasis env)
    {p : Program} {sch : ExtSchema} {κ : CId → KKey} {S : CId → Prop}
    {w : WordWidth} {n : Nat}
    {tk : TowKeys} {kThm kR kS : KKey}
    (hSt : ExtTypeStored p env sch κ S (.word w))
    (hB : BridgeStored env tk w.bits w.size kThm kR kS)
    (hofNat : tk.ofNat = κ (sch.word w).ofNat)
    (hn : n < w.size)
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
      (towV M tk w.bits w.size φ n) :=
  word_tow_den M hacc hE hSt hB hofNat hn φ ρ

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
     | [u, v], .forallE d1 (.forallE d2 (.sort s) _) _ =>
       decide (d1 = .sort (.succ (.param u))) &&
       decide (d2 = .sort (.succ (.param v))) &&
       decide (Level.eval (fun _ => 0) s = 1)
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

/-- Boolean check for `ArrayTypeStored env κ ls bs`. -/
def arrayTypeStoredB (ls : ListSchema) (bs : ByteArraySchema) : Bool :=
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
  | .array t => arrayTypeStoredB env κ sch.list sch.byteArray && extTypeStoredB t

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
      · rename_i u v d1 d2 s m2 m1 hl hty
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
        obtain ⟨⟨rfl, rfl⟩, hs⟩ := h1
        exact ⟨ci, u, v, m1, m2, s, hf, hl, hty, hs⟩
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

theorem arrayTypeStored_of_check {ls : ListSchema} {bs : ByteArraySchema}
    (h : arrayTypeStoredB env κ ls bs = true) :
    ArrayTypeStored env κ ls bs := by
  unfold arrayTypeStoredB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hL, hAI⟩, hAM⟩ := h
  refine ⟨listTypeStored_of_check hL, ?_, ?_⟩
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
  | .array t, h => by
    simp only [extTypeStoredB, Bool.and_eq_true] at h
    exact ⟨arrayTypeStored_of_check h.1, extTypeStored_of_check h.2⟩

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

/-! ## Root Soundness for Extended First-Order ABI (`rootSoundExt_of_check`, S1-07)

Connects `Fundamental.allPK` / `PcProp`'s `groundCheckWPP` check with `rootFactsExt_of_check`,
`foArgsExt_of_check`, `foValExt_of_check`, and `foValExt_denotes` across all 7 `FoTyExt` shapes
(`nat`, `enum`, `word`, `option`, `pair`, `list`, `byteArray`), **without `CtorCanon`**:

- `.nat` and `.enum`: zero extra canonicalization hypotheses (`ExtArgCtorOk`, `ExtArgsSlotsOk`,
  and `ExtResCanon` all collapse to `True`).
- `.word w`: canonicalized via `WordCanon.relV_mkWord` / `WordCanon.tower_canon` + `foValExt_word_tow`.
- `.pair a b`: canonicalized via `M.proj_law` (structure η + field extraction) and `M.proj_type`.
- `.option t`: canonicalized via `paramsBlindIotaG` on `Option.rec` + stored `option_id_eq`.
- `.list t`: canonicalized via `ArrayFire.list_canon`.
- `.byteArray`: canonicalized via `RelV.con` on `ByteArray.mk` + `ArrayFire.array_canon` +
  `WordCanon.tower_canon`. -/

section RootSoundExt

variable {V : Type w} [Ix.Kernel.SetTheory V] {env : KEnv}

/-! ### Auxiliary structural helpers -/

theorem foArgsExt_length {p : Program} {sch : ExtSchema} {κ : CId → KKey} :
    ∀ {ts : List FoTyExt} {xs : List Value} {es : List KExpr},
      FoArgsExt p sch κ ts xs es → xs.length = ts.length ∧ es.length = ts.length
  | _, _, _, .nil => ⟨rfl, rfl⟩
  | _, _, _, .cons _ hrest => by
    obtain ⟨h1, h2⟩ := foArgsExt_length hrest
    exact ⟨congrArg (· + 1) h1, congrArg (· + 1) h2⟩

theorem asWord?_of_mkWord? {p : Program} {w : WordWidth} {n : Nat} {v : Value}
    (hn : n < w.size) (hmk : p.mkWord? w n = some v) : p.asWord? w v = some n := by
  unfold Program.mkWord? at hmk
  cases hwc : p.wordCtor? w with
  | none => simp [hwc] at hmk
  | some c =>
    cases hbv : p.known.bitVecOfFin with
    | none => simp [hwc, hbv] at hmk
    | some bv =>
      cases hfin : p.known.finMk with
      | none => simp [hwc, hbv, hfin] at hmk
      | some fin =>
        simp only [hwc, hbv, hfin, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Option.some.injEq] at hmk
        subst hmk
        simp [Program.asWord?, hwc, hbv, hfin, hn]

theorem asWord?_lt {p : Program} {w : WordWidth} {v : Value} {n : Nat}
    (h : p.asWord? w v = some n) : n < w.size := by
  unfold Program.asWord? at h
  split at h
  · split at h
    · rename_i hc
      simp only [Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact hc.2
    · cases h
  · cases h

/-- Every argument-side reading is a result-side reading. -/
theorem FoValExt.toR {p : Program} {sch : ExtSchema} {κ : CId → KKey} :
    ∀ {t : FoTyExt} {v : Value} {e : KExpr}, FoValExt p sch κ t v e → FoValExtR p sch κ t v e
  | _, _, _, .nat n => .nat n
  | _, _, _, .enum hd hc => .enum hd hc
  | _, _, _, .word hn hmk => .word hn (asWord?_of_mkWord? hn hmk)
  | _, _, _, .optionNone pα => .optionNone pα
  | _, _, _, .optionSome pα h => .optionSome pα h.toR
  | _, _, _, .pair pα pβ ha hb => .pair pα pβ ha.toR hb.toR
  | _, _, _, .listNil pα => .listNil pα
  | _, _, _, .listCons pα hh ht => .listCons pα hh.toR ht.toR
  | _, _, _, .byteArray pα h => .byteArray pα h.toR

/-! ### Stored canonicalization facts for extended shapes (ZERO `CtorCanon`) -/

/-- Word canonicalization bundle for width `w`: links `FoValExt.word` with `WordCanon.relV_mkWord`
and `WordCanon.tower_canon`. -/
structure WordCanonFacts (p : Program) (env : KEnv) (sch : ExtSchema) (κ : CId → KKey)
    (lpsOf : CId → List Nat) (S : CId → Prop) (w : WordWidth) : Prop where
  eqBasis : EqBasis env
  stored : ∃ (tk : TowKeys) (ta : TowAux) (kThm kR kS : KKey),
    BridgeStored env tk w.bits w.size kThm kR kS ∧
    TowerStored env tk ta ∧
    TowPins p κ w tk ∧
    tk.ofNat = κ (sch.word w).ofNat
  ctorsInS : ∀ c, (p.wordCtor? w = some c ∨ p.known.bitVecOfFin = some c ∨ p.known.finMk = some c) →
    S c ∧ lpsOf c = []

/-- Stored projection-table facts for `Prod.{u, v}` used to canonicalize `.pair a b` results via
`M.proj_law` and `M.proj_type` (zero `CtorCanon`, zero stored equality theorem). -/
structure PairResFacts (env : KEnv) (ps : PairSchema) (κ : CId → KKey) (lpsOf : CId → List Nat) :
    Prop where
  indInfo : ∃ (cvI : ConstantVal .anon) (capsI : IndCaps .anon),
    env.find? (κ ps.ind) = some (.indInfo cvI capsI)
  mkCtorInfo : ∃ (cvM : ConstantVal .anon) (u v : LevelParam),
    env.find? (κ ps.mkCtor) = some (.ctorInfo cvM 2 2) ∧
    cvM.levelParams = [u, v] ∧ lpsOf ps.mkCtor = [u, v]
  proj0 : ∃ e0 : ProjEntry .anon,
    env.findProj? (κ ps.ind) 0 = some e0 ∧
    e0.ctor = κ ps.mkCtor ∧ e0.numParams = 2 ∧ e0.numFields = 2 ∧ e0.off ≤ 1 ∧
    Level.eval (Level.substFn (fun _ => 0) e0.levelParams [.zero, .zero]) e0.structSort ≠ 0 ∧
    e0.body = .bvar 2
  proj1 : ∃ e1 : ProjEntry .anon,
    env.findProj? (κ ps.ind) 1 = some e1 ∧
    e1.ctor = κ ps.mkCtor ∧ e1.numParams = 2 ∧ e1.numFields = 2 ∧
    (∃ e0, env.findProj? (κ ps.ind) 0 = some e0 ∧ e1.off = e0.off) ∧
    Level.eval (Level.substFn (fun _ => 0) e1.levelParams [.zero, .zero]) e1.structSort ≠ 0 ∧
    e1.body = .bvar 1

/-- Keys for `Option.rec` and the stored universe-0 `option_id_eq` theorem. -/
structure OptionCanonKeys where
  optRec : KKey
  optIdEq : KKey
  deriving DecidableEq

/-- Helper: `Option.{u} (#i)`. -/
def optAppK (os : OptionSchema) (κ : CId → KKey) (u : Level) (i : Nat) : KExpr :=
  .app (.const (κ os.ind) [u]) (.bvar i)

/-- Helper: `Option.none.{u} (#i)`. -/
def optNoneAppK (os : OptionSchema) (κ : CId → KKey) (u : Level) (i : Nat) : KExpr :=
  .app (.const (κ os.noneCtor) [u]) (.bvar i)

/-- Helper: `Option.some.{u} (#i) a`. -/
def optSomeAppK (os : OptionSchema) (κ : CId → KKey) (u : Level) (i : Nat) (a : KExpr) : KExpr :=
  .app (.app (.const (κ os.someCtor) [u]) (.bvar i)) a

/-- Stored `Option.rec` (both rules `compareParams = false`) and `option_id_eq` theorem,
used by `option_canon` without `CtorCanon`. -/
structure OptionCanonStored (env : KEnv) (os : OptionSchema) (κ : CId → KKey)
    (oc : OptionCanonKeys) : Prop where
  recStored : ∃ (cvr : ConstantVal .anon) (uM uA : LevelParam)
      (krlNone krlSome : RecRule .anon)
      (m1 m2 m3 m4 m5 mm ms1 : BinderMeta)
      (bsNone bsSome : List (KExpr × BinderMeta)),
      env.find? oc.optRec = some (.recInfo cvr 4 4 [krlNone, krlSome]) ∧
      cvr.levelParams = [uM, uA] ∧ uM ≠ uA ∧
      cvr.type =
        .forallE (.sort (.succ (.param uA)))
          (.forallE (.forallE (optAppK os κ (.param uA) 0) (.sort (.param uM)) mm)
            (.forallE (.app (.bvar 0) (optNoneAppK os κ (.param uA) 1))
              (.forallE
                (.forallE (.bvar 2)
                  (.app (.bvar 2) (optSomeAppK os κ (.param uA) 3 (.bvar 0))) ms1)
                (.forallE (optAppK os κ (.param uA) 3) (.app (.bvar 3) (.bvar 0)) m5)
                m4) m3) m2) m1 ∧
      krlNone.ctor = κ os.noneCtor ∧ krlNone.nfields = 0 ∧ krlNone.compareParams = false ∧
      krlNone.rhs = lamTele bsNone (.bvar 1) ∧ bsNone.length = 4 ∧
      (∀ bm ∈ bsNone, bm.2.pw.holds (fun q => if q == uM then 1 else 0) = false) ∧
      krlSome.ctor = κ os.someCtor ∧ krlSome.nfields = 1 ∧ krlSome.compareParams = false ∧
      krlSome.rhs = lamTele bsSome (.app (.bvar 1) (.bvar 0)) ∧
      bsSome.length = 5 ∧
      bsSome[4]?.map (·.1) = some (.bvar 3) ∧
      (∀ bm ∈ bsSome, bm.2.pw.holds (fun q => if q == uM then 1 else 0) = false) ∧
      mm.pw.holds (fun q => if q == uM then 1 else 0) = false ∧
      ms1.pw.holds (fun q => if q == uM then 1 else 0) = false
  idEq : ∃ (cv : ConstantVal .anon) (pf : KExpr) (m1 m2 mMot ms : BinderMeta),
      env.find? oc.optIdEq = some (.thmInfo cv pf) ∧
      cv.levelParams = [] ∧
      mMot.pw = .never ∧ ms.pw = .never ∧
      cv.type =
        .forallE (.sort (.succ .zero))
          (.forallE (optAppK os κ .zero 0)
            (eqE (.succ .zero) (optAppK os κ .zero 1)
              (Expr.mkAppN (.const oc.optRec [.succ .zero, .zero])
                [.bvar 1,
                 .lam (optAppK os κ .zero 1) (optAppK os κ .zero 2) mMot,
                 optNoneAppK os κ .zero 1,
                 .lam (.bvar 1) (optSomeAppK os κ .zero 2 (.bvar 0)) ms,
                 .bvar 0])
              (.bvar 0)) m2) m1

/-- Result canonicalization bundle for `.option t`. -/
structure OptionResFacts (env : KEnv) (os : OptionSchema) (κ : CId → KKey) (lpsOf : CId → List Nat) :
    Prop where
  eqBasis : EqBasis env
  noneCtorInfo : ∃ (cv : ConstantVal .anon) (u : LevelParam),
    env.find? (κ os.noneCtor) = some (.ctorInfo cv 1 0) ∧
    cv.levelParams = [u] ∧ lpsOf os.noneCtor = [u]
  someCtorInfo : ∃ (cv : ConstantVal .anon) (u : LevelParam),
    env.find? (κ os.someCtor) = some (.ctorInfo cv 1 1) ∧
    cv.levelParams = [u] ∧ lpsOf os.someCtor = [u]
  canon : ∃ oc : OptionCanonKeys, OptionCanonStored env os κ oc

/-- Result canonicalization bundle for `.list t` (reusing `ArrayFire.list_canon`). -/
structure ListResFacts (p : Program) (env : KEnv) (sch : ExtSchema) (κ : CId → KKey)
    (lpsOf : CId → List Nat) : Prop where
  eqBasis : EqBasis env
  listBasis : ListBasis env
  canon : ∃ lc : ListCanonKeys, ListCanonStored env lc
  kInd : κ sch.list.ind = listName
  kNil : κ sch.list.nilCtor = listNilName
  kCons : κ sch.list.consCtor = listConsName
  pNil : p.known.listNil = some sch.list.nilCtor
  pCons : p.known.listCons = some sch.list.consCtor
  nilPin : ∀ c, p.known.listNil = some c →
    κ c = listNilName ∧ ∃ ci, env.find? listNilName = some ci ∧ lpsOf c = ci.toConstantVal.levelParams
  consPin : ∀ c, p.known.listCons = some c →
    κ c = listConsName ∧ ∃ ci, env.find? listConsName = some ci ∧ lpsOf c = ci.toConstantVal.levelParams

/-- Result canonicalization bundle for `.byteArray` (reusing `ArrayFire.array_canon` +
`WordCanon.tower_canon`). -/
structure ByteArrayResFacts (p : Program) (env : KEnv) (sch : ExtSchema) (κ : CId → KKey)
    (lpsOf : CId → List Nat) (S : CId → Prop) : Prop where
  w8 : WordCanonFacts p env sch κ lpsOf S .w8
  list : ListResFacts p env sch κ lpsOf
  arr : ∃ (ak : ArrayKeys) (lc : ListCanonKeys),
    ArrayBasis env ak ∧ ListCanonStored env lc ∧ ArrayPinsOk p env κ lpsOf S ak ∧
    κ sch.byteArray.arrayInd = ak.array ∧ κ sch.byteArray.arrayMkCtor = ak.arrayMk
  pArrMk : p.known.arrayMk = some sch.byteArray.arrayMkCtor

/-- Result canonicalization bundle for `.array t`: the `Array` half of `ByteArrayResFacts`. -/
structure ArrayResFacts (p : Program) (env : KEnv) (sch : ExtSchema) (κ : CId → KKey)
    (lpsOf : CId → List Nat) (S : CId → Prop) : Prop where
  list : ListResFacts p env sch κ lpsOf
  arr : ∃ (ak : ArrayKeys) (lc : ListCanonKeys),
    ArrayBasis env ak ∧ ListCanonStored env lc ∧ ArrayPinsOk p env κ lpsOf S ak ∧
    κ sch.byteArray.arrayInd = ak.array ∧ κ sch.byteArray.arrayMkCtor = ak.arrayMk
  pArrMk : p.known.arrayMk = some sch.byteArray.arrayMkCtor

/-- Recursive result-canonicalization predicate across all `FoTyExt` shapes.
Collapses to `True` on `.nat` and `.enum`. -/
def ExtResCanon (p : Program) (env : KEnv) (sch : ExtSchema) (κ : CId → KKey)
    (lpsOf : CId → List Nat) (S : CId → Prop) : FoTyExt → Prop
  | .nat => True
  | .enum _ => True
  | .word w => WordCanonFacts p env sch κ lpsOf S w
  | .option t => OptionResFacts env sch.opt κ lpsOf ∧ ExtResCanon p env sch κ lpsOf S t
  | .pair a b => PairResFacts env sch.pair κ lpsOf ∧
      ExtResCanon p env sch κ lpsOf S a ∧ ExtResCanon p env sch κ lpsOf S b
  | .list t => ListResFacts p env sch κ lpsOf ∧ ExtResCanon p env sch κ lpsOf S t
  | .byteArray => ByteArrayResFacts p env sch κ lpsOf S
  | .array t => ArrayResFacts p env sch κ lpsOf S ∧ ExtResCanon p env sch κ lpsOf S t

/-- Constructor pins for building `RelV.con` on extended input arguments.
Collapses to `True` on `.nat` and `.enum`. -/
def ExtArgCtorOk (p : Program) (env : KEnv) (sch : ExtSchema) (κ : CId → KKey)
    (lpsOf : CId → List Nat) (S : CId → Prop) (Ok' : CId → Levels → Prop) : FoTyExt → Prop
  | .nat => True
  | .enum _ => True
  | .word w => WordCanonFacts p env sch κ lpsOf S w
  | .option t =>
      S sch.opt.noneCtor ∧ Ok' sch.opt.noneCtor [0] ∧
      (∃ (cv : ConstantVal .anon) (u : LevelParam),
        env.find? (κ sch.opt.noneCtor) = some (.ctorInfo cv 1 0) ∧
        cv.levelParams = [u] ∧ lpsOf sch.opt.noneCtor = [u]) ∧
      S sch.opt.someCtor ∧ Ok' sch.opt.someCtor [0] ∧
      (∃ (cv : ConstantVal .anon) (u : LevelParam),
        env.find? (κ sch.opt.someCtor) = some (.ctorInfo cv 1 1) ∧
        cv.levelParams = [u] ∧ lpsOf sch.opt.someCtor = [u]) ∧
      ExtArgCtorOk p env sch κ lpsOf S Ok' t
  | .pair a b =>
      S sch.pair.mkCtor ∧ Ok' sch.pair.mkCtor [0, 0] ∧
      (∃ (cv : ConstantVal .anon) (u v : LevelParam),
        env.find? (κ sch.pair.mkCtor) = some (.ctorInfo cv 2 2) ∧
        cv.levelParams = [u, v] ∧ lpsOf sch.pair.mkCtor = [u, v]) ∧
      ExtArgCtorOk p env sch κ lpsOf S Ok' a ∧ ExtArgCtorOk p env sch κ lpsOf S Ok' b
  | .list t =>
      S sch.list.nilCtor ∧ Ok' sch.list.nilCtor [0] ∧
      (∃ (cv : ConstantVal .anon) (u : LevelParam),
        env.find? (κ sch.list.nilCtor) = some (.ctorInfo cv 1 0) ∧
        cv.levelParams = [u] ∧ lpsOf sch.list.nilCtor = [u]) ∧
      S sch.list.consCtor ∧ Ok' sch.list.consCtor [0] ∧
      (∃ (cv : ConstantVal .anon) (u : LevelParam),
        env.find? (κ sch.list.consCtor) = some (.ctorInfo cv 1 2) ∧
        cv.levelParams = [u] ∧ lpsOf sch.list.consCtor = [u]) ∧
      ExtArgCtorOk p env sch κ lpsOf S Ok' t
  | .byteArray =>
      S sch.byteArray.mkCtor ∧
      (∃ cv : ConstantVal .anon,
        env.find? (κ sch.byteArray.mkCtor) = some (.ctorInfo cv 0 1) ∧
        cv.levelParams = [] ∧ lpsOf sch.byteArray.mkCtor = []) ∧
      S sch.byteArray.arrayMkCtor ∧ Ok' sch.byteArray.arrayMkCtor [0] ∧
      (∃ (cv : ConstantVal .anon) (u : LevelParam),
        env.find? (κ sch.byteArray.arrayMkCtor) = some (.ctorInfo cv 1 1) ∧
        cv.levelParams = [u] ∧ lpsOf sch.byteArray.arrayMkCtor = [u]) ∧
      S sch.list.nilCtor ∧ Ok' sch.list.nilCtor [0] ∧
      (∃ (cv : ConstantVal .anon) (u : LevelParam),
        env.find? (κ sch.list.nilCtor) = some (.ctorInfo cv 1 0) ∧
        cv.levelParams = [u] ∧ lpsOf sch.list.nilCtor = [u]) ∧
      S sch.list.consCtor ∧ Ok' sch.list.consCtor [0] ∧
      (∃ (cv : ConstantVal .anon) (u : LevelParam),
        env.find? (κ sch.list.consCtor) = some (.ctorInfo cv 1 2) ∧
        cv.levelParams = [u] ∧ lpsOf sch.list.consCtor = [u]) ∧
      WordCanonFacts p env sch κ lpsOf S .w8
  | .array _ => False

/-- Purely syntactic (model- and environment-independent) correspondence on type-parameter slots of
polymorphic container input values. Collapses to `True` on `.nat`, `.enum`, and `.word`. -/
def ExtValSlotsOk (sch : ExtSchema) (κ : CId → KKey) : FoTyExt → Value → Prop
  | .nat, _ => True
  | .enum _, _ => True
  | .word _, _ => True
  | .option t, .con _ [0] [pα] [] =>
      ∃ tSrc : Term, pα = .val (.irr (some tSrc) [] []) ∧ TermCorrS κ [] [] tSrc (t.kexpr sch κ)
  | .option t, .con _ [0] [pα] [v] =>
      (∃ tSrc : Term, pα = .val (.irr (some tSrc) [] []) ∧ TermCorrS κ [] [] tSrc (t.kexpr sch κ)) ∧
      ExtValSlotsOk sch κ t v
  | .pair a b, .con _ [0, 0] [pα, pβ] [va, vb] =>
      (∃ tA : Term, pα = .val (.irr (some tA) [] []) ∧ TermCorrS κ [] [] tA (a.kexpr sch κ)) ∧
      (∃ tB : Term, pβ = .val (.irr (some tB) [] []) ∧ TermCorrS κ [] [] tB (b.kexpr sch κ)) ∧
      ExtValSlotsOk sch κ a va ∧ ExtValSlotsOk sch κ b vb
  | .list t, .con _ [0] [pα] [] =>
      ∃ tSrc : Term, pα = .val (.irr (some tSrc) [] []) ∧ TermCorrS κ [] [] tSrc (t.kexpr sch κ)
  | .list t, .con _ [0] [pα] [vh, vt] =>
      (∃ tSrc : Term, pα = .val (.irr (some tSrc) [] []) ∧ TermCorrS κ [] [] tSrc (t.kexpr sch κ)) ∧
      ExtValSlotsOk sch κ t vh ∧ ExtValSlotsOk sch κ (.list t) vt
  | .byteArray, .con _ [] [] [.con _ [0] [pα] [vList]] =>
      (∃ tU8 : Term, pα = .val (.irr (some tU8) [] []) ∧
        TermCorrS κ [] [] tU8 (.const (κ (sch.word .w8).ind) [])) ∧
      ExtValSlotsOk sch κ (.list (.word .w8)) vList
  | _, _ => False
termination_by _ v => sizeOf v

/-- List-lifted syntactic parameter-slot condition on argument values. -/
def ExtArgsSlotsOk (sch : ExtSchema) (κ : CId → KKey) : List FoTyExt → List Value → Prop
  | [], [] => True
  | t :: ts, v :: vs => ExtValSlotsOk sch κ t v ∧ ExtArgsSlotsOk sch κ ts vs
  | _, _ => False

/-! ### Input argument `RelV` bridge (`foValExt_relV`) -/

private theorem relSlot_of_irr_termCorr {M : Model V env} {p : Program} {κ : CId → KKey}
    {lpsOf : CId → List Nat} {S : CId → Prop} {Ok' : CId → Levels → Prop}
    {φ : LevelParam → Nat} {ρ : BVarIdx → V} {pα : Slot} {e : KExpr} {T : V}
    (hp : ∃ tSrc : Term, pα = .val (.irr (some tSrc) [] []) ∧ TermCorrS κ [] [] tSrc e)
    (hD : Denotes M.cval env φ ρ e T) :
    RelSlot M p κ lpsOf S Ok' pα T := by
  obtain ⟨tSrc, rfl, htc⟩ := hp
  exact .val (.irr (lps := []) (σ := []) (φ := φ) (ρk := ρ)
    (fun _ _ h => nomatch h) .nil htc hD)

private theorem lvAt_zero1 (u : LevelParam) : LvAt (fun _ => 0) [u] [0] := by
  intro i q h
  cases i with
  | zero => simp at h ⊢
  | succ i => simp at h

private theorem lvAt_zero2 (u v : LevelParam) : LvAt (fun _ => 0) [u, v] [0, 0] := by
  intro i q h
  cases i with
  | zero => simp at h ⊢
  | succ i =>
    cases i with
    | zero => simp at h ⊢
    | succ i => simp at h

/-- **Input argument value relation (`foValExt_relV`)**: every `FoValExt` value `v` with kernel
term `e` denoting `Y` satisfies `RelV M p κ lpsOf (· ∈ Sl) Ok' v Y`. -/
theorem foValExt_relV {M : Model V env} (hL : LawsCore M)
    {p : Program} {sch : ExtSchema} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {Sl : List CId} {Ok' : CId → Levels → Prop} {R Wd : Prop} {Kd : CId → Prop}
    (hF : FaithWithK R Wd Kd p env κ lpsOf (· ∈ Sl))
    (hN : NatBasis env) (φ : LevelParam → Nat) (ρ : BVarIdx → V) :
    ∀ {t : FoTyExt} {v : Value} {e : KExpr} {Y : V},
      ExtTypeStored p env sch κ (· ∈ Sl) t →
      ExtArgCtorOk p env sch κ lpsOf (· ∈ Sl) Ok' t →
      FoValExt p sch κ t v e →
      ExtValSlotsOk sch κ t v →
      Denotes M.cval env φ ρ e Y →
      RelV M p κ lpsOf (· ∈ Sl) Ok' v Y
  | .nat, _, _, Y, _, _, .nat n, _, hY => by
    have hF0 := natFacts M hN φ
    rw [(lit_den M hF0 ρ n Y).mp hY]
    exact relV_lit_intro hN φ n
  | .enum D, _, _, Y, hSt, _, .enum (ls := ls) hd hc, _, hY => by
    obtain ⟨hrel, hden, _⟩ := enum_argWK_ls (M := M) (Ok' := Ok') hF hSt.1 hd hc ls φ
    rw [(hden ρ Y).mp hY]
    exact hrel
  | .word w, _, _, Y, hSt, hC, .word (n := n) hn hmk, _, hY => by
    obtain ⟨tk, ta, kThm, kR, kS, hB, hT, hP, hof⟩ := hC.stored
    have htow := foValExt_word_tow M hL.nat_accel hC.eqBasis hSt hB hof hn hmk φ ρ
    rw [Denotes_functional hY htow]
    exact relV_mkWord hL.nat_accel hN M.graded hB hT hP hC.ctorsInS hn hmk φ
  | .option t, _, _, Y, hSt, hC, .optionNone pα, hP, hY => by
    simp only [ExtValSlotsOk] at hP
    obtain ⟨hOpt, htSt⟩ := hSt
    obtain ⟨hSn, hOkn, ⟨cvN, uN, hfN, hlN, hlpN⟩, _, _, _, _⟩ := hC
    obtain ⟨ciN, uN', mN, hfN', hlN', htyN⟩ := hOpt.noneCtor
    rw [hfN] at hfN'; cases hfN'
    simp only [ConstantInfo.toConstantVal, hlN, List.cons.injEq, and_true] at hlN'
    subst hlN'
    obtain ⟨T, hTD, hTU⟩ := foTyExt_denotes M hL.cval_params φ htSt
    have hYD : Denotes M.cval env φ ρ (.app (.const (κ sch.opt.noneCtor) [.zero]) (t.kexpr sch κ))
        (app (M.cval (κ sch.opt.noneCtor) (fun _ => 0)) T) :=
      .app ((den_const_zero1 (p := uN) hL.cval_params hfN
        (show (ConstantInfo.ctorInfo cvN 1 0).toConstantVal.levelParams = [uN] from hlN)).mpr rfl)
        (hTD ρ)
    rw [Denotes_functional hY hYD]
    have hFit : Fits M.cval env (fun _ => 0) (fun _ => empty) cvN.type [T]
        (push T (fun _ => empty)) (.app (.const (κ sch.opt.ind) [.param uN]) (.bvar 0)) := by
      simp only [ConstantInfo.toConstantVal] at htyN
      rw [htyN]
      exact .cons (by rw [den_sort]; simp [Level.eval]) hTU .nil
    have hCon := RelV.con (M := M) (p := p) (κ := κ) (lpsOf := lpsOf) (S := (· ∈ Sl)) (Ok := Ok')
      (c := sch.opt.noneCtor) (ls := [0]) (ps := [pα]) (fs := []) (φ := fun _ => 0)
      (cvC := cvN) (np := 1) (nf := 0) (Ps := [T]) (Fs := [])
      hSn (by rw [hlpN]; exact lvAt_zero1 uN) hfN rfl rfl
      (.cons (relSlot_of_irr_termCorr hP (hTD ρ)) .nil) .nil hFit (.inr hOkn)
    simpa using hCon
  | .option t, _, _, Y, hSt, hC, .optionSome pα hv, hP, hY => by
    simp only [ExtValSlotsOk] at hP
    obtain ⟨hOpt, htSt⟩ := hSt
    obtain ⟨_, _, _, hSs, hOks, ⟨cvS, uS, hfS, hlS, hlpS⟩, hCt⟩ := hC
    obtain ⟨ciS, uS', m1, m2, hfS', hlS', htyS⟩ := hOpt.someCtor
    rw [hfS] at hfS'; cases hfS'
    simp only [ConstantInfo.toConstantVal, hlS, List.cons.injEq, and_true] at hlS'
    subst hlS'
    obtain ⟨T, hTD, hTU⟩ := foTyExt_denotes M hL.cval_params φ htSt
    obtain ⟨Xv, T', hXvD, hT'D, hXvMem⟩ := foValExt_denotes M hL.cval_params φ ρ htSt hv
    have hTeq : T' = T := Denotes_functional hT'D (hTD ρ)
    rw [hTeq] at hXvMem
    have hRelV := foValExt_relV hL hF hN φ ρ htSt hCt hv hP.2 hXvD
    have hYD : Denotes M.cval env φ ρ
        (.app (.app (.const (κ sch.opt.someCtor) [.zero]) (t.kexpr sch κ)) _)
        (app (app (M.cval (κ sch.opt.someCtor) (fun _ => 0)) T) Xv) :=
      .app (.app ((den_const_zero1 (p := uS) hL.cval_params hfS
        (show (ConstantInfo.ctorInfo cvS 1 1).toConstantVal.levelParams = [uS] from hlS)).mpr rfl)
        (hTD ρ)) hXvD
    rw [Denotes_functional hY hYD]
    have hFit : Fits M.cval env (fun _ => 0) (fun _ => empty) cvS.type [T, Xv]
        (push Xv (push T (fun _ => empty))) (.app (.const (κ sch.opt.ind) [.param uS]) (.bvar 1)) := by
      simp only [ConstantInfo.toConstantVal] at htyS
      rw [htyS]
      exact .cons (by rw [den_sort]; simp [Level.eval]) hTU (.cons .bvar hXvMem .nil)
    have hCon := RelV.con (M := M) (p := p) (κ := κ) (lpsOf := lpsOf) (S := (· ∈ Sl)) (Ok := Ok')
      (c := sch.opt.someCtor) (ls := [0]) (ps := [pα]) (fs := [_]) (φ := fun _ => 0)
      (cvC := cvS) (np := 1) (nf := 1) (Ps := [T]) (Fs := [Xv])
      hSs (by rw [hlpS]; exact lvAt_zero1 uS) hfS rfl rfl
      (.cons (relSlot_of_irr_termCorr hP.1 (hTD ρ)) .nil) (.cons hRelV .nil) hFit (.inr hOks)
    simpa using hCon
  | .pair a b, _, _, Y, hSt, hC, .pair pα pβ hva hvb, hP, hY => by
    simp only [ExtValSlotsOk] at hP
    obtain ⟨hPr, haSt, hbSt⟩ := hSt
    obtain ⟨hSm, hOkm, ⟨cvM, uM, vM, hfM, hlM, hlpM⟩, hCa, hCb⟩ := hC
    obtain ⟨ciM, uM', vM', _, _, _, _, hfM', hlM', htyM⟩ := hPr.mkCtor
    rw [hfM] at hfM'; cases hfM'
    simp only [ConstantInfo.toConstantVal, hlM, List.cons.injEq, and_true] at hlM'
    obtain ⟨rfl, rfl⟩ := hlM'
    obtain ⟨Ta, hTaD, hTaU⟩ := foTyExt_denotes M hL.cval_params φ haSt
    obtain ⟨Tb, hTbD, hTbU⟩ := foTyExt_denotes M hL.cval_params φ hbSt
    obtain ⟨Xa, Ta', hXaD, hTa'D, hXaMem⟩ := foValExt_denotes M hL.cval_params φ ρ haSt hva
    obtain ⟨Xb, Tb', hXbD, hTb'D, hXbMem⟩ := foValExt_denotes M hL.cval_params φ ρ hbSt hvb
    have hTaeq : Ta' = Ta := Denotes_functional hTa'D (hTaD ρ)
    have hTbeq : Tb' = Tb := Denotes_functional hTb'D (hTbD ρ)
    rw [hTaeq] at hXaMem
    rw [hTbeq] at hXbMem
    have hRelA := foValExt_relV hL hF hN φ ρ haSt hCa hva hP.2.2.1 hXaD
    have hRelB := foValExt_relV hL hF hN φ ρ hbSt hCb hvb hP.2.2.2 hXbD
    have hYD : Denotes M.cval env φ ρ
        (.app (.app (.app (.app (.const (κ sch.pair.mkCtor) [.zero, .zero])
          (a.kexpr sch κ)) (b.kexpr sch κ)) _) _)
        (app (app (app (app (M.cval (κ sch.pair.mkCtor) (fun _ => 0)) Ta) Tb) Xa) Xb) :=
      .app (.app (.app (.app ((den_const_zero2 (u := uM) (v := vM) hL.cval_params hfM
        (show (ConstantInfo.ctorInfo cvM 2 2).toConstantVal.levelParams = [uM, vM] from hlM)).mpr rfl)
        (hTaD ρ)) (hTbD ρ)) hXaD) hXbD
    rw [Denotes_functional hY hYD]
    have hFit : Fits M.cval env (fun _ => 0) (fun _ => empty) cvM.type [Ta, Tb, Xa, Xb]
        (push Xb (push Xa (push Tb (push Ta (fun _ => empty)))))
        (.app (.app (.const (κ sch.pair.ind) [.param uM, .param vM]) (.bvar 3)) (.bvar 2)) := by
      simp only [ConstantInfo.toConstantVal] at htyM
      rw [htyM]
      exact .cons (by rw [den_sort]; simp [Level.eval]) hTaU
        (.cons (by rw [den_sort]; simp [Level.eval]) hTbU
          (.cons (den_bvar.mpr rfl) hXaMem (.cons (den_bvar.mpr rfl) hXbMem .nil)))
    have hCon := RelV.con (M := M) (p := p) (κ := κ) (lpsOf := lpsOf) (S := (· ∈ Sl)) (Ok := Ok')
      (c := sch.pair.mkCtor) (ls := [0, 0]) (ps := [pα, pβ]) (fs := [_, _]) (φ := fun _ => 0)
      (cvC := cvM) (np := 2) (nf := 2) (Ps := [Ta, Tb]) (Fs := [Xa, Xb])
      hSm (by rw [hlpM]; exact lvAt_zero2 uM vM) hfM rfl rfl
      (.cons (relSlot_of_irr_termCorr hP.1 (hTaD ρ))
        (.cons (relSlot_of_irr_termCorr hP.2.1 (hTbD ρ)) .nil))
      (.cons hRelA (.cons hRelB .nil)) hFit (.inr hOkm)
    simpa using hCon
  | .list t, _, _, Y, hSt, hC, .listNil pα, hP, hY => by
    simp only [ExtValSlotsOk] at hP
    obtain ⟨hLs, htSt⟩ := hSt
    obtain ⟨hSn, hOkn, ⟨cvN, uN, hfN, hlN, hlpN⟩, _, _, _, _⟩ := hC
    obtain ⟨ciN, uN', _, hfN', hlN', htyN⟩ := hLs.nilCtor
    rw [hfN] at hfN'; cases hfN'
    simp only [ConstantInfo.toConstantVal, hlN, List.cons.injEq, and_true] at hlN'
    subst hlN'
    obtain ⟨T, hTD, hTU⟩ := foTyExt_denotes M hL.cval_params φ htSt
    have hYD : Denotes M.cval env φ ρ (.app (.const (κ sch.list.nilCtor) [.zero]) (t.kexpr sch κ))
        (app (M.cval (κ sch.list.nilCtor) (fun _ => 0)) T) :=
      .app ((den_const_zero1 (p := uN) hL.cval_params hfN
        (show (ConstantInfo.ctorInfo cvN 1 0).toConstantVal.levelParams = [uN] from hlN)).mpr rfl)
        (hTD ρ)
    rw [Denotes_functional hY hYD]
    have hFit : Fits M.cval env (fun _ => 0) (fun _ => empty) cvN.type [T]
        (push T (fun _ => empty)) (.app (.const (κ sch.list.ind) [.param uN]) (.bvar 0)) := by
      simp only [ConstantInfo.toConstantVal] at htyN
      rw [htyN]
      exact .cons (by rw [den_sort]; simp [Level.eval]) hTU .nil
    have hCon := RelV.con (M := M) (p := p) (κ := κ) (lpsOf := lpsOf) (S := (· ∈ Sl)) (Ok := Ok')
      (c := sch.list.nilCtor) (ls := [0]) (ps := [pα]) (fs := []) (φ := fun _ => 0)
      (cvC := cvN) (np := 1) (nf := 0) (Ps := [T]) (Fs := [])
      hSn (by rw [hlpN]; exact lvAt_zero1 uN) hfN rfl rfl
      (.cons (relSlot_of_irr_termCorr hP (hTD ρ)) .nil) .nil hFit (.inr hOkn)
    simpa using hCon
  | .list t, _, _, Y, hSt, hC, .listCons pα hvh hvt, hP, hY => by
    simp only [ExtValSlotsOk] at hP
    obtain ⟨hLs, htSt⟩ := hSt
    have hListSt : ExtTypeStored p env sch κ (· ∈ Sl) (.list t) := ⟨hLs, htSt⟩
    have hC0 := hC
    obtain ⟨_, _, _, hSc, hOkc, ⟨cvC, uC, hfC, hlC, hlpC⟩, hCt⟩ := hC
    obtain ⟨ciI, uI, _, hfI, hlI, _⟩ := hLs.ind
    obtain ⟨ciC, uC', _, _, _, hfC', hlC', htyC⟩ := hLs.consCtor
    rw [hfC] at hfC'; cases hfC'
    simp only [ConstantInfo.toConstantVal, hlC, List.cons.injEq, and_true] at hlC'
    subst hlC'
    obtain ⟨T, hTD, hTU⟩ := foTyExt_denotes M hL.cval_params φ htSt
    obtain ⟨Xh, T', hXhD, hT'D, hXhMem⟩ := foValExt_denotes M hL.cval_params φ ρ htSt hvh
    obtain ⟨Xt, TL, hXtD, hTLD, hXtMem⟩ := foValExt_denotes M hL.cval_params φ ρ hListSt hvt
    have hTeq : T' = T := Denotes_functional hT'D (hTD ρ)
    rw [hTeq] at hXhMem
    have hTL0 : Denotes M.cval env φ ρ (.app (.const (κ sch.list.ind) [.zero]) (t.kexpr sch κ))
        (app (M.cval (κ sch.list.ind) (fun _ => 0)) T) :=
      .app ((den_const_zero1 hL.cval_params hfI hlI).mpr rfl) (hTD ρ)
    have hTLeq : TL = app (M.cval (κ sch.list.ind) (fun _ => 0)) T := Denotes_functional hTLD hTL0
    rw [hTLeq] at hXtMem
    have hRelH := foValExt_relV hL hF hN φ ρ htSt hCt hvh hP.2.1 hXhD
    have hRelT := foValExt_relV hL hF hN φ ρ hListSt hC0 hvt hP.2.2 hXtD
    have hYD : Denotes M.cval env φ ρ
        (.app (.app (.app (.const (κ sch.list.consCtor) [.zero]) (t.kexpr sch κ)) _) _)
        (app (app (app (M.cval (κ sch.list.consCtor) (fun _ => 0)) T) Xh) Xt) :=
      .app (.app (.app ((den_const_zero1 (p := uC) hL.cval_params hfC
        (show (ConstantInfo.ctorInfo cvC 1 2).toConstantVal.levelParams = [uC] from hlC)).mpr rfl)
        (hTD ρ)) hXhD) hXtD
    rw [Denotes_functional hY hYD]
    have hFit : Fits M.cval env (fun _ => 0) (fun _ => empty) cvC.type [T, Xh, Xt]
        (push Xt (push Xh (push T (fun _ => empty))))
        (.app (.const (κ sch.list.ind) [.param uC]) (.bvar 2)) := by
      simp only [ConstantInfo.toConstantVal] at htyC
      rw [htyC]
      refine .cons (by rw [den_sort]; simp [Level.eval]) hTU
        (.cons .bvar hXhMem (.cons (.app (den_const_param1_zero hL.cval_params hfI hlI) .bvar)
          hXtMem .nil))
    have hCon := RelV.con (M := M) (p := p) (κ := κ) (lpsOf := lpsOf) (S := (· ∈ Sl)) (Ok := Ok')
      (c := sch.list.consCtor) (ls := [0]) (ps := [pα]) (fs := [_, _]) (φ := fun _ => 0)
      (cvC := cvC) (np := 1) (nf := 2) (Ps := [T]) (Fs := [Xh, Xt])
      hSc (by rw [hlpC]; exact lvAt_zero1 uC) hfC rfl rfl
      (.cons (relSlot_of_irr_termCorr hP.1 (hTD ρ)) .nil)
      (.cons hRelH (.cons hRelT .nil)) hFit (.inr hOkc)
    simpa using hCon
  | .byteArray, _, _, Y, hSt, hC, @FoValExt.byteArray _ _ _ pα vList eList hList, hP, hY => by
    simp only [ExtValSlotsOk] at hP
    obtain ⟨hNat, hBA⟩ := hSt
    have hListSt : ExtTypeStored p env sch κ (· ∈ Sl) (.list (.word .w8)) := ⟨hBA.list, ⟨hNat, hBA.u8⟩⟩
    obtain ⟨hSbm, ⟨cvBM, hfBM, hlBM, hlpBM⟩, hSam, hOkam, ⟨cvAM, uAM, hfAM, hlAM, hlpAM⟩,
      hSn, hOkn, hNilI, hSc, hOkc, hConsI, hW8⟩ := hC
    have hCL : ExtArgCtorOk p env sch κ lpsOf (· ∈ Sl) Ok' (.list (.word .w8)) :=
      ⟨hSn, hOkn, hNilI, hSc, hOkc, hConsI, hW8⟩
    obtain ⟨ciU8, hfU8, hlU8, htyU8⟩ := hBA.u8.ty
    obtain ⟨ciLI, uLI, _, hfLI, hlLI, _⟩ := hBA.list.ind
    obtain ⟨ciAI, uAI, _, hfAI, hlAI, _⟩ := hBA.arrayInd
    obtain ⟨ciAM, uAM', _, _, hfAM', hlAM', htyAM⟩ := hBA.arrayMk
    obtain ⟨ciBM, _, hfBM', hlBM', htyBM⟩ := hBA.baMk
    rw [hfAM] at hfAM'; cases hfAM'
    simp only [ConstantInfo.toConstantVal, hlAM, List.cons.injEq, and_true] at hlAM'
    subst hlAM'
    rw [hfBM] at hfBM'; cases hfBM'
    obtain ⟨hU8D, hU8U⟩ := const0_mem_univ1 M hfU8 hlU8 htyU8 φ ρ
    obtain ⟨XL, TL, hXLD, hTLD, hXLMem⟩ := foValExt_denotes M hL.cval_params φ ρ hListSt hList
    have hTL0 : Denotes M.cval env φ ρ
        (.app (.const (κ sch.list.ind) [.zero]) (.const (κ (sch.word .w8).ind) []))
        (app (M.cval (κ sch.list.ind) (fun _ => 0)) (M.cval (κ (sch.word .w8).ind) φ)) :=
      .app ((den_const_zero1 hL.cval_params hfLI hlLI).mpr rfl) hU8D
    have hTLeq : TL = app (M.cval (κ sch.list.ind) (fun _ => 0)) (M.cval (κ (sch.word .w8).ind) φ) :=
      Denotes_functional hTLD hTL0
    rw [hTLeq] at hXLMem
    have hRelL := foValExt_relV hL hF hN φ ρ hListSt hCL hList hP.2 hXLD
    let U8S : V := M.cval (κ (sch.word .w8).ind) φ
    let XArr : V := app (app (M.cval (κ sch.byteArray.arrayMkCtor) (fun _ => 0)) U8S) XL
    have hYD : Denotes M.cval env φ ρ
        (.app (.const (κ sch.byteArray.mkCtor) [])
          (.app (.app (.const (κ sch.byteArray.arrayMkCtor) [.zero])
            (.const (κ (sch.word .w8).ind) [])) eList))
        (app (M.cval (κ sch.byteArray.mkCtor) φ) XArr) :=
      .app ((den_const0 hfBM (show (ConstantInfo.ctorInfo cvBM 0 1).toConstantVal.levelParams = [] from hlBM)).mpr rfl)
        (.app (.app ((den_const_zero1 (p := uAM) hL.cval_params hfAM
          (show (ConstantInfo.ctorInfo cvAM 1 1).toConstantVal.levelParams = [uAM] from hlAM)).mpr rfl)
          hU8D) hXLD)
    rw [Denotes_functional hY hYD]
    have hFitArr : Fits M.cval env (fun _ => 0) (fun _ => empty) cvAM.type [U8S, XL]
        (push XL (push U8S (fun _ => empty)))
        (.app (.const (κ sch.byteArray.arrayInd) [.param uAM]) (.bvar 1)) := by
      simp only [ConstantInfo.toConstantVal] at htyAM
      rw [htyAM]
      exact .cons (by rw [den_sort]; simp [Level.eval]) hU8U
        (.cons (.app (den_const_param1_zero hL.cval_params hfLI hlLI) .bvar) hXLMem .nil)
    have hRelArr : RelV M p κ lpsOf (· ∈ Sl) Ok'
        (.con sch.byteArray.arrayMkCtor [0] [pα] [vList]) XArr := by
      have hCon := RelV.con (M := M) (p := p) (κ := κ) (lpsOf := lpsOf) (S := (· ∈ Sl)) (Ok := Ok')
        (c := sch.byteArray.arrayMkCtor) (ls := [0]) (ps := [pα]) (fs := [vList]) (φ := fun _ => 0)
        (cvC := cvAM) (np := 1) (nf := 1) (Ps := [U8S]) (Fs := [XL])
        hSam (by rw [hlpAM]; exact lvAt_zero1 uAM) hfAM rfl rfl
        (.cons (relSlot_of_irr_termCorr hP.1 hU8D) .nil) (.cons hRelL .nil) hFitArr (.inr hOkam)
      simpa [XArr] using hCon
    have hXArrMem : XArr ∈ˢ app (M.cval (κ sch.byteArray.arrayInd) (fun _ => 0)) U8S := by
      obtain ⟨Tpi, hTpi, hm⟩ := mem_key M hfAM (fun _ => 0) (fun _ => empty)
      obtain ⟨B, hB, hmem⟩ := fits_app_mem hFitArr hTpi hm
      have hB' : Denotes M.cval env (fun _ => 0) (push XL (push U8S (fun _ => empty)))
          (.app (.const (κ sch.byteArray.arrayInd) [.param uAM]) (.bvar 1))
          (app (M.cval (κ sch.byteArray.arrayInd) (fun _ => 0)) U8S) :=
        .app (den_const_param1_zero hL.cval_params hfAI hlAI) (den_bvar.mpr rfl)
      rwa [Denotes_functional hB hB'] at hmem
    have hFitBM : Fits M.cval env φ (fun _ => empty) cvBM.type [XArr]
        (push XArr (fun _ => empty)) (.const (κ sch.byteArray.ind) []) := by
      simp only [ConstantInfo.toConstantVal] at htyBM
      rw [htyBM]
      exact .cons (.app ((den_const_zero1 hL.cval_params hfAI hlAI).mpr rfl)
        ((den_const0 hfU8 hlU8).mpr rfl)) hXArrMem .nil
    have hCon := RelV.con (M := M) (p := p) (κ := κ) (lpsOf := lpsOf) (S := (· ∈ Sl)) (Ok := Ok')
      (c := sch.byteArray.mkCtor) (ls := []) (ps := [])
      (fs := [.con sch.byteArray.arrayMkCtor [0] [pα] [vList]]) (φ := φ)
      (cvC := cvBM) (np := 0) (nf := 1) (Ps := []) (Fs := [XArr])
      hSbm (by rw [hlpBM]; intro i q h; simp at h) hfBM rfl rfl
      .nil (.cons hRelArr .nil) hFitBM (.inl hlpBM)
    simpa using hCon
  | .array _, _, _, _, _, _, h, _, _ => nomatch h

/-! ### Output canonicalization lemmas (`pair_canon`, `option_canon`, `list` / `byteArray`) -/

/-- **`pair_canon` without `CtorCanon`**: any `Prod.mk` value related to `X ∈ˢ Prod.{0,0} Ta Tb`
equals `Prod.mk Ta Tb Xa Xb` for field values `Xa ∈ˢ Ta`, `Xb ∈ˢ Tb` related to `va, vb`,
proved directly from `M.proj_law` and `M.proj_type`. -/
theorem pair_canon {M : Model V env} (hL : LawsCore M)
    {p : Program} {ps : PairSchema} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {S : CId → Prop} {Ok' : CId → Levels → Prop}
    (hPT : PairTypeStored env κ ps) (hPF : PairResFacts env ps κ lpsOf)
    {Ta Tb : V} (hTaU : Ta ∈ˢ (univ 1 : V)) (hTbU : Tb ∈ˢ (univ 1 : V))
    {pα pβ : Slot} {va vb : Value} {X : V}
    (hRel : RelV M p κ lpsOf S Ok' (.con ps.mkCtor [0, 0] [pα, pβ] [va, vb]) X)
    (hX : X ∈ˢ app (app (M.cval (κ ps.ind) (fun _ => 0)) Ta) Tb) :
    ∃ Xa Xb : V,
      X = app (app (app (app (M.cval (κ ps.mkCtor) (fun _ => 0)) Ta) Tb) Xa) Xb ∧
      RelV M p κ lpsOf S Ok' va Xa ∧ RelV M p κ lpsOf S Ok' vb Xb ∧
      Xa ∈ˢ Ta ∧ Xb ∈ˢ Tb := by
  obtain ⟨ciI, uI, vI, _, _, _, hfI, hlI, htyI, _⟩ := hPT.ind
  obtain ⟨ciM, uM, vM, _, _, _, _, hfM, hlM, htyM⟩ := hPT.mkCtor
  obtain ⟨cvI, capsI, hfI'⟩ := hPF.indInfo
  obtain ⟨cvM, uM', vM', hfM', hlM', hlpM⟩ := hPF.mkCtorInfo
  obtain ⟨e0, hp0, hc0, hnp0, hnf0, hoff0, hss0, hbody0⟩ := hPF.proj0
  obtain ⟨e1, hp1, hc1, hnp1, hnf1, ⟨e0', hp0', hoff1⟩, hss1, hbody1⟩ := hPF.proj1
  rw [hp0] at hp0'; cases hp0'
  rw [hfI] at hfI'; cases hfI'
  rw [hfM] at hfM'; cases hfM'
  simp only [ConstantInfo.toConstantVal] at hlI htyI hlM htyM
  rw [hlM'] at hlM
  simp only [List.cons.injEq, and_true] at hlM
  obtain ⟨rfl, rfl⟩ := hlM
  cases hRel with
  | @con _ _ _ _ ψ cvC np nf Ps Fs ρc σc Rc _ hlv hfC hPl hFl hPs hFs hFitC _ =>
    rw [hfM] at hfC; cases hfC
    cases hPs with
    | @cons _ _ A' _ _ hPs1 =>
      cases hPs1 with
      | @cons _ _ B' _ _ hPsNil =>
        cases hPsNil
        cases hFs with
        | @cons _ _ Xa _ hRelA hFs1 =>
          cases hFs1 with
          | @cons _ _ Xb _ hRelB hFsNil =>
            cases hFsNil
            have hψu : ψ uM' = 0 := by
              have h := hlv 0 uM' (by rw [hlpM]; rfl)
              simpa using h
            have hψv : ψ vM' = 0 := by
              have h := hlv 1 vM' (by rw [hlpM]; rfl)
              simpa using h
            have hCvM : M.cval (κ ps.mkCtor) ψ = M.cval (κ ps.mkCtor) (fun _ => 0) :=
              hL.cval_params _ _ hfM ψ (fun _ => 0) fun q hq => by
                simp only [ConstantInfo.toConstantVal, hlM', List.mem_cons, List.not_mem_nil,
                  or_false] at hq
                rcases hq with rfl | rfl
                · exact hψu
                · exact hψv
            -- Unpack `M.proj_law` at fields 0 and 1
            obtain ⟨hlp0, cvC0, hfC0, hlpC0, -, hlaw0⟩ := M.proj_law (κ ps.ind) 0 e0 cvI capsI hp0 hfI
            obtain ⟨hlp1, cvC1, hfC1, hlpC1, -, hlaw1⟩ := M.proj_law (κ ps.ind) 1 e1 cvI capsI hp1 hfI
            rw [hc0, hnp0, hnf0, hfM] at hfC0; cases hfC0
            rw [hc1, hnp1, hnf1, hfM] at hfC1; cases hfC1
            have hFT : Denotes M.cval env (fun _ => 0) (fun _ => empty)
                (.const (κ ps.ind) [.zero, .zero]) (M.cval (κ ps.ind) (fun _ => 0)) :=
              (den_const_zero2 (u := uI) (v := vI) hL.cval_params hfI
                (by simpa [ConstantInfo.toConstantVal] using hlI)).mpr rfl
            have hKC : Denotes M.cval env (fun _ => 0) (fun _ => empty)
                (.const (κ ps.mkCtor) [.zero, .zero]) (M.cval (κ ps.mkCtor) (fun _ => 0)) :=
              (den_const_zero2 (u := uM') (v := vM') hL.cval_params hfM
                (by simpa [ConstantInfo.toConstantVal] using hlM')).mpr rfl
            have hlen0 : ([Level.zero, Level.zero] : List Level).length = e0.levelParams.length := by
              rw [← hlp0, hlI]; rfl
            have hlen1 : ([Level.zero, Level.zero] : List Level).length = e1.levelParams.length := by
              rw [← hlp1, hlI]; rfl
            obtain ⟨hproj0, heta0⟩ := hlaw0 [.zero, .zero] (fun _ => 0) (fun _ => empty)
              (M.cval (κ ps.ind) (fun _ => 0)) (M.cval (κ ps.mkCtor) (fun _ => 0))
              hlen0 hFT (by rw [hc0]; exact hKC)
            obtain ⟨hproj1, -⟩ := hlaw1 [.zero, .zero] (fun _ => 0) (fun _ => empty)
              (M.cval (κ ps.ind) (fun _ => 0)) (M.cval (κ ps.mkCtor) (fun _ => 0))
              hlen1 hFT (by rw [hc1]; exact hKC)
            -- Move `hFitC` from `ψ` to `(fun _ => 0)` at `cvC.type.instantiateLevelParams [uM', vM'] [.zero, .zero]`
            rw [htyM] at hFitC
            cases hFitC with
            | cons hSA hA' hF2 =>
              cases hF2 with
              | cons hSB hB' hF3 =>
                cases hF3 with
                | cons hDA hXa' hF4 =>
                  cases hF4 with
                  | cons hDB hXb' _ =>
                    have hA'1 : A' ∈ˢ (univ 1 : V) := by
                      rw [den_sort.mp hSA] at hA'
                      simpa [Level.eval, hψu] using hA'
                    have hB'1 : B' ∈ˢ (univ 1 : V) := by
                      rw [den_sort.mp hSB] at hB'
                      simpa [Level.eval, hψv] using hB'
                    have hXaA' : Xa ∈ˢ A' := by
                      rwa [den_bvar.mp hDA] at hXa'
                    have hXbB' : Xb ∈ˢ B' := by
                      rwa [den_bvar.mp hDB] at hXb'
                    have hFitC0 : Fits M.cval env (fun _ => 0) (fun _ => empty)
                        (cvM.type.instantiateLevelParams cvM.levelParams [.zero, .zero])
                        [A', B', Xa, Xb]
                        (push Xb (push Xa (push B' (push A' (fun _ => empty)))))
                        (.app (.app (.const (κ ps.ind) [.zero, .zero]) (.bvar 3)) (.bvar 2)) := by
                      rw [htyM, hlM']
                      have hu : Level.subst [uM', vM'] [.zero, .zero] (.param uM') = .zero := by
                        simp [Level.subst, Level.subst.go]
                      have hv : Level.subst [uM', vM'] [.zero, .zero] (.param vM') = .zero := by
                        by_cases hne : uM' = vM'
                        · subst hne; simp [Level.subst, Level.subst.go]
                        · simp [Level.subst, Level.subst.go, hne]
                      have hu1 : Level.subst [uM', vM'] [.zero, .zero] (.succ (.param uM')) =
                          .succ .zero := by simp [Level.subst, Level.subst.go]
                      have hv1 : Level.subst [uM', vM'] [.zero, .zero] (.succ (.param vM')) =
                          .succ .zero := by
                        by_cases hne : uM' = vM'
                        · subst hne; simp [Level.subst, Level.subst.go]
                        · simp [Level.subst, Level.subst.go, hne]
                      simp only [Expr.instantiateLevelParams, List.map_cons, List.map_nil,
                        hu, hv, hu1, hv1]
                      exact .cons (by rw [den_sort]; rfl) hA'1
                        (.cons (by rw [den_sort]; rfl) hB'1
                          (.cons (den_bvar.mpr rfl) hXaA' (.cons (den_bvar.mpr rfl) hXbB' .nil)))
                    -- Projections of constructor give `Xa` and `Xb`
                    let X0 : V := ([A', B', Xa, Xb] : List V).foldl app (M.cval (κ ps.mkCtor) (fun _ => 0))
                    have hXeq0 : ([A', B'] ++ [Xa, Xb]).foldl app (M.cval (κ ps.mkCtor) ψ) = X0 := by
                      simp [X0, hCvM]
                    have hp0v : projVal M.cval (κ ps.ind) 0 e0 X0 = Xa := by
                      have h := hproj0 (fun h => absurd h hss0) _ _ [A', B', Xa, Xb]
                        (by rw [hnp0, hnf0]; rfl) hFitC0
                      simpa [X0, hnp0] using h
                    have hp1v : projVal M.cval (κ ps.ind) 1 e1 X0 = Xb := by
                      have h := hproj1 (fun h => absurd h hss1) _ _ [A', B', Xa, Xb]
                        (by rw [hnp1, hnf1]; rfl) hFitC0
                      simpa [X0, hnp1] using h
                    have hf0v : field (0 + e0.off) X0 = Xa := by
                      simpa [projVal, hoff0] using hp0v
                    have hf1v : field (1 + e0.off) X0 = Xb := by
                      have h1 : projVal M.cval (κ ps.ind) 1 e1 X0 = field (1 + e0.off) X0 := by
                        simp [projVal, hoff1, hoff0]
                      rw [← h1, hp1v]
                    -- Structure η at `(Ta, Tb)` rebuilds `X0` at `(Ta, Tb)`
                    have hFitT0 : ∃ R, Fits M.cval env (fun _ => 0) (fun _ => empty)
                        (cvI.type.instantiateLevelParams cvI.levelParams [.zero, .zero])
                        [Ta, Tb] (push Tb (push Ta (fun _ => empty))) R := by
                      rw [htyI, hlI]
                      have hu1 : Level.subst [uI, vI] [.zero, .zero] (.succ (.param uI)) =
                          .succ .zero := by simp [Level.subst, Level.subst.go]
                      have hv1 : Level.subst [uI, vI] [.zero, .zero] (.succ (.param vI)) =
                          .succ .zero := by
                        by_cases hne : uI = vI
                        · subst hne; simp [Level.subst, Level.subst.go]
                        · simp [Level.subst, Level.subst.go, hne]
                      simp only [Expr.instantiateLevelParams, hu1, hv1]
                      exact ⟨_, .cons (by rw [den_sort]; rfl) hTaU
                        (.cons (by rw [den_sort]; rfl) hTbU .nil)⟩
                    have hX0mem : X0 ∈ˢ ([Ta, Tb] : List V).foldl app (M.cval (κ ps.ind) (fun _ => 0)) := by
                      rw [← hXeq0]; simpa using hX
                    obtain ⟨RT0, hFitT0'⟩ := hFitT0
                    have hetaEq := heta0 hoff0 _ RT0 [Ta, Tb] X0 (by rw [hnp0]; rfl) hFitT0' hX0mem
                    simp only [hnf0, List.range_succ, List.range_zero,
                      List.map_cons, List.map_nil, List.cons_append,
                      List.nil_append, List.foldl_cons, List.foldl_nil, hf0v, hf1v] at hetaEq
                    -- `M.proj_type` puts `Xa ∈ˢ Ta` and `Xb ∈ˢ Tb`
                    have hSpine : SpineOk (M.cval (κ ps.ind) (fun _ => 0)) [Ta, Tb] := by
                      obtain ⟨Tpi, hTpi, hmI⟩ := mem_key M hfI (fun _ => 0) (fun _ => empty)
                      simp only [ConstantInfo.toConstantVal, htyI] at hTpi
                      obtain ⟨A1, B1, hA1, hB1, _, hpi1⟩ := den_pi.mp hTpi
                      have hA1e : A1 = univ 1 := by simpa [Level.eval] using den_sort.mp hA1
                      rw [hA1e] at hpi1
                      have hB1d := hB1 Ta (hA1e ▸ hTaU)
                      obtain ⟨A2, B2, hA2, _, _, hpi2⟩ := den_pi.mp hB1d
                      have hA2e : A2 = univ 1 := by simpa [Level.eval] using den_sort.mp hA2
                      rw [hA2e] at hpi2
                      have hm1 : app (M.cval (κ ps.ind) (fun _ => 0)) Ta ∈ˢ B1 Ta := by
                        obtain ⟨B', hB', hmem'⟩ := app_mem_den_pi hTpi hA1 hmI (hA1e ▸ hTaU)
                        rwa [Denotes_functional hB' hB1d] at hmem'
                      rw [hpi2] at hm1
                      exact ⟨⟨_, _, _, hpi1 ▸ hmI, hTaU⟩, ⟨_, _, _, hm1, hTbU⟩, trivial⟩
                    have hXaTa : Xa ∈ˢ Ta := by
                      obtain ⟨B, hB, _, hm⟩ := M.proj_type (κ ps.ind) 0 e0 hp0 [.zero, .zero]
                        (fun _ => 0) (fun _ => empty) (M.cval (κ ps.ind) (fun _ => 0)) [Ta, Tb] X0
                        hlen0 hFT (fun h => absurd h hss0) (by rw [hnp0]; rfl) hSpine hX0mem
                      rw [hp0v] at hm
                      rw [hbody0, Expr.instantiateLevelParams] at hB
                      have hBe : B = Ta := by
                        simpa [pushVals, push] using den_bvar.mp hB
                      rwa [hBe] at hm
                    have hXbTb : Xb ∈ˢ Tb := by
                      obtain ⟨B, hB, _, hm⟩ := M.proj_type (κ ps.ind) 1 e1 hp1 [.zero, .zero]
                        (fun _ => 0) (fun _ => empty) (M.cval (κ ps.ind) (fun _ => 0)) [Ta, Tb] X0
                        hlen1 hFT (fun h => absurd h hss1) (by rw [hnp1]; rfl) hSpine hX0mem
                      rw [hp1v] at hm
                      rw [hbody1, Expr.instantiateLevelParams] at hB
                      have hBe : B = Tb := by
                        simpa [pushVals, push] using den_bvar.mp hB
                      rwa [hBe] at hm
                    exact ⟨Xa, Xb, hXeq0.trans hetaEq, hRelA, hRelB, hXaTa, hXbTb⟩

/-- **`option_canon` without `CtorCanon`**: any `Option.none` / `Option.some` value related to
`X ∈ˢ Option.{0} A` equals the canonical constructor image at `A` (with `Xh ∈ˢ A` for `some`),
using `paramsBlindIotaG` on `Option.rec` + stored `option_id_eq`. -/
theorem option_canon {M : Model V env} (hL : LawsCore M)
    {p : Program} {os : OptionSchema} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {S : CId → Prop} {Ok' : CId → Levels → Prop}
    (hOT : OptionTypeStored env κ os) (hOF : OptionResFacts env os κ lpsOf)
    {A : V} (hA1 : A ∈ˢ (univ 1 : V)) :
    (∀ {pα : Slot} {X : V},
      RelV M p κ lpsOf S Ok' (.con os.noneCtor [0] [pα] []) X →
      X ∈ˢ app (M.cval (κ os.ind) (fun _ => 0)) A →
      X = app (M.cval (κ os.noneCtor) (fun _ => 0)) A) ∧
    (∀ {pα : Slot} {vh : Value} {X : V},
      RelV M p κ lpsOf S Ok' (.con os.someCtor [0] [pα] [vh]) X →
      X ∈ˢ app (M.cval (κ os.ind) (fun _ => 0)) A →
      ∃ Xh : V, X = app (app (M.cval (κ os.someCtor) (fun _ => 0)) A) Xh ∧
        RelV M p κ lpsOf S Ok' vh Xh ∧ Xh ∈ˢ A) := by
  obtain ⟨ciI, pI, _, hfI, hlpI, htyI⟩ := hOT.ind
  obtain ⟨ciN, pN, _, hfN, hlpN, htyN⟩ := hOT.noneCtor
  obtain ⟨ciS, pS, _, _, hfS, hlpS, htyS⟩ := hOT.someCtor
  obtain ⟨cvN, uN, hfN', hlN', hlpN'⟩ := hOF.noneCtorInfo
  obtain ⟨cvS, uS, hfS', hlS', hlpS'⟩ := hOF.someCtorInfo
  obtain ⟨oc, hOC⟩ := hOF.canon
  rw [hfN] at hfN'; cases hfN'
  rw [hfS] at hfS'; cases hfS'
  simp only [ConstantInfo.toConstantVal, hlN', List.cons.injEq, and_true] at hlpN
  subst hlpN
  simp only [ConstantInfo.toConstantVal, hlS', List.cons.injEq, and_true] at hlpS
  subst hlpS
  obtain ⟨cvr, uM, uA, krlNone, krlSome, m1, m2, m3, m4, m5, mm, ms1, bsNone, bsSome,
    hfRec, hlpRec, hneMA, htyRec, hNoneCtor, hNoneNf, hNoneCmp, hNoneRhs, hNoneLen, hNoneReg,
    hSomeCtor, hSomeNf, hSomeCmp, hSomeRhs, hSomeLen, hSome4, hSomeReg, hmmR, hms1R⟩ := hOC.recStored
  obtain ⟨cvId, pfId, mid1, mid2, mMot, msi, hfId, hlpId, hmMotN, hmsiN, htyId⟩ := hOC.idEq
  let φR : LevelParam → Nat := fun q => if q == uM then 1 else 0
  have hφRM : φR uM = 1 := by simp [φR]
  have hφRA : φR uA = 0 := by simp [φR, hneMA.symm]
  have hreg_of : ∀ pw : PropWhen, pw.holds φR = false → regime φR pw = 1 := fun pw hp => by
    simp [regime, hp]
  let OptA : V := app (M.cval (κ os.ind) (fun _ => 0)) A
  have hOptA1 : OptA ∈ˢ (univ 1 : V) := by
    obtain ⟨Tpi, hTpi, hm⟩ := mem_key M hfI (fun _ => 0) (fun _ => empty)
    rw [htyI] at hTpi
    obtain ⟨B, hB, hmem⟩ := app_mem_den_pi hTpi (by rw [den_sort]; simp [Level.eval]) hm hA1
    have hBe : B = univ 1 := by simpa [Level.eval] using den_sort.mp hB
    rwa [hBe] at hmem
  let MotiveV : V := lamR 1 OptA (fun _ => OptA)
  let NoneV : V := app (M.cval (κ os.noneCtor) (fun _ => 0)) A
  let SomeV : V := lamR 1 A fun a => app (app (M.cval (κ os.someCtor) (fun _ => 0)) A) a
  let idOpt : V → V := fun X => [A, MotiveV, NoneV, SomeV, X].foldl app (M.cval oc.optRec φR)
  have hRecEq : M.cval oc.optRec (Level.substFn (fun _ => 0) cvr.levelParams [.succ .zero, .zero]) =
      M.cval oc.optRec φR :=
    hL.cval_params oc.optRec (.recInfo cvr 4 4 [krlNone, krlSome]) hfRec _ _ fun q hq => by
      simp only [ConstantInfo.toConstantVal, hlpRec, List.mem_cons, List.mem_nil_iff,
        or_false] at hq
      rw [hlpRec]
      rcases hq with rfl | rfl
      · simp [Level.substFn, Level.eval, hφRM]
      · simp [Level.substFn, Level.eval, hneMA, hφRA]
  have hidEq : ∀ {X : V}, X ∈ˢ OptA → idOpt X = X := by
    intro X hX
    let ρ0 : BVarIdx → V := fun _ => empty
    obtain ⟨T0, hT0, hm0⟩ := mem_key M hfId (fun _ => 0) ρ0
    simp only [ConstantInfo.toConstantVal, htyId] at hT0
    obtain ⟨B1, hB1, hm1⟩ := app_mem_den_pi hT0 (by rw [den_sort]; rfl) hm0 hA1
    have hOptD0 : Denotes M.cval env (fun _ => 0) (push A ρ0) (optAppK os κ .zero 0) OptA :=
      .app ((den_const_zero1 hL.cval_params hfI hlpI).mpr rfl) .bvar
    obtain ⟨B2, hB2, hm2⟩ := app_mem_den_pi hB1 hOptD0 hm1 hX
    obtain ⟨⟨v, hv1, hv2⟩, _⟩ := eq_of_inhabited_pt M hOF.eqBasis hB2 hm2
    let ρ2 : BVarIdx → V := push X (push A ρ0)
    have hMotD : Denotes M.cval env (fun _ => 0) ρ2
        (.lam (optAppK os κ .zero 1) (optAppK os κ .zero 2) mMot) MotiveV := by
      have hreg : regime (fun _ => 0) mMot.pw = 1 := by simp [regime, hmMotN]
      refine den_lam.mpr ⟨OptA, fun _ => OptA,
        .app ((den_const_zero1 hL.cval_params hfI hlpI).mpr rfl) .bvar,
        fun _ _ => .app ((den_const_zero1 hL.cval_params hfI hlpI).mpr rfl) .bvar,
        (fun h => by rw [hreg] at h; cases h), by rw [hreg]⟩
    have hNoneD : Denotes M.cval env (fun _ => 0) ρ2 (optNoneAppK os κ .zero 1) NoneV :=
      .app ((den_const_zero1 (p := uN) hL.cval_params hfN
        (show (ConstantInfo.ctorInfo cvN 1 0).toConstantVal.levelParams = [uN] from hlN')).mpr rfl)
        .bvar
    have hSomeD : Denotes M.cval env (fun _ => 0) ρ2
        (.lam (.bvar 1) (optSomeAppK os κ .zero 2 (.bvar 0)) msi) SomeV := by
      have hr : regime (fun _ => 0) msi.pw = 1 := by simp [regime, hmsiN]
      refine den_lam.mpr ⟨A, _, .bvar, fun a _ =>
        .app (.app ((den_const_zero1 (p := uS) hL.cval_params hfS
          (show (ConstantInfo.ctorInfo cvS 1 1).toConstantVal.levelParams = [uS] from hlS')).mpr rfl)
          .bvar) .bvar,
        (fun h => by rw [hr] at h; cases h), by rw [hr]; rfl⟩
    have hRecD : Denotes M.cval env (fun _ => 0) ρ2
        (.const oc.optRec [.succ .zero, .zero]) (M.cval oc.optRec φR) := by
      have hc := Denotes.const (cval := M.cval) (env := env) (φ := fun _ => 0) (ρ := ρ2)
        (us := [.succ .zero, .zero]) hfRec (by simp [ConstantInfo.toConstantVal, hlpRec])
      simpa [ConstantInfo.toConstantVal, hRecEq] using hc
    have hLhsD : Denotes M.cval env (fun _ => 0) ρ2
        (Expr.mkAppN (.const oc.optRec [.succ .zero, .zero])
          [.bvar 1, .lam (optAppK os κ .zero 1) (optAppK os κ .zero 2) mMot,
           optNoneAppK os κ .zero 1,
           .lam (.bvar 1) (optSomeAppK os κ .zero 2 (.bvar 0)) msi, .bvar 0])
        (idOpt X) := by
      simp only [Expr.mkAppN, idOpt, List.foldl_cons, List.foldl_nil]
      exact .app (.app (.app (.app (.app hRecD .bvar) hMotD) hNoneD) hSomeD) .bvar
    exact (Denotes_functional hLhsD hv1).trans (Denotes_functional hv2 .bvar)
  have hNoneMem : NoneV ∈ˢ OptA := by
    obtain ⟨Tpi, hTpi, hm⟩ := mem_key M hfN (fun _ => 0) (fun _ => empty)
    rw [htyN] at hTpi
    obtain ⟨B, hB, hmem⟩ := app_mem_den_pi hTpi (by rw [den_sort]; simp [Level.eval]) hm hA1
    have hB' : Denotes M.cval env (fun _ => 0) (push A (fun _ => empty))
        (.app (.const (κ os.ind) [.param uN]) (.bvar 0)) OptA :=
      .app (den_const_param1_zero hL.cval_params hfI hlpI) .bvar
    rwa [Denotes_functional hB hB'] at hmem
  have hSomeMem : ∀ {a : V}, a ∈ˢ A →
      app (app (M.cval (κ os.someCtor) (fun _ => 0)) A) a ∈ˢ OptA := by
    intro a ha
    obtain ⟨Tpi, hTpi, hm⟩ := mem_key M hfS (fun _ => 0) (fun _ => empty)
    rw [htyS] at hTpi
    obtain ⟨B1, hB1, hm1⟩ := app_mem_den_pi hTpi (by rw [den_sort]; simp [Level.eval]) hm hA1
    obtain ⟨B2, hB2, hm2⟩ := app_mem_den_pi hB1 .bvar hm1 ha
    have hB2' : Denotes M.cval env (fun _ => 0) (push a (push A (fun _ => empty)))
        (.app (.const (κ os.ind) [.param uS]) (.bvar 1)) OptA :=
      .app (den_const_param1_zero hL.cval_params hfI hlpI) (den_bvar.mpr rfl)
    rwa [Denotes_functional hB2 hB2'] at hm2
  have hRecFits : ∀ {X : V}, X ∈ˢ OptA →
      ∃ σ R, Fits M.cval env φR (fun _ => empty) cvr.type [A, MotiveV, NoneV, SomeV, X] σ R := by
    intro X hX
    have hMotApp : ∀ {Y : V}, Y ∈ˢ OptA → app MotiveV Y = OptA :=
      fun hY => app_lamR_pos (by decide) hY
    have hOA : ∀ (i : Nat) (ρ' : BVarIdx → V), ρ' i = A →
        Denotes M.cval env φR ρ' (optAppK os κ (.param uA) i) OptA := fun i ρ' hi =>
      .app (den_const_paramA hL.cval_params hneMA hfI hlpI) (den_bvar.mpr hi.symm)
    have hD1 : Denotes M.cval env φR (push A (fun _ => empty))
        (.forallE (optAppK os κ (.param uA) 0) (.sort (.param uM)) mm)
        (piR 1 OptA (fun _ => univ 1)) := by
      have hr := hreg_of mm.pw hmmR
      refine den_pi.mpr ⟨OptA, fun _ => univ 1, hOA 0 _ rfl,
        fun _ _ => by rw [den_sort]; simp [Level.eval, hφRM],
        (fun h => by rw [hr] at h; cases h), by rw [hr]⟩
    have hD2 : Denotes M.cval env φR (push MotiveV (push A (fun _ => empty)))
        (.app (.bvar 0) (optNoneAppK os κ (.param uA) 1)) (app MotiveV NoneV) :=
      .app .bvar (.app (den_const_paramA hL.cval_params hneMA hfN
        (show (ConstantInfo.ctorInfo cvN 1 0).toConstantVal.levelParams = [uN] from hlN')) .bvar)
    have hD3 : Denotes M.cval env φR (push NoneV (push MotiveV (push A (fun _ => empty))))
        (.forallE (.bvar 2) (.app (.bvar 2) (optSomeAppK os κ (.param uA) 3 (.bvar 0))) ms1)
        (piR 1 A fun a => app MotiveV (app (app (M.cval (κ os.someCtor) (fun _ => 0)) A) a)) := by
      have hr := hreg_of ms1.pw hms1R
      refine den_pi.mpr ⟨A, _, .bvar, fun a _ =>
        .app .bvar (.app (.app (den_const_paramA hL.cval_params hneMA hfS
          (show (ConstantInfo.ctorInfo cvS 1 1).toConstantVal.levelParams = [uS] from hlS')) .bvar)
          .bvar),
        (fun h => by rw [hr] at h; cases h), by rw [hr]; rfl⟩
    have hSomeM3 : SomeV ∈ˢ
        (piR 1 A fun a => app MotiveV (app (app (M.cval (κ os.someCtor) (fun _ => 0)) A) a)) := by
      refine lamR_mem fun a ha => ?_
      rw [hMotApp (hSomeMem ha)]
      exact hSomeMem ha
    refine ⟨push X (push SomeV (push NoneV (push MotiveV (push A (fun _ => empty))))),
      .app (.bvar 3) (.bvar 0), ?_⟩
    rw [htyRec]
    exact .cons (by rw [den_sort]; simp [Level.eval, hφRA]) hA1
      (.cons hD1 (lamR_mem fun _ _ => hOptA1)
        (.cons hD2 (by rw [hMotApp hNoneMem]; exact hNoneMem)
          (.cons hD3 hSomeM3 (.cons (hOA 3 _ rfl) hX .nil))))
  have hpbRec : piBody 4 cvr.type =
      .forallE (optAppK os κ (.param uA) 3) (.app (.bvar 3) (.bvar 0)) m5 := by
    rw [htyRec]; rfl
  have hdomRec : (optAppK os κ (.param uA) 3).getAppFn = .const (κ os.ind) [.param uA] := rfl
  constructor
  · intro pα X hRel hX
    cases hRel with
    | @con _ _ _ _ ψ cvC np nf Ps Fs ρc σc Rc _ hlv hfC hPl hFl hPs hFs hFitC _ =>
      rw [hfN] at hfC; cases hfC
      cases hPs with
      | @cons _ _ A' _ _ hPsNil =>
        cases hPsNil
        cases hFs with
        | nil =>
          have hψ0 : ψ uN = 0 := by
            have h := hlv 0 uN (by rw [hlpN']; rfl)
            simpa using h
          have hCvN : M.cval (κ os.noneCtor) ψ = M.cval (κ os.noneCtor) (fun _ => 0) :=
            hL.cval_params _ _ hfN ψ (fun _ => 0) fun q hq => by
              simp only [ConstantInfo.toConstantVal, hlN', List.mem_singleton] at hq
              subst hq; exact hψ0
          simp only [ConstantInfo.toConstantVal] at htyN
          rw [htyN] at hFitC
          cases hFitC with
          | cons hS' hA' _ =>
            have hA'1 : A' ∈ˢ (univ 1 : V) := by
              rw [den_sort.mp hS'] at hA'
              simpa [Level.eval, hψ0] using hA'
            have hFitK : Fits M.cval env φR (fun _ => empty)
                (cvN.type.instantiateLevelParams cvN.levelParams [.param uA]) [A']
                (push A' (fun _ => empty)) (optAppK os κ (.param uA) 0) := by
              rw [htyN, hlN']
              have hsub : Level.subst [uN] [.param uA] (.param uN) = .param uA := by
                simp [Level.subst, Level.subst.go]
              have hsub1 : Level.subst [uN] [.param uA] (.succ (.param uN)) = .succ (.param uA) := by
                simp [Level.subst, Level.subst.go]
              simp only [Expr.instantiateLevelParams, List.map_cons, List.map_nil, hsub, hsub1]
              exact .cons (by rw [den_sort]; simp [Level.eval, hφRA]) hA'1 .nil
            obtain ⟨σR, RR, hFitR⟩ := hRecFits hX
            have hKK : Denotes M.cval env φR (fun _ => empty) (.const krlNone.ctor [.param uA])
                (M.cval (κ os.noneCtor) (fun _ => 0)) := by
              rw [hNoneCtor]
              exact den_const_paramA hL.cval_params hneMA hfN
                (show (ConstantInfo.ctorInfo cvN 1 0).toConstantVal.levelParams = [uN] from hlN')
            have hMaj : [A, MotiveV, NoneV, SomeV,
                ([A'] ++ []).foldl app (M.cval (κ os.noneCtor) ψ)][4]? =
                some ([A'].foldl app (M.cval (κ os.noneCtor) (fun _ => 0))) := by
              simp [hCvN]
            obtain ⟨_, Y, _, hY, hEqY, _⟩ := paramsBlindIotaG (nP := 1) (nF := 0) M hL.iota_rule
              hfRec (List.mem_cons_self ..) hNoneCmp
              (by rw [hNoneCtor]; exact hfN) hNoneRhs (by omega)
              (fun bm hbm => by rw [hreg_of _ (hNoneReg bm hbm)]; decide)
              hFitR rfl hpbRec hdomRec hKK hFitK rfl hMaj
            have hYe : Y = NoneV := by
              simpa [pushAll, push] using den_bvar.mp hY
            rw [← hidEq hX]
            simpa [idOpt, hYe] using hEqY
  · intro pα vh X hRel hX
    cases hRel with
    | @con _ _ _ _ ψ cvC np nf Ps Fs ρc σc Rc _ hlv hfC hPl hFl hPs hFs hFitC _ =>
      rw [hfS] at hfC; cases hfC
      cases hPs with
      | @cons _ _ A' _ _ hPsNil =>
        cases hPsNil
        cases hFs with
        | @cons _ _ Xh _ hRelH hFsNil =>
          cases hFsNil
          have hψ0 : ψ uS = 0 := by
            have h := hlv 0 uS (by rw [hlpS']; rfl)
            simpa using h
          have hCvS : M.cval (κ os.someCtor) ψ = M.cval (κ os.someCtor) (fun _ => 0) :=
            hL.cval_params _ _ hfS ψ (fun _ => 0) fun q hq => by
              simp only [ConstantInfo.toConstantVal, hlS', List.mem_singleton] at hq
              subst hq; exact hψ0
          simp only [ConstantInfo.toConstantVal] at htyS
          rw [htyS] at hFitC
          cases hFitC with
          | cons hS' hA' hF2 =>
            cases hF2 with
            | cons hA'D hXh' _ =>
              have hA'1 : A' ∈ˢ (univ 1 : V) := by
                rw [den_sort.mp hS'] at hA'
                simpa [Level.eval, hψ0] using hA'
              have hXhA' : Xh ∈ˢ A' := by
                rwa [den_bvar.mp hA'D] at hXh'
              have hFitK : Fits M.cval env φR (fun _ => empty)
                  (cvS.type.instantiateLevelParams cvS.levelParams [.param uA]) [A', Xh]
                  (push Xh (push A' (fun _ => empty))) (optAppK os κ (.param uA) 1) := by
                rw [htyS, hlS']
                have hsub : Level.subst [uS] [.param uA] (.param uS) = .param uA := by
                  simp [Level.subst, Level.subst.go]
                have hsub1 : Level.subst [uS] [.param uA] (.succ (.param uS)) = .succ (.param uA) := by
                  simp [Level.subst, Level.subst.go]
                simp only [Expr.instantiateLevelParams, List.map_cons, List.map_nil, hsub, hsub1]
                exact .cons (by rw [den_sort]; simp [Level.eval, hφRA]) hA'1 (.cons .bvar hXhA' .nil)
              obtain ⟨σR, RR, hFitR⟩ := hRecFits hX
              have hKK : Denotes M.cval env φR (fun _ => empty) (.const krlSome.ctor [.param uA])
                  (M.cval (κ os.someCtor) (fun _ => 0)) := by
                rw [hSomeCtor]
                exact den_const_paramA hL.cval_params hneMA hfS
                  (show (ConstantInfo.ctorInfo cvS 1 1).toConstantVal.levelParams = [uS] from hlS')
              have hMaj : [A, MotiveV, NoneV, SomeV,
                  ([A'] ++ [Xh]).foldl app (M.cval (κ os.someCtor) ψ)][4]? =
                  some ([A', Xh].foldl app (M.cval (κ os.someCtor) (fun _ => 0))) := by
                simp [hCvS]
              obtain ⟨_, Y, _, hY, hEqY, hFitsRule⟩ := paramsBlindIotaG (nP := 1) (nF := 1) M hL.iota_rule
                hfRec (List.mem_cons_of_mem _ (List.mem_cons_self ..)) hSomeCmp
                (by rw [hSomeCtor]; exact hfS) hSomeRhs (by omega)
                (fun bm hbm => by rw [hreg_of _ (hSomeReg bm hbm)]; decide)
                hFitR rfl hpbRec hdomRec hKK hFitK rfl hMaj
              have hRuleF := hFitsRule (.sort .zero)
              rcases bsSome with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, restB⟩⟩⟩⟩⟩
              · simp at hSomeLen
              · simp at hSomeLen
              · simp at hSomeLen
              · simp at hSomeLen
              · simp at hSomeLen
              · cases restB with
                | cons _ _ => simp at hSomeLen
                | nil =>
                  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
                    Option.map_some, Option.some.injEq] at hSome4
                  simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons,
                    List.drop_zero, List.cons_append, List.nil_append, piTele] at hRuleF hY
                  cases hRuleF with
                  | cons _ _ hR1 =>
                    cases hR1 with
                    | cons _ _ hR2 =>
                      cases hR2 with
                      | cons _ _ hR3 =>
                        cases hR3 with
                        | cons _ _ hR4 =>
                          cases hR4 with
                          | cons hD4 hXhA _ =>
                            rw [hSome4] at hD4
                            have hXhMem : Xh ∈ˢ A := by
                              rw [den_bvar.mp hD4] at hXhA
                              simpa [push] using hXhA
                            have hBodyD : Denotes M.cval env φR
                                (pushAll [A, MotiveV, NoneV, SomeV, Xh] (fun _ => empty))
                                (.app (.bvar 1) (.bvar 0)) (app SomeV Xh) := by
                              simp only [pushAll_cons, pushAll_nil]
                              exact .app .bvar .bvar
                            have hYe : Y = app SomeV Xh := Denotes_functional hY hBodyD
                            have hSomeApp : app SomeV Xh =
                                app (app (M.cval (κ os.someCtor) (fun _ => 0)) A) Xh :=
                              app_lamR_pos (by decide) hXhMem
                            refine ⟨Xh, ?_, hRelH, hXhMem⟩
                            rw [← hidEq hX]
                            simpa [idOpt, hYe, hSomeApp] using hEqY

/-- Read a `FoValExtR` list value via `Program.asList?`. -/
private theorem foValExtR_asList? {p : Program} {sch : ExtSchema} {κ : CId → KKey}
    (hNil : p.known.listNil = some sch.list.nilCtor)
    (hCons : p.known.listCons = some sch.list.consCtor) {t : FoTyExt} :
    ∀ {v : Value} {e : KExpr},
      FoValExtR p sch κ (.list t) v e →
      ∃ vs : List Value, p.asList? v = some vs ∧
        ∀ {M : Model V env} {lpsOf : CId → List Nat} {S : CId → Prop} {Ok' : CId → Levels → Prop}
          {φ : LevelParam → Nat} {ρ : BVarIdx → V} {T : V} {Xs : List V},
          (∀ {vh eh Xh}, FoValExtR p sch κ t vh eh → RelV M p κ lpsOf S Ok' vh Xh →
            Xh ∈ˢ T → Denotes M.cval env φ ρ eh Xh) →
          RelVs M p κ lpsOf S Ok' vs Xs → (∀ x ∈ Xs, x ∈ˢ T) →
          Denotes M.cval env φ ρ (t.kexpr sch κ) T →
          (∀ ρ', Denotes M.cval env φ ρ' (.const (κ sch.list.nilCtor) [.zero])
            (M.cval listNilName (fun _ => 0))) →
          (∀ ρ', Denotes M.cval env φ ρ' (.const (κ sch.list.consCtor) [.zero])
            (M.cval listConsName (fun _ => 0))) →
          Denotes M.cval env φ ρ e (listSet M T Xs) := by
  intro v e h
  generalize ht : FoTyExt.list t = ty at h
  induction h with
  | listNil pα =>
    cases ht
    refine ⟨[], by simp [Program.asList?, hNil], ?_⟩
    intro M _ _ _ _ ρ T Xs _ hRvs _ hTD hNilD _
    cases hRvs with
    | nil => exact .app (hNilD ρ) hTD
  | @listCons _ pα vh vt _ _ hvh hvt _ ih =>
    cases ht
    obtain ⟨vs, hvs, hden⟩ := ih rfl
    refine ⟨vh :: vs, by simp [Program.asList?, hCons, hvs], ?_⟩
    intro M _ _ _ _ ρ T Xs hElem hRvs hXsMem hTD hNilD hConsD
    cases hRvs with
    | cons hRelH hRelT =>
      have hHd : Denotes M.cval env _ ρ _ _ := hElem hvh hRelH (hXsMem _ (List.mem_cons_self ..))
      have hTl := hden hElem hRelT (fun x hx => hXsMem x (List.mem_cons_of_mem _ hx)) hTD hNilD hConsD
      exact .app (.app (.app (hConsD ρ) hTD) hHd) hTl
  | nat _ | enum _ _ | word _ _ | optionNone _ | optionSome _ _ | pair _ _ _ _ | byteArray _ _
  | array _ _ =>
    cases ht

private theorem relV_word_denotes {M : Model V env} (hL : LawsCore M)
    {p : Program} {sch : ExtSchema} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {S : CId → Prop} {Ok' : CId → Levels → Prop}
    (hN : NatBasis env) (φ : LevelParam → Nat) (ρ : BVarIdx → V)
    {w : Width} {v : Value} {eo : KExpr} {X : V}
    (hSt : ExtTypeStored p env sch κ S (.word w))
    (hC : ExtResCanon p env sch κ lpsOf S (.word w))
    (hO : FoValExtR p sch κ (.word w) v eo)
    (hRel : RelV M p κ lpsOf S Ok' v X) :
    Denotes M.cval env φ ρ eo X := by
  cases hO with
  | word hn hasW =>
    obtain ⟨tk, ta, kThm, kR, kS, hB, hT, hP, hof⟩ := hC.stored
    have hXeq := tower_canon hL M.proj_law M.graded hN hB hT hP rfl hRel hasW φ
    rw [hXeq]
    exact word_tow_den M hL.nat_accel hC.eqBasis hSt hB hof hn φ ρ

/-- **Output result denotation extraction (`relV_foValExtR_denotes`)**: whenever `v` is related to
`X ∈ˢ Tres` and matches the result-side reading `FoValExtR p sch κ res v eo`, `eo` denotes `X` in
`M`. A word anywhere in the result is read through `Program.asWord?`, whatever its level lists,
parameter slots and proof field. -/
theorem relV_foValExtR_denotes {M : Model V env} (hL : LawsCore M)
    {p : Program} {sch : ExtSchema} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {S : CId → Prop} {Ok' : CId → Levels → Prop}
    (hN : NatBasis env) (φ : LevelParam → Nat) (ρ : BVarIdx → V) :
    ∀ {t : FoTyExt} {v : Value} {eo : KExpr} {X Tres : V},
      ExtTypeStored p env sch κ S t →
      ExtResCanon p env sch κ lpsOf S t →
      FoValExtR p sch κ t v eo →
      RelV M p κ lpsOf S Ok' v X →
      Denotes M.cval env φ ρ (t.kexpr sch κ) Tres →
      X ∈ˢ Tres →
      Denotes M.cval env φ ρ eo X
  | .nat, _, _, X, _, _, _, .nat n, hRel, _, _ => by
    have hF0 := natFacts M hN φ
    rw [relV_lit_eq hL hN φ hRel]
    exact (lit_den M hF0 ρ n _).mpr rfl
  | .enum D, _, _, X, _, hSt, _, .enum (c := c) (i := i) hd hc, hRel, _, _ => by
    obtain ⟨⟨_, _, cs', hd', _, hcs, _⟩, _⟩ := hSt
    rw [hd] at hd'
    injection hd' with hd''
    injection hd'' with _ _ _ _ _ hcsEq
    subst hcsEq
    obtain ⟨_, -, cv, hfc, hlc, _⟩ := hcs i c hc
    cases hRel with
    | @con _ _ _ _ ψ cvC np nf Ps Fs ρc σc Rc _ _ hfc' hPl hFl hPs hFs _ _ =>
      rw [hfc] at hfc'; cases hfc'
      cases hPs; cases hFs
      simp only [List.nil_append, List.foldl_nil]
      rw [hL.cval_params _ _ hfc ψ φ (by simp [ConstantInfo.toConstantVal, hlc])]
      exact (den_const0 hfc (by simp [ConstantInfo.toConstantVal, hlc])).mpr rfl
  | .word w, _, _, X, _, hSt, hC, hO, hRel, _, _ =>
    relV_word_denotes hL hN φ ρ hSt hC hO hRel
  | .option t, _, _, X, Tres, hSt, hC, hO, hRel, hTres, hXmem => by
    obtain ⟨hOT, htSt⟩ := hSt
    obtain ⟨hOF, hCt⟩ := hC
    obtain ⟨T, hTD, hTU⟩ := foTyExt_denotes M hL.cval_params φ htSt
    obtain ⟨ciI, uI, _, hfI, hlI, _⟩ := hOT.ind
    have hTres' : Denotes M.cval env φ ρ (.app (.const (κ sch.opt.ind) [.zero]) (t.kexpr sch κ))
        (app (M.cval (κ sch.opt.ind) (fun _ => 0)) T) :=
      .app ((den_const_zero1 hL.cval_params hfI hlI).mpr rfl) (hTD ρ)
    obtain rfl : Tres = app (M.cval (κ sch.opt.ind) (fun _ => 0)) T :=
      Denotes_functional hTres hTres'
    obtain ⟨hNoneC, hSomeC⟩ := option_canon hL hOT hOF hTU
    cases hO with
    | optionNone pα =>
      obtain ⟨ciN, _, _, hfN, hlN, _⟩ := hOT.noneCtor
      rw [hNoneC hRel hXmem]
      exact .app ((den_const_zero1 hL.cval_params hfN hlN).mpr rfl) (hTD ρ)
    | optionSome pα hv =>
      obtain ⟨ciS, _, _, _, hfS, hlS, _⟩ := hOT.someCtor
      obtain ⟨Xh, rfl, hRelH, hXhMem⟩ := hSomeC hRel hXmem
      have hDh := relV_foValExtR_denotes hL hN φ ρ htSt hCt hv hRelH (hTD ρ) hXhMem
      exact .app (.app ((den_const_zero1 hL.cval_params hfS hlS).mpr rfl) (hTD ρ)) hDh
  | .pair a b, _, _, X, Tres, hSt, hC, .pair pα pβ hva hvb, hRel, hTres, hXmem => by
    obtain ⟨hPT, haSt, hbSt⟩ := hSt
    obtain ⟨hPF, hCa, hCb⟩ := hC
    obtain ⟨Ta, hTaD, hTaU⟩ := foTyExt_denotes M hL.cval_params φ haSt
    obtain ⟨Tb, hTbD, hTbU⟩ := foTyExt_denotes M hL.cval_params φ hbSt
    obtain ⟨ciI, uI, vI, _, _, _, hfI, hlI, _, _⟩ := hPT.ind
    obtain ⟨ciM, uM, vM, _, _, _, _, hfM, hlM, _⟩ := hPT.mkCtor
    have hTres' : Denotes M.cval env φ ρ
        (.app (.app (.const (κ sch.pair.ind) [.zero, .zero]) (a.kexpr sch κ)) (b.kexpr sch κ))
        (app (app (M.cval (κ sch.pair.ind) (fun _ => 0)) Ta) Tb) :=
      .app (.app ((den_const_zero2 hL.cval_params hfI hlI).mpr rfl) (hTaD ρ)) (hTbD ρ)
    obtain rfl : Tres = app (app (M.cval (κ sch.pair.ind) (fun _ => 0)) Ta) Tb :=
      Denotes_functional hTres hTres'
    obtain ⟨Xa, Xb, rfl, hRelA, hRelB, hXaTa, hXbTb⟩ :=
      pair_canon hL hPT hPF hTaU hTbU hRel hXmem
    have hDa := relV_foValExtR_denotes hL hN φ ρ haSt hCa hva hRelA (hTaD ρ) hXaTa
    have hDb := relV_foValExtR_denotes hL hN φ ρ hbSt hCb hvb hRelB (hTbD ρ) hXbTb
    exact .app (.app (.app (.app ((den_const_zero2 hL.cval_params hfM hlM).mpr rfl)
      (hTaD ρ)) (hTbD ρ)) hDa) hDb
  | .list t, _, _, X, Tres, hSt, hC, hO, hRel, hTres, hXmem => by
    obtain ⟨hLT, htSt⟩ := hSt
    obtain ⟨hLF, hCt⟩ := hC
    obtain ⟨lc, hLC⟩ := hLF.canon
    obtain ⟨T, hTD, hTU⟩ := foTyExt_denotes M hL.cval_params φ htSt
    obtain ⟨ciI, _, _, hfI, hlI, _⟩ := hLT.ind
    obtain ⟨ciN, _, _, hfN, hlN, _⟩ := hLT.nilCtor
    obtain ⟨ciK, _, _, _, _, hfK, hlK, _⟩ := hLT.consCtor
    have hTres' : Denotes M.cval env φ ρ (.app (.const (κ sch.list.ind) [.zero]) (t.kexpr sch κ))
        (app (M.cval listName (fun _ => 0)) T) := by
      rw [← hLF.kInd]
      exact .app ((den_const_zero1 hL.cval_params hfI hlI).mpr rfl) (hTD ρ)
    obtain rfl : Tres = app (M.cval listName (fun _ => 0)) T := Denotes_functional hTres hTres'
    obtain ⟨vs, hasL, hDenList⟩ := foValExtR_asList? (V := V) (env := env) hLF.pNil hLF.pCons hO
    obtain ⟨Xs, rfl, hRelVs, hXsMem⟩ :=
      list_canon hL hLF.eqBasis hLF.listBasis hLC hLF.nilPin hLF.consPin hTU hRel hasL hXmem
    exact hDenList
      (fun hvh hRelH hXhMem => relV_foValExtR_denotes hL hN φ ρ htSt hCt hvh hRelH (hTD ρ) hXhMem)
      hRelVs hXsMem (hTD ρ)
      (fun ρ' => by
        have h := (den_const_zero1 (M := M) (φ := φ) (ρ := ρ') hL.cval_params hfN hlN).mpr rfl
        rwa [hLF.kNil] at h ⊢)
      (fun ρ' => by
        have h := (den_const_zero1 (M := M) (φ := φ) (ρ := ρ') hL.cval_params hfK hlK).mpr rfl
        rwa [hLF.kCons] at h ⊢)
  | .byteArray, _, _, X, _, hSt, hC, @FoValExtR.byteArray _ _ _ pα vList eList hList, hRel, _, _ => by
    obtain ⟨hNat, hBA⟩ := hSt
    obtain ⟨ak, lc, hAB, hLC, hPins, hkArrInd, hkArrMk⟩ := hC.arr
    obtain ⟨ciU8, hfU8, hlU8, htyU8⟩ := hBA.u8.ty
    obtain ⟨ciAI, uAI, _, hfAI, hlAI, _⟩ := hBA.arrayInd
    obtain ⟨ciAM, uAM, _, _, hfAM, hlAM, _⟩ := hBA.arrayMk
    obtain ⟨ciBM, mbBM, hfBM, hlBM, htyBM⟩ := hBA.baMk
    obtain ⟨ciN, _, _, hfN, hlN, _⟩ := hBA.list.nilCtor
    obtain ⟨ciK, _, _, _, _, hfK, hlK, _⟩ := hBA.list.consCtor
    obtain ⟨hU8D, hU8U⟩ := const0_mem_univ1 M hfU8 hlU8 htyU8 φ ρ
    cases hRel with
    | @con _ _ _ _ ψ cvC np nf Ps Fs ρc σc Rc _ _ hfC hPl hFl hPs hFs hFitC _ =>
      rw [hfBM] at hfC
      cases hfC
      cases hPs with
      | nil =>
        cases hFs with
        | @cons _ _ XArr _ hRelArr hFsNil =>
          cases hFsNil
          simp only [List.nil_append, List.foldl_cons, List.foldl_nil]
          have hCvBM : M.cval (κ sch.byteArray.mkCtor) ψ = M.cval (κ sch.byteArray.mkCtor) φ :=
            hL.cval_params _ _ hfBM ψ φ (fun q hq => by rw [hlBM] at hq; cases hq)
          rw [hCvBM]
          -- Extract `XArr ∈ˢ Array.{0} UInt8` from `hFitC`
          simp only [ConstantInfo.toConstantVal] at htyBM
          rw [htyBM] at hFitC
          cases hFitC with
          | cons hDomArr hXArrMem _ =>
            have hDomArr' : Denotes M.cval env ψ ρc
                (.app (.const (κ sch.byteArray.arrayInd) [.zero]) (.const (κ (sch.word .w8).ind) []))
                (app (M.cval ak.array (fun _ => 0)) (M.cval (κ (sch.word .w8).ind) φ)) := by
              have hU8eq : M.cval (κ (sch.word .w8).ind) ψ = M.cval (κ (sch.word .w8).ind) φ :=
                hL.cval_params _ _ hfU8 ψ φ (fun q hq => by rw [hlU8] at hq; cases hq)
              have h1 : Denotes M.cval env ψ ρc (.const (κ sch.byteArray.arrayInd) [.zero])
                  (M.cval ak.array (fun _ => 0)) :=
                (den_const_zero1 (M := M) (φ := ψ) (ρ := ρc) hL.cval_params hfAI hlAI).mpr
                  (by rw [hkArrInd])
              exact .app h1 (by rw [← hU8eq]; exact (den_const0 hfU8 hlU8).mpr rfl)
            rw [Denotes_functional hDomArr hDomArr'] at hXArrMem
            obtain ⟨vs, hasL, hDenList⟩ := foValExtR_asList? (V := V) (env := env) hC.list.pNil hC.list.pCons hList
            have hasArr : p.asArray? (.con sch.byteArray.arrayMkCtor [0] [pα] [vList]) = some vs := by
              simp [Program.asArray?, hC.pArrMk, hasL]
            obtain ⟨Xs, hXArrEq, hRelVs, hXsMem⟩ :=
              array_canon hL hC.list.eqBasis hC.list.listBasis hAB hLC hPins hU8U hRelArr hasArr hXArrMem
            have hListDen : Denotes M.cval env φ ρ eList
                (listSet M (M.cval (κ (sch.word .w8).ind) φ) Xs) :=
              hDenList
                (fun hvh hRelH _ =>
                  relV_word_denotes hL hN φ ρ ⟨hNat, hBA.u8⟩ hC.w8 hvh hRelH)
                hRelVs hXsMem hU8D
                (fun ρ' => by
                  have h := (den_const_zero1 (M := M) (φ := φ) (ρ := ρ') hL.cval_params hfN hlN).mpr rfl
                  rwa [hC.list.kNil] at h ⊢)
                (fun ρ' => by
                  have h := (den_const_zero1 (M := M) (φ := φ) (ρ := ρ') hL.cval_params hfK hlK).mpr rfl
                  rwa [hC.list.kCons] at h ⊢)
            rw [hXArrEq, arraySet]
            have hArrMkD : Denotes M.cval env φ ρ
                (.const (κ sch.byteArray.arrayMkCtor) [.zero]) (M.cval ak.arrayMk (fun _ => 0)) :=
              (den_const_zero1 (M := M) (φ := φ) (ρ := ρ) hL.cval_params hfAM hlAM).mpr
                (by rw [hkArrMk])
            exact .app ((den_const0 hfBM hlBM).mpr rfl) (.app (.app hArrMkD hU8D) hListDen)
  | .array t, _, _, X, Tres, hSt, hC, @FoValExtR.array _ _ _ _ pα vList eList hList, hRel, hTres,
      hXmem => by
    obtain ⟨hAT, htSt⟩ := hSt
    obtain ⟨hAF, hCt⟩ := hC
    obtain ⟨ak, lc, hAB, hLC, hPins, hkArrInd, hkArrMk⟩ := hAF.arr
    obtain ⟨T, hTD, hTU⟩ := foTyExt_denotes M hL.cval_params φ htSt
    obtain ⟨ciAI, _, _, hfAI, hlAI, _⟩ := hAT.arrayInd
    obtain ⟨ciAM, _, _, _, hfAM, hlAM, _⟩ := hAT.arrayMk
    obtain ⟨ciN, _, _, hfN, hlN, _⟩ := hAT.list.nilCtor
    obtain ⟨ciK, _, _, _, _, hfK, hlK, _⟩ := hAT.list.consCtor
    have hTres' : Denotes M.cval env φ ρ
        (.app (.const (κ sch.byteArray.arrayInd) [.zero]) (t.kexpr sch κ))
        (app (M.cval ak.array (fun _ => 0)) T) := by
      rw [← hkArrInd]
      exact .app ((den_const_zero1 hL.cval_params hfAI hlAI).mpr rfl) (hTD ρ)
    obtain rfl : Tres = app (M.cval ak.array (fun _ => 0)) T := Denotes_functional hTres hTres'
    obtain ⟨vs, hasL, hDenList⟩ :=
      foValExtR_asList? (V := V) (env := env) hAF.list.pNil hAF.list.pCons hList
    have hasArr : p.asArray? (.con sch.byteArray.arrayMkCtor [0] [pα] [vList]) = some vs := by
      simp [Program.asArray?, hAF.pArrMk, hasL]
    obtain ⟨Xs, hXEq, hRelVs, hXsMem⟩ :=
      array_canon hL hAF.list.eqBasis hAF.list.listBasis hAB hLC hPins hTU hRel hasArr hXmem
    have hListDen : Denotes M.cval env φ ρ eList (listSet M T Xs) :=
      hDenList
        (fun hvh hRelH hXhMem => relV_foValExtR_denotes hL hN φ ρ htSt hCt hvh hRelH (hTD ρ) hXhMem)
        hRelVs hXsMem (hTD ρ)
        (fun ρ' => by
          have h := (den_const_zero1 (M := M) (φ := φ) (ρ := ρ') hL.cval_params hfN hlN).mpr rfl
          rwa [hAF.list.kNil] at h ⊢)
        (fun ρ' => by
          have h := (den_const_zero1 (M := M) (φ := φ) (ρ := ρ') hL.cval_params hfK hlK).mpr rfl
          rwa [hAF.list.kCons] at h ⊢)
    rw [hXEq, arraySet]
    have hArrMkD : Denotes M.cval env φ ρ
        (.const (κ sch.byteArray.arrayMkCtor) [.zero]) (M.cval ak.arrayMk (fun _ => 0)) :=
      (den_const_zero1 (M := M) (φ := φ) (ρ := ρ) hL.cval_params hfAM hlAM).mpr
        (by rw [hkArrMk])
    exact .app (.app hArrMkD (hTD ρ)) hListDen

/-- **Output result denotation extraction (`relV_foValExt_denotes`)**: whenever `v` is related to
`X ∈ˢ Tres` and matches `FoValExt p sch κ res v eo`, `eo` denotes `X` in `M`. -/
theorem relV_foValExt_denotes {M : Model V env} (hL : LawsCore M)
    {p : Program} {sch : ExtSchema} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {S : CId → Prop} {Ok' : CId → Levels → Prop}
    (hN : NatBasis env) (φ : LevelParam → Nat) (ρ : BVarIdx → V)
    {t : FoTyExt} {v : Value} {eo : KExpr} {X Tres : V}
    (hSt : ExtTypeStored p env sch κ S t)
    (hC : ExtResCanon p env sch κ lpsOf S t)
    (hO : FoValExt p sch κ t v eo)
    (hRel : RelV M p κ lpsOf S Ok' v X)
    (hTres : Denotes M.cval env φ ρ (t.kexpr sch κ) Tres)
    (hX : X ∈ˢ Tres) :
    Denotes M.cval env φ ρ eo X :=
  relV_foValExtR_denotes hL hN φ ρ hSt hC hO.toR hRel hTres hX

/-! ### Core and checked extended root soundness theorems (`rootSoundExt_of_check`) -/

/-- **Core extended root soundness from the faithfulness facts and the `Nat` basis alone**
(`rootSoundExt_coreFaith`): the two parts of `GroundFactsWithK` the proof reads, so that a check
that establishes `FaithWithK` and `NatBasis` without a whole `GroundFactsWithK` (the Route M
array check) reaches the extended result types. -/
theorem rootSoundExt_coreFaith {M : Model V env} (hL : LawsCore M)
    {p : Program} {sch : ExtSchema} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {ann : IxCC.Src.Relevance.Ann} {Sl : List CId} {root : CId}
    {args : List FoTyExt} {res : FoTyExt} {R Wd : Prop} {Kd : CId → Prop}
    (hfaith : FaithWithK R Wd Kd p env κ lpsOf (· ∈ Sl)) (hN : NatBasis env)
    (hR : RootFactsExt p env sch κ ann (· ∈ Sl) root args res)
    {Ok' : CId → Levels → Prop} (hAllK : ∀ k, AllP M p κ lpsOf (· ∈ Sl) Ok' k)
    (hOkR : Ok' root [])
    (hArgC : ∀ t ∈ args, ExtArgCtorOk p env sch κ lpsOf (· ∈ Sl) Ok' t)
    (hResC : ExtResCanon p env sch κ lpsOf (· ∈ Sl) res)
    {k : Nat} {xs : List Value} {es : List KExpr} {v : Value} {eo : KExpr}
    (hA : FoArgsExt p sch κ args xs es)
    (hPS : ExtArgsSlotsOk sch κ args xs)
    (hrun : IxCC.Src.run p k root xs = .ok v)
    (hO : FoValExtR p sch κ res v eo)
    (φ : LevelParam → Nat) (ρ : BVarIdx → V) (X : V)
    (hX : Denotes M.cval env φ ρ (Expr.mkAppN (.const (κ root) []) es) X) :
    Denotes M.cval env φ ρ eo X := by
  have hAll := hAllK k
  obtain ⟨ci, hfr, hlr, htr⟩ := hR.stored
  -- δ on the root
  rw [IxCC.Src.run_eq] at hrun
  obtain ⟨f, hf, happ⟩ := IxCC.Sem.Result.bind_eq_ok_iff.mp hrun
  obtain ⟨ci2, hf2, hlps⟩ := hfaith.stored root hR.mem
  rw [hfr] at hf2
  cases hf2
  have hlv : LvAt φ (lpsOf root) [] := by rw [← hlps, hlr]; intro i q h; simp at h
  have hrelf := hAll.evalConst [] root f φ hf hR.mem hOkR hlv
  -- Arguments: `RelSlots` + `Fits` across all 7 `FoTyExt` shapes
  obtain ⟨F, Es, hFd, hEs, rfl⟩ := (den_mkAppN es).mp hX
  obtain rfl : F = M.cval (κ root) φ := (den_const0 hfr hlr).mp hFd
  have hargs : ∀ {ts : List FoTyExt} {xs : List Value} {es : List KExpr} {Es : List V},
      FoArgsExt p sch κ ts xs es →
      (∀ t ∈ ts, ExtTypeStored p env sch κ (· ∈ Sl) t) →
      (∀ t ∈ ts, ExtArgCtorOk p env sch κ lpsOf (· ∈ Sl) Ok' t) →
      ExtArgsSlotsOk sch κ ts xs →
      DenotesList M.cval env φ ρ es Es →
      RelSlots M p κ lpsOf (· ∈ Sl) Ok' (xs.map .val) Es ∧
        ∀ (E : BVarIdx → V), Fits M.cval env φ E
          (piTele (ts.map fun t => (t.kexpr sch κ, { pw := PropWhen.never })) (res.kexpr sch κ)) Es
          (pushAll Es E) (res.kexpr sch κ) := by
    intro ts xs es Es hA' hSts hCs hPS' hEs'
    induction hA' generalizing Es with
    | nil => cases hEs'; exact ⟨.nil, fun E => by rw [pushAll_nil]; exact .nil⟩
    | @cons t ts x xs e es hv _ ih =>
      cases hEs' with
      | @cons _ _ Y Ys hY hYs =>
        have htSt := hSts t (List.mem_cons_self ..)
        have htC := hCs t (List.mem_cons_self ..)
        obtain ⟨ih1, ih2⟩ := ih
          (fun t' ht' => hSts t' (List.mem_cons_of_mem _ ht'))
          (fun t' ht' => hCs t' (List.mem_cons_of_mem _ ht'))
          hPS'.2 hYs
        have hRelY : RelV M p κ lpsOf (· ∈ Sl) Ok' x Y :=
          foValExt_relV hL hfaith hN φ ρ htSt htC hv hPS'.1 hY
        obtain ⟨T, hTD, _⟩ := foTyExt_denotes M hL.cval_params φ htSt
        obtain ⟨Y', T', hY'D, hT'D, hY'Mem⟩ := foValExt_denotes M hL.cval_params φ ρ htSt hv
        have hYeq : Y' = Y := Denotes_functional hY'D hY
        have hTeq : T' = T := Denotes_functional hT'D (hTD ρ)
        rw [hYeq, hTeq] at hY'Mem
        refine ⟨.cons (.val hRelY) ih1, fun E => ?_⟩
        have h2 := ih2 (push Y E)
        rw [← pushAll_cons] at h2
        exact .cons (hTD E) hY'Mem (by simpa using h2)
  obtain ⟨hrelEs, hfitEs⟩ := hargs hA hR.argTypes hArgC hPS hEs
  -- Application chain + result membership in `Tres`
  obtain ⟨TT, hTT, hmem⟩ := mem_key M hfr φ ρ
  rw [htr] at hTT
  have hchain : AppChain (M.cval (κ root) φ) Es :=
    appChain_of_fits _ _ hTT hmem (hfitEs ρ) (by
      have := denotesList_length hEs
      have hl := (foArgsExt_length hA).2
      simp; omega) (fun b hb => by
        simp only [List.mem_map] at hb
        obtain ⟨_, _, rfl⟩ := hb
        simp [regime])
  have hrelv := hAll.applyAll f (xs.map .val) v _ Es happ hrelf hrelEs hchain
  obtain ⟨Tres, hTresD, hXmem⟩ := fits_app_mem (hfitEs ρ) hTT hmem
  obtain ⟨Tres0, hTres0D, _⟩ := foTyExt_denotes M hL.cval_params φ hR.resType
  obtain rfl : Tres = Tres0 := Denotes_functional hTresD (hTres0D (pushAll Es ρ))
  exact relV_foValExtR_denotes hL hN φ ρ hR.resType hResC hO hrelv (hTres0D ρ) hXmem

/-- **Core extended root soundness (`rootSoundExt_coreWK`)**: generalizes `Root.rootSound_coreWK`
from `FoTy` (`{Nat, Enum}`) to all 7 `FoTyExt` shapes (`nat`, `enum`, `word`, `option`, `pair`,
`list`, `byteArray`). -/
theorem rootSoundExt_coreWK {M : Model V env} (hL : LawsCore M)
    {p : Program} {sch : ExtSchema} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {ann : IxCC.Src.Relevance.Ann} {Sl : List CId} {root : CId}
    {args : List FoTyExt} {res : FoTyExt} {R Wd : Prop} {Kd : CId → Prop}
    (hG : GroundFactsWithK R Wd Kd p env κ lpsOf ann (· ∈ Sl))
    (hR : RootFactsExt p env sch κ ann (· ∈ Sl) root args res)
    {Ok' : CId → Levels → Prop} (hAllK : ∀ k, AllP M p κ lpsOf (· ∈ Sl) Ok' k)
    (hOkR : Ok' root [])
    (hArgC : ∀ t ∈ args, ExtArgCtorOk p env sch κ lpsOf (· ∈ Sl) Ok' t)
    (hResC : ExtResCanon p env sch κ lpsOf (· ∈ Sl) res)
    {k : Nat} {xs : List Value} {es : List KExpr} {v : Value} {eo : KExpr}
    (hA : FoArgsExt p sch κ args xs es)
    (hPS : ExtArgsSlotsOk sch κ args xs)
    (hrun : IxCC.Src.run p k root xs = .ok v)
    (hO : FoValExtR p sch κ res v eo)
    (φ : LevelParam → Nat) (ρ : BVarIdx → V) (X : V)
    (hX : Denotes M.cval env φ ρ (Expr.mkAppN (.const (κ root) []) es) X) :
    Denotes M.cval env φ ρ eo X :=
  rootSoundExt_coreFaith hL hG.faith hG.natBasis hR hAllK hOkR hArgC hResC hA hPS hrun hO φ ρ X hX

/-- **Checked extended root soundness directly over `env` (`rootSoundExtR_678AGWPP_of_check`)**,
combining `groundCheckWPP`, `noCanonAB`, `litDefsB`, `instCheckB`, `headRegimeSB`, `rootCheckExt`,
`foArgsExtB`, read at the result through `FoValExtR`. -/
theorem rootSoundExtR_678AGWPP_of_check {M : Model V env}
    {p : Program} {sch : ExtSchema} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {ann : IxCC.Src.Relevance.Ann} {Sl : List CId} {root : CId}
    {args : List FoTyExt} {res : FoTyExt} {Inst : List (CId × Levels)}
    (hchk : groundCheckWPP p env κ lpsOf ann Sl = true)
    (hnc : noCanonAB p env κ Sl = true)
    (hld : litDefsB env = true)
    (hinst : instCheckB p env κ lpsOf [root] Inst = true)
    (hhr : headRegimeSB p env κ lpsOf ann Sl = true)
    (hrc : rootCheckExt p env sch κ Sl ann root args res = true)
    (hArgC : ∀ t ∈ args, ExtArgCtorOk p env sch κ lpsOf (· ∈ Sl)
      (fun c ls => Ok p ann c ls ∧ (c, ls) ∈ Inst) t)
    (hResC : ExtResCanon p env sch κ lpsOf (· ∈ Sl) res)
    {k : Nat} {xs : List Value} {es : List KExpr} {v : Value} {eo : KExpr}
    (hA : foArgsExtB p sch κ args xs es = true)
    (hPS : ExtArgsSlotsOk sch κ args xs)
    (hrun : IxCC.Src.run p k root xs = .ok v)
    (hO : FoValExtR p sch κ res v eo)
    (φ : LevelParam → Nat) (ρ : BVarIdx → V) (X : V)
    (hX : Denotes M.cval env φ ρ (Expr.mkAppN (.const (κ root) []) es) X) :
    Denotes M.cval env φ ρ eo X := by
  obtain ⟨hseeds, hI, hU⟩ := instFacts_of_check hinst
  have hwp := groundCheckWP_of_WPP hchk
  have hG := groundFactsWP_of_check hwp
  have hC := caseFactsReadP_of_checkWP hwp
  have hPU := punitPropFacts_of_checkWPP hchk
  have hNC := noCanonA_of_check hnc
  have hLD := litDefs_of_check hld
  have hH := headRegimeS_of_sansK (sansK_of_checkWP hwp) hhr
  have hR := rootFactsExt_of_check hrc
  have hLN := lawsNoCanon_of_model M hLD
  exact rootSoundExt_coreWK hLN.core hG hR
    (allPK (fundHypsK_of_instWPP hLN.core (.inr hNC.recs) hG
      (sitesOk_of_headRegime M.defn_value M.graded hH) hI hU
      (caseFires_of_instWP hLN.defn_value hLN.iota_rule hLN.cval_params hG.faith hG.natBasis hC
        hNC hU)
      (caseSubFires_of_instWPP hLN.defn_value hLN.iota_rule hLN.cval_params hG.faith hC hNC hPU)
      (wordFires_of_facts hLN.core M.proj_law M.graded hG.natBasis hG.faith.words)
      (strFacts_of_noE9B (noE9_of_sansK (sansK_of_checkWP hwp)))))
    ⟨hR.ok, hseeds root (List.mem_singleton_self _)⟩
    hArgC hResC (foArgsExt_of_check hA) hPS hrun hO φ ρ X hX

/-- **Extended root soundness theorem (`rootSoundExtR_of_check`, S1-07)** on `selEnv`:
combining `groundCheckWPP`, `noCanonAB`, `litDefsB`, `instCheckB`, `headRegimeSB`, `rootCheckExt`,
`foArgsExtB` on `selEnv p env κ Sl`, proves that whenever `Src.run p k root xs = .ok v`
and `v` matches a `FoValExtR` `eo` at the root's `FoTyExt` return type `res`,
`Denotes M.cval env φ ρ (mkAppN (.const (κ root) []) es) X → Denotes M.cval env φ ρ eo X`
directly in every `Ix.Kernel.Model V env`. -/
theorem rootSoundExtR_of_check {M : Model V env}
    {p : Program} {sch : ExtSchema} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {ann : IxCC.Src.Relevance.Ann} {Sl : List CId} {root : CId}
    {args : List FoTyExt} {res : FoTyExt} {Inst : List (CId × Levels)}
    (hchk : groundCheckWPP p (selEnv p env κ Sl) κ lpsOf ann Sl = true)
    (hnc : noCanonAB p (selEnv p env κ Sl) κ Sl = true)
    (hld : litDefsB (selEnv p env κ Sl) = true)
    (hinst : instCheckB p (selEnv p env κ Sl) κ lpsOf [root] Inst = true)
    (hhr : headRegimeSB p (selEnv p env κ Sl) κ lpsOf ann Sl = true)
    (hrc : rootCheckExt p (selEnv p env κ Sl) sch κ Sl ann root args res = true)
    (hArgC : ∀ t ∈ args, ExtArgCtorOk p (selEnv p env κ Sl) sch κ lpsOf (· ∈ Sl)
      (fun c ls => Ok p ann c ls ∧ (c, ls) ∈ Inst) t)
    (hResC : ExtResCanon p (selEnv p env κ Sl) sch κ lpsOf (· ∈ Sl) res)
    {k : Nat} {xs : List Value} {es : List KExpr} {v : Value} {eo : KExpr}
    (hA : foArgsExtB p sch κ args xs es = true)
    (hPS : ExtArgsSlotsOk sch κ args xs)
    (hrun : IxCC.Src.run p k root xs = .ok v)
    (hO : FoValExtR p sch κ res v eo)
    (φ : LevelParam → Nat) (ρ : BVarIdx → V) (X : V)
    (hX : Denotes M.cval env φ ρ (Expr.mkAppN (.const (κ root) []) es) X) :
    Denotes M.cval env φ ρ eo X := by
  have hS := selRetype_selEnv p env κ Sl
  obtain ⟨M', hc⟩ := model_selRetype M hS
  have hden := denotes_selRetype hS M.cval φ
  have h := rootSoundExtR_678AGWPP_of_check (M := M') hchk hnc hld hinst hhr hrc hArgC hResC
    hA hPS hrun hO φ ρ X (by rw [hc, hden]; exact hX)
  rw [hc, hden] at h
  exact h

/-- **Checked extended root soundness directly over `env` (`rootSoundExt_678AGWPP_of_check`)**,
combining `groundCheckWPP`, `noCanonAB`, `litDefsB`, `instCheckB`, `headRegimeSB`, `rootCheckExt`,
`foArgsExtB`, and `foValExtB`. -/
theorem rootSoundExt_678AGWPP_of_check {M : Model V env}
    {p : Program} {sch : ExtSchema} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {ann : IxCC.Src.Relevance.Ann} {Sl : List CId} {root : CId}
    {args : List FoTyExt} {res : FoTyExt} {Inst : List (CId × Levels)}
    (hchk : groundCheckWPP p env κ lpsOf ann Sl = true)
    (hnc : noCanonAB p env κ Sl = true)
    (hld : litDefsB env = true)
    (hinst : instCheckB p env κ lpsOf [root] Inst = true)
    (hhr : headRegimeSB p env κ lpsOf ann Sl = true)
    (hrc : rootCheckExt p env sch κ Sl ann root args res = true)
    (hArgC : ∀ t ∈ args, ExtArgCtorOk p env sch κ lpsOf (· ∈ Sl)
      (fun c ls => Ok p ann c ls ∧ (c, ls) ∈ Inst) t)
    (hResC : ExtResCanon p env sch κ lpsOf (· ∈ Sl) res)
    {k : Nat} {xs : List Value} {es : List KExpr} {v : Value} {eo : KExpr}
    (hA : foArgsExtB p sch κ args xs es = true)
    (hPS : ExtArgsSlotsOk sch κ args xs)
    (hrun : IxCC.Src.run p k root xs = .ok v)
    (hO : foValExtB p sch κ res v eo = true)
    (φ : LevelParam → Nat) (ρ : BVarIdx → V) (X : V)
    (hX : Denotes M.cval env φ ρ (Expr.mkAppN (.const (κ root) []) es) X) :
    Denotes M.cval env φ ρ eo X :=
  rootSoundExtR_678AGWPP_of_check hchk hnc hld hinst hhr hrc hArgC hResC hA hPS hrun
    (foValExt_of_check hO).toR φ ρ X hX

/-- **Extended root soundness theorem (`rootSoundExt_of_check`, S1-07)** on `selEnv`:
combining `groundCheckWPP`, `noCanonAB`, `litDefsB`, `instCheckB`, `headRegimeSB`, `rootCheckExt`,
`foArgsExtB`, and `foValExtB` on `selEnv p env κ Sl`, proves that whenever `Src.run p k root xs = .ok v`
and `v` matches a `FoValExt` `eo` at the root's `FoTyExt` return type `res`,
`Denotes M.cval env φ ρ (mkAppN (.const (κ root) []) es) X → Denotes M.cval env φ ρ eo X`
directly in every `Ix.Kernel.Model V env`. -/
theorem rootSoundExt_of_check {M : Model V env}
    {p : Program} {sch : ExtSchema} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {ann : IxCC.Src.Relevance.Ann} {Sl : List CId} {root : CId}
    {args : List FoTyExt} {res : FoTyExt} {Inst : List (CId × Levels)}
    (hchk : groundCheckWPP p (selEnv p env κ Sl) κ lpsOf ann Sl = true)
    (hnc : noCanonAB p (selEnv p env κ Sl) κ Sl = true)
    (hld : litDefsB (selEnv p env κ Sl) = true)
    (hinst : instCheckB p (selEnv p env κ Sl) κ lpsOf [root] Inst = true)
    (hhr : headRegimeSB p (selEnv p env κ Sl) κ lpsOf ann Sl = true)
    (hrc : rootCheckExt p (selEnv p env κ Sl) sch κ Sl ann root args res = true)
    (hArgC : ∀ t ∈ args, ExtArgCtorOk p (selEnv p env κ Sl) sch κ lpsOf (· ∈ Sl)
      (fun c ls => Ok p ann c ls ∧ (c, ls) ∈ Inst) t)
    (hResC : ExtResCanon p (selEnv p env κ Sl) sch κ lpsOf (· ∈ Sl) res)
    {k : Nat} {xs : List Value} {es : List KExpr} {v : Value} {eo : KExpr}
    (hA : foArgsExtB p sch κ args xs es = true)
    (hPS : ExtArgsSlotsOk sch κ args xs)
    (hrun : IxCC.Src.run p k root xs = .ok v)
    (hO : foValExtB p sch κ res v eo = true)
    (φ : LevelParam → Nat) (ρ : BVarIdx → V) (X : V)
    (hX : Denotes M.cval env φ ρ (Expr.mkAppN (.const (κ root) []) es) X) :
    Denotes M.cval env φ ρ eo X :=
  rootSoundExtR_of_check hchk hnc hld hinst hhr hrc hArgC hResC hA hPS hrun
    (foValExt_of_check hO).toR φ ρ X hX

/-- Zero-extra-hypothesis specialization of `rootSoundExt_of_check` when all argument and return
types are `Nat` or field-less enumerations (`FoTy.toExt`), matching `PcProp.rootSound_678AGpWPP_of_check`
with no `ResultTag` obligation (since `FoValExt` carries the exact constructor `CId`). -/
theorem rootSoundExt_natEnum_of_check {M : Model V env}
    {p : Program} {sch : ExtSchema} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {ann : IxCC.Src.Relevance.Ann} {Sl : List CId} {root : CId}
    {args : List FoTy} {res : FoTy} {Inst : List (CId × Levels)}
    (hchk : groundCheckWPP p (selEnv p env κ Sl) κ lpsOf ann Sl = true)
    (hnc : noCanonAB p (selEnv p env κ Sl) κ Sl = true)
    (hld : litDefsB (selEnv p env κ Sl) = true)
    (hinst : instCheckB p (selEnv p env κ Sl) κ lpsOf [root] Inst = true)
    (hhr : headRegimeSB p (selEnv p env κ Sl) κ lpsOf ann Sl = true)
    (hrc : rootCheckExt p (selEnv p env κ Sl) sch κ Sl ann root (args.map FoTy.toExt) res.toExt = true)
    {k : Nat} {xs : List Value} {es : List KExpr} {v : Value} {eo : KExpr}
    (hA : foArgsExtB p sch κ (args.map FoTy.toExt) xs es = true)
    (hrun : IxCC.Src.run p k root xs = .ok v)
    (hO : foValExtB p sch κ res.toExt v eo = true)
    (φ : LevelParam → Nat) (ρ : BVarIdx → V) (X : V)
    (hX : Denotes M.cval env φ ρ (Expr.mkAppN (.const (κ root) []) es) X) :
    Denotes M.cval env φ ρ eo X := by
  have hArgC : ∀ t ∈ args.map FoTy.toExt,
      ExtArgCtorOk p (selEnv p env κ Sl) sch κ lpsOf (· ∈ Sl)
        (fun c ls => Ok p ann c ls ∧ (c, ls) ∈ Inst) t := by
    intro t ht
    obtain ⟨t0, _, rfl⟩ := List.mem_map.mp ht
    cases t0 <;> trivial
  have hResC : ExtResCanon p (selEnv p env κ Sl) sch κ lpsOf (· ∈ Sl) res.toExt := by
    cases res <;> trivial
  have hPS : ExtArgsSlotsOk sch κ (args.map FoTy.toExt) xs := by
    have go : ∀ (ts : List FoTy) (ys : List Value), ys.length = ts.length →
        ExtArgsSlotsOk sch κ (ts.map FoTy.toExt) ys := by
      intro ts
      induction ts with
      | nil =>
        intro ys hlen
        cases ys with
        | nil => trivial
        | cons _ _ => simp at hlen
      | cons t0 ts0 ih =>
        intro ys hlen
        cases ys with
        | nil => simp at hlen
        | cons y ys0 =>
          refine ⟨?_, ih ys0 (by simpa using hlen)⟩
          cases t0 <;> simp [FoTy.toExt, ExtValSlotsOk]
    exact go args xs (by simpa using (foArgsExt_length (foArgsExt_of_check hA)).1)
  exact rootSoundExt_of_check hchk hnc hld hinst hhr hrc hArgC hResC hA hPS hrun hO φ ρ X hX

end RootSoundExt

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

/-- info: 'IxCC.Grounding.rootSoundExt_coreFaith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.rootSoundExt_coreFaith

/-- info: 'IxCC.Grounding.rootSoundExt_coreWK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.rootSoundExt_coreWK

/-- info: 'IxCC.Grounding.rootSoundExt_678AGWPP_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.rootSoundExt_678AGWPP_of_check

/-- info: 'IxCC.Grounding.rootSoundExt_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.rootSoundExt_of_check

/-- info: 'IxCC.Grounding.rootSoundExt_natEnum_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.rootSoundExt_natEnum_of_check

/-- info: 'IxCC.Grounding.relV_foValExtR_denotes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.relV_foValExtR_denotes

/-- info: 'IxCC.Grounding.rootSoundExtR_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.rootSoundExtR_of_check

end IxCC.Grounding

module

public import IxCK.Kernel.Core

@[expose] public section

/-!
# `FEnv`: the environment with a name index

The spec environment together with a name index whose lookup function
agrees with `Env.find?`, built once per top-level entry call, plus the
`Env`-guard twins that read through it (`natLitSupportedF`,
`strLitSupportedF`, `natOpGuardF`, `natOpStoredF`).

**Representation-free.**  Nothing here mentions an expression
representation: `FEnv` indexes `ConstantInfo`s by `Name`, and the four
guards ask only about the constants an environment holds.  Both
executable cores read the environment through it, and the F-mirror
agreement (`IxCK/Kernel/Verify/EnvBound.lean`) is stated about it.

It lived in `IxCK/Kernel/CoreI.lean` until the interned
removal, which is why the `F` suffix on the guards reads as "through
the index" and not as "of the interned core".
-/

namespace Ix.Kernel
/-! ## The indexed environment -/

/-- The spec environment together with a name index whose lookup function
agrees with `Env.find?` (built once per top-level entry call).

Every index entry carries its **installation counter** — the number of
constants installed before it, i.e. its position counted from the bottom
of `env.consts` — and the environment carries a **visibility bound**,
`visibleBelow`: `find?` returns `none` for an entry whose counter is at
or above the bound, so a single `FEnv` value answers lookups against any
*prefix* of itself at `O(1)` (task #108; a field comparison on the entry
— never a filtered copy or a second environment value).  `visibleBelow`
doubles as the next counter to hand out, so on the ordinary
install-and-check path it is exactly `env.consts.length` and nothing is
ever hidden (`mkFEnv_find?`); lowering it to `k` is the prefix view of
the first `k` installed constants (`mkFEnv_find?_visibleBelow`,
`IxCK/Kernel/Verify/EnvBound.lean`). -/
structure FEnv (md : Mode) where
  env : Env md
  idx : Std.HashMap (Key md) (Nat × ConstantInfo md)
  /-- Entries with counter `< visibleBelow` are visible; also the next
  counter `push` hands out. -/
  visibleBelow : Nat

/-- The index build, from the back: the newest (front) constant is
inserted last and wins, exactly as `List.find?` takes the first match —
so the agreement with `Env.find?` is unconditional (no freshness
assumption).  The `Nat` component is the running counter, so the build
stays linear (the tail's length is returned, not recomputed). -/
def mkFEnvGo : List (ConstantInfo md) → Nat × Std.HashMap (Key md) (Nat × ConstantInfo md)
  | [] => (0, ∅)
  | ci :: cs =>
    let p := mkFEnvGo cs
    (p.1 + 1, p.2.insert ci.name (p.1, ci))

/-- `mkFEnvGo`'s executed form: the same inserts in the same order, by a
loop over the reversed list, so the build takes no native stack per
constant (the recursion kept one frame per installed constant, about
170 B: an index of Init+Std's 98,000 constants overflowed a 16 MiB
stack). Swapped in by `@[csimp]`. -/
@[specialize md] def mkFEnvGoFast (cs : List (ConstantInfo md)) :
    Nat × Std.HashMap (Key md) (Nat × ConstantInfo md) :=
  cs.reverse.foldl (fun p ci => (p.1 + 1, p.2.insert ci.name (p.1, ci))) (0, ∅)

theorem mkFEnvGo_eq_foldr : ∀ cs : List (ConstantInfo md),
    mkFEnvGo cs = cs.foldr (fun ci p => (p.1 + 1, p.2.insert ci.name (p.1, ci))) (0, ∅)
  | [] => rfl
  | ci :: cs => by rw [mkFEnvGo, List.foldr_cons, mkFEnvGo_eq_foldr cs]

@[csimp] theorem mkFEnvGo_eq_mkFEnvGoFast : @mkFEnvGo = @mkFEnvGoFast := by
  funext md cs
  rw [mkFEnvGo_eq_foldr, mkFEnvGoFast, List.foldl_reverse]

/-- Build the index of `env`, with nothing hidden (`visibleBelow` is the
constant count). -/
@[specialize md] def mkFEnv (env : Env md) : FEnv md :=
  let p := mkFEnvGo env.consts
  ⟨env, p.2, p.1⟩

namespace FEnv

/-- Indexed lookup, bounded by the visibility counter (`= Env.find?` for
`mkFEnv`, which hides nothing). -/
@[specialize md] def find? (fe : FEnv md) (n : Key md) : Option (ConstantInfo md) :=
  match fe.idx[n]? with
  | some (c, ci) => if c < fe.visibleBelow then some ci else none
  | none => none

/-- Restrict the view to the first `k` installed constants (task #108).
`O(1)`: a field update on the single linearly-threaded index. -/
def restrictTo (fe : FEnv md) (k : Nat) : FEnv md :=
  { fe with visibleBelow := k }

/-- The index of the cons-extended environment (`mkFEnv_push`:
`FEnv.push (mkFEnv env) ci = mkFEnv ⟨ci :: env.consts⟩`, definitionally).
The new entry gets the next installation counter, and the visibility
bound advances with it — so a push is visible to everything checked
after it and to nothing checked before (task #108). -/
@[specialize md] def push (fe : FEnv md) (ci : ConstantInfo md) : FEnv md :=
  ⟨⟨ci :: fe.env.consts⟩, fe.idx.insert ci.name (fe.visibleBelow, ci),
   fe.visibleBelow + 1⟩

/-- Indexed projection-table lookup (`= Env.findProj?` for `mkFEnv`). -/
@[specialize md] def findProj? (fe : FEnv md) (T : Key md) (i : Nat) : Option (ProjEntry md) :=
  match fe.find? (projTableName T) with
  | some (.projInfo tbl) => if i < tbl.numFields then some (tbl.entry i) else none
  | _ => none

/-- `towerSlotsAll` through the index. -/
@[specialize md] def towerSlotsAllF (fe : FEnv md) (T : Key md) (nF : Nat) : Bool :=
  (List.range nF).all fun j => (fe.findProj? T j).isSome

/-- `andRescueSlots` through the index. -/
@[specialize md] def andRescueSlotsF (fe : FEnv md) (ctor : Key md) (nP : Nat) (ust : List Level) : Bool :=
  andRescueSlotsOf fe.findProj? ctor nP ust

/-- `recSlotsAll` through the index. -/
@[specialize md] def recSlotsAllF (fe : FEnv md) (T : Key md) (nF : Nat) : Bool :=
  (List.range nF).all fun j =>
    match fe.find? (projFnName T j) with
    | some (.recInfo _ _ _ _) => true
    | _ => false

end FEnv

/-! ### Indexed guard twins (same result as the `Env` versions) -/

/-- `natLitSupported` through the index. -/
@[specialize md] def natLitSupportedF (fe : FEnv md) : Bool :=
  natIndOk (fe.find? natName) && natZeroOk (fe.find? natZeroName) &&
    natSuccOk (fe.find? natSuccName)

/-- `strLitSupported` through the index. -/
@[specialize md] def strLitSupportedF (fe : FEnv md) : Bool :=
  natLitSupportedF fe &&
    stringTyOk (fe.find? stringName) &&
    stringOfListTyOk (fe.find? stringOfListName) &&
    listTyOk (fe.find? listName) &&
    listNilTyOk (fe.find? listNilName) &&
    listConsTyOk (fe.find? listConsName) &&
    charTyOk (fe.find? charName) &&
    charOfNatTyOk (fe.find? charOfNatName)

/-- `natOpGuard` through the index. -/
@[specialize md] def natOpGuardF (fe : FEnv md) (c : Key md) : Bool :=
  natLitSupportedF fe &&
  (natOpDeps c).all (fun n => match fe.find? n with
    | some (.defnInfo cv _ _) => cv.levelParams.isEmpty
    | _ => false) &&
  (if c = natBeqName || c = natBleName || natDivModNames.contains c then
    (match fe.find? boolTrueName with
      | some ci => ci.toConstantVal.levelParams.isEmpty
      | none => false) &&
    (match fe.find? boolFalseName with
      | some ci => ci.toConstantVal.levelParams.isEmpty
      | none => false)
   else true)

/-- `natOpStored` through the index (task #161 item B3). -/
@[specialize md] def natOpStoredF (fe : FEnv md) (c : Key md) : Bool :=
  match fe.find? c with
  | some (.defnInfo _ _ _) => true
  | _ => false
end Ix.Kernel

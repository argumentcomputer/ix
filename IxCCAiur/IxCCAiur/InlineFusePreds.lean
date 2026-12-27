import IxCCAiur.WorldTransform
import IxCCAiur.PeepholeContracts
import IxCCAiur.TypedGadgetsDefs

/-! # Self-Containment Predicates for `InlineFuse` (`IxCCAiur.InlineFusePreds`)

Extracted from `IxCCAiur.InlineFuseCore` so `IxCCAiur.WorldMask` and forward simulation
modules can depend on `LibSelfContained`, `noInlinableCalls`, `IsFixedHelper`, and
`HelpersSelfContained` without waiting on `InlineFuseCore`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.InlineFuseProof

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Lower (Expr Pat Fn natLimit qualified)
open IxCC.AiurBackend.TypedGadgets (FieldCompatible64)
open IxCC.AiurBackend.Peephole (isU32Val)
open IxCC.AiurBackend.InlineFuse

section Preds

variable {F : Type} [Field F] [DecidableEq F]

/-- Standard-library self-containment: any evaluation of a non-`"Prog::"` function
transfers between worlds agreeing with `w0` on auxiliary tables and non-`"Prog::"`
definitions. -/
def LibSelfContained (w0 : World F) : Prop :=
  ∀ (w1 w2 : World F) (nm : String) (args : List (SourceValue F)) (h h' : Heap F) (r : SourceValue F),
    SameAuxWorld w1 w0 → SameAuxWorld w2 w0 →
    (∀ m a, isProgQName m = false → w1.prepare m a = w0.prepare m a) →
    (∀ m a, isProgQName m = false → w2.prepare m a = w0.prepare m a) →
    isProgQName nm = false →
    EvalFn w1 nm args h r h' → EvalFn w2 nm args h r h'

mutual

/-- Syntactic predicate: `e` contains no calls to inlinable user functions (`f*` / `jp*`). -/
def noInlinableCalls : Expr → Bool
  | .call nm _ xs =>
    !(nm.startsWith "f" || nm.startsWith "j") && noInlinableCallsList xs
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs => noInlinableCallsList xs
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _ | .project x _
  | .store x | .load x | .hint _ x _ | .neg x | .control _ x => noInlinableCalls x
  | .binary _ l r => noInlinableCalls l && noInlinableCalls r
  | .letValue _ v b => noInlinableCalls v && noInlinableCalls b
  | .matchValue s arms => noInlinableCalls s && noInlinableCallsArms arms
  | .literal _ | .var _ | .global _ _ => true

def noInlinableCallsList : List Expr → Bool
  | [] => true
  | x :: xs => noInlinableCalls x && noInlinableCallsList xs

def noInlinableCallsArms : List (Pat × Expr) → Bool
  | [] => true
  | (_, b) :: rest => noInlinableCalls b && noInlinableCallsArms rest

end

/-- An arithmetic helper function whose body has no calls to inlinable `f*`/`jp*` functions
and is already a fixpoint of `simpExpr 16` and `simpExpr 32`. -/
def IsFixedHelper (f : Fn) : Prop :=
  noInlinableCalls f.body = true ∧
  simpExpr 16 [] [] [] f.body = f.body ∧
  simpExpr 32 [] [] [] f.body = f.body

/-- Arithmetic-helper self-containment: evaluations of `Prog::u32_of_field`, `Prog::u32_shr`,
`Prog::u32_shl`, and `Prog::u32_mul` transfer between worlds agreeing with `w0` on auxiliary
tables, non-`"Prog::"` definitions, and all `IsFixedHelper` functions in `fns`. -/
def HelpersSelfContained (w0 : World F) (fns : List Fn) : Prop :=
  ∀ (w1 w2 : World F) (nm : String) (args : List (SourceValue F)) (h h' : Heap F) (r : SourceValue F),
    SameAuxWorld w1 w0 → SameAuxWorld w2 w0 →
    (∀ m a, isProgQName m = false → w1.prepare m a = w0.prepare m a) →
    (∀ m a, isProgQName m = false → w2.prepare m a = w0.prepare m a) →
    (∀ f ∈ fns, IsFixedHelper f → ∀ a, w1.prepare (qualified f.name) a = w0.prepare (qualified f.name) a) →
    (∀ f ∈ fns, IsFixedHelper f → ∀ a, w2.prepare (qualified f.name) a = w0.prepare (qualified f.name) a) →
    (nm = qualified "u32_of_field" ∨ nm = qualified "u32_shr" ∨
     nm = qualified "u32_shl" ∨ nm = qualified "u32_mul") →
    EvalFn w1 nm args h r h' → EvalFn w2 nm args h r h'

omit [Field F] [DecidableEq F] in
theorem matchListWith_map {α β : Type}
    (f : β → SourceValue F → Except EvalError (Option (Environment F Nat))) (g : α → β) :
    ∀ (l : List α) (vs : List (SourceValue F)),
      matchListWith f (l.map g) vs = matchListWith (fun a v => f (g a) v) l vs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: tl, v :: vt => by
    simp only [List.map_cons, matchListWith, bind, Except.bind]
    cases f (g a) v with
    | error _ => rfl
    | ok o => cases o <;> simp [matchListWith_map]

omit [Field F] [DecidableEq F] in
theorem matchListWith_attach {α : Type}
    (f : α → SourceValue F → Except EvalError (Option (Environment F Nat))) :
    ∀ (l : List α) (vs : List (SourceValue F)),
      matchListWith (fun p val => f p.val val) l.attach vs = matchListWith f l vs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: tl, v :: vt => by
    simp only [List.attach_cons, matchListWith, bind, Except.bind]
    cases f a v with
    | error _ => rfl
    | ok o =>
      cases o with
      | none => rfl
      | some _ =>
        rw [matchListWith_map, matchListWith_attach f tl vt]

/-- Combined soundness + constructive forward-evaluation contract for all `UInt8`/`UInt32`
primitives used across `TypedLower`, `Peephole`, and `InlineFuse`.
Reuses `Peephole.U32Contracts` and `TypedGadgets.U32Contracts` directly! -/
structure U32WorldSpec (world : World F) : Prop where
  fc : FieldCompatible64 F
  peep : Peephole.U32Contracts world
  tg : TypedGadgets.U32Contracts world
  from_fields_any : ∀ v h r h',
    EvalFn world "UInt32::from_fields" [v] h r h' →
    (∃ n, isU32Val n r) ∧ h' = h
  sub : ∀ a b wa wb h r h', isU32Val a wa → isU32Val b wb →
    EvalFn world "UInt32::sub" [wa, wb] h r h' →
    isU32Val ((U32.base + a - b) % U32.base) r ∧ h' = h
  and : ∀ a b wa wb h r h', isU32Val a wa → isU32Val b wb →
    EvalFn world "UInt32::and" [wa, wb] h r h' →
    isU32Val (a &&& b) r ∧ h' = h
  u32_of_field : ∀ v h r h',
    EvalFn world (qualified "u32_of_field") [v] h r h' →
    (∃ k : Nat, k < natLimit ∧ v = .field (k : F) ∧ isU32Val (k % U32.base) r) ∧ h' = h
  u32_mul : ∀ a b wa wb h r h', isU32Val a wa → isU32Val b wb →
    EvalFn world (qualified "u32_mul") [wa, wb] h r h' →
    isU32Val ((a * b) % U32.base) r ∧ h' = h
  u32_sub_borrow : ∀ (a b : Nat) h r h', a < U32.base → b < U32.base →
    EvalFn world "UInt32::sub_borrow" [.field (a : F), .field (b : F)] h r h' →
    (∃ w vf, r = .tuple [w, vf] ∧ ∃ n, isU32Val n w) ∧ h' = h
  u32_expand : ∀ (a : Nat) h r h', a < U32.base →
    EvalFn world "UInt32::expand" [.field (a : F)] h r h' →
    isU32Val a r ∧ h' = h
  u32_compact_from_field : ∀ v h r h',
    EvalFn world "UInt32::compact_from_field" [v] h r h' →
    (∃ n : Nat, n < U32.base ∧ r = .field (n : F)) ∧ h' = h
  u8_xor : ∀ (a b : Nat) h r h', a < 256 → b < 256 →
    EvalFn world "UInt8::xor" [.field (a : F), .field (b : F)] h r h' →
    (∃ k : Nat, k < 256 ∧ r = .field (k : F)) ∧ h' = h
  u8_and : ∀ (a b : Nat) h r h', a < 256 → b < 256 →
    EvalFn world "UInt8::and" [.field (a : F), .field (b : F)] h r h' →
    (∃ k : Nat, k < 256 ∧ r = .field (k : F)) ∧ h' = h
  u8_or : ∀ (a b : Nat) h r h', a < 256 → b < 256 →
    EvalFn world "UInt8::or" [.field (a : F), .field (b : F)] h r h' →
    (∃ k : Nat, k < 256 ∧ r = .field (k : F)) ∧ h' = h
  compact_mk : ∀ n w h, isU32Val n w →
    EvalFn world "UInt32::compact" [w] h (.field (n : F)) h
  compact_field_mk : ∀ (x : F) h,
    EvalFn world "UInt32::compact_field" [.field x] h (.field x) h
  from_fields_mk : ∀ n w h, isU32Val n w →
    EvalFn world "UInt32::from_fields" [w] h w h
  from_field_mk : ∀ n w h, isU32Val n w →
    EvalFn world "UInt32::from_field" [.field (n : F)] h w h
  u32_of_field_mk : ∀ n w h, n < natLimit → isU32Val (n % U32.base) w →
    EvalFn world (qualified "u32_of_field") [.field (n : F)] h w h
  add_mk : ∀ a b wa wb wr h, isU32Val a wa → isU32Val b wb → isU32Val ((a + b) % U32.base) wr →
    EvalFn world "UInt32::add" [wa, wb] h wr h
  sub_mk : ∀ a b wa wb wr h, isU32Val a wa → isU32Val b wb →
    isU32Val ((U32.base + a - b) % U32.base) wr →
    EvalFn world "UInt32::sub" [wa, wb] h wr h
  xor_mk : ∀ a b wa wb wr h, isU32Val a wa → isU32Val b wb → isU32Val (Nat.xor a b) wr →
    EvalFn world "UInt32::xor" [wa, wb] h wr h
  or_mk : ∀ a b wa wb wr h, isU32Val a wa → isU32Val b wb → isU32Val (a ||| b) wr →
    EvalFn world "UInt32::or" [wa, wb] h wr h
  shr_mk : ∀ a b wa wb wr h, isU32Val a wa → isU32Val b wb → isU32Val (a >>> (b % 32)) wr →
    EvalFn world (qualified "u32_shr") [wa, wb] h wr h
  shl_mk : ∀ a b wa wb wr h, isU32Val a wa → isU32Val b wb →
    isU32Val ((a <<< (b % 32)) % U32.base) wr →
    EvalFn world (qualified "u32_shl") [wa, wb] h wr h

theorem U32WorldSpec.transfer {w0 w' : World F} {fns : List Fn}
    (spec : U32WorldSpec w0)
    (hLib : LibSelfContained w0)
    (hHelp : HelpersSelfContained w0 fns)
    (haux : SameAuxWorld w' w0)
    (hNonProg : ∀ m a, isProgQName m = false → w'.prepare m a = w0.prepare m a)
    (hFixed : ∀ f ∈ fns, IsFixedHelper f → ∀ a, w'.prepare (qualified f.name) a = w0.prepare (qualified f.name) a) :
    U32WorldSpec w' := by
  have toW0 : ∀ nm args h r h', isProgQName nm = false → EvalFn w' nm args h r h' → EvalFn w0 nm args h r h' :=
    fun nm args h r h' hnp ev => hLib w' w0 nm args h h' r haux (.refl w0) hNonProg (fun _ _ _ => rfl) hnp ev
  have toW' : ∀ nm args h r h', isProgQName nm = false → EvalFn w0 nm args h r h' → EvalFn w' nm args h r h' :=
    fun nm args h r h' hnp ev => hLib w0 w' nm args h h' r (.refl w0) haux (fun _ _ _ => rfl) hNonProg hnp ev
  have hToW0 : ∀ nm args h r h',
      (nm = qualified "u32_of_field" ∨ nm = qualified "u32_shr" ∨
       nm = qualified "u32_shl" ∨ nm = qualified "u32_mul") →
      EvalFn w' nm args h r h' → EvalFn w0 nm args h r h' :=
    fun nm args h r h' hnm ev =>
      hHelp w' w0 nm args h h' r haux (.refl w0) hNonProg (fun _ _ _ => rfl) hFixed (fun _ _ _ _ => rfl) hnm ev
  have hToW' : ∀ nm args h r h',
      (nm = qualified "u32_of_field" ∨ nm = qualified "u32_shr" ∨
       nm = qualified "u32_shl" ∨ nm = qualified "u32_mul") →
      EvalFn w0 nm args h r h' → EvalFn w' nm args h r h' :=
    fun nm args h r h' hnm ev =>
      hHelp w0 w' nm args h h' r (.refl w0) haux (fun _ _ _ => rfl) hNonProg (fun _ _ _ _ => rfl) hFixed hnm ev
  refine
    { fc := spec.fc
      peep :=
        { add := fun a b wa wb h r h' ha hb ev => spec.peep.add a b wa wb h r h' ha hb (toW0 _ _ _ _ _ rfl ev)
          add3 := fun a b c wa wb wc h r h' ha hb hc ev => spec.peep.add3 a b c wa wb wc h r h' ha hb hc (toW0 _ _ _ _ _ rfl ev)
          xor := fun a b wa wb h r h' ha hb ev => spec.peep.xor a b wa wb h r h' ha hb (toW0 _ _ _ _ _ rfl ev)
          or := fun a b wa wb h r h' ha hb ev => spec.peep.or a b wa wb h r h' ha hb (toW0 _ _ _ _ _ rfl ev)
          rotr8 := fun a wa h r h' ha ev => spec.peep.rotr8 a wa h r h' ha (toW0 _ _ _ _ _ rfl ev)
          rotr16 := fun a wa h r h' ha ev => spec.peep.rotr16 a wa h r h' ha (toW0 _ _ _ _ _ rfl ev)
          xor_rotr7 := fun a b wa wb h r h' ha hb ev => spec.peep.xor_rotr7 a b wa wb h r h' ha hb (toW0 _ _ _ _ _ rfl ev)
          xor_rotr12 := fun a b wa wb h r h' ha hb ev => spec.peep.xor_rotr12 a b wa wb h r h' ha hb (toW0 _ _ _ _ _ rfl ev)
          to_bytes := fun a wa h r h' ha ev => spec.peep.to_bytes a wa h r h' ha (toW0 _ _ _ _ _ rfl ev)
          from_bytes := fun a wa h r h' ha ev => spec.peep.from_bytes a wa h r h' ha (toW0 _ _ _ _ _ rfl ev)
          u8_from_fields := fun v1 v2 h r h' ev => spec.peep.u8_from_fields v1 v2 h r h' (toW0 _ _ _ _ _ rfl ev)
          shr := fun a b wa wb h r h' ha hb ev => spec.peep.shr a b wa wb h r h' ha hb (hToW0 _ _ _ _ _ (Or.inr (Or.inl rfl)) ev)
          shl := fun a b wa wb h r h' ha hb ev => spec.peep.shl a b wa wb h r h' ha hb (hToW0 _ _ _ _ _ (Or.inr (Or.inr (Or.inl rfl))) ev) }
      tg :=
        { compact := fun a wa h r h' ha ev => spec.tg.compact a wa h r h' ha (toW0 _ _ _ _ _ rfl ev)
          compact_field := fun v h r h' ev => spec.tg.compact_field v h r h' (toW0 _ _ _ _ _ rfl ev)
          from_fields := fun b0 b1 b2 b3 h r h' ev => spec.tg.from_fields b0 b1 b2 b3 h r h' (toW0 _ _ _ _ _ rfl ev)
          from_field := fun v h r h' ev => spec.tg.from_field v h r h' (toW0 _ _ _ _ _ rfl ev)
          to_bytes := fun a wa h r h' ha ev => spec.tg.to_bytes a wa h r h' ha (toW0 _ _ _ _ _ rfl ev)
          u8_to_field := fun b h r h' ev => spec.tg.u8_to_field b h r h' (toW0 _ _ _ _ _ rfl ev) }
      from_fields_any := fun v h r h' ev => spec.from_fields_any v h r h' (toW0 _ _ _ _ _ rfl ev)
      sub := fun a b wa wb h r h' ha hb ev => spec.sub a b wa wb h r h' ha hb (toW0 _ _ _ _ _ rfl ev)
      and := fun a b wa wb h r h' ha hb ev => spec.and a b wa wb h r h' ha hb (toW0 _ _ _ _ _ rfl ev)
      u32_of_field := fun v h r h' ev => spec.u32_of_field v h r h' (hToW0 _ _ _ _ _ (Or.inl rfl) ev)
      u32_mul := fun a b wa wb h r h' ha hb ev => spec.u32_mul a b wa wb h r h' ha hb (hToW0 _ _ _ _ _ (Or.inr (Or.inr (Or.inr rfl))) ev)
      u32_sub_borrow := fun a b h r h' ha hb ev => spec.u32_sub_borrow a b h r h' ha hb (toW0 _ _ _ _ _ rfl ev)
      u32_expand := fun a h r h' ha ev => spec.u32_expand a h r h' ha (toW0 _ _ _ _ _ rfl ev)
      u32_compact_from_field := fun v h r h' ev => spec.u32_compact_from_field v h r h' (toW0 _ _ _ _ _ rfl ev)
      u8_xor := fun a b h r h' ha hb ev => spec.u8_xor a b h r h' ha hb (toW0 _ _ _ _ _ rfl ev)
      u8_and := fun a b h r h' ha hb ev => spec.u8_and a b h r h' ha hb (toW0 _ _ _ _ _ rfl ev)
      u8_or := fun a b h r h' ha hb ev => spec.u8_or a b h r h' ha hb (toW0 _ _ _ _ _ rfl ev)
      compact_mk := fun n w h hw => toW' _ _ _ _ _ rfl (spec.compact_mk n w h hw)
      compact_field_mk := fun x h => toW' _ _ _ _ _ rfl (spec.compact_field_mk x h)
      from_fields_mk := fun n w h hw => toW' _ _ _ _ _ rfl (spec.from_fields_mk n w h hw)
      from_field_mk := fun n w h hw => toW' _ _ _ _ _ rfl (spec.from_field_mk n w h hw)
      u32_of_field_mk := fun n w h hn hw => hToW' _ _ _ _ _ (Or.inl rfl) (spec.u32_of_field_mk n w h hn hw)
      add_mk := fun a b wa wb wr h ha hb hr => toW' _ _ _ _ _ rfl (spec.add_mk a b wa wb wr h ha hb hr)
      sub_mk := fun a b wa wb wr h ha hb hr => toW' _ _ _ _ _ rfl (spec.sub_mk a b wa wb wr h ha hb hr)
      xor_mk := fun a b wa wb wr h ha hb hr => toW' _ _ _ _ _ rfl (spec.xor_mk a b wa wb wr h ha hb hr)
      or_mk := fun a b wa wb wr h ha hb hr => toW' _ _ _ _ _ rfl (spec.or_mk a b wa wb wr h ha hb hr)
      shr_mk := fun a b wa wb wr h ha hb hr => hToW' _ _ _ _ _ (Or.inr (Or.inl rfl)) (spec.shr_mk a b wa wb wr h ha hb hr)
      shl_mk := fun a b wa wb wr h ha hb hr => hToW' _ _ _ _ _ (Or.inr (Or.inr (Or.inl rfl))) (spec.shl_mk a b wa wb wr h ha hb hr) }

end Preds

end IxCC.AiurBackend.InlineFuseProof

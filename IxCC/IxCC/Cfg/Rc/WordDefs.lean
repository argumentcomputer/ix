import IxCC.Cfg.Rc.ArrayNative
import IxCC.Src.Proof.NatMap

/-! # Facts the cells lowering checks on the consumed program (`IxCC.Cfg.Rc.WordDefs`)

`ArrayInline.lowerNative` under `natCells` reads two facts of the consumed `Cfg` program that no
earlier gate establishes:

* **single definition** (`programDefsNodup`): every register of a function is defined once, as a
  block parameter or by one instruction. `Rt.NatCells.immVarsOf` reads a register's kind from its
  one definition, which is sound only under this. The check is a linear fold over a set
  (`defsNodup_sound`).
* **word-defined registers** (`WordDefs`, `checkWordDefs`): the 64-bit registers that keep a raw
  word although their certified bound exceeds `2^63`. Each is defined only by word-result
  operations, reads of packed elements, copies of such registers or literals, and calls of
  functions whose result is such a register. The source holds a literal there, never a cell. The
  set is computed by `wordDefs`, then checked in one pass; `checkedWordDefs` uses it only when
  the check passes and the empty set otherwise.
-/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.WordDefs

open IxCC.Cfg.Check (blockDefs instrDefs)

/-- `xs` has no repeat and no member of `seen`, by one pass that adds each element to `seen`. -/
def nodupFrom (seen : Src.NatSet) : List Nat → Bool
  | [] => true
  | x :: xs => !seen.contains x && nodupFrom (seen.insert x) xs

theorem nodupFrom_sound : ∀ {seen : Src.NatSet} {xs : List Nat}, nodupFrom seen xs = true →
    xs.Nodup ∧ ∀ y, y ∈ xs → seen.contains y = false
  | _, [], _ => ⟨List.nodup_nil, fun _ h => absurd h List.not_mem_nil⟩
  | seen, x :: xs, h => by
    simp only [nodupFrom, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    have ⟨hn, hs⟩ := nodupFrom_sound h.2
    have hins : ∀ y, (seen.insert x).contains y = (decide (y = x) || seen.contains y) := by
      intro y
      by_cases hy : y = x
      · subst hy; simp [Src.NatMap.contains, Src.NatSet.insert, Src.NatMap.get?_insert_self]
      · simp [Src.NatMap.contains, Src.NatSet.insert, Src.NatMap.get?_insert_ne _ _ hy, hy]
    refine ⟨List.nodup_cons.mpr ⟨fun hx => ?_, hn⟩, fun y hy => ?_⟩
    · have := hs x hx
      rw [hins] at this
      simp at this
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact h.1
      · have := hs y hy
        rw [hins] at this
        simp only [Bool.or_eq_false_iff] at this
        exact this.2

/-- Every register of `fd` is defined once: block parameters and instruction binders. -/
def defsNodup (fd : Cfg.Fun) : Bool := nodupFrom .leaf (fd.blocks.flatMap blockDefs)

theorem defsNodup_sound {fd : Cfg.Fun} (h : defsNodup fd = true) :
    (fd.blocks.flatMap blockDefs).Nodup :=
  (nodupFrom_sound h).1

theorem defsNodup_instrDefs {fd : Cfg.Fun} (h : defsNodup fd = true) :
    (fd.blocks.flatMap instrDefs).Nodup := by
  have hn := defsNodup_sound h
  refine List.Nodup.sublist ?_ hn
  induction fd.blocks with
  | nil => exact List.Sublist.slnil
  | cons b bs ih =>
    simp only [List.flatMap_cons, blockDefs]
    exact List.Sublist.append ((List.sublist_append_right _ _)) ih

/-- Every function of `P` below `P.size` defines each register once. -/
def programDefsNodup (P : Cfg.Program) : Bool :=
  (List.range P.size).all fun f =>
    match P.fun? f with
    | some fd => defsNodup fd
    | none => true

theorem programDefsNodup_fun {P : Cfg.Program} (h : programDefsNodup P = true) {f : Fir.FunId}
    {fd : Cfg.Fun} (hlt : f < P.size) (hf : P.fun? f = some fd) : defsNodup fd = true := by
  have := List.all_eq_true.mp h f (List.mem_range.mpr hlt)
  simpa [hf] using this

/-! ## Word-defined registers -/

/-- Per function the registers claimed word-defined, and the functions whose result is. -/
structure WordDefs where
  vars : Src.NatMap Src.NatSet := .leaf
  rets : Src.NatSet := .leaf
  deriving Inhabited

namespace WordDefs

def mem (W : WordDefs) (f x : Nat) : Bool := (W.vars.getD f .leaf).contains x

def ret (W : WordDefs) (f : Nat) : Bool := W.rets.contains f

end WordDefs

/-- A word operation whose result is a word: not a decision, not `toNat`. -/
def wordResult (op : Src.WordOp) : Bool := !op.isDecision && op != .toNat

/-- A source the model holds as a literal below `2^64`: a member, or such a literal. -/
def wordArg (W : WordDefs) (f : Fir.FunId) : Fir.Arg → Bool
  | .var y => W.mem f y
  | .lit (.nat n) => decide (n < 2 ^ 64)
  | _ => false

/-- Whether `g` is the static wrapper of a packed element read. -/
def isPackedGet (l : Native.Layout) (g : Nat) : Bool :=
  [X86.Width.w8, .w16, .w32, .w64].any fun pw =>
    ArrayNative.arrStaticOpId l (.packed pw) .get == some g

/-- The definitions a member may have: a word-result operation, a packed element read (as a
primitive or as its wrapper's call), a copy of a word source, or a call of a function in
`W.rets`. -/
def wordRhs (l : Native.Layout) (L : Raw.ArrLayout) (W : WordDefs) (f : Fir.FunId) :
    Own.Rhs → Bool
  | .fir (.prim (.word _ op) _) => wordResult op
  | .fir (.prim (.arr .get) (a :: _)) => !(L.argArrKind f a).isBoxed
  | .fir (.arg a) => wordArg W f a
  | .fir (.call g _) => W.ret g || isPackedGet l g
  | _ => false

/-- Every member parameter of `g`'s entry block gets a word source from `f`. -/
def callArgsOk (P : Cfg.Program) (W : WordDefs) (f g : Fir.FunId) (as : List Fir.Arg) : Bool :=
  match P.fun? g with
  | some gd => (gd.params.zip as).all fun (p, a) => !W.mem g p || wordArg W f a
  | none => true

/-- The clauses of one function. -/
def checkFun (P : Cfg.Program) (l : Native.Layout) (L : Raw.ArrLayout) (W : WordDefs)
    (f : Fir.FunId) (fd : Cfg.Fun) : Bool :=
  fd.blocks.all fun b =>
    b.body.all (fun
      | .bind x r =>
        (!W.mem f x || wordRhs l L W f r) &&
        match r with
        | .fir (.call g as) => callArgsOk P W f g as
        | _ => true) &&
    b.term.edges.all (fun e =>
      match fd.block? e.target with
      | some t => (t.params.zip e.args).all fun (p, a) => !W.mem f p.1 || wordArg W f a
      | none => true) &&
    match b.term with
    | .ret a => !W.ret f || wordArg W f a
    | .tcall g as => callArgsOk P W f g as && (!W.ret f || W.ret g)
    | _ => true

/-- Every key of `W.rets` is a function of `P`. A call whose callee is not one, such as a runtime
marker `P.size + k` (its binder gets a reset slot, a reused constructor or a unique copy), then
never makes its binder a member through `W.ret`. -/
def retsFunctions (P : Cfg.Program) (W : WordDefs) : Bool :=
  W.rets.toList.all fun (g, _) => (P.fun? g).isSome

/-- **The checker.** Every key of `W.rets` is a function of `P` (`retsFunctions`), no root has a
member parameter or is in `W.rets`, and every function of `P` satisfies `checkFun`: every
definition of a member is a `wordRhs`, every edge and every call passes a word source to each
member parameter, and every return of a function in `W.rets` returns a word source or tail-calls
a function in `W.rets`. -/
def checkWordDefs (P : Cfg.Program) (l : Native.Layout) (L : Raw.ArrLayout) (W : WordDefs) :
    Bool :=
  retsFunctions P W &&
  P.exports.all (fun r =>
    !W.ret r && match P.fun? r with
      | some rd => rd.params.all fun p => !W.mem r p
      | none => true) &&
  (List.range P.size).all fun f =>
    match P.fun? f with
    | some fd => checkFun P l L W f fd
    | none => true

theorem checkWordDefs_empty (P : Cfg.Program) (l : Native.Layout) (L : Raw.ArrLayout) :
    checkWordDefs P l L {} = true := by
  have hm : ∀ f x, WordDefs.mem ({} : WordDefs) f x = false := fun _ _ => rfl
  have hr : ∀ f, WordDefs.ret ({} : WordDefs) f = false := fun _ => rfl
  have hc : ∀ f g as, callArgsOk P {} f g as = true := by
    intro f g as
    unfold callArgsOk
    split <;> simp [hm]
  have hf : ∀ f fd, checkFun P l L {} f fd = true := by
    intro f fd
    simp only [checkFun, List.all_eq_true, Bool.and_eq_true, hm, hr, Bool.not_false,
      Bool.true_or, Bool.true_and]
    intro b _
    refine ⟨⟨fun i _ => ?_, fun e _ => ?_⟩, ?_⟩
    · cases i
      split <;> simp [hc]
    · split <;> simp
    · split <;> simp [hc]
  have hrf : retsFunctions P {} = true := rfl
  simp only [checkWordDefs, hrf, List.all_eq_true, Bool.and_eq_true, hr, Bool.not_false,
    Bool.true_and]
  refine ⟨fun r _ => ?_, fun f _ => ?_⟩
  · split <;> simp [hm]
  · split <;> simp [hf]


/-- The members dropped in one round: those with a definition, an incoming edge or call, or a
return that fails its clause, and the roots' parameters and results (O(1) array accumulator;
parallel chunked scan on large programs). -/
def violations (P : Cfg.Program) (l : Native.Layout) (L : Raw.ArrLayout) (W : WordDefs) :
    List (Nat × Nat) × List Nat :=
  let pushCallBad (f g : Nat) (as : List Fir.Arg) (vs : Array (Nat × Nat)) : Array (Nat × Nat) :=
    match P.fun? g with
    | some gd => (gd.params.zip as).foldl (init := vs) fun acc (p, a) =>
        if W.mem g p && !wordArg W f a then acc.push (g, p) else acc
    | none => vs
  let roots : Array (Nat × Nat) := P.exports.foldl (init := #[]) fun acc r =>
    match P.fun? r with
    | some rd => rd.params.foldl (init := acc) fun a p =>
        if W.mem r p then a.push (r, p) else a
    | none => acc
  let rootRets : Array Nat := P.exports.foldl (init := #[]) fun acc r =>
    if W.ret r then acc.push r else acc
  let stepFun (acc : Array (Nat × Nat) × Array Nat) (f : Nat) :
      Array (Nat × Nat) × Array Nat :=
    match P.fun? f with
    | none => acc
    | some fd =>
      fd.blocks.foldl (init := acc) fun (vs, rs) b =>
        let vs1 := b.body.foldl (init := vs) fun v i =>
          match i with
          | .bind x r =>
            let v1 := if W.mem f x && !wordRhs l L W f r then v.push (f, x) else v
            match r with
            | .fir (.call g as) => pushCallBad f g as v1
            | _ => v1
        let vs2 := b.term.edges.foldl (init := vs1) fun v e =>
          match fd.block? e.target with
          | some t =>
            (t.params.zip e.args).foldl (init := v) fun v' (q, a) =>
              if W.mem f q.1 && !wordArg W f a then v'.push (f, q.1) else v'
          | none => v
        match b.term with
        | .ret a => (vs2, if W.ret f && !wordArg W f a then rs.push f else rs)
        | .tcall g as => (pushCallBad f g as vs2, if W.ret f && !W.ret g then rs.push f else rs)
        | _ => (vs2, rs)
  let (vs, rs) :=
    if P.size < 64 then
      (List.range P.size).foldl stepFun (roots, rootRets)
    else
      let n := P.size
      let nChunks := 16
      let chunkSize := max 1 ((n + nChunks - 1) / nChunks)
      let tasks := (List.range nChunks).filterMap fun ci =>
        let lo := ci * chunkSize
        if lo ≥ n then none
        else
          let hi := min n (lo + chunkSize)
          some (Task.spawn fun _ => Id.run do
            let mut acc : Array (Nat × Nat) × Array Nat := (#[], #[])
            for f in [lo:hi] do
              acc := stepFun acc f
            return acc)
      tasks.foldl (init := (roots, rootRets)) fun (va, ra) t =>
        let (v, r) := t.get
        (va ++ v, ra ++ r)
  (vs.toList, rs.toList)

/-- `W` without the listed members. -/
def WordDefs.drop (W : WordDefs) (vs : List (Nat × Nat)) (rs : List Nat) : WordDefs :=
  { vars := vs.foldl (fun m (f, x) => m.insert f ((m.getD f .leaf).erase x)) W.vars
    rets := rs.foldl (fun s f => s.erase f) W.rets }

/-- The candidates: every 64-bit register and result of `L` whose certified bound is below `2^64`
but not below `2^63`. -/
def candidates (L : Raw.ArrLayout) : WordDefs :=
  let big (s : Shape.Shape) : Bool := s.le (.natLt (2 ^ 64)) && !s.le (.natLt (2 ^ 63))
  { vars := Src.NatMap.ofList (L.vars.toList.map fun (f, m) =>
      (f, Src.NatSet.ofList ((m.toList.filter fun (x, w) =>
        w == .w64 && big ((L.cert.fn f).var x)).map (·.1))))
    rets := Src.NatSet.ofList ((L.rets.toList.filter fun (f, w) =>
      w == .w64 && big (L.cert.fn f).ret).map (·.1)) }

/-- The greatest set the rounds reach from `candidates L`: each round drops `violations`, and a
round that drops nothing ends. -/
def wordDefs (P : Cfg.Program) (l : Native.Layout) (L : Raw.ArrLayout) : WordDefs :=
  let W₀ := candidates L
  go (W₀.vars.toList.foldl (fun n (_, s) => n + s.toList.length) W₀.rets.toList.length + 1) W₀
where
  go : Nat → WordDefs → WordDefs
    | 0, _ => {}
    | fuel + 1, W =>
      let (vs, rs) := violations P l L W
      let vs := vs.filter fun (f, x) => W.mem f x
      let rs := rs.filter W.ret
      if vs.isEmpty && rs.isEmpty then W else go fuel (W.drop vs rs)

/-- `wordDefs` if it passes `checkWordDefs`, otherwise the empty set. -/
def checkedWordDefs (P : Cfg.Program) (l : Native.Layout) (L : Raw.ArrLayout) : WordDefs :=
  let W := wordDefs P l L
  if checkWordDefs P l L W then W else {}

theorem checkedWordDefs_check (P : Cfg.Program) (l : Native.Layout) (L : Raw.ArrLayout) :
    checkWordDefs P l L (checkedWordDefs P l L) = true := by
  unfold checkedWordDefs
  dsimp only
  split
  · assumption
  · exact checkWordDefs_empty P l L

/-! ## Stores into packed 64-bit arrays

A `.packed .w64` array holds raw words, so under cells every element it stores must be a value
the source holds as a literal, never a natural's cell: the machine's store reads a raw word, and
a cell stored there would be neither released nor read back as the source's value. The packed
`ofList` reads each list head as an immediate (`head >>> 1`), so a list whose elements may be
cells must not become such an array. -/

/-- Whether `v`, an operand of `f` (certified shapes `fs`), is held by the source as a literal
below `2^64`: a word source (`wordArg`), or an operand certified below `2^63`, the least natural
held in a cell. -/
def packedValueOk (fs : Fir.Shape.FunShapes) (W : WordDefs) (f : Fir.FunId) (v : Fir.Arg) :
    Bool :=
  wordArg W f v || (Fir.Shape.argShape fs v).le (.natLt (2 ^ 63))

/-- The clause of `checkPackedStores` for `x := .arr op as` of `f`: a `set`, `push` or
`replicate` into a `.packed .w64` array stores a `packedValueOk` value, and an `ofList` into one
reads a list whose certified element shape is below `2^63`. Every other operation keeps or reads
the element kind of its operands. -/
def packedStoreOk (F : Fir.Program) (L : Raw.ArrLayout) (W : WordDefs) (f : Fir.FunId)
    (x : Fir.Var) (op : Src.ArrOp) (as : List Fir.Arg) : Bool :=
  let fs := L.cert.fn f
  let packed64 (k : Rt.Rc.Array.ElemKind) : Bool := k == .packed .w64
  match op, as with
  | .replicate, [_, v] => !packed64 (L.arrKind f x) || packedValueOk fs W f v
  | .set, [a, _, v] | .push, [a, v] => !packed64 (L.argArrKind f a) || packedValueOk fs W f v
  | .ofList, [xs] =>
    !packed64 (L.arrKind f x) ||
      match Fir.Shape.argShape fs xs with
      | .data d =>
        match Fir.Shape.listDataElem? F L.cert d with
        | some e => e.le (.natLt (2 ^ 63))
        | none => false
      | _ => false
  | _, _ => true

mutual
/-- The first array binding of a body of `f` that fails `packedStoreOk`. -/
def packedStoreRefusedCode (F : Fir.Program) (L : Raw.ArrLayout) (W : WordDefs)
    (f : Fir.FunId) : Fir.Code → Option Fir.Var
  | .bind x (.prim (.arr op) as) k =>
    if packedStoreOk F L W f x op as then packedStoreRefusedCode F L W f k else some x
  | .bind _ _ k => packedStoreRefusedCode F L W f k
  | .jp _ _ _ b k =>
    (packedStoreRefusedCode F L W f b).orElse fun _ => packedStoreRefusedCode F L W f k
  | .case _ alts d =>
    (packedStoreRefusedAlts F L W f alts).orElse fun _ => packedStoreRefusedOpt F L W f d
  | .jmp .. | .ret _ | .tcall .. | .trap => none
def packedStoreRefusedAlts (F : Fir.Program) (L : Raw.ArrLayout) (W : WordDefs)
    (f : Fir.FunId) : List Fir.Alt → Option Fir.Var
  | [] => none
  | .mk _ b :: rest =>
    (packedStoreRefusedCode F L W f b).orElse fun _ => packedStoreRefusedAlts F L W f rest
def packedStoreRefusedOpt (F : Fir.Program) (L : Raw.ArrLayout) (W : WordDefs)
    (f : Fir.FunId) : Option Fir.Code → Option Fir.Var
  | none => none
  | some c => packedStoreRefusedCode F L W f c
end

/-- The first function of `F` and array binding in it that fails `packedStoreOk`. -/
def packedStoreRefusal (F : Fir.Program) (L : Raw.ArrLayout) (W : WordDefs) :
    Option (Fir.FunId × Fir.Var) :=
  F.funs.toList.findSome? fun (f, fd) => (packedStoreRefusedCode F L W f fd.body).map (f, ·)

/-- **The packed-store check**: every array binding of every function of `F` passes
`packedStoreOk` under the layout `L` and the word-defined registers `W`. -/
def checkPackedStores (F : Fir.Program) (L : Raw.ArrLayout) (W : WordDefs) : Bool :=
  (packedStoreRefusal F L W).isNone

end IxCC.Cfg.Rc.WordDefs

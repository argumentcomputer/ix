module

public import IxCK.Ixon.Canonical
import all IxCK.Ixon.Canonical
import all IxCK.Ixon.WireCheck
import all IxCK.Ixon.Bounded.Constant
import all IxCK.Ixon.Bounded.Universe
import all IxCK.Ixon.Codec
import all IxCK.Ixon.Types
import all IxCK.Ixon.Types.Modes
import all IxCK.Ixon.Types.Kinds

/-! # Zero-Allocation Certified Canonical Ixon v5 Constant Decoder (`Ix.KernelCheck.FastCanonical`)

Provides `deConstantFast`, proved directly against `Ixon.Canonical.deConstant`
using standard Lean axioms (`[propext, Classical.choice, Quot.sound]`) only, with
zero edits to `IxCK/` and zero non-`module` imports.

Architecture:
1. **`decodeConstantFast`** (untrusted fast path): single-pass direct-`ByteArray`
   decoder using unboxed `TagN` readers, pre-allocated arrays, O(N) spines, and
   early universe-node / byte-length guards against adversarial inputs.
2. **`serConstantMatches`** (proved zero-allocation streaming validator): walks
   the decoded `Constant` directly against `bytes` using an unboxed `Nat` cursor
   (`0` = mismatch, `pos' + 1` = matched up to `pos'`). A single structural proof
   shows that `serConstantMatches c bytes = true` (with `bytes.size < UInt64.size`
   and `univNodesFast c.univs ≤ maxUnivNodes`) simultaneously establishes:
   - `Ixon.serConstant c = bytes` (eliminating `serConstant`'s `ByteArray`
     allocation, `lean_byte_array_push`, quadratic `collectAppArgs`, and `ByteArray.beq`),
   - `Ixon.WireCheck.validConstant c = true` (eliminating the separate
     `WireCheck.checkExpr` pass), and
   - `Ixon.Bounded.deConstant maxBytes maxUnivNodes bytes = .ok c` (eliminating
     monadic `Bounded.deConstant`).
3. **`deConstantFast`**: runs `decodeConstantFast`, checks the cheap bounds,
   `bindersCanonical`, `modesCanonical`, and `serConstantMatches`, and concludes
   `Ixon.Canonical.deConstant maxBytes maxUnivNodes bytes = .ok c`; falls back to
   `Ixon.Canonical.deConstant` on any failure so error diagnostics stay identical. -/

set_option autoImplicit false

public section

namespace Ix.KernelCheck.FastCanonical

open Ixon

/-! ## Part 1: Zero-Allocation Streaming Byte Matcher -/

@[inline] private def seqM (r : Nat) (k : Nat → Nat) : Nat :=
  if r == 0 then 0 else k (r - 1)

@[inline] private def matchU8 (bytes : ByteArray) (pos : Nat) (b : UInt8) : Nat :=
  if h : pos < bytes.size then
    if bytes[pos]'h == b then pos + 2 else 0
  else 0

private def matchAddr64Loop (bytes target : ByteArray) (pos i : Nat)
    (ht : target.size = 64) (hb : pos + 64 ≤ bytes.size) : Nat :=
  if h : i + 8 ≤ 64 then
    if bytes[pos + i]'(by omega) == target[i]'(by omega) &&
       bytes[pos + i + 1]'(by omega) == target[i + 1]'(by omega) &&
       bytes[pos + i + 2]'(by omega) == target[i + 2]'(by omega) &&
       bytes[pos + i + 3]'(by omega) == target[i + 3]'(by omega) &&
       bytes[pos + i + 4]'(by omega) == target[i + 4]'(by omega) &&
       bytes[pos + i + 5]'(by omega) == target[i + 5]'(by omega) &&
       bytes[pos + i + 6]'(by omega) == target[i + 6]'(by omega) &&
       bytes[pos + i + 7]'(by omega) == target[i + 7]'(by omega) then
      matchAddr64Loop bytes target pos (i + 8) ht hb
    else 0
  else pos + 65
termination_by 64 - i

@[inline] private def matchAddr (bytes : ByteArray) (pos : Nat) (a : Address) : Nat :=
  if ht : a.hash.size = 64 then
    if hb : pos + 64 ≤ bytes.size then
      matchAddr64Loop bytes a.hash pos 0 ht hb
    else 0
  else 0

private def matchU64TrimmedLEAux (bytes : ByteArray) (pos : Nat) (x : UInt64) : Nat → Nat
  | 0 => if pos ≤ bytes.size then pos + 1 else 0
  | len + 1 =>
    seqM (matchU8 bytes pos x.toUInt8) fun p1 =>
      matchU64TrimmedLEAux bytes p1 (x >>> 8) len

private def matchTagNSlow (bytes : ByteArray) (pos f : Nat) (flag : UInt8) (value : UInt64) : Nat :=
  let v := value.toNat
  let lead := 2 ^ (8 - f - 1)
  let mbit := 2 ^ (8 - f - 2)
  if v < tagNEnd1 f then
    matchU8 bytes pos (tagNHeader f flag v)
  else if v < tagNEnd2 f then
    seqM (matchU8 bytes pos (tagNHeader f flag (lead + (v - tagNEnd1 f) / 256))) fun p1 =>
      matchU8 bytes p1 ((v - tagNEnd1 f) % 256).toUInt8
  else if v < tagNEnd3 f then
    seqM (matchU8 bytes pos (tagNHeader f flag (lead + mbit))) fun p1 =>
      matchU64TrimmedLEAux bytes p1 (v - tagNEnd2 f).toUInt64 2
  else if v < tagNEnd4 f then
    seqM (matchU8 bytes pos (tagNHeader f flag (lead + mbit + 1))) fun p1 =>
      matchU64TrimmedLEAux bytes p1 (v - tagNEnd3 f).toUInt64 3
  else if v < tagNEnd5 f then
    seqM (matchU8 bytes pos (tagNHeader f flag (lead + mbit + 2))) fun p1 =>
      matchU64TrimmedLEAux bytes p1 (v - tagNEnd4 f).toUInt64 4
  else
    seqM (matchU8 bytes pos (tagNHeader f flag (lead + mbit + 3))) fun p1 =>
      matchU64TrimmedLEAux bytes p1 (v - tagNEnd5 f).toUInt64 8

@[inline] private def matchTag0 (bytes : ByteArray) (pos : Nat) (value : UInt64) : Nat :=
  let v := value.toNat
  if v < 128 then
    if h : pos < bytes.size then
      if bytes[pos]'h == v.toUInt8 then pos + 2 else 0
    else 0
  else if v < 16512 then
    if h : pos + 1 < bytes.size then
      let d := v - 128
      if bytes[pos]'(by omega) == (128 + (d >>> 8)).toUInt8 &&
         bytes[pos + 1]'h == (d &&& 255).toUInt8 then pos + 3 else 0
    else 0
  else
    matchTagNSlow bytes pos 0 0 value

@[inline] private def matchTag2 (bytes : ByteArray) (pos : Nat) (flag : UInt8) (value : UInt64) : Nat :=
  let v := value.toNat
  if v < 32 then
    if h : pos < bytes.size then
      if bytes[pos]'h == (flag.toNat * 64 + v).toUInt8 then pos + 2 else 0
    else 0
  else
    matchTagNSlow bytes pos 2 flag value

@[inline] private def matchTag4 (bytes : ByteArray) (pos : Nat) (flag : UInt8) (value : UInt64) : Nat :=
  let v := value.toNat
  if v < 8 then
    if h : pos < bytes.size then
      if bytes[pos]'h == (flag.toNat * 16 + v).toUInt8 then pos + 2 else 0
    else 0
  else if v < 1032 then
    if h : pos + 1 < bytes.size then
      let d := v - 8
      if bytes[pos]'(by omega) == (flag.toNat * 16 + 8 + (d >>> 8)).toUInt8 &&
         bytes[pos + 1]'h == (d &&& 255).toUInt8 then pos + 3 else 0
    else 0
  else
    matchTagNSlow bytes pos 4 flag value

private def matchArrayLoop {α : Type} (m : ByteArray → Nat → α → Nat)
    (bytes : ByteArray) (arr : Array α) (i pos : Nat) : Nat :=
  if h : i < arr.size then
    seqM (m bytes pos arr[i]) fun p1 =>
      matchArrayLoop m bytes arr (i + 1) p1
  else if pos ≤ bytes.size then pos + 1 else 0
termination_by arr.size - i

/-! ### Universe Matcher and Zero-Allocation Node Counter -/

private def succInfoAux (acc : Nat) : Univ → Nat × Univ
  | .succ inner => succInfoAux (acc + 1) inner
  | u => (acc, u)

private theorem succInfoAux_eq (u : Univ) (acc : Nat) :
    succInfoAux acc u = (acc + u.succCountNat, u.succBase) := by
  induction u generalizing acc with
  | succ inner ih =>
    simp only [succInfoAux, Univ.succCountNat, Univ.succBase, ih]
    exact Prod.ext (by omega) rfl
  | zero | max _ _ | imax _ _ | var _ =>
    simp [succInfoAux, Univ.succCountNat, Univ.succBase]

private def matchUniv (bytes : ByteArray) (pos : Nat) : Univ → Nat
  | .zero => matchTag2 bytes pos Univ.FLAG_ZERO_SUCC 0
  | .succ inner =>
    let info := succInfoAux 0 (.succ inner)
    if info.1 < UInt64.size then
      seqM (matchTag2 bytes pos Univ.FLAG_ZERO_SUCC info.1.toUInt64) fun p1 =>
        matchUniv bytes p1 info.2
    else 0
  | .max a b =>
    seqM (matchTag2 bytes pos Univ.FLAG_MAX 0) fun p1 =>
      seqM (matchUniv bytes p1 a) fun p2 =>
        matchUniv bytes p2 b
  | .imax a b =>
    seqM (matchTag2 bytes pos Univ.FLAG_IMAX 0) fun p1 =>
      seqM (matchUniv bytes p1 a) fun p2 =>
        matchUniv bytes p2 b
  | .var idx => matchTag2 bytes pos Univ.FLAG_VAR idx
termination_by u => sizeOf u
decreasing_by
  all_goals simp_wf
  all_goals try omega
  · have hEq := succInfoAux_eq (.succ inner) 0
    have hBase : (succInfoAux 0 (.succ inner)).2 = inner.succBase := by
      simpa [Univ.succBase] using congrArg Prod.snd hEq
    rw [hBase]
    have hle := Univ.succBase_sizeOf_le inner
    omega

private def univNodesLoop (univs : Array Univ) (i acc : Nat) : Nat :=
  if h : i < univs.size then
    univNodesLoop univs (i + 1) (acc + univs[i].nodeCount)
  else acc
termination_by univs.size - i

def univNodesFast (univs : Array Univ) : Nat :=
  univNodesLoop univs 0 0

/-! ### O(N) Spine Helpers & Zero-Allocation Expression Matcher -/

private def collectAppArgsCount (count : Nat) (acc : List Expr) : Expr → Nat × List Expr × Expr
  | .app f a => collectAppArgsCount (count + 1) (a :: acc) f
  | e => (count, acc, e)

private def countLam (acc : Nat) : Expr → Nat
  | .lam _ b => countLam (acc + 1) b
  | _ => acc

private def countAll (acc : Nat) : Expr → Nat
  | .all _ b => countAll (acc + 1) b
  | _ => acc

private def listNodeSum : List Expr → Nat
  | [] => 0
  | a :: as => a.nodeCount + listNodeSum as + 1

private theorem listNodeSum_append (l1 l2 : List Expr) :
    listNodeSum (l1 ++ l2) = listNodeSum l1 + listNodeSum l2 := by
  induction l1 with
  | nil => simp [listNodeSum]
  | cons a as ih => simp [listNodeSum, ih]; omega

private theorem expr_nodeCount_pos (e : Expr) : 1 ≤ e.nodeCount := by
  cases e <;> simp [Expr.nodeCount] <;> omega

private theorem collectAppArgsCount_eq (e : Expr) (n : Nat) (acc : List Expr) :
    collectAppArgsCount n acc e =
      (n + e.collectAppArgs.1.length, e.collectAppArgs.1 ++ acc, e.collectAppArgs.2) := by
  induction e generalizing n acc with
  | app f a ihf _ =>
    simp only [collectAppArgsCount, Expr.collectAppArgs, ihf, List.length_append,
      List.length_singleton, List.append_assoc, List.singleton_append]
    exact Prod.ext (by omega) rfl
  | sort | var | ref | recur | prj | str | nat | lam | all | letE | share =>
    simp [collectAppArgsCount, Expr.collectAppArgs]

private theorem collectAppArgs_listNodeSum_lt (fn arg : Expr) :
    listNodeSum (Expr.app fn arg).collectAppArgs.1 < (Expr.app fn arg).nodeCount := by
  have hsum : ∀ e : Expr, listNodeSum e.collectAppArgs.1 + e.collectAppArgs.2.nodeCount = e.nodeCount := by
    intro e
    induction e with
    | app f a ihf _ =>
      simp only [Expr.collectAppArgs, listNodeSum_append, listNodeSum, Expr.nodeCount]
      omega
    | sort | var | ref | recur | prj | str | nat | lam | all | letE | share =>
      simp [Expr.collectAppArgs, listNodeSum]
  have h1 := hsum (.app fn arg)
  have h2 := expr_nodeCount_pos (Expr.app fn arg).collectAppArgs.2
  omega

private theorem countLam_eq (e : Expr) (n : Nat) :
    countLam n e = n + e.collectLamBinders.1.length := by
  induction e generalizing n with
  | lam _ b _ ihb =>
    simp only [countLam, Expr.collectLamBinders, List.length_cons, ihb]
    omega
  | sort | var | ref | recur | prj | str | nat | app | all | letE | share =>
    simp [countLam, Expr.collectLamBinders]

private theorem countAll_eq (e : Expr) (n : Nat) :
    countAll n e = n + e.collectAllBinders.1.length := by
  induction e generalizing n with
  | all _ b _ ihb =>
    simp only [countAll, Expr.collectAllBinders, List.length_cons, ihb]
    omega
  | sort | var | ref | recur | prj | str | nat | app | lam | letE | share =>
    simp [countAll, Expr.collectAllBinders]

mutual

private def matchExpr (bytes : ByteArray) (pos : Nat) : Expr → Nat
  | .sort idx => matchTag4 bytes pos Expr.FLAG_SORT idx
  | .var idx => matchTag4 bytes pos Expr.FLAG_VAR idx
  | .ref refIdx univIdxs =>
    seqM (matchTag4 bytes pos Expr.FLAG_REF univIdxs.size.toUInt64) fun p1 =>
      seqM (matchTag0 bytes p1 refIdx) fun p2 =>
        matchArrayLoop matchTag0 bytes univIdxs 0 p2
  | .recur recIdx univIdxs =>
    seqM (matchTag4 bytes pos Expr.FLAG_REC univIdxs.size.toUInt64) fun p1 =>
      seqM (matchTag0 bytes p1 recIdx) fun p2 =>
        matchArrayLoop matchTag0 bytes univIdxs 0 p2
  | .prj typeRefIdx fieldIdx val =>
    seqM (matchTag4 bytes pos Expr.FLAG_PRJ fieldIdx) fun p1 =>
      seqM (matchTag0 bytes p1 typeRefIdx) fun p2 =>
        matchExpr bytes p2 val
  | .str refIdx => matchTag4 bytes pos Expr.FLAG_STR refIdx
  | .nat refIdx => matchTag4 bytes pos Expr.FLAG_NAT refIdx
  | .app fn arg =>
    let res := collectAppArgsCount 0 [] (.app fn arg)
    seqM (matchTag4 bytes pos Expr.FLAG_APP res.1.toUInt64) fun p1 =>
      seqM (matchExpr bytes p1 res.2.2) fun p2 =>
        matchExprList bytes p2 res.2.1
  | .lam ty body =>
    let n := countLam 1 body
    seqM (matchTag4 bytes pos Expr.FLAG_LAM n.toUInt64) fun p1 =>
      seqM (matchExpr bytes p1 ty) fun p2 =>
        matchLamTail bytes p2 body
  | .all ty body =>
    let n := countAll 1 body
    seqM (matchTag4 bytes pos Expr.FLAG_ALL n.toUInt64) fun p1 =>
      seqM (matchExpr bytes p1 ty) fun p2 =>
        matchAllTail bytes p2 body
  | .letE nonDep mode ty val body =>
    seqM (matchTag4 bytes pos Expr.FLAG_LET (LetMode.header nonDep mode)) fun p1 =>
      seqM (matchExpr bytes p1 ty) fun p2 =>
        seqM (matchExpr bytes p2 val) fun p3 =>
          matchExpr bytes p3 body
  | .share idx => matchTag4 bytes pos Expr.FLAG_SHARE idx
termination_by e => (e.nodeCount, 0)
decreasing_by
  all_goals simp_wf
  all_goals try (first | (simp [Expr.nodeCount]; omega) | exact Prod.Lex.left _ _ (by simp [Expr.nodeCount]; omega))
  · have hEq := collectAppArgsCount_eq (.app fn arg) 0 []
    have hBase : (collectAppArgsCount 0 [] (.app fn arg)).2.2 = (Expr.app fn arg).collectAppArgs.2 := by
      simpa using congrArg (fun x => x.2.2) hEq
    exact Prod.Lex.left _ _ (by rw [hBase]; exact Expr.collectAppArgs_base_nodeCount_lt fn arg)
  · have hEq := collectAppArgsCount_eq (.app fn arg) 0 []
    have hArgs : (collectAppArgsCount 0 [] (.app fn arg)).2.1 = (Expr.app fn arg).collectAppArgs.1 := by
      simpa using congrArg (fun x => x.2.1) hEq
    exact Prod.Lex.left _ _ (by rw [hArgs]; exact collectAppArgs_listNodeSum_lt fn arg)

private def matchLamTail (bytes : ByteArray) (pos : Nat) : Expr → Nat
  | .lam ty body =>
    seqM (matchExpr bytes pos ty) fun p1 =>
      matchLamTail bytes p1 body
  | base => matchExpr bytes pos base
termination_by e => (e.nodeCount, 1)
decreasing_by
  all_goals simp_wf
  · exact Prod.Lex.left _ _ (by simp [Expr.nodeCount]; omega)
  · simp [Expr.nodeCount]; omega
  · exact Prod.Lex.right _ (by omega)

private def matchAllTail (bytes : ByteArray) (pos : Nat) : Expr → Nat
  | .all ty body =>
    seqM (matchExpr bytes pos ty) fun p1 =>
      matchAllTail bytes p1 body
  | base => matchExpr bytes pos base
termination_by e => (e.nodeCount, 1)
decreasing_by
  all_goals simp_wf
  · exact Prod.Lex.left _ _ (by simp [Expr.nodeCount]; omega)
  · simp [Expr.nodeCount]; omega
  · exact Prod.Lex.right _ (by omega)

private def matchExprList (bytes : ByteArray) (pos : Nat) : List Expr → Nat
  | [] => if pos ≤ bytes.size then pos + 1 else 0
  | a :: as =>
    seqM (matchExpr bytes pos a) fun p1 =>
      matchExprList bytes p1 as
termination_by l => (listNodeSum l, 1)
decreasing_by
  all_goals simp_wf
  · exact Prod.Lex.left _ _ (by simp [listNodeSum]; omega)
  · simp [listNodeSum]; have := expr_nodeCount_pos a; omega

end

/-! ### Constant & Binder Matchers -/

private def matchDefAssertsExt (bytes : ByteArray) (pos : Nat) (a : DefAsserts) : Nat :=
  if a.extCode != 0 then matchU8 bytes pos a.extCode
  else if pos ≤ bytes.size then pos + 1 else 0

private def matchDefinition (bytes : ByteArray) (pos : Nat) (d : Definition) : Nat :=
  seqM (matchU8 bytes pos (packDefinitionFlags d)) fun p1 =>
    seqM (matchDefAssertsExt bytes p1 d.asserts) fun p2 =>
      seqM (matchTag0 bytes p2 d.lvls) fun p3 =>
        seqM (matchExpr bytes p3 d.typ) fun p4 =>
          matchExpr bytes p4 d.value

private def matchRecursorRule (bytes : ByteArray) (pos : Nat) (r : RecursorRule) : Nat :=
  seqM (matchTag0 bytes pos r.fields) fun p1 =>
    matchExpr bytes p1 r.rhs

private def matchRecursor (bytes : ByteArray) (pos : Nat) (r : Recursor) : Nat :=
  seqM (matchU8 bytes pos (packBools [r.k, r.isUnsafe])) fun p1 =>
    seqM (matchTag0 bytes p1 r.lvls) fun p2 =>
      seqM (matchTag0 bytes p2 r.params) fun p3 =>
        seqM (matchTag0 bytes p3 r.indices) fun p4 =>
          seqM (matchTag0 bytes p4 r.motives) fun p5 =>
            seqM (matchTag0 bytes p5 r.minors) fun p6 =>
              seqM (matchExpr bytes p6 r.typ) fun p7 =>
                seqM (matchTag0 bytes p7 r.rules.size.toUInt64) fun p8 =>
                  matchArrayLoop matchRecursorRule bytes r.rules 0 p8

private def matchAxiom (bytes : ByteArray) (pos : Nat) (a : Axiom) : Nat :=
  seqM (matchU8 bytes pos (if a.isUnsafe then 1 else 0)) fun p1 =>
    seqM (matchTag0 bytes p1 a.lvls) fun p2 =>
      matchExpr bytes p2 a.typ

private def matchQuotient (bytes : ByteArray) (pos : Nat) (q : Quotient) : Nat :=
  let k : UInt8 := match q.kind with | .type => 0 | .ctor => 1 | .lift => 2 | .ind => 3
  seqM (matchU8 bytes pos k) fun p1 =>
    seqM (matchTag0 bytes p1 q.lvls) fun p2 =>
      matchExpr bytes p2 q.typ

private def matchFieldMode (bytes : ByteArray) (pos : Nat) (m : FieldMode) : Nat :=
  matchU8 bytes pos m.toCode

private def matchConstructor (bytes : ByteArray) (pos : Nat) (c : Constructor) : Nat :=
  seqM (matchU8 bytes pos (packConstructorFlags c)) fun p1 =>
    seqM (matchTag0 bytes p1 c.lvls) fun p2 =>
      seqM (matchTag0 bytes p2 c.cidx) fun p3 =>
        seqM (matchTag0 bytes p3 c.params) fun p4 =>
          seqM (matchTag0 bytes p4 c.fields) fun p5 =>
            seqM (matchArrayLoop matchFieldMode bytes c.fieldModes.toArray 0 p5) fun p6 =>
              matchExpr bytes p6 c.typ

private def matchInductive (bytes : ByteArray) (pos : Nat) (i : Inductive) : Nat :=
  seqM (matchU8 bytes pos (packBools [i.isUnsafe])) fun p1 =>
    seqM (matchTag0 bytes p1 i.lvls) fun p2 =>
      seqM (matchTag0 bytes p2 i.params) fun p3 =>
        seqM (matchTag0 bytes p3 i.indices) fun p4 =>
          seqM (matchExpr bytes p4 i.typ) fun p5 =>
            seqM (matchTag0 bytes p5 i.ctors.size.toUInt64) fun p6 =>
              matchArrayLoop matchConstructor bytes i.ctors 0 p6

private def matchMutConst (bytes : ByteArray) (pos : Nat) : MutConst → Nat
  | .defn d => seqM (matchU8 bytes pos 0) fun p1 => matchDefinition bytes p1 d
  | .indc i => seqM (matchU8 bytes pos 1) fun p1 => matchInductive bytes p1 i
  | .recr r => seqM (matchU8 bytes pos 2) fun p1 => matchRecursor bytes p1 r

private def matchConstantInfo (bytes : ByteArray) (pos : Nat) : ConstantInfo → Nat
  | .defn d => seqM (matchTag4 bytes pos Constant.FLAG ConstantInfo.CONST_DEFN) fun p1 => matchDefinition bytes p1 d
  | .recr r => seqM (matchTag4 bytes pos Constant.FLAG ConstantInfo.CONST_RECR) fun p1 => matchRecursor bytes p1 r
  | .axio a => seqM (matchTag4 bytes pos Constant.FLAG ConstantInfo.CONST_AXIO) fun p1 => matchAxiom bytes p1 a
  | .quot q => seqM (matchTag4 bytes pos Constant.FLAG ConstantInfo.CONST_QUOT) fun p1 => matchQuotient bytes p1 q
  | .cPrj p =>
    seqM (matchTag4 bytes pos Constant.FLAG ConstantInfo.CONST_CPRJ) fun p1 =>
      seqM (matchTag0 bytes p1 p.idx) fun p2 =>
        seqM (matchTag0 bytes p2 p.cidx) fun p3 =>
          matchAddr bytes p3 p.block
  | .rPrj p =>
    seqM (matchTag4 bytes pos Constant.FLAG ConstantInfo.CONST_RPRJ) fun p1 =>
      seqM (matchTag0 bytes p1 p.idx) fun p2 =>
        matchAddr bytes p2 p.block
  | .iPrj p =>
    seqM (matchTag4 bytes pos Constant.FLAG ConstantInfo.CONST_IPRJ) fun p1 =>
      seqM (matchTag0 bytes p1 p.idx) fun p2 =>
        matchAddr bytes p2 p.block
  | .dPrj p =>
    seqM (matchTag4 bytes pos Constant.FLAG ConstantInfo.CONST_DPRJ) fun p1 =>
      seqM (matchTag0 bytes p1 p.idx) fun p2 =>
        matchAddr bytes p2 p.block
  | .muts ms =>
    seqM (matchTag4 bytes pos Constant.FLAG_MUTS ms.size.toUInt64) fun p1 =>
      matchArrayLoop matchMutConst bytes ms 0 p1

private def matchBinderNode (bytes : ByteArray) (pos : Nat) : BinderNode → Nat
  | .never m => matchU8 bytes pos (binderNodeByte 0 m)
  | .zero m => matchU8 bytes pos (binderNodeByte 1 m)
  | .ifAllZero params m =>
    seqM (matchU8 bytes pos (binderNodeByte 2 m)) fun p1 =>
      seqM (matchTag0 bytes p1 params.size.toUInt64) fun p2 =>
        matchArrayLoop matchTag0 bytes params 0 p2
  | .share variant =>
    seqM (matchU8 bytes pos 3) fun p1 =>
      matchTag0 bytes p1 variant
  | .undecided m => matchU8 bytes pos (binderNodeByte 4 m)

private def matchBinderBlock (bytes : ByteArray) (pos : Nat) (b : BinderBlock) : Nat :=
  seqM (matchU8 bytes pos (if b.shared then 1 else 0)) fun p1 =>
    seqM (matchTag0 bytes p1 b.index) fun p2 =>
      seqM (matchTag0 bytes p2 b.variant) fun p3 =>
        seqM (matchTag0 bytes p3 b.nodes.size.toUInt64) fun p4 =>
          matchArrayLoop matchBinderNode bytes b.nodes 0 p4

private def matchBinders (bytes : ByteArray) (pos : Nat) (blocks : Array BinderBlock) : Nat :=
  seqM (matchTag0 bytes pos blocks.size.toUInt64) fun p1 =>
    matchArrayLoop matchBinderBlock bytes blocks 0 p1

private def matchConstant (bytes : ByteArray) (pos : Nat) (c : Constant) : Nat :=
  seqM (matchConstantInfo bytes pos c.info) fun p1 =>
    seqM (matchTag0 bytes p1 c.sharing.size.toUInt64) fun p2 =>
      seqM (matchArrayLoop matchExpr bytes c.sharing 0 p2) fun p3 =>
        seqM (matchTag0 bytes p3 c.refs.size.toUInt64) fun p4 =>
          seqM (matchArrayLoop matchAddr bytes c.refs 0 p4) fun p5 =>
            seqM (matchTag0 bytes p5 c.univs.size.toUInt64) fun p6 =>
              seqM (matchArrayLoop matchUniv bytes c.univs 0 p6) fun p7 =>
                matchBinders bytes p7 c.binders

/-- Zero-allocation streaming predicate deciding whether `Ixon.serConstant c = bytes`
(and, when `bytes.size < UInt64.size` and `univNodesFast c.univs ≤ maxUnivNodes`,
simultaneously guaranteeing `WireCheck.validConstant c = true` and
`Bounded.deConstant maxBytes maxUnivNodes bytes = .ok c`). -/
def serConstantMatches (c : Constant) (bytes : ByteArray) : Bool :=
  matchConstant bytes 0 c == bytes.size + 1

/-! ## Part 2: Self-Contained Soundness Proofs (`Writes`, `ReadsAt`, `validConstant`) -/

private theorem step_eq {r next : Nat} {k : Nat → Nat}
    (h : seqM r k = next + 1) :
    ∃ r1, r = r1 + 1 ∧ k r1 = next + 1 := by
  unfold seqM at h
  cases r with
  | zero => simp at h
  | succ r1 => exact ⟨r1, rfl, by simpa using h⟩

private def Writes (p : PutM Unit) (bs : ByteArray) : Prop :=
  ∀ before, p before = ((), before ++ bs)

private def MatchesAt (p : PutM Unit) (bytes : ByteArray) (pos pos' : Nat) : Prop :=
  pos ≤ pos' ∧ pos' ≤ bytes.size ∧ Writes p (bytes.extract pos pos')

private def ReadsAt {α : Type} (g : GetM α) (bytes : ByteArray) (pos pos' : Nat) (v : α) : Prop :=
  g { idx := pos, bytes } = .ok v { idx := pos', bytes }

private theorem byteArray_extract_empty (bytes : ByteArray) (pos : Nat) :
    bytes.extract pos pos = ByteArray.empty := by
  apply ByteArray.ext; apply Array.ext
  · change (bytes.extract pos pos).size = 0; rw [ByteArray.size_extract]; omega
  · intro i hi _; have h1 : i < (bytes.extract pos pos).size := hi; rw [ByteArray.size_extract] at h1; omega

private theorem byteArray_extract_full (bytes : ByteArray) :
    bytes.extract 0 bytes.size = bytes := by
  apply ByteArray.ext; apply Array.ext
  · change (bytes.extract 0 bytes.size).size = bytes.size; rw [ByteArray.size_extract]; simp
  · intro i hi1 hi2
    have h1 : i < (bytes.extract 0 bytes.size).size := hi1
    change (bytes.extract 0 bytes.size)[i]'h1 = bytes[i]'hi2
    rw [ByteArray.getElem_extract]; simp

private theorem byteArray_extract_append (bytes : ByteArray) {pos p1 p2 : Nat}
    (h1 : pos ≤ p1) (h2 : p1 ≤ p2) (h3 : p2 ≤ bytes.size) :
    bytes.extract pos p1 ++ bytes.extract p1 p2 = bytes.extract pos p2 := by
  apply ByteArray.ext; apply Array.ext
  · change (bytes.extract pos p1 ++ bytes.extract p1 p2).size = (bytes.extract pos p2).size
    rw [ByteArray.size_append, ByteArray.size_extract, ByteArray.size_extract, ByteArray.size_extract]; omega
  · intro i hi1 hi2
    have ha : i < (bytes.extract pos p1 ++ bytes.extract p1 p2).size := hi1
    have hb : i < (bytes.extract pos p2).size := hi2
    change (bytes.extract pos p1 ++ bytes.extract p1 p2)[i]'ha = (bytes.extract pos p2)[i]'hb
    have hs1 : (bytes.extract pos p1).size = p1 - pos := by rw [ByteArray.size_extract]; omega
    by_cases hlt : i < (bytes.extract pos p1).size
    · rw [ByteArray.getElem_append_left hlt, ByteArray.getElem_extract, ByteArray.getElem_extract]
    · rw [ByteArray.getElem_append_right (Nat.le_of_not_lt hlt),
        ByteArray.getElem_extract, ByteArray.getElem_extract]
      congr 1; omega

private theorem byteArray_extract_singleton (bytes : ByteArray) (pos : Nat) (h : pos < bytes.size) :
    bytes.extract pos (pos + 1) = ByteArray.mk #[bytes[pos]'h] := by
  apply ByteArray.ext; apply Array.ext
  · change (bytes.extract pos (pos + 1)).size = 1; rw [ByteArray.size_extract]; omega
  · intro i hi1 _
    have h1 : i < (bytes.extract pos (pos + 1)).size := hi1
    have hsz : (bytes.extract pos (pos + 1)).size = 1 := by rw [ByteArray.size_extract]; omega
    have hi0 : i = 0 := by omega
    subst hi0
    change (bytes.extract pos (pos + 1))[0]'h1 = bytes[pos]'h
    rw [ByteArray.getElem_extract]; simp

private theorem Writes.pure : Writes (pure ()) ByteArray.empty := by
  intro before; simp [Pure.pure, StateT.pure]

private theorem Writes.bind {p q : PutM Unit} {b1 b2 : ByteArray}
    (hp : Writes p b1) (hq : Writes q b2) : Writes (do p; q) (b1 ++ b2) := by
  intro before
  change (match p before with | (_, s) => q s) = ((), before ++ (b1 ++ b2))
  rw [hp before]; dsimp only
  rw [hq (before ++ b1), ByteArray.append_assoc]

private theorem Writes.runPut {p : PutM Unit} {bs : ByteArray} (h : Writes p bs) :
    Ixon.runPut p = bs := by
  unfold Ixon.runPut StateT.run
  rw [h ByteArray.empty]; simp

private theorem putU8_writes (b : UInt8) : Writes (putU8 b) (ByteArray.mk #[b]) := by
  intro before
  simp only [putU8, StateT.modifyGet]
  change ((), before.push b) = ((), before ++ ByteArray.mk #[b])
  congr 1; apply ByteArray.ext; apply Array.ext
  · change (before.push b).size = (before ++ ByteArray.mk #[b]).size
    rw [ByteArray.size_push, ByteArray.size_append]; rfl
  · intro i hi1 hi2
    have h1 : i < (before.push b).size := hi1
    have h2 : i < (before ++ ByteArray.mk #[b]).size := hi2
    change (before.push b)[i]'h1 = (before ++ ByteArray.mk #[b])[i]'h2
    by_cases hlt : i < before.size
    · rw [ByteArray.getElem_append_left hlt]; exact Array.getElem_push_lt hlt
    · have h1' : i < before.size + 1 := by simpa [ByteArray.size_push] using h1
      have heq : i = before.size := by omega
      subst heq
      rw [ByteArray.getElem_append_right (Nat.le_refl _)]
      have hL : (before.push b)[before.size]'h1 = b := by
        change (before.data.push b)[before.data.size]'(by simp) = b
        exact Array.getElem_push_eq
      have hR : (ByteArray.mk #[b])[before.size - before.size]'(by rw [Nat.sub_self]; show 0 < 1; omega) = b := by
        simp only [Nat.sub_self]; rfl
      exact hL.trans hR.symm

private theorem putBytes_writes (x : ByteArray) : Writes (putBytes x) x := by
  intro before; simp [putBytes, StateT.modifyGet]; rfl

private theorem MatchesAt.pure {bytes : ByteArray} {pos : Nat} (h : pos ≤ bytes.size) :
    MatchesAt (pure ()) bytes pos pos := by
  refine ⟨Nat.le_refl _, h, ?_⟩; rw [byteArray_extract_empty]; exact Writes.pure

private theorem MatchesAt.seq {p q : PutM Unit} {bytes : ByteArray} {pos p1 p2 : Nat}
    (hp : MatchesAt p bytes pos p1) (hq : MatchesAt q bytes p1 p2) :
    MatchesAt (do p; q) bytes pos p2 := by
  refine ⟨Nat.le_trans hp.1 hq.1, hq.2.1, ?_⟩
  rw [← byteArray_extract_append bytes hp.1 hq.1 hq.2.1]
  exact Writes.bind hp.2.2 hq.2.2

private theorem MatchesAt.seqRight {p q : PutM Unit} {bytes : ByteArray} {pos p1 p2 : Nat}
    (hp : MatchesAt p bytes pos p1) (hq : MatchesAt q bytes p1 p2) :
    MatchesAt (p *> q) bytes pos p2 := MatchesAt.seq hp hq

private theorem ReadsAt.pure {α : Type} {bytes : ByteArray} {pos : Nat} (v : α) :
    ReadsAt (pure v) bytes pos pos v := rfl

private theorem ReadsAt.bind {α β : Type} {g : GetM α} {k : α → GetM β}
    {bytes : ByteArray} {pos p1 p2 : Nat} {v : α} {w : β}
    (hg : ReadsAt g bytes pos p1 v) (hk : ReadsAt (k v) bytes p1 p2 w) :
    ReadsAt (g >>= k) bytes pos p2 w := by
  unfold ReadsAt at hg hk ⊢
  change EStateM.bind g k { idx := pos, bytes } = _
  rw [EStateM.bind, hg]; exact hk

private theorem ReadsAt.map {α β : Type} {f : α → β} {g : GetM α}
    {bytes : ByteArray} {pos p1 : Nat} {v : α}
    (hg : ReadsAt g bytes pos p1 v) :
    ReadsAt (f <$> g) bytes pos p1 (f v) := by
  unfold ReadsAt at hg ⊢
  change EStateM.map f g { idx := pos, bytes } = _
  rw [EStateM.map, hg]

private theorem ReadsAt.checkCount {bytes : ByteArray} {pos : Nat} (count : UInt64)
    (minBytes : Nat) (h : count.toNat * minBytes ≤ bytes.size - pos) :
    ReadsAt (Ixon.checkCount count minBytes) bytes pos pos () := by
  unfold ReadsAt Ixon.checkCount
  change EStateM.bind EStateM.get _ ({ idx := pos, bytes } : GetState) = _
  simp only [EStateM.bind, EStateM.get]
  have hnot : ¬ count.toNat * minBytes > bytes.size - pos := by omega
  simp only [hnot, ↓reduceIte]; rfl

/-! ### Primitive Matcher Soundness (`MatchesAt` + `ReadsAt`) -/

private theorem matchU8_sound (bytes : ByteArray) (pos : Nat) (b : UInt8) (pos' : Nat)
    (h : matchU8 bytes pos b = pos' + 1) :
    pos' = pos + 1 ∧ MatchesAt (putU8 b) bytes pos pos' ∧ ReadsAt getU8 bytes pos pos' b := by
  unfold matchU8 at h
  split at h; · next hlt =>
    split at h; · next hbeq =>
      have heq : bytes[pos]'hlt = b := beq_iff_eq.mp hbeq
      have hp : pos' = pos + 1 := by omega
      subst hp
      refine ⟨rfl, ⟨by omega, by omega, ?_⟩, ?_⟩
      · rw [byteArray_extract_singleton bytes pos hlt, heq]; exact putU8_writes b
      · unfold ReadsAt getU8
        change EStateM.bind EStateM.get _ ({ idx := pos, bytes } : GetState) = _
        simp only [EStateM.bind, EStateM.get, hlt, ↓reduceIte]
        change EStateM.bind (EStateM.set _) _ ({ idx := pos, bytes } : GetState) = _
        simp only [EStateM.bind, EStateM.set, pure, EStateM.pure, EStateM.Result.ok.injEq, and_true]
        rw [getElem!_pos bytes pos hlt, heq]
    · omega
  · omega

private theorem matchBool_reads (bytes : ByteArray) (pos pos' : Nat) (b : Bool)
    (h : ReadsAt getU8 bytes pos pos' (if b then 1 else 0)) :
    ReadsAt (Serialize.get : GetM Bool) bytes pos pos' b := by
  change ReadsAt (getU8 >>= fun v => match v with | 0 => pure false | 1 => pure true | e => throw s!"expected Bool (0 or 1), got {e}")
    bytes pos pos' b
  refine ReadsAt.bind h ?_
  cases b <;> exact ReadsAt.pure _

private theorem matchAddr64Loop_sound (bytes target : ByteArray) (pos : Nat)
    (ht : target.size = 64) (hb : pos + 64 ≤ bytes.size) :
    ∀ (k : Nat), k ≤ 8 → ∀ (pos' : Nat),
      matchAddr64Loop bytes target pos (64 - 8 * k) ht hb = pos' + 1 →
      pos' = pos + 64 ∧
      ∀ (j : Nat) (hj : j < target.size) (hlt : pos + j < bytes.size), 64 - 8 * k ≤ j →
        bytes[pos + j]'hlt = target[j]'hj := by
  intro k
  induction k with
  | zero =>
    intro _ pos' h; unfold matchAddr64Loop at h
    simp only [Nat.mul_zero, Nat.sub_zero, show ¬ (64 + 8 ≤ 64) by omega, ↓reduceDIte] at h
    exact ⟨by omega, fun j hj _ hij => by omega⟩
  | succ k ih =>
    intro hk pos' h; unfold matchAddr64Loop at h
    have h8 : 64 - 8 * (k + 1) + 8 ≤ 64 := by omega
    simp only [h8, ↓reduceDIte] at h
    split at h; · next hbeq =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hbeq
      obtain ⟨⟨⟨⟨⟨⟨⟨b0, b1⟩, b2⟩, b3⟩, b4⟩, b5⟩, b6⟩, b7⟩ := hbeq
      have hstep : 64 - 8 * (k + 1) + 8 = 64 - 8 * k := by omega
      rw [hstep] at h
      have hrec := ih (by omega) pos' h
      refine ⟨hrec.1, fun j hj hlt hij => ?_⟩
      by_cases hge : 64 - 8 * k ≤ j
      · exact hrec.2 j hj hlt hge
      · have hrel : j = 64 - 8 * (k + 1) ∨ j = 64 - 8 * (k + 1) + 1 ∨
            j = 64 - 8 * (k + 1) + 2 ∨ j = 64 - 8 * (k + 1) + 3 ∨
            j = 64 - 8 * (k + 1) + 4 ∨ j = 64 - 8 * (k + 1) + 5 ∨
            j = 64 - 8 * (k + 1) + 6 ∨ j = 64 - 8 * (k + 1) + 7 := by omega
        rcases hrel with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact b0
        · simpa [Nat.add_assoc] using b1
        · simpa [Nat.add_assoc] using b2
        · simpa [Nat.add_assoc] using b3
        · simpa [Nat.add_assoc] using b4
        · simpa [Nat.add_assoc] using b5
        · simpa [Nat.add_assoc] using b6
        · simpa [Nat.add_assoc] using b7
    · omega

private theorem matchAddr_sound (bytes : ByteArray) (pos : Nat) (a : Address) (pos' : Nat)
    (h : matchAddr bytes pos a = pos' + 1) :
    pos < pos' ∧ a.hash.size = 64 ∧
    MatchesAt (Serialize.put a) bytes pos pos' ∧
    ReadsAt (Serialize.get : GetM Address) bytes pos pos' a := by
  unfold matchAddr at h
  split at h; · next hsz =>
    split at h; · next hle =>
      have hloop := matchAddr64Loop_sound bytes a.hash pos hsz hle 8 (Nat.le_refl _) pos' h
      have hex : bytes.extract pos pos' = a.hash := by
        apply ByteArray.ext; apply Array.ext
        · change (bytes.extract pos pos').size = a.hash.size; rw [ByteArray.size_extract]; omega
        · intro j hj1 hj2
          have h1 : j < (bytes.extract pos pos').size := hj1
          change (bytes.extract pos pos')[j]'h1 = a.hash[j]'hj2
          rw [ByteArray.getElem_extract]
          have hjlt : j < a.hash.size := hj2
          exact hloop.2 j hjlt (by omega) (Nat.zero_le j)
      refine ⟨by omega, hsz, ⟨by omega, by omega, ?_⟩, ?_⟩
      · rw [hex]; exact putBytes_writes a.hash
      · have hget : ReadsAt (getBytes 64) bytes pos pos' a.hash := by
          unfold ReadsAt getBytes
          change EStateM.bind EStateM.get _ ({ idx := pos, bytes } : GetState) = _
          simp only [EStateM.bind, EStateM.get, hle, ↓reduceIte]
          change EStateM.bind (EStateM.set _) _ ({ idx := pos, bytes } : GetState) = _
          simp only [EStateM.bind, EStateM.set, pure, EStateM.pure, EStateM.Result.ok.injEq]
          have hp : pos + 64 = pos' := by omega
          rw [hp, hex]; exact ⟨rfl, rfl⟩
        have hmap := ReadsAt.map (f := Address.mk) hget
        cases a; exact hmap
    · omega
  · omega

private theorem u64_recombine_byte (x : UInt64) :
    x.toUInt8.toUInt64 ||| ((x >>> 8) <<< 8) = x := by
  apply UInt64.eq_of_toBitVec_eq
  ext i hi
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt8.toBitVec_toUInt64,
    UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, BitVec.getElem_or, BitVec.getElem_setWidth]
  by_cases h8 : i < 8
  · simp [h8, BitVec.getLsbD_eq_getElem, hi]
  · simp [h8, show 8 + (i - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi]

private theorem u64_shiftRight_8_lt (x : UInt64) (len : Nat) (h : x.toNat < 2 ^ (8 * (len + 1))) :
    (x >>> 8).toNat < 2 ^ (8 * len) := by
  have hs : (x >>> 8).toNat = x.toNat / 256 := by
    rw [UInt64.toNat_shiftRight]
    have h8 : (8 : UInt64).toNat % 64 = 8 := by decide
    rw [h8, Nat.shiftRight_eq_div_pow]
  rw [hs]
  have hpow : 2 ^ (8 * (len + 1)) = 2 ^ (8 * len) * 256 := by
    rw [show 8 * (len + 1) = 8 * len + 8 by omega, Nat.pow_add]
  omega

private theorem matchU64TrimmedLEAux_sound (bytes : ByteArray) :
    ∀ (len pos : Nat) (x : UInt64) (pos' : Nat),
      matchU64TrimmedLEAux bytes pos x len = pos' + 1 →
      pos' = pos + len ∧
      MatchesAt (putU64TrimmedLEAux x len) bytes pos pos' ∧
      (x.toNat < 2 ^ (8 * len) → ReadsAt (getU64TrimmedLEAux len) bytes pos pos' x)
  | 0, pos, x, pos', h => by
    unfold matchU64TrimmedLEAux at h
    split at h; · next hle =>
      have hp : pos' = pos := by omega
      subst hp
      refine ⟨rfl, MatchesAt.pure hle, fun hx => ?_⟩
      have hx0 : x = 0 := UInt64.toNat_inj.mp (by change x.toNat = 0; simp at hx; omega)
      subst hx0; exact ReadsAt.pure 0
    · omega
  | len + 1, pos, x, pos', h => by
    unfold matchU64TrimmedLEAux at h
    obtain ⟨r1, hm1, h⟩ := step_eq h
    have h1 := matchU8_sound bytes pos x.toUInt8 r1 hm1
    have h2 := matchU64TrimmedLEAux_sound bytes len r1 (x >>> 8) pos' h
    refine ⟨by omega, ?_, fun hx => ?_⟩
    · unfold putU64TrimmedLEAux; exact MatchesAt.seq h1.2.1 h2.2.1
    · unfold getU64TrimmedLEAux
      have hr2 := h2.2.2 (u64_shiftRight_8_lt x len hx)
      refine ReadsAt.bind h1.2.2 ?_
      refine ReadsAt.bind hr2 ?_
      rw [u64_recombine_byte]
      exact ReadsAt.pure x

private theorem tagNHeader_div_mod (f : Nat) (flag : UInt8) (p : Nat)
    (hf : f = 0 ∨ f = 2 ∨ f = 4) (hflag : flag.toNat < 2 ^ f) (hp : p < 2 ^ (8 - f)) :
    (tagNHeader f flag p).toNat / 2 ^ (8 - f) = flag.toNat ∧
    (tagNHeader f flag p).toNat % 2 ^ (8 - f) = p := by
  have hlt256 : flag.toNat * 2 ^ (8 - f) + p < 256 := by
    rcases hf with rfl | rfl | rfl <;> simp at hflag hp ⊢ <;> omega
  have hval : (tagNHeader f flag p).toNat = flag.toNat * 2 ^ (8 - f) + p := by
    unfold tagNHeader
    change (flag.toNat * 2 ^ (8 - f) + p) % 256 = _
    exact Nat.mod_eq_of_lt hlt256
  rw [hval]
  have hpos : 0 < 2 ^ (8 - f) := Nat.two_pow_pos _
  constructor
  · rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hp, Nat.add_zero]
  · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hp]

private theorem readsAt_getTagNWide_helper (bytes : ByteArray) (f : Nat) (flag : UInt8)
    (value : UInt64) (pos r1 pos' : Nat) (code len base : Nat)
    (hf : f = 0 ∨ f = 2 ∨ f = 4) (hfl : flag.toNat < 2 ^ f)
    (hcodeLt : code ≤ 3)
    (hbase : base ≤ value.toNat)
    (hdiff : value.toNat - base < 2 ^ (8 * len))
    (hspec : (code = 0 ∧ len = 2 ∧ base = tagNEnd2 f) ∨
             (code = 1 ∧ len = 3 ∧ base = tagNEnd3 f) ∨
             (code = 2 ∧ len = 4 ∧ base = tagNEnd4 f) ∨
             (code = 3 ∧ len = 8 ∧ base = tagNEnd5 f))
    (hu1 : ReadsAt getU8 bytes pos r1 (tagNHeader f flag (2 ^ (8 - f - 1) + 2 ^ (8 - f - 2) + code)))
    (hu2 : (value.toNat - base).toUInt64.toNat < 2 ^ (8 * len) →
      ReadsAt (getU64TrimmedLEAux len) bytes r1 pos' (value.toNat - base).toUInt64) :
    ReadsAt (getTagN f) bytes pos pos' ⟨flag, value⟩ := by
  have hlt64 : value.toNat < 2 ^ 64 := value.toBitVec.isLt
  have hdm := tagNHeader_div_mod f flag (2 ^ (8 - f - 1) + 2 ^ (8 - f - 2) + code) hf hfl (by
    rcases hf with rfl | rfl | rfl <;> simp <;> omega)
  unfold getTagN
  refine ReadsAt.bind hu1 ?_
  dsimp only; rw [hdm.1, hdm.2]
  have hnot1 : ¬ 2 ^ (8 - f - 1) + 2 ^ (8 - f - 2) + code < 2 ^ (8 - f - 1) := by
    rcases hf with rfl | rfl | rfl <;> omega
  have hnot2 : ¬ 2 ^ (8 - f - 1) + 2 ^ (8 - f - 2) + code - 2 ^ (8 - f - 1) < 2 ^ (8 - f - 2) := by
    rcases hf with rfl | rfl | rfl <;> omega
  have hcd : 2 ^ (8 - f - 1) + 2 ^ (8 - f - 2) + code - 2 ^ (8 - f - 1) - 2 ^ (8 - f - 2) = code := by
    rcases hf with rfl | rfl | rfl <;> omega
  simp only [hnot1, hnot2, ↓reduceIte, hcd, UInt8.ofNat_toNat]
  have hm : (value.toNat - base).toUInt64.toNat = value.toNat - base := by
    change (value.toNat - base) % 2 ^ 64 = _; exact Nat.mod_eq_of_lt (by omega)
  have hxLt : (value.toNat - base).toUInt64.toNat < 2 ^ (8 * len) := by rw [hm]; exact hdiff
  have hsum : base + (value.toNat - base).toUInt64.toNat = value.toNat := by rw [hm]; omega
  unfold getTagNWide
  rcases hspec with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · simp only [↓reduceIte]
    refine ReadsAt.bind (hu2 hxLt) ?_
    simp only [hsum, Nat.toUInt64, UInt64.ofNat_toNat]; exact ReadsAt.pure (⟨flag, value⟩ : TagN)
  · simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
    refine ReadsAt.bind (hu2 hxLt) ?_
    simp only [hsum, Nat.toUInt64, UInt64.ofNat_toNat]; exact ReadsAt.pure (⟨flag, value⟩ : TagN)
  · simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
    refine ReadsAt.bind (hu2 hxLt) ?_
    simp only [hsum, Nat.toUInt64, UInt64.ofNat_toNat]; exact ReadsAt.pure (⟨flag, value⟩ : TagN)
  · simp only [show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide,
      show (3 : Nat) ≠ 2 by decide, ↓reduceIte]
    refine ReadsAt.bind (hu2 hxLt) ?_
    rw [hsum]
    simp only [hlt64, ↓reduceIte, Nat.toUInt64, UInt64.ofNat_toNat]
    exact ReadsAt.pure (⟨flag, value⟩ : TagN)

private theorem matchTagNSlow_sound (bytes : ByteArray) (pos f : Nat) (flag : UInt8)
    (value : UInt64) (pos' : Nat) (h : matchTagNSlow bytes pos f flag value = pos' + 1) :
    pos < pos' ∧ MatchesAt (putTagN f flag value) bytes pos pos' ∧
    ((f = 0 ∨ f = 2 ∨ f = 4) → flag.toNat < 2 ^ f →
      ReadsAt (getTagN f) bytes pos pos' ⟨flag, value⟩) := by
  have hlt64 : value.toNat < 2 ^ 64 := value.toBitVec.isLt
  unfold matchTagNSlow at h
  unfold putTagN
  dsimp only at h ⊢
  split at h
  · next h1 =>
    simp only [h1, ↓reduceIte]
    have hu := matchU8_sound bytes pos _ pos' h
    refine ⟨by omega, hu.2.1, fun hf hfl => ?_⟩
    have hdm := tagNHeader_div_mod f flag value.toNat hf hfl (by
      rcases hf with rfl | rfl | rfl <;> simp [tagNEnd1] at h1 ⊢ <;> omega)
    unfold getTagN
    refine ReadsAt.bind hu.2.2 ?_
    dsimp only; rw [hdm.1, hdm.2]
    have hpl : value.toNat < 2 ^ (8 - f - 1) := by simpa [tagNEnd1] using h1
    simp only [hpl, ↓reduceIte, UInt8.ofNat_toNat, UInt64.ofNat_toNat]
    exact ReadsAt.pure (⟨flag, value⟩ : TagN)
  · next h1 =>
    simp only [h1, ↓reduceIte]
    split at h
    · next h2 =>
      simp only [h2, ↓reduceIte]
      obtain ⟨r1, hm1, h⟩ := step_eq h
      have hu1 := matchU8_sound bytes pos _ r1 hm1
      have hu2 := matchU8_sound bytes r1 _ pos' h
      refine ⟨by omega, MatchesAt.seq hu1.2.1 hu2.2.1, fun hf hfl => ?_⟩
      have hdm := tagNHeader_div_mod f flag (2 ^ (8 - f - 1) + (value.toNat - tagNEnd1 f) / 256) hf hfl (by
        rcases hf with rfl | rfl | rfl <;> simp [tagNEnd1, tagNEnd2] at h1 h2 ⊢ <;> omega)
      unfold getTagN
      refine ReadsAt.bind hu1.2.2 ?_
      dsimp only; rw [hdm.1, hdm.2]
      have hnot1 : ¬ 2 ^ (8 - f - 1) + (value.toNat - tagNEnd1 f) / 256 < 2 ^ (8 - f - 1) := by omega
      have hcond2 : 2 ^ (8 - f - 1) + (value.toNat - tagNEnd1 f) / 256 - 2 ^ (8 - f - 1) < 2 ^ (8 - f - 2) := by
        rcases hf with rfl | rfl | rfl <;> simp [tagNEnd1, tagNEnd2] at h1 h2 ⊢ <;> omega
      simp only [hnot1, hcond2, ↓reduceIte]
      refine ReadsAt.bind hu2.2.2 ?_
      have hlo : ((value.toNat - tagNEnd1 f) % 256).toUInt8.toNat = (value.toNat - tagNEnd1 f) % 256 := by
        change ((value.toNat - tagNEnd1 f) % 256) % 256 = _; simp
      have hrec : tagNEnd1 f + (2 ^ (8 - f - 1) + (value.toNat - tagNEnd1 f) / 256 - 2 ^ (8 - f - 1)) * 256 +
          ((value.toNat - tagNEnd1 f) % 256).toUInt8.toNat = value.toNat := by
        rw [hlo]; rcases hf with rfl | rfl | rfl <;> simp [tagNEnd1] at h1 ⊢ <;> omega
      simp only [hrec, UInt8.ofNat_toNat, UInt64.ofNat_toNat]
      exact ReadsAt.pure (⟨flag, value⟩ : TagN)
    · next h2 =>
      simp only [h2, ↓reduceIte]
      split at h
      · next h3 =>
        simp only [h3, ↓reduceIte]
        obtain ⟨r1, hm1, h⟩ := step_eq h
        have hu1 := matchU8_sound bytes pos _ r1 hm1
        have hu2 := matchU64TrimmedLEAux_sound bytes 2 r1 _ pos' h
        refine ⟨by omega, MatchesAt.seq hu1.2.1 hu2.2.1, fun hf hfl => ?_⟩
        exact readsAt_getTagNWide_helper bytes f flag value pos r1 pos' 0 2 (tagNEnd2 f) hf hfl (by omega)
          (by omega) (by rcases hf with rfl | rfl | rfl <;> simp [tagNEnd1, tagNEnd2, tagNEnd3] at h2 h3 ⊢ <;> omega)
          (Or.inl ⟨rfl, rfl, rfl⟩) (by simpa using hu1.2.2) hu2.2.2
      · next h3 =>
        simp only [h3, ↓reduceIte]
        split at h
        · next h4 =>
          simp only [h4, ↓reduceIte]
          obtain ⟨r1, hm1, h⟩ := step_eq h
          have hu1 := matchU8_sound bytes pos _ r1 hm1
          have hu2 := matchU64TrimmedLEAux_sound bytes 3 r1 _ pos' h
          refine ⟨by omega, MatchesAt.seq hu1.2.1 hu2.2.1, fun hf hfl => ?_⟩
          exact readsAt_getTagNWide_helper bytes f flag value pos r1 pos' 1 3 (tagNEnd3 f) hf hfl (by omega)
            (by omega) (by rcases hf with rfl | rfl | rfl <;> simp [tagNEnd1, tagNEnd2, tagNEnd3, tagNEnd4] at h3 h4 ⊢ <;> omega)
            (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) hu1.2.2 hu2.2.2
        · next h4 =>
          simp only [h4, ↓reduceIte]
          split at h
          · next h5 =>
            simp only [h5, ↓reduceIte]
            obtain ⟨r1, hm1, h⟩ := step_eq h
            have hu1 := matchU8_sound bytes pos _ r1 hm1
            have hu2 := matchU64TrimmedLEAux_sound bytes 4 r1 _ pos' h
            refine ⟨by omega, MatchesAt.seq hu1.2.1 hu2.2.1, fun hf hfl => ?_⟩
            exact readsAt_getTagNWide_helper bytes f flag value pos r1 pos' 2 4 (tagNEnd4 f) hf hfl (by omega)
              (by omega) (by rcases hf with rfl | rfl | rfl <;> simp [tagNEnd1, tagNEnd2, tagNEnd3, tagNEnd4, tagNEnd5] at h4 h5 ⊢ <;> omega)
              (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) hu1.2.2 hu2.2.2
          · next h5 =>
            simp only [h5, ↓reduceIte]
            obtain ⟨r1, hm1, h⟩ := step_eq h
            have hu1 := matchU8_sound bytes pos _ r1 hm1
            have hu2 := matchU64TrimmedLEAux_sound bytes 8 r1 _ pos' h
            refine ⟨by omega, MatchesAt.seq hu1.2.1 hu2.2.1, fun hf hfl => ?_⟩
            exact readsAt_getTagNWide_helper bytes f flag value pos r1 pos' 3 8 (tagNEnd5 f) hf hfl (by omega)
              (by omega) (by omega)
              (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))) hu1.2.2 hu2.2.2

private theorem nat_shiftRight_8 (d : Nat) : d >>> 8 = d / 256 := by
  rw [Nat.shiftRight_eq_div_pow]

private theorem nat_and_255 (d : Nat) : d &&& 255 = d % 256 := by
  simpa using Nat.and_two_pow_sub_one_eq_mod d 8

private theorem tagNEnd1_0 : tagNEnd1 0 = 128 := rfl
private theorem tagNEnd2_0 : tagNEnd2 0 = 16512 := rfl
private theorem tagNEnd1_2 : tagNEnd1 2 = 32 := rfl
private theorem tagNEnd1_4 : tagNEnd1 4 = 8 := rfl
private theorem tagNEnd2_4 : tagNEnd2 4 = 1032 := rfl

private theorem matchTag0_sound (bytes : ByteArray) (pos : Nat) (value : UInt64) (pos' : Nat)
    (h : matchTag0 bytes pos value = pos' + 1) :
    pos < pos' ∧ MatchesAt (putTagN 0 0 value) bytes pos pos' ∧
    ReadsAt (getTagN 0) bytes pos pos' ⟨0, value⟩ := by
  have hSlow : matchTagNSlow bytes pos 0 0 value = pos' + 1 := by
    unfold matchTag0 at h; dsimp only at h
    split at h
    · next h1 =>
      split at h; · next hlt =>
        split at h; · next hbeq =>
          unfold matchTagNSlow matchU8 tagNHeader
          rw [tagNEnd1_0]
          simp only [h1, hlt, ↓reduceIte, ↓reduceDIte, UInt8.toNat_zero, Nat.zero_mul, Nat.zero_add, hbeq]
          exact h
        · omega
      · omega
    · next h1 =>
      split at h
      · next h2 =>
        split at h; · next hlt =>
          split at h; · next hbeq =>
            simp only [Bool.and_eq_true, beq_iff_eq, nat_shiftRight_8, nat_and_255] at hbeq
            unfold matchTagNSlow seqM matchU8 tagNHeader
            rw [tagNEnd1_0, tagNEnd2_0]
            have hlt0 : pos < bytes.size := by omega
            simp only [h1, h2, hlt0, ↓reduceIte, ↓reduceDIte, UInt8.toNat_zero, Nat.zero_mul,
              Nat.zero_add, hbeq.1, beq_self_eq_true]
            have hne : (pos + 2 == 0) = false := by simp
            simp only [hne, Bool.false_eq_true, ↓reduceIte, show pos + 2 - 1 = pos + 1 by omega,
              hlt, ↓reduceDIte, hbeq.2, beq_self_eq_true]
            exact h
          · omega
        · omega
      · exact h
  have hs := matchTagNSlow_sound bytes pos 0 0 value pos' hSlow
  exact ⟨hs.1, hs.2.1, hs.2.2 (Or.inl rfl) (by decide)⟩

private theorem matchTag2_sound (bytes : ByteArray) (pos : Nat) (flag : UInt8)
    (value : UInt64) (pos' : Nat) (hfl : flag.toNat < 4)
    (h : matchTag2 bytes pos flag value = pos' + 1) :
    pos < pos' ∧ MatchesAt (putTagN 2 flag value) bytes pos pos' ∧
    ReadsAt (getTagN 2) bytes pos pos' ⟨flag, value⟩ := by
  have hSlow : matchTagNSlow bytes pos 2 flag value = pos' + 1 := by
    unfold matchTag2 at h; dsimp only at h
    split at h
    · next h1 =>
      split at h; · next hlt =>
        split at h; · next hbeq =>
          unfold matchTagNSlow matchU8 tagNHeader
          rw [tagNEnd1_2]
          simp only [h1, hlt, ↓reduceIte, ↓reduceDIte, hbeq]
          exact h
        · omega
      · omega
    · exact h
  have hs := matchTagNSlow_sound bytes pos 2 flag value pos' hSlow
  exact ⟨hs.1, hs.2.1, hs.2.2 (Or.inr (Or.inl rfl)) hfl⟩

private theorem matchTag4_sound (bytes : ByteArray) (pos : Nat) (flag : UInt8)
    (value : UInt64) (pos' : Nat) (hfl : flag.toNat < 16)
    (h : matchTag4 bytes pos flag value = pos' + 1) :
    pos < pos' ∧ MatchesAt (putTagN 4 flag value) bytes pos pos' ∧
    ReadsAt (getTagN 4) bytes pos pos' ⟨flag, value⟩ := by
  have hSlow : matchTagNSlow bytes pos 4 flag value = pos' + 1 := by
    unfold matchTag4 at h; dsimp only at h
    split at h
    · next h1 =>
      split at h; · next hlt =>
        split at h; · next hbeq =>
          unfold matchTagNSlow matchU8 tagNHeader
          rw [tagNEnd1_4]
          simp only [h1, hlt, ↓reduceIte, ↓reduceDIte, hbeq]
          exact h
        · omega
      · omega
    · next h1 =>
      split at h
      · next h2 =>
        split at h; · next hlt =>
          split at h; · next hbeq =>
            simp only [Bool.and_eq_true, beq_iff_eq, nat_shiftRight_8, nat_and_255] at hbeq
            unfold matchTagNSlow seqM matchU8 tagNHeader
            rw [tagNEnd1_4, tagNEnd2_4]
            have hlt0 : pos < bytes.size := by omega
            have hadd : flag.toNat * 16 + (8 + (value.toNat - 8) / 256) =
                flag.toNat * 16 + 8 + (value.toNat - 8) / 256 := by omega
            simp only [h1, h2, hlt0, ↓reduceIte, ↓reduceDIte, hadd, hbeq.1, beq_self_eq_true]
            have hne : (pos + 2 == 0) = false := by simp
            simp only [hne, Bool.false_eq_true, ↓reduceIte, show pos + 2 - 1 = pos + 1 by omega,
              hlt, ↓reduceDIte, hbeq.2, beq_self_eq_true]
            exact h
          · omega
        · omega
      · exact h
  have hs := matchTagNSlow_sound bytes pos 4 flag value pos' hSlow
  exact ⟨hs.1, hs.2.1, hs.2.2 (Or.inr (Or.inr rfl)) hfl⟩

/-! ### Generic `ForIn` / `getArray` / `getTagN0Values` Soundness -/

private theorem forIn_list_putM_cons {α : Type} (p : α → PutM Unit) (a : α) (as : List α) :
    (for x in (a :: as) do p x : PutM Unit) =
      (do p a; for x in as do p x) := by
  funext s
  rw [List.forIn_cons]
  simp only [bind, StateT.bind, pure, StateT.pure]
  cases p a s
  rfl

private theorem forIn_list_putM_cons_seq {α : Type} (p : α → PutM Unit) (q : PutM Unit)
    (a : α) (as : List α) :
    (do
      for x in (a :: as) do
        p x
      q) =
    (do
      p a
      for x in as do
        p x
      q) := by
  funext s
  simp only [bind, StateT.bind, List.forIn_cons, pure, StateT.pure]
  cases p a s
  rfl

private theorem forIn_list_putM_nil_seq {α : Type} (p : α → PutM Unit) (q : PutM Unit) :
    (do
      for x in ([] : List α) do
        p x
      q) = q := rfl

private theorem readsAt_forIn_list_cons {α β : Type} (g : GetM α) (f : α → β → β)
    (x : Nat) (xs : List Nat) (acc : β) (bytes : ByteArray) (pos p1 pos' : Nat)
    (v : α) (res : β)
    (h1 : ReadsAt g bytes pos p1 v)
    (h2 : ReadsAt (forIn xs (f v acc) fun _ acc' => do let a ← g; pure (ForInStep.yield (f a acc')))
        bytes p1 pos' res) :
    ReadsAt (forIn (x :: xs) acc fun _ acc' => do let a ← g; pure (ForInStep.yield (f a acc')))
      bytes pos pos' res := by
  unfold ReadsAt at h1 h2 ⊢
  rw [List.forIn_cons]
  simp only [bind, EStateM.bind, pure, EStateM.pure]
  rw [h1]; exact h2

private theorem forIn_list_putM_nil {α : Type} (p : α → PutM Unit) :
    (for x in ([] : List α) do p x : PutM Unit) = pure () := rfl

private theorem forIn_array_eq_list {α : Type} (p : α → PutM Unit) (arr : Array α) :
    (for x in arr do p x : PutM Unit) = (for x in arr.toList do p x) :=
  (Array.forIn_toList (m := PutM) (xs := arr) (b := ()) (f := fun x _ => do p x; pure (.yield ()))).symm

private theorem matchArrayLoop_sound_aux {α : Type} (m : ByteArray → Nat → α → Nat)
    (p : α → PutM Unit) (g : GetM α) (P : α → Prop) (minW : Nat)
    (bytes : ByteArray) (arr : Array α)
    (hm : ∀ a ∈ arr, ∀ pos pos', m bytes pos a = pos' + 1 →
      pos + minW ≤ pos' ∧ MatchesAt (p a) bytes pos pos' ∧ ReadsAt g bytes pos pos' a ∧ P a) :
    ∀ (i pos pos' : Nat) (acc : Array α),
      matchArrayLoop m bytes arr i pos = pos' + 1 →
      pos + (arr.size - i) * minW ≤ pos' ∧
      MatchesAt (for x in arr.toList.drop i do p x) bytes pos pos' ∧
      ReadsAt (forIn (List.range' i (arr.size - i) 1) acc fun _ v => do
        let a ← g; pure (ForInStep.yield (v.push a))) bytes pos pos' (acc ++ arr.extract i arr.size) ∧
      ∀ (j : Nat) (hj : j < arr.size), i ≤ j → P arr[j] := by
  intro i
  induction hlen : arr.size - i generalizing i with
  | zero =>
    intro pos pos' acc h
    unfold matchArrayLoop at h
    have hge : ¬ i < arr.size := by omega
    simp only [hge, ↓reduceDIte] at h
    split at h; · next hle =>
      have hp : pos' = pos := by omega
      subst hp
      have hdrop : arr.toList.drop i = [] := List.drop_eq_nil_of_le (by simp; omega)
      have hext : arr.extract i arr.size = #[] := by
        apply Array.ext; · simp; omega
        · intro j hj _; simp at hj; omega
      rw [hdrop, forIn_list_putM_nil, hext, Array.append_empty]
      refine ⟨by omega, MatchesAt.pure hle, ReadsAt.pure acc, fun j hj hij => by omega⟩
    · omega
  | succ k ih =>
    intro pos pos' acc h
    unfold matchArrayLoop at h
    have hlt : i < arr.size := by omega
    simp only [hlt, ↓reduceDIte] at h
    obtain ⟨r1, hm1, h⟩ := step_eq h
    have hmem : arr[i] ∈ arr := Array.getElem_mem hlt
    have h1 := hm arr[i] hmem pos r1 hm1
    have h2 := ih (i + 1) (by omega) r1 pos' (acc.push arr[i]) h
    have hdrop : arr.toList.drop i = arr[i] :: arr.toList.drop (i + 1) := by
      have hltL : i < arr.toList.length := by simpa using hlt
      rw [← List.getElem_cons_drop hltL]; rfl
    rw [hdrop, forIn_list_putM_cons]
    have hrange : List.range' i (k + 1) 1 = i :: List.range' (i + 1) k 1 := rfl
    have hpushAcc : acc.push arr[i] ++ arr.extract (i + 1) arr.size = acc ++ arr.extract i arr.size := by
      apply Array.ext
      · simp; omega
      · intro j hj1 hj2
        by_cases hja : j < acc.size
        · rw [Array.getElem_append_left (by simp; omega), Array.getElem_push_lt hja,
            Array.getElem_append_left hja]
        · by_cases hje : j = acc.size
          · subst hje
            rw [Array.getElem_append_left (by simp), Array.getElem_push_eq,
              Array.getElem_append_right (Nat.le_refl _), Array.getElem_extract]; simp
          · rw [Array.getElem_append_right (by simp; omega), Array.getElem_extract,
              Array.getElem_append_right (by omega), Array.getElem_extract]
            congr 1; simp; omega
    have hRead : ReadsAt (forIn (List.range' i (k + 1) 1) acc fun _ v => do
        let a ← g; pure (ForInStep.yield (v.push a))) bytes pos pos' (acc ++ arr.extract i arr.size) := by
      rw [hrange, ← hpushAcc]
      exact readsAt_forIn_list_cons g (fun a v => v.push a) i (List.range' (i + 1) k 1)
        acc bytes pos r1 pos' arr[i] _ h1.2.2.1 h2.2.2.1
    have hposMul : pos + (k + 1) * minW ≤ pos' := by
      have h21 := h2.1
      rw [Nat.add_mul, Nat.one_mul]; omega
    refine ⟨hposMul, MatchesAt.seq h1.2.1 h2.2.1, hRead, fun j hj hij => ?_⟩
    by_cases hji : j = i
    · subst hji; exact h1.2.2.2
    · exact h2.2.2.2 j hj (by omega)

private theorem matchArray_sound {α : Type} (m : ByteArray → Nat → α → Nat)
    (p : α → PutM Unit) (g : GetM α) (P : α → Prop) (minW : Nat)
    (bytes : ByteArray) (arr : Array α)
    (hm : ∀ a ∈ arr, ∀ pos pos', m bytes pos a = pos' + 1 →
      pos + minW ≤ pos' ∧ MatchesAt (p a) bytes pos pos' ∧ ReadsAt g bytes pos pos' a ∧ P a)
    {pos pos' : Nat} (h : matchArrayLoop m bytes arr 0 pos = pos' + 1) :
    pos + arr.size * minW ≤ pos' ∧
    MatchesAt (for x in arr do p x) bytes pos pos' ∧
    ReadsAt (forIn [:arr.size] #[] fun _ (v : Array α) => do
      let a ← g; pure (ForInStep.yield (v.push a))) bytes pos pos' arr ∧
    ReadsAt (getArray g arr.size) bytes pos pos' arr ∧
    ∀ a ∈ arr, P a := by
  have haux := matchArrayLoop_sound_aux m p g P minW bytes arr hm 0 pos pos' #[] h
  rw [forIn_array_eq_list]
  have hForIn : ReadsAt (forIn [:arr.size] #[] fun _ (v : Array α) => do
      let a ← g; pure (ForInStep.yield (v.push a))) bytes pos pos' arr := by
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    have hrSize : ([:arr.size] : Std.Legacy.Range).start = 0 ∧
        ([:arr.size] : Std.Legacy.Range).size = arr.size ∧
        ([:arr.size] : Std.Legacy.Range).step = 1 := ⟨rfl, by simp [Std.Legacy.Range.size], rfl⟩
    rw [hrSize.1, hrSize.2.1, hrSize.2.2]
    have hauxR := haux.2.2.1
    simp only [Nat.sub_zero, Array.empty_append, Array.extract_eq_self_of_le (Nat.le_refl _)] at hauxR
    exact hauxR
  have hRead : ReadsAt (getArray g arr.size) bytes pos pos' arr := by
    unfold getArray
    exact ReadsAt.bind hForIn (ReadsAt.pure arr)
  refine ⟨by simpa using haux.1, by simpa using haux.2.1, hForIn, hRead, ?_⟩
  intro a ha
  obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp ha
  exact haux.2.2.2 j hj (Nat.zero_le j)

private theorem matchTag0Array_reads_getTagN0Values (bytes : ByteArray) (arr : Array UInt64) :
    ∀ (i pos pos' : Nat),
      matchArrayLoop matchTag0 bytes arr i pos = pos' + 1 →
      ReadsAt (getTagN0Values (arr.size - i)) bytes pos pos' (arr.toList.drop i) := by
  intro i
  induction hlen : arr.size - i generalizing i with
  | zero =>
    intro pos pos' h; unfold matchArrayLoop at h
    have hge : ¬ i < arr.size := by omega
    simp only [hge, ↓reduceDIte] at h
    split at h; · next _ =>
      have hp : pos' = pos := by omega
      subst hp
      have hdrop : arr.toList.drop i = [] := List.drop_eq_nil_of_le (by simp; omega)
      rw [hdrop]; unfold getTagN0Values; exact ReadsAt.pure []
    · omega
  | succ k ih =>
    intro pos pos' h; unfold matchArrayLoop at h
    have hlt : i < arr.size := by omega
    simp only [hlt, ↓reduceDIte] at h
    obtain ⟨r1, hm1, h⟩ := step_eq h
    have h1 := matchTag0_sound bytes pos arr[i] r1 hm1
    have h2 := ih (i + 1) (by omega) r1 pos' h
    have hdrop : arr.toList.drop i = arr[i] :: arr.toList.drop (i + 1) := by
      have hltL : i < arr.toList.length := by simpa using hlt
      rw [← List.getElem_cons_drop hltL]; rfl
    rw [hdrop]; unfold getTagN0Values
    exact ReadsAt.bind h1.2.2 (ReadsAt.bind (by simpa [show arr.size - (i + 1) = k by omega] using h2) (ReadsAt.pure _))

/-! ### Universe Soundness (`MatchesAt`, `ReadsAt`, `wireWF`, `univNodesFast_eq`) -/

private theorem univ_wireWF_of_succBase (u : Univ)
    (hCount : u.succCountNat < UInt64.size) (hBase : u.succBase.wireWF) :
    u.wireWF := by
  induction u with
  | succ inner ih =>
    simp only [Univ.wireWF, Univ.succCountNat, Univ.succBase] at hCount hBase ⊢
    exact ⟨hCount, ih (by omega) hBase⟩
  | zero | max _ _ | imax _ _ | var _ =>
    simpa [Univ.succBase] using hBase

private theorem univ_addSucc_succBase (u : Univ) :
    u.succBase.addSucc u.succCountNat = u := by
  induction u with
  | succ inner ih =>
    simp only [Univ.succBase, Univ.succCountNat]
    rw [show 1 + inner.succCountNat = inner.succCountNat + 1 by omega]
    unfold Univ.addSucc; rw [ih]
  | zero | max _ _ | imax _ _ | var _ =>
    simp [Univ.succBase, Univ.succCountNat, Univ.addSucc]

private theorem univ_nodeCount_succ (u : Univ) :
    u.nodeCount = u.succCountNat + u.succBase.nodeCount := by
  induction u with
  | succ inner ih => simp only [Univ.nodeCount, Univ.succCountNat, Univ.succBase]; omega
  | zero | max _ _ | imax _ _ | var _ => simp [Univ.succCountNat, Univ.succBase]

private theorem matchUniv_sound (bytes : ByteArray) :
    ∀ (u : Univ) (pos pos' : Nat),
      matchUniv bytes pos u = pos' + 1 →
      pos < pos' ∧ MatchesAt (putUniv u) bytes pos pos' ∧ u.wireWF ∧
      ∀ (budget fuel : Nat), u.nodeCount ≤ budget → pos' - pos < fuel →
        ReadsAt (Bounded.getUnivFuel fuel budget) bytes pos pos' (u, budget - u.nodeCount) := by
  intro u
  induction hsz : sizeOf u using Nat.strongRecOn generalizing u with
  | ind n ih =>
    intro pos pos' h
    cases u with
    | zero =>
      unfold matchUniv at h
      have h1 := matchTag2_sound bytes pos Univ.FLAG_ZERO_SUCC 0 pos' (by decide) h
      refine ⟨h1.1, by unfold putUniv; exact h1.2.1, True.intro, fun budget fuel hb hf => ?_⟩
      cases fuel with
      | zero => omega
      | succ fuel' =>
        unfold Bounded.getUnivFuel Bounded.getUnivFromTag Bounded.univTagCharge
        refine ReadsAt.bind h1.2.2 ?_
        have hb1 : 1 ≤ budget := by simpa [Univ.nodeCount] using hb
        simp only [Univ.FLAG_ZERO_SUCC, beq_self_eq_true, bne_self_eq_false, Bool.and_false,
          Bool.false_eq_true, ↓reduceIte, hb1]
        exact ReadsAt.pure (Univ.zero, budget - 1)
    | var idx =>
      unfold matchUniv at h
      have h1 := matchTag2_sound bytes pos Univ.FLAG_VAR idx pos' (by decide) h
      refine ⟨h1.1, by unfold putUniv; exact h1.2.1, True.intro, fun budget fuel hb hf => ?_⟩
      cases fuel with
      | zero => omega
      | succ fuel' =>
        unfold Bounded.getUnivFuel Bounded.getUnivFromTag Bounded.univTagCharge
        refine ReadsAt.bind h1.2.2 ?_
        have hb1 : 1 ≤ budget := by simpa [Univ.nodeCount] using hb
        simp only [Univ.FLAG_VAR, show ((3 : UInt8) == 0) = false by decide, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte, hb1]
        exact ReadsAt.pure (Univ.var idx, budget - 1)
    | max a b =>
      unfold matchUniv at h
      obtain ⟨r1, hm1, h⟩ := step_eq h
      obtain ⟨r2, hm2, h⟩ := step_eq h
      have h1 := matchTag2_sound bytes pos Univ.FLAG_MAX 0 r1 (by decide) hm1
      have h2 := ih (sizeOf a) (by subst hsz; simp; omega) a rfl r1 r2 hm2
      have h3 := ih (sizeOf b) (by subst hsz; simp; omega) b rfl r2 pos' h
      refine ⟨by omega, ?_, ⟨h2.2.2.1, h3.2.2.1⟩, fun budget fuel hb hf => ?_⟩
      · unfold putUniv; exact MatchesAt.seq h1.2.1 (MatchesAt.seq h2.2.1 h3.2.1)
      · cases fuel with
        | zero => omega
        | succ fuel' =>
          unfold Bounded.getUnivFuel Bounded.getUnivFromTag Bounded.univTagCharge
          refine ReadsAt.bind h1.2.2 ?_
          have hnc : (Univ.max a b).nodeCount = a.nodeCount + b.nodeCount + 1 := rfl
          have hb1 : 1 ≤ budget := by omega
          simp only [Univ.FLAG_MAX, show ((1 : UInt8) == 0) = false by decide, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte, hb1]
          have hr2 := h2.2.2.2 (budget - 1) fuel' (by omega) (by omega)
          have hr3 := h3.2.2.2 (budget - 1 - a.nodeCount) fuel' (by omega) (by omega)
          refine ReadsAt.bind hr2 ?_
          refine ReadsAt.bind hr3 ?_
          have hrem : budget - 1 - a.nodeCount - b.nodeCount = budget - (Univ.max a b).nodeCount := by omega
          rw [hrem]; exact ReadsAt.pure (Univ.max a b, _)
    | imax a b =>
      unfold matchUniv at h
      obtain ⟨r1, hm1, h⟩ := step_eq h
      obtain ⟨r2, hm2, h⟩ := step_eq h
      have h1 := matchTag2_sound bytes pos Univ.FLAG_IMAX 0 r1 (by decide) hm1
      have h2 := ih (sizeOf a) (by subst hsz; simp; omega) a rfl r1 r2 hm2
      have h3 := ih (sizeOf b) (by subst hsz; simp; omega) b rfl r2 pos' h
      refine ⟨by omega, ?_, ⟨h2.2.2.1, h3.2.2.1⟩, fun budget fuel hb hf => ?_⟩
      · unfold putUniv; exact MatchesAt.seq h1.2.1 (MatchesAt.seq h2.2.1 h3.2.1)
      · cases fuel with
        | zero => omega
        | succ fuel' =>
          unfold Bounded.getUnivFuel Bounded.getUnivFromTag Bounded.univTagCharge
          refine ReadsAt.bind h1.2.2 ?_
          have hnc : (Univ.imax a b).nodeCount = a.nodeCount + b.nodeCount + 1 := rfl
          have hb1 : 1 ≤ budget := by omega
          simp only [Univ.FLAG_IMAX, show ((2 : UInt8) == 0) = false by decide, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte, hb1]
          have hr2 := h2.2.2.2 (budget - 1) fuel' (by omega) (by omega)
          have hr3 := h3.2.2.2 (budget - 1 - a.nodeCount) fuel' (by omega) (by omega)
          refine ReadsAt.bind hr2 ?_
          refine ReadsAt.bind hr3 ?_
          have hrem : budget - 1 - a.nodeCount - b.nodeCount = budget - (Univ.imax a b).nodeCount := by omega
          rw [hrem]; exact ReadsAt.pure (Univ.imax a b, _)
    | succ inner =>
      unfold matchUniv at h
      have hinfo := succInfoAux_eq (.succ inner) 0
      simp only [Nat.zero_add] at hinfo
      rw [hinfo] at h; dsimp only at h
      split at h; · next hlt =>
        obtain ⟨r1, hm1, h⟩ := step_eq h
        have h1 := matchTag2_sound bytes pos Univ.FLAG_ZERO_SUCC (Univ.succ inner).succCountNat.toUInt64 r1 (by decide) hm1
        have hbaseLt : sizeOf (Univ.succ inner).succBase < n := by
          have hle := Univ.succBase_sizeOf_le inner
          simp only [Univ.succBase]; subst hsz; simp; omega
        have h2 := ih (sizeOf (Univ.succ inner).succBase) hbaseLt (Univ.succ inner).succBase rfl r1 pos' h
        refine ⟨by omega, ?_, univ_wireWF_of_succBase (.succ inner) hlt h2.2.2.1, fun budget fuel hb hf => ?_⟩
        · unfold putUniv; exact MatchesAt.seq h1.2.1 h2.2.1
        · cases fuel with
          | zero => omega
          | succ fuel' =>
            unfold Bounded.getUnivFuel Bounded.getUnivFromTag Bounded.univTagCharge
            refine ReadsAt.bind h1.2.2 ?_
            have hcntEq : (Univ.succ inner).succCountNat.toUInt64.toNat = (Univ.succ inner).succCountNat := by
              change (Univ.succ inner).succCountNat % UInt64.size = _; exact Nat.mod_eq_of_lt hlt
            have hcntPos : 0 < (Univ.succ inner).succCountNat := by simp [Univ.succCountNat]; omega
            have hne0 : ((Univ.succ inner).succCountNat.toUInt64 == 0) = false := by
              rw [beq_eq_false_iff_ne]; intro heq
              have := congrArg UInt64.toNat heq; rw [hcntEq] at this; simp at this; omega
            have hnc := univ_nodeCount_succ (.succ inner)
            have hbc : (Univ.succ inner).succCountNat ≤ budget := by omega
            simp only [Univ.FLAG_ZERO_SUCC, beq_self_eq_true, bne, hne0, Bool.not_false,
              Bool.and_true, ↓reduceIte, hcntEq, hbc]
            have hr2 := h2.2.2.2 (budget - (Univ.succ inner).succCountNat) fuel' (by omega) (by omega)
            refine ReadsAt.bind hr2 ?_
            have hrem : budget - (Univ.succ inner).succCountNat - (Univ.succ inner).succBase.nodeCount =
                budget - (Univ.succ inner).nodeCount := by omega
            rw [hrem, univ_addSucc_succBase (.succ inner)]
            exact ReadsAt.pure (Univ.succ inner, _)
      · omega

private theorem univNodesLoop_eq (univs : Array Univ) :
    ∀ (i acc : Nat),
      univNodesLoop univs i acc = acc + ((univs.toList.drop i).map Univ.nodeCount).sum := by
  intro i
  induction hlen : univs.size - i generalizing i with
  | zero =>
    intro acc; unfold univNodesLoop
    have hge : ¬ i < univs.size := by omega
    simp only [hge, ↓reduceDIte]
    have hdrop : univs.toList.drop i = [] := List.drop_eq_nil_of_le (by simp; omega)
    simp [hdrop]
  | succ k ih =>
    intro acc; unfold univNodesLoop
    have hlt : i < univs.size := by omega
    simp only [hlt, ↓reduceDIte]
    rw [ih (i + 1) (by omega)]
    have hdrop : univs.toList.drop i = univs[i] :: univs.toList.drop (i + 1) := by
      have hltL : i < univs.toList.length := by simpa using hlt
      rw [← List.getElem_cons_drop hltL]; rfl
    rw [hdrop, List.map_cons, List.sum_cons]; omega

private theorem univNodesFast_eq (univs : Array Univ) :
    univNodesFast univs = Bounded.univNodes univs := by
  unfold univNodesFast Bounded.univNodes; rw [univNodesLoop_eq]; simp

private theorem matchUnivArray_reads_bounded (bytes : ByteArray) (univs : Array Univ) :
    ∀ (i pos pos' budget : Nat) (acc : Array Univ),
      matchArrayLoop matchUniv bytes univs i pos = pos' + 1 →
      ((univs.toList.drop i).map Univ.nodeCount).sum ≤ budget →
      ReadsAt (Bounded.getUnivArrayLoop (univs.size - i) budget acc) bytes pos pos'
        (acc ++ univs.extract i univs.size, budget - ((univs.toList.drop i).map Univ.nodeCount).sum) := by
  intro i
  induction hlen : univs.size - i generalizing i with
  | zero =>
    intro pos pos' budget acc h _
    unfold matchArrayLoop at h
    have hge : ¬ i < univs.size := by omega
    simp only [hge, ↓reduceDIte] at h
    split at h; · next _ =>
      have hp : pos' = pos := by omega
      subst hp
      have hdrop : univs.toList.drop i = [] := List.drop_eq_nil_of_le (by simp; omega)
      have hext : univs.extract i univs.size = #[] := by
        apply Array.ext; · simp; omega
        · intro j hj _; simp at hj; omega
      rw [hdrop, hext, Array.append_empty]; simp [Bounded.getUnivArrayLoop]
      exact ReadsAt.pure (acc, budget)
    · omega
  | succ k ih =>
    intro pos pos' budget acc h hbud
    unfold matchArrayLoop at h
    have hlt : i < univs.size := by omega
    simp only [hlt, ↓reduceDIte] at h
    obtain ⟨r1, hm1, h⟩ := step_eq h
    have hdrop : univs.toList.drop i = univs[i] :: univs.toList.drop (i + 1) := by
      have hltL : i < univs.toList.length := by simpa using hlt
      rw [← List.getElem_cons_drop hltL]; rfl
    rw [hdrop, List.map_cons, List.sum_cons] at hbud ⊢
    have h1 := matchUniv_sound bytes univs[i] pos r1 hm1
    have hr1 : ReadsAt (Bounded.getUniv budget) bytes pos r1 (univs[i], budget - univs[i].nodeCount) := by
      unfold Bounded.getUniv
      refine ReadsAt.bind (ReadsAt.pure ({ idx := pos, bytes } : GetState)) ?_
      have hltSz := h1.2.1.2.1
      exact h1.2.2.2 budget (bytes.size - pos + 1) (by omega) (by omega)
    have h2 := ih (i + 1) (by omega) r1 pos' (budget - univs[i].nodeCount) (acc.push univs[i]) h (by omega)
    have hpushAcc : acc.push univs[i] ++ univs.extract (i + 1) univs.size = acc ++ univs.extract i univs.size := by
      apply Array.ext; · simp; omega
      · intro j hj1 hj2
        by_cases hja : j < acc.size
        · rw [Array.getElem_append_left (by simp; omega), Array.getElem_push_lt hja,
            Array.getElem_append_left hja]
        · by_cases hje : j = acc.size
          · subst hje
            rw [Array.getElem_append_left (by simp), Array.getElem_push_eq,
              Array.getElem_append_right (Nat.le_refl _), Array.getElem_extract]; simp
          · rw [Array.getElem_append_right (by simp; omega), Array.getElem_extract,
              Array.getElem_append_right (by omega), Array.getElem_extract]
            congr 1; simp; omega
    unfold Bounded.getUnivArrayLoop
    refine ReadsAt.bind hr1 ?_
    have hrem : budget - univs[i].nodeCount - ((univs.toList.drop (i + 1)).map Univ.nodeCount).sum =
        budget - (univs[i].nodeCount + ((univs.toList.drop (i + 1)).map Univ.nodeCount).sum) := by omega
    rw [← hpushAcc, ← hrem]
    simpa [show univs.size - (i + 1) = k by omega] using h2

/-! ### Expression Soundness (`MatchesAt`, `ReadsAt`, `wireWF`) -/

private theorem appCount_eq_collectAppArgs_length (e : Expr) :
    e.appCount = e.collectAppArgs.1.length := by
  induction e with
  | app f a ihf _ => simp [Expr.appCount, Expr.collectAppArgs, ihf]
  | sort | var | ref | recur | prj | str | nat | lam | all | letE | share =>
    simp [Expr.appCount, Expr.collectAppArgs]

private theorem lamCount_eq_collectLamBinders_length (e : Expr) :
    e.lamCount = e.collectLamBinders.1.length := by
  induction e with
  | lam _ b _ ihb => simp [Expr.lamCount, Expr.collectLamBinders, ihb]
  | sort | var | ref | recur | prj | str | nat | app | all | letE | share =>
    simp [Expr.lamCount, Expr.collectLamBinders]

private theorem allCount_eq_collectAllBinders_length (e : Expr) :
    e.allCount = e.collectAllBinders.1.length := by
  induction e with
  | all _ b _ ihb => simp [Expr.allCount, Expr.collectAllBinders, ihb]
  | sort | var | ref | recur | prj | str | nat | app | lam | letE | share =>
    simp [Expr.allCount, Expr.collectAllBinders]

private theorem collectAppArgs_base_not_app (e : Expr) :
    ∀ f a, e.collectAppArgs.2 ≠ .app f a := by
  induction e with
  | app fn _ ihf _ => exact ihf
  | sort | var | ref | recur | prj | str | nat | lam | all | letE | share =>
    intro f a h; cases h

private theorem collectLamBinders_base_not_lam (e : Expr) :
    ∀ ty b, e.collectLamBinders.2 ≠ .lam ty b := by
  induction e with
  | lam _ body _ ihb => exact ihb
  | sort | var | ref | recur | prj | str | nat | app | all | letE | share =>
    intro ty b h; cases h

private theorem collectAllBinders_base_not_all (e : Expr) :
    ∀ ty b, e.collectAllBinders.2 ≠ .all ty b := by
  induction e with
  | all _ body _ ihb => exact ihb
  | sort | var | ref | recur | prj | str | nat | app | lam | letE | share =>
    intro ty b h; cases h

private theorem collectAppArgs_foldl (e : Expr) :
    e.collectAppArgs.1.foldl .app e.collectAppArgs.2 = e := by
  induction e with
  | app f a ihf _ => simp [Expr.collectAppArgs, List.foldl_append, ihf]
  | sort | var | ref | recur | prj | str | nat | lam | all | letE | share =>
    simp [Expr.collectAppArgs]

private theorem collectLamBinders_foldr (e : Expr) :
    e.collectLamBinders.1.foldr .lam e.collectLamBinders.2 = e := by
  induction e with
  | lam ty body _ ihb => simp [Expr.collectLamBinders, ihb]
  | sort | var | ref | recur | prj | str | nat | app | all | letE | share =>
    simp [Expr.collectLamBinders]

private theorem collectAllBinders_foldr (e : Expr) :
    e.collectAllBinders.1.foldr .all e.collectAllBinders.2 = e := by
  induction e with
  | all ty body _ ihb => simp [Expr.collectAllBinders, ihb]
  | sort | var | ref | recur | prj | str | nat | app | lam | letE | share =>
    simp [Expr.collectAllBinders]

private theorem app_wireWF_of_collect (e : Expr)
    (hBase : e.collectAppArgs.2.wireWF)
    (hArgs : ∀ a ∈ e.collectAppArgs.1, a.wireWF)
    (hLen : e.collectAppArgs.1.length < UInt64.size) : e.wireWF := by
  induction e with
  | app f a ihf _ =>
    simp only [Expr.collectAppArgs, List.length_append, List.length_singleton] at hBase hArgs hLen
    refine ⟨ihf hBase (fun x hx => hArgs x (List.mem_append_left _ hx)) (by omega),
            hArgs a (List.mem_append_right _ (List.mem_singleton_self a)), ?_⟩
    rw [appCount_eq_collectAppArgs_length]; omega
  | sort | var | ref | recur | prj | str | nat | lam | all | letE | share =>
    simpa [Expr.collectAppArgs] using hBase

private theorem lam_wireWF_of_collect (e : Expr)
    (hBase : e.collectLamBinders.2.wireWF)
    (hBinders : ∀ ty ∈ e.collectLamBinders.1, ty.wireWF)
    (hLen : e.collectLamBinders.1.length < UInt64.size) : e.wireWF := by
  induction e with
  | lam ty body _ ihb =>
    simp only [Expr.collectLamBinders, List.length_cons] at hBase hBinders hLen
    refine ⟨hBinders ty (List.mem_cons_self ..),
            ihb hBase (fun x hx => hBinders x (List.mem_cons_of_mem _ hx)) (by omega), ?_⟩
    rw [lamCount_eq_collectLamBinders_length]; omega
  | sort | var | ref | recur | prj | str | nat | app | all | letE | share =>
    simpa [Expr.collectLamBinders] using hBase

private theorem all_wireWF_of_collect (e : Expr)
    (hBase : e.collectAllBinders.2.wireWF)
    (hBinders : ∀ ty ∈ e.collectAllBinders.1, ty.wireWF)
    (hLen : e.collectAllBinders.1.length < UInt64.size) : e.wireWF := by
  induction e with
  | all ty body _ ihb =>
    simp only [Expr.collectAllBinders, List.length_cons] at hBase hBinders hLen
    refine ⟨hBinders ty (List.mem_cons_self ..),
            ihb hBase (fun x hx => hBinders x (List.mem_cons_of_mem _ hx)) (by omega), ?_⟩
    rw [allCount_eq_collectAllBinders_length]; omega
  | sort | var | ref | recur | prj | str | nat | app | lam | letE | share =>
    simpa [Expr.collectAllBinders] using hBase

private theorem matchExpr_sound_bundle (bytes : ByteArray) (hBytesLt : bytes.size < UInt64.size) :
    ∀ n : Nat,
      (∀ (e : Expr) (pos pos' : Nat), e.nodeCount ≤ n →
        matchExpr bytes pos e = pos' + 1 →
        pos < pos' ∧ MatchesAt (putExpr e) bytes pos pos' ∧ e.wireWF ∧
        ∀ fuel, pos' - pos < fuel → ReadsAt (getExprFuel fuel) bytes pos pos' e) ∧
      (∀ (e : Expr) (pos pos' : Nat), e.nodeCount ≤ n →
        matchLamTail bytes pos e = pos' + 1 →
        pos + e.collectLamBinders.1.length < pos' ∧
        MatchesAt (do
          for b in e.collectLamBinders.1 do
            putExpr b
          putExpr e.collectLamBinders.2) bytes pos pos' ∧
        e.collectLamBinders.2.wireWF ∧ (∀ b ∈ e.collectLamBinders.1, b.wireWF) ∧
        ∀ fuel, pos' - pos < fuel →
          ∃ mid, ReadsAt (getExprLamBinders (getExprFuel fuel) e.collectLamBinders.1.length) bytes pos mid e.collectLamBinders.1 ∧
                 ReadsAt (getExprFuel fuel) bytes mid pos' e.collectLamBinders.2) ∧
      (∀ (e : Expr) (pos pos' : Nat), e.nodeCount ≤ n →
        matchAllTail bytes pos e = pos' + 1 →
        pos + e.collectAllBinders.1.length < pos' ∧
        MatchesAt (do
          for b in e.collectAllBinders.1 do
            putExpr b
          putExpr e.collectAllBinders.2) bytes pos pos' ∧
        e.collectAllBinders.2.wireWF ∧ (∀ b ∈ e.collectAllBinders.1, b.wireWF) ∧
        ∀ fuel, pos' - pos < fuel →
          ∃ mid, ReadsAt (getExprAllBinders (getExprFuel fuel) e.collectAllBinders.1.length) bytes pos mid e.collectAllBinders.1 ∧
                 ReadsAt (getExprFuel fuel) bytes mid pos' e.collectAllBinders.2) ∧
      (∀ (l : List Expr) (pos pos' : Nat), listNodeSum l ≤ n →
        matchExprList bytes pos l = pos' + 1 →
        pos + l.length ≤ pos' ∧
        MatchesAt (for a in l do putExpr a) bytes pos pos' ∧
        (∀ a ∈ l, a.wireWF) ∧
        ∀ (acc : Expr) (fuel : Nat), pos' - pos < fuel →
          ReadsAt (getExprAppArgs (getExprFuel fuel) l.length acc) bytes pos pos' (l.foldl .app acc)) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hExpr : ∀ (e : Expr) (pos pos' : Nat), e.nodeCount ≤ n →
        matchExpr bytes pos e = pos' + 1 →
        pos < pos' ∧ MatchesAt (putExpr e) bytes pos pos' ∧ e.wireWF ∧
        ∀ fuel, pos' - pos < fuel → ReadsAt (getExprFuel fuel) bytes pos pos' e := by
      intro e pos pos' hle h
      cases e with
      | sort idx =>
        unfold matchExpr at h
        have h1 := matchTag4_sound bytes pos Expr.FLAG_SORT idx pos' (by decide) h
        refine ⟨h1.1, by unfold putExpr; exact h1.2.1, True.intro, fun fuel hf => ?_⟩
        cases fuel with | zero => omega | succ fuel' =>
          unfold getExprFuel getExprFromTag; exact ReadsAt.bind h1.2.2 (ReadsAt.pure _)
      | var idx =>
        unfold matchExpr at h
        have h1 := matchTag4_sound bytes pos Expr.FLAG_VAR idx pos' (by decide) h
        refine ⟨h1.1, by unfold putExpr; exact h1.2.1, True.intro, fun fuel hf => ?_⟩
        cases fuel with | zero => omega | succ fuel' =>
          unfold getExprFuel getExprFromTag; exact ReadsAt.bind h1.2.2 (ReadsAt.pure _)
      | str refIdx =>
        unfold matchExpr at h
        have h1 := matchTag4_sound bytes pos Expr.FLAG_STR refIdx pos' (by decide) h
        refine ⟨h1.1, by unfold putExpr; exact h1.2.1, True.intro, fun fuel hf => ?_⟩
        cases fuel with | zero => omega | succ fuel' =>
          unfold getExprFuel getExprFromTag; exact ReadsAt.bind h1.2.2 (ReadsAt.pure _)
      | nat refIdx =>
        unfold matchExpr at h
        have h1 := matchTag4_sound bytes pos Expr.FLAG_NAT refIdx pos' (by decide) h
        refine ⟨h1.1, by unfold putExpr; exact h1.2.1, True.intro, fun fuel hf => ?_⟩
        cases fuel with | zero => omega | succ fuel' =>
          unfold getExprFuel getExprFromTag; exact ReadsAt.bind h1.2.2 (ReadsAt.pure _)
      | share idx =>
        unfold matchExpr at h
        have h1 := matchTag4_sound bytes pos Expr.FLAG_SHARE idx pos' (by decide) h
        refine ⟨h1.1, by unfold putExpr; exact h1.2.1, True.intro, fun fuel hf => ?_⟩
        cases fuel with | zero => omega | succ fuel' =>
          unfold getExprFuel getExprFromTag; exact ReadsAt.bind h1.2.2 (ReadsAt.pure _)
      | ref refIdx univIdxs =>
        unfold matchExpr at h
        obtain ⟨r1, hm1, h⟩ := step_eq h
        obtain ⟨r2, hm2, h⟩ := step_eq h
        have h1 := matchTag4_sound bytes pos Expr.FLAG_REF univIdxs.size.toUInt64 r1 (by decide) hm1
        have h2 := matchTag0_sound bytes r1 refIdx r2 hm2
        have h3 := matchArray_sound matchTag0 (putTagN 0 0) ((·.value) <$> getTagN 0) (fun _ => True) 1 bytes univIdxs
          (fun a _ p p' hm => let ht := matchTag0_sound bytes p a p' hm; ⟨by omega, ht.2.1, ReadsAt.map ht.2.2, True.intro⟩) h
        have hszLt : univIdxs.size < UInt64.size := by have := h3.1; have := h3.2.1.2.1; omega
        have hszEq : univIdxs.size.toUInt64.toNat = univIdxs.size := by
          change univIdxs.size % UInt64.size = _; exact Nat.mod_eq_of_lt hszLt
        refine ⟨by omega, ?_, hszLt, fun fuel hf => ?_⟩
        · unfold putExpr; exact MatchesAt.seq h1.2.1 (MatchesAt.seq h2.2.1 h3.2.1)
        · cases fuel with | zero => omega | succ fuel' =>
            unfold getExprFuel getExprFromTag
            refine ReadsAt.bind h1.2.2 (ReadsAt.bind h2.2.2 ?_)
            have hcc : ReadsAt (Ixon.checkCount univIdxs.size.toUInt64 1) bytes r2 r2 () :=
              ReadsAt.checkCount _ 1 (by rw [hszEq]; have := h3.1; have := h3.2.1.2.1; omega)
            have hv := matchTag0Array_reads_getTagN0Values bytes univIdxs 0 r2 pos' h
            simp only [Nat.sub_zero, List.drop_zero] at hv
            refine ReadsAt.bind hcc ?_
            rw [hszEq]
            refine ReadsAt.bind hv ?_
            simp only [Array.toArray_toList]
            exact ReadsAt.pure _
      | recur recIdx univIdxs =>
        unfold matchExpr at h
        obtain ⟨r1, hm1, h⟩ := step_eq h
        obtain ⟨r2, hm2, h⟩ := step_eq h
        have h1 := matchTag4_sound bytes pos Expr.FLAG_REC univIdxs.size.toUInt64 r1 (by decide) hm1
        have h2 := matchTag0_sound bytes r1 recIdx r2 hm2
        have h3 := matchArray_sound matchTag0 (putTagN 0 0) ((·.value) <$> getTagN 0) (fun _ => True) 1 bytes univIdxs
          (fun a _ p p' hm => let ht := matchTag0_sound bytes p a p' hm; ⟨by omega, ht.2.1, ReadsAt.map ht.2.2, True.intro⟩) h
        have hszLt : univIdxs.size < UInt64.size := by have := h3.1; have := h3.2.1.2.1; omega
        have hszEq : univIdxs.size.toUInt64.toNat = univIdxs.size := by
          change univIdxs.size % UInt64.size = _; exact Nat.mod_eq_of_lt hszLt
        refine ⟨by omega, ?_, hszLt, fun fuel hf => ?_⟩
        · unfold putExpr; exact MatchesAt.seq h1.2.1 (MatchesAt.seq h2.2.1 h3.2.1)
        · cases fuel with | zero => omega | succ fuel' =>
            unfold getExprFuel getExprFromTag
            refine ReadsAt.bind h1.2.2 (ReadsAt.bind h2.2.2 ?_)
            have hcc : ReadsAt (Ixon.checkCount univIdxs.size.toUInt64 1) bytes r2 r2 () :=
              ReadsAt.checkCount _ 1 (by rw [hszEq]; have := h3.1; have := h3.2.1.2.1; omega)
            have hv := matchTag0Array_reads_getTagN0Values bytes univIdxs 0 r2 pos' h
            simp only [Nat.sub_zero, List.drop_zero] at hv
            refine ReadsAt.bind hcc ?_
            rw [hszEq]
            refine ReadsAt.bind hv ?_
            simp only [Array.toArray_toList]
            exact ReadsAt.pure _
      | prj typeRefIdx fieldIdx val =>
        unfold matchExpr at h
        obtain ⟨r1, hm1, h⟩ := step_eq h
        obtain ⟨r2, hm2, h⟩ := step_eq h
        have h1 := matchTag4_sound bytes pos Expr.FLAG_PRJ fieldIdx r1 (by decide) hm1
        have h2 := matchTag0_sound bytes r1 typeRefIdx r2 hm2
        have h3 := (ih val.nodeCount (by simp [Expr.nodeCount] at hle; omega)).1 val r2 pos' (Nat.le_refl _) h
        refine ⟨by omega, ?_, h3.2.2.1, fun fuel hf => ?_⟩
        · unfold putExpr; exact MatchesAt.seq h1.2.1 (MatchesAt.seq h2.2.1 h3.2.1)
        · cases fuel with | zero => omega | succ fuel' =>
            unfold getExprFuel getExprFromTag
            exact ReadsAt.bind h1.2.2 (ReadsAt.bind h2.2.2
              (ReadsAt.bind (h3.2.2.2 fuel' (by omega)) (ReadsAt.pure _)))
      | letE nonDep mode ty val body =>
        unfold matchExpr at h
        obtain ⟨r1, hm1, h⟩ := step_eq h
        obtain ⟨r2, hm2, h⟩ := step_eq h
        obtain ⟨r3, hm3, h⟩ := step_eq h
        have h1 := matchTag4_sound bytes pos Expr.FLAG_LET (LetMode.header nonDep mode) r1 (by decide) hm1
        have h2 := (ih ty.nodeCount (by simp [Expr.nodeCount] at hle; omega)).1 ty r1 r2 (Nat.le_refl _) hm2
        have h3 := (ih val.nodeCount (by simp [Expr.nodeCount] at hle; omega)).1 val r2 r3 (Nat.le_refl _) hm3
        have h4 := (ih body.nodeCount (by simp [Expr.nodeCount] at hle; omega)).1 body r3 pos' (Nat.le_refl _) h
        refine ⟨by omega, ?_, ⟨h2.2.2.1, h3.2.2.1, h4.2.2.1⟩, fun fuel hf => ?_⟩
        · unfold putExpr
          exact MatchesAt.seq h1.2.1 (MatchesAt.seq h2.2.1 (MatchesAt.seq h3.2.1 h4.2.1))
        · cases fuel with | zero => omega | succ fuel' =>
            unfold getExprFuel getExprFromTag
            refine ReadsAt.bind h1.2.2 ?_
            simp only [Expr.FLAG_LET, LetMode.ofHeader?_header]
            exact ReadsAt.bind (h2.2.2.2 fuel' (by omega))
              (ReadsAt.bind (h3.2.2.2 fuel' (by omega))
                (ReadsAt.bind (h4.2.2.2 fuel' (by omega)) (ReadsAt.pure _)))
      | app fn arg =>
        unfold matchExpr at h
        have hcol := collectAppArgsCount_eq (.app fn arg) 0 []
        simp only [Nat.zero_add, List.append_nil] at hcol
        rw [hcol] at h
        obtain ⟨r1, hm1, h⟩ := step_eq h
        obtain ⟨r2, hm2, h⟩ := step_eq h
        have h1 := matchTag4_sound bytes pos Expr.FLAG_APP (Expr.app fn arg).collectAppArgs.1.length.toUInt64 r1 (by decide) hm1
        have hBaseLt : (Expr.app fn arg).collectAppArgs.2.nodeCount < n :=
          Nat.lt_of_lt_of_le (Expr.collectAppArgs_base_nodeCount_lt fn arg) hle
        have h2 := (ih _ hBaseLt).1 _ r1 r2 (Nat.le_refl _) hm2
        have hArgsLt : listNodeSum (Expr.app fn arg).collectAppArgs.1 < n :=
          Nat.lt_of_lt_of_le (collectAppArgs_listNodeSum_lt fn arg) hle
        have h3 := (ih _ hArgsLt).2.2.2 _ r2 pos' (Nat.le_refl _) h
        have hLenLt : (Expr.app fn arg).collectAppArgs.1.length < UInt64.size := by
          have := h3.2.1.2.1; omega
        have hLenEq : (Expr.app fn arg).collectAppArgs.1.length.toUInt64.toNat =
            (Expr.app fn arg).collectAppArgs.1.length := by
          change _ % UInt64.size = _; exact Nat.mod_eq_of_lt hLenLt
        have hLenPos : 0 < (Expr.app fn arg).collectAppArgs.1.length := by
          simp [Expr.collectAppArgs]
        have hLenNe0 : ((Expr.app fn arg).collectAppArgs.1.length.toUInt64 == 0) = false := by
          rw [beq_eq_false_iff_ne]; intro heq
          have := congrArg UInt64.toNat heq; rw [hLenEq] at this
          simp only [UInt64.toNat_zero] at this; omega
        refine ⟨by omega, ?_, app_wireWF_of_collect (.app fn arg) h2.2.2.1 h3.2.2.1 hLenLt, fun fuel hf => ?_⟩
        · unfold putExpr; exact MatchesAt.seq h1.2.1 (MatchesAt.seq h2.2.1 h3.2.1)
        · cases fuel with | zero => omega | succ fuel' =>
            unfold getExprFuel getExprFromTag
            refine ReadsAt.bind h1.2.2 ?_
            simp only [Expr.FLAG_APP, hLenNe0, Bool.false_eq_true, ↓reduceIte]
            have hcc : ReadsAt (Ixon.checkCount (Expr.app fn arg).collectAppArgs.1.length.toUInt64 1) bytes r1 r1 () :=
              ReadsAt.checkCount _ 1 (by rw [hLenEq]; have := h2.1; have := h3.1; have := h3.2.1.2.1; omega)
            refine ReadsAt.bind hcc (ReadsAt.bind (h2.2.2.2 fuel' (by omega)) ?_)
            have hNotApp := collectAppArgs_base_not_app (.app fn arg)
            have hr3 := h3.2.2.2 (Expr.app fn arg).collectAppArgs.2 fuel' (by omega)
            rw [collectAppArgs_foldl] at hr3
            cases hbase : (Expr.app fn arg).collectAppArgs.2 with
            | app f' a' => exact absurd hbase (hNotApp f' a')
            | sort _ | var _ | ref _ _ | recur _ _ | prj _ _ _ | str _ | nat _ | lam _ _ | all _ _ | letE _ _ _ _ _ | share _ =>
              rw [hLenEq]; simpa only [hbase] using hr3
      | lam ty body =>
        unfold matchExpr at h
        have hcnt := countLam_eq body 1
        rw [hcnt] at h
        have hLenEq1 : 1 + body.collectLamBinders.1.length = (Expr.lam ty body).collectLamBinders.1.length := by
          simp [Expr.collectLamBinders]; omega
        rw [hLenEq1] at h
        obtain ⟨r1, hm1, h⟩ := step_eq h
        obtain ⟨r2, hm2, h⟩ := step_eq h
        have h1 := matchTag4_sound bytes pos Expr.FLAG_LAM (Expr.lam ty body).collectLamBinders.1.length.toUInt64 r1 (by decide) hm1
        have h2 := (ih ty.nodeCount (by simp [Expr.nodeCount] at hle; omega)).1 ty r1 r2 (Nat.le_refl _) hm2
        have h3 := (ih body.nodeCount (by simp [Expr.nodeCount] at hle; omega)).2.1 body r2 pos' (Nat.le_refl _) h
        have hLenLt : (Expr.lam ty body).collectLamBinders.1.length < UInt64.size := by
          have := h3.2.1.2.1; simp [Expr.collectLamBinders]; omega
        have hLenEq : (Expr.lam ty body).collectLamBinders.1.length.toUInt64.toNat =
            (Expr.lam ty body).collectLamBinders.1.length := by
          change _ % UInt64.size = _; exact Nat.mod_eq_of_lt hLenLt
        have hLenNe0 : ((Expr.lam ty body).collectLamBinders.1.length.toUInt64 == 0) = false := by
          rw [beq_eq_false_iff_ne]; intro heq
          have := congrArg UInt64.toNat heq; rw [hLenEq] at this
          simp [Expr.collectLamBinders] at this
        have hBwf : ∀ b ∈ (Expr.lam ty body).collectLamBinders.1, b.wireWF := by
          intro b hb; simp only [Expr.collectLamBinders, List.mem_cons] at hb
          rcases hb with rfl | hmem; · exact h2.2.2.1
          · exact h3.2.2.2.1 b hmem
        refine ⟨by omega, ?_, lam_wireWF_of_collect (.lam ty body) h3.2.2.1 hBwf hLenLt, fun fuel hf => ?_⟩
        · unfold putExpr; simp only [Expr.collectLamBinders]
          refine MatchesAt.seq h1.2.1 ?_
          rw [forIn_list_putM_cons_seq]
          exact MatchesAt.seq h2.2.1 h3.2.1
        · cases fuel with | zero => omega | succ fuel' =>
            unfold getExprFuel getExprFromTag
            refine ReadsAt.bind h1.2.2 ?_
            simp only [Expr.FLAG_LAM, hLenNe0, Bool.false_eq_true, ↓reduceIte]
            have hcc : ReadsAt (Ixon.checkCount (Expr.lam ty body).collectLamBinders.1.length.toUInt64 1) bytes r1 r1 () :=
              ReadsAt.checkCount _ 1 (by rw [hLenEq]; simp [Expr.collectLamBinders]; have := h2.1; have := h3.1; have := h3.2.1.2.1; omega)
            refine ReadsAt.bind hcc ?_
            rw [hLenEq]
            have hLenSucc : (Expr.lam ty body).collectLamBinders.1.length = body.collectLamBinders.1.length + 1 := by
              simp [Expr.collectLamBinders]
            rw [hLenSucc]
            obtain ⟨mid, hBs, hBase⟩ := h3.2.2.2.2 fuel' (by omega)
            have hAllBs : ReadsAt (getExprLamBinders (getExprFuel fuel') (body.collectLamBinders.1.length + 1))
                bytes r1 mid (ty :: body.collectLamBinders.1) := by
              unfold getExprLamBinders
              exact ReadsAt.bind (h2.2.2.2 fuel' (by omega)) (ReadsAt.bind hBs (ReadsAt.pure _))
            refine ReadsAt.bind hAllBs (ReadsAt.bind hBase ?_)
            have hNotLam := collectLamBinders_base_not_lam body
            have hfold : (ty :: body.collectLamBinders.1).foldr .lam body.collectLamBinders.2 = .lam ty body := by
              simpa [Expr.collectLamBinders] using collectLamBinders_foldr (.lam ty body)
            cases hbase : body.collectLamBinders.2 with
            | lam t' b' => exact absurd hbase (hNotLam t' b')
            | sort _ | var _ | ref _ _ | recur _ _ | prj _ _ _ | str _ | nat _ | app _ _ | all _ _ | letE _ _ _ _ _ | share _ =>
              rw [hbase] at hfold; rw [hfold]; exact ReadsAt.pure _
      | all ty body =>
        unfold matchExpr at h
        have hcnt := countAll_eq body 1
        rw [hcnt] at h
        have hLenEq1 : 1 + body.collectAllBinders.1.length = (Expr.all ty body).collectAllBinders.1.length := by
          simp [Expr.collectAllBinders]; omega
        rw [hLenEq1] at h
        obtain ⟨r1, hm1, h⟩ := step_eq h
        obtain ⟨r2, hm2, h⟩ := step_eq h
        have h1 := matchTag4_sound bytes pos Expr.FLAG_ALL (Expr.all ty body).collectAllBinders.1.length.toUInt64 r1 (by decide) hm1
        have h2 := (ih ty.nodeCount (by simp [Expr.nodeCount] at hle; omega)).1 ty r1 r2 (Nat.le_refl _) hm2
        have h3 := (ih body.nodeCount (by simp [Expr.nodeCount] at hle; omega)).2.2.1 body r2 pos' (Nat.le_refl _) h
        have hLenLt : (Expr.all ty body).collectAllBinders.1.length < UInt64.size := by
          have := h3.2.1.2.1; simp [Expr.collectAllBinders]; omega
        have hLenEq : (Expr.all ty body).collectAllBinders.1.length.toUInt64.toNat =
            (Expr.all ty body).collectAllBinders.1.length := by
          change _ % UInt64.size = _; exact Nat.mod_eq_of_lt hLenLt
        have hLenNe0 : ((Expr.all ty body).collectAllBinders.1.length.toUInt64 == 0) = false := by
          rw [beq_eq_false_iff_ne]; intro heq
          have := congrArg UInt64.toNat heq; rw [hLenEq] at this
          simp [Expr.collectAllBinders] at this
        have hBwf : ∀ b ∈ (Expr.all ty body).collectAllBinders.1, b.wireWF := by
          intro b hb; simp only [Expr.collectAllBinders, List.mem_cons] at hb
          rcases hb with rfl | hmem; · exact h2.2.2.1
          · exact h3.2.2.2.1 b hmem
        refine ⟨by omega, ?_, all_wireWF_of_collect (.all ty body) h3.2.2.1 hBwf hLenLt, fun fuel hf => ?_⟩
        · unfold putExpr; simp only [Expr.collectAllBinders]
          refine MatchesAt.seq h1.2.1 ?_
          rw [forIn_list_putM_cons_seq]
          exact MatchesAt.seq h2.2.1 h3.2.1
        · cases fuel with | zero => omega | succ fuel' =>
            unfold getExprFuel getExprFromTag
            refine ReadsAt.bind h1.2.2 ?_
            simp only [Expr.FLAG_ALL, hLenNe0, Bool.false_eq_true, ↓reduceIte]
            have hcc : ReadsAt (Ixon.checkCount (Expr.all ty body).collectAllBinders.1.length.toUInt64 1) bytes r1 r1 () :=
              ReadsAt.checkCount _ 1 (by rw [hLenEq]; simp [Expr.collectAllBinders]; have := h2.1; have := h3.1; have := h3.2.1.2.1; omega)
            refine ReadsAt.bind hcc ?_
            rw [hLenEq]
            have hLenSucc : (Expr.all ty body).collectAllBinders.1.length = body.collectAllBinders.1.length + 1 := by
              simp [Expr.collectAllBinders]
            rw [hLenSucc]
            obtain ⟨mid, hBs, hBase⟩ := h3.2.2.2.2 fuel' (by omega)
            have hAllBs : ReadsAt (getExprAllBinders (getExprFuel fuel') (body.collectAllBinders.1.length + 1))
                bytes r1 mid (ty :: body.collectAllBinders.1) := by
              unfold getExprAllBinders
              exact ReadsAt.bind (h2.2.2.2 fuel' (by omega)) (ReadsAt.bind hBs (ReadsAt.pure _))
            refine ReadsAt.bind hAllBs (ReadsAt.bind hBase ?_)
            have hNotAll := collectAllBinders_base_not_all body
            have hfold : (ty :: body.collectAllBinders.1).foldr .all body.collectAllBinders.2 = .all ty body := by
              simpa [Expr.collectAllBinders] using collectAllBinders_foldr (.all ty body)
            cases hbase : body.collectAllBinders.2 with
            | all t' b' => exact absurd hbase (hNotAll t' b')
            | sort _ | var _ | ref _ _ | recur _ _ | prj _ _ _ | str _ | nat _ | app _ _ | lam _ _ | letE _ _ _ _ _ | share _ =>
              rw [hbase] at hfold; rw [hfold]; exact ReadsAt.pure _
    refine ⟨hExpr, ?_, ?_, ?_⟩
    · -- matchLamTail
      intro e pos pos' hle h
      cases e with
      | lam ty body =>
        unfold matchLamTail at h
        obtain ⟨r1, hm1, h⟩ := step_eq h
        have h1 := (ih ty.nodeCount (by simp [Expr.nodeCount] at hle; omega)).1 ty pos r1 (Nat.le_refl _) hm1
        have h2 := (ih body.nodeCount (by simp [Expr.nodeCount] at hle; omega)).2.1 body r1 pos' (Nat.le_refl _) h
        simp only [Expr.collectLamBinders, List.length_cons]
        rw [forIn_list_putM_cons_seq]
        refine ⟨by omega, MatchesAt.seq h1.2.1 h2.2.1, h2.2.2.1, fun b hb => ?_, fun fuel hf => ?_⟩
        · rcases List.mem_cons.mp hb with rfl | hm; · exact h1.2.2.1
          · exact h2.2.2.2.1 b hm
        · obtain ⟨mid, hBs, hBase⟩ := h2.2.2.2.2 fuel (by omega)
          refine ⟨mid, ?_, hBase⟩
          unfold getExprLamBinders
          exact ReadsAt.bind (h1.2.2.2 fuel (by omega)) (ReadsAt.bind hBs (ReadsAt.pure _))
      | sort | var | ref | recur | prj | str | nat | app | all | letE | share =>
        unfold matchLamTail at h
        have h1 := hExpr _ pos pos' hle h
        simp only [Expr.collectLamBinders, List.length_nil, Nat.add_zero]
        rw [forIn_list_putM_nil_seq]
        refine ⟨h1.1, h1.2.1, h1.2.2.1, (fun _ hb => nomatch hb),
          fun fuel hf => ⟨pos, ReadsAt.pure [], h1.2.2.2 fuel hf⟩⟩
    · -- matchAllTail
      intro e pos pos' hle h
      cases e with
      | all ty body =>
        unfold matchAllTail at h
        obtain ⟨r1, hm1, h⟩ := step_eq h
        have h1 := (ih ty.nodeCount (by simp [Expr.nodeCount] at hle; omega)).1 ty pos r1 (Nat.le_refl _) hm1
        have h2 := (ih body.nodeCount (by simp [Expr.nodeCount] at hle; omega)).2.2.1 body r1 pos' (Nat.le_refl _) h
        simp only [Expr.collectAllBinders, List.length_cons]
        rw [forIn_list_putM_cons_seq]
        refine ⟨by omega, MatchesAt.seq h1.2.1 h2.2.1, h2.2.2.1, fun b hb => ?_, fun fuel hf => ?_⟩
        · rcases List.mem_cons.mp hb with rfl | hm; · exact h1.2.2.1
          · exact h2.2.2.2.1 b hm
        · obtain ⟨mid, hBs, hBase⟩ := h2.2.2.2.2 fuel (by omega)
          refine ⟨mid, ?_, hBase⟩
          unfold getExprAllBinders
          exact ReadsAt.bind (h1.2.2.2 fuel (by omega)) (ReadsAt.bind hBs (ReadsAt.pure _))
      | sort | var | ref | recur | prj | str | nat | app | lam | letE | share =>
        unfold matchAllTail at h
        have h1 := hExpr _ pos pos' hle h
        simp only [Expr.collectAllBinders, List.length_nil, Nat.add_zero]
        rw [forIn_list_putM_nil_seq]
        refine ⟨h1.1, h1.2.1, h1.2.2.1, (fun _ hb => nomatch hb),
          fun fuel hf => ⟨pos, ReadsAt.pure [], h1.2.2.2 fuel hf⟩⟩
    · -- matchExprList
      intro l pos pos' hle h
      cases l with
      | nil =>
        unfold matchExprList at h
        split at h; · next hpos =>
          have hp : pos' = pos := by omega
          subst hp
          rw [forIn_list_putM_nil]
          exact ⟨by simp, MatchesAt.pure hpos, (fun _ ha => nomatch ha), fun acc _ _ => ReadsAt.pure acc⟩
        · omega
      | cons a as =>
        unfold matchExprList at h
        obtain ⟨r1, hm1, h⟩ := step_eq h
        have h1 := (ih a.nodeCount (by simp [listNodeSum] at hle; omega)).1 a pos r1 (Nat.le_refl _) hm1
        have h2 := (ih (listNodeSum as) (by simp [listNodeSum] at hle; have := expr_nodeCount_pos a; omega)).2.2.2 as r1 pos' (Nat.le_refl _) h
        rw [forIn_list_putM_cons]
        refine ⟨by simp; omega, MatchesAt.seq h1.2.1 h2.2.1, fun x hx => ?_, fun acc fuel hf => ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hmem; · exact h1.2.2.1
          · exact h2.2.2.1 x hmem
        · simp only [List.length_cons, List.foldl_cons]
          unfold getExprAppArgs
          exact ReadsAt.bind (h1.2.2.2 fuel (by omega)) (h2.2.2.2 (.app acc a) fuel (by omega))

private theorem matchExpr_sound (bytes : ByteArray) (hBytesLt : bytes.size < UInt64.size)
    (e : Expr) (pos pos' : Nat) (h : matchExpr bytes pos e = pos' + 1) :
    pos < pos' ∧ MatchesAt (putExpr e) bytes pos pos' ∧ ReadsAt getExpr bytes pos pos' e ∧ e.wireWF := by
  have hb := (matchExpr_sound_bundle bytes hBytesLt e.nodeCount).1 e pos pos' (Nat.le_refl _) h
  refine ⟨hb.1, hb.2.1, ?_, hb.2.2.1⟩
  unfold getExpr
  refine ReadsAt.bind (ReadsAt.pure ({ idx := pos, bytes } : GetState)) ?_
  have hle := hb.2.1.2.1
  exact hb.2.2.2 (bytes.size - pos + 1) (by omega)

/-! ### Enum Flag Round-Trip Helpers -/

private theorem packDefinitionFlags_props (d : Definition) :
    let f := packDefinitionFlags d
    ¬ ((f >>> 2) &&& 3 > 2 || (f &&& 3) > 2) = true ∧
    f >>> 4 = d.asserts.toCode ∧
    unpackDefKindSafety (f &&& 15) = (d.kind, d.safety) := by
  have hlt := DefAsserts.toCode_lt d.asserts
  have h16 : ∀ (c : UInt8), c < 16 →
      ∀ (k : Ix.DefKind) (s : Ix.DefinitionSafety),
        let f := packDefKindSafety k s ||| (c <<< 4)
        ¬ ((f >>> 2) &&& 3 > 2 || (f &&& 3) > 2) = true ∧
        f >>> 4 = c ∧
        unpackDefKindSafety (f &&& 15) = (k, s) := by
    intro c hc k s
    cases k <;> cases s <;> (revert c hc; decide)
  exact h16 d.asserts.toCode hlt d.kind d.safety

private theorem packBools2_props (k u : Bool) :
    let f := packBools [k, u]
    ¬ (f > 3) ∧ (unpackBools 2 f)[0]! = k ∧ (unpackBools 2 f)[1]! = u := by
  cases k <;> cases u <;> decide

private theorem packBools1_props (u : Bool) :
    packBools [u] = if u then 1 else 0 := by
  cases u <;> rfl

private theorem packConstructorFlags_props (c : Constructor) :
    let f := packConstructorFlags c
    ¬ (f > 3) ∧ (f &&& 1 == 1) = c.isUnsafe ∧ (f &&& 2 == 2) = !c.fieldModes.isInherited := by
  unfold packConstructorFlags
  cases c.isUnsafe <;> cases c.fieldModes.isInherited <;> decide

private theorem binderNodeByte_props (tag : UInt8) (ht : tag = 0 ∨ tag = 1 ∨ tag = 2 ∨ tag = 4)
    (m : AllMode) :
    let b := binderNodeByte tag m
    (b == 3) = false ∧ b >>> 3 = m.toCode ∧ b &&& 7 = tag := by
  have hm := AllMode.toCode_lt m
  have hall : ∀ (c : UInt8), c < 32 →
      ∀ (t : UInt8), t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 4 →
        let b := t ||| (c <<< 3)
        (b == 3) = false ∧ b >>> 3 = c ∧ b &&& 7 = t := by
    decide
  exact hall m.toCode hm tag ht

/-! ### Constant & Binder Soundness (`MatchesAt` + `ReadsAt` + `wireWF`) -/

private theorem matchDefAssertsExt_sound (bytes : ByteArray) (pos : Nat) (a : DefAsserts)
    (pos' : Nat) (h : matchDefAssertsExt bytes pos a = pos' + 1) :
    MatchesAt (putDefAssertsExt a) bytes pos pos' ∧
    ReadsAt (getDefAssertsExt a.toCode) bytes pos pos' a.extCode := by
  unfold matchDefAssertsExt at h
  unfold putDefAssertsExt getDefAssertsExt
  rw [DefAsserts.toCode_ext]
  cases hne : (a.extCode != 0)
  · simp only [hne, Bool.false_eq_true, ↓reduceIte] at h ⊢
    split at h; · next hle =>
      have hp : pos' = pos := by omega
      subst hp
      have he0 : a.extCode = 0 := by
        have hnot : ¬ a.extCode ≠ 0 := by simpa [bne_iff_ne] using hne
        exact Classical.not_not.mp hnot
      rw [he0]
      exact ⟨MatchesAt.pure hle, ReadsAt.pure 0⟩
    · omega
  · simp only [hne, ↓reduceIte] at h ⊢
    have hu := matchU8_sound bytes pos a.extCode pos' h
    exact ⟨hu.2.1, hu.2.2⟩

private theorem matchDefinition_sound (bytes : ByteArray) (hBytesLt : bytes.size < UInt64.size)
    (d : Definition) (pos pos' : Nat) (h : matchDefinition bytes pos d = pos' + 1) :
    pos + 1 ≤ pos' ∧ MatchesAt (putDefinition d) bytes pos pos' ∧
    ReadsAt getDefinition bytes pos pos' d ∧ d.wireWF := by
  unfold matchDefinition at h
  obtain ⟨r1, hm1, h⟩ := step_eq h
  obtain ⟨r2, hm2, h⟩ := step_eq h
  obtain ⟨r3, hm3, h⟩ := step_eq h
  obtain ⟨r4, hm4, h⟩ := step_eq h
  have h1 := matchU8_sound bytes pos (packDefinitionFlags d) r1 hm1
  have h2 := matchDefAssertsExt_sound bytes r1 d.asserts r2 hm2
  have h3 := matchTag0_sound bytes r2 d.lvls r3 hm3
  have h4 := matchExpr_sound bytes hBytesLt d.typ r3 r4 hm4
  have h5 := matchExpr_sound bytes hBytesLt d.value r4 pos' h
  have hfp := packDefinitionFlags_props d
  refine ⟨by have := h2.1.1; omega, ?_, ?_, ⟨h4.2.2.2, h5.2.2.2⟩⟩
  · unfold putDefinition
    exact MatchesAt.seq h1.2.1 (MatchesAt.seq h2.1 (MatchesAt.seq h3.2.1 (MatchesAt.seq h4.2.1 h5.2.1)))
  · unfold getDefinition
    refine ReadsAt.bind h1.2.2 ?_
    simp only [hfp.1, hfp.2.1, hfp.2.2]
    refine ReadsAt.bind h2.2 ?_
    simp only [DefAsserts.ofCodes?_toCode]
    refine ReadsAt.bind h3.2.2 (ReadsAt.bind h4.2.2.1 (ReadsAt.bind h5.2.2.1 ?_))
    cases d; exact ReadsAt.pure _

private theorem matchRecursorRule_sound (bytes : ByteArray) (hBytesLt : bytes.size < UInt64.size)
    (r : RecursorRule) (pos pos' : Nat) (h : matchRecursorRule bytes pos r = pos' + 1) :
    pos + 2 ≤ pos' ∧ MatchesAt (putRecursorRule r) bytes pos pos' ∧
    ReadsAt getRecursorRule bytes pos pos' r ∧ r.wireWF := by
  unfold matchRecursorRule at h
  obtain ⟨r1, hm1, h⟩ := step_eq h
  have h1 := matchTag0_sound bytes pos r.fields r1 hm1
  have h2 := matchExpr_sound bytes hBytesLt r.rhs r1 pos' h
  refine ⟨by omega, ?_, ?_, h2.2.2.2⟩
  · unfold putRecursorRule; exact MatchesAt.seq h1.2.1 h2.2.1
  · unfold getRecursorRule
    refine ReadsAt.bind h1.2.2 (ReadsAt.bind h2.2.2.1 ?_)
    cases r; exact ReadsAt.pure _

private theorem matchRecursor_sound (bytes : ByteArray) (hBytesLt : bytes.size < UInt64.size)
    (r : Recursor) (pos pos' : Nat) (h : matchRecursor bytes pos r = pos' + 1) :
    pos + 1 ≤ pos' ∧ MatchesAt (putRecursor r) bytes pos pos' ∧
    ReadsAt getRecursor bytes pos pos' r ∧ r.wireWF := by
  unfold matchRecursor at h
  obtain ⟨r1, hm1, h⟩ := step_eq h
  obtain ⟨r2, hm2, h⟩ := step_eq h
  obtain ⟨r3, hm3, h⟩ := step_eq h
  obtain ⟨r4, hm4, h⟩ := step_eq h
  obtain ⟨r5, hm5, h⟩ := step_eq h
  obtain ⟨r6, hm6, h⟩ := step_eq h
  obtain ⟨r7, hm7, h⟩ := step_eq h
  obtain ⟨r8, hm8, h⟩ := step_eq h
  have h1 := matchU8_sound bytes pos (packBools [r.k, r.isUnsafe]) r1 hm1
  have h2 := matchTag0_sound bytes r1 r.lvls r2 hm2
  have h3 := matchTag0_sound bytes r2 r.params r3 hm3
  have h4 := matchTag0_sound bytes r3 r.indices r4 hm4
  have h5 := matchTag0_sound bytes r4 r.motives r5 hm5
  have h6 := matchTag0_sound bytes r5 r.minors r6 hm6
  have h7 := matchExpr_sound bytes hBytesLt r.typ r6 r7 hm7
  have h8 := matchTag0_sound bytes r7 r.rules.size.toUInt64 r8 hm8
  have h9 := matchArray_sound matchRecursorRule putRecursorRule getRecursorRule RecursorRule.wireWF 2
    bytes r.rules (fun rl _ p p' hm => matchRecursorRule_sound bytes hBytesLt rl p p' hm) h
  have hszLt : r.rules.size < UInt64.size := by have := h9.1; have := h9.2.1.2.1; omega
  have hszEq : r.rules.size.toUInt64.toNat = r.rules.size := by
    change _ % UInt64.size = _; exact Nat.mod_eq_of_lt hszLt
  have hbp := packBools2_props r.k r.isUnsafe
  refine ⟨by omega, ?_, ?_, ⟨h7.2.2.2, hszLt, h9.2.2.2.2⟩⟩
  · unfold putRecursor
    exact MatchesAt.seq h1.2.1 (MatchesAt.seq h2.2.1 (MatchesAt.seq h3.2.1
      (MatchesAt.seq h4.2.1 (MatchesAt.seq h5.2.1 (MatchesAt.seq h6.2.1
        (MatchesAt.seq h7.2.1 (MatchesAt.seq h8.2.1 h9.2.1)))))))
  · unfold getRecursor
    refine ReadsAt.bind h1.2.2 ?_
    simp only [hbp.1, ↓reduceIte, hbp.2.1, hbp.2.2]
    refine ReadsAt.bind h2.2.2 (ReadsAt.bind h3.2.2 (ReadsAt.bind h4.2.2
      (ReadsAt.bind h5.2.2 (ReadsAt.bind h6.2.2 (ReadsAt.bind h7.2.2.1
        (ReadsAt.bind h8.2.2 ?_))))))
    rw [hszEq]
    have hcc : ReadsAt (Ixon.checkCount r.rules.size.toUInt64 2) bytes r8 r8 () :=
      ReadsAt.checkCount _ 2 (by rw [hszEq]; have := h9.1; have := h9.2.1.2.1; omega)
    refine ReadsAt.bind hcc (ReadsAt.bind h9.2.2.1 ?_)
    cases r; exact ReadsAt.pure _

private theorem matchAxiom_sound (bytes : ByteArray) (hBytesLt : bytes.size < UInt64.size)
    (a : Axiom) (pos pos' : Nat) (h : matchAxiom bytes pos a = pos' + 1) :
    pos + 1 ≤ pos' ∧ MatchesAt (putAxiom a) bytes pos pos' ∧
    ReadsAt getAxiom bytes pos pos' a ∧ a.wireWF := by
  unfold matchAxiom at h
  obtain ⟨r1, hm1, h⟩ := step_eq h
  obtain ⟨r2, hm2, h⟩ := step_eq h
  have h1 := matchU8_sound bytes pos (if a.isUnsafe then 1 else 0) r1 hm1
  have h2 := matchTag0_sound bytes r1 a.lvls r2 hm2
  have h3 := matchExpr_sound bytes hBytesLt a.typ r2 pos' h
  refine ⟨by omega, ?_, ?_, h3.2.2.2⟩
  · unfold putAxiom; exact MatchesAt.seq h1.2.1 (MatchesAt.seq h2.2.1 h3.2.1)
  · unfold getAxiom
    refine ReadsAt.bind (matchBool_reads bytes pos r1 a.isUnsafe h1.2.2)
      (ReadsAt.bind h2.2.2 (ReadsAt.bind h3.2.2.1 ?_))
    cases a; exact ReadsAt.pure _

private theorem matchQuotient_sound (bytes : ByteArray) (hBytesLt : bytes.size < UInt64.size)
    (q : Quotient) (pos pos' : Nat) (h : matchQuotient bytes pos q = pos' + 1) :
    pos + 1 ≤ pos' ∧ MatchesAt (putQuotient q) bytes pos pos' ∧
    ReadsAt getQuotient bytes pos pos' q ∧ q.wireWF := by
  unfold matchQuotient at h
  obtain ⟨r1, hm1, h⟩ := step_eq h
  obtain ⟨r2, hm2, h⟩ := step_eq h
  have h1 := matchU8_sound bytes pos _ r1 hm1
  have h2 := matchTag0_sound bytes r1 q.lvls r2 hm2
  have h3 := matchExpr_sound bytes hBytesLt q.typ r2 pos' h
  refine ⟨by omega, ?_, ?_, h3.2.2.2⟩
  · unfold putQuotient; exact MatchesAt.seq h1.2.1 (MatchesAt.seq h2.2.1 h3.2.1)
  · unfold getQuotient
    refine ReadsAt.bind h1.2.2 ?_
    cases q with | mk kind lvls typ =>
      cases kind <;>
        exact ReadsAt.bind (ReadsAt.pure _) (ReadsAt.bind h2.2.2 (ReadsAt.bind h3.2.2.1 (ReadsAt.pure _)))

private theorem matchFieldMode_sound (bytes : ByteArray) (pos : Nat) (m : FieldMode) (pos' : Nat)
    (h : matchFieldMode bytes pos m = pos' + 1) :
    pos + 1 ≤ pos' ∧ MatchesAt (putU8 m.toCode) bytes pos pos' ∧
    ReadsAt getFieldMode bytes pos pos' m ∧ True := by
  have hu := matchU8_sound bytes pos m.toCode pos' h
  refine ⟨by omega, hu.2.1, ?_, True.intro⟩
  unfold getFieldMode
  refine ReadsAt.bind hu.2.2 ?_
  simp only [FieldMode.ofCode?_toCode]
  exact ReadsAt.pure m

private theorem matchConstructor_sound (bytes : ByteArray) (hBytesLt : bytes.size < UInt64.size)
    (c : Constructor) (pos pos' : Nat) (h : matchConstructor bytes pos c = pos' + 1) :
    pos + 6 ≤ pos' ∧ MatchesAt (putConstructor c) bytes pos pos' ∧
    ReadsAt getConstructor bytes pos pos' c ∧ c.wireWF := by
  unfold matchConstructor at h
  obtain ⟨r1, hm1, h⟩ := step_eq h
  obtain ⟨r2, hm2, h⟩ := step_eq h
  obtain ⟨r3, hm3, h⟩ := step_eq h
  obtain ⟨r4, hm4, h⟩ := step_eq h
  obtain ⟨r5, hm5, h⟩ := step_eq h
  obtain ⟨r6, hm6, h⟩ := step_eq h
  have h1 := matchU8_sound bytes pos (packConstructorFlags c) r1 hm1
  have h2 := matchTag0_sound bytes r1 c.lvls r2 hm2
  have h3 := matchTag0_sound bytes r2 c.cidx r3 hm3
  have h4 := matchTag0_sound bytes r3 c.params r4 hm4
  have h5 := matchTag0_sound bytes r4 c.fields r5 hm5
  have h6 := matchArray_sound matchFieldMode (fun m => putU8 m.toCode) getFieldMode
    (fun _ => True) 1 bytes c.fieldModes.toArray
    (fun m _ p p' hm => matchFieldMode_sound bytes p m p' hm) hm6
  have h7 := matchExpr_sound bytes hBytesLt c.typ r6 pos' h
  have hfp := packConstructorFlags_props c
  refine ⟨by have := h6.1; omega, ?_, ?_, h7.2.2.2⟩
  · unfold putConstructor
    exact MatchesAt.seq h1.2.1 (MatchesAt.seq h2.2.1 (MatchesAt.seq h3.2.1
      (MatchesAt.seq h4.2.1 (MatchesAt.seq h5.2.1 (MatchesAt.seq h6.2.1 h7.2.1)))))
  · unfold getConstructor
    refine ReadsAt.bind h1.2.2 ?_
    simp only [hfp.1, hfp.2.1, hfp.2.2]
    refine ReadsAt.bind h2.2.2 (ReadsAt.bind h3.2.2 (ReadsAt.bind h4.2.2 (ReadsAt.bind h5.2.2 ?_)))
    have hFm : ReadsAt (getConstructorFieldModes (!c.fieldModes.isInherited) c.fields.toNat)
        bytes r5 r6 c.fieldModes := by
      unfold getConstructorFieldModes
      cases hfm : c.fieldModes with
      | inherited =>
        simp only [FieldModes.isInherited, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hr6 : r6 = r5 := by
          rw [hfm] at hm6; simp only [FieldModes.toArray] at hm6
          unfold matchArrayLoop at hm6
          simp only [Array.size_empty, Nat.not_lt_zero, ↓reduceDIte] at hm6
          split at hm6 <;> omega
        rw [hr6]; exact ReadsAt.pure FieldModes.inherited
      | listed vec hsh =>
        simp only [FieldModes.isInherited, Bool.not_false, ↓reduceIte]
        unfold getFieldModes
        have hsz : c.fieldModes.toArray.size = c.fields.toNat := by
          simp [hfm, FieldModes.toArray, vec.size_toArray]
        have hszLt : c.fields.toNat < UInt64.size := c.fields.toBitVec.isLt
        have hszEq : c.fields.toNat.toUInt64.toNat = c.fields.toNat := by
          change _ % UInt64.size = _; exact Nat.mod_eq_of_lt hszLt
        have hcc : ReadsAt (Ixon.checkCount c.fields.toNat.toUInt64 1) bytes r5 r5 () :=
          ReadsAt.checkCount _ 1 (by rw [hszEq, ← hsz]; have := h6.1; have := h6.2.1.2.1; omega)
        refine ReadsAt.bind hcc ?_
        have hga : ReadsAt (getArray getFieldMode c.fields.toNat) bytes r5 r6 c.fieldModes.toArray := by
          have h6r := h6.2.2.2.1
          generalize hArr : c.fieldModes.toArray = arr at h6r hsz ⊢
          rw [← hsz]; exact h6r
        refine ReadsAt.bind hga ?_
        have hl := FieldModes.listed?_toArray c.fieldModes (by simp [hfm, FieldModes.isInherited])
        rw [hl]; dsimp only; rw [hfm]; exact ReadsAt.pure (FieldModes.listed vec hsh)
    refine ReadsAt.bind hFm (ReadsAt.bind h7.2.2.1 ?_)
    cases c; exact ReadsAt.pure _

private theorem matchInductive_sound (bytes : ByteArray) (hBytesLt : bytes.size < UInt64.size)
    (i : Inductive) (pos pos' : Nat) (h : matchInductive bytes pos i = pos' + 1) :
    pos + 1 ≤ pos' ∧ MatchesAt (putInductive i) bytes pos pos' ∧
    ReadsAt getInductive bytes pos pos' i ∧ i.wireWF := by
  unfold matchInductive at h
  obtain ⟨r1, hm1, h⟩ := step_eq h
  obtain ⟨r2, hm2, h⟩ := step_eq h
  obtain ⟨r3, hm3, h⟩ := step_eq h
  obtain ⟨r4, hm4, h⟩ := step_eq h
  obtain ⟨r5, hm5, h⟩ := step_eq h
  obtain ⟨r6, hm6, h⟩ := step_eq h
  have h1 := matchU8_sound bytes pos (packBools [i.isUnsafe]) r1 hm1
  have h2 := matchTag0_sound bytes r1 i.lvls r2 hm2
  have h3 := matchTag0_sound bytes r2 i.params r3 hm3
  have h4 := matchTag0_sound bytes r3 i.indices r4 hm4
  have h5 := matchExpr_sound bytes hBytesLt i.typ r4 r5 hm5
  have h6 := matchTag0_sound bytes r5 i.ctors.size.toUInt64 r6 hm6
  have h7 := matchArray_sound matchConstructor putConstructor getConstructor Constructor.wireWF 6
    bytes i.ctors (fun c _ p p' hm => matchConstructor_sound bytes hBytesLt c p p' hm) h
  have hszLt : i.ctors.size < UInt64.size := by have := h7.1; have := h7.2.1.2.1; omega
  have hszEq : i.ctors.size.toUInt64.toNat = i.ctors.size := by
    change _ % UInt64.size = _; exact Nat.mod_eq_of_lt hszLt
  have hBool : ReadsAt (Serialize.get : GetM Bool) bytes pos r1 i.isUnsafe :=
    matchBool_reads bytes pos r1 i.isUnsafe (by simpa [packBools1_props] using h1.2.2)
  refine ⟨by omega, ?_, ?_, ⟨h5.2.2.2, hszLt, h7.2.2.2.2⟩⟩
  · unfold putInductive
    exact MatchesAt.seq h1.2.1 (MatchesAt.seq h2.2.1 (MatchesAt.seq h3.2.1
      (MatchesAt.seq h4.2.1 (MatchesAt.seq h5.2.1 (MatchesAt.seq h6.2.1 h7.2.1)))))
  · unfold getInductive
    refine ReadsAt.bind hBool (ReadsAt.bind h2.2.2 (ReadsAt.bind h3.2.2
      (ReadsAt.bind h4.2.2 (ReadsAt.bind h5.2.2.1 (ReadsAt.bind h6.2.2 ?_)))))
    rw [hszEq]
    have hcc : ReadsAt (Ixon.checkCount i.ctors.size.toUInt64 6) bytes r6 r6 () :=
      ReadsAt.checkCount _ 6 (by rw [hszEq]; have := h7.1; have := h7.2.1.2.1; omega)
    refine ReadsAt.bind hcc (ReadsAt.bind h7.2.2.1 ?_)
    cases i; exact ReadsAt.pure _

private theorem matchMutConst_sound (bytes : ByteArray) (hBytesLt : bytes.size < UInt64.size)
    (m : MutConst) (pos pos' : Nat) (h : matchMutConst bytes pos m = pos' + 1) :
    pos + 1 ≤ pos' ∧ MatchesAt (putMutConst m) bytes pos pos' ∧
    ReadsAt getMutConst bytes pos pos' m ∧ m.wireWF := by
  cases m with
  | defn d =>
    unfold matchMutConst at h; dsimp only at h
    obtain ⟨r1, hm1, h⟩ := step_eq h
    have h1 := matchU8_sound bytes pos 0 r1 hm1
    have h2 := matchDefinition_sound bytes hBytesLt d r1 pos' h
    exact ⟨by omega, MatchesAt.seqRight h1.2.1 h2.2.1,
      by unfold getMutConst; exact ReadsAt.bind h1.2.2 (ReadsAt.map h2.2.2.1), h2.2.2.2⟩
  | indc i =>
    unfold matchMutConst at h; dsimp only at h
    obtain ⟨r1, hm1, h⟩ := step_eq h
    have h1 := matchU8_sound bytes pos 1 r1 hm1
    have h2 := matchInductive_sound bytes hBytesLt i r1 pos' h
    exact ⟨by omega, MatchesAt.seqRight h1.2.1 h2.2.1,
      by unfold getMutConst; exact ReadsAt.bind h1.2.2 (ReadsAt.map h2.2.2.1), h2.2.2.2⟩
  | recr r =>
    unfold matchMutConst at h; dsimp only at h
    obtain ⟨r1, hm1, h⟩ := step_eq h
    have h1 := matchU8_sound bytes pos 2 r1 hm1
    have h2 := matchRecursor_sound bytes hBytesLt r r1 pos' h
    exact ⟨by omega, MatchesAt.seqRight h1.2.1 h2.2.1,
      by unfold getMutConst; exact ReadsAt.bind h1.2.2 (ReadsAt.map h2.2.2.1), h2.2.2.2⟩

private theorem matchConstantInfo_sound (bytes : ByteArray) (hBytesLt : bytes.size < UInt64.size)
    (ci : ConstantInfo) (pos pos' : Nat) (h : matchConstantInfo bytes pos ci = pos' + 1) :
    pos < pos' ∧ MatchesAt (putConstantInfo ci) bytes pos pos' ∧
    ReadsAt getConstantInfo bytes pos pos' ci ∧ ci.wireWF := by
  cases ci with
  | defn d =>
    unfold matchConstantInfo at h; dsimp only at h; obtain ⟨r1, hm1, h⟩ := step_eq h
    have h1 := matchTag4_sound bytes pos Constant.FLAG ConstantInfo.CONST_DEFN r1 (by decide) hm1
    have h2 := matchDefinition_sound bytes hBytesLt d r1 pos' h
    refine ⟨by omega, MatchesAt.seqRight h1.2.1 h2.2.1, ?_, h2.2.2.2⟩
    unfold getConstantInfo; refine ReadsAt.bind h1.2.2 ?_
    simp only [Constant.FLAG, Constant.FLAG_MUTS, ConstantInfo.CONST_DEFN,
      beq_self_eq_true, ↓reduceIte]
    exact ReadsAt.map h2.2.2.1
  | recr r =>
    unfold matchConstantInfo at h; dsimp only at h; obtain ⟨r1, hm1, h⟩ := step_eq h
    have h1 := matchTag4_sound bytes pos Constant.FLAG ConstantInfo.CONST_RECR r1 (by decide) hm1
    have h2 := matchRecursor_sound bytes hBytesLt r r1 pos' h
    refine ⟨by omega, MatchesAt.seqRight h1.2.1 h2.2.1, ?_, h2.2.2.2⟩
    unfold getConstantInfo; refine ReadsAt.bind h1.2.2 ?_
    simp only [Constant.FLAG, Constant.FLAG_MUTS, ConstantInfo.CONST_RECR,
      beq_self_eq_true, ↓reduceIte]
    exact ReadsAt.map h2.2.2.1
  | axio a =>
    unfold matchConstantInfo at h; dsimp only at h; obtain ⟨r1, hm1, h⟩ := step_eq h
    have h1 := matchTag4_sound bytes pos Constant.FLAG ConstantInfo.CONST_AXIO r1 (by decide) hm1
    have h2 := matchAxiom_sound bytes hBytesLt a r1 pos' h
    refine ⟨by omega, MatchesAt.seqRight h1.2.1 h2.2.1, ?_, h2.2.2.2⟩
    unfold getConstantInfo; refine ReadsAt.bind h1.2.2 ?_
    simp only [Constant.FLAG, Constant.FLAG_MUTS, ConstantInfo.CONST_AXIO,
      beq_self_eq_true, ↓reduceIte]
    exact ReadsAt.map h2.2.2.1
  | quot q =>
    unfold matchConstantInfo at h; dsimp only at h; obtain ⟨r1, hm1, h⟩ := step_eq h
    have h1 := matchTag4_sound bytes pos Constant.FLAG ConstantInfo.CONST_QUOT r1 (by decide) hm1
    have h2 := matchQuotient_sound bytes hBytesLt q r1 pos' h
    refine ⟨by omega, MatchesAt.seqRight h1.2.1 h2.2.1, ?_, h2.2.2.2⟩
    unfold getConstantInfo; refine ReadsAt.bind h1.2.2 ?_
    simp only [Constant.FLAG, Constant.FLAG_MUTS, ConstantInfo.CONST_QUOT,
      beq_self_eq_true, ↓reduceIte]
    exact ReadsAt.map h2.2.2.1
  | cPrj p =>
    unfold matchConstantInfo at h; dsimp only at h
    obtain ⟨r1, hm1, h⟩ := step_eq h
    obtain ⟨r2, hm2, h⟩ := step_eq h
    obtain ⟨r3, hm3, h⟩ := step_eq h
    have h1 := matchTag4_sound bytes pos Constant.FLAG ConstantInfo.CONST_CPRJ r1 (by decide) hm1
    have h2 := matchTag0_sound bytes r1 p.idx r2 hm2
    have h3 := matchTag0_sound bytes r2 p.cidx r3 hm3
    have h4 := matchAddr_sound bytes r3 p.block pos' h
    refine ⟨by omega, ?_, ?_, h4.2.1⟩
    · unfold putConstantInfo putConstructorProj
      exact MatchesAt.seqRight h1.2.1 (MatchesAt.seq h2.2.1 (MatchesAt.seq h3.2.1 h4.2.2.1))
    · unfold getConstantInfo; refine ReadsAt.bind h1.2.2 ?_
      simp only [Constant.FLAG, Constant.FLAG_MUTS, ConstantInfo.CONST_CPRJ,
        beq_self_eq_true, ↓reduceIte]
      refine ReadsAt.map (f := ConstantInfo.cPrj) ?_
      unfold getConstructorProj
      refine ReadsAt.bind h2.2.2 (ReadsAt.bind h3.2.2 (ReadsAt.bind h4.2.2.2 ?_))
      cases p; exact ReadsAt.pure _
  | rPrj p =>
    unfold matchConstantInfo at h; dsimp only at h
    obtain ⟨r1, hm1, h⟩ := step_eq h
    obtain ⟨r2, hm2, h⟩ := step_eq h
    have h1 := matchTag4_sound bytes pos Constant.FLAG ConstantInfo.CONST_RPRJ r1 (by decide) hm1
    have h2 := matchTag0_sound bytes r1 p.idx r2 hm2
    have h3 := matchAddr_sound bytes r2 p.block pos' h
    refine ⟨by omega, ?_, ?_, h3.2.1⟩
    · unfold putConstantInfo putRecursorProj
      exact MatchesAt.seqRight h1.2.1 (MatchesAt.seq h2.2.1 h3.2.2.1)
    · unfold getConstantInfo; refine ReadsAt.bind h1.2.2 ?_
      simp only [Constant.FLAG, Constant.FLAG_MUTS, ConstantInfo.CONST_RPRJ,
        beq_self_eq_true, ↓reduceIte]
      refine ReadsAt.map (f := ConstantInfo.rPrj) ?_
      unfold getRecursorProj
      refine ReadsAt.bind h2.2.2 (ReadsAt.bind h3.2.2.2 ?_)
      cases p; exact ReadsAt.pure _
  | iPrj p =>
    unfold matchConstantInfo at h; dsimp only at h
    obtain ⟨r1, hm1, h⟩ := step_eq h
    obtain ⟨r2, hm2, h⟩ := step_eq h
    have h1 := matchTag4_sound bytes pos Constant.FLAG ConstantInfo.CONST_IPRJ r1 (by decide) hm1
    have h2 := matchTag0_sound bytes r1 p.idx r2 hm2
    have h3 := matchAddr_sound bytes r2 p.block pos' h
    refine ⟨by omega, ?_, ?_, h3.2.1⟩
    · unfold putConstantInfo putInductiveProj
      exact MatchesAt.seqRight h1.2.1 (MatchesAt.seq h2.2.1 h3.2.2.1)
    · unfold getConstantInfo; refine ReadsAt.bind h1.2.2 ?_
      simp only [Constant.FLAG, Constant.FLAG_MUTS, ConstantInfo.CONST_IPRJ,
        beq_self_eq_true, ↓reduceIte]
      refine ReadsAt.map (f := ConstantInfo.iPrj) ?_
      unfold getInductiveProj
      refine ReadsAt.bind h2.2.2 (ReadsAt.bind h3.2.2.2 ?_)
      cases p; exact ReadsAt.pure _
  | dPrj p =>
    unfold matchConstantInfo at h; dsimp only at h
    obtain ⟨r1, hm1, h⟩ := step_eq h
    obtain ⟨r2, hm2, h⟩ := step_eq h
    have h1 := matchTag4_sound bytes pos Constant.FLAG ConstantInfo.CONST_DPRJ r1 (by decide) hm1
    have h2 := matchTag0_sound bytes r1 p.idx r2 hm2
    have h3 := matchAddr_sound bytes r2 p.block pos' h
    refine ⟨by omega, ?_, ?_, h3.2.1⟩
    · unfold putConstantInfo putDefinitionProj
      exact MatchesAt.seqRight h1.2.1 (MatchesAt.seq h2.2.1 h3.2.2.1)
    · unfold getConstantInfo; refine ReadsAt.bind h1.2.2 ?_
      simp only [Constant.FLAG, Constant.FLAG_MUTS, ConstantInfo.CONST_DPRJ,
        beq_self_eq_true, ↓reduceIte]
      refine ReadsAt.map (f := ConstantInfo.dPrj) ?_
      unfold getDefinitionProj
      refine ReadsAt.bind h2.2.2 (ReadsAt.bind h3.2.2.2 ?_)
      cases p; exact ReadsAt.pure _
  | muts ms =>
    unfold matchConstantInfo at h; dsimp only at h
    obtain ⟨r1, hm1, h⟩ := step_eq h
    have h1 := matchTag4_sound bytes pos Constant.FLAG_MUTS ms.size.toUInt64 r1 (by decide) hm1
    have h2 := matchArray_sound matchMutConst putMutConst getMutConst MutConst.wireWF 1
      bytes ms (fun m _ p p' hm => matchMutConst_sound bytes hBytesLt m p p' hm) h
    have hszLt : ms.size < UInt64.size := by have := h2.1; have := h2.2.1.2.1; omega
    have hszEq : ms.size.toUInt64.toNat = ms.size := by
      change _ % UInt64.size = _; exact Nat.mod_eq_of_lt hszLt
    refine ⟨by omega, ?_, ?_, ⟨hszLt, h2.2.2.2.2⟩⟩
    · unfold putConstantInfo; exact MatchesAt.seq h1.2.1 h2.2.1
    · unfold getConstantInfo; refine ReadsAt.bind h1.2.2 ?_
      simp only [Constant.FLAG_MUTS, beq_self_eq_true, ↓reduceIte, hszEq]
      exact ReadsAt.bind h2.2.2.1 (ReadsAt.pure (ConstantInfo.muts ms))

private theorem matchBinderNode_sound (bytes : ByteArray) (hBytesLt : bytes.size < UInt64.size)
    (bn : BinderNode) (pos pos' : Nat) (h : matchBinderNode bytes pos bn = pos' + 1) :
    pos + 1 ≤ pos' ∧ MatchesAt (putBinderNode bn) bytes pos pos' ∧
    ReadsAt getBinderNode bytes pos pos' bn ∧ bn.wireWF := by
  cases bn with
  | never m =>
    unfold matchBinderNode at h; dsimp only at h
    have h1 := matchU8_sound bytes pos (binderNodeByte 0 m) pos' h
    have hbp := binderNodeByte_props 0 (Or.inl rfl) m
    refine ⟨by omega, by unfold putBinderNode; exact h1.2.1, ?_, True.intro⟩
    unfold getBinderNode; refine ReadsAt.bind h1.2.2 ?_
    simp only [hbp.1, Bool.false_eq_true, ↓reduceIte, hbp.2.1, AllMode.ofCode?_toCode, hbp.2.2]
    exact ReadsAt.pure (BinderNode.never m)
  | zero m =>
    unfold matchBinderNode at h; dsimp only at h
    have h1 := matchU8_sound bytes pos (binderNodeByte 1 m) pos' h
    have hbp := binderNodeByte_props 1 (Or.inr (Or.inl rfl)) m
    refine ⟨by omega, by unfold putBinderNode; exact h1.2.1, ?_, True.intro⟩
    unfold getBinderNode; refine ReadsAt.bind h1.2.2 ?_
    simp only [hbp.1, Bool.false_eq_true, ↓reduceIte, hbp.2.1, AllMode.ofCode?_toCode, hbp.2.2]
    exact ReadsAt.pure (BinderNode.zero m)
  | undecided m =>
    unfold matchBinderNode at h; dsimp only at h
    have h1 := matchU8_sound bytes pos (binderNodeByte 4 m) pos' h
    have hbp := binderNodeByte_props 4 (Or.inr (Or.inr (Or.inr rfl))) m
    refine ⟨by omega, by unfold putBinderNode; exact h1.2.1, ?_, True.intro⟩
    unfold getBinderNode; refine ReadsAt.bind h1.2.2 ?_
    simp only [hbp.1, Bool.false_eq_true, ↓reduceIte, hbp.2.1, AllMode.ofCode?_toCode, hbp.2.2]
    exact ReadsAt.pure (BinderNode.undecided m)
  | share variant =>
    unfold matchBinderNode at h; dsimp only at h
    obtain ⟨r1, hm1, h⟩ := step_eq h
    have h1 := matchU8_sound bytes pos 3 r1 hm1
    have h2 := matchTag0_sound bytes r1 variant pos' h
    refine ⟨by omega, by unfold putBinderNode; exact MatchesAt.seq h1.2.1 h2.2.1, ?_, True.intro⟩
    unfold getBinderNode; refine ReadsAt.bind h1.2.2 ?_
    simp only [beq_self_eq_true, ↓reduceIte]
    exact ReadsAt.bind h2.2.2 (ReadsAt.pure (BinderNode.share variant))
  | ifAllZero params m =>
    unfold matchBinderNode at h; dsimp only at h
    obtain ⟨r1, hm1, h⟩ := step_eq h
    obtain ⟨r2, hm2, h⟩ := step_eq h
    have h1 := matchU8_sound bytes pos (binderNodeByte 2 m) r1 hm1
    have h2 := matchTag0_sound bytes r1 params.size.toUInt64 r2 hm2
    have h3 := matchArray_sound matchTag0 (putTagN 0 0) ((·.value) <$> getTagN 0) (fun _ => True) 1 bytes params
      (fun a _ p p' hm => let ht := matchTag0_sound bytes p a p' hm; ⟨by omega, ht.2.1, ReadsAt.map ht.2.2, True.intro⟩) h
    have hszLt : params.size < UInt64.size := by have := h3.1; have := h3.2.1.2.1; omega
    have hszEq : params.size.toUInt64.toNat = params.size := by
      change _ % UInt64.size = _; exact Nat.mod_eq_of_lt hszLt
    have hbp := binderNodeByte_props 2 (Or.inr (Or.inr (Or.inl rfl))) m
    refine ⟨by omega, ?_, ?_, hszLt⟩
    · unfold putBinderNode; exact MatchesAt.seq h1.2.1 (MatchesAt.seq h2.2.1 h3.2.1)
    · unfold getBinderNode; refine ReadsAt.bind h1.2.2 ?_
      simp only [hbp.1, Bool.false_eq_true, ↓reduceIte, hbp.2.1, AllMode.ofCode?_toCode, hbp.2.2]
      refine ReadsAt.bind h2.2.2 ?_
      have hcc : ReadsAt (Ixon.checkCount params.size.toUInt64 1) bytes r2 r2 () :=
        ReadsAt.checkCount _ 1 (by rw [hszEq]; have := h3.1; have := h3.2.1.2.1; omega)
      have hv := matchTag0Array_reads_getTagN0Values bytes params 0 r2 pos' h
      simp only [Nat.sub_zero, List.drop_zero] at hv
      refine ReadsAt.bind hcc ?_
      rw [hszEq]
      refine ReadsAt.bind hv ?_
      simp only [Array.toArray_toList]
      exact ReadsAt.pure (BinderNode.ifAllZero params m)

private theorem matchBinderBlock_sound (bytes : ByteArray) (hBytesLt : bytes.size < UInt64.size)
    (b : BinderBlock) (pos pos' : Nat) (h : matchBinderBlock bytes pos b = pos' + 1) :
    pos + 1 ≤ pos' ∧ MatchesAt (putBinderBlock b) bytes pos pos' ∧
    ReadsAt getBinderBlock bytes pos pos' b ∧ b.wireWF := by
  unfold matchBinderBlock at h
  obtain ⟨r1, hm1, h⟩ := step_eq h
  obtain ⟨r2, hm2, h⟩ := step_eq h
  obtain ⟨r3, hm3, h⟩ := step_eq h
  obtain ⟨r4, hm4, h⟩ := step_eq h
  have h1 := matchU8_sound bytes pos (if b.shared then 1 else 0) r1 hm1
  have h2 := matchTag0_sound bytes r1 b.index r2 hm2
  have h3 := matchTag0_sound bytes r2 b.variant r3 hm3
  have h4 := matchTag0_sound bytes r3 b.nodes.size.toUInt64 r4 hm4
  have h5 := matchArray_sound matchBinderNode putBinderNode getBinderNode BinderNode.wireWF 1
    bytes b.nodes (fun bn _ p p' hm => matchBinderNode_sound bytes hBytesLt bn p p' hm) h
  have hszLt : b.nodes.size < UInt64.size := by have := h5.1; have := h5.2.1.2.1; omega
  have hszEq : b.nodes.size.toUInt64.toNat = b.nodes.size := by
    change _ % UInt64.size = _; exact Nat.mod_eq_of_lt hszLt
  refine ⟨by omega, ?_, ?_, ⟨hszLt, h5.2.2.2.2⟩⟩
  · unfold putBinderBlock
    exact MatchesAt.seq h1.2.1 (MatchesAt.seq h2.2.1 (MatchesAt.seq h3.2.1 (MatchesAt.seq h4.2.1 h5.2.1)))
  · unfold getBinderBlock
    refine ReadsAt.bind (matchBool_reads bytes pos r1 b.shared h1.2.2)
      (ReadsAt.bind h2.2.2 (ReadsAt.bind h3.2.2 (ReadsAt.bind h4.2.2 ?_)))
    rw [hszEq]
    refine ReadsAt.bind h5.2.2.2.1 ?_
    cases b; exact ReadsAt.pure _

private theorem matchBinders_sound (bytes : ByteArray) (hBytesLt : bytes.size < UInt64.size)
    (blocks : Array BinderBlock) (pos pos' : Nat) (h : matchBinders bytes pos blocks = pos' + 1) :
    pos < pos' ∧ MatchesAt (putBinders blocks) bytes pos pos' ∧
    ReadsAt getBinders bytes pos pos' blocks ∧ bindersWireWF blocks := by
  unfold matchBinders at h
  obtain ⟨r1, hm1, h⟩ := step_eq h
  have h1 := matchTag0_sound bytes pos blocks.size.toUInt64 r1 hm1
  have h2 := matchArray_sound matchBinderBlock putBinderBlock getBinderBlock BinderBlock.wireWF 1
    bytes blocks (fun blk _ p p' hm => matchBinderBlock_sound bytes hBytesLt blk p p' hm) h
  have hszLt : blocks.size < UInt64.size := by have := h2.1; have := h2.2.1.2.1; omega
  have hszEq : blocks.size.toUInt64.toNat = blocks.size := by
    change _ % UInt64.size = _; exact Nat.mod_eq_of_lt hszLt
  refine ⟨by omega, ?_, ?_, ⟨hszLt, h2.2.2.2.2⟩⟩
  · unfold putBinders; exact MatchesAt.seq h1.2.1 h2.2.1
  · unfold getBinders
    refine ReadsAt.bind h1.2.2 ?_
    rw [hszEq]; exact h2.2.2.2.1

/-! ### `wireWF → WireCheck.validConstant = true` -/

private theorem checkUniv_of_wireWF (u : Univ) (h : u.wireWF) :
    ∃ s, WireCheck.checkUniv u = some s := by
  induction u with
  | zero => exact ⟨_, rfl⟩
  | var _ => exact ⟨_, rfl⟩
  | succ inner ih =>
    obtain ⟨hlt, hinner⟩ := h
    obtain ⟨s, hs⟩ := ih hinner
    have hcnt : s.count + 1 < UInt64.size := by
      rw [s.count_eq]; simpa [Univ.succCountNat, Nat.add_comm] using hlt
    simp [WireCheck.checkUniv, hs, hcnt]
  | max a b iha ihb =>
    obtain ⟨sa, hsa⟩ := iha h.1
    obtain ⟨sb, hsb⟩ := ihb h.2
    simp [WireCheck.checkUniv, hsa, hsb]
  | imax a b iha ihb =>
    obtain ⟨sa, hsa⟩ := iha h.1
    obtain ⟨sb, hsb⟩ := ihb h.2
    simp [WireCheck.checkUniv, hsa, hsb]

private theorem checkExpr_of_wireWF (e : Expr) (h : e.wireWF) :
    ∃ s, WireCheck.checkExpr e = some s := by
  induction e with
  | sort | var | str | nat | share => exact ⟨_, rfl⟩
  | ref _ idxs =>
    change idxs.size < UInt64.size at h
    simp [WireCheck.checkExpr, h]
  | recur _ idxs =>
    change idxs.size < UInt64.size at h
    simp [WireCheck.checkExpr, h]
  | prj _ _ val ih =>
    obtain ⟨s, hs⟩ := ih h
    simp [WireCheck.checkExpr, hs]
  | app fn arg ihf iha =>
    obtain ⟨sf, hsf⟩ := ihf h.1
    obtain ⟨sa, hsa⟩ := iha h.2.1
    have hlt : sf.apps + 1 < UInt64.size := by rw [sf.apps_eq]; exact h.2.2
    simp [WireCheck.checkExpr, hsf, hsa, hlt]
  | lam ty body iht ihb =>
    obtain ⟨st, hst⟩ := iht h.1
    obtain ⟨sb, hsb⟩ := ihb h.2.1
    have hlt : sb.lams + 1 < UInt64.size := by rw [sb.lams_eq]; exact h.2.2
    simp [WireCheck.checkExpr, hst, hsb, hlt]
  | all ty body iht ihb =>
    obtain ⟨st, hst⟩ := iht h.1
    obtain ⟨sb, hsb⟩ := ihb h.2.1
    have hlt : sb.alls + 1 < UInt64.size := by rw [sb.alls_eq]; exact h.2.2
    simp [WireCheck.checkExpr, hst, hsb, hlt]
  | letE _ _ ty val body iht ihv ihb =>
    obtain ⟨st, hst⟩ := iht h.1
    obtain ⟨sv, hsv⟩ := ihv h.2.1
    obtain ⟨sb, hsb⟩ := ihb h.2.2
    simp [WireCheck.checkExpr, hst, hsv, hsb]

private theorem validUniv_of_wireWF (u : Univ) (h : u.wireWF) : WireCheck.validUniv u = true := by
  obtain ⟨s, hs⟩ := checkUniv_of_wireWF u h; simp [WireCheck.validUniv, hs]

private theorem validExpr_of_wireWF (e : Expr) (h : e.wireWF) : WireCheck.validExpr e = true := by
  obtain ⟨s, hs⟩ := checkExpr_of_wireWF e h; simp [WireCheck.validExpr, hs]

private theorem validArray_of_forall {α : Type} (arr : Array α) (f : α → Bool)
    (hsz : arr.size < UInt64.size) (hall : ∀ a ∈ arr, f a = true) :
    WireCheck.validArray arr f = true := by
  unfold WireCheck.validArray
  simp only [Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true]
  exact ⟨hsz, fun i hi => hall arr[i] (Array.getElem_mem hi)⟩

private theorem validConstant_of_wireWF (c : Constant) (h : c.wireWF) :
    WireCheck.validConstant c = true := by
  obtain ⟨hinfo, hshSz, hsh, hrfSz, hrf, hunSz, hun, hbnSz, hbn⟩ := h
  unfold WireCheck.validConstant
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · cases ci : c.info with
    | defn d =>
      rw [ci] at hinfo; simp [WireCheck.validInfo, WireCheck.validDefinition,
        validExpr_of_wireWF d.typ hinfo.1, validExpr_of_wireWF d.value hinfo.2]
    | recr r =>
      rw [ci] at hinfo
      simp only [WireCheck.validInfo, WireCheck.validRecursor, Bool.and_eq_true]
      exact ⟨validExpr_of_wireWF r.typ hinfo.1,
        validArray_of_forall r.rules _ hinfo.2.1 (fun rl hrl => validExpr_of_wireWF rl.rhs (hinfo.2.2 rl hrl))⟩
    | axio a => rw [ci] at hinfo; exact validExpr_of_wireWF a.typ hinfo
    | quot q => rw [ci] at hinfo; exact validExpr_of_wireWF q.typ hinfo
    | cPrj p => rw [ci] at hinfo; simp only [ConstantInfo.wireWF] at hinfo; simp [WireCheck.validInfo, hinfo]
    | rPrj p => rw [ci] at hinfo; simp only [ConstantInfo.wireWF] at hinfo; simp [WireCheck.validInfo, hinfo]
    | iPrj p => rw [ci] at hinfo; simp only [ConstantInfo.wireWF] at hinfo; simp [WireCheck.validInfo, hinfo]
    | dPrj p => rw [ci] at hinfo; simp only [ConstantInfo.wireWF] at hinfo; simp [WireCheck.validInfo, hinfo]
    | muts ms =>
      rw [ci] at hinfo
      refine validArray_of_forall ms WireCheck.validMutConst hinfo.1 fun m hm => ?_
      have hmw := hinfo.2 m hm
      cases m with
      | defn d =>
        simp [WireCheck.validMutConst, WireCheck.validDefinition,
          validExpr_of_wireWF d.typ hmw.1, validExpr_of_wireWF d.value hmw.2]
      | indc ind =>
        simp only [WireCheck.validMutConst, WireCheck.validInductive, Bool.and_eq_true]
        exact ⟨validExpr_of_wireWF ind.typ hmw.1,
          validArray_of_forall ind.ctors _ hmw.2.1 (fun ct hct => validExpr_of_wireWF ct.typ (hmw.2.2 ct hct))⟩
      | recr r =>
        simp only [WireCheck.validMutConst, WireCheck.validRecursor, Bool.and_eq_true]
        exact ⟨validExpr_of_wireWF r.typ hmw.1,
          validArray_of_forall r.rules _ hmw.2.1 (fun rl hrl => validExpr_of_wireWF rl.rhs (hmw.2.2 rl hrl))⟩
  · exact validArray_of_forall c.sharing WireCheck.validExpr hshSz (fun e he => validExpr_of_wireWF e (hsh e he))
  · exact validArray_of_forall c.refs _ hrfSz (fun a ha => beq_iff_eq.mpr (hrf a ha))
  · exact validArray_of_forall c.univs WireCheck.validUniv hunSz (fun u hu => validUniv_of_wireWF u (hun u hu))
  · refine validArray_of_forall c.binders WireCheck.validBinderBlock hbnSz fun blk hblk => ?_
    obtain ⟨hnSz, hn⟩ := hbn blk hblk
    refine validArray_of_forall blk.nodes WireCheck.validBinderNode hnSz fun nd hnd => ?_
    have hnw := hn nd hnd
    cases nd with
    | ifAllZero ps _ => simp only [BinderNode.wireWF] at hnw; simp [WireCheck.validBinderNode, hnw]
    | never _ | zero _ | share _ | undecided _ => rfl

/-! ### Top-Level Constant Theorem -/

private theorem mem_le_sum_nat {a : Nat} {l : List Nat} (h : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | hm
    · simp
    · simp; have := ih hm; omega

private theorem matchConstant_sound (bytes : ByteArray) (maxUnivNodes : Nat)
    (hBytesLt : bytes.size < UInt64.size)
    (c : Constant) (hNodes : Bounded.univNodes c.univs ≤ maxUnivNodes)
    (pos pos' : Nat) (h : matchConstant bytes pos c = pos' + 1) :
    MatchesAt (putConstant c) bytes pos pos' ∧
    ReadsAt (Bounded.getConstant maxUnivNodes) bytes pos pos' c ∧
    c.wireWF := by
  unfold matchConstant at h
  obtain ⟨r1, hm1, h⟩ := step_eq h
  obtain ⟨r2, hm2, h⟩ := step_eq h
  obtain ⟨r3, hm3, h⟩ := step_eq h
  obtain ⟨r4, hm4, h⟩ := step_eq h
  obtain ⟨r5, hm5, h⟩ := step_eq h
  obtain ⟨r6, hm6, h⟩ := step_eq h
  obtain ⟨r7, hm7, h⟩ := step_eq h
  have h1 := matchConstantInfo_sound bytes hBytesLt c.info pos r1 hm1
  have h2 := matchTag0_sound bytes r1 c.sharing.size.toUInt64 r2 hm2
  have h3 := matchArray_sound matchExpr putExpr getExpr Expr.wireWF 1 bytes c.sharing
    (fun e _ p p' hm => matchExpr_sound bytes hBytesLt e p p' hm) hm3
  have h4 := matchTag0_sound bytes r3 c.refs.size.toUInt64 r4 hm4
  have h5 := matchArray_sound matchAddr Serialize.put (Serialize.get : GetM Address)
    (fun a => a.hash.size = 64) 1 bytes c.refs
    (fun a _ p p' hm => let ha := matchAddr_sound bytes p a p' hm; ⟨by omega, ha.2.2.1, ha.2.2.2, ha.2.1⟩) hm5
  have h6 := matchTag0_sound bytes r5 c.univs.size.toUInt64 r6 hm6
  have h7 := matchArray_sound matchUniv putUniv (Prod.fst <$> Bounded.getUniv maxUnivNodes)
    Univ.wireWF 1 bytes c.univs
    (fun u hu p p' hm =>
      let hsu := matchUniv_sound bytes u p p' hm
      have huLe : u.nodeCount ≤ maxUnivNodes := by
        have hm1 : u.nodeCount ∈ c.univs.toList.map Univ.nodeCount :=
          List.mem_map_of_mem (Array.mem_toList_iff.mpr hu)
        have hle1 := mem_le_sum_nat hm1
        unfold Bounded.univNodes at hNodes; omega
      have hr : ReadsAt (Prod.fst <$> Bounded.getUniv maxUnivNodes) bytes p p' u := by
        refine ReadsAt.map (f := Prod.fst) (v := (u, maxUnivNodes - u.nodeCount)) ?_
        unfold Bounded.getUniv
        refine ReadsAt.bind (ReadsAt.pure ({ idx := p, bytes } : GetState)) ?_
        have hleSz := hsu.2.1.2.1
        exact hsu.2.2.2 maxUnivNodes (bytes.size - p + 1) huLe (by omega)
      ⟨by omega, hsu.2.1, hr, hsu.2.2.1⟩) hm7
  have h8 := matchBinders_sound bytes hBytesLt c.binders r7 pos' h
  have hShLt : c.sharing.size < UInt64.size := by have := h3.1; have := h3.2.1.2.1; omega
  have hRfLt : c.refs.size < UInt64.size := by have := h5.1; have := h5.2.1.2.1; omega
  have hUnLt : c.univs.size < UInt64.size := by have := h7.1; have := h7.2.1.2.1; omega
  have hShEq : c.sharing.size.toUInt64.toNat = c.sharing.size := by
    change _ % UInt64.size = _; exact Nat.mod_eq_of_lt hShLt
  have hRfEq : c.refs.size.toUInt64.toNat = c.refs.size := by
    change _ % UInt64.size = _; exact Nat.mod_eq_of_lt hRfLt
  have hUnEq : c.univs.size.toUInt64.toNat = c.univs.size := by
    change _ % UInt64.size = _; exact Nat.mod_eq_of_lt hUnLt
  have hUnivRead : ReadsAt (Prod.fst <$> Bounded.getUnivArray c.univs.size maxUnivNodes)
      bytes r6 r7 c.univs := by
    unfold Bounded.getUnivArray
    have hbu := matchUnivArray_reads_bounded bytes c.univs 0 r6 r7 maxUnivNodes #[] hm7 (by simpa [Bounded.univNodes] using hNodes)
    simp only [Nat.sub_zero, Array.empty_append, Array.extract_eq_self_of_le (Nat.le_refl _)] at hbu
    exact ReadsAt.map (f := Prod.fst) hbu
  refine ⟨?_, ?_, ⟨h1.2.2.2, hShLt, h3.2.2.2.2, hRfLt, h5.2.2.2.2, hUnLt, h7.2.2.2.2, h8.2.2.2⟩⟩
  · unfold putConstant
    exact MatchesAt.seq h1.2.1 (MatchesAt.seq h2.2.1 (MatchesAt.seq h3.2.1
      (MatchesAt.seq h4.2.1 (MatchesAt.seq h5.2.1 (MatchesAt.seq h6.2.1
        (MatchesAt.seq h7.2.1 h8.2.1))))))
  · unfold Bounded.getConstant getConstantWithUnivs
    refine ReadsAt.bind h1.2.2.1 (ReadsAt.bind h2.2.2 ?_)
    rw [hShEq]
    refine ReadsAt.bind h3.2.2.2.1 (ReadsAt.bind h4.2.2 ?_)
    rw [hRfEq]
    refine ReadsAt.bind h5.2.2.2.1 (ReadsAt.bind h6.2.2 ?_)
    rw [hUnEq]
    refine ReadsAt.bind hUnivRead (ReadsAt.bind h8.2.2.1 ?_)
    cases c; exact ReadsAt.pure _

/-- Top-level certified theorem: if `serConstantMatches c bytes = true` and the
cheap size, universe-node, binder, and mode checks pass, then
`Ixon.Canonical.deConstant maxBytes maxUnivNodes bytes = .ok c`. -/
theorem canonical_deConstant_of_matches (maxBytes maxUnivNodes : Nat)
    (bytes : ByteArray) (c : Constant)
    (hb : bytes.size ≤ maxBytes) (hsz : bytes.size < UInt64.size)
    (hu : univNodesFast c.univs ≤ maxUnivNodes)
    (hbc : c.bindersCanonical = true) (hmc : c.modesCanonical = true)
    (hm : serConstantMatches c bytes = true) :
    Ixon.Canonical.deConstant maxBytes maxUnivNodes bytes = .ok c := by
  unfold serConstantMatches at hm
  have hEq : matchConstant bytes 0 c = bytes.size + 1 := beq_iff_eq.mp hm
  have hNodes : Bounded.univNodes c.univs ≤ maxUnivNodes := by rwa [← univNodesFast_eq]
  have ⟨hMatch, hRead, hWf⟩ := matchConstant_sound bytes maxUnivNodes hsz c hNodes 0 bytes.size hEq
  have hSer : Ixon.serConstant c = bytes := by
    unfold Ixon.serConstant
    rw [Writes.runPut hMatch.2.2, byteArray_extract_full]
  have hValid : WireCheck.validConstant c = true := validConstant_of_wireWF c hWf
  have hBounded : Bounded.deConstant maxBytes maxUnivNodes bytes = .ok c := by
    unfold Bounded.deConstant runGetExact EStateM.run
    simp only [hb, ↓reduceIte]
    unfold ReadsAt at hRead
    rw [hRead]; simp
  unfold Canonical.deConstant
  rw [hBounded]
  simp only [bind, Except.bind, hValid, hSer, hbc, hmc, ↓reduceIte, pure, Except.pure]

/-! ## Part 3: Untrusted Fast Unboxed Constant Decoder -/

/-! ## Part 3: Certified Single-Pass Unboxed Constant Decoder -/

private inductive DecRes (α : Type) where
  | err
  | ok (val : α) (pos : Nat)

private inductive DecUnivRes where
  | err
  | ok (val : Univ) (pos : Nat) (rem : Nat)

@[inline] private def readTag0 (bytes : ByteArray) (pos : Nat) : UInt64 × Nat :=
  let sz := bytes.size
  if h0 : pos < sz then
    let b := (bytes[pos]'h0).toNat
    if b < 128 then (b.toUInt64, pos + 1)
    else if b < 192 then
      if h1 : pos + 1 < sz then
        ((128 + ((b - 128) <<< 8) + (bytes[pos + 1]'h1).toNat).toUInt64, pos + 2)
      else (0, 0)
    else if b == 192 then
      if h2 : pos + 3 ≤ sz then
        ((16512 + (bytes[pos + 1]'(by omega)).toNat
          + ((bytes[pos + 2]'(by omega)).toNat <<< 8)).toUInt64, pos + 3)
      else (0, 0)
    else if b == 193 then
      if h3 : pos + 4 ≤ sz then
        ((82048 + (bytes[pos + 1]'(by omega)).toNat
          + ((bytes[pos + 2]'(by omega)).toNat <<< 8)
          + ((bytes[pos + 3]'(by omega)).toNat <<< 16)).toUInt64, pos + 4)
      else (0, 0)
    else if b == 194 then
      if h4 : pos + 5 ≤ sz then
        ((16859264 + (bytes[pos + 1]'(by omega)).toNat
          + ((bytes[pos + 2]'(by omega)).toNat <<< 8)
          + ((bytes[pos + 3]'(by omega)).toNat <<< 16)
          + ((bytes[pos + 4]'(by omega)).toNat <<< 24)).toUInt64, pos + 5)
      else (0, 0)
    else (0, 0)
  else (0, 0)

@[inline] private def readTag2 (bytes : ByteArray) (pos : Nat) : UInt8 × UInt64 × Nat :=
  let sz := bytes.size
  if h0 : pos < sz then
    let b := (bytes[pos]'h0).toNat
    let flag := (b >>> 6).toUInt8
    let p := b &&& 63
    if p < 32 then (flag, p.toUInt64, pos + 1)
    else if p < 48 then
      if h1 : pos + 1 < sz then
        (flag, (32 + ((p - 32) <<< 8) + (bytes[pos + 1]'h1).toNat).toUInt64, pos + 2)
      else (0, 0, 0)
    else if p == 48 then
      if h2 : pos + 3 ≤ sz then
        (flag, (4128 + (bytes[pos + 1]'(by omega)).toNat
          + ((bytes[pos + 2]'(by omega)).toNat <<< 8)).toUInt64, pos + 3)
      else (0, 0, 0)
    else if p == 49 then
      if h3 : pos + 4 ≤ sz then
        (flag, (69664 + (bytes[pos + 1]'(by omega)).toNat
          + ((bytes[pos + 2]'(by omega)).toNat <<< 8)
          + ((bytes[pos + 3]'(by omega)).toNat <<< 16)).toUInt64, pos + 4)
      else (0, 0, 0)
    else if p == 50 then
      if h4 : pos + 5 ≤ sz then
        (flag, (16846880 + (bytes[pos + 1]'(by omega)).toNat
          + ((bytes[pos + 2]'(by omega)).toNat <<< 8)
          + ((bytes[pos + 3]'(by omega)).toNat <<< 16)
          + ((bytes[pos + 4]'(by omega)).toNat <<< 24)).toUInt64, pos + 5)
      else (0, 0, 0)
    else (0, 0, 0)
  else (0, 0, 0)

@[inline] private def readTag4 (bytes : ByteArray) (pos : Nat) : UInt8 × UInt64 × Nat :=
  let sz := bytes.size
  if h0 : pos < sz then
    let b := (bytes[pos]'h0).toNat
    let flag := (b >>> 4).toUInt8
    let p := b &&& 15
    if p < 8 then (flag, p.toUInt64, pos + 1)
    else if p < 12 then
      if h1 : pos + 1 < sz then
        (flag, (8 + ((p - 8) <<< 8) + (bytes[pos + 1]'h1).toNat).toUInt64, pos + 2)
      else (0, 0, 0)
    else if p == 12 then
      if h2 : pos + 3 ≤ sz then
        (flag, (1032 + (bytes[pos + 1]'(by omega)).toNat
          + ((bytes[pos + 2]'(by omega)).toNat <<< 8)).toUInt64, pos + 3)
      else (0, 0, 0)
    else if p == 13 then
      if h3 : pos + 4 ≤ sz then
        (flag, (66568 + (bytes[pos + 1]'(by omega)).toNat
          + ((bytes[pos + 2]'(by omega)).toNat <<< 8)
          + ((bytes[pos + 3]'(by omega)).toNat <<< 16)).toUInt64, pos + 4)
      else (0, 0, 0)
    else if p == 14 then
      if h4 : pos + 5 ≤ sz then
        (flag, (16843784 + (bytes[pos + 1]'(by omega)).toNat
          + ((bytes[pos + 2]'(by omega)).toNat <<< 8)
          + ((bytes[pos + 3]'(by omega)).toNat <<< 16)
          + ((bytes[pos + 4]'(by omega)).toNat <<< 24)).toUInt64, pos + 5)
      else (0, 0, 0)
    else (0, 0, 0)
  else (0, 0, 0)

@[specialize] private def decodeArrayLoop {α : Type} (dec : ByteArray → Nat → DecRes α)
    (bytes : ByteArray) (pos : Nat) : Nat → Array α → DecRes (Array α)
  | 0, acc => .ok acc pos
  | k + 1, acc =>
    match dec bytes pos with
    | .err => .err
    | .ok a pos1 => decodeArrayLoop dec bytes pos1 k (acc.push a)

@[inline] private def decodeTag0Elem (bytes : ByteArray) (pos : Nat) : DecRes UInt64 :=
  let (v, c) := readTag0 bytes pos
  if c == 0 then .err else .ok v c

@[inline] private def decodeTag0Array (bytes : ByteArray) (pos count : Nat) : DecRes (Array UInt64) :=
  if count == 0 then .ok #[] pos
  else if bytes.size - pos < count then .err
  else decodeArrayLoop decodeTag0Elem bytes pos count (Array.emptyWithCapacity count)

@[inline] private def decodeAddrElem (bytes : ByteArray) (pos : Nat) : DecRes Address :=
  if pos + 64 ≤ bytes.size then
    .ok ⟨bytes.extract pos (pos + 64)⟩ (pos + 64)
  else .err

private def decodeUnivFast (bytes : ByteArray) (pos budget : Nat) : Nat → DecUnivRes
  | 0 => .err
  | fuel + 1 =>
    let (flag, val, cur) := readTag2 bytes pos
    if cur == 0 then .err
    else match flag with
    | 0 =>
      if val == 0 then
        if budget == 0 then .err else .ok .zero cur (budget - 1)
      else
        let n := val.toNat
        if n ≥ budget then .err
        else match decodeUnivFast bytes cur (budget - n) fuel with
        | .err => .err
        | .ok base cur' rem =>
          match base with
          | .succ _ => .err
          | _ => .ok (base.addSucc n) cur' rem
    | 1 =>
      if val != 0 || budget == 0 then .err
      else match decodeUnivFast bytes cur (budget - 1) fuel with
      | .err => .err
      | .ok a c1 b1 =>
        match decodeUnivFast bytes c1 b1 fuel with
        | .err => .err
        | .ok b c2 b2 => .ok (.max a b) c2 b2
    | 2 =>
      if val != 0 || budget == 0 then .err
      else match decodeUnivFast bytes cur (budget - 1) fuel with
      | .err => .err
      | .ok a c1 b1 =>
        match decodeUnivFast bytes c1 b1 fuel with
        | .err => .err
        | .ok b c2 b2 => .ok (.imax a b) c2 b2
    | 3 =>
      if budget == 0 then .err else .ok (.var val) cur (budget - 1)
    | _ => .err

mutual

private def decodeExprFast (bytes : ByteArray) (pos : Nat) : Nat → DecRes Expr
  | 0 => .err
  | fuel + 1 =>
    let (flag, val, cur) := readTag4 bytes pos
    if cur == 0 then .err
    else match flag with
    | 0x0 => .ok (.sort val) cur
    | 0x1 => .ok (.var val) cur
    | 0x2 =>
      let (refIdx, c1) := readTag0 bytes cur
      if c1 == 0 then .err
      else if val == 0 then .ok (.ref refIdx #[]) c1
      else match decodeTag0Array bytes c1 val.toNat with
      | .err => .err
      | .ok univs c2 => .ok (.ref refIdx univs) c2
    | 0x3 =>
      let (recIdx, c1) := readTag0 bytes cur
      if c1 == 0 then .err
      else if val == 0 then .ok (.recur recIdx #[]) c1
      else match decodeTag0Array bytes c1 val.toNat with
      | .err => .err
      | .ok univs c2 => .ok (.recur recIdx univs) c2
    | 0x4 =>
      let (typeRefIdx, c1) := readTag0 bytes cur
      if c1 == 0 then .err
      else match decodeExprFast bytes c1 fuel with
      | .err => .err
      | .ok e c2 => .ok (.prj typeRefIdx val e) c2
    | 0x5 => .ok (.str val) cur
    | 0x6 => .ok (.nat val) cur
    | 0x7 =>
      let n := val.toNat
      if n == 0 || bytes.size - cur < n + 1 then .err
      else match decodeExprFast bytes cur fuel with
      | .err => .err
      | .ok base c0 =>
        match base with
        | .app .. => .err
        | _ => decodeAppArgsLoop bytes c0 fuel n base
    | 0x8 =>
      let n := val.toNat
      if n == 0 || n > 4096 || bytes.size - cur < n + 1 then .err
      else match decodeExprFast bytes cur fuel with
      | .err => .err
      | .ok ty c1 =>
        match decodeLamSpine bytes c1 fuel (n - 1) with
        | .err => .err
        | .ok body c2 => .ok (.lam ty body) c2
    | 0x9 =>
      let n := val.toNat
      if n == 0 || n > 4096 || bytes.size - cur < n + 1 then .err
      else match decodeExprFast bytes cur fuel with
      | .err => .err
      | .ok ty c1 =>
        match decodeAllSpine bytes c1 fuel (n - 1) with
        | .err => .err
        | .ok body c2 => .ok (.all ty body) c2
    | 0xA =>
      match LetMode.ofHeader? val with
      | none => .err
      | some (nonDep, mode) =>
        match decodeExprFast bytes cur fuel with
        | .err => .err
        | .ok ty c1 =>
          match decodeExprFast bytes c1 fuel with
          | .err => .err
          | .ok v c2 =>
            match decodeExprFast bytes c2 fuel with
            | .err => .err
            | .ok b c3 => .ok (.letE nonDep mode ty v b) c3
    | 0xB => .ok (.share val) cur
    | _ => .err
termination_by fuel => (fuel, 0)

private def decodeAppArgsLoop (bytes : ByteArray) (pos fuel : Nat) : Nat → Expr → DecRes Expr
  | 0, acc => .ok acc pos
  | k + 1, acc =>
    match decodeExprFast bytes pos fuel with
    | .err => .err
    | .ok arg c1 => decodeAppArgsLoop bytes c1 fuel k (.app acc arg)
termination_by k => (fuel, k + 1)

private def decodeLamSpine (bytes : ByteArray) (pos fuel : Nat) : Nat → DecRes Expr
  | 0 =>
    match decodeExprFast bytes pos fuel with
    | .err => .err
    | .ok body cEnd =>
      match body with
      | .lam .. => .err
      | _ => .ok body cEnd
  | k + 1 =>
    match decodeExprFast bytes pos fuel with
    | .err => .err
    | .ok ty c1 =>
      match decodeLamSpine bytes c1 fuel k with
      | .err => .err
      | .ok body c2 => .ok (.lam ty body) c2
termination_by k => (fuel, k + 1)

private def decodeAllSpine (bytes : ByteArray) (pos fuel : Nat) : Nat → DecRes Expr
  | 0 =>
    match decodeExprFast bytes pos fuel with
    | .err => .err
    | .ok body cEnd =>
      match body with
      | .all .. => .err
      | _ => .ok body cEnd
  | k + 1 =>
    match decodeExprFast bytes pos fuel with
    | .err => .err
    | .ok ty c1 =>
      match decodeAllSpine bytes c1 fuel k with
      | .err => .err
      | .ok body c2 => .ok (.all ty body) c2
termination_by k => (fuel, k + 1)

end

@[inline] private def decodeExprElem (bytes : ByteArray) (pos : Nat) : DecRes Expr :=
  decodeExprFast bytes pos (bytes.size - pos + 1)

private def decodeDefinitionFast (bytes : ByteArray) (pos : Nat) : DecRes Definition :=
  if h0 : pos < bytes.size then
    let flags := bytes[pos]'h0
    if (flags >>> 2) &&& 3 > 2 || (flags &&& 3) > 2 then .err
    else
      let hi := flags >>> 4
      if hi &&& 8 == 8 then
        if h1 : pos + 1 < bytes.size then
          let ext := bytes[pos + 1]'h1
          match DefAsserts.ofCodes? hi ext with
          | none => .err
          | some asserts =>
            let (kind, safety) := unpackDefKindSafety (flags &&& 15)
            let (lvls, c2) := readTag0 bytes (pos + 2)
            if c2 == 0 then .err
            else match decodeExprElem bytes c2 with
            | .err => .err
            | .ok typ c3 =>
              match decodeExprElem bytes c3 with
              | .err => .err
              | .ok value c4 => .ok ⟨kind, safety, asserts, lvls, typ, value⟩ c4
        else .err
      else
        match DefAsserts.ofCodes? hi 0 with
        | none => .err
        | some asserts =>
          let (kind, safety) := unpackDefKindSafety (flags &&& 15)
          let (lvls, c2) := readTag0 bytes (pos + 1)
          if c2 == 0 then .err
          else match decodeExprElem bytes c2 with
          | .err => .err
          | .ok typ c3 =>
            match decodeExprElem bytes c3 with
            | .err => .err
            | .ok value c4 => .ok ⟨kind, safety, asserts, lvls, typ, value⟩ c4
  else .err

private def decodeRecRuleElem (bytes : ByteArray) (pos : Nat) : DecRes RecursorRule :=
  let (fields, cr1) := readTag0 bytes pos
  if cr1 == 0 then .err
  else match decodeExprElem bytes cr1 with
  | .err => .err
  | .ok rhs cr2 => .ok ⟨fields, rhs⟩ cr2

private def decodeRecursorFast (bytes : ByteArray) (pos : Nat) : DecRes Recursor :=
  if h0 : pos < bytes.size then
    let flags := bytes[pos]'h0
    if flags > 3 then .err
    else
      let k := (flags &&& 1) != 0
      let isUnsafe := (flags &&& 2) != 0
      let (lvls, c1) := readTag0 bytes (pos + 1)
      if c1 == 0 then .err
      else
        let (params, c2) := readTag0 bytes c1
        if c2 == 0 then .err
        else
          let (indices, c3) := readTag0 bytes c2
          if c3 == 0 then .err
          else
            let (motives, c4) := readTag0 bytes c3
            if c4 == 0 then .err
            else
              let (minors, c5) := readTag0 bytes c4
              if c5 == 0 then .err
              else match decodeExprElem bytes c5 with
              | .err => .err
              | .ok typ c6 =>
                let (numRules64, c7) := readTag0 bytes c6
                if c7 == 0 then .err
                else
                  let numRules := numRules64.toNat
                  if bytes.size - c7 < numRules * 2 then .err
                  else
                    let init := if numRules == 0 then #[] else Array.emptyWithCapacity numRules
                    match decodeArrayLoop decodeRecRuleElem bytes c7 numRules init with
                    | .err => .err
                    | .ok rules cur => .ok ⟨k, isUnsafe, lvls, params, indices, motives, minors, typ, rules⟩ cur
  else .err

private def decodeAxiomFast (bytes : ByteArray) (pos : Nat) : DecRes Axiom :=
  if h0 : pos < bytes.size then
    let b := bytes[pos]'h0
    if b > 1 then .err
    else
      let (lvls, c1) := readTag0 bytes (pos + 1)
      if c1 == 0 then .err
      else match decodeExprElem bytes c1 with
      | .err => .err
      | .ok typ c2 => .ok ⟨b == 1, lvls, typ⟩ c2
  else .err

private def decodeQuotientFast (bytes : ByteArray) (pos : Nat) : DecRes Quotient :=
  if h0 : pos < bytes.size then
    let b := bytes[pos]'h0
    let kOpt : Option Ix.QuotKind := match b with
      | 0 => some .type | 1 => some .ctor | 2 => some .lift | 3 => some .ind | _ => none
    match kOpt with
    | none => .err
    | some k =>
      let (lvls, c1) := readTag0 bytes (pos + 1)
      if c1 == 0 then .err
      else match decodeExprElem bytes c1 with
      | .err => .err
      | .ok typ c2 => .ok ⟨k, lvls, typ⟩ c2
  else .err

private def decodeFieldModeElem (bytes : ByteArray) (pos : Nat) : DecRes FieldMode :=
  if h0 : pos < bytes.size then
    match FieldMode.ofCode? (bytes[pos]'h0) with
    | some m => .ok m (pos + 1)
    | none => .err
  else .err

private def decodeConstructorFast (bytes : ByteArray) (pos : Nat) : DecRes Constructor :=
  if h0 : pos < bytes.size then
    let flags := bytes[pos]'h0
    if flags > 3 then .err
    else
      let isUnsafe := (flags &&& 1) == 1
      let (lvls, c1) := readTag0 bytes (pos + 1)
      if c1 == 0 then .err
      else
        let (cidx, c2) := readTag0 bytes c1
        if c2 == 0 then .err
        else
          let (params, c3) := readTag0 bytes c2
          if c3 == 0 then .err
          else
            let (fields, c4) := readTag0 bytes c3
            if c4 == 0 then .err
            else if (flags &&& 2) == 2 then
              let n := fields.toNat
              if bytes.size - c4 < n then .err
              else match decodeArrayLoop decodeFieldModeElem bytes c4 n (Array.emptyWithCapacity n) with
              | .err => .err
              | .ok ms c5 =>
                match FieldModes.listed? (n := fields.toNat) ms with
                | none => .err
                | some fm =>
                  match decodeExprElem bytes c5 with
                  | .err => .err
                  | .ok typ c6 => .ok ⟨isUnsafe, lvls, cidx, params, fields, fm, typ⟩ c6
            else
              match decodeExprElem bytes c4 with
              | .err => .err
              | .ok typ c6 => .ok ⟨isUnsafe, lvls, cidx, params, fields, .inherited, typ⟩ c6
  else .err

private def decodeInductiveFast (bytes : ByteArray) (pos : Nat) : DecRes Inductive :=
  if h0 : pos < bytes.size then
    let b := bytes[pos]'h0
    if b > 1 then .err
    else
      let (lvls, c1) := readTag0 bytes (pos + 1)
      if c1 == 0 then .err
      else
        let (params, c2) := readTag0 bytes c1
        if c2 == 0 then .err
        else
          let (indices, c3) := readTag0 bytes c2
          if c3 == 0 then .err
          else match decodeExprElem bytes c3 with
          | .err => .err
          | .ok typ c4 =>
            let (numCtors64, c5) := readTag0 bytes c4
            if c5 == 0 then .err
            else
              let numCtors := numCtors64.toNat
              if bytes.size - c5 < numCtors * 6 then .err
              else
                let init := if numCtors == 0 then #[] else Array.emptyWithCapacity numCtors
                match decodeArrayLoop decodeConstructorFast bytes c5 numCtors init with
                | .err => .err
                | .ok ctors cur => .ok ⟨b == 1, lvls, params, indices, typ, ctors⟩ cur
  else .err

private def decodeMutConstElem (bytes : ByteArray) (pos : Nat) : DecRes MutConst :=
  if h0 : pos < bytes.size then
    match bytes[pos]'h0 with
    | 0 => match decodeDefinitionFast bytes (pos + 1) with | .err => .err | .ok d c => .ok (.defn d) c
    | 1 => match decodeInductiveFast bytes (pos + 1) with | .err => .err | .ok i c => .ok (.indc i) c
    | 2 => match decodeRecursorFast bytes (pos + 1) with | .err => .err | .ok r c => .ok (.recr r) c
    | _ => .err
  else .err

private def decodeConstantInfoFast (bytes : ByteArray) (pos : Nat) : DecRes ConstantInfo :=
  let (flag, val, cur) := readTag4 bytes pos
  if cur == 0 then .err
  else if flag == Constant.FLAG_MUTS then
    let n := val.toNat
    if bytes.size - cur < n then .err
    else
      let init := if n == 0 then #[] else Array.emptyWithCapacity n
      match decodeArrayLoop decodeMutConstElem bytes cur n init with
      | .err => .err
      | .ok ms c => .ok (.muts ms) c
  else if flag == Constant.FLAG then
    match val with
    | 0 => match decodeDefinitionFast bytes cur with | .err => .err | .ok d c => .ok (.defn d) c
    | 1 => match decodeRecursorFast bytes cur with | .err => .err | .ok r c => .ok (.recr r) c
    | 2 => match decodeAxiomFast bytes cur with | .err => .err | .ok a c => .ok (.axio a) c
    | 3 => match decodeQuotientFast bytes cur with | .err => .err | .ok q c => .ok (.quot q) c
    | 4 =>
      let (idx, c1) := readTag0 bytes cur
      if c1 == 0 then .err
      else
        let (cidx, c2) := readTag0 bytes c1
        if c2 == 0 then .err
        else match decodeAddrElem bytes c2 with
        | .err => .err
        | .ok addr c3 => .ok (.cPrj ⟨idx, cidx, addr⟩) c3
    | 5 =>
      let (idx, c1) := readTag0 bytes cur
      if c1 == 0 then .err
      else match decodeAddrElem bytes c1 with
      | .err => .err
      | .ok addr c2 => .ok (.rPrj ⟨idx, addr⟩) c2
    | 6 =>
      let (idx, c1) := readTag0 bytes cur
      if c1 == 0 then .err
      else match decodeAddrElem bytes c1 with
      | .err => .err
      | .ok addr c2 => .ok (.iPrj ⟨idx, addr⟩) c2
    | 7 =>
      let (idx, c1) := readTag0 bytes cur
      if c1 == 0 then .err
      else match decodeAddrElem bytes c1 with
      | .err => .err
      | .ok addr c2 => .ok (.dPrj ⟨idx, addr⟩) c2
    | _ => .err
  else .err

private def decodeBinderNodeElem (bytes : ByteArray) (pos : Nat) : DecRes BinderNode :=
  if h0 : pos < bytes.size then
    let nb := bytes[pos]'h0
    let nc := pos + 1
    if nb == 3 then
      let (v, nc') := readTag0 bytes nc
      if nc' == 0 then .err else .ok (.share v) nc'
    else match AllMode.ofCode? (nb >>> 3) with
    | none => .err
    | some mode =>
      match nb &&& 7 with
      | 0 => .ok (.never mode) nc
      | 1 => .ok (.zero mode) nc
      | 2 =>
        let (pCnt, nc1) := readTag0 bytes nc
        if nc1 == 0 then .err
        else match decodeTag0Array bytes nc1 pCnt.toNat with
        | .err => .err
        | .ok ps nc2 => .ok (.ifAllZero ps mode) nc2
      | 4 => .ok (.undecided mode) nc
      | _ => .err
  else .err

private def decodeBinderBlockElem (bytes : ByteArray) (pos : Nat) : DecRes BinderBlock :=
  if h0 : pos < bytes.size then
    let shB := bytes[pos]'h0
    if shB > 1 then .err
    else
      let (idx, c1) := readTag0 bytes (pos + 1)
      if c1 == 0 then .err
      else
        let (variant, c2) := readTag0 bytes c1
        if c2 == 0 then .err
        else
          let (nNodes64, c3) := readTag0 bytes c2
          if c3 == 0 then .err
          else
            let nNodes := nNodes64.toNat
            if bytes.size - c3 < nNodes then .err
            else
              let init := if nNodes == 0 then #[] else Array.emptyWithCapacity nNodes
              match decodeArrayLoop decodeBinderNodeElem bytes c3 nNodes init with
              | .err => .err
              | .ok nodes nc => .ok ⟨shB == 1, idx, variant, nodes⟩ nc
  else .err

private def decodeBindersFast (bytes : ByteArray) (pos : Nat) : DecRes (Array BinderBlock) :=
  let (nBlocks64, c0) := readTag0 bytes pos
  if c0 == 0 then .err
  else if nBlocks64 == 0 then .ok #[] c0
  else
    let nBlocks := nBlocks64.toNat
    if bytes.size - c0 < nBlocks * 4 then .err
    else decodeArrayLoop decodeBinderBlockElem bytes c0 nBlocks (Array.emptyWithCapacity nBlocks)

private def decodeUnivsLoop (bytes : ByteArray) (pos budget : Nat) :
    Nat → Array Univ → DecRes (Array Univ)
  | 0, acc => .ok acc pos
  | k + 1, acc =>
    match decodeUnivFast bytes pos budget (bytes.size - pos + 1) with
    | .err => .err
    | .ok u cur' rem' => decodeUnivsLoop bytes cur' rem' k (acc.push u)

private def decodeConstantFast (maxUnivNodes : Nat) (bytes : ByteArray) : Option Constant :=
  match decodeConstantInfoFast bytes 0 with
  | .err => none
  | .ok info c1 =>
    let (nSharing64, c2) := readTag0 bytes c1
    if c2 == 0 then none
    else
      let nSharing := nSharing64.toNat
      if bytes.size - c2 < nSharing then none
      else
        let shInit := if nSharing == 0 then #[] else Array.emptyWithCapacity nSharing
        match decodeArrayLoop decodeExprElem bytes c2 nSharing shInit with
        | .err => none
        | .ok sharing c2' =>
          let (nRefs64, c3) := readTag0 bytes c2'
          if c3 == 0 then none
          else
            let nRefs := nRefs64.toNat
            if nRefs > (bytes.size - c3) / 64 then none
            else
              let rfInit := if nRefs == 0 then #[] else Array.emptyWithCapacity nRefs
              match decodeArrayLoop decodeAddrElem bytes c3 nRefs rfInit with
              | .err => none
              | .ok refs c3' =>
                let (nUnivs64, c4) := readTag0 bytes c3'
                if c4 == 0 then none
                else
                  let nUnivs := nUnivs64.toNat
                  if bytes.size - c4 < nUnivs then none
                  else
                    let unInit := if nUnivs == 0 then #[] else Array.emptyWithCapacity nUnivs
                    match decodeUnivsLoop bytes c4 maxUnivNodes nUnivs unInit with
                    | .err => none
                    | .ok univs c4' =>
                      match decodeBindersFast bytes c4' with
                      | .err => none
                      | .ok binders cEnd =>
                        if cEnd != bytes.size then none
                        else some ⟨info, sharing, refs, univs, binders⟩

/-! ## Part 3B: Single-Pass Soundness (`decodeConstantFast → serConstantMatches ∧ univNodesFast`) -/

private theorem matchU8_of_eq (bytes : ByteArray) (pos : Nat) (h : pos < bytes.size) (b : UInt8)
    (heq : bytes[pos]'h = b) : matchU8 bytes pos b = pos + 2 := by
  unfold matchU8
  simp only [h, ↓reduceDIte, heq, beq_self_eq_true, ↓reduceIte]

private theorem u64_toUInt8_ofNat (n : Nat) : n.toUInt64.toUInt8 = (n % 256).toUInt8 := by
  apply UInt8.toNat_inj.mp
  change (n % 2 ^ 64) % 256 = (n % 256) % 256
  omega

private theorem u64_shiftRight_8_ofNat (n : Nat) (hn : n < 2 ^ 64) :
    n.toUInt64 >>> 8 = (n / 256).toUInt64 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_shiftRight]
  have h8 : (8 : UInt64).toNat % 64 = 8 := by decide
  rw [h8, Nat.shiftRight_eq_div_pow]
  change (n % 2 ^ 64) / 2 ^ 8 = (n / 256) % 2 ^ 64
  rw [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)]

private theorem seqM_succ_aux {r1 : Nat} {k : Nat → Nat} : seqM (r1 + 1) k = k r1 := by
  unfold seqM; simp

private theorem tagNEnd2_2 : tagNEnd2 2 = 4128 := by decide
private theorem tagNEnd3_0 : tagNEnd3 0 = 82048 := by decide
private theorem tagNEnd4_0 : tagNEnd4 0 = 16859264 := by decide
private theorem tagNEnd5_0 : tagNEnd5 0 = 4311826560 := by decide
private theorem tagNEnd3_2 : tagNEnd3 2 = 69664 := by decide
private theorem tagNEnd4_2 : tagNEnd4 2 = 16846880 := by decide
private theorem tagNEnd5_2 : tagNEnd5 2 = 4311814176 := by decide
private theorem tagNEnd3_4 : tagNEnd3 4 = 66568 := by decide
private theorem tagNEnd4_4 : tagNEnd4 4 = 16843784 := by decide
private theorem tagNEnd5_4 : tagNEnd5 4 = 4311811080 := by decide

private theorem matchU64TrimmedLEAux_2 (bytes : ByteArray) (pos : Nat) (h : pos + 2 ≤ bytes.size) :
    matchU64TrimmedLEAux bytes pos
      ((bytes[pos]'(by omega)).toNat + ((bytes[pos + 1]'(by omega)).toNat <<< 8)).toUInt64 2 =
      pos + 3 := by
  have hb0 := (bytes[pos]'(by omega)).toNat_lt
  have hb1 := (bytes[pos + 1]'(by omega)).toNat_lt
  have hsh : ∀ x : Nat, x <<< 8 = x * 256 := fun x => by rw [Nat.shiftLeft_eq]
  rw [hsh]
  have hlt : (bytes[pos]'(by omega)).toNat + (bytes[pos + 1]'(by omega)).toNat * 256 < 2 ^ 64 := by omega
  unfold matchU64TrimmedLEAux
  have hu0 : matchU8 bytes pos ((bytes[pos]'(by omega)).toNat + (bytes[pos + 1]'(by omega)).toNat * 256).toUInt64.toUInt8 = pos + 2 := by
    rw [u64_toUInt8_ofNat, show ((bytes[pos]'(by omega)).toNat + (bytes[pos + 1]'(by omega)).toNat * 256) % 256 = (bytes[pos]'(by omega)).toNat by omega]
    exact matchU8_of_eq bytes pos (by omega) _ (UInt8.ofNat_toNat).symm
  rw [hu0, seqM_succ_aux]
  rw [u64_shiftRight_8_ofNat _ hlt,
    show ((bytes[pos]'(by omega)).toNat + (bytes[pos + 1]'(by omega)).toNat * 256) / 256 = (bytes[pos + 1]'(by omega)).toNat by omega]
  unfold matchU64TrimmedLEAux
  have hu1 : matchU8 bytes (pos + 1) (bytes[pos + 1]'(by omega)).toNat.toUInt64.toUInt8 = pos + 3 := by
    rw [u64_toUInt8_ofNat, show (bytes[pos + 1]'(by omega)).toNat % 256 = (bytes[pos + 1]'(by omega)).toNat by omega]
    exact matchU8_of_eq bytes (pos + 1) (by omega) _ (UInt8.ofNat_toNat).symm
  rw [hu1, seqM_succ_aux]
  unfold matchU64TrimmedLEAux
  simp only [h, ↓reduceIte]

private theorem matchU64TrimmedLEAux_3 (bytes : ByteArray) (pos : Nat) (h : pos + 3 ≤ bytes.size) :
    matchU64TrimmedLEAux bytes pos
      ((bytes[pos]'(by omega)).toNat + ((bytes[pos + 1]'(by omega)).toNat <<< 8) +
        ((bytes[pos + 2]'(by omega)).toNat <<< 16)).toUInt64 3 = pos + 4 := by
  have hb0 := (bytes[pos]'(by omega)).toNat_lt
  have hb1 := (bytes[pos + 1]'(by omega)).toNat_lt
  have hb2 := (bytes[pos + 2]'(by omega)).toNat_lt
  have hsh8 : ∀ x : Nat, x <<< 8 = x * 256 := fun x => by rw [Nat.shiftLeft_eq]
  have hsh16 : ∀ x : Nat, x <<< 16 = x * 65536 := fun x => by rw [Nat.shiftLeft_eq]
  rw [hsh8, hsh16]
  have hlt : (bytes[pos]'(by omega)).toNat + (bytes[pos + 1]'(by omega)).toNat * 256 +
      (bytes[pos + 2]'(by omega)).toNat * 65536 < 2 ^ 64 := by omega
  unfold matchU64TrimmedLEAux
  have hu0 : matchU8 bytes pos ((bytes[pos]'(by omega)).toNat + (bytes[pos + 1]'(by omega)).toNat * 256 +
      (bytes[pos + 2]'(by omega)).toNat * 65536).toUInt64.toUInt8 = pos + 2 := by
    rw [u64_toUInt8_ofNat, show ((bytes[pos]'(by omega)).toNat + (bytes[pos + 1]'(by omega)).toNat * 256 +
        (bytes[pos + 2]'(by omega)).toNat * 65536) % 256 = (bytes[pos]'(by omega)).toNat by omega]
    exact matchU8_of_eq bytes pos (by omega) _ (UInt8.ofNat_toNat).symm
  rw [hu0, seqM_succ_aux]
  rw [u64_shiftRight_8_ofNat _ hlt]
  have hdiv : ((bytes[pos]'(by omega)).toNat + (bytes[pos + 1]'(by omega)).toNat * 256 +
      (bytes[pos + 2]'(by omega)).toNat * 65536) / 256 =
      (bytes[pos + 1]'(by omega)).toNat + ((bytes[pos + 1 + 1]'(by omega)).toNat <<< 8) := by
    simp only [hsh8, show pos + 1 + 1 = pos + 2 by omega]; omega
  rw [hdiv]
  have hrec := matchU64TrimmedLEAux_2 bytes (pos + 1) (by omega)
  rw [hrec]

private theorem matchU64TrimmedLEAux_4 (bytes : ByteArray) (pos : Nat) (h : pos + 4 ≤ bytes.size) :
    matchU64TrimmedLEAux bytes pos
      ((bytes[pos]'(by omega)).toNat + ((bytes[pos + 1]'(by omega)).toNat <<< 8) +
        ((bytes[pos + 2]'(by omega)).toNat <<< 16) +
        ((bytes[pos + 3]'(by omega)).toNat <<< 24)).toUInt64 4 = pos + 5 := by
  have hb0 := (bytes[pos]'(by omega)).toNat_lt
  have hb1 := (bytes[pos + 1]'(by omega)).toNat_lt
  have hb2 := (bytes[pos + 2]'(by omega)).toNat_lt
  have hb3 := (bytes[pos + 3]'(by omega)).toNat_lt
  have hsh8 : ∀ x : Nat, x <<< 8 = x * 256 := fun x => by rw [Nat.shiftLeft_eq]
  have hsh16 : ∀ x : Nat, x <<< 16 = x * 65536 := fun x => by rw [Nat.shiftLeft_eq]
  have hsh24 : ∀ x : Nat, x <<< 24 = x * 16777216 := fun x => by rw [Nat.shiftLeft_eq]
  rw [hsh8, hsh16, hsh24]
  have hlt : (bytes[pos]'(by omega)).toNat + (bytes[pos + 1]'(by omega)).toNat * 256 +
      (bytes[pos + 2]'(by omega)).toNat * 65536 + (bytes[pos + 3]'(by omega)).toNat * 16777216 < 2 ^ 64 := by omega
  unfold matchU64TrimmedLEAux
  have hu0 : matchU8 bytes pos ((bytes[pos]'(by omega)).toNat + (bytes[pos + 1]'(by omega)).toNat * 256 +
      (bytes[pos + 2]'(by omega)).toNat * 65536 + (bytes[pos + 3]'(by omega)).toNat * 16777216).toUInt64.toUInt8 = pos + 2 := by
    rw [u64_toUInt8_ofNat, show ((bytes[pos]'(by omega)).toNat + (bytes[pos + 1]'(by omega)).toNat * 256 +
        (bytes[pos + 2]'(by omega)).toNat * 65536 + (bytes[pos + 3]'(by omega)).toNat * 16777216) % 256 = (bytes[pos]'(by omega)).toNat by omega]
    exact matchU8_of_eq bytes pos (by omega) _ (UInt8.ofNat_toNat).symm
  rw [hu0, seqM_succ_aux]
  rw [u64_shiftRight_8_ofNat _ hlt]
  have hdiv : ((bytes[pos]'(by omega)).toNat + (bytes[pos + 1]'(by omega)).toNat * 256 +
      (bytes[pos + 2]'(by omega)).toNat * 65536 + (bytes[pos + 3]'(by omega)).toNat * 16777216) / 256 =
      (bytes[pos + 1]'(by omega)).toNat + ((bytes[pos + 1 + 1]'(by omega)).toNat <<< 8) +
        ((bytes[pos + 1 + 2]'(by omega)).toNat <<< 16) := by
    simp only [hsh8, hsh16, show pos + 1 + 1 = pos + 2 by omega, show pos + 1 + 2 = pos + 3 by omega]; omega
  rw [hdiv]
  have hrec := matchU64TrimmedLEAux_3 bytes (pos + 1) (by omega)
  rw [hrec]

private theorem nat_toUInt64_toNat_of_lt (n : Nat) (h : n < 2 ^ 64) : n.toUInt64.toNat = n := by
  change n % 2 ^ 64 = n; exact Nat.mod_eq_of_lt h

private theorem readTag0_matches (bytes : ByteArray) (pos : Nat) (v : UInt64) (pos' : Nat)
    (h : readTag0 bytes pos = (v, pos')) (hne : pos' ≠ 0) :
    pos < pos' ∧ pos' ≤ bytes.size ∧ matchTag0 bytes pos v = pos' + 1 := by
  have hsh8 : ∀ x : Nat, x <<< 8 = x * 256 := fun x => by rw [Nat.shiftLeft_eq]
  have hsh16 : ∀ x : Nat, x <<< 16 = x * 65536 := fun x => by rw [Nat.shiftLeft_eq]
  have hsh24 : ∀ x : Nat, x <<< 24 = x * 16777216 := fun x => by rw [Nat.shiftLeft_eq]
  unfold readTag0 at h; dsimp only at h
  split at h; rotate_left; · cases h; exact absurd rfl hne
  next h0 =>
    have hb := (bytes[pos]'h0).toNat_lt
    split at h
    · next h1 =>
      cases h
      have hv : (bytes[pos]'h0).toNat.toUInt64.toNat = (bytes[pos]'h0).toNat :=
        nat_toUInt64_toNat_of_lt _ (by omega)
      refine ⟨by omega, by omega, ?_⟩
      unfold matchTag0; rw [hv]
      simp only [h1, h0, ↓reduceIte, ↓reduceDIte, Nat.toUInt8, UInt8.ofNat_toNat, beq_self_eq_true]
    · next h1 =>
      split at h
      · next h2 =>
        split at h; rotate_left; · cases h; exact absurd rfl hne
        next hlt1 =>
          cases h
          have hlo := (bytes[pos + 1]'hlt1).toNat_lt
          have hv : (128 + (((bytes[pos]'h0).toNat - 128) <<< 8) + (bytes[pos + 1]'hlt1).toNat).toUInt64.toNat =
              128 + ((bytes[pos]'h0).toNat - 128) * 256 + (bytes[pos + 1]'hlt1).toNat := by
            rw [hsh8]; exact nat_toUInt64_toNat_of_lt _ (by omega)
          refine ⟨by omega, by omega, ?_⟩
          unfold matchTag0; rw [hv]
          have hge1 : ¬ 128 + ((bytes[pos]'h0).toNat - 128) * 256 + (bytes[pos + 1]'hlt1).toNat < 128 := by omega
          have hlt2 : 128 + ((bytes[pos]'h0).toNat - 128) * 256 + (bytes[pos + 1]'hlt1).toNat < 16512 := by omega
          simp only [hge1, hlt2, hlt1, ↓reduceIte, ↓reduceDIte, nat_shiftRight_8, nat_and_255]
          have hd0 : 128 + (128 + ((bytes[pos]'h0).toNat - 128) * 256 + (bytes[pos + 1]'hlt1).toNat - 128) / 256 =
              (bytes[pos]'h0).toNat := by omega
          have hd1 : (128 + ((bytes[pos]'h0).toNat - 128) * 256 + (bytes[pos + 1]'hlt1).toNat - 128) % 256 =
              (bytes[pos + 1]'hlt1).toNat := by omega
          rw [hd0, hd1]; simp only [Nat.toUInt8, UInt8.ofNat_toNat, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      · next h2 =>
        split at h
        · next h192 =>
          split at h; rotate_left; · cases h; exact absurd rfl hne
          next hlt2 =>
            cases h
            have heq0 : (bytes[pos]'h0).toNat = 192 := beq_iff_eq.mp h192
            have hb1 := (bytes[pos + 1]'(by omega)).toNat_lt
            have hb2 := (bytes[pos + 2]'(by omega)).toNat_lt
            have hv : (16512 + (bytes[pos + 1]'(by omega)).toNat + ((bytes[pos + 2]'(by omega)).toNat <<< 8)).toUInt64.toNat =
                16512 + (bytes[pos + 1]'(by omega)).toNat + (bytes[pos + 2]'(by omega)).toNat * 256 := by
              rw [hsh8]; exact nat_toUInt64_toNat_of_lt _ (by omega)
            refine ⟨by omega, by omega, ?_⟩
            unfold matchTag0; rw [hv]
            have hn1 : ¬ 16512 + (bytes[pos + 1]'(by omega)).toNat + (bytes[pos + 2]'(by omega)).toNat * 256 < 128 := by omega
            have hn2 : ¬ 16512 + (bytes[pos + 1]'(by omega)).toNat + (bytes[pos + 2]'(by omega)).toNat * 256 < 16512 := by omega
            have hlt3 : 16512 + (bytes[pos + 1]'(by omega)).toNat + (bytes[pos + 2]'(by omega)).toNat * 256 < 82048 := by omega
            simp only [hn1, hn2, ↓reduceIte]
            unfold matchTagNSlow; dsimp only; rw [hv, tagNEnd1_0, tagNEnd2_0, tagNEnd3_0]
            simp only [hn1, hn2, hlt3, ↓reduceIte]
            have hu0 : matchU8 bytes pos (tagNHeader 0 0 (2 ^ (8 - 0 - 1) + 2 ^ (8 - 0 - 2))) = pos + 2 :=
              matchU8_of_eq bytes pos h0 _ (UInt8.toNat_inj.mp (by rw [heq0]; decide))
            rw [hu0, seqM_succ_aux]
            have hsub : 16512 + (bytes[pos + 1]'(by omega)).toNat + (bytes[pos + 2]'(by omega)).toNat * 256 - 16512 =
                (bytes[pos + 1]'(by omega)).toNat + ((bytes[pos + 1 + 1]'(by omega)).toNat <<< 8) := by
              simp only [hsh8, show pos + 1 + 1 = pos + 2 by omega]; omega
            rw [hsub]; have hrec := matchU64TrimmedLEAux_2 bytes (pos + 1) (by omega); rw [hrec]
        · next h192 =>
          split at h
          · next h193 =>
            split at h; rotate_left; · cases h; exact absurd rfl hne
            next hlt3 =>
              have hvEq := (Prod.mk.inj h).1.symm; have hpEq := (Prod.mk.inj h).2.symm; subst hvEq; subst hpEq
              have heq0 : (bytes[pos]'h0).toNat = 193 := beq_iff_eq.mp h193
              have hb1 := (bytes[pos + 1]'(by omega)).toNat_lt
              have hb2 := (bytes[pos + 2]'(by omega)).toNat_lt
              have hb3 := (bytes[pos + 3]'(by omega)).toNat_lt
              have hv : (82048 + (bytes[pos + 1]'(by omega)).toNat + ((bytes[pos + 2]'(by omega)).toNat <<< 8) +
                  ((bytes[pos + 3]'(by omega)).toNat <<< 16)).toUInt64.toNat =
                  82048 + (bytes[pos + 1]'(by omega)).toNat + (bytes[pos + 2]'(by omega)).toNat * 256 +
                  (bytes[pos + 3]'(by omega)).toNat * 65536 := by
                rw [hsh8, hsh16]; exact nat_toUInt64_toNat_of_lt _ (by omega)
              refine ⟨by omega, by omega, ?_⟩
              unfold matchTag0; rw [hv]
              have hn1 : ¬ 82048 + (bytes[pos + 1]'(by omega)).toNat + (bytes[pos + 2]'(by omega)).toNat * 256 + (bytes[pos + 3]'(by omega)).toNat * 65536 < 128 := by omega
              have hn2 : ¬ 82048 + (bytes[pos + 1]'(by omega)).toNat + (bytes[pos + 2]'(by omega)).toNat * 256 + (bytes[pos + 3]'(by omega)).toNat * 65536 < 16512 := by omega
              have hn3 : ¬ 82048 + (bytes[pos + 1]'(by omega)).toNat + (bytes[pos + 2]'(by omega)).toNat * 256 + (bytes[pos + 3]'(by omega)).toNat * 65536 < 82048 := by omega
              have hlt4 : 82048 + (bytes[pos + 1]'(by omega)).toNat + (bytes[pos + 2]'(by omega)).toNat * 256 + (bytes[pos + 3]'(by omega)).toNat * 65536 < 16859264 := by omega
              simp only [hn1, hn2, ↓reduceIte]
              unfold matchTagNSlow; dsimp only; rw [hv, tagNEnd1_0, tagNEnd2_0, tagNEnd3_0, tagNEnd4_0]
              simp only [hn1, hn2, hn3, hlt4, ↓reduceIte]
              have hu0 : matchU8 bytes pos (tagNHeader 0 0 (2 ^ (8 - 0 - 1) + 2 ^ (8 - 0 - 2) + 1)) = pos + 2 :=
                matchU8_of_eq bytes pos h0 _ (UInt8.toNat_inj.mp (by rw [heq0]; decide))
              rw [hu0, seqM_succ_aux]
              have hsub : 82048 + (bytes[pos + 1]'(by omega)).toNat + (bytes[pos + 2]'(by omega)).toNat * 256 + (bytes[pos + 3]'(by omega)).toNat * 65536 - 82048 =
                  (bytes[pos + 1]'(by omega)).toNat + ((bytes[pos + 1 + 1]'(by omega)).toNat <<< 8) + ((bytes[pos + 1 + 2]'(by omega)).toNat <<< 16) := by
                simp only [hsh8, hsh16, show pos + 1 + 1 = pos + 2 by omega, show pos + 1 + 2 = pos + 3 by omega]; omega
              rw [hsub]; have hrec := matchU64TrimmedLEAux_3 bytes (pos + 1) (by omega); rw [hrec]
          · next h193 =>
            split at h; rotate_left; · cases h; exact absurd rfl hne
            next h194 =>
              split at h; rotate_left; · cases h; exact absurd rfl hne
              next hlt4 =>
                have hvEq := (Prod.mk.inj h).1.symm; have hpEq := (Prod.mk.inj h).2.symm; subst hvEq; subst hpEq
                have heq0 : (bytes[pos]'h0).toNat = 194 := beq_iff_eq.mp h194
                have hb1 := (bytes[pos + 1]'(by omega)).toNat_lt
                have hb2 := (bytes[pos + 2]'(by omega)).toNat_lt
                have hb3 := (bytes[pos + 3]'(by omega)).toNat_lt
                have hb4 := (bytes[pos + 4]'(by omega)).toNat_lt
                have hv : (16859264 + (bytes[pos + 1]'(by omega)).toNat + ((bytes[pos + 2]'(by omega)).toNat <<< 8) +
                    ((bytes[pos + 3]'(by omega)).toNat <<< 16) + ((bytes[pos + 4]'(by omega)).toNat <<< 24)).toUInt64.toNat =
                    16859264 + (bytes[pos + 1]'(by omega)).toNat + (bytes[pos + 2]'(by omega)).toNat * 256 +
                    (bytes[pos + 3]'(by omega)).toNat * 65536 + (bytes[pos + 4]'(by omega)).toNat * 16777216 := by
                  rw [hsh8, hsh16, hsh24]; exact nat_toUInt64_toNat_of_lt _ (by omega)
                refine ⟨by omega, by omega, ?_⟩
                unfold matchTag0; rw [hv]
                have hn1 : ¬ 16859264 + (bytes[pos + 1]'(by omega)).toNat + (bytes[pos + 2]'(by omega)).toNat * 256 + (bytes[pos + 3]'(by omega)).toNat * 65536 + (bytes[pos + 4]'(by omega)).toNat * 16777216 < 128 := by omega
                have hn2 : ¬ 16859264 + (bytes[pos + 1]'(by omega)).toNat + (bytes[pos + 2]'(by omega)).toNat * 256 + (bytes[pos + 3]'(by omega)).toNat * 65536 + (bytes[pos + 4]'(by omega)).toNat * 16777216 < 16512 := by omega
                have hn3 : ¬ 16859264 + (bytes[pos + 1]'(by omega)).toNat + (bytes[pos + 2]'(by omega)).toNat * 256 + (bytes[pos + 3]'(by omega)).toNat * 65536 + (bytes[pos + 4]'(by omega)).toNat * 16777216 < 82048 := by omega
                have hn4 : ¬ 16859264 + (bytes[pos + 1]'(by omega)).toNat + (bytes[pos + 2]'(by omega)).toNat * 256 + (bytes[pos + 3]'(by omega)).toNat * 65536 + (bytes[pos + 4]'(by omega)).toNat * 16777216 < 16859264 := by omega
                have hlt5 : 16859264 + (bytes[pos + 1]'(by omega)).toNat + (bytes[pos + 2]'(by omega)).toNat * 256 + (bytes[pos + 3]'(by omega)).toNat * 65536 + (bytes[pos + 4]'(by omega)).toNat * 16777216 < 4311826560 := by omega
                simp only [hn1, hn2, ↓reduceIte]
                unfold matchTagNSlow; dsimp only; rw [hv, tagNEnd1_0, tagNEnd2_0, tagNEnd3_0, tagNEnd4_0, tagNEnd5_0]
                simp only [hn1, hn2, hn3, hn4, hlt5, ↓reduceIte]
                have hu0 : matchU8 bytes pos (tagNHeader 0 0 (2 ^ (8 - 0 - 1) + 2 ^ (8 - 0 - 2) + 2)) = pos + 2 :=
                  matchU8_of_eq bytes pos h0 _ (UInt8.toNat_inj.mp (by rw [heq0]; decide))
                rw [hu0, seqM_succ_aux]
                have hsub : 16859264 + (bytes[pos + 1]'(by omega)).toNat + (bytes[pos + 2]'(by omega)).toNat * 256 + (bytes[pos + 3]'(by omega)).toNat * 65536 + (bytes[pos + 4]'(by omega)).toNat * 16777216 - 16859264 =
                    (bytes[pos + 1]'(by omega)).toNat + ((bytes[pos + 1 + 1]'(by omega)).toNat <<< 8) + ((bytes[pos + 1 + 2]'(by omega)).toNat <<< 16) + ((bytes[pos + 1 + 3]'(by omega)).toNat <<< 24) := by
                  simp only [hsh8, hsh16, hsh24, show pos + 1 + 1 = pos + 2 by omega, show pos + 1 + 2 = pos + 3 by omega, show pos + 1 + 3 = pos + 4 by omega]; omega
                rw [hsub]; have hrec := matchU64TrimmedLEAux_4 bytes (pos + 1) (by omega); rw [hrec]

private theorem u8_split_6 (b : UInt8) :
    (b.toNat >>> 6).toUInt8.toNat * 64 + (b.toNat &&& 63) = b.toNat ∧
    (b.toNat &&& 63) = b.toNat % 64 ∧ (b.toNat >>> 6) = b.toNat / 64 := by
  have hb := b.toNat_lt
  have hsh : b.toNat >>> 6 = b.toNat / 64 := by rw [Nat.shiftRight_eq_div_pow]
  have hand : b.toNat &&& 63 = b.toNat % 64 := by simpa using Nat.and_two_pow_sub_one_eq_mod b.toNat 6
  have htn : (b.toNat >>> 6).toUInt8.toNat = b.toNat / 64 := by
    rw [hsh]; change (b.toNat / 64) % 256 = _; exact Nat.mod_eq_of_lt (by omega)
  exact ⟨by rw [htn, hand]; omega, hand, hsh⟩

private theorem u8_split_4 (b : UInt8) :
    (b.toNat >>> 4).toUInt8.toNat * 16 + (b.toNat &&& 15) = b.toNat ∧
    (b.toNat &&& 15) = b.toNat % 16 ∧ (b.toNat >>> 4) = b.toNat / 16 := by
  have hb := b.toNat_lt
  have hsh : b.toNat >>> 4 = b.toNat / 16 := by rw [Nat.shiftRight_eq_div_pow]
  have hand : b.toNat &&& 15 = b.toNat % 16 := by simpa using Nat.and_two_pow_sub_one_eq_mod b.toNat 4
  have htn : (b.toNat >>> 4).toUInt8.toNat = b.toNat / 16 := by
    rw [hsh]; change (b.toNat / 16) % 256 = _; exact Nat.mod_eq_of_lt (by omega)
  exact ⟨by rw [htn, hand]; omega, hand, hsh⟩

private theorem readTag2_matches (bytes : ByteArray) (pos : Nat) (fl : UInt8) (v : UInt64) (pos' : Nat)
    (h : readTag2 bytes pos = (fl, v, pos')) (hne : pos' ≠ 0) :
    pos < pos' ∧ pos' ≤ bytes.size ∧ matchTag2 bytes pos fl v = pos' + 1 := by
  have hsh8 : ∀ x : Nat, x <<< 8 = x * 256 := fun x => by rw [Nat.shiftLeft_eq]
  have hsh16 : ∀ x : Nat, x <<< 16 = x * 65536 := fun x => by rw [Nat.shiftLeft_eq]
  have hsh24 : ∀ x : Nat, x <<< 24 = x * 16777216 := fun x => by rw [Nat.shiftLeft_eq]
  unfold readTag2 at h; dsimp only at h
  split at h; rotate_left; · cases h; exact absurd rfl hne
  next h0 =>
    have hb := (bytes[pos]'h0).toNat_lt
    have ⟨hrec, hpEq, _⟩ := u8_split_6 (bytes[pos]'h0)
    let p := (bytes[pos]'h0).toNat &&& 63
    let flag := ((bytes[pos]'h0).toNat >>> 6).toUInt8
    have hrec' : flag.toNat * 64 + p = (bytes[pos]'h0).toNat := hrec
    have hpLt : p < 64 := by change ((bytes[pos]'h0).toNat &&& 63) < 64; omega
    have hhdr : ∀ k, k = p → tagNHeader 2 flag k = bytes[pos]'h0 := fun k hk => by
      subst hk; apply UInt8.toNat_inj.mp
      unfold tagNHeader
      change (flag.toNat * 64 + p) % 256 = (bytes[pos]'h0).toNat
      rw [hrec', Nat.mod_eq_of_lt hb]
    split at h
    · next h1 =>
      cases h
      have hv : p.toUInt64.toNat = p := nat_toUInt64_toNat_of_lt _ (by omega)
      refine ⟨by omega, by omega, ?_⟩
      unfold matchTag2; dsimp only; rw [hv]
      have h1' : p < 32 := h1
      simp only [h1', h0, ↓reduceIte, ↓reduceDIte]
      rw [hrec']; simp only [Nat.toUInt8, UInt8.ofNat_toNat, beq_self_eq_true, ↓reduceIte]
    · next h1 =>
      have h1' : ¬ p < 32 := h1
      split at h
      · next h2 =>
        have h2' : p < 48 := h2
        split at h; rotate_left; · cases h; exact absurd rfl hne
        next hlt1 =>
          cases h
          have hlo := (bytes[pos + 1]'hlt1).toNat_lt
          have hv : (32 + ((p - 32) <<< 8) + (bytes[pos + 1]'hlt1).toNat).toUInt64.toNat =
              32 + (p - 32) * 256 + (bytes[pos + 1]'hlt1).toNat := by
            rw [hsh8]; exact nat_toUInt64_toNat_of_lt _ (by omega)
          refine ⟨by omega, by omega, ?_⟩
          unfold matchTag2; dsimp only; rw [hv]
          have hn1 : ¬ 32 + (p - 32) * 256 + (bytes[pos + 1]'hlt1).toNat < 32 := by omega
          have hlt2 : 32 + (p - 32) * 256 + (bytes[pos + 1]'hlt1).toNat < 4128 := by omega
          simp only [hn1, ↓reduceIte]
          unfold matchTagNSlow; dsimp only; rw [hv, tagNEnd1_2, tagNEnd2_2]
          simp only [hn1, hlt2, ↓reduceIte]
          have hu0 : matchU8 bytes pos (tagNHeader 2 flag (2 ^ (8 - 2 - 1) + (32 + (p - 32) * 256 + (bytes[pos + 1]'hlt1).toNat - 32) / 256)) = pos + 2 :=
            matchU8_of_eq bytes pos h0 _ (hhdr _ (by omega)).symm
          rw [hu0, seqM_succ_aux]
          have hm : (32 + (p - 32) * 256 + (bytes[pos + 1]'hlt1).toNat - 32) % 256 = (bytes[pos + 1]'hlt1).toNat := by omega
          rw [hm]; exact matchU8_of_eq bytes (pos + 1) hlt1 _ (UInt8.ofNat_toNat).symm
      · next h2 =>
        split at h
        · next h48 =>
          split at h; rotate_left; · cases h; exact absurd rfl hne
          next hlt2 =>
            cases h
            have hp48 : p = 48 := beq_iff_eq.mp h48
            have hb1 := (bytes[pos + 1]'(by omega)).toNat_lt
            have hb2 := (bytes[pos + 2]'(by omega)).toNat_lt
            have hv : (4128 + (bytes[pos + 1]'(by omega)).toNat + ((bytes[pos + 2]'(by omega)).toNat <<< 8)).toUInt64.toNat =
                4128 + (bytes[pos + 1]'(by omega)).toNat + (bytes[pos + 2]'(by omega)).toNat * 256 := by
              rw [hsh8]; exact nat_toUInt64_toNat_of_lt _ (by omega)
            refine ⟨by omega, by omega, ?_⟩
            unfold matchTag2; dsimp only; rw [hv]
            have hn1 : ¬ 4128 + (bytes[pos + 1]'(by omega)).toNat + (bytes[pos + 2]'(by omega)).toNat * 256 < 32 := by omega
            have hn2 : ¬ 4128 + (bytes[pos + 1]'(by omega)).toNat + (bytes[pos + 2]'(by omega)).toNat * 256 < 4128 := by omega
            have hlt3 : 4128 + (bytes[pos + 1]'(by omega)).toNat + (bytes[pos + 2]'(by omega)).toNat * 256 < 69664 := by omega
            simp only [hn1, ↓reduceIte]
            unfold matchTagNSlow; dsimp only; rw [hv, tagNEnd1_2, tagNEnd2_2, tagNEnd3_2]
            simp only [hn1, hn2, hlt3, ↓reduceIte]
            have hu0 : matchU8 bytes pos (tagNHeader 2 flag (2 ^ (8 - 2 - 1) + 2 ^ (8 - 2 - 2))) = pos + 2 :=
              matchU8_of_eq bytes pos h0 _ (hhdr _ (by omega)).symm
            rw [hu0, seqM_succ_aux]
            have hsub : 4128 + (bytes[pos + 1]'(by omega)).toNat + (bytes[pos + 2]'(by omega)).toNat * 256 - 4128 =
                (bytes[pos + 1]'(by omega)).toNat + ((bytes[pos + 1 + 1]'(by omega)).toNat <<< 8) := by
              simp only [hsh8, show pos + 1 + 1 = pos + 2 by omega]; omega
            rw [hsub]; have hrec := matchU64TrimmedLEAux_2 bytes (pos + 1) (by omega); rw [hrec]
        · next h48 =>
          split at h
          · next h49 =>
            split at h; rotate_left; · cases h; exact absurd rfl hne
            next hlt3 =>
              have hflEq := (Prod.mk.inj h).1.symm; have hrest := (Prod.mk.inj h).2; have hvEq := (Prod.mk.inj hrest).1.symm; have hpEq' := (Prod.mk.inj hrest).2.symm; subst hflEq; subst hvEq; subst hpEq'
              have hp49 : p = 49 := beq_iff_eq.mp h49
              have hb1 := (bytes[pos + 1]'(by omega)).toNat_lt
              have hb2 := (bytes[pos + 2]'(by omega)).toNat_lt
              have hb3 := (bytes[pos + 3]'(by omega)).toNat_lt
              have hv : (69664 + (bytes[pos + 1]'(by omega)).toNat + ((bytes[pos + 2]'(by omega)).toNat <<< 8) +
                  ((bytes[pos + 3]'(by omega)).toNat <<< 16)).toUInt64.toNat =
                  69664 + (bytes[pos + 1]'(by omega)).toNat + (bytes[pos + 2]'(by omega)).toNat * 256 +
                  (bytes[pos + 3]'(by omega)).toNat * 65536 := by
                rw [hsh8, hsh16]; exact nat_toUInt64_toNat_of_lt _ (by omega)
              refine ⟨by omega, by omega, ?_⟩
              unfold matchTag2; dsimp only; rw [hv]
              have hn1 : ¬ 69664 + (bytes[pos + 1]'(by omega)).toNat + (bytes[pos + 2]'(by omega)).toNat * 256 + (bytes[pos + 3]'(by omega)).toNat * 65536 < 32 := by omega
              have hn2 : ¬ 69664 + (bytes[pos + 1]'(by omega)).toNat + (bytes[pos + 2]'(by omega)).toNat * 256 + (bytes[pos + 3]'(by omega)).toNat * 65536 < 4128 := by omega
              have hn3 : ¬ 69664 + (bytes[pos + 1]'(by omega)).toNat + (bytes[pos + 2]'(by omega)).toNat * 256 + (bytes[pos + 3]'(by omega)).toNat * 65536 < 69664 := by omega
              have hlt4 : 69664 + (bytes[pos + 1]'(by omega)).toNat + (bytes[pos + 2]'(by omega)).toNat * 256 + (bytes[pos + 3]'(by omega)).toNat * 65536 < 16846880 := by omega
              simp only [hn1, ↓reduceIte]
              unfold matchTagNSlow; dsimp only; rw [hv, tagNEnd1_2, tagNEnd2_2, tagNEnd3_2, tagNEnd4_2]
              simp only [hn1, hn2, hn3, hlt4, ↓reduceIte]
              have hu0 : matchU8 bytes pos (tagNHeader 2 flag (2 ^ (8 - 2 - 1) + 2 ^ (8 - 2 - 2) + 1)) = pos + 2 :=
                matchU8_of_eq bytes pos h0 _ (hhdr _ (by omega)).symm
              rw [hu0, seqM_succ_aux]
              have hsub : 69664 + (bytes[pos + 1]'(by omega)).toNat + (bytes[pos + 2]'(by omega)).toNat * 256 + (bytes[pos + 3]'(by omega)).toNat * 65536 - 69664 =
                  (bytes[pos + 1]'(by omega)).toNat + ((bytes[pos + 1 + 1]'(by omega)).toNat <<< 8) + ((bytes[pos + 1 + 2]'(by omega)).toNat <<< 16) := by
                simp only [hsh8, hsh16, show pos + 1 + 1 = pos + 2 by omega, show pos + 1 + 2 = pos + 3 by omega]; omega
              rw [hsub]; have hrec := matchU64TrimmedLEAux_3 bytes (pos + 1) (by omega); rw [hrec]
          · next h49 =>
            split at h; rotate_left; · cases h; exact absurd rfl hne
            next h50 =>
              split at h; rotate_left; · cases h; exact absurd rfl hne
              next hlt4 =>
                have hflEq := (Prod.mk.inj h).1.symm; have hrest := (Prod.mk.inj h).2; have hvEq := (Prod.mk.inj hrest).1.symm; have hpEq' := (Prod.mk.inj hrest).2.symm; subst hflEq; subst hvEq; subst hpEq'
                have hp50 : p = 50 := beq_iff_eq.mp h50
                have hb1 := (bytes[pos + 1]'(by omega)).toNat_lt
                have hb2 := (bytes[pos + 2]'(by omega)).toNat_lt
                have hb3 := (bytes[pos + 3]'(by omega)).toNat_lt
                have hb4 := (bytes[pos + 4]'(by omega)).toNat_lt
                have hv : (16846880 + (bytes[pos + 1]'(by omega)).toNat + ((bytes[pos + 2]'(by omega)).toNat <<< 8) +
                    ((bytes[pos + 3]'(by omega)).toNat <<< 16) + ((bytes[pos + 4]'(by omega)).toNat <<< 24)).toUInt64.toNat =
                    16846880 + (bytes[pos + 1]'(by omega)).toNat + (bytes[pos + 2]'(by omega)).toNat * 256 +
                    (bytes[pos + 3]'(by omega)).toNat * 65536 + (bytes[pos + 4]'(by omega)).toNat * 16777216 := by
                  rw [hsh8, hsh16, hsh24]; exact nat_toUInt64_toNat_of_lt _ (by omega)
                refine ⟨by omega, by omega, ?_⟩
                unfold matchTag2; dsimp only; rw [hv]
                have hn1 : ¬ 16846880 + (bytes[pos + 1]'(by omega)).toNat + (bytes[pos + 2]'(by omega)).toNat * 256 + (bytes[pos + 3]'(by omega)).toNat * 65536 + (bytes[pos + 4]'(by omega)).toNat * 16777216 < 32 := by omega
                have hn2 : ¬ 16846880 + (bytes[pos + 1]'(by omega)).toNat + (bytes[pos + 2]'(by omega)).toNat * 256 + (bytes[pos + 3]'(by omega)).toNat * 65536 + (bytes[pos + 4]'(by omega)).toNat * 16777216 < 4128 := by omega
                have hn3 : ¬ 16846880 + (bytes[pos + 1]'(by omega)).toNat + (bytes[pos + 2]'(by omega)).toNat * 256 + (bytes[pos + 3]'(by omega)).toNat * 65536 + (bytes[pos + 4]'(by omega)).toNat * 16777216 < 69664 := by omega
                have hn4 : ¬ 16846880 + (bytes[pos + 1]'(by omega)).toNat + (bytes[pos + 2]'(by omega)).toNat * 256 + (bytes[pos + 3]'(by omega)).toNat * 65536 + (bytes[pos + 4]'(by omega)).toNat * 16777216 < 16846880 := by omega
                have hlt5 : 16846880 + (bytes[pos + 1]'(by omega)).toNat + (bytes[pos + 2]'(by omega)).toNat * 256 + (bytes[pos + 3]'(by omega)).toNat * 65536 + (bytes[pos + 4]'(by omega)).toNat * 16777216 < 4311814176 := by omega
                simp only [hn1, ↓reduceIte]
                unfold matchTagNSlow; dsimp only; rw [hv, tagNEnd1_2, tagNEnd2_2, tagNEnd3_2, tagNEnd4_2, tagNEnd5_2]
                simp only [hn1, hn2, hn3, hn4, hlt5, ↓reduceIte]
                have hu0 : matchU8 bytes pos (tagNHeader 2 flag (2 ^ (8 - 2 - 1) + 2 ^ (8 - 2 - 2) + 2)) = pos + 2 :=
                  matchU8_of_eq bytes pos h0 _ (hhdr _ (by omega)).symm
                rw [hu0, seqM_succ_aux]
                have hsub : 16846880 + (bytes[pos + 1]'(by omega)).toNat + (bytes[pos + 2]'(by omega)).toNat * 256 + (bytes[pos + 3]'(by omega)).toNat * 65536 + (bytes[pos + 4]'(by omega)).toNat * 16777216 - 16846880 =
                    (bytes[pos + 1]'(by omega)).toNat + ((bytes[pos + 1 + 1]'(by omega)).toNat <<< 8) + ((bytes[pos + 1 + 2]'(by omega)).toNat <<< 16) + ((bytes[pos + 1 + 3]'(by omega)).toNat <<< 24) := by
                  simp only [hsh8, hsh16, hsh24, show pos + 1 + 1 = pos + 2 by omega, show pos + 1 + 2 = pos + 3 by omega, show pos + 1 + 3 = pos + 4 by omega]; omega
                rw [hsub]; have hrec := matchU64TrimmedLEAux_4 bytes (pos + 1) (by omega); rw [hrec]

private theorem readTag4_matches (bytes : ByteArray) (pos : Nat) (fl : UInt8) (v : UInt64) (pos' : Nat)
    (h : readTag4 bytes pos = (fl, v, pos')) (hne : pos' ≠ 0) :
    pos < pos' ∧ pos' ≤ bytes.size ∧ matchTag4 bytes pos fl v = pos' + 1 := by
  have hsh8 : ∀ x : Nat, x <<< 8 = x * 256 := fun x => by rw [Nat.shiftLeft_eq]
  have hsh16 : ∀ x : Nat, x <<< 16 = x * 65536 := fun x => by rw [Nat.shiftLeft_eq]
  have hsh24 : ∀ x : Nat, x <<< 24 = x * 16777216 := fun x => by rw [Nat.shiftLeft_eq]
  unfold readTag4 at h; dsimp only at h
  split at h; rotate_left; · cases h; exact absurd rfl hne
  next h0 =>
    have hb := (bytes[pos]'h0).toNat_lt
    have ⟨hrec, hpEq, _⟩ := u8_split_4 (bytes[pos]'h0)
    let p := (bytes[pos]'h0).toNat &&& 15
    let flag := ((bytes[pos]'h0).toNat >>> 4).toUInt8
    have hrec' : flag.toNat * 16 + p = (bytes[pos]'h0).toNat := hrec
    have hpLt : p < 16 := by change ((bytes[pos]'h0).toNat &&& 15) < 16; omega
    have hhdr : ∀ k, k = p → tagNHeader 4 flag k = bytes[pos]'h0 := fun k hk => by
      subst hk; apply UInt8.toNat_inj.mp
      unfold tagNHeader
      change (flag.toNat * 16 + p) % 256 = (bytes[pos]'h0).toNat
      rw [hrec', Nat.mod_eq_of_lt hb]
    split at h
    · next h1 =>
      cases h
      have hv : p.toUInt64.toNat = p := nat_toUInt64_toNat_of_lt _ (by omega)
      refine ⟨by omega, by omega, ?_⟩
      unfold matchTag4; dsimp only; rw [hv]
      have h1' : p < 8 := h1
      simp only [h1', h0, ↓reduceIte, ↓reduceDIte]
      rw [hrec']; simp only [Nat.toUInt8, UInt8.ofNat_toNat, beq_self_eq_true, ↓reduceIte]
    · next h1 =>
      have h1' : ¬ p < 8 := h1
      split at h
      · next h2 =>
        have h2' : p < 12 := h2
        split at h; rotate_left; · cases h; exact absurd rfl hne
        next hlt1 =>
          cases h
          have hlo := (bytes[pos + 1]'hlt1).toNat_lt
          have hv : (8 + ((p - 8) <<< 8) + (bytes[pos + 1]'hlt1).toNat).toUInt64.toNat =
              8 + (p - 8) * 256 + (bytes[pos + 1]'hlt1).toNat := by
            rw [hsh8]; exact nat_toUInt64_toNat_of_lt _ (by omega)
          refine ⟨by omega, by omega, ?_⟩
          unfold matchTag4; dsimp only; rw [hv]
          have hn1 : ¬ 8 + (p - 8) * 256 + (bytes[pos + 1]'hlt1).toNat < 8 := by omega
          have hlt2 : 8 + (p - 8) * 256 + (bytes[pos + 1]'hlt1).toNat < 1032 := by omega
          simp only [hn1, hlt2, hlt1, ↓reduceIte, ↓reduceDIte, nat_shiftRight_8, nat_and_255]
          have hd0 : flag.toNat * 16 + 8 + (8 + (p - 8) * 256 + (bytes[pos + 1]'hlt1).toNat - 8) / 256 =
              (bytes[pos]'h0).toNat := by omega
          have hd1 : (8 + (p - 8) * 256 + (bytes[pos + 1]'hlt1).toNat - 8) % 256 =
              (bytes[pos + 1]'hlt1).toNat := by omega
          rw [hd0, hd1]; simp only [Nat.toUInt8, UInt8.ofNat_toNat, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      · next h2 =>
        split at h
        · next h12 =>
          split at h; rotate_left; · cases h; exact absurd rfl hne
          next hlt2 =>
            cases h
            have hp12 : p = 12 := beq_iff_eq.mp h12
            have hb1 := (bytes[pos + 1]'(by omega)).toNat_lt
            have hb2 := (bytes[pos + 2]'(by omega)).toNat_lt
            have hv : (1032 + (bytes[pos + 1]'(by omega)).toNat + ((bytes[pos + 2]'(by omega)).toNat <<< 8)).toUInt64.toNat =
                1032 + (bytes[pos + 1]'(by omega)).toNat + (bytes[pos + 2]'(by omega)).toNat * 256 := by
              rw [hsh8]; exact nat_toUInt64_toNat_of_lt _ (by omega)
            refine ⟨by omega, by omega, ?_⟩
            unfold matchTag4; dsimp only; rw [hv]
            have hn1 : ¬ 1032 + (bytes[pos + 1]'(by omega)).toNat + (bytes[pos + 2]'(by omega)).toNat * 256 < 8 := by omega
            have hn2 : ¬ 1032 + (bytes[pos + 1]'(by omega)).toNat + (bytes[pos + 2]'(by omega)).toNat * 256 < 1032 := by omega
            have hlt3 : 1032 + (bytes[pos + 1]'(by omega)).toNat + (bytes[pos + 2]'(by omega)).toNat * 256 < 66568 := by omega
            simp only [hn1, hn2, ↓reduceIte]
            unfold matchTagNSlow; dsimp only; rw [hv, tagNEnd1_4, tagNEnd2_4, tagNEnd3_4]
            simp only [hn1, hn2, hlt3, ↓reduceIte]
            have hu0 : matchU8 bytes pos (tagNHeader 4 flag (2 ^ (8 - 4 - 1) + 2 ^ (8 - 4 - 2))) = pos + 2 :=
              matchU8_of_eq bytes pos h0 _ (hhdr _ (by omega)).symm
            rw [hu0, seqM_succ_aux]
            have hsub : 1032 + (bytes[pos + 1]'(by omega)).toNat + (bytes[pos + 2]'(by omega)).toNat * 256 - 1032 =
                (bytes[pos + 1]'(by omega)).toNat + ((bytes[pos + 1 + 1]'(by omega)).toNat <<< 8) := by
              simp only [hsh8, show pos + 1 + 1 = pos + 2 by omega]; omega
            rw [hsub]; have hrec := matchU64TrimmedLEAux_2 bytes (pos + 1) (by omega); rw [hrec]
        · next h12 =>
          split at h
          · next h13 =>
            split at h; rotate_left; · cases h; exact absurd rfl hne
            next hlt3 =>
              have hflEq := (Prod.mk.inj h).1.symm; have hrest := (Prod.mk.inj h).2; have hvEq := (Prod.mk.inj hrest).1.symm; have hpEq' := (Prod.mk.inj hrest).2.symm; subst hflEq; subst hvEq; subst hpEq'
              have hp13 : p = 13 := beq_iff_eq.mp h13
              have hb1 := (bytes[pos + 1]'(by omega)).toNat_lt
              have hb2 := (bytes[pos + 2]'(by omega)).toNat_lt
              have hb3 := (bytes[pos + 3]'(by omega)).toNat_lt
              have hv : (66568 + (bytes[pos + 1]'(by omega)).toNat + ((bytes[pos + 2]'(by omega)).toNat <<< 8) +
                  ((bytes[pos + 3]'(by omega)).toNat <<< 16)).toUInt64.toNat =
                  66568 + (bytes[pos + 1]'(by omega)).toNat + (bytes[pos + 2]'(by omega)).toNat * 256 +
                  (bytes[pos + 3]'(by omega)).toNat * 65536 := by
                rw [hsh8, hsh16]; exact nat_toUInt64_toNat_of_lt _ (by omega)
              refine ⟨by omega, by omega, ?_⟩
              unfold matchTag4; dsimp only; rw [hv]
              have hn1 : ¬ 66568 + (bytes[pos + 1]'(by omega)).toNat + (bytes[pos + 2]'(by omega)).toNat * 256 + (bytes[pos + 3]'(by omega)).toNat * 65536 < 8 := by omega
              have hn2 : ¬ 66568 + (bytes[pos + 1]'(by omega)).toNat + (bytes[pos + 2]'(by omega)).toNat * 256 + (bytes[pos + 3]'(by omega)).toNat * 65536 < 1032 := by omega
              have hn3 : ¬ 66568 + (bytes[pos + 1]'(by omega)).toNat + (bytes[pos + 2]'(by omega)).toNat * 256 + (bytes[pos + 3]'(by omega)).toNat * 65536 < 66568 := by omega
              have hlt4 : 66568 + (bytes[pos + 1]'(by omega)).toNat + (bytes[pos + 2]'(by omega)).toNat * 256 + (bytes[pos + 3]'(by omega)).toNat * 65536 < 16843784 := by omega
              simp only [hn1, hn2, ↓reduceIte]
              unfold matchTagNSlow; dsimp only; rw [hv, tagNEnd1_4, tagNEnd2_4, tagNEnd3_4, tagNEnd4_4]
              simp only [hn1, hn2, hn3, hlt4, ↓reduceIte]
              have hu0 : matchU8 bytes pos (tagNHeader 4 flag (2 ^ (8 - 4 - 1) + 2 ^ (8 - 4 - 2) + 1)) = pos + 2 :=
                matchU8_of_eq bytes pos h0 _ (hhdr _ (by omega)).symm
              rw [hu0, seqM_succ_aux]
              have hsub : 66568 + (bytes[pos + 1]'(by omega)).toNat + (bytes[pos + 2]'(by omega)).toNat * 256 + (bytes[pos + 3]'(by omega)).toNat * 65536 - 66568 =
                  (bytes[pos + 1]'(by omega)).toNat + ((bytes[pos + 1 + 1]'(by omega)).toNat <<< 8) + ((bytes[pos + 1 + 2]'(by omega)).toNat <<< 16) := by
                simp only [hsh8, hsh16, show pos + 1 + 1 = pos + 2 by omega, show pos + 1 + 2 = pos + 3 by omega]; omega
              rw [hsub]; have hrec := matchU64TrimmedLEAux_3 bytes (pos + 1) (by omega); rw [hrec]
          · next h13 =>
            split at h; rotate_left; · cases h; exact absurd rfl hne
            next h14 =>
              split at h; rotate_left; · cases h; exact absurd rfl hne
              next hlt4 =>
                have hflEq := (Prod.mk.inj h).1.symm; have hrest := (Prod.mk.inj h).2; have hvEq := (Prod.mk.inj hrest).1.symm; have hpEq' := (Prod.mk.inj hrest).2.symm; subst hflEq; subst hvEq; subst hpEq'
                have hp14 : p = 14 := beq_iff_eq.mp h14
                have hb1 := (bytes[pos + 1]'(by omega)).toNat_lt
                have hb2 := (bytes[pos + 2]'(by omega)).toNat_lt
                have hb3 := (bytes[pos + 3]'(by omega)).toNat_lt
                have hb4 := (bytes[pos + 4]'(by omega)).toNat_lt
                have hv : (16843784 + (bytes[pos + 1]'(by omega)).toNat + ((bytes[pos + 2]'(by omega)).toNat <<< 8) +
                    ((bytes[pos + 3]'(by omega)).toNat <<< 16) + ((bytes[pos + 4]'(by omega)).toNat <<< 24)).toUInt64.toNat =
                    16843784 + (bytes[pos + 1]'(by omega)).toNat + (bytes[pos + 2]'(by omega)).toNat * 256 +
                    (bytes[pos + 3]'(by omega)).toNat * 65536 + (bytes[pos + 4]'(by omega)).toNat * 16777216 := by
                  rw [hsh8, hsh16, hsh24]; exact nat_toUInt64_toNat_of_lt _ (by omega)
                refine ⟨by omega, by omega, ?_⟩
                unfold matchTag4; dsimp only; rw [hv]
                have hn1 : ¬ 16843784 + (bytes[pos + 1]'(by omega)).toNat + (bytes[pos + 2]'(by omega)).toNat * 256 + (bytes[pos + 3]'(by omega)).toNat * 65536 + (bytes[pos + 4]'(by omega)).toNat * 16777216 < 8 := by omega
                have hn2 : ¬ 16843784 + (bytes[pos + 1]'(by omega)).toNat + (bytes[pos + 2]'(by omega)).toNat * 256 + (bytes[pos + 3]'(by omega)).toNat * 65536 + (bytes[pos + 4]'(by omega)).toNat * 16777216 < 1032 := by omega
                have hn3 : ¬ 16843784 + (bytes[pos + 1]'(by omega)).toNat + (bytes[pos + 2]'(by omega)).toNat * 256 + (bytes[pos + 3]'(by omega)).toNat * 65536 + (bytes[pos + 4]'(by omega)).toNat * 16777216 < 66568 := by omega
                have hn4 : ¬ 16843784 + (bytes[pos + 1]'(by omega)).toNat + (bytes[pos + 2]'(by omega)).toNat * 256 + (bytes[pos + 3]'(by omega)).toNat * 65536 + (bytes[pos + 4]'(by omega)).toNat * 16777216 < 16843784 := by omega
                have hlt5 : 16843784 + (bytes[pos + 1]'(by omega)).toNat + (bytes[pos + 2]'(by omega)).toNat * 256 + (bytes[pos + 3]'(by omega)).toNat * 65536 + (bytes[pos + 4]'(by omega)).toNat * 16777216 < 4311811080 := by omega
                simp only [hn1, hn2, ↓reduceIte]
                unfold matchTagNSlow; dsimp only; rw [hv, tagNEnd1_4, tagNEnd2_4, tagNEnd3_4, tagNEnd4_4, tagNEnd5_4]
                simp only [hn1, hn2, hn3, hn4, hlt5, ↓reduceIte]
                have hu0 : matchU8 bytes pos (tagNHeader 4 flag (2 ^ (8 - 4 - 1) + 2 ^ (8 - 4 - 2) + 2)) = pos + 2 :=
                  matchU8_of_eq bytes pos h0 _ (hhdr _ (by omega)).symm
                rw [hu0, seqM_succ_aux]
                have hsub : 16843784 + (bytes[pos + 1]'(by omega)).toNat + (bytes[pos + 2]'(by omega)).toNat * 256 + (bytes[pos + 3]'(by omega)).toNat * 65536 + (bytes[pos + 4]'(by omega)).toNat * 16777216 - 16843784 =
                    (bytes[pos + 1]'(by omega)).toNat + ((bytes[pos + 1 + 1]'(by omega)).toNat <<< 8) + ((bytes[pos + 1 + 2]'(by omega)).toNat <<< 16) + ((bytes[pos + 1 + 3]'(by omega)).toNat <<< 24) := by
                  simp only [hsh8, hsh16, hsh24, show pos + 1 + 1 = pos + 2 by omega, show pos + 1 + 2 = pos + 3 by omega, show pos + 1 + 3 = pos + 4 by omega]; omega
                rw [hsub]; have hrec := matchU64TrimmedLEAux_4 bytes (pos + 1) (by omega); rw [hrec]

private theorem seqM_succ {r1 : Nat} {k : Nat → Nat} : seqM (r1 + 1) k = k r1 := by
  unfold seqM; simp

private theorem decodeArrayLoop_matches {α : Type} (dec : ByteArray → Nat → DecRes α)
    (m : ByteArray → Nat → α → Nat) (bytes : ByteArray)
    (hdec : ∀ p a p', dec bytes p = .ok a p' → m bytes p a = p' + 1 ∧ p' ≤ bytes.size) :
    ∀ (k pos pos' : Nat) (acc arr : Array α),
      pos ≤ bytes.size →
      decodeArrayLoop dec bytes pos k acc = .ok arr pos' →
      arr.size = acc.size + k ∧ pos' ≤ bytes.size ∧
      (∀ (j : Nat) (hj : j < acc.size) (harr : j < arr.size), arr[j]'harr = acc[j]'hj) ∧
      matchArrayLoop m bytes arr acc.size pos = pos' + 1 := by
  intro k
  induction k with
  | zero =>
    intro pos pos' acc arr hle h
    unfold decodeArrayLoop at h; cases h
    refine ⟨by omega, hle, fun j hj _ => rfl, ?_⟩
    unfold matchArrayLoop
    simp only [Nat.lt_irrefl, ↓reduceDIte, hle, ↓reduceIte]
  | succ k ih =>
    intro pos pos' acc arr hle h
    unfold decodeArrayLoop at h
    cases h1 : dec bytes pos with
    | err => rw [h1] at h; cases h
    | ok a pos1 =>
      rw [h1] at h
      have ⟨hm1, hle1⟩ := hdec pos a pos1 h1
      have ⟨hsz, hle', hpre, hloop⟩ := ih pos1 pos' (acc.push a) arr hle1 h
      have hsz' : arr.size = acc.size + (k + 1) := by simp only [Array.size_push] at hsz; omega
      have hAt : arr[acc.size]'(by omega) = a := by
        have hp := hpre acc.size (by simp) (by omega)
        simpa [Array.getElem_push_eq] using hp
      refine ⟨hsz', hle', fun j hj harr => ?_, ?_⟩
      · have hp := hpre j (by simp; omega) harr
        simpa [Array.getElem_push_lt hj] using hp
      · unfold matchArrayLoop
        have hlt : acc.size < arr.size := by omega
        simp only [hlt, ↓reduceDIte, hAt, hm1, seqM_succ]
        simpa [Array.size_push] using hloop

private theorem decodeArrayLoop_matches_empty {α : Type} (dec : ByteArray → Nat → DecRes α)
    (m : ByteArray → Nat → α → Nat) (bytes : ByteArray)
    (hdec : ∀ p a p', dec bytes p = .ok a p' → m bytes p a = p' + 1 ∧ p' ≤ bytes.size)
    (k pos pos' : Nat) (acc arr : Array α) (hacc : acc.size = 0)
    (hle : pos ≤ bytes.size) (h : decodeArrayLoop dec bytes pos k acc = .ok arr pos') :
    arr.size = k ∧ pos' ≤ bytes.size ∧ matchArrayLoop m bytes arr 0 pos = pos' + 1 := by
  have hd := decodeArrayLoop_matches dec m bytes hdec k pos pos' acc arr hle h
  have h1 := hd.1; rw [hacc, Nat.zero_add] at h1
  have h3 := hd.2.2.2; rw [hacc] at h3
  exact ⟨h1, hd.2.1, h3⟩

private theorem decodeTag0Elem_matches (bytes : ByteArray) (pos : Nat) (v : UInt64) (pos' : Nat)
    (h : decodeTag0Elem bytes pos = .ok v pos') :
    matchTag0 bytes pos v = pos' + 1 ∧ pos' ≤ bytes.size := by
  unfold decodeTag0Elem at h
  cases hr : readTag0 bytes pos with
  | mk v0 c0 =>
    rw [hr] at h; dsimp only at h
    split at h; · cases h
    next hne =>
      cases h
      have ht := readTag0_matches bytes pos v pos' hr (by intro hz; simp [hz] at hne)
      exact ⟨ht.2.2, ht.2.1⟩

private theorem decodeTag0Array_matches (bytes : ByteArray) (pos count : Nat) (arr : Array UInt64) (pos' : Nat)
    (hle : pos ≤ bytes.size) (h : decodeTag0Array bytes pos count = .ok arr pos') :
    arr.size = count ∧ pos' ≤ bytes.size ∧ matchArrayLoop matchTag0 bytes arr 0 pos = pos' + 1 := by
  unfold decodeTag0Array at h
  split at h
  · next h0 =>
    cases h
    have hc0 : count = 0 := beq_iff_eq.mp h0
    subst hc0
    refine ⟨rfl, hle, ?_⟩
    unfold matchArrayLoop
    simp only [Array.size_empty, Nat.not_lt_zero, ↓reduceDIte, hle, ↓reduceIte]
  · split at h; · cases h
    have hd := decodeArrayLoop_matches decodeTag0Elem matchTag0 bytes
      (fun p a p' hm => decodeTag0Elem_matches bytes p a p' hm) count pos pos' (Array.emptyWithCapacity count) arr hle h
    exact ⟨by simpa using hd.1, hd.2.1, by simpa using hd.2.2.2⟩

private theorem matchAddr64Loop_self (bytes : ByteArray) (pos : Nat) (hb : pos + 64 ≤ bytes.size)
    (ht : (bytes.extract pos (pos + 64)).size = 64) :
    ∀ k, k ≤ 8 → matchAddr64Loop bytes (bytes.extract pos (pos + 64)) pos (64 - 8 * k) ht hb = pos + 65 := by
  intro k
  induction k with
  | zero =>
    intro _; unfold matchAddr64Loop
    simp only [Nat.mul_zero, Nat.sub_zero, show ¬ (64 + 8 ≤ 64) by omega, ↓reduceDIte]
  | succ k ih =>
    intro hk; unfold matchAddr64Loop
    have h8 : 64 - 8 * (k + 1) + 8 ≤ 64 := by omega
    simp only [h8, ↓reduceDIte]
    have hbyte : ∀ (d : Nat) (hd : d < 8),
        (bytes[pos + (64 - 8 * (k + 1)) + d]'(by omega) ==
          (bytes.extract pos (pos + 64))[64 - 8 * (k + 1) + d]'(by omega)) = true := fun d hd => by
      rw [ByteArray.getElem_extract]; simp [Nat.add_assoc]
    have h0 := hbyte 0 (by omega); have h1 := hbyte 1 (by omega)
    have h2 := hbyte 2 (by omega); have h3 := hbyte 3 (by omega)
    have h4 := hbyte 4 (by omega); have h5 := hbyte 5 (by omega)
    have h6 := hbyte 6 (by omega); have h7 := hbyte 7 (by omega)
    simp only [Nat.add_zero] at h0
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, Bool.and_self, ↓reduceIte]
    have hstep : 64 - 8 * (k + 1) + 8 = 64 - 8 * k := by omega
    rw [hstep]; exact ih (by omega)

private theorem decodeAddrElem_matches (bytes : ByteArray) (pos : Nat) (a : Address) (pos' : Nat)
    (h : decodeAddrElem bytes pos = .ok a pos') :
    matchAddr bytes pos a = pos' + 1 ∧ pos' ≤ bytes.size := by
  unfold decodeAddrElem at h
  split at h; rotate_left; · cases h
  next hb =>
    cases h
    have hsz : (bytes.extract pos (pos + 64)).size = 64 := by rw [ByteArray.size_extract]; omega
    refine ⟨?_, hb⟩
    unfold matchAddr
    simp only [hsz, hb, ↓reduceDIte]
    exact matchAddr64Loop_self bytes pos hb hsz 8 (Nat.le_refl _)

private theorem univ_addSucc_succInfo (base : Univ) (hNotSucc : ∀ x, base ≠ .succ x) (n : Nat) :
    (base.addSucc n).succCountNat = n ∧ (base.addSucc n).succBase = base ∧
    (base.addSucc n).nodeCount = n + base.nodeCount := by
  induction n with
  | zero =>
    cases base with
    | succ x => exact absurd rfl (hNotSucc x)
    | zero | max _ _ | imax _ _ | var _ => simp [Univ.addSucc, Univ.succCountNat, Univ.succBase]
  | succ k ih =>
    simp only [Univ.addSucc, Univ.succCountNat, Univ.succBase, Univ.nodeCount]
    exact ⟨by omega, ih.2.1, by omega⟩

private theorem decodeUnivFast_matches (bytes : ByteArray) :
    ∀ (fuel pos budget : Nat) (u : Univ) (pos' rem : Nat),
      decodeUnivFast bytes pos budget fuel = .ok u pos' rem →
      pos' ≤ bytes.size ∧ matchUniv bytes pos u = pos' + 1 ∧ u.nodeCount + rem = budget := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ h; cases h
  | succ fuel ih =>
    intro pos budget u pos' rem h
    unfold decodeUnivFast at h
    cases htag : readTag2 bytes pos with
    | mk fl rest =>
      cases rest with
      | mk val cur =>
        rw [htag] at h; dsimp only at h
        split at h; · cases h
        next hne =>
          have hne' : cur ≠ 0 := by intro hz; simp [hz] at hne
          have ht := readTag2_matches bytes pos fl val cur htag hne'
          cases fl with
          | ofBitVec bv =>
            split at h
            · -- flag 0
              have hfl0 : UInt8.ofBitVec bv = Univ.FLAG_ZERO_SUCC := by assumption
              rw [hfl0] at ht
              split at h
              · next hv0 =>
                have hv0' : val = 0 := beq_iff_eq.mp hv0
                subst hv0'
                split at h; · cases h
                next hb0 =>
                  cases h
                  have hneB : budget ≠ 0 := by intro hz; simp [hz] at hb0
                  have hpos : 1 ≤ budget := by omega
                  refine ⟨ht.2.1, ?_, by simp [Univ.nodeCount]; omega⟩
                  unfold matchUniv; exact ht.2.2
              · next hv0 =>
                have hne0 : val.toNat ≠ 0 := by
                  intro hz; apply hv0; exact beq_iff_eq.mpr (UInt64.toNat_inj.mp hz)
                split at h; · cases h
                next hltB =>
                  cases hrec : decodeUnivFast bytes cur (budget - val.toNat) fuel with
                  | err => rw [hrec] at h; cases h
                  | ok base cur' rem' =>
                    rw [hrec] at h
                    have ⟨hle1, hm1, hnc1⟩ := ih cur (budget - val.toNat) base cur' rem' hrec
                    cases hbase : base with
                    | succ _ => rw [hbase] at h; cases h
                    | zero | max _ _ | imax _ _ | var _ =>
                      rw [hbase] at h hnc1 hm1
                      cases h
                      have hNotS : ∀ x, base ≠ .succ x := by rw [hbase]; intro x hx; cases hx
                      have hsi := univ_addSucc_succInfo base hNotS val.toNat
                      rw [hbase] at hsi
                      have hSuccForm : ∃ inner, base.addSucc val.toNat = .succ inner := by
                        cases hn : val.toNat with
                        | zero => exact absurd hn hne0
                        | succ k => exact ⟨base.addSucc k, rfl⟩
                      obtain ⟨inner, hinner⟩ := hSuccForm
                      rw [hbase] at hinner
                      have hlt64 : val.toNat < UInt64.size := val.toBitVec.isLt
                      refine ⟨hle1, ?_, by omega⟩
                      rw [hinner]; unfold matchUniv
                      rw [succInfoAux_eq (.succ inner) 0]; dsimp only
                      rw [← hinner, Nat.zero_add, hsi.1, hsi.2.1]
                      simp only [hlt64, ↓reduceIte, Nat.toUInt64, UInt64.ofNat_toNat, ht.2.2, seqM_succ]
                      exact hm1
            · -- flag 1 (max)
              have hfl1 : UInt8.ofBitVec bv = Univ.FLAG_MAX := by assumption
              rw [hfl1] at ht
              split at h; · cases h
              next hok =>
                simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq, not_or, Decidable.not_not] at hok
                obtain ⟨rfl, hb0⟩ := hok
                cases h1 : decodeUnivFast bytes cur (budget - 1) fuel with
                | err => rw [h1] at h; cases h
                | ok a c1 b1 =>
                  rw [h1] at h; dsimp only at h
                  cases h2 : decodeUnivFast bytes c1 b1 fuel with
                  | err => rw [h2] at h; cases h
                  | ok b c2 b2 =>
                    rw [h2] at h; cases h
                    have ⟨_, hm1, hnc1⟩ := ih cur (budget - 1) a c1 b1 h1
                    have ⟨hle2, hm2, hnc2⟩ := ih c1 b1 b _ _ h2
                    refine ⟨hle2, ?_, by simp [Univ.nodeCount]; omega⟩
                    unfold matchUniv
                    rw [ht.2.2, seqM_succ, hm1, seqM_succ, hm2]
            · -- flag 2 (imax)
              have hfl2 : UInt8.ofBitVec bv = Univ.FLAG_IMAX := by assumption
              rw [hfl2] at ht
              split at h; · cases h
              next hok =>
                simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq, not_or, Decidable.not_not] at hok
                obtain ⟨rfl, hb0⟩ := hok
                cases h1 : decodeUnivFast bytes cur (budget - 1) fuel with
                | err => rw [h1] at h; cases h
                | ok a c1 b1 =>
                  rw [h1] at h; dsimp only at h
                  cases h2 : decodeUnivFast bytes c1 b1 fuel with
                  | err => rw [h2] at h; cases h
                  | ok b c2 b2 =>
                    rw [h2] at h; cases h
                    have ⟨_, hm1, hnc1⟩ := ih cur (budget - 1) a c1 b1 h1
                    have ⟨hle2, hm2, hnc2⟩ := ih c1 b1 b _ _ h2
                    refine ⟨hle2, ?_, by simp [Univ.nodeCount]; omega⟩
                    unfold matchUniv
                    rw [ht.2.2, seqM_succ, hm1, seqM_succ, hm2]
            · -- flag 3 (var)
              have hfl3 : UInt8.ofBitVec bv = Univ.FLAG_VAR := by assumption
              rw [hfl3] at ht
              split at h; · cases h
              next hb0 =>
                cases h
                have hneB : budget ≠ 0 := by intro hz; simp [hz] at hb0
                refine ⟨ht.2.1, ?_, by simp [Univ.nodeCount]; omega⟩
                unfold matchUniv; exact ht.2.2
            · cases h

private theorem countLam_add (acc : Nat) (e : Expr) : countLam acc e = acc + countLam 0 e := by
  rw [countLam_eq, countLam_eq]; omega

private theorem countAll_add (acc : Nat) (e : Expr) : countAll acc e = acc + countAll 0 e := by
  rw [countAll_eq, countAll_eq]; omega

private theorem collectAppArgs_foldl_eq (args : List Expr) (e : Expr) :
    (args.foldl .app e).collectAppArgs = (e.collectAppArgs.1 ++ args, e.collectAppArgs.2) := by
  induction args generalizing e with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, ih, Expr.collectAppArgs, List.append_assoc, List.singleton_append]

private theorem collectAppArgs_foldl_nonApp (base : Expr) (hNotApp : ∀ f a, base ≠ .app f a)
    (args : List Expr) :
    (args.foldl .app base).collectAppArgs = (args, base) := by
  rw [collectAppArgs_foldl_eq]
  cases base with
  | app f a => exact absurd rfl (hNotApp f a)
  | sort | var | ref | recur | prj | str | nat | lam | all | letE | share =>
    simp [Expr.collectAppArgs]

private theorem foldl_app_is_app (base : Expr) (a : Expr) (as : List Expr) :
    ∃ fn arg, (a :: as).foldl .app base = .app fn arg := by
  induction as generalizing base a with
  | nil => exact ⟨base, a, rfl⟩
  | cons b bs ih => exact ih (.app base a) b

private theorem letMode_ofHeader?_roundtrip (h : UInt64) (nonDep : Bool) (m : LetMode)
    (heq : LetMode.ofHeader? h = some (nonDep, m)) : LetMode.header nonDep m = h := by
  unfold LetMode.ofHeader? at heq
  split at heq; · cases heq
  next hlt =>
    have hlt16 : h.toNat < 16 := by
      change ¬ (16 ≤ h.toNat) at hlt; omega
    have h16 : ∀ n : Fin 16,
        (match LetMode.ofHeader? n.val.toUInt64 with
         | some (nd, md) => LetMode.header nd md == n.val.toUInt64
         | none => true) = true := by decide
    have hspec := h16 ⟨h.toNat, hlt16⟩
    dsimp only at hspec
    have heq' : LetMode.ofHeader? h = some (nonDep, m) := by
      unfold LetMode.ofHeader?; simp [hlt]; exact heq
    rw [show h.toNat.toUInt64 = h from UInt64.ofNat_toNat, heq'] at hspec
    exact beq_iff_eq.mp hspec

private theorem decodeExprFast_matches_bundle (bytes : ByteArray) :
    ∀ fuel : Nat,
      (∀ (pos pos' : Nat) (e : Expr),
        decodeExprFast bytes pos fuel = .ok e pos' →
        pos' ≤ bytes.size ∧ matchExpr bytes pos e = pos' + 1) ∧
      (∀ (k pos pos' : Nat) (acc e : Expr),
        pos ≤ bytes.size →
        decodeAppArgsLoop bytes pos fuel k acc = .ok e pos' →
        ∃ args : List Expr, args.length = k ∧ e = args.foldl .app acc ∧
          pos' ≤ bytes.size ∧ matchExprList bytes pos args = pos' + 1) ∧
      (∀ (k pos pos' : Nat) (e : Expr),
        decodeLamSpine bytes pos fuel k = .ok e pos' →
        pos' ≤ bytes.size ∧ matchLamTail bytes pos e = pos' + 1 ∧ countLam 0 e = k) ∧
      (∀ (k pos pos' : Nat) (e : Expr),
        decodeAllSpine bytes pos fuel k = .ok e pos' →
        pos' ≤ bytes.size ∧ matchAllTail bytes pos e = pos' + 1 ∧ countAll 0 e = k) := by
  intro fuel
  induction fuel with
  | zero =>
    have h0 : ∀ (pos pos' : Nat) (e : Expr), decodeExprFast bytes pos 0 = .ok e pos' →
        pos' ≤ bytes.size ∧ matchExpr bytes pos e = pos' + 1 := fun _ _ _ h => by unfold decodeExprFast at h; cases h
    refine ⟨h0, ?_, ?_, ?_⟩
    · intro k pos pos' acc e hle h
      cases k with
      | zero =>
        unfold decodeAppArgsLoop at h; cases h
        exact ⟨[], rfl, rfl, hle, by unfold matchExprList; simp [hle]⟩
      | succ k => unfold decodeAppArgsLoop at h; simp [decodeExprFast] at h
    · intro k pos pos' e h
      cases k <;> (unfold decodeLamSpine at h; simp [decodeExprFast] at h)
    · intro k pos pos' e h
      cases k <;> (unfold decodeAllSpine at h; simp [decodeExprFast] at h)
  | succ fuel ih =>
    have hExpr : ∀ (pos pos' : Nat) (e : Expr),
        decodeExprFast bytes pos (fuel + 1) = .ok e pos' →
        pos' ≤ bytes.size ∧ matchExpr bytes pos e = pos' + 1 := by
      intro pos pos' e h
      unfold decodeExprFast at h
      cases htag : readTag4 bytes pos with
      | mk fl rest =>
        cases rest with
        | mk val cur =>
          rw [htag] at h; dsimp only at h
          split at h; · cases h
          next hne =>
            have hne' : cur ≠ 0 := by intro hz; simp [hz] at hne
            have ht := readTag4_matches bytes pos fl val cur htag hne'
            split at h
            · -- 0x0 sort
              cases h
              exact ⟨ht.2.1, by unfold matchExpr; simpa [Expr.FLAG_SORT] using ht.2.2⟩
            · -- 0x1 var
              cases h
              exact ⟨ht.2.1, by unfold matchExpr; simpa [Expr.FLAG_VAR] using ht.2.2⟩
            · -- 0x2 ref
              cases hr0 : readTag0 bytes cur with
              | mk refIdx c1 =>
                rw [hr0] at h; dsimp only at h
                split at h; · cases h
                next hc1 =>
                  have hc1' : c1 ≠ 0 := by intro hz; simp [hz] at hc1
                  have ht0 := readTag0_matches bytes cur refIdx c1 hr0 hc1'
                  split at h
                  · next hv0 =>
                    cases h; have hv0' : val = 0 := beq_iff_eq.mp hv0; subst hv0'
                    refine ⟨ht0.2.1, ?_⟩
                    unfold matchExpr
                    rw [Array.size_empty, show (0 : Nat).toUInt64 = 0 from rfl, show Expr.FLAG_REF = 0x2 from rfl, ht.2.2, seqM_succ, ht0.2.2, seqM_succ]
                    unfold matchArrayLoop; simp [ht0.2.1]
                  · cases ha : decodeTag0Array bytes c1 val.toNat with
                    | err => rw [ha] at h; cases h
                    | ok univs c2 =>
                      rw [ha] at h; cases h
                      have ⟨hsz, hle2, hma⟩ := decodeTag0Array_matches bytes c1 val.toNat univs pos' ht0.2.1 ha
                      refine ⟨hle2, ?_⟩
                      unfold matchExpr
                      rw [show Expr.FLAG_REF = 0x2 from rfl]
                      rw [hsz, show val.toNat.toUInt64 = val from UInt64.ofNat_toNat,
                        ht.2.2, seqM_succ, ht0.2.2, seqM_succ, hma]
            · -- 0x3 recur
              cases hr0 : readTag0 bytes cur with
              | mk recIdx c1 =>
                rw [hr0] at h; dsimp only at h
                split at h; · cases h
                next hc1 =>
                  have hc1' : c1 ≠ 0 := by intro hz; simp [hz] at hc1
                  have ht0 := readTag0_matches bytes cur recIdx c1 hr0 hc1'
                  split at h
                  · next hv0 =>
                    cases h; have hv0' : val = 0 := beq_iff_eq.mp hv0; subst hv0'
                    refine ⟨ht0.2.1, ?_⟩
                    unfold matchExpr
                    rw [Array.size_empty, show (0 : Nat).toUInt64 = 0 from rfl, show Expr.FLAG_REC = 0x3 from rfl, ht.2.2, seqM_succ, ht0.2.2, seqM_succ]
                    unfold matchArrayLoop; simp [ht0.2.1]
                  · cases ha : decodeTag0Array bytes c1 val.toNat with
                    | err => rw [ha] at h; cases h
                    | ok univs c2 =>
                      rw [ha] at h; cases h
                      have ⟨hsz, hle2, hma⟩ := decodeTag0Array_matches bytes c1 val.toNat univs pos' ht0.2.1 ha
                      refine ⟨hle2, ?_⟩
                      unfold matchExpr
                      rw [show Expr.FLAG_REC = 0x3 from rfl]
                      rw [hsz, show val.toNat.toUInt64 = val from UInt64.ofNat_toNat,
                        ht.2.2, seqM_succ, ht0.2.2, seqM_succ, hma]
            · -- 0x4 prj
              cases hr0 : readTag0 bytes cur with
              | mk typeRefIdx c1 =>
                rw [hr0] at h; dsimp only at h
                split at h; · cases h
                next hc1 =>
                  have hc1' : c1 ≠ 0 := by intro hz; simp [hz] at hc1
                  have ht0 := readTag0_matches bytes cur typeRefIdx c1 hr0 hc1'
                  cases he : decodeExprFast bytes c1 fuel with
                  | err => rw [he] at h; cases h
                  | ok sub c2 =>
                    rw [he] at h; cases h
                    have ⟨hle2, hme⟩ := ih.1 c1 pos' sub he
                    refine ⟨hle2, ?_⟩
                    unfold matchExpr
                    rw [show Expr.FLAG_PRJ = 0x4 from rfl, ht.2.2, seqM_succ, ht0.2.2, seqM_succ, hme]
            · -- 0x5 str
              cases h
              exact ⟨ht.2.1, by unfold matchExpr; simpa [Expr.FLAG_STR] using ht.2.2⟩
            · -- 0x6 nat
              cases h
              exact ⟨ht.2.1, by unfold matchExpr; simpa [Expr.FLAG_NAT] using ht.2.2⟩
            · -- 0x7 app
              split at h; · cases h
              next hok =>
                simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hok
                cases hb : decodeExprFast bytes cur fuel with
                | err => rw [hb] at h; cases h
                | ok base c0 =>
                  rw [hb] at h
                  have ⟨hle0, hmb⟩ := ih.1 cur c0 base hb
                  cases hbase : base with
                  | app _ _ => rw [hbase] at h; cases h
                  | sort _ | var _ | ref _ _ | recur _ _ | prj _ _ _ | str _ | nat _ | lam _ _ | all _ _ | letE _ _ _ _ _ | share _ =>
                    rw [hbase] at h hmb
                    have ⟨args, hlen, heq, hle', hml⟩ := ih.2.1 val.toNat c0 pos' base e hle0 (by rw [hbase]; exact h)
                    have hNotApp : ∀ f a, base ≠ .app f a := by rw [hbase]; intro f a hf; cases hf
                    cases hargs : args with
                    | nil => rw [hargs] at hlen; simp at hlen; exact absurd hlen.symm hok.1
                    | cons a0 as =>
                      subst heq
                      obtain ⟨fn, arg, hAppEq⟩ := foldl_app_is_app base a0 as
                      have hcol := collectAppArgs_foldl_nonApp base hNotApp (a0 :: as)
                      rw [hAppEq] at hcol
                      refine ⟨hle', ?_⟩
                      rw [hargs, hAppEq]; unfold matchExpr
                      have hcnt := collectAppArgsCount_eq (.app fn arg) 0 []
                      rw [hcol] at hcnt
                      simp only [Nat.zero_add, List.append_nil] at hcnt
                      rw [hcnt]; dsimp only
                      rw [← hargs, hlen, show val.toNat.toUInt64 = val from UInt64.ofNat_toNat]
                      rw [show Expr.FLAG_APP = 0x7 from rfl, ht.2.2, seqM_succ, hbase, hmb, seqM_succ, hml]
            · -- 0x8 lam
              split at h; · cases h
              next hok =>
                simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hok
                cases hty : decodeExprFast bytes cur fuel with
                | err => rw [hty] at h; cases h
                | ok ty c1 =>
                  rw [hty] at h; dsimp only at h
                  cases hbd : decodeLamSpine bytes c1 fuel (val.toNat - 1) with
                  | err => rw [hbd] at h; cases h
                  | ok body c2 =>
                    rw [hbd] at h; cases h
                    have ⟨_, hmty⟩ := ih.1 cur c1 ty hty
                    have ⟨hle2, hmbd, hcnt⟩ := ih.2.2.1 (val.toNat - 1) c1 pos' body hbd
                    refine ⟨hle2, ?_⟩
                    unfold matchExpr; dsimp only
                    rw [countLam_add 1 body, hcnt, show 1 + (val.toNat - 1) = val.toNat by omega,
                      show val.toNat.toUInt64 = val from UInt64.ofNat_toNat]
                    rw [show Expr.FLAG_LAM = 0x8 from rfl, ht.2.2, seqM_succ, hmty, seqM_succ, hmbd]
            · -- 0x9 all
              split at h; · cases h
              next hok =>
                simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hok
                cases hty : decodeExprFast bytes cur fuel with
                | err => rw [hty] at h; cases h
                | ok ty c1 =>
                  rw [hty] at h; dsimp only at h
                  cases hbd : decodeAllSpine bytes c1 fuel (val.toNat - 1) with
                  | err => rw [hbd] at h; cases h
                  | ok body c2 =>
                    rw [hbd] at h; cases h
                    have ⟨_, hmty⟩ := ih.1 cur c1 ty hty
                    have ⟨hle2, hmbd, hcnt⟩ := ih.2.2.2 (val.toNat - 1) c1 pos' body hbd
                    refine ⟨hle2, ?_⟩
                    unfold matchExpr; dsimp only
                    rw [countAll_add 1 body, hcnt, show 1 + (val.toNat - 1) = val.toNat by omega,
                      show val.toNat.toUInt64 = val from UInt64.ofNat_toNat]
                    rw [show Expr.FLAG_ALL = 0x9 from rfl, ht.2.2, seqM_succ, hmty, seqM_succ, hmbd]
            · -- 0xA letE
              cases hlm : LetMode.ofHeader? val with
              | none => rw [hlm] at h; cases h
              | some pair =>
                cases pair with
                | mk nonDep mode =>
                  rw [hlm] at h; dsimp only at h
                  cases h1 : decodeExprFast bytes cur fuel with
                  | err => rw [h1] at h; cases h
                  | ok ty c1 =>
                    rw [h1] at h; dsimp only at h
                    cases h2 : decodeExprFast bytes c1 fuel with
                    | err => rw [h2] at h; cases h
                    | ok v c2 =>
                      rw [h2] at h; dsimp only at h
                      cases h3 : decodeExprFast bytes c2 fuel with
                      | err => rw [h3] at h; cases h
                      | ok b c3 =>
                        rw [h3] at h; cases h
                        have ⟨_, hm1⟩ := ih.1 cur c1 ty h1
                        have ⟨_, hm2⟩ := ih.1 c1 c2 v h2
                        have ⟨hle3, hm3⟩ := ih.1 c2 pos' b h3
                        refine ⟨hle3, ?_⟩
                        unfold matchExpr
                        rw [letMode_ofHeader?_roundtrip val nonDep mode hlm]
                        rw [show Expr.FLAG_LET = 0xA from rfl, ht.2.2, seqM_succ, hm1, seqM_succ, hm2, seqM_succ, hm3]
            · -- 0xB share
              cases h
              exact ⟨ht.2.1, by unfold matchExpr; simpa [Expr.FLAG_SHARE] using ht.2.2⟩
            · cases h
    refine ⟨hExpr, ?_, ?_, ?_⟩
    · intro k
      induction k with
      | zero =>
        intro pos pos' acc e hle h
        unfold decodeAppArgsLoop at h; cases h
        exact ⟨[], rfl, rfl, hle, by unfold matchExprList; simp [hle]⟩
      | succ k ihk =>
        intro pos pos' acc e hle h
        unfold decodeAppArgsLoop at h
        cases h1 : decodeExprFast bytes pos (fuel + 1) with
        | err => rw [h1] at h; cases h
        | ok arg c1 =>
          rw [h1] at h
          have ⟨hle1, hm1⟩ := hExpr pos c1 arg h1
          have ⟨rest, hlen, heq, hle', hmr⟩ := ihk c1 pos' (.app acc arg) e hle1 h
          refine ⟨arg :: rest, by simp [hlen], by simpa using heq, hle', ?_⟩
          unfold matchExprList; rw [hm1, seqM_succ, hmr]
    · intro k
      induction k with
      | zero =>
        intro pos pos' e h
        unfold decodeLamSpine at h
        cases h1 : decodeExprFast bytes pos (fuel + 1) with
        | err => rw [h1] at h; cases h
        | ok body cEnd =>
          rw [h1] at h
          have ⟨hle1, hm1⟩ := hExpr pos cEnd body h1
          cases body with
          | lam _ _ => cases h
          | sort _ | var _ | ref _ _ | recur _ _ | prj _ _ _ | str _ | nat _ | app _ _ | all _ _ | letE _ _ _ _ _ | share _ =>
            cases h
            exact ⟨hle1, by unfold matchLamTail; exact hm1, by simp [countLam]⟩
      | succ k ihk =>
        intro pos pos' e h
        unfold decodeLamSpine at h
        cases h1 : decodeExprFast bytes pos (fuel + 1) with
        | err => rw [h1] at h; cases h
        | ok ty c1 =>
          rw [h1] at h; dsimp only at h
          cases h2 : decodeLamSpine bytes c1 (fuel + 1) k with
          | err => rw [h2] at h; cases h
          | ok body c2 =>
            rw [h2] at h; cases h
            have ⟨_, hm1⟩ := hExpr pos c1 ty h1
            have ⟨hle2, hm2, hcnt⟩ := ihk c1 pos' body h2
            refine ⟨hle2, ?_, by rw [countLam, countLam_add 1 body, hcnt]; omega⟩
            unfold matchLamTail; rw [hm1, seqM_succ, hm2]
    · intro k
      induction k with
      | zero =>
        intro pos pos' e h
        unfold decodeAllSpine at h
        cases h1 : decodeExprFast bytes pos (fuel + 1) with
        | err => rw [h1] at h; cases h
        | ok body cEnd =>
          rw [h1] at h
          have ⟨hle1, hm1⟩ := hExpr pos cEnd body h1
          cases body with
          | all _ _ => cases h
          | sort _ | var _ | ref _ _ | recur _ _ | prj _ _ _ | str _ | nat _ | app _ _ | lam _ _ | letE _ _ _ _ _ | share _ =>
            cases h
            exact ⟨hle1, by unfold matchAllTail; exact hm1, by simp [countAll]⟩
      | succ k ihk =>
        intro pos pos' e h
        unfold decodeAllSpine at h
        cases h1 : decodeExprFast bytes pos (fuel + 1) with
        | err => rw [h1] at h; cases h
        | ok ty c1 =>
          rw [h1] at h; dsimp only at h
          cases h2 : decodeAllSpine bytes c1 (fuel + 1) k with
          | err => rw [h2] at h; cases h
          | ok body c2 =>
            rw [h2] at h; cases h
            have ⟨_, hm1⟩ := hExpr pos c1 ty h1
            have ⟨hle2, hm2, hcnt⟩ := ihk c1 pos' body h2
            refine ⟨hle2, ?_, by rw [countAll, countAll_add 1 body, hcnt]; omega⟩
            unfold matchAllTail; rw [hm1, seqM_succ, hm2]

private theorem decodeExprElem_matches (bytes : ByteArray) (pos pos' : Nat) (e : Expr)
    (h : decodeExprElem bytes pos = .ok e pos') :
    matchExpr bytes pos e = pos' + 1 ∧ pos' ≤ bytes.size := by
  have hr := (decodeExprFast_matches_bundle bytes (bytes.size - pos + 1)).1 pos pos' e h
  exact ⟨hr.2, hr.1⟩

private theorem u8_or_split_4 (f : UInt8) : (f &&& (15 : UInt8)) ||| ((f >>> 4) <<< 4) = f := by
  apply UInt8.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [UInt8.toNat_or, UInt8.toNat_and, UInt8.toNat_shiftLeft, UInt8.toNat_shiftRight,
    Nat.testBit_or, Nat.testBit_and, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  change (f.toNat.testBit i && (15 : Nat).testBit i ||
    (decide (i < 8) && (decide (4 ≤ i) && f.toNat.testBit (4 + (i - 4))))) = f.toNat.testBit i
  by_cases hlt : i < 8
  · by_cases h4 : i < 4
    · have h15 : (15 : Nat).testBit i = true := by
        have : ∀ k : Fin 4, (15 : Nat).testBit k.val = true := by decide
        exact this ⟨i, h4⟩
      simp [hlt, h15, show ¬ (4 ≤ i) by omega]
    · have h15 : (15 : Nat).testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 15 < 2 ^ 4 by decide) (Nat.pow_le_pow_right (by omega) (by omega)))
      have hge : 4 ≤ i := by omega
      simp [hlt, h15, hge, show 4 + (i - 4) = i by omega]
  · have hbig : f.toNat.testBit i = false := by
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le f.toBitVec.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [hlt, hbig]

private theorem u8_or_split_3 (f : UInt8) : (f &&& (7 : UInt8)) ||| ((f >>> 3) <<< 3) = f := by
  apply UInt8.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [UInt8.toNat_or, UInt8.toNat_and, UInt8.toNat_shiftLeft, UInt8.toNat_shiftRight,
    Nat.testBit_or, Nat.testBit_and, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  change (f.toNat.testBit i && (7 : Nat).testBit i ||
    (decide (i < 8) && (decide (3 ≤ i) && f.toNat.testBit (3 + (i - 3))))) = f.toNat.testBit i
  by_cases hlt : i < 8
  · by_cases h3 : i < 3
    · have h7 : (7 : Nat).testBit i = true := by
        have : ∀ k : Fin 3, (7 : Nat).testBit k.val = true := by decide
        exact this ⟨i, h3⟩
      simp [hlt, h7, show ¬ (3 ≤ i) by omega]
    · have h7 : (7 : Nat).testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 7 < 2 ^ 3 by decide) (Nat.pow_le_pow_right (by omega) (by omega)))
      have hge : 3 ≤ i := by omega
      simp [hlt, h7, hge, show 3 + (i - 3) = i by omega]
  · have hbig : f.toNat.testBit i = false := by
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le f.toBitVec.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [hlt, hbig]

private theorem packDefKindSafety_unpack (f : UInt8)
    (h : ¬ ((f >>> 2) &&& 3 > 2 || (f &&& 3) > 2) = true) :
    let (k, s) := unpackDefKindSafety (f &&& 15)
    packDefKindSafety k s ||| ((f >>> 4) <<< 4) = f := by
  have hloLt : (f &&& (15 : UInt8)).toNat < 16 := by
    rw [UInt8.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hloOk : ¬ (((f &&& 15) >>> 2) &&& 3 > 2 || ((f &&& 15) &&& 3) > 2) = true := by
    have heq1 : ((f &&& (15 : UInt8)) >>> 2) &&& (3 : UInt8) = (f >>> 2) &&& (3 : UInt8) := by
      apply UInt8.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
      simp only [UInt8.toNat_and, UInt8.toNat_shiftRight, Nat.testBit_and, Nat.testBit_shiftRight]
      change ((f.toNat.testBit (2 + i) && (15 : Nat).testBit (2 + i)) && (3 : Nat).testBit i) =
             (f.toNat.testBit (2 + i) && (3 : Nat).testBit i)
      by_cases hi : i < 2
      · have h15 : (15 : Nat).testBit (2 + i) = true := by
          have : ∀ k : Fin 2, (15 : Nat).testBit (2 + k.val) = true := by decide
          exact this ⟨i, hi⟩
        simp [h15]
      · have h3 : (3 : Nat).testBit i = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 3 < 2 ^ 2 by decide) (Nat.pow_le_pow_right (by omega) (by omega)))
        simp [h3]
    have heq2 : (f &&& (15 : UInt8)) &&& (3 : UInt8) = f &&& (3 : UInt8) := by
      apply UInt8.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
      simp only [UInt8.toNat_and, Nat.testBit_and]
      change ((f.toNat.testBit i && (15 : Nat).testBit i) && (3 : Nat).testBit i) =
             (f.toNat.testBit i && (3 : Nat).testBit i)
      by_cases hi : i < 2
      · have h15 : (15 : Nat).testBit i = true := by
          have : ∀ k : Fin 2, (15 : Nat).testBit k.val = true := by decide
          exact this ⟨i, hi⟩
        simp [h15]
      · have h3 : (3 : Nat).testBit i = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 3 < 2 ^ 2 by decide) (Nat.pow_le_pow_right (by omega) (by omega)))
        simp [h3]
    rw [heq1, heq2]; exact h
  have h16 : ∀ x : Fin 16,
      let y := UInt8.ofNat x.val
      ¬ ((y >>> 2) &&& 3 > 2 || (y &&& 3) > 2) = true →
      let (k, s) := unpackDefKindSafety y
      packDefKindSafety k s = y := by decide
  have hspec := h16 ⟨(f &&& 15).toNat, hloLt⟩
  dsimp only at hspec
  rw [UInt8.ofNat_toNat] at hspec
  have heq := hspec hloOk
  dsimp only at heq ⊢
  rw [heq, u8_or_split_4]

private theorem packBools2_unpack (f : UInt8) (h : ¬ f > 3) :
    packBools [(f &&& 1) != 0, (f &&& 2) != 0] = f := by
  have hlt : f.toNat < 4 := by change ¬ (3 < f.toNat) at h; omega
  have h4 : ∀ x : Fin 4,
      let y := UInt8.ofNat x.val
      packBools [(y &&& 1) != 0, (y &&& 2) != 0] = y := by decide
  have hx := h4 ⟨f.toNat, hlt⟩
  simpa [UInt8.ofNat_toNat] using hx

private theorem packBools1_unpack (b : UInt8) (h : ¬ b > 1) :
    packBools [b == 1] = b := by
  have hlt : b.toNat < 2 := by change ¬ (1 < b.toNat) at h; omega
  have h2 : ∀ x : Fin 2,
      let y := UInt8.ofNat x.val
      packBools [y == 1] = y := by decide
  have hx := h2 ⟨b.toNat, hlt⟩
  simpa [UInt8.ofNat_toNat] using hx

private theorem u8_bool_eq (b : UInt8) (h : ¬ b > 1) :
    (if (b == 1) = true then (1 : UInt8) else 0) = b := by
  have hlt : b.toNat < 2 := by change ¬ (1 < b.toNat) at h; omega
  have h2 : ∀ x : Fin 2,
      let y := UInt8.ofNat x.val
      (if (y == 1) = true then (1 : UInt8) else 0) = y := by decide
  have hx := h2 ⟨b.toNat, hlt⟩
  simpa [UInt8.ofNat_toNat] using hx

private theorem fieldMode_ofCode?_roundtrip (b : UInt8) (m : FieldMode)
    (h : FieldMode.ofCode? b = some m) : m.toCode = b := by
  unfold FieldMode.ofCode? at h
  split at h <;> cases h <;> rfl

private theorem allMode_ofCode?_roundtrip (c : UInt8) (m : AllMode)
    (h : AllMode.ofCode? c = some m) : m.toCode = c := by
  unfold AllMode.ofCode? at h
  split at h; · cases h
  next hlt =>
    have hlt32 : c.toNat < 32 := by change ¬ (32 ≤ c.toNat) at hlt; omega
    have hall : ∀ x : Fin 32,
        (match AllMode.ofCode? (UInt8.ofNat x.val) with
         | some m => m.toCode == UInt8.ofNat x.val
         | none => true) = true := by decide
    have hx := hall ⟨c.toNat, hlt32⟩
    dsimp only at hx
    rw [UInt8.ofNat_toNat] at hx
    have h' : AllMode.ofCode? c = some m := by
      unfold AllMode.ofCode?; simp [hlt]; exact h
    rw [h'] at hx; exact beq_iff_eq.mp hx

private theorem binderNodeByte_reconstruct (nb : UInt8) (m : AllMode)
    (h : m.toCode = nb >>> 3) :
    binderNodeByte (nb &&& 7) m = nb := by
  unfold binderNodeByte; rw [h, u8_or_split_3]

private theorem decodeDefinitionFast_matches (bytes : ByteArray) (pos pos' : Nat) (d : Definition)
    (h : decodeDefinitionFast bytes pos = .ok d pos') :
    matchDefinition bytes pos d = pos' + 1 ∧ pos' ≤ bytes.size := by
  unfold decodeDefinitionFast at h
  split at h; rotate_left; · cases h
  next h0 =>
    dsimp only at h
    split at h; · cases h
    next hvalid =>
      let flags := bytes[pos]'h0
      have hpk := packDefKindSafety_unpack flags hvalid
      dsimp only at hpk
      split at h
      · next hbit3 =>
        split at h; rotate_left; · cases h
        next h1 =>
          cases ha : DefAsserts.ofCodes? (flags >>> 4) (bytes[pos + 1]'h1) with
          | none => rw [ha] at h; cases h
          | some asserts =>
            rw [ha] at h; dsimp only at h
            have ⟨hcode, hext⟩ := DefAsserts.ofCodes?_canonical ha
            have hextEq : asserts.extCode = bytes[pos + 1]'h1 := hext hbit3
            have hExtNe0 : (asserts.extCode != 0) = true := by
              rw [← DefAsserts.toCode_ext, hcode]; exact hbit3
            cases hr0 : readTag0 bytes (pos + 2) with
            | mk lvls c2 =>
              rw [hr0] at h; dsimp only at h
              split at h; · cases h
              next hc2 =>
                have hc2' : c2 ≠ 0 := by intro hz; simp [hz] at hc2
                have ht0 := readTag0_matches bytes (pos + 2) lvls c2 hr0 hc2'
                cases hty : decodeExprElem bytes c2 with
                | err => rw [hty] at h; cases h
                | ok typ c3 =>
                  rw [hty] at h; dsimp only at h
                  cases hval : decodeExprElem bytes c3 with
                  | err => rw [hval] at h; cases h
                  | ok value c4 =>
                    rw [hval] at h; cases h
                    have ⟨hmty, _⟩ := decodeExprElem_matches bytes c2 c3 typ hty
                    have ⟨hmval, hle4⟩ := decodeExprElem_matches bytes c3 pos' value hval
                    refine ⟨?_, hle4⟩
                    unfold matchDefinition
                    have hflEq : packDefinitionFlags
                        { kind := (unpackDefKindSafety (flags &&& 15)).1,
                          safety := (unpackDefKindSafety (flags &&& 15)).2,
                          asserts, lvls, typ, value } = flags := by
                      unfold packDefinitionFlags; rw [hcode]; exact hpk
                    rw [hflEq, matchU8_of_eq bytes pos h0 flags rfl, seqM_succ]
                    unfold matchDefAssertsExt
                    simp only [hExtNe0, ↓reduceIte]
                    rw [hextEq, matchU8_of_eq bytes (pos + 1) h1 _ rfl, seqM_succ,
                      ht0.2.2, seqM_succ, hmty, seqM_succ, hmval]
      · next hbit3 =>
        cases ha : DefAsserts.ofCodes? (flags >>> 4) 0 with
        | none => rw [ha] at h; cases h
        | some asserts =>
          rw [ha] at h; dsimp only at h
          have ⟨hcode, _⟩ := DefAsserts.ofCodes?_canonical ha
          have hExt0 : (asserts.extCode != 0) = false := by
            rw [← DefAsserts.toCode_ext, hcode]
            exact Bool.eq_false_iff.mpr hbit3
          cases hr0 : readTag0 bytes (pos + 1) with
          | mk lvls c2 =>
            rw [hr0] at h; dsimp only at h
            split at h; · cases h
            next hc2 =>
              have hc2' : c2 ≠ 0 := by intro hz; simp [hz] at hc2
              have ht0 := readTag0_matches bytes (pos + 1) lvls c2 hr0 hc2'
              cases hty : decodeExprElem bytes c2 with
              | err => rw [hty] at h; cases h
              | ok typ c3 =>
                rw [hty] at h; dsimp only at h
                cases hval : decodeExprElem bytes c3 with
                | err => rw [hval] at h; cases h
                | ok value c4 =>
                  rw [hval] at h; cases h
                  have ⟨hmty, _⟩ := decodeExprElem_matches bytes c2 c3 typ hty
                  have ⟨hmval, hle4⟩ := decodeExprElem_matches bytes c3 pos' value hval
                  refine ⟨?_, hle4⟩
                  unfold matchDefinition
                  have hflEq : packDefinitionFlags
                      { kind := (unpackDefKindSafety (flags &&& 15)).1,
                        safety := (unpackDefKindSafety (flags &&& 15)).2,
                        asserts, lvls, typ, value } = flags := by
                    unfold packDefinitionFlags; rw [hcode]; exact hpk
                  rw [hflEq, matchU8_of_eq bytes pos h0 flags rfl, seqM_succ]
                  unfold matchDefAssertsExt
                  rw [hExt0]; simp only [Bool.false_eq_true, ↓reduceIte, show pos + 1 ≤ bytes.size by omega,
                    seqM_succ, ht0.2.2, hmty, hmval]

private theorem decodeRecRuleElem_matches (bytes : ByteArray) (pos pos' : Nat) (r : RecursorRule)
    (h : decodeRecRuleElem bytes pos = .ok r pos') :
    matchRecursorRule bytes pos r = pos' + 1 ∧ pos' ≤ bytes.size := by
  unfold decodeRecRuleElem at h
  cases hr0 : readTag0 bytes pos with
  | mk fields cr1 =>
    rw [hr0] at h; dsimp only at h
    split at h; · cases h
    next hne =>
      have hne' : cr1 ≠ 0 := by intro hz; simp [hz] at hne
      have ht0 := readTag0_matches bytes pos fields cr1 hr0 hne'
      cases he : decodeExprElem bytes cr1 with
      | err => rw [he] at h; cases h
      | ok rhs cr2 =>
        rw [he] at h; cases h
        have ⟨hme, hle2⟩ := decodeExprElem_matches bytes cr1 pos' rhs he
        exact ⟨by unfold matchRecursorRule; rw [ht0.2.2, seqM_succ, hme], hle2⟩

private theorem decodeRecursorFast_matches (bytes : ByteArray) (pos pos' : Nat) (r : Recursor)
    (h : decodeRecursorFast bytes pos = .ok r pos') :
    matchRecursor bytes pos r = pos' + 1 ∧ pos' ≤ bytes.size := by
  unfold decodeRecursorFast at h
  split at h; rotate_left; · cases h
  next h0 =>
    dsimp only at h
    split at h; · cases h
    next hfl =>
      cases h1 : readTag0 bytes (pos + 1) with | mk lvls c1 =>
      rw [h1] at h; dsimp only at h; split at h; · cases h
      next hc1 =>
      cases h2 : readTag0 bytes c1 with | mk params c2 =>
      rw [h2] at h; dsimp only at h; split at h; · cases h
      next hc2 =>
      cases h3 : readTag0 bytes c2 with | mk indices c3 =>
      rw [h3] at h; dsimp only at h; split at h; · cases h
      next hc3 =>
      cases h4 : readTag0 bytes c3 with | mk motives c4 =>
      rw [h4] at h; dsimp only at h; split at h; · cases h
      next hc4 =>
      cases h5 : readTag0 bytes c4 with | mk minors c5 =>
      rw [h5] at h; dsimp only at h; split at h; · cases h
      next hc5 =>
      cases h6 : decodeExprElem bytes c5 with
      | err => rw [h6] at h; cases h
      | ok typ c6 =>
        rw [h6] at h; dsimp only at h
        cases h7 : readTag0 bytes c6 with | mk numRules64 c7 =>
        rw [h7] at h; dsimp only at h; split at h; · cases h
        next hc7 =>
        split at h; · cases h
        cases h8 : decodeArrayLoop decodeRecRuleElem bytes c7 numRules64.toNat
            (if numRules64.toNat == 0 then #[] else Array.emptyWithCapacity numRules64.toNat) with
        | err => rw [h8] at h; cases h
        | ok rules cur =>
          rw [h8] at h; cases h
          have ht1 := readTag0_matches bytes (pos + 1) lvls c1 h1 (by intro hz; simp [hz] at hc1)
          have ht2 := readTag0_matches bytes c1 params c2 h2 (by intro hz; simp [hz] at hc2)
          have ht3 := readTag0_matches bytes c2 indices c3 h3 (by intro hz; simp [hz] at hc3)
          have ht4 := readTag0_matches bytes c3 motives c4 h4 (by intro hz; simp [hz] at hc4)
          have ht5 := readTag0_matches bytes c4 minors c5 h5 (by intro hz; simp [hz] at hc5)
          have ⟨hm6, _⟩ := decodeExprElem_matches bytes c5 c6 typ h6
          have ht7 := readTag0_matches bytes c6 numRules64 c7 h7 (by intro hz; simp [hz] at hc7)
          have hInitSz : (if numRules64.toNat == 0 then (#[] : Array RecursorRule) else Array.emptyWithCapacity numRules64.toNat).size = 0 := by
            split <;> simp
          have hd := decodeArrayLoop_matches_empty decodeRecRuleElem matchRecursorRule bytes
            (fun p a p' hm => decodeRecRuleElem_matches bytes p p' a hm)
            numRules64.toNat c7 pos' _ rules hInitSz ht7.2.1 h8
          refine ⟨?_, hd.2.1⟩
          unfold matchRecursor
          rw [packBools2_unpack _ hfl, matchU8_of_eq bytes pos h0 _ rfl, seqM_succ,
            ht1.2.2, seqM_succ, ht2.2.2, seqM_succ, ht3.2.2, seqM_succ, ht4.2.2, seqM_succ,
            ht5.2.2, seqM_succ, hm6, seqM_succ, hd.1, show numRules64.toNat.toUInt64 = numRules64 from UInt64.ofNat_toNat,
            ht7.2.2, seqM_succ, hd.2.2]

private theorem decodeAxiomFast_matches (bytes : ByteArray) (pos pos' : Nat) (a : Axiom)
    (h : decodeAxiomFast bytes pos = .ok a pos') :
    matchAxiom bytes pos a = pos' + 1 ∧ pos' ≤ bytes.size := by
  unfold decodeAxiomFast at h
  split at h; rotate_left; · cases h
  next h0 =>
    dsimp only at h
    split at h; · cases h
    next hb =>
      cases h1 : readTag0 bytes (pos + 1) with | mk lvls c1 =>
      rw [h1] at h; dsimp only at h; split at h; · cases h
      next hc1 =>
      cases h2 : decodeExprElem bytes c1 with
      | err => rw [h2] at h; cases h
      | ok typ c2 =>
        rw [h2] at h; cases h
        have ht1 := readTag0_matches bytes (pos + 1) lvls c1 h1 (by intro hz; simp [hz] at hc1)
        have ⟨hm2, hle2⟩ := decodeExprElem_matches bytes c1 pos' typ h2
        have hEqB : (if (bytes[pos]'h0 == 1) = true then (1 : UInt8) else 0) = bytes[pos]'h0 :=
          u8_bool_eq _ hb
        refine ⟨?_, hle2⟩
        unfold matchAxiom
        rw [hEqB, matchU8_of_eq bytes pos h0 _ rfl, seqM_succ, ht1.2.2, seqM_succ, hm2]

private theorem decodeQuotientFast_matches (bytes : ByteArray) (pos pos' : Nat) (q : Quotient)
    (h : decodeQuotientFast bytes pos = .ok q pos') :
    matchQuotient bytes pos q = pos' + 1 ∧ pos' ≤ bytes.size := by
  unfold decodeQuotientFast at h
  split at h; rotate_left; · cases h
  next h0 =>
    dsimp only at h
    have hqTag : ∀ b : UInt8, ∀ k : Ix.QuotKind,
        (match b with | 0 => some Ix.QuotKind.type | 1 => some .ctor | 2 => some .lift | 3 => some .ind | _ => none) = some k →
        (match k with | .type => (0 : UInt8) | .ctor => 1 | .lift => 2 | .ind => 3) = b := by
      intro b k hk; split at hk <;> cases hk <;> rfl
    cases hk : (match bytes[pos]'h0 with | 0 => some Ix.QuotKind.type | 1 => some .ctor | 2 => some .lift | 3 => some .ind | _ => none) with
    | none => rw [hk] at h; cases h
    | some k =>
      rw [hk] at h
      cases h1 : readTag0 bytes (pos + 1) with | mk lvls c1 =>
      rw [h1] at h; dsimp only at h; split at h; · cases h
      next hc1 =>
      cases h2 : decodeExprElem bytes c1 with
      | err => rw [h2] at h; cases h
      | ok typ c2 =>
        rw [h2] at h; cases h
        have ht1 := readTag0_matches bytes (pos + 1) lvls c1 h1 (by intro hz; simp [hz] at hc1)
        have ⟨hm2, hle2⟩ := decodeExprElem_matches bytes c1 pos' typ h2
        refine ⟨?_, hle2⟩
        unfold matchQuotient; dsimp only
        rw [hqTag _ k hk, matchU8_of_eq bytes pos h0 _ rfl, seqM_succ, ht1.2.2, seqM_succ, hm2]

private theorem decodeFieldModeElem_matches (bytes : ByteArray) (pos pos' : Nat) (m : FieldMode)
    (h : decodeFieldModeElem bytes pos = .ok m pos') :
    matchFieldMode bytes pos m = pos' + 1 ∧ pos' ≤ bytes.size := by
  unfold decodeFieldModeElem at h
  split at h; rotate_left; · cases h
  next h0 =>
    cases hm : FieldMode.ofCode? (bytes[pos]'h0) with
    | none => rw [hm] at h; cases h
    | some m0 =>
      rw [hm] at h; cases h
      refine ⟨?_, by omega⟩
      unfold matchFieldMode
      rw [fieldMode_ofCode?_roundtrip _ m hm]
      exact matchU8_of_eq bytes pos h0 _ rfl

private theorem decodeConstructorFast_matches (bytes : ByteArray) (pos pos' : Nat) (c : Constructor)
    (h : decodeConstructorFast bytes pos = .ok c pos') :
    matchConstructor bytes pos c = pos' + 1 ∧ pos' ≤ bytes.size := by
  unfold decodeConstructorFast at h
  split at h; rotate_left; · cases h
  next h0 =>
    dsimp only at h
    split at h; · cases h
    next hfl =>
      cases h1 : readTag0 bytes (pos + 1) with | mk lvls c1 =>
      rw [h1] at h; dsimp only at h; split at h; · cases h
      next hc1 =>
      cases h2 : readTag0 bytes c1 with | mk cidx c2 =>
      rw [h2] at h; dsimp only at h; split at h; · cases h
      next hc2 =>
      cases h3 : readTag0 bytes c2 with | mk params c3 =>
      rw [h3] at h; dsimp only at h; split at h; · cases h
      next hc3 =>
      cases h4 : readTag0 bytes c3 with | mk fields c4 =>
      rw [h4] at h; dsimp only at h; split at h; · cases h
      next hc4 =>
      have ht1 := readTag0_matches bytes (pos + 1) lvls c1 h1 (by intro hz; simp [hz] at hc1)
      have ht2 := readTag0_matches bytes c1 cidx c2 h2 (by intro hz; simp [hz] at hc2)
      have ht3 := readTag0_matches bytes c2 params c3 h3 (by intro hz; simp [hz] at hc3)
      have ht4 := readTag0_matches bytes c3 fields c4 h4 (by intro hz; simp [hz] at hc4)
      split at h
      · next hlisted =>
        split at h; · cases h
        cases h5 : decodeArrayLoop decodeFieldModeElem bytes c4 fields.toNat (Array.emptyWithCapacity fields.toNat) with
        | err => rw [h5] at h; cases h
        | ok ms c5 =>
          rw [h5] at h; dsimp only at h
          cases hfm : FieldModes.listed? (n := fields.toNat) ms with
          | none => rw [hfm] at h; cases h
          | some fm =>
            rw [hfm] at h; dsimp only at h
            cases h6 : decodeExprElem bytes c5 with
            | err => rw [h6] at h; cases h
            | ok typ c6 =>
              rw [h6] at h; cases h
              have hd := decodeArrayLoop_matches_empty decodeFieldModeElem matchFieldMode bytes
                (fun p a p' hm => decodeFieldModeElem_matches bytes p p' a hm)
                fields.toNat c4 c5 _ ms (by simp) ht4.2.1 h5
              have ⟨hm6, hle6⟩ := decodeExprElem_matches bytes c5 pos' typ h6
              have hFmProps : fm.isInherited = false ∧ fm.toArray = ms := by
                unfold FieldModes.listed? at hfm
                split at hfm
                · split at hfm
                  · cases hfm; exact ⟨rfl, rfl⟩
                  · cases hfm
                · cases hfm
              have hPack : packConstructorFlags { isUnsafe := (bytes[pos]'h0 &&& 1) == 1, lvls, cidx, params, fields, fieldModes := fm, typ } =
                  bytes[pos]'h0 := by
                unfold packConstructorFlags
                rw [hFmProps.1]
                have hlt : (bytes[pos]'h0).toNat < 4 := by change ¬ (3 < (bytes[pos]'h0).toNat) at hfl; omega
                have h4 : ∀ x : Fin 4,
                    let y := UInt8.ofNat x.val
                    (y &&& 2 == 2) = true →
                    (if (y &&& 1 == 1) = true then (1 : UInt8) else 0) ||| (if !false = true then 2 else 0) = y := by decide
                have hx := h4 ⟨(bytes[pos]'h0).toNat, hlt⟩
                dsimp only at hx; rw [UInt8.ofNat_toNat] at hx; exact hx hlisted
              refine ⟨?_, hle6⟩
              unfold matchConstructor
              rw [hPack, matchU8_of_eq bytes pos h0 _ rfl, seqM_succ,
                ht1.2.2, seqM_succ, ht2.2.2, seqM_succ, ht3.2.2, seqM_succ, ht4.2.2, seqM_succ,
                hFmProps.2, hd.2.2, seqM_succ, hm6]
      · next hlisted =>
        cases h6 : decodeExprElem bytes c4 with
        | err => rw [h6] at h; cases h
        | ok typ c6 =>
          rw [h6] at h; cases h
          have ⟨hm6, hle6⟩ := decodeExprElem_matches bytes c4 pos' typ h6
          have hPack : packConstructorFlags { isUnsafe := (bytes[pos]'h0 &&& 1) == 1, lvls, cidx, params, fields, fieldModes := .inherited, typ } =
              bytes[pos]'h0 := by
            unfold packConstructorFlags
            have hlt : (bytes[pos]'h0).toNat < 4 := by change ¬ (3 < (bytes[pos]'h0).toNat) at hfl; omega
            have h4 : ∀ x : Fin 4,
                let y := UInt8.ofNat x.val
                ¬ (y &&& 2 == 2) = true →
                (if (y &&& 1 == 1) = true then (1 : UInt8) else 0) ||| (if !true = true then 2 else 0) = y := by decide
            have hx := h4 ⟨(bytes[pos]'h0).toNat, hlt⟩
            dsimp only at hx; rw [UInt8.ofNat_toNat] at hx; exact hx hlisted
          refine ⟨?_, hle6⟩
          unfold matchConstructor
          rw [hPack, matchU8_of_eq bytes pos h0 _ rfl, seqM_succ,
            ht1.2.2, seqM_succ, ht2.2.2, seqM_succ, ht3.2.2, seqM_succ, ht4.2.2, seqM_succ]
          simp only [FieldModes.toArray]
          have hEmp : matchArrayLoop matchFieldMode bytes #[] 0 c4 = c4 + 1 := by
            unfold matchArrayLoop; simp [ht4.2.1]
          rw [hEmp, seqM_succ, hm6]

private theorem decodeInductiveFast_matches (bytes : ByteArray) (pos pos' : Nat) (i : Inductive)
    (h : decodeInductiveFast bytes pos = .ok i pos') :
    matchInductive bytes pos i = pos' + 1 ∧ pos' ≤ bytes.size := by
  unfold decodeInductiveFast at h
  split at h; rotate_left; · cases h
  next h0 =>
    dsimp only at h
    split at h; · cases h
    next hb =>
      cases h1 : readTag0 bytes (pos + 1) with | mk lvls c1 =>
      rw [h1] at h; dsimp only at h; split at h; · cases h
      next hc1 =>
      cases h2 : readTag0 bytes c1 with | mk params c2 =>
      rw [h2] at h; dsimp only at h; split at h; · cases h
      next hc2 =>
      cases h3 : readTag0 bytes c2 with | mk indices c3 =>
      rw [h3] at h; dsimp only at h; split at h; · cases h
      next hc3 =>
      cases h4 : decodeExprElem bytes c3 with
      | err => rw [h4] at h; cases h
      | ok typ c4 =>
        rw [h4] at h; dsimp only at h
        cases h5 : readTag0 bytes c4 with | mk numCtors64 c5 =>
        rw [h5] at h; dsimp only at h; split at h; · cases h
        next hc5 =>
        split at h; · cases h
        cases h6 : decodeArrayLoop decodeConstructorFast bytes c5 numCtors64.toNat
            (if numCtors64.toNat == 0 then #[] else Array.emptyWithCapacity numCtors64.toNat) with
        | err => rw [h6] at h; cases h
        | ok ctors cur =>
          rw [h6] at h; cases h
          have ht1 := readTag0_matches bytes (pos + 1) lvls c1 h1 (by intro hz; simp [hz] at hc1)
          have ht2 := readTag0_matches bytes c1 params c2 h2 (by intro hz; simp [hz] at hc2)
          have ht3 := readTag0_matches bytes c2 indices c3 h3 (by intro hz; simp [hz] at hc3)
          have ⟨hm4, _⟩ := decodeExprElem_matches bytes c3 c4 typ h4
          have ht5 := readTag0_matches bytes c4 numCtors64 c5 h5 (by intro hz; simp [hz] at hc5)
          have hInitSz : (if numCtors64.toNat == 0 then (#[] : Array Constructor) else Array.emptyWithCapacity numCtors64.toNat).size = 0 := by
            split <;> simp
          have hd := decodeArrayLoop_matches_empty decodeConstructorFast matchConstructor bytes
            (fun p a p' hm => decodeConstructorFast_matches bytes p p' a hm)
            numCtors64.toNat c5 pos' _ ctors hInitSz ht5.2.1 h6
          refine ⟨?_, hd.2.1⟩
          unfold matchInductive
          rw [packBools1_unpack _ hb, matchU8_of_eq bytes pos h0 _ rfl, seqM_succ,
            ht1.2.2, seqM_succ, ht2.2.2, seqM_succ, ht3.2.2, seqM_succ, hm4, seqM_succ,
            hd.1, show numCtors64.toNat.toUInt64 = numCtors64 from UInt64.ofNat_toNat,
            ht5.2.2, seqM_succ, hd.2.2]

private theorem decodeMutConstElem_matches (bytes : ByteArray) (pos pos' : Nat) (m : MutConst)
    (h : decodeMutConstElem bytes pos = .ok m pos') :
    matchMutConst bytes pos m = pos' + 1 ∧ pos' ≤ bytes.size := by
  unfold decodeMutConstElem at h
  split at h; rotate_left; · cases h
  next h0 =>
    cases htag : bytes[pos]'h0 with
    | ofBitVec bv =>
      rw [htag] at h
      split at h
      · have h0eq : bytes[pos]'h0 = 0 := by rw [htag]; assumption
        cases hd : decodeDefinitionFast bytes (pos + 1) with
        | err => rw [hd] at h; cases h
        | ok d c =>
          rw [hd] at h; cases h
          have ⟨hm, hle⟩ := decodeDefinitionFast_matches bytes (pos + 1) pos' d hd
          exact ⟨by unfold matchMutConst; dsimp only; rw [matchU8_of_eq bytes pos h0 0 h0eq, seqM_succ, hm], hle⟩
      · have h1eq : bytes[pos]'h0 = 1 := by rw [htag]; assumption
        cases hi : decodeInductiveFast bytes (pos + 1) with
        | err => rw [hi] at h; cases h
        | ok i c =>
          rw [hi] at h; cases h
          have ⟨hm, hle⟩ := decodeInductiveFast_matches bytes (pos + 1) pos' i hi
          exact ⟨by unfold matchMutConst; dsimp only; rw [matchU8_of_eq bytes pos h0 1 h1eq, seqM_succ, hm], hle⟩
      · have h2eq : bytes[pos]'h0 = 2 := by rw [htag]; assumption
        cases hr : decodeRecursorFast bytes (pos + 1) with
        | err => rw [hr] at h; cases h
        | ok r c =>
          rw [hr] at h; cases h
          have ⟨hm, hle⟩ := decodeRecursorFast_matches bytes (pos + 1) pos' r hr
          exact ⟨by unfold matchMutConst; dsimp only; rw [matchU8_of_eq bytes pos h0 2 h2eq, seqM_succ, hm], hle⟩
      · cases h

private theorem decodeConstantInfoFast_matches (bytes : ByteArray) (pos pos' : Nat) (ci : ConstantInfo)
    (h : decodeConstantInfoFast bytes pos = .ok ci pos') :
    matchConstantInfo bytes pos ci = pos' + 1 ∧ pos' ≤ bytes.size := by
  unfold decodeConstantInfoFast at h
  cases htag : readTag4 bytes pos with
  | mk fl rest =>
    cases rest with
    | mk val cur =>
      rw [htag] at h; dsimp only at h
      split at h; · cases h
      next hne =>
        have ht := readTag4_matches bytes pos fl val cur htag (by intro hz; simp [hz] at hne)
        split at h
        · next hmut =>
          have hfl : fl = Constant.FLAG_MUTS := beq_iff_eq.mp hmut
          rw [hfl] at ht
          split at h; · cases h
          cases hm : decodeArrayLoop decodeMutConstElem bytes cur val.toNat
              (if val.toNat == 0 then #[] else Array.emptyWithCapacity val.toNat) with
          | err => rw [hm] at h; cases h
          | ok ms c =>
            rw [hm] at h; cases h
            have hInitSz : (if val.toNat == 0 then (#[] : Array MutConst) else Array.emptyWithCapacity val.toNat).size = 0 := by
              split <;> simp
            have hd := decodeArrayLoop_matches_empty decodeMutConstElem matchMutConst bytes
              (fun p a p' hm => decodeMutConstElem_matches bytes p p' a hm)
              val.toNat cur pos' _ ms hInitSz ht.2.1 hm
            refine ⟨?_, hd.2.1⟩
            unfold matchConstantInfo; dsimp only
            rw [hd.1, show val.toNat.toUInt64 = val from UInt64.ofNat_toNat, ht.2.2, seqM_succ, hd.2.2]
        · split at h; rotate_left; · cases h
          next hconst =>
            have hfl : fl = Constant.FLAG := beq_iff_eq.mp hconst
            rw [hfl] at ht
            split at h
            · cases hd : decodeDefinitionFast bytes cur with
              | err => rw [hd] at h; cases h
              | ok d c =>
                rw [hd] at h; cases h
                have ⟨hm, hle⟩ := decodeDefinitionFast_matches bytes cur pos' d hd
                exact ⟨by unfold matchConstantInfo; dsimp only; rw [show ConstantInfo.CONST_DEFN = 0 from rfl, ht.2.2, seqM_succ, hm], hle⟩
            · cases hr : decodeRecursorFast bytes cur with
              | err => rw [hr] at h; cases h
              | ok r c =>
                rw [hr] at h; cases h
                have ⟨hm, hle⟩ := decodeRecursorFast_matches bytes cur pos' r hr
                exact ⟨by unfold matchConstantInfo; dsimp only; rw [show ConstantInfo.CONST_RECR = 1 from rfl, ht.2.2, seqM_succ, hm], hle⟩
            · cases ha : decodeAxiomFast bytes cur with
              | err => rw [ha] at h; cases h
              | ok a c =>
                rw [ha] at h; cases h
                have ⟨hm, hle⟩ := decodeAxiomFast_matches bytes cur pos' a ha
                exact ⟨by unfold matchConstantInfo; dsimp only; rw [show ConstantInfo.CONST_AXIO = 2 from rfl, ht.2.2, seqM_succ, hm], hle⟩
            · cases hq : decodeQuotientFast bytes cur with
              | err => rw [hq] at h; cases h
              | ok q c =>
                rw [hq] at h; cases h
                have ⟨hm, hle⟩ := decodeQuotientFast_matches bytes cur pos' q hq
                exact ⟨by unfold matchConstantInfo; dsimp only; rw [show ConstantInfo.CONST_QUOT = 3 from rfl, ht.2.2, seqM_succ, hm], hle⟩
            · cases h1 : readTag0 bytes cur with | mk idx c1 =>
              rw [h1] at h; dsimp only at h; split at h; · cases h
              next hc1 =>
              cases h2 : readTag0 bytes c1 with | mk cidx c2 =>
              rw [h2] at h; dsimp only at h; split at h; · cases h
              next hc2 =>
              cases h3 : decodeAddrElem bytes c2 with
              | err => rw [h3] at h; cases h
              | ok addr c3 =>
                rw [h3] at h; cases h
                have ht1 := readTag0_matches bytes cur idx c1 h1 (by intro hz; simp [hz] at hc1)
                have ht2 := readTag0_matches bytes c1 cidx c2 h2 (by intro hz; simp [hz] at hc2)
                have ⟨hm3, hle3⟩ := decodeAddrElem_matches bytes c2 addr pos' h3
                exact ⟨by unfold matchConstantInfo; dsimp only; rw [show ConstantInfo.CONST_CPRJ = 4 from rfl, ht.2.2, seqM_succ, ht1.2.2, seqM_succ, ht2.2.2, seqM_succ, hm3], hle3⟩
            · cases h1 : readTag0 bytes cur with | mk idx c1 =>
              rw [h1] at h; dsimp only at h; split at h; · cases h
              next hc1 =>
              cases h2 : decodeAddrElem bytes c1 with
              | err => rw [h2] at h; cases h
              | ok addr c2 =>
                rw [h2] at h; cases h
                have ht1 := readTag0_matches bytes cur idx c1 h1 (by intro hz; simp [hz] at hc1)
                have ⟨hm2, hle2⟩ := decodeAddrElem_matches bytes c1 addr pos' h2
                exact ⟨by unfold matchConstantInfo; dsimp only; rw [show ConstantInfo.CONST_RPRJ = 5 from rfl, ht.2.2, seqM_succ, ht1.2.2, seqM_succ, hm2], hle2⟩
            · cases h1 : readTag0 bytes cur with | mk idx c1 =>
              rw [h1] at h; dsimp only at h; split at h; · cases h
              next hc1 =>
              cases h2 : decodeAddrElem bytes c1 with
              | err => rw [h2] at h; cases h
              | ok addr c2 =>
                rw [h2] at h; cases h
                have ht1 := readTag0_matches bytes cur idx c1 h1 (by intro hz; simp [hz] at hc1)
                have ⟨hm2, hle2⟩ := decodeAddrElem_matches bytes c1 addr pos' h2
                exact ⟨by unfold matchConstantInfo; dsimp only; rw [show ConstantInfo.CONST_IPRJ = 6 from rfl, ht.2.2, seqM_succ, ht1.2.2, seqM_succ, hm2], hle2⟩
            · cases h1 : readTag0 bytes cur with | mk idx c1 =>
              rw [h1] at h; dsimp only at h; split at h; · cases h
              next hc1 =>
              cases h2 : decodeAddrElem bytes c1 with
              | err => rw [h2] at h; cases h
              | ok addr c2 =>
                rw [h2] at h; cases h
                have ht1 := readTag0_matches bytes cur idx c1 h1 (by intro hz; simp [hz] at hc1)
                have ⟨hm2, hle2⟩ := decodeAddrElem_matches bytes c1 addr pos' h2
                exact ⟨by unfold matchConstantInfo; dsimp only; rw [show ConstantInfo.CONST_DPRJ = 7 from rfl, ht.2.2, seqM_succ, ht1.2.2, seqM_succ, hm2], hle2⟩
            · cases h

private theorem decodeBinderNodeElem_matches (bytes : ByteArray) (pos pos' : Nat) (bn : BinderNode)
    (h : decodeBinderNodeElem bytes pos = .ok bn pos') :
    matchBinderNode bytes pos bn = pos' + 1 ∧ pos' ≤ bytes.size := by
  unfold decodeBinderNodeElem at h
  split at h; rotate_left; · cases h
  next h0 =>
    dsimp only at h
    split at h
    · next h3 =>
      have hnb : bytes[pos]'h0 = 3 := beq_iff_eq.mp h3
      cases hr : readTag0 bytes (pos + 1) with | mk v nc' =>
      rw [hr] at h; dsimp only at h; split at h; · cases h
      next hne =>
      cases h
      have ht := readTag0_matches bytes (pos + 1) v pos' hr (by intro hz; simp [hz] at hne)
      exact ⟨by unfold matchBinderNode; dsimp only; rw [matchU8_of_eq bytes pos h0 3 hnb, seqM_succ, ht.2.2], ht.2.1⟩
    · cases hm : AllMode.ofCode? ((bytes[pos]'h0) >>> 3) with
      | none => rw [hm] at h; cases h
      | some mode =>
        rw [hm] at h; dsimp only at h
        have hrec := binderNodeByte_reconstruct (bytes[pos]'h0) mode (allMode_ofCode?_roundtrip _ mode hm)
        cases hlow : (bytes[pos]'h0) &&& 7 with
        | ofBitVec bv =>
          rw [hlow] at h hrec
          split at h
          · have h0l : UInt8.ofBitVec bv = 0 := by assumption
            cases h; rw [h0l] at hrec
            exact ⟨by unfold matchBinderNode; dsimp only; rw [hrec]; exact matchU8_of_eq bytes pos h0 _ rfl, by omega⟩
          · have h1l : UInt8.ofBitVec bv = 1 := by assumption
            cases h; rw [h1l] at hrec
            exact ⟨by unfold matchBinderNode; dsimp only; rw [hrec]; exact matchU8_of_eq bytes pos h0 _ rfl, by omega⟩
          · have h2l : UInt8.ofBitVec bv = 2 := by assumption
            rw [h2l] at hrec
            cases hr1 : readTag0 bytes (pos + 1) with | mk pCnt nc1 =>
            rw [hr1] at h; dsimp only at h; split at h; · cases h
            next hne =>
            cases ha : decodeTag0Array bytes nc1 pCnt.toNat with
            | err => rw [ha] at h; cases h
            | ok ps nc2 =>
              rw [ha] at h; cases h
              have ht := readTag0_matches bytes (pos + 1) pCnt nc1 hr1 (by intro hz; simp [hz] at hne)
              have ⟨hsz, hle2, hma⟩ := decodeTag0Array_matches bytes nc1 pCnt.toNat ps pos' ht.2.1 ha
              refine ⟨?_, hle2⟩
              unfold matchBinderNode; dsimp only
              rw [hrec, matchU8_of_eq bytes pos h0 _ rfl, seqM_succ, hsz,
                show pCnt.toNat.toUInt64 = pCnt from UInt64.ofNat_toNat, ht.2.2, seqM_succ, hma]
          · have h4l : UInt8.ofBitVec bv = 4 := by assumption
            cases h; rw [h4l] at hrec
            exact ⟨by unfold matchBinderNode; dsimp only; rw [hrec]; exact matchU8_of_eq bytes pos h0 _ rfl, by omega⟩
          · cases h

private theorem decodeBinderBlockElem_matches (bytes : ByteArray) (pos pos' : Nat) (b : BinderBlock)
    (h : decodeBinderBlockElem bytes pos = .ok b pos') :
    matchBinderBlock bytes pos b = pos' + 1 ∧ pos' ≤ bytes.size := by
  unfold decodeBinderBlockElem at h
  split at h; rotate_left; · cases h
  next h0 =>
    dsimp only at h
    split at h; · cases h
    next hb =>
      cases h1 : readTag0 bytes (pos + 1) with | mk idx c1 =>
      rw [h1] at h; dsimp only at h; split at h; · cases h
      next hc1 =>
      cases h2 : readTag0 bytes c1 with | mk variant c2 =>
      rw [h2] at h; dsimp only at h; split at h; · cases h
      next hc2 =>
      cases h3 : readTag0 bytes c2 with | mk nNodes64 c3 =>
      rw [h3] at h; dsimp only at h; split at h; · cases h
      next hc3 =>
      split at h; · cases h
      cases h4 : decodeArrayLoop decodeBinderNodeElem bytes c3 nNodes64.toNat
          (if nNodes64.toNat == 0 then #[] else Array.emptyWithCapacity nNodes64.toNat) with
      | err => rw [h4] at h; cases h
      | ok nodes nc =>
        rw [h4] at h; cases h
        have ht1 := readTag0_matches bytes (pos + 1) idx c1 h1 (by intro hz; simp [hz] at hc1)
        have ht2 := readTag0_matches bytes c1 variant c2 h2 (by intro hz; simp [hz] at hc2)
        have ht3 := readTag0_matches bytes c2 nNodes64 c3 h3 (by intro hz; simp [hz] at hc3)
        have hInitSz : (if nNodes64.toNat == 0 then (#[] : Array BinderNode) else Array.emptyWithCapacity nNodes64.toNat).size = 0 := by
          split <;> simp
        have hd := decodeArrayLoop_matches_empty decodeBinderNodeElem matchBinderNode bytes
          (fun p a p' hm => decodeBinderNodeElem_matches bytes p p' a hm)
          nNodes64.toNat c3 pos' _ nodes hInitSz ht3.2.1 h4
        have hEqB : (if (bytes[pos]'h0 == 1) = true then (1 : UInt8) else 0) = bytes[pos]'h0 :=
          u8_bool_eq _ hb
        refine ⟨?_, hd.2.1⟩
        unfold matchBinderBlock
        rw [hEqB, matchU8_of_eq bytes pos h0 _ rfl, seqM_succ, ht1.2.2, seqM_succ,
          ht2.2.2, seqM_succ, hd.1, show nNodes64.toNat.toUInt64 = nNodes64 from UInt64.ofNat_toNat,
          ht3.2.2, seqM_succ, hd.2.2]

private theorem decodeBindersFast_matches (bytes : ByteArray) (pos pos' : Nat) (blocks : Array BinderBlock)
    (h : decodeBindersFast bytes pos = .ok blocks pos') :
    matchBinders bytes pos blocks = pos' + 1 ∧ pos' ≤ bytes.size := by
  unfold decodeBindersFast at h
  cases h0 : readTag0 bytes pos with | mk nBlocks64 c0 =>
  rw [h0] at h; dsimp only at h; split at h; · cases h
  next hc0 =>
  have ht0 := readTag0_matches bytes pos nBlocks64 c0 h0 (by intro hz; simp [hz] at hc0)
  split at h
  · next hzero =>
    cases h; have hz : nBlocks64 = 0 := beq_iff_eq.mp hzero; subst hz
    refine ⟨?_, ht0.2.1⟩
    unfold matchBinders
    rw [Array.size_empty, show (0 : Nat).toUInt64 = 0 from rfl, ht0.2.2, seqM_succ]
    unfold matchArrayLoop; simp [ht0.2.1]
  · split at h; · cases h
    have hd := decodeArrayLoop_matches_empty decodeBinderBlockElem matchBinderBlock bytes
      (fun p a p' hm => decodeBinderBlockElem_matches bytes p p' a hm)
      nBlocks64.toNat c0 pos' (Array.emptyWithCapacity nBlocks64.toNat) blocks (by simp) ht0.2.1 h
    refine ⟨?_, hd.2.1⟩
    unfold matchBinders
    rw [hd.1, show nBlocks64.toNat.toUInt64 = nBlocks64 from UInt64.ofNat_toNat,
      ht0.2.2, seqM_succ, hd.2.2]

private theorem decodeUnivsLoop_matches (bytes : ByteArray) :
    ∀ (k pos budget pos' : Nat) (acc arr : Array Univ),
      pos ≤ bytes.size →
      decodeUnivsLoop bytes pos budget k acc = .ok arr pos' →
      arr.size = acc.size + k ∧ pos' ≤ bytes.size ∧
      (∀ (j : Nat) (hj : j < acc.size) (harr : j < arr.size), arr[j]'harr = acc[j]'hj) ∧
      matchArrayLoop matchUniv bytes arr acc.size pos = pos' + 1 ∧
      ((arr.toList.drop acc.size).map Univ.nodeCount).sum ≤ budget := by
  intro k
  induction k with
  | zero =>
    intro pos budget pos' acc arr hle h
    unfold decodeUnivsLoop at h; cases h
    have hdrop : acc.toList.drop acc.size = [] := List.drop_eq_nil_of_le (by simp)
    refine ⟨by omega, hle, fun _ _ _ => rfl, ?_, by rw [hdrop]; simp⟩
    unfold matchArrayLoop; simp [hle]
  | succ k ih =>
    intro pos budget pos' acc arr hle h
    unfold decodeUnivsLoop at h
    cases h1 : decodeUnivFast bytes pos budget (bytes.size - pos + 1) with
    | err => rw [h1] at h; cases h
    | ok u cur' rem' =>
      rw [h1] at h
      have ⟨hle1, hm1, hnc1⟩ := decodeUnivFast_matches bytes (bytes.size - pos + 1) pos budget u cur' rem' h1
      have ⟨hsz, hle', hpre, hloop, hsum⟩ := ih cur' rem' pos' (acc.push u) arr hle1 h
      have hsz' : arr.size = acc.size + (k + 1) := by simp only [Array.size_push] at hsz; omega
      have hAt : arr[acc.size]'(by omega) = u := by
        have hp := hpre acc.size (by simp) (by omega)
        simpa [Array.getElem_push_eq] using hp
      have hdrop : arr.toList.drop acc.size = u :: arr.toList.drop (acc.size + 1) := by
        have hltL : acc.size < arr.toList.length := by simp; omega
        rw [← List.getElem_cons_drop hltL]; congr 1
      refine ⟨hsz', hle', fun j hj harr => ?_, ?_, ?_⟩
      · have hp := hpre j (by simp; omega) harr; simpa [Array.getElem_push_lt hj] using hp
      · unfold matchArrayLoop
        have hlt : acc.size < arr.size := by omega
        simp only [hlt, ↓reduceDIte, hAt, hm1, seqM_succ]
        simpa [Array.size_push] using hloop
      · rw [hdrop, List.map_cons, List.sum_cons]
        simp only [Array.size_push] at hsum; omega

private theorem decodeUnivsLoop_matches_empty (bytes : ByteArray)
    (k pos budget pos' : Nat) (acc arr : Array Univ) (hacc : acc.size = 0)
    (hle : pos ≤ bytes.size) (h : decodeUnivsLoop bytes pos budget k acc = .ok arr pos') :
    arr.size = k ∧ pos' ≤ bytes.size ∧ matchArrayLoop matchUniv bytes arr 0 pos = pos' + 1 ∧
    (arr.toList.map Univ.nodeCount).sum ≤ budget := by
  have hd := decodeUnivsLoop_matches bytes k pos budget pos' acc arr hle h
  have h1 := hd.1; rw [hacc, Nat.zero_add] at h1
  have h3 := hd.2.2.2.1; rw [hacc] at h3
  have h4 := hd.2.2.2.2; rw [hacc, List.drop_zero] at h4
  exact ⟨h1, hd.2.1, h3, h4⟩

private theorem decodeConstantFast_matches (maxUnivNodes : Nat) (bytes : ByteArray) (c : Constant)
    (h : decodeConstantFast maxUnivNodes bytes = some c) :
    serConstantMatches c bytes = true ∧ univNodesFast c.univs ≤ maxUnivNodes := by
  unfold decodeConstantFast at h
  cases h1 : decodeConstantInfoFast bytes 0 with
  | err => rw [h1] at h; cases h
  | ok info c1 =>
    rw [h1] at h; dsimp only at h
    have ⟨hm1, _⟩ := decodeConstantInfoFast_matches bytes 0 c1 info h1
    cases h2 : readTag0 bytes c1 with | mk nSh64 c2 =>
    rw [h2] at h; dsimp only at h; split at h; · cases h
    next hc2 =>
    split at h; · cases h
    have ht2 := readTag0_matches bytes c1 nSh64 c2 h2 (by intro hz; simp [hz] at hc2)
    cases h3 : decodeArrayLoop decodeExprElem bytes c2 nSh64.toNat
        (if nSh64.toNat == 0 then #[] else Array.emptyWithCapacity nSh64.toNat) with
    | err => rw [h3] at h; cases h
    | ok sharing c2' =>
      rw [h3] at h; dsimp only at h
      have hShInit : (if nSh64.toNat == 0 then (#[] : Array Expr) else Array.emptyWithCapacity nSh64.toNat).size = 0 := by
        split <;> simp
      have hd3 := decodeArrayLoop_matches_empty decodeExprElem matchExpr bytes
        (fun p a p' hm => decodeExprElem_matches bytes p p' a hm) nSh64.toNat c2 c2' _ sharing hShInit ht2.2.1 h3
      cases h4 : readTag0 bytes c2' with | mk nRf64 c3 =>
      rw [h4] at h; dsimp only at h; split at h; · cases h
      next hc3 =>
      split at h; · cases h
      have ht4 := readTag0_matches bytes c2' nRf64 c3 h4 (by intro hz; simp [hz] at hc3)
      cases h5 : decodeArrayLoop decodeAddrElem bytes c3 nRf64.toNat
          (if nRf64.toNat == 0 then #[] else Array.emptyWithCapacity nRf64.toNat) with
      | err => rw [h5] at h; cases h
      | ok refs c3' =>
        rw [h5] at h; dsimp only at h
        have hRfInit : (if nRf64.toNat == 0 then (#[] : Array Address) else Array.emptyWithCapacity nRf64.toNat).size = 0 := by
          split <;> simp
        have hd5 := decodeArrayLoop_matches_empty decodeAddrElem matchAddr bytes
          (fun p a p' hm => decodeAddrElem_matches bytes p a p' hm) nRf64.toNat c3 c3' _ refs hRfInit ht4.2.1 h5
        cases h6 : readTag0 bytes c3' with | mk nUn64 c4 =>
        rw [h6] at h; dsimp only at h; split at h; · cases h
        next hc4 =>
        split at h; · cases h
        have ht6 := readTag0_matches bytes c3' nUn64 c4 h6 (by intro hz; simp [hz] at hc4)
        cases h7 : decodeUnivsLoop bytes c4 maxUnivNodes nUn64.toNat
            (if nUn64.toNat == 0 then #[] else Array.emptyWithCapacity nUn64.toNat) with
        | err => rw [h7] at h; cases h
        | ok univs c4' =>
          rw [h7] at h; dsimp only at h
          have hUnInit : (if nUn64.toNat == 0 then (#[] : Array Univ) else Array.emptyWithCapacity nUn64.toNat).size = 0 := by
            split <;> simp
          have hd7 := decodeUnivsLoop_matches_empty bytes nUn64.toNat c4 maxUnivNodes c4' _ univs hUnInit ht6.2.1 h7
          cases h8 : decodeBindersFast bytes c4' with
          | err => rw [h8] at h; cases h
          | ok binders cEnd =>
            rw [h8] at h; dsimp only at h
            split at h; · cases h
            next hend =>
              have hcEnd : cEnd = bytes.size := by
                have hnot : ¬ cEnd ≠ bytes.size := by simpa [bne_iff_ne] using hend
                exact Classical.not_not.mp hnot
              cases h
              have ⟨hm8, _⟩ := decodeBindersFast_matches bytes c4' cEnd binders h8
              refine ⟨?_, ?_⟩
              · unfold serConstantMatches matchConstant
                rw [hm1, seqM_succ, hd3.1, show nSh64.toNat.toUInt64 = nSh64 from UInt64.ofNat_toNat,
                  ht2.2.2, seqM_succ, hd3.2.2, seqM_succ,
                  hd5.1, show nRf64.toNat.toUInt64 = nRf64 from UInt64.ofNat_toNat,
                  ht4.2.2, seqM_succ, hd5.2.2, seqM_succ,
                  hd7.1, show nUn64.toNat.toUInt64 = nUn64 from UInt64.ofNat_toNat,
                  ht6.2.2, seqM_succ, hd7.2.2.1, seqM_succ, hm8, hcEnd, beq_self_eq_true]
              · rw [univNodesFast_eq]; unfold Bounded.univNodes
                simpa using hd7.2.2.2

/-- Single-pass certified theorem: if `decodeConstantFast` accepts `bytes` with
canonical binders/modes and within byte/UInt64 limits, then
`Ixon.Canonical.deConstant maxBytes maxUnivNodes bytes = .ok c` — with zero
second-pass re-serialization or streaming match at runtime. -/
private theorem canonical_deConstant_of_decodeFast (maxBytes maxUnivNodes : Nat)
    (bytes : ByteArray) (c : Constant)
    (hb : bytes.size ≤ maxBytes) (hsz : bytes.size < UInt64.size)
    (hd : decodeConstantFast maxUnivNodes bytes = some c)
    (hbc : c.bindersCanonical = true) (hmc : c.modesCanonical = true) :
    Ixon.Canonical.deConstant maxBytes maxUnivNodes bytes = .ok c := by
  have ⟨hm, hu⟩ := decodeConstantFast_matches maxUnivNodes bytes c hd
  exact canonical_deConstant_of_matches maxBytes maxUnivNodes bytes c hb hsz hu hbc hmc hm

/-! ## Part 4: Certified Single-Pass Fast Canonical Entry Point -/

/-- Single-pass certified canonical Ixon v5 constant decoder, proved directly
against `Ixon.Canonical.deConstant` (zero second-pass re-serialization or byte
re-walk; falls back to `Ixon.Canonical.deConstant` on any failure so error
diagnostics are bit-for-bit preserved). -/
def deConstantFast (maxBytes maxUnivNodes : Nat) (bytes : ByteArray) :
    Except String { c : Constant // Ixon.Canonical.deConstant maxBytes maxUnivNodes bytes = .ok c } :=
  let fallback (_ : Unit) :
      Except String { c : Constant // Ixon.Canonical.deConstant maxBytes maxUnivNodes bytes = .ok c } :=
    match Ixon.Canonical.deConstant maxBytes maxUnivNodes bytes,
          (rfl : Ixon.Canonical.deConstant maxBytes maxUnivNodes bytes = _) with
    | .ok c, h => .ok ⟨c, h.symm⟩
    | .error e, _ => .error e
  if hb : bytes.size ≤ maxBytes then
    if hsz : bytes.size < UInt64.size then
      match hd : decodeConstantFast maxUnivNodes bytes with
      | some c =>
        if hbc : c.bindersCanonical = true then
          if hmc : c.modesCanonical = true then
            .ok ⟨c, canonical_deConstant_of_decodeFast maxBytes maxUnivNodes bytes c hb hsz hd hbc hmc⟩
          else fallback ()
        else fallback ()
      | none => fallback ()
    else fallback ()
  else fallback ()

end Ix.KernelCheck.FastCanonical

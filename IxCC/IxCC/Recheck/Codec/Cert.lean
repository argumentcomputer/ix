import IxCC.Recheck.Codec.Prim
import IxCC.Recheck.Json

/-! # Binary codec for the plain replay certificate

The on-disk form of `Recheck.Cert` (route `plain`), built from the primitives of
`Codec/Prim.lean`. Sums are a one-byte tag then the fields in declaration order; structures are
their fields in declaration order; maps are their `toList` entries; a primitive, word, array or
limb operation is its index in the operation list the text reader searches (`Src.PrimOp.all`,
`wordOps`, `Src.ArrayOp.all`, `Src.LimbOp.all`); a register is its index in `CertJson.gprs`.

The decoder refuses everything the text reader `CertJson.cert?` refuses: keys above
`CertJson.maxNatMapKey` wherever the text reader reads a key, a `proof` relevance or field class
at `.never`, shrink, inline, P9 and post-P8 certificates their checkers refuse, shrink
parameters out of bounds, more than `CertJson.maxMidSteps` middle-end steps and an allocation
of more than `CertJson.maxAllocSlots` slots. It is narrower on one point: a natural must be
below `natBound` (the text reader takes any JSON number). -/

set_option autoImplicit false

namespace IxCC.Recheck.Codec

/-! ## Shared pieces -/

/-- A natural the text reader reads as a key (`CertJson.natKey?`). -/
def getKey : Dec Nat := fun bs => do
  let (k, bs) ← getNat bs
  if k ≤ CertJson.maxNatMapKey then pure (k, bs) else none


def putIdx {α : Type} [BEq α] (xs : List α) (a : α) : List UInt8 := putNat (xs.idxOf a)

/-- An element of `xs` by its index. -/
def getIdx {α : Type} (xs : List α) : Dec α := fun bs => do
  let (i, bs) ← getNat bs
  let a ← xs[i]?
  pure (a, bs)

def putNats (ns : List Nat) : List UInt8 := putList putNat ns

def getNats : Dec (List Nat) := getList getNat

/-! ## Relevance -/

def putPropWhen : Src.PropWhen → List UInt8
  | .never => [0]
  | .allZero ps => 1 :: putNats ps

def getPropWhen : Dec Src.PropWhen
  | 0 :: r => some (.never, r)
  | 1 :: r => (getNats r).map fun (ps, r) => (.allZero ps, r)
  | _ => none

/-- A `proof` class at a `PropWhen` other than `.never`. -/
def getProofWhen : Dec Src.PropWhen := fun bs => do
  let (w, bs) ← getPropWhen bs
  if w == .never then none else pure (w, bs)

def putRel : Src.Rel → List UInt8
  | .rel => [0]
  | .type => [1]
  | .proof w => 2 :: putPropWhen w

def getRel : Dec Src.Rel
  | 0 :: r => some (.rel, r)
  | 1 :: r => some (.type, r)
  | 2 :: r => (getProofWhen r).map fun (w, r) => (.proof w, r)
  | _ => none

def putFieldClass : Src.Relevance.FieldClass → List UInt8
  | .keep => [0]
  | .type => [1]
  | .proof w => 2 :: putPropWhen w

def getFieldClass : Dec Src.Relevance.FieldClass
  | 0 :: r => some (.keep, r)
  | 1 :: r => some (.type, r)
  | 2 :: r => (getProofWhen r).map fun (w, r) => (.proof w, r)
  | _ => none

def putTermKey : Src.TermKey → List UInt8
  | .value c => 0 :: putNat c
  | .eqn c => 1 :: putNat c
  | .rule r j => 2 :: (putNat r ++ putNat j)

def getTermKey : Dec Src.TermKey
  | 0 :: r => (getKey r).map fun (c, r) => (.value c, r)
  | 1 :: r => (getKey r).map fun (c, r) => (.eqn c, r)
  | 2 :: r => do
    let (a, r) ← getKey r
    let (b, r) ← getKey r
    pure (.rule a b, r)
  | _ => none

def putAnnTag : Src.Relevance.Tag → List UInt8
  | .lam r w => 0 :: (putRel r ++ putPropWhen w)
  | .arg r => 1 :: putRel r
  | .letE r => 2 :: putRel r

def getAnnTag : Dec Src.Relevance.Tag
  | 0 :: r => do
    let (rl, r) ← getRel r
    let (w, r) ← getPropWhen r
    pure (.lam rl w, r)
  | 1 :: r => (getRel r).map fun (rl, r) => (.arg rl, r)
  | 2 :: r => (getRel r).map fun (rl, r) => (.letE rl, r)
  | _ => none

def putConstRel (e : Nat × Src.Relevance.ConstRel) : List UInt8 :=
  putNat e.1 ++ putRel e.2.result ++ putList putRel e.2.params

def getConstRel : Dec (Nat × Src.Relevance.ConstRel) := fun bs => do
  let (c, bs) ← getKey bs
  let (result, bs) ← getRel bs
  let (params, bs) ← getList getRel bs
  pure ((c, { result, params }), bs)

def putCtorRel (e : Nat × Src.Relevance.CtorRel) : List UInt8 :=
  putNat e.1 ++ putList putFieldClass e.2.fields

def getCtorRel : Dec (Nat × Src.Relevance.CtorRel) := fun bs => do
  let (c, bs) ← getKey bs
  let (fields, bs) ← getList getFieldClass bs
  pure ((c, { fields }), bs)

def putAnn (a : Src.Relevance.Ann) : List UInt8 :=
  putList putConstRel a.consts.toList ++ putList putCtorRel a.ctors.toList ++
    putList (putPair putTermKey (putList putAnnTag)) a.nodes

def getAnn : Dec Src.Relevance.Ann := fun bs => do
  let (consts, bs) ← getList getConstRel bs
  let (ctors, bs) ← getList getCtorRel bs
  let (nodes, bs) ← getList (getPair getTermKey (getList getAnnTag)) bs
  pure ({ consts := Src.NatMap.ofList consts, ctors := Src.NatMap.ofList ctors, nodes }, bs)

/-! ## The table -/

/-- The word operations the text reader names, in its search order. -/
def wordOps : List (Src.Width × Src.WordOp) :=
  Src.Width.all.flatMap fun w => (Src.WordOp.allOfWidth w).map (w, ·)

def putEntry : Src.Table.Entry → List UInt8
  | .prim op => 0 :: putIdx Src.PrimOp.all op
  | .word w op thm => 1 :: (putIdx wordOps (w, op) ++ putNat thm)
  | .array op thm => 2 :: (putIdx Src.ArrayOp.all op ++ putNat thm)
  | .limb op thm => 3 :: (putIdx Src.LimbOp.all op ++ putNat thm)
  | .csimp g thm => 4 :: (putNat g ++ putNat thm)
  | .eqn thm => 5 :: putNat thm
  | .case => [6]

def getEntry : Dec Src.Table.Entry
  | 0 :: r => (getIdx Src.PrimOp.all r).map fun (op, r) => (.prim op, r)
  | 1 :: r => do
    let ((w, op), r) ← getIdx wordOps r
    let (thm, r) ← getKey r
    pure (.word w op thm, r)
  | 2 :: r => do
    let (op, r) ← getIdx Src.ArrayOp.all r
    let (thm, r) ← getKey r
    pure (.array op thm, r)
  | 3 :: r => do
    let (op, r) ← getIdx Src.LimbOp.all r
    let (thm, r) ← getKey r
    pure (.limb op thm, r)
  | 4 :: r => do
    let (g, r) ← getKey r
    let (thm, r) ← getKey r
    pure (.csimp g thm, r)
  | 5 :: r => (getKey r).map fun (thm, r) => (.eqn thm, r)
  | 6 :: r => some (.case, r)
  | _ => none

def putGuessEntry (g : Src.GuessEntry) : List UInt8 :=
  putNat g.checker ++ putNat g.arity ++ putNat g.thm ++ putOption putNat g.comp?

def getGuessEntry : Dec Src.GuessEntry := fun bs => do
  let (checker, bs) ← getKey bs
  let (arity, bs) ← getKey bs
  let (thm, bs) ← getKey bs
  let (comp?, bs) ← getOption getKey bs
  pure ({ checker, arity, thm, comp? }, bs)

def putTable (t : Src.Table.TableCert) : List UInt8 :=
  putList (putPair putNat putEntry) t.resolve ++ putNats t.recKind ++
    putList (putPair putNat putNat) t.lazy ++ putNats t.inline ++ putNats t.opaqueByValue ++
    putList (putPair putNat putGuessEntry) t.guess

def getTable : Dec Src.Table.TableCert := fun bs => do
  let (resolve, bs) ← getList (getPair getKey getEntry) bs
  let (recKind, bs) ← getList getKey bs
  let (lazy, bs) ← getList (getPair getKey getKey) bs
  let (inline, bs) ← getList getKey bs
  let (opaqueByValue, bs) ← getList getKey bs
  let (guess, bs) ← getList (getPair getKey getGuessEntry) bs
  pure ({ resolve, recKind, lazy, inline, opaqueByValue, guess }, bs)

/-! ## The middle end -/

def getShrink : Dec Anf.Shrink.Cert := fun bs => do
  let (c, bs) ← getNats bs
  if Anf.Shrink.checkCert c then pure (c, bs) else none

def putRound (r : Anf.Inline.Round) : List UInt8 := putList (putPair putNat putNats) r

def getRound : Dec Anf.Inline.Round := fun bs => do
  let (rd, bs) ← getList (getPair getKey (getList getKey)) bs
  if Anf.Inline.checkCert rd then pure (rd, bs) else none

def putDecision (d : Anf.Specialize.Decision) : List UInt8 :=
  putNat d.caller ++ putNat d.callee ++ putList putBool d.mask

def getDecision : Dec Anf.Specialize.Decision := fun bs => do
  let (caller, bs) ← getKey bs
  let (callee, bs) ← getKey bs
  let (mask, bs) ← getList getBool bs
  pure ({ caller, callee, mask }, bs)

def putStep : Anf.Pipeline.Step → List UInt8
  | .shrink c => 0 :: putNats c
  | .inline r => 1 :: putRound r
  | .specialize c => 2 :: (putNat c.inv ++ putList putDecision c.decisions)
  | .prune => [3]

def getStep : Dec Anf.Pipeline.Step
  | 0 :: r => (getShrink r).map fun (c, r) => (.shrink c, r)
  | 1 :: r => (getRound r).map fun (rd, r) => (.inline rd, r)
  | 2 :: r => do
    let (inv, r) ← getNat r
    let (decisions, r) ← getList getDecision r
    pure (.specialize { inv, decisions }, r)
  | 3 :: r => some (.prune, r)
  | _ => none

def putAbs (a : Anf.Defun.Narrow.Abs) : List UInt8 := putOption putNats a

def getAbs : Dec Anf.Defun.Narrow.Abs := getOption (getList getKey)

def putNarrow (c : Anf.Defun.Narrow.Cert) : List UInt8 :=
  putNat c.maxArms ++ putList (putPair putNat (putList putAbs)) c.params ++
    putList (putPair putNat putAbs) c.rets ++ putList (putPair putNat (putList putAbs)) c.fields ++
    putList (putPair putNat (putList (putList putAbs))) c.joins ++
    putList (putPair putNat (putList putAbs)) c.siteRets

def getNarrow : Dec Anf.Defun.Narrow.Cert := fun bs => do
  let (maxArms, bs) ← getNat bs
  let (params, bs) ← getList (getPair getKey (getList getAbs)) bs
  let (rets, bs) ← getList (getPair getKey getAbs) bs
  let (fields, bs) ← getList (getPair getKey (getList getAbs)) bs
  let (joins, bs) ← getList (getPair getKey (getList (getList getAbs))) bs
  let (siteRets, bs) ← getList (getPair getKey (getList getAbs)) bs
  let c : Anf.Defun.Narrow.Cert := { maxArms, params, rets, fields, joins, siteRets }
  if Anf.Defun.Narrow.checkCert c then pure (c, bs) else none

def putPostStep : Anf.Pipeline.PostStep → List UInt8
  | .shrink c => 0 :: putNats c
  | .inline r => 1 :: putRound r
  | .prune => [2]
  | .narrow c => 3 :: putNarrow c
  | .deadParam => [4]

def getPostStep : Dec Anf.Pipeline.PostStep
  | 0 :: r => (getShrink r).map fun (c, r) => (.shrink c, r)
  | 1 :: r => (getRound r).map fun (rd, r) => (.inline rd, r)
  | 2 :: r => some (.prune, r)
  | 3 :: r => (getNarrow r).map fun (c, r) => (.narrow c, r)
  | 4 :: r => some (.deadParam, r)
  | _ => none

def putParams (p : Anf.Shrink.Params) : List UInt8 := putNat p.caseOfCase ++ putNat p.smallJoin

def getParams : Dec Anf.Shrink.Params := fun bs => do
  let (caseOfCase, bs) ← getNat bs
  let (smallJoin, bs) ← getNat bs
  pure ({ caseOfCase, smallJoin }, bs)

def putPostCert (pc : Anf.Pipeline.PostCert) : List UInt8 :=
  putNat pc.baseSize ++ putParams pc.shrink ++ putList putPostStep pc.steps

def getPostCert : Dec Anf.Pipeline.PostCert := fun bs => do
  let (baseSize, bs) ← getKey bs
  let (shrink, bs) ← getParams bs
  let (steps, bs) ← getList getPostStep bs
  let pc : Anf.Pipeline.PostCert := { baseSize, shrink, steps }
  if Anf.Pipeline.checkPostCert pc then pure (pc, bs) else none

def putMid (c : Anf.Pipeline.Cert) : List UInt8 :=
  putParams c.shrink ++ putList putStep c.steps ++ putOption putPostCert c.post

def getMid : Dec Anf.Pipeline.Cert := fun bs => do
  let (shrink, bs) ← getParams bs
  if !shrink.checkCert then none
  let (steps, bs) ← getList getStep bs
  if CertJson.maxMidSteps < steps.length then none
  let (post, bs) ← getOption getPostCert bs
  pure ({ shrink, steps, post }, bs)

/-! ## The backend -/

def putGpr (r : X86.GPR) : List UInt8 := putIdx (CertJson.gprs.map (·.1)) r

def getGpr : Dec X86.GPR := getIdx (CertJson.gprs.map (·.1))

def putLoc : Xv.Loc → List UInt8
  | .reg r => 0 :: putGpr r
  | .slot i => 1 :: putNat i
  | .inArg i => 2 :: putNat i
  | .outArg i => 3 :: putNat i

def getLoc : Dec Xv.Loc
  | 0 :: r => (getGpr r).map fun (g, r) => (.reg g, r)
  | 1 :: r => (getNat r).map fun (i, r) => (.slot i, r)
  | 2 :: r => (getNat r).map fun (i, r) => (.inArg i, r)
  | 3 :: r => (getNat r).map fun (i, r) => (.outArg i, r)
  | _ => none

def putEdit (e : Nat × Xv.Alloc.Edit) : List UInt8 :=
  match e with
  | (i, .move d s) => putNat i ++ putLoc d ++ putLoc s

def getEdit : Dec (Nat × Xv.Alloc.Edit) := fun bs => do
  let (i, bs) ← getNat bs
  let (d, bs) ← getLoc bs
  let (s, bs) ← getLoc bs
  pure ((i, .move d s), bs)

def putBlockOut (b : Xv.Alloc.BlockOut) : List UInt8 :=
  putList (putList putLoc) b.locs ++ putList putLoc b.termLocs ++ putList putEdit b.edits ++
    putList (putPair putLoc putNats) b.cert

def getBlockOut : Dec Xv.Alloc.BlockOut := fun bs => do
  let (locs, bs) ← getList (getList getLoc) bs
  let (termLocs, bs) ← getList getLoc bs
  let (edits, bs) ← getList getEdit bs
  let (cert, bs) ← getList (getPair getLoc getNats) bs
  pure ({ locs, termLocs, edits, cert }, bs)

def putOutput (o : Xv.Alloc.Output) : List UInt8 :=
  putNat o.numSlots ++ putList putBlockOut o.blocks

def getOutput : Dec Xv.Alloc.Output := fun bs => do
  let (numSlots, bs) ← getNat bs
  if CertJson.maxAllocSlots < numSlots then none
  let (blocks, bs) ← getList getBlockOut bs
  pure ({ numSlots, blocks }, bs)

def putFrame (l : Xv.Stacking.FrameLayout) : List UInt8 :=
  putNat l.size ++ putNats l.slotOff ++ putList (putPair putGpr putNat) l.saveOff ++
    putNat l.outArgs

def getFrame : Dec Xv.Stacking.FrameLayout := fun bs => do
  let (size, bs) ← getNat bs
  let (slotOff, bs) ← getNats bs
  let (saveOff, bs) ← getList (getPair getGpr getNat) bs
  let (outArgs, bs) ← getNat bs
  pure ({ size, slotOff, saveOff, outArgs }, bs)

/-! ## The certificate -/

def putCert (c : Cert) : List UInt8 :=
  putTable c.table ++ putAnn c.relevance ++ putMid c.mid ++ putList putOutput c.alloc ++
    putList putFrame c.frames ++ putList putNats c.order ++ putBool c.allowRbp

def getCert : Dec Cert := fun bs => do
  let (table, bs) ← getTable bs
  let (relevance, bs) ← getAnn bs
  let (mid, bs) ← getMid bs
  let (alloc, bs) ← getList getOutput bs
  let (frames, bs) ← getList getFrame bs
  let (order, bs) ← getList getNats bs
  let (allowRbp, bs) ← getBool bs
  pure ({ table, relevance, mid, alloc, frames, order, allowRbp }, bs)

/-- The certificate's bytes. -/
def _root_.IxCC.Recheck.Cert.encode (c : Cert) : ByteArray := ⟨(putCert c).toArray⟩

/-- Read a certificate from its bytes, refusing trailing bytes. -/
def _root_.IxCC.Recheck.Cert.decode (bs : ByteArray) : Option Cert := decodeAll getCert bs

/-! ## Round trips and hostile inputs -/

private def sample : Cert :=
  { table := { resolve := [(3, .prim (Src.PrimOp.all.headD default)), (4, .case), (5, .eqn 9),
                 (6, .csimp 1 2)]
               recKind := [7], lazy := [(8, 2)], inline := [1], opaqueByValue := [2]
               guess := [(3, { checker := 4, arity := 1, thm := 5, comp? := some 9 })] }
    relevance := { consts := Src.NatMap.ofList [(1, { result := .rel, params := [.type] })]
                   ctors := Src.NatMap.ofList [(2, { fields := [.keep, .proof (.allZero [0])] })]
                   nodes := [(.rule 1 2, [.lam .rel .never, .arg (.proof (.allZero [1]))])] }
    mid := { steps := [.prune] }
    alloc := [{ numSlots := 4096, blocks := [{ locs := [[.reg .rax, .slot 3]], termLocs := [.inArg 1]
                                               edits := [(0, .move (.reg .r15) (.outArg 2))]
                                               cert := [(.slot 0, [1, 2])] }] }]
    frames := [{ size := 16, slotOff := [8], saveOff := [(.rbx, 0)], outArgs := 0 }]
    order := [[0, 2, 1]]
    allowRbp := true }

#guard (Cert.decode (Cert.encode sample)).map (putCert ·) == some (putCert sample)
#guard (Cert.decode (Cert.encode {})).map (putCert ·) == some (putCert {})
#guard (Cert.decode (Cert.encode sample)).map (·.allowRbp) == some true
#guard (Cert.decode (ByteArray.mk ((Cert.encode sample).data.push 0))).isNone
#guard (Cert.decode (ByteArray.mk ((Cert.encode sample).data.pop))).isNone
#guard (Cert.decode ByteArray.empty).isNone
#guard getRel [2, 0] == none
#guard getFieldClass [2, 0] == none
#guard (getRel [2, 1, 0]).isSome
#guard getTermKey (0 :: putNat (CertJson.maxNatMapKey + 1)) == none
#guard (getTermKey (0 :: putNat CertJson.maxNatMapKey)).isSome
#guard (getOutput (putNat 4097 ++ [0])).isNone
#guard (getOutput (putNat 4096 ++ [0])).isSome
#guard (getEntry (0 :: putNat Src.PrimOp.all.length)).isNone
#guard (getEntry [7]).isNone
#guard (getGpr [16]).isNone
#guard (getGpr [15]).map (·.1) == some .r15
#guard (getMid (putParams {} ++ putNat 65 ++ List.replicate 65 3 ++ [0])).isNone
#guard (getMid (putParams {} ++ putNat 64 ++ List.replicate 64 3 ++ [0])).isSome
#guard (getStep (0 :: putNats (List.replicate 1 (Anf.Shrink.maxCertRounds + 1)))).isNone

end IxCC.Recheck.Codec

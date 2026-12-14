import IxCC.Recheck.Codec.Cert

/-! # Round trip of the plain replay certificate codec

`Cert.decode_encode`: a certificate whose every part the decoder of `Codec/Cert.lean` accepts
(`Cert.fits`) reads back from its encoding as itself. `fits` states exactly the decoder's
refusals, as a decidable condition on the certificate:

* every natural and list length is below `natBound`, and every natural the decoder reads as a
  key is at most `CertJson.maxNatMapKey`;
* every primitive, word, array and limb operation and every register is in the list its index
  refers to;
* the shrink, inline, narrowing and post-P8 certificates and the shrink parameters pass the
  checkers the decoder runs, there are at most `CertJson.maxMidSteps` middle-end steps, and no
  allocation has more than `CertJson.maxAllocSlots` slots;
* no `proof` relevance or field class is at `.never`;
* the relevance maps are canonical: rebuilding each from its entries (`NatMap.ofList ∘ toList`,
  which is how the decoder builds them) gives the map back. -/

set_option autoImplicit false

namespace IxCC.Recheck.Codec.CertRoundTrip

/-! ## What the decoder accepts -/

def natFits (n : Nat) : Bool := n < natBound

def keyFits (k : Nat) : Bool := k ≤ CertJson.maxNatMapKey

def listFits {α : Type} (f : α → Bool) (xs : List α) : Bool := natFits xs.length && xs.all f

/-- `a` is the element of `xs` at the index `putIdx` writes for it. -/
def idxFits {α : Type} [BEq α] [DecidableEq α] (xs : List α) (a : α) : Bool :=
  natFits (xs.idxOf a) && decide (xs[xs.idxOf a]? = some a)

def propWhenFits : Src.PropWhen → Bool
  | .never => true
  | .allZero ps => listFits natFits ps

def proofWhenFits : Src.PropWhen → Bool
  | .never => false
  | .allZero ps => listFits natFits ps

def relFits : Src.Rel → Bool
  | .rel | .type => true
  | .proof w => proofWhenFits w

def fieldClassFits : Src.Relevance.FieldClass → Bool
  | .keep | .type => true
  | .proof w => proofWhenFits w

def termKeyFits : Src.TermKey → Bool
  | .value c | .eqn c => keyFits c
  | .rule r j => keyFits r && keyFits j

def tagFits : Src.Relevance.Tag → Bool
  | .lam r w => relFits r && propWhenFits w
  | .arg r | .letE r => relFits r

def constRelFits (e : Nat × Src.Relevance.ConstRel) : Bool :=
  keyFits e.1 && relFits e.2.result && listFits relFits e.2.params

def ctorRelFits (e : Nat × Src.Relevance.CtorRel) : Bool :=
  keyFits e.1 && listFits fieldClassFits e.2.fields

def nodeFits (n : Src.TermKey × List Src.Relevance.Tag) : Bool :=
  termKeyFits n.1 && listFits tagFits n.2

def annFits (a : Src.Relevance.Ann) : Bool :=
  listFits constRelFits a.consts.toList && decide (Src.NatMap.ofList a.consts.toList = a.consts) &&
    listFits ctorRelFits a.ctors.toList && decide (Src.NatMap.ofList a.ctors.toList = a.ctors) &&
    listFits nodeFits a.nodes

def entryFits : Src.Table.Entry → Bool
  | .prim op => idxFits Src.PrimOp.all op
  | .word w op thm => idxFits wordOps (w, op) && keyFits thm
  | .array op thm => idxFits Src.ArrayOp.all op && keyFits thm
  | .limb op thm => idxFits Src.LimbOp.all op && keyFits thm
  | .csimp g thm => keyFits g && keyFits thm
  | .eqn thm => keyFits thm
  | .case => true

def guessFits (g : Src.GuessEntry) : Bool :=
  keyFits g.checker && keyFits g.arity && keyFits g.thm && g.comp?.all keyFits

def keyPairFits {β : Type} (f : β → Bool) (e : Nat × β) : Bool := keyFits e.1 && f e.2

def tableFits (t : Src.Table.TableCert) : Bool :=
  listFits (keyPairFits entryFits) t.resolve && listFits keyFits t.recKind &&
    listFits (keyPairFits keyFits) t.lazy && listFits keyFits t.inline &&
    listFits keyFits t.opaqueByValue && listFits (keyPairFits guessFits) t.guess

def shrinkFits (c : Anf.Shrink.Cert) : Bool := listFits natFits c && Anf.Shrink.checkCert c

def roundFits (rd : Anf.Inline.Round) : Bool :=
  listFits (keyPairFits (listFits keyFits)) rd && Anf.Inline.checkCert rd

def decisionFits (d : Anf.Specialize.Decision) : Bool :=
  keyFits d.caller && keyFits d.callee && natFits d.mask.length

def stepFits : Anf.Pipeline.Step → Bool
  | .shrink c => shrinkFits c
  | .inline rd => roundFits rd
  | .specialize c => natFits c.inv && listFits decisionFits c.decisions
  | .prune => true

def absFits (a : Anf.Defun.Narrow.Abs) : Bool := a.all (listFits keyFits)

def narrowFits (c : Anf.Defun.Narrow.Cert) : Bool :=
  natFits c.maxArms && listFits (keyPairFits (listFits absFits)) c.params &&
    listFits (keyPairFits absFits) c.rets && listFits (keyPairFits (listFits absFits)) c.fields &&
    listFits (keyPairFits (listFits (listFits absFits))) c.joins &&
    listFits (keyPairFits (listFits absFits)) c.siteRets && Anf.Defun.Narrow.checkCert c

def postStepFits : Anf.Pipeline.PostStep → Bool
  | .shrink c => shrinkFits c
  | .inline rd => roundFits rd
  | .narrow c => narrowFits c
  | .prune | .deadParam => true

def paramsFits (p : Anf.Shrink.Params) : Bool := natFits p.caseOfCase && natFits p.smallJoin

def postCertFits (pc : Anf.Pipeline.PostCert) : Bool :=
  keyFits pc.baseSize && paramsFits pc.shrink && listFits postStepFits pc.steps &&
    Anf.Pipeline.checkPostCert pc

def midFits (c : Anf.Pipeline.Cert) : Bool :=
  paramsFits c.shrink && c.shrink.checkCert && listFits stepFits c.steps &&
    decide (c.steps.length ≤ CertJson.maxMidSteps) && c.post.all postCertFits

def gprFits (g : X86.GPR) : Bool := idxFits (CertJson.gprs.map (·.1)) g

def locFits : Xv.Loc → Bool
  | .reg g => gprFits g
  | .slot i | .inArg i | .outArg i => natFits i

def editFits : Nat × Xv.Alloc.Edit → Bool
  | (i, .move d s) => natFits i && locFits d && locFits s

def blockOutFits (b : Xv.Alloc.BlockOut) : Bool :=
  listFits (listFits locFits) b.locs && listFits locFits b.termLocs && listFits editFits b.edits &&
    listFits (fun e => locFits e.1 && listFits natFits e.2) b.cert

def outputFits (o : Xv.Alloc.Output) : Bool :=
  natFits o.numSlots && decide (o.numSlots ≤ CertJson.maxAllocSlots) &&
    listFits blockOutFits o.blocks

def frameFits (l : Xv.Stacking.FrameLayout) : Bool :=
  natFits l.size && listFits natFits l.slotOff &&
    listFits (fun e => gprFits e.1 && natFits e.2) l.saveOff && natFits l.outArgs

end CertRoundTrip

open CertRoundTrip in
/-- Every part of the certificate is one the decoder accepts (see the module docstring): the
certificates `Cert.decode_encode` covers. -/
def _root_.IxCC.Recheck.Cert.fits (c : Cert) : Bool :=
  tableFits c.table && annFits c.relevance && midFits c.mid && listFits outputFits c.alloc &&
    listFits frameFits c.frames && listFits (listFits natFits) c.order

namespace CertRoundTrip

/-! ## Combinators -/

theorem putNat_ne_nil (n : Nat) : putNat n ≠ [] := by
  unfold putNat; split <;> simp

theorem getNat_fits {n : Nat} (h : natFits n = true) (r : List UInt8) :
    getNat (putNat n ++ r) = some (n, r) :=
  getNat_putNat n r (by simpa [natFits] using h)

theorem maxNatMapKey_lt : CertJson.maxNatMapKey < natBound := by decide

theorem getKey_fits {k : Nat} (h : keyFits k = true) (r : List UInt8) :
    getKey (putNat k ++ r) = some (k, r) := by
  have hk : k ≤ CertJson.maxNatMapKey := by simpa [keyFits] using h
  simp [getKey, getNat_putNat k r (Nat.lt_of_le_of_lt hk maxNatMapKey_lt), hk]

theorem putList_ne_nil {α : Type} (put : α → List UInt8) (xs : List α) : putList put xs ≠ [] := by
  simp [putList, putNat_ne_nil]

theorem putPair_ne_nil {α β : Type} {pa : α → List UInt8} (pb : β → List UInt8)
    (hne : ∀ a, pa a ≠ []) (x : α × β) : putPair pa pb x ≠ [] := by
  simp [putPair, hne]

theorem getList_fits {α : Type} {f : Dec α} {put : α → List UInt8} {P : α → Bool} {xs : List α}
    (h : listFits P xs = true) (hne : ∀ x, put x ≠ [])
    (hrt : ∀ x, P x = true → ∀ r, f (put x ++ r) = some (x, r)) (r : List UInt8) :
    getList f (putList put xs ++ r) = some (xs, r) := by
  simp only [listFits, natFits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact getList_putList xs r h.1 (fun x _ => hne x) (fun x hx r => hrt x (h.2 x hx) r)

theorem getKeyPair_fits {β : Type} {g : Dec β} {pb : β → List UInt8} {P : β → Bool}
    (hrt : ∀ b, P b = true → ∀ r, g (pb b ++ r) = some (b, r)) (x : Nat × β)
    (h : keyPairFits P x = true) (r : List UInt8) :
    getPair getKey g (putPair putNat pb x ++ r) = some (x, r) := by
  simp only [keyPairFits, Bool.and_eq_true] at h
  exact getPair_putPair x r (fun r => getKey_fits h.1 r) (fun r => hrt x.2 h.2 r)

theorem getIdx_fits {α : Type} [BEq α] [DecidableEq α] {xs : List α} {a : α}
    (h : idxFits xs a = true) (r : List UInt8) : getIdx xs (putIdx xs a ++ r) = some (a, r) := by
  simp only [idxFits, natFits, Bool.and_eq_true, decide_eq_true_eq] at h
  simp [getIdx, putIdx, getNat_putNat _ r h.1, h.2]

theorem getNats_fits {ns : List Nat} (h : listFits natFits ns = true) (r : List UInt8) :
    getNats (putNats ns ++ r) = some (ns, r) :=
  getList_fits h putNat_ne_nil (fun _ hx r => getNat_fits hx r) r

theorem getKeys_fits {ns : List Nat} (h : listFits keyFits ns = true) (r : List UInt8) :
    getList getKey (putList putNat ns ++ r) = some (ns, r) :=
  getList_fits h putNat_ne_nil (fun _ hx r => getKey_fits hx r) r

theorem getBools_fits {bs : List Bool} (h : natFits bs.length = true) (r : List UInt8) :
    getList getBool (putList putBool bs ++ r) = some (bs, r) :=
  getList_putList bs r (by simpa [natFits] using h) (fun b _ => by cases b <;> simp [putBool])
    (fun b _ r => getBool_putBool b r)

/-! ## Relevance -/

theorem getPropWhen_fits {w : Src.PropWhen} (h : propWhenFits w = true) (r : List UInt8) :
    getPropWhen (putPropWhen w ++ r) = some (w, r) := by
  cases w with
  | never => rfl
  | allZero ps => simp [putPropWhen, getPropWhen, getNats_fits (r := r) h]

theorem getProofWhen_fits {w : Src.PropWhen} (h : proofWhenFits w = true) (r : List UInt8) :
    getProofWhen (putPropWhen w ++ r) = some (w, r) := by
  cases w with
  | never => simp [proofWhenFits] at h
  | allZero ps =>
    have hb : (Src.PropWhen.allZero ps == .never) = false := rfl
    simp [getProofWhen, getPropWhen_fits (w := .allZero ps) h r, hb]

theorem getRel_fits {x : Src.Rel} (h : relFits x = true) (r : List UInt8) :
    getRel (putRel x ++ r) = some (x, r) := by
  cases x with
  | rel => rfl
  | type => rfl
  | proof w => simp [putRel, getRel, getProofWhen_fits (w := w) h r]

theorem putRel_ne_nil (x : Src.Rel) : putRel x ≠ [] := by cases x <;> simp [putRel]

theorem getRels_fits {xs : List Src.Rel} (h : listFits relFits xs = true) (r : List UInt8) :
    getList getRel (putList putRel xs ++ r) = some (xs, r) :=
  getList_fits h putRel_ne_nil (fun _ hx r => getRel_fits hx r) r

theorem getFieldClass_fits {x : Src.Relevance.FieldClass} (h : fieldClassFits x = true)
    (r : List UInt8) : getFieldClass (putFieldClass x ++ r) = some (x, r) := by
  cases x with
  | keep => rfl
  | type => rfl
  | proof w => simp [putFieldClass, getFieldClass, getProofWhen_fits (w := w) h r]

theorem putFieldClass_ne_nil (x : Src.Relevance.FieldClass) : putFieldClass x ≠ [] := by
  cases x <;> simp [putFieldClass]

theorem getTermKey_fits {k : Src.TermKey} (h : termKeyFits k = true) (r : List UInt8) :
    getTermKey (putTermKey k ++ r) = some (k, r) := by
  cases k with
  | value c => simp [putTermKey, getTermKey, getKey_fits (k := c) h r]
  | eqn c => simp [putTermKey, getTermKey, getKey_fits (k := c) h r]
  | rule a b =>
    simp only [termKeyFits, Bool.and_eq_true] at h
    simp [putTermKey, getTermKey, List.append_assoc, getKey_fits h.1, getKey_fits h.2]

theorem getAnnTag_fits {t : Src.Relevance.Tag} (h : tagFits t = true) (r : List UInt8) :
    getAnnTag (putAnnTag t ++ r) = some (t, r) := by
  cases t with
  | lam x w =>
    simp only [tagFits, Bool.and_eq_true] at h
    simp [putAnnTag, getAnnTag, List.append_assoc, getRel_fits h.1, getPropWhen_fits h.2]
  | arg x => simp [putAnnTag, getAnnTag, getRel_fits (x := x) h r]
  | letE x => simp [putAnnTag, getAnnTag, getRel_fits (x := x) h r]

theorem putAnnTag_ne_nil (t : Src.Relevance.Tag) : putAnnTag t ≠ [] := by
  cases t <;> simp [putAnnTag]

theorem getConstRel_fits {e : Nat × Src.Relevance.ConstRel} (h : constRelFits e = true)
    (r : List UInt8) : getConstRel (putConstRel e ++ r) = some (e, r) := by
  obtain ⟨c, ⟨res, ps⟩⟩ := e
  simp only [constRelFits, Bool.and_eq_true] at h
  simp [putConstRel, getConstRel, List.append_assoc, getKey_fits h.1.1, getRel_fits h.1.2,
    getRels_fits h.2]

theorem getCtorRel_fits {e : Nat × Src.Relevance.CtorRel} (h : ctorRelFits e = true)
    (r : List UInt8) : getCtorRel (putCtorRel e ++ r) = some (e, r) := by
  obtain ⟨c, ⟨fs⟩⟩ := e
  simp only [ctorRelFits, Bool.and_eq_true] at h
  simp [putCtorRel, getCtorRel, List.append_assoc, getKey_fits h.1,
    getList_fits h.2 putFieldClass_ne_nil (fun _ hx r => getFieldClass_fits hx r)]

theorem getNode_fits {n : Src.TermKey × List Src.Relevance.Tag} (h : nodeFits n = true)
    (r : List UInt8) :
    getPair getTermKey (getList getAnnTag) (putPair putTermKey (putList putAnnTag) n ++ r) =
      some (n, r) := by
  simp only [nodeFits, Bool.and_eq_true] at h
  exact getPair_putPair n r (fun r => getTermKey_fits h.1 r)
    (fun r => getList_fits h.2 putAnnTag_ne_nil (fun _ hx r => getAnnTag_fits hx r) r)

theorem getAnn_fits {a : Src.Relevance.Ann} (h : annFits a = true) (r : List UInt8) :
    getAnn (putAnn a ++ r) = some (a, r) := by
  obtain ⟨consts, ctors, nodes⟩ := a
  simp only [annFits, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hc, hc'⟩, hd⟩, hd'⟩, hn⟩ := h
  have e1 := getList_fits hc (fun x => by simp [putConstRel, putNat_ne_nil])
    (fun _ hx r => getConstRel_fits hx r)
  have e2 := getList_fits hd (fun x => by simp [putCtorRel, putNat_ne_nil])
    (fun _ hx r => getCtorRel_fits hx r)
  have e3 := getList_fits hn (putPair_ne_nil _ (fun k => by cases k <;> simp [putTermKey]))
    (fun _ hx r => getNode_fits hx r)
  simp [putAnn, getAnn, List.append_assoc, e1, e2, e3, hc', hd']

/-! ## The table -/

theorem getEntry_fits {e : Src.Table.Entry} (h : entryFits e = true) (r : List UInt8) :
    getEntry (putEntry e ++ r) = some (e, r) := by
  cases e with
  | prim op => simp [putEntry, getEntry, getIdx_fits (xs := Src.PrimOp.all) (a := op) h r]
  | word w op thm =>
    simp only [entryFits, Bool.and_eq_true] at h
    simp [putEntry, getEntry, List.append_assoc, getIdx_fits h.1, getKey_fits h.2]
  | array op thm =>
    simp only [entryFits, Bool.and_eq_true] at h
    simp [putEntry, getEntry, List.append_assoc, getIdx_fits h.1, getKey_fits h.2]
  | limb op thm =>
    simp only [entryFits, Bool.and_eq_true] at h
    simp [putEntry, getEntry, List.append_assoc, getIdx_fits h.1, getKey_fits h.2]
  | csimp g thm =>
    simp only [entryFits, Bool.and_eq_true] at h
    simp [putEntry, getEntry, List.append_assoc, getKey_fits h.1, getKey_fits h.2]
  | eqn thm => simp [putEntry, getEntry, getKey_fits (k := thm) h r]
  | case => rfl

theorem getGuessEntry_fits {g : Src.GuessEntry} (h : guessFits g = true) (r : List UInt8) :
    getGuessEntry (putGuessEntry g ++ r) = some (g, r) := by
  obtain ⟨checker, arity, thm, comp?⟩ := g
  simp only [guessFits, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have ho := getOption_putOption (f := getKey) (put := putNat) comp? r
    (fun a ha r => getKey_fits (by simp only [Option.mem_def] at ha; subst ha; simpa using h4) r)
  simp [putGuessEntry, getGuessEntry, List.append_assoc, getKey_fits h1, getKey_fits h2,
    getKey_fits h3, ho]

theorem getTable_fits {t : Src.Table.TableCert} (h : tableFits t = true) (r : List UInt8) :
    getTable (putTable t ++ r) = some (t, r) := by
  obtain ⟨resolve, recKind, lazy, inline, opaqueByValue, guess⟩ := t
  simp only [tableFits, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have e1 := getList_fits h1 (putPair_ne_nil _ putNat_ne_nil)
    (getKeyPair_fits (fun _ hb r => getEntry_fits hb r))
  have e3 := getList_fits h3 (putPair_ne_nil _ putNat_ne_nil)
    (getKeyPair_fits (fun _ hb r => getKey_fits hb r))
  have e6 := getList_fits h6 (putPair_ne_nil _ putNat_ne_nil)
    (getKeyPair_fits (fun _ hb r => getGuessEntry_fits hb r))
  simp [putTable, getTable, List.append_assoc, e1, getKeys_fits h2, e3, getKeys_fits h4,
    getKeys_fits h5, e6, putNats]

/-! ## The middle end -/

theorem getShrink_fits {c : Anf.Shrink.Cert} (h : shrinkFits c = true) (r : List UInt8) :
    getShrink (putNats c ++ r) = some (c, r) := by
  simp only [shrinkFits, Bool.and_eq_true] at h
  simp [getShrink, getNats_fits h.1, h.2]

theorem getRound_fits {rd : Anf.Inline.Round} (h : roundFits rd = true) (r : List UInt8) :
    getRound (putRound rd ++ r) = some (rd, r) := by
  simp only [roundFits, Bool.and_eq_true] at h
  have e := getList_fits (put := putPair putNat putNats) h.1 (putPair_ne_nil _ putNat_ne_nil)
    (getKeyPair_fits (pb := putNats) (fun _ hb r => getKeys_fits hb r)) r
  simp [getRound, putRound, e, h.2]

theorem getDecision_fits {d : Anf.Specialize.Decision} (h : decisionFits d = true)
    (r : List UInt8) : getDecision (putDecision d ++ r) = some (d, r) := by
  obtain ⟨caller, callee, mask⟩ := d
  simp only [decisionFits, Bool.and_eq_true] at h
  simp [putDecision, getDecision, List.append_assoc, getKey_fits h.1.1, getKey_fits h.1.2,
    getBools_fits h.2]

theorem getStep_fits {s : Anf.Pipeline.Step} (h : stepFits s = true) (r : List UInt8) :
    getStep (putStep s ++ r) = some (s, r) := by
  cases s with
  | shrink c => simp [putStep, getStep, getShrink_fits (c := c) h r]
  | inline rd => simp [putStep, getStep, getRound_fits (rd := rd) h r]
  | specialize c =>
    obtain ⟨inv, decisions⟩ := c
    simp only [stepFits, Bool.and_eq_true] at h
    have e := getList_fits h.2 (fun d => by simp [putDecision, putNat_ne_nil])
      (fun _ hx r => getDecision_fits hx r) r
    simp [putStep, getStep, List.append_assoc, getNat_fits h.1, e]
  | prune => rfl

theorem putStep_ne_nil (s : Anf.Pipeline.Step) : putStep s ≠ [] := by cases s <;> simp [putStep]

theorem getAbs_fits {a : Anf.Defun.Narrow.Abs} (h : absFits a = true) (r : List UInt8) :
    getAbs (putAbs a ++ r) = some (a, r) :=
  getOption_putOption a r fun ks hks r =>
    getKeys_fits (by simp only [Option.mem_def] at hks; subst hks; simpa [absFits] using h) r

theorem putAbs_ne_nil (a : Anf.Defun.Narrow.Abs) : putAbs a ≠ [] := by
  cases a <;> simp [putAbs, putOption]

theorem getAbss_fits {as : List Anf.Defun.Narrow.Abs} (h : listFits absFits as = true)
    (r : List UInt8) : getList getAbs (putList putAbs as ++ r) = some (as, r) :=
  getList_fits h putAbs_ne_nil (fun _ hx r => getAbs_fits hx r) r

theorem getNarrow_fits {c : Anf.Defun.Narrow.Cert} (h : narrowFits c = true) (r : List UInt8) :
    getNarrow (putNarrow c ++ r) = some (c, r) := by
  have hc : Anf.Defun.Narrow.checkCert c = true := by
    simp only [narrowFits, Bool.and_eq_true] at h; exact h.2
  obtain ⟨maxArms, params, rets, fields, joins, siteRets⟩ := c
  simp only [narrowFits, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, _⟩ := h
  have e1 := getList_fits h1 (putPair_ne_nil _ putNat_ne_nil)
    (getKeyPair_fits (fun _ hb r => getAbss_fits hb r))
  have e2 := getList_fits h2 (putPair_ne_nil _ putNat_ne_nil)
    (getKeyPair_fits (fun _ hb r => getAbs_fits hb r))
  have e3 := getList_fits h3 (putPair_ne_nil _ putNat_ne_nil)
    (getKeyPair_fits (fun _ hb r => getAbss_fits hb r))
  have e4 := getList_fits h4 (putPair_ne_nil _ putNat_ne_nil)
    (getKeyPair_fits (fun _ hb r =>
      getList_fits hb (putList_ne_nil _) (fun _ hx r => getAbss_fits hx r) r))
  have e5 := getList_fits h5 (putPair_ne_nil _ putNat_ne_nil)
    (getKeyPair_fits (fun _ hb r => getAbss_fits hb r))
  simp [putNarrow, getNarrow, List.append_assoc, getNat_fits h0, e1, e2, e3, e4, e5, hc]

theorem getPostStep_fits {s : Anf.Pipeline.PostStep} (h : postStepFits s = true)
    (r : List UInt8) : getPostStep (putPostStep s ++ r) = some (s, r) := by
  cases s with
  | shrink c => simp [putPostStep, getPostStep, getShrink_fits (c := c) h r]
  | inline rd => simp [putPostStep, getPostStep, getRound_fits (rd := rd) h r]
  | prune => rfl
  | narrow c => simp [putPostStep, getPostStep, getNarrow_fits (c := c) h r]
  | deadParam => rfl

theorem getParams_fits {p : Anf.Shrink.Params} (h : paramsFits p = true) (r : List UInt8) :
    getParams (putParams p ++ r) = some (p, r) := by
  obtain ⟨a, b⟩ := p
  simp only [paramsFits, Bool.and_eq_true] at h
  simp [putParams, getParams, List.append_assoc, getNat_fits h.1, getNat_fits h.2]

theorem getPostCert_fits {pc : Anf.Pipeline.PostCert} (h : postCertFits pc = true)
    (r : List UInt8) : getPostCert (putPostCert pc ++ r) = some (pc, r) := by
  have hc : Anf.Pipeline.checkPostCert pc = true := by
    simp only [postCertFits, Bool.and_eq_true] at h; exact h.2
  obtain ⟨baseSize, shrink, steps⟩ := pc
  simp only [postCertFits, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, _⟩ := h
  have e := getList_fits h3 (fun s => by cases s <;> simp [putPostStep])
    (fun _ hx r => getPostStep_fits hx r) r
  simp [putPostCert, getPostCert, List.append_assoc, getKey_fits h1, getParams_fits h2, e, hc]

theorem getMid_fits {c : Anf.Pipeline.Cert} (h : midFits c = true) (r : List UInt8) :
    getMid (putMid c ++ r) = some (c, r) := by
  obtain ⟨shrink, steps, post⟩ := c
  simp only [midFits, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have e := getList_fits h3 putStep_ne_nil (fun _ hx r => getStep_fits hx r)
  have ho := getOption_putOption (f := getPostCert) (put := putPostCert) post r
    (fun a ha r => getPostCert_fits (by simp only [Option.mem_def] at ha; subst ha; simpa using h5) r)
  simp [putMid, getMid, List.append_assoc, getParams_fits h1, h2, e, Nat.not_lt.mpr h4, ho]

/-! ## The backend -/

theorem getGpr_fits {g : X86.GPR} (h : gprFits g = true) (r : List UInt8) :
    getGpr (putGpr g ++ r) = some (g, r) :=
  getIdx_fits h r

theorem getLoc_fits {l : Xv.Loc} (h : locFits l = true) (r : List UInt8) :
    getLoc (putLoc l ++ r) = some (l, r) := by
  cases l with
  | reg g => simp [putLoc, getLoc, getGpr_fits (g := g) h r]
  | slot i => simp [putLoc, getLoc, getNat_fits (n := i) h r]
  | inArg i => simp [putLoc, getLoc, getNat_fits (n := i) h r]
  | outArg i => simp [putLoc, getLoc, getNat_fits (n := i) h r]

theorem putLoc_ne_nil (l : Xv.Loc) : putLoc l ≠ [] := by cases l <;> simp [putLoc]

theorem getLocs_fits {ls : List Xv.Loc} (h : listFits locFits ls = true) (r : List UInt8) :
    getList getLoc (putList putLoc ls ++ r) = some (ls, r) :=
  getList_fits h putLoc_ne_nil (fun _ hx r => getLoc_fits hx r) r

theorem getEdit_fits {e : Nat × Xv.Alloc.Edit} (h : editFits e = true) (r : List UInt8) :
    getEdit (putEdit e ++ r) = some (e, r) := by
  obtain ⟨i, ⟨d, s⟩⟩ := e
  simp only [editFits, Bool.and_eq_true] at h
  simp [putEdit, getEdit, List.append_assoc, getNat_fits h.1.1, getLoc_fits h.1.2,
    getLoc_fits h.2]

theorem getBlockOut_fits {b : Xv.Alloc.BlockOut} (h : blockOutFits b = true) (r : List UInt8) :
    getBlockOut (putBlockOut b ++ r) = some (b, r) := by
  obtain ⟨locs, termLocs, edits, cert⟩ := b
  simp only [blockOutFits, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have e1 := getList_fits h1 (putList_ne_nil _) (fun _ hx r => getLocs_fits hx r)
  have e3 := getList_fits h3 (fun e => by obtain ⟨i, ⟨d, s⟩⟩ := e; simp [putEdit, putNat_ne_nil])
    (fun _ hx r => getEdit_fits hx r)
  have e4 := getList_fits h4 (putPair_ne_nil _ putLoc_ne_nil) (fun x hx r => by
    simp only [Bool.and_eq_true] at hx
    exact getPair_putPair x r (fun r => getLoc_fits hx.1 r) (fun r => getNats_fits hx.2 r))
  simp [putBlockOut, getBlockOut, List.append_assoc, e1, getLocs_fits h2, e3, e4]

theorem getOutput_fits {o : Xv.Alloc.Output} (h : outputFits o = true) (r : List UInt8) :
    getOutput (putOutput o ++ r) = some (o, r) := by
  obtain ⟨blocks, numSlots⟩ := o
  simp only [outputFits, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have e := getList_fits h3 (fun b => by simp [putBlockOut, putList_ne_nil])
    (fun _ hx r => getBlockOut_fits hx r) r
  simp [putOutput, getOutput, List.append_assoc, getNat_fits h1, Nat.not_lt.mpr h2, e]

theorem getFrame_fits {l : Xv.Stacking.FrameLayout} (h : frameFits l = true) (r : List UInt8) :
    getFrame (putFrame l ++ r) = some (l, r) := by
  obtain ⟨size, slotOff, saveOff, outArgs⟩ := l
  simp only [frameFits, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have e := getList_fits h3 (putPair_ne_nil (pa := putGpr) putNat (fun g => by simp [putGpr, putIdx, putNat_ne_nil]))
    (fun x hx r => by
      simp only [Bool.and_eq_true] at hx
      exact getPair_putPair x r (fun r => getGpr_fits hx.1 r) (fun r => getNat_fits hx.2 r))
  simp [putFrame, getFrame, List.append_assoc, getNat_fits h1, getNats_fits h2, e,
    getNat_fits h4]

end CertRoundTrip

open CertRoundTrip in
/-- A certificate the decoder accepts in every part (`Cert.fits`) reads back from its encoding
followed by any bytes, leaving those bytes. -/
theorem getCert_fits {c : Cert} (h : c.fits = true) (r : List UInt8) :
    getCert (putCert c ++ r) = some (c, r) := by
  obtain ⟨table, relevance, mid, alloc, frames, order, allowRbp⟩ := c
  simp only [Cert.fits, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have e4 := getList_fits h4 (fun o => by simp [putOutput, putNat_ne_nil])
    (fun _ hx r => getOutput_fits hx r)
  have e5 := getList_fits h5 (fun l => by simp [putFrame, putNat_ne_nil])
    (fun _ hx r => getFrame_fits hx r)
  have e6 := getList_fits (f := getNats) (put := putNats) h6 (fun x => putList_ne_nil putNat x)
    (fun _ hx r => getNats_fits hx r)
  cases allowRbp <;>
    simp [putCert, getCert, List.append_assoc, getTable_fits h1, getAnn_fits h2,
      getMid_fits h3, e4, e5, e6, putBool, getBool]

open CertRoundTrip in
/-- **The plain certificate codec round-trips**: a certificate the decoder accepts in every part
(`Cert.fits`) reads back from its encoding as itself. -/
theorem _root_.IxCC.Recheck.Cert.decode_encode {c : Cert} (h : c.fits = true) :
    Cert.decode c.encode = some c := by
  have hall := getCert_fits h []
  simp only [List.append_nil] at hall
  simp [Cert.decode, Cert.encode, decodeAll, hall]

end IxCC.Recheck.Codec

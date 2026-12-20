import IxBackendBinders.RecursorReading
import IxVM_A_Refinement.StatementRel.ReadsMono

/-! # A common recursor in three installed environments

A primary recursor is selected by a physical source address and slot in
the host's actual motive order. Rule firing annotations are private to
each installer. Rule constructor keys, counts and expressions are shared.
-/

set_option autoImplicit false
set_option maxRecDepth 8000

namespace Ix.Cert.BackendAgreement.RecursorAgreement

open Ix.Kernel Ix.Kernel.Reader Ix.Kernel.Admission IxVM.Refinement IxVM.Consistency
open IxCCAiur.IxVM Wire WireLift IxonWire ClaimVerify VerifySemantics MutualMemberSemantics
open FamilyInstallation RecursorReading
open private Ix.Cert.BackendAgreement.Family.keyAt Ix.Cert.BackendAgreement.Family.noPin
  from IxBackendBinders.FamilyHost
open private IxVM.Refinement.Endpoint.uniform_store_exact from IxVM_A_Refinement.Endpoint.HostAgreement

abbrev Row := Header × RecCounts × List FamilyInstallation.Rule

def declared (row : Row) : Family.Info :=
  let (cv, major, pre, rs) := recSlot row
  .recInfo cv major pre rs

/-- This is the declared data compared with a kernel recursor. The
    installer also computes firing flags which are not stored on the wire. -/
def Aligned (env : StoreEnv) (row : Row) : Prop :=
  let (cv, major, pre, rs) := recSlot row
  ∃ ty rules, env.find? cv.name = some (.recInfo {cv with type := ty} major pre rules) ∧
    AnnotOf cv.type ty ∧ RulesStored rs rules

variable {b : Binding} {t : RoleTable} {pre : Prelude .anon}
    {limits : Limits} {records : Records} {cs : Ix.Kernel.Ingress.Constants} {blobs : Ix.Kernel.Ingress.Blobs}
    {hint : ConstRef Address → Option ReducibilityHint}
    {host native compiled : StoreEnv} {view : View} {cx : Ctx .anon}
    {owner a : Address} {c : Ixon.Constant} {rc : Ixon.Recursor}
    {nl : Nat} {ctorKeys : List (Key .anon)}

private theorem hostSlot {rb : BlockRead .anon} {data : BlockRecords .anon}
    {before after : StoreEnv} {fuel i : Nat} {row : Row}
    (installed : BlockInstalled rb data before after host fuel)
    (position : rb.recs[i]? = some row)
    (ordinary : reservedBasisNames.contains row.1.name = false) : Aligned host row := by
  have member : declared row ∈ rb.bareBlock := by
    unfold BlockRead.bareBlock
    exact List.mem_append_right _ (List.mem_map.mpr
      ⟨row, Array.mem_toList_iff.mpr (Array.mem_of_getElem? position), by rcases row with ⟨_,_,_⟩; rfl⟩)
  rcases installed with ⟨_, pin, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, installedR⟩
  · have nonBasis : reservedBasisNames.contains (declared row).name = false := by
      rcases row with ⟨cv, counts, rules⟩
      exact ordinary
    rw [Ix.Cert.BackendAgreement.Family.noPin member nonBasis] at pin
    cases pin
  obtain ⟨_, _, _, _, _, _, each⟩ := installedR
  obtain ⟨_, x, _, _, check, _, _, lookup, _, len, rules⟩ := each i row position
  obtain ⟨cv, counts, rs⟩ := row
  obtain ⟨⟨name, params, ty⟩, major, rhss⟩ := x
  have key : name = cv.name := check.name
  have levels : params = cv.levelParams := check.levels
  subst name params
  exact ⟨ty, _, lookup, check.type, len, rules⟩

/-- The selected row, role keys and carrier readings are properties of
    the inputs. No type or rule from an installed environment occurs here. -/
structure Selected (t : RoleTable) (cx : Ctx .anon) (cs : Ix.Kernel.Ingress.Constants)
    (owner : Address) (c : Ixon.Constant) (a : Address) (rc : Ixon.Recursor)
    (nl : Nat) (ctorKeys : List (Key .anon)) where
  block : Address
  source : Ixon.Constant
  members : Array Ixon.MutConst
  shape : Reader.BlockShape
  row : Nat
  index : Nat
  entry : RecEntry
  carrier : Address
  slot : Nat
  ind : Ixon.Inductive
  family : (block, source) ∈ cs
  info : source.info = .muts members
  hasInd : members.any (fun | .indc _ => true | _ => false) = true
  order : blockShapeOf cx.index block members = some shape
  levels : ∀ i ind, (storedIndcs shape members).head? = some (i, ind) → ind.lvls.toNat = nl
  place : shape.recs[row]? = some (.member owner index)
  indexed : cx.index.recs[ConstRef.member owner index]? = some entry
  held : cx.store owner = some c
  payload : (index, rc) ∈ recursorMembers c
  projected : ∃ record, (a, record) ∈ cs ∧ resolve cx.store a = some (.member owner index)
  refs : ∀ j k, Assembly.recursorReaderSelf cx c owner (keyOf t a) j = some (.ok k) →
    RecursorReading.self t owner c j = some (.ok k)
  major : entry.major = .member carrier slot
  atMajor : inductiveAt cx.store entry.major = some ind
  fields : ∀ j k, cx.memberKey (.ctor carrier slot j) = .ok k →
    k = keyOf t (ctorAddr carrier slot j)
  keys : ∀ j, j < rc.rules.size → ctorKeys[j]? = some (keyOf t (ctorAddr carrier slot j))
  syntaxOK : ReaderReads.EntrySyntax t cx (List.range nl) entry c rc
    (RecursorReading.self t owner c) carrier slot ind

/-- The physical recursor and projection record belong to the common store. -/
def Visible (t : RoleTable) (view : View) (owner : Address) (c : Ixon.Constant)
    (a : Address) (rc : Ixon.Recursor) : Prop :=
  InLogic c ∧ recordOf view.env owner = some c ∧
    (∀ ms (i : Nat), c.info = .muts ms → ms[i]? = some (.recr rc) →
      a = memberAddr owner i (.recr rc) →
      i < UInt64.size ∧ recordOf view.env a = some (IxVM.Consistency.memberProjection owner i (.recr rc))) ∧
    reservedBasisNames.contains (keyOf t a) = false

def ReadsRow (t : RoleTable) (view : View) (owner : Address) (c : Ixon.Constant)
    (a : Address) (rc : Ixon.Recursor) (nl : Nat) (keys : List (Key .anon)) (row : Row) : Prop :=
  row.1.name = keyOf t a ∧ row.1.levelParams = recLevelParams nl rc.lvls.toNat ∧
  row.2.1.params = rc.params.toNat ∧ row.2.1.motives = rc.motives.toNat ∧
  row.2.1.minors = rc.minors.toNat ∧ row.2.1.indices = rc.indices.toNat ∧
  row.2.2.length = rc.rules.size ∧ Reads t view.env a (declared row) ∧
  let mr := reader t view owner c nl rc.lvls.toNat
  mr.read rc.typ = .ok row.1.type ∧
  ∀ (j : Nat) src, rc.rules[j]? = some src → ∃ r : FamilyInstallation.Rule, row.2.2[j]? = some r ∧
    keys[j]? = some r.ctor ∧ r.nfields = src.fields.toNat ∧ mr.read src.rhs = .ok r.rhs

private theorem readingOf {row : Row}
    (visible : Visible t view owner c a rc) (pos : Position owner c a rc)
    (name : row.1.name = keyOf t a)
    (reading : RecReads t (recordOf view.env) (fun x => view.env.blobs.get? x) c
      (RecursorReading.self t owner c) row.1.name rc (declared row)) :
    Reads t view.env a (declared row) := by
  obtain ⟨logic, held, wrappers, _⟩ := visible
  rw [name] at reading
  rcases pos with ⟨rfl, info⟩ | ⟨ms, i, info, slot, addr⟩
  · simp only [RecursorReading.self, info] at reading
    refine ⟨c, held, ?_⟩
    rw [info]
    exact ⟨logic, reading⟩
  · obtain ⟨small, found⟩ := wrappers ms i info slot addr
    simp only [RecursorReading.self, info] at reading
    refine ⟨_, found, ?_⟩
    have hto : i.toUInt64.toNat = i := by
      change (UInt64.ofNat i).toNat = i
      rw [UInt64.toNat_ofNat']
      exact Nat.mod_eq_of_lt small
    change ∃ c' ms' r', MemberAt (recordOf view.env) a _ owner c' ms' i.toUInt64.toNat (.recr r') ∧
      RecReads t _ _ c' (blockSelf t owner ms') (keyOf t a) r' (declared row)
    rw [hto]
    exact ⟨c, ms, rc, ⟨held, info, slot, rfl, addr, logic⟩, reading⟩

private theorem readRow {row : Row}
    (checked : t.check = .ok ())
    (support : ∀ x c', cx.store x = some c' → recordOf view.env x = some c')
    (blob : ∀ x bytes, cx.blob x = some bytes → view.env.blobs.get? x = some bytes)
    (keys : ∀ x k, cx.keyAt x = .ok k → k = keyOf t x)
    (visible : Visible t view owner c a rc) (pos : Position owner c a rc)
    (selected : Selected t cx cs owner c a rc nl ctorKeys)
    (name : row.1.name = keyOf t a)
    (read : readRecursor cx (List.range nl) (.member owner selected.index) selected.entry = .ok row) :
    ReadsRow t view owner c a rc nl ctorKeys row := by
  obtain ⟨inputs⟩ := Assembly.readRecursor_inputs read
  obtain ⟨record, payload⟩ := inputs.same_payload selected.held selected.payload
  have ownerEq := (ConstRef.member.inj inputs.reference).1.symm
  obtain ⟨majorOwner, majorSlot⟩ := ConstRef.member.inj (inputs.majorReference.symm.trans selected.major)
  have ind := Option.some.inj (inputs.majorStored.symm.trans selected.atMajor)
  have selfKeys : ∀ i k, Assembly.recursorReaderSelf cx inputs.record inputs.owner
      row.1.name i = some (.ok k) → RecursorReading.self t owner c i = some (.ok k) := by
    rw [record, ownerEq, name]
    exact selected.refs
  have ctorKeys' : ∀ i k, cx.memberKey (.ctor inputs.majorOwner inputs.majorSlot i) = .ok k →
      k = keyOf t (ctorAddr inputs.majorOwner inputs.majorSlot i) := by
    rw [majorOwner, majorSlot]
    exact selected.fields
  have rawReads := ReaderReads.recReads_of_inputs checked keys inputs selfKeys ctorKeys'
    (by rw [record, payload, majorOwner, majorSlot, ind]; exact selected.syntaxOK)
  rw [record, payload] at rawReads
  have reads : Reads t view.env a (declared row) :=
    readingOf visible pos name (ReaderReads.recReads_mono support blob rawReads)
  obtain ⟨own, j, c', rc', mo, mi, main, refAt, storeAt, _, atRc, _, _, arity, lps, counts, maj, _, typ, _, len, _, rules⟩ :=
    readRecursor_spec read
  have same := ConstRef.member.inj (show ConstRef.member owner selected.index =
      ConstRef.member own j by assumption)
  obtain ⟨hOwner, hSlot⟩ := same
  subst own j
  have sameRecord : c' = c := Option.some.inj (by exact (show cx.store owner = some c' by assumption).symm.trans selected.held)
  subst c'
  have recEq : rc' = rc := by
    have input : storedRecursorAt cx (.member owner selected.index) = .ok rc := by
      simp only [storedRecursorAt, selected.held]
      have found := inputs.selected
      rw [record, payload, ← (ConstRef.member.inj inputs.reference).2] at found
      simp only [found]
      rfl
    exact Except.ok.inj ((show storedRecursorAt cx (.member owner selected.index) = .ok rc' by assumption).symm.trans input)
  subst rc'
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, first, large⟩ := selected.syntaxOK
  have order : row.1.levelParams = recLevelParams nl rc.lvls.toNat := by
    have eq := congrArg List.length first
    simp only [List.length_range] at eq
    rw [lps, large, ← eq, RecursorLevels.parameters (by simpa using arity)]
  have move : ∀ e val, (recursorReader cx owner c row.1.name row.1.levelParams).read e = .ok val →
      (reader t view owner c nl rc.lvls.toNat).read e = .ok val := by
    intro e val h
    rw [order, name] at h
    exact ReaderReads.exprReader_mono blob (ReaderReads.read_reads checked keys selected.refs h)
  have m := ConstRef.member.inj (maj.symm.trans selected.major)
  refine ⟨name, order, by rw [counts], by rw [counts], by rw [counts], by rw [counts], len, reads,
    move _ _ typ, ?_⟩
  intro j rule atJ
  obtain ⟨_, k, rhs, _, lookup, body, slot⟩ := rules j rule atJ
  have eq := selected.keys j (Array.getElem?_eq_some_iff.mp atJ).1
  rw [m.1, m.2] at lookup
  rw [← selected.fields j k lookup] at eq
  exact ⟨_, slot, eq, rfl, move _ _ body⟩

private theorem position_unique {a' : Address} {rc' : Ixon.Recursor}
    (pos : Position owner c a rc) (pos' : Position owner c a' rc') (sameAddr : a' = a)
    (inj : ∀ (ms : Array Ixon.MutConst) (i j : Nat) (r1 r2 : Ixon.Recursor),
      c.info = .muts ms → ms[i]? = some (.recr r1) → ms[j]? = some (.recr r2) →
      memberAddr owner i (.recr r1) = memberAddr owner j (.recr r2) → i = j) :
    rc' = rc := by
  subst sameAddr
  rcases pos with ⟨rfl, info⟩ | ⟨ms, i, info, slot, addr⟩
  · rcases pos' with ⟨_, info'⟩ | ⟨ms', i', info', _, _⟩
    · rw [info] at info'; exact Ixon.ConstantInfo.recr.inj info'.symm
    · rw [info] at info'; cases info'
  · rcases pos' with ⟨_, info'⟩ | ⟨ms', i', info', slot', addr'⟩
    · rw [info] at info'; cases info'
    · rw [info] at info'
      cases Ixon.ConstantInfo.muts.inj info'
      have eqIdx := inj ms i' i rc' rc info slot' slot (addr'.symm.trans addr)
      subst eqIdx
      exact Ixon.MutConst.recr.inj (Option.some.inj (slot'.symm.trans slot))

/-- A compiled recursor described by the same authenticated record and
    matching constructor keys is aligned with the host's declared row. -/
theorem aligned_compiled {rt : WRoleTable} {st : LoadedEnv} {fallback : List (Key .anon)}
    {cv : Ix.Kernel.ConstantVal .anon} {major pre : Nat} {rules : List FamilyInstallation.Rule}
    {row : Row}
    (reads : ReadsRow t view owner c a rc nl ctorKeys row)
    (pos : Position owner c a rc)
    (uniqueKey : ∀ (a' : Address), keyOf t a' = keyOf t a → a' = a)
    (inj : ∀ (ms : Array Ixon.MutConst) (i j : Nat) (r1 r2 : Ixon.Recursor),
      c.info = .muts ms → ms[i]? = some (.recr r1) → ms[j]? = some (.recr r2) →
      memberAddr owner i (.recr r1) = memberAddr owner j (.recr r2) → i = j)
    (found : compiled.find? (keyOf t a) = some (.recInfo cv major pre rules))
    (desc : Describes view t owner c rt st nl fallback cv major pre rules)
    (sameCtors : ∀ (ck : List (Key .anon)),
      ctorKeysOfRecMajor rt blake3PureWords st (ofIxonConstant c) (ofIxonRec rc) fallback = some ck →
      ∀ j, j < rc.rules.size → ck[j]? = ctorKeys[j]?) :
    Aligned compiled row := by
  obtain ⟨hName, hLps, hP, hMo, hMi, hI, hLen, _, hTyp, hRules⟩ := reads
  obtain ⟨a', rc', ck, pos', cvName, cvLps, cvMajor, cvPre, cvLen, hCk, cvTyp, cvRules⟩ := desc
  have ha : a' = a := uniqueKey a' (cvName.symm.trans (Semantics.Env.find?_name found))
  have hrc : rc' = rc := position_unique pos pos' ha inj
  subst a' rc'
  obtain ⟨rcv, rcounts, rrules⟩ := row
  dsimp only [Aligned, recSlot]
  have hCvEq : cv = { rcv with type := cv.type } := by
    cases cv; cases rcv
    dsimp only [ConstantInfo.toConstantVal, declared, recSlot] at hName hLps cvName cvLps
    congr 1
    · exact cvName.trans hName.symm
    · exact cvLps.trans hLps.symm
  have hMajEq : major = rcounts.params + rcounts.motives + rcounts.minors + rcounts.indices := by
    rw [cvMajor, hP, hMo, hMi, hI]
  have hPreEq : pre = rcounts.params + rcounts.motives + rcounts.minors := by
    rw [cvPre, hP, hMo, hMi]
  refine ⟨cv.type, rules, ?_, cvTyp _ hTyp, cvLen.trans hLen.symm, ?_⟩
  · rw [← hCvEq, ← hMajEq, ← hPreEq, hName]
    exact found
  · intro j r hr
    have hlt : j < rc.rules.size := hLen ▸ (List.getElem?_eq_some_iff.mp hr).1
    have hsrc : rc.rules[j]? = some rc.rules[j] := Array.getElem?_eq_getElem hlt
    obtain ⟨r0, hr0, hck0, hnf0, hrhs0⟩ := hRules j _ hsrc
    cases Option.some.inj (hr0.symm.trans hr)
    obtain ⟨inst, hinst, hck1, hnf1, hannot⟩ := cvRules j _ hsrc
    have hctor : inst.ctor = r.ctor :=
      Option.some.inj (hck1.symm.trans ((sameCtors ck hCk j hlt).trans hck0))
    exact ⟨inst, hinst, hctor, hnf1.trans hnf0.symm, hannot _ hrhs0⟩

private theorem rulesStored_of_forall2 {rulesA rrules : List FamilyInstallation.Rule}
    (h : List.Forall₂ RuleStored rulesA rrules)
    (closed : ∀ r ∈ rrules, r.rhs.looseBVarsBounded 0 = true ∧ r.rhs.hasFvar = false) :
    RulesStored rrules rulesA := by
  refine ⟨h.length_eq, ?_⟩
  induction h with
  | nil => intro j r hr; cases hr
  | @cons rA r restA rest head tail ih =>
    intro j x hx
    cases j with
    | zero =>
      cases Option.some.inj hx
      have hc := closed r (List.mem_cons_self ..)
      exact ⟨rA, rfl, head.1, head.2.1,
        (Decl.annot_of_annotates head.2.2 hc.2 hc.1 0).annotOf hc.1
          (fvarsBelow_zero_of_hasFvar_false hc.2)⟩
    | succ k =>
      exact ih (fun y hy => closed y (List.mem_cons_of_mem _ hy)) k x hx

/-- A native recursor whose stored declaration satisfies `StoredAs` against
    the declared row is aligned with it when the row's expressions are closed. -/
theorem aligned_native {cvA : Ix.Kernel.ConstantVal .anon} {majorA preA : Nat}
    {rulesA : List FamilyInstallation.Rule} {row : Row}
    (found : native.find? row.1.name = some (.recInfo cvA majorA preA rulesA))
    (stored : StoredAs (.recInfo cvA majorA preA rulesA) (declared row))
    (typeClosed : row.1.type.looseBVarsBounded 0 = true ∧ row.1.type.hasFvar = false)
    (rulesClosed : ∀ r ∈ row.2.2, r.rhs.looseBVarsBounded 0 = true ∧ r.rhs.hasFvar = false) :
    Aligned native row := by
  obtain ⟨rcv, rcounts, rrules⟩ := row
  obtain ⟨⟨hName, hLps, hTypAnn⟩, hMaj, hPre, hForall⟩ := stored
  dsimp only [Aligned, recSlot]
  have hCvEq : cvA = { rcv with type := cvA.type } := by
    cases cvA; cases rcv
    dsimp only [ConstantInfo.toConstantVal, declared, recSlot] at hName hLps
    congr 1
  refine ⟨cvA.type, rulesA, ?_,
    (Decl.annot_of_annotates hTypAnn typeClosed.2 typeClosed.1 0).annotOf typeClosed.1
      (fvarsBelow_zero_of_hasFvar_false typeClosed.2),
    rulesStored_of_forall2 hForall rulesClosed⟩
  rw [← hCvEq, ← hMaj, ← hPre]
  exact found

#guard_kernel_axioms aligned_compiled [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms aligned_native [propext, Quot.sound]

end Ix.Cert.BackendAgreement.RecursorAgreement

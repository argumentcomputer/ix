import IxBackendBinders.Families
import IxCCAiur.IxVM.RecursorLevels

/-! # Reading an authenticated compiled recursor

A standalone record has a single self key. A recursor in a mutual
record uses that record's complete table of physical member keys.
Both type and rule expressions use the recursor's parameter order.
-/

set_option autoImplicit false
set_option maxRecDepth 8000

namespace Ix.Cert.BackendAgreement.RecursorReading

open Ix.Kernel Ix.Kernel.Reader Ix.Kernel.Admission IxVM.Refinement IxVM.Consistency
open IxCCAiur.IxVM Wire WireLift IxonWire ClaimVerify VerifySemantics MutualMemberSemantics
open FamilyInstallation AxiomsTreeSemantics
open private Ix.Cert.BackendAgreement.Binders.Decodes.tree from IxBackendBinders.Reading

variable {t : RoleTable} {owner : Address} {c : Ixon.Constant} {view : View}
    {rt : WRoleTable} {st : LoadedEnv} {p : VerifyParams} {s : ByteList} {pc : ParsedWConst}
    {addr : DigestWords} {tree : IdxKeyTree} {r : WRec} {nl : Nat}

def self (t : RoleTable) (owner : Address) (c : Ixon.Constant) : Binders.Self :=
  match c.info with
  | .muts ms => blockSelf t owner ms
  | _ => soloSelf t owner

def reader (t : RoleTable) (view : View) (owner : Address) (c : Ixon.Constant) (nl l : Nat) :=
  exprReader t (fun x => view.env.blobs.get? x) c (recParam (recLevelParams nl l)) (self t owner c)

def Position (owner : Address) (c : Ixon.Constant) (a : Address) (recursor : Ixon.Recursor) : Prop :=
  (a = owner ∧ c.info = .recr recursor) ∨
  ∃ ms i, c.info = .muts ms ∧ ms[i]? = some (.recr recursor) ∧
    a = memberAddr owner i (.recr recursor)

private theorem siteFields (width : owner.hash.size = 32)
    (bytes : ByteListOk s) (parse : parseWConstantWithRefs s = some pc)
    (projected : ofIxonConstant c = pc.c)
    (keys : ∀ x : Address, x.hash.size = 32 →
      keyOfAddr rt (digestWordsOfAddress x) = keyOf t x)
    (site : RecSite rt (digestWordsOfAddress owner) (ofIxonConstant c) addr tree r)
    (st : LoadedEnv) (nl : Nat) :
    Binders.SelfKeysMatch (recCtx rt st (ofIxonConstant c) tree nl r) (self t owner c) ∧
    ∃ a recursor, Position owner c a recursor ∧ ofIxonRec recursor = r ∧ keyOfAddr rt addr = keyOf t a := by
  cases site with
  | direct info =>
    cases source : c.info <;> simp only [ofIxonConstant, source, ofIxonConstInfo] at info
    all_goals cases info
    rw [self, source]
    exact ⟨SelfKeys.singleton rfl (keys _ width), owner, _, .inl ⟨rfl, source⟩, rfl, keys _ width⟩
  | @member r ms i info slot =>
    cases source : c.info <;> simp only [ofIxonConstant, source, ofIxonConstInfo] at info
    all_goals cases info
    rename_i rows
    have shape : pc.c.info = .muts (rows.toList.map ofIxonMutConst) := by
      rw [← projected]
      simp only [ofIxonConstant, source, ofIxonConstInfo]
    have small := ProjectionIndex.memberIndex_lt bytes parse shape slot
    rw [List.getElem?_map, Array.getElem?_toList] at slot
    obtain ⟨m, found, eq⟩ := Option.map_eq_some_iff.mp slot
    cases m with
    | defn | indc => cases eq
    | recr recursor =>
      cases WMutConst.recr.inj eq
      have hash := SelfKeys.member_address (.recr recursor) i small width
      change mutMemberProjAddr _ _ _ (.recr (ofIxonRec recursor)) = _ at hash
      simp only [self, source]
      exact ⟨SelfKeys.member bytes parse projected source width rfl keys, _, recursor,
        .inr ⟨rows, i, source, found, rfl⟩, rfl,
        (congrArg (keyOfAddr rt) hash).trans (keys _ (Blake3.Pure.hash _).property)⟩

/-- Every successful expression read agrees, for types and all rule
    bodies. This includes nested sharing, projection keys and literals. -/
theorem conversion {src : Ixon.Expr} {val ty : Family.Term}
    (checked : t.check = .ok ())
    (valid : PartitionGlue.ParamsByteListOk p) (hashed : SelfHashed view)
    (auth : BlobTrieAuthIn p st.blobs) (clear : ¬ Literal.Clash p view c st.blobs)
    (keys : ∀ x : Address, x.hash.size = 32 →
      keyOfAddr rt (digestWordsOfAddress x) = keyOf t x)
    (width : owner.hash.size = 32) (wf : c.wireWF)
    (bytes : ByteListOk s) (parse : parseWConstantWithRefs s = some pc)
    (projected : ofIxonConstant c = pc.c)
    (site : RecSite rt (digestWordsOfAddress owner) (ofIxonConstant c) addr tree r)
    (read : (reader t view owner c nl r.lvls).read src = .ok ty)
    (slot : term (recCtx rt st (ofIxonConstant c) tree nl r)
      (ofIxonConstant c) (ofIxonExpr src) = some val) :
    val = ty := by
  let conv := recCtx rt st (ofIxonConstant c) tree nl r
  have table : Binders.TablesWith t c conv (recParam (recLevelParams nl r.lvls)) := by
    constructor
    · intro i dep found
      have ref : pc.c.refs[i]? = some (digestWordsOfAddress dep) := by
        rw [← projected]
        simp only [ofIxonConstant, List.getElem?_map, Array.getElem?_toList, found, Option.map_some]
      have small := ProjectionIndex.referenceIndex_lt bytes parse ref
      rw [← projected] at ref
      exact (AxiomsTreeSemantics.idxKeyLookup_buildRefKeysTree rt ref small).trans
        (congrArg some (keys dep (wf.2.2.2.2.1 dep (Array.mem_of_getElem? found))))
    · intro i u found
      exact (RecursorLevels.lookup_eq bytes parse projected nl r.lvls i.toNat).trans found
  have selfKeys := (siteFields width bytes parse projected keys site st nl).1
  have literals : Literal.Aligned c conv (fun x => view.env.blobs.get? x) :=
    Literal.align valid hashed auth clear parse bytes projected rfl
  have dec := (Binders.readRootWith checked read table selfKeys literals).2
  have small : (ofIxonConstant c).sharing.length < 4^16 := by
    rw [projected]
    exact Sharing.count bytes parse
  have history := Sharing.plain conv small
  unfold Binders.RootDecodes at dec
  rw [show c.sharing.size = (ofIxonConstant c).sharing.length by simp [ofIxonConstant]] at dec
  have treeEq : shareTree conv (ofIxonConstant c) =
      buildSharingTreeAux conv 0 .empty (ofIxonConstant c).sharing := by
    unfold shareTree
    cases (ofIxonConstant c).sharing <;> rfl
  change term conv _ _ = _ at slot
  unfold term at slot
  rw [treeEq] at slot
  exact Ix.Cert.BackendAgreement.Binders.Decodes.tree dec history slot

/-- The rule keys are those obtained from the recursor’s actual major.
    The installed count and each field count are checked unconditionally.
    Each successful host reading then agrees up to annotation. -/
def Describes (view : View) (t : RoleTable) (owner : Address) (c : Ixon.Constant)
    (rt : WRoleTable) (st : LoadedEnv) (nl : Nat) (fallback : List (Key .anon))
    (cv : Ix.Kernel.ConstantVal .anon) (major pre : Nat) (rules : List FamilyInstallation.Rule) : Prop :=
  ∃ a rc ctorKeys,
    Position owner c a rc ∧ cv.name = keyOf t a ∧
    cv.levelParams = recLevelParams nl rc.lvls.toNat ∧
    major = rc.params.toNat + rc.motives.toNat + rc.minors.toNat + rc.indices.toNat ∧
    pre = rc.params.toNat + rc.motives.toNat + rc.minors.toNat ∧
    rules.length = rc.rules.size ∧
    ctorKeysOfRecMajor rt blake3PureWords st (ofIxonConstant c) (ofIxonRec rc) fallback = some ctorKeys ∧
    let mr := reader t view owner c nl rc.lvls.toNat
    (∀ ty, mr.read rc.typ = .ok ty → AnnotOf ty cv.type) ∧
    ∀ (j : Nat) source, rc.rules[j]? = some source →
      ∃ installed : FamilyInstallation.Rule,
        rules[j]? = some installed ∧ ctorKeys[j]? = some installed.ctor ∧
        installed.nfields = source.fields.toNat ∧
        ∀ rhs, mr.read source.rhs = .ok rhs → AnnotOf rhs installed.rhs

variable {fallback : List (Key .anon)} {cv : Ix.Kernel.ConstantVal .anon} {major pre : Nat}
    {rules : List FamilyInstallation.Rule} {env : Env .anon} {k : Key .anon}

theorem describes {raw : Family.Info}
    (checked : t.check = .ok ())
    (valid : PartitionGlue.ParamsByteListOk p) (hashed : SelfHashed view)
    (auth : BlobTrieAuthIn p st.blobs) (clear : ¬ Literal.Clash p view c st.blobs)
    (keys : ∀ x : Address, x.hash.size = 32 →
      keyOfAddr rt (digestWordsOfAddress x) = keyOf t x)
    (width : owner.hash.size = 32) (wf : c.wireWF)
    (bytes : ByteListOk s) (parse : parseWConstantWithRefs s = some pc)
    (projected : ofIxonConstant c = pc.c)
    (read : RecRead rt st (digestWordsOfAddress owner) (ofIxonConstant c) nl fallback raw)
    (related : FamilyInstallation.From raw (.recInfo cv major pre rules)) :
    Describes view t owner c rt st nl fallback cv major pre rules := by
  cases read with
  | @mk addr tree r ctorKeys ty rawRules site chosen typ readings =>
    obtain ⟨_, a, rc, position, rfl, key⟩ := siteFields width bytes parse projected keys site st nl
    obtain ⟨name, lps, mi, rp, ann, len, stored⟩ := related
    change cv.name = keyOfAddr rt addr at name
    obtain ⟨size, _, fields⟩ := readings
    refine ⟨a, rc, ctorKeys, position, name.trans key, lps, mi, rp, ?_, chosen, ?_⟩
    · rw [len, ← size]
      simp only [ofIxonRec, List.length_map, Array.length_toList]
    constructor
    · intro input host
      have same := conversion checked valid hashed auth clear keys width wf bytes parse
        projected site (src := rc.typ) host typ
      exact same ▸ ann
    · intro j rule atJ
      have jth : (ofIxonRec rc).rules[j]? = some (ofIxonRecRule rule) := by
        simp only [ofIxonRec, List.getElem?_map, Array.getElem?_toList, atJ, Option.map_some]
      obtain ⟨key, rhs, lookup, converted, atRule⟩ := fields j _ jth
      obtain ⟨entry, found, ctor, nf, exactRhs⟩ := stored j _ atRule
      refine ⟨entry, found, ?_, nf, ?_⟩
      · rw [ctor]
        exact lookup
      intro value read
      have same := conversion checked valid hashed auth clear keys width wf bytes parse
        projected site (src := rule.rhs) read converted
      change AnnotOf rhs entry.rhs at exactRhs
      exact same ▸ exactRhs

/-- A recursor in an accepted compiled check has an actual authenticated
    owner. Its physical source may differ from the family block. -/
theorem checked (W : Type) [SetTheory W] (ok : t.check = .ok ())
    (valid : PartitionGlue.ParamsByteListOk p) (run : CheckRun p rt st env)
    (hashed : SelfHashed view) (auth : BlobTrieAuthIn p st.blobs)
    (keys : ∀ x : Address, x.hash.size = 32 →
      keyOfAddr rt (digestWordsOfAddress x) = keyOf t x)
    (found : env.find? k = some (.recInfo cv major pre rules))
    (ordinary : reservedBasisNames.contains k = false) (named : k.isAux = false) :
    ∃ owner c bytes nl fallback,
      (digestWordsOfAddress owner, bytes) ∈ p.consts ∧
      Address.blake3Pure (byteArrayOfByteList bytes) = owner ∧
      Ixon.deConstantExact (byteArrayOfByteList bytes) = .ok c ∧
      (c.wireWF → Literal.Clash p view c st.blobs ∨
        Describes view t owner c rt st nl fallback cv major pre rules) := by
  obtain ⟨raw, input, comparison⟩ :=
    FamilyInstallation.checked W valid run found (by trivial) ordinary named
  obtain ⟨_, _, _, _, _, fallback, _, _, nl, _, addr, lc, _, _, _, _, _, _, _, data, _, member⟩ := input
  rcases member with ⟨_, physical⟩ | ⟨_, recursor⟩
  · cases physical <;> exact False.elim comparison.2.2
  obtain ⟨bytes, pc, c, _, present, hash, parse, wire, exactRecord, projected⟩ := data
  let owner := Address.blake3Pure (byteArrayOfByteList bytes)
  have width : owner.hash.size = 32 := (Blake3.Pure.hash _).property
  rw [PartitionGlue.blake3PureWords_eq_digestWordsOfAddress] at hash
  subst addr
  rw [← projected] at recursor
  refine ⟨owner, c, bytes, nl, fallback, present, rfl, exactRecord, ?_⟩
  intro wf
  by_cases clash : Literal.Clash p view c st.blobs
  · exact .inl clash
  exact .inr (describes ok valid hashed auth clash keys width wf (valid.2.1 _ present) parse
    (projected.trans wire.symm) recursor comparison)

/-- Opening the recursor's owner in an accepted host file supplies wire
    well-formedness. A different owner image at that address would be
    a concrete collision with the byte string in the compiled run. -/
theorem uniform (W : Type) [SetTheory W] {host : Env .anon} {hostPre : Prelude .anon}
    {limits : Limits} {records : Records} {b : Binding}
    {blobs : Ix.Kernel.Ingress.Blobs} {hint : ConstRef Address → Option ReducibilityHint}
    (accepted : checkUniformWith Address.admissionHash b hostPre limits records blobs hint = .ok host)
    (admitted : admitBinding Address.admissionHash b = .ok t)
    (valid : PartitionGlue.ParamsByteListOk p) (run : CheckRun p rt st env)
    (hashed : SelfHashed view) (auth : BlobTrieAuthIn p st.blobs)
    (keys : ∀ x : Address, x.hash.size = 32 →
      keyOfAddr rt (digestWordsOfAddress x) = keyOf t x)
    (found : env.find? k = some (.recInfo cv major pre rules))
    (ordinary : reservedBasisNames.contains k = false) (named : k.isAux = false) :
    ∃ owner bytes nl fallback,
      (digestWordsOfAddress owner, bytes) ∈ p.consts ∧
      Address.blake3Pure (byteArrayOfByteList bytes) = owner ∧
      ∀ c, OpensRecord records limits owner c →
        (∃ image, (owner, image) ∈ records ∧ ConstBytesCollision p image) ∨
        Literal.Clash p view c st.blobs ∨ Describes view t owner c rt st nl fallback cv major pre rules := by
  have ok := ((admitBinding_ok_iff ..).mp admitted).wellFormed
  obtain ⟨a, actual, bytes, n, ctorKeys, present, hash, parsed, derive⟩ :=
    checked W ok valid run hashed auth keys found ordinary named
  refine ⟨a, bytes, n, ctorKeys, present, hash, ?_⟩
  rintro c ⟨image, row, read⟩
  have digest : Address.blake3Pure image = a := ((checkUniformWith_fidelity W accepted).1.1 _ row).symm
  by_cases eq : byteArrayOfByteList bytes = image
  · have spec := Ixon.Verify.Canonical.deConstant_spec _ _ _ _ read
    have exactRead := (Ixon.Verify.BoundedConstant.deConstant_spec _ _ _ _ spec.1).2.2
    rw [eq] at parsed
    cases Except.ok.inj (parsed.symm.trans exactRead)
    exact .inr (derive spec.2.1)
  exact .inl ⟨image, row, .inl ⟨bytes, by rw [digest]; exact present, eq, hash.trans digest.symm⟩⟩

#guard_kernel_axioms conversion [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms checked [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms uniform [propext, Classical.choice, Quot.sound]

end Ix.Cert.BackendAgreement.RecursorReading

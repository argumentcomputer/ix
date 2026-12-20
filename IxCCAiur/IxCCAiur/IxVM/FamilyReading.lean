import IxCCAiur.IxVM.FamilyOrigin
import IxCCAiur.IxVM.PartitionGlue

/-! # Wire types and rules of checked family declarations -/

set_option autoImplicit false
set_option maxRecDepth 8000

namespace IxCCAiur.IxVM.FamilyInstallation

open Ix.Kernel Wire WireLift IxonWire ClaimVerify VerifySemantics MutualMemberSemantics

def familyCtx (rt : WRoleTable) (st : LoadedEnv) (owner : DigestWords)
    (c : WConstant) (ms : List WMutConst) : ConvCtx :=
  { refsTree := buildIdxDigestTree c.refs
    refKeysTree := buildRefKeysTree rt c.refs
    recurKeysTree := buildIdxKeyTree (mutRecurKeys rt blake3PureWords owner 0 ms)
    univsTree := buildIdxLevelTree (mapWUnivs c.univs)
    blobs := st.blobs }

def shareTree (ctx : ConvCtx) (c : WConstant) : IdxExprTree :=
  match c.sharing with
  | [] => .empty
  | _ :: _ => buildSharingTreeAux ctx 0 .empty c.sharing

def term (ctx : ConvCtx) (c : WConstant) (wire : WExpr) :=
  wExprToKernelExprTreeFuel (shareTree ctx c) ctx wExprDepthFuel wire

/-- Every wire constructor number equals its actual position within the member. -/
inductive MemberRead (rt : WRoleTable) (st : LoadedEnv) (owner : DigestWords)
    (c : WConstant) (ms : List WMutConst) : Info → Prop where
  | former {i : Nat} {ind : WInd} {ty : Term}
      (slot : ms[i]? = some (.indc ind))
      (read : term (familyCtx rt st owner c ms) c ind.typ = some ty) :
      MemberRead rt st owner c ms (.indInfo
        ⟨keyOfAddr rt (mutMemberProjAddr blake3PureWords owner i (.indc ind)),
          levelParamsRange ind.lvls, ty⟩ {})
  | ctor {i : Nat} {ind : WInd} {ct : WCtor} {ty : Term}
      (slot : ms[i]? = some (.indc ind)) (pos : ind.ctors[ct.cidx]? = some ct)
      (read : term (familyCtx rt st owner c ms) c ct.typ = some ty) :
      MemberRead rt st owner c ms (.ctorInfo
        ⟨keyOfAddr rt (mutCtorProjAddr blake3PureWords owner i ct.cidx),
          levelParamsRange ct.lvls, ty⟩ ct.params ct.fields)

variable {rt : WRoleTable} {st : LoadedEnv} {owner : DigestWords} {c : WConstant}
    {ms : List WMutConst} {ind : WInd} {i : Nat}

private theorem ctorRead (slot : ms[i]? = some (.indc ind)) :
    ∀ (cs : List WCtor) (pos : Nat) {out : List Info},
      (∀ k x, cs[k]? = some x → ind.ctors[pos+k]? = some x) →
      convertWCtors rt blake3PureWords owner i (shareTree (familyCtx rt st owner c ms) c)
        (familyCtx rt st owner c ms) cs pos = some out →
      ∀ raw ∈ out, MemberRead rt st owner c ms raw
  | [], _, _, _, h => by cases h; exact fun _ mem => nomatch mem
  | ct :: rest, pos, _, offset, h => by
    unfold convertWCtors at h
    split at h
    · cases h
    rename_i ok
    dsimp only at h
    split at h
    · cases h
    rename_i ty read
    split at h
    · rename_i xs tail
      cases h
      intro raw mem
      cases mem with
      | head =>
        have index : ct.cidx = pos := Nat.eq_of_beq_eq_true ok
        exact .ctor slot (by rw [index]; exact offset 0 ct rfl) read
      | tail _ hit =>
        refine ctorRead slot rest (pos + 1) ?_ tail _ hit
        intro k x inTail
        rw [show pos + 1 + k = pos + (k + 1) by omega]
        exact offset (k + 1) x inTail
    cases h

open private IxCCAiur.IxVM.VerifySemantics.mem_listAppendConstInfo
  from IxCCAiur.IxVM.VerifySemantics

private theorem collectRead :
    ∀ (rest : List WMutConst) (idx : Nat)
      {inds ctors : List Info} {keys np ni nl first},
      (∀ k x, rest[k]? = some x → ms[idx+k]? = some x) →
      convertMutsIndMembers.collectInds rt blake3PureWords owner (familyCtx rt st owner c ms)
        (shareTree (familyCtx rt st owner c ms) c) idx rest = some (inds, ctors, keys, np, ni, nl, first) →
      (∀ raw ∈ inds, MemberRead rt st owner c ms raw) ∧
      (∀ raw ∈ ctors, MemberRead rt st owner c ms raw)
  | [], _, _, _, _, _, _, _, _, _, h => by cases h; simp
  | member :: rest, idx, _, _, _, _, _, _, _, offset, h => by
    have shift : ∀ k x, rest[k]? = some x → ms[idx+1+k]? = some x := by
      intro k x found
      rw [show idx + 1 + k = idx + (k + 1) by omega]
      exact offset (k + 1) x found
    unfold convertMutsIndMembers.collectInds at h
    cases member with
    | defn => cases h
    | recr => exact collectRead rest (idx+1) shift h
    | indc rawInd =>
      dsimp only at h
      split at h
      · cases h
      rename_i ty read
      split at h
      · cases h
      rename_i ctors ctRead
      split at h
      · cases h
      rename_i _ _ _ _ _ _ _ tail
      cases h
      have slot := offset 0 (.indc rawInd) rfl
      obtain ⟨inds, others⟩ := collectRead rest (idx + 1) shift tail
      constructor
      · intro raw mem
        rcases List.mem_cons.mp mem with rfl | later
        · exact .former slot read
        exact inds _ later
      · intro raw mem
        rcases IxCCAiur.IxVM.VerifySemantics.mem_listAppendConstInfo.mp mem with here | later
        · exact ctorRead slot rawInd.ctors 0 (by simp) ctRead _ here
        exact others _ later

theorem members {inds ctors keys np ni nl first}
    (converted : convertMutsIndMembers rt blake3PureWords st owner c ms =
      some (inds, ctors, keys, np, ni, nl, first)) :
    (∀ raw ∈ inds, MemberRead rt st owner c ms raw) ∧
    (∀ raw ∈ ctors, MemberRead rt st owner c ms raw) := by
  unfold convertMutsIndMembers at converted
  split at converted
  · cases converted
  exact collectRead ms 0 (fun _ _ h => by simpa using h) converted

def recCtx (rt : WRoleTable) (st : LoadedEnv) (c : WConstant)
    (recurKeys : IdxKeyTree) (indLvls : Nat) (r : WRec) : ConvCtx :=
  { refsTree := buildIdxDigestTree c.refs
    refKeysTree := buildRefKeysTree rt c.refs
    recurKeysTree := recurKeys
    univsTree := buildIdxLevelTree (mapWUnivsRec (Nat.beq r.lvls (Nat.succ indLvls)) indLvls c.univs)
    blobs := st.blobs }

/-- The recursor can be a standalone record or a physical slot in a recursor block. -/
inductive RecSite (rt : WRoleTable) (owner : DigestWords) (c : WConstant) :
    DigestWords → IdxKeyTree → WRec → Prop where
  | direct {r} (info : c.info = .recr r) :
      RecSite rt owner c owner (idxKeyInsert .empty 0 (keyOfAddr rt owner)) r
  | member {r ms} {j : Nat} (info : c.info = .muts ms) (slot : ms[j]? = some (.recr r)) :
      RecSite rt owner c (mutMemberProjAddr blake3PureWords owner j (.recr r))
        (buildIdxKeyTree (mutRecurKeys rt blake3PureWords owner 0 ms)) r

def RulesRead (ctx : ConvCtx) (c : WConstant) (keys : List (Key .anon))
    (wire : List WRecRule) (out : List Rule) : Prop :=
  wire.length = out.length ∧ keys.length = wire.length ∧
  ∀ (j : Nat) (r : WRecRule), wire[j]? = some r →
    ∃ k rhs, keys[j]? = some k ∧ term ctx c r.rhs = some rhs ∧
      out[j]? = some { ctor := k, nfields := r.fields, ctorParams := 0, fire := .inert, rhs }

private theorem readRules {ctx c keys wire out}
    (converted : convertWRecRules (shareTree ctx c) ctx keys wire = some out) :
    RulesRead ctx c keys wire out := by
  induction keys generalizing wire out with
  | nil =>
    cases wire <;> cases converted
    exact ⟨rfl, rfl, fun _ _ h => nomatch h⟩
  | cons k keys ih =>
    cases wire with
    | nil => cases converted
    | cons rule wire =>
      simp only [convertWRecRules] at converted
      cases body : wExprToKernelExprTreeFuel (shareTree ctx c) ctx wExprDepthFuel rule.rhs with
      | none => rw [body] at converted; cases converted
      | some rhs =>
        rw [body] at converted
        cases next : convertWRecRules (shareTree ctx c) ctx keys wire with
        | none => rw [next] at converted; cases converted
        | some rest =>
          rw [next] at converted
          cases converted
          obtain ⟨len, keyLen, atSlot⟩ := ih next
          refine ⟨congrArg Nat.succ len, congrArg Nat.succ keyLen, ?_⟩
          intro j r found
          cases j with
          | zero =>
            cases found
            exact ⟨k, rhs, rfl, body, rfl⟩
          | succ j => exact atSlot j r found

inductive RecRead (rt : WRoleTable) (st : LoadedEnv) (owner : DigestWords)
    (c : WConstant) (nl : Nat) (fallback : List (Key .anon)) : Info → Prop where
  | mk {addr tree r keys ty rules}
      (site : RecSite rt owner c addr tree r)
      (chosen : ctorKeysOfRecMajor rt blake3PureWords st c r fallback = some keys)
      (type : term (recCtx rt st c tree nl r) c r.typ = some ty)
      (read : RulesRead (recCtx rt st c tree nl r) c keys r.rules rules) :
      RecRead rt st owner c nl fallback (.recInfo
        ⟨keyOfAddr rt addr, recLevelParams nl r.lvls, ty⟩
        (r.params + r.motives + r.minors + r.indices) (r.params + r.motives + r.minors) rules)

private theorem readRec {r : WRec} {addr tree nl keys fallback raw}
    (site : RecSite rt owner c addr tree r)
    (chosen : ctorKeysOfRecMajor rt blake3PureWords st c r fallback = some keys)
    (read : convertWRec (keyOfAddr rt addr) nl keys r c.sharing (buildIdxDigestTree c.refs)
      (buildRefKeysTree rt c.refs) tree c.univs st.blobs = some raw) :
    RecRead rt st owner c nl fallback raw := by
  unfold convertWRec at read
  dsimp only at read
  split at read
  · cases read
  rename_i ty expr
  split at read
  · cases read
  rename_i rr rest
  cases read
  exact .mk site chosen expr (readRules rest)

theorem recursors {nl fallback out}
    (converted : convertFamilyRecursors rt blake3PureWords st owner nl fallback = some out) :
    ∃ lc, constTrieLookup st.consts owner = some lc ∧
      ∀ raw ∈ out, RecRead rt st owner lc.c nl fallback raw := by
  unfold convertFamilyRecursors at converted
  split at converted
  · cases converted
  rename_i lc loaded
  refine ⟨lc, loaded, ?_⟩
  dsimp only at converted
  cases info : lc.c.info with
  | recr r =>
    rw [info] at converted
    dsimp only at converted
    split at converted
    · cases converted
    rename_i keys chosen
    split at converted
    · cases converted
    rename_i raw read
    cases converted
    intro entry hit
    cases List.mem_singleton.mp hit
    exact readRec (.direct info) chosen read
  | muts rms =>
    rw [info] at converted
    dsimp only at converted
    set refs := buildIdxDigestTree lc.c.refs
    set refKeys := buildRefKeysTree rt lc.c.refs
    set recurKeys := buildIdxKeyTree (mutRecurKeys rt blake3PureWords owner 0 rms)
    generalize eq : rms = suffix at converted
    have offset : ∀ k x, suffix[k]? = some x → rms[0+k]? = some x := by simp [eq]
    clear eq
    generalize (0 : Nat) = j at converted offset
    revert converted; revert offset; revert out; revert j
    induction suffix with
    | nil =>
      intro _ _ _ h
      cases h
      exact fun _ hit => nomatch hit
    | cons m rest ih =>
      intro j out offset h
      have shift : ∀ k x, rest[k]? = some x → rms[j+1+k]? = some x := by
        intro k x hit
        rw [show j + 1 + k = j + (k+1) by omega]
        exact offset (k+1) x hit
      unfold convertFamilyRecursors.go at h
      cases m with
      | indc | defn => cases h
      | recr r =>
        dsimp only at h
        split at h
        · cases h
        rename_i keys chosen
        split at h
        · rename_i raw rs read tail
          cases h
          intro entry mem
          rcases List.mem_cons.mp mem with rfl | later
          · exact readRec (.member info (j := j) (offset 0 _ rfl)) chosen read
          exact ih (j+1) shift tail _ later
        cases h
  | _ => rw [info] at converted; cases converted

/-- The constant is read from the same parameter index as the checker.
    Its exact Ixon decoding projects to the wire constant it used. -/
def Authenticated (p : VerifyParams) (addr : DigestWords) (c : WConstant) : Prop :=
  ∃ bytes pc exactRecord, p.index.readConst addr = some bytes ∧
    (addr, bytes) ∈ p.consts ∧ blake3PureWords bytes = addr ∧
    parseWConstantWithRefs bytes = some pc ∧ pc.c = c ∧
    Ixon.deConstantExact (byteArrayOfByteList bytes) = .ok exactRecord ∧
    ofIxonConstant exactRecord = c

private theorem authenticated {p : VerifyParams} {addr : DigestWords} {lc : LoadedConst}
    (valid : PartitionGlue.ParamsByteListOk p) (inv : LoadedEnvInv p.index st)
    (hit : constTrieLookup st.consts addr = some lc) :
    Authenticated p addr lc.c := by
  obtain ⟨bytes, pc, loaded, parsed, proj⟩ := inv.consts _ _ hit
  obtain ⟨mem, hashed⟩ := readAuth_sound loaded
  have here := index_consts_mem mem
  obtain ⟨decl, read, exactProjection⟩ :=
    parseWConstantWithRefs_refines_deConstantExact_byteList (valid.2.1 _ here) parsed
  exact ⟨bytes, pc, decl, loaded, here, hashed, parsed, proj, read, exactProjection.trans proj⟩

/-- The physical family and its recursor owner both occur in the authenticated
    input. The loaded reverse index selects the recursor owner and conversion
    supplies its actual constructor keys. -/
def FamilySource (p : VerifyParams) (rt : WRoleTable) (st : LoadedEnv) (raw : Info) : Prop :=
  ∃ owner lc ms indInfos ctorInfos keys np ni nl first recOwner recLC recInfos,
    constTrieLookup st.consts owner = some lc ∧ Authenticated p owner lc.c ∧ lc.c.info = .muts ms ∧
    convertMutsIndMembers rt blake3PureWords st owner lc.c ms =
      some (indInfos, ctorInfos, keys, np, ni, nl, first) ∧
    addrDigestLookup st.recursorBlocks owner = some recOwner ∧
    constTrieLookup st.consts recOwner = some recLC ∧ Authenticated p recOwner recLC.c ∧
    convertFamilyRecursors rt blake3PureWords st recOwner nl keys = some recInfos ∧
    ((raw ∈ indInfos ∨ raw ∈ ctorInfos) ∧ MemberRead rt st owner lc.c ms raw ∨
      raw ∈ recInfos ∧ RecRead rt st recOwner recLC.c nl keys raw)

theorem fromBlock {p : VerifyParams} {block : List Info} {np : Nat} {raw : Info}
    (valid : PartitionGlue.ParamsByteListOk p) (inv : LoadedEnvInv p.index st)
    (built : Converted rt st (.indDecl block np)) (mem : raw ∈ block) :
    FamilySource p rt st raw := by
  obtain ⟨addr, lc, members', hit, info, converted⟩ := built
  unfold convertMutsIndBlock at converted
  split at converted
  · cases converted
  rename_i inds ctors keys numParams numIdxs nl first rows
  split at converted
  · cases converted
  rename_i recOwner chosen
  split at converted
  · cases converted
  split at converted
  · cases converted
  split at converted
  · cases converted
  rename_i recInfos recs
  cases converted
  obtain ⟨recLC, recHit, recRead⟩ := recursors recs
  obtain ⟨indRead, ctorRead'⟩ := members rows
  refine ⟨addr, lc, members', inds, ctors, keys, _, numIdxs, nl, first, recOwner, recLC, recInfos,
    hit, authenticated valid inv hit, info, rows, chosen, recHit, authenticated valid inv recHit, recs, ?_⟩
  rcases IxCCAiur.IxVM.VerifySemantics.mem_listAppendConstInfo.mp mem with former | rest
  · exact .inl ⟨.inl former, indRead _ former⟩
  rcases IxCCAiur.IxVM.VerifySemantics.mem_listAppendConstInfo.mp rest with ctor | recursor
  · exact .inl ⟨.inr ctor, ctorRead' _ ctor⟩
  exact .inr ⟨recursor, recRead _ recursor⟩

/-- A lookup in this very run identifies the raw family member, its
    installed header and the records from which the checker read it. -/
theorem checked (V : Type) [SetTheory V] {p : VerifyParams} {env : StoreEnv} {k : Key .anon} {ci : Info}
    (valid : PartitionGlue.ParamsByteListOk p) (run : CheckRun p rt st env)
    (found : env.find? k = some ci) (family : IsFamily ci)
    (ordinary : reservedBasisNames.contains k = false) (named : k.isAux = false) :
    ∃ raw, FamilySource p rt st raw ∧ From raw ci := by
  obtain ⟨_, _, converted, raw, mem, relation⟩ := lookup V run found family ordinary named
  exact ⟨raw, fromBlock valid run.2.2.1 converted mem, relation⟩

#guard_kernel_axioms checked [propext, Classical.choice, Quot.sound]

end IxCCAiur.IxVM.FamilyInstallation

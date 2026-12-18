import IxCCAiur.IxVM.VerifySemantics
import IxCCAiur.IxVM.AxiomsTreeSemantics

/-!
# Mutual definition block members: typed provenance and the `no-False` consumer theorem

`VerifySemantics.DeclFromLoaded` gives a member of a mutual definition block only a name and a
kind (its fourth disjunct leaves the member's type and value free), and
`AxiomsTreeSemantics.IsRefFalseConst` demands a singleton `.defn` / `.axio` record. The consumer
theorem `verify_check_no_False_runHashed_anyAdvice` therefore says nothing about a constant that
is a member of a mutual definition block.

This file adds, beside the existing theorems and without changing any of them:

* `MutsDefnMemberDecl` / `MutsDefnMemberTyped`: the declaration `convertMutsDefnBlock` emits for
  member `idx` of a loaded `.muts` block has the block's projection key as its name, the member's
  level count, the conversion of the member's wire type under the block's root context as its
  type, and the conversion of the member's wire value as its value (a `.defn`-kind member may
  carry the structure-projection rewrite instead, exactly as a singleton may).
* `buildDeclsFromLoaded_decl_typed`: every declaration `buildDeclsFromLoaded` emits is a typed
  block member, a singleton, or not a definition-like declaration at all.
* `verify_check_selfContained_semantic_typed` / `verify_checkEnv_selfContained_semantic_typed`:
  the two headline theorems again, with `ConstOriginTyped` (which implies `ConstOriginInLoaded`)
  in the last conjunct.
* `mutsDefnMember_keptIn_of_origin_runHashed`: the block-member twin of
  `singleton_keptIn_of_origin_runHashed`.
* `verify_check_no_False_mutMember_runHashed_anyAdvice` and its `CheckEnv` twin: an accepted
  self-contained claim whose target (or seed) is member `idx` of a mutual definition block whose
  wire type is the constant bound to `False` yields a run-hashed BLAKE3 collision.
* `isRefFalseMutMember_satisfiable`: the predicate `IsRefFalseMutMember` those two theorems take
  is inhabited by a synthetic one-member block (a witness for that hypothesis alone, not for an
  accepting run).

Scope. The member theorems are stated for `idx < 128`, the range in which the canonical `TagN(0)`
index of the projection record is a single byte; that is the only injectivity fact about
`serWProjConstant` proved here. Members of mutual inductive blocks (formers, constructors,
recursors) are not covered: their declarations go through `convertMutsIndBlock` and
`IndBlockMemberOrigin` still fixes only their names.
-/

set_option autoImplicit false

namespace IxCCAiur.IxVM.MutualMemberSemantics

open Ix.Kernel
open Ix.Kernel.Semantics
open Ix.Kernel.Model
open Ix.Kernel.SetModel
open IxCCAiur.IxVM
open IxCCAiur.IxVM.Wire
open IxCCAiur.IxVM.IxonWire
open IxCCAiur.IxVM.ClaimVerify
open IxCCAiur.IxVM.Soundness
open IxCCAiur.IxVM.WireLift
open IxCCAiur.IxVM.VerifySemantics
open IxCCAiur.IxVM.AxiomsTreeSemantics

universe w

/-! ## Section 1: The member projection record `serWProjConstant 7 idx none blk` -/

private theorem tagNHdr_0_256_small {v : Nat} (h : v < 128) : tagNHdr 0 256 v = v := by
  show (0 * 256 + v) % 256 = v
  omega

/-- Shape of a canonical `TagN(0)` integer: the single byte `v` when `v < 128`, and a header
byte `≥ 128` otherwise. -/
private theorem prependTagN0_cases (v : Nat) (rest : ByteList) :
    (v < 128 ∧ prependTagN0 v rest = .cons v rest) ∨
    (128 ≤ v ∧ ∃ hd tl, prependTagN0 v rest = .cons hd tl ∧ 128 ≤ hd) := by
  unfold prependTagN0 prependTagNSmall
  dsimp only
  cases h1 : Nat.blt v 128 with
  | true =>
    have hlt : v < 128 := Nat.le_of_ble_eq_true h1
    refine Or.inl ⟨hlt, ?_⟩
    show ByteList.cons (tagNHdr 0 256 v) rest = ByteList.cons v rest
    rw [tagNHdr_0_256_small hlt]
  | false =>
    have hge : 128 ≤ v := by
      cases Nat.lt_or_ge v 128 with
      | inl hlt =>
        unfold Nat.blt at h1; rw [Nat.ble_eq_true_of_le hlt] at h1; cases h1
      | inr hge => exact hge
    refine Or.inr ⟨hge, ?_⟩
    dsimp only
    cases h2 : Nat.blt v 16512 with
    | true =>
      have hlt2 : v < 16512 := Nat.le_of_ble_eq_true h2
      refine ⟨_, _, rfl, ?_⟩
      show 128 ≤ (0 * 256 + (128 + (v - 128) / 256)) % 256
      omega
    | false =>
      dsimp only
      cases Nat.blt v 82048 with
      | true => exact ⟨_, _, rfl, by decide⟩
      | false =>
        dsimp only
        cases Nat.blt v 16859264 with
        | true => exact ⟨_, _, rfl, by decide⟩
        | false => exact ⟨_, _, rfl, by decide⟩

private theorem prependTagN4_13_4 (rest : ByteList) :
    prependTagN4 13 4 rest = .cons 212 rest := rfl

private theorem prependTagN4_13_5 (rest : ByteList) :
    prependTagN4 13 5 rest = .cons 213 rest := rfl

private theorem prependTagN4_13_6 (rest : ByteList) :
    prependTagN4 13 6 rest = .cons 214 rest := rfl

private theorem prependTagN4_13_7 (rest : ByteList) :
    prependTagN4 13 7 rest = .cons 215 rest := rfl

/-- A constructor (`4`), recursor (`5`) or inductive (`6`) projection record is never the bytes of
a definition projection record (`7`): the first byte is `208 + variant`. -/
theorem serWProjConstant_ne_of_variant {v idx' idx : Nat} {optCidx : Option Nat}
    {blk' blk : DigestWords} (hv : v = 4 ∨ v = 5 ∨ v = 6) :
    serWProjConstant v idx' optCidx blk' ≠ serWProjConstant 7 idx none blk := by
  intro h
  have hL : ∃ X, serWProjConstant v idx' optCidx blk' = prependTagN4 13 v X := by
    unfold serWProjConstant
    cases optCidx <;> exact ⟨_, rfl⟩
  have hR : ∃ Y, serWProjConstant 7 idx none blk = prependTagN4 13 7 Y := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ := hL
  obtain ⟨Y, hY⟩ := hR
  rw [hX, hY, prependTagN4_13_7] at h
  rcases hv with rfl | rfl | rfl
  · rw [prependTagN4_13_4] at h
    injection h with hb
    exact absurd hb (by decide)
  · rw [prependTagN4_13_5] at h
    injection h with hb
    exact absurd hb (by decide)
  · rw [prependTagN4_13_6] at h
    injection h with hb
    exact absurd hb (by decide)

/-- **Injectivity of the definition projection record on single-byte indices.** With `idx < 128`
the record `serWProjConstant 7 idx none blk` determines both `idx` and `blk`. -/
theorem serWProjConstant7_inj {idx' idx : Nat} {blk' blk : DigestWords}
    (hIdx : idx < 128) (hOk' : DigestWordsOk blk') (hOk : DigestWordsOk blk)
    (h : serWProjConstant 7 idx' none blk' = serWProjConstant 7 idx none blk) :
    idx' = idx ∧ blk' = blk := by
  have hL : serWProjConstant 7 idx' none blk' =
      .cons 215 (prependTagN0 idx'
        (prependDigestWords blk' (.cons 0 (.cons 0 (.cons 0 (.cons 0 .nil)))))) := rfl
  have hR : serWProjConstant 7 idx none blk =
      .cons 215 (prependTagN0 idx
        (prependDigestWords blk (.cons 0 (.cons 0 (.cons 0 (.cons 0 .nil)))))) := rfl
  rw [hL, hR] at h
  injection h with _ hTail
  rcases prependTagN0_cases idx
      (prependDigestWords blk (.cons 0 (.cons 0 (.cons 0 (.cons 0 .nil))))) with
    ⟨_, hEq⟩ | ⟨hge, _⟩
  · rw [hEq] at hTail
    rcases prependTagN0_cases idx'
        (prependDigestWords blk' (.cons 0 (.cons 0 (.cons 0 (.cons 0 .nil))))) with
      ⟨_, hEq'⟩ | ⟨_, hd, tl, hEq', hhd⟩
    · rw [hEq'] at hTail
      injection hTail with hIdxEq hDig
      refine ⟨hIdxEq, ?_⟩
      have hParse := congrArg parseAddrWords hDig
      rw [parseAddrWords_prependDigestWords hOk', parseAddrWords_prependDigestWords hOk] at hParse
      exact congrArg ParseAddrWords.addr hParse
    · rw [hEq'] at hTail
      injection hTail with hHd
      exact absurd hIdx (by omega)
  · exact absurd hIdx (Nat.not_lt.mpr hge)

/-- A definition projection record parses, if at all, as a `.dPrj` record: never as a singleton
definition, axiom, quotient, recursor or `.muts` block. -/
theorem serWProjConstant7_parse_dPrj {idx : Nat} {blk : DigestWords} {pc : ParsedWConst}
    (hp : parseWConstantWithRefs (serWProjConstant 7 idx none blk) = some pc) :
    ∃ i b, pc.c.info = .dPrj i b := by
  have hvTag : ∀ (rest : ByteList),
      (parseWConstInfo wireParseFuel emptyWConstRefs (prependTagN4 13 7 rest)).ok = true →
      ∃ i b, (parseWConstInfo wireParseFuel emptyWConstRefs (prependTagN4 13 7 rest)).val =
        .dPrj i b := by
    intro rest hok
    have hred : parseWConstInfo wireParseFuel emptyWConstRefs (prependTagN4 13 7 rest) =
        parseWConstFlag13 wireParseFuel 7 emptyWConstRefs rest := rfl
    rw [hred] at hok ⊢
    unfold parseWConstFlag13 at hok ⊢
    dsimp only at hok ⊢
    cases h1 : (parseTagN0Small rest).ok <;> rw [h1] at hok
    · exact nomatch hok
    · dsimp only at hok ⊢
      cases h2 : (parseAddrWords (parseTagN0Small rest).rest).ok <;> rw [h2] at hok
      · exact nomatch hok
      · exact ⟨_, _, rfl⟩
  unfold parseWConstantWithRefs at hp
  dsimp only at hp
  unfold serWProjConstant at hp
  dsimp only at hp
  split at hp; · exact nomatch hp
  rename_i hok
  have hprj := hvTag _ hok
  split at hp; · exact nomatch hp
  split at hp; · exact nomatch hp
  split at hp; · exact nomatch hp
  split at hp; · exact nomatch hp
  split at hp; · exact nomatch hp
  split at hp; · exact nomatch hp
  split at hp; · exact nomatch hp
  split at hp; · exact nomatch hp
  split at hp
  · cases hp; exact hprj
  · exact nomatch hp

/-! ## Section 2: Typed builder provenance for mutual definition members -/

/-- The root conversion context `convertMutsDefnBlock` builds once for the `.muts` block `c`
(members `ms`) stored at `blockAddr`. -/
def mutsDefnRootCtx (rt : WRoleTable) (mk : AddrModelTrie) (blobs : BlobTrie)
    (blockAddr : DigestWords) (c : WConstant) (ms : List WMutConst) : RootConvCtx :=
  mkRootConvCtx
    ({ refsTree := buildIdxDigestTree c.refs
       refKeysTree := buildRefKeysTreeWith rt mk c.refs
       recurKeysTree := buildIdxKeyTree (mutRecurKeys rt blake3PureWords blockAddr 0 ms)
       univsTree := buildIdxLevelTree (mapWUnivs c.univs)
       blobs := blobs } : ConvCtx)
    c.binders false 0 c.sharing

/-- **Typed shape of the declaration emitted for one mutual definition member.**
`d` is the declaration for the wire definition `wd`, member `idx` of the block `c` at `blockAddr`,
converted under the root context `rctx`:

* its name is the key of the member's projection address `serWProjConstant 7 idx none blockAddr`;
* its level parameters are `levelParamsRange wd.lvls`;
* its type is the conversion of `wd.typ` at root slot `2 * idx`;
* its value is the conversion `valE` of `wd.value` at root slot `2 * idx + 1`, except that a safe
  `.defn`-kind member with a structure-projection target (`wProjDefnTarget? c wd = some _`) may
  carry the projection rewrite `valR` instead (the same allowance `DeclMatchesSingleton` makes).
-/
def MutsDefnMemberDecl (rt : WRoleTable) (mk : AddrModelTrie) (blockAddr : DigestWords)
    (c : WConstant) (rctx : RootConvCtx) (idx : Nat) (wd : WDef)
    (d : Declaration .anon) : Prop :=
  ∃ (cv : ConstantVal .anon) (valE : Ix.Kernel.Expr .anon),
    cv.name = keyOfAddrWith rt mk (blake3PureWords (serWProjConstant 7 idx none blockAddr)) ∧
    cv.levelParams = levelParamsRange wd.lvls ∧
    (convertRootSlotCtx rctx (2 * idx) wd.typ).toExpr? = some cv.type ∧
    (convertRootSlotCtx rctx (2 * idx + 1) wd.value).toExpr? = some valE ∧
    ((wd.kind = .defn ∧ wd.safety = .safe ∧ ∃ hint : ReducibilityHint,
        (d = .defnDecl cv valE hint ∨
         ∃ (valR : Ix.Kernel.Expr .anon) (pTgt : DigestWords × Nat),
           wProjDefnTarget? c wd = some pTgt ∧ d = .defnDecl cv valR hint)) ∨
     (wd.kind = .thm ∧ d = .thmDecl cv valE) ∨
     (wd.kind = .opaq ∧ wd.safety ≠ .unsaf ∧ d = .opaqueDecl cv valE))

/-- Typed provenance of a declaration emitted for member `idx` of the mutual definition block
loaded at `blockAddr` in `st`. -/
def MutsDefnMemberTyped (rt : WRoleTable) (st : LoadedEnv) (blockAddr : DigestWords) (idx : Nat)
    (d : Declaration .anon) : Prop :=
  ∃ (blkLC : LoadedConst) (ms : List WMutConst) (wd : WDef),
    constTrieLookup st.consts blockAddr = some blkLC ∧
    blkLC.c.info = .muts ms ∧
    ms[idx]? = some (.defn wd) ∧
    MutsDefnMemberDecl rt st.modelKeys blockAddr blkLC.c
      (mutsDefnRootCtx rt st.modelKeys st.blobs blockAddr blkLC.c ms) idx wd d

/-- Singleton source of a declaration (the content of the second disjunct of `DeclFromLoaded`,
with the record kind stated as an equation). -/
def SingletonDeclOrigin (rt : WRoleTable) (st : LoadedEnv) (d : Declaration .anon) : Prop :=
  ∃ (srcAddr : DigestWords) (lc : LoadedConst) (d₀ : Declaration .anon) (pre1 : Bool),
    constTrieLookup st.consts srcAddr = some lc ∧
    ((∃ wd, lc.c.info = .defn wd) ∨ (∃ a, lc.c.info = .axio a) ∨ (∃ q, lc.c.info = .quot q)) ∧
    wSingletonToDeclPreWith rt st.modelKeys srcAddr lc.c (hintOfTag lc.hintTag) st.blobs =
      some (d₀, pre1) ∧
    (d = d₀ ∨
      ∃ (cv : ConstantVal .anon) (valE valR : Ix.Kernel.Expr .anon) (hint : ReducibilityHint),
        d₀ = .defnDecl cv valE hint ∧ d = .defnDecl cv valR hint)

/-- **Typed provenance of every declaration emitted by `buildDeclsFromLoaded`:** a
definition-like declaration (`defnDecl`, `thmDecl`, `opaqueDecl`) is a typed member of a loaded
mutual definition block or comes from a singleton record. -/
def DeclTypedOrigin (rt : WRoleTable) (st : LoadedEnv) (d : Declaration .anon) : Prop :=
  (∃ (blockAddr : DigestWords) (idx : Nat), MutsDefnMemberTyped rt st blockAddr idx d) ∨
  SingletonDeclOrigin rt st d ∨
  (match d with
   | .defnDecl _ _ _ | .thmDecl _ _ | .opaqueDecl _ _ => False
   | _ => True)

private theorem exists_getElem?_of_mem' {α : Type _} {a : α} {l : List α} (h : a ∈ l) :
    ∃ k : Nat, l[k]? = some a := by
  induction l with
  | nil => exact nomatch h
  | cons hd tl ih =>
    cases h with
    | head => exact ⟨0, rfl⟩
    | tail _ ht =>
      obtain ⟨k, hk⟩ := ih ht
      exact ⟨k + 1, hk⟩

private theorem mem_listRevPrependDecl' {xs acc : List (Declaration .anon)}
    {d : Declaration .anon} :
    d ∈ listRevPrependDecl xs acc ↔ d ∈ xs ∨ d ∈ acc := by
  induction xs generalizing acc with
  | nil => simp [listRevPrependDecl]
  | cons hd tl ih =>
    unfold listRevPrependDecl
    rw [ih]
    simp only [List.mem_cons]
    tauto

private theorem mem_listReverseDecl' {xs : List (Declaration .anon)} {d : Declaration .anon} :
    d ∈ listReverseDecl xs ↔ d ∈ xs := by
  unfold listReverseDecl
  rw [mem_listRevPrependDecl']
  simp

/-- Positional typed provenance of `convertMutsDefnBlock.go`: the `k`-th emitted declaration is
the typed declaration of the `k`-th remaining member, at block index `idx0 + k`. -/
private theorem convertMutsDefnBlock_go_typed
    (rt : WRoleTable) (st : LoadedEnv) (blockAddr : DigestWords) (c : WConstant)
    (rctx : RootConvCtx) :
    ∀ (idx0 ro0 : Nat) (ms' : List WMutConst) (ds : List (Declaration .anon)) (p : Bool),
      ro0 = 2 * idx0 →
      convertMutsDefnBlock.go rt blake3PureWords st blockAddr rctx idx0 ro0 ms' = some (ds, p) →
      ∀ (k : Nat) (d : Declaration .anon), ds[k]? = some d →
        ∃ (wd : WDef) (j : Nat), j = idx0 + k ∧ ms'[k]? = some (.defn wd) ∧
          MutsDefnMemberDecl rt st.modelKeys blockAddr c rctx j wd d
  | _, _, [], _, _, _, h => by
    unfold convertMutsDefnBlock.go at h
    cases h
    intro k d hk
    simp at hk
  | idx0, ro0, .defn wd :: rest, ds, p, hro, h => by
    unfold convertMutsDefnBlock.go at h; dsimp only at h
    split at h; · exact nomatch h
    rename_i decl p1 hdOpt
    split at h; · exact nomatch h
    rename_i restDs pRest hrest
    cases h
    have hdecl : MutsDefnMemberDecl rt st.modelKeys blockAddr c rctx idx0 wd decl := by
      subst hro
      split at hdOpt; · exact nomatch hdOpt
      rename_i tyE hTy
      split at hdOpt; · exact nomatch hdOpt
      rename_i valE hVal
      cases hdk : wd.kind with
      | defn =>
        rw [hdk] at hdOpt; dsimp only at hdOpt
        cases hds : wd.safety with
        | safe =>
          rw [hds] at hdOpt; dsimp only at hdOpt
          obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj hdOpt.symm)
          exact ⟨⟨keyOfAddrWith rt st.modelKeys
              (blake3PureWords (serWProjConstant 7 idx0 none blockAddr)),
            levelParamsRange wd.lvls, tyE⟩, valE, rfl, rfl, hTy, hVal,
            Or.inl ⟨hdk, hds, _, Or.inl rfl⟩⟩
        | unsaf | part => rw [hds] at hdOpt; exact nomatch hdOpt
      | thm =>
        rw [hdk] at hdOpt; dsimp only at hdOpt
        obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj hdOpt.symm)
        exact ⟨⟨keyOfAddrWith rt st.modelKeys
            (blake3PureWords (serWProjConstant 7 idx0 none blockAddr)),
          levelParamsRange wd.lvls, tyE⟩, valE, rfl, rfl, hTy, hVal,
          Or.inr (Or.inl ⟨hdk, rfl⟩)⟩
      | opaq =>
        rw [hdk] at hdOpt; dsimp only at hdOpt
        cases hds : wd.safety with
        | unsaf => rw [hds] at hdOpt; exact nomatch hdOpt
        | safe =>
          rw [hds] at hdOpt; dsimp only at hdOpt
          obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj hdOpt.symm)
          exact ⟨⟨keyOfAddrWith rt st.modelKeys
              (blake3PureWords (serWProjConstant 7 idx0 none blockAddr)),
            levelParamsRange wd.lvls, tyE⟩, valE, rfl, rfl, hTy, hVal,
            Or.inr (Or.inr ⟨hdk, (by rw [hds]; exact fun hne => nomatch hne), rfl⟩)⟩
        | part =>
          rw [hds] at hdOpt; dsimp only at hdOpt
          obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj hdOpt.symm)
          exact ⟨⟨keyOfAddrWith rt st.modelKeys
              (blake3PureWords (serWProjConstant 7 idx0 none blockAddr)),
            levelParamsRange wd.lvls, tyE⟩, valE, rfl, rfl, hTy, hVal,
            Or.inr (Or.inr ⟨hdk, (by rw [hds]; exact fun hne => nomatch hne), rfl⟩)⟩
    intro k d hk
    cases k with
    | zero =>
      have hk' : some decl = some d := hk
      cases hk'
      exact ⟨wd, idx0, rfl, rfl, hdecl⟩
    | succ k =>
      have hk' : restDs[k]? = some d := hk
      obtain ⟨wd', j, hj, hget, hmem⟩ := convertMutsDefnBlock_go_typed rt st blockAddr c rctx
        (Nat.succ idx0) (Nat.add ro0 2) rest restDs pRest
        (by subst hro; show 2 * idx0 + 2 = 2 * (idx0 + 1); omega) hrest k d hk'
      exact ⟨wd', j, by omega, hget, hmem⟩
  | _, _, .indc _ :: _, _, _, _, h => by unfold convertMutsDefnBlock.go at h; exact nomatch h
  | _, _, .recr _ :: _, _, _, _, h => by unfold convertMutsDefnBlock.go at h; exact nomatch h

private theorem convertMutsDefnBlock_typed {rt : WRoleTable} {st : LoadedEnv}
    {blockAddr : DigestWords} {c : WConstant} {ms : List WMutConst}
    {ds : List (Declaration .anon)} {p : Bool}
    (h : convertMutsDefnBlock rt blake3PureWords st blockAddr c ms = some (ds, p)) :
    ∀ (k : Nat) (d : Declaration .anon), ds[k]? = some d →
      ∃ (wd : WDef) (j : Nat), j = 0 + k ∧ ms[k]? = some (.defn wd) ∧
        MutsDefnMemberDecl rt st.modelKeys blockAddr c
          (mutsDefnRootCtx rt st.modelKeys st.blobs blockAddr c ms) j wd d := by
  unfold convertMutsDefnBlock at h; dsimp only at h
  exact convertMutsDefnBlock_go_typed rt st blockAddr c
    (mutsDefnRootCtx rt st.modelKeys st.blobs blockAddr c ms) 0 0 ms ds p rfl h

private theorem tryProjRewriteDefn_target {rt : WRoleTable} {st : LoadedEnv}
    {trie : FinalTrie .anon} {c : WConstant} {wd : WDef} {cv : ConstantVal .anon}
    {valE valR : Ix.Kernel.Expr .anon}
    (h : tryProjRewriteDefn rt blake3PureWords st trie c wd cv valE = some valR) :
    ∃ pTgt, wProjDefnTarget? c wd = some pTgt := by
  unfold tryProjRewriteDefn at h
  cases hpt : wProjDefnTarget? c wd with
  | none => rw [hpt] at h; exact nomatch h
  | some pTgt => exact ⟨pTgt, rfl⟩

/-- `rewriteMutsDefnDecls` preserves positional typed provenance: it replaces only the value of a
`.defnDecl` at a position whose member has a structure-projection target. -/
private theorem rewriteMutsDefnDecls_typed {rt : WRoleTable} {st : LoadedEnv}
    {trie : FinalTrie .anon} {blockAddr : DigestWords} {c : WConstant} {rctx : RootConvCtx} :
    ∀ (ms' : List WMutConst) (ds : List (Declaration .anon)) (pre needPU : Bool) (idx0 : Nat),
      (∀ (k : Nat) (d : Declaration .anon), ds[k]? = some d →
        ∃ (wd : WDef) (j : Nat), j = idx0 + k ∧ ms'[k]? = some (.defn wd) ∧
          MutsDefnMemberDecl rt st.modelKeys blockAddr c rctx j wd d) →
      ∀ (k : Nat) (d : Declaration .anon),
        (rewriteMutsDefnDecls rt blake3PureWords st trie c ms' ds pre needPU).1[k]? = some d →
        ∃ (wd : WDef) (j : Nat), j = idx0 + k ∧ ms'[k]? = some (.defn wd) ∧
          MutsDefnMemberDecl rt st.modelKeys blockAddr c rctx j wd d
  | [], _, _, _, _, hds, k, d, hk => hds k d hk
  | _ :: _, [], _, _, _, _, k, d, hk => by
    have hk' : ([] : List (Declaration .anon))[k]? = some d := hk
    simp at hk'
  | m :: msRest, d₀ :: dsRest, pre, needPU, idx0, hds, k, d, hk => by
    obtain ⟨wd, j0, hj0, hm0, hmem0⟩ := hds 0 d₀ rfl
    have hmEq : m = .defn wd := Option.some.inj hm0
    subst hmEq
    have htl : ∀ (k' : Nat) (d' : Declaration .anon), dsRest[k']? = some d' →
        ∃ (wd' : WDef) (j : Nat), j = (idx0 + 1) + k' ∧ msRest[k']? = some (.defn wd') ∧
          MutsDefnMemberDecl rt st.modelKeys blockAddr c rctx j wd' d' := by
      intro k' d' hk'
      obtain ⟨wd', j, hj, hget, hmem⟩ := hds (k' + 1) d' hk'
      exact ⟨wd', j, by omega, hget, hmem⟩
    have hih := rewriteMutsDefnDecls_typed (rt := rt) (st := st) (trie := trie)
      (blockAddr := blockAddr) (c := c) (rctx := rctx) msRest dsRest pre needPU (idx0 + 1) htl
    have hcons : ∀ (hd : Declaration .anon),
        MutsDefnMemberDecl rt st.modelKeys blockAddr c rctx j0 wd hd →
        (hd :: (rewriteMutsDefnDecls rt blake3PureWords st trie c msRest dsRest pre needPU).1)[k]? =
          some d →
        ∃ (wd' : WDef) (j : Nat), j = idx0 + k ∧
          (WMutConst.defn wd :: msRest)[k]? = some (.defn wd') ∧
          MutsDefnMemberDecl rt st.modelKeys blockAddr c rctx j wd' d := by
      intro hd hhdMem hkc
      cases k with
      | zero =>
        have h0 : some hd = some d := hkc
        cases h0
        exact ⟨wd, j0, hj0, rfl, hhdMem⟩
      | succ k =>
        have h1 : (rewriteMutsDefnDecls rt blake3PureWords st trie c msRest dsRest pre
            needPU).1[k]? = some d := hkc
        obtain ⟨wd', j, hj, hget, hmem⟩ := hih k d h1
        exact ⟨wd', j, by omega, hget, hmem⟩
    unfold rewriteMutsDefnDecls at hk
    dsimp only at hk
    cases d₀ with
    | defnDecl cv valE hint =>
      dsimp only at hk
      cases htry : tryProjRewriteDefn rt blake3PureWords st trie c wd cv valE with
      | none =>
        rw [htry] at hk
        exact hcons _ hmem0 hk
      | some valR =>
        rw [htry] at hk
        refine hcons (.defnDecl cv valR hint) ?_ hk
        obtain ⟨pTgt, hpt⟩ := tryProjRewriteDefn_target htry
        obtain ⟨cv₀, valE₀, hname, hlvls, hTy, hVal, hshape⟩ := hmem0
        rcases hshape with ⟨hk1, hs1, _, hd⟩ | ⟨_, hd⟩ | ⟨_, _, hd⟩
        · have hcv : cv₀ = cv := by
            rcases hd with hd | ⟨_, _, _, hd⟩
            · exact (Declaration.defnDecl.inj hd).1.symm
            · exact (Declaration.defnDecl.inj hd).1.symm
          rw [hcv] at hname hlvls hTy
          exact ⟨cv, valE₀, hname, hlvls, hTy, hVal,
            Or.inl ⟨hk1, hs1, hint, Or.inr ⟨valR, pTgt, hpt, rfl⟩⟩⟩
        · exact nomatch hd
        · exact nomatch hd
    | axiomDecl _ | thmDecl _ _ | opaqueDecl _ _ | basisDecl _ | indDecl _ _ | quotDecl _ _ =>
      exact hcons _ hmem0 hk

/-- A `.muts` inductive block converts, if at all, to an `.indDecl`. -/
private theorem convertMutsIndBlock_isInd {rt : WRoleTable}
    {hashWordsFn : ByteList → DigestWords} {st : LoadedEnv}
    {trieOpt : Option (FinalTrie .anon)} {blockAddr : DigestWords}
    {c : WConstant} {ms : List WMutConst} {natOps : Bool} {d : Declaration .anon}
    (h : convertMutsIndBlock rt hashWordsFn st trieOpt blockAddr c ms natOps = some d) :
    ∃ block nP, d = .indDecl block nP := by
  unfold convertMutsIndBlock at h
  cases hnd : wMutConstsNoDefn ms with
  | false => rw [hnd] at h; exact nomatch h
  | true =>
    rw [hnd] at h; dsimp only at h
    split at h; · exact nomatch h
    cases hmr : addrDigestLookup st.modelRecBlocks blockAddr with
    | some recBlock =>
      rw [hmr] at h; dsimp only at h
      split at h; · exact nomatch h
      split at h; · exact nomatch h
      split at h; · exact nomatch h
      cases h
      exact ⟨_, _, rfl⟩
    | none =>
      rw [hmr] at h; dsimp only at h
      split at h; · exact nomatch h
      split at h; · exact nomatch h
      split at h
      · split at h
        · cases h; exact ⟨_, _, rfl⟩
        · exact nomatch h
      · cases h; exact ⟨_, _, rfl⟩

/-- **Typed builder backward provenance:** every declaration emitted by
`buildDeclsFromLoaded rt blake3PureWords st` satisfies `DeclTypedOrigin rt st`. Proved by the
same induction as `VerifySemantics.buildDeclsFromLoaded_decl_source`, with the typed invariant. -/
theorem buildDeclsFromLoaded_decl_typed {rt : WRoleTable} {st : LoadedEnv}
    {ds : List (Declaration .anon)} {ev : Evidences .anon} {preOk : Bool}
    (h : buildDeclsFromLoaded rt blake3PureWords st = some (ds, ev, preOk)) :
    ∀ d ∈ ds, DeclTypedOrigin rt st d := by
  unfold buildDeclsFromLoaded at h
  dsimp only at h
  split at h; · exact nomatch h
  rename_i ds' pre1 hbl
  have hdsEq : ds = ds' := by
    split at h
    · cases h; rfl
    · split at h
      · exact nomatch h
      · split at h
        · cases h; rfl
        · exact nomatch h
  subst hdsEq
  have hrevInv : ∀ d ∈ ([] : List (Declaration .anon)), DeclTypedOrigin rt st d :=
    fun _ hm => nomatch hm
  generalize (.empty : AddrNatTrie) = emitted at hbl
  generalize ([] : List (Declaration .anon)) = revDs at hbl hrevInv
  generalize true = pre0 at hbl
  generalize false = pu0 at hbl
  generalize (KeyTrie.empty : KeyTrie .anon Bool) = seen0 at hbl
  generalize st.order = ord at hbl
  revert hrevInv; revert hbl; revert seen0; revert pu0; revert pre0; revert revDs; revert emitted
  induction ord with
  | nil =>
    intro _ _ _ _ _ hbl hrevInv
    unfold buildDeclsFromLoaded.buildList at hbl
    cases hbl
    intro d hm
    exact hrevInv d (mem_listReverseDecl'.mp hm)
  | cons addr rest ih =>
    intro emitted revDs _ _ _ hbl hrevInv
    unfold buildDeclsFromLoaded.buildList at hbl
    cases hasm : addrSetContains st.assumedSet addr with
    | true => rw [hasm] at hbl; exact ih _ _ _ _ _ hbl hrevInv
    | false =>
      rw [hasm] at hbl; dsimp only at hbl
      cases hlk : constTrieLookup st.consts addr with
      | none => rw [hlk] at hbl; exact nomatch hbl
      | some lc =>
        rw [hlk] at hbl; dsimp only at hbl
        cases hinfo : lc.c.info with
        | defn wd =>
          rw [hinfo] at hbl; dsimp only at hbl
          cases hsing : wSingletonToDeclPreWith rt st.modelKeys addr lc.c (hintOfTag lc.hintTag) st.blobs with
          | none => rw [hsing] at hbl; exact nomatch hbl
          | some res =>
            rw [hsing] at hbl; dsimp only at hbl
            have hOrigD : DeclTypedOrigin rt st res.1 :=
              Or.inr (Or.inl ⟨addr, lc, res.1, res.2, hlk, Or.inl ⟨wd, hinfo⟩, hsing, Or.inl rfl⟩)
            have hCons : ∀ x ∈ res.1 :: revDs, DeclTypedOrigin rt st x := by
              intro x hx; cases hx with | head => exact hOrigD | tail _ ht => exact hrevInv x ht
            cases hmod : isModeledProjDefn st lc.c wd with
            | false => rw [hmod] at hbl; exact ih _ _ _ _ _ hbl hCons
            | true =>
              rw [hmod] at hbl; dsimp only at hbl
              cases hd : res.1 with
              | defnDecl cv valE hint =>
                rw [hd] at hbl; dsimp only at hbl
                split at hbl; · exact nomatch hbl
                split at hbl
                · rename_i valR _
                  have hOrigR : DeclTypedOrigin rt st (.defnDecl cv valR hint) :=
                    Or.inr (Or.inl ⟨addr, lc, res.1, res.2, hlk, Or.inl ⟨wd, hinfo⟩, hsing,
                      Or.inr ⟨cv, valE, valR, hint, hd, rfl⟩⟩)
                  split at hbl
                  · apply ih _ _ _ _ _ hbl
                    intro x hx
                    cases hx with
                    | head => exact hOrigR
                    | tail _ ht1 =>
                      cases ht1 with
                      | head => exact Or.inr (Or.inr trivial)
                      | tail _ ht2 => exact hrevInv x ht2
                  · apply ih _ _ _ _ _ hbl
                    intro x hx
                    cases hx with
                    | head => exact hOrigR
                    | tail _ ht => exact hrevInv x ht
                · rw [hd] at hCons; exact ih _ _ _ _ _ hbl hCons
              | axiomDecl _ | thmDecl _ _ | opaqueDecl _ _ | basisDecl _ | indDecl _ _ | quotDecl _ _ =>
                rw [hd] at hbl hCons; exact ih _ _ _ _ _ hbl hCons
        | axio a =>
          rw [hinfo] at hbl; dsimp only at hbl
          cases hsing : wSingletonToDeclPreWith rt st.modelKeys addr lc.c (hintOfTag lc.hintTag) st.blobs with
          | none => rw [hsing] at hbl; exact nomatch hbl
          | some res =>
            rw [hsing] at hbl; dsimp only at hbl
            apply ih _ _ _ _ _ hbl
            intro x hx
            cases hx with
            | head =>
              exact Or.inr (Or.inl ⟨addr, lc, res.1, res.2, hlk, Or.inr (Or.inl ⟨a, hinfo⟩), hsing,
                Or.inl rfl⟩)
            | tail _ ht => exact hrevInv x ht
        | quot q =>
          rw [hinfo] at hbl; dsimp only at hbl
          cases hsing : wSingletonToDeclPreWith rt st.modelKeys addr lc.c (hintOfTag lc.hintTag) st.blobs with
          | none => rw [hsing] at hbl; exact nomatch hbl
          | some res =>
            rw [hsing] at hbl; dsimp only at hbl
            apply ih _ _ _ _ _ hbl
            intro x hx
            cases hx with
            | head =>
              exact Or.inr (Or.inl ⟨addr, lc, res.1, res.2, hlk, Or.inr (Or.inr ⟨q, hinfo⟩), hsing,
                Or.inl rfl⟩)
            | tail _ ht => exact hrevInv x ht
        | recr r =>
          rw [hinfo] at hbl; dsimp only at hbl
          split at hbl
          · exact ih _ _ _ _ _ hbl hrevInv
          · exact nomatch hbl
        | cPrj _ _ _ | rPrj _ _ | iPrj _ _ | dPrj _ _ =>
          rw [hinfo] at hbl; exact ih _ _ _ _ _ hbl hrevInv
        | muts ms =>
          rw [hinfo] at hbl; dsimp only at hbl
          cases hemit : addrSetContains emitted addr with
          | true => rw [hemit] at hbl; exact ih _ _ _ _ _ hbl hrevInv
          | false =>
            rw [hemit] at hbl; dsimp only at hbl
            cases hindc : mutsHasIndc ms with
            | true =>
              rw [hindc] at hbl; dsimp only at hbl
              split at hbl; · exact nomatch hbl
              split at hbl
              · split at hbl
                · exact ih _ _ _ _ _ hbl hrevInv
                · exact nomatch hbl
              · cases h1 : convertMutsIndBlock rt blake3PureWords st none addr lc.c ms with
                | some dInd =>
                  rw [h1] at hbl; dsimp only at hbl
                  obtain ⟨blk, nP, rfl⟩ := convertMutsIndBlock_isInd h1
                  have hIndCons : ∀ x ∈ Declaration.indDecl blk nP :: revDs, DeclTypedOrigin rt st x := by
                    intro x hx
                    cases hx with
                    | head => exact Or.inr (Or.inr trivial)
                    | tail _ ht => exact hrevInv x ht
                  split at hbl
                  · exact ih _ _ _ _ _ hbl hIndCons
                  · split at hbl
                    · exact ih _ _ _ _ _ hbl hIndCons
                    · exact nomatch hbl
                | none =>
                  rw [h1] at hbl; dsimp only at hbl
                  cases hplan : planDeclsFinalLoop false
                      { trie := KeyTrie.empty, env := Env.empty, revPlanned := [] }
                      (listReverseDecl revDs) with
                  | none => rw [hplan] at hbl; exact nomatch hbl
                  | some acc =>
                    rw [hplan] at hbl; dsimp only at hbl
                    cases h2 : convertMutsIndBlock rt blake3PureWords st (some acc.trie) addr lc.c ms with
                    | none => rw [h2] at hbl; exact nomatch hbl
                    | some dInd =>
                      rw [h2] at hbl; dsimp only at hbl
                      obtain ⟨blk, nP, rfl⟩ := convertMutsIndBlock_isInd h2
                      have hIndCons : ∀ x ∈ Declaration.indDecl blk nP :: revDs, DeclTypedOrigin rt st x := by
                        intro x hx
                        cases hx with
                        | head => exact Or.inr (Or.inr trivial)
                        | tail _ ht => exact hrevInv x ht
                      split at hbl
                      · exact ih _ _ _ _ _ hbl hIndCons
                      · split at hbl
                        · exact ih _ _ _ _ _ hbl hIndCons
                        · exact nomatch hbl
            | false =>
              rw [hindc] at hbl; dsimp only at hbl
              cases hallR : mutsAllRecr ms with
              | true =>
                rw [hallR] at hbl; dsimp only at hbl
                split at hbl
                · exact ih _ _ _ _ _ hbl hrevInv
                · exact nomatch hbl
              | false =>
                rw [hallR] at hbl; dsimp only at hbl
                cases hdef : convertMutsDefnBlock rt blake3PureWords st addr lc.c ms with
                | none => rw [hdef] at hbl; exact nomatch hbl
                | some res =>
                  rw [hdef] at hbl; dsimp only at hbl
                  have hDefTyped := convertMutsDefnBlock_typed hdef
                  have hMember : ∀ (x : Declaration .anon) (k : Nat) (wd : WDef) (j : Nat),
                      j = 0 + k → ms[k]? = some (.defn wd) →
                      MutsDefnMemberDecl rt st.modelKeys addr lc.c
                        (mutsDefnRootCtx rt st.modelKeys st.blobs addr lc.c ms) j wd x →
                      DeclTypedOrigin rt st x := by
                    intro x k wd j hj hget hmem
                    have hjk : j = k := by omega
                    rw [hjk] at hmem
                    exact Or.inl ⟨addr, k, lc, ms, wd, hlk, hinfo, hget, hmem⟩
                  cases hmp : mutsHasModeledProjDefn st lc.c ms with
                  | false =>
                    rw [hmp] at hbl; dsimp only at hbl
                    apply ih _ _ _ _ _ hbl
                    intro x hx
                    rcases mem_listRevPrependDecl'.mp hx with h1 | h2
                    · obtain ⟨k, hk⟩ := exists_getElem?_of_mem' h1
                      obtain ⟨wd, j, hj, hget, hmem⟩ := hDefTyped k x hk
                      exact hMember x k wd j hj hget hmem
                    · exact hrevInv x h2
                  | true =>
                    rw [hmp] at hbl; dsimp only at hbl
                    split at hbl; · exact nomatch hbl
                    rename_i acc _
                    have hRwTyped := rewriteMutsDefnDecls_typed (rt := rt) (st := st)
                      (trie := acc.trie) (blockAddr := addr) (c := lc.c)
                      (rctx := mutsDefnRootCtx rt st.modelKeys st.blobs addr lc.c ms)
                      ms res.1 res.2 false 0 hDefTyped
                    split at hbl
                    · apply ih _ _ _ _ _ hbl
                      intro x hx
                      rcases mem_listRevPrependDecl'.mp hx with h1 | h2
                      · obtain ⟨k, hk⟩ := exists_getElem?_of_mem' h1
                        obtain ⟨wd, j, hj, hget, hmem⟩ := hRwTyped k x hk
                        exact hMember x k wd j hj hget hmem
                      · cases h2 with
                        | head => exact Or.inr (Or.inr trivial)
                        | tail _ ht => exact hrevInv x ht
                    · apply ih _ _ _ _ _ hbl
                      intro x hx
                      rcases mem_listRevPrependDecl'.mp hx with h1 | h2
                      · obtain ⟨k, hk⟩ := exists_getElem?_of_mem' h1
                        obtain ⟨wd, j, hj, hget, hmem⟩ := hRwTyped k x hk
                        exact hMember x k wd j hj hget hmem
                      · exact hrevInv x h2

/-! ## Section 3: The two headline semantic theorems with typed provenance

`VerifySemantics.CheckSelfContainedSemantic` hides the declaration list the run built, so typed
provenance cannot be recovered from `verify_check_selfContained_semantic` after the fact. The two
predicates below repeat `CheckSelfContainedSemantic` / `CheckEnvSelfContainedSemantic` word for
word with `ConstOriginTyped` in place of `ConstOriginInLoaded` in the last conjunct, and the two
theorems repeat the original proofs with `buildDeclsFromLoaded_decl_typed` added.
`checkSelfContainedSemanticTyped_to_semantic` and its `CheckEnv` twin show the new predicates
imply the original ones. -/

/-- Combined builder + kernel provenance of a stored constant, with typed builder provenance:
`ConstOriginInLoaded` plus `DeclTypedOrigin` for the same declaration. -/
def ConstOriginTyped (rt : WRoleTable) (st : LoadedEnv) (ci : ConstantInfo .anon) : Prop :=
  ∃ d : Declaration .anon, DeclFromLoaded rt st d ∧ DeclTypedOrigin rt st d ∧ StoredFromDecl d ci

theorem constOriginTyped_to_inLoaded {rt : WRoleTable} {st : LoadedEnv}
    {ci : ConstantInfo .anon} (h : ConstOriginTyped rt st ci) : ConstOriginInLoaded rt st ci := by
  obtain ⟨d, hFrom, _, hStored⟩ := h
  exact ⟨d, hFrom, hStored⟩

private theorem default_loadedEnv_inv' (s : Store) :
    LoadedEnvInv s (default : LoadedEnv) where
  consts := fun _ _ h => nomatch h
  blobs := fun _ _ h => nomatch h
  recs := fun _ _ h => nomatch h
  modelKeysAux := modelKeysOnlyAux_empty
  modelKeysNoAdv := fun _ => rfl
  modelKeysFromAdvice := modelKeysFromAdviceStore_empty
  assumedEmpty := rfl

private theorem default_loadedEnv_visitedStrict' (s : Store) :
    ∀ addr, addrSetContains (default : LoadedEnv).orderSet addr = true ∨
        addrSetContains (AddrNatTrie.empty) addr = true →
      AuthConstStore s addr := by
  intro a ha
  rcases ha with ho | hv
  · exact nomatch ho
  · exact nomatch hv

private theorem index_advice_empty' {p : VerifyParams} (h : p.advice = []) :
    p.index.advice = .empty := by
  unfold VerifyParams.index
  simp [h, blobTrieOfList]

private theorem not_exit_mem_mkWorkItems' (enf : Bool) :
    ∀ (xs : List DigestWords) (a : DigestWords) (b : Bool),
      WorkItem.exit a b ∉ mkWorkItems enf xs
  | [], _, _, h => nomatch h
  | _ :: tl, a, b, h => by
    unfold mkWorkItems at h
    cases h with
    | tail _ hrest => exact not_exit_mem_mkWorkItems' enf tl a b hrest

private theorem anyAddrIsInertRole_eq_false' {rt : WRoleTable} :
    ∀ {xs : List DigestWords},
      anyAddrIsInertRole rt xs = false →
      ∀ a ∈ xs, addrIsInertRole rt a = false
  | [], _, _, hm => nomatch hm
  | a :: rest, h, a', hm => by
    unfold anyAddrIsInertRole at h
    cases h1 : addrIsInertRole rt a with
    | true => rw [h1] at h; exact nomatch h
    | false =>
      rw [h1] at h
      cases hm with
      | head => exact h1
      | tail _ htl => exact anyAddrIsInertRole_eq_false' h a' htl

/-- `VerifySemantics.CheckSelfContainedSemantic` with `ConstOriginTyped` in the last conjunct. -/
def CheckSelfContainedSemanticTyped (V : Type w) [SetTheory V]
    (p : VerifyParams) (d : DigestWords) : Prop :=
  blake3PureWords p.claim = d ∧
  ∃ (hdr : ClaimHeader) (pCtx : ParseClaimContext) (pTarget : ParseAddrWords)
    (pAsm : ParseOptAddrWords) (rt : WRoleTable) (st : LoadedEnv) (env : Env .anon),
    parseClaimHeader p.claim = hdr ∧
    hdr.ok = true ∧
    hdr.kind = .check ∧
    isCheckValidator hdr.validator = true ∧
    parseClaimContext hdr.rest = pCtx ∧
    pCtx.ok = true ∧
    parseAddrWords pCtx.rest = pTarget ∧
    pTarget.ok = true ∧
    parseOptAddrWords pTarget.rest = pAsm ∧
    pAsm.ok = true ∧
    pAsm.hasAddr = false ∧
    checkTrailingEvalRootStore p.index hdr.validator pAsm.rest = true ∧
    (ByteListOk p.claim → (hdr.validator = 3 ∨ hdr.validator = 4) →
      Ix.Claim.de (byteArrayOfByteList p.claim) =
        .ok (.check
          { spec := addressOfDigestWords specDigestWords
            binding := addressOfDigestWords pCtx.bindingAddr
            axioms := if pCtx.hasAxioms then some (addressOfDigestWords pCtx.axiomsAddr) else none
            bindingAssumed := Nat.beq hdr.validator 4
            literalClass := false }
          (addressOfDigestWords pTarget.addr)
          none)) ∧
    AuthRoleTableIn p pCtx.bindingAddr rt ∧
    (pCtx.hasAxioms = true → ∃ axLeaves, AuthATreeIn p pCtx.axiomsAddr axLeaves) ∧
    addrIsInertRole rt pTarget.addr = false ∧
    EnvModelT V .verified env ∧
    KernelModelBundle V env ∧
    Nonempty (Ix.Kernel.Model V env) ∧
    Ix.Kernel.Consistent env ∧
    SeedStoredInEnv rt p env pTarget.addr ∧
    LoadedEnvInv p.index st ∧
    BlobTrieAuthIn p st.blobs ∧
    (p.advice = [] → st.modelKeys = .empty) ∧
    ModelKeysNoRoleBound rt st.modelKeys ∧
    (∀ ci ∈ env.consts, ConstOriginTyped rt st ci)


/-- `VerifySemantics.CheckEnvSelfContainedSemantic` with `ConstOriginTyped` in the last conjunct. -/
def CheckEnvSelfContainedSemanticTyped (V : Type w) [SetTheory V]
    (p : VerifyParams) (d : DigestWords) : Prop :=
  blake3PureWords p.claim = d ∧
  ∃ (hdr : ClaimHeader) (pCtx : ParseClaimContext) (pRoot : ParseAddrWords)
    (pAsm : ParseOptAddrWords) (rt : WRoleTable) (st : LoadedEnv)
    (seeds : List DigestWords) (env : Env .anon),
    parseClaimHeader p.claim = hdr ∧
    hdr.ok = true ∧
    hdr.kind = .checkEnv ∧
    isCheckValidator hdr.validator = true ∧
    parseClaimContext hdr.rest = pCtx ∧
    pCtx.ok = true ∧
    parseAddrWords pCtx.rest = pRoot ∧
    pRoot.ok = true ∧
    parseOptAddrWords pRoot.rest = pAsm ∧
    pAsm.ok = true ∧
    pAsm.hasAddr = false ∧
    checkTrailingEvalRootStore p.index hdr.validator pAsm.rest = true ∧
    (ByteListOk p.claim → (hdr.validator = 3 ∨ hdr.validator = 4) →
      Ix.Claim.de (byteArrayOfByteList p.claim) =
        .ok (.checkEnv
          { spec := addressOfDigestWords specDigestWords
            binding := addressOfDigestWords pCtx.bindingAddr
            axioms := if pCtx.hasAxioms then some (addressOfDigestWords pCtx.axiomsAddr) else none
            bindingAssumed := Nat.beq hdr.validator 4
            literalClass := false }
          (addressOfDigestWords pRoot.addr)
          none)) ∧
    AuthRoleTableIn p pCtx.bindingAddr rt ∧
    (pCtx.hasAxioms = true → ∃ axLeaves, AuthATreeIn p pCtx.axiomsAddr axLeaves) ∧
    AuthATreeIn p pRoot.addr seeds ∧
    seeds ≠ [] ∧
    EnvModelT V .verified env ∧
    KernelModelBundle V env ∧
    Nonempty (Ix.Kernel.Model V env) ∧
    Ix.Kernel.Consistent env ∧
    (∀ a ∈ seeds, addrIsInertRole rt a = false ∧ SeedStoredInEnv rt p env a) ∧
    LoadedEnvInv p.index st ∧
    BlobTrieAuthIn p st.blobs ∧
    (p.advice = [] → st.modelKeys = .empty) ∧
    ModelKeysNoRoleBound rt st.modelKeys ∧
    (∀ ci ∈ env.consts, ConstOriginTyped rt st ci)


/-- **Self-contained `Check` semantic soundness with typed provenance.** Same hypotheses and
same proof as `VerifySemantics.verify_check_selfContained_semantic`; the conclusion carries
`ConstOriginTyped` for every stored constant. -/
theorem verify_check_selfContained_semantic_typed (V : Type w) [SetTheory V]
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 : Nat}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 = 1)
    (hKind : (parseClaimHeader p.claim).kind = .check)
    (hNoAsm : claimStoreFrontier p.index d0 d1 d2 d3 d4 d5 d6 d7 = none) :
    CheckSelfContainedSemanticTyped V p ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ := by
  unfold IxCCAiur.IxVM.verify verifyClaimStore at h
  cases hrc : p.index.readClaim ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ with
  | none => rw [hrc] at h; exact nomatch h
  | some claimBytes =>
    rw [hrc] at h; dsimp only at h
    obtain ⟨hcb, hhash⟩ := readClaim_sound hrc
    have hclaimEq : p.index.claim = p.claim := rfl
    rw [hclaimEq] at hcb
    subst hcb
    set hdr := parseClaimHeader p.claim with hhdr
    cases hok : hdr.ok with
    | false => rw [hok] at h; exact nomatch h
    | true =>
      rw [hok] at h; dsimp only at h
      rw [hKind] at h; dsimp only at h
      have hNoAsmC : checkStoreFrontier p.index hdr.validator hdr.rest = none := by
        unfold claimStoreFrontier at hNoAsm
        rw [hrc] at hNoAsm; dsimp only at hNoAsm
        rw [← hhdr, hok, hKind] at hNoAsm
        exact hNoAsm
      unfold verifyCheckStore at h
      cases hprep : prepareCheckStore p.index hdr.validator hdr.rest with
      | none => rw [hprep] at h; exact nomatch h
      | some prep =>
        rw [hprep] at h
        cases prep with
        | compositional rt st _ =>
          have hsome : checkStoreFrontier p.index hdr.validator hdr.rest = some (rt, st) := by
            unfold checkStoreFrontier; rw [hprep]
          rw [hNoAsmC] at hsome; exact nomatch hsome
        | selfContained rt st seeds ds ev preOk =>
          dsimp only at h
          cases hrun : runCertifiedKernelTrie preOk ev ds with
          | none => rw [hrun] at h; exact nomatch h
          | some res =>
            obtain ⟨ctx, env⟩ := res
            rw [hrun] at h; dsimp only at h
            cases hseeds : seedsStored rt blake3PureWords st ctx.trie seeds with
            | false => rw [hseeds] at h; exact nomatch h
            | true =>
              unfold prepareCheckStore at hprep
              cases hval : isCheckValidator hdr.validator with
              | false => rw [hval] at hprep; exact nomatch hprep
              | true =>
                rw [hval] at hprep; dsimp only at hprep
                set pCtx := parseClaimContext hdr.rest with hpCtx
                cases hcok : pCtx.ok with
                | false => rw [hcok] at hprep; exact nomatch hprep
                | true =>
                  rw [hcok] at hprep; dsimp only at hprep
                  set pTarget := parseAddrWords pCtx.rest with hpTarget
                  cases htok : pTarget.ok with
                  | false => rw [htok] at hprep; exact nomatch hprep
                  | true =>
                    rw [htok] at hprep; dsimp only at hprep
                    set pAsm := parseOptAddrWords pTarget.rest with hpAsm
                    cases haok : pAsm.ok with
                    | false => rw [haok] at hprep; exact nomatch hprep
                    | true =>
                      rw [haok] at hprep; dsimp only at hprep
                      cases htr : checkTrailingEvalRootStore p.index hdr.validator pAsm.rest with
                      | false => rw [htr] at hprep; exact nomatch hprep
                      | true =>
                        rw [htr] at hprep; dsimp only at hprep
                        cases hax : axiomsTreeOkStore p.index pCtx.hasAxioms pCtx.axiomsAddr with
                        | false => rw [hax] at hprep; exact nomatch hprep
                        | true =>
                          rw [hax] at hprep; dsimp only at hprep
                          cases hrt : loadRoleTableStore p.index pCtx.bindingAddr with
                          | none => rw [hrt] at hprep; exact nomatch hprep
                          | some rt' =>
                            rw [hrt] at hprep; dsimp only at hprep
                            cases hinert : addrIsInertRole rt' pTarget.addr with
                            | true => rw [hinert] at hprep; exact nomatch hprep
                            | false =>
                              rw [hinert] at hprep; dsimp only at hprep
                              cases hasm : pAsm.hasAddr with
                              | true =>
                                rw [hasm] at hprep; try dsimp only at hprep
                                split at hprep; · exact nomatch hprep
                                split at hprep; · exact nomatch hprep
                                split at hprep; · exact nomatch hprep
                                split at hprep; · exact nomatch hprep
                                split at hprep; · exact nomatch hprep
                                split at hprep; · exact nomatch hprep
                                cases hprep
                              | false =>
                                rw [hasm] at hprep; try dsimp only at hprep
                                split at hprep
                                · exact nomatch hprep
                                · split at hprep
                                  · exact nomatch hprep
                                  · rename_i hcol
                                    split at hprep
                                    · exact nomatch hprep
                                    · split at hprep
                                      · exact nomatch hprep
                                      · rename_i hbd
                                        cases hprep
                                        obtain ⟨_, _, hfind, _, _, _, _, hEnv, _⟩ :=
                                          PrimEqnsBridge.runCertifiedKernelTrie_facts V hrun
                                        have hB := kernelModelBundle_of_envModelT V hEnv
                                        obtain ⟨hMod, hCons⟩ := model_and_consistent_of_bundle V hB
                                        obtain ⟨hInv, hNoRole, _⟩ := collectStoreFuel_selfContained_authStrict claimWalkFuel hcol
                                          (default_loadedEnv_inv' p.index)
                                          (modelKeysNoRoleBound_empty rt)
                                          (default_loadedEnv_visitedStrict' p.index)
                                          (fun _ _ hm => by cases hm with | tail _ hm' => exact nomatch hm')
                                        have hTargetStored : SeedStoredInEnv rt p env pTarget.addr :=
                                          seedsStored_sound hInv.consts hfind hseeds pTarget.addr (List.Mem.head [])
                                        have hOrig : ∀ ci ∈ env.consts, ConstOriginTyped rt st ci := by
                                          intro ci hci
                                          obtain ⟨d, hdMem, hStored⟩ := runCertifiedKernelTrie_keptIn V hrun ci hci
                                          exact ⟨d, buildDeclsFromLoaded_decl_source hbd d hdMem, buildDeclsFromLoaded_decl_typed hbd d hdMem, hStored⟩
                                        refine ⟨hhash, hdr, pCtx, pTarget, pAsm, rt, st, env,
                                          hhdr.symm, hok, hKind, hval, hpCtx.symm, hcok,
                                          hpTarget.symm, htok, hpAsm.symm, haok, hasm, htr,
                                          ?_, loadRoleTableStore_sound hrt, ?_, hinert,
                                          hEnv, hB, hMod, hCons, hTargetStored,
                                          hInv, blobTrieAuthStrict_to_verifyParams hInv.blobs,
                                          fun hadv => hInv.modelKeysNoAdv (index_advice_empty' hadv),
                                          hNoRole, hOrig⟩
                                        · intro hByteOk hVal34
                                          have hEnd := (checkTrailingEvalRootStore_3_4 hVal34).mp htr
                                          have hDe := wireCheck_refines_claimDe hByteOk hhdr.symm hok hKind hVal34
                                            hpCtx.symm hcok hpTarget.symm htok hpAsm.symm haok hEnd
                                          simpa only [hasm, Bool.false_eq_true, ↓reduceIte] using hDe
                                        · intro hhasAx
                                          rw [hhasAx] at hax
                                          exact axiomsTreeOkStore_sound hax

/-- **Self-contained `CheckEnv` semantic soundness with typed provenance.** Same hypotheses and
same proof as `VerifySemantics.verify_checkEnv_selfContained_semantic`; the conclusion carries
`ConstOriginTyped` for every stored constant. -/
theorem verify_checkEnv_selfContained_semantic_typed (V : Type w) [SetTheory V]
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 : Nat}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 = 1)
    (hKind : (parseClaimHeader p.claim).kind = .checkEnv)
    (hNoAsm : claimStoreFrontier p.index d0 d1 d2 d3 d4 d5 d6 d7 = none) :
    CheckEnvSelfContainedSemanticTyped V p ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ := by
  unfold IxCCAiur.IxVM.verify verifyClaimStore at h
  cases hrc : p.index.readClaim ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ with
  | none => rw [hrc] at h; exact nomatch h
  | some claimBytes =>
    rw [hrc] at h; dsimp only at h
    obtain ⟨hcb, hhash⟩ := readClaim_sound hrc
    have hclaimEq : p.index.claim = p.claim := rfl
    rw [hclaimEq] at hcb
    subst hcb
    set hdr := parseClaimHeader p.claim with hhdr
    cases hok : hdr.ok with
    | false => rw [hok] at h; exact nomatch h
    | true =>
      rw [hok] at h; dsimp only at h
      rw [hKind] at h; dsimp only at h
      have hNoAsmC : checkEnvStoreFrontier p.index hdr.validator hdr.rest = none := by
        unfold claimStoreFrontier at hNoAsm
        rw [hrc] at hNoAsm; dsimp only at hNoAsm
        rw [← hhdr, hok, hKind] at hNoAsm
        exact hNoAsm
      unfold verifyCheckEnvStore at h
      cases hprep : prepareCheckEnvStore p.index hdr.validator hdr.rest with
      | none => rw [hprep] at h; exact nomatch h
      | some prep =>
        rw [hprep] at h
        cases prep with
        | compositional rt st _ =>
          have hsome : checkEnvStoreFrontier p.index hdr.validator hdr.rest = some (rt, st) := by
            unfold checkEnvStoreFrontier; rw [hprep]
          rw [hNoAsmC] at hsome; exact nomatch hsome
        | selfContained rt st seeds ds ev preOk =>
          dsimp only at h
          cases hrun : runCertifiedKernelTrie preOk ev ds with
          | none => rw [hrun] at h; exact nomatch h
          | some res =>
            obtain ⟨ctx, env⟩ := res
            rw [hrun] at h; dsimp only at h
            cases hseeds : seedsStored rt blake3PureWords st ctx.trie seeds with
            | false => rw [hseeds] at h; exact nomatch h
            | true =>
              unfold prepareCheckEnvStore at hprep
              cases hval : isCheckValidator hdr.validator with
              | false => rw [hval] at hprep; exact nomatch hprep
              | true =>
                rw [hval] at hprep; dsimp only at hprep
                set pCtx := parseClaimContext hdr.rest with hpCtx
                cases hcok : pCtx.ok with
                | false => rw [hcok] at hprep; exact nomatch hprep
                | true =>
                  rw [hcok] at hprep; dsimp only at hprep
                  set pRoot := parseAddrWords pCtx.rest with hpRoot
                  cases hrok : pRoot.ok with
                  | false => rw [hrok] at hprep; exact nomatch hprep
                  | true =>
                    rw [hrok] at hprep; dsimp only at hprep
                    set pAsm := parseOptAddrWords pRoot.rest with hpAsm
                    cases haok : pAsm.ok with
                    | false => rw [haok] at hprep; exact nomatch hprep
                    | true =>
                      rw [haok] at hprep; dsimp only at hprep
                      cases htr : checkTrailingEvalRootStore p.index hdr.validator pAsm.rest with
                      | false => rw [htr] at hprep; exact nomatch hprep
                      | true =>
                        rw [htr] at hprep; dsimp only at hprep
                        cases hax : axiomsTreeOkStore p.index pCtx.hasAxioms pCtx.axiomsAddr with
                        | false => rw [hax] at hprep; exact nomatch hprep
                        | true =>
                          rw [hax] at hprep; dsimp only at hprep
                          cases hrt : loadRoleTableStore p.index pCtx.bindingAddr with
                          | none => rw [hrt] at hprep; exact nomatch hprep
                          | some rt' =>
                            rw [hrt] at hprep; dsimp only at hprep
                            set rootRes := loadAssumptionTreeStore p.index pRoot.addr with hrootRes
                            cases hrootOk : rootRes.ok with
                            | false => rw [hrootOk] at hprep; exact nomatch hprep
                            | true =>
                              rw [hrootOk] at hprep; dsimp only at hprep
                              cases hleaves : rootRes.leaves with
                              | nil => rw [hleaves] at hprep; exact nomatch hprep
                              | cons hdLeaf tlLeaf =>
                                rw [hleaves] at hprep; dsimp only at hprep
                                set ownedList := digestWordsListToList (.cons hdLeaf tlLeaf)
                                cases hinert : anyAddrIsInertRole rt' ownedList with
                                | true => rw [hinert] at hprep; exact nomatch hprep
                                | false =>
                                  rw [hinert] at hprep; dsimp only at hprep
                                  cases hasm : pAsm.hasAddr with
                                  | true =>
                                    rw [hasm] at hprep; try dsimp only at hprep
                                    split at hprep; · exact nomatch hprep
                                    split at hprep; · exact nomatch hprep
                                    split at hprep; · exact nomatch hprep
                                    split at hprep; · exact nomatch hprep
                                    split at hprep; · exact nomatch hprep
                                    split at hprep; · exact nomatch hprep
                                    cases hprep
                                  | false =>
                                    rw [hasm] at hprep; try dsimp only at hprep
                                    split at hprep
                                    · exact nomatch hprep
                                    · split at hprep
                                      · exact nomatch hprep
                                      · rename_i hcol
                                        split at hprep
                                        · exact nomatch hprep
                                        · split at hprep
                                          · exact nomatch hprep
                                          · rename_i hbd
                                            have hprep' := Option.some.inj hprep
                                            injection hprep' with hrtEq hstEq hseedsEq hdsEq hevEq hpreEq
                                            rw [hrtEq] at hcol hrt hinert hbd
                                            rw [hstEq] at hcol hbd
                                            rw [hdsEq, hevEq, hpreEq] at hbd
                                            rw [← hseedsEq] at hseeds
                                            obtain ⟨_, _, hfind, _, _, _, _, hEnv, _⟩ :=
                                              PrimEqnsBridge.runCertifiedKernelTrie_facts V hrun
                                            have hB := kernelModelBundle_of_envModelT V hEnv
                                            obtain ⟨hMod, hCons⟩ := model_and_consistent_of_bundle V hB
                                            obtain ⟨hInv, hNoRole, _⟩ := collectStoreFuel_selfContained_authStrict claimWalkFuel hcol
                                              (default_loadedEnv_inv' p.index)
                                              (modelKeysNoRoleBound_empty rt)
                                              (default_loadedEnv_visitedStrict' p.index)
                                              (fun a b hm => absurd hm (not_exit_mem_mkWorkItems' false ownedList a b))
                                            have hAuthTree : AuthATreeIn p pRoot.addr ownedList := by
                                              have ht := loadAssumptionTreeStore_sound hrootRes.symm hrootOk
                                              rw [hleaves] at ht
                                              exact ht
                                            have hSeedsNe : ownedList ≠ [] := by
                                              change hdLeaf :: digestWordsListToList tlLeaf ≠ []
                                              simp
                                            have hAllStored := seedsStored_sound hInv.consts hfind hseeds
                                            have hAllNonInert := anyAddrIsInertRole_eq_false' hinert
                                            have hOrig : ∀ ci ∈ env.consts, ConstOriginTyped rt st ci := by
                                              intro ci hci
                                              obtain ⟨d, hdMem, hStored⟩ := runCertifiedKernelTrie_keptIn V hrun ci hci
                                              exact ⟨d, buildDeclsFromLoaded_decl_source hbd d hdMem, buildDeclsFromLoaded_decl_typed hbd d hdMem, hStored⟩
                                            refine ⟨hhash, hdr, pCtx, pRoot, pAsm, rt, st, ownedList, env,
                                              hhdr.symm, hok, hKind, hval, hpCtx.symm, hcok,
                                              hpRoot.symm, hrok, hpAsm.symm, haok, hasm, htr,
                                              ?_, loadRoleTableStore_sound hrt, ?_, hAuthTree, hSeedsNe,
                                              hEnv, hB, hMod, hCons,
                                              fun a ha => ⟨hAllNonInert a ha, hAllStored a ha⟩,
                                              hInv, blobTrieAuthStrict_to_verifyParams hInv.blobs,
                                              fun hadv => hInv.modelKeysNoAdv (index_advice_empty' hadv),
                                              hNoRole, hOrig⟩
                                            · intro hByteOk hVal34
                                              have hEnd := (checkTrailingEvalRootStore_3_4 hVal34).mp htr
                                              have hDe := wireCheckEnv_refines_claimDe hByteOk hhdr.symm hok hKind hVal34
                                                hpCtx.symm hcok hpRoot.symm hrok hpAsm.symm haok hEnd
                                              simpa only [hasm, Bool.false_eq_true, ↓reduceIte] using hDe
                                            · intro hhasAx
                                              rw [hhasAx] at hax
                                              exact axiomsTreeOkStore_sound hax

/-- The typed `Check` conclusion implies the original one. -/
theorem checkSelfContainedSemanticTyped_to_semantic (V : Type w) [SetTheory V]
    {p : VerifyParams} {d : DigestWords} (h : CheckSelfContainedSemanticTyped V p d) :
    CheckSelfContainedSemantic V p d := by
  obtain ⟨h0, hdr, pCtx, pTarget, pAsm, rt, st, env, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, hOrig⟩ := h
  exact ⟨h0, hdr, pCtx, pTarget, pAsm, rt, st, env, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25,
    fun ci hci => constOriginTyped_to_inLoaded (hOrig ci hci)⟩

/-- The typed `CheckEnv` conclusion implies the original one. -/
theorem checkEnvSelfContainedSemanticTyped_to_semantic (V : Type w) [SetTheory V]
    {p : VerifyParams} {d : DigestWords} (h : CheckEnvSelfContainedSemanticTyped V p d) :
    CheckEnvSelfContainedSemantic V p d := by
  obtain ⟨h0, hdr, pCtx, pRoot, pAsm, rt, st, seeds, env, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, hOrig⟩ := h
  exact ⟨h0, hdr, pCtx, pRoot, pAsm, rt, st, seeds, env, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26,
    fun ci hci => constOriginTyped_to_inLoaded (hOrig ci hci)⟩

/-! ## Section 4: Run-hashed kept-in theorem for a mutual definition member -/

/-- **Byte-tied provenance of the constant stored for a mutual definition member**
(the block-member counterpart of `VerifySemantics.DeclMatchesSingleton`): `ci` is stored from a
declaration `d` that is the typed declaration of member `idx` (wire definition `wd`) of the
`.muts` block `c` with members `ms` at address `blk`, under the role table `rt`, the model keys
`mk` and the blob store `blobs`; and the member's projection address carries no model override. -/
def DeclMatchesMutsDefnMember (rt : WRoleTable) (mk : AddrModelTrie) (blobs : BlobTrie)
    (blk : DigestWords) (c : WConstant) (ms : List WMutConst) (idx : Nat) (wd : WDef)
    (ci : ConstantInfo .anon) : Prop :=
  addrModelLookup mk (blake3PureWords (serWProjConstant 7 idx none blk)) = none ∧
  ∃ d : Declaration .anon,
    MutsDefnMemberDecl rt mk blk c (mutsDefnRootCtx rt mk blobs blk c ms) idx wd d ∧
    StoredFromDecl d ci

/-- The stored constant of a matched mutual definition member has the member's projection key
as its name, the member's level parameters, and the member's converted wire type up to
`Rules.Annot`. -/
theorem declMatchesMutsDefnMember_type_annot {rt : WRoleTable} {mk : AddrModelTrie}
    {blobs : BlobTrie} {blk : DigestWords} {c : WConstant} {ms : List WMutConst} {idx : Nat}
    {wd : WDef} {ci : ConstantInfo .anon}
    (h : DeclMatchesMutsDefnMember rt mk blobs blk c ms idx wd ci) :
    ∃ (cv : ConstantVal .anon),
      cv.name = keyOfAddrWith rt mk (blake3PureWords (serWProjConstant 7 idx none blk)) ∧
      cv.levelParams = levelParamsRange wd.lvls ∧
      (convertRootSlotCtx (mutsDefnRootCtx rt mk blobs blk c ms) (2 * idx) wd.typ).toExpr? =
        some cv.type ∧
      ci.toConstantVal.name = cv.name ∧
      ci.toConstantVal.levelParams = cv.levelParams ∧
      Rules.Annot 0 cv.type ci.toConstantVal.type := by
  obtain ⟨_, _, ⟨cv, _, hname, hlvls, hTy, _, hshape⟩, hStored⟩ := h
  refine ⟨cv, hname, hlvls, hTy, ?_⟩
  rcases hshape with ⟨_, _, _, hd | ⟨_, _, _, hd⟩⟩ | ⟨_, hd⟩ | ⟨_, _, hd⟩
  · subst hd
    obtain ⟨_, _, rfl, hAnn, _⟩ := hStored
    exact ⟨rfl, rfl, hAnn⟩
  · subst hd
    obtain ⟨_, _, rfl, hAnn, _⟩ := hStored
    exact ⟨rfl, rfl, hAnn⟩
  · subst hd
    obtain ⟨_, _, rfl, hAnn, _⟩ := hStored
    exact ⟨rfl, rfl, hAnn⟩
  · subst hd
    obtain ⟨_, rfl, hAnn⟩ := hStored
    exact ⟨rfl, rfl, hAnn⟩

/-- The stored constant of a matched `.thm`-kind member is a theorem whose type and value are
the member's converted wire type and value up to `Rules.Annot`. -/
theorem declMatchesMutsDefnMember_thm_annot {rt : WRoleTable} {mk : AddrModelTrie}
    {blobs : BlobTrie} {blk : DigestWords} {c : WConstant} {ms : List WMutConst} {idx : Nat}
    {wd : WDef} {ci : ConstantInfo .anon}
    (h : DeclMatchesMutsDefnMember rt mk blobs blk c ms idx wd ci)
    (hKind : wd.kind = .thm) :
    ∃ (cv : ConstantVal .anon) (valE type' val' : Ix.Kernel.Expr .anon),
      (convertRootSlotCtx (mutsDefnRootCtx rt mk blobs blk c ms) (2 * idx) wd.typ).toExpr? =
        some cv.type ∧
      (convertRootSlotCtx (mutsDefnRootCtx rt mk blobs blk c ms) (2 * idx + 1) wd.value).toExpr? =
        some valE ∧
      ci = .thmInfo ⟨cv.name, cv.levelParams, type'⟩ val' ∧
      Rules.Annot 0 cv.type type' ∧
      Rules.Annot 0 valE val' := by
  obtain ⟨_, _, ⟨cv, valE, _, _, hTy, hVal, hshape⟩, hStored⟩ := h
  rcases hshape with ⟨hk, _⟩ | ⟨_, hd⟩ | ⟨hk, _⟩
  · rw [hKind] at hk; exact nomatch hk
  · subst hd
    obtain ⟨type', val', rfl, hAnnTy, hAnnVal⟩ := hStored
    exact ⟨cv, valE, type', val', hTy, hVal, rfl, hAnnTy, hAnnVal⟩
  · rw [hKind] at hk; exact nomatch hk

private theorem find?_name_eq' {env : Env .anon} {k : Key .anon} {ci : ConstantInfo .anon}
    (h : env.find? k = some ci) : ci.name = k := by
  have hs := List.find?_some h
  exact beq_iff_eq.mp hs

/-- **Run-hashed kept-in theorem for a mutual definition member** (the block-member twin of
`AxiomsTreeSemantics.singleton_keptIn_of_origin_runHashed`).

Let `blkRaw` be `ByteListOk` bytes hashing to `blk` and parsing to a `.muts ms` block whose member
`idx < 128` is the definition `wd`, and let `ci` be the constant stored in `env` under the key of
the member's projection address `addr = blake3PureWords (serWProjConstant 7 idx none blk)`.
Then EITHER
1. `DeclMatchesMutsDefnMember rt st.modelKeys st.blobs blk blkPC.c ms idx wd ci`, OR
2. `reservedBasisNames.contains (keyOfAddr rt addr) = true`, OR
3. `ConstBytesCollision p` on the member's projection record bytes, OR
4. `ConstBytesCollision p` on the block bytes `blkRaw`. -/
theorem mutsDefnMember_keptIn_of_origin_runHashed {p : VerifyParams}
    {rAddr blk addr : DigestWords}
    {rt : WRoleTable} {st : LoadedEnv} {env : Env .anon} {ci : ConstantInfo .anon}
    {blkRaw : ByteList} {blkPC : ParsedWConst} {ms : List WMutConst} {idx : Nat} {wd : WDef}
    (hPOk : PartitionGlue.ParamsByteListOk p)
    (hBlkRawOk : ByteListOk blkRaw)
    (hRT : AuthRoleTableIn p rAddr rt)
    (hInv : LoadedEnvInv p.index st)
    (hAddr : blake3PureWords (serWProjConstant 7 idx none blk) = addr)
    (hFind : env.find? (keyOfAddr rt addr) = some ci)
    (hOrig : ConstOriginTyped rt st ci)
    (hBlkHash : blake3PureWords blkRaw = blk)
    (hBlkParse : parseWConstantWithRefs blkRaw = some blkPC)
    (hBlkInfo : blkPC.c.info = .muts ms)
    (hAt : ms[idx]? = some (.defn wd))
    (hIdx : idx < 128) :
    DeclMatchesMutsDefnMember rt st.modelKeys st.blobs blk blkPC.c ms idx wd ci ∨
    reservedBasisNames.contains (keyOfAddr rt addr) = true ∨
    ConstBytesCollision p (byteArrayOfByteList (serWProjConstant 7 idx none blk)) ∨
    ConstBytesCollision p (byteArrayOfByteList blkRaw) := by
  have hciName : ci.name = keyOfAddr rt addr := find?_name_eq' hFind
  have hOkAddr : DigestWordsOk addr :=
    hAddr ▸ digestWordsOk_blake3PureWords (serWProjConstant 7 idx none blk)
  have hOkBlk : DigestWordsOk blk := hBlkHash ▸ digestWordsOk_blake3PureWords blkRaw
  have hNotAux : ci.name.isAux = false := hciName ▸ keyOfAddr_isAux_false rt addr
  have hSerOk : ByteListOk (serWProjConstant 7 idx none blk) :=
    byteListOk_serWProjConstant 7 idx none blk
  have hTargetEq : digestWordsOfAddress (_root_.Address.blake3Pure
      (byteArrayOfByteList (serWProjConstant 7 idx none blk))) = addr := by
    rw [← PartitionGlue.blake3PureWords_eq_digestWordsOfAddress, hAddr]
  have hBlkTargetEq : digestWordsOfAddress (_root_.Address.blake3Pure
      (byteArrayOfByteList blkRaw)) = blk := by
    rw [← PartitionGlue.blake3PureWords_eq_digestWordsOfAddress, hBlkHash]
  -- A loaded projection image keyed like the member, with different bytes, is a collision.
  have hProjColl : ∀ (v idx' : Nat) (optCidx : Option Nat) (blk' : DigestWords),
      LoadedBlockProjOrigin st v idx' optCidx blk' →
      (keyOfAddr rt (blake3PureWords (serWProjConstant v idx' optCidx blk')) = keyOfAddr rt addr ∨
       keyOfAddrWith rt st.modelKeys (blake3PureWords (serWProjConstant v idx' optCidx blk')) =
         keyOfAddr rt addr) →
      serWProjConstant v idx' optCidx blk' ≠ serWProjConstant 7 idx none blk →
      ConstBytesCollision p (byteArrayOfByteList (serWProjConstant 7 idx none blk)) := by
    intro v idx' optCidx blk' hProj hkey hNeRaw
    have hkeyDirect : keyOfAddr rt (blake3PureWords (serWProjConstant v idx' optCidx blk')) =
        keyOfAddr rt addr := by
      rcases hkey with h1 | h2
      · exact h1
      · exact (modelKeys_keyOfAddrWith_eq_keyOfAddr hInv.modelKeysAux h2).2
    have hEqAddr : blake3PureWords (serWProjConstant v idx' optCidx blk') = addr :=
      keyOfAddr_inj_of_authRoleTable hRT (digestWordsOk_blake3PureWords _) hOkAddr hkeyDirect
    obtain ⟨hNeArr, hHashArr⟩ := byteArray_collision_of_byteListOk
      (byteListOk_serWProjConstant v idx' optCidx blk') hSerOk hNeRaw (hEqAddr.trans hAddr.symm)
    exact Or.inr ⟨byteArrayOfByteList (serWProjConstant v idx' optCidx blk'),
      loadedBlockProjOrigin_to_blockProjImageIn hInv hProj, hNeArr, hHashArr⟩
  -- An authenticated recursor record keyed like the member is a collision.
  have hRecColl : ∀ (recAddr : DigestWords) (recC : WConstant) (r : WRec),
      AuthConstStoreEq p.index recAddr recC →
      recC.info = .recr r →
      keyOfAddrWith rt st.modelKeys recAddr = keyOfAddr rt addr →
      ConstBytesCollision p (byteArrayOfByteList (serWProjConstant 7 idx none blk)) := by
    intro recAddr recC r hAuth hRecInfo hkey
    have hkeyDirect := (modelKeys_keyOfAddrWith_eq_keyOfAddr hInv.modelKeysAux hkey).2
    obtain ⟨recRaw, recPC, hRead, hRecParse, hRecCEq⟩ := hAuth
    obtain ⟨hLkRec, hRecHash⟩ := readAuth_sound hRead
    have hRecRawOk : ByteListOk recRaw := hPOk.2.1 (recAddr, recRaw) (index_consts_mem hLkRec)
    have hAddrEq : recAddr = addr :=
      keyOfAddr_inj_of_authRoleTable hRT (hRecHash ▸ digestWordsOk_blake3PureWords recRaw)
        hOkAddr hkeyDirect
    have hNeRaw : recRaw ≠ serWProjConstant 7 idx none blk := by
      intro hRawEq
      rw [hRawEq] at hRecParse
      obtain ⟨_, _, hd⟩ := serWProjConstant7_parse_dPrj hRecParse
      rw [← hRecCEq, hd] at hRecInfo
      exact nomatch hRecInfo
    obtain ⟨hNeArr, hHashArr⟩ := byteArray_collision_of_byteListOk
      hRecRawOk hSerOk hNeRaw (hRecHash.trans (hAddrEq.trans hAddr.symm))
    exact Or.inl ⟨recRaw, by rw [hTargetEq, ← hAddrEq]; exact index_consts_mem hLkRec,
      hNeArr, hHashArr⟩
  obtain ⟨d, hdFrom, hdTyped, hStored⟩ := hOrig
  -- A singleton record keyed like the member is reserved or a collision.
  have hSingle : ∀ (srcAddr : DigestWords) (lc : LoadedConst) (d₀ : Declaration .anon)
      (pre1 : Bool),
      constTrieLookup st.consts srcAddr = some lc →
      (∀ i b, lc.c.info ≠ .dPrj i b) →
      wSingletonToDeclPreWith rt st.modelKeys srcAddr lc.c (hintOfTag lc.hintTag) st.blobs =
        some (d₀, pre1) →
      (d = d₀ ∨
        ∃ (cv : ConstantVal .anon) (valE valR : Ix.Kernel.Expr .anon) (hint : ReducibilityHint),
          d₀ = .defnDecl cv valE hint ∧ d = .defnDecl cv valR hint) →
      reservedBasisNames.contains (keyOfAddr rt addr) = true ∨
      ConstBytesCollision p (byteArrayOfByteList (serWProjConstant 7 idx none blk)) := by
    intro srcAddr lc d₀ pre1 hlk hNotPrj hsing hdEq
    have hd0Name := wSingletonToDeclPreWith_decl_name hsing
    have hSelfOrBasis : ci.name = keyOfAddrWith rt st.modelKeys srcAddr ∨ PinnedBasis ci := by
      rcases hdEq with hEq | ⟨_, _, _, _, hEq0, hEq⟩
      · subst hEq
        cases d with
        | defnDecl _ _ _ => obtain ⟨_, _, rfl, _, _⟩ := hStored; exact Or.inl hd0Name
        | thmDecl _ _ => obtain ⟨_, _, rfl, _, _⟩ := hStored; exact Or.inl hd0Name
        | opaqueDecl _ _ => obtain ⟨_, rfl, _⟩ := hStored; exact Or.inl hd0Name
        | axiomDecl _ => obtain ⟨_, rfl, _, _⟩ := hStored; exact Or.inl hd0Name
        | quotDecl _ _ => exact Or.inr ⟨.quotK, hStored⟩
        | basisDecl _ | indDecl _ _ => exact False.elim hd0Name
      · subst hEq0
        subst hEq
        obtain ⟨_, _, rfl, _, _⟩ := hStored
        exact Or.inl hd0Name
    rcases hSelfOrBasis with hEqKey | hPin
    · rw [hciName] at hEqKey
      obtain ⟨_, hKeyEq⟩ := modelKeys_keyOfAddrWith_eq_keyOfAddr hInv.modelKeysAux hEqKey.symm
      obtain ⟨srcRaw, srcPC, hSrcRead, hSrcParse, hSrcCEq⟩ := hInv.consts srcAddr lc hlk
      obtain ⟨hLkSrc, hSrcHash⟩ := readAuth_sound hSrcRead
      have hSrcRawOk : ByteListOk srcRaw :=
        hPOk.2.1 (srcAddr, srcRaw) (index_consts_mem hLkSrc)
      have hSrcAddrEq : srcAddr = addr :=
        keyOfAddr_inj_of_authRoleTable hRT (hSrcHash ▸ digestWordsOk_blake3PureWords srcRaw)
          hOkAddr hKeyEq
      have hNeRaw : srcRaw ≠ serWProjConstant 7 idx none blk := by
        intro hRawEq
        rw [hRawEq] at hSrcParse
        obtain ⟨i, b, hd⟩ := serWProjConstant7_parse_dPrj hSrcParse
        exact hNotPrj i b (by rw [← hSrcCEq]; exact hd)
      obtain ⟨hNeArr, hHashArr⟩ := byteArray_collision_of_byteListOk
        hSrcRawOk hSerOk hNeRaw (hSrcHash.trans (hSrcAddrEq.trans hAddr.symm))
      exact Or.inr (Or.inl ⟨srcRaw,
        by rw [hTargetEq, ← hSrcAddrEq]; exact index_consts_mem hLkSrc, hNeArr, hHashArr⟩)
    · exact Or.inl (hciName ▸ pinnedBasis_reserved hPin)
  rcases hdTyped with ⟨blk', idx', blkLC, ms', wd', hlk, hinfo, hAt', hDecl⟩ |
    ⟨srcAddr, lc, d₀, pre1, hlk, hKindS, hsing, hdEq⟩ | hNotDefn
  · -- `d` is the typed declaration of member `idx'` of the loaded block `blk'`.
    have hciCv : ∃ cv : ConstantVal .anon,
        cv.name = keyOfAddrWith rt st.modelKeys
          (blake3PureWords (serWProjConstant 7 idx' none blk')) ∧ ci.name = cv.name := by
      obtain ⟨cv, _, hname, _, _, _, hshape⟩ := hDecl
      refine ⟨cv, hname, ?_⟩
      rcases hshape with ⟨_, _, _, hd | ⟨_, _, _, hd⟩⟩ | ⟨_, hd⟩ | ⟨_, _, hd⟩
      · subst hd; obtain ⟨_, _, rfl, _, _⟩ := hStored; rfl
      · subst hd; obtain ⟨_, _, rfl, _, _⟩ := hStored; rfl
      · subst hd; obtain ⟨_, _, rfl, _, _⟩ := hStored; rfl
      · subst hd; obtain ⟨_, rfl, _⟩ := hStored; rfl
    obtain ⟨cv, hname, hciCvName⟩ := hciCv
    have hkey : keyOfAddrWith rt st.modelKeys
        (blake3PureWords (serWProjConstant 7 idx' none blk')) = keyOfAddr rt addr := by
      rw [← hname, ← hciCvName, hciName]
    have hProj : LoadedBlockProjOrigin st 7 idx' none blk' :=
      ⟨blkLC, ms', Or.inl hlk, hinfo, Or.inr (Or.inr (Or.inr ⟨rfl, ⟨wd', hAt'⟩, rfl⟩))⟩
    by_cases hSerEq : serWProjConstant 7 idx' none blk' = serWProjConstant 7 idx none blk
    · obtain ⟨blkRaw', blkPC', hRead, hParse', hCEq⟩ := hInv.consts blk' blkLC hlk
      obtain ⟨hLk', hHash'⟩ := readAuth_sound hRead
      have hOkBlk' : DigestWordsOk blk' := hHash' ▸ digestWordsOk_blake3PureWords blkRaw'
      obtain ⟨hIdxEq, hBlkEq⟩ := serWProjConstant7_inj hIdx hOkBlk' hOkBlk hSerEq
      have hIdxEq' : idx = idx' := hIdxEq.symm
      have hBlkEq' : blk = blk' := hBlkEq.symm
      subst hIdxEq'
      subst hBlkEq'
      have hMem' : (blk, blkRaw') ∈ p.consts := index_consts_mem hLk'
      by_cases hRawEq : blkRaw' = blkRaw
      · have hpcEq : blkPC = blkPC' := by
          rw [hRawEq, hBlkParse] at hParse'
          exact Option.some.inj hParse'
        subst hpcEq
        have hmsEq : ms = ms' := by
          rw [← hCEq, hBlkInfo] at hinfo
          exact WConstInfo.muts.inj hinfo
        subst hmsEq
        have hwdEq : wd = wd' := by
          rw [hAt] at hAt'
          exact WMutConst.defn.inj (Option.some.inj hAt')
        subst hwdEq
        rw [← hCEq] at hDecl
        exact Or.inl ⟨(modelKeys_keyOfAddrWith_eq_keyOfAddr hInv.modelKeysAux hkey).1,
          d, hDecl, hStored⟩
      · obtain ⟨hNeArr, hHashArr⟩ := byteArray_collision_of_byteListOk
          (hPOk.2.1 (blk, blkRaw') hMem') hBlkRawOk hRawEq (hHash'.trans hBlkHash.symm)
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨blkRaw',
          by rw [hBlkTargetEq]; exact hMem', hNeArr, hHashArr⟩)))
    · exact Or.inr (Or.inr (Or.inl (hProjColl 7 idx' none blk' hProj (Or.inr hkey) hSerEq)))
  · have hNotPrj : ∀ i b, lc.c.info ≠ .dPrj i b := by
      intro i b hEq
      rcases hKindS with ⟨_, hk⟩ | ⟨_, hk⟩ | ⟨_, hk⟩ <;> (rw [hEq] at hk; exact nomatch hk)
    exact (hSingle srcAddr lc d₀ pre1 hlk hNotPrj hsing hdEq).elim
      (fun hr => Or.inr (Or.inl hr)) (fun hc => Or.inr (Or.inr (Or.inl hc)))
  · rcases hdFrom with rfl | ⟨srcAddr, lc, d₀, pre1, hlk, hM, hsing, hdEq⟩ |
      ⟨block, nP, rfl, hBlk⟩ | ⟨_, _, _, _, _, hdMuts⟩
    · exact Or.inr (Or.inl (hciName ▸ pinnedBasis_reserved ⟨.punitK, hStored⟩))
    · have hNotPrj : ∀ i b, lc.c.info ≠ .dPrj i b := by
        intro i b hEq
        rw [hEq] at hM
        exact hM
      exact (hSingle srcAddr lc d₀ pre1 hlk hNotPrj hsing
        (hdEq.imp id (fun ⟨_, _, cv, valE, valR, hint, _, _, h1, h2⟩ =>
          ⟨cv, valE, valR, hint, h1, h2⟩))).elim
        (fun hr => Or.inr (Or.inl hr)) (fun hc => Or.inr (Or.inr (Or.inl hc)))
    · rcases hStored with hPin | hAux | ⟨c₀, hc₀Mem, hc₀Name, _⟩
      · exact Or.inr (Or.inl (hciName ▸ pinnedBasis_reserved hPin))
      · rw [hAux] at hNotAux; exact nomatch hNotAux
      · rcases hBlk c₀ hc₀Mem with hAux | hRes | ⟨v, idx', optCidx, blk', hv, hProj, hkey⟩ |
          ⟨recAddr, recLC, r, hlk, hRecInfo, hkey⟩ | ⟨k, recLC, r, hm, hRecInfo, hkey⟩
        · rw [← hc₀Name, hNotAux] at hAux; exact nomatch hAux
        · rw [← hc₀Name, hciName] at hRes; exact Or.inr (Or.inl hRes)
        · rw [← hc₀Name, hciName] at hkey
          exact Or.inr (Or.inr (Or.inl (hProjColl v idx' optCidx blk' hProj
            (hkey.imp Eq.symm Eq.symm) (serWProjConstant_ne_of_variant hv))))
        · rw [← hc₀Name, hciName] at hkey
          exact Or.inr (Or.inr (Or.inl (hRecColl recAddr recLC.c r
            (hInv.consts recAddr recLC hlk) hRecInfo hkey.symm)))
        · rw [← hc₀Name, hciName] at hkey
          exact Or.inr (Or.inr (Or.inl (hRecColl recLC.addr recLC.c r
            (hInv.recs k recLC hm).1 hRecInfo hkey.symm)))
    · rcases hdMuts with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact False.elim hNotDefn

/-! ## Section 5: Consumer `no-False` theorems for a mutual definition member -/

/-- **Concrete consumer predicate for a mutual definition member of wire type `False`:**
`refBlockBytes` parses to a `.muts` block whose member `idx < 128` is a definition whose wire
type is the bare reference `.ref rIdx .nil` to `falseAddr`, the address `rt` binds to `False`; and
the key of the member's projection address is not a reserved basis name. Depends only on the
consumer's one role table `rt`, one block byte array and one `falseAddr`: no quantifier over role
tables, model keys or blobs, and no reference to the prover's parameters `p`. -/
def IsRefFalseMutMember (rt : WRoleTable) (refBlockBytes : ByteArray) (idx : Nat)
    (falseAddr : DigestWords) : Prop :=
  let blk := digestWordsOfAddress (_root_.Address.blake3Pure refBlockBytes)
  let memberAddr := blake3PureWords (serWProjConstant 7 idx none blk)
  idx < 128 ∧
  reservedBasisNames.contains (keyOfAddr rt memberAddr) = false ∧
  keyOfAddr rt falseAddr = falseName ∧
  ∃ (pc : ParsedWConst) (ms : List WMutConst) (wd : WDef) (rIdx : Nat),
    parseWConstantWithRefs (byteListOfByteArray refBlockBytes) = some pc ∧
    pc.c.info = .muts ms ∧
    ms[idx]? = some (.defn wd) ∧
    wd.typ = .ref rIdx .nil ∧
    pc.c.refs[rIdx]? = some falseAddr ∧
    rIdx < 4 ^ 16

/-- A stored seed that is the member's projection address, or the block's address, puts a constant
under the member's projection key, unless the seed's authenticated bytes collide with the
reference bytes. -/
private theorem seedStoredInEnv_member_find_or_constCollision
    {p : VerifyParams} {rt : WRoleTable} {env : Env .anon} {seedAddr blk : DigestWords}
    {refBlockBytes : ByteArray} {pc : ParsedWConst} {ms : List WMutConst} {idx : Nat} {wd : WDef}
    (hPOk : PartitionGlue.ParamsByteListOk p)
    (hSeed : SeedStoredInEnv rt p env seedAddr)
    (hBlk : digestWordsOfAddress (_root_.Address.blake3Pure refBlockBytes) = blk)
    (hParse : parseWConstantWithRefs (byteListOfByteArray refBlockBytes) = some pc)
    (hInfo : pc.c.info = .muts ms)
    (hAt : ms[idx]? = some (.defn wd))
    (hSeedAddr : seedAddr = blake3PureWords (serWProjConstant 7 idx none blk) ∨ seedAddr = blk) :
    (∃ ci, env.find? (keyOfAddr rt (blake3PureWords (serWProjConstant 7 idx none blk))) =
      some ci) ∨
    ConstBytesCollision p (byteArrayOfByteList (serWProjConstant 7 idx none blk)) ∨
    ConstBytesCollision p refBlockBytes := by
  obtain ⟨raw', pc', hMem', hHash', hParse', hStore⟩ := hSeed
  have hRaw'Ok : ByteListOk raw' := hPOk.2.1 (seedAddr, raw') hMem'
  rcases hSeedAddr with hS | hS
  · subst hS
    by_cases hRawEq : raw' = serWProjConstant 7 idx none blk
    · rw [hRawEq] at hParse'
      obtain ⟨_, _, hd⟩ := serWProjConstant7_parse_dPrj hParse'
      rw [hd] at hStore
      exact Or.inl hStore
    · obtain ⟨hNeArr, hHashArr⟩ := byteArray_collision_of_byteListOk
        hRaw'Ok (byteListOk_serWProjConstant 7 idx none blk) hRawEq hHash'
      refine Or.inr (Or.inl (Or.inl ⟨raw', ?_, hNeArr, hHashArr⟩))
      rw [← PartitionGlue.blake3PureWords_eq_digestWordsOfAddress]
      exact hMem'
  · have hS' : blk = seedAddr := hS.symm
    subst hS'
    have hRawHash : blake3PureWords (byteListOfByteArray refBlockBytes) = blk := by
      rw [PartitionGlue.blake3PureWords_eq_digestWordsOfAddress,
        byteArrayOfByteList_ofByteArray]
      exact hBlk
    by_cases hRawEq : raw' = byteListOfByteArray refBlockBytes
    · have hpcEq : pc = pc' := by
        rw [hRawEq, hParse] at hParse'
        exact Option.some.inj hParse'
      subst hpcEq
      rw [hInfo] at hStore
      obtain ⟨_, hAll⟩ := hStore
      exact Or.inl (hAll idx (.defn wd) hAt).1
    · obtain ⟨hNeArr, hHashArr⟩ := byteArray_collision_of_byteListOk
        hRaw'Ok (byteListOk_ofByteArray refBlockBytes) hRawEq (hHash'.trans hRawHash.symm)
      rw [byteArrayOfByteList_ofByteArray] at hNeArr hHashArr
      refine Or.inr (Or.inr (Or.inl ⟨raw', ?_, hNeArr, hHashArr⟩))
      rw [hBlk]
      exact hMem'

private theorem refFalseMember_contradiction_or_collision
    {p : VerifyParams} {rAddr seedAddr falseAddr blk : DigestWords}
    {rt : WRoleTable} {st : LoadedEnv} {env : Env .anon}
    {refBlockBytes : ByteArray} {idx : Nat}
    (hPOk : PartitionGlue.ParamsByteListOk p)
    (hRT : AuthRoleTableIn p rAddr rt)
    (hInv : LoadedEnvInv p.index st)
    (hNoRole : ModelKeysNoRoleBound rt st.modelKeys)
    (hOrig : ∀ ci ∈ env.consts, ConstOriginTyped rt st ci)
    (hCons : Ix.Kernel.Consistent env)
    (hSeed : SeedStoredInEnv rt p env seedAddr)
    (hBlk : digestWordsOfAddress (_root_.Address.blake3Pure refBlockBytes) = blk)
    (hSeedAddr : seedAddr = blake3PureWords (serWProjConstant 7 idx none blk) ∨ seedAddr = blk)
    (hFalse : IsRefFalseMutMember rt refBlockBytes idx falseAddr) :
    ConstBytesCollision p (byteArrayOfByteList (serWProjConstant 7 idx none blk)) ∨
    ConstBytesCollision p refBlockBytes := by
  obtain ⟨hIdx, hNotRes, hFalseKey, pc, ms, wd, rIdx, hParse, hInfo, hAt, hTyp, hRef, hLt⟩ :=
    hFalse
  rw [hBlk] at hNotRes
  rcases seedStoredInEnv_member_find_or_constCollision hPOk hSeed hBlk hParse hInfo hAt
      hSeedAddr with ⟨ci, hFind⟩ | hCol | hCol
  · have hRawOk : ByteListOk (byteListOfByteArray refBlockBytes) :=
      byteListOk_ofByteArray refBlockBytes
    have hArrEq : byteArrayOfByteList (byteListOfByteArray refBlockBytes) = refBlockBytes :=
      byteArrayOfByteList_ofByteArray refBlockBytes
    have hRawHash : blake3PureWords (byteListOfByteArray refBlockBytes) = blk := by
      rw [PartitionGlue.blake3PureWords_eq_digestWordsOfAddress, hArrEq]
      exact hBlk
    have hciMem := List.mem_of_find?_eq_some hFind
    rcases mutsDefnMember_keptIn_of_origin_runHashed hPOk hRawOk hRT hInv rfl hFind
        (hOrig ci hciMem) hRawHash hParse hInfo hAt hIdx with hMatch | hRes | hCol2 | hCol3
    · obtain ⟨cv, _, _, hTy, _, _, hAnn⟩ := declMatchesMutsDefnMember_type_annot hMatch
      rw [hTyp] at hTy
      have hLookup := idxKeyLookup_buildRefKeysTreeWith rt st.modelKeys hRef hLt
      have hcvTy : cv.type = .const (keyOfAddrWith rt st.modelKeys falseAddr) [] :=
        convertRootSlotCtx_ref_nil (mutsDefnRootCtx rt st.modelKeys st.blobs blk pc.c ms)
          (2 * idx) rIdx hLookup cv.type hTy
      have hKeyFalse : keyOfAddrWith rt st.modelKeys falseAddr = falseName :=
        keyOfAddrWith_eq_roleKey_of_keyOfAddr hRT hNoRole hFalseKey
      rw [hcvTy, hKeyFalse] at hAnn
      exact False.elim (hCons ci hciMem (rulesAnnot_const_eq hAnn))
    · rw [hNotRes] at hRes; exact nomatch hRes
    · exact Or.inl hCol2
    · rw [hArrEq] at hCol3; exact Or.inr hCol3
  · exact Or.inl hCol
  · exact Or.inr hCol

/-- **Run-hashed consumer `Check` `no-False` theorem for a mutual definition member**
(all check validators `3, 4, 10, 11`, arbitrary `p.advice`): the block-member twin of
`AxiomsTreeSemantics.verify_check_no_False_runHashed_anyAdvice`.

Given an accepted `IxCCAiur.IxVM.verify p d0..d7 = 1` with `ParamsByteListOk p`, matching the
consumer's reference bytes `(refClaim, refRoleBytes, refBlockBytes)`, where `refClaim` is a
self-contained `Check` claim whose target is either the projection address of member `idx` of the
block `refBlockBytes` or the address of that block itself, and
`IsRefFalseMutMember rt refBlockBytes idx falseAddr` holds: EITHER
1. `ClaimBytesCollision p refClaim`, OR
2. `RoleTableBytesCollision p bindingAddr refRoleBytes`, OR
3. `ConstBytesCollision p` on the member's projection record bytes, OR
4. `ConstBytesCollision p refBlockBytes`. -/
theorem verify_check_no_False_mutMember_runHashed_anyAdvice (V : Type w) [SetTheory V]
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 : Nat}
    {refClaim refRoleBytes refBlockBytes : ByteArray}
    {rt : WRoleTable} {idx : Nat} {falseAddr : DigestWords}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 = 1)
    (hPOk : PartitionGlue.ParamsByteListOk p)
    (hRef : digestWordsOfAddress (_root_.Address.blake3Pure refClaim) = ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩)
    (hKind : (parseClaimHeader (byteListOfByteArray refClaim)).kind = .check)
    (hSC : ClaimBytesSelfContained (byteListOfByteArray refClaim))
    (hRoleHash : digestWordsOfAddress (_root_.Address.blake3Pure refRoleBytes) =
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).bindingAddr)
    (hRoleParse : parseWRoleTableExact (byteListOfByteArray refRoleBytes) = some rt)
    (hTarget :
      (parseAddrWords (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).rest).addr =
        blake3PureWords (serWProjConstant 7 idx none
          (digestWordsOfAddress (_root_.Address.blake3Pure refBlockBytes))) ∨
      (parseAddrWords (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).rest).addr =
        digestWordsOfAddress (_root_.Address.blake3Pure refBlockBytes))
    (hFalse : IsRefFalseMutMember rt refBlockBytes idx falseAddr) :
    ClaimBytesCollision p refClaim ∨
    RoleTableBytesCollision p
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).bindingAddr
      refRoleBytes ∨
    ConstBytesCollision p (byteArrayOfByteList (serWProjConstant 7 idx none
      (digestWordsOfAddress (_root_.Address.blake3Pure refBlockBytes)))) ∨
    ConstBytesCollision p refBlockBytes := by
  have hClaimHash : blake3PureWords p.claim = ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ := by
    unfold IxCCAiur.IxVM.verify verifyClaimStore at h
    cases hrc : p.index.readClaim ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ with
    | none => rw [hrc] at h; exact nomatch h
    | some _ =>
      obtain ⟨hcb, hh⟩ := readClaim_sound hrc
      have hpeq : p.index.claim = p.claim := rfl
      rw [hpeq] at hcb; subst hcb; exact hh
  rcases claim_eq_or_claimBytesCollision (hClaimHash.trans hRef.symm) with hArrEq | hClaimCol
  · have hClaimEq : p.claim = byteListOfByteArray refClaim := by
      rw [← hArrEq, byteListOfByteArray_ofByteList hPOk.1]
    have hKindP : (parseClaimHeader p.claim).kind = .check := by rw [hClaimEq]; exact hKind
    have hSCP : ClaimBytesSelfContained p.claim := by rw [hClaimEq]; exact hSC
    have hNoAsm := claimStoreFrontier_eq_none_of_claimBytes (d0 := d0) (d1 := d1) (d2 := d2) (d3 := d3)
      (d4 := d4) (d5 := d5) (d6 := d6) (d7 := d7) hSCP
    obtain ⟨_, hdr, pCtx, pTarget, _, rt', st, env, hhdr, _, _, _, hpCtx, _, hpTarget, _,
      _, _, _, _, _, hRT', _, _, _, _, _, hCons, hSeed, hInv, _, _, hNoRole, hOrig⟩ :=
      verify_check_selfContained_semantic_typed V h hKindP hNoAsm
    have hpCtxEq : pCtx = parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest := by
      rw [← hpCtx, ← hhdr, hClaimEq]
    have hpTargetEq : pTarget = parseAddrWords (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).rest := by
      rw [← hpTarget, hpCtxEq]
    rw [hpCtxEq] at hRT'
    rw [hpTargetEq] at hSeed
    rcases authRoleTableIn_eq_ref_or_collision hPOk hRT' hRoleHash hRoleParse with rfl | hRoleCol
    · exact Or.inr (Or.inr
        (refFalseMember_contradiction_or_collision hPOk hRT' hInv hNoRole hOrig hCons hSeed rfl
          hTarget hFalse))
    · exact Or.inr (Or.inl hRoleCol)
  · exact Or.inl hClaimCol

/-- **Run-hashed consumer `CheckEnv` `no-False` theorem for a mutual definition member**
(all check validators `3, 4, 10, 11`, arbitrary `p.advice`): the block-member twin of
`AxiomsTreeSemantics.verify_checkEnv_no_False_runHashed_anyAdvice`. The seed hypothesis asks that
every authenticated seed list of the claim's root contain the member's projection address or the
block's address. -/
theorem verify_checkEnv_no_False_mutMember_runHashed_anyAdvice (V : Type w) [SetTheory V]
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 : Nat}
    {refClaim refRoleBytes refBlockBytes : ByteArray}
    {rt : WRoleTable} {idx : Nat} {falseAddr : DigestWords}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 = 1)
    (hPOk : PartitionGlue.ParamsByteListOk p)
    (hRef : digestWordsOfAddress (_root_.Address.blake3Pure refClaim) = ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩)
    (hKind : (parseClaimHeader (byteListOfByteArray refClaim)).kind = .checkEnv)
    (hSC : ClaimBytesSelfContained (byteListOfByteArray refClaim))
    (hRoleHash : digestWordsOfAddress (_root_.Address.blake3Pure refRoleBytes) =
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).bindingAddr)
    (hRoleParse : parseWRoleTableExact (byteListOfByteArray refRoleBytes) = some rt)
    (hSeedMem : ∀ seeds,
      AuthATreeIn p
        (parseAddrWords (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).rest).addr
        seeds →
      blake3PureWords (serWProjConstant 7 idx none
          (digestWordsOfAddress (_root_.Address.blake3Pure refBlockBytes))) ∈ seeds ∨
      digestWordsOfAddress (_root_.Address.blake3Pure refBlockBytes) ∈ seeds)
    (hFalse : IsRefFalseMutMember rt refBlockBytes idx falseAddr) :
    ClaimBytesCollision p refClaim ∨
    RoleTableBytesCollision p
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).bindingAddr
      refRoleBytes ∨
    ConstBytesCollision p (byteArrayOfByteList (serWProjConstant 7 idx none
      (digestWordsOfAddress (_root_.Address.blake3Pure refBlockBytes)))) ∨
    ConstBytesCollision p refBlockBytes := by
  have hClaimHash : blake3PureWords p.claim = ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ := by
    unfold IxCCAiur.IxVM.verify verifyClaimStore at h
    cases hrc : p.index.readClaim ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ with
    | none => rw [hrc] at h; exact nomatch h
    | some _ =>
      obtain ⟨hcb, hh⟩ := readClaim_sound hrc
      have hpeq : p.index.claim = p.claim := rfl
      rw [hpeq] at hcb; subst hcb; exact hh
  rcases claim_eq_or_claimBytesCollision (hClaimHash.trans hRef.symm) with hArrEq | hClaimCol
  · have hClaimEq : p.claim = byteListOfByteArray refClaim := by
      rw [← hArrEq, byteListOfByteArray_ofByteList hPOk.1]
    have hKindP : (parseClaimHeader p.claim).kind = .checkEnv := by rw [hClaimEq]; exact hKind
    have hSCP : ClaimBytesSelfContained p.claim := by rw [hClaimEq]; exact hSC
    have hNoAsm := claimStoreFrontier_eq_none_of_claimBytes (d0 := d0) (d1 := d1) (d2 := d2) (d3 := d3)
      (d4 := d4) (d5 := d5) (d6 := d6) (d7 := d7) hSCP
    obtain ⟨_, hdr, pCtx, pRoot, _, rt', st, seeds, env, hhdr, _, _, _, hpCtx, _, hpRoot, _,
      _, _, _, _, _, hRT', _, hAuthTree, _, _, _, _, hCons, hAll, hInv, _, _, hNoRole, hOrig⟩ :=
      verify_checkEnv_selfContained_semantic_typed V h hKindP hNoAsm
    have hpCtxEq : pCtx = parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest := by
      rw [← hpCtx, ← hhdr, hClaimEq]
    have hpRootEq : pRoot = parseAddrWords (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).rest := by
      rw [← hpRoot, hpCtxEq]
    rw [hpCtxEq] at hRT'
    rw [hpRootEq] at hAuthTree
    rcases authRoleTableIn_eq_ref_or_collision hPOk hRT' hRoleHash hRoleParse with rfl | hRoleCol
    · rcases hSeedMem seeds hAuthTree with hIn | hIn
      · exact Or.inr (Or.inr
          (refFalseMember_contradiction_or_collision hPOk hRT' hInv hNoRole hOrig hCons
            (hAll _ hIn).2 rfl (Or.inl rfl) hFalse))
      · exact Or.inr (Or.inr
          (refFalseMember_contradiction_or_collision hPOk hRT' hInv hNoRole hOrig hCons
            (hAll _ hIn).2 rfl (Or.inr rfl) hFalse))
    · exact Or.inr (Or.inl hRoleCol)
  · exact Or.inl hClaimCol

/-! ## Section 6: Satisfiability witness for `IsRefFalseMutMember` -/

/-- Synthetic `.muts` block with one member, a `.thm`-kind safe definition with `lvls` level
parameters whose type and value are both `.ref 0 .nil`, and `refs := [zeroDigestWords]`. -/
def witnessFalseMutBlockBytes (lvls : Nat) : ByteArray :=
  byteArrayOfByteList
    (.cons 193 (.cons 0 (.cons 9 (.cons lvls (.cons 32 (.cons 0 (.cons 32 (.cons 0
      (.cons 0 (.cons 1 (prependDigestWords zeroDigestWords (.cons 0 (.cons 0 .nil)))))))))))))

/-- The one member of the synthetic block: a `.thm`-kind safe definition with `lvls` level
parameters whose wire type and value are both `.ref 0 .nil`. -/
def witnessFalseMutMember (lvls : Nat) : WDef :=
  { kind := .thm, safety := .safe, assertsCode := 0, lvls := lvls,
    typ := .ref 0 .nil, value := .ref 0 .nil }

private theorem witnessFalseRoleBytes_ok' :
    ByteListOk (.cons 0xE8 (.cons 0x03 (.cons Ix.Kernel.specVersion (.cons 1
      (.cons 16 (prependDigestWords zeroDigestWords (.cons 0 .nil))))))) :=
  ⟨by decide, by decide, by decide, by decide, by decide,
    byteListOk_prependDigestWords zeroDigestWords ⟨by decide, trivial⟩⟩

private theorem witnessFalseMutBlockBytes_ok {lvls : Nat} (h : lvls < 128) :
    ByteListOk (.cons 193 (.cons 0 (.cons 9 (.cons lvls (.cons 32 (.cons 0 (.cons 32 (.cons 0
      (.cons 0 (.cons 1 (prependDigestWords zeroDigestWords (.cons 0 (.cons 0 .nil))))))))))))) :=
  ⟨by decide, by decide, by decide, by omega, by decide, by decide, by decide, by decide,
    by decide, by decide,
    byteListOk_prependDigestWords zeroDigestWords ⟨by decide, by decide, trivial⟩⟩

/-- The synthetic block parses to a one-member `.muts` block whose member is a `.thm`-kind safe
definition of wire type `.ref 0 .nil`, with `refs[0] = zeroDigestWords`. -/
theorem witnessFalseMutBlock_parse (lvls : Nat) (hlt : lvls < 128) :
    ∃ pc, parseWConstantWithRefs (byteListOfByteArray (witnessFalseMutBlockBytes lvls)) = some pc ∧
      pc.c.info = .muts [.defn (witnessFalseMutMember lvls)] ∧
      pc.c.refs[0]? = some zeroDigestWords := by
  unfold witnessFalseMutBlockBytes
  rw [byteListOfByteArray_ofByteList (witnessFalseMutBlockBytes_ok hlt)]
  obtain ⟨f, hf⟩ : ∃ f, wireParseFuel = f + 2 := ⟨wireParseFuel - 2, by decide⟩
  unfold parseWConstantWithRefs
  dsimp only
  rw [hf]
  have hN0 : ∀ (n : Nat) (s : ByteList), n < 128 →
      parseTagN0Small (.cons n s) = { ok := true, val := n, rest := s } := by
    intro n s hn
    unfold parseTagN0Small parseTagN0
    simp only [hn, ↓reduceIte]
  have hU : ∀ (b : Nat) (s : ByteList),
      parseU8 (.cons b s) = { ok := true, val := b, rest := s } :=
    fun _ _ => rfl
  have hT193 : ∀ s : ByteList,
      parseTagN4 (.cons 193 s) = { ok := true, flag := 12, lo32 := 1, hi32 := 0, rest := s } :=
    fun _ => rfl
  have hZeroOk : DigestWordsOk zeroDigestWords := by unfold DigestWordsOk zeroDigestWords; decide
  have hRefParse : parseAddrWordsList 1
      (prependDigestWords zeroDigestWords (.cons 0 (.cons 0 .nil))) =
      { ok := true, vals := [zeroDigestWords], rest := .cons 0 (.cons 0 .nil) } := by
    unfold parseAddrWordsList
    rw [parseAddrWords_prependDigestWords hZeroOk]
    rfl
  have hExpr : ∀ (acc : WConstRefs) (rest : ByteList),
      parseWExprFuel (f + 2) acc (.cons 32 (.cons 0 rest)) =
      { ok := true, val := .ref 0 .nil, refs := recordConstRefIdx acc 0, rest := rest } := by
    intro acc rest
    unfold parseWExprFuel
    have hT32 : ∀ s : ByteList,
        parseTagN4 (.cons 32 s) = { ok := true, flag := 2, lo32 := 0, hi32 := 0, rest := s } :=
      fun _ => rfl
    rw [hT32]
    dsimp only
    unfold parseWExprWarmFuel parseWRef
    rw [hN0 0 _ (by decide)]
    rfl
  have hFlags : (Nat.ble (splitQuad (splitTag4 9).r).q 2 &&
      Nat.ble (quadVal (splitQuad (splitTag4 9).r).r) 2 &&
      validDefAssertsCode (splitTag4 9).q) = true := rfl
  have hDef : ∀ (acc : WConstRefs) (rest : ByteList),
      parseWDef (f + 2) acc
        (.cons 9 (.cons lvls (.cons 32 (.cons 0 (.cons 32 (.cons 0 rest)))))) =
      { ok := true,
        val := witnessFalseMutMember lvls,
        refs := recordConstRefIdx (recordConstRefIdx acc 0) 0,
        rest := rest } := by
    intro acc rest
    unfold parseWDef
    rw [hU 9]
    dsimp only
    rw [hFlags]
    dsimp only
    rw [hN0 lvls _ hlt]
    dsimp only
    rw [hExpr]
    dsimp only
    rw [hExpr]
    rfl
  have hMuts : ∀ (acc : WConstRefs) (rest : ByteList),
      parseWMutConsts (f + 2) acc 1
        (.cons 0 (.cons 9 (.cons lvls (.cons 32 (.cons 0 (.cons 32 (.cons 0 rest))))))) =
      { ok := true,
        vals := [.defn (witnessFalseMutMember lvls)],
        refs := recordConstRefIdx (recordConstRefIdx acc 0) 0,
        rest := rest } := by
    intro acc rest
    unfold parseWMutConsts
    unfold parseWMutConstsAux
    rw [hU 0]
    dsimp only
    rw [hDef]
    dsimp only
    unfold parseWMutConstsAux
    rfl
  have hInfo : parseWConstInfo (f + 2) emptyWConstRefs
      (.cons 193 (.cons 0 (.cons 9 (.cons lvls (.cons 32 (.cons 0 (.cons 32 (.cons 0
        (.cons 0 (.cons 1 (prependDigestWords zeroDigestWords
          (.cons 0 (.cons 0 .nil))))))))))))) =
      { ok := true,
        val := .muts [.defn (witnessFalseMutMember lvls)],
        refs := recordConstRefIdx (recordConstRefIdx emptyWConstRefs 0) 0,
        rest := .cons 0 (.cons 1
          (prependDigestWords zeroDigestWords (.cons 0 (.cons 0 .nil)))) } := by
    unfold parseWConstInfo
    rw [hT193]
    dsimp only
    rw [hMuts]
    rfl
  have hShare : ∀ (rAcc : WConstRefs) (s : ByteList),
      parseWExprListFuel (f + 2) 0 rAcc s =
      { ok := true, vals := [], refs := rAcc, rest := s } := by
    intro rAcc s
    unfold parseWExprListFuel
    rfl
  rw [hInfo]
  dsimp only
  rw [hN0 0 _ (by decide)]
  dsimp only
  rw [hShare]
  dsimp only
  rw [hN0 1 _ (by decide)]
  dsimp only
  rw [hRefParse]
  dsimp only
  rw [hN0 0 _ (by decide)]
  dsimp only [parseWUnivList]
  rw [hN0 0 _ (by decide)]
  dsimp only [parseWBinderBlockList]
  refine ⟨_, rfl, rfl, rfl⟩

/-- **`IsRefFalseMutMember` is satisfiable** (with zero `Blake3` kernel evaluation): for the
synthetic role table `witnessFalseRoleBytes` binding `zeroDigestWords` to `False`, one of the two
fixed synthetic blocks `witnessFalseMutBlockBytes 0`, `witnessFalseMutBlockBytes 1` satisfies
`IsRefFalseMutMember` at member index `0`, unless the member projection addresses of **both**
blocks are the all-zero digest. Scope: this witnesses the block-side predicate `hFalse` and the
role-table parse `hRoleParse` only. It does not exhibit an accepting `verify = 1` run, and it does
not prove that the claim-shape hypotheses of the consumer theorems (`hKind`, `hSC`, `hRoleHash`,
`hTarget`) hold together with it; those have the form of the singleton theorem's, for which
`AxiomsTreeSemantics.consumer_no_False_hyps_satisfiable` builds claim bytes at one fixed target. -/
theorem isRefFalseMutMember_satisfiable :
    (blake3PureWords (serWProjConstant 7 0 none
        (digestWordsOfAddress (_root_.Address.blake3Pure (witnessFalseMutBlockBytes 0)))) =
        zeroDigestWords ∧
      blake3PureWords (serWProjConstant 7 0 none
        (digestWordsOfAddress (_root_.Address.blake3Pure (witnessFalseMutBlockBytes 1)))) =
        zeroDigestWords) ∨
    ∃ (refBlockBytes : ByteArray) (rt : WRoleTable) (falseAddr : DigestWords),
      parseWRoleTableExact (byteListOfByteArray witnessFalseRoleBytes) = some rt ∧
      IsRefFalseMutMember rt refBlockBytes 0 falseAddr := by
  have hRoleParse : ∃ rt,
      parseWRoleTableExact (byteListOfByteArray witnessFalseRoleBytes) = some rt ∧
      rt.byAddr = addrNatInsert .empty zeroDigestWords 17 ∧
      keyOfAddr rt zeroDigestWords = falseName := by
    unfold witnessFalseRoleBytes
    rw [byteListOfByteArray_ofByteList witnessFalseRoleBytes_ok']
    refine ⟨_, rfl, rfl, rfl⟩
  obtain ⟨rt, hRTParse, hByAddr, hKeyFalse⟩ := hRoleParse
  have hNotResOfNe : ∀ a : DigestWords, a ≠ zeroDigestWords →
      reservedBasisNames.contains (keyOfAddr rt a) = false := by
    intro a hne
    have hLkNone : lookupRoleByAddr rt a = none := by
      unfold lookupRoleByAddr
      rw [hByAddr]
      unfold addrNatInsert addrNatLookup addrNatLookupLeaf
      dsimp only
      have hdeq : digestWordsEq zeroDigestWords a = false := by
        cases hq : digestWordsEq zeroDigestWords a with
        | false => rfl
        | true => exact False.elim (hne ((digestWordsEq_iff _ _).mp hq).symm)
      rw [hdeq]
    unfold keyOfAddr
    rw [hLkNone]
    rfl
  by_cases h0 : blake3PureWords (serWProjConstant 7 0 none
      (digestWordsOfAddress (_root_.Address.blake3Pure (witnessFalseMutBlockBytes 0)))) =
      zeroDigestWords
  · by_cases h1 : blake3PureWords (serWProjConstant 7 0 none
        (digestWordsOfAddress (_root_.Address.blake3Pure (witnessFalseMutBlockBytes 1)))) =
        zeroDigestWords
    · exact Or.inl ⟨h0, h1⟩
    · obtain ⟨pc, hP, hI, hR⟩ := witnessFalseMutBlock_parse 1 (by decide)
      exact Or.inr ⟨witnessFalseMutBlockBytes 1, rt, zeroDigestWords, hRTParse,
        by decide, hNotResOfNe _ h1, hKeyFalse, pc, _, _, 0, hP, hI, rfl, rfl, hR, by decide⟩
  · obtain ⟨pc, hP, hI, hR⟩ := witnessFalseMutBlock_parse 0 (by decide)
    exact Or.inr ⟨witnessFalseMutBlockBytes 0, rt, zeroDigestWords, hRTParse,
      by decide, hNotResOfNe _ h0, hKeyFalse, pc, _, _, 0, hP, hI, rfl, rfl, hR, by decide⟩

/-! ## Section 7: Axiom fences -/

/-- info: 'IxCCAiur.IxVM.MutualMemberSemantics.buildDeclsFromLoaded_decl_typed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms buildDeclsFromLoaded_decl_typed

/-- info: 'IxCCAiur.IxVM.MutualMemberSemantics.verify_check_selfContained_semantic_typed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_check_selfContained_semantic_typed

/-- info: 'IxCCAiur.IxVM.MutualMemberSemantics.verify_checkEnv_selfContained_semantic_typed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_checkEnv_selfContained_semantic_typed

/-- info: 'IxCCAiur.IxVM.MutualMemberSemantics.mutsDefnMember_keptIn_of_origin_runHashed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mutsDefnMember_keptIn_of_origin_runHashed

/-- info: 'IxCCAiur.IxVM.MutualMemberSemantics.verify_check_no_False_mutMember_runHashed_anyAdvice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_check_no_False_mutMember_runHashed_anyAdvice

/-- info: 'IxCCAiur.IxVM.MutualMemberSemantics.verify_checkEnv_no_False_mutMember_runHashed_anyAdvice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_checkEnv_no_False_mutMember_runHashed_anyAdvice

/-- info: 'IxCCAiur.IxVM.MutualMemberSemantics.isRefFalseMutMember_satisfiable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isRefFalseMutMember_satisfiable

end IxCCAiur.IxVM.MutualMemberSemantics

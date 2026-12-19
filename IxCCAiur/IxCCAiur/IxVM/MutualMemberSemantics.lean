import IxCCAiur.IxVM.VerifySemantics
import IxCCAiur.IxVM.AxiomsTreeSemantics
import IxCCAiur.IxVMCertChain
import IxCK.Kernel.SetTheory.FiniteChain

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

/-! ## Section 8: Full `< 2^32` injectivity of `prependTagN0` and `serWProjConstant`

Removes the `idx < 128` restriction from Sections 1, 4, and 5 and extends projection-record
injectivity and variant disjointness to all four mutual projection variants (`4 = cPrj`,
`5 = rPrj`, `6 = iPrj`, `7 = dPrj`) over the full canonical `TagN(0)` `< 2^32` range. Every
`.muts` block parsed by `parseWConstantWithRefs` from `ByteListOk` bytes automatically has
`ms.length < 2^32` and every constructor's `cidx < 2^32`, so no index bound needs to be assumed
on consumer theorems. -/

private theorem prependTrimmedLE_inj :
    ∀ {k x1 x2 : Nat} {r1 r2 : ByteList},
      x1 < 256 ^ k → x2 < 256 ^ k →
      prependTrimmedLE k x1 r1 = prependTrimmedLE k x2 r2 →
      x1 = x2 ∧ r1 = r2
  | 0, x1, x2, r1, r2, hx1, hx2, h => by
    unfold prependTrimmedLE at h
    exact ⟨by omega, h⟩
  | k + 1, x1, x2, r1, r2, hx1, hx2, h => by
    unfold prependTrimmedLE splitByte256 at h
    dsimp only at h
    injection h with hMod hTail
    have hpow : 256 ^ (k + 1) = 256 ^ k * 256 := Nat.pow_succ 256 k
    have hq1 : x1 / 256 < 256 ^ k := by omega
    have hq2 : x2 / 256 < 256 ^ k := by omega
    obtain ⟨hDiv, hRest⟩ := prependTrimmedLE_inj hq1 hq2 hTail
    refine ⟨?_, hRest⟩
    have hm1 : x1 % 256 = x2 % 256 := hMod
    omega

private theorem tagNHdr_0_256_lt {p : Nat} (h : p < 256) : tagNHdr 0 256 p = p := by
  show (0 * 256 + p) % 256 = p
  omega

private theorem prependTagN0_shape (v : Nat) (rest : ByteList) (hv : v < 4294967296) :
    (v < 128 ∧ prependTagN0 v rest = .cons v rest) ∨
    (128 ≤ v ∧ v < 16512 ∧
      prependTagN0 v rest = .cons (128 + (v - 128) / 256) (.cons ((v - 128) % 256) rest)) ∨
    (16512 ≤ v ∧ v < 82048 ∧
      prependTagN0 v rest = .cons 192 (prependTrimmedLE 2 (v - 16512) rest)) ∨
    (82048 ≤ v ∧ v < 16859264 ∧
      prependTagN0 v rest = .cons 193 (prependTrimmedLE 3 (v - 82048) rest)) ∨
    (16859264 ≤ v ∧ v < 4294967296 ∧
      prependTagN0 v rest = .cons 194 (prependTrimmedLE 4 (v - 16859264) rest)) := by
  unfold prependTagN0 prependTagNSmall
  dsimp only
  cases h1 : Nat.blt v 128 with
  | true =>
    have hlt : v < 128 := Nat.le_of_ble_eq_true h1
    refine Or.inl ⟨hlt, ?_⟩
    show ByteList.cons (tagNHdr 0 256 v) rest = _
    rw [tagNHdr_0_256_lt (by omega)]
  | false =>
    have hge1 : 128 ≤ v := by
      cases Nat.lt_or_ge v 128 with
      | inl hlt => unfold Nat.blt at h1; rw [Nat.ble_eq_true_of_le hlt] at h1; cases h1
      | inr hge => exact hge
    dsimp only
    cases h2 : Nat.blt v 16512 with
    | true =>
      have hlt2 : v < 16512 := Nat.le_of_ble_eq_true h2
      refine Or.inr (Or.inl ⟨hge1, hlt2, ?_⟩)
      show ByteList.cons (tagNHdr 0 256 (128 + (v - 128) / 256)) (.cons ((v - 128) % 256) rest) = _
      rw [tagNHdr_0_256_lt (by omega)]
    | false =>
      have hge2 : 16512 ≤ v := by
        cases Nat.lt_or_ge v 16512 with
        | inl hlt => unfold Nat.blt at h2; rw [Nat.ble_eq_true_of_le hlt] at h2; cases h2
        | inr hge => exact hge
      dsimp only
      cases h3 : Nat.blt v 82048 with
      | true =>
        have hlt3 : v < 82048 := Nat.le_of_ble_eq_true h3
        exact Or.inr (Or.inr (Or.inl ⟨hge2, hlt3, rfl⟩))
      | false =>
        have hge3 : 82048 ≤ v := by
          cases Nat.lt_or_ge v 82048 with
          | inl hlt => unfold Nat.blt at h3; rw [Nat.ble_eq_true_of_le hlt] at h3; cases h3
          | inr hge => exact hge
        dsimp only
        cases h4 : Nat.blt v 16859264 with
        | true =>
          have hlt4 : v < 16859264 := Nat.le_of_ble_eq_true h4
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hge3, hlt4, rfl⟩)))
        | false =>
          have hge4 : 16859264 ≤ v := by
            cases Nat.lt_or_ge v 16859264 with
            | inl hlt => unfold Nat.blt at h4; rw [Nat.ble_eq_true_of_le hlt] at h4; cases h4
            | inr hge => exact hge
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hge4, hv, rfl⟩)))

/-- **Prefix-free injectivity of `prependTagN0` on all `< 2^32` values.** -/
theorem prependTagN0_inj {v1 v2 : Nat} {r1 r2 : ByteList}
    (hv1 : v1 < 4294967296) (hv2 : v2 < 4294967296)
    (h : prependTagN0 v1 r1 = prependTagN0 v2 r2) :
    v1 = v2 ∧ r1 = r2 := by
  rcases prependTagN0_shape v1 r1 hv1 with
    ⟨h1lt, h1eq⟩ | ⟨h1lo, h1hi, h1eq⟩ | ⟨h1lo, h1hi, h1eq⟩ | ⟨h1lo, h1hi, h1eq⟩ | ⟨h1lo, h1hi, h1eq⟩
  · rw [h1eq] at h
    rcases prependTagN0_shape v2 r2 hv2 with
      ⟨h2lt, h2eq⟩ | ⟨h2lo, h2hi, h2eq⟩ | ⟨h2lo, h2hi, h2eq⟩ | ⟨h2lo, h2hi, h2eq⟩ | ⟨h2lo, h2hi, h2eq⟩ <;>
    (rw [h2eq] at h; injection h with hb hr)
    · exact ⟨hb, hr⟩
    · omega
    · omega
    · omega
    · omega
  · rw [h1eq] at h
    rcases prependTagN0_shape v2 r2 hv2 with
      ⟨h2lt, h2eq⟩ | ⟨h2lo, h2hi, h2eq⟩ | ⟨h2lo, h2hi, h2eq⟩ | ⟨h2lo, h2hi, h2eq⟩ | ⟨h2lo, h2hi, h2eq⟩ <;>
    (rw [h2eq] at h; injection h with hb hr)
    · omega
    · injection hr with hm hrest
      exact ⟨by omega, hrest⟩
    · omega
    · omega
    · omega
  · rw [h1eq] at h
    rcases prependTagN0_shape v2 r2 hv2 with
      ⟨h2lt, h2eq⟩ | ⟨h2lo, h2hi, h2eq⟩ | ⟨h2lo, h2hi, h2eq⟩ | ⟨h2lo, h2hi, h2eq⟩ | ⟨h2lo, h2hi, h2eq⟩ <;>
    (rw [h2eq] at h; injection h with hb hr)
    · omega
    · omega
    · obtain ⟨hd, hrest⟩ := prependTrimmedLE_inj (k := 2) (by omega) (by omega) hr
      exact ⟨by omega, hrest⟩
    · omega
    · omega
  · rw [h1eq] at h
    rcases prependTagN0_shape v2 r2 hv2 with
      ⟨h2lt, h2eq⟩ | ⟨h2lo, h2hi, h2eq⟩ | ⟨h2lo, h2hi, h2eq⟩ | ⟨h2lo, h2hi, h2eq⟩ | ⟨h2lo, h2hi, h2eq⟩ <;>
    (rw [h2eq] at h; injection h with hb hr)
    · omega
    · omega
    · omega
    · obtain ⟨hd, hrest⟩ := prependTrimmedLE_inj (k := 3) (by omega) (by omega) hr
      exact ⟨by omega, hrest⟩
    · omega
  · rw [h1eq] at h
    rcases prependTagN0_shape v2 r2 hv2 with
      ⟨h2lt, h2eq⟩ | ⟨h2lo, h2hi, h2eq⟩ | ⟨h2lo, h2hi, h2eq⟩ | ⟨h2lo, h2hi, h2eq⟩ | ⟨h2lo, h2hi, h2eq⟩ <;>
    (rw [h2eq] at h; injection h with hb hr)
    · omega
    · omega
    · omega
    · omega
    · obtain ⟨hd, hrest⟩ := prependTrimmedLE_inj (k := 4) (by omega) (by omega) hr
      exact ⟨by omega, hrest⟩

/-- Distinct mutual projection variants (`4, 5, 6, 7`) never serialize to equal byte lists. -/
theorem serWProjConstant_ne_of_variant_ne {v1 v2 idx1 idx2 : Nat} {opt1 opt2 : Option Nat}
    {blk1 blk2 : DigestWords}
    (hv1 : v1 = 4 ∨ v1 = 5 ∨ v1 = 6 ∨ v1 = 7)
    (hv2 : v2 = 4 ∨ v2 = 5 ∨ v2 = 6 ∨ v2 = 7)
    (hne : v1 ≠ v2) :
    serWProjConstant v1 idx1 opt1 blk1 ≠ serWProjConstant v2 idx2 opt2 blk2 := by
  intro h
  have h1 : ∃ X, serWProjConstant v1 idx1 opt1 blk1 = prependTagN4 13 v1 X := by
    unfold serWProjConstant; cases opt1 <;> exact ⟨_, rfl⟩
  have h2 : ∃ Y, serWProjConstant v2 idx2 opt2 blk2 = prependTagN4 13 v2 Y := by
    unfold serWProjConstant; cases opt2 <;> exact ⟨_, rfl⟩
  obtain ⟨X, hX⟩ := h1
  obtain ⟨Y, hY⟩ := h2
  rw [hX, hY] at h
  rcases hv1 with rfl | rfl | rfl | rfl <;> rcases hv2 with rfl | rfl | rfl | rfl
  all_goals first
    | exact hne rfl
    | (simp only [prependTagN4_13_4, prependTagN4_13_5, prependTagN4_13_6, prependTagN4_13_7] at h;
       injection h with hb; exact absurd hb (by decide))

/-- **Full `< 2^32` injectivity of single-index projection records (`5 = rPrj`, `6 = iPrj`,
`7 = dPrj`).** -/
theorem serWProjConstant_inj_none {v idx1 idx2 : Nat} {blk1 blk2 : DigestWords}
    (hv : v = 5 ∨ v = 6 ∨ v = 7)
    (hi1 : idx1 < 4294967296) (hi2 : idx2 < 4294967296)
    (hOk1 : DigestWordsOk blk1) (hOk2 : DigestWordsOk blk2)
    (h : serWProjConstant v idx1 none blk1 = serWProjConstant v idx2 none blk2) :
    idx1 = idx2 ∧ blk1 = blk2 := by
  unfold serWProjConstant at h
  dsimp only at h
  have hTail :
      prependTagN0 idx1 (prependDigestWords blk1 (.cons 0 (.cons 0 (.cons 0 (.cons 0 .nil))))) =
      prependTagN0 idx2 (prependDigestWords blk2 (.cons 0 (.cons 0 (.cons 0 (.cons 0 .nil))))) := by
    rcases hv with rfl | rfl | rfl
    · rw [prependTagN4_13_5, prependTagN4_13_5] at h; injection h
    · rw [prependTagN4_13_6, prependTagN4_13_6] at h; injection h
    · rw [prependTagN4_13_7, prependTagN4_13_7] at h; injection h
  obtain ⟨hIdxEq, hDig⟩ := prependTagN0_inj hi1 hi2 hTail
  refine ⟨hIdxEq, ?_⟩
  have hParse := congrArg parseAddrWords hDig
  rw [parseAddrWords_prependDigestWords hOk1, parseAddrWords_prependDigestWords hOk2] at hParse
  exact congrArg ParseAddrWords.addr hParse

/-- **Full `< 2^32` injectivity of constructor projection records (`4 = cPrj`).** -/
theorem serWProjConstant_inj_some {idx1 idx2 cidx1 cidx2 : Nat} {blk1 blk2 : DigestWords}
    (hi1 : idx1 < 4294967296) (hi2 : idx2 < 4294967296)
    (hc1 : cidx1 < 4294967296) (hc2 : cidx2 < 4294967296)
    (hOk1 : DigestWordsOk blk1) (hOk2 : DigestWordsOk blk2)
    (h : serWProjConstant 4 idx1 (some cidx1) blk1 = serWProjConstant 4 idx2 (some cidx2) blk2) :
    idx1 = idx2 ∧ cidx1 = cidx2 ∧ blk1 = blk2 := by
  unfold serWProjConstant at h
  dsimp only at h
  rw [prependTagN4_13_4, prependTagN4_13_4] at h
  injection h with _ hTail1
  obtain ⟨hIdxEq, hTail2⟩ := prependTagN0_inj hi1 hi2 hTail1
  obtain ⟨hCidxEq, hDig⟩ := prependTagN0_inj hc1 hc2 hTail2
  refine ⟨hIdxEq, hCidxEq, ?_⟩
  have hParse := congrArg parseAddrWords hDig
  rw [parseAddrWords_prependDigestWords hOk1, parseAddrWords_prependDigestWords hOk2] at hParse
  exact congrArg ParseAddrWords.addr hParse

/-- A constructor projection record (`v = 4`) parses, if at all, as `.cPrj`. -/
theorem serWProjConstant4_parse_cPrj {idx cidx : Nat} {blk : DigestWords} {pc : ParsedWConst}
    (hp : parseWConstantWithRefs (serWProjConstant 4 idx (some cidx) blk) = some pc) :
    ∃ i ci b, pc.c.info = .cPrj i ci b := by
  have hvTag : ∀ (rest : ByteList),
      (parseWConstInfo wireParseFuel emptyWConstRefs (prependTagN4 13 4 rest)).ok = true →
      ∃ i ci b, (parseWConstInfo wireParseFuel emptyWConstRefs (prependTagN4 13 4 rest)).val =
        .cPrj i ci b := by
    intro rest hok
    have hred : parseWConstInfo wireParseFuel emptyWConstRefs (prependTagN4 13 4 rest) =
        parseWConstFlag13 wireParseFuel 4 emptyWConstRefs rest := rfl
    rw [hred] at hok ⊢
    unfold parseWConstFlag13 at hok ⊢
    dsimp only at hok ⊢
    cases h1 : (parseTagN0Small rest).ok <;> rw [h1] at hok
    · exact nomatch hok
    · dsimp only at hok ⊢
      cases h2 : (parseTagN0Small (parseTagN0Small rest).rest).ok <;> rw [h2] at hok
      · exact nomatch hok
      · dsimp only at hok ⊢
        cases h3 : (parseAddrWords (parseTagN0Small (parseTagN0Small rest).rest).rest).ok <;>
          rw [h3] at hok
        · exact nomatch hok
        · exact ⟨_, _, _, rfl⟩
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

/-- A recursor projection record (`v = 5`) parses, if at all, as `.rPrj`. -/
theorem serWProjConstant5_parse_rPrj {idx : Nat} {blk : DigestWords} {pc : ParsedWConst}
    (hp : parseWConstantWithRefs (serWProjConstant 5 idx none blk) = some pc) :
    ∃ i b, pc.c.info = .rPrj i b := by
  have hvTag : ∀ (rest : ByteList),
      (parseWConstInfo wireParseFuel emptyWConstRefs (prependTagN4 13 5 rest)).ok = true →
      ∃ i b, (parseWConstInfo wireParseFuel emptyWConstRefs (prependTagN4 13 5 rest)).val =
        .rPrj i b := by
    intro rest hok
    have hred : parseWConstInfo wireParseFuel emptyWConstRefs (prependTagN4 13 5 rest) =
        parseWConstFlag13 wireParseFuel 5 emptyWConstRefs rest := rfl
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

/-- An inductive projection record (`v = 6`) parses, if at all, as `.iPrj`. -/
theorem serWProjConstant6_parse_iPrj {idx : Nat} {blk : DigestWords} {pc : ParsedWConst}
    (hp : parseWConstantWithRefs (serWProjConstant 6 idx none blk) = some pc) :
    ∃ i b, pc.c.info = .iPrj i b := by
  have hvTag : ∀ (rest : ByteList),
      (parseWConstInfo wireParseFuel emptyWConstRefs (prependTagN4 13 6 rest)).ok = true →
      ∃ i b, (parseWConstInfo wireParseFuel emptyWConstRefs (prependTagN4 13 6 rest)).val =
        .iPrj i b := by
    intro rest hok
    have hred : parseWConstInfo wireParseFuel emptyWConstRefs (prependTagN4 13 6 rest) =
        parseWConstFlag13 wireParseFuel 6 emptyWConstRefs rest := rfl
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

private theorem parseWMutConstsAux_length :
    ∀ (fuel mode n : Nat) {acc : WConstRefs} {s : ByteList} {res : ParseWMutConsts},
      parseWMutConstsAux fuel acc mode n s = res → res.ok = true → res.vals.length = n
  | _, _, 0, _, _, _, h, _ => by simp only [parseWMutConstsAux] at h; subst h; rfl
  | fuel, mode, n + 1, acc, s, res, h, ht => by
    unfold parseWMutConstsAux at h; dsimp only at h
    generalize hpTagDef : parseU8 s = pTag at h
    cases hpTagOk : pTag.ok with
    | false => simp only [hpTagOk] at h; subst h; cases ht
    | true =>
      simp only [hpTagOk] at h
      match htv : pTag.val with
      | 0 =>
        simp only [htv] at h
        cases hm : Nat.beq mode 2 with
        | true => simp only [hm] at h; subst h; cases ht
        | false =>
          simp only [hm] at h
          generalize hpDDef : parseWDef fuel acc pTag.rest = pD at h
          cases hpDOk : pD.ok with
          | false => simp only [hpDOk] at h; subst h; cases ht
          | true =>
            simp only [hpDOk] at h
            generalize hpRestDef : parseWMutConstsAux fuel pD.refs 1 n pD.rest = pRest at h
            cases hpRestOk : pRest.ok with
            | false => simp only [hpRestOk] at h; subst h; cases ht
            | true =>
              simp only [hpRestOk] at h; subst h
              simp only [List.length_cons,
                parseWMutConstsAux_length fuel 1 n hpRestDef hpRestOk]
      | 1 =>
        simp only [htv] at h
        cases hm : Nat.beq mode 1 with
        | true => simp only [hm] at h; subst h; cases ht
        | false =>
          simp only [hm] at h
          generalize hpIDef : parseWInd fuel acc pTag.rest = pI at h
          cases hpIOk : pI.ok with
          | false => simp only [hpIOk] at h; subst h; cases ht
          | true =>
            simp only [hpIOk] at h
            generalize hpRestDef : parseWMutConstsAux fuel pI.refs 2 n pI.rest = pRest at h
            cases hpRestOk : pRest.ok with
            | false => simp only [hpRestOk] at h; subst h; cases ht
            | true =>
              simp only [hpRestOk] at h; subst h
              simp only [List.length_cons,
                parseWMutConstsAux_length fuel 2 n hpRestDef hpRestOk]
      | 2 =>
        simp only [htv] at h
        cases hm : Nat.beq mode 1 with
        | true => simp only [hm] at h; subst h; cases ht
        | false =>
          simp only [hm] at h
          generalize hpRDef : parseWRec fuel acc pTag.rest = pR at h
          cases hpROk : pR.ok with
          | false => simp only [hpROk] at h; subst h; cases ht
          | true =>
            simp only [hpROk] at h
            generalize hpRestDef : parseWMutConstsAux fuel pR.refs 2 n pR.rest = pRest at h
            cases hpRestOk : pRest.ok with
            | false => simp only [hpRestOk] at h; subst h; cases ht
            | true =>
              simp only [hpRestOk] at h; subst h
              simp only [List.length_cons,
                parseWMutConstsAux_length fuel 2 n hpRestDef hpRestOk]
      | _ + 3 => simp only [htv] at h; subst h; cases ht

private theorem parseU8_rest_ok {s : ByteList} {res : ParseU8}
    (hok : ByteListOk s) (h : parseU8 s = res) (ht : res.ok = true) :
    ByteListOk res.rest := by
  cases s with
  | nil => simp [parseU8] at h; subst h; cases ht
  | cons _ rest => simp [parseU8] at h; subst h; exact hok.2

private theorem parseWCtor_cidx_lt {fuel : Nat} {acc : WConstRefs} {s : ByteList} {res : ParseWCtor}
    (hok : ByteListOk s) (h : parseWCtor fuel acc s = res) (ht : res.ok = true) :
    res.val.cidx < 4294967296 := by
  unfold parseWCtor at h; dsimp only at h
  generalize hpFDef : parseU8 s = pF at h
  cases hpFOk : (pF.ok && Nat.ble pF.val 3) with
  | false => simp only [hpFOk] at h; subst h; cases ht
  | true =>
    simp only [hpFOk] at h
    obtain ⟨hF1, _⟩ := (Bool.and_eq_true _ _).mp hpFOk
    have hRestF := parseU8_rest_ok hok hpFDef hF1
    generalize hpLvlsDef : parseTagN0Small pF.rest = pLvls at h
    cases hpLvlsOk : pLvls.ok with
    | false => simp only [hpLvlsOk] at h; subst h; cases ht
    | true =>
      simp only [hpLvlsOk] at h
      have hRestLvls := (parseTagN0Small_reads hRestF hpLvlsDef hpLvlsOk).2.1
      generalize hpCidxDef : parseTagN0Small pLvls.rest = pCidx at h
      cases hpCidxOk : pCidx.ok with
      | false => simp only [hpCidxOk] at h; subst h; cases ht
      | true =>
        simp only [hpCidxOk] at h
        have hCidxLt := (parseTagN0Small_reads hRestLvls hpCidxDef hpCidxOk).1
        split at h; · subst h; cases ht
        split at h; · subst h; cases ht
        split at h; · subst h; cases ht
        split at h
        · subst h; cases ht
        · subst h; exact hCidxLt

private theorem parseWCtors_cidx_lt :
    ∀ (fuel n : Nat) {acc : WConstRefs} {s : ByteList} {res : ParseWCtors},
      ByteListOk s → parseWCtors fuel acc n s = res → res.ok = true →
      ∀ ct ∈ res.vals, ct.cidx < 4294967296
  | _, 0, _, _, _, _, h, _, _, hm => by
    simp only [parseWCtors] at h; subst h; exact nomatch hm
  | fuel, n + 1, acc, s, res, hok, h, ht, ct, hm => by
    unfold parseWCtors at h; dsimp only at h
    generalize hpCDef : parseWCtor fuel acc s = pC at h
    cases hpCOk : pC.ok with
    | false => simp only [hpCOk] at h; subst h; cases ht
    | true =>
      simp only [hpCOk] at h
      generalize hpRestDef : parseWCtors fuel pC.refs n pC.rest = pRest at h
      cases hpRestOk : pRest.ok with
      | false => simp only [hpRestOk] at h; subst h; cases ht
      | true =>
        simp only [hpRestOk] at h; subst h
        cases hm with
        | head => exact parseWCtor_cidx_lt hok hpCDef hpCOk
        | tail _ htl =>
          obtain ⟨_, _, hRestC, _⟩ := parseWCtor_reads hok hpCDef hpCOk
          exact parseWCtors_cidx_lt fuel n hRestC hpRestDef hpRestOk ct htl

private theorem parseWInd_cidx_lt {fuel : Nat} {acc : WConstRefs} {s : ByteList} {res : ParseWInd}
    (hok : ByteListOk s) (h : parseWInd fuel acc s = res) (ht : res.ok = true) :
    ∀ ct ∈ res.val.ctors, ct.cidx < 4294967296 := by
  unfold parseWInd at h; dsimp only at h
  generalize hpUDef : parseU8 s = pU at h
  cases hpUOk : (pU.ok && Nat.ble pU.val 1) with
  | false => simp only [hpUOk] at h; subst h; cases ht
  | true =>
    simp only [hpUOk] at h
    obtain ⟨hU1, _⟩ := (Bool.and_eq_true _ _).mp hpUOk
    have hRestU := parseU8_rest_ok hok hpUDef hU1
    generalize hpLvlsDef : parseTagN0Small pU.rest = pLvls at h
    cases hpLvlsOk : pLvls.ok with
    | false => simp only [hpLvlsOk] at h; subst h; cases ht
    | true =>
      simp only [hpLvlsOk] at h
      have hRestLvls := (parseTagN0Small_reads hRestU hpLvlsDef hpLvlsOk).2.1
      generalize hpParDef : parseTagN0Small pLvls.rest = pPar at h
      cases hpParOk : pPar.ok with
      | false => simp only [hpParOk] at h; subst h; cases ht
      | true =>
        simp only [hpParOk] at h
        have hRestPar := (parseTagN0Small_reads hRestLvls hpParDef hpParOk).2.1
        generalize hpIdxDef : parseTagN0Small pPar.rest = pIdx at h
        cases hpIdxOk : pIdx.ok with
        | false => simp only [hpIdxOk] at h; subst h; cases ht
        | true =>
          simp only [hpIdxOk] at h
          have hRestIdx := (parseTagN0Small_reads hRestPar hpIdxDef hpIdxOk).2.1
          generalize hpTypDef : parseWExprFuel fuel acc pIdx.rest = pTyp at h
          cases hpTypOk : pTyp.ok with
          | false => simp only [hpTypOk] at h; subst h; cases ht
          | true =>
            simp only [hpTypOk] at h
            obtain ⟨_, _, hRestTyp, _⟩ := parseWExpr_reads hRestIdx hpTypDef hpTypOk
            generalize hpNCDef : parseTagN0Small pTyp.rest = pNC at h
            cases hpNCOk : pNC.ok with
            | false => simp only [hpNCOk] at h; subst h; cases ht
            | true =>
              simp only [hpNCOk] at h
              have hRestNC := (parseTagN0Small_reads hRestTyp hpNCDef hpNCOk).2.1
              generalize hpCsDef : parseWCtors fuel pTyp.refs pNC.val pNC.rest = pCs at h
              cases hpCsOk : pCs.ok with
              | false => simp only [hpCsOk] at h; subst h; cases ht
              | true =>
                simp only [hpCsOk] at h; subst h
                exact parseWCtors_cidx_lt fuel pNC.val hRestNC hpCsDef hpCsOk

private theorem parseWMutConstsAux_cidx_lt :
    ∀ (fuel mode n : Nat) {acc : WConstRefs} {s : ByteList} {res : ParseWMutConsts},
      ByteListOk s → parseWMutConstsAux fuel acc mode n s = res → res.ok = true →
      ∀ ind, WMutConst.indc ind ∈ res.vals → ∀ ct ∈ ind.ctors, ct.cidx < 4294967296
  | _, _, 0, _, _, _, _, h, _, _, hm => by
    simp only [parseWMutConstsAux] at h; subst h; exact nomatch hm
  | fuel, mode, n + 1, acc, s, res, hok, h, ht, ind, hm => by
    unfold parseWMutConstsAux at h; dsimp only at h
    generalize hpTagDef : parseU8 s = pTag at h
    cases hpTagOk : pTag.ok with
    | false => simp only [hpTagOk] at h; subst h; cases ht
    | true =>
      simp only [hpTagOk] at h
      have hRestTag := parseU8_rest_ok hok hpTagDef hpTagOk
      match htv : pTag.val with
      | 0 =>
        simp only [htv] at h
        cases hm2 : Nat.beq mode 2 with
        | true => simp only [hm2] at h; subst h; cases ht
        | false =>
          simp only [hm2] at h
          generalize hpDDef : parseWDef fuel acc pTag.rest = pD at h
          cases hpDOk : pD.ok with
          | false => simp only [hpDOk] at h; subst h; cases ht
          | true =>
            simp only [hpDOk] at h
            generalize hpRestDef : parseWMutConstsAux fuel pD.refs 1 n pD.rest = pRest at h
            cases hpRestOk : pRest.ok with
            | false => simp only [hpRestOk] at h; subst h; cases ht
            | true =>
              simp only [hpRestOk] at h; subst h
              cases hm with
              | tail _ htl =>
                obtain ⟨_, _, hRestD, _⟩ := parseWDef_reads hRestTag hpDDef hpDOk
                exact parseWMutConstsAux_cidx_lt fuel 1 n hRestD hpRestDef hpRestOk ind htl
      | 1 =>
        simp only [htv] at h
        cases hm1 : Nat.beq mode 1 with
        | true => simp only [hm1] at h; subst h; cases ht
        | false =>
          simp only [hm1] at h
          generalize hpIDef : parseWInd fuel acc pTag.rest = pI at h
          cases hpIOk : pI.ok with
          | false => simp only [hpIOk] at h; subst h; cases ht
          | true =>
            simp only [hpIOk] at h
            generalize hpRestDef : parseWMutConstsAux fuel pI.refs 2 n pI.rest = pRest at h
            cases hpRestOk : pRest.ok with
            | false => simp only [hpRestOk] at h; subst h; cases ht
            | true =>
              simp only [hpRestOk] at h; subst h
              cases hm with
              | head => exact parseWInd_cidx_lt hRestTag hpIDef hpIOk
              | tail _ htl =>
                obtain ⟨_, _, hRestI, _⟩ := parseWInd_reads hRestTag hpIDef hpIOk
                exact parseWMutConstsAux_cidx_lt fuel 2 n hRestI hpRestDef hpRestOk ind htl
      | 2 =>
        simp only [htv] at h
        cases hm1 : Nat.beq mode 1 with
        | true => simp only [hm1] at h; subst h; cases ht
        | false =>
          simp only [hm1] at h
          generalize hpRDef : parseWRec fuel acc pTag.rest = pR at h
          cases hpROk : pR.ok with
          | false => simp only [hpROk] at h; subst h; cases ht
          | true =>
            simp only [hpROk] at h
            generalize hpRestDef : parseWMutConstsAux fuel pR.refs 2 n pR.rest = pRest at h
            cases hpRestOk : pRest.ok with
            | false => simp only [hpRestOk] at h; subst h; cases ht
            | true =>
              simp only [hpRestOk] at h; subst h
              cases hm with
              | tail _ htl =>
                obtain ⟨_, _, hRestR, _⟩ := parseWRec_reads hRestTag hpRDef hpROk
                exact parseWMutConstsAux_cidx_lt fuel 2 n hRestR hpRestDef hpRestOk ind htl
      | _ + 3 => simp only [htv] at h; subst h; cases ht

private theorem parseWConstFlag13_ne_muts {fuel tag : Nat} {acc : WConstRefs} {s : ByteList}
    {res : ParseWConstInfo} (h : parseWConstFlag13 fuel tag acc s = res)
    (hok : res.ok = true) (ms : List WMutConst) : res.val ≠ .muts ms := by
  unfold parseWConstFlag13 at h
  match tag with
  | 0 =>
    dsimp only at h
    cases hp : (parseWDef fuel acc s).ok with
    | true => rw [hp] at h; subst h; intro heq; cases heq
    | false => rw [hp] at h; subst h; cases hok
  | 1 =>
    dsimp only at h
    cases hp : (parseWRec fuel acc s).ok with
    | true => rw [hp] at h; subst h; intro heq; cases heq
    | false => rw [hp] at h; subst h; cases hok
  | 2 =>
    dsimp only at h
    cases hp : (parseWAxiom fuel acc s).ok with
    | true => rw [hp] at h; subst h; intro heq; cases heq
    | false => rw [hp] at h; subst h; cases hok
  | 3 =>
    dsimp only at h
    cases hp : (parseWQuot fuel acc s).ok with
    | true => rw [hp] at h; subst h; intro heq; cases heq
    | false => rw [hp] at h; subst h; cases hok
  | 4 =>
    dsimp only at h
    cases h1 : (parseTagN0Small s).ok with
    | false => rw [h1] at h; subst h; cases hok
    | true =>
      rw [h1] at h; dsimp only at h
      cases h2 : (parseTagN0Small (parseTagN0Small s).rest).ok with
      | false => rw [h2] at h; subst h; cases hok
      | true =>
        rw [h2] at h; dsimp only at h
        cases h3 : (parseAddrWords (parseTagN0Small (parseTagN0Small s).rest).rest).ok with
        | true => rw [h3] at h; subst h; intro heq; cases heq
        | false => rw [h3] at h; subst h; cases hok
  | 5 | 6 | 7 =>
    dsimp only at h
    cases h1 : (parseTagN0Small s).ok with
    | false => rw [h1] at h; subst h; cases hok
    | true =>
      rw [h1] at h; dsimp only at h
      cases h2 : (parseAddrWords (parseTagN0Small s).rest).ok with
      | true => rw [h2] at h; subst h; intro heq; cases heq
      | false => rw [h2] at h; subst h; cases hok
  | _ + 8 =>
    dsimp only at h; subst h; cases hok

/-- Every `.muts ms` block parsed by `parseWConstantWithRefs` from `ByteListOk` bytes satisfies
`ms.length < 2^32`, and every constructor `ct` of every `.indc ind ∈ ms` satisfies `ct.cidx < 2^32`. -/
theorem parseWConstantWithRefs_muts_bounds {raw : ByteList} {pc : ParsedWConst}
    {ms : List WMutConst}
    (hok : ByteListOk raw) (hp : parseWConstantWithRefs raw = some pc)
    (hInfo : pc.c.info = .muts ms) :
    ms.length < 4294967296 ∧
    ∀ ind, WMutConst.indc ind ∈ ms → ∀ ct ∈ ind.ctors, ct.cidx < 4294967296 := by
  unfold parseWConstantWithRefs at hp; dsimp only at hp
  generalize hpInfoDef : parseWConstInfo wireParseFuel emptyWConstRefs raw = pInfo at hp
  cases hpInfoOk : pInfo.ok with
  | false => simp only [hpInfoOk] at hp; exact nomatch hp
  | true =>
    simp only [hpInfoOk] at hp
    have hpVal : pInfo.val = .muts ms := by
      split at hp; · exact nomatch hp
      split at hp; · exact nomatch hp
      split at hp; · exact nomatch hp
      split at hp; · exact nomatch hp
      split at hp; · exact nomatch hp
      split at hp; · exact nomatch hp
      split at hp; · exact nomatch hp
      split at hp; · exact nomatch hp
      split at hp
      · cases hp; exact hInfo
      · exact nomatch hp
    unfold parseWConstInfo at hpInfoDef; dsimp only at hpInfoDef
    generalize htDef : parseTagN4 raw = t at hpInfoDef
    cases htOk : (t.ok && Nat.beq t.hi32 0) with
    | false => simp only [htOk] at hpInfoDef; subst hpInfoDef; cases hpInfoOk
    | true =>
      simp only [htOk] at hpInfoDef
      obtain ⟨htOk1, _⟩ := (Bool.and_eq_true _ _).mp htOk
      obtain ⟨_, hLo32, _, hRestT, _⟩ := parseTagN4_reads hok htDef htOk1
      match hflVal : t.flag with
      | 12 =>
        simp only [hflVal] at hpInfoDef
        generalize hpMutsDef : parseWMutConsts wireParseFuel emptyWConstRefs t.lo32 t.rest = pMuts at hpInfoDef
        cases hpMutsOk : pMuts.ok with
        | false => simp only [hpMutsOk] at hpInfoDef; subst hpInfoDef; cases hpInfoOk
        | true =>
          simp only [hpMutsOk] at hpInfoDef; subst hpInfoDef
          have hmsEq : pMuts.vals = ms := WConstInfo.muts.inj hpVal
          subst hmsEq
          unfold parseWMutConsts at hpMutsDef
          refine ⟨?_, parseWMutConstsAux_cidx_lt wireParseFuel 0 t.lo32 hRestT hpMutsDef hpMutsOk⟩
          rw [parseWMutConstsAux_length wireParseFuel 0 t.lo32 hpMutsDef hpMutsOk]
          exact hLo32
      | 13 =>
        simp only [hflVal] at hpInfoDef
        exact absurd hpVal (parseWConstFlag13_ne_muts hpInfoDef hpInfoOk ms)
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | _ + 14 =>
        simp only [hflVal] at hpInfoDef; subst hpInfoDef; cases hpInfoOk

/-! ## Section 9: `.defn`/`.opaq` annotations and full `< 2^32` mutual definition member kept-in -/

/-- The stored constant of a matched `.defn`-kind member without a structure-projection target is a
`.defnInfo` whose type and value are the member's converted wire type and value up to `Rules.Annot`. -/
theorem declMatchesMutsDefnMember_defn_annot {rt : WRoleTable} {mk : AddrModelTrie}
    {blobs : BlobTrie} {blk : DigestWords} {c : WConstant} {ms : List WMutConst} {idx : Nat}
    {wd : WDef} {ci : ConstantInfo .anon}
    (h : DeclMatchesMutsDefnMember rt mk blobs blk c ms idx wd ci)
    (hKind : wd.kind = .defn)
    (hNoProj : wProjDefnTarget? c wd = none) :
    ∃ (cv : ConstantVal .anon) (valE type' val' : Ix.Kernel.Expr .anon) (hint : ReducibilityHint),
      cv.name = keyOfAddrWith rt mk (blake3PureWords (serWProjConstant 7 idx none blk)) ∧
      cv.levelParams = levelParamsRange wd.lvls ∧
      (convertRootSlotCtx (mutsDefnRootCtx rt mk blobs blk c ms) (2 * idx) wd.typ).toExpr? =
        some cv.type ∧
      (convertRootSlotCtx (mutsDefnRootCtx rt mk blobs blk c ms) (2 * idx + 1) wd.value).toExpr? =
        some valE ∧
      ci = .defnInfo ⟨cv.name, cv.levelParams, type'⟩ val' hint ∧
      Rules.Annot 0 cv.type type' ∧
      Rules.Annot 0 valE val' := by
  obtain ⟨_, _, ⟨cv, valE, hname, hlvls, hTy, hVal, hshape⟩, hStored⟩ := h
  rcases hshape with ⟨_, _, hint, hd | ⟨_, pTgt, hpTgt, _⟩⟩ | ⟨hk, _⟩ | ⟨hk, _⟩
  · subst hd
    obtain ⟨type', val', rfl, hAnnTy, hAnnVal⟩ := hStored
    exact ⟨cv, valE, type', val', hint, hname, hlvls, hTy, hVal, rfl, hAnnTy, hAnnVal⟩
  · rw [hNoProj] at hpTgt; exact nomatch hpTgt
  · rw [hKind] at hk; exact nomatch hk
  · rw [hKind] at hk; exact nomatch hk

/-- Unconditional `.defn`-kind annotation theorem: type always matches up to `Rules.Annot`, and
value either matches up to `Rules.Annot` or carries a structure-projection rewrite target. -/
theorem declMatchesMutsDefnMember_defn_annot_any {rt : WRoleTable} {mk : AddrModelTrie}
    {blobs : BlobTrie} {blk : DigestWords} {c : WConstant} {ms : List WMutConst} {idx : Nat}
    {wd : WDef} {ci : ConstantInfo .anon}
    (h : DeclMatchesMutsDefnMember rt mk blobs blk c ms idx wd ci)
    (hKind : wd.kind = .defn) :
    ∃ (cv : ConstantVal .anon) (valE type' val' : Ix.Kernel.Expr .anon) (hint : ReducibilityHint),
      cv.name = keyOfAddrWith rt mk (blake3PureWords (serWProjConstant 7 idx none blk)) ∧
      cv.levelParams = levelParamsRange wd.lvls ∧
      (convertRootSlotCtx (mutsDefnRootCtx rt mk blobs blk c ms) (2 * idx) wd.typ).toExpr? =
        some cv.type ∧
      (convertRootSlotCtx (mutsDefnRootCtx rt mk blobs blk c ms) (2 * idx + 1) wd.value).toExpr? =
        some valE ∧
      ci = .defnInfo ⟨cv.name, cv.levelParams, type'⟩ val' hint ∧
      Rules.Annot 0 cv.type type' ∧
      (Rules.Annot 0 valE val' ∨ ∃ pTgt, wProjDefnTarget? c wd = some pTgt) := by
  obtain ⟨_, _, ⟨cv, valE, hname, hlvls, hTy, hVal, hshape⟩, hStored⟩ := h
  rcases hshape with ⟨_, _, hint, hd | ⟨_, pTgt, hpTgt, hd⟩⟩ | ⟨hk, _⟩ | ⟨hk, _⟩
  · subst hd
    obtain ⟨type', val', rfl, hAnnTy, hAnnVal⟩ := hStored
    exact ⟨cv, valE, type', val', hint, hname, hlvls, hTy, hVal, rfl, hAnnTy, Or.inl hAnnVal⟩
  · subst hd
    obtain ⟨type', val', rfl, hAnnTy, _⟩ := hStored
    exact ⟨cv, valE, type', val', hint, hname, hlvls, hTy, hVal, rfl, hAnnTy, Or.inr ⟨pTgt, hpTgt⟩⟩
  · rw [hKind] at hk; exact nomatch hk
  · rw [hKind] at hk; exact nomatch hk

/-- The stored constant of a matched `.opaq`-kind member is an `.axiomInfo` whose type is the
member's converted wire type up to `Rules.Annot`. -/
theorem declMatchesMutsDefnMember_opaq_annot {rt : WRoleTable} {mk : AddrModelTrie}
    {blobs : BlobTrie} {blk : DigestWords} {c : WConstant} {ms : List WMutConst} {idx : Nat}
    {wd : WDef} {ci : ConstantInfo .anon}
    (h : DeclMatchesMutsDefnMember rt mk blobs blk c ms idx wd ci)
    (hKind : wd.kind = .opaq) :
    ∃ (cv : ConstantVal .anon) (type' : Ix.Kernel.Expr .anon),
      cv.name = keyOfAddrWith rt mk (blake3PureWords (serWProjConstant 7 idx none blk)) ∧
      cv.levelParams = levelParamsRange wd.lvls ∧
      (convertRootSlotCtx (mutsDefnRootCtx rt mk blobs blk c ms) (2 * idx) wd.typ).toExpr? =
        some cv.type ∧
      ci = .axiomInfo ⟨cv.name, cv.levelParams, type'⟩ ∧
      Rules.Annot 0 cv.type type' := by
  obtain ⟨_, _, ⟨cv, _, hname, hlvls, hTy, _, hshape⟩, hStored⟩ := h
  rcases hshape with ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨_, _, hd⟩
  · rw [hKind] at hk; exact nomatch hk
  · rw [hKind] at hk; exact nomatch hk
  · subst hd
    obtain ⟨type', rfl, hAnnTy⟩ := hStored
    exact ⟨cv, type', hname, hlvls, hTy, rfl, hAnnTy⟩

/-- **Full run-hashed kept-in theorem for a mutual definition member (NO `idx < 128` bound!):**
for ANY valid member index `idx` of a parsed `ByteListOk` `.muts ms` block (`ms[idx]? = some (.defn wd)`),
`idx < ms.length < 2^32` follows automatically from `parseWConstantWithRefs_muts_bounds`, so full
`< 2^32` injectivity of `serWProjConstant` discharges `DeclMatchesMutsDefnMember` unconditionally
(up to reserved basis roles or run-hashed BLAKE3 collisions). -/
theorem mutsDefnMember_keptIn_of_origin_runHashed_full {p : VerifyParams}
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
    (hAt : ms[idx]? = some (.defn wd)) :
    DeclMatchesMutsDefnMember rt st.modelKeys st.blobs blk blkPC.c ms idx wd ci ∨
    reservedBasisNames.contains (keyOfAddr rt addr) = true ∨
    ConstBytesCollision p (byteArrayOfByteList (serWProjConstant 7 idx none blk)) ∨
    ConstBytesCollision p (byteArrayOfByteList blkRaw) := by
  have hIdxLt : idx < 4294967296 :=
    Nat.lt_trans (List.getElem?_eq_some_iff.mp hAt).1
      (parseWConstantWithRefs_muts_bounds hBlkRawOk hBlkParse hBlkInfo).1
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
      · subst hEq0; subst hEq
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
  · have hciCv : ∃ cv : ConstantVal .anon,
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
      have hMem' : (blk', blkRaw') ∈ p.consts := index_consts_mem hLk'
      have hBlkRaw'Ok : ByteListOk blkRaw' := hPOk.2.1 (blk', blkRaw') hMem'
      have hOkBlk' : DigestWordsOk blk' := hHash' ▸ digestWordsOk_blake3PureWords blkRaw'
      have hIdx'Lt : idx' < 4294967296 :=
        Nat.lt_trans (List.getElem?_eq_some_iff.mp hAt').1
          (parseWConstantWithRefs_muts_bounds hBlkRaw'Ok hParse' (hCEq ▸ hinfo)).1
      obtain ⟨hIdxEq, hBlkEq⟩ :=
        serWProjConstant_inj_none (Or.inr (Or.inr rfl)) hIdx'Lt hIdxLt hOkBlk' hOkBlk hSerEq
      have hIdxEq' : idx = idx' := hIdxEq.symm
      have hBlkEq' : blk = blk' := hBlkEq.symm
      subst hIdxEq'
      subst hBlkEq'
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
          hBlkRaw'Ok hBlkRawOk hRawEq (hHash'.trans hBlkHash.symm)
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
        intro i b hEq; rw [hEq] at hM; exact hM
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

/-! ## Section 10: Full mutual inductive block typed provenance (`DeclFromLoadedFull`, `ConstOriginFull`, `DeclMatchesMutsInd*`)

Closes the remaining gap of `docs/claims.md:214-216`: lifts `IndBlockMemberOrigin` (which fixed
names only) and `StoredFromDecl` (which fixed names and kinds only on `.indDecl`) to full typed
provenance for every inductive former (`v = 6`), constructor (`v = 4`), and recursor (`v = 5` /
standalone `.recr`) of a loaded mutual inductive block, and proves byte-tied run-hashed kept-in
theorems for all three kinds across the full `< 2^32` index space. -/

/-- The conversion context `convertMutsIndBlock` builds once for the `.muts` block `c` (members `ms`)
stored at `blockAddr`. -/
def mutsIndConvCtx (rt : WRoleTable) (mk : AddrModelTrie) (blobs : BlobTrie)
    (blockAddr : DigestWords) (c : WConstant) (ms : List WMutConst) : ConvCtx :=
  { refsTree := buildIdxDigestTree c.refs
    refKeysTree := buildRefKeysTreeWith rt mk c.refs
    recurKeysTree := buildIdxKeyTree (mutRecurKeys rt blake3PureWords blockAddr 0 ms)
    univsTree := buildIdxLevelTree (mapWUnivs c.univs)
    blobs := blobs }

/-- The sharing DAG `convertMutsIndBlock` builds once for the `.muts` block `c`. -/
def mutsIndShareTree (ctx : ConvCtx) (c : WConstant) : IdxExprTree :=
  match c.sharing with
  | [] => .empty
  | _ :: _ => buildSharingTreeAux ctx 0 .empty c.sharing

/-- Typed builder declaration for inductive former `idx` of a loaded `.muts` block. -/
def MutsIndFormerDecl (rt : WRoleTable) (mk : AddrModelTrie) (blobs : BlobTrie)
    (blockAddr : DigestWords) (c : WConstant) (ms : List WMutConst)
    (idx : Nat) (ind : WInd) (c₀ : ConstantInfo .anon) : Prop :=
  let ctx := mutsIndConvCtx rt mk blobs blockAddr c ms
  let shareTree := mutsIndShareTree ctx c
  ∃ kty : Ix.Kernel.Expr .anon,
    wExprToKernelExprTreeFuel shareTree ctx wExprDepthFuel ind.typ = some kty ∧
    c₀ = .indInfo ⟨keyOfAddr rt (blake3PureWords (serWProjConstant 6 idx none blockAddr)),
      levelParamsRange ind.lvls, kty⟩ {}

/-- Typed builder declaration for constructor `ct` of inductive former `idx` of a loaded `.muts`
block (`ind.ctors[ct.cidx]? = some ct`). -/
def MutsIndCtorDecl (rt : WRoleTable) (mk : AddrModelTrie) (blobs : BlobTrie)
    (blockAddr : DigestWords) (c : WConstant) (ms : List WMutConst)
    (idx : Nat) (ct : WCtor) (c₀ : ConstantInfo .anon) : Prop :=
  let ctx := mutsIndConvCtx rt mk blobs blockAddr c ms
  let shareTree := mutsIndShareTree ctx c
  ∃ kty : Ix.Kernel.Expr .anon,
    wExprToKernelExprTreeFuel shareTree ctx wExprDepthFuel ct.typ = some kty ∧
    c₀ = .ctorInfo ⟨keyOfAddr rt (blake3PureWords (serWProjConstant 4 idx (some ct.cidx) blockAddr)),
      levelParamsRange ct.lvls, kty⟩ ct.params ct.fields

/-- Typed builder declaration for recursor member `idx` (`v = 5`) of a loaded `.muts` block
(covering in-block `collectBlockRecs`, channel-7 `convertModelRecBlock` on `.muts rms`, and
`collectStandaloneRecs` on `.muts [.recr r]`). -/
def MutsIndRecDecl (rt : WRoleTable) (mk : AddrModelTrie) (blobs : BlobTrie)
    (blockAddr : DigestWords) (c : WConstant) (ms : List WMutConst)
    (idx : Nat) (r : WRec) (indLvls : Nat) (ctorKeys : List (Key .anon))
    (c₀ : ConstantInfo .anon) : Prop :=
  let rAddr := blake3PureWords (serWProjConstant 5 idx none blockAddr)
  let refsTree := buildIdxDigestTree c.refs
  let refKeysTree := buildRefKeysTreeWith rt mk c.refs
  (convertWRec (keyOfAddr rt rAddr) indLvls ctorKeys r c.sharing refsTree refKeysTree
     (buildIdxKeyTree (mutRecurKeys rt blake3PureWords blockAddr 0 ms)) c.univs blobs = some c₀) ∨
  (convertWRec (keyOfAddrWith rt mk rAddr) indLvls ctorKeys r c.sharing refsTree refKeysTree
     (buildIdxKeyTree (mutRecurKeys rt blake3PureWords blockAddr 0 ms)) c.univs blobs = some c₀) ∨
  (ms = [.recr r] ∧ idx = 0 ∧
   convertWRec (keyOfAddrWith rt mk rAddr) indLvls ctorKeys r c.sharing refsTree refKeysTree
     (idxKeyInsert .empty 0 (keyOfAddrWith rt mk rAddr)) c.univs blobs = some c₀)

/-- Typed builder declaration for a standalone `.recr r` constant loaded at `recAddr`. -/
def StandaloneRecDecl (rt : WRoleTable) (mk : AddrModelTrie) (blobs : BlobTrie)
    (recAddr : DigestWords) (c : WConstant) (r : WRec)
    (indLvls : Nat) (ctorKeys : List (Key .anon)) (c₀ : ConstantInfo .anon) : Prop :=
  let rKey := keyOfAddrWith rt mk recAddr
  convertWRec rKey indLvls ctorKeys r c.sharing (buildIdxDigestTree c.refs)
    (buildRefKeysTreeWith rt mk c.refs) (idxKeyInsert .empty 0 rKey) c.univs blobs = some c₀

/-- **Full typed provenance of every `ConstantInfo` member placed inside an `.indDecl block _`
built by `convertMutsIndBlock`:** upgrades `VerifySemantics.IndBlockMemberOrigin` from names-only
to full wire-converted `levelParams`, `type`, `params`/`fields`, and recursor rules. -/
def IndBlockMemberTyped (rt : WRoleTable) (st : LoadedEnv) (c₀ : ConstantInfo .anon) : Prop :=
  c₀.name.isAux = true ∨
  reservedBasisNames.contains c₀.name = true ∨
  (∃ blk idx blkLC ms ind,
    constTrieLookup st.consts blk = some blkLC ∧
    blkLC.c.info = .muts ms ∧
    ms[idx]? = some (.indc ind) ∧
    MutsIndFormerDecl rt st.modelKeys st.blobs blk blkLC.c ms idx ind c₀) ∨
  (∃ blk idx blkLC ms ind ct,
    constTrieLookup st.consts blk = some blkLC ∧
    blkLC.c.info = .muts ms ∧
    ms[idx]? = some (.indc ind) ∧
    ind.ctors[ct.cidx]? = some ct ∧
    MutsIndCtorDecl rt st.modelKeys st.blobs blk blkLC.c ms idx ct c₀) ∨
  (∃ blk idx blkLC ms r indLvls cKeys,
    (constTrieLookup st.consts blk = some blkLC ∨
     ∃ k, blkLC ∈ recsTrieLookup st.recsByMajor k ∧ blkLC.addr = blk) ∧
    blkLC.c.info = .muts ms ∧
    ms[idx]? = some (.recr r) ∧
    MutsIndRecDecl rt st.modelKeys st.blobs blk blkLC.c ms idx r indLvls cKeys c₀) ∨
  (∃ recAddr recLC r indLvls cKeys,
    (constTrieLookup st.consts recAddr = some recLC ∨
     ∃ k, recLC ∈ recsTrieLookup st.recsByMajor k ∧ recLC.addr = recAddr) ∧
    recLC.c.info = .recr r ∧
    StandaloneRecDecl rt st.modelKeys st.blobs recAddr recLC.c r indLvls cKeys c₀)

private theorem convertWRec_name' {recKey : Key .anon} {indLvls : Nat}
    {ctorKeys : List (Key .anon)} {r : WRec} {sharing : List WExpr}
    {refsTree : IdxDigestTree} {refKeysTree recurKeysTree : IdxKeyTree}
    {rawUnivs : List WUniv} {blobs : BlobTrie} {rInfo : ConstantInfo .anon}
    (h : convertWRec recKey indLvls ctorKeys r sharing refsTree refKeysTree recurKeysTree
      rawUnivs blobs = some rInfo) :
    rInfo.name = recKey := by
  unfold convertWRec at h; dsimp only at h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  cases h; rfl

theorem indBlockMemberTyped_to_origin {rt : WRoleTable} {st : LoadedEnv}
    {c₀ : ConstantInfo .anon} (h : IndBlockMemberTyped rt st c₀) :
    IndBlockMemberOrigin rt st c₀ := by
  rcases h with hAux | hRes |
    ⟨blk, idx, blkLC, ms, ind, hlk, hinfo, hAt, kty, _, rfl⟩ |
    ⟨blk, idx, blkLC, ms, ind, ct, hlk, hinfo, hAt, hCtAt, kty, _, rfl⟩ |
    ⟨blk, idx, blkLC, ms, r, indLvls, cKeys, hSrc, hinfo, hAt, hRec⟩ |
    ⟨recAddr, recLC, r, indLvls, cKeys, hSrc, hinfo, hRec⟩
  · exact Or.inl hAux
  · exact Or.inr (Or.inl hRes)
  · exact Or.inr (Or.inr (Or.inl ⟨6, idx, none, blk, Or.inr (Or.inr rfl),
      ⟨blkLC, ms, Or.inl hlk, hinfo, Or.inr (Or.inr (Or.inl ⟨rfl, ⟨ind, hAt⟩, rfl⟩))⟩,
      Or.inl rfl⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨4, idx, some ct.cidx, blk, Or.inl rfl,
      ⟨blkLC, ms, Or.inl hlk, hinfo,
        Or.inl ⟨rfl, ind, ct, hAt, List.mem_of_getElem? hCtAt, rfl⟩⟩,
      Or.inl rfl⟩))
  · have hName :
        c₀.name = keyOfAddr rt (blake3PureWords (serWProjConstant 5 idx none blk)) ∨
        c₀.name = keyOfAddrWith rt st.modelKeys (blake3PureWords (serWProjConstant 5 idx none blk)) := by
      rcases hRec with h1 | h2 | ⟨_, _, h3⟩
      · exact Or.inl (convertWRec_name' h1)
      · exact Or.inr (convertWRec_name' h2)
      · exact Or.inr (convertWRec_name' h3)
    exact Or.inr (Or.inr (Or.inl ⟨5, idx, none, blk, Or.inr (Or.inl rfl),
      ⟨blkLC, ms, hSrc, hinfo, Or.inr (Or.inl ⟨rfl, ⟨r, hAt⟩, rfl⟩)⟩, hName⟩))
  · rcases hSrc with hlk | ⟨k, hmem, rfl⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨recAddr, recLC, r, hlk, hinfo, convertWRec_name' hRec⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k, recLC, r, hmem, hinfo, convertWRec_name' hRec⟩)))

private theorem mem_listAppendConstInfo' {xs ys : List (ConstantInfo .anon)}
    {x : ConstantInfo .anon} :
    x ∈ listAppendConstInfo xs ys ↔ x ∈ xs ∨ x ∈ ys := by
  induction xs with
  | nil => simp [listAppendConstInfo]
  | cons hd tl ih => simp only [listAppendConstInfo, List.mem_cons, ih, or_assoc]

private theorem convertWCtors_typed {rt : WRoleTable} {st : LoadedEnv} {blockAddr : DigestWords}
    {indIdx : Nat} {blkLC : LoadedConst} {ms : List WMutConst} {ind : WInd}
    (hBlkLk : constTrieLookup st.consts blockAddr = some blkLC)
    (hBlkInfo : blkLC.c.info = .muts ms)
    (hAt : ms[indIdx]? = some (.indc ind)) :
    ∀ {cs : List WCtor} {pos : Nat} {out : List (ConstantInfo .anon)},
      (∀ k x, cs[k]? = some x → ind.ctors[pos + k]? = some x) →
      convertWCtors rt blake3PureWords blockAddr indIdx
        (mutsIndShareTree (mutsIndConvCtx rt st.modelKeys st.blobs blockAddr blkLC.c ms) blkLC.c)
        (mutsIndConvCtx rt st.modelKeys st.blobs blockAddr blkLC.c ms) cs pos = some out →
      ∀ c₀ ∈ out, IndBlockMemberTyped rt st c₀
  | [], _, _, _, h, _, hm => by unfold convertWCtors at h; cases h; exact nomatch hm
  | ct :: rest, pos, _, hShift, h, c₀, hm => by
    unfold convertWCtors at h; dsimp only at h
    cases hcidx : Nat.beq ct.cidx pos with
    | false => rw [hcidx] at h; exact nomatch h
    | true =>
      rw [hcidx] at h; dsimp only at h
      have hCidxEq : ct.cidx = pos := Nat.eq_of_beq_eq_true hcidx
      split at h; · exact nomatch h
      rename_i kty hkty
      split at h
      · rename_i _ hrest
        cases h
        cases hm with
        | head =>
          have hCtAt : ind.ctors[ct.cidx]? = some ct := by
            rw [hCidxEq]
            simpa using hShift 0 ct rfl
          exact Or.inr (Or.inr (Or.inr (Or.inl
            ⟨blockAddr, indIdx, blkLC, ms, ind, ct, hBlkLk, hBlkInfo, hAt, hCtAt, kty, hkty, rfl⟩)))
        | tail _ htl =>
          have hShiftNext : ∀ k x, rest[k]? = some x → ind.ctors[Nat.succ pos + k]? = some x :=
            fun k x hx => by
              have := hShift (k + 1) x hx
              rwa [show pos + (k + 1) = Nat.succ pos + k by omega] at this
          exact convertWCtors_typed hBlkLk hBlkInfo hAt hShiftNext hrest c₀ htl
      · exact nomatch h

private theorem basisRecFallback?_reserved' {k : Key .anon} {ci : ConstantInfo .anon}
    (h : basisRecFallback? k = some ci) : reservedBasisNames.contains ci.name = true := by
  unfold basisRecFallback? at h
  cases k with
  | id _ | aux _ _ => exact nomatch h
  | role r => cases r <;> (cases h <;> decide)

private theorem synthRecFromParts_aux' {cvT : ConstantVal .anon} {tty : Ix.Kernel.Expr .anon}
    {numParams indIndices : Nat} {cs : List (ConstantVal .anon × Nat)}
    {out : List (ConstantInfo .anon)}
    (h : synthRecFromParts cvT tty numParams indIndices cs = some out) :
    ∀ c₀ ∈ out, c₀.name.isAux = true := by
  unfold synthRecFromParts at h; dsimp only at h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  cases h
  intro c₀ hm
  cases hm with
  | head => rfl
  | tail _ htl => exact nomatch htl

private theorem synthRecIfMissingFallback_aux' {trie : FinalTrie .anon} {cvT : ConstantVal .anon}
    {cs : List (ConstantVal .anon × Nat)} {numParams indIndices : Nat}
    {out : List (ConstantInfo .anon)}
    (h : synthRecIfMissingFallback trie cvT cs numParams indIndices = some out) :
    ∀ c₀ ∈ out, c₀.name.isAux = true := by
  unfold synthRecIfMissingFallback at h; dsimp only at h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  split at h
  · rename_i hsp; cases h; exact synthRecFromParts_aux' hsp
  · split at h; · exact nomatch h
    exact synthRecFromParts_aux' h

private theorem synthRecIfMissing_typed {rt : WRoleTable} {st : LoadedEnv}
    {trieOpt : Option (FinalTrie .anon)} {indInfos ctorInfos : List (ConstantInfo .anon)}
    {numParams indIndices : Nat} {out : List (ConstantInfo .anon)}
    (h : synthRecIfMissing trieOpt indInfos ctorInfos numParams indIndices = some out) :
    ∀ c₀ ∈ out, IndBlockMemberTyped rt st c₀ := by
  unfold synthRecIfMissing at h
  cases indInfos with
  | nil => exact nomatch h
  | cons firstCi moreInds =>
    cases moreInds with
    | cons _ _ => exact nomatch h
    | nil =>
      cases firstCi with
      | indInfo cvT _ =>
        dsimp only at h
        cases hfb : basisRecFallback? cvT.name with
        | some _ =>
          rw [hfb] at h; cases h
          intro c₀ hm
          cases hm with
          | head => exact Or.inr (Or.inl (basisRecFallback?_reserved' hfb))
          | tail _ htl => exact nomatch htl
        | none =>
          rw [hfb] at h; dsimp only at h
          cases hl : hasLetFO cvT.type with
          | true =>
            rw [hl] at h; dsimp only at h
            cases trieOpt with
            | none => exact nomatch h
            | some _ => intro c₀ hm; exact Or.inl (synthRecIfMissingFallback_aux' h c₀ hm)
          | false =>
            rw [hl] at h; dsimp only at h
            cases hfast : synthRecFromParts cvT cvT.type numParams indIndices (extractCtorList ctorInfos) with
            | some _ =>
              rw [hfast] at h; cases h
              intro c₀ hm; exact Or.inl (synthRecFromParts_aux' hfast c₀ hm)
            | none =>
              rw [hfast] at h; dsimp only at h
              cases trieOpt with
              | none => exact nomatch h
              | some _ => intro c₀ hm; exact Or.inl (synthRecIfMissingFallback_aux' h c₀ hm)
      | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _ | projInfo _ =>
        exact nomatch h

private theorem filterOwnedStandaloneRecs_mem' {asm : AddrNatTrie} :
    ∀ {lcs : List LoadedConst} {lc : LoadedConst},
      lc ∈ filterOwnedStandaloneRecs asm lcs → lc ∈ lcs
  | [], _, h => nomatch h
  | hd :: _, _, h => by
    unfold filterOwnedStandaloneRecs at h
    cases hb : addrSetContains asm hd.addr with
    | true => rw [hb] at h; exact List.mem_cons_of_mem hd (filterOwnedStandaloneRecs_mem' h)
    | false =>
      rw [hb] at h
      cases h with
      | head => exact List.mem_cons_self
      | tail _ htl => exact List.mem_cons_of_mem hd (filterOwnedStandaloneRecs_mem' htl)

private theorem findFirstCanonicalAssumedRec_mem' {asm : AddrNatTrie}
    {indLvls numParams indIndices numCtors : Nat} :
    ∀ {lcs : List LoadedConst} {lc : LoadedConst},
      findFirstCanonicalAssumedRec asm indLvls numParams indIndices numCtors lcs = some lc → lc ∈ lcs
  | [], _, h => nomatch h
  | hd :: _, _, h => by
    unfold findFirstCanonicalAssumedRec at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem hd (findFirstCanonicalAssumedRec_mem' h)

private theorem selectStandaloneRecsForInd_mem' {asm : AddrNatTrie} {hasBlockRecs : Bool}
    {indLvls numParams indIndices numCtors : Nat} {lcs : List LoadedConst} {lc : LoadedConst}
    (h : lc ∈ selectStandaloneRecsForInd asm hasBlockRecs indLvls numParams indIndices numCtors lcs) :
    lc ∈ lcs := by
  unfold selectStandaloneRecsForInd at h; dsimp only at h
  cases hasBlockRecs with
  | true => exact filterOwnedStandaloneRecs_mem' h
  | false =>
    dsimp only at h
    cases hown : filterOwnedStandaloneRecs asm lcs with
    | cons _ _ =>
      rw [hown] at h; dsimp only at h
      rw [← hown] at h
      exact filterOwnedStandaloneRecs_mem' h
    | nil =>
      rw [hown] at h
      cases hfind : findFirstCanonicalAssumedRec asm indLvls numParams indIndices numCtors lcs with
      | none => rw [hfind] at h; exact nomatch h
      | some _ =>
        rw [hfind] at h
        cases h with
        | head => exact findFirstCanonicalAssumedRec_mem' hfind
        | tail _ hm => exact nomatch hm

private theorem collectStandaloneRecs_typed {rt : WRoleTable} {st : LoadedEnv}
    {indLvls : Nat} {ctorKeys : List (Key .anon)} {k : DigestWords} :
    ∀ {lcs : List LoadedConst} {out : List (ConstantInfo .anon)},
      (∀ lc ∈ lcs, lc ∈ recsTrieLookup st.recsByMajor k) →
      collectStandaloneRecs rt blake3PureWords st.modelKeys indLvls ctorKeys st.blobs lcs = some out →
      ∀ c₀ ∈ out, IndBlockMemberTyped rt st c₀
  | [], _, _, h, _, hm => by unfold collectStandaloneRecs at h; cases h; exact nomatch hm
  | lc :: rest, _, hsub, h, c₀, hm => by
    unfold collectStandaloneRecs at h
    have hsubRest : ∀ lc' ∈ rest, lc' ∈ recsTrieLookup st.recsByMajor k :=
      fun lc' h' => hsub lc' (List.mem_cons_of_mem lc h')
    cases hinfo : lc.c.info with
    | recr r =>
      rw [hinfo] at h; dsimp only at h
      split at h; · exact nomatch h
      rename_i _ hrInfo
      split at h
      · rename_i _ hrest
        cases h
        cases hm with
        | head =>
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨lc.addr, lc, r, indLvls, ctorKeys, Or.inr ⟨k, hsub lc List.mem_cons_self, rfl⟩,
              hinfo, hrInfo⟩))))
        | tail _ htl => exact collectStandaloneRecs_typed hsubRest hrest c₀ htl
      · exact nomatch h
    | muts ms =>
      rw [hinfo] at h; dsimp only at h
      cases ms with
      | nil => exact nomatch h
      | cons m more =>
        cases more with
        | cons _ _ => cases m <;> exact nomatch h
        | nil =>
          cases m with
          | recr r =>
            dsimp only at h
            split at h; · exact nomatch h
            rename_i _ hrInfo
            split at h
            · rename_i _ hrest
              cases h
              cases hm with
              | head =>
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                  ⟨lc.addr, 0, lc, [.recr r], r, indLvls, ctorKeys,
                    Or.inr ⟨k, hsub lc List.mem_cons_self, rfl⟩, hinfo, rfl,
                    Or.inr (Or.inr ⟨rfl, rfl, hrInfo⟩)⟩))))
              | tail _ htl => exact collectStandaloneRecs_typed hsubRest hrest c₀ htl
            · exact nomatch h
          | indc _ | defn _ => exact nomatch h
    | defn _ | axio _ | quot _ | cPrj _ _ _ | rPrj _ _ | iPrj _ _ | dPrj _ _ =>
      rw [hinfo] at h; exact nomatch h

private theorem convertModelRecBlock_typed {rt : WRoleTable} {st : LoadedEnv}
    {recBlock : DigestWords} {indLvls : Nat} {fallbackCtors : List (Key .anon)}
    {out : List (ConstantInfo .anon)}
    (h : convertModelRecBlock rt blake3PureWords st recBlock indLvls fallbackCtors = some out) :
    ∀ c₀ ∈ out, IndBlockMemberTyped rt st c₀ := by
  unfold convertModelRecBlock at h
  cases hlk : constTrieLookup st.consts recBlock with
  | none => rw [hlk] at h; exact nomatch h
  | some recLC =>
    rw [hlk] at h; dsimp only at h
    cases hinfo : recLC.c.info with
    | recr r =>
      rw [hinfo] at h; dsimp only at h
      split at h; · exact nomatch h
      rename_i cKeys _
      split at h; · exact nomatch h
      rename_i _ hrInfo
      cases h
      intro c₀ hm
      cases hm with
      | head =>
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨recBlock, recLC, r, indLvls, cKeys, Or.inl hlk, hinfo, hrInfo⟩))))
      | tail _ htl => exact nomatch htl
    | muts rms =>
      rw [hinfo] at h; dsimp only at h
      generalize hrk : buildIdxKeyTree (mutRecurKeys rt blake3PureWords recBlock 0 rms) = rk at h
      generalize hrms : rms = rms' at h
      have hShift0 : ∀ k x, rms'[k]? = some x → rms[0 + k]? = some x :=
        fun k x hx => by rw [← hrms] at hx; simpa using hx
      clear hrms
      generalize (0 : Nat) = j at h hShift0
      revert h; revert hShift0; revert out; revert j
      induction rms' with
      | nil =>
        intro _ _ _ h
        unfold convertModelRecBlock.go at h
        cases h; intro _ hm; exact nomatch hm
      | cons m rest ih =>
        intro j _ hShift h
        have hShiftNext : ∀ k x, rest[k]? = some x → rms[Nat.succ j + k]? = some x :=
          fun k x hx => by
            have := hShift (k + 1) x hx
            rwa [show j + (k + 1) = Nat.succ j + k by omega] at this
        unfold convertModelRecBlock.go at h
        cases m with
        | recr r =>
          dsimp only at h
          split at h; · exact nomatch h
          rename_i cKeys _
          split at h
          · rename_i _ _ hrInfo hrest
            cases h
            have hAt : rms[j]? = some (.recr r) := hShift 0 (.recr r) rfl
            intro c₀ hm
            cases hm with
            | head =>
              rw [← hrk] at hrInfo
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                ⟨recBlock, j, recLC, rms, r, indLvls, cKeys, Or.inl hlk, hinfo, hAt,
                  Or.inr (Or.inl hrInfo)⟩))))
            | tail _ htl => exact ih (Nat.succ j) hShiftNext hrest c₀ htl
          · exact nomatch h
        | indc _ | defn _ => exact nomatch h
    | defn _ | axio _ | quot _ | cPrj _ _ _ | rPrj _ _ | iPrj _ _ | dPrj _ _ =>
      rw [hinfo] at h; exact nomatch h

private theorem convertMutsIndBlock_typed {rt : WRoleTable} {st : LoadedEnv}
    {trieOpt : Option (FinalTrie .anon)} {blockAddr : DigestWords}
    {blkLC : LoadedConst} {ms : List WMutConst} {d : Declaration .anon}
    (hBlkLk : constTrieLookup st.consts blockAddr = some blkLC)
    (hBlkInfo : blkLC.c.info = .muts ms)
    (h : convertMutsIndBlock rt blake3PureWords st trieOpt blockAddr blkLC.c ms = some d) :
    ∃ block nP, d = .indDecl block nP ∧ ∀ c₀ ∈ block, IndBlockMemberTyped rt st c₀ := by
  unfold convertMutsIndBlock at h; dsimp only at h
  cases hnd : wMutConstsNoDefn ms with
  | false => rw [hnd] at h; exact nomatch h
  | true =>
  rw [hnd] at h; dsimp only at h
  split at h; · exact nomatch h
  rename_i indInfos ctorInfos ctorKeys numParams indIndices indLvls firstIndAddr hInds
  have hIndsTyped : (∀ c₀ ∈ indInfos, IndBlockMemberTyped rt st c₀) ∧
      (∀ c₀ ∈ ctorInfos, IndBlockMemberTyped rt st c₀) := by
    clear h
    change convertMutsIndBlock.collectInds rt blake3PureWords blockAddr
        (mutsIndConvCtx rt st.modelKeys st.blobs blockAddr blkLC.c ms)
        (mutsIndShareTree (mutsIndConvCtx rt st.modelKeys st.blobs blockAddr blkLC.c ms) blkLC.c)
        0 ms = some (indInfos, ctorInfos, ctorKeys, numParams, indIndices, indLvls, firstIndAddr) at hInds
    generalize hctx : mutsIndConvCtx rt st.modelKeys st.blobs blockAddr blkLC.c ms = ctx at hInds
    generalize hst : mutsIndShareTree ctx blkLC.c = stree at hInds
    generalize hms : ms = ms' at hInds
    have hShift0 : ∀ k x, ms'[k]? = some x → ms[0 + k]? = some x :=
      fun k x hx => by rw [← hms] at hx; simpa using hx
    clear hms
    generalize (0 : Nat) = idx at hInds hShift0
    revert hInds; revert hShift0; revert firstIndAddr; revert indLvls; revert indIndices
    revert numParams; revert ctorKeys; revert ctorInfos; revert indInfos; revert idx
    induction ms' with
    | nil =>
      intro _ _ _ _ _ _ _ _ _ hInds
      unfold convertMutsIndBlock.collectInds at hInds; cases hInds
      exact ⟨(fun _ hm => nomatch hm), (fun _ hm => nomatch hm)⟩
    | cons m rest ih =>
      intro idx _ _ _ _ _ _ _ hShift hInds
      have hShiftNext : ∀ k x, rest[k]? = some x → ms[Nat.succ idx + k]? = some x :=
        fun k x hx => by
          have := hShift (k + 1) x hx
          rwa [show idx + (k + 1) = Nat.succ idx + k by omega] at this
      unfold convertMutsIndBlock.collectInds at hInds
      cases m with
      | indc ind =>
        dsimp only at hInds
        split at hInds; · exact nomatch hInds
        rename_i kty hkty
        split at hInds; · exact nomatch hInds
        rename_i _ hctors
        split at hInds; · exact nomatch hInds
        rename_i _ _ _ _ _ _ _ hrest
        cases hInds
        have hAt : ms[idx]? = some (.indc ind) := hShift 0 (.indc ind) rfl
        obtain ⟨hI, hC⟩ := ih _ _ _ _ _ _ _ _ hShiftNext hrest
        refine ⟨fun c₀ hm => ?_, fun c₀ hm => ?_⟩
        · cases hm with
          | head =>
            rw [← hst, ← hctx] at hkty
            exact Or.inr (Or.inr (Or.inl
              ⟨blockAddr, idx, blkLC, ms, ind, hBlkLk, hBlkInfo, hAt, kty, hkty, rfl⟩))
          | tail _ htl => exact hI c₀ htl
        · rcases mem_listAppendConstInfo'.mp hm with h1 | h2
          · rw [← hst, ← hctx] at hctors
            exact convertWCtors_typed hBlkLk hBlkInfo hAt
              (fun k x hx => by simpa using hx) hctors c₀ h1
          · exact hC c₀ h2
      | recr _ =>
        dsimp only at hInds
        exact ih _ _ _ _ _ _ _ _ hShiftNext hInds
      | defn _ =>
        exact nomatch hInds
  cases hmod : addrDigestLookup st.modelRecBlocks blockAddr with
  | some recBlock =>
    rw [hmod] at h; dsimp only at h
    cases hhr : mutsHasRecr ms with
    | true => rw [hhr] at h; exact nomatch h
    | false =>
    rw [hhr] at h; dsimp only at h
    cases hallm : allIndOwnedRecsMatchBlock blake3PureWords st blockAddr recBlock 0 ms with
    | false => rw [hallm] at h; exact nomatch h
    | true =>
    rw [hallm] at h; dsimp only at h
    cases hmrec : convertModelRecBlock rt blake3PureWords st recBlock indLvls ctorKeys with
    | none => rw [hmrec] at h; exact nomatch h
    | some _ =>
      rw [hmrec] at h; cases h
      refine ⟨_, numParams, rfl, fun c₀ hm => ?_⟩
      rcases mem_listAppendConstInfo'.mp hm with h1 | h23
      · exact hIndsTyped.1 c₀ h1
      · rcases mem_listAppendConstInfo'.mp h23 with h2 | h3
        · exact hIndsTyped.2 c₀ h2
        · exact convertModelRecBlock_typed hmrec c₀ h3
  | none =>
    rw [hmod] at h; dsimp only at h
    split at h; · exact nomatch h
    rename_i blockRecs hBRecs
    have hBRecsTyped : ∀ c₀ ∈ blockRecs, IndBlockMemberTyped rt st c₀ := by
      clear h
      generalize hrk : buildIdxKeyTree (mutRecurKeys rt blake3PureWords blockAddr 0 ms) = rk at hBRecs
      generalize hms : ms = ms' at hBRecs
      have hShift0 : ∀ k x, ms'[k]? = some x → ms[0 + k]? = some x :=
        fun k x hx => by rw [← hms] at hx; simpa using hx
      clear hms
      generalize (0 : Nat) = idx at hBRecs hShift0
      revert hBRecs; revert hShift0; revert blockRecs; revert idx
      induction ms' with
      | nil =>
        intro _ _ _ hBRecs
        unfold convertMutsIndBlock.collectBlockRecs at hBRecs; cases hBRecs
        intro _ hm; exact nomatch hm
      | cons m rest ih =>
        intro idx _ hShift hBRecs
        have hShiftNext : ∀ k x, rest[k]? = some x → ms[Nat.succ idx + k]? = some x :=
          fun k x hx => by
            have := hShift (k + 1) x hx
            rwa [show idx + (k + 1) = Nat.succ idx + k by omega] at this
        unfold convertMutsIndBlock.collectBlockRecs at hBRecs
        cases m with
        | recr r =>
          dsimp only at hBRecs
          split at hBRecs
          · rename_i _ _ hrInfo hrest
            cases hBRecs
            have hAt : ms[idx]? = some (.recr r) := hShift 0 (.recr r) rfl
            intro c₀ hm
            cases hm with
            | head =>
              rw [← hrk] at hrInfo
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                ⟨blockAddr, idx, blkLC, ms, r, indLvls, ctorKeys, Or.inl hBlkLk, hBlkInfo, hAt,
                  Or.inl hrInfo⟩))))
            | tail _ htl => exact ih (Nat.succ idx) _ hShiftNext hrest c₀ htl
          · exact nomatch hBRecs
        | indc _ =>
          dsimp only at hBRecs
          exact ih (Nat.succ idx) _ hShiftNext hBRecs
        | defn _ =>
          exact nomatch hBRecs
    split at h; · exact nomatch h
    rename_i extRecs hExt
    have hExtTyped : ∀ c₀ ∈ extRecs, IndBlockMemberTyped rt st c₀ :=
      collectStandaloneRecs_typed (fun _ hlc => selectStandaloneRecsForInd_mem' hlc) hExt
    split at h
    · split at h
      · rename_i _ hSynth
        cases h
        refine ⟨_, numParams, rfl, fun c₀ hm => ?_⟩
        rcases mem_listAppendConstInfo'.mp hm with h1 | h23
        · exact hIndsTyped.1 c₀ h1
        · rcases mem_listAppendConstInfo'.mp h23 with h2 | h3
          · exact hIndsTyped.2 c₀ h2
          · exact synthRecIfMissing_typed hSynth c₀ h3
      · exact nomatch h
    · cases h
      refine ⟨_, numParams, rfl, fun c₀ hm => ?_⟩
      rcases mem_listAppendConstInfo'.mp hm with h1 | h23
      · exact hIndsTyped.1 c₀ h1
      · rcases mem_listAppendConstInfo'.mp h23 with h2 | h3
        · exact hIndsTyped.2 c₀ h2
        · rcases mem_listAppendConstInfo'.mp h3 with h3a | h3b
          · exact hBRecsTyped c₀ h3a
          · exact hExtTyped c₀ h3b

/-- **Full kernel backward-provenance relation on one inductive-block member** (covering both the
modeled route `DeclIndRunJ` and the native route `DeclNativeRunJ`): preserves constructor variant,
`name`, `levelParams`, `nP`/`nF` (for constructors), `mI`/`rP` (for recursors), and type
annotation/defeq provenance. -/
def StoredIndMemberFull (c₀ ci : ConstantInfo .anon) : Prop :=
  (∃ cvT caps₀ cvS caps,
    c₀ = .indInfo cvT caps₀ ∧ ci = .indInfo cvS caps ∧
    cvS.name = cvT.name ∧ cvS.levelParams = cvT.levelParams ∧
    (Rules.Annot 0 cvT.type cvS.type ∨
      ∃ (ty₀ ty' : Ix.Kernel.Expr .anon),
        Rules.Annot 0 cvT.type ty₀ ∧ Rules.Annot 0 ty' cvS.type)) ∨
  (∃ cvC nP nF cvCa,
    c₀ = .ctorInfo cvC nP nF ∧ ci = .ctorInfo cvCa nP nF ∧
    cvCa.name = cvC.name ∧ cvCa.levelParams = cvC.levelParams ∧
    (Rules.Annot 0 cvC.type cvCa.type ∨
      ∃ (ty₀ ty' : Ix.Kernel.Expr .anon),
        Rules.Annot 0 cvC.type ty₀ ∧ Rules.Annot 0 ty' cvCa.type)) ∨
  (∃ cvR mI rP rs₀ cvRa rs',
    c₀ = .recInfo cvR mI rP rs₀ ∧ ci = .recInfo cvRa mI rP rs' ∧
    cvRa.name = cvR.name ∧ cvRa.levelParams = cvR.levelParams ∧
    (Rules.Annot 0 cvR.type cvRa.type ∨
      ∃ (tyRi : Ix.Kernel.Expr .anon) (envR : Env .anon),
        Rules.Annot 0 cvR.type tyRi ∧ Model.rulesJ.defeq envR 0 tyRi cvRa.type))

/-- **Full kernel backward-provenance relation linking a stored `ConstantInfo .anon` back to the
input `Declaration .anon` that installed it** (upgrades `VerifySemantics.StoredFromDecl`'s
`.indDecl` branch to `StoredIndMemberFull`). -/
def StoredFromDeclFull (d : Declaration .anon) (ci : ConstantInfo .anon) : Prop :=
  match d with
  | .defnDecl cv val hint =>
    ∃ type' val',
      ci = .defnInfo ⟨cv.name, cv.levelParams, type'⟩ val' hint ∧
      Rules.Annot 0 cv.type type' ∧
      Rules.Annot 0 val val'
  | .thmDecl cv val =>
    ∃ type' val',
      ci = .thmInfo ⟨cv.name, cv.levelParams, type'⟩ val' ∧
      Rules.Annot 0 cv.type type' ∧
      Rules.Annot 0 val val'
  | .opaqueDecl cv _ =>
    ∃ type',
      ci = .axiomInfo ⟨cv.name, cv.levelParams, type'⟩ ∧
      Rules.Annot 0 cv.type type'
  | .axiomDecl cv =>
    ∃ type',
      ci = .axiomInfo ⟨cv.name, cv.levelParams, type'⟩ ∧
      Rules.Annot 0 cv.type type' ∧
      (cv.name = propextName ∨ cv.name = choiceName)
  | .basisDecl kind => ci ∈ kind.declsA
  | .quotDecl _ _ => ci ∈ BasisKind.quotK.declsA
  | .indDecl block _ =>
    PinnedBasis ci ∨
    ci.name.isAux = true ∨
    ∃ c₀ ∈ block, StoredIndMemberFull c₀ ci

theorem storedIndMemberFull_name {c₀ ci : ConstantInfo .anon} (h : StoredIndMemberFull c₀ ci) :
    ci.name = c₀.name := by
  rcases h with ⟨_, _, _, _, rfl, rfl, hn, _⟩ |
    ⟨_, _, _, _, rfl, rfl, hn, _⟩ |
    ⟨_, _, _, _, _, _, rfl, rfl, hn, _⟩ <;> exact hn

theorem storedFromDeclFull_to_stored {d : Declaration .anon} {ci : ConstantInfo .anon}
    (h : StoredFromDeclFull d ci) : StoredFromDecl d ci := by
  cases d with
  | defnDecl _ _ _ | thmDecl _ _ | opaqueDecl _ _ | axiomDecl _ | basisDecl _ | quotDecl _ _ =>
    exact h
  | indDecl block nP =>
    rcases h with hPin | hAux | ⟨c₀, hc₀, hFull⟩
    · exact Or.inl hPin
    · exact Or.inr (Or.inl hAux)
    · rcases hFull with ⟨_, _, _, _, rfl, rfl, hn, _⟩ |
        ⟨_, _, _, _, rfl, rfl, hn, _⟩ |
        ⟨_, _, _, _, _, _, rfl, rfl, hn, _⟩
      · exact Or.inr (Or.inr ⟨_, hc₀, hn, Or.inl ⟨_, _, rfl⟩⟩)
      · exact Or.inr (Or.inr ⟨_, hc₀, hn, Or.inr (Or.inl ⟨_, _, _, rfl⟩)⟩)
      · exact Or.inr (Or.inr ⟨_, hc₀, hn, Or.inr (Or.inr ⟨_, _, _, _, rfl⟩)⟩)

private theorem basisInstallRun_mem' {env env₂ : Env .anon} {cs : List (ConstantInfo .anon)}
    (h : BasisInstallRun env cs env₂) :
    ∀ ci ∈ env₂.consts, ci ∈ env.consts ∨ ci ∈ cs := by
  induction cs generalizing env with
  | nil => cases h; intro _ hci; exact Or.inl hci
  | cons c _ ih =>
    obtain ⟨_, hrest⟩ := h
    intro ci hci
    rcases ih hrest ci hci with h1 | h2
    · cases h1 with
      | head => exact Or.inr List.mem_cons_self
      | tail _ htl => exact Or.inl htl
    · exact Or.inr (List.mem_cons_of_mem c h2)

private theorem consSumCtors_mem' {nP : Nat} :
    ∀ {cs : List (ConstantVal .anon × Nat)} {env : Env .anon} {ci : ConstantInfo .anon},
      ci ∈ (consSumCtors nP cs env).consts →
      ci ∈ env.consts ∨ ∃ c ∈ cs, ci = .ctorInfo c.1 nP c.2
  | [], _, _, h => Or.inl h
  | c :: _, _, _, h => by
    unfold consSumCtors at h
    rcases consSumCtors_mem' h with h1 | ⟨c', hc', heq⟩
    · cases h1 with
      | head => exact Or.inr ⟨c, List.mem_cons_self, rfl⟩
      | tail _ htl => exact Or.inl htl
    · exact Or.inr ⟨c', List.mem_cons_of_mem c hc', heq⟩

private theorem checkNativeTable_mem' {p : NativeParts .anon}
    {ctorsA : List (ConstantVal .anon × Nat)} {sortss : List (List Level)}
    {env env₂ : Env .anon}
    (h : checkNativeTable (m := CheckM .anon) p ctorsA sortss env = .ok env₂) :
    ∀ ci ∈ env₂.consts, ci ∈ env.consts ∨ ci.name.isAux = true := by
  unfold checkNativeTable at h
  cases ctorsA with
  | nil => simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; exact fun _ => Or.inl
  | cons _ restC =>
    cases restC with
    | cons _ _ => simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; exact fun _ => Or.inl
    | nil =>
      cases sortss with
      | nil => simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; exact fun _ => Or.inl
      | cons _ restS =>
        cases restS with
        | cons _ _ => simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; exact fun _ => Or.inl
        | nil =>
          dsimp only at h
          split at h
          · obtain ⟨_, _, _, _, _, rfl⟩ := checkStructProjTable_inv h
            intro ci hci
            cases hci with
            | head => exact Or.inr rfl
            | tail _ htl => exact Or.inl htl
          · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; exact fun _ => Or.inl

private theorem sumSplit_mem_full :
    ∀ {rest : List (ConstantInfo .anon)}
      {cs : List (ConstantVal .anon × Nat × Nat)}
      {cvR : ConstantVal .anon} {mI rP : Nat} {rules : List (RecRule .anon)},
      sumSplit rest = some (cs, cvR, mI, rP, rules) →
      (∀ c ∈ cs, ConstantInfo.ctorInfo c.1 c.2.1 c.2.2 ∈ rest) ∧
      ConstantInfo.recInfo cvR mI rP rules ∈ rest
  | [], _, _, _, _, _, h => nomatch h
  | .recInfo _ _ _ _ :: [], _, _, _, _, _, h => by
    unfold sumSplit at h; cases h
    exact ⟨(fun _ hc => nomatch hc), List.mem_cons_self⟩
  | .recInfo _ _ _ _ :: _ :: _, _, _, _, _, _, h => nomatch h
  | .ctorInfo cvC nP nF :: rest, cs, cvR, mI, rP, rules, h => by
    unfold sumSplit at h
    cases hsub : sumSplit rest with
    | none => rw [hsub] at h; exact nomatch h
    | some q =>
      rw [hsub] at h
      rcases q with ⟨qCs, qCv, qMi, qRp, qRs⟩
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
      obtain ⟨hcs, hrec⟩ := sumSplit_mem_full hsub
      refine ⟨fun c hc => ?_, List.mem_cons_of_mem _ hrec⟩
      cases hc with
      | head => exact List.mem_cons_self
      | tail _ htl => exact List.mem_cons_of_mem _ (hcs c htl)
  | .axiomInfo _ :: _, _, _, _, _, _, h => nomatch h
  | .defnInfo _ _ _ :: _, _, _, _, _, _, h => nomatch h
  | .thmInfo _ _ :: _, _, _, _, _, _, h => nomatch h
  | .indInfo _ _ :: _, _, _, _, _, _, h => nomatch h
  | .projInfo _ :: _, _, _, _, _, _, h => nomatch h

private theorem nativeParts?_mem_full {nP : Nat} {block : List (ConstantInfo .anon)}
    {p₀ : NativeParts .anon} (h : nativeParts? nP block = some p₀) :
    (∃ caps₀, ConstantInfo.indInfo p₀.cvT caps₀ ∈ block) ∧
    (∀ c ∈ p₀.ctors, ConstantInfo.ctorInfo c.1 p₀.nP c.2 ∈ block) ∧
    (p₀.recPinned = true →
      ∃ rs₀, ConstantInfo.recInfo p₀.cvR p₀.majorIdx p₀.rulePrefix rs₀ ∈ block) := by
  unfold nativeParts? at h
  cases hsh : nativeShape? nP block with
  | none => rw [hsh] at h; exact nomatch h
  | some sh =>
    rw [hsh] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    unfold nativeShape? at hsh
    cases block with
    | nil => exact nomatch hsh
    | cons hd rest =>
      cases hd with
      | indInfo cvT caps =>
        dsimp only at hsh
        cases hsp : sumSplit rest with
        | none => rw [hsp] at hsh; exact nomatch hsh
        | some q =>
          obtain ⟨cs, cvR, mI, rP, rules⟩ := q
          rw [hsp] at hsh; dsimp only at hsh
          cases hcnt : nativeCounts? nP cvT cs mI rP with
          | none => rw [hcnt] at hsh; exact nomatch hsh
          | some pN =>
            obtain ⟨nP', nIdx'⟩ := pN
            rw [hcnt] at hsh; dsimp only at hsh
            split at hsh
            · rename_i hAllOk
              have hAllCs : ∀ c ∈ cs, c.2.1 = nP' := by
                intro c hc
                have h2 := ((Bool.and_eq_true _ _).mp hAllOk).2
                have h3 := List.all_eq_true.mp h2 c hc
                have h4 := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h3).1).1
                exact beq_iff_eq.mp h4
              obtain ⟨hcs, hrec⟩ := sumSplit_mem_full hsp
              split at hsh <;> (
                cases hsh
                refine ⟨⟨caps, List.mem_cons_self⟩, ?_, ?_⟩
                · intro c hc
                  obtain ⟨c1, hc1, rfl⟩ := List.mem_map.mp hc
                  have hc1Mem := hcs c1 hc1
                  rw [hAllCs c1 hc1] at hc1Mem
                  exact List.mem_cons_of_mem _ hc1Mem
                · intro hPin
                  unfold nativeRecPinOk at hPin
                  simp only [hsp] at hPin
                  have hP1 := ((Bool.and_eq_true _ _).mp
                    ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hPin).1).1)
                  have hrP : rP = nP' + 1 + (cs.map fun c => (c.1, c.2.2)).length :=
                    beq_iff_eq.mp hP1.1
                  have hmI : mI = nP' + 1 + (cs.map fun c => (c.1, c.2.2)).length + nIdx' :=
                    beq_iff_eq.mp hP1.2
                  refine ⟨rules, ?_⟩
                  change ConstantInfo.recInfo cvR
                    (nP' + 1 + (cs.map fun c => (c.1, c.2.2)).length + nIdx')
                    (nP' + 1 + (cs.map fun c => (c.1, c.2.2)).length) rules ∈ _
                  rw [← hmI, ← hrP]
                  exact List.mem_cons_of_mem _ hrec)
            · exact nomatch hsh
      | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _ | projInfo _ =>
        exact nomatch hsh

private theorem indMembersRunJ_mem_full {bNames : List (Key .anon)} {caps : IndCaps .anon} :
    ∀ {env env₂ : Env .anon} {ms : List (ConstantInfo .anon)},
      IndMembersRunJ Model.rulesJ bNames caps env ms env₂ →
      ∀ ci ∈ env₂.consts, ci ∈ env.consts ∨ ∃ c₀ ∈ ms, StoredIndMemberFull c₀ ci
  | _, _, [], h, ci, hci => by cases h; exact Or.inl hci
  | _, _, m :: _, h, ci, hci => by
    obtain ⟨cvA, ⟨type', hcvRun, hcvA, _, _⟩, hstep⟩ := h
    cases m with
    | indInfo cvM capsM =>
      rcases indMembersRunJ_mem_full hstep ci hci with h1 | ⟨c₀, hm0, hFull⟩
      · cases h1 with
        | head =>
          exact Or.inr ⟨.indInfo cvM capsM, List.mem_cons_self,
            Or.inl ⟨cvM, capsM, cvA, caps, rfl, rfl, by rw [hcvA]; rfl, by rw [hcvA]; rfl,
              Or.inl (by rw [hcvA]; exact hcvRun.2.2.2.2.2.2.1)⟩⟩
        | tail _ htl => exact Or.inl htl
      · exact Or.inr ⟨c₀, List.mem_cons_of_mem _ hm0, hFull⟩
    | ctorInfo cvM nP nF =>
      rcases indMembersRunJ_mem_full hstep ci hci with h1 | ⟨c₀, hm0, hFull⟩
      · cases h1 with
        | head =>
          exact Or.inr ⟨.ctorInfo cvM nP nF, List.mem_cons_self,
            Or.inr (Or.inl ⟨cvM, nP, nF, cvA, rfl, rfl, by rw [hcvA]; rfl, by rw [hcvA]; rfl,
              Or.inl (by rw [hcvA]; exact hcvRun.2.2.2.2.2.2.1)⟩)⟩
        | tail _ htl => exact Or.inl htl
      · exact Or.inr ⟨c₀, List.mem_cons_of_mem _ hm0, hFull⟩
    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | recInfo _ _ _ _ | projInfo _ =>
      exact False.elim hstep

private theorem provisionRecsRunJ_mem_full {bNames : List (Key .anon)} :
    ∀ {envAcc envSelf : Env .anon} {recs : List (ConstantInfo .anon)}
      {checked : List (ConstantVal .anon × Nat × Nat × List (RecRule .anon))},
      ProvisionRecsRunJ Model.rulesJ bNames envAcc recs envSelf checked →
      ∀ p ∈ checked, ∃ cvM rs₀,
        ConstantInfo.recInfo cvM p.2.1 p.2.2.1 rs₀ ∈ recs ∧
        p.1.name = cvM.name ∧ p.1.levelParams = cvM.levelParams ∧
        Rules.Annot 0 cvM.type p.1.type
  | _, _, [], _, h, _, hp => by rw [h.2] at hp; exact nomatch hp
  | _, _, r :: _, _, h, p, hp => by
    obtain ⟨cvA, mI, rP, rules, rest', hrEq, ⟨type', hcvRun, hcvA, _, _⟩, hrest, hchk⟩ := h
    rw [hchk] at hp
    cases hp with
    | head =>
      refine ⟨r.toConstantVal, rules, hrEq ▸ List.mem_cons_self, by rw [hcvA], by rw [hcvA], ?_⟩
      rw [hcvA]; exact hcvRun.2.2.2.2.2.2.1
    | tail _ htl =>
      obtain ⟨cvM, rs₀, hm0, hn, hlp, hann⟩ := provisionRecsRunJ_mem_full hrest p htl
      exact ⟨cvM, rs₀, List.mem_cons_of_mem r hm0, hn, hlp, hann⟩

private theorem indRecsFoldRunJ_mem' {bNames : List (Key .anon)}
    {envBase envSelf : Env .anon} :
    ∀ {acc out : Env .anon}
      {checked : List (ConstantVal .anon × Nat × Nat × List (RecRule .anon))},
      IndRecsFoldRunJ Model.rulesJ bNames envBase envSelf acc checked out →
      ∀ ci ∈ out.consts,
        ci ∈ acc.consts ∨
        (∃ p ∈ checked, ∃ rules', ci = .recInfo p.1 p.2.1 p.2.2.1 rules')
  | _, _, [], h, ci, hci => by cases h; exact Or.inl hci
  | _, _, p :: _, h, ci, hci => by
    obtain ⟨rules', _, hrest⟩ := h
    rcases indRecsFoldRunJ_mem' hrest ci hci with h1 | ⟨p', hp', rs', heq⟩
    · cases h1 with
      | head => exact Or.inr ⟨p, List.mem_cons_self, rules', rfl⟩
      | tail _ htl => exact Or.inl htl
    · exact Or.inr ⟨p', List.mem_cons_of_mem p hp', rs', heq⟩

private theorem stdAxiomOk_name_cases' {env : Env .anon} {cvA : ConstantVal .anon}
    (h : stdAxiomOk env cvA = true) :
    cvA.name = propextName ∨ cvA.name = choiceName := by
  unfold stdAxiomOk at h
  by_cases h1 : cvA.name = propextName
  · exact Or.inl h1
  · rw [ite_eq_right h1] at h
    by_cases h2 : cvA.name = choiceName
    · exact Or.inr h2
    · rw [ite_eq_right h2] at h; exact nomatch h

private theorem declRunJ_keptIn_full {env env₂ : Env .anon} {d : Declaration .anon}
    (hrun : DeclRunJ Model.rulesJ
      (fun b nP e₂ =>
        (∃ p₀, nativeParts? nP b = some p₀ ∧ DeclNativeRunJ Model.rulesJ env p₀ e₂) ∨
        DeclIndRunJ Model.rulesJ env b e₂)
      env d env₂) :
    ∀ ci ∈ env₂.consts, ci ∈ env.consts ∨ StoredFromDeclFull d ci := by
  cases d with
  | defnDecl _ _ _ =>
    obtain ⟨type', val', hcv, hvf, rfl, _, _⟩ := hrun
    intro ci hci
    cases hci with
    | head => exact Or.inr ⟨type', val', rfl, hcv.2.2.2.2.2.2.1, hvf.2.2.1⟩
    | tail _ htl => exact Or.inl htl
  | thmDecl _ _ =>
    obtain ⟨type', val', hcv, _, hvf, rfl⟩ := hrun
    intro ci hci
    cases hci with
    | head => exact Or.inr ⟨type', val', rfl, hcv.2.2.2.2.2.2.1, hvf.2.2.1⟩
    | tail _ htl => exact Or.inl htl
  | opaqueDecl _ _ =>
    obtain ⟨type', _, hcv, _, rfl⟩ := hrun
    intro ci hci
    cases hci with
    | head => exact Or.inr ⟨type', rfl, hcv.2.2.2.2.2.2.1⟩
    | tail _ htl => exact Or.inl htl
  | axiomDecl _ =>
    rcases hrun with ⟨_, rfl⟩ | ⟨type', hcv, hstd⟩
    · exact fun _ => Or.inl
    · rcases hstd with ⟨hok, rfl⟩ | ⟨_, _, _, _, rfl⟩
      · intro ci hci
        cases hci with
        | head => exact Or.inr ⟨type', rfl, hcv.2.2.2.2.2.2.1, by simpa using stdAxiomOk_name_cases' hok⟩
        | tail _ htl => exact Or.inl htl
      · exact fun _ => Or.inl
  | basisDecl _ => exact basisInstallRun_mem' hrun.2
  | quotDecl k _ =>
    cases k with
    | type => exact basisInstallRun_mem' hrun.2
    | ctor | lift | ind | sound => cases hrun; exact fun _ => Or.inl
  | indDecl block nP =>
    dsimp only [DeclRunJ] at hrun
    cases hpin : basisPinHit block with
    | some kind =>
      rw [hpin] at hrun
      intro ci hci
      rcases basisInstallRun_mem' hrun.2 ci hci with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl ⟨kind, h2⟩)
    | none =>
      rw [hpin] at hrun
      rcases hrun with ⟨p₀, hnat, hN⟩ | hM
      · obtain ⟨hmemT, hmemCs, hmemR⟩ := nativeParts?_mem_full hnat
        obtain ⟨_, _, env₁, cvTa, _, p, ctorsA, _, _, cvRa, _, _, _, _,
          hSumInd, hpEq, hSumCtors, _, _, _, _, _, _, hNatRec, hTab, _⟩ := hN
        obtain ⟨cvTa₀, _, _, cvS, hcvT0, hcvTa, _, hForm, hp1Eq, rfl⟩ := hSumInd
        subst hp1Eq; subst hpEq
        intro ci hci
        rcases checkNativeTable_mem' hTab ci hci with h1 | hAux
        · cases h1 with
          | head =>
            obtain ⟨cvRg, _, hRecRun, hRecStored⟩ := hNatRec
            obtain ⟨_, hRecPin, cvRi, recTy, hcvRi, _, _, _, _, _, hDefeq, _, hcvRgEq⟩ := hRecRun
            obtain ⟨rs₀, hMemR⟩ := hmemR hRecPin
            obtain ⟨tyRi, hRiRun, hRiEq⟩ := hcvRi
            have hAnnRi : Rules.Annot 0 p₀.cvR.type cvRi.type := by
              rw [hRiEq]; exact hRiRun.2.2.2.2.2.2.1
            refine Or.inr (Or.inr (Or.inr ⟨_, hMemR, ?_⟩))
            rcases hRecStored with ⟨rfl, _⟩ | ⟨cvRi', ⟨tyRi', hRi'Run, hRi'Eq⟩, hRaEq, _⟩
            · rw [hcvRgEq]
              exact Or.inr (Or.inr ⟨p₀.cvR, p₀.majorIdx, p₀.rulePrefix, rs₀, _, _,
                rfl, rfl, rfl, rfl, Or.inr ⟨cvRi.type, _, hAnnRi, hDefeq⟩⟩)
            · rw [hRaEq]
              exact Or.inr (Or.inr ⟨p₀.cvR, p₀.majorIdx, p₀.rulePrefix, rs₀, _, _,
                rfl, rfl, rfl, rfl, Or.inl (by rw [hRi'Eq]; exact hRi'Run.2.2.2.2.2.2.1)⟩)
          | tail _ hctors =>
            rcases consSumCtors_mem' hctors with h2 | ⟨cA, hcA, rfl⟩
            · cases h2 with
              | head =>
                obtain ⟨caps₀, hMemT⟩ := hmemT
                obtain ⟨ty0, hT0Run, hT0Eq⟩ := hcvT0
                have hAnn0 : Rules.Annot 0 p₀.cvT.type cvTa₀.type := by
                  rw [hT0Eq]; exact hT0Run.2.2.2.2.2.2.1
                refine Or.inr (Or.inr (Or.inr ⟨_, hMemT, ?_⟩))
                rcases hForm with rfl | ⟨rfl, _, _⟩
                · rcases hcvTa with rfl | ⟨ty', tyA, hTaRun, hTaEq⟩
                  · exact Or.inl ⟨p₀.cvT, caps₀, cvS, _, rfl, rfl,
                      by rw [hT0Eq], by rw [hT0Eq], Or.inl hAnn0⟩
                  · exact Or.inl ⟨p₀.cvT, caps₀, cvS, _, rfl, rfl,
                      by rw [hTaEq], by rw [hTaEq],
                      Or.inr ⟨cvTa₀.type, ty', hAnn0, by rw [hTaEq]; exact hTaRun.2.2.2.2.2.2.1⟩⟩
                · exact Or.inl ⟨p₀.cvT, caps₀, cvS, _, rfl, rfl,
                    by rw [hT0Eq], by rw [hT0Eq], Or.inl hAnn0⟩
              | tail _ htl => exact Or.inl htl
            · obtain ⟨j, hjLt, hjEq⟩ := List.getElem_of_mem hcA
              have hjSome : ctorsA[j]? = some cA := by rw [List.getElem?_eq_getElem hjLt, hjEq]
              have hLen : ctorsA.length = p₀.ctors.length := hSumCtors.1
              have hjLtCs : j < p₀.ctors.length := by rw [← hLen]; exact hjLt
              have hcsSome : p₀.ctors[j]? = some p₀.ctors[j] := List.getElem?_eq_getElem hjLtCs
              obtain ⟨hFldsEq, _, _, hCtorRun⟩ := hSumCtors.2.2 j p₀.ctors[j] cA hcsSome hjSome
              obtain ⟨cvCa₀, ⟨tyC0, hC0Run, hC0Eq⟩, hcvCa⟩ := hCtorRun.1
              have hMemC := hmemCs p₀.ctors[j] (List.getElem_mem hjLtCs)
              have hAnnC0 : Rules.Annot 0 p₀.ctors[j].1.type cvCa₀.type := by
                rw [hC0Eq]; exact hC0Run.2.2.2.2.2.2.1
              have hCtorFull : StoredIndMemberFull
                  (.ctorInfo p₀.ctors[j].1 p₀.nP p₀.ctors[j].2)
                  (.ctorInfo cA.1 p₀.nP cA.2) := by
                rw [hFldsEq]
                rcases hcvCa with hEq | ⟨ty', tyCa, hCaRun, hCaEq⟩
                · rw [hEq]
                  exact Or.inr (Or.inl ⟨p₀.ctors[j].1, p₀.nP, p₀.ctors[j].2, cvCa₀,
                    rfl, rfl, by rw [hC0Eq], by rw [hC0Eq], Or.inl hAnnC0⟩)
                · exact Or.inr (Or.inl ⟨p₀.ctors[j].1, p₀.nP, p₀.ctors[j].2, cA.1,
                    rfl, rfl, by rw [hCaEq], by rw [hCaEq],
                    Or.inr ⟨cvCa₀.type, ty', hAnnC0, by rw [hCaEq]; exact hCaRun.2.2.2.2.2.2.1⟩⟩)
              exact Or.inr (Or.inr (Or.inr ⟨_, hMemC, hCtorFull⟩))
        · exact Or.inr (Or.inr (Or.inl hAux))
      · unfold DeclIndRunJ at hM; dsimp only at hM
        obtain ⟨_, envMid, hMems, hRecs⟩ := hM
        intro ci hci
        have hMid : ci ∈ envMid.consts ∨ StoredFromDeclFull (.indDecl block nP) ci := by
          rcases hRecs with ⟨_, rfl⟩ | ⟨_, _, _, checked, hProv, hFold⟩
          · exact Or.inl hci
          · rcases indRecsFoldRunJ_mem' hFold ci hci with h1 | ⟨p, hp, rs', rfl⟩
            · exact Or.inl h1
            · obtain ⟨cvM, rs₀, hm0, hn, hlp, hann⟩ := provisionRecsRunJ_mem_full hProv p hp
              exact Or.inr (Or.inr (Or.inr ⟨_, (List.mem_filter.mp hm0).1,
                Or.inr (Or.inr ⟨cvM, p.2.1, p.2.2.1, rs₀, p.1, rs',
                  rfl, rfl, hn, hlp, Or.inl hann⟩)⟩))
        rcases hMid with h1 | h2
        · rcases indMembersRunJ_mem_full hMems ci h1 with hOld | ⟨c₀, hm0, hFull⟩
          · exact Or.inl hOld
          · exact Or.inr (Or.inr (Or.inr ⟨c₀, (List.mem_filter.mp hm0).1, hFull⟩))
        · exact Or.inr h2

private theorem checkDeclsTrieFinalLoop_keptIn_full {V : Type w} [SetTheory V]
    {fuel : Nat} {pre : Bool} {ev : Evidences .anon} :
    ∀ {ds : List (Declaration .anon)} {ctx ctx' : FinalEnv .anon} {limit limit' : Nat}
      {env env' : Env .anon},
      FinalTrieInv ctx.trie →
      EnvAgree ctx.trie limit env →
      NoLateAux ctx.trie limit' →
      FinalCapsMatch ctx env →
      RecCtorsResolved env →
      PrimEnableValid ctx.prim env →
      EnvModelT V .verified env →
      checkDeclsTrieFinalLoop fuel pre ev (ctx, limit, env) ds = .ok (ctx', limit', env') →
      ∀ ci ∈ env'.consts, ci ∈ env.consts ∨ ∃ d ∈ ds, StoredFromDeclFull d ci
  | [], _, _, _, _, env, env', _, _, _, _, _, _, _, h, _, hci => by
    have heEq : env = env' := congrArg (fun p => p.2.2) (SilentM.ok.inj h)
    subst heEq; exact Or.inl hci
  | d :: ds, ctx, ctx', limit, limit', env, env', hinv, hag, hnlaEnd, hcaps, hrc, hprim, h0, h, ci, hci => by
    simp only [checkDeclsTrieFinalLoop] at h
    cases hd : checkDeclTrieFinal fuel pre ev (ctx, limit, env) d with
    | error _ => simp only [hd] at h; exact nomatch h
    | ok st1 =>
      obtain ⟨ctx1, limit1, env1⟩ := st1
      simp only [hd] at h
      obtain ⟨ht1, _, hnla1⟩ := checkDeclTrieFinal_noLateAux hinv hd
      have hinv1 : FinalTrieInv ctx1.trie := ht1 ▸ hinv
      obtain ⟨_, _, hnlaRest⟩ := checkDeclsTrieFinalLoop_noLateAux hinv1 h
      have hnlaEnd1 : NoLateAux ctx1.trie limit' := ht1.symm ▸ hnlaEnd
      have hnlaLim1 : NoLateAux ctx.trie limit1 := ht1 ▸ hnlaRest hnlaEnd1
      have hnlaLim0 : NoLateAux ctx.trie limit := hnla1 hnlaLim1
      have ⟨⟨mp, _⟩, _⟩ := h0
      obtain ⟨_, _, _, _, _, _, _, hstep⟩ :=
        checkDeclTrieFinal_step rulesPack_rulesJ hinv hag hnlaLim0 hcaps mp.base2.wf hrc
          mp.toEnvFacts.nat_op_guard hprim hd
      obtain ⟨_, _, _, hag1, hcaps1, hrc1, hprim1, hm1⟩ :=
        checkDeclTrieFinal_envModelT hinv hag hnlaLim0 hcaps hrc hprim h0 hd
      have hag1' : EnvAgree ctx1.trie limit1 env1 := ht1.symm ▸ hag1
      rcases checkDeclsTrieFinalLoop_keptIn_full hinv1 hag1' hnlaEnd1 hcaps1 hrc1 hprim1 hm1 h ci hci with
        hIn1 | ⟨d', hd', hSt'⟩
      · rcases hstep with rfl | hrun
        · exact Or.inl hIn1
        · rcases declRunJ_keptIn_full hrun ci hIn1 with hIn0 | hSt
          · exact Or.inl hIn0
          · exact Or.inr ⟨d, List.mem_cons_self, hSt⟩
      · exact Or.inr ⟨d', List.mem_cons_of_mem d hd', hSt'⟩

private theorem checkDeclsTrieFinalFromWithFinal_keptIn_full (V : Type w) [SetTheory V]
    {fuel : Nat} {pre : Bool} {ev : Evidences .anon}
    {env₀ env : Env .anon} {plannedNew : List (ConstantInfo .anon)}
    {ds : List (Declaration .anon)} {ctx : FinalEnv .anon}
    (hrc0 : RecCtorsResolved env₀)
    (h0 : EnvModelT V .verified env₀)
    (h : checkDeclsTrieFinalFromWithFinal fuel pre ev env₀ plannedNew ds = .ok (ctx, env)) :
    ∀ ci ∈ env.consts, ci ∈ env₀.consts ∨ ∃ d ∈ ds, StoredFromDeclFull d ci := by
  unfold checkDeclsTrieFinalFromWithFinal at h; dsimp only at h
  by_cases hrcOk :
      addedRecCtorsOkIdx (mkFinalTrieFrom env₀ plannedNew) env₀.consts.length env₀.consts = true
  case neg => simp [hrcOk] at h
  simp only [hrcOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  cases hl : checkDeclsTrieFinalLoop fuel pre ev
      (mkFinalEnvWith (!listHasNatOpRoleFO env₀.consts)
        (mkFinalTrieFrom env₀ plannedNew) env₀.consts.length,
        env₀.consts.length, env₀) ds with
  | error _ => simp only [hl] at h; exact nomatch h
  | ok st =>
    obtain ⟨ctx1, limit1, env1⟩ := st
    simp only [hl] at h
    split at h
    · rename_i hlim
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj h)
      have hlimEq : limit1 = env₀.consts.length + plannedNew.length :=
        Nat.eq_of_beq_eq_true hlim
      have hinv := mkFinalTrieFrom_inv env₀ plannedNew
      have hag0 := mkFinalTrieFrom_agree env₀ plannedNew
      have hcaps0 := FinalCapsMatch.mkFinalEnvWith (natOps := !listHasNatOpRoleFO env₀.consts) hag0
      have hnlaEnd : NoLateAux (mkFinalTrieFrom env₀ plannedNew) limit1 :=
        NoLateAux.of_bound (fun _ _ _ hf => hlimEq ▸ mkFinalTrieFrom_bound env₀ plannedNew hf)
      exact checkDeclsTrieFinalLoop_keptIn_full (V := V) hinv hag0 hnlaEnd hcaps0
        hrc0 (PrimEnableValid.none env₀) h0 hl
    · exact nomatch h

/-- **Full kernel backward provenance:** every constant `ci ∈ env.consts` installed by an accepted
`runCertifiedKernelTrie pre ev ds = some (ctx, env)` satisfies `StoredFromDeclFull d ci` for some
declaration `d ∈ ds` (upgrading `.indDecl` from name-only to full `StoredIndMemberFull`). -/
theorem runCertifiedKernelTrie_keptIn_full (V : Type w) [SetTheory V]
    {pre : Bool} {ev : Evidences .anon} {ds : List (Declaration .anon)}
    {ctx : FinalEnv .anon} {env : Env .anon}
    (h : runCertifiedKernelTrie pre ev ds = some (ctx, env)) :
    ∀ ci ∈ env.consts, ∃ d ∈ ds, StoredFromDeclFull d ci := by
  unfold runCertifiedKernelTrie at h
  cases hp : planDeclsFinalFrom pre KeyTrie.empty Env.empty ds with
  | none => rw [hp] at h; exact nomatch h
  | some planned =>
    rw [hp] at h; dsimp only at h
    cases hc : checkDeclsTrieFinalWithFinal claimKernelFuel pre ev planned ds with
    | error _ => rw [hc] at h; exact nomatch h
    | ok _ =>
      rw [hc] at h; cases h
      intro ci hci
      rcases checkDeclsTrieFinalFromWithFinal_keptIn_full V RecCtorsResolved.empty
          EnvModelT.empty hc ci hci with hEmpty | hFound
      · exact nomatch hEmpty
      · exact hFound

/-- **Full typed builder provenance of every `Declaration .anon` emitted by `buildDeclsFromLoaded`:**
upgrades BOTH the mutual-inductive disjunct (`IndBlockMemberOrigin` → `IndBlockMemberTyped`) and
the mutual-definition disjunct (name-and-kind-only → `MutsDefnMemberTyped`). -/
def DeclFromLoadedFull (rt : WRoleTable) (st : LoadedEnv) (d : Declaration .anon) : Prop :=
  d = .basisDecl .punitK ∨
  (∃ (srcAddr : DigestWords) (lc : LoadedConst) (d₀ : Declaration .anon) (pre1 : Bool),
    constTrieLookup st.consts srcAddr = some lc ∧
    (match lc.c.info with | .defn _ | .axio _ | .quot _ => True | _ => False) ∧
    wSingletonToDeclPreWith rt st.modelKeys srcAddr lc.c (hintOfTag lc.hintTag) st.blobs = some (d₀, pre1) ∧
    (d = d₀ ∨
      ∃ wd pTgt cv valE valR hint,
        lc.c.info = .defn wd ∧ wProjDefnTarget? lc.c wd = some pTgt ∧
        d₀ = .defnDecl cv valE hint ∧ d = .defnDecl cv valR hint)) ∨
  (∃ (block : List (ConstantInfo .anon)) (nP : Nat),
    d = .indDecl block nP ∧ ∀ c₀ ∈ block, IndBlockMemberTyped rt st c₀) ∨
  (∃ (blockAddr : DigestWords) (idx : Nat),
    MutsDefnMemberTyped rt st blockAddr idx d)

theorem declFromLoadedFull_to_fromLoaded {rt : WRoleTable} {st : LoadedEnv}
    {d : Declaration .anon} (h : DeclFromLoadedFull rt st d) : DeclFromLoaded rt st d := by
  rcases h with rfl | hSing | ⟨block, nP, rfl, hBlk⟩ |
      ⟨blk, idx, blkLC, ms, wd, hlk, hinfo, hAt, cv, _, hname, _, _, _, hshape⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl hSing)
  · exact Or.inr (Or.inr (Or.inl ⟨block, nP, rfl, fun c₀ hm => indBlockMemberTyped_to_origin (hBlk c₀ hm)⟩))
  · refine Or.inr (Or.inr (Or.inr ⟨idx, blk, cv,
      ⟨blkLC, ms, Or.inl hlk, hinfo, Or.inr (Or.inr (Or.inr ⟨rfl, ⟨wd, hAt⟩, rfl⟩))⟩, hname, ?_⟩))
    rcases hshape with ⟨_, _, hint, rfl | ⟨valR, _, _, rfl⟩⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩
    · exact Or.inl ⟨_, hint, rfl⟩
    · exact Or.inl ⟨valR, hint, rfl⟩
    · exact Or.inr (Or.inl ⟨_, rfl⟩)
    · exact Or.inr (Or.inr ⟨_, rfl⟩)

theorem declFromLoadedFull_to_typedOrigin {rt : WRoleTable} {st : LoadedEnv}
    {d : Declaration .anon} (h : DeclFromLoadedFull rt st d) : DeclTypedOrigin rt st d := by
  rcases h with rfl | ⟨srcAddr, lc, d₀, pre1, hlk, hKind, hsing, hdEq⟩ |
      ⟨block, nP, rfl, _⟩ | hMut
  · exact Or.inr (Or.inr trivial)
  · refine Or.inr (Or.inl ⟨srcAddr, lc, d₀, pre1, hlk, ?_, hsing, ?_⟩)
    · cases hci : lc.c.info <;> rw [hci] at hKind <;> try exact False.elim hKind
      · exact Or.inl ⟨_, rfl⟩
      · exact Or.inr (Or.inl ⟨_, rfl⟩)
      · exact Or.inr (Or.inr ⟨_, rfl⟩)
    · exact hdEq.imp id (fun ⟨_, _, cv, valE, valR, hint, _, _, h1, h2⟩ => ⟨cv, valE, valR, hint, h1, h2⟩)
  · exact Or.inr (Or.inr trivial)
  · exact Or.inl hMut

/-- **Full combined builder + kernel provenance of a stored constant:** upgrades
`VerifySemantics.ConstOriginInLoaded` and `ConstOriginTyped` to full typed provenance across
singletons, mutual definition blocks, AND mutual inductive blocks. -/
def ConstOriginFull (rt : WRoleTable) (st : LoadedEnv) (ci : ConstantInfo .anon) : Prop :=
  ∃ d : Declaration .anon, DeclFromLoadedFull rt st d ∧ StoredFromDeclFull d ci

theorem constOriginFull_to_typed {rt : WRoleTable} {st : LoadedEnv} {ci : ConstantInfo .anon}
    (h : ConstOriginFull rt st ci) : ConstOriginTyped rt st ci := by
  obtain ⟨d, hFull, hSt⟩ := h
  exact ⟨d, declFromLoadedFull_to_fromLoaded hFull, declFromLoadedFull_to_typedOrigin hFull,
    storedFromDeclFull_to_stored hSt⟩

theorem constOriginFull_to_inLoaded {rt : WRoleTable} {st : LoadedEnv} {ci : ConstantInfo .anon}
    (h : ConstOriginFull rt st ci) : ConstOriginInLoaded rt st ci :=
  constOriginTyped_to_inLoaded (constOriginFull_to_typed h)

/-- **Full typed builder backward provenance:** every declaration emitted by `buildDeclsFromLoaded`
satisfies `DeclFromLoadedFull rt st`. -/
theorem buildDeclsFromLoaded_decl_full {rt : WRoleTable} {st : LoadedEnv}
    {ds : List (Declaration .anon)} {ev : Evidences .anon} {preOk : Bool}
    (h : buildDeclsFromLoaded rt blake3PureWords st = some (ds, ev, preOk)) :
    ∀ d ∈ ds, DeclFromLoadedFull rt st d := by
  unfold buildDeclsFromLoaded at h; dsimp only at h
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
  have hrevInv : ∀ d ∈ ([] : List (Declaration .anon)), DeclFromLoadedFull rt st d :=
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
    unfold buildDeclsFromLoaded.buildList at hbl; cases hbl
    intro d hm; exact hrevInv d (mem_listReverseDecl'.mp hm)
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
            have hOrigD : DeclFromLoadedFull rt st res.1 :=
              Or.inr (Or.inl ⟨addr, lc, res.1, res.2, hlk, by rw [hinfo]; trivial, hsing, Or.inl rfl⟩)
            have hCons : ∀ x ∈ res.1 :: revDs, DeclFromLoadedFull rt st x := by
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
                · rename_i valR hrew
                  obtain ⟨pTgt, hpTgt⟩ := tryProjRewriteDefn_target hrew
                  have hOrigR : DeclFromLoadedFull rt st (.defnDecl cv valR hint) :=
                    Or.inr (Or.inl ⟨addr, lc, res.1, res.2, hlk, by rw [hinfo]; trivial, hsing,
                      Or.inr ⟨wd, pTgt, cv, valE, valR, hint, hinfo, hpTgt, hd, rfl⟩⟩)
                  split at hbl
                  · apply ih _ _ _ _ _ hbl
                    intro x hx
                    cases hx with
                    | head => exact hOrigR
                    | tail _ ht1 =>
                      cases ht1 with
                      | head => exact Or.inl rfl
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
              exact Or.inr (Or.inl ⟨addr, lc, res.1, res.2, hlk, by rw [hinfo]; trivial, hsing, Or.inl rfl⟩)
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
              exact Or.inr (Or.inl ⟨addr, lc, res.1, res.2, hlk, by rw [hinfo]; trivial, hsing, Or.inl rfl⟩)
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
                  obtain ⟨blk, nP, rfl, hBlkT⟩ := convertMutsIndBlock_typed hlk hinfo h1
                  have hIndCons : ∀ x ∈ Declaration.indDecl blk nP :: revDs, DeclFromLoadedFull rt st x := by
                    intro x hx
                    cases hx with
                    | head => exact Or.inr (Or.inr (Or.inl ⟨blk, nP, rfl, hBlkT⟩))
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
                      obtain ⟨blk, nP, rfl, hBlkT⟩ := convertMutsIndBlock_typed hlk hinfo h2
                      have hIndCons : ∀ x ∈ Declaration.indDecl blk nP :: revDs, DeclFromLoadedFull rt st x := by
                        intro x hx
                        cases hx with
                        | head => exact Or.inr (Or.inr (Or.inl ⟨blk, nP, rfl, hBlkT⟩))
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
                      DeclFromLoadedFull rt st x := by
                    intro x k wd j hj hget hmem
                    have hjk : j = k := by omega
                    rw [hjk] at hmem
                    exact Or.inr (Or.inr (Or.inr ⟨addr, k, lc, ms, wd, hlk, hinfo, hget, hmem⟩))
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
                        | head => exact Or.inl rfl
                        | tail _ ht => exact hrevInv x ht
                    · apply ih _ _ _ _ _ hbl
                      intro x hx
                      rcases mem_listRevPrependDecl'.mp hx with h1 | h2
                      · obtain ⟨k, hk⟩ := exists_getElem?_of_mem' h1
                        obtain ⟨wd, j, hj, hget, hmem⟩ := hRwTyped k x hk
                        exact hMember x k wd j hj hget hmem
                      · exact hrevInv x h2

/-- `VerifySemantics.CheckSelfContainedSemantic` with full `ConstOriginFull` provenance across
singletons, mutual definition blocks, and mutual inductive blocks. -/
def CheckSelfContainedSemanticFull (V : Type w) [SetTheory V]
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
    (∀ ci ∈ env.consts, ConstOriginFull rt st ci)

/-- `VerifySemantics.CheckEnvSelfContainedSemantic` with full `ConstOriginFull` provenance across
singletons, mutual definition blocks, and mutual inductive blocks. -/
def CheckEnvSelfContainedSemanticFull (V : Type w) [SetTheory V]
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
    (∀ ci ∈ env.consts, ConstOriginFull rt st ci)

/-- **Self-contained `Check` semantic soundness with full mutual-block provenance** (singletons,
mutual definitions, and mutual inductives). -/
theorem verify_check_selfContained_semantic_full (V : Type w) [SetTheory V]
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 : Nat}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 = 1)
    (hKind : (parseClaimHeader p.claim).kind = .check)
    (hNoAsm : claimStoreFrontier p.index d0 d1 d2 d3 d4 d5 d6 d7 = none) :
    CheckSelfContainedSemanticFull V p ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ := by
  unfold IxCCAiur.IxVM.verify verifyClaimStore at h
  cases hrc : p.index.readClaim ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ with
  | none => rw [hrc] at h; exact nomatch h
  | some claimBytes =>
    rw [hrc] at h; dsimp only at h
    obtain ⟨hcb, hhash⟩ := readClaim_sound hrc
    have hclaimEq : p.index.claim = p.claim := rfl
    rw [hclaimEq] at hcb; subst hcb
    set hdr := parseClaimHeader p.claim with hhdr
    cases hok : hdr.ok with
    | false => rw [hok] at h; exact nomatch h
    | true =>
      rw [hok] at h; dsimp only at h
      rw [hKind] at h; dsimp only at h
      have hNoAsmC : checkStoreFrontier p.index hdr.validator hdr.rest = none := by
        unfold claimStoreFrontier at hNoAsm
        rw [hrc] at hNoAsm; dsimp only at hNoAsm
        rw [← hhdr, hok, hKind] at hNoAsm; exact hNoAsm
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
                                        obtain ⟨hInv, hNoRole, _⟩ :=
                                          collectStoreFuel_selfContained_authStrict claimWalkFuel hcol
                                            (default_loadedEnv_inv' p.index)
                                            (modelKeysNoRoleBound_empty rt)
                                            (default_loadedEnv_visitedStrict' p.index)
                                            (fun _ _ hm => by cases hm with | tail _ hm' => exact nomatch hm')
                                        have hTargetStored : SeedStoredInEnv rt p env pTarget.addr :=
                                          seedsStored_sound hInv.consts hfind hseeds pTarget.addr (List.Mem.head [])
                                        have hOrig : ∀ ci ∈ env.consts, ConstOriginFull rt st ci := by
                                          intro ci hci
                                          obtain ⟨d, hdMem, hStored⟩ :=
                                            runCertifiedKernelTrie_keptIn_full V hrun ci hci
                                          exact ⟨d, buildDeclsFromLoaded_decl_full hbd d hdMem, hStored⟩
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

/-- **Self-contained `CheckEnv` semantic soundness with full mutual-block provenance** (singletons,
mutual definitions, and mutual inductives). -/
theorem verify_checkEnv_selfContained_semantic_full (V : Type w) [SetTheory V]
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 : Nat}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 = 1)
    (hKind : (parseClaimHeader p.claim).kind = .checkEnv)
    (hNoAsm : claimStoreFrontier p.index d0 d1 d2 d3 d4 d5 d6 d7 = none) :
    CheckEnvSelfContainedSemanticFull V p ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ := by
  unfold IxCCAiur.IxVM.verify verifyClaimStore at h
  cases hrc : p.index.readClaim ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ with
  | none => rw [hrc] at h; exact nomatch h
  | some claimBytes =>
    rw [hrc] at h; dsimp only at h
    obtain ⟨hcb, hhash⟩ := readClaim_sound hrc
    have hclaimEq : p.index.claim = p.claim := rfl
    rw [hclaimEq] at hcb; subst hcb
    set hdr := parseClaimHeader p.claim with hhdr
    cases hok : hdr.ok with
    | false => rw [hok] at h; exact nomatch h
    | true =>
      rw [hok] at h; dsimp only at h
      rw [hKind] at h; dsimp only at h
      have hNoAsmC : checkEnvStoreFrontier p.index hdr.validator hdr.rest = none := by
        unfold claimStoreFrontier at hNoAsm
        rw [hrc] at hNoAsm; dsimp only at hNoAsm
        rw [← hhdr, hok, hKind] at hNoAsm; exact hNoAsm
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
                                            obtain ⟨hInv, hNoRole, _⟩ :=
                                              collectStoreFuel_selfContained_authStrict claimWalkFuel hcol
                                                (default_loadedEnv_inv' p.index)
                                                (modelKeysNoRoleBound_empty rt)
                                                (default_loadedEnv_visitedStrict' p.index)
                                                (fun a b hm => absurd hm (not_exit_mem_mkWorkItems' false ownedList a b))
                                            have hAuthTree : AuthATreeIn p pRoot.addr ownedList := by
                                              have ht := loadAssumptionTreeStore_sound hrootRes.symm hrootOk
                                              rw [hleaves] at ht; exact ht
                                            have hSeedsNe : ownedList ≠ [] := by
                                              change hdLeaf :: digestWordsListToList tlLeaf ≠ []; simp
                                            have hAllStored := seedsStored_sound hInv.consts hfind hseeds
                                            have hAllNonInert := anyAddrIsInertRole_eq_false' hinert
                                            have hOrig : ∀ ci ∈ env.consts, ConstOriginFull rt st ci := by
                                              intro ci hci
                                              obtain ⟨d, hdMem, hStored⟩ :=
                                                runCertifiedKernelTrie_keptIn_full V hrun ci hci
                                              exact ⟨d, buildDeclsFromLoaded_decl_full hbd d hdMem, hStored⟩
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

theorem checkSelfContainedSemanticFull_to_typed (V : Type w) [SetTheory V]
    {p : VerifyParams} {d : DigestWords} (h : CheckSelfContainedSemanticFull V p d) :
    CheckSelfContainedSemanticTyped V p d := by
  obtain ⟨h0, hdr, pCtx, pTarget, pAsm, rt, st, env, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, hOrig⟩ := h
  exact ⟨h0, hdr, pCtx, pTarget, pAsm, rt, st, env, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25,
    fun ci hci => constOriginFull_to_typed (hOrig ci hci)⟩

theorem checkEnvSelfContainedSemanticFull_to_typed (V : Type w) [SetTheory V]
    {p : VerifyParams} {d : DigestWords} (h : CheckEnvSelfContainedSemanticFull V p d) :
    CheckEnvSelfContainedSemanticTyped V p d := by
  obtain ⟨h0, hdr, pCtx, pRoot, pAsm, rt, st, seeds, env, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, hOrig⟩ := h
  exact ⟨h0, hdr, pCtx, pRoot, pAsm, rt, st, seeds, env, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26,
    fun ci hci => constOriginFull_to_typed (hOrig ci hci)⟩

/-- **Byte-tied provenance of the constant stored for an inductive former (`v = 6`) of a mutual
inductive block.** -/
def DeclMatchesMutsIndFormer (rt : WRoleTable) (mk : AddrModelTrie) (blobs : BlobTrie)
    (blk : DigestWords) (c : WConstant) (ms : List WMutConst) (idx : Nat) (ind : WInd)
    (ci : ConstantInfo .anon) : Prop :=
  ∃ c₀ : ConstantInfo .anon,
    MutsIndFormerDecl rt mk blobs blk c ms idx ind c₀ ∧
    StoredIndMemberFull c₀ ci

/-- **Byte-tied provenance of the constant stored for a constructor (`v = 4`) of a mutual
inductive block.** -/
def DeclMatchesMutsIndCtor (rt : WRoleTable) (mk : AddrModelTrie) (blobs : BlobTrie)
    (blk : DigestWords) (c : WConstant) (ms : List WMutConst) (idx : Nat) (ct : WCtor)
    (ci : ConstantInfo .anon) : Prop :=
  ∃ c₀ : ConstantInfo .anon,
    MutsIndCtorDecl rt mk blobs blk c ms idx ct c₀ ∧
    StoredIndMemberFull c₀ ci

/-- **Byte-tied provenance of the constant stored for a recursor (`v = 5`) of a mutual
inductive block.** -/
def DeclMatchesMutsIndRec (rt : WRoleTable) (mk : AddrModelTrie) (blobs : BlobTrie)
    (blk : DigestWords) (c : WConstant) (ms : List WMutConst) (idx : Nat) (r : WRec)
    (ci : ConstantInfo .anon) : Prop :=
  ∃ (indLvls : Nat) (ctorKeys : List (Key .anon)) (c₀ : ConstantInfo .anon),
    MutsIndRecDecl rt mk blobs blk c ms idx r indLvls ctorKeys c₀ ∧
    StoredIndMemberFull c₀ ci

theorem declMatchesMutsIndFormer_info {rt : WRoleTable} {mk : AddrModelTrie} {blobs : BlobTrie}
    {blk : DigestWords} {c : WConstant} {ms : List WMutConst} {idx : Nat} {ind : WInd}
    {ci : ConstantInfo .anon}
    (h : DeclMatchesMutsIndFormer rt mk blobs blk c ms idx ind ci) :
    ∃ (kty : Ix.Kernel.Expr .anon) (cvS : ConstantVal .anon) (caps : IndCaps .anon),
      wExprToKernelExprTreeFuel
        (mutsIndShareTree (mutsIndConvCtx rt mk blobs blk c ms) c)
        (mutsIndConvCtx rt mk blobs blk c ms) wExprDepthFuel ind.typ = some kty ∧
      ci = .indInfo cvS caps ∧
      cvS.name = keyOfAddr rt (blake3PureWords (serWProjConstant 6 idx none blk)) ∧
      cvS.levelParams = levelParamsRange ind.lvls ∧
      (Rules.Annot 0 kty cvS.type ∨
        ∃ (ty₀ ty' : Ix.Kernel.Expr .anon),
          Rules.Annot 0 kty ty₀ ∧ Rules.Annot 0 ty' cvS.type) := by
  obtain ⟨_, ⟨kty, hkty, rfl⟩, hSt⟩ := h
  rcases hSt with ⟨_, _, cvS, caps, hEq, rfl, hn, hlp, hann⟩ | ⟨_, _, _, _, hEq, _⟩ |
      ⟨_, _, _, _, _, _, hEq, _⟩
  · cases hEq; exact ⟨kty, cvS, caps, hkty, rfl, hn, hlp, hann⟩
  · cases hEq
  · cases hEq

theorem declMatchesMutsIndCtor_info {rt : WRoleTable} {mk : AddrModelTrie} {blobs : BlobTrie}
    {blk : DigestWords} {c : WConstant} {ms : List WMutConst} {idx : Nat} {ct : WCtor}
    {ci : ConstantInfo .anon}
    (h : DeclMatchesMutsIndCtor rt mk blobs blk c ms idx ct ci) :
    ∃ (kty : Ix.Kernel.Expr .anon) (cvCa : ConstantVal .anon),
      wExprToKernelExprTreeFuel
        (mutsIndShareTree (mutsIndConvCtx rt mk blobs blk c ms) c)
        (mutsIndConvCtx rt mk blobs blk c ms) wExprDepthFuel ct.typ = some kty ∧
      ci = .ctorInfo cvCa ct.params ct.fields ∧
      cvCa.name = keyOfAddr rt (blake3PureWords (serWProjConstant 4 idx (some ct.cidx) blk)) ∧
      cvCa.levelParams = levelParamsRange ct.lvls ∧
      (Rules.Annot 0 kty cvCa.type ∨
        ∃ (ty₀ ty' : Ix.Kernel.Expr .anon),
          Rules.Annot 0 kty ty₀ ∧ Rules.Annot 0 ty' cvCa.type) := by
  obtain ⟨_, ⟨kty, hkty, rfl⟩, hSt⟩ := h
  rcases hSt with ⟨_, _, _, _, hEq, _⟩ | ⟨_, _, _, cvCa, hEq, rfl, hn, hlp, hann⟩ |
      ⟨_, _, _, _, _, _, hEq, _⟩
  · cases hEq
  · cases hEq; exact ⟨kty, cvCa, hkty, rfl, hn, hlp, hann⟩
  · cases hEq

theorem declMatchesMutsIndRec_info {rt : WRoleTable} {mk : AddrModelTrie} {blobs : BlobTrie}
    {blk : DigestWords} {c : WConstant} {ms : List WMutConst} {idx : Nat} {r : WRec}
    {ci : ConstantInfo .anon}
    (h : DeclMatchesMutsIndRec rt mk blobs blk c ms idx r ci) :
    ∃ (indLvls : Nat) (kty : Ix.Kernel.Expr .anon) (cvRa : ConstantVal .anon)
      (rs' : List (RecRule .anon)),
      ci = .recInfo cvRa (r.params + r.motives + r.minors + r.indices)
        (r.params + r.motives + r.minors) rs' ∧
      (cvRa.name = keyOfAddr rt (blake3PureWords (serWProjConstant 5 idx none blk)) ∨
       cvRa.name = keyOfAddrWith rt mk (blake3PureWords (serWProjConstant 5 idx none blk))) ∧
      cvRa.levelParams = recLevelParams indLvls r.lvls ∧
      (Rules.Annot 0 kty cvRa.type ∨
        ∃ (tyRi : Ix.Kernel.Expr .anon) (envR : Env .anon),
          Rules.Annot 0 kty tyRi ∧ Model.rulesJ.defeq envR 0 tyRi cvRa.type) := by
  obtain ⟨indLvls, ctorKeys, c₀, hRec, hSt⟩ := h
  have hConv : ∀ {rKey : Key .anon} {rTree : IdxKeyTree},
      convertWRec rKey indLvls ctorKeys r c.sharing (buildIdxDigestTree c.refs)
        (buildRefKeysTreeWith rt mk c.refs) rTree c.univs blobs = some c₀ →
      ∃ kty kRules,
        c₀ = .recInfo ⟨rKey, recLevelParams indLvls r.lvls, kty⟩
          (r.params + r.motives + r.minors + r.indices)
          (r.params + r.motives + r.minors) kRules := by
    intro rKey rTree hc
    unfold convertWRec at hc; dsimp only at hc
    split at hc; · exact nomatch hc
    rename_i kty _
    split at hc; · exact nomatch hc
    rename_i kRules _
    cases hc; exact ⟨kty, kRules, rfl⟩
  have hShape : ∃ rKey kty kRules,
      (rKey = keyOfAddr rt (blake3PureWords (serWProjConstant 5 idx none blk)) ∨
       rKey = keyOfAddrWith rt mk (blake3PureWords (serWProjConstant 5 idx none blk))) ∧
      c₀ = .recInfo ⟨rKey, recLevelParams indLvls r.lvls, kty⟩
        (r.params + r.motives + r.minors + r.indices)
        (r.params + r.motives + r.minors) kRules := by
    rcases hRec with h1 | h2 | ⟨_, _, h3⟩
    · obtain ⟨kty, kRules, hc0⟩ := hConv h1; exact ⟨_, kty, kRules, Or.inl rfl, hc0⟩
    · obtain ⟨kty, kRules, hc0⟩ := hConv h2; exact ⟨_, kty, kRules, Or.inr rfl, hc0⟩
    · obtain ⟨kty, kRules, hc0⟩ := hConv h3; exact ⟨_, kty, kRules, Or.inr rfl, hc0⟩
  obtain ⟨rKey, kty, kRules, hrKey, rfl⟩ := hShape
  rcases hSt with ⟨_, _, _, _, hEq, _⟩ | ⟨_, _, _, _, hEq, _⟩ |
      ⟨_, _, _, _, cvRa, rs', hEq, rfl, hn, hlp, hann⟩
  · cases hEq
  · cases hEq
  · cases hEq
    exact ⟨indLvls, kty, cvRa, rs', rfl, hrKey.imp (hn.trans ·) (hn.trans ·), hlp, hann⟩

/-- Shared collision helper for mutual projection kept-in theorems (`v ∈ {4, 5, 6}`). -/
private theorem mutsProj_nonMatching_coll {p : VerifyParams} {rAddr addr : DigestWords}
    {rt : WRoleTable} {st : LoadedEnv} {ci : ConstantInfo .anon}
    {vTarget idxTarget : Nat} {optTarget : Option Nat} {blkTarget : DigestWords}
    (hPOk : PartitionGlue.ParamsByteListOk p)
    (hRT : AuthRoleTableIn p rAddr rt)
    (hInv : LoadedEnvInv p.index st)
    (hAddr : blake3PureWords (serWProjConstant vTarget idxTarget optTarget blkTarget) = addr)
    (hciName : ci.name = keyOfAddr rt addr)
    (hTargetNotSing : ∀ pc : ParsedWConst,
      parseWConstantWithRefs (serWProjConstant vTarget idxTarget optTarget blkTarget) = some pc →
      (match pc.c.info with | .defn _ | .axio _ | .quot _ | .recr _ => False | _ => True)) :
    (∀ (v idx' : Nat) (optCidx : Option Nat) (blk' : DigestWords),
      LoadedBlockProjOrigin st v idx' optCidx blk' →
      (keyOfAddr rt (blake3PureWords (serWProjConstant v idx' optCidx blk')) = keyOfAddr rt addr ∨
       keyOfAddrWith rt st.modelKeys (blake3PureWords (serWProjConstant v idx' optCidx blk')) =
         keyOfAddr rt addr) →
      serWProjConstant v idx' optCidx blk' ≠
        serWProjConstant vTarget idxTarget optTarget blkTarget →
      ConstBytesCollision p
        (byteArrayOfByteList (serWProjConstant vTarget idxTarget optTarget blkTarget))) ∧
    (∀ (recAddr : DigestWords) (recC : WConstant) (r : WRec),
      AuthConstStoreEq p.index recAddr recC →
      recC.info = .recr r →
      keyOfAddrWith rt st.modelKeys recAddr = keyOfAddr rt addr →
      ConstBytesCollision p
        (byteArrayOfByteList (serWProjConstant vTarget idxTarget optTarget blkTarget))) ∧
    (∀ (srcAddr : DigestWords) (lc : LoadedConst) (d d₀ : Declaration .anon) (pre1 : Bool),
      constTrieLookup st.consts srcAddr = some lc →
      (match lc.c.info with | .defn _ | .axio _ | .quot _ => True | _ => False) →
      wSingletonToDeclPreWith rt st.modelKeys srcAddr lc.c (hintOfTag lc.hintTag) st.blobs =
        some (d₀, pre1) →
      (d = d₀ ∨
        ∃ wd pTgt cv valE valR hint,
          lc.c.info = .defn wd ∧ wProjDefnTarget? lc.c wd = some pTgt ∧
          d₀ = .defnDecl cv valE hint ∧ d = .defnDecl cv valR hint) →
      StoredFromDeclFull d ci →
      reservedBasisNames.contains (keyOfAddr rt addr) = true ∨
      ConstBytesCollision p
        (byteArrayOfByteList (serWProjConstant vTarget idxTarget optTarget blkTarget))) := by
  have hOkAddr : DigestWordsOk addr :=
    hAddr ▸ digestWordsOk_blake3PureWords (serWProjConstant vTarget idxTarget optTarget blkTarget)
  have hSerOk : ByteListOk (serWProjConstant vTarget idxTarget optTarget blkTarget) :=
    byteListOk_serWProjConstant vTarget idxTarget optTarget blkTarget
  have hTargetEq : digestWordsOfAddress (_root_.Address.blake3Pure
      (byteArrayOfByteList (serWProjConstant vTarget idxTarget optTarget blkTarget))) = addr := by
    rw [← PartitionGlue.blake3PureWords_eq_digestWordsOfAddress, hAddr]
  refine ⟨?_, ?_, ?_⟩
  · intro v idx' optCidx blk' hProj hkey hNeRaw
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
  · intro recAddr recC r hAuth hRecInfo hkey
    have hkeyDirect := (modelKeys_keyOfAddrWith_eq_keyOfAddr hInv.modelKeysAux hkey).2
    obtain ⟨recRaw, recPC, hRead, hRecParse, hRecCEq⟩ := hAuth
    obtain ⟨hLkRec, hRecHash⟩ := readAuth_sound hRead
    have hRecRawOk : ByteListOk recRaw := hPOk.2.1 (recAddr, recRaw) (index_consts_mem hLkRec)
    have hAddrEq : recAddr = addr :=
      keyOfAddr_inj_of_authRoleTable hRT (hRecHash ▸ digestWordsOk_blake3PureWords recRaw)
        hOkAddr hkeyDirect
    have hNeRaw : recRaw ≠ serWProjConstant vTarget idxTarget optTarget blkTarget := by
      intro hRawEq
      rw [hRawEq] at hRecParse
      have hNS := hTargetNotSing recPC hRecParse
      rw [hRecCEq, hRecInfo] at hNS
      exact hNS
    obtain ⟨hNeArr, hHashArr⟩ := byteArray_collision_of_byteListOk
      hRecRawOk hSerOk hNeRaw (hRecHash.trans (hAddrEq.trans hAddr.symm))
    exact Or.inl ⟨recRaw, by rw [hTargetEq, ← hAddrEq]; exact index_consts_mem hLkRec,
      hNeArr, hHashArr⟩
  · intro srcAddr lc d d₀ pre1 hlk hKindM hsing hdEq hStored
    have hd0Name := wSingletonToDeclPreWith_decl_name hsing
    have hSelfOrBasis : ci.name = keyOfAddrWith rt st.modelKeys srcAddr ∨ PinnedBasis ci := by
      rcases hdEq with rfl | ⟨_, _, _, _, _, _, _, _, rfl, rfl⟩
      · cases d with
        | defnDecl _ _ _ => obtain ⟨_, _, rfl, _, _⟩ := hStored; exact Or.inl hd0Name
        | thmDecl _ _ => obtain ⟨_, _, rfl, _, _⟩ := hStored; exact Or.inl hd0Name
        | opaqueDecl _ _ => obtain ⟨_, rfl, _⟩ := hStored; exact Or.inl hd0Name
        | axiomDecl _ => obtain ⟨_, rfl, _, _⟩ := hStored; exact Or.inl hd0Name
        | quotDecl _ _ => exact Or.inr ⟨.quotK, hStored⟩
        | basisDecl _ | indDecl _ _ => exact False.elim hd0Name
      · obtain ⟨_, _, rfl, _, _⟩ := hStored; exact Or.inl hd0Name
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
      have hNeRaw : srcRaw ≠ serWProjConstant vTarget idxTarget optTarget blkTarget := by
        intro hRawEq
        rw [hRawEq] at hSrcParse
        have hNS := hTargetNotSing srcPC hSrcParse
        rw [hSrcCEq] at hNS
        cases hci : lc.c.info <;> rw [hci] at hKindM hNS <;> first | exact hNS | exact hKindM
      obtain ⟨hNeArr, hHashArr⟩ := byteArray_collision_of_byteListOk
        hSrcRawOk hSerOk hNeRaw (hSrcHash.trans (hSrcAddrEq.trans hAddr.symm))
      exact Or.inr (Or.inl ⟨srcRaw,
        by rw [hTargetEq, ← hSrcAddrEq]; exact index_consts_mem hLkSrc, hNeArr, hHashArr⟩)
    · exact Or.inl (hciName ▸ pinnedBasis_reserved hPin)

/-- **Full run-hashed kept-in theorem for a mutual inductive former (`v = 6`, ALL indices `< 2^32`):**
for any parsed `ByteListOk` `.muts ms` block with `ms[idx]? = some (.indc ind)`, a stored constant
at `keyOfAddr rt (blake3PureWords (serWProjConstant 6 idx none blk))` satisfies
`DeclMatchesMutsIndFormer` (up to reserved basis roles or run-hashed BLAKE3 collisions). -/
theorem mutsIndFormer_keptIn_of_origin_runHashed {p : VerifyParams}
    {rAddr blk addr : DigestWords}
    {rt : WRoleTable} {st : LoadedEnv} {env : Env .anon} {ci : ConstantInfo .anon}
    {blkRaw : ByteList} {blkPC : ParsedWConst} {ms : List WMutConst} {idx : Nat} {ind : WInd}
    (hPOk : PartitionGlue.ParamsByteListOk p)
    (hBlkRawOk : ByteListOk blkRaw)
    (hRT : AuthRoleTableIn p rAddr rt)
    (hInv : LoadedEnvInv p.index st)
    (hAddr : blake3PureWords (serWProjConstant 6 idx none blk) = addr)
    (hFind : env.find? (keyOfAddr rt addr) = some ci)
    (hOrig : ConstOriginFull rt st ci)
    (hBlkHash : blake3PureWords blkRaw = blk)
    (hBlkParse : parseWConstantWithRefs blkRaw = some blkPC)
    (hBlkInfo : blkPC.c.info = .muts ms)
    (hAt : ms[idx]? = some (.indc ind)) :
    DeclMatchesMutsIndFormer rt st.modelKeys st.blobs blk blkPC.c ms idx ind ci ∨
    reservedBasisNames.contains (keyOfAddr rt addr) = true ∨
    ConstBytesCollision p (byteArrayOfByteList (serWProjConstant 6 idx none blk)) ∨
    ConstBytesCollision p (byteArrayOfByteList blkRaw) := by
  have hIdxLt : idx < 4294967296 :=
    Nat.lt_trans (List.getElem?_eq_some_iff.mp hAt).1
      (parseWConstantWithRefs_muts_bounds hBlkRawOk hBlkParse hBlkInfo).1
  have hciName : ci.name = keyOfAddr rt addr := find?_name_eq' hFind
  have hOkBlk : DigestWordsOk blk := hBlkHash ▸ digestWordsOk_blake3PureWords blkRaw
  have hNotAux : ci.name.isAux = false := hciName ▸ keyOfAddr_isAux_false rt addr
  have hBlkTargetEq : digestWordsOfAddress (_root_.Address.blake3Pure
      (byteArrayOfByteList blkRaw)) = blk := by
    rw [← PartitionGlue.blake3PureWords_eq_digestWordsOfAddress, hBlkHash]
  obtain ⟨hProjColl, hRecColl, hSingle⟩ := mutsProj_nonMatching_coll hPOk hRT hInv hAddr hciName
    (fun pc hp => by obtain ⟨_, _, hi⟩ := serWProjConstant6_parse_iPrj hp; rw [hi]; trivial)
  obtain ⟨d, hdFull, hStored⟩ := hOrig
  rcases hdFull with rfl | ⟨srcAddr, lc, d₀, pre1, hlk, hKindM, hsing, hdEq⟩ |
      ⟨block, nP, rfl, hBlk⟩ | ⟨blk', idx', blkLC, ms', wd', hlk, hinfo, hAt', hDecl⟩
  · exact Or.inr (Or.inl (hciName ▸ pinnedBasis_reserved ⟨.punitK, hStored⟩))
  · exact (hSingle srcAddr lc d d₀ pre1 hlk hKindM hsing hdEq hStored).elim
      (fun hr => Or.inr (Or.inl hr)) (fun hc => Or.inr (Or.inr (Or.inl hc)))
  · rcases hStored with hPin | hAux | ⟨c₀, hc₀Mem, hStFull⟩
    · exact Or.inr (Or.inl (hciName ▸ pinnedBasis_reserved hPin))
    · rw [hAux] at hNotAux; exact nomatch hNotAux
    · have hc₀Name : ci.name = c₀.name := storedIndMemberFull_name hStFull
      rcases hBlk c₀ hc₀Mem with hAux | hRes |
          ⟨blk', idx', blkLC, ms', ind', hlk, hinfo, hAt', kty, hkty, hc0Eq⟩ |
          ⟨blk', idx', blkLC, ms', ind', ct', hlk, hinfo, hAt', hCtAt, kty, _, hc0Eq⟩ |
          ⟨blk', idx', blkLC, ms', r', indLvls, cKeys, hSrc, hinfo, hAt', hRec⟩ |
          ⟨recAddr, recLC, r', indLvls, cKeys, hSrc, hinfo, hRec⟩
      · rw [← hc₀Name, hNotAux] at hAux; exact nomatch hAux
      · rw [← hc₀Name, hciName] at hRes; exact Or.inr (Or.inl hRes)
      · have hkey : keyOfAddr rt (blake3PureWords (serWProjConstant 6 idx' none blk')) =
            keyOfAddr rt addr := by
          have : c₀.name = keyOfAddr rt (blake3PureWords (serWProjConstant 6 idx' none blk')) := by
            rw [hc0Eq]; rfl
          rw [← this, ← hc₀Name, hciName]
        have hProj : LoadedBlockProjOrigin st 6 idx' none blk' :=
          ⟨blkLC, ms', Or.inl hlk, hinfo, Or.inr (Or.inr (Or.inl ⟨rfl, ⟨ind', hAt'⟩, rfl⟩))⟩
        by_cases hSerEq : serWProjConstant 6 idx' none blk' = serWProjConstant 6 idx none blk
        · obtain ⟨blkRaw', blkPC', hRead, hParse', hCEq⟩ := hInv.consts blk' blkLC hlk
          obtain ⟨hLk', hHash'⟩ := readAuth_sound hRead
          have hMem' : (blk', blkRaw') ∈ p.consts := index_consts_mem hLk'
          have hBlkRaw'Ok : ByteListOk blkRaw' := hPOk.2.1 (blk', blkRaw') hMem'
          have hOkBlk' : DigestWordsOk blk' := hHash' ▸ digestWordsOk_blake3PureWords blkRaw'
          have hIdx'Lt : idx' < 4294967296 :=
            Nat.lt_trans (List.getElem?_eq_some_iff.mp hAt').1
              (parseWConstantWithRefs_muts_bounds hBlkRaw'Ok hParse' (hCEq ▸ hinfo)).1
          obtain ⟨hIdxEq, hBlkEq⟩ :=
            serWProjConstant_inj_none (Or.inr (Or.inl rfl)) hIdx'Lt hIdxLt hOkBlk' hOkBlk hSerEq
          subst hIdxEq; subst hBlkEq
          by_cases hRawEq : blkRaw' = blkRaw
          · have hpcEq : blkPC = blkPC' := by
              rw [hRawEq, hBlkParse] at hParse'; exact Option.some.inj hParse'
            subst hpcEq
            have hmsEq : ms = ms' := by
              rw [← hCEq, hBlkInfo] at hinfo; exact WConstInfo.muts.inj hinfo
            subst hmsEq
            have hindEq : ind = ind' := by
              rw [hAt] at hAt'; exact WMutConst.indc.inj (Option.some.inj hAt')
            subst hindEq
            rw [← hCEq] at hkty
            exact Or.inl ⟨c₀, ⟨kty, hkty, hc0Eq⟩, hStFull⟩
          · obtain ⟨hNeArr, hHashArr⟩ := byteArray_collision_of_byteListOk
              hBlkRaw'Ok hBlkRawOk hRawEq (hHash'.trans hBlkHash.symm)
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨blkRaw',
              by rw [hBlkTargetEq]; exact hMem', hNeArr, hHashArr⟩)))
        · exact Or.inr (Or.inr (Or.inl (hProjColl 6 idx' none blk' hProj (Or.inl hkey) hSerEq)))
      · have hkey : keyOfAddr rt (blake3PureWords (serWProjConstant 4 idx' (some ct'.cidx) blk')) =
            keyOfAddr rt addr := by
          have : c₀.name = keyOfAddr rt (blake3PureWords (serWProjConstant 4 idx' (some ct'.cidx) blk')) := by
            rw [hc0Eq]; rfl
          rw [← this, ← hc₀Name, hciName]
        have hProj : LoadedBlockProjOrigin st 4 idx' (some ct'.cidx) blk' :=
          ⟨blkLC, ms', Or.inl hlk, hinfo,
            Or.inl ⟨rfl, ind', ct', hAt', List.mem_of_getElem? hCtAt, rfl⟩⟩
        exact Or.inr (Or.inr (Or.inl (hProjColl 4 idx' (some ct'.cidx) blk' hProj (Or.inl hkey)
          (serWProjConstant_ne_of_variant_ne (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) (by decide)))))
      · have hkey :
            keyOfAddr rt (blake3PureWords (serWProjConstant 5 idx' none blk')) = keyOfAddr rt addr ∨
            keyOfAddrWith rt st.modelKeys (blake3PureWords (serWProjConstant 5 idx' none blk')) =
              keyOfAddr rt addr := by
          rcases hRec with h1 | h2 | ⟨_, _, h3⟩
          · exact Or.inl (by rw [← convertWRec_name' h1, ← hc₀Name, hciName])
          · exact Or.inr (by rw [← convertWRec_name' h2, ← hc₀Name, hciName])
          · exact Or.inr (by rw [← convertWRec_name' h3, ← hc₀Name, hciName])
        have hProj : LoadedBlockProjOrigin st 5 idx' none blk' :=
          ⟨blkLC, ms', hSrc, hinfo, Or.inr (Or.inl ⟨rfl, ⟨r', hAt'⟩, rfl⟩)⟩
        exact Or.inr (Or.inr (Or.inl (hProjColl 5 idx' none blk' hProj hkey
          (serWProjConstant_ne_of_variant_ne (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (by decide)))))
      · have hkey : keyOfAddrWith rt st.modelKeys recAddr = keyOfAddr rt addr := by
          rw [← convertWRec_name' hRec, ← hc₀Name, hciName]
        rcases hSrc with hlk | ⟨k, hmem, rfl⟩
        · exact Or.inr (Or.inr (Or.inl (hRecColl recAddr recLC.c r'
            (hInv.consts recAddr recLC hlk) hinfo hkey)))
        · exact Or.inr (Or.inr (Or.inl (hRecColl recLC.addr recLC.c r'
            (hInv.recs k recLC hmem).1 hinfo hkey)))
  · obtain ⟨cv, _, hname, _, _, _, hshape⟩ := hDecl
    have hciCvName : ci.name = cv.name := by
      rcases hshape with ⟨_, _, _, rfl | ⟨_, _, _, rfl⟩⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩
      · obtain ⟨_, _, rfl, _, _⟩ := hStored; rfl
      · obtain ⟨_, _, rfl, _, _⟩ := hStored; rfl
      · obtain ⟨_, _, rfl, _, _⟩ := hStored; rfl
      · obtain ⟨_, rfl, _⟩ := hStored; rfl
    have hkey : keyOfAddrWith rt st.modelKeys
        (blake3PureWords (serWProjConstant 7 idx' none blk')) = keyOfAddr rt addr := by
      rw [← hname, ← hciCvName, hciName]
    have hProj : LoadedBlockProjOrigin st 7 idx' none blk' :=
      ⟨blkLC, ms', Or.inl hlk, hinfo, Or.inr (Or.inr (Or.inr ⟨rfl, ⟨wd', hAt'⟩, rfl⟩))⟩
    exact Or.inr (Or.inr (Or.inl (hProjColl 7 idx' none blk' hProj (Or.inr hkey)
      (serWProjConstant_ne_of_variant_ne (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inl rfl))) (by decide)))))

/-- **Full run-hashed kept-in theorem for a mutual inductive constructor (`v = 4`, ALL indices `< 2^32`):**
for any parsed `ByteListOk` `.muts ms` block with `ms[idx]? = some (.indc ind)` and
`ind.ctors[ct.cidx]? = some ct`, a stored constant at
`keyOfAddr rt (blake3PureWords (serWProjConstant 4 idx (some ct.cidx) blk))` satisfies
`DeclMatchesMutsIndCtor` (up to reserved basis roles or run-hashed BLAKE3 collisions). -/
theorem mutsIndCtor_keptIn_of_origin_runHashed {p : VerifyParams}
    {rAddr blk addr : DigestWords}
    {rt : WRoleTable} {st : LoadedEnv} {env : Env .anon} {ci : ConstantInfo .anon}
    {blkRaw : ByteList} {blkPC : ParsedWConst} {ms : List WMutConst} {idx : Nat}
    {ind : WInd} {ct : WCtor}
    (hPOk : PartitionGlue.ParamsByteListOk p)
    (hBlkRawOk : ByteListOk blkRaw)
    (hRT : AuthRoleTableIn p rAddr rt)
    (hInv : LoadedEnvInv p.index st)
    (hAddr : blake3PureWords (serWProjConstant 4 idx (some ct.cidx) blk) = addr)
    (hFind : env.find? (keyOfAddr rt addr) = some ci)
    (hOrig : ConstOriginFull rt st ci)
    (hBlkHash : blake3PureWords blkRaw = blk)
    (hBlkParse : parseWConstantWithRefs blkRaw = some blkPC)
    (hBlkInfo : blkPC.c.info = .muts ms)
    (hAt : ms[idx]? = some (.indc ind))
    (hCtAt : ind.ctors[ct.cidx]? = some ct) :
    DeclMatchesMutsIndCtor rt st.modelKeys st.blobs blk blkPC.c ms idx ct ci ∨
    reservedBasisNames.contains (keyOfAddr rt addr) = true ∨
    ConstBytesCollision p (byteArrayOfByteList (serWProjConstant 4 idx (some ct.cidx) blk)) ∨
    ConstBytesCollision p (byteArrayOfByteList blkRaw) := by
  have hBounds := parseWConstantWithRefs_muts_bounds hBlkRawOk hBlkParse hBlkInfo
  have hIdxLt : idx < 4294967296 :=
    Nat.lt_trans (List.getElem?_eq_some_iff.mp hAt).1 hBounds.1
  have hCidxLt : ct.cidx < 4294967296 :=
    hBounds.2 ind (List.mem_of_getElem? hAt) ct (List.mem_of_getElem? hCtAt)
  have hciName : ci.name = keyOfAddr rt addr := find?_name_eq' hFind
  have hOkBlk : DigestWordsOk blk := hBlkHash ▸ digestWordsOk_blake3PureWords blkRaw
  have hNotAux : ci.name.isAux = false := hciName ▸ keyOfAddr_isAux_false rt addr
  have hBlkTargetEq : digestWordsOfAddress (_root_.Address.blake3Pure
      (byteArrayOfByteList blkRaw)) = blk := by
    rw [← PartitionGlue.blake3PureWords_eq_digestWordsOfAddress, hBlkHash]
  obtain ⟨hProjColl, hRecColl, hSingle⟩ := mutsProj_nonMatching_coll hPOk hRT hInv hAddr hciName
    (fun pc hp => by obtain ⟨_, _, _, hc⟩ := serWProjConstant4_parse_cPrj hp; rw [hc]; trivial)
  obtain ⟨d, hdFull, hStored⟩ := hOrig
  rcases hdFull with rfl | ⟨srcAddr, lc, d₀, pre1, hlk, hKindM, hsing, hdEq⟩ |
      ⟨block, nP, rfl, hBlk⟩ | ⟨blk', idx', blkLC, ms', wd', hlk, hinfo, hAt', hDecl⟩
  · exact Or.inr (Or.inl (hciName ▸ pinnedBasis_reserved ⟨.punitK, hStored⟩))
  · exact (hSingle srcAddr lc d d₀ pre1 hlk hKindM hsing hdEq hStored).elim
      (fun hr => Or.inr (Or.inl hr)) (fun hc => Or.inr (Or.inr (Or.inl hc)))
  · rcases hStored with hPin | hAux | ⟨c₀, hc₀Mem, hStFull⟩
    · exact Or.inr (Or.inl (hciName ▸ pinnedBasis_reserved hPin))
    · rw [hAux] at hNotAux; exact nomatch hNotAux
    · have hc₀Name : ci.name = c₀.name := storedIndMemberFull_name hStFull
      rcases hBlk c₀ hc₀Mem with hAux | hRes |
          ⟨blk', idx', blkLC, ms', ind', hlk, hinfo, hAt', kty, _, hc0Eq⟩ |
          ⟨blk', idx', blkLC, ms', ind', ct', hlk, hinfo, hAt', hCtAt', kty, hkty, hc0Eq⟩ |
          ⟨blk', idx', blkLC, ms', r', indLvls, cKeys, hSrc, hinfo, hAt', hRec⟩ |
          ⟨recAddr, recLC, r', indLvls, cKeys, hSrc, hinfo, hRec⟩
      · rw [← hc₀Name, hNotAux] at hAux; exact nomatch hAux
      · rw [← hc₀Name, hciName] at hRes; exact Or.inr (Or.inl hRes)
      · have hkey : keyOfAddr rt (blake3PureWords (serWProjConstant 6 idx' none blk')) =
            keyOfAddr rt addr := by
          have : c₀.name = keyOfAddr rt (blake3PureWords (serWProjConstant 6 idx' none blk')) := by
            rw [hc0Eq]; rfl
          rw [← this, ← hc₀Name, hciName]
        have hProj : LoadedBlockProjOrigin st 6 idx' none blk' :=
          ⟨blkLC, ms', Or.inl hlk, hinfo, Or.inr (Or.inr (Or.inl ⟨rfl, ⟨ind', hAt'⟩, rfl⟩))⟩
        exact Or.inr (Or.inr (Or.inl (hProjColl 6 idx' none blk' hProj (Or.inl hkey)
          (serWProjConstant_ne_of_variant_ne (Or.inr (Or.inr (Or.inl rfl))) (Or.inl rfl) (by decide)))))
      · have hkey : keyOfAddr rt (blake3PureWords (serWProjConstant 4 idx' (some ct'.cidx) blk')) =
            keyOfAddr rt addr := by
          have : c₀.name = keyOfAddr rt (blake3PureWords (serWProjConstant 4 idx' (some ct'.cidx) blk')) := by
            rw [hc0Eq]; rfl
          rw [← this, ← hc₀Name, hciName]
        have hProj : LoadedBlockProjOrigin st 4 idx' (some ct'.cidx) blk' :=
          ⟨blkLC, ms', Or.inl hlk, hinfo,
            Or.inl ⟨rfl, ind', ct', hAt', List.mem_of_getElem? hCtAt', rfl⟩⟩
        by_cases hSerEq :
            serWProjConstant 4 idx' (some ct'.cidx) blk' = serWProjConstant 4 idx (some ct.cidx) blk
        · obtain ⟨blkRaw', blkPC', hRead, hParse', hCEq⟩ := hInv.consts blk' blkLC hlk
          obtain ⟨hLk', hHash'⟩ := readAuth_sound hRead
          have hMem' : (blk', blkRaw') ∈ p.consts := index_consts_mem hLk'
          have hBlkRaw'Ok : ByteListOk blkRaw' := hPOk.2.1 (blk', blkRaw') hMem'
          have hOkBlk' : DigestWordsOk blk' := hHash' ▸ digestWordsOk_blake3PureWords blkRaw'
          have hBounds' := parseWConstantWithRefs_muts_bounds hBlkRaw'Ok hParse' (hCEq ▸ hinfo)
          have hIdx'Lt : idx' < 4294967296 :=
            Nat.lt_trans (List.getElem?_eq_some_iff.mp hAt').1 hBounds'.1
          have hCidx'Lt : ct'.cidx < 4294967296 :=
            hBounds'.2 ind' (List.mem_of_getElem? hAt') ct' (List.mem_of_getElem? hCtAt')
          obtain ⟨hIdxEq, hCidxEq, hBlkEq⟩ :=
            serWProjConstant_inj_some hIdx'Lt hIdxLt hCidx'Lt hCidxLt hOkBlk' hOkBlk hSerEq
          subst hIdxEq; subst hBlkEq
          by_cases hRawEq : blkRaw' = blkRaw
          · have hpcEq : blkPC = blkPC' := by
              rw [hRawEq, hBlkParse] at hParse'; exact Option.some.inj hParse'
            subst hpcEq
            have hmsEq : ms = ms' := by
              rw [← hCEq, hBlkInfo] at hinfo; exact WConstInfo.muts.inj hinfo
            subst hmsEq
            have hindEq : ind = ind' := by
              rw [hAt] at hAt'; exact WMutConst.indc.inj (Option.some.inj hAt')
            subst hindEq
            have hctEq : ct' = ct := by
              rw [hCidxEq, hCtAt] at hCtAt'
              exact (Option.some.inj hCtAt').symm
            subst hctEq
            rw [← hCEq] at hkty
            exact Or.inl ⟨c₀, ⟨kty, hkty, hc0Eq⟩, hStFull⟩
          · obtain ⟨hNeArr, hHashArr⟩ := byteArray_collision_of_byteListOk
              hBlkRaw'Ok hBlkRawOk hRawEq (hHash'.trans hBlkHash.symm)
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨blkRaw',
              by rw [hBlkTargetEq]; exact hMem', hNeArr, hHashArr⟩)))
        · exact Or.inr (Or.inr (Or.inl (hProjColl 4 idx' (some ct'.cidx) blk' hProj (Or.inl hkey) hSerEq)))
      · have hkey :
            keyOfAddr rt (blake3PureWords (serWProjConstant 5 idx' none blk')) = keyOfAddr rt addr ∨
            keyOfAddrWith rt st.modelKeys (blake3PureWords (serWProjConstant 5 idx' none blk')) =
              keyOfAddr rt addr := by
          rcases hRec with h1 | h2 | ⟨_, _, h3⟩
          · exact Or.inl (by rw [← convertWRec_name' h1, ← hc₀Name, hciName])
          · exact Or.inr (by rw [← convertWRec_name' h2, ← hc₀Name, hciName])
          · exact Or.inr (by rw [← convertWRec_name' h3, ← hc₀Name, hciName])
        have hProj : LoadedBlockProjOrigin st 5 idx' none blk' :=
          ⟨blkLC, ms', hSrc, hinfo, Or.inr (Or.inl ⟨rfl, ⟨r', hAt'⟩, rfl⟩)⟩
        exact Or.inr (Or.inr (Or.inl (hProjColl 5 idx' none blk' hProj hkey
          (serWProjConstant_ne_of_variant_ne (Or.inr (Or.inl rfl)) (Or.inl rfl) (by decide)))))
      · have hkey : keyOfAddrWith rt st.modelKeys recAddr = keyOfAddr rt addr := by
          rw [← convertWRec_name' hRec, ← hc₀Name, hciName]
        rcases hSrc with hlk | ⟨k, hmem, rfl⟩
        · exact Or.inr (Or.inr (Or.inl (hRecColl recAddr recLC.c r'
            (hInv.consts recAddr recLC hlk) hinfo hkey)))
        · exact Or.inr (Or.inr (Or.inl (hRecColl recLC.addr recLC.c r'
            (hInv.recs k recLC hmem).1 hinfo hkey)))
  · obtain ⟨cv, _, hname, _, _, _, hshape⟩ := hDecl
    have hciCvName : ci.name = cv.name := by
      rcases hshape with ⟨_, _, _, rfl | ⟨_, _, _, rfl⟩⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩
      · obtain ⟨_, _, rfl, _, _⟩ := hStored; rfl
      · obtain ⟨_, _, rfl, _, _⟩ := hStored; rfl
      · obtain ⟨_, _, rfl, _, _⟩ := hStored; rfl
      · obtain ⟨_, rfl, _⟩ := hStored; rfl
    have hkey : keyOfAddrWith rt st.modelKeys
        (blake3PureWords (serWProjConstant 7 idx' none blk')) = keyOfAddr rt addr := by
      rw [← hname, ← hciCvName, hciName]
    have hProj : LoadedBlockProjOrigin st 7 idx' none blk' :=
      ⟨blkLC, ms', Or.inl hlk, hinfo, Or.inr (Or.inr (Or.inr ⟨rfl, ⟨wd', hAt'⟩, rfl⟩))⟩
    exact Or.inr (Or.inr (Or.inl (hProjColl 7 idx' none blk' hProj (Or.inr hkey)
      (serWProjConstant_ne_of_variant_ne (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl) (by decide)))))

/-- **Full run-hashed kept-in theorem for a mutual block recursor (`v = 5`, ALL indices `< 2^32`):**
for any parsed `ByteListOk` `.muts ms` block with `ms[idx]? = some (.recr r)`, a stored constant at
`keyOfAddr rt (blake3PureWords (serWProjConstant 5 idx none blk))` satisfies
`DeclMatchesMutsIndRec` (up to reserved basis roles or run-hashed BLAKE3 collisions). -/
theorem mutsIndRec_keptIn_of_origin_runHashed {p : VerifyParams}
    {rAddr blk addr : DigestWords}
    {rt : WRoleTable} {st : LoadedEnv} {env : Env .anon} {ci : ConstantInfo .anon}
    {blkRaw : ByteList} {blkPC : ParsedWConst} {ms : List WMutConst} {idx : Nat} {r : WRec}
    (hPOk : PartitionGlue.ParamsByteListOk p)
    (hBlkRawOk : ByteListOk blkRaw)
    (hRT : AuthRoleTableIn p rAddr rt)
    (hInv : LoadedEnvInv p.index st)
    (hAddr : blake3PureWords (serWProjConstant 5 idx none blk) = addr)
    (hFind : env.find? (keyOfAddr rt addr) = some ci)
    (hOrig : ConstOriginFull rt st ci)
    (hBlkHash : blake3PureWords blkRaw = blk)
    (hBlkParse : parseWConstantWithRefs blkRaw = some blkPC)
    (hBlkInfo : blkPC.c.info = .muts ms)
    (hAt : ms[idx]? = some (.recr r)) :
    DeclMatchesMutsIndRec rt st.modelKeys st.blobs blk blkPC.c ms idx r ci ∨
    reservedBasisNames.contains (keyOfAddr rt addr) = true ∨
    ConstBytesCollision p (byteArrayOfByteList (serWProjConstant 5 idx none blk)) ∨
    ConstBytesCollision p (byteArrayOfByteList blkRaw) := by
  have hIdxLt : idx < 4294967296 :=
    Nat.lt_trans (List.getElem?_eq_some_iff.mp hAt).1
      (parseWConstantWithRefs_muts_bounds hBlkRawOk hBlkParse hBlkInfo).1
  have hciName : ci.name = keyOfAddr rt addr := find?_name_eq' hFind
  have hOkBlk : DigestWordsOk blk := hBlkHash ▸ digestWordsOk_blake3PureWords blkRaw
  have hNotAux : ci.name.isAux = false := hciName ▸ keyOfAddr_isAux_false rt addr
  have hBlkTargetEq : digestWordsOfAddress (_root_.Address.blake3Pure
      (byteArrayOfByteList blkRaw)) = blk := by
    rw [← PartitionGlue.blake3PureWords_eq_digestWordsOfAddress, hBlkHash]
  obtain ⟨hProjColl, hRecColl, hSingle⟩ := mutsProj_nonMatching_coll hPOk hRT hInv hAddr hciName
    (fun pc hp => by obtain ⟨_, _, hr⟩ := serWProjConstant5_parse_rPrj hp; rw [hr]; trivial)
  obtain ⟨d, hdFull, hStored⟩ := hOrig
  rcases hdFull with rfl | ⟨srcAddr, lc, d₀, pre1, hlk, hKindM, hsing, hdEq⟩ |
      ⟨block, nP, rfl, hBlk⟩ | ⟨blk', idx', blkLC, ms', wd', hlk, hinfo, hAt', hDecl⟩
  · exact Or.inr (Or.inl (hciName ▸ pinnedBasis_reserved ⟨.punitK, hStored⟩))
  · exact (hSingle srcAddr lc d d₀ pre1 hlk hKindM hsing hdEq hStored).elim
      (fun hr => Or.inr (Or.inl hr)) (fun hc => Or.inr (Or.inr (Or.inl hc)))
  · rcases hStored with hPin | hAux | ⟨c₀, hc₀Mem, hStFull⟩
    · exact Or.inr (Or.inl (hciName ▸ pinnedBasis_reserved hPin))
    · rw [hAux] at hNotAux; exact nomatch hNotAux
    · have hc₀Name : ci.name = c₀.name := storedIndMemberFull_name hStFull
      rcases hBlk c₀ hc₀Mem with hAux | hRes |
          ⟨blk', idx', blkLC, ms', ind', hlk, hinfo, hAt', kty, _, hc0Eq⟩ |
          ⟨blk', idx', blkLC, ms', ind', ct', hlk, hinfo, hAt', hCtAt, kty, _, hc0Eq⟩ |
          ⟨blk', idx', blkLC, ms', r', indLvls, cKeys, hSrc, hinfo, hAt', hRec⟩ |
          ⟨recAddr, recLC, r', indLvls, cKeys, hSrc, hinfo, hRec⟩
      · rw [← hc₀Name, hNotAux] at hAux; exact nomatch hAux
      · rw [← hc₀Name, hciName] at hRes; exact Or.inr (Or.inl hRes)
      · have hkey : keyOfAddr rt (blake3PureWords (serWProjConstant 6 idx' none blk')) =
            keyOfAddr rt addr := by
          have : c₀.name = keyOfAddr rt (blake3PureWords (serWProjConstant 6 idx' none blk')) := by
            rw [hc0Eq]; rfl
          rw [← this, ← hc₀Name, hciName]
        have hProj : LoadedBlockProjOrigin st 6 idx' none blk' :=
          ⟨blkLC, ms', Or.inl hlk, hinfo, Or.inr (Or.inr (Or.inl ⟨rfl, ⟨ind', hAt'⟩, rfl⟩))⟩
        exact Or.inr (Or.inr (Or.inl (hProjColl 6 idx' none blk' hProj (Or.inl hkey)
          (serWProjConstant_ne_of_variant_ne (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)) (by decide)))))
      · have hkey : keyOfAddr rt (blake3PureWords (serWProjConstant 4 idx' (some ct'.cidx) blk')) =
            keyOfAddr rt addr := by
          have : c₀.name = keyOfAddr rt (blake3PureWords (serWProjConstant 4 idx' (some ct'.cidx) blk')) := by
            rw [hc0Eq]; rfl
          rw [← this, ← hc₀Name, hciName]
        have hProj : LoadedBlockProjOrigin st 4 idx' (some ct'.cidx) blk' :=
          ⟨blkLC, ms', Or.inl hlk, hinfo,
            Or.inl ⟨rfl, ind', ct', hAt', List.mem_of_getElem? hCtAt, rfl⟩⟩
        exact Or.inr (Or.inr (Or.inl (hProjColl 4 idx' (some ct'.cidx) blk' hProj (Or.inl hkey)
          (serWProjConstant_ne_of_variant_ne (Or.inl rfl) (Or.inr (Or.inl rfl)) (by decide)))))
      · have hkey :
            keyOfAddr rt (blake3PureWords (serWProjConstant 5 idx' none blk')) = keyOfAddr rt addr ∨
            keyOfAddrWith rt st.modelKeys (blake3PureWords (serWProjConstant 5 idx' none blk')) =
              keyOfAddr rt addr := by
          rcases hRec with h1 | h2 | ⟨_, _, h3⟩
          · exact Or.inl (by rw [← convertWRec_name' h1, ← hc₀Name, hciName])
          · exact Or.inr (by rw [← convertWRec_name' h2, ← hc₀Name, hciName])
          · exact Or.inr (by rw [← convertWRec_name' h3, ← hc₀Name, hciName])
        have hProj : LoadedBlockProjOrigin st 5 idx' none blk' :=
          ⟨blkLC, ms', hSrc, hinfo, Or.inr (Or.inl ⟨rfl, ⟨r', hAt'⟩, rfl⟩)⟩
        by_cases hSerEq : serWProjConstant 5 idx' none blk' = serWProjConstant 5 idx none blk
        · have hAuth : AuthConstStoreEq p.index blk' blkLC.c := by
            rcases hSrc with hlk | ⟨k, hmem, rfl⟩
            · exact hInv.consts blk' blkLC hlk
            · exact (hInv.recs k blkLC hmem).1
          obtain ⟨blkRaw', blkPC', hRead, hParse', hCEq⟩ := hAuth
          obtain ⟨hLk', hHash'⟩ := readAuth_sound hRead
          have hMem' : (blk', blkRaw') ∈ p.consts := index_consts_mem hLk'
          have hBlkRaw'Ok : ByteListOk blkRaw' := hPOk.2.1 (blk', blkRaw') hMem'
          have hOkBlk' : DigestWordsOk blk' := hHash' ▸ digestWordsOk_blake3PureWords blkRaw'
          have hIdx'Lt : idx' < 4294967296 :=
            Nat.lt_trans (List.getElem?_eq_some_iff.mp hAt').1
              (parseWConstantWithRefs_muts_bounds hBlkRaw'Ok hParse' (hCEq ▸ hinfo)).1
          obtain ⟨hIdxEq, hBlkEq⟩ :=
            serWProjConstant_inj_none (Or.inl rfl) hIdx'Lt hIdxLt hOkBlk' hOkBlk hSerEq
          subst hIdxEq; subst hBlkEq
          by_cases hRawEq : blkRaw' = blkRaw
          · have hpcEq : blkPC = blkPC' := by
              rw [hRawEq, hBlkParse] at hParse'; exact Option.some.inj hParse'
            subst hpcEq
            have hmsEq : ms = ms' := by
              rw [← hCEq, hBlkInfo] at hinfo; exact WConstInfo.muts.inj hinfo
            subst hmsEq
            have hrEq : r = r' := by
              rw [hAt] at hAt'; exact WMutConst.recr.inj (Option.some.inj hAt')
            subst hrEq
            rw [← hCEq] at hRec
            exact Or.inl ⟨indLvls, cKeys, c₀, hRec, hStFull⟩
          · obtain ⟨hNeArr, hHashArr⟩ := byteArray_collision_of_byteListOk
              hBlkRaw'Ok hBlkRawOk hRawEq (hHash'.trans hBlkHash.symm)
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨blkRaw',
              by rw [hBlkTargetEq]; exact hMem', hNeArr, hHashArr⟩)))
        · exact Or.inr (Or.inr (Or.inl (hProjColl 5 idx' none blk' hProj hkey hSerEq)))
      · have hkey : keyOfAddrWith rt st.modelKeys recAddr = keyOfAddr rt addr := by
          rw [← convertWRec_name' hRec, ← hc₀Name, hciName]
        rcases hSrc with hlk | ⟨k, hmem, rfl⟩
        · exact Or.inr (Or.inr (Or.inl (hRecColl recAddr recLC.c r'
            (hInv.consts recAddr recLC hlk) hinfo hkey)))
        · exact Or.inr (Or.inr (Or.inl (hRecColl recLC.addr recLC.c r'
            (hInv.recs k recLC hmem).1 hinfo hkey)))
  · obtain ⟨cv, _, hname, _, _, _, hshape⟩ := hDecl
    have hciCvName : ci.name = cv.name := by
      rcases hshape with ⟨_, _, _, rfl | ⟨_, _, _, rfl⟩⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩
      · obtain ⟨_, _, rfl, _, _⟩ := hStored; rfl
      · obtain ⟨_, _, rfl, _, _⟩ := hStored; rfl
      · obtain ⟨_, _, rfl, _, _⟩ := hStored; rfl
      · obtain ⟨_, rfl, _⟩ := hStored; rfl
    have hkey : keyOfAddrWith rt st.modelKeys
        (blake3PureWords (serWProjConstant 7 idx' none blk')) = keyOfAddr rt addr := by
      rw [← hname, ← hciCvName, hciName]
    have hProj : LoadedBlockProjOrigin st 7 idx' none blk' :=
      ⟨blkLC, ms', Or.inl hlk, hinfo, Or.inr (Or.inr (Or.inr ⟨rfl, ⟨wd', hAt'⟩, rfl⟩))⟩
    exact Or.inr (Or.inr (Or.inl (hProjColl 7 idx' none blk' hProj (Or.inr hkey)
      (serWProjConstant_ne_of_variant_ne (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inl rfl)) (by decide)))))

/-! ## Section 11: Unrestricted `no-False` capstones (arbitrary `idx`, concrete `VSet.{u}`, two-run `Binding`, compiled-circuit `IxVMKernelConclusion`) -/

/-- **Unrestricted consumer predicate for a mutual definition member of wire type `False`:**
drops the `idx < 128` limitation of `IsRefFalseMutMember`; holds for ANY valid member index `idx`. -/
def IsRefFalseMutMemberFull (rt : WRoleTable) (refBlockBytes : ByteArray) (idx : Nat)
    (falseAddr : DigestWords) : Prop :=
  let blk := digestWordsOfAddress (_root_.Address.blake3Pure refBlockBytes)
  let memberAddr := blake3PureWords (serWProjConstant 7 idx none blk)
  reservedBasisNames.contains (keyOfAddr rt memberAddr) = false ∧
  keyOfAddr rt falseAddr = falseName ∧
  ∃ (pc : ParsedWConst) (ms : List WMutConst) (wd : WDef) (rIdx : Nat),
    parseWConstantWithRefs (byteListOfByteArray refBlockBytes) = some pc ∧
    pc.c.info = .muts ms ∧
    ms[idx]? = some (.defn wd) ∧
    wd.typ = .ref rIdx .nil ∧
    pc.c.refs[rIdx]? = some falseAddr ∧
    rIdx < 4 ^ 16

theorem isRefFalseMutMember_to_full {rt : WRoleTable} {refBlockBytes : ByteArray} {idx : Nat}
    {falseAddr : DigestWords} (h : IsRefFalseMutMember rt refBlockBytes idx falseAddr) :
    IsRefFalseMutMemberFull rt refBlockBytes idx falseAddr :=
  h.2

theorem isRefFalseMutMemberFull_satisfiable :
    (blake3PureWords (serWProjConstant 7 0 none
        (digestWordsOfAddress (_root_.Address.blake3Pure (witnessFalseMutBlockBytes 0)))) =
        zeroDigestWords ∧
      blake3PureWords (serWProjConstant 7 0 none
        (digestWordsOfAddress (_root_.Address.blake3Pure (witnessFalseMutBlockBytes 1)))) =
        zeroDigestWords) ∨
    ∃ (refBlockBytes : ByteArray) (rt : WRoleTable) (falseAddr : DigestWords),
      parseWRoleTableExact (byteListOfByteArray witnessFalseRoleBytes) = some rt ∧
      IsRefFalseMutMemberFull rt refBlockBytes 0 falseAddr :=
  isRefFalseMutMember_satisfiable.imp id
    (fun ⟨bs, rt, fa, hp, hf⟩ => ⟨bs, rt, fa, hp, isRefFalseMutMember_to_full hf⟩)

private theorem refFalseMemberFull_contradiction_or_collision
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
    (hFalse : IsRefFalseMutMemberFull rt refBlockBytes idx falseAddr) :
    ConstBytesCollision p (byteArrayOfByteList (serWProjConstant 7 idx none blk)) ∨
    ConstBytesCollision p refBlockBytes := by
  obtain ⟨hNotRes, hFalseKey, pc, ms, wd, rIdx, hParse, hInfo, hAt, hTyp, hRef, hLt⟩ := hFalse
  rw [hBlk] at hNotRes
  rcases seedStoredInEnv_member_find_or_constCollision hPOk hSeed hBlk hParse hInfo hAt
      hSeedAddr with ⟨ci, hFind⟩ | hCol | hCol
  · have hRawOk : ByteListOk (byteListOfByteArray refBlockBytes) :=
      byteListOk_ofByteArray refBlockBytes
    have hArrEq : byteArrayOfByteList (byteListOfByteArray refBlockBytes) = refBlockBytes :=
      byteArrayOfByteList_ofByteArray refBlockBytes
    have hRawHash : blake3PureWords (byteListOfByteArray refBlockBytes) = blk := by
      rw [PartitionGlue.blake3PureWords_eq_digestWordsOfAddress, hArrEq]; exact hBlk
    have hciMem := List.mem_of_find?_eq_some hFind
    rcases mutsDefnMember_keptIn_of_origin_runHashed_full hPOk hRawOk hRT hInv rfl hFind
        (hOrig ci hciMem) hRawHash hParse hInfo hAt with hMatch | hRes | hCol2 | hCol3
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

/-- **Unrestricted run-hashed consumer `Check` `no-False` theorem for ANY mutual definition member**
(drops `idx < 128`, covers ALL check validators `3, 4, 10, 11`, arbitrary `p.advice`). -/
theorem verify_check_no_False_mutMember_full_runHashed_anyAdvice (V : Type w) [SetTheory V]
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
    (hFalse : IsRefFalseMutMemberFull rt refBlockBytes idx falseAddr) :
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
        (refFalseMemberFull_contradiction_or_collision hPOk hRT' hInv hNoRole hOrig hCons hSeed rfl
          hTarget hFalse))
    · exact Or.inr (Or.inl hRoleCol)
  · exact Or.inl hClaimCol

/-- **Unrestricted run-hashed consumer `CheckEnv` `no-False` theorem for ANY mutual definition member**
(drops `idx < 128`, covers ALL check validators `3, 4, 10, 11`, arbitrary `p.advice`). -/
theorem verify_checkEnv_no_False_mutMember_full_runHashed_anyAdvice (V : Type w) [SetTheory V]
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
    (hFalse : IsRefFalseMutMemberFull rt refBlockBytes idx falseAddr) :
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
          (refFalseMemberFull_contradiction_or_collision hPOk hRT' hInv hNoRole hOrig hCons
            (hAll _ hIn).2 rfl (Or.inl rfl) hFalse))
      · exact Or.inr (Or.inr
          (refFalseMemberFull_contradiction_or_collision hPOk hRT' hInv hNoRole hOrig hCons
            (hAll _ hIn).2 rfl (Or.inr rfl) hFalse))
    · exact Or.inr (Or.inl hRoleCol)
  · exact Or.inl hClaimCol

section ConcreteVSet

universe u

open IxCC.AiurBackend.IxVMCertChain
  (G toPureVerifyParams paramsByteListOk_toPureVerifyParams goldilocksDigestWords
   IxVMKernelConclusion)

/-- Concrete `VSet.{u}` full self-contained `Check` semantic soundness (singletons, mutual
definitions, and mutual inductives). -/
theorem verify_check_selfContained_semantic_full_VSet (hΩ : VSet.OmegaUniverses.{u})
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 : Nat}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 = 1)
    (hKind : (parseClaimHeader p.claim).kind = .check)
    (hSC : ClaimBytesSelfContained p.claim) :
    @CheckSelfContainedSemanticFull.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ)
      p ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ :=
  @verify_check_selfContained_semantic_full.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ)
    p d0 d1 d2 d3 d4 d5 d6 d7 h hKind (claimStoreFrontier_eq_none_of_claimBytes hSC)

/-- Concrete `VSet.{u}` full self-contained `CheckEnv` semantic soundness (singletons, mutual
definitions, and mutual inductives). -/
theorem verify_checkEnv_selfContained_semantic_full_VSet (hΩ : VSet.OmegaUniverses.{u})
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 : Nat}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 = 1)
    (hKind : (parseClaimHeader p.claim).kind = .checkEnv)
    (hSC : ClaimBytesSelfContained p.claim) :
    @CheckEnvSelfContainedSemanticFull.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ)
      p ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ :=
  @verify_checkEnv_selfContained_semantic_full.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ)
    p d0 d1 d2 d3 d4 d5 d6 d7 h hKind (claimStoreFrontier_eq_none_of_claimBytes hSC)

/-- **Concrete `VSet.{u}` unrestricted `Check` `no-False` corollary for ANY mutual definition member**
(arbitrary `idx`, ALL check validators `3, 4, 10, 11`, arbitrary `p.advice`). -/
theorem verify_check_no_False_mutMember_anyAdvice_VSet (hΩ : VSet.OmegaUniverses.{u})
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
    (hFalse : IsRefFalseMutMemberFull rt refBlockBytes idx falseAddr) :
    ClaimBytesCollision p refClaim ∨
    RoleTableBytesCollision p
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).bindingAddr
      refRoleBytes ∨
    ConstBytesCollision p (byteArrayOfByteList (serWProjConstant 7 idx none
      (digestWordsOfAddress (_root_.Address.blake3Pure refBlockBytes)))) ∨
    ConstBytesCollision p refBlockBytes :=
  @verify_check_no_False_mutMember_full_runHashed_anyAdvice.{u + 1} VSet.{u}
    (VSet.setTheoryOfOmegaUniverses hΩ)
    p d0 d1 d2 d3 d4 d5 d6 d7 refClaim refRoleBytes refBlockBytes rt idx falseAddr
    h hPOk hRef hKind hSC hRoleHash hRoleParse hTarget hFalse

/-- **Concrete `VSet.{u}` unrestricted `CheckEnv` `no-False` corollary for ANY mutual definition member**
(arbitrary `idx`, ALL check validators `3, 4, 10, 11`, arbitrary `p.advice`). -/
theorem verify_checkEnv_no_False_mutMember_anyAdvice_VSet (hΩ : VSet.OmegaUniverses.{u})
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
    (hFalse : IsRefFalseMutMemberFull rt refBlockBytes idx falseAddr) :
    ClaimBytesCollision p refClaim ∨
    RoleTableBytesCollision p
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).bindingAddr
      refRoleBytes ∨
    ConstBytesCollision p (byteArrayOfByteList (serWProjConstant 7 idx none
      (digestWordsOfAddress (_root_.Address.blake3Pure refBlockBytes)))) ∨
    ConstBytesCollision p refBlockBytes :=
  @verify_checkEnv_no_False_mutMember_full_runHashed_anyAdvice.{u + 1} VSet.{u}
    (VSet.setTheoryOfOmegaUniverses hΩ)
    p d0 d1 d2 d3 d4 d5 d6 d7 refClaim refRoleBytes refBlockBytes rt idx falseAddr
    h hPOk hRef hKind hSC hRoleHash hRoleParse hSeedMem hFalse

/-- **Two-Run Concrete `VSet.{u}` `Binding + Check` `no-False` corollary for ANY mutual definition
member** (arbitrary `idx`, ALL check validators `3, 4, 10, 11`, arbitrary `pB.advice` & `pT.advice`). -/
theorem verify_binding_and_check_no_False_mutMember_anyAdvice_VSet (hΩ : VSet.OmegaUniverses.{u})
    {pB pT : VerifyParams}
    {dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 : Nat}
    {dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 : Nat}
    {refClaimB refClaimT refRoleBytes refBlockBytes : ByteArray}
    {rt : WRoleTable} {idx : Nat} {falseAddr : DigestWords}
    (hBOk : PartitionGlue.ParamsByteListOk pB)
    (hTOk : PartitionGlue.ParamsByteListOk pT)
    (hB : IxCCAiur.IxVM.verify pB dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 = 1)
    (hRefB : digestWordsOfAddress (_root_.Address.blake3Pure refClaimB) =
      ⟨dB0, dB1, dB2, dB3, dB4, dB5, dB6, dB7⟩)
    (hKindB : (parseClaimHeader (byteListOfByteArray refClaimB)).kind = .binding)
    (hT : IxCCAiur.IxVM.verify pT dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 = 1)
    (hRefT : digestWordsOfAddress (_root_.Address.blake3Pure refClaimT) =
      ⟨dT0, dT1, dT2, dT3, dT4, dT5, dT6, dT7⟩)
    (hKindT : (parseClaimHeader (byteListOfByteArray refClaimT)).kind = .check)
    (hSC : ClaimBytesSelfContained (byteListOfByteArray refClaimT))
    (hBindEq :
      (parseAddrWords (parseAddrWords (parseClaimHeader (byteListOfByteArray refClaimB)).rest).rest).addr =
        (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaimT)).rest).bindingAddr)
    (hRoleHash : digestWordsOfAddress (_root_.Address.blake3Pure refRoleBytes) =
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaimT)).rest).bindingAddr)
    (hRoleParse : parseWRoleTableExact (byteListOfByteArray refRoleBytes) = some rt)
    (hTarget :
      (parseAddrWords (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaimT)).rest).rest).addr =
        blake3PureWords (serWProjConstant 7 idx none
          (digestWordsOfAddress (_root_.Address.blake3Pure refBlockBytes))) ∨
      (parseAddrWords (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaimT)).rest).rest).addr =
        digestWordsOfAddress (_root_.Address.blake3Pure refBlockBytes))
    (hFalse : IsRefFalseMutMemberFull rt refBlockBytes idx falseAddr) :
    let bindAddr :=
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaimT)).rest).bindingAddr
    (ClaimBytesCollision pB refClaimB ∨
     RoleTableBytesCollision pB bindAddr refRoleBytes ∨
     (allRolesBoundB rt = true ∧
      PrimEqnsBridge.AllEqnsBound rt ∧
      ∃ envB : Env .anon,
        PrimEqnsBridge.BindingRoleShapes envB ∧
        Ix.Kernel.Binding.PrimEqnEnv envB ∧
        Ix.Kernel.Binding.PrimEqnEnv envB.eraseThmVals ∧
        (∀ pe : PrimEnable, PrimEnableValid pe envB ∧ PrimEnableValidND pe envB) ∧
        (∀ X : Env .anon, EnvExt envB X → ∀ pe : PrimEnable, PrimEnableValid pe X) ∧
        (∀ X : Env .anon, EnvExtThmBlind envB X →
          ∀ pe : PrimEnable, PrimEnableValid pe X ∧ PrimEnableValidND pe X) ∧
        Nonempty (@Ix.Kernel.Model .anon VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) envB) ∧
        Ix.Kernel.Consistent envB)) ∧
    (ClaimBytesCollision pT refClaimT ∨
     RoleTableBytesCollision pT bindAddr refRoleBytes ∨
     ConstBytesCollision pT (byteArrayOfByteList (serWProjConstant 7 idx none
       (digestWordsOfAddress (_root_.Address.blake3Pure refBlockBytes)))) ∨
     ConstBytesCollision pT refBlockBytes) := by
  have hBindRes := @verify_binding_refRole_runHashed.{u + 1} VSet.{u}
    (VSet.setTheoryOfOmegaUniverses hΩ) pB dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7
    refClaimB refRoleBytes rt hB hBOk hRefB hKindB (hRoleHash.trans hBindEq.symm) hRoleParse
  rw [hBindEq] at hBindRes
  exact ⟨hBindRes,
    verify_check_no_False_mutMember_anyAdvice_VSet hΩ hT hTOk hRefT hKindT hSC
      hRoleHash hRoleParse hTarget hFalse⟩

/-- **Two-Run Concrete `VSet.{u}` `Binding + CheckEnv` `no-False` corollary for ANY mutual
definition member** (arbitrary `idx`, ALL check validators `3, 4, 10, 11`, arbitrary `pB.advice` &
`pT.advice`). -/
theorem verify_binding_and_checkEnv_no_False_mutMember_anyAdvice_VSet (hΩ : VSet.OmegaUniverses.{u})
    {pB pT : VerifyParams}
    {dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 : Nat}
    {dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 : Nat}
    {refClaimB refClaimT refRoleBytes refBlockBytes : ByteArray}
    {rt : WRoleTable} {idx : Nat} {falseAddr : DigestWords}
    (hBOk : PartitionGlue.ParamsByteListOk pB)
    (hTOk : PartitionGlue.ParamsByteListOk pT)
    (hB : IxCCAiur.IxVM.verify pB dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 = 1)
    (hRefB : digestWordsOfAddress (_root_.Address.blake3Pure refClaimB) =
      ⟨dB0, dB1, dB2, dB3, dB4, dB5, dB6, dB7⟩)
    (hKindB : (parseClaimHeader (byteListOfByteArray refClaimB)).kind = .binding)
    (hT : IxCCAiur.IxVM.verify pT dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 = 1)
    (hRefT : digestWordsOfAddress (_root_.Address.blake3Pure refClaimT) =
      ⟨dT0, dT1, dT2, dT3, dT4, dT5, dT6, dT7⟩)
    (hKindT : (parseClaimHeader (byteListOfByteArray refClaimT)).kind = .checkEnv)
    (hSC : ClaimBytesSelfContained (byteListOfByteArray refClaimT))
    (hBindEq :
      (parseAddrWords (parseAddrWords (parseClaimHeader (byteListOfByteArray refClaimB)).rest).rest).addr =
        (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaimT)).rest).bindingAddr)
    (hRoleHash : digestWordsOfAddress (_root_.Address.blake3Pure refRoleBytes) =
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaimT)).rest).bindingAddr)
    (hRoleParse : parseWRoleTableExact (byteListOfByteArray refRoleBytes) = some rt)
    (hSeedMem : ∀ seeds,
      AuthATreeIn pT
        (parseAddrWords (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaimT)).rest).rest).addr
        seeds →
      blake3PureWords (serWProjConstant 7 idx none
          (digestWordsOfAddress (_root_.Address.blake3Pure refBlockBytes))) ∈ seeds ∨
      digestWordsOfAddress (_root_.Address.blake3Pure refBlockBytes) ∈ seeds)
    (hFalse : IsRefFalseMutMemberFull rt refBlockBytes idx falseAddr) :
    let bindAddr :=
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaimT)).rest).bindingAddr
    (ClaimBytesCollision pB refClaimB ∨
     RoleTableBytesCollision pB bindAddr refRoleBytes ∨
     (allRolesBoundB rt = true ∧
      PrimEqnsBridge.AllEqnsBound rt ∧
      ∃ envB : Env .anon,
        PrimEqnsBridge.BindingRoleShapes envB ∧
        Ix.Kernel.Binding.PrimEqnEnv envB ∧
        Ix.Kernel.Binding.PrimEqnEnv envB.eraseThmVals ∧
        (∀ pe : PrimEnable, PrimEnableValid pe envB ∧ PrimEnableValidND pe envB) ∧
        (∀ X : Env .anon, EnvExt envB X → ∀ pe : PrimEnable, PrimEnableValid pe X) ∧
        (∀ X : Env .anon, EnvExtThmBlind envB X →
          ∀ pe : PrimEnable, PrimEnableValid pe X ∧ PrimEnableValidND pe X) ∧
        Nonempty (@Ix.Kernel.Model .anon VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) envB) ∧
        Ix.Kernel.Consistent envB)) ∧
    (ClaimBytesCollision pT refClaimT ∨
     RoleTableBytesCollision pT bindAddr refRoleBytes ∨
     ConstBytesCollision pT (byteArrayOfByteList (serWProjConstant 7 idx none
       (digestWordsOfAddress (_root_.Address.blake3Pure refBlockBytes)))) ∨
     ConstBytesCollision pT refBlockBytes) := by
  have hBindRes := @verify_binding_refRole_runHashed.{u + 1} VSet.{u}
    (VSet.setTheoryOfOmegaUniverses hΩ) pB dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7
    refClaimB refRoleBytes rt hB hBOk hRefB hKindB (hRoleHash.trans hBindEq.symm) hRoleParse
  rw [hBindEq] at hBindRes
  exact ⟨hBindRes,
    verify_checkEnv_no_False_mutMember_anyAdvice_VSet hΩ hT hTOk hRefT hKindT hSC
      hRoleHash hRoleParse hSeedMem hFalse⟩

/-- **Compiled-circuit `IxVMKernelConclusion` `Check` `no-False` bridge for ANY mutual definition
member (`VSet.{u}`, arbitrary `idx`, arbitrary `p.advice`, automatic `ParamsByteListOk`).** -/
theorem ixvmC_conclusion_check_no_False_mutMember_VSet (hΩ : VSet.OmegaUniverses.{u})
    {p : IxCC.AiurBackend.ParamsEntry.VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 : G}
    {refClaim refRoleBytes refBlockBytes : ByteArray}
    {rt : WRoleTable} {idx : Nat} {falseAddr : DigestWords}
    (hRef : digestWordsOfAddress (_root_.Address.blake3Pure refClaim) =
      goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7)
    (hConc : @IxVMKernelConclusion.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) p
      (goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7))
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
    (hFalse : IsRefFalseMutMemberFull rt refBlockBytes idx falseAddr) :
    ClaimBytesCollision (toPureVerifyParams p) refClaim ∨
    RoleTableBytesCollision (toPureVerifyParams p)
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).bindingAddr
      refRoleBytes ∨
    ConstBytesCollision (toPureVerifyParams p) (byteArrayOfByteList (serWProjConstant 7 idx none
      (digestWordsOfAddress (_root_.Address.blake3Pure refBlockBytes)))) ∨
    ConstBytesCollision (toPureVerifyParams p) refBlockBytes :=
  verify_check_no_False_mutMember_anyAdvice_VSet hΩ hConc.2.2.2.2.1
    (paramsByteListOk_toPureVerifyParams p) hRef hKind hSC hRoleHash hRoleParse hTarget hFalse

/-- **Compiled-circuit `IxVMKernelConclusion` `CheckEnv` `no-False` bridge for ANY mutual definition
member (`VSet.{u}`, arbitrary `idx`, arbitrary `p.advice`, automatic `ParamsByteListOk`).** -/
theorem ixvmC_conclusion_checkEnv_no_False_mutMember_VSet (hΩ : VSet.OmegaUniverses.{u})
    {p : IxCC.AiurBackend.ParamsEntry.VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 : G}
    {refClaim refRoleBytes refBlockBytes : ByteArray}
    {rt : WRoleTable} {idx : Nat} {falseAddr : DigestWords}
    (hRef : digestWordsOfAddress (_root_.Address.blake3Pure refClaim) =
      goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7)
    (hConc : @IxVMKernelConclusion.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) p
      (goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7))
    (hKind : (parseClaimHeader (byteListOfByteArray refClaim)).kind = .checkEnv)
    (hSC : ClaimBytesSelfContained (byteListOfByteArray refClaim))
    (hRoleHash : digestWordsOfAddress (_root_.Address.blake3Pure refRoleBytes) =
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).bindingAddr)
    (hRoleParse : parseWRoleTableExact (byteListOfByteArray refRoleBytes) = some rt)
    (hSeedMem : ∀ seeds,
      AuthATreeIn (toPureVerifyParams p)
        (parseAddrWords (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).rest).addr
        seeds →
      blake3PureWords (serWProjConstant 7 idx none
          (digestWordsOfAddress (_root_.Address.blake3Pure refBlockBytes))) ∈ seeds ∨
      digestWordsOfAddress (_root_.Address.blake3Pure refBlockBytes) ∈ seeds)
    (hFalse : IsRefFalseMutMemberFull rt refBlockBytes idx falseAddr) :
    ClaimBytesCollision (toPureVerifyParams p) refClaim ∨
    RoleTableBytesCollision (toPureVerifyParams p)
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).bindingAddr
      refRoleBytes ∨
    ConstBytesCollision (toPureVerifyParams p) (byteArrayOfByteList (serWProjConstant 7 idx none
      (digestWordsOfAddress (_root_.Address.blake3Pure refBlockBytes)))) ∨
    ConstBytesCollision (toPureVerifyParams p) refBlockBytes :=
  verify_checkEnv_no_False_mutMember_anyAdvice_VSet hΩ hConc.2.2.2.2.1
    (paramsByteListOk_toPureVerifyParams p) hRef hKind hSC hRoleHash hRoleParse hSeedMem hFalse

/-- **Compiled-circuit two-run `Binding + Check` `no-False` bridge for ANY mutual definition
member (`VSet.{u}`, arbitrary `idx`, arbitrary `pB.advice` & `pT.advice`).** -/
theorem ixvmC_conclusion_binding_and_check_no_False_mutMember_VSet (hΩ : VSet.OmegaUniverses.{u})
    {pB pT : IxCC.AiurBackend.ParamsEntry.VerifyParams}
    {dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 : G}
    {dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 : G}
    {refClaimB refClaimT refRoleBytes refBlockBytes : ByteArray}
    {rt : WRoleTable} {idx : Nat} {falseAddr : DigestWords}
    (hRefB : digestWordsOfAddress (_root_.Address.blake3Pure refClaimB) =
      goldilocksDigestWords dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7)
    (hConcB : @IxVMKernelConclusion.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) pB
      (goldilocksDigestWords dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7))
    (hKindB : (parseClaimHeader (byteListOfByteArray refClaimB)).kind = .binding)
    (hRefT : digestWordsOfAddress (_root_.Address.blake3Pure refClaimT) =
      goldilocksDigestWords dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7)
    (hConcT : @IxVMKernelConclusion.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) pT
      (goldilocksDigestWords dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7))
    (hKindT : (parseClaimHeader (byteListOfByteArray refClaimT)).kind = .check)
    (hSC : ClaimBytesSelfContained (byteListOfByteArray refClaimT))
    (hBindEq :
      (parseAddrWords (parseAddrWords (parseClaimHeader (byteListOfByteArray refClaimB)).rest).rest).addr =
        (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaimT)).rest).bindingAddr)
    (hRoleHash : digestWordsOfAddress (_root_.Address.blake3Pure refRoleBytes) =
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaimT)).rest).bindingAddr)
    (hRoleParse : parseWRoleTableExact (byteListOfByteArray refRoleBytes) = some rt)
    (hTarget :
      (parseAddrWords (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaimT)).rest).rest).addr =
        blake3PureWords (serWProjConstant 7 idx none
          (digestWordsOfAddress (_root_.Address.blake3Pure refBlockBytes))) ∨
      (parseAddrWords (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaimT)).rest).rest).addr =
        digestWordsOfAddress (_root_.Address.blake3Pure refBlockBytes))
    (hFalse : IsRefFalseMutMemberFull rt refBlockBytes idx falseAddr) :
    let bindAddr :=
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaimT)).rest).bindingAddr
    (ClaimBytesCollision (toPureVerifyParams pB) refClaimB ∨
     RoleTableBytesCollision (toPureVerifyParams pB) bindAddr refRoleBytes ∨
     (allRolesBoundB rt = true ∧
      PrimEqnsBridge.AllEqnsBound rt ∧
      ∃ envB : Env .anon,
        PrimEqnsBridge.BindingRoleShapes envB ∧
        Ix.Kernel.Binding.PrimEqnEnv envB ∧
        Ix.Kernel.Binding.PrimEqnEnv envB.eraseThmVals ∧
        (∀ pe : PrimEnable, PrimEnableValid pe envB ∧ PrimEnableValidND pe envB) ∧
        (∀ X : Env .anon, EnvExt envB X → ∀ pe : PrimEnable, PrimEnableValid pe X) ∧
        (∀ X : Env .anon, EnvExtThmBlind envB X →
          ∀ pe : PrimEnable, PrimEnableValid pe X ∧ PrimEnableValidND pe X) ∧
        Nonempty (@Ix.Kernel.Model .anon VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) envB) ∧
        Ix.Kernel.Consistent envB)) ∧
    (ClaimBytesCollision (toPureVerifyParams pT) refClaimT ∨
     RoleTableBytesCollision (toPureVerifyParams pT) bindAddr refRoleBytes ∨
     ConstBytesCollision (toPureVerifyParams pT) (byteArrayOfByteList (serWProjConstant 7 idx none
       (digestWordsOfAddress (_root_.Address.blake3Pure refBlockBytes)))) ∨
     ConstBytesCollision (toPureVerifyParams pT) refBlockBytes) :=
  verify_binding_and_check_no_False_mutMember_anyAdvice_VSet hΩ
    (paramsByteListOk_toPureVerifyParams pB) (paramsByteListOk_toPureVerifyParams pT)
    hConcB.2.2.2.2.1 hRefB hKindB hConcT.2.2.2.2.1 hRefT hKindT hSC hBindEq
    hRoleHash hRoleParse hTarget hFalse

/-- **Compiled-circuit two-run `Binding + CheckEnv` `no-False` bridge for ANY mutual definition
member (`VSet.{u}`, arbitrary `idx`, arbitrary `pB.advice` & `pT.advice`).** -/
theorem ixvmC_conclusion_binding_and_checkEnv_no_False_mutMember_VSet (hΩ : VSet.OmegaUniverses.{u})
    {pB pT : IxCC.AiurBackend.ParamsEntry.VerifyParams}
    {dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 : G}
    {dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 : G}
    {refClaimB refClaimT refRoleBytes refBlockBytes : ByteArray}
    {rt : WRoleTable} {idx : Nat} {falseAddr : DigestWords}
    (hRefB : digestWordsOfAddress (_root_.Address.blake3Pure refClaimB) =
      goldilocksDigestWords dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7)
    (hConcB : @IxVMKernelConclusion.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) pB
      (goldilocksDigestWords dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7))
    (hKindB : (parseClaimHeader (byteListOfByteArray refClaimB)).kind = .binding)
    (hRefT : digestWordsOfAddress (_root_.Address.blake3Pure refClaimT) =
      goldilocksDigestWords dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7)
    (hConcT : @IxVMKernelConclusion.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) pT
      (goldilocksDigestWords dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7))
    (hKindT : (parseClaimHeader (byteListOfByteArray refClaimT)).kind = .checkEnv)
    (hSC : ClaimBytesSelfContained (byteListOfByteArray refClaimT))
    (hBindEq :
      (parseAddrWords (parseAddrWords (parseClaimHeader (byteListOfByteArray refClaimB)).rest).rest).addr =
        (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaimT)).rest).bindingAddr)
    (hRoleHash : digestWordsOfAddress (_root_.Address.blake3Pure refRoleBytes) =
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaimT)).rest).bindingAddr)
    (hRoleParse : parseWRoleTableExact (byteListOfByteArray refRoleBytes) = some rt)
    (hSeedMem : ∀ seeds,
      AuthATreeIn (toPureVerifyParams pT)
        (parseAddrWords (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaimT)).rest).rest).addr
        seeds →
      blake3PureWords (serWProjConstant 7 idx none
          (digestWordsOfAddress (_root_.Address.blake3Pure refBlockBytes))) ∈ seeds ∨
      digestWordsOfAddress (_root_.Address.blake3Pure refBlockBytes) ∈ seeds)
    (hFalse : IsRefFalseMutMemberFull rt refBlockBytes idx falseAddr) :
    let bindAddr :=
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaimT)).rest).bindingAddr
    (ClaimBytesCollision (toPureVerifyParams pB) refClaimB ∨
     RoleTableBytesCollision (toPureVerifyParams pB) bindAddr refRoleBytes ∨
     (allRolesBoundB rt = true ∧
      PrimEqnsBridge.AllEqnsBound rt ∧
      ∃ envB : Env .anon,
        PrimEqnsBridge.BindingRoleShapes envB ∧
        Ix.Kernel.Binding.PrimEqnEnv envB ∧
        Ix.Kernel.Binding.PrimEqnEnv envB.eraseThmVals ∧
        (∀ pe : PrimEnable, PrimEnableValid pe envB ∧ PrimEnableValidND pe envB) ∧
        (∀ X : Env .anon, EnvExt envB X → ∀ pe : PrimEnable, PrimEnableValid pe X) ∧
        (∀ X : Env .anon, EnvExtThmBlind envB X →
          ∀ pe : PrimEnable, PrimEnableValid pe X ∧ PrimEnableValidND pe X) ∧
        Nonempty (@Ix.Kernel.Model .anon VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) envB) ∧
        Ix.Kernel.Consistent envB)) ∧
    (ClaimBytesCollision (toPureVerifyParams pT) refClaimT ∨
     RoleTableBytesCollision (toPureVerifyParams pT) bindAddr refRoleBytes ∨
     ConstBytesCollision (toPureVerifyParams pT) (byteArrayOfByteList (serWProjConstant 7 idx none
       (digestWordsOfAddress (_root_.Address.blake3Pure refBlockBytes)))) ∨
     ConstBytesCollision (toPureVerifyParams pT) refBlockBytes) :=
  verify_binding_and_checkEnv_no_False_mutMember_anyAdvice_VSet hΩ
    (paramsByteListOk_toPureVerifyParams pB) (paramsByteListOk_toPureVerifyParams pT)
    hConcB.2.2.2.2.1 hRefB hKindB hConcT.2.2.2.2.1 hRefT hKindT hSC hBindEq
    hRoleHash hRoleParse hSeedMem hFalse

end ConcreteVSet

/-! ## Section 12: Axiom fences for full mutual-block provenance and unrestricted `no-False` capstones -/

/-- info: 'IxCCAiur.IxVM.MutualMemberSemantics.prependTagN0_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prependTagN0_inj

/-- info: 'IxCCAiur.IxVM.MutualMemberSemantics.serWProjConstant_inj_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms serWProjConstant_inj_none

/-- info: 'IxCCAiur.IxVM.MutualMemberSemantics.serWProjConstant_inj_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms serWProjConstant_inj_some

/-- info: 'IxCCAiur.IxVM.MutualMemberSemantics.mutsDefnMember_keptIn_of_origin_runHashed_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mutsDefnMember_keptIn_of_origin_runHashed_full

/-- info: 'IxCCAiur.IxVM.MutualMemberSemantics.runCertifiedKernelTrie_keptIn_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms runCertifiedKernelTrie_keptIn_full

/-- info: 'IxCCAiur.IxVM.MutualMemberSemantics.buildDeclsFromLoaded_decl_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms buildDeclsFromLoaded_decl_full

/-- info: 'IxCCAiur.IxVM.MutualMemberSemantics.verify_check_selfContained_semantic_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_check_selfContained_semantic_full

/-- info: 'IxCCAiur.IxVM.MutualMemberSemantics.verify_checkEnv_selfContained_semantic_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_checkEnv_selfContained_semantic_full

/-- info: 'IxCCAiur.IxVM.MutualMemberSemantics.mutsIndFormer_keptIn_of_origin_runHashed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mutsIndFormer_keptIn_of_origin_runHashed

/-- info: 'IxCCAiur.IxVM.MutualMemberSemantics.mutsIndCtor_keptIn_of_origin_runHashed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mutsIndCtor_keptIn_of_origin_runHashed

/-- info: 'IxCCAiur.IxVM.MutualMemberSemantics.mutsIndRec_keptIn_of_origin_runHashed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mutsIndRec_keptIn_of_origin_runHashed

/-- info: 'IxCCAiur.IxVM.MutualMemberSemantics.verify_check_no_False_mutMember_full_runHashed_anyAdvice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_check_no_False_mutMember_full_runHashed_anyAdvice

/-- info: 'IxCCAiur.IxVM.MutualMemberSemantics.verify_checkEnv_no_False_mutMember_full_runHashed_anyAdvice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_checkEnv_no_False_mutMember_full_runHashed_anyAdvice

/-- info: 'IxCCAiur.IxVM.MutualMemberSemantics.verify_check_no_False_mutMember_anyAdvice_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_check_no_False_mutMember_anyAdvice_VSet

/-- info: 'IxCCAiur.IxVM.MutualMemberSemantics.verify_checkEnv_no_False_mutMember_anyAdvice_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_checkEnv_no_False_mutMember_anyAdvice_VSet

/-- info: 'IxCCAiur.IxVM.MutualMemberSemantics.ixvmC_conclusion_check_no_False_mutMember_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmC_conclusion_check_no_False_mutMember_VSet

/-- info: 'IxCCAiur.IxVM.MutualMemberSemantics.ixvmC_conclusion_checkEnv_no_False_mutMember_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmC_conclusion_checkEnv_no_False_mutMember_VSet

/-- info: 'IxCCAiur.IxVM.MutualMemberSemantics.ixvmC_conclusion_binding_and_check_no_False_mutMember_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmC_conclusion_binding_and_check_no_False_mutMember_VSet

/-- info: 'IxCCAiur.IxVM.MutualMemberSemantics.ixvmC_conclusion_binding_and_checkEnv_no_False_mutMember_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmC_conclusion_binding_and_checkEnv_no_False_mutMember_VSet

end IxCCAiur.IxVM.MutualMemberSemantics

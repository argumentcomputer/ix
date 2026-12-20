import IxCCAiur.IxVM.PureVerify
import IxCK.Kernel.Audit.Axioms

/-! # Authentication of the reverse recursor index

A successful lookup identifies two actual constant frames, the recursor record
and the inductive projection in its type. Both hashes and the projection's block
are checked. The collector must also check the other recursors in the record.
-/

namespace IxCCAiur.IxVM.RecursorIndex

open Wire IxonWire ClaimVerify

private theorem flag13 {tail : ByteList} {tag : Nat}
    {acc : WConstRefs} {fuel : Nat} {info : WConstInfo}
    (hok : (parseWConstFlag13 fuel tag acc tail).ok = true)
    (hinfo : (parseWConstFlag13 fuel tag acc tail).val = info)
    (hkind : (∃ r, info = .recr r) ∨ (∃ r rest, info = .muts (.recr r :: rest))) :
    tag = 1 := by
  generalize he : parseWConstFlag13 fuel tag acc tail = p at hok hinfo
  unfold parseWConstFlag13 at he
  split at he
  all_goals first
    | rfl
    | repeat' first | contradiction | dsimp only at he | split at he
  all_goals
    cases he
    solve | cases hok | rcases hkind with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> cases hinfo

private theorem mutTag {tail : ByteList} {n : Nat}
    {acc : WConstRefs} {fuel : Nat} {r : WRec} {rest : List WMutConst}
    (hok : (parseWMutConsts fuel acc n tail).ok = true)
    (hinfo : (parseWMutConsts fuel acc n tail).vals = .recr r :: rest) :
    ∃ tl, tail = .cons 2 tl := by
  generalize he : parseWMutConsts fuel acc n tail = p at hok hinfo
  cases n with
  | zero => cases he; cases hinfo
  | succ n =>
    cases tail with
    | nil => cases he; cases hok
    | cons t tl =>
      simp only [parseWMutConsts, parseWMutConstsAux, parseU8] at he
      split at he
      all_goals first
        | exact ⟨_, rfl⟩
        | repeat' first | contradiction | dsimp only at he | split at he
      all_goals
        cases he
        solve | cases hok | cases hinfo

/-- The cheap header test includes every standalone and mutual recursor record
that can supply a projection, including nested and auxiliary recursors. -/
theorem candidate_of_parse {raw : ByteList} {pc : ParsedWConst} {proj : DigestWords}
    (h : parseWConstantWithRefs raw = some pc)
    (hp : recursorRecordProjection? pc.c = some proj) :
    recursorCandidate raw = true := by
  have hkind : (∃ r, pc.c.info = .recr r) ∨ (∃ r rest, pc.c.info = .muts (.recr r :: rest)) := by
    unfold recursorRecordProjection? at hp
    split at hp
    · exact Or.inl ⟨_, ‹_›⟩
    · exact Or.inr ⟨_, _, ‹_›⟩
    · contradiction
  have hh : (parseWConstInfo wireParseFuel emptyWConstRefs raw).ok = true ∧
      (parseWConstInfo wireParseFuel emptyWConstRefs raw).val = pc.c.info := by
    unfold parseWConstantWithRefs at h
    dsimp only at h
    repeat' first | contradiction | split at h
    cases h
    exact ⟨‹_›, rfl⟩
  generalize htag : parseWConstInfo wireParseFuel emptyWConstRefs raw = p at hh
  obtain ⟨hok, hinfo⟩ := hh
  unfold parseWConstInfo at htag
  unfold recursorCandidate
  dsimp only at htag ⊢
  split at htag
  · cases htag; cases hok
  rename_i hvalid
  rw [hvalid]
  split at htag
  · rename_i h12
    rw [h12]
    split at htag
    · cases htag
      rcases hkind with ⟨r, hr⟩ | ⟨r, rest, hr⟩
      · cases hinfo.trans hr
      obtain ⟨tl, ht⟩ := mutTag ‹_› (WConstInfo.muts.inj (hinfo.trans hr))
      rw [ht]; rfl
    · cases htag; cases hok
  · rename_i h13
    rw [h13]
    cases htag
    rw [flag13 hok hinfo hkind]; rfl
  · cases htag; cases hok

private def BucketAll (P : DigestWords → DigestWords → Prop) : AddrDigestBucket → Prop
  | .nil => True
  | .cons k v xs => P k v ∧ BucketAll P xs

private def All (P : DigestWords → DigestWords → Prop) : AddrDigestTrie → Prop
  | .empty => True
  | .leaf k v => P k v
  | .bucket xs => BucketAll P xs
  | .branch a b c d => All P a ∧ All P b ∧ All P c ∧ All P d

variable {P : DigestWords → DigestWords → Prop} {k v : DigestWords}

private theorem bucketInsert {xs : AddrDigestBucket} (h : BucketAll P xs) (hv : P k v) :
    BucketAll P (addrDigestBucketInsert k v xs) := by
  induction xs with
  | nil => exact ⟨hv, trivial⟩
  | cons a b xs ih =>
    unfold addrDigestBucketInsert
    split
    · exact ⟨(digestWordsEq_eq_true ‹_›).symm ▸ hv, h.2⟩
    · exact ⟨h.1, ih h.2⟩

private theorem bucketLookup {xs : AddrDigestBucket} (h : BucketAll P xs)
    (he : addrDigestBucketLookup k xs = some v) : P k v := by
  induction xs with
  | nil => exact nomatch he
  | cons a b xs ih =>
    unfold addrDigestBucketLookup at he
    split at he
    · cases he; exact digestWordsEq_eq_true ‹_› ▸ h.1
    · exact ih h.2 he

private theorem lookupAux {t : AddrDigestTrie} {radix : SplitRadix6} {depth : Nat}
    (h : All P t) (he : addrDigestLookupAux k radix depth t = some v) : P k v := by
  induction t generalizing depth with
  | empty => exact nomatch he
  | leaf a b =>
    unfold addrDigestLookupAux at he
    split at he
    · cases he; exact digestWordsEq_eq_true ‹_› ▸ h
    · exact nomatch he
  | bucket xs => exact bucketLookup h he
  | branch a b c d iha ihb ihc ihd =>
    unfold addrDigestLookupAux at he
    split at he
    · exact iha h.1 he
    · exact ihb h.2.1 he
    · exact ihc h.2.2.1 he
    · exact ihd h.2.2.2 he

private theorem lookup {t : AddrDigestTrie} (h : All P t)
    (he : addrDigestLookup t k = some v) : P k v := by
  apply lookupAux (radix := splitRadix6Fast k.w0) (depth := 0) h
  cases t <;> exact he

private theorem insertAux {t : AddrDigestTrie} (h : All P t) (hv : P k v)
    (radix : SplitRadix6) (rem depth : Nat) :
    All P (addrDigestInsertAux k v radix rem depth t) := by
  induction rem generalizing depth t with
  | zero =>
    cases t with
    | empty => exact hv
    | leaf a b =>
      simp only [addrDigestInsertAux]
      split
      · exact (digestWordsEq_eq_true ‹_›).symm ▸ hv
      · exact ⟨hv, h, trivial⟩
    | bucket _ => exact bucketInsert h hv
    | branch _ _ _ _ => exact h
  | succ rem ih =>
    cases t with
    | empty => exact hv
    | bucket _ => exact bucketInsert h hv
    | leaf a b =>
      simp only [addrDigestInsertAux]
      split
      · exact (digestWordsEq_eq_true ‹_›).symm ▸ hv
      · cases quadAt (splitRadix6Fast a.w0) depth <;> cases quadAt radix depth <;>
          dsimp only [All] <;> repeat' first | exact h | exact trivial | apply ih | constructor
    | branch a b c d =>
      simp only [addrDigestInsertAux]
      split
      · exact ⟨ih h.1 _, h.2⟩
      · exact ⟨h.1, ih h.2.1 _, h.2.2⟩
      · exact ⟨h.1, h.2.1, ih h.2.2.1 _, h.2.2.2⟩
      · exact ⟨h.1, h.2.1, h.2.2.1, ih h.2.2.2 _⟩

private theorem insert {t : AddrDigestTrie} (h : All P t) (hv : P k v) :
    All P (addrDigestInsert t k v) := by
  cases t with
  | empty => exact hv
  | _ => exact insertAux h hv (splitRadix6Fast k.w0) 6 0

private theorem indexed (consts : BlobTrie) (entries : List (DigestWords × ByteList))
    {t : AddrDigestTrie} (h : All (fun b r => recursorOwner? consts r = some b) t) :
    All (fun b r => recursorOwner? consts r = some b) (indexRecursors consts t entries) := by
  induction entries generalizing t with
  | nil => exact h
  | cons kv entries ih =>
    rcases kv with ⟨a, raw⟩
    rw [indexRecursors]
    apply ih
    unfold indexRecursor
    repeat' first | exact h | exact insert h ‹_› | split

/-- Both records named by this edge are present, authenticated and parsed in the
same constant table as the execution. -/
def Authenticated (p : VerifyParams) (block recAddr : DigestWords) : Prop :=
  ∃ raw pc proj bytes pp idx,
    (recAddr, raw) ∈ p.consts ∧ blake3PureWords raw = recAddr ∧
    p.index.readConst recAddr = some raw ∧ parseWConstantWithRefs raw = some pc ∧
    wConstIsUnsafe pc.c = false ∧ recursorRecordProjection? pc.c = some proj ∧
    (proj, bytes) ∈ p.consts ∧ blake3PureWords bytes = proj ∧
    p.index.readConst proj = some bytes ∧ parseWConstantWithRefs bytes = some pp ∧
    pp.c.info = .iPrj idx block

theorem authenticated {p : VerifyParams} {block recAddr : DigestWords}
    (h : addrDigestLookup p.index.recursors block = some recAddr) :
    Authenticated p block recAddr := by
  have ho : recursorOwner? p.index.consts recAddr = some block :=
    lookup (indexed p.index.consts p.consts (t := .empty) trivial) h
  unfold recursorOwner? at ho
  repeat' first | contradiction | split at ho
  cases ho
  rename_i _ raw hr _ pc hp _ hs _ proj hproj _ bytes hb _ pp hpp _ idx hi
  have hr' := readAuth_sound hr
  have hb' := readAuth_sound hb
  exact ⟨raw, pc, proj, bytes, pp, idx, index_consts_mem hr'.1, hr'.2, hr, hp, hs, hproj,
    index_consts_mem hb'.1, hb'.2, hb, hpp, hi⟩

/-- Successful installation of any owned inductive block selects a non-assumed
recursor record. The loaded record passes the family check and supplies the
worklist for the continuation. -/
theorem load_authenticated {p : VerifyParams} {rt : WRoleTable} {block : DigestWords}
    {st : LoadedEnv} {asmSet : AddrNatTrie} {lc : LoadedConst} {ms : List WMutConst}
    (hl : constTrieLookup st.consts block = some lc) (hi : lc.c.info = .muts ms)
    (hind : mutsHasIndc ms = true)
    (hok : (loadFamilyRecursorsStore p.index rt block st asmSet).ok = true) :
    ∃ addr recC st' deps cs,
      Authenticated p block addr ∧ addrSetContains asmSet addr = false ∧
      loadRecBlockStore p.index rt addr st = some (recC, st', deps) ∧
      recBlockEliminatesStore p.index st'.consts recC block = some cs ∧
      loadFamilyRecursorsStore p.index rt block st asmSet =
        ⟨true, { st' with recursorBlocks := addrDigestInsert st'.recursorBlocks block addr },
          mkWorkItems false deps⟩ := by
  simp only [loadFamilyRecursorsStore, hl, hi, hind] at hok ⊢
  cases hm : (wMutConstsNoDefn ms && !mutsHasRecr ms) <;> simp only [hm] at hok ⊢
  · contradiction
  cases hr : addrDigestLookup p.index.recursors block with
  | none => simp [hr] at hok
  | some addr =>
    have ha : addrSetContains asmSet addr = false := by
      cases h : addrSetContains asmSet addr with
      | false => rfl
      | true =>
        cases asmSet <;> simp [hr, h, addrNatTrieIsEmpty] at hok
        contradiction
    simp only [hr] at hok ⊢
    split at hok
    · contradiction
    cases hb : loadRecBlockStore p.index rt addr st with
    | none => simp [hb] at hok
    | some res =>
      obtain ⟨recC, st', deps⟩ := res
      simp only [hb] at hok ⊢
      cases he : recBlockEliminatesStore p.index st'.consts recC block with
      | none => simp [he] at hok
      | some cs => exact ⟨addr, recC, st', deps, cs, authenticated hr, ha, hb, he, rfl⟩

end IxCCAiur.IxVM.RecursorIndex

#guard_kernel_axioms IxCCAiur.IxVM.verify_advice_irrelevant [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxCCAiur.IxVM.RecursorIndex.candidate_of_parse [propext]
#guard_kernel_axioms IxCCAiur.IxVM.RecursorIndex.authenticated [propext]
#guard_kernel_axioms IxCCAiur.IxVM.RecursorIndex.load_authenticated [propext, Quot.sound]

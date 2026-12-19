import IxCC.Recheck.Codec.Prim
import IxCC.Own.Plain.Certificate

/-! # Binary codec for the ownership certificate

The on-disk form of `Own.Plain.Certificate.Proposal`, the typed ownership certificate of the
plain-RC routes, built from the primitives of `Codec/Prim.lean`. Sums are a one-byte tag then the
fields in declaration order; an optional is `putOption`; a list of steps, fields, flags or
alternatives is `putList`; a function-map trie (`SkelMap`, `Src.NatMap`) is a leaf byte `0` or a
node byte `1`, the node's optional value, then its `zero` and `one` subtries.

The recursive decoders (`getSkel`, `getSkelMap`, `getNatMap`) spend one unit of fuel per level
of nesting, and `Proposal.decode` gives them `Certificate.maxDepth`, which bounds the native stack
the decoder uses whatever the input. Admission spends at least as much: `bodyMap?` starts from
`maxDepth` and `code?` spends one unit per level where `getSkel` does, and one more per
alternative and default; so the bound refuses no proposal admission accepts. The decoders refuse
truncation, trailing bytes (`decodeAll`), an out-of-range tag, a non-shortest natural, a natural
or count at or above `natBound`, and nesting past the fuel.

`decode_encode` is the round trip for every proposal whose naturals and list lengths are below
`natBound` and whose nesting is within `maxDepth` (`Proposal.fits`). The checker never depends on
this codec: what decodes is what is checked (`bodyMap?` and the admissions run on the decoded
proposal). -/

set_option autoImplicit false

namespace IxCC.Recheck.Codec.Own

open IxCC.Own.Plain (Action BorrowSigs UniqSigs)
open IxCC.Own.Plain.Certificate (Format Step Skel SkelMap Proposal)

/-! ## Encoding -/

def putAction : Action → List UInt8
  | .inc x n => 0 :: putNat x ++ putNat n
  | .dec x => 1 :: putNat x

def putFields (fs : List (Option Nat)) : List UInt8 := putList (putOption putNat) fs

def putStep : Step → List UInt8
  | .act a => 0 :: putAction a
  | .bind => [1]
  | .reset s x ci fs u => 2 :: putNat s ++ putNat x ++ putNat ci ++ putFields fs ++ putBool u
  | .reuse s u => 3 :: putNat s ++ putBool u
  | .dropSlot s => 4 :: putNat s
  | .ensureUnique => [5]

mutual
def putSkel : Skel → List UInt8
  | .seq steps rest => 0 :: putList putStep steps ++ putSkel rest
  | .act a k => 1 :: putAction a ++ putSkel k
  | .bind k => 2 :: putSkel k
  | .reset s x ci fs u k => 3 :: putNat s ++ putNat x ++ putNat ci ++ putFields fs ++ putBool u ++ putSkel k
  | .reuse s u k => 4 :: putNat s ++ putBool u ++ putSkel k
  | .dropSlot s k => 5 :: putNat s ++ putSkel k
  | .ensureUnique k => 6 :: putSkel k
  | .join captured body k => 7 :: putList putNat captured ++ putSkel body ++ putSkel k
  | .jump => [8]
  | .case alts dflt => 9 :: putNat alts.length ++ putSkels alts ++ putOptSkel dflt
  | .ret => [10]
  | .tail => [11]
  | .trap => [12]

def putSkels : List Skel → List UInt8
  | [] => []
  | s :: ss => putSkel s ++ putSkels ss

def putOptSkel : Option Skel → List UInt8
  | none => [0]
  | some s => 1 :: putSkel s
end

def putSkelMap : SkelMap → List UInt8
  | .leaf => [0]
  | .node v z o => 1 :: putOptSkel v ++ putSkelMap z ++ putSkelMap o

def putNatMap {α : Type} (f : α → List UInt8) : Src.NatMap α → List UInt8
  | .leaf => [0]
  | .node v z o => 1 :: putOption f v ++ putNatMap f z ++ putNatMap f o

def putFormat : Format → List UInt8
  | .v1 => [0]
  | .v2 => [1]
  | .v3 => [2]
  | .natCells => [3]

def putFlags (bs : List Bool) : List UInt8 := putList putBool bs

def putUniq (u : List Bool × Bool) : List UInt8 := putPair putFlags putBool u

def putProposal (p : Proposal) : List UInt8 :=
  putFormat p.format ++ putSkelMap p.bodies ++ putNatMap putFlags p.borrows ++
    putNatMap putUniq p.uniqs

/-! ## Decoding -/

def getAction : Dec Action
  | 0 :: bs => do
    let (x, bs) ← getNat bs
    let (n, bs) ← getNat bs
    pure (.inc x n, bs)
  | 1 :: bs => do
    let (x, bs) ← getNat bs
    pure (.dec x, bs)
  | _ => none

def getFields : Dec (List (Option Nat)) := getList (getOption getNat)

def getStep : Dec Step
  | 0 :: bs => do
    let (a, bs) ← getAction bs
    pure (.act a, bs)
  | 1 :: bs => some (.bind, bs)
  | 2 :: bs => do
    let (s, bs) ← getNat bs
    let (x, bs) ← getNat bs
    let (ci, bs) ← getNat bs
    let (fs, bs) ← getFields bs
    let (u, bs) ← getBool bs
    pure (.reset s x ci fs u, bs)
  | 3 :: bs => do
    let (s, bs) ← getNat bs
    let (u, bs) ← getBool bs
    pure (.reuse s u, bs)
  | 4 :: bs => do
    let (s, bs) ← getNat bs
    pure (.dropSlot s, bs)
  | 5 :: bs => some (.ensureUnique, bs)
  | _ => none

/-- A skeleton, at most `fuel` nodes deep. -/
def getSkel : Nat → Dec Skel
  | 0, _ => none
  | _ + 1, [] => none
  | fuel + 1, tag :: bs =>
    match tag with
    | 0 => do
      let (steps, bs) ← getList getStep bs
      let (rest, bs) ← getSkel fuel bs
      pure (.seq steps rest, bs)
    | 1 => do
      let (a, bs) ← getAction bs
      let (k, bs) ← getSkel fuel bs
      pure (.act a k, bs)
    | 2 => do
      let (k, bs) ← getSkel fuel bs
      pure (.bind k, bs)
    | 3 => do
      let (s, bs) ← getNat bs
      let (x, bs) ← getNat bs
      let (ci, bs) ← getNat bs
      let (fs, bs) ← getFields bs
      let (u, bs) ← getBool bs
      let (k, bs) ← getSkel fuel bs
      pure (.reset s x ci fs u k, bs)
    | 4 => do
      let (s, bs) ← getNat bs
      let (u, bs) ← getBool bs
      let (k, bs) ← getSkel fuel bs
      pure (.reuse s u k, bs)
    | 5 => do
      let (s, bs) ← getNat bs
      let (k, bs) ← getSkel fuel bs
      pure (.dropSlot s k, bs)
    | 6 => do
      let (k, bs) ← getSkel fuel bs
      pure (.ensureUnique k, bs)
    | 7 => do
      let (captured, bs) ← getList getNat bs
      let (body, bs) ← getSkel fuel bs
      let (k, bs) ← getSkel fuel bs
      pure (.join captured body k, bs)
    | 8 => some (.jump, bs)
    | 9 => do
      let (alts, bs) ← getList (getSkel fuel) bs
      let (dflt, bs) ← getOption (getSkel fuel) bs
      pure (.case alts dflt, bs)
    | 10 => some (.ret, bs)
    | 11 => some (.tail, bs)
    | 12 => some (.trap, bs)
    | _ => none

def getSkelMap : Nat → Dec SkelMap
  | 0, _ => none
  | _ + 1, 0 :: bs => some (.leaf, bs)
  | fuel + 1, 1 :: bs => do
    let (v, bs) ← getOption (getSkel fuel) bs
    let (z, bs) ← getSkelMap fuel bs
    let (o, bs) ← getSkelMap fuel bs
    pure (.node v z o, bs)
  | _ + 1, _ => none

def getNatMap {α : Type} (f : Dec α) : Nat → Dec (Src.NatMap α)
  | 0, _ => none
  | _ + 1, 0 :: bs => some (.leaf, bs)
  | fuel + 1, 1 :: bs => do
    let (v, bs) ← getOption f bs
    let (z, bs) ← getNatMap f fuel bs
    let (o, bs) ← getNatMap f fuel bs
    pure (.node v z o, bs)
  | _ + 1, _ => none

def getFormat : Dec Format
  | 0 :: bs => some (.v1, bs)
  | 1 :: bs => some (.v2, bs)
  | 2 :: bs => some (.v3, bs)
  | 3 :: bs => some (.natCells, bs)
  | _ => none

def getFlags : Dec (List Bool) := getList getBool

def getUniq : Dec (List Bool × Bool) := getPair getFlags getBool

/-- A proposal; each recursive part at most `fuel` levels deep. -/
def getProposal (fuel : Nat) : Dec Proposal := fun bs => do
  let (format, bs) ← getFormat bs
  let (bodies, bs) ← getSkelMap fuel bs
  let (borrows, bs) ← getNatMap getFlags fuel bs
  let (uniqs, bs) ← getNatMap getUniq fuel bs
  pure ({ format, bodies, borrows, uniqs }, bs)

def _root_.IxCC.Own.Plain.Certificate.Proposal.encode (p : Proposal) : ByteArray :=
  ⟨(putProposal p).toArray⟩

/-- Decode a whole ownership certificate, at most `Certificate.maxDepth` levels deep, refusing
trailing bytes. -/
def _root_.IxCC.Own.Plain.Certificate.Proposal.decode (bs : ByteArray) : Option Proposal :=
  decodeAll (getProposal IxCC.Own.Plain.Certificate.maxDepth) bs

/-! ## The bound of the round trip -/

def natFits (n : Nat) : Bool := decide (n < natBound)

def Action.fits : Action → Bool
  | .inc x n => natFits x && natFits n
  | .dec x => natFits x

def fieldsFit (fs : List (Option Nat)) : Bool :=
  natFits fs.length && fs.all fun o => o.all natFits

def Step.fits : Step → Bool
  | .act a => Action.fits a
  | .bind | .ensureUnique => true
  | .reset s x ci fs _ => natFits s && natFits x && natFits ci && fieldsFit fs
  | .reuse s _ => natFits s
  | .dropSlot s => natFits s

mutual
/-- Every natural and list length of a skeleton is below `natBound`. -/
def Skel.fits : Skel → Bool
  | .seq steps rest => natFits steps.length && steps.all Step.fits && Skel.fits rest
  | .act a k => Action.fits a && Skel.fits k
  | .bind k | .ensureUnique k => Skel.fits k
  | .reset s x ci fs _ k => natFits s && natFits x && natFits ci && fieldsFit fs && Skel.fits k
  | .reuse s _ k | .dropSlot s k => natFits s && Skel.fits k
  | .join captured body k =>
    natFits captured.length && captured.all natFits && Skel.fits body && Skel.fits k
  | .jump | .ret | .tail | .trap => true
  | .case alts dflt => natFits alts.length && Skel.skelsFit alts && Skel.optFits dflt

def Skel.skelsFit : List Skel → Bool
  | [] => true
  | s :: ss => Skel.fits s && Skel.skelsFit ss

def Skel.optFits : Option Skel → Bool
  | none => true
  | some s => Skel.fits s
end

def SkelMap.fits : SkelMap → Bool
  | .leaf => true
  | .node v z o => Skel.optFits v && SkelMap.fits z && SkelMap.fits o

def natMapFits {α : Type} (f : α → Bool) : Src.NatMap α → Bool
  | .leaf => true
  | .node v z o => v.all f && natMapFits f z && natMapFits f o

def flagsFit (bs : List Bool) : Bool := natFits bs.length

mutual
/-- The fuel `getSkel` spends reading a skeleton: one per level of nesting. -/
def Skel.depth : Skel → Nat
  | .seq _ k | .act _ k | .bind k | .reset _ _ _ _ _ k | .reuse _ _ k | .dropSlot _ k
  | .ensureUnique k => Skel.depth k + 1
  | .join _ body k => max (Skel.depth body) (Skel.depth k) + 1
  | .jump | .ret | .tail | .trap => 1
  | .case alts dflt => max (Skel.skelsDepth alts) (Skel.optDepth dflt) + 1

def Skel.skelsDepth : List Skel → Nat
  | [] => 0
  | s :: ss => max (Skel.depth s) (Skel.skelsDepth ss)

def Skel.optDepth : Option Skel → Nat
  | none => 0
  | some s => Skel.depth s
end

/-- The fuel `getSkelMap` spends reading a function map. -/
def SkelMap.depth : SkelMap → Nat
  | .leaf => 1
  | .node v z o => max (Skel.optDepth v) (max (SkelMap.depth z) (SkelMap.depth o)) + 1

/-- The fuel `getNatMap` spends reading a map. -/
def natMapDepth {α : Type} : Src.NatMap α → Nat
  | .leaf => 1
  | .node _ z o => max (natMapDepth z) (natMapDepth o) + 1

/-- Every natural and list length of a proposal is below `natBound` and its maps nest at most
`Certificate.maxDepth` levels: the proposals `decode_encode` covers. -/
def _root_.IxCC.Own.Plain.Certificate.Proposal.fits (p : Proposal) : Bool :=
  SkelMap.fits p.bodies && natMapFits flagsFit p.borrows && natMapFits (fun u => flagsFit u.1) p.uniqs &&
    decide (SkelMap.depth p.bodies ≤ IxCC.Own.Plain.Certificate.maxDepth) &&
    decide (natMapDepth p.borrows ≤ IxCC.Own.Plain.Certificate.maxDepth) &&
    decide (natMapDepth p.uniqs ≤ IxCC.Own.Plain.Certificate.maxDepth)

/-! ## Round trip -/

theorem getNat_fits {n : Nat} (h : natFits n = true) (r : List UInt8) :
    getNat (putNat n ++ r) = some (n, r) :=
  getNat_putNat n r (by simpa [natFits] using h)

theorem putNat_ne_nil (n : Nat) : putNat n ≠ [] := by
  unfold putNat; split <;> simp

theorem getAction_putAction {a : Action} (h : Action.fits a = true) (r : List UInt8) :
    getAction (putAction a ++ r) = some (a, r) := by
  cases a with
  | inc x n =>
    simp only [Action.fits, Bool.and_eq_true] at h
    simp [putAction, getAction, List.append_assoc, getNat_fits h.1, getNat_fits h.2]
  | dec x =>
    simp only [Action.fits] at h
    simp [putAction, getAction, getNat_fits h]

theorem getFields_putFields {fs : List (Option Nat)} (h : fieldsFit fs = true) (r : List UInt8) :
    getFields (putFields fs ++ r) = some (fs, r) := by
  simp only [fieldsFit, Bool.and_eq_true, List.all_eq_true] at h
  show getList (getOption getNat) (putList (putOption putNat) fs ++ r) = some (fs, r)
  exact getList_putList fs r (by simpa [natFits] using h.1) (fun o _ => by cases o <;> simp [putOption])
    (fun o ho r => getOption_putOption o r fun x hx r => getNat_fits (by
      have := h.2 o ho
      simp only [Option.all_eq_true] at this
      exact this x hx) r)

theorem getStep_putStep {s : Step} (h : Step.fits s = true) (r : List UInt8) :
    getStep (putStep s ++ r) = some (s, r) := by
  cases s with
  | act a =>
    simp only [Step.fits] at h
    simp [putStep, getStep, getAction_putAction h]
  | bind => rfl
  | reset s x ci fs u =>
    simp only [Step.fits, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hs, hx⟩, hci⟩, hfs⟩ := h
    simp [putStep, getStep, List.append_assoc, getNat_fits hs, getNat_fits hx, getNat_fits hci,
      getFields_putFields hfs, getBool_putBool]
  | reuse s u =>
    simp only [Step.fits] at h
    simp [putStep, getStep, List.append_assoc, getNat_fits h, getBool_putBool]
  | dropSlot s =>
    simp only [Step.fits] at h
    simp [putStep, getStep, getNat_fits h]
  | ensureUnique => rfl

theorem putStep_ne_nil (s : Step) : putStep s ≠ [] := by
  cases s <;> simp [putStep]

theorem putSkels_eq (ss : List Skel) : putSkels ss = ss.flatMap putSkel := by
  induction ss with
  | nil => rfl
  | cons s ss ih => simp [putSkels, ih]

theorem putSkel_ne_nil (s : Skel) : putSkel s ≠ [] := by
  cases s <;> simp [putSkel]

theorem putOptSkel_ne_nil (o : Option Skel) : putOptSkel o ≠ [] := by
  cases o <;> simp [putOptSkel]

theorem getStep_list {steps : List Step} (hlen : natFits steps.length = true)
    (h : steps.all Step.fits = true) (r : List UInt8) :
    getList getStep (putList putStep steps ++ r) = some (steps, r) := by
  simp only [List.all_eq_true] at h
  exact getList_putList steps r (by simpa [natFits] using hlen) (fun s _ => putStep_ne_nil s)
    (fun s hs r => getStep_putStep (h s hs) r)

theorem getNat_list {ns : List Nat} (hlen : natFits ns.length = true)
    (h : ns.all natFits = true) (r : List UInt8) :
    getList getNat (putList putNat ns ++ r) = some (ns, r) := by
  simp only [List.all_eq_true] at h
  exact getList_putList ns r (by simpa [natFits] using hlen) (fun n _ => putNat_ne_nil n)
    (fun n hn r => getNat_fits (h n hn) r)

theorem Skel.depth_pos (s : Skel) : 0 < Skel.depth s := by
  cases s <;> simp [Skel.depth]

mutual
/-- A skeleton round-trips with as much fuel as it nests. -/
theorem getSkel_putSkel : ∀ (s : Skel), Skel.fits s = true → ∀ (fuel : Nat) (r : List UInt8),
    Skel.depth s ≤ fuel → getSkel fuel (putSkel s ++ r) = some (s, r)
  | .seq steps rest, h, fuel + 1, r, hl => by
    simp only [Skel.fits, Bool.and_eq_true] at h
    have ih := getSkel_putSkel rest h.2 fuel r (by simp only [Skel.depth] at hl; omega)
    simp [putSkel, getSkel, List.append_assoc, getStep_list h.1.1 h.1.2, ih]
  | .act a k, h, fuel + 1, r, hl => by
    simp only [Skel.fits, Bool.and_eq_true] at h
    have ih := getSkel_putSkel k h.2 fuel r (by simp only [Skel.depth] at hl; omega)
    simp [putSkel, getSkel, List.append_assoc, getAction_putAction h.1, ih]
  | .bind k, h, fuel + 1, r, hl => by
    simp only [Skel.fits] at h
    have ih := getSkel_putSkel k h fuel r (by simp only [Skel.depth] at hl; omega)
    simp [putSkel, getSkel, ih]
  | .reset s x ci fs u k, h, fuel + 1, r, hl => by
    simp only [Skel.fits, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hs, hx⟩, hci⟩, hfs⟩, hk⟩ := h
    have ih := getSkel_putSkel k hk fuel r (by simp only [Skel.depth] at hl; omega)
    simp [putSkel, getSkel, List.append_assoc, getNat_fits hs, getNat_fits hx, getNat_fits hci,
      getFields_putFields hfs, getBool_putBool, ih]
  | .reuse s u k, h, fuel + 1, r, hl => by
    simp only [Skel.fits, Bool.and_eq_true] at h
    have ih := getSkel_putSkel k h.2 fuel r (by simp only [Skel.depth] at hl; omega)
    simp [putSkel, getSkel, List.append_assoc, getNat_fits h.1, getBool_putBool, ih]
  | .dropSlot s k, h, fuel + 1, r, hl => by
    simp only [Skel.fits, Bool.and_eq_true] at h
    have ih := getSkel_putSkel k h.2 fuel r (by simp only [Skel.depth] at hl; omega)
    simp [putSkel, getSkel, List.append_assoc, getNat_fits h.1, ih]
  | .ensureUnique k, h, fuel + 1, r, hl => by
    simp only [Skel.fits] at h
    have ih := getSkel_putSkel k h fuel r (by simp only [Skel.depth] at hl; omega)
    simp [putSkel, getSkel, ih]
  | .join captured body k, h, fuel + 1, r, hl => by
    simp only [Skel.fits, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hlen, hc⟩, hb⟩, hk⟩ := h
    have ihk := getSkel_putSkel k hk fuel r (by simp only [Skel.depth] at hl; omega)
    have ihb := getSkel_putSkel body hb fuel (putSkel k ++ r)
      (by simp only [Skel.depth] at hl; omega)
    simp [putSkel, getSkel, List.append_assoc, getNat_list hlen hc, ihb, ihk]
  | .jump, _, _ + 1, _, _ => rfl
  | .case alts dflt, h, fuel + 1, r, hl => by
    simp only [Skel.fits, Bool.and_eq_true] at h
    obtain ⟨⟨hlen, hs⟩, ho⟩ := h
    simp only [Skel.depth] at hl
    have hlist : getList (getSkel fuel) (putList putSkel alts ++ (putOptSkel dflt ++ r)) =
        some (alts, putOptSkel dflt ++ r) :=
      getList_putList alts _ (by simpa [natFits] using hlen) (fun s _ => putSkel_ne_nil s)
        (getSkels_putSkels alts hs fuel (by omega))
    have hopt := getOptSkel_putOptSkel dflt ho fuel r (by omega)
    simp only [putSkel, putList, putSkels_eq] at hlist ⊢
    simp only [List.cons_append, List.append_assoc] at hlist ⊢
    simp [getSkel, hlist, hopt]
  | .ret, _, _ + 1, _, _ => rfl
  | .tail, _, _ + 1, _, _ => rfl
  | .trap, _, _ + 1, _, _ => rfl
  | s, _, 0, _, hl => absurd hl (by have := Skel.depth_pos s; omega)

theorem getSkels_putSkels : ∀ (ss : List Skel), Skel.skelsFit ss = true → ∀ (fuel : Nat),
    Skel.skelsDepth ss ≤ fuel →
    ∀ s ∈ ss, ∀ (r : List UInt8), getSkel fuel (putSkel s ++ r) = some (s, r)
  | [], _, _, _, s, hs, _ => absurd hs (List.not_mem_nil)
  | t :: ts, h, fuel, hl, s, hs, r => by
    simp only [Skel.skelsFit, Bool.and_eq_true] at h
    simp only [Skel.skelsDepth] at hl
    have h1 := getSkel_putSkel t h.1 fuel r (by omega)
    have h2 := getSkels_putSkels ts h.2 fuel (by omega)
    rcases List.mem_cons.mp hs with rfl | hs
    · exact h1
    · exact h2 s hs r

theorem getOptSkel_putOptSkel : ∀ (o : Option Skel), Skel.optFits o = true → ∀ (fuel : Nat)
    (r : List UInt8), Skel.optDepth o ≤ fuel →
    getOption (getSkel fuel) (putOptSkel o ++ r) = some (o, r)
  | none, _, _, _, _ => rfl
  | some s, h, fuel, r, hl => by
    simp only [Skel.optFits] at h
    simp only [Skel.optDepth] at hl
    simp [putOptSkel, getOption, getSkel_putSkel s h fuel r hl]
end

theorem getSkelMap_putSkelMap : ∀ (m : SkelMap), SkelMap.fits m = true → ∀ (fuel : Nat)
    (r : List UInt8), SkelMap.depth m ≤ fuel →
    getSkelMap fuel (putSkelMap m ++ r) = some (m, r)
  | .leaf, _, _ + 1, _, _ => rfl
  | .node v z o, h, fuel + 1, r, hl => by
    simp only [SkelMap.fits, Bool.and_eq_true] at h
    obtain ⟨⟨hv, hz⟩, ho⟩ := h
    simp only [SkelMap.depth] at hl
    have hv' := getOptSkel_putOptSkel v hv fuel (putSkelMap z ++ putSkelMap o ++ r) (by omega)
    have hz' := getSkelMap_putSkelMap z hz fuel (putSkelMap o ++ r) (by omega)
    have ho' := getSkelMap_putSkelMap o ho fuel r (by omega)
    simp only [putSkelMap, List.cons_append, List.append_assoc] at hv' ⊢
    simp [getSkelMap, hv', hz', ho']
  | m, _, 0, _, hl => by cases m <;> simp [SkelMap.depth] at hl

theorem getNatMap_putNatMap {α : Type} {f : Dec α} {put : α → List UInt8} {ok : α → Bool}
    (hf : ∀ a, ok a = true → ∀ r, f (put a ++ r) = some (a, r)) :
    ∀ (m : Src.NatMap α), natMapFits ok m = true → ∀ (fuel : Nat) (r : List UInt8),
    natMapDepth m ≤ fuel → getNatMap f fuel (putNatMap put m ++ r) = some (m, r)
  | .leaf, _, _ + 1, _, _ => rfl
  | .node v z o, h, fuel + 1, r, hl => by
    simp only [natMapFits, Bool.and_eq_true, Option.all_eq_true] at h
    obtain ⟨⟨hv, hz⟩, ho⟩ := h
    simp only [natMapDepth] at hl
    have hv' := getOption_putOption (f := f) (put := put) v (putNatMap put z ++ putNatMap put o ++ r)
      (fun a ha r => hf a (hv a ha) r)
    have hz' := getNatMap_putNatMap hf z hz fuel (putNatMap put o ++ r) (by omega)
    have ho' := getNatMap_putNatMap hf o ho fuel r (by omega)
    simp only [List.append_assoc] at hv'
    simp [putNatMap, getNatMap, List.append_assoc, hv', hz', ho']
  | m, _, 0, _, hl => by cases m <;> simp [natMapDepth] at hl

theorem getFlags_putFlags {bs : List Bool} (h : flagsFit bs = true) (r : List UInt8) :
    getFlags (putFlags bs ++ r) = some (bs, r) := by
  show getList getBool (putList putBool bs ++ r) = some (bs, r)
  exact getList_putList bs r (by simpa [flagsFit, natFits] using h) (fun b _ => by simp [putBool])
    (fun b _ r => getBool_putBool b r)

theorem getFormat_putFormat (f : Format) (r : List UInt8) :
    getFormat (putFormat f ++ r) = some (f, r) := by
  cases f <;> rfl

theorem getProposal_putProposal (p : Proposal) (h : p.fits = true) (r : List UInt8) :
    getProposal IxCC.Own.Plain.Certificate.maxDepth (putProposal p ++ r) = some (p, r) := by
  cases p with
  | mk format bodies borrows uniqs =>
    simp only [Proposal.fits, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨hb, hbr⟩, hu⟩, db⟩, dbr⟩, du⟩ := h
    have hb' := getSkelMap_putSkelMap bodies hb _
      (putNatMap putFlags borrows ++ (putNatMap putUniq uniqs ++ r)) db
    have hbr' := getNatMap_putNatMap (f := getFlags) (put := putFlags) (ok := flagsFit)
      (fun a ha r => getFlags_putFlags ha r) borrows hbr _ (putNatMap putUniq uniqs ++ r) dbr
    have hu' := getNatMap_putNatMap (f := getUniq) (put := putUniq) (ok := fun u => flagsFit u.1)
      (fun a ha r => getPair_putPair a r (fun r => getFlags_putFlags ha r)
        (fun r => getBool_putBool a.2 r)) uniqs hu _ r du
    simp [putProposal, getProposal, List.append_assoc, getFormat_putFormat, hb', hbr', hu']

/-- **Round trip.** Every proposal whose naturals and list lengths are below `natBound` and whose
maps nest within `Certificate.maxDepth` decodes from its encoding. -/
theorem decode_encode (p : Proposal) (h : p.fits = true) : Proposal.decode p.encode = some p := by
  have hrt := getProposal_putProposal p h []
  rw [List.append_nil] at hrt
  have hdata : (Proposal.encode p).data.toList = putProposal p := by simp [Proposal.encode]
  unfold Proposal.decode decodeAll
  rw [hdata, hrt]

/-! ## Hostile inputs -/

/-- A small proposal touching every skeleton and step constructor. -/
def sampleProposal : Proposal :=
  { format := .v3
    bodies := .node (some (.seq [.act (.inc 3 2), .bind, .reset 1 2 0 [some 4, none] true,
        .reuse 1 false, .dropSlot 1, .ensureUnique]
      (.act (.dec 3) (.bind (.reset 0 1 2 [none] false (.reuse 0 true (.dropSlot 0
        (.ensureUnique (.join [1, 200] .jump (.case [.ret, .tail] (some .trap)))))))))))
      .leaf (.node none .leaf (.node (some .ret) .leaf .leaf))
    borrows := .node (some [true, false]) .leaf .leaf
    uniqs := .node none (.node (some ([false], true)) .leaf .leaf) .leaf }

/-- The encoding of `sampleProposal`. -/
def sampleBytes : List UInt8 := putProposal sampleProposal

#guard sampleProposal.fits
#guard (Proposal.decode sampleProposal.encode).map (putProposal ·) == some sampleBytes
#guard (Proposal.decode (Proposal.encode {format := .v1, bodies := .leaf})).isSome
-- truncation: every proper prefix is refused
#guard (List.range sampleBytes.length).all fun n =>
  (Proposal.decode ⟨(sampleBytes.take n).toArray⟩).isNone
-- trailing bytes
#guard (Proposal.decode ⟨(sampleBytes ++ [0]).toArray⟩).isNone
-- an out-of-range format, skeleton, step and map tag
#guard (Proposal.decode ⟨#[4, 0, 0, 0]⟩).isNone
#guard (Proposal.decode ⟨#[0, 1, 1, 13, 0, 0, 0, 0]⟩).isNone
#guard (Proposal.decode ⟨#[0, 1, 1, 0, 1, 6, 10, 0, 0, 0, 0]⟩).isNone
#guard (Proposal.decode ⟨#[0, 2, 0, 0]⟩).isNone
#guard (Proposal.decode ⟨#[0, 0, 0, 0]⟩).map (·.format == .v1) == some true
-- a natural at `natBound`: eleven bytes, refused; the largest ten-byte natural is read
#guard (Proposal.decode (Proposal.encode
  { format := .v2, bodies := .node (some (.act (.dec natBound) .ret)) .leaf .leaf })).isNone
#guard !(({ format := .v2, bodies := .node (some (.act (.dec natBound) .ret)) .leaf .leaf } : Proposal).fits)
#guard (Proposal.decode ⟨(#[0, 1, 1, 1, 1] ++ (putNat natBound).toArray ++ #[10, 0, 0, 0, 0])⟩).isNone
#guard (Proposal.decode ⟨(#[0, 1, 1, 1, 1] ++ (putNat (natBound - 1)).toArray ++ #[10, 0, 0, 0, 0])⟩).isSome
-- non-canonical: a non-shortest natural, a boolean byte 2, an option byte 2
#guard (Proposal.decode ⟨#[0, 1, 1, 1, 1, 0x83, 0x00, 10, 0, 0, 0, 0]⟩).isNone
#guard (Proposal.decode ⟨#[0, 1, 1, 1, 1, 3, 10, 0, 0, 0, 0]⟩).isSome
#guard (Proposal.decode ⟨#[0, 1, 1, 4, 1, 2, 10, 0, 0, 0, 0]⟩).isNone
#guard (Proposal.decode ⟨#[0, 1, 2, 0, 0, 0, 0]⟩).isNone
-- nesting: the deepest skeleton the fuel admits, and one level more
#guard (Proposal.decode ⟨(#[0, 1, 1] ++ (List.replicate (IxCC.Own.Plain.Certificate.maxDepth - 2) 2).toArray ++
  #[10, 0, 0, 0, 0])⟩).isSome
#guard (Proposal.decode ⟨(#[0, 1, 1] ++ (List.replicate (IxCC.Own.Plain.Certificate.maxDepth - 1) 2).toArray ++
  #[10, 0, 0, 0, 0])⟩).isNone
-- a list count larger than the bytes left
#guard (Proposal.decode ⟨#[0, 1, 1, 9, 50, 10, 0, 0, 0, 0]⟩).isNone

end IxCC.Recheck.Codec.Own

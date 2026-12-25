import IxCC.Recheck.Codec.Prim
import IxCC.Recheck.Err
import IxCC.Src.Hints

/-! # Binary codec for the equations sidecar

The binary form of `Src.Hints` that an executable's trailer carries: the typed reading of an
`ixcc/k1-equations/1` sidecar (`Src.Hints.ofK1Json`). The layout follows the sidecar's: the
roots, then the `equations`, the `theorems` and the `guesses` lists, each entry its fields in
the sidecar's order; an address is its 32 hash bytes, a name its UTF-8 bytes behind a length.
The decoder builds proposals in the encoder's order (equations first, then theorems, then
guesses; a theorem's kind is `word`, `array`, `limb` or `csimp`, where `csimp` carries its
target address after its theorem address).

`Src.Hints.ofBytes` accepts only bytes that are the encoding of the sidecar they decode to
(`Src.Hints.ofBytes_eq`), and reads back every sidecar in the decoder's form
(`Src.Hints.fits`, `Src.Hints.ofBytes_encode`). -/

set_option autoImplicit false

namespace IxCC.Recheck.Codec

open IxCC.Src (Hints Proposal ProposalKind)

def putAddress (a : Ixon.Address) : List UInt8 := a.hash.data.toList

def getAddress : Dec Ixon.Address := fun bs =>
  let h : ByteArray := ⟨(bs.take 64).toArray⟩
  if hs : h.size = 64 then some (⟨h, hs⟩, bs.drop 64) else none

def putName (s : String) : List UInt8 := putList (fun b => [b]) s.toUTF8.data.toList

def getName : Dec String := fun bs => do
  let (b, bs) ← getList (fun | b :: r => some (b, r) | [] => none) bs
  let s ← String.fromUTF8? ⟨b.toArray⟩
  pure (s, bs)

def putTheoremKind : ProposalKind → List UInt8
  | .array => [1]
  | .limb => [2]
  | .csimp => [3]
  | _ => [0]

def getTheoremKind : Dec ProposalKind
  | 0 :: r => some (.word, r)
  | 1 :: r => some (.array, r)
  | 2 :: r => some (.limb, r)
  | 3 :: r => some (.csimp, r)
  | _ => none

def putRoot (r : Ixon.Address × Option String) : List UInt8 :=
  putAddress r.1 ++ putOption putName r.2

def getRoot : Dec (Ixon.Address × Option String) := getPair getAddress (getOption getName)

def putEquation (p : Proposal) : List UInt8 :=
  putAddress p.subject ++ putAddress (p.theorem?.getD p.subject) ++ putOption putName p.name?

def getEquation : Dec Proposal := fun bs => do
  let (subject, bs) ← getAddress bs
  let (thm, bs) ← getAddress bs
  let (name?, bs) ← getOption getName bs
  pure ({ kind := .eqn, subject, theorem? := some thm, name? }, bs)

def putTheorem (p : Proposal) : List UInt8 :=
  putTheoremKind p.kind ++ putAddress p.subject ++ putAddress (p.theorem?.getD p.subject) ++
    (match p.kind with | .csimp => putAddress (p.target?.getD p.subject) | _ => []) ++
    putOption putName p.name?

def getTheorem : Dec Proposal := fun bs => do
  let (kind, bs) ← getTheoremKind bs
  let (subject, bs) ← getAddress bs
  let (thm, bs) ← getAddress bs
  let (target?, bs) ← match kind with
    | .csimp => do
      let (t, bs) ← getAddress bs
      pure (some t, bs)
    | _ => pure (none, bs)
  let (name?, bs) ← getOption getName bs
  pure ({ kind, subject, theorem? := some thm, target?, name? }, bs)

def putGuess (p : Proposal) : List UInt8 :=
  putAddress p.subject ++ putAddress (p.checker?.getD p.subject) ++
    putAddress (p.theorem?.getD p.subject) ++ putOption putAddress p.comp? ++
    putOption putName p.name?

def getGuess : Dec Proposal := fun bs => do
  let (subject, bs) ← getAddress bs
  let (checker, bs) ← getAddress bs
  let (thm, bs) ← getAddress bs
  let (comp?, bs) ← getOption getAddress bs
  let (name?, bs) ← getOption getName bs
  pure ({ kind := .guess, subject, checker? := some checker, theorem? := some thm, comp?, name? },
    bs)

private def isTheoremKind (k : ProposalKind) : Bool :=
  k == .word || k == .array || k == .limb || k == .csimp

def putHints (h : Hints) : List UInt8 :=
  let ps := h.proposals.toList
  putList putRoot h.roots.toList ++ putList putEquation (ps.filter (·.kind == .eqn)) ++
    putList putTheorem (ps.filter (isTheoremKind ·.kind)) ++
    putList putGuess (ps.filter (·.kind == .guess))

def getHints : Dec Hints := fun bs => do
  let (roots, bs) ← getList getRoot bs
  let (eqns, bs) ← getList getEquation bs
  let (thms, bs) ← getList getTheorem bs
  let (guesses, bs) ← getList getGuess bs
  pure ({ roots := roots.toArray, proposals := (eqns ++ thms ++ guesses).toArray }, bs)

/-- The sidecar's bytes. -/
def _root_.IxCC.Src.Hints.encode (h : Hints) : ByteArray := ⟨(putHints h).toArray⟩

/-- Read a sidecar from its bytes, refusing trailing bytes. -/
def _root_.IxCC.Src.Hints.decode (bs : ByteArray) : Option Hints := decodeAll getHints bs

/-- The refusal of bytes that are not a sidecar's encoding. -/
def hintsParseErr : Err :=
  { stage := .ingress, code := "hints", message := "not a well-formed equations sidecar" }

/-- Read a sidecar: the bytes decode, and they are exactly the encoding of the sidecar they decode
to. So no two byte strings read as the same sidecar (`Src.Hints.ofBytes_eq`). -/
def _root_.IxCC.Src.Hints.ofBytes (bs : ByteArray) : Except Err Hints :=
  match Src.Hints.decode bs with
  | some h => if h.encode.data = bs.data then .ok h else .error hintsParseErr
  | none => .error hintsParseErr

/-- **Canonical**: bytes `ofBytes` reads a sidecar from are that sidecar's encoding. -/
theorem _root_.IxCC.Src.Hints.ofBytes_eq {bs : ByteArray} {h : Hints}
    (hr : Src.Hints.ofBytes bs = .ok h) : h.encode = bs := by
  unfold Src.Hints.ofBytes at hr
  split at hr
  · split at hr
    · cases hr; exact ByteArray.ext ‹_›
    · cases hr
  · cases hr

/-! ## Round trip

`Src.Hints.fits` states exactly what the decoder builds: names and lists below `natBound`, every
proposal in the form its group's decoder returns (a theorem address; for a `csimp` proposal a
target address; for a guess a checker address; no arity; no checker or completeness theorem
outside a guess), and the proposals in the encoder's order, equations, then theorems, then
guesses. -/

def nameFits (s : String) : Bool := decide (s.toUTF8.size < natBound)

def rootFits (r : Ixon.Address × Option String) : Bool := r.2.all nameFits

/-- The list a proposal is written in: 0 equations, 1 theorems, 2 guesses. -/
def group : ProposalKind → Nat
  | .eqn => 0
  | .guess => 2
  | _ => 1

def proposalFits (p : Proposal) : Bool :=
  p.theorem?.isSome && p.arity?.isNone && p.name?.all nameFits &&
    match p.kind with
    | .eqn | .word | .array | .limb => p.target?.isNone && p.checker?.isNone && p.comp?.isNone
    | .csimp => p.target?.isSome && p.checker?.isNone && p.comp?.isNone
    | .guess => p.target?.isNone && p.checker?.isSome
    | .lazy | .inline | .case => false

def _root_.IxCC.Src.Hints.fits (h : Hints) : Bool :=
  decide (h.roots.size < natBound) && h.roots.toList.all rootFits &&
    decide (h.proposals.size < natBound) && h.proposals.toList.all proposalFits &&
    decide (h.proposals.toList.Pairwise fun p q => group p.kind ≤ group q.kind)

theorem putAddress_length (a : Ixon.Address) : (putAddress a).length = 64 := by
  unfold putAddress; rw [Array.length_toList]; exact a.hash_size

theorem getAddress_putAddress (a : Ixon.Address) (r : List UInt8) :
    getAddress (putAddress a ++ r) = some (a, r) := by
  obtain ⟨⟨d⟩, hs⟩ := a
  have hl : d.toList.length = 64 := by rw [Array.length_toList]; exact hs
  unfold getAddress putAddress
  simp only [List.take_left' hl, List.drop_left' hl, Array.toArray_toList,
    dite_eq_left_of_eq_true (eq_true hs)]

theorem fromUTF8?_toUTF8 (s : String) : String.fromUTF8? s.toUTF8 = some s := by
  simp [String.fromUTF8?, String.fromUTF8, s.isValidUTF8]

theorem getName_putName (s : String) (hs : nameFits s = true) (r : List UInt8) :
    getName (putName s ++ r) = some (s, r) := by
  have hlen : s.toUTF8.data.toList.length < natBound := by
    rw [Array.length_toList]; exact of_decide_eq_true hs
  unfold getName putName
  rw [getList_putList _ r hlen (by simp) (fun _ _ _ => rfl)]
  simp only [bind, Option.bind, Array.toArray_toList]
  rw [show ({ data := s.toUTF8.data } : ByteArray) = s.toUTF8 from rfl, fromUTF8?_toUTF8]
  rfl

theorem getRoot_putRoot (x : Ixon.Address × Option String) (hx : rootFits x = true)
    (r : List UInt8) : getRoot (putRoot x ++ r) = some (x, r) :=
  getPair_putPair x r (getAddress_putAddress x.1) fun r =>
    getOption_putOption x.2 r fun s hs r => getName_putName s
      (by simp only [rootFits, Option.all_eq_true] at hx; exact hx s hs) r

private theorem name_fits {p : Proposal} (hp : proposalFits p = true) :
    ∀ s ∈ p.name?, ∀ r, getName (putName s ++ r) = some (s, r) := by
  intro s hs r
  simp only [proposalFits, Bool.and_eq_true, Option.all_eq_true] at hp
  exact getName_putName s (hp.1.2 s hs) r

theorem getEquation_putEquation (p : Proposal) (hk : p.kind = .eqn) (hp : proposalFits p = true)
    (r : List UInt8) : getEquation (putEquation p ++ r) = some (p, r) := by
  have hn := name_fits hp
  obtain ⟨kind, subject, thm?, target?, arity?, checker?, comp?, name?⟩ := p
  cases hk
  simp only [proposalFits, Bool.and_eq_true, Option.isSome_iff_exists, Option.isNone_iff_eq_none]
    at hp
  obtain ⟨⟨⟨⟨t, rfl⟩, rfl⟩, -⟩, ⟨rfl, rfl⟩, rfl⟩ := hp
  simp only [getEquation, putEquation, Option.getD_some, List.append_assoc,
    getAddress_putAddress, getOption_putOption name? r hn, bind, Option.bind, pure]

theorem getTheoremKind_putTheoremKind (k : ProposalKind) (hk : group k = 1)
    (hk' : k ≠ .lazy ∧ k ≠ .inline ∧ k ≠ .case) (r : List UInt8) :
    getTheoremKind (putTheoremKind k ++ r) = some (k, r) := by
  cases k <;> simp_all [group, putTheoremKind, getTheoremKind]

theorem getTheorem_putTheorem (p : Proposal) (hk : group p.kind = 1)
    (hp : proposalFits p = true) (r : List UInt8) :
    getTheorem (putTheorem p ++ r) = some (p, r) := by
  have hn := name_fits hp
  obtain ⟨kind, subject, thm?, target?, arity?, checker?, comp?, name?⟩ := p
  have hk' : kind ≠ .lazy ∧ kind ≠ .inline ∧ kind ≠ .case := by
    cases kind <;> simp_all [proposalFits]
  have hkind := getTheoremKind_putTheoremKind kind hk hk'
  cases kind with
  | csimp =>
    simp only [proposalFits, Bool.and_eq_true, Option.isSome_iff_exists,
      Option.isNone_iff_eq_none] at hp
    obtain ⟨⟨⟨⟨t, rfl⟩, rfl⟩, -⟩, ⟨⟨g, rfl⟩, rfl⟩, rfl⟩ := hp
    simp only [getTheorem, putTheorem, Option.getD_some, List.append_assoc, hkind,
      getAddress_putAddress, getOption_putOption name? r hn, bind, Option.bind, pure]
  | word | array | limb =>
    simp only [proposalFits, Bool.and_eq_true, Option.isSome_iff_exists,
      Option.isNone_iff_eq_none] at hp
    obtain ⟨⟨⟨⟨t, rfl⟩, rfl⟩, -⟩, ⟨rfl, rfl⟩, rfl⟩ := hp
    simp only [getTheorem, putTheorem, Option.getD_some, List.append_assoc, hkind,
      getAddress_putAddress, getOption_putOption name? r hn, bind, Option.bind, pure,
      List.nil_append]
  | eqn | guess | lazy | inline | case =>
    simp_all [group, proposalFits]

theorem getGuess_putGuess (p : Proposal) (hk : p.kind = .guess) (hp : proposalFits p = true)
    (r : List UInt8) : getGuess (putGuess p ++ r) = some (p, r) := by
  have hn := name_fits hp
  obtain ⟨kind, subject, thm?, target?, arity?, checker?, comp?, name?⟩ := p
  cases hk
  simp only [proposalFits, Bool.and_eq_true, Option.isSome_iff_exists, Option.isNone_iff_eq_none]
    at hp
  obtain ⟨⟨⟨⟨t, rfl⟩, rfl⟩, -⟩, rfl, c, rfl⟩ := hp
  simp only [getGuess, putGuess, Option.getD_some, List.append_assoc, getAddress_putAddress,
    getOption_putOption comp? _ (fun a _ r => getAddress_putAddress a r),
    getOption_putOption name? r hn, bind, Option.bind, pure]

private theorem kind_beq (a b : ProposalKind) : (a == b) = decide (a = b) := by
  cases a <;> cases b <;> rfl

private theorem kind_ok {p : Proposal} (hp : proposalFits p = true) :
    p.kind ≠ .lazy ∧ p.kind ≠ .inline ∧ p.kind ≠ .case := by
  cases hk : p.kind <;> simp_all [proposalFits]

private theorem filter_eqn_nil (qs : List Proposal) (h : ∀ q ∈ qs, 1 ≤ group q.kind) :
    qs.filter (·.kind == .eqn) = [] :=
  List.filter_eq_nil_iff.2 fun q hq => by
    have := h q hq
    cases hk : q.kind <;> simp_all [group, kind_beq]

private theorem filter_theorem_nil (qs : List Proposal) (h : ∀ q ∈ qs, 2 ≤ group q.kind) :
    qs.filter (isTheoremKind ·.kind) = [] :=
  List.filter_eq_nil_iff.2 fun q hq => by
    have := h q hq
    cases hk : q.kind <;> simp_all [group, isTheoremKind, kind_beq]

/-- Proposals in the encoder's order are their three groups, concatenated. -/
private theorem groups_eq (ps : List Proposal) (hk : ∀ p ∈ ps, proposalFits p = true)
    (hs : ps.Pairwise fun p q => group p.kind ≤ group q.kind) :
    ps.filter (·.kind == .eqn) ++ ps.filter (isTheoremKind ·.kind) ++
      ps.filter (·.kind == .guess) = ps := by
  induction ps with
  | nil => rfl
  | cons p qs ih =>
    rw [List.pairwise_cons] at hs
    have ih := ih (fun q hq => hk q (List.mem_cons_of_mem _ hq)) hs.2
    have hok := kind_ok (hk p List.mem_cons_self)
    have hge := hs.1
    cases hpk : p.kind
    case eqn => simpa [List.filter_cons, hpk, kind_beq, isTheoremKind] using ih
    case lazy => exact absurd hpk hok.1
    case inline => exact absurd hpk hok.2.1
    case case => exact absurd hpk hok.2.2
    case guess =>
      rw [hpk] at hge
      have hf0 := filter_eqn_nil qs fun q hq => Nat.le_trans (by decide) (hge q hq)
      have hf1 := filter_theorem_nil qs hge
      rw [hf0, hf1] at ih
      rw [List.filter_cons_of_neg (by simp [hpk, kind_beq]),
        List.filter_cons_of_neg (by simp [hpk, isTheoremKind, kind_beq]),
        List.filter_cons_of_pos (by simp [hpk, kind_beq]), hf0, hf1]
      simpa using congrArg (p :: ·) ih
    all_goals
      rw [hpk] at hge
      have hf0 := filter_eqn_nil qs hge
      rw [hf0] at ih
      rw [List.filter_cons_of_neg (by simp [hpk, kind_beq]),
        List.filter_cons_of_pos (by simp [hpk, isTheoremKind, kind_beq]),
        List.filter_cons_of_neg (by simp [hpk, kind_beq]), hf0]
      simpa using congrArg (p :: ·) ih

private theorem putAddress_ne_nil (a : Ixon.Address) : putAddress a ≠ [] :=
  List.ne_nil_of_length_pos (by rw [putAddress_length]; decide)

/-- **Round trip**: a sidecar that fits reads back from its encoding as itself. -/
theorem getHints_putHints (h : Hints) (hf : h.fits = true) (r : List UInt8) :
    getHints (putHints h ++ r) = some (h, r) := by
  obtain ⟨roots, props⟩ := h
  simp only [Src.Hints.fits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hf
  obtain ⟨⟨⟨⟨hrl, hr⟩, hpl⟩, hp⟩, hs⟩ := hf
  have hrl' : roots.toList.length < natBound := by rw [Array.length_toList]; exact hrl
  have hsz : ∀ f : Proposal → Bool, (props.toList.filter f).length < natBound := fun f =>
    Nat.lt_of_le_of_lt (List.length_filter_le _ _) (by rw [Array.length_toList]; exact hpl)
  have hmem : ∀ {f : Proposal → Bool} {p : Proposal}, p ∈ props.toList.filter f →
      proposalFits p = true ∧ f p = true := fun hm => by
    rw [List.mem_filter] at hm
    exact ⟨hp _ hm.1, hm.2⟩
  have heqn : ∀ r, _ := fun r => getList_putList (f := getEquation) (put := putEquation)
    (props.toList.filter (·.kind == .eqn)) r (hsz _)
    (fun _ _ => by simp [putEquation, putAddress_ne_nil])
    (fun p hm r => by
      obtain ⟨hfit, hk⟩ := hmem hm
      exact getEquation_putEquation p (by simpa [kind_beq] using hk) hfit r)
  have hthm : ∀ r, _ := fun r => getList_putList (f := getTheorem) (put := putTheorem)
    (props.toList.filter (isTheoremKind ·.kind)) r (hsz _)
    (fun _ _ => by simp [putTheorem, putAddress_ne_nil])
    (fun p hm r => by
      obtain ⟨hfit, hk⟩ := hmem hm
      refine getTheorem_putTheorem p ?_ hfit r
      cases hpk : p.kind <;> simp_all [isTheoremKind, kind_beq, group])
  have hgs : ∀ r, _ := fun r => getList_putList (f := getGuess) (put := putGuess)
    (props.toList.filter (·.kind == .guess)) r (hsz _)
    (fun _ _ => by simp [putGuess, putAddress_ne_nil])
    (fun p hm r => by
      obtain ⟨hfit, hk⟩ := hmem hm
      exact getGuess_putGuess p (by simpa [kind_beq] using hk) hfit r)
  have hrts : ∀ r, _ := fun r =>
    getList_putList (f := getRoot) (put := putRoot) roots.toList r hrl'
      (fun _ _ => by simp [putRoot, putAddress_ne_nil])
      (fun x hx r => getRoot_putRoot x (hr x hx) r)
  simp only [putHints, getHints, List.append_assoc, hrts, heqn, hthm, hgs, bind, Option.bind,
    pure, Array.toArray_toList]
  rw [← List.append_assoc, groups_eq props.toList hp hs, Array.toArray_toList]

theorem _root_.IxCC.Src.Hints.decode_encode (h : Hints) (hf : h.fits = true) :
    Src.Hints.decode h.encode = some h := by
  simp only [Src.Hints.decode, Src.Hints.encode, decodeAll, List.toList_toArray]
  rw [show putHints h = putHints h ++ [] from (List.append_nil _).symm, getHints_putHints h hf]

/-- **Round trip**: a sidecar that fits is read back from its encoding. -/
theorem _root_.IxCC.Src.Hints.ofBytes_encode (h : Hints) (hf : h.fits = true) :
    Src.Hints.ofBytes h.encode = .ok h := by
  simp [Src.Hints.ofBytes, Src.Hints.decode_encode h hf]

private def addr (b : UInt8) : Ixon.Address :=
  ⟨⟨(List.replicate 64 b).toArray⟩, by simp [ByteArray.size]⟩

private def sample : Hints :=
  { roots := #[(addr 1, some "main"), (addr 2, none)]
    proposals := #[
      { kind := .eqn, subject := addr 3, theorem? := some (addr 4), name? := some "f" },
      { kind := .limb, subject := addr 5, theorem? := some (addr 6) },
      { kind := .csimp, subject := addr 11, target? := some (addr 12),
        theorem? := some (addr 13), name? := some "c" },
      { kind := .guess, subject := addr 7, checker? := some (addr 8), theorem? := some (addr 9),
        comp? := some (addr 10), name? := some "g" }] }

#guard (Src.Hints.decode (Src.Hints.encode sample)).map (putHints ·) == some (putHints sample)
#guard (Src.Hints.decode (Src.Hints.encode sample)).map (·.proposals.size) == some 4
#guard (Src.Hints.decode (Src.Hints.encode {})).map (·.roots.size) == some 0
#guard (Src.Hints.decode ⟨(Src.Hints.encode sample).data.push 0⟩).isNone
#guard (Src.Hints.decode ⟨(Src.Hints.encode sample).data.pop⟩).isNone
#guard Src.Hints.fits sample
#guard (Src.Hints.ofBytes (Src.Hints.encode sample)).toOption.map (putHints ·) ==
  some (putHints sample)
#guard (Src.Hints.ofBytes (Src.Hints.encode sample)).toOption.map
  (fun h => h.proposals[2]?.map fun p => (p.kind, p.target? == some (addr 12))) ==
  some (some (.csimp, true))
#guard !proposalFits { kind := .csimp, subject := addr 11, theorem? := some (addr 13) }
#guard !(Src.Hints.ofBytes ⟨(Src.Hints.encode sample).data.push 0⟩ matches .ok _)
#guard !Src.Hints.fits { sample with proposals := sample.proposals.reverse }
#guard (getAddress (List.replicate 63 0)).isNone
#guard getTheoremKind (putTheoremKind .csimp) == some (.csimp, [])
#guard getTheoremKind [3] == some (.csimp, [])
#guard (getTheoremKind [4]).isNone
#guard (getName [2, 0xC3, 0x28]).isNone
#guard (getName [2, 0x68, 0x69]).map (·.1) == some "hi"

end IxCC.Recheck.Codec

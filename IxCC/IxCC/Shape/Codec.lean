import IxCC.Shape.Basic

/-! # Byte codec of the shape certificate (`Shape.SrcCert`)

A certified executable's trailer ships the shape producer's certificate in these bytes. The
verifier decodes them and checks the decoded certificate (`SrcShape.certOk` / `certOkT` and the
root check), so soundness never depends on the codec: a certificate that decodes to something else
is checked as that. `decode_encode` is the completeness half: what the compiler encodes, the
verifier reads back.

Naturals are LEB128, a list is its length then its elements, a shape is a tag byte then its
fields. A certificate is its instances, enumerations, data entries, `let` shapes and word
entries, then a tail: with no array lists, the `String` entry (absent, no bytes, when the
certificate has none, else its index); with array lists, the `String` entry as a natural (`0` for
none, `d + 1` for `d`) followed by the list of array lists. The two tails never read alike: an array
list adds bytes after the natural.
Decoding is structural on the input (naturals, lists) or on a fuel bounded by the input
length (shapes, each of whose encodings takes at least one byte). -/

set_option autoImplicit false

namespace IxCC.Shape.Codec

open IxCC.Src (CId Width)

/-! ## Encoding -/

def putNat (n : Nat) : List UInt8 :=
  if n < 128 then [n.toUInt8] else (n % 128 + 128).toUInt8 :: putNat (n / 128)
termination_by n
decreasing_by omega

def putList {α : Type} (f : α → List UInt8) (xs : List α) : List UInt8 :=
  putNat xs.length ++ xs.flatMap f

def putWidth : Width → UInt8
  | .w8 => 0 | .w16 => 1 | .w32 => 2 | .w64 => 3

def putShape : Shape → List UInt8
  | .nat => [0]
  | .enum c => 1 :: putNat c
  | .data d => 2 :: putNat d
  | .irr => [3]
  | .fn a b => 4 :: (putShape a ++ putShape b)
  | .inter a b => 5 :: (putShape a ++ putShape b)
  | .any => [6]
  | .natLt b => 7 :: putNat b
  | .arr e none => 8 :: putShape e
  | .arr e (some n) => 9 :: (putNat n ++ putShape e)
  | .word w => [10, putWidth w]

def putShapes (xs : List Shape) : List UInt8 := putList putShape xs

def putCtor (c : CId × List Shape) : List UInt8 := putNat c.1 ++ putShapes c.2

def putData (d : DataDecl CId) : List UInt8 :=
  putNat d.ind ++ (putShapes d.params ++ (putList putCtor d.ctors ++
    ([if d.struct then 1 else 0] ++ putList putNat d.ls)))

def putInst (i : CId × Src.Levels × Shape) : List UInt8 :=
  putNat i.1 ++ (putList putNat i.2.1 ++ putShape i.2.2)

def putEnum (e : CId × List CId) : List UInt8 := putNat e.1 ++ putList putNat e.2

def putWord (e : Width × Nat × Nat × Nat) : List UInt8 :=
  [putWidth e.1] ++ (putNat e.2.1 ++ (putNat e.2.2.1 ++ putNat e.2.2.2))

/-- The `String` entry, the format's last field: no bytes where there is none, its index otherwise
(`getStr` reads an empty remainder as none). -/
def putStr : Option Nat → List UInt8
  | none => []
  | some d => putNat d

def putArrList (e : CId × Shape × Nat) : List UInt8 :=
  putNat e.1 ++ (putShape e.2.1 ++ putNat e.2.2)

/-- The `String` entry as a natural: `0` for none, `d + 1` for `d`. -/
def strCode : Option Nat → Nat
  | none => 0
  | some d => d + 1

/-- The tail after the word entries: the `String` entry alone (`putStr`) where there is no array
list, else the `String` entry as a natural (`strCode`) and the array lists. -/
def putTail (str : Option Nat) : List (CId × Shape × Nat) → List UInt8
  | [] => putStr str
  | a :: as => putNat (strCode str) ++ putList putArrList (a :: as)

def encodeList (c : SrcCert) : List UInt8 :=
  putList putInst c.insts ++ (putList putEnum c.enums ++ (putList putData c.datas ++
    (putShapes c.lets ++ (putList putWord c.words ++ putTail c.str c.arrLists))))

/-- The trailer's shape-certificate bytes. -/
def encode (c : SrcCert) : ByteArray := ⟨(encodeList c).toArray⟩

/-! ## Decoding -/

/-- A decoder: the value and the rest of the input. -/
abbrev Dec (α : Type) := List UInt8 → Option (α × List UInt8)

def getNat : Dec Nat
  | [] => none
  | b :: rest =>
    if b.toNat < 128 then some (b.toNat, rest)
    else match getNat rest with
      | some (m, rest') => some (b.toNat - 128 + 128 * m, rest')
      | none => none

def getListN {α : Type} (f : Dec α) : Nat → Dec (List α)
  | 0, bs => some ([], bs)
  | n + 1, bs => match f bs with
    | some (a, bs') => match getListN f n bs' with
      | some (as, bs'') => some (a :: as, bs'')
      | none => none
    | none => none

def getList {α : Type} (f : Dec α) : Dec (List α) := fun bs =>
  match getNat bs with
  | some (n, bs') => getListN f n bs'
  | none => none

def getWidth : Dec Width
  | 0 :: r => some (.w8, r)
  | 1 :: r => some (.w16, r)
  | 2 :: r => some (.w32, r)
  | 3 :: r => some (.w64, r)
  | _ => none

/-- A shape, with `fuel` bounding its nesting depth. -/
def getShapeF : Nat → Dec Shape
  | 0, _ => none
  | _ + 1, [] => none
  | fuel + 1, t :: r =>
    if t = 0 then some (.nat, r)
    else if t = 1 then (getNat r).map fun (c, r') => (.enum c, r')
    else if t = 2 then (getNat r).map fun (d, r') => (.data d, r')
    else if t = 3 then some (.irr, r)
    else if t = 4 then match getShapeF fuel r with
      | some (a, r') => (getShapeF fuel r').map fun (b, r'') => (.fn a b, r'')
      | none => none
    else if t = 5 then match getShapeF fuel r with
      | some (a, r') => (getShapeF fuel r').map fun (b, r'') => (.inter a b, r'')
      | none => none
    else if t = 6 then some (.any, r)
    else if t = 7 then (getNat r).map fun (b, r') => (.natLt b, r')
    else if t = 8 then (getShapeF fuel r).map fun (e, r') => (.arr e none, r')
    else if t = 9 then match getNat r with
      | some (n, r') => (getShapeF fuel r').map fun (e, r'') => (.arr e (some n), r'')
      | none => none
    else if t = 10 then (getWidth r).map fun (w, r') => (.word w, r')
    else none

def getShape : Dec Shape := fun bs => getShapeF bs.length bs

def getShapes : Dec (List Shape) := getList getShape

def getPair {α β : Type} (f : Dec α) (g : Dec β) : Dec (α × β) := fun bs =>
  match f bs with
  | some (a, bs') => (g bs').map fun (b, bs'') => ((a, b), bs'')
  | none => none

def getBool : Dec Bool
  | 0 :: r => some (false, r)
  | 1 :: r => some (true, r)
  | _ => none

def getData : Dec (DataDecl CId) := fun bs =>
  match getPair getNat (getPair getShapes (getPair (getList (getPair getNat getShapes))
      (getPair getBool (getList getNat)))) bs with
  | some ((ind, params, ctors, struct, ls), r) => some ({ ind, params, ctors, struct, ls }, r)
  | none => none

def getInst : Dec (CId × Src.Levels × Shape) := getPair getNat (getPair (getList getNat) getShape)

def getEnum : Dec (CId × List CId) := getPair getNat (getList getNat)

def getWord : Dec (Width × Nat × Nat × Nat) :=
  getPair getWidth (getPair getNat (getPair getNat getNat))

/-- The `String` entry from the bytes after the word entries: none from no bytes, an index from
exactly its bytes. -/
def getStr (bs : List UInt8) : Option (Option Nat) :=
  if bs.isEmpty then some none
  else
    match getNat bs with
    | some (d, []) => some (some d)
    | _ => none

def getArrList : Dec (CId × Shape × Nat) := getPair getNat (getPair getShape getNat)

/-- The tail after the word entries (`putTail`): the `String` entry alone (`getStr`), or a natural
followed by a non-empty list of array lists and nothing else. -/
def getTail (bs : List UInt8) : Option (Option Nat × List (CId × Shape × Nat)) :=
  match getStr bs with
  | some str => some (str, [])
  | none =>
    match getNat bs with
    | some (k, rest) =>
      match getList getArrList rest with
      | some (a :: as, []) => some ((if k = 0 then none else some (k - 1)), a :: as)
      | _ => none
    | none => none

def decodeList (bs : List UInt8) : Option SrcCert :=
  match getPair (getList getInst) (getPair (getList getEnum) (getPair (getList getData)
      (getPair getShapes (getList getWord)))) bs with
  | some ((insts, enums, datas, lets, words), rest) =>
    (getTail rest).map fun t => { insts, enums, datas, lets, words, str := t.1, arrLists := t.2 }
  | _ => none

/-- Decode the trailer's shape-certificate bytes, refusing trailing bytes. -/
def decode (bs : ByteArray) : Option SrcCert := decodeList bs.data.toList

/-! ## Round trip -/

theorem getNat_putNat (n : Nat) (r : List UInt8) : getNat (putNat n ++ r) = some (n, r) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [putNat]
    by_cases h : n < 128
    · have : n % 2 ^ 8 = n := Nat.mod_eq_of_lt (by omega)
      simp only [h, ↓reduceIte, List.cons_append, List.nil_append, getNat, Nat.toUInt8_eq,
        UInt8.toNat_ofNat', this]
    · have hm : (n % 128 + 128) % 2 ^ 8 = n % 128 + 128 := Nat.mod_eq_of_lt (by omega)
      simp only [h, ↓reduceIte, List.cons_append, getNat, Nat.toUInt8_eq, UInt8.toNat_ofNat', hm,
        ih (n / 128) (by omega), show ¬ (n % 128 + 128 < 128) by omega, Option.some.injEq,
        Prod.mk.injEq, and_true]
      omega

/-- `g` reads `x` back from `p` followed by anything. -/
def Enc {α : Type} (g : Dec α) (x : α) (p : List UInt8) : Prop :=
  ∀ r, g (p ++ r) = some (x, r)

theorem enc_nat (n : Nat) : Enc getNat n (putNat n) := getNat_putNat n

theorem enc_pair {α β : Type} {f : Dec α} {g : Dec β} {a : α} {b : β} {pa pb : List UInt8}
    (hf : Enc f a pa) (hg : Enc g b pb) : Enc (getPair f g) (a, b) (pa ++ pb) := by
  intro r
  simp only [getPair, List.append_assoc, hf (pb ++ r), hg r, Option.map_some]

theorem getListN_putList {α : Type} {f : α → List UInt8} {g : Dec α} {xs : List α}
    (hfg : ∀ a ∈ xs, Enc g a (f a)) (r : List UInt8) :
    getListN g xs.length (xs.flatMap f ++ r) = some (xs, r) := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, getListN,
      hfg a (List.mem_cons_self ..) _,
      ih (fun b hb => hfg b (List.mem_cons_of_mem _ hb))]

theorem enc_list {α : Type} {f : α → List UInt8} {g : Dec α} {xs : List α}
    (hfg : ∀ a ∈ xs, Enc g a (f a)) : Enc (getList g) xs (putList f xs) := by
  intro r
  simp only [getList, putList, List.append_assoc, getNat_putNat, getListN_putList hfg]

theorem enc_width (w : Width) : Enc getWidth w [putWidth w] := by
  intro r; cases w <;> rfl

theorem getShapeF_putShape (σ : Shape) :
    ∀ (fuel : Nat) (r : List UInt8), (putShape σ).length ≤ fuel →
      getShapeF fuel (putShape σ ++ r) = some (σ, r) := by
  induction σ with
  | nat => intro fuel r h; cases fuel <;> simp_all [putShape, getShapeF]
  | enum c =>
    intro fuel r h; cases fuel with
    | zero => simp [putShape] at h
    | succ k => simp [putShape, getShapeF, getNat_putNat]
  | data d =>
    intro fuel r h; cases fuel with
    | zero => simp [putShape] at h
    | succ k => simp [putShape, getShapeF, getNat_putNat]
  | irr => intro fuel r h; cases fuel <;> simp_all [putShape, getShapeF]
  | fn a b iha ihb =>
    intro fuel r h; cases fuel with
    | zero => simp [putShape] at h
    | succ k =>
      simp only [putShape, List.length_cons, List.length_append] at h
      simp [putShape, getShapeF, iha k (putShape b ++ r) (by omega), ihb k r (by omega)]
  | inter a b iha ihb =>
    intro fuel r h; cases fuel with
    | zero => simp [putShape] at h
    | succ k =>
      simp only [putShape, List.length_cons, List.length_append] at h
      simp [putShape, getShapeF, iha k (putShape b ++ r) (by omega), ihb k r (by omega)]
  | any => intro fuel r h; cases fuel <;> simp_all [putShape, getShapeF]
  | natLt b =>
    intro fuel r h; cases fuel with
    | zero => simp [putShape] at h
    | succ k => simp [putShape, getShapeF, getNat_putNat]
  | arr e n ihe =>
    intro fuel r h; cases fuel with
    | zero => cases n <;> simp [putShape] at h
    | succ k =>
      cases n with
      | none =>
        simp only [putShape, List.length_cons] at h
        simp [putShape, getShapeF, ihe k r (by omega)]
      | some m =>
        simp only [putShape, List.length_cons, List.length_append] at h
        simp [putShape, getShapeF, getNat_putNat, ihe k r (by omega)]
  | word w =>
    intro fuel r h; cases fuel with
    | zero => simp [putShape] at h
    | succ k => cases w <;> rfl

theorem enc_shape (σ : Shape) : Enc getShape σ (putShape σ) := fun r =>
  getShapeF_putShape σ _ r (by simp)

theorem enc_shapes (xs : List Shape) : Enc getShapes xs (putShapes xs) :=
  enc_list fun σ _ => enc_shape σ

theorem enc_data (d : DataDecl CId) : Enc getData d (putData d) := by
  have hb : Enc getBool d.struct [if d.struct then 1 else 0] := by
    intro r; cases d.struct <;> rfl
  have h := enc_pair (enc_nat d.ind) (enc_pair (enc_shapes d.params)
    (enc_pair (enc_list (g := getPair getNat getShapes) (f := putCtor) (xs := d.ctors)
      fun c _ => enc_pair (enc_nat c.1) (enc_shapes c.2))
      (enc_pair hb (enc_list (xs := d.ls) fun n _ => enc_nat n))))
  intro r
  unfold getData
  have hr := h r
  simp only [putData] at hr ⊢
  simp only [hr]

theorem putNat_ne_nil (n : Nat) : putNat n ≠ [] := by
  rw [putNat]
  split <;> simp

theorem getStr_putStr : ∀ str : Option Nat, getStr (putStr str) = some str
  | none => rfl
  | some d => by
    have hn := getNat_putNat d []
    rw [List.append_nil] at hn
    have hne : (putNat d).isEmpty = false := by
      cases he : putNat d with
      | nil => exact absurd he (putNat_ne_nil d)
      | cons _ _ => rfl
    simp only [putStr, getStr, hne, hn, Bool.false_eq_true, ↓reduceIte]

theorem getTail_putTail (str : Option Nat) :
    ∀ arrs : List (CId × Shape × Nat), getTail (putTail str arrs) = some (str, arrs)
  | [] => by simp only [putTail, getTail, getStr_putStr]
  | a :: as => by
    have hl := enc_list (g := getArrList) (f := putArrList) (xs := a :: as)
      (fun e _ => enc_pair (enc_nat e.1) (enc_pair (enc_shape e.2.1) (enc_nat e.2.2))) []
    rw [List.append_nil] at hl
    obtain ⟨b, bs, hL⟩ : ∃ b bs, putList putArrList (a :: as) = b :: bs := by
      cases h : putList putArrList (a :: as) with
      | nil =>
        simp only [putList, List.append_eq_nil_iff] at h
        exact absurd h.1 (putNat_ne_nil _)
      | cons b bs => exact ⟨b, bs, rfl⟩
    have hk := getNat_putNat (strCode str) (b :: bs)
    rw [hL] at hl
    have hs : getStr (putNat (strCode str) ++ b :: bs) = none := by
      simp [getStr, hk]
    simp only [putTail, hL, getTail, hs, hk, hl]
    cases str <;> simp [strCode]

theorem decodeList_encodeList (c : SrcCert) : decodeList (encodeList c) = some c := by
  have h := enc_pair (enc_list (g := getInst) (f := putInst) (xs := c.insts)
      fun i _ => enc_pair (enc_nat i.1) (enc_pair (enc_list fun n _ => enc_nat n) (enc_shape i.2.2)))
    (enc_pair (enc_list (g := getEnum) (f := putEnum) (xs := c.enums)
      fun e _ => enc_pair (enc_nat e.1) (enc_list fun n _ => enc_nat n))
    (enc_pair (enc_list (xs := c.datas) fun d _ => enc_data d)
    (enc_pair (enc_shapes c.lets)
      (enc_list (g := getWord) (f := putWord) (xs := c.words)
        fun w _ => enc_pair (enc_width w.1)
          (enc_pair (enc_nat w.2.1) (enc_pair (enc_nat w.2.2.1) (enc_nat w.2.2.2)))))))
  have hr := h (putTail c.str c.arrLists)
  simp only [List.append_assoc] at hr
  unfold decodeList encodeList
  rw [hr]
  simp only [getTail_putTail, Option.map_some]

/-- What the compiler encodes, the verifier decodes. -/
theorem decode_encode (c : SrcCert) : decode (encode c) = some c := by
  simp only [decode, encode, List.toList_toArray]
  exact decodeList_encodeList c

end IxCC.Shape.Codec

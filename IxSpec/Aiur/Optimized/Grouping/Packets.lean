import Aiur.Optimized.Grouping.Certificate
import Aiur.Optimized.Grouping.Finite

namespace Aiur.Optimized.Grouping
open Circuit
variable {F : Type} [Field F] [DecidableEq F]

def VectorCheck (p q : List (Polynomial F)) (left right : Nat → Polynomial F) : Prop :=
  ∀ i ∈ List.range (max p.length q.length),
    ((word p i).subst left).Identical ((word q i).subst right)

instance (p q : List (Polynomial F)) (left right : Nat → Polynomial F) :
    Decidable (VectorCheck p q left right) := sorry

def lookupAt (ls : List (Lookup F)) (i : Nat) : Lookup F := ls[i]?.getD ⟨.const 0, []⟩

/-- Whether any physical slot holds more than one logical lookup under `slotMap`. -/
def hasCompactedSlots (numSlots : Nat) (slotMap : Array Nat) (numRequired : Nat) : Bool :=
  (List.range numSlots).any fun s => (bucketOf slotMap numRequired s).length > 1

private def maxBucketWidth (slotArgsLen : Nat) (required : List (Lookup F)) (B : List Nat) : Nat :=
  B.foldl (fun acc k => max acc (lookupAt required k).args.length) slotArgsLen

/-- Slot check for `PacketCheck` when no slot is compacted (`B.length ≤ 1` for all `s`). -/
def PacketCheckPlain (g : Layout F) (slotMap : Array Nat) (left : Nat → Polynomial F)
    (provided : List (Polynomial F)) (required : List (Lookup F))
    (right : Nat → Polynomial F) : Prop :=
  VectorCheck g.receive provided left right ∧
  (∀ k ∈ List.range required.length, slotOf slotMap k < g.sends.length) ∧
  ∀ s ∈ List.range g.sends.length,
    match bucketOf slotMap required.length s with
    | [] =>
        ((g.slot s).enable.subst left).Identical (.const 0) ∧
        VectorCheck (g.slot s).args [] left right
    | [k] =>
        ((g.slot s).enable.subst left).Identical ((lookupAt required k).enable.subst right) ∧
        VectorCheck (g.slot s).args (lookupAt required k).args left right
    | _ => False

instance (g : Layout F) (slotMap : Array Nat) (left : Nat → Polynomial F)
    (provided : List (Polynomial F)) (required : List (Lookup F))
    (right : Nat → Polynomial F) :
    Decidable (PacketCheckPlain g slotMap left provided required right) := sorry

/-- Slot check for `PacketCheck` allowing both per-member slot permutation (`C7a`)
and intra-chip mutually-exclusive bucket compaction (`C2`). -/
def PacketCheckWith (ctx : ExclCtx F) (g : Layout F) (slotMap : Array Nat)
    (left : Nat → Polynomial F) (provided : List (Polynomial F)) (required : List (Lookup F))
    (right : Nat → Polynomial F) : Prop :=
  VectorCheck g.receive provided left right ∧
  (∀ k ∈ List.range required.length, slotOf slotMap k < g.sends.length) ∧
  ∀ s ∈ List.range g.sends.length,
    let B := bucketOf slotMap required.length s
    match B with
    | [] =>
        ((g.slot s).enable.subst left).Identical (.const 0) ∧
        VectorCheck (g.slot s).args [] left right
    | [k] =>
        ((g.slot s).enable.subst left).Identical ((lookupAt required k).enable.subst right) ∧
        VectorCheck (g.slot s).args (lookupAt required k).args left right
    | _ =>
        (∀ k ∈ B, ctx.isBool (lookupAt required k).enable = true) ∧
        ctx.allPairwiseExcl (B.map fun k => (lookupAt required k).enable) = true ∧
        ((g.slot s).enable.subst left).Identical
          ((sum (B.map fun k => (lookupAt required k).enable)).subst right) ∧
        ∀ w ∈ List.range (maxBucketWidth (g.slot s).args.length required B),
          ((word (g.slot s).args w).subst left).Identical
            ((sum (B.map fun k => ctx.gatedWord (lookupAt required k).enable
              (word (lookupAt required k).args w))).subst right)

instance (ctx : ExclCtx F) (g : Layout F) (slotMap : Array Nat)
    (left : Nat → Polynomial F) (provided : List (Polynomial F)) (required : List (Lookup F))
    (right : Nat → Polynomial F) :
    Decidable (PacketCheckWith ctx g slotMap left provided required right) := sorry

/-- Compare every encoded channel/width tag, enabled message, argument word,
and zero-padded tail, supporting per-member slot permutation (`C7a`) and
certified mutually-exclusive intra-chip bucket compaction (`C2`). -/
def PacketCheck (g : Layout F) (cs : List (Polynomial F)) (slotMap : Array Nat)
    (left : Nat → Polynomial F) (provided : List (Polynomial F)) (required : List (Lookup F))
    (right : Nat → Polynomial F) : Prop :=
  if hasCompactedSlots g.sends.length slotMap required.length then
    PacketCheckWith (ExclCtx.ofConstraints cs) g slotMap left provided required right
  else
    PacketCheckPlain g slotMap left provided required right

instance (g : Layout F) (cs : List (Polynomial F)) (slotMap : Array Nat)
    (left : Nat → Polynomial F) (provided : List (Polynomial F)) (required : List (Lookup F))
    (right : Nat → Polynomial F) :
    Decidable (PacketCheck g cs slotMap left provided required right) := sorry

def Member.PacketCertificate (id : String → Except String Nat) (g : Layout F) (m : Member F) : Prop :=
  match messages id m.origin with
  | .error _ => False
  | .ok (provided, required) =>
      PacketCheck g m.origin.constraints m.slotMap (g.back (some m.selector)) provided required m.project ∧
      PacketCheck g m.origin.constraints m.slotMap (fun v => (restrict g.width v).subst m.embedding)
        provided required (fun v => .var v)

def vectorCheckDecidableFast (p q : List (Polynomial F))
    (left right leftF rightF : Nat → Polynomial F)
    (hleft : ∀ v, leftF v = (left v).simplify) (hright : ∀ v, rightF v = (right v).simplify) :
    Decidable (VectorCheck p q left right) := sorry

def packetCheckPlainDecidableFast (g : Layout F) (slotMap : Array Nat)
    (left : Nat → Polynomial F) (provided : List (Polynomial F)) (required : List (Lookup F))
    (right leftF rightF : Nat → Polynomial F)
    (hleft : ∀ v, leftF v = (left v).simplify) (hright : ∀ v, rightF v = (right v).simplify) :
    Decidable (PacketCheckPlain g slotMap left provided required right) := sorry

def packetCheckWithDecidableFast (ctx : ExclCtx F) (g : Layout F) (slotMap : Array Nat)
    (left : Nat → Polynomial F) (provided : List (Polynomial F)) (required : List (Lookup F))
    (right leftF rightF : Nat → Polynomial F)
    (hleft : ∀ v, leftF v = (left v).simplify) (hright : ∀ v, rightF v = (right v).simplify) :
    Decidable (PacketCheckWith ctx g slotMap left provided required right) := sorry

def packetCheckDecidableFast (g : Layout F) (cs : List (Polynomial F)) (slotMap : Array Nat)
    (left : Nat → Polynomial F) (provided : List (Polynomial F)) (required : List (Lookup F))
    (right leftF rightF : Nat → Polynomial F)
    (hleft : ∀ v, leftF v = (left v).simplify) (hright : ∀ v, rightF v = (right v).simplify)
    (ctxOpt : Option (ExclCtx F) := none)
    (hctx : ∀ c, ctxOpt = some c → c = ExclCtx.ofConstraints cs := by intro _ h; cases h) :
    Decidable (PacketCheck g cs slotMap left provided required right) := sorry

instance (id : String → Except String Nat) (g : Layout F) (m : Member F) :
    Decidable (m.PacketCertificate id g) := sorry

/-- Values seen by the lookup protocol, extended with zeros in absent slots,
allowing per-member slot permutation (`C7a`) and mutually-exclusive bucket
compaction (`C2`). -/
def SamePackets (g : Layout F) (slotMap : Array Nat) (a : Nat → F)
    (provided : List (Polynomial F)) (required : List (Lookup F)) (b : Nat → F) : Prop :=
  (∀ i, (word g.receive i).denote a = (word provided i).denote b) ∧
  (∀ k < required.length, slotOf slotMap k < g.sends.length) ∧
  ∀ s,
    let B := bucketOf slotMap required.length s
    match B with
    | [] =>
        (g.slot s).enable.denote a = 0 ∧
        ∀ j, (word (g.slot s).args j).denote a = 0
    | [k] =>
        (g.slot s).enable.denote a = (lookupAt required k).enable.denote b ∧
        ∀ j, (word (g.slot s).args j).denote a = (word (lookupAt required k).args j).denote b
    | _ =>
        ((g.slot s).enable.denote a = 0 ∧
          (∀ j, (word (g.slot s).args j).denote a = 0) ∧
          ∀ k ∈ B, (lookupAt required k).enable.denote b = 0) ∨
        (∃ k ∈ B,
          (lookupAt required k).enable.denote b = 1 ∧
          (∀ k' ∈ B, k' ≠ k → (lookupAt required k').enable.denote b = 0) ∧
          (g.slot s).enable.denote a = 1 ∧
          ∀ j, (word (g.slot s).args j).denote a = (word (lookupAt required k).args j).denote b)

/-- Padding silence check for a grouped layout: when the entire row is inactive
(`activation = 0`), every send enable must vanish under `left`. Neither
`receive` nor send arguments need to vanish because `(1 - activation) * mult = 0`
and `enable = 0` already silence their LogUp contributions — matching ungrouped
`Activation.compile` and allowing selector-free 1-member `C2` compaction (`U4c`). -/
def PaddingCheck (g : Layout F) (left : Nat → Polynomial F) : Prop :=
  ∀ s ∈ List.range g.sends.length, ((g.slot s).enable.subst left).Identical (.const 0)

instance (g : Layout F) (left : Nat → Polynomial F) : Decidable (PaddingCheck g left) := sorry

def paddingCheckDecidableFast (g : Layout F) (left leftF : Nat → Polynomial F)
    (hleft : ∀ v, leftF v = (left v).simplify) : Decidable (PaddingCheck g left) := sorry

structure Checked (sources : List (Chip F)) (id : String → Except String Nat) where
  layout : Layout F
  certificate : Certificate sources layout
  finite : layout.FiniteCertificate
  packets : ∀ m ∈ layout.members, m.PacketCertificate id layout
  padding : PaddingCheck layout (layout.back none)

end Aiur.Optimized.Grouping

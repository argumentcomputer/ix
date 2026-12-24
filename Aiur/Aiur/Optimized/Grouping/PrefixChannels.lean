import Aiur.Optimized.Grouping.Packets

/-! # The source messages of a program are on prefix channels

CertiFRI's field-balance statements give lookup balance in the field, by fingerprint polynomial;
a fingerprint polynomial identifies a message up to trailing zeros. Grouped circuits rely on it:
a grouped slot carries its active member's message padded with zeros to the width of the slot
(`Checked.packet_sound`, `Checked.packet_complete`: `SamePackets` compares the zero-extended
words `word … j`), and an inactive row sends nothing (`Checked.padding_sound`). Balance up to
trailing zeros is balance of the messages themselves when no two different messages of the
program are equal up to trailing zeros. That holds when every message of the source chips is
on a prefix channel (`PrefixChannels`):

* its first two arguments are constants `(t, i)`, the channel, with `t ≠ 0`;
* the channel fixes the arity: two messages of one channel have the same length.

Two messages equal up to trailing zeros then agree at positions `0` and `1` (the tag survives
the trimming, being nonzero; the index is compared as a zero-extended word), so they are on one
channel, have one length, and are equal.

`messages` builds the receive `[1, call, inputs…, output…]`, each send
`[1, callee, args…, result…]` and each memory lookup `[2, width, address, value…]`, so the first
part holds by construction; the arity of a call channel is the width of the callee's signature,
which the sends must respect. `prefixChannelsOk` decides the Prop on the compiled sources.
-/

namespace Aiur.Optimized.Grouping

open Circuit

variable {F : Type} [Field F] [DecidableEq F]

/-- The channel `(t, i)` of a message whose first two arguments are constants, with its arity. -/
def channelOf (args : List (Polynomial F)) : Option ((F × F) × Nat) :=
  match args with
  | .const t :: .const i :: _ => some ((t, i), args.length)
  | _ => none

/-- The argument lists of every message of the source chips: each chip's receive and its
required lookups (`messages`). -/
def sourceMessages (id : String → Except String Nat) (sources : List (Chip F)) :
    Except String (List (List (Polynomial F))) := do
  let ms ← sources.mapM (messages id)
  return ms.flatMap fun (receive, required) => receive :: required.map (·.args)

/-- **Every message of the source chips is on a prefix channel**: its first two arguments are
constants with a nonzero first one, and two messages with the same two constants have the same
length. -/
def PrefixChannels (id : String → Except String Nat) (sources : List (Chip F)) : Prop :=
  ∃ msgs, sourceMessages id sources = .ok msgs ∧
    (∀ m ∈ msgs, ∃ t i, t ≠ 0 ∧ channelOf m = some ((t, i), m.length)) ∧
    ∀ m ∈ msgs, ∀ m' ∈ msgs, ∀ p n n',
      channelOf m = some (p, n) → channelOf m' = some (p, n') → n = n'

/-- The runnable check of `PrefixChannels`. -/
def prefixChannelsOk (id : String → Except String Nat) (sources : List (Chip F)) : Bool :=
  match sourceMessages id sources with
  | .error _ => false
  | .ok msgs =>
    let chans := msgs.map channelOf
    chans.all (fun c => match c with
        | some ((t, _), _) => t != 0
        | none => false) &&
      chans.all fun c => chans.all fun c' =>
        match c, c' with
        | some (p, n), some (p', n') => p != p' || n == n'
        | _, _ => true

end Aiur.Optimized.Grouping

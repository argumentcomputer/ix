import Aiur.Library.Blake3.BlockLoop

set_option autoImplicit false

/-! # The tree steps of BLAKE3 in `derive_key` mode

The aggregator's `StarkHash::b3_dk_*` gadgets hash in BLAKE3's `derive_key` material mode:
every compression takes the derived context key in place of the IV and carries the flag
`DERIVE_KEY_MATERIAL = 64` beside the tree flags. A parent node is
`compress(key, left ++ right, 0, 64, 64 | PARENT | ROOT?)`, flags `68` or `76`.

`StarkHash::b3_dk_next_layer` and `StarkHash::b3_dk_compress_layer` work on a stack of
chaining values (`Blake3::Layer`, top first). Their models here follow the stack:

* `nlM key root st d`: one pairing pass over `st` with `d` on top, returning the value left
  unpaired, if the count is odd, and the new stack;
* `clM key st`: the passes repeated until one value is left, the root pass flagged `ROOT`
  when it pairs the last two values.

`nlM_shape` gives the sizes, from which `clM` terminates. -/

namespace MultiStarkSource.Keyed

open _root_.Blake3.Pure (CV compress)

/-- The flags of a parent node in `derive_key` material mode: `64 | PARENT`, with `ROOT`
for the root. -/
def parentFlags (root : Bool) : UInt32 := if root then 76 else 68

/-- A parent node's chaining value under the key `key`. -/
def parentCV (key : CV) (root : Bool) (l r : CV) : CV :=
  compress key (l ++ r) 0 64 (parentFlags root)

/-- **`StarkHash::b3_dk_next_layer(key, layer, digest, root)`** on the stack `st` (top first)
with `d` above it: the value left unpaired, if the count is odd, and the new stack. -/
def nlM (key : CV) (root : Bool) : List CV → CV → Option CV × List CV
  | [], d => (some d, [])
  | other :: rest, d =>
    match nlM key false rest other with
    | (none, nl) => (some d, nl)
    | (some last, nl) => (none, parentCV key (root && nl.isEmpty) last d :: nl)

/-- The stack the next pass starts from: the new stack, with the pending value on top. -/
def resM : Option CV × List CV → List CV
  | (none, nl) => nl
  | (some x, nl) => x :: nl

theorem nlM_none_eq {key : CV} {root : Bool} {other d : CV} {rest nl : List CV}
    (hr : nlM key false rest other = (none, nl)) :
    nlM key root (other :: rest) d = (some d, nl) := by
  simp only [nlM, hr]

theorem nlM_some_eq {key : CV} {root : Bool} {other d last : CV} {rest nl : List CV}
    (hr : nlM key false rest other = (some last, nl)) :
    nlM key root (other :: rest) d = (none, parentCV key (root && nl.isEmpty) last d :: nl) := by
  simp only [nlM, hr]

/-- The value is pending exactly when the stack below `d` has odd length, and the new stack
holds half of the values. -/
theorem nlM_shape (key : CV) : ∀ (st : List CV) (d : CV) (root : Bool),
    ((nlM key root st d).1 = none ↔ st.length % 2 = 1) ∧
      (nlM key root st d).2.length = (st.length + 1) / 2
  | [], d, root => by simp [nlM]
  | other :: rest, d, root => by
    have ih := nlM_shape key rest other false
    rcases hr : nlM key false rest other with ⟨_ | last, nl⟩
    · rw [hr] at ih
      rw [nlM_none_eq hr]
      simp only [List.length_cons] at ih ⊢
      simp at ih ⊢
      omega
    · rw [hr] at ih
      rw [nlM_some_eq hr]
      simp only [List.length_cons] at ih ⊢
      simp at ih ⊢
      omega

/-- A pass shortens a stack of two values or more. -/
theorem resM_length_lt (key : CV) (root : Bool) (d : CV) (rest : List CV) (hne : rest ≠ []) :
    (resM (nlM key root rest d)).length < rest.length + 1 := by
  have sh := nlM_shape key rest d root
  have hpos := List.length_pos_iff.mpr hne
  rcases hr : nlM key root rest d with ⟨_ | x, nl⟩
  · rw [hr] at sh
    simp only [resM]
    simp at sh
    omega
  · rw [hr] at sh
    simp only [resM, List.length_cons]
    simp at sh
    omega

/-- **`StarkHash::b3_dk_compress_layer(key, layer)`** on the stack `st` (top first): passes
until one value is left. -/
def clM (key : CV) : List CV → CV
  | [] => key
  | [d] => d
  | d :: e :: rest => clM key (resM (nlM key true (e :: rest) d))
termination_by st => st.length
decreasing_by
  have := resM_length_lt key true d (e :: rest) (by simp)
  simp only [List.length_cons] at this ⊢
  omega

theorem clM_single (key d : CV) : clM key [d] = d := by
  rw [clM]

theorem clM_step (key d : CV) (rest : List CV) (hne : rest ≠ []) :
    clM key (d :: rest) = clM key (resM (nlM key true rest d)) := by
  match rest, hne with
  | e :: rest, _ => rw [clM]

end MultiStarkSource.Keyed

import IxCC.X86.Exe.CellsBytes
import IxCC.X86.Exe.Bytes.Proof.Spec
import IxCC.X86.Exe.Plain.Proof.SpecBig

/-! # Specification of the counted-cells standard-input shell (`X86.Exe.CellsBytes`)

What every finite trace of a counted-cells standard-input executable
(`X86.Exe.CellsBytes.writeChecked`) satisfies (`CellsBytesShows`), under `Process.Loaded`,
`Process.Syscall`, and `Process.Step`:

1. Confinement (`Bytes.startedB D`), or its refusal (`Bytes.ByteRefused D`).
2. Wrong argument count (`argc ≠ 1`): `Bytes.ReportsMsg .count`.
3. Reading standard input (`Bytes.ReadsTo cap []`), reporting `.tooLarge` / `.readFail` on full /
   error, or on `.eof bs`:
4. The two object calls as the model `callCellsBytes` makes them (`cx_init`, `Bytes.layList`, root
   on the list's word, readback via `Linked.observeBig`), and what the shell does with their
   outcome (`AfterCellsBytesInput`): printing arbitrary-size `Nat` or enum values (or reporting
   `.heap` if a big-`Nat` cell `≥ 2^63` has no scratch room in the heap for decimal conversion),
   reporting `.notValue` / failure messages, stopping with `[]` on timeout, or unconstrained after
   `.stuck`. -/

set_option autoImplicit false

namespace IxCC.X86.Exe.CellsBytes

open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.Process
open IxCC.X86.Exe.Plain (PrintsResult renderPlain PlainOutcome PlainCallMatchesBig writeSeq_nil)
open IxCC.X86.Exe.Bytes (Message ReportsMsg ByteRefused startedB ReadsTo ReadEnd ofPlain
  layList rootCallWords)
open IxCC.Sem (Result Obs Resource)

/-! ## The object's call on input bytes (arbitrary-size `Nat` / enum readback) -/

/-- **The object's call on input bytes `bs`** for a counted-cells standard-input executable:
`cx_init`, `Bytes.layList` on the returned bytes, the root on the list's word, and big-`Nat`
readback (`Linked.observeBig`). -/
def callCellsBytes (L : LinkedAt) (r : Linked.Root) (bs : List UInt8) (k : Nat) :
    Result (Option Obs) :=
  (L.linked.initCall k).bind fun v =>
    match layList L.linked.driver v.2.bytes bs with
    | none => .resource .heap
    | some (bytes', w) =>
      (rootCallWords L r [w] bytes' k).map fun v' => L.linked.observeBig r v'.1 v'.2

/-- The outcome of `callCellsBytes` on `bs` over drivers keeping the contract at both call sites
(`Driver.Ok textSize`). -/
def objCellsBytesCall (linked : Driver → Driver.Site → LinkedAt) (textSize : Nat)
    (result : ResultKind) (bs : List UInt8) (out : PlainOutcome) : Prop :=
  ∃ (D : Driver) (site : Driver.Site) (r : Linked.Root) (k : Nat),
    (linked D site).linked.roots[0]? = some r ∧
    D.Ok textSize ∧
    (D.withSite site).Ok textSize ∧
    PlainCallMatchesBig result (callCellsBytes (linked D site) r bs k) out

/-- What the counted-cells standard-input shell does after reading `bs` to EOF: identical to
`Bytes.AfterInput` except values use `PlainCallMatchesBig` (unbounded `Nat`) and big-`Nat` cell
rendering may report `.heap` if neither side of the cell in the heap has `20 * size + 64` bytes. -/
def AfterCellsBytesInput (linked : Driver → Driver.Site → LinkedAt) (textSize : Nat)
    (result : ResultKind) (bs : List UInt8) (ρ : List Sys) : Prop :=
  (∃ v, objCellsBytesCall linked textSize result bs (.value v) ∧
    ((PrintsResult result v ρ ∧ (ρ = [] ∨ (renderPlain result v).length < 2 ^ 63)) ∨
      2 ^ 63 ≤ v ∧ ReportsMsg .heap ρ)) ∨
  (objCellsBytesCall linked textSize result bs .notValue ∧ ReportsMsg .notValue ρ) ∨
  (∃ m, objCellsBytesCall linked textSize result bs (.fail m) ∧ ReportsMsg (ofPlain m) ρ) ∨
  (objCellsBytesCall linked textSize result bs .timeout ∧ ρ = []) ∨
  objCellsBytesCall linked textSize result bs .stuck

/-- **The observable trace specification of the counted-cells standard-input shell**. -/
def CellsBytesShows (linked : Driver → Driver.Site → LinkedAt) (textSize : Nat)
    (result : ResultKind) (D cap : Nat) (args : List (List Nat)) (σ : List Sys) : Prop :=
  ByteRefused D σ ∨
  σ <+: startedB D ∨
  ∃ ρ, σ = startedB D ++ ρ ∧
    (ReportsMsg .count ρ ∨
     args = [] ∧
      ((∃ out ρr, ReadsTo cap [] out ρr ∧ ρ <+: ρr) ∨
       ∃ out ρr ρ', ReadsTo cap [] out ρr ∧ ρ = ρr ++ ρ' ∧
        match out with
        | .full => ReportsMsg .tooLarge ρ'
        | .error => ReportsMsg .readFail ρ'
        | .eof bs => AfterCellsBytesInput linked textSize result bs ρ'))

/-- `AfterCellsBytesInput` at one model result `res`. -/
def ResArmsBytes (result : ResultKind) (res : Result (Option Obs)) (ρ : List Sys) : Prop :=
  (∃ v, PlainCallMatchesBig result res (.value v) ∧
    ((PrintsResult result v ρ ∧ (ρ = [] ∨ (renderPlain result v).length < 2 ^ 63)) ∨
      2 ^ 63 ≤ v ∧ ReportsMsg .heap ρ)) ∨
  (PlainCallMatchesBig result res .notValue ∧ ReportsMsg .notValue ρ) ∨
  (∃ m, PlainCallMatchesBig result res (.fail m) ∧ ReportsMsg (ofPlain m) ρ) ∨
  (PlainCallMatchesBig result res .timeout ∧ ρ = []) ∨
  PlainCallMatchesBig result res .stuck

theorem ResArmsBytes.lift {linked : Driver → Driver.Site → LinkedAt} {textSize : Nat}
    {result : ResultKind} {bs : List UInt8} {ρ : List Sys} {D : Driver} {site : Driver.Site}
    {r : Linked.Root} {k : Nat}
    (hroot : (linked D site).linked.roots[0]? = some r)
    (hD1 : D.Ok textSize) (hD2 : (D.withSite site).Ok textSize)
    (h : ResArmsBytes result (callCellsBytes (linked D site) r bs k) ρ) :
    AfterCellsBytesInput linked textSize result bs ρ := by
  have hmk : ∀ out, PlainCallMatchesBig result (callCellsBytes (linked D site) r bs k) out →
      objCellsBytesCall linked textSize result bs out :=
    fun out hm => ⟨D, site, r, k, hroot, hD1, hD2, hm⟩
  rcases h with ⟨v, hv, hp⟩ | ⟨hv, hp⟩ | ⟨m, hv, hp⟩ | ⟨hv, hp⟩ | hv
  · exact .inl ⟨v, hmk _ hv, hp⟩
  · exact .inr (.inl ⟨hmk _ hv, hp⟩)
  · exact .inr (.inr (.inl ⟨m, hmk _ hv, hp⟩))
  · exact .inr (.inr (.inr (.inl ⟨hmk _ hv, hp⟩)))
  · exact .inr (.inr (.inr (.inr (hmk _ hv))))

/-- The empty trace satisfies `ResArmsBytes` at every model result. -/
theorem resArmsBytes_nil (result : ResultKind) (res : Result (Option Obs)) :
    ResArmsBytes result res [] := by
  cases res with
  | timeout => exact .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
  | stuck => exact .inr (.inr (.inr (.inr rfl)))
  | trap => exact .inr (.inr (.inl ⟨.trap, rfl, writeSeq_nil 2 _ _⟩))
  | resource f =>
    cases f with
    | heap => exact .inr (.inr (.inl ⟨.heap, rfl, writeSeq_nil 2 _ _⟩))
    | stack => exact .inr (.inr (.inl ⟨.stack, rfl, writeSeq_nil 2 _ _⟩))
    | natOverflow => exact .inr (.inr (.inl ⟨.natOverflow, rfl, writeSeq_nil 2 _ _⟩))
  | ok o =>
    cases o with
    | none =>
      refine .inr (.inl ⟨?_, writeSeq_nil 2 _ _⟩)
      cases result <;> exact .inl rfl
    | some obs =>
      cases result with
      | nat =>
        cases obs with
        | nat v => exact .inl ⟨v, rfl, .inl ⟨writeSeq_nil 1 0 _, .inl rfl⟩⟩
        | ctor c fs =>
          exact .inr (.inl ⟨.inr ⟨.ctor c fs, rfl, fun _ h => by cases h⟩, writeSeq_nil 2 _ _⟩)
        | word w =>
          exact .inr (.inl ⟨.inr ⟨.word w, rfl, fun _ h => by cases h⟩, writeSeq_nil 2 _ _⟩)
        | bytes bs =>
          exact .inr (.inl ⟨.inr ⟨.bytes bs, rfl, fun _ h => by cases h⟩, writeSeq_nil 2 _ _⟩)
        | arr es =>
          exact .inr (.inl ⟨.inr ⟨.arr es, rfl, fun _ h => by cases h⟩, writeSeq_nil 2 _ _⟩)
      | enum n =>
        cases obs with
        | ctor c fs =>
          by_cases hck : fs = [] ∧ c < n
          · obtain ⟨rfl, hclt⟩ := hck
            exact .inl ⟨c, ⟨rfl, hclt⟩, .inl ⟨writeSeq_nil 1 0 _, .inl rfl⟩⟩
          · exact .inr (.inl ⟨.inr ⟨.ctor c fs, rfl, fun c' hc' heq => by
              cases heq; exact hck ⟨rfl, hc'⟩⟩, writeSeq_nil 2 _ _⟩)
        | nat v =>
          exact .inr (.inl ⟨.inr ⟨.nat v, rfl, fun _ _ h => by cases h⟩, writeSeq_nil 2 _ _⟩)
        | word w =>
          exact .inr (.inl ⟨.inr ⟨.word w, rfl, fun _ _ h => by cases h⟩, writeSeq_nil 2 _ _⟩)
        | bytes bs =>
          exact .inr (.inl ⟨.inr ⟨.bytes bs, rfl, fun _ _ h => by cases h⟩, writeSeq_nil 2 _ _⟩)
        | arr es =>
          exact .inr (.inl ⟨.inr ⟨.arr es, rfl, fun _ _ h => by cases h⟩, writeSeq_nil 2 _ _⟩)

end IxCC.X86.Exe.CellsBytes

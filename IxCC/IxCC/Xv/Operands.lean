import IxCC.Xv.Slots
import IxCC.Lir.Operands

/-!
# Xv operand metadata

The allocator's view of each instruction, derived from the
table row's slots through the same binding the executor uses
(`bindRow`), so the metadata cannot disagree with the semantics about
which operands are read and written.

- Every use is early and every definition late: a row reads all its inputs
  before it writes (`Op.exec`), and a definition may share a location with a
  use of the same instruction.
- A register argument in an r/m slot (`kinds` includes memory) is `any`: at
  Xl it may be a stack cell, read at the slot's width. A register-only slot
  and every address register are `reg`.
- A definition in an r/m slot of width 64 is `any`: an 8-byte store and a
  64-bit register write agree. A narrower definition is `reg`, since a
  32-bit register write zero-extends and a 4-byte store does not.
- A tied definition (a read-write slot) is `reuse i`, where `i` is its use's
  position in the operand list; the use is `any` or `reg` as for a
  definition of that slot, since it will be written in place.
- `call`, `ret` and `tail` operands are fixed by the internal convention
  (`Lir.Conv.argCon`, `resultCon`); `move` is `any` to `any`; `zero`
  defines a register.
- Implicit register operands (`div`'s `rax`/`rdx`, a shift's `cl`) are
  `fixed` to their register, uses and definitions alike.
- A fused `setcc`'s 8-bit destination is an early `reg` definition: its
  expansion (`xor d32, d32`, then the pair) writes it before the compare
  reads its uses, so it must not share a location with any of them.

Uses come first, in slot order, then definitions. Edge arguments are
block-parameter bindings, not operands (as at Lir). -/

namespace IxCC.Xv

open IxCC.Lir (Operand Kind Pos Con)

variable {ρ : Type}

def useAt (con : Con) (x : ρ) : Operand ρ := ⟨x, .use, .early, con⟩

def defAt (con : Con) (x : ρ) : Operand ρ := ⟨x, .define, .late, con⟩

/-- The constraint of a register read in slot `s`. -/
def readCon (s : X86.Slot) : Con := if s.kinds.contains .mem then .any else .reg

/-- The constraint of a register written in slot `s`. -/
def writeCon (s : X86.Slot) : Con :=
  if s.kinds.contains .mem && s.width == .w64 then .any else .reg

def boundUses : List (Bound ρ) → List (Operand ρ)
  | [] => []
  | b :: bs =>
      (match b with
        | .input s (.r a) => [useAt (readCon s) a]
        | .input _ (.m m) | .memory _ m => m.regs.map (useAt .reg)
        | .input _ (.i _) | .output .. | .fixedDef .. => []
        | .tied s a _ => [useAt (writeCon s) a]
        | .fixedUse i a | .fixedTied i a _ => [useAt (.fixed i.reg) a]) ++ boundUses bs

/-- An early definition: written before the instruction reads its uses. -/
def earlyDefAt (con : Con) (x : ρ) : Operand ρ := ⟨x, .define, .early, con⟩

/-- Definitions of bound slots; `i` is the position of the first slot's
first use, for `reuse`. With `zeroFirst` (a fused `setcc`), a narrow
register output is an early `reg` definition. -/
def boundDefs (zeroFirst : Bool := false) : Nat → List (Bound ρ) → List (Operand ρ)
  | _, [] => []
  | i, b :: bs =>
      (match b with
        | .output s x =>
            if zeroFirst && b.narrowOutput then [earlyDefAt .reg x] else [defAt (writeCon s) x]
        | .tied _ _ x => [defAt (.reuse i) x]
        | .fixedDef j x | .fixedTied j _ x => [defAt (.fixed j.reg) x]
        | _ => []) ++ boundDefs zeroFirst (i + (boundUses [b]).length) bs

def boundOperands (bs : List (Bound ρ)) (zeroFirst : Bool := false) : List (Operand ρ) :=
  boundUses bs ++ boundDefs zeroFirst 0 bs

/-- Positional operands fixed by the convention. -/
def conUses (con : Nat → Con) (xs : List ρ) : List (Operand ρ) :=
  xs.zipIdx.map fun (x, i) => useAt (con i) x

def conDefs (con : Nat → Con) (xs : List ρ) : List (Operand ρ) :=
  xs.zipIdx.map fun (x, i) => defAt (con i) x

/-- An operand that may sit in a register or a stack cell, made to sit in a
register: a chain's operands are registers (its rows run back to back, so a
spilled operand is reloaded before the chain by an ordinary move). -/
def regOnly (o : Operand ρ) : Operand ρ :=
  match o.con with
  | .any => { o with con := .reg }
  | _ => o

def VecInst.operands : VecInst ρ → List (Operand ρ)
  | .vload128 _ src => src.regs.map (useAt .reg)
  | .vstore128 dst _ => dst.regs.map (useAt .reg)
  | .vmovdFromGpr _ src | .vmovqFromGpr _ src => [useAt .reg src]
  | .vmovdToGpr dst _ | .vmovqToGpr dst _ | .vpmovmskb dst _ => [defAt .reg dst]
  | _ => []

/-- Operands of an instruction; `[]` if its row does not bind (which
`WellFormed` rejects). -/
def Inst.operands : Inst ρ → List (Operand ρ)
  | .op o defs args => ((bindRow o defs args).map boundOperands).getD []
  | .fused p pargs c defs cargs =>
      match bindRow p [] pargs, bindRow c defs cargs with
      | some pb, some cb => boundOperands (pb ++ cb) (zeroFirst := true)
      | _, _ => []
  | .chain parts =>
      ((bindParts parts).map fun bss => (boundOperands (bss.flatMap Prod.snd) (zeroFirst := true)).map regOnly).getD []
  | .move dst src => [useAt .any src, defAt .any dst]
  | .zero x => [defAt .reg x]
  | .vec16 _ dst s1 s2 =>
      (dst.regs ++ (s1.map Amode.regs).getD [] ++ (s2.map Amode.regs).getD []).map (useAt .reg)
  | .vec vi => vi.operands
  | .call _ args rets => conUses Lir.Conv.argCon args ++ conDefs Lir.Conv.resultCon rets
  | .externCall _ args rets => conUses Lir.Conv.argCon args ++ conDefs Lir.Conv.resultCon rets

/-- Operands of a terminator; edge arguments excluded. -/
def Term.operands : Term ρ → List (Operand ρ)
  | .jcc p pargs defs _ _ _ => ((bindRow p defs pargs).map boundOperands).getD []
  | .ret vs => conUses Lir.Conv.resultCon vs
  | .tail _ args => conUses Lir.Conv.argCon args
  | .jmp _ | .fail _ | .trap => []

/-! ## Substituting operands

`Inst.substitute ls i` gives `i` the operands `ls`, one per entry of
`i.operands` and in that order: the uses in argument order, then the
definitions. This is the substitution of the allocator's `apply`,
which never rewrites an instruction otherwise. `check-xv-select` checks
that substituting an instruction's own operands gives it back. -/

variable {σ : Type}

def takeOne : List σ → Option (σ × List σ)
  | x :: xs => some (x, xs)
  | [] => none

def Amode.substitute (a : Amode ρ) (ls : List σ) : Option (Amode σ × List σ) := do
  let (base, ls) ← match a.base with
    | none => pure (none, ls)
    | some .ctx => pure (some .ctx, ls)
    | some (.r _) => do
        let (x, ls) ← takeOne ls
        pure (some (.r x), ls)
  let (index, ls) ← match a.index with
    | none => pure (none, ls)
    | some (_, s) => do
        let (x, ls) ← takeOne ls
        pure (some (x, s), ls)
  pure ({ base, index, disp := a.disp }, ls)

def XArg.substitute (a : XArg ρ) (ls : List σ) : Option (XArg σ × List σ) :=
  match a with
  | .r _ => do
      let (x, ls) ← takeOne ls
      pure (.r x, ls)
  | .m am => do
      let (am, ls) ← am.substitute ls
      pure (.m am, ls)
  | .i w => pure (.i w, ls)

def substituteArgs : List (XArg ρ) → List σ → Option (List (XArg σ) × List σ)
  | [], ls => some ([], ls)
  | a :: as, ls => do
      let (a, ls) ← a.substitute ls
      let (as, ls) ← substituteArgs as ls
      pure (a :: as, ls)

/-- Substitute the arguments of each part of a chain in order: the parts' new
arguments and the operands left. -/
def substituteParts : List (X86.Op × List ρ × List (XArg ρ)) → List σ → Option (List (List (XArg σ)) × List σ)
  | [], ls => some ([], ls)
  | part :: parts, ls => do
      let (args, ls) ← substituteArgs part.2.2 ls
      let (argss, ls) ← substituteParts parts ls
      pure (args :: argss, ls)

/-- Give each part of a chain its new arguments and its definitions from `ls`,
in order; all of `ls` must be used. -/
def partsWithDefs : List (X86.Op × List ρ × List (XArg ρ)) → List (List (XArg σ)) → List σ →
    Option (List (X86.Op × List σ × List (XArg σ)))
  | [], [], [] => some []
  | part :: parts, args :: argss, ls =>
      if part.2.1.length ≤ ls.length then
        (fun rest => (part.1, ls.take part.2.1.length, args) :: rest) <$> partsWithDefs parts argss
          (ls.drop part.2.1.length)
      else none
  | _, _, _ => none

def optAmodeSubstitute (m : Option (Amode ρ)) (ls : List σ) : Option (Option (Amode σ) × List σ) :=
  match m with
  | none => some (none, ls)
  | some a => do
      let (a', ls) ← a.substitute ls
      pure (some a', ls)

def VecInst.substitute (ls : List σ) : VecInst ρ → Option (VecInst σ)
  | .vload128 d src => do
      let (src', rest) ← src.substitute ls
      guard rest.isEmpty
      pure (.vload128 d src')
  | .vstore128 dst s => do
      let (dst', rest) ← dst.substitute ls
      guard rest.isEmpty
      pure (.vstore128 dst' s)
  | .vmov d s => do guard ls.isEmpty; pure (.vmov d s)
  | .vzero d => do guard ls.isEmpty; pure (.vzero d)
  | .vbin op d s => do guard ls.isEmpty; pure (.vbin op d s)
  | .vshift op d imm => do guard ls.isEmpty; pure (.vshift op d imm)
  | .vpshufd d s imm => do guard ls.isEmpty; pure (.vpshufd d s imm)
  | .vmovdFromGpr d _ => match ls with | [x] => some (.vmovdFromGpr d x) | _ => none
  | .vmovdToGpr _ s => match ls with | [x] => some (.vmovdToGpr x s) | _ => none
  | .vmovqFromGpr d _ => match ls with | [x] => some (.vmovqFromGpr d x) | _ => none
  | .vmovqToGpr _ s => match ls with | [x] => some (.vmovqToGpr x s) | _ => none
  | .vpmovmskb _ s => match ls with | [x] => some (.vpmovmskb x s) | _ => none

def Inst.substitute (ls : List σ) : Inst ρ → Option (Inst σ)
  | .op o defs args => do
      let (args, rest) ← substituteArgs args ls
      guard (rest.length == defs.length)
      pure (.op o rest args)
  | .fused p pargs c defs cargs => do
      let (pargs, rest) ← substituteArgs pargs ls
      let (cargs, rest) ← substituteArgs cargs rest
      guard (rest.length == defs.length)
      pure (.fused p pargs c rest cargs)
  | .chain parts => do
      let (argss, rest) ← substituteParts parts ls
      .chain <$> partsWithDefs parts argss rest
  | .move .. =>
      match ls with
      | [src, dst] => some (.move dst src)
      | _ => none
  | .zero _ =>
      match ls with
      | [x] => some (.zero x)
      | _ => none
  | .vec16 vop dst s1 s2 => do
      let (dst', ls) ← dst.substitute ls
      let (s1', ls) ← optAmodeSubstitute s1 ls
      let (s2', ls) ← optAmodeSubstitute s2 ls
      guard ls.isEmpty
      pure (.vec16 vop dst' s1' s2')
  | .vec vi => .vec <$> vi.substitute ls
  | .call f args rets =>
      if ls.length == args.length + rets.length then
        some (.call f (ls.take args.length) (ls.drop args.length))
      else none
  | .externCall k args rets =>
      if ls.length == args.length + rets.length then
        some (.externCall k (ls.take args.length) (ls.drop args.length))
      else none

/-- A terminator with operands `ls` (as `Term.operands` orders them) and
edge arguments `edgeArgs`, one list per edge. -/
def Term.substitute (ls : List σ) (edgeArgs : List (List σ)) (t : Term ρ) : Option (Term σ) := do
  let edges ← if t.edges.length == edgeArgs.length then
      pure ((t.edges.zip edgeArgs).map fun (e, args) => ({ target := e.target, args } : Edge σ))
    else none
  match t, edges with
  | .jmp _, [e] => guard ls.isEmpty; pure (.jmp e)
  | .jcc p pargs defs c _ _, [e₁, e₂] => do
      let (pargs, rest) ← substituteArgs pargs ls
      guard (rest.length == defs.length)
      pure (.jcc p pargs rest c e₁ e₂)
  | .ret vs, [] => do guard (ls.length == vs.length); pure (.ret ls)
  | .tail f args, [] => do guard (ls.length == args.length); pure (.tail f ls)
  | .fail r, [] => do guard ls.isEmpty; pure (.fail r)
  | .trap, [] => do guard ls.isEmpty; pure .trap
  | _, _ => none

end IxCC.Xv

import IxCC.Ground.ExtRead

/-!
# The data-result grounding gate at word parameters (`groundCheckExtResW`)

`groundCheckExtRes` grounds root 0 at `n` `Nat` parameters. Here each parameter has a kind:
`none` for `Nat`, `some w` for a word of width `w` (`paramKindsOf?` reads them off the root's
declared binder types and refuses any other type). The gate passes the kinds' types to
`groundCheckExt`, which checks the root's stored kernel type against them, and decides the word
facts (`wordResFactsB`) of every listed width, whose tower constructors are seeded into the
closure. `groundCheckExtResRW` adds the reading facts and, for every listed width, the check
erasure makes before it unboxes a tower of that width (`Lam.Erase.Input.wordUnboxAtB`). Nothing
here is trusted: soundness is `IxCCCorrect.GroundExtResW`.
-/

set_option autoImplicit false

namespace IxCC.Correct

open Ix.Kernel
open IxCC.Src (Value Term CId Program Levels Width)
open IxCC.Grounding

/-- The first-order type of a parameter of kind `t`. -/
def paramTy : Option Width → FoTyExtP
  | none => .nat
  | some w => .word w

/-- The kinds of root `root`'s declared parameters, from its binder types: `Nat` is `none`, a
word of width `w` is `some w`; any other parameter type (an enumeration such as `Bool`, data, a
type, a dependent binder) is refused with its index. -/
def paramKindsOf? (p : Program) (root : CId) : Except String (List (Option Width)) :=
  match p.decl? root with
  | none => .error "argumentType: the root is not declared"
  | some d =>
    (Src.Term.pis d.type).1.zipIdx.mapM fun e =>
      match extTyOf? p 64 e.1.2 with
      | some .nat => .ok none
      | some (.word w) => .ok (some w)
      | _ => .error s!"argumentType: parameter {e.2} is not Nat or a word"

/-- The tower constructors of every listed width. -/
def paramSeeds (p : Program) (ts : List (Option Width)) : List CId :=
  ts.flatMap fun t =>
    match t with
    | some w => [p.wordCtor? w, p.known.bitVecOfFin, p.known.finMk].filterMap id
    | none => []

/-- **Grounding of a data root at word-or-`Nat` parameters**: `groundCheckExtRes` with the
parameter types `ts.map paramTy`, the listed widths' tower constructors seeded into the closure,
and `wordResFactsB` decided at every listed width. -/
def groundCheckExtResW (k : Src.KernelFront.Kernel) (src : Program) (ann : Src.Relevance.Ann)
    (ts : List (Option Width)) (target : Ixon.Address) :
    Except String (List FoTyExtP × FoTyExtP) :=
  match src.roots.head? with
  | none => .error "noRoot"
  | some (_, root) =>
    match extResOf? src root, extSchemaOf? src (resTermOf src root) with
    | some res, some sch =>
      let κ := keyMap k.rd
      let Sl := closureOfExt src root (paramSeeds src ts)
      let lpsOf := lpsMap k.acc.env κ
      let env' := selEnv src k.acc.env κ Sl
      let keyAt : Ixon.Address → Option KKey :=
        fun a => (k.acc.ctx.keyAt (Src.KernelFront.kaddr a)).toOption
      let aux? := arrayAuxOfEnv? k.acc.env keyAt
      if extResCanonB src env' sch κ lpsOf Sl aux? res then
        if ts.all fun t => t.all (wordResFactsB src env' sch κ lpsOf Sl) then
          groundCheckExt k src ann sch (ts.map paramTy) res target (paramSeeds src ts)
        else
          .error "argumentCanon: the environment does not store a parameter width's word facts"
      else
        .error "resultCanon: the environment does not store the result type's canonical facts"
    | none, _ => .error "resultType: the root's declared result is not a first-order data type"
    | _, none => .error "resultType: the program has no Nat, Prod, ByteArray or Array constant to build the result schema from"

/-- `groundCheckExtResW` with the reading facts at the result type it returns and erasure's
unboxing check at every listed width. -/
def groundCheckExtResRW (k : Src.KernelFront.Kernel) (src : Program) (ann : Src.Relevance.Ann)
    (ts : List (Option Width)) (target : Ixon.Address) (I : Lam.Erase.Input)
    (T : List Lam.CtorInfo) (ty0 : Option (Rt.Sig × Rt.FoTy)) :
    Except String (List FoTyExtP × FoTyExtP) :=
  if ts.all fun t => t.all I.wordUnboxAtB then
    match groundCheckExtResW k src ann ts target with
    | .ok sig =>
      if extReadOkB I T src ty0 sig.2 then .ok sig
      else .error "resultCanon: the result's constructors do not read back from the object's \
        observation (erasure layout or runtime tags)"
    | .error e => .error e
  else
    .error "argumentUnbox: erasure does not unbox a parameter width's word tower"

theorem groundCheckExtResRW_ok {k : Src.KernelFront.Kernel} {src : Program}
    {ann : Src.Relevance.Ann} {ts : List (Option Width)} {target : Ixon.Address}
    {I : Lam.Erase.Input} {T : List Lam.CtorInfo} {ty0 : Option (Rt.Sig × Rt.FoTy)}
    {sig : List FoTyExtP × FoTyExtP}
    (h : groundCheckExtResRW k src ann ts target I T ty0 = .ok sig) :
    groundCheckExtResW k src ann ts target = .ok sig ∧ extReadOkB I T src ty0 sig.2 = true ∧
      ∀ w, some w ∈ ts → I.wordUnboxAtB w = true := by
  unfold groundCheckExtResRW at h
  split at h
  · rename_i hu
    split at h
    · rename_i sig' hg
      split at h
      · cases h
        refine ⟨hg, by assumption, fun w hw => ?_⟩
        have := List.all_eq_true.1 hu _ hw
        simpa using this
      · cases h
    · cases h
  · cases h

end IxCC.Correct

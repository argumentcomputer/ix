module

public import IxCK.Kernel.Model.Inductives.ContSem
public import IxCK.Kernel.Model.Cover

public section

/-!
# `ContCover` from coverage

Coverage itself (`LfpCover`), its producers and the fold step's shape
that carries it live in `Model/Cover.lean`; this file is `contCover_of` —
how it discharges the `ContCover` premise (`ContSem.lean`) at a block's
positivity walk (`ex` = the walk's `ctx.names`).
-/

namespace Ix.Kernel.Model

variable {md : Ix.Kernel.Mode}
open Ix.Kernel (Env Name ConstantInfo NestCtx)

universe w

variable {V : Type w} [SetTheory V] {μ : Ix.Kernel.CheckMode}

/-- **`ContCover` from coverage** — how coverage discharges `ContSem`'s
premise at a block's positivity walk: the walk's context reads the environment
(its `find?`), the block being walked is the
exemption list, and coverage carries each recorded block's constructor
ownership (`LfpOwn`), which `nestContainer` at the walk's
context reads as at the environment's (`nestContainer_ctx`). -/
theorem contCover_of {env : (Env md)} {mp : EnvModelM V μ env} {ctx : (NestCtx md)}
    (h : LfpCover mp ctx.names) (hfind : ∀ n, ctx.find? n = env.find? n) :
    ContCover mp ctx where
  find := hfind
  cover := fun n cv caps hf hs hn hq =>
    h.cover n cv caps hf hs (by simpa using hn) hq
  block := fun D hD =>
    { nodup := h.nodup D hD
      all := h.all D hD
      ctors := fun c hc => by
        rw [nestContainer_ctx hfind]
        exact (h.own D hD).ctors c hc
      noCtors := fun c hc nP' hL => by
        rw [nestContainer_ctx hfind] at hL
        exact (h.own D hD).noCtors c hc nP' hL }

end Ix.Kernel.Model

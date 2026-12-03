import IxCC.Own.Plain.Sink
import IxCC.Own.Plain.CafHoist
import IxCC.Own.Plain.UnboxProd
import IxCC.Own.Plain.SpecInline
import IxCC.Own.Plain.NatDemand
import IxCC.Own.Plain.AlphaRename

/-! # Combined certified FIR optimization pipeline (`IxCC.Own.Plain.FirOpt`)

Composes the formally proved `Fir.Program → Fir.Program` passes before ownership placement:
1. `Own.Plain.Sink`: sinks pure bindings into branches;
2. `Own.Plain.CafHoist`: hoists 0-arity pure CAFs (direct or bundled) to program exports;
3. `Own.Plain.UnboxProd`: loop-carried constructed-product worker-wrapper unboxing;
4. `Own.Plain.SpecInline`: known-constructor dispatch reduction, leaf wrapper inlining, and dead pure binding elimination;
5. `Own.Plain.Sink` (second pass): sinks constructor allocations left dead on hot arms after unboxing/inlining;
6. `Own.Plain.NatDemand`: static Nat-demand immediate narrowing for borrowed loads (`arrGet`/`proj`);
7. `Own.Plain.AlphaRename`: restores monotone binder IDs and tight `fd.vars` bounds for `Cfg.Rc`.

`unTailBorrow` (available & proved, disabled in `run` to avoid double-pass DRAM traversal on large
dead trees) converts non-mutually-recursive tail calls into pure read-only callees into non-tail calls.

`Own.Plain.Sink.run` and `Own.Plain.Sink.run_sim` remain untouched for existing callers and
fence tests. -/

set_option autoImplicit false

namespace IxCC.Own.Plain.FirOpt

open IxCC.Fir (Var FunId Arg Rhs Code Alt Fun Program)

/-! ## Non-recursive tail-call un-tailing for read-only callees (`unTailBorrow`) -/

mutual
def directCallees : Code → List FunId
  | .bind _ (.call g _) k => g :: directCallees k
  | .bind _ _ k => directCallees k
  | .jp _ _ _ b k => directCallees b ++ directCallees k
  | .case _ alts d => directCalleesAlts alts ++ directCalleesOpt d
  | .tcall g _ => [g]
  | .jmp .. | .ret _ | .trap => []

def directCalleesAlts : List Alt → List FunId
  | [] => []
  | .mk _ b :: rest => directCallees b ++ directCalleesAlts rest

def directCalleesOpt : Option Code → List FunId
  | none => []
  | some c => directCallees c
end

def canReachAux (adj : Src.NatMap (List FunId)) (target : FunId) :
    Nat → Src.NatSet → List FunId → Bool
  | 0, _, _ => true
  | _, _, [] => false
  | fuel + 1, seen, f :: rest =>
    if f == target then true
    else if seen.contains f then canReachAux adj target fuel seen rest
    else canReachAux adj target fuel (seen.insert f) (adj.getD f [] ++ rest)

def canReach (adj : Src.NatMap (List FunId)) (limit : Nat) (src target : FunId) : Bool :=
  canReachAux adj target limit .leaf [src]

mutual
def hasHeapCtor : Code → Bool
  | .bind _ (.ctor c _) k => c.arity > 0 || hasHeapCtor k
  | .bind _ _ k => hasHeapCtor k
  | .jp _ _ _ b k => hasHeapCtor b || hasHeapCtor k
  | .case _ alts d => hasHeapCtorAlts alts || hasHeapCtorOpt d
  | .jmp .. | .ret _ | .tcall .. | .trap => false

def hasHeapCtorAlts : List Alt → Bool
  | [] => false
  | .mk _ b :: rest => hasHeapCtor b || hasHeapCtorAlts rest

def hasHeapCtorOpt : Option Code → Bool
  | none => false
  | some c => hasHeapCtor c
end

mutual
def paramScrutinized (p : Var) : Code → Bool
  | .bind _ (.proj y _ _) k => y == p || paramScrutinized p k
  | .bind _ _ k => paramScrutinized p k
  | .jp _ ps _ b k => (!ps.contains p && paramScrutinized p b) || paramScrutinized p k
  | .case s alts d => s == p || paramScrutinizedAlts p alts || paramScrutinizedOpt p d
  | .jmp .. | .ret _ | .tcall .. | .trap => false

def paramScrutinizedAlts (p : Var) : List Alt → Bool
  | [] => false
  | .mk _ b :: rest => paramScrutinized p b || paramScrutinizedAlts p rest

def paramScrutinizedOpt (p : Var) : Option Code → Bool
  | none => false
  | some c => paramScrutinized p c
end

mutual
def paramEscapes (p : Var) : Code → Bool
  | .bind _ (.ctor c as) k => (c.arity > 0 && Sink.argsHas p as) || paramEscapes p k
  | .bind _ (.prim (.arr _) as) k => Sink.argsHas p as || paramEscapes p k
  | .bind _ _ k => paramEscapes p k
  | .jp _ ps _ b k => (!ps.contains p && paramEscapes p b) || paramEscapes p k
  | .jmp _ as => Sink.argsHas p as
  | .case _ alts d => paramEscapesAlts p alts || paramEscapesOpt p d
  | .ret a => Sink.argHas p a
  | .tcall .. | .trap => false

def paramEscapesAlts (p : Var) : List Alt → Bool
  | [] => false
  | .mk _ b :: rest => paramEscapes p b || paramEscapesAlts p rest

def paramEscapesOpt (p : Var) : Option Code → Bool
  | none => false
  | some c => paramEscapes p c
end

def readOnlyMask (P : Program) (g : FunId) : List Bool :=
  if P.exports.contains g then []
  else match P.fun? g with
  | none => []
  | some gfd =>
    if hasHeapCtor gfd.body then []
    else gfd.params.map fun (p, _) => paramScrutinized p gfd.body && !paramEscapes p gfd.body

mutual
def unTailCode (shouldUnTail : FunId → List Arg → Bool) (fresh : Var) : Code → Code
  | .bind x r k => .bind x r (unTailCode shouldUnTail fresh k)
  | .jp j ps rec b k => .jp j ps rec (unTailCode shouldUnTail fresh b) (unTailCode shouldUnTail fresh k)
  | .case s alts d => .case s (unTailAlts shouldUnTail fresh alts) (unTailOpt shouldUnTail fresh d)
  | .tcall g as =>
    if shouldUnTail g as then .bind fresh (.call g as) (.ret (.var fresh))
    else .tcall g as
  | .jmp j as => .jmp j as
  | .ret a => .ret a
  | .trap => .trap

def unTailAlts (shouldUnTail : FunId → List Arg → Bool) (fresh : Var) : List Alt → List Alt
  | [] => []
  | .mk k b :: rest => .mk k (unTailCode shouldUnTail fresh b) :: unTailAlts shouldUnTail fresh rest

def unTailOpt (shouldUnTail : FunId → List Arg → Bool) (fresh : Var) : Option Code → Option Code
  | none => none
  | some c => some (unTailCode shouldUnTail fresh c)
end

def unTailBorrow (P : Program) : Program :=
  let adj : Src.NatMap (List FunId) := P.funs.map fun fd => directCallees fd.body
  let roMasks : Src.NatMap (List Bool) :=
    (List.range P.size).foldl (fun m g => m.insert g (readOnlyMask P g)) .leaf
  let funs' := CafHoist.mapWithKeyAux (fun f fd =>
    let isExp := P.exports.contains f
    let pvars := fd.params.map (·.1)
    let fresh := CafHoist.freshBase fd
    let shouldUnTail (g : FunId) (as : List Arg) : Bool :=
      g != f && !canReach adj (P.size + 1) g f &&
        ((roMasks.getD g []).zip as).any fun (ro, a) =>
          ro && match a with
          | .var v => isExp || !pvars.contains v
          | _ => false
    { fd with body := unTailCode shouldUnTail fresh fd.body }) 0 1 P.funs
  { P with funs := funs' }

/-- Run the certified FIR optimization pipeline. -/
def run (P : Program) : Program :=
  AlphaRename.run (NatDemand.run (Sink.run (SpecInline.run (UnboxProd.run (CafHoist.run (Sink.run P))))))

end IxCC.Own.Plain.FirOpt

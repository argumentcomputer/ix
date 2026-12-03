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

`Own.Plain.Sink.run` and `Own.Plain.Sink.run_sim` remain untouched for existing callers and
fence tests. -/

set_option autoImplicit false

namespace IxCC.Own.Plain.FirOpt

open IxCC.Fir (Program)

/-- Run the certified FIR optimization pipeline. -/
def run (P : Program) : Program :=
  AlphaRename.run (NatDemand.run (Sink.run (SpecInline.run (UnboxProd.run (CafHoist.run (Sink.run P))))))

end IxCC.Own.Plain.FirOpt

import IxCCAiur.Compression.Refine.EndToEnd.StreamPack16Check
import IxCCAiur.Compression.Refine.EndToEnd.FrontendBindingsCheck
import IxCCAiur.Compression.Refine.EndToEnd.StreamScalarCheck

/-! # Unfused execution of the packer

The output constructor comes from the same FIR body that the linked gate
checked. The pre-fusion expression comes from the first matching function
in the overlay. Check the actual argument and result representations.
-/

set_option autoImplicit false

namespace IxCC.AiurBackend.StreamBindings.Pack16

open IxCC.Fir (Program FunId CtorInfo)
open IxCC.Fir.Shape (ShapeCert)
open BigNatLower (BigNatPlan)
open BoundLink (funParamReps funRetRep)
open FrontendBindings (Pack16ModCand checkQuadU32 isByteOrNatRep pack16ModBody)
open Lower (Fn qualified funName qualifyExprF)

private def candidate (P : Program) (cert : ShapeCert) (fns : List Fn)
    (g : FunId) : Option Pack16ModCand := do
  let fd ← P.fun? g
  let out ← checkedResult fd.body
  let impl ← fns.find? fun f => qualified f.name == qualified (funName g)
  let .data d := funRetRep P cert g | none
  let data ← cert.data? d
  let [(_, sh :: _)] := data.ctors | none
  let .nat b := TypedRep.repOf P cert (TypedRep.scanFeatures P) sh | none
  return ⟨g, impl.params.map Prod.fst, funParamReps P cert g fd, d, out,
    ScalarEncoder.index P out, b⟩

def checks (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (fns : List Fn) (c : Pack16ModCand) : List (String × Bool) :=
  match P.fun? c.fid, fns.find? fun f => qualified f.name == qualified (funName c.fid) with
  | some fd, some wrapper =>
    [ ("body", checkedResult fd.body == some c.cOut)
    , ("args", fd.params.map Prod.fst == List.range 16)
    , ("quad", checkQuadU32 P cert c.dOut c.cOut c.idxOut c.bound)
    , ("names", c.pNames.length == 16 && Lower.allDistinct c.pNames)
    , ("reps", c.rIns.length == 16 && c.rIns.all isByteOrNatRep)
    , ("slots", checkBigSlotBridge P cert plan [c.dOut] c.fid)
    , ("input", funParamReps P cert c.fid fd == c.rIns)
    , ("output", funRetRep P cert c.fid == .data c.dOut)
    , ("params", wrapper.params.map Prod.fst == c.pNames)
    , ("adapter", qualifyExprF Driver.F wrapper.body == pack16ModBody Driver.F P cert c) ]
  | _, _ => [("missing", false)]

def checkUnfused (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (fns : List Fn) (g : FunId) : Bool :=
  (candidate P cert fns g).any fun c =>
    c.fid == g && (checks P cert plan fns c).all Prod.snd

end IxCC.AiurBackend.StreamBindings.Pack16

import IxCCAiur.Driver
import IxCCAiur.Compression.Refine.EndToEnd.StreamSlotCheck
import IxCCAiur.Compression.Refine.EndToEnd.StreamUtf8

/-! Structural checks for the linked UTF-8 scalar encoder. The comparisons use
the first matching pre-fusion function, just as the overlay evaluator does. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.StreamBindings.ScalarEncoder

open IxCC.Fir (Program FunId CtorInfo)
open IxCC.Fir.Shape (ShapeCert)
open Lower (Fn Expr funName qualified ctorNameOf hasDoubleColon natLimit)
open WitnessIO (DataByteListDesc dataByteListToStreamName dataByteListToStreamBody
  streamToDataByteListName streamToDataByteListBody)
open BigNatLower (BigNatPlan)
open BigNatWholeProof (bigFast paramBigReps retBigRep)
open TypedRep (dataName dataIsPtr dataFieldNeedsPtr repOf scanFeatures)

/-- Concrete constructor records are needed for FIR equality, including ownership modes. -/
structure Layout where
  d : Nat
  cn : CtorInfo
  cc : CtorInfo
  cf : CtorInfo
  ct : CtorInfo
  cp : String
  tl : String

def pinned : Layout :=
  ⟨417, ⟨.src 477, 0, 0, 0, []⟩, ⟨.src 478, 1, 2, 0, [.shared, .shared]⟩,
    ⟨.src 9838, 0, 0, 0, []⟩, ⟨.src 9839, 1, 0, 0, []⟩, "l103444", "l103445"⟩

def index (P : Program) (c : CtorInfo) : Nat :=
  P.ctors.findIdx (fun e => e.key == c.key)

def listDesc (P : Program) (d : Nat) (cn cc : CtorInfo) : DataByteListDesc :=
  ⟨dataName d, ctorNameOf (index P cn) cn.key, ctorNameOf (index P cc) cc.key⟩

def Layout.desc (l : Layout) (P : Program) : DataByteListDesc :=
  listDesc P l.d l.cn l.cc

def checkFn (fns : List Fn) (name : String) (ps : List String) (body : Expr) : Bool :=
  match fns.find? (fun f => qualified f.name == qualified name) with
  | some f => f.params.map Prod.fst == ps && f.body == body
  | none => false

def expr (desc : DataByteListDesc) (cp tl : String) : Expr :=
  .call (streamToDataByteListName desc) (some [])
    [.call "KernelPrim::utf8_encode_prepend" (some [])
      [.var cp, .call (dataByteListToStreamName desc) (some []) [.var tl]]]

def checkWrappers (P : Program) (fns : List Fn) (g : FunId) (l : Layout) : Bool :=
  let desc := l.desc P
  let toName := dataByteListToStreamName desc
  let fromName := streamToDataByteListName desc
  l.cp != l.tl &&
  !hasDoubleColon toName.toList && !hasDoubleColon fromName.toList &&
  checkFn fns toName ["xs"] (dataByteListToStreamBody desc) &&
  checkFn fns fromName ["s"] (streamToDataByteListBody desc) &&
  checkFn fns (funName g) [l.cp, l.tl] (expr desc l.cp l.tl)

/-- The wire and UTF-8 byte lists use the same two-constructor layout with
different natural-number bounds on their heads. -/
def checkList (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (d : Nat)
    (cn cc : CtorInfo) (sh : IxCC.Shape.Shape) (b : Nat) : Bool :=
  let feat := scanFeatures P
  match cert.data? d, P.ctors[index P cn]?, P.ctors[index P cc]? with
  | some D, some en, some ec =>
    D.ctors == [(cn.key, []), (cc.key, [sh, .data d])] &&
    !dataIsPtr P cert feat d && dataFieldNeedsPtr P cert feat d (.data d) &&
    cn.key != cc.key && (listDesc P d cn cc).nilCtor != (listDesc P d cn cc).consCtor &&
    en.key == cn.key && ec.key == cc.key && en.arity == 0 && ec.arity == 2 &&
    repOf P cert feat (sh) == .nat b && repOf P cert feat (.data d) == .data d &&
    256 ≤ b && checkDataIdsSlotClean P cert plan [d]
  | _, _, _ => false

def checkLayout (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (l : Layout) : Bool :=
  checkList P cert plan l.d l.cn l.cc (.natLt 256) 256

def checkPins (P : Program) (cf ct : CtorInfo) : Bool :=
  P.known.boolFalse == some cf.key && P.known.boolTrue == some ct.key &&
  P.ctorInfo? cf.key == some cf && P.ctorInfo? ct.key == some ct &&
  cf.key != ct.key && cf.arity == 0 && ct.arity == 0

theorem pins_of_check {P : Program} {cf ct : CtorInfo} (h : checkPins P cf ct = true) :
    CertifiedBindings23Concrete.FirBoolPins P cf ct := by
  simp only [checkPins, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, and_assoc] at h
  obtain ⟨hf, ht, hif, hit, hne, haf, hat⟩ := h
  exact ⟨hf, ht, hif, hit, hne, haf, hat⟩

def checkFir (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (g : FunId) (l : Layout) : Bool :=
  match P.fun? g with
  | none => false
  | some fd =>
    checkPins P l.cf l.ct &&
    l.cc.arity == 2 && fd.params.map Prod.fst == [0, 1] &&
    Driver.firCodeEq fd.body (StreamStrings.encodeCode l.cc l.cf l.ct) &&
    paramBigReps cert plan (bigFast P cert) g fd == [.base (.nat natLimit), .base (.data l.d)] &&
    retBigRep cert plan (bigFast P cert) g == .base (.data l.d)

def check (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (fns : List Fn)
    (g : FunId) (l : Layout) : Bool :=
  Lower.allDistinct (P.ctors.map (·.key)) && checkLayout P cert plan l &&
    checkFir P cert plan g l && checkWrappers P fns g l

end IxCC.AiurBackend.StreamBindings.ScalarEncoder

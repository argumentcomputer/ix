import Ix.Cert.Aggr.V7CatalogDecls
import Ix.Cert.Aggr.V7CatalogDispatch
import Ix.Cert.Aggr.V7ReceiptLinks

/-! # Ordered v7 cross-binding and catalog inputs

Shapes 15 and 16 take recursive children at slots zero and one. These
results track the two ordered rows to the corresponding child loads and
identify the stream used for both the public hash and the output parser.
The observations establish the checks that ran. Relating the loaded
preimages to off-circuit objects remains a separate obligation.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

namespace Ix.Cert.Aggr.V7Child
open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open _root_.MultiStark (F)
open _root_.Aggr (ChildKind)
open Ix.Cert.IxVMBridge (Digest16 aggrClaimFp)
open Ix.Cert.MultiStark (baseToFp)
open Ix.Cert.MultiStark.V7PureVerifier (bodyClaims)
open Ix.Cli.PureStarkVerifierKernel (v7Backend)
open Ix.Cli.PureStarkVerifier (aggrClaimsBytes)
open IxVM.Refinement (packDigest digestValue)
open PairChecks

namespace CatalogChecks

def preimage (s : Checked) (digest bytes : Val) (h h' : Heap F) : Prop :=
  ∃ cs, ObsFn (W s) "AggregationV7::aggr_load_preimage" [digest] h bytes h' cs ∧
    CatalogObs.«AggregationV7::aggr_load_preimage».Path s digest h bytes h' cs

def parsedEnv (s : Checked) (bytes ctx root asm : Val) (h h' : Heap F) : Prop :=
  ∃ cs, ObsFn (W s) "AggregationV7::aggr_parse_check_env" [bytes]
    h (.tuple [ctx, root, asm]) h' cs ∧
    CatalogObs.«AggregationV7::aggr_parse_check_env».Path s bytes
      h (.tuple [ctx, root, asm]) h' cs

def parsedCatalog (s : Checked) (bytes root : Val) (h h' : Heap F) : Prop :=
  ∃ cs, ObsFn (W s) "AggregationV7::aggr_parse_catalog" [bytes] h root h' cs ∧
    CatalogObs.«AggregationV7::aggr_parse_catalog».Path s bytes h root h' cs

def tree (s : Checked) (root leaves : Val) (h h' : Heap F) : Prop :=
  ∃ cs, ObsFn (W s) "AggregationV7::aggr_load_canonical_tree" [root] h leaves h' cs ∧
    CatalogObs.«AggregationV7::aggr_load_canonical_tree».Path s root h leaves h' cs

def part (s : Checked) (digest leaves : Val) (h h' : Heap F) : Prop :=
  ∃ cs, ObsFn (W s) "AggregationV7::aggr_catalog_part" [digest] h leaves h' cs ∧
    CatalogObs.«AggregationV7::aggr_catalog_part».Path s digest h leaves h' cs

def classOf (s : Checked) (ctx result : Val) (h h' : Heap F) : Prop :=
  ∃ cs, ObsFn (W s) "AggregationV7::aggr_context_class" [ctx] h result h' cs ∧
    CatalogObs.«AggregationV7::aggr_context_class».Path s ctx h result h' cs

def sameBase (s : Checked) (a b : Val) (h h' : Heap F) : Prop :=
  ∃ r cs, ObsFn (W s) "AggregationV7::aggr_assert_same_context_base" [a, b] h r h' cs ∧
    CatalogObs.«AggregationV7::aggr_assert_same_context_base».Path s a b h r h' cs

def merge (s : Checked) (a b c : Val) (h h' : Heap F) : Prop :=
  ∃ r cs, ObsFn (W s) "AggregationV7::aggr_assert_axioms_merge" [a, b, c] h r h' cs ∧
    CatalogObs.«AggregationV7::aggr_assert_axioms_merge».Path s a b c h r h' cs

def unionCheck (s : Checked) (a b c : Val) (h h' : Heap F) : Prop :=
  ∃ r cs, ObsFn (W s) "AggregationV7::aggr_assert_union" [a, b, c] h r h' cs ∧
    CatalogObs.«AggregationV7::aggr_assert_union».Path s a b c h r h' cs

/-- The output parser receives exactly the stream whose hash was packed
and compared with the parent commitment. -/
def output (s : Checked) (out : Digest16) (bytes : Val) (h h' : Heap F) : Prop :=
  ∃ idx len hash m n,
    returns s "StarkIO::read_byte_stream" [.field 2, idx, len] h bytes m ∧
    returns s "ChallengerV7::b2m16_hash_v7" [bytes] m hash n ∧
    returns s "AggregationV7::aggr_pack_digest" [hash] n (digestValue out) h'

end CatalogChecks

open CatalogChecks

def noAddress : Val := .construct CatalogObs.Names.«Options::Option<&[Field; 64]>» "None" []

/-- The roots must differ, and the output must be their ordered node hash.
The absence of assumptions is checked on all three parses. -/
def crossRoots (s : Checked) (lr rr dst la ra oa : Val) (h h' : Heap F) : Prop :=
  ∃ expected m₁ m₂ m₃ m₄ m₅,
    returns s "B2M16::address64_eq" [lr, rr] h (.field 0) m₁ ∧
    returns s "AggregationV7::aggr_node_hash" [lr, rr] m₁ expected m₂ ∧
    returns s "B2M16::address64_eq" [dst, expected] m₂ (.field 1) m₃ ∧
    returns s "AggregationV7::aggr_opt_address_eq" [la, noAddress] m₃ (.field 1) m₄ ∧
    returns s "AggregationV7::aggr_opt_address_eq" [ra, noAddress] m₄ (.field 1) m₅ ∧
    returns s "AggregationV7::aggr_opt_address_eq" [oa, noAddress] m₅ (.field 1) h'

/-- Two parsed contexts are converted to literal classes, compared and
used as the bindings of the two base-context checks on the output.
The output validator is the literal-class validator. -/
def CrossBindingJoin (s : Checked) (left right : Val) (out : Digest16) (h h' : Heap F) : Prop :=
  ∃ l r ls lb lx lv lr la rs rb rx rv rr ra lc rc bytes os ob ox dst oa
      m₁ m₂ m₃ m₄ m₅ m₆ m₇ m₈ m₉ m₁₀ m₁₁ m₁₂,
    preimage s left l h m₁ ∧ parsedEnv s l (.tuple [ls, lb, lx, lv]) lr la m₁ m₂ ∧
    preimage s right r m₂ m₃ ∧ parsedEnv s r (.tuple [rs, rb, rx, rv]) rr ra m₃ m₄ ∧
    classOf s (.tuple [ls, lb, lx, lv]) lc m₄ m₅ ∧
    classOf s (.tuple [rs, rb, rx, rv]) rc m₅ m₆ ∧
    returns s "B2M16::address64_eq" [lc, rc] m₆ (.field 1) m₇ ∧
    output s out bytes m₇ m₈ ∧
    parsedEnv s bytes (.tuple [os, ob, ox, .field 5]) dst oa m₈ m₉ ∧
    sameBase s (.tuple [ls, lc, lx, .field 5]) (.tuple [os, ob, ox, .field 5]) m₉ m₁₀ ∧
    sameBase s (.tuple [rs, rc, rx, .field 5]) (.tuple [os, ob, ox, .field 5]) m₁₀ m₁₁ ∧
    merge s lx rx ox m₁₁ m₁₂ ∧ crossRoots s lr rr dst la ra oa m₁₂ h'

private theorem outputValidator {s : Checked} {h h' : Heap F} {r : Val} {cs : Calls}
    {spec binding ax os ob ox ov : Val} (checked : checkFns s.src Catalog.program = true)
    (observation : ObsFn (W s) "AggregationV7::aggr_assert_same_context_base"
      [.tuple [spec, binding, ax, .field 5], .tuple [os, ob, ox, ov]] h r h' cs) :
    ov = .field 5 := by
  cases CatalogObs.«AggregationV7::aggr_assert_same_context_base».obs checked observation
  rename_i lhs rhs _ _ _ _ validator _ _ _
  cases lhs
  cases rhs
  exact validator.symm

/-- The two parsed parts and the authenticated output tree feed the
union check in exactly this order. -/
def CatalogJoin (s : Checked) (left right : Val) (out : Digest16) (h h' : Heap F) : Prop :=
  ∃ l r bytes root leaves m₁ m₂ m₃ m₄ m₅,
    part s left l h m₁ ∧ part s right r m₁ m₂ ∧
    output s out bytes m₂ m₃ ∧ parsedCatalog s bytes root m₃ m₄ ∧
    tree s root leaves m₄ m₅ ∧ unionCheck s l r leaves m₅ h'

/-- The same slot order applies to both controllers. The two independently
verified transparent bodies supply the complete public rows of these slots. -/
def CatalogInputs (s : Checked) (k : WrapKeys) (catalog : Bool) (vm self : Val)
    (h h' : Heap F) (left right : PairChild) (out : Digest16) : Prop :=
  ∃ l r m n,
    bodyClaims false (left.envelope.extract 141 left.envelope.size) = some #[l] ∧
    bodyClaims false (right.envelope.extract 141 right.envelope.size) = some #[r] ∧
    SlotRow s 0 1 vm self k.vmIdx.val k.aggrIdx.val
      (packDigest (Address.b2m16 k.allowed)) h (digestValue left.digest) m (l.toList.map baseToFp) ∧
    SlotRow s 1 1 vm self k.vmIdx.val k.aggrIdx.val
      (packDigest (Address.b2m16 k.allowed)) m (digestValue right.digest) n (r.toList.map baseToFp) ∧
    (if catalog then CatalogJoin else CrossBindingJoin) s
      (digestValue left.digest) (digestValue right.digest) out n h'

private theorem catalog_slot {s : Checked} {k : WrapKeys} {vm self d : Val} {slot : F}
    {h h' : Heap F} {child : PairChild} {words : List F}
    (actual : SlotRow s slot 1 vm self k.vmIdx.val k.aggrIdx.val
      (packDigest (Address.b2m16 k.allowed)) h d h' words)
    (expected : ChildClaim (child.kind.code : F) k.vmIdx.val k.aggrIdx.val
      (packDigest (Address.b2m16 k.allowed)) child.digest words) :
    child.kind = .aggr ∧ d = digestValue child.digest := by
  obtain ⟨_, _, _, _, _, _, typed, eq, _⟩ := actual
  obtain ⟨role, digest⟩ := childClaim_unique (l := .aggr) typed expected
  exact ⟨role.symm, eq.trans (congrArg digestValue digest)⟩

/-- Both slots must be aggregate proofs, including when the two verified
children have identical rows. The subtrace keeps the two invocations distinct. -/
theorem catalogInputs {s : Checked} {k : WrapKeys} {vm self r : Val}
    {h h' : Heap F} {cs calls : Calls} {catalog : Bool}
    {left right : PairChild} {out : Digest16}
    (checked : checkFns s.src Catalog.program = true)
    (leftOk : v7Backend.verifyV7Envelope false (left.key k) (left.wire k) left.envelope = .ok ())
    (rightOk : v7Backend.verifyV7Envelope false (right.key k) (right.wire k) right.envelope = .ok ())
    (wire : carriesPairBodies calls left.envelope right.envelope = true)
    (sub : cs.Sublist calls)
    (ob : ObsFn (W s) (catalogName catalog)
      [vm, self, natV k.vmIdx.val, natV k.aggrIdx.val,
        digestValue (packDigest (Address.b2m16 k.allowed)), digestValue out] h r h' cs) :
    left.kind = .aggr ∧ right.kind = .aggr ∧
    CatalogInputs s k catalog vm self h h' left right out := by
  obtain ⟨l, hl, claimL⟩ := PairChild.accepted leftOk
  obtain ⟨rrow, hr, claimR⟩ := PairChild.accepted rightOk
  unfold carriesPairBodies at wire
  rw [hl, hr] at wire
  have rows : pairRows calls = some (l.toList.map baseToFp, rrow.toList.map baseToFp) :=
    eq_of_beq wire
  cases catalog
  case' false =>
    cases CatalogObs.«AggregationV7::aggr_cross_binding».obs checked ob
    rename_i c0 c1 loadL parseL loadR parseR classL classR sameClass classEq
      _ _ read hash pack eq parsed ctxL ctxR mergeAxiom distinct distinctEq node sameRoot rootEq
      asmL asmLEq asmR asmREq asmOut asmOutEq ret heap trace
  case' true =>
    cases CatalogObs.«AggregationV7::aggr_catalog_join».obs checked ob
    rename_i c0 c1 partL partR _ _ read hash pack eq parsed treeOut union ret heap trace
  all_goals
    obtain ⟨sl, sr⟩ := pairSlotRows rows (by
      apply List.Sublist.trans _ sub
      rw [trace]
      apply List.Sublist.cons
      apply List.Sublist.append_left
      apply List.Sublist.cons
      exact List.sublist_append_left _ _) c0 c1
    obtain ⟨rol, dl⟩ := catalog_slot (k := k) (child := left) sl claimL
    obtain ⟨ror, dr⟩ := catalog_slot (k := k) (child := right) sr claimR
    rw [dl] at sl
    rw [dr] at sr
    rw [eq] at pack
    subst h'
    refine ⟨rol, ror, l, rrow, _, _, hl, hr, sl, sr, ?_⟩
  case false =>
    rw [dl] at loadL
    rw [dr] at loadR
    rw [classEq] at sameClass
    rw [distinctEq] at distinct
    rw [rootEq] at sameRoot
    rw [asmLEq] at asmL
    rw [asmREq] at asmR
    rw [asmOutEq] at asmOut
    have hv := outputValidator checked ctxL
    rw [hv] at parsed ctxL ctxR
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _,
      ⟨_, loadL, CatalogObs.«AggregationV7::aggr_load_preimage».obs checked loadL⟩,
      ⟨_, parseL, CatalogObs.«AggregationV7::aggr_parse_check_env».obs checked parseL⟩,
      ⟨_, loadR, CatalogObs.«AggregationV7::aggr_load_preimage».obs checked loadR⟩,
      ⟨_, parseR, CatalogObs.«AggregationV7::aggr_parse_check_env».obs checked parseR⟩,
      ⟨_, classL, CatalogObs.«AggregationV7::aggr_context_class».obs checked classL⟩,
      ⟨_, classR, CatalogObs.«AggregationV7::aggr_context_class».obs checked classR⟩,
      ⟨_, sameClass⟩,
      ⟨_, _, _, _, _, ⟨_, read⟩, ⟨_, hash⟩, ⟨_, pack⟩⟩,
      ⟨_, parsed, CatalogObs.«AggregationV7::aggr_parse_check_env».obs checked parsed⟩,
      ⟨_, _, ctxL, CatalogObs.«AggregationV7::aggr_assert_same_context_base».obs checked ctxL⟩,
      ⟨_, _, ctxR, CatalogObs.«AggregationV7::aggr_assert_same_context_base».obs checked ctxR⟩,
      ⟨_, _, mergeAxiom, CatalogObs.«AggregationV7::aggr_assert_axioms_merge».obs checked mergeAxiom⟩,
      _, _, _, _, _, _, ⟨_, distinct⟩, ⟨_, node⟩, ⟨_, sameRoot⟩,
      ⟨_, asmL⟩, ⟨_, asmR⟩, ⟨_, asmOut⟩⟩
  case true =>
    rw [dl] at partL
    rw [dr] at partR
    exact ⟨_, _, _, _, _, _, _, _, _, _,
      ⟨_, partL, CatalogObs.«AggregationV7::aggr_catalog_part».obs checked partL⟩,
      ⟨_, partR, CatalogObs.«AggregationV7::aggr_catalog_part».obs checked partR⟩,
      ⟨_, _, _, _, _, ⟨_, read⟩, ⟨_, hash⟩, ⟨_, pack⟩⟩,
      ⟨_, parsed, CatalogObs.«AggregationV7::aggr_parse_catalog».obs checked parsed⟩,
      ⟨_, treeOut, CatalogObs.«AggregationV7::aggr_load_canonical_tree».obs checked treeOut⟩,
      _, _, union, CatalogObs.«AggregationV7::aggr_assert_union».obs checked union⟩

section HelperChecks

variable {s : Checked} {h h' : Heap F} {bytes spec binding : Val}

private theorem observedByte {byte rest value : Val} {mid : Heap F} {a b : Calls}
    (read : ObsFn (W s) "AggregationV7::aggr_read_byte" [bytes] h (.tuple [byte, rest]) mid a)
    (cast : ObsFn (W s) "UInt8::to_field" [byte] mid value h' b) :
    returns s "AggregationV7::aggr_read_byte" [bytes] h (.tuple [value, rest]) h' := by
  obtain ⟨rfl, rfl, _⟩ := Obs.«UInt8::to_field».obs cast
  exact ⟨_, read⟩

/-- Both child preimages are read on channel 4. The stream returned
to the caller is the one hashed before the digest comparison. -/
theorem CatalogChecks.preimage.stream {digest : Val} (loaded : preimage s digest bytes h h') :
    ∃ idx len hash m n,
      returns s "StarkIO::read_byte_stream" [.field 4, idx, len] h bytes m ∧
      returns s "ChallengerV7::b2m16_hash_v7" [bytes] m hash n ∧
      returns s "AggregationV7::aggr_pack_digest" [hash] n digest h' := by
  obtain ⟨_, _, path⟩ := loaded
  cases path
  rename_i read hash packed eq ret last trace
  rw [eq] at packed
  subst_vars
  exact ⟨_, _, _, _, _, ⟨_, read⟩, ⟨_, hash⟩, ⟨_, packed⟩⟩

/-- The two CheckEnv parses expose their literal header and the very
validator used in the context comparison, followed by five fields and
the end of the stream. -/
theorem CatalogChecks.parsedEnv.fields {axioms validator root asm : Val}
    (parsed : parsedEnv s bytes (.tuple [spec, binding, axioms, validator]) root asm h h') :
    ∃ s₁ s₂ s₃ s₄ s₅ s₆ s₇ stop m₁ m₂ m₃ m₄ m₅ m₆ m₇,
      returns s "AggregationV7::aggr_read_byte" [bytes] h (.tuple [.field 229, s₁]) m₁ ∧
      returns s "AggregationV7::aggr_read_byte" [s₁] m₁ (.tuple [.field 4, s₂]) m₂ ∧
      returns s "AggregationV7::aggr_read_byte" [s₂] m₂ (.tuple [validator, s₃]) m₃ ∧
      returns s "AggregationV7::aggr_read_address" [s₃] m₃ (.tuple [spec, s₄]) m₄ ∧
      returns s "AggregationV7::aggr_read_address" [s₄] m₄ (.tuple [binding, s₅]) m₅ ∧
      returns s "AggregationV7::aggr_get_opt_address" [s₅] m₅ (.tuple [axioms, s₆]) m₆ ∧
      returns s "AggregationV7::aggr_read_address" [s₆] m₆ (.tuple [root, s₇]) m₇ ∧
      returns s "AggregationV7::aggr_get_opt_address" [s₇] m₇ (.tuple [asm, stop]) h' ∧
      loadValue h' stop = .ok (.construct CatalogObs.Names.«Lists::Node<Field>» "Nil" []) := by
  obtain ⟨_, _, path⟩ := parsed
  cases path
  rename_i tag b₀ e₀ fmt b₁ e₁ val b₂ _ _ _ _ _ _ specRead bindingRead ax rootRead asmRead stop ret last trace
  cases ret
  subst_vars
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    observedByte tag b₀, observedByte fmt b₁, observedByte val b₂,
    ⟨_, specRead⟩, ⟨_, bindingRead⟩, ⟨_, ax⟩, ⟨_, rootRead⟩, ⟨_, asmRead⟩, stop⟩

/-- The catalog stream checks both tag bytes, version 4 and validator 3,
then reads one address and requires the end of the stream. -/
theorem CatalogChecks.parsedCatalog.fields {root : Val}
    (parsed : parsedCatalog s bytes root h h') :
    ∃ s₁ s₂ s₃ s₄ stop m₁ m₂ m₃ m₄,
      returns s "AggregationV7::aggr_read_byte" [bytes] h (.tuple [.field 232, s₁]) m₁ ∧
      returns s "AggregationV7::aggr_read_byte" [s₁] m₁ (.tuple [.field 0, s₂]) m₂ ∧
      returns s "AggregationV7::aggr_read_byte" [s₂] m₂ (.tuple [.field 4, s₃]) m₃ ∧
      returns s "AggregationV7::aggr_read_byte" [s₃] m₃ (.tuple [.field 3, s₄]) m₄ ∧
      returns s "AggregationV7::aggr_read_address" [s₄] m₄ (.tuple [root, stop]) h' ∧
      loadValue h' stop = .ok (.construct CatalogObs.Names.«Lists::Node<Field>» "Nil" []) := by
  obtain ⟨_, _, path⟩ := parsed
  cases path
  rename_i t₀ b₀ e₀ t₁ b₁ e₁ fmt b₂ e₂ val b₃ e₃ rootRead stop ret last trace
  subst_vars
  exact ⟨_, _, _, _, _, _, _, _, _, observedByte t₀ b₀, observedByte t₁ b₁,
    observedByte fmt b₂, observedByte val b₃, ⟨_, rootRead⟩, stop⟩

/-- The committed root is compared with the canonical root of the very
leaves checked for nonemptiness and strict order. -/
theorem CatalogChecks.tree.fields {root leaves : Val}
    (loaded : tree s root leaves h h') :
    ∃ raw fields idx len stream body stop expected m₁ m₂ m₃ m₄ m₅ m₆ m₇,
      loadValue h root = .ok raw ∧
      returns s "B2M16::address64_to_fields" [raw] h fields m₁ ∧
      returns s "StarkIO::read_byte_stream" [.field 5, idx, len] m₁ stream m₂ ∧
      returns s "AggregationV7::aggr_read_byte" [stream] m₂ (.tuple [.field 226, body]) m₃ ∧
      returns s "AggregationV7::aggr_parse_tree_body" [body] m₃ (.tuple [leaves, stop]) m₄ ∧
      loadValue m₄ stop = .ok (.construct CatalogObs.Names.«Lists::Node<Field>» "Nil" []) ∧
      returns s CatalogObs.Names.«Lists::is_empty<&[Field; 64]>» [leaves] m₄ (.field 0) m₅ ∧
      runs s "AggregationV7::aggr_assert_strict_sorted" [leaves] m₅ m₆ ∧
      returns s "AggregationV7::aggr_canonical_root" [leaves] m₆ expected m₇ ∧
      returns s "B2M16::address64_eq" [expected, root] m₇ (.field 1) h' := by
  obtain ⟨_, _, path⟩ := loaded
  cases path
  rename_i ld fields _ _ read tag cast tagOk parse stop empty zero sorted canon check same ret last trace
  subst_vars
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ld, ⟨_, fields⟩, ⟨_, read⟩,
    observedByte tag cast, ⟨_, parse⟩, stop, ⟨_, empty⟩, ⟨_, _, sorted⟩, ⟨_, canon⟩, ⟨_, check⟩⟩

private theorem validator_cases {v x y prod : Val}
    (h3 : evalBinOp .sub v (.field 3) = .ok x)
    (h5 : evalBinOp .sub v (.field 5) = .ok y)
    (hm : evalBinOp .mul x y = .ok prod)
    (he : prod = .field 0) : v = .field 3 ∨ v = .field 5 := by
  cases v <;> simp only [evalBinOp, reduceCtorEq] at h3
  rename_i a
  cases h3
  cases h5
  cases hm
  have h : (a - 3) * (a - 5) = 0 := Value.field.inj he
  rcases mul_eq_zero.mp h with e | e
  · exact .inl (congrArg Value.field (sub_eq_zero.mp e))
  · exact .inr (congrArg Value.field (sub_eq_zero.mp e))

/-- Validator 5 passes the class itself. Only validator 3 may invoke
the binding-to-class helper, on the binding from this very context. -/
theorem CatalogChecks.classOf.fields {ax validator cls : Val}
    (ok : classOf s (.tuple [spec, binding, ax, validator]) cls h h') :
    (validator = .field 5 ∧ cls = binding ∧ h' = h) ∨
    (validator = .field 3 ∧ returns s "AggregationV7::aggr_binding_class" [binding] h cls h') := by
  obtain ⟨_, _, path⟩ := ok
  cases path
  · rename_i ctx _ _ _ _ eq heap _
    cases ctx
    exact .inl ⟨rfl, eq, heap⟩
  · rename_i ctx h3 h5 mul eq ne call _
    cases ctx
    exact .inr ⟨(validator_cases h3 h5 mul eq).resolve_right ne, _, call⟩

/-- The base comparison checks both addresses and equates validators. -/
theorem CatalogChecks.sameBase.fields {ax validator os ob ox ov : Val}
    (ok : sameBase s (.tuple [spec, binding, ax, validator]) (.tuple [os, ob, ox, ov]) h h') :
    validator = ov ∧ ∃ mid,
      returns s "B2M16::address64_eq" [spec, os] h (.field 1) mid ∧
      returns s "B2M16::address64_eq" [binding, ob] mid (.field 1) h' := by
  obtain ⟨_, _, _, path⟩ := ok
  cases path
  rename_i lhs rhs first e₀ second e₁ same _ last _
  cases lhs
  cases rhs
  rw [e₀] at first
  rw [e₁] at second
  subst h'
  exact ⟨same, _, ⟨_, first⟩, ⟨_, second⟩⟩

end HelperChecks

/-- The singleton branch allocates an empty tail and one Cons cell containing
the computed member address. Both pointers refer to those exact allocations. -/
def CatalogChecks.singleton (addr leaves : Val) (h h' : Heap F) : Prop :=
  let name := CatalogObs.Names.«Lists::Node<&[Field; 64]>»
  ∃ mid : Heap F, mid = h ++ [.construct name "Nil" []] ∧
    h' = mid ++ [.construct name "Cons" [addr, .ptr (.enum name) h.length]] ∧
    leaves = .ptr (.enum name) mid.length

/-- The part loader checks the actual byte tag. For a member it parses
CheckEnv, allows only validators 3 and 5, checks for no assumptions and
hashes the original stream into a singleton. The other branch parses a
complete catalog and checks the canonical tree for the parsed root. -/
theorem CatalogChecks.part.fields {s : Checked} {digest leaves : Val} {h h' : Heap F}
    (checked : checkFns s.src Catalog.program = true) (ok : part s digest leaves h h') :
    ∃ stream tag rest m n,
      preimage s digest stream h m ∧
      returns s "AggregationV7::aggr_read_byte" [stream] m (.tuple [tag, rest]) n ∧
      ((tag = .field 229 ∧
        ∃ spec binding ax validator root asm addr p q u,
          parsedEnv s stream (.tuple [spec, binding, ax, validator]) root asm n p ∧
          (validator = .field 3 ∨ validator = .field 5) ∧
          returns s "AggregationV7::aggr_opt_address_eq" [asm, noAddress] p (.field 1) q ∧
          returns s "ChallengerV7::b2m16_bytes_to_addr_v7" [stream] q addr u ∧
          singleton addr leaves u h') ∨
       (tag ≠ .field 229 ∧ ∃ root p,
          parsedCatalog s stream root n p ∧ tree s root leaves p h')) := by
  obtain ⟨_, _, path⟩ := ok
  cases path
  · rename_i load read cast parse h3 h5 mul prod assumptions good ret heap addr tail _
    rw [good] at assumptions
    exact ⟨_, _, _, _, _,
      ⟨_, load, CatalogObs.«AggregationV7::aggr_load_preimage».obs checked load⟩,
      observedByte read cast,
      .inl ⟨rfl, _, _, _, _, _, _, _, _, _, _,
        ⟨_, parse, CatalogObs.«AggregationV7::aggr_parse_check_env».obs checked parse⟩,
        validator_cases h3 h5 mul prod, ⟨_, assumptions⟩, ⟨_, addr⟩, _, tail, heap, ret⟩⟩
  · rename_i load read cast ne parse canonical _
    exact ⟨_, _, _, _, _,
      ⟨_, load, CatalogObs.«AggregationV7::aggr_load_preimage».obs checked load⟩,
      observedByte read cast,
      .inr ⟨ne, _, _,
        ⟨_, parse, CatalogObs.«AggregationV7::aggr_parse_catalog».obs checked parse⟩,
        ⟨_, canonical, CatalogObs.«AggregationV7::aggr_load_canonical_tree».obs checked canonical⟩⟩⟩

/-- The public shape read fixes the controller that consumes the two
independently verified children. Verification of the terminal envelope
binds both commitments at that same public entry. -/
theorem verifiedCatalogInputs {s : Checked} {k : WrapKeys} {r : EntryReceipt}
    {left right : PairChild} {zk : Bool} {zkKey : ByteArray}
    (dispatchChecked : checkFns s.src PairDispatch.program = true)
    (checked : checkFns s.src Catalog.program = true)
    (entry : r.observed s k)
    (identity : catalogIdentity k r.calls = true)
    (wire : carriesPairBodies r.calls left.envelope right.envelope = true)
    (leftOk : v7Backend.verifyV7Envelope false (left.key k) (left.wire k) left.envelope = .ok ())
    (rightOk : v7Backend.verifyV7Envelope false (right.key k) (right.wire k) right.envelope = .ok ())
    (rootOk : v7Backend.verifyV7Envelope zk (if zk then zkKey else k.selfKey)
      (aggrClaimsBytes k.allowed k.aggrIdx.val r.statement) r.envelope = .ok ()) :
    ReceiptTree.RootRow k zk r ∧ left.kind = .aggr ∧ right.kind = .aggr ∧
    ∃ catalog vm self mid, ShapeRead s (catalogShape catalog) mid ∧
      loadValue mid vm = .ok (keyCell k.vmKey) ∧
      loadValue mid self = .ok (keyCell k.selfKey) ∧
      CatalogInputs s k catalog vm self mid r.heap left right
        (packDigest (Address.b2m16 r.statement)) := by
  obtain ⟨row, body, words, _⟩ := Ix.Cert.IxVMBridge.V7Envelope.root rootOk
  obtain ⟨mode, vm, self, mid, cs, shape, hv, ha, sub, run⟩ :=
    catalogDispatch (s := s) (k := k) (statement := r.statement) dispatchChecked entry identity
  obtain ⟨leftKind, rightKind, slots⟩ :=
    catalogInputs (s := s) (k := k) (left := left) (right := right)
      (catalog := mode) (vm := vm) (self := self) (out := packDigest (Address.b2m16 r.statement))
      checked leftOk rightOk wire sub run
  exact ⟨⟨row, body, by simpa [aggrClaimFp] using congrArg List.length words, words⟩,
    leftKind, rightKind, mode, vm, self, mid, shape, hv, ha, slots⟩

/-- info: 'Ix.Cert.Aggr.V7Child.catalogInputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms catalogInputs

/-- info: 'Ix.Cert.Aggr.V7Child.CatalogChecks.preimage.stream' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CatalogChecks.preimage.stream

/-- info: 'Ix.Cert.Aggr.V7Child.CatalogChecks.parsedEnv.fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CatalogChecks.parsedEnv.fields

/-- info: 'Ix.Cert.Aggr.V7Child.CatalogChecks.parsedCatalog.fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CatalogChecks.parsedCatalog.fields

/-- info: 'Ix.Cert.Aggr.V7Child.CatalogChecks.tree.fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CatalogChecks.tree.fields

/-- info: 'Ix.Cert.Aggr.V7Child.CatalogChecks.classOf.fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CatalogChecks.classOf.fields

/-- info: 'Ix.Cert.Aggr.V7Child.CatalogChecks.sameBase.fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CatalogChecks.sameBase.fields

/-- info: 'Ix.Cert.Aggr.V7Child.CatalogChecks.part.fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CatalogChecks.part.fields

/-- info: 'Ix.Cert.Aggr.V7Child.verifiedCatalogInputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifiedCatalogInputs

end Ix.Cert.Aggr.V7Child

import IxCK.Kernel.Ixon.Prelude
import Ix.Address.Admission
import IxVM_A.Elab
import Aiur.Library.U8.StaticTables
import Aiur.Library.U32.Hints

/-! # Parameter checks in the IxVM-A kernel

The controls mirror the direct recursive occurrences and parameter telescopes
in `ModeledUniform.lean`. They exercise the Aiur parameter checks in isolation,
without model records or a claim harness. -/

namespace Tests.Ix.Kernel.ModeledAiur

open Lean Aiur IxVM_A

private def probe : Modules.Program Nat := aiur⟦
module ParameterDomains {
  fn reconstructed(raw: [Field; 32], reverse: Field) -> () {
    let a = (&(Blake3::address_from_fields(raw)));
    let flat = KernelModeled::reconstruct_flat(a, 1);
    assert_eq!(Lists::length(flat), 2, "reconstruction dropped a mutual member");
    let left = Lists::lookup(flat, reverse);
    let right = Lists::lookup(flat, 1 - reverse);
    let candidate = (&(Lists::Node::Cons(left, (&(Lists::Node::Cons(right, (&(Lists::Node::Nil))))))));
    KernelModeled::check_nested_aux(a, candidate, 1);
    ()
  }
  -- Empty stored rules are complete only if generation also reached the end.
  fn rule_count(missing: Field) -> () {
    let zero = (&(KernelTypes::KLevelNode::Zero));
    let ty = (&(KernelTypes::KExprNode::Srt(zero)));
    let addr = (&([UInt8::BYTE_0; 32]));
    let generated = match missing {
      0 => (&(Lists::Node::Nil)),
      _ => (&(Lists::Node::Cons(ty, (&(Lists::Node::Nil))))),
    };
    KernelCheck::compare_rules((&(Lists::Node::Nil)), generated, 0, 1, 0, addr,
      0, missing, 0, zero, ty, 0)
  }
  fn definition(r: Field, n: Field, result: Field, unsafe_flag: Field) -> () {
    let z = (&(KernelTypes::KLevelNode::Zero));
    let u = (&(KernelTypes::KLevelNode::Succ(z)));
    let t = (&(KernelTypes::KExprNode::Srt(z)));
    let ret = (&(KernelTypes::KExprNode::BVar(result)));
    let first = (&(KernelTypes::KExprNode::Lam(t, ret, u)));
    let v = match n {
      1 => first,
      _ => (&(KernelTypes::KExprNode::Lam(t, first, u))),
    };
    let safety = match unsafe_flag {
      0 => Ixon::DefinitionSafety::Safe,
      _ => Ixon::DefinitionSafety::Unsafe,
    };
    KernelRoles::validate_wrapper(r, KernelTypes::KConstantInfo::Defn(1, t, v, safety, 0))
  }
  fn bound(raw: [Field; 32], role: Field, shape_only: Field) -> () {
    let a = (&(Blake3::address_from_fields(raw)));
    let index = RBTreeMap::rbtree_map_insert(a, role + 1, RBTreeMap::RBTreeMap::Nil);
    let table = (&(KernelRoles::RoleTableNode::Mk(a,
      KernelRoles::RoleMap::Node(1, role, a,
        (&(KernelRoles::RoleMap::Nil)), (&(KernelRoles::RoleMap::Nil))),
      index, KernelRoles::RoleMap::Nil)));
    let limit = KernelRoles::group_validation_limit(KernelRoleSpec::role_group(role));
    let rc = (&(KernelRoles::RoleCtxNode::Mk(table, limit, RBTreeMap::RBTreeMap::Nil)));
    match shape_only {
      1 => {  KernelRoles::validate_wrapper(role, (*(Ingress::get_ci(a)))) },
      _ => {  KernelRoles::validate_role(rc, table, role) },
    }
  }
  fn consume(raw: [Field; 32], role: Field, args: Field, expected: Field) -> () {
    let w = (&(Blake3::address_from_fields(raw)));
    let idx = RBTreeMap::rbtree_map_insert(w, role + 1, RBTreeMap::RBTreeMap::Nil);
    let rc = (&(KernelRoles::RoleCtxNode::Assumed((&(KernelRoles::RoleTableNode::Mk(
      w, KernelRoles::RoleMap::Nil, idx, KernelRoles::RoleMap::Nil))), RBTreeMap::RBTreeMap::Nil)));
    let z = (&(KernelTypes::KLevelNode::Zero));
    let t = (&(KernelTypes::KExprNode::Srt(z)));
    let head = (&(KernelTypes::KExprNode::Const(w, (&(Lists::Node::Cons(z, (&(Lists::Node::Nil))))))));
    let applied = (&(KernelTypes::KExprNode::App(head, t)));
    let e = match args {
      1 => applied,
      _ => (&(KernelTypes::KExprNode::App(applied, t))),
    };
    let (used, out) = KernelCheck::consume_wrapper(rc, e);
    assert_eq!(used, expected, "wrapper consumption disagrees");
    match used {
      0 => {  assert_eq!(KernelCheck::kexpr_struct_eq(out, e), 1, "changed unconsumed expression"); () },
      _ => {  assert_eq!(KernelCheck::kexpr_struct_eq(out, t), 1, "wrong argument"); () },
    }
  }

  -- A prior field and an inner arrow shift the parameter by two.
  fn depth(under: Field, arg: Field, wrap: Field) -> () {
    let z = (&(KernelTypes::KLevelNode::Zero));
    let prop = (&(KernelTypes::KExprNode::Srt(z)));
    let root = (&(KernelTypes::KExprNode::Forall(prop, prop, z)));
    let (_, ptypes) = KernelCheck::peel_n_foralls_with_types(root, 1, (&(Lists::Node::Nil)));
    let types = match under {
      0 => ptypes,
      _ => (&(Lists::Node::Cons(prop, (&(Lists::Node::Cons(prop, ptypes)))))),
    };
    let v = (&(KernelTypes::KExprNode::BVar(arg)));
    let a = match wrap {
      0 => v,
      _ => (&(KernelTypes::KExprNode::App((&(KernelTypes::KExprNode::Lam(prop,
        (&(KernelTypes::KExprNode::BVar(0))), z))), v))),
    };
    let args = (&(Lists::Node::Cons(a, (&(Lists::Node::Nil)))));
    KernelCheck::assert_occ_param_bvars(args, 1, Lists::length(types), 0)
  }
  -- The domain of Right.mk reduces to Prop in all four cases. Left can
  -- appear in the discarded type or value, before the parameter binder.
  fn erased(mode: Field) -> () {
    let z = (&(KernelTypes::KLevelNode::Zero));
    let prop = (&(KernelTypes::KExprNode::Srt(z)));
    let v = (&(KernelTypes::KExprNode::BVar(0)));
    let a = (&([UInt8::BYTE_0; 32]));
    let b = (&([UInt8::BYTE_1; 32]));
    let members = (&(Lists::Node::Cons(a, (&(Lists::Node::Cons(b, (&(Lists::Node::Nil))))))));
    let left = (&(KernelTypes::KExprNode::Const(a, (&(Lists::Node::Nil)))));
    let right = (&(KernelTypes::KExprNode::Const(b, (&(Lists::Node::Nil)))));
    let all_q = (&(KernelTypes::KExprNode::Forall(prop, v, z)));
    let wrong = (&(KernelTypes::KExprNode::App(left, all_q)));
    let t = match mode {
      0 => (&(KernelTypes::KExprNode::Let(prop, all_q, prop))),
      1 => (&(KernelTypes::KExprNode::Let(prop, wrong, prop))),
      2 => {
        let ignore = (&(KernelTypes::KExprNode::Lam(prop, prop, z)));
        let ty = (&(KernelTypes::KExprNode::App(ignore, wrong)));
        (&(KernelTypes::KExprNode::Let(ty, all_q, prop)))
      },
      _ => {
        let arrow = (&(KernelTypes::KExprNode::Forall(prop, prop, z)));
        let uniform = (&(KernelTypes::KExprNode::Lam(prop, (&(KernelTypes::KExprNode::App(left, v))), z)));
        (&(KernelTypes::KExprNode::Let(arrow, uniform, prop)))
      },
    };
    let result = (&(KernelTypes::KExprNode::App(right, v)));
    let ctor = (&(KernelTypes::KExprNode::Forall(t, result, z)));
    KernelModeled::check_uniform_occs(ctor, members, 0, 1, 0, (&(Lists::Node::Nil)))
  }
  -- In a let body under parameter p, T p is the prefix and the index
  -- contains a second occurrence whose parameter is checked separately.
  fn index(level: Field, arg: Field) -> () {
    let z = (&(KernelTypes::KLevelNode::Zero));
    let prop = (&(KernelTypes::KExprNode::Srt(z)));
    let p = (&(KernelTypes::KExprNode::BVar(1)));
    let a = (&([UInt8::BYTE_0; 32]));
    let members = (&(Lists::Node::Cons(a, (&(Lists::Node::Nil)))));
    let u = (&(KernelTypes::KLevelNode::Param(level)));
    let head = (&(KernelTypes::KExprNode::Const(a, (&(Lists::Node::Cons(u, (&(Lists::Node::Nil))))))));
    let applied = (&(KernelTypes::KExprNode::App(head, p)));
    let idx = (&(KernelTypes::KExprNode::App(head, (&(KernelTypes::KExprNode::BVar(arg))))));
    let body = (&(KernelTypes::KExprNode::App(applied, idx)));
    let e = (&(KernelTypes::KExprNode::Let(prop, (&(KernelTypes::KExprNode::BVar(0))), body)));
    KernelModeled::check_uniform_occs(e, members, 1, 1, 1, (&(Lists::Node::Nil)))
  }
  -- A single former T : Type → Type. The route scan peels the parameter
  -- and finds no nested occurrence. G2 must still inspect its raw domain.
  fn native(mode: Field) -> () {
    let a = (&([UInt8::BYTE_0; 32]));
    let z = (&(KernelTypes::KLevelNode::Zero));
    let u = (&(KernelTypes::KLevelNode::Succ(z)));
    let prop = (&(KernelTypes::KExprNode::Srt(z)));
    let ty = (&(KernelTypes::KExprNode::Srt(u)));
    let v = (&(KernelTypes::KExprNode::BVar(0)));
    let parent = (&(KernelTypes::KExprNode::Const(a, (&(Lists::Node::Nil)))));
    let f = (&(KernelTypes::KExprNode::Forall(ty, ty, u)));
    let lam = (&(KernelTypes::KExprNode::Lam(f, ty, u)));
    let x = match mode { 1 => prop, 2 => prop, _ => v, };
    let occ = (&(KernelTypes::KExprNode::App(parent, x)));
    let arg = (&(KernelTypes::KExprNode::Lam(ty, occ, u)));
    let d = match mode {
      2 => (&(KernelTypes::KExprNode::Let(ty, occ, ty))),
      3 => (&(KernelTypes::KExprNode::Let(ty, prop, ty))),
      _ => (&(KernelTypes::KExprNode::App(lam, arg))),
    };
    let result = (&(KernelTypes::KExprNode::App(parent, v)));
    let end_ty = match mode {
      4 => {
        let shifted = (&(KernelTypes::KExprNode::App(parent, (&(KernelTypes::KExprNode::BVar(1))))));
        (&(KernelTypes::KExprNode::Forall(v, shifted, u)))
      },
      _ => result,
    };
    let ctor = (&(KernelTypes::KExprNode::Forall(d, end_ty, u)));
    let members = (&(Lists::Node::Cons(a, (&(Lists::Node::Nil)))));
    let body = KernelCheck::peel_n_foralls(ctor, 1);
    assert_eq!(KernelWhnf::se_mentions(body, members), 1, "missing return head");
    assert_eq!(KernelModeled::nested_scan(body, members), 0, "modeled route");
    KernelCheck::check_positivity(ctor, 1, a)
  }
  -- The first two spellings denote Prop and the last denotes Type.
  fn domain(mode: Field) -> KernelTypes::KExpr {
    let z = (&(KernelTypes::KLevelNode::Zero));
    let lvl = match mode {
      0 => z,
      1 => (&(KernelTypes::KLevelNode::Max(z, z))),
      _ => (&(KernelTypes::KLevelNode::Succ(z))),
    };
    (&(KernelTypes::KExprNode::Srt(lvl)))
  }
  fn domains(peer: Field, ctor: Field) -> () {
    let zero_addr = (&([UInt8::BYTE_0; 32]));
    let rc = (&(KernelRoles::RoleCtxNode::Assumed((&(KernelRoles::RoleTableNode::Mk(
      zero_addr, KernelRoles::RoleMap::Nil, RBTreeMap::RBTreeMap::Nil,
      KernelRoles::RoleMap::Nil))), RBTreeMap::RBTreeMap::Nil)));
    let z = (&(KernelTypes::KLevelNode::Zero));
    let base = (&(KernelTypes::KExprNode::Forall(domain(0), domain(0), z)));
    let next = (&(KernelTypes::KExprNode::Forall(domain(peer), domain(0), z)));
    let typ = (&(KernelTypes::KExprNode::Forall(domain(ctor), domain(0), z)));
    KernelCheck::check_param_agreement(rc, base, next, 1);
    KernelCheck::check_param_agreement(rc, next, typ, 1)
  }
}
⟧

/-- Prepare the fixture and kernel from the imported Aiur declarations. The
table bodies come from the checked Goldilocks tables shared with IxVM-A. -/
private def source (env : Lean.Environment) : Except String (Generic.Source F) := do
  let input := (← IxVM_A.Elab.moduleProgram env).append (probe.toField F)
  let (world, _) ← Modules.collect input ["ParameterDomains::domains", "ParameterDomains::depth",
    "ParameterDomains::erased", "ParameterDomains::index", "ParameterDomains::native",
    "ParameterDomains::definition", "ParameterDomains::consume", "ParameterDomains::bound",
    "ParameterDomains::rule_count", "ParameterDomains::reconstructed"]
  let assembly ← Modules.assemble input world
  let headers := { assembly.program with
    tables := assembly.program.tables.map fun t => { t with rows := [] } }
  let src ← Generic.prepare headers
  return ⟨src.program, Library.U8.StaticTables.coreTables, Library.U8.StaticTables.tablesChecked⟩

private def check (src : Generic.Source F) (entry : String) (args : List Nat)
    (rejection : Option String := none) : MetaM Unit := do
  match src.run ("ParameterDomains::" ++ entry) (args.map fun n => .field n)
      (hints := src.checkedHints (Library.U32.hints (·.val))), rejection with
  | .ok _, none => pure ()
  | .error msg, some expected =>
    unless msg.contains expected do throwError "{entry} {args}: expected {expected}, got {msg}"
  | .error msg, none => throwError "{entry} {args}: {msg}"
  | .ok _, some expected => throwError "{entry} {args}: accepted, expected {expected}"

private def wrapperBytes (name : Ix.Kernel.Role) : MetaM ByteArray := do
  let .ok table := Ix.Kernel.Reader.defaultTable | throwError "invalid default role table"
  let some address := table.addressOf? name | throwError "missing wrapper role"
  let some (_, hex) := Ix.Kernel.Reader.RoleData.closure.find? (·.1 == toString address)
    | throwError "missing committed wrapper"
  let some bytes := bytesOfHex hex | throwError "malformed committed wrapper"
  return bytes

private def runWrapper (src : Generic.Source F) (entry : String) (bytes : ByteArray)
    (args : List (SourceValue F)) (reject : Option String := none) : MetaM Unit := do
  let address := Address.blake3Pure bytes
  let hints : HintDispatcher F := fun channel key =>
    match channel, key with
    | "ixvm.io.info", .tuple [.field _, _] => .ok (.tuple [.field 0, .field bytes.size])
    | "ixvm.io.read", .tuple [.field _, .field i] =>
      if h : i.val < bytes.size then .ok (.field bytes[i.val].toNat) else .error .unavailable
    | "ixvm.io.tag", _ => .ok (.field 0)
    | "bytes_le", .field x =>
      .ok (.tuple ((List.range 8).map fun i => .field ((x.val / 256^i) % 256 : Nat)))
    | _, _ => .error (.message s!"unexpected hint {channel}")
  let raw : List (SourceValue F) := address.hash.data.toList.map fun byte => .field (byte.toNat : F)
  match src.run ("ParameterDomains::" ++ entry) (.tuple raw :: args)
      (hints := src.checkedHints (Library.U32.hints (·.val) hints)), reject with
  | .ok _, none => pure ()
  | .error msg, some expected =>
    unless msg.contains expected do throwError "{entry}: expected {expected}, got {msg}"
  | .error msg, none => throwError "{entry}: {msg}"
  | .ok _, some expected => throwError "{entry}: accepted, expected {expected}"

private def checkWrapper (src : Generic.Source F) (name : Ix.Kernel.Role)
    (asRole : Ix.Kernel.Role) (args expected : Nat) : MetaM Unit := do
  runWrapper src "consume" (← wrapperBytes name) [.field asRole.idx, .field args, .field expected]

/-- A well-scoped identity body and the correct arity cannot justify a
different codomain. Both records have their own content address. -/
private def checkUnusedWrapper (src : Generic.Source F) : MetaM Unit := do
  let bytes ← wrapperBytes .outParam
  let .ok c := Ixon.deConstantExact bytes | throwError "could not decode outParam"
  let .defn d := c.info | throwError "outParam is not a definition"
  let wrong := { c with
    univs := #[.var 0, .succ (.var 0)]
    info := .defn { d with typ := .all (.sort 0) (.sort 1) } }
  let bad := Ixon.serConstant wrong
  let .ok _ := Ixon.Canonical.deConstant 1024 1024 bad | throwError "noncanonical wrapper fixture"
  let role : SourceValue F := .field Ix.Kernel.Role.outParam.idx
  runWrapper src "bound" bytes [role, .field 0]
  runWrapper src "bound" bad [role, .field 1]
  runWrapper src "bound" bad [role, .field 0] (some "inferred type is not def-eq to the expected type")

/-- The only available inputs are the primary block and its projections on
channel 2. A permutation has the same size and auxiliary count as the original. -/
private def checkReconstruction (src : Generic.Source F) : MetaM Unit := do
  let ind : Ixon.Inductive := ⟨false, 1, 0, 0, .sort 0, #[]⟩
  let block := Ixon.serConstant ⟨.muts #[.indc ind, .indc ind], #[], #[], #[.var 0], #[]⟩
  let address := Address.blake3Pure block
  let proj (i : UInt64) := Ixon.serConstant ⟨.iPrj ⟨i, address⟩, #[], #[], #[], #[]⟩
  let bytes := block ++ proj 0 ++ proj 1
  let records := [(block, 0), (proj 0, block.size), (proj 1, block.size + (proj 0).size)]
  let hints : HintDispatcher F := fun channel key =>
    match channel, key with
    | "ixvm.io.info", .tuple [.field ch, .tuple hash] =>
      if ch.val != 2 then .error (.message "only channel 2 is available") else
      let addr := hash.map fun v => match v with | .field u => u.val.toUInt8 | _ => 0
      match records.find? (fun (bs, _) => (Address.blake3Pure bs).hash.data.toList == addr) with
      | some (bs, pos) => .ok (.tuple [.field pos, .field bs.size])
      | none => .error (.message "unexpected lookup")
    | "ixvm.io.read", .tuple [.field ch, .field i] =>
      if ch.val != 2 then .error (.message "only channel 2 is available") else
      if h : i.val < bytes.size then .ok (.field bytes[i.val].toNat) else .error .unavailable
    | "bytes_le", .field x =>
      .ok (.tuple ((List.range 8).map fun i => .field ((x.val / 256^i) % 256 : Nat)))
    | _, _ => .error (.message s!"unexpected hint {channel}")
  let raw := address.hash.data.toList.map fun byte => Value.field (byte.toNat : F)
  let run (swap : Nat) := src.run "ParameterDomains::reconstructed" [.tuple raw, .field swap]
    (hints := src.checkedHints (Library.U32.hints (·.val) hints))
  if let .error msg := run 0 then throwError "independent reconstruction failed: {msg}"
  let .error msg := run 1 | throwError "reversed primary order accepted"
  unless msg.contains "constructors' nested occurrences" do
    throwError "unexpected reconstruction error: {msg}"

#eval show MetaM Unit from do
  let .ok src := source (← getEnv) | throwError "could not prepare the parameter probes"
  check src "rule_count" [0]
  check src "rule_count" [1] (some "patternMismatch")
  -- Hashing the complete mutual block and both projections in the interpreter
  -- is expensive. IXVM_A_SLOW=1 exercises the full channel-2-only path.
  if (← IO.getEnv "IXVM_A_SLOW") == some "1" then
    checkReconstruction src
  checkUnusedWrapper src
  check src "definition" [108, 1, 0, 0]
  check src "definition" [109, 2, 1, 0]
  check src "definition" [110, 2, 1, 0]
  check src "definition" [108, 2, 1, 0] (some "wrong arity")
  check src "definition" [109, 1, 0, 0] (some "wrong arity")
  check src "definition" [110, 2, 0, 0] (some "return its first argument")
  check src "definition" [108, 1, 0, 1] (some "a bound role is unsafe")
  checkWrapper src .outParam .outParam 1 1
  checkWrapper src .outParam .outParam 2 0
  checkWrapper src .outParam .optParam 1 0
  checkWrapper src .outParam .nat 1 0
  checkWrapper src .optParam .optParam 2 1
  checkWrapper src .autoParam .autoParam 2 1
  check src "depth" [0, 0, 0]
  check src "depth" [1, 2, 0]
  check src "depth" [1, 1, 0] (some "parameter arg is not the parameter binder")
  check src "depth" [0, 0, 1] (some "noMatchingArm")
  check src "depth" [1, 2, 1] (some "noMatchingArm")
  let tooFew := some "too few enclosing binders for the parameters"
  check src "erased" [0]
  check src "erased" [1] tooFew
  check src "erased" [2] tooFew
  check src "erased" [3]
  check src "index" [0, 1]
  check src "index" [0, 0] (some "parameter arg is not the parameter binder")
  check src "index" [1, 1] (some "universe level is not Param(i) in order")
  check src "native" [0]
  check src "native" [1] (some "noMatchingArm")
  check src "native" [2] tooFew
  check src "native" [3]
  check src "native" [4]
  let mismatch := some "ctor parameter type disagrees with the inductive's"
  check src "domains" [0, 0]
  check src "domains" [1, 0]
  check src "domains" [0, 1]
  check src "domains" [2, 2] mismatch
  check src "domains" [0, 2] mismatch

end Tests.Ix.Kernel.ModeledAiur

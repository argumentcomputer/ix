import Aiur.Modules.Function

/-! # IxVM module `KernelClaim`

Claims: their parsing and the checking entry points (`run_check`, `run_claim`).
A typing claim refuses a seed outside Lean's logic, an unsafe or partial
constant or one projected from such a block, and a seed its binding binds to an
inert role, `sorryAx` or one of Lean's compiler-trust axioms (`assert_claimable`).

Named Aiur declarations, elaborated together by `IxVM_A.Program`. -/

namespace IxVM_A

aiur_module KernelClaim where

aiur_decls⟦
module KernelClaim {
  enum RevealRecursorRule {
      Mk(UInt64::U64, UInt64::U64, Bytes::AddressRef)
    }

  enum RevealConstructorInfo {
      Mk(Options::Option<Field>, Options::Option<UInt64::U64>, Options::Option<UInt64::U64>,
         Options::Option<UInt64::U64>, Options::Option<UInt64::U64>, Options::Option<Bytes::AddressRef>,
         Options::Option<Lists::List<Field>>)
    }

  enum RevealMutConstInfo {
      Defn(Options::Option<Ixon::DefKind>, Options::Option<Ixon::DefinitionSafety>,
           Options::Option<UInt64::U64>, Options::Option<Bytes::AddressRef>,
           Options::Option<Bytes::AddressRef>, Options::Option<Field>),
      Indc(Options::Option<Field>,
           Options::Option<UInt64::U64>, Options::Option<UInt64::U64>, Options::Option<UInt64::U64>,
           Options::Option<Bytes::AddressRef>,
           Options::Option<Lists::List<(UInt64::U64, RevealConstructorInfo)>>),
      Recr(Options::Option<Field>, Options::Option<Field>,
           Options::Option<UInt64::U64>, Options::Option<UInt64::U64>, Options::Option<UInt64::U64>,
           Options::Option<UInt64::U64>, Options::Option<UInt64::U64>,
           Options::Option<Bytes::AddressRef>, Options::Option<Lists::List<RevealRecursorRule>>)
    }

  enum RevealConstantInfo {
      Defn(Options::Option<Ixon::DefKind>, Options::Option<Ixon::DefinitionSafety>,
           Options::Option<UInt64::U64>, Options::Option<Bytes::AddressRef>,
           Options::Option<Bytes::AddressRef>, Options::Option<Field>),
      Recr(Options::Option<Field>, Options::Option<Field>,
           Options::Option<UInt64::U64>, Options::Option<UInt64::U64>, Options::Option<UInt64::U64>,
           Options::Option<UInt64::U64>, Options::Option<UInt64::U64>,
           Options::Option<Bytes::AddressRef>, Options::Option<Lists::List<RevealRecursorRule>>),
      Axio(Options::Option<Field>, Options::Option<UInt64::U64>, Options::Option<Bytes::AddressRef>),
      Quot(Options::Option<Ixon::QuotKind>, Options::Option<UInt64::U64>, Options::Option<Bytes::AddressRef>),
      CPrj(Options::Option<UInt64::U64>, Options::Option<UInt64::U64>, Options::Option<Bytes::AddressRef>),
      RPrj(Options::Option<UInt64::U64>, Options::Option<Bytes::AddressRef>),
      IPrj(Options::Option<UInt64::U64>, Options::Option<Bytes::AddressRef>),
      DPrj(Options::Option<UInt64::U64>, Options::Option<Bytes::AddressRef>),
      Muts(Lists::List<(UInt64::U64, RevealMutConstInfo)>)
    }
}
⟧

def run_check := aiur_fn⟦
  fn run_check(rc: KernelRoles::RoleCtx, addr: Bytes::AddressRef) -> () {
      let ci = (*(Ingress::get_ci(addr)));
      KernelCheck::check_const(rc, ci, addr)
    }
⟧

def const_idxs_expr := aiur_fn⟦
  fn const_idxs_expr(e: &Ixon::Expr) -> Lists::List<Field> {
      match (*(e)) {

        Ixon::Expr::Ref(i, _) => {
          (&(Lists::Node::Cons(UInt64::to_field(i), (&(Lists::Node::Nil))))) } ,
        Ixon::Expr::Prj(i, _, inner) => {
          sorted_merge_uniq(
            (&(Lists::Node::Cons(UInt64::to_field(i), (&(Lists::Node::Nil))))),
            const_idxs_expr(inner)) } ,
        Ixon::Expr::App(f, a) => {  sorted_merge_uniq(const_idxs_expr(f), const_idxs_expr(a)) } ,
        Ixon::Expr::Lam(t, b) => {  sorted_merge_uniq(const_idxs_expr(t), const_idxs_expr(b)) } ,
        Ixon::Expr::All(t, b) => {  sorted_merge_uniq(const_idxs_expr(t), const_idxs_expr(b)) } ,
        Ixon::Expr::Let(_, t, v, b) => {
          sorted_merge_uniq(const_idxs_expr(t),
            sorted_merge_uniq(const_idxs_expr(v), const_idxs_expr(b))) } ,

        _ => {  (&(Lists::Node::Nil)) } ,
      }
    }
⟧

def const_idxs_exprs := aiur_fn⟦
  fn const_idxs_exprs(es: Lists::List<&Ixon::Expr>) -> Lists::List<Field> {
      match (*(es)) {
        Lists::Node::Nil => {  (&(Lists::Node::Nil)) } ,
        Lists::Node::Cons(e, rest) => {
          sorted_merge_uniq(const_idxs_expr(e), const_idxs_exprs(rest)) } ,
      }
    }
⟧

def const_idxs_rules := aiur_fn⟦
  fn const_idxs_rules(rs: Lists::List<Ixon::RecursorRule>) -> Lists::List<Field> {
      match (*(rs)) {
        Lists::Node::Nil => {  (&(Lists::Node::Nil)) } ,
        Lists::Node::Cons(r, rest) => {
          match r {
            Ixon::RecursorRule::Mk(_, rhs) => {
              sorted_merge_uniq(const_idxs_expr(rhs), const_idxs_rules(rest)) } ,
          } } ,
      }
    }
⟧

def const_idxs_ctors := aiur_fn⟦
  fn const_idxs_ctors(cs: Lists::List<Ixon::Constructor>) -> Lists::List<Field> {
      match (*(cs)) {
        Lists::Node::Nil => {  (&(Lists::Node::Nil)) } ,
        Lists::Node::Cons(c, rest) => {
          match c {
            Ixon::Constructor::Mk(_, _, _, _, _, _, typ) => {
              sorted_merge_uniq(const_idxs_expr(typ), const_idxs_ctors(rest)) } ,
          } } ,
      }
    }
⟧

def const_idxs_muts := aiur_fn⟦
  fn const_idxs_muts(ms: Lists::List<Ixon::MutConst>) -> Lists::List<Field> {
      match (*(ms)) {
        Lists::Node::Nil => {  (&(Lists::Node::Nil)) } ,
        Lists::Node::Cons(m, rest) => {
          match m {
            Ixon::MutConst::Defn(d) => {
              match d {
                Ixon::Definition::Mk(_, _, _, _, typ, value) => {
                  sorted_merge_uniq(
                    sorted_merge_uniq(const_idxs_expr(typ), const_idxs_expr(value)),
                    const_idxs_muts(rest)) } ,
              } } ,
            Ixon::MutConst::Indc(i) => {
              match i {
                Ixon::Inductive::Mk(_, _, _, _, typ, ctors) => {
                  sorted_merge_uniq(
                    sorted_merge_uniq(const_idxs_expr(typ), const_idxs_ctors(ctors)),
                    const_idxs_muts(rest)) } ,
              } } ,
            Ixon::MutConst::Recr(r) => {
              match r {
                Ixon::Recursor::Mk(_, _, _, _, _, _, _, typ, rules) => {
                  sorted_merge_uniq(
                    sorted_merge_uniq(const_idxs_expr(typ), const_idxs_rules(rules)),
                    const_idxs_muts(rest)) } ,
              } } ,
          } } ,
      }
    }
⟧

def const_idxs_of := aiur_fn⟦
  fn const_idxs_of(c: Ixon::Constant) -> Lists::List<Field> {
      match c {
        Ixon::Constant::Mk(info, sharing, _, _, _) => {
          let shared = const_idxs_exprs(sharing);
          match info {
            Ixon::ConstantInfo::Defn(d) => {
              match d {
                Ixon::Definition::Mk(_, _, _, _, typ, value) => {
                  sorted_merge_uniq(shared,
                    sorted_merge_uniq(const_idxs_expr(typ), const_idxs_expr(value))) } ,
              } } ,
            Ixon::ConstantInfo::Recr(r) => {
              match r {
                Ixon::Recursor::Mk(_, _, _, _, _, _, _, typ, rules) => {
                  sorted_merge_uniq(shared,
                    sorted_merge_uniq(const_idxs_expr(typ), const_idxs_rules(rules))) } ,
              } } ,
            Ixon::ConstantInfo::Axio(a) => {
              match a {
                Ixon::Axiom::Mk(_, _, typ) => {
                  sorted_merge_uniq(shared, const_idxs_expr(typ)) } ,
              } } ,
            Ixon::ConstantInfo::Quot(q) => {
              match q {
                Ixon::Quotient::Mk(_, _, typ) => {
                  sorted_merge_uniq(shared, const_idxs_expr(typ)) } ,
              } } ,
            Ixon::ConstantInfo::Muts(members) => {
              sorted_merge_uniq(shared, const_idxs_muts(members)) } ,

            _ => {  shared } ,
          } } ,
      }
    }
⟧

def g_list_has := aiur_fn⟦
  fn g_list_has(xs: Lists::List<Field>, x: Field) -> Field {
      match (*(xs)) {
        Lists::Node::Nil => {  0 } ,
        Lists::Node::Cons(y, rest) => {
          match y - x {
            0 => {  1 } ,
            _ => {  g_list_has(rest, x) } ,
          } } ,
      }
    }
⟧

def sorted_merge_uniq := aiur_fn⟦
  fn sorted_merge_uniq(xs: Lists::List<Field>, ys: Lists::List<Field>) -> Lists::List<Field> {
      match (*(xs)) {
        Lists::Node::Nil => {  ys } ,
        Lists::Node::Cons(x, xrest) => {
          match (*(ys)) {
            Lists::Node::Nil => {  xs } ,
            Lists::Node::Cons(y, yrest) => {
              match x - y {
                0 => {  (&(Lists::Node::Cons(x, sorted_merge_uniq(xrest, yrest)))) } ,
                _ => {
                  match UInt32::less_than_fields(x, y) {
                    1 => {  (&(Lists::Node::Cons(x, sorted_merge_uniq(xrest, ys)))) } ,
                    _ => {  (&(Lists::Node::Cons(y, sorted_merge_uniq(xs, yrest)))) } ,
                  } } ,
              } } ,
          } } ,
      }
    }
⟧

def sorted_pop := aiur_fn⟦
  fn sorted_pop(xs: Lists::List<Field>, i: Field) -> (Field, Lists::List<Field>) {
      match (*(xs)) {
        Lists::Node::Nil => {  (0, xs) } ,
        Lists::Node::Cons(y, rest) => {
          match y - i {
            0 => {  (1, rest) } ,
            _ => {  (0, xs) } ,
          } } ,
      }
    }
⟧

def run_check_transitive := aiur_fn⟦
  fn run_check_transitive(rc: KernelRoles::RoleCtx, addr: Bytes::AddressRef) -> () {
      let c = Ingress::load_verified_constant(addr);
      match c {
        Ixon::Constant::Mk(info, _, refs, _, _) => {
          match info {
            Ixon::ConstantInfo::Muts(members) => {
              check_muts_all(rc, addr, members, members, 0) } ,
            Ixon::ConstantInfo::DPrj(dprj) => {
              match dprj {
                Ixon::DefinitionProj::Mk(_, block_addr) => {
                  run_check(rc, addr);
                  run_check_transitive(rc, block_addr) } ,
              } } ,
            Ixon::ConstantInfo::IPrj(iprj) => {
              match iprj {
                Ixon::InductiveProj::Mk(_, block_addr) => {
                  run_check(rc, addr);
                  run_check_transitive(rc, block_addr) } ,
              } } ,
            Ixon::ConstantInfo::CPrj(cprj) => {
              match cprj {
                Ixon::ConstructorProj::Mk(_, _, block_addr) => {
                  run_check(rc, addr);
                  run_check_transitive(rc, block_addr) } ,
              } } ,
            Ixon::ConstantInfo::RPrj(rprj) => {
              match rprj {
                Ixon::RecursorProj::Mk(_, block_addr) => {
                  run_check(rc, addr);
                  run_check_transitive(rc, block_addr) } ,
              } } ,
            _ => {  run_check(rc, addr) } ,
          };
          assert_safe_record_refs(rc, addr, c);
          assert_quot_record_refs(rc, addr, c);
          walk_refs_transitive(rc, refs, const_idxs_of(c), 0) } ,
      }
    }
⟧

  -- A used reference never names a block record (`Muts`): a projection reaches its block
  -- through its own record, and a block is walked only as a claim's seed or a projection's
  -- block. Checked where a walk loads the referenced record anyway.

def assert_not_block_ref := aiur_fn⟦
  fn assert_not_block_ref(a: Bytes::AddressRef) -> () {
      let c = Ingress::load_verified_constant(a);
      match c {
        Ixon::Constant::Mk(info, _, _, _, _) => {
          match info {
            Ixon::ConstantInfo::Muts(_) => {
              assert_eq!(0, 1, "a reference names a block record");
              () } ,
            _ => {  () } ,
          } } ,
      }
    }
⟧

def walk_refs_transitive := aiur_fn⟦
  fn walk_refs_transitive(rc: KernelRoles::RoleCtx, refs: Lists::List<Bytes::AddressRef>, consts: Lists::List<Field>, i: Field) -> () {
      match (*(refs)) {
        Lists::Node::Nil => {  () } ,
        Lists::Node::Cons(a, rest) => {
          let (hit, next_consts) = sorted_pop(consts, i);
          match hit {
            1 => {
              KernelRoles::assert_ref_allowed(rc, a);
              match KernelRoles::walk_covered(rc, a) {
                0 => {
                  assert_not_block_ref(a);
                  run_check_transitive(KernelRoles::walk_ctx(rc, a), a) } ,
                _ => {  () } ,
              } } ,
            _ => {  () } ,
          };
          walk_refs_transitive(rc, rest, next_consts, i + 1) } ,
      }
    }
⟧

def check_muts_all := aiur_fn⟦
  fn check_muts_all(rc: KernelRoles::RoleCtx, block_addr: Bytes::AddressRef, all_members: Lists::List<Ixon::MutConst>,
                            cur: Lists::List<Ixon::MutConst>, pos: Field) -> () {
      match (*(cur)) {
        Lists::Node::Nil => {  () } ,
        Lists::Node::Cons(m, rest) => {
          check_muts_member_at(rc, block_addr, all_members, m, pos);
          check_muts_all(rc, block_addr, all_members, rest, pos + 1) } ,
      }
    }
⟧

def check_muts_member_at := aiur_fn⟦
  fn check_muts_member_at(rc: KernelRoles::RoleCtx, block_addr: Bytes::AddressRef,
                                  all_members: Lists::List<Ixon::MutConst>,
                                  m: Ixon::MutConst, pos: Field) -> () {
      let member_addr = Ingress::projection_addr(all_members, block_addr, pos);
      let ci = (*(Ingress::get_ci(member_addr)));
      KernelCheck::check_const(rc, ci, member_addr)
    }
⟧

def leaf_hash := aiur_fn⟦
  fn leaf_hash(addr: Bytes::AddressRef) -> Bytes::AddressRef {
      let tail = IxonSerialize::put_address(addr, (&(Lists::Node::Nil)));
      let bytes = (&(Lists::Node::Cons(UInt8::BYTE_0, tail)));
      Blake3::bytes_to_addr(bytes)
    }
⟧

def node_hash := aiur_fn⟦
  fn node_hash(l: Bytes::AddressRef, r: Bytes::AddressRef) -> Bytes::AddressRef {
      let tail = IxonSerialize::put_address(l, IxonSerialize::put_address(r, (&(Lists::Node::Nil))));
      let bytes = (&(Lists::Node::Cons(UInt8::BYTE_1, tail)));
      Blake3::bytes_to_addr(bytes)
    }
⟧

def parse_atree_body := aiur_fn⟦
  fn parse_atree_body(stream: Bytes::Stream) -> (Bytes::AddressRef, Lists::List<Bytes::AddressRef>, Bytes::Stream) {
      let (tag, s) = IxonDeserialize::read_byte(stream);
      match UInt8::to_field(tag) {
        0 => {
          let (addr, s2) = IxonDeserialize::get_address(s);
          let h = leaf_hash(addr);
          (h, (&(Lists::Node::Cons(addr, (&(Lists::Node::Nil))))), s2) } ,
        1 => {
          ((&([UInt8::BYTE_0; 32])), (&(Lists::Node::Nil)), s) } ,
        2 => {
          let (lh, ll, s2) = parse_atree_body(s);
          let (rh, rl, s3) = parse_atree_body(s2);
          let h = node_hash(lh, rh);
          (h, Lists::concat(ll, rl), s3) } ,
      }
    }
⟧

def load_assumption_tree := aiur_fn⟦
  fn load_assumption_tree(root: Bytes::AddressRef) -> Lists::List<Bytes::AddressRef> {
      let raw = (*(root));
      let (idx, len) = IxVMCompat::io_get_info(1, raw);

      let bytes = IxByteStream::read_finite_byte_stream(1, idx, len);

      let (tag, s) = IxonDeserialize::read_byte(bytes);
      assert_eq!(UInt8::to_field(tag), 226, "assumption tree: wrong TagN header");
      let (computed_root, leaves, rest) = parse_atree_body(s);
      let Lists::Node::Nil = (*(rest));
      let computed_arr = (*(computed_root));

      assert_eq!(Blake3::address_to_fields(computed_arr), Blake3::address_to_fields(raw),
        "assumption tree: recomputed merkle root != requested root");
      leaves
    }
⟧

def addr_set_build := aiur_fn⟦
  fn addr_set_build(leaves: Lists::List<Bytes::AddressRef>, acc: RBTreeMap::RBTreeMap<Field>) -> RBTreeMap::RBTreeMap<Field> {
      match (*(leaves)) {
        Lists::Node::Nil => {  acc } ,
        Lists::Node::Cons(a, rest) => {
          addr_set_build(rest, RBTreeMap::rbtree_map_insert(a, 1, acc)) } ,
      }
    }
⟧

def addr_set_member := aiur_fn⟦
  fn addr_set_member(a: Bytes::AddressRef, tree: RBTreeMap::RBTreeMap<Field>) -> Field {
      RBTreeMap::rbtree_map_lookup_or_default(a, tree, 0)
    }
⟧

def env_walk := aiur_fn⟦
  fn env_walk(rc: KernelRoles::RoleCtx, addr: Bytes::AddressRef, owned: RBTreeMap::RBTreeMap<Field>, asm: RBTreeMap::RBTreeMap<Field>,
                    strict: Field) -> () {

      match addr_set_member(addr, asm) {
        1 => {
          assert_eq!(Fields::is_zero(strict - 2), 0,
            "Check: target is in the assumption set");
          () } ,
        _ => {
          let next_strict = match strict {
            1 => {
              assert_eq!(addr_set_member(addr, owned), 1,
                "CheckEnv: walk reached a constant outside the owned set");
              1 } ,
            _ => {  0 } ,
          };
          let c = Ingress::load_verified_constant(addr);
          match c {
            Ixon::Constant::Mk(info, _, refs, _, _) => {
              match info {
                Ixon::ConstantInfo::Muts(members) => {
                  check_muts_all(rc, addr, members, members, 0) } ,
                Ixon::ConstantInfo::DPrj(dprj) => {
                  match dprj {
                    Ixon::DefinitionProj::Mk(_, block_addr) => {
                      run_check(rc, addr);
                      env_walk(rc, block_addr, owned, asm, next_strict) } ,
                  } } ,
                Ixon::ConstantInfo::IPrj(iprj) => {
                  match iprj {
                    Ixon::InductiveProj::Mk(_, block_addr) => {
                      run_check(rc, addr);
                      env_walk(rc, block_addr, owned, asm, next_strict) } ,
                  } } ,
                Ixon::ConstantInfo::CPrj(cprj) => {
                  match cprj {
                    Ixon::ConstructorProj::Mk(_, _, block_addr) => {
                      run_check(rc, addr);
                      env_walk(rc, block_addr, owned, asm, next_strict) } ,
                  } } ,
                Ixon::ConstantInfo::RPrj(rprj) => {
                  match rprj {
                    Ixon::RecursorProj::Mk(_, block_addr) => {
                      run_check(rc, addr);
                      env_walk(rc, block_addr, owned, asm, next_strict) } ,
                  } } ,
                _ => {  run_check(rc, addr) } ,
              };
              assert_safe_record_refs_under(rc, addr, c, asm);
              assert_quot_record_refs(rc, addr, c);
              env_walk_refs(rc, refs, const_idxs_of(c), 0, owned, asm, next_strict) } ,
          } } ,
      }
    }
⟧

def env_walk_refs := aiur_fn⟦
  fn env_walk_refs(rc: KernelRoles::RoleCtx, refs: Lists::List<Bytes::AddressRef>, consts: Lists::List<Field>, i: Field,
                         owned: RBTreeMap::RBTreeMap<Field>,
                         asm: RBTreeMap::RBTreeMap<Field>, strict: Field) -> () {
      match (*(refs)) {
        Lists::Node::Nil => {  () } ,
        Lists::Node::Cons(a, rest) => {
          let (hit, next_consts) = sorted_pop(consts, i);
          match hit {
            1 => {
              KernelRoles::assert_ref_allowed(rc, a);
              match KernelRoles::walk_covered(rc, a) {
                0 => {
                  -- an assumed constant is not loaded
                  match addr_set_member(a, asm) {
                    1 => {  () } ,
                    _ => {  assert_not_block_ref(a) } ,
                  };
                  env_walk(KernelRoles::walk_ctx(rc, a), a, owned, asm, strict) } ,
                _ => {  () } ,
              } } ,
            _ => {  () } ,
          };
          env_walk_refs(rc, rest, next_consts, i + 1, owned, asm, strict) } ,
      }
    }
⟧

def env_walk_leaves := aiur_fn⟦
  fn env_walk_leaves(rc: KernelRoles::RoleCtx, leaves: Lists::List<Bytes::AddressRef>, owned: RBTreeMap::RBTreeMap<Field>,
                           asm: RBTreeMap::RBTreeMap<Field>) -> () {
      match (*(leaves)) {
        Lists::Node::Nil => {  () } ,
        Lists::Node::Cons(a, rest) => {

          assert_eq!(addr_set_member(a, asm), 0,
            "CheckEnv: owned constant is in the assumption set");
          env_walk(rc, a, owned, asm, 1);
          env_walk_leaves(rc, rest, owned, asm) } ,
      }
    }
⟧


  -- A typing claim certifies its seeds (a `check` target, the owned leaves of a
  -- `checkEnv`) only in Lean's logic. A seed is refused when its
  -- record, or the block it projects from, is unsafe or partial: an unsafe or
  -- partial definition, an unsafe opaque, axiom or recursor, an unsafe inductive
  -- or constructor, or a block holding one. Lean's kernel accepts an unsafe
  -- constant of any type, `False` included, and a partial block may refer to
  -- itself. The test is the reader's safety policy (`safetyDeclineOf`,
  -- `readInductive`, `readRecord` in `IxCK/Kernel/Ixon/Reader.lean`), and
  -- `Ingress::defn_is_unsafe_ci`'s on definitions: a theorem is never unsafe,
  -- and a `partial` opaque (the face of a `partial def`) is safe. The check
  -- reads the seed's records only, before the walk. An `eval` claim already
  -- refuses an unsafe or partial input or output (`KernelEval::eval_body`,
  -- `eval_output`).

def ctors_unsafe := aiur_fn⟦
  fn ctors_unsafe(cs: Lists::List<Ixon::Constructor>) -> Field {
      match (*(cs)) {
        Lists::Node::Nil => {  0 } ,
        Lists::Node::Cons(c, rest) => {
          match c {
            Ixon::Constructor::Mk(is_unsafe, _, _, _, _, _, _) => {
              match is_unsafe {
                0 => {  ctors_unsafe(rest) } ,
                _ => {  1 } ,
              } } ,
          } } ,
      }
    }
⟧

def muts_unsafe := aiur_fn⟦
  fn muts_unsafe(ms: Lists::List<Ixon::MutConst>) -> Field {
      match (*(ms)) {
        Lists::Node::Nil => {  0 } ,
        Lists::Node::Cons(m, rest) => {
          let u = match m {
            Ixon::MutConst::Defn(d) => {
              match d {
                Ixon::Definition::Mk(kind, safety, _, _, _, _) => {
                  Ingress::defn_is_unsafe_ci(kind, safety) } ,
              } } ,
            Ixon::MutConst::Indc(ind) => {
              match ind {
                Ixon::Inductive::Mk(is_unsafe, _, _, _, _, ctors) => {
                  match is_unsafe {
                    0 => {  ctors_unsafe(ctors) } ,
                    _ => {  1 } ,
                  } } ,
              } } ,
            Ixon::MutConst::Recr(r) => {
              match r {
                Ixon::Recursor::Mk(_, is_unsafe, _, _, _, _, _, _, _) => {  is_unsafe } ,
              } } ,
          };
          match u {
            0 => {  muts_unsafe(rest) } ,
            _ => {  1 } ,
          } } ,
      }
    }
⟧

def record_unsafe := aiur_fn⟦
  fn record_unsafe(addr: Bytes::AddressRef) -> Field {
      let c = Ingress::load_verified_constant(addr);
      match c {
        Ixon::Constant::Mk(info, _, _, _, _) => {
          match info {
            Ixon::ConstantInfo::Defn(d) => {
              match d {
                Ixon::Definition::Mk(kind, safety, _, _, _, _) => {
                  Ingress::defn_is_unsafe_ci(kind, safety) } ,
              } } ,
            Ixon::ConstantInfo::Recr(r) => {
              match r {
                Ixon::Recursor::Mk(_, is_unsafe, _, _, _, _, _, _, _) => {  is_unsafe } ,
              } } ,
            Ixon::ConstantInfo::Axio(a) => {
              match a {
                Ixon::Axiom::Mk(is_unsafe, _, _) => {  is_unsafe } ,
              } } ,
            Ixon::ConstantInfo::Muts(members) => {  muts_unsafe(members) } ,
            _ => {  0 } ,
          } } ,
      }
    }
⟧

  -- A projection's owner participates in its safety policy. For an ordinary record,
  -- the owner is the record itself.

def record_owner := aiur_fn⟦
  fn record_owner(addr: Bytes::AddressRef, c: Ixon::Constant) -> Bytes::AddressRef {
      match c {
        Ixon::Constant::Mk(info, _, _, _, _) => {
          match info {
            Ixon::ConstantInfo::DPrj(p) => {
              match p { Ixon::DefinitionProj::Mk(_, b) => { b } , } } ,
            Ixon::ConstantInfo::IPrj(p) => {
              match p { Ixon::InductiveProj::Mk(_, b) => { b } , } } ,
            Ixon::ConstantInfo::CPrj(p) => {
              match p { Ixon::ConstructorProj::Mk(_, _, b) => { b } , } } ,
            Ixon::ConstantInfo::RPrj(p) => {
              match p { Ixon::RecursorProj::Mk(_, b) => { b } , } } ,
            _ => { addr } ,
          } } ,
      }
    }
⟧

  -- Check exactly the used references the walk can load, including those appearing
  -- only in the sharing table. Covered and explicitly excluded references stay unloaded.
  -- The caller establishes that these dependencies are used by an in-logic source.

def assert_safe_used_refs := aiur_fn⟦
  fn assert_safe_used_refs(rc: KernelRoles::RoleCtx, refs: Lists::List<Bytes::AddressRef>,
        used: Lists::List<Field>, i: Field, excluded: RBTreeMap::RBTreeMap<Field>) -> () {
      match (*(refs)) {
        Lists::Node::Nil => { () } ,
        Lists::Node::Cons(a, rest) => {
          let (hit, next_used) = sorted_pop(used, i);
          match hit {
            1 => {
              match addr_set_member(a, excluded) {
                1 => { () } ,
                _ => {
                  KernelRoles::assert_ref_allowed(rc, a);
                  match KernelRoles::walk_covered(rc, a) {
                    0 => {
                      let c = Ingress::load_verified_constant(a);
                      let owner = record_owner(a, c);
                      assert_eq!(record_unsafe(a), 0,
                        "safe walked source references an unsafe or partial record");
                      assert_eq!(record_unsafe(owner), 0,
                        "safe walked source references an unsafe or partial owner");
                      () } ,
                    _ => { () } ,
                  } } ,
              } } ,
            _ => { () } ,
          };
          assert_safe_used_refs(rc, rest, next_used, i + 1, excluded) } ,
      }
    }
⟧

  -- Unsafe-origin walks retain their existing behavior. Both the source record and
  -- its owner must be in logic before their traversed dependencies acquire this guard.

def assert_safe_record_refs_under := aiur_fn⟦
  fn assert_safe_record_refs_under(rc: KernelRoles::RoleCtx, source_addr: Bytes::AddressRef,
        c: Ixon::Constant, excluded: RBTreeMap::RBTreeMap<Field>) -> () {
      match record_unsafe(source_addr) {
        0 => {
          match record_unsafe(record_owner(source_addr, c)) {
            0 => {
              match c {
                Ixon::Constant::Mk(_, _, refs, _, _) => {
                  assert_safe_used_refs(rc, refs, const_idxs_of(c), 0, excluded) } ,
              } } ,
            _ => { () } ,
          } } ,
        _ => { () } ,
      }
    }
⟧

def assert_safe_record_refs := aiur_fn⟦
  fn assert_safe_record_refs(rc: KernelRoles::RoleCtx, source_addr: Bytes::AddressRef,
        c: Ixon::Constant) -> () {
      assert_safe_record_refs_under(rc, source_addr, c, RBTreeMap::RBTreeMap::Nil)
    }
⟧

  -- A record bound to a role of the quotient package is a quotient constant or an axiom
  -- (`Quot.sound`), and every reference it uses is covered (bound to a walked role) or bound
  -- to a quotient role. Quotient roles are not walked, so the top-level walk enters such a
  -- record, and what it uses must stay among the prelude's roles.

def assert_quot_record_refs := aiur_fn⟦
  fn assert_quot_record_refs(rc: KernelRoles::RoleCtx, addr: Bytes::AddressRef, c: Ixon::Constant) -> () {
      match KernelRoles::addr_quot_bound(rc, addr) {
        0 => {  () } ,
        _ => {
          match c {
            Ixon::Constant::Mk(info, _, refs, _, _) => {
              let kind_ok = match info {
                Ixon::ConstantInfo::Quot(_) => {  1 } ,
                Ixon::ConstantInfo::Axio(_) => {  1 } ,
                _ => {  0 } ,
              };
              assert_eq!(kind_ok, 1,
                "a quotient role is bound to a record that is no quotient constant or axiom");
              quot_refs_ok(rc, refs, const_idxs_of(c), 0) } ,
          } } ,
      }
    }
⟧

def quot_refs_ok := aiur_fn⟦
  fn quot_refs_ok(rc: KernelRoles::RoleCtx, refs: Lists::List<Bytes::AddressRef>,
                  used: Lists::List<Field>, i: Field) -> () {
      match (*(refs)) {
        Lists::Node::Nil => {  () } ,
        Lists::Node::Cons(r, rest) => {
          let (hit, next_used) = sorted_pop(used, i);
          match hit {
            1 => {
              assert_eq!(KernelRoles::addr_walked_role(rc, r) + KernelRoles::addr_quot_bound(rc, r), 1,
                "a quotient-bound record uses a reference neither covered nor bound to a quotient role");
              () } ,
            _ => {  () } ,
          };
          quot_refs_ok(rc, rest, next_used, i + 1) } ,
      }
    }
⟧

  -- An operation certificate is checked as logical evidence after substituting the
  -- operation's value. Its traversed dependencies are safe independently of record flags;
  -- the operation itself is excluded exactly as in the certificate's reference walk.

def assert_safe_refs_except := aiur_fn⟦
  fn assert_safe_refs_except(rc: KernelRoles::RoleCtx, refs: Lists::List<Bytes::AddressRef>,
        used: Lists::List<Field>, skip_addr: Bytes::AddressRef) -> () {
      let excluded = RBTreeMap::rbtree_map_insert(skip_addr, 1, RBTreeMap::RBTreeMap::Nil);
      assert_safe_used_refs(rc, refs, used, 0, excluded)
    }
⟧


def assert_claimable := aiur_fn⟦
  fn assert_claimable(rc: KernelRoles::RoleCtx, addr: Bytes::AddressRef) -> () {
      let c = Ingress::load_verified_constant(addr);
      let owner = match c {
        Ixon::Constant::Mk(info, _, _, _, _) => {
          match info {
            Ixon::ConstantInfo::DPrj(p) => {
              match p {
                Ixon::DefinitionProj::Mk(_, b) => {  b } ,
              } } ,
            Ixon::ConstantInfo::IPrj(p) => {
              match p {
                Ixon::InductiveProj::Mk(_, b) => {  b } ,
              } } ,
            Ixon::ConstantInfo::CPrj(p) => {
              match p {
                Ixon::ConstructorProj::Mk(_, _, b) => {  b } ,
              } } ,
            Ixon::ConstantInfo::RPrj(p) => {
              match p {
                Ixon::RecursorProj::Mk(_, b) => {  b } ,
              } } ,
            _ => {  addr } ,
          } } ,
      };
      assert_eq!(record_unsafe(addr), 0, "claim seed is unsafe or partial");
      assert_eq!(record_unsafe(owner), 0, "claim seed is unsafe or partial");
      -- An inert axiom (`sorryAx`, Lean's compiler-trust axioms) installs nothing and may have
      -- no model, so no claim certifies one: its declaration is tolerated only as a dependency
      -- no accepted constant uses.
      assert_eq!(KernelRoles::role_is_inert(rc, addr), 0, "claim seed is an inert axiom");
      ()
    }
⟧

def assert_leaves_claimable := aiur_fn⟦
  fn assert_leaves_claimable(rc: KernelRoles::RoleCtx, leaves: Lists::List<Bytes::AddressRef>) -> () {
      match (*(leaves)) {
        Lists::Node::Nil => {  () } ,
        Lists::Node::Cons(a, rest) => {
          assert_claimable(rc, a);
          assert_leaves_claimable(rc, rest) } ,
      }
    }
⟧

  -- Every owned leaf is claimable (`assert_claimable`). On the owned walk the check runs
  -- inside `IxVMCompat::check_owned`, once per leaf: that is the call a distributed proof
  -- executes in the record of the worker that owns the leaf, the only record holding the
  -- leaf's bytes. The other two walks run in one record and check the leaves first.
def run_check_env := aiur_fn⟦
  fn run_check_env(rc: KernelRoles::RoleCtx, env_root: Bytes::AddressRef, asm: Options::Option<Bytes::AddressRef>) -> () {
      let owned = load_assumption_tree(env_root);
      match (*(owned)) {
        Lists::Node::Nil => {
          assert_eq!(0, 1, "CheckEnv: owned tree has no leaves");
          () } ,
        Lists::Node::Cons(_, _) => {  () } ,
      };
      match asm {
        Options::Option::None => {

          match KernelRoles::role_ctx_axioms(rc) {
            RBTreeMap::RBTreeMap::Nil => {  walk_leaves_owned(rc, owned) } ,
            RBTreeMap::RBTreeMap::Node(_, _, _, _, _) => {
              assert_leaves_claimable(rc, owned);
              walk_leaves_transitive(rc, owned) } ,
          } } ,
        Options::Option::Some(r) => {
          assert_leaves_claimable(rc, owned);
          let owned_set = addr_set_build(owned, RBTreeMap::RBTreeMap::Nil);
          let asm_set = addr_set_build(load_assumption_tree(r), RBTreeMap::RBTreeMap::Nil);
          env_walk_leaves(rc, owned, owned_set, asm_set) } ,
      }
    }
⟧

def walk_leaves_transitive := aiur_fn⟦
  fn walk_leaves_transitive(rc: KernelRoles::RoleCtx, leaves: Lists::List<Bytes::AddressRef>) -> () {
      match (*(leaves)) {
        Lists::Node::Nil => {  () } ,
        Lists::Node::Cons(a, rest) => {
          run_check_transitive(rc, a);
          walk_leaves_transitive(rc, rest) } ,
      }
    }
⟧

def walk_leaves_owned := aiur_fn⟦
  fn walk_leaves_owned(rc: KernelRoles::RoleCtx, leaves: Lists::List<Bytes::AddressRef>) -> () {
      match (*(leaves)) {
        Lists::Node::Nil => {  () } ,
        Lists::Node::Cons(a, rest) => {
          IxVMCompat::check_owned((*(KernelRoles::role_ctx_binding(rc))), KernelRoles::role_ctx_validator(rc), (*(a)));
          walk_leaves_owned(rc, rest) } ,
      }
    }
⟧


  -- Every leaf of a typing claim's axioms tree, used or not, is checked with
  -- its closure, as the claim's own subjects are: under the claim's role
  -- context, and under its assumptions when it has them (`env_walk` stops at an
  -- assumed constant). `KernelRoles::validate_user_axioms` has already checked
  -- that each leaf is a stored safe axiom the role table does not bind.

def check_axiom_leaves := aiur_fn⟦
  fn check_axiom_leaves(rc: KernelRoles::RoleCtx, axioms: Options::Option<Bytes::AddressRef>,
                        asm: Options::Option<Bytes::AddressRef>) -> () {
      match axioms {
        Options::Option::None => {  () } ,
        Options::Option::Some(ax_root) => {
          let leaves = load_assumption_tree(ax_root);
          match asm {
            Options::Option::None => {  walk_leaves_transitive(rc, leaves) } ,
            Options::Option::Some(r) => {
              walk_axiom_leaves(rc, leaves, addr_set_build(load_assumption_tree(r), RBTreeMap::RBTreeMap::Nil)) } ,
          } } ,
      }
    }
⟧

def walk_axiom_leaves := aiur_fn⟦
  fn walk_axiom_leaves(rc: KernelRoles::RoleCtx, leaves: Lists::List<Bytes::AddressRef>,
                       asm: RBTreeMap::RBTreeMap<Field>) -> () {
      match (*(leaves)) {
        Lists::Node::Nil => {  () } ,
        Lists::Node::Cons(a, rest) => {
          env_walk(rc, a, RBTreeMap::RBTreeMap::Nil, asm, 0);
          walk_axiom_leaves(rc, rest, asm) } ,
      }
    }
⟧

def env_walk_all := aiur_fn⟦
  fn env_walk_all(rc: KernelRoles::RoleCtx, addr: Bytes::AddressRef) -> () {
      let c = Ingress::load_verified_constant(addr);
      match c {
        Ixon::Constant::Mk(info, _, refs, _, _) => {
          match info {
            Ixon::ConstantInfo::Muts(members) => {
              check_muts_all(rc, addr, members, members, 0) } ,
            Ixon::ConstantInfo::DPrj(dprj) => {
              match dprj {
                Ixon::DefinitionProj::Mk(_, block_addr) => {
                  run_check(rc, addr);
                  IxVMCompat::check_owned((*(KernelRoles::role_ctx_binding(rc))), KernelRoles::role_ctx_validator(rc), (*(block_addr))) } ,
              } } ,
            Ixon::ConstantInfo::IPrj(iprj) => {
              match iprj {
                Ixon::InductiveProj::Mk(_, block_addr) => {
                  run_check(rc, addr);
                  IxVMCompat::check_owned((*(KernelRoles::role_ctx_binding(rc))), KernelRoles::role_ctx_validator(rc), (*(block_addr))) } ,
              } } ,
            Ixon::ConstantInfo::CPrj(cprj) => {
              match cprj {
                Ixon::ConstructorProj::Mk(_, _, block_addr) => {
                  run_check(rc, addr);
                  IxVMCompat::check_owned((*(KernelRoles::role_ctx_binding(rc))), KernelRoles::role_ctx_validator(rc), (*(block_addr))) } ,
              } } ,
            Ixon::ConstantInfo::RPrj(rprj) => {
              match rprj {
                Ixon::RecursorProj::Mk(_, block_addr) => {
                  run_check(rc, addr);
                  IxVMCompat::check_owned((*(KernelRoles::role_ctx_binding(rc))), KernelRoles::role_ctx_validator(rc), (*(block_addr))) } ,
              } } ,
            _ => {  run_check(rc, addr) } ,
          };
          assert_safe_record_refs(rc, addr, c);
          assert_quot_record_refs(rc, addr, c);
          env_walk_refs_all(rc, refs, const_idxs_of(c), 0) } ,
      }
    }
⟧

def env_walk_refs_all := aiur_fn⟦
  fn env_walk_refs_all(rc: KernelRoles::RoleCtx, refs: Lists::List<Bytes::AddressRef>, consts: Lists::List<Field>, i: Field) -> () {
      match (*(refs)) {
        Lists::Node::Nil => {  () } ,
        Lists::Node::Cons(a, rest) => {
          let (hit, next_consts) = sorted_pop(consts, i);
          match hit {
            1 => {
              KernelRoles::assert_ref_allowed(rc, a);

              match KernelRoles::walk_covered(rc, a) {
                0 => {
                  assert_not_block_ref(a);
                  let wc = KernelRoles::walk_ctx(rc, a);
                  match KernelRoles::role_ctx_limit(wc) - KernelRoles::role_ctx_limit(rc) {
                    0 => {  IxVMCompat::check_owned((*(KernelRoles::role_ctx_binding(rc))), KernelRoles::role_ctx_validator(rc),
                      (*(a))) } ,
                    _ => {  run_check_transitive(wc, a) } ,
                  } } ,
                _ => {  () } ,
              } } ,
            _ => {  () } ,
          };
          env_walk_refs_all(rc, rest, next_consts, i + 1) } ,
      }
    }
⟧

def get_opt_addr := aiur_fn⟦
  fn get_opt_addr(stream: Bytes::Stream) -> (Options::Option<Bytes::AddressRef>, Bytes::Stream) {
      let (tag, s) = IxonDeserialize::read_byte(stream);
      match UInt8::to_field(tag) {
        0 => {  (Options::Option::None, s) } ,
        1 => {
          let (addr, s2) = IxonDeserialize::get_address(s);
          (Options::Option::Some(addr), s2) } ,
      }
    }
⟧

def get_claim_context := aiur_fn⟦
  fn get_claim_context(stream: Bytes::Stream) -> (Bytes::AddressRef, Options::Option<Bytes::AddressRef>, Bytes::Stream) {
      let (spec, s) = IxonDeserialize::get_address(stream);
      assert_eq!(Bytes::address_eq(spec, KernelRoleSpec::spec_digest()), 1,
        "claim: specification digest is not this circuit's");
      let (binding, s2) = IxonDeserialize::get_address(s);
      let (axioms, s3) = get_opt_addr(s2);
      (binding, axioms, s3)
    }
⟧

def get_opt_u64_masked := aiur_fn⟦
  fn get_opt_u64_masked(mb: Field, stream: Bytes::Stream)
        -> (Options::Option<UInt64::U64>, Bytes::Stream) {
      match mb {
        0 => {  (Options::Option::None, stream) } ,
        _ => {
          let (n, s) = IxonDeserialize::get_tagn0(stream);
          (Options::Option::Some(n), s) } ,
      }
    }
⟧

def get_opt_addr_masked := aiur_fn⟦
  fn get_opt_addr_masked(mb: Field, stream: Bytes::Stream)
        -> (Options::Option<Bytes::AddressRef>, Bytes::Stream) {
      match mb {
        0 => {  (Options::Option::None, stream) } ,
        _ => {
          let (a, s) = IxonDeserialize::get_address(stream);
          (Options::Option::Some(a), s) } ,
      }
    }
⟧

def get_opt_bool_masked := aiur_fn⟦
  fn get_opt_bool_masked(mb: Field, stream: Bytes::Stream)
        -> (Options::Option<Field>, Bytes::Stream) {
      match mb {
        0 => {  (Options::Option::None, stream) } ,
        _ => {
          let (b, s) = IxonDeserialize::read_byte(stream);
          (Options::Option::Some(UInt8::to_field(b)), s) } ,
      }
    }
⟧

def get_opt_def_kind_masked := aiur_fn⟦
  fn get_opt_def_kind_masked(mb: Field, stream: Bytes::Stream)
        -> (Options::Option<Ixon::DefKind>, Bytes::Stream) {
      match mb {
        0 => {  (Options::Option::None, stream) } ,
        _ => {
          let (b, s) = IxonDeserialize::read_byte(stream);
          match UInt8::to_field(b) {
            0 => {  (Options::Option::Some(Ixon::DefKind::Definition), s) } ,
            1 => {  (Options::Option::Some(Ixon::DefKind::Opaque), s) } ,
            2 => {  (Options::Option::Some(Ixon::DefKind::Theorem), s) } ,
          } } ,
      }
    }
⟧

def get_opt_def_safety_masked := aiur_fn⟦
  fn get_opt_def_safety_masked(mb: Field, stream: Bytes::Stream)
        -> (Options::Option<Ixon::DefinitionSafety>, Bytes::Stream) {
      match mb {
        0 => {  (Options::Option::None, stream) } ,
        _ => {
          let (b, s) = IxonDeserialize::read_byte(stream);
          match UInt8::to_field(b) {
            0 => {  (Options::Option::Some(Ixon::DefinitionSafety::Unsafe), s) } ,
            1 => {  (Options::Option::Some(Ixon::DefinitionSafety::Safe), s) } ,
            2 => {  (Options::Option::Some(Ixon::DefinitionSafety::Partial), s) } ,
          } } ,
      }
    }
⟧

def get_opt_quot_kind_masked := aiur_fn⟦
  fn get_opt_quot_kind_masked(mb: Field, stream: Bytes::Stream)
        -> (Options::Option<Ixon::QuotKind>, Bytes::Stream) {
      match mb {
        0 => {  (Options::Option::None, stream) } ,
        _ => {
          let (b, s) = IxonDeserialize::read_byte(stream);
          match UInt8::to_field(b) {
            0 => {  (Options::Option::Some(Ixon::QuotKind::Typ), s) } ,
            1 => {  (Options::Option::Some(Ixon::QuotKind::Ctor), s) } ,
            2 => {  (Options::Option::Some(Ixon::QuotKind::Lift), s) } ,
            3 => {  (Options::Option::Some(Ixon::QuotKind::Ind), s) } ,
          } } ,
      }
    }
⟧

def get_opt_def_asserts_masked := aiur_fn⟦
  fn get_opt_def_asserts_masked(mb: Field, stream: Bytes::Stream)
        -> (Options::Option<Field>, Bytes::Stream) {
      match mb {
        0 => {  (Options::Option::None, stream) } ,
        _ => {
          let (b, s) = IxonDeserialize::read_byte(stream);
          match UInt8::to_field(b) {
            0 => {  (Options::Option::Some(0), s) } ,
            1 => {  (Options::Option::Some(1), s) } ,
            2 => {  (Options::Option::Some(2), s) } ,
            4 => {  (Options::Option::Some(4), s) } ,
            5 => {  (Options::Option::Some(5), s) } ,
            6 => {  (Options::Option::Some(6), s) } ,
          } } ,
      }
    }
⟧

def get_opt_field_modes_masked := aiur_fn⟦
  fn get_opt_field_modes_masked(mb: Field, stream: Bytes::Stream)
        -> (Options::Option<Lists::List<Field>>, Bytes::Stream) {
      match mb {
        0 => {  (Options::Option::None, stream) } ,
        _ => {
          let (count, s) = IxonDeserialize::get_tagn0(stream);
          let (modes, _, s2) = IxonDeserialize::get_field_mode_list(s, count);
          (Options::Option::Some(modes), s2) } ,
      }
    }
⟧

def get_reveal_rule := aiur_fn⟦
  fn get_reveal_rule(stream: Bytes::Stream) -> (RevealRecursorRule, Bytes::Stream) {
      let (rule_idx, s) = IxonDeserialize::get_tagn0(stream);
      let (fields, s) = IxonDeserialize::get_tagn0(s);
      let (rhs, s) = IxonDeserialize::get_address(s);
      (RevealRecursorRule::Mk(rule_idx, fields, rhs), s)
    }
⟧

def get_reveal_rule_list_inner := aiur_fn⟦
  fn get_reveal_rule_list_inner(stream: Bytes::Stream, count: UInt64::U64)
        -> (Lists::List<RevealRecursorRule>, Bytes::Stream) {
      match UInt64::is_zero(count) {
        1 => {  ((&(Lists::Node::Nil)), stream) } ,
        _ => {
          let (rule, s) = get_reveal_rule(stream);
          let (rest, s2) = get_reveal_rule_list_inner(s, UInt64::saturating_pred(count));
          ((&(Lists::Node::Cons(rule, rest))), s2) } ,
      }
    }
⟧

def get_opt_rule_list_masked := aiur_fn⟦
  fn get_opt_rule_list_masked(mb: Field, stream: Bytes::Stream)
        -> (Options::Option<Lists::List<RevealRecursorRule>>, Bytes::Stream) {
      match mb {
        0 => {  (Options::Option::None, stream) } ,
        _ => {
          let (count, s) = IxonDeserialize::get_tagn0(stream);
          let (rules, s2) = get_reveal_rule_list_inner(s, count);
          (Options::Option::Some(rules), s2) } ,
      }
    }
⟧

def get_reveal_ctor_info := aiur_fn⟦
  fn get_reveal_ctor_info(stream: Bytes::Stream)
        -> (RevealConstructorInfo, Bytes::Stream) {
      let (mask, s) = IxonDeserialize::get_tagn0(stream);
      let [m0, m1, m2, m3, m4, m5, m6, m7] = mask;
      let mask_lo = UInt8::bit_decomposition(m0);
      let [b0, b1, b2, b3, b4, b5, b6, b7] = mask_lo;
      assert_eq!((((((((b7 + UInt8::to_field(m1)) + UInt8::to_field(m2))
        + UInt8::to_field(m3)) + UInt8::to_field(m4)) + UInt8::to_field(m5))
        + UInt8::to_field(m6)) + UInt8::to_field(m7)), 0,
        "claim: reveal constructor mask out of range");
      let (is_unsafe, s) = get_opt_bool_masked(b0, s);
      let (lvls, s) = get_opt_u64_masked(b1, s);
      let (cidx, s) = get_opt_u64_masked(b2, s);
      let (params, s) = get_opt_u64_masked(b3, s);
      let (fields, s) = get_opt_u64_masked(b4, s);
      let (typ, s) = get_opt_addr_masked(b5, s);
      let (field_modes, s) = get_opt_field_modes_masked(b6, s);
      (RevealConstructorInfo::Mk(is_unsafe, lvls, cidx, params, fields, typ, field_modes), s)
    }
⟧

def get_ctor_entry := aiur_fn⟦
  fn get_ctor_entry(stream: Bytes::Stream)
        -> ((UInt64::U64, RevealConstructorInfo), Bytes::Stream) {
      let (idx, s) = IxonDeserialize::get_tagn0(stream);
      let (info, s) = get_reveal_ctor_info(s);
      ((idx, info), s)
    }
⟧

def get_ctor_entry_list_inner := aiur_fn⟦
  fn get_ctor_entry_list_inner(stream: Bytes::Stream, count: UInt64::U64)
        -> (Lists::List<(UInt64::U64, RevealConstructorInfo)>, Bytes::Stream) {
      match UInt64::is_zero(count) {
        1 => {  ((&(Lists::Node::Nil)), stream) } ,
        _ => {
          let (entry, s) = get_ctor_entry(stream);
          let (rest, s2) = get_ctor_entry_list_inner(s, UInt64::saturating_pred(count));
          ((&(Lists::Node::Cons(entry, rest))), s2) } ,
      }
    }
⟧

def get_opt_ctor_entry_list_masked := aiur_fn⟦
  fn get_opt_ctor_entry_list_masked(mb: Field, stream: Bytes::Stream)
        -> (Options::Option<Lists::List<(UInt64::U64, RevealConstructorInfo)>>, Bytes::Stream) {
      match mb {
        0 => {  (Options::Option::None, stream) } ,
        _ => {
          let (count, s) = IxonDeserialize::get_tagn0(stream);
          let (list, s2) = get_ctor_entry_list_inner(s, count);
          (Options::Option::Some(list), s2) } ,
      }
    }
⟧

def get_reveal_mut_const_info := aiur_fn⟦
  fn get_reveal_mut_const_info(stream: Bytes::Stream)
        -> (RevealMutConstInfo, Bytes::Stream) {
      let (variant, s) = IxonDeserialize::read_byte(stream);
      let (mask, s) = IxonDeserialize::get_tagn0(s);
      let [m0, m1, m2, m3, m4, m5, m6, m7] = mask;
      let mask_lo = UInt8::bit_decomposition(m0);
      let [b0, b1, b2, b3, b4, b5, b6, b7] = mask_lo;
      let mask_hi = UInt8::bit_decomposition(m1);
      let [b8, b9, b10, b11, b12, b13, b14, b15] = mask_hi;
      let hi = ((((((((((((b9 + b10) + b11) + b12) + b13) + b14) + b15)
        + UInt8::to_field(m2)) + UInt8::to_field(m3)) + UInt8::to_field(m4))
        + UInt8::to_field(m5)) + UInt8::to_field(m6)) + UInt8::to_field(m7));
      match UInt8::to_field(variant) {
        0 => {
          assert_eq!((((b6 + b7) + b8) + hi), 0, "claim: reveal mut defn mask out of range");
          let (kind, s) = get_opt_def_kind_masked(b0, s);
          let (safety, s) = get_opt_def_safety_masked(b1, s);
          let (lvls, s) = get_opt_u64_masked(b2, s);
          let (typ, s) = get_opt_addr_masked(b3, s);
          let (value, s) = get_opt_addr_masked(b4, s);
          let (asserts, s) = get_opt_def_asserts_masked(b5, s);
          (RevealMutConstInfo::Defn(kind, safety, lvls, typ, value, asserts), s) } ,
        1 => {
          assert_eq!((((b6 + b7) + b8) + hi), 0, "claim: reveal mut indc mask out of range");
          let (is_unsafe, s) = get_opt_bool_masked(b0, s);
          let (lvls, s) = get_opt_u64_masked(b1, s);
          let (params, s) = get_opt_u64_masked(b2, s);
          let (indices, s) = get_opt_u64_masked(b3, s);
          let (typ, s) = get_opt_addr_masked(b4, s);
          let (ctors, s) = get_opt_ctor_entry_list_masked(b5, s);
          (RevealMutConstInfo::Indc(is_unsafe, lvls, params,
                                    indices, typ, ctors), s) } ,
        2 => {
          assert_eq!(hi, 0, "claim: reveal mut recr mask out of range");
          let (k, s) = get_opt_bool_masked(b0, s);
          let (is_unsafe, s) = get_opt_bool_masked(b1, s);
          let (lvls, s) = get_opt_u64_masked(b2, s);
          let (params, s) = get_opt_u64_masked(b3, s);
          let (indices, s) = get_opt_u64_masked(b4, s);
          let (motives, s) = get_opt_u64_masked(b5, s);
          let (minors, s) = get_opt_u64_masked(b6, s);
          let (typ, s) = get_opt_addr_masked(b7, s);
          let (rules, s) = get_opt_rule_list_masked(b8, s);
          (RevealMutConstInfo::Recr(k, is_unsafe, lvls, params, indices,
                                    motives, minors, typ, rules), s) } ,
      }
    }
⟧

def get_mut_entry := aiur_fn⟦
  fn get_mut_entry(stream: Bytes::Stream)
        -> ((UInt64::U64, RevealMutConstInfo), Bytes::Stream) {
      let (idx, s) = IxonDeserialize::get_tagn0(stream);
      let (info, s) = get_reveal_mut_const_info(s);
      ((idx, info), s)
    }
⟧

def get_mut_entry_list_inner := aiur_fn⟦
  fn get_mut_entry_list_inner(stream: Bytes::Stream, count: UInt64::U64)
        -> (Lists::List<(UInt64::U64, RevealMutConstInfo)>, Bytes::Stream) {
      match UInt64::is_zero(count) {
        1 => {  ((&(Lists::Node::Nil)), stream) } ,
        _ => {
          let (entry, s) = get_mut_entry(stream);
          let (rest, s2) = get_mut_entry_list_inner(s, UInt64::saturating_pred(count));
          ((&(Lists::Node::Cons(entry, rest))), s2) } ,
      }
    }
⟧

def get_reveal_info := aiur_fn⟦
  fn get_reveal_info(stream: Bytes::Stream) -> (RevealConstantInfo, Bytes::Stream) {
      let (variant, s) = IxonDeserialize::read_byte(stream);
      let (mask, s) = IxonDeserialize::get_tagn0(s);
      let [m0, m1, m2, m3, m4, m5, m6, m7] = mask;
      let mask_lo = UInt8::bit_decomposition(m0);
      let [b0, b1, b2, b3, b4, b5, b6, b7] = mask_lo;
      let mask_hi = UInt8::bit_decomposition(m1);
      let [b8, b9, b10, b11, b12, b13, b14, b15] = mask_hi;
      let hi = ((((((((((((b9 + b10) + b11) + b12) + b13) + b14) + b15)
        + UInt8::to_field(m2)) + UInt8::to_field(m3)) + UInt8::to_field(m4))
        + UInt8::to_field(m5)) + UInt8::to_field(m6)) + UInt8::to_field(m7));
      match UInt8::to_field(variant) {
        0 => {
          assert_eq!((((b6 + b7) + b8) + hi), 0, "claim: reveal defn mask out of range");
          let (kind, s) = get_opt_def_kind_masked(b0, s);
          let (safety, s) = get_opt_def_safety_masked(b1, s);
          let (lvls, s) = get_opt_u64_masked(b2, s);
          let (typ, s) = get_opt_addr_masked(b3, s);
          let (value, s) = get_opt_addr_masked(b4, s);
          let (asserts, s) = get_opt_def_asserts_masked(b5, s);
          (RevealConstantInfo::Defn(kind, safety, lvls, typ, value, asserts), s) } ,
        1 => {
          assert_eq!(hi, 0, "claim: reveal recr mask out of range");
          let (k, s) = get_opt_bool_masked(b0, s);
          let (is_unsafe, s) = get_opt_bool_masked(b1, s);
          let (lvls, s) = get_opt_u64_masked(b2, s);
          let (params, s) = get_opt_u64_masked(b3, s);
          let (indices, s) = get_opt_u64_masked(b4, s);
          let (motives, s) = get_opt_u64_masked(b5, s);
          let (minors, s) = get_opt_u64_masked(b6, s);
          let (typ, s) = get_opt_addr_masked(b7, s);
          let (rules, s) = get_opt_rule_list_masked(b8, s);
          (RevealConstantInfo::Recr(k, is_unsafe, lvls, params, indices,
                                    motives, minors, typ, rules), s) } ,
        2 => {
          assert_eq!(((((((b3 + b4) + b5) + b6) + b7) + b8) + hi), 0,
            "claim: reveal axio mask out of range");
          let (is_unsafe, s) = get_opt_bool_masked(b0, s);
          let (lvls, s) = get_opt_u64_masked(b1, s);
          let (typ, s) = get_opt_addr_masked(b2, s);
          (RevealConstantInfo::Axio(is_unsafe, lvls, typ), s) } ,
        3 => {
          assert_eq!(((((((b3 + b4) + b5) + b6) + b7) + b8) + hi), 0,
            "claim: reveal quot mask out of range");
          let (kind, s) = get_opt_quot_kind_masked(b0, s);
          let (lvls, s) = get_opt_u64_masked(b1, s);
          let (typ, s) = get_opt_addr_masked(b2, s);
          (RevealConstantInfo::Quot(kind, lvls, typ), s) } ,
        4 => {
          assert_eq!(((((((b3 + b4) + b5) + b6) + b7) + b8) + hi), 0,
            "claim: reveal cprj mask out of range");
          let (idx, s) = get_opt_u64_masked(b0, s);
          let (cidx, s) = get_opt_u64_masked(b1, s);
          let (block, s) = get_opt_addr_masked(b2, s);
          (RevealConstantInfo::CPrj(idx, cidx, block), s) } ,
        5 => {
          assert_eq!((((((((b2 + b3) + b4) + b5) + b6) + b7) + b8) + hi), 0,
            "claim: reveal rprj mask out of range");
          let (idx, s) = get_opt_u64_masked(b0, s);
          let (block, s) = get_opt_addr_masked(b1, s);
          (RevealConstantInfo::RPrj(idx, block), s) } ,
        6 => {
          assert_eq!((((((((b2 + b3) + b4) + b5) + b6) + b7) + b8) + hi), 0,
            "claim: reveal iprj mask out of range");
          let (idx, s) = get_opt_u64_masked(b0, s);
          let (block, s) = get_opt_addr_masked(b1, s);
          (RevealConstantInfo::IPrj(idx, block), s) } ,
        7 => {
          assert_eq!((((((((b2 + b3) + b4) + b5) + b6) + b7) + b8) + hi), 0,
            "claim: reveal dprj mask out of range");
          let (idx, s) = get_opt_u64_masked(b0, s);
          let (block, s) = get_opt_addr_masked(b1, s);
          (RevealConstantInfo::DPrj(idx, block), s) } ,
        8 => {
          assert_eq!(((((((((b1 + b2) + b3) + b4) + b5) + b6) + b7) + b8) + hi), 0,
            "claim: reveal muts mask out of range");
          let (components, s) = match b0 {
            0 => {  ((&(Lists::Node::Nil)), s) } ,
            1 => {
              let (count, s2) = IxonDeserialize::get_tagn0(s);
              get_mut_entry_list_inner(s2, count) } ,
          };
          (RevealConstantInfo::Muts(components), s) } ,
      }
    }
⟧

def expr_addr := aiur_fn⟦
  fn expr_addr(e_ref: &Ixon::Expr) -> Bytes::AddressRef {
      let bytes = IxonSerialize::put_expr((*(e_ref)), (&(Lists::Node::Nil)));
      Blake3::bytes_to_addr(bytes)
    }
⟧

def section_addr := aiur_fn⟦
  fn section_addr(binders: Lists::List<Ixon::BinderBlock>) -> Bytes::AddressRef {
      let bytes = IxonSerialize::put_binders(binders, (&(Lists::Node::Nil)));
      Blake3::bytes_to_addr(bytes)
    }
⟧

def def_kind_tag := aiur_fn⟦
  fn def_kind_tag(k: Ixon::DefKind) -> Field {
      match k {
        Ixon::DefKind::Definition => {  0 } ,
        Ixon::DefKind::Opaque => {  1 } ,
        Ixon::DefKind::Theorem => {  2 } ,
      }
    }
⟧

def def_safety_tag := aiur_fn⟦
  fn def_safety_tag(s: Ixon::DefinitionSafety) -> Field {
      match s {
        Ixon::DefinitionSafety::Unsafe => {  0 } ,
        Ixon::DefinitionSafety::Safe => {  1 } ,
        Ixon::DefinitionSafety::Partial => {  2 } ,
      }
    }
⟧

def quot_kind_tag := aiur_fn⟦
  fn quot_kind_tag(k: Ixon::QuotKind) -> Field {
      match k {
        Ixon::QuotKind::Typ => {  0 } ,
        Ixon::QuotKind::Ctor => {  1 } ,
        Ixon::QuotKind::Lift => {  2 } ,
        Ixon::QuotKind::Ind => {  3 } ,
      }
    }
⟧

def check_opt_def_kind := aiur_fn⟦
  fn check_opt_def_kind(real: Ixon::DefKind, opt: Options::Option<Ixon::DefKind>) -> () {
      match opt {
        Options::Option::None => {  () } ,
        Options::Option::Some(claimed) => {
          assert_eq!(def_kind_tag(real), def_kind_tag(claimed),
            "Reveal: claimed definition kind != real");
          () } ,
      }
    }
⟧

def check_opt_def_safety := aiur_fn⟦
  fn check_opt_def_safety(real: Ixon::DefinitionSafety,
                            opt: Options::Option<Ixon::DefinitionSafety>) -> () {
      match opt {
        Options::Option::None => {  () } ,
        Options::Option::Some(claimed) => {
          assert_eq!(def_safety_tag(real), def_safety_tag(claimed),
            "Reveal: claimed definition safety != real");
          () } ,
      }
    }
⟧

def check_opt_quot_kind := aiur_fn⟦
  fn check_opt_quot_kind(real: Ixon::QuotKind, opt: Options::Option<Ixon::QuotKind>) -> () {
      match opt {
        Options::Option::None => {  () } ,
        Options::Option::Some(claimed) => {
          assert_eq!(quot_kind_tag(real), quot_kind_tag(claimed),
            "Reveal: claimed quotient kind != real");
          () } ,
      }
    }
⟧

def check_opt_bool := aiur_fn⟦
  fn check_opt_bool(real: Field, opt: Options::Option<Field>) -> () {
      match opt {
        Options::Option::None => {  () } ,
        Options::Option::Some(claimed) => {
          assert_eq!(real, claimed, "Reveal: claimed flag != real");
          () } ,
      }
    }
⟧

def check_opt_u64 := aiur_fn⟦
  fn check_opt_u64(real: UInt64::U64, opt: Options::Option<UInt64::U64>) -> () {
      match opt {
        Options::Option::None => {  () } ,
        Options::Option::Some(claimed) => {
          assert_eq!(UInt64::eq(real, claimed), 1, "Reveal: claimed numeric field != real");
          () } ,
      }
    }
⟧

def check_opt_addr := aiur_fn⟦
  fn check_opt_addr(real: Bytes::AddressRef, opt: Options::Option<Bytes::AddressRef>) -> () {
      match opt {
        Options::Option::None => {  () } ,
        Options::Option::Some(claimed) => {
          assert_eq!(Bytes::address_eq(real, claimed), 1,
            "Reveal: claimed address field != real");
          () } ,
      }
    }
⟧

def check_opt_expr_addr := aiur_fn⟦
  fn check_opt_expr_addr(real_e: &Ixon::Expr, opt: Options::Option<Bytes::AddressRef>) -> () {
      match opt {
        Options::Option::None => {  () } ,
        Options::Option::Some(claimed) => {
          let computed = expr_addr(real_e);
          assert_eq!(Bytes::address_eq(computed, claimed), 1,
            "Reveal: claimed expr hash != hash of the real expr");
          () } ,
      }
    }
⟧

def check_opt_def_asserts := aiur_fn⟦
  fn check_opt_def_asserts(real: Field, opt: Options::Option<Field>) -> () {
      match opt {
        Options::Option::None => {  () } ,
        Options::Option::Some(claimed) => {
          assert_eq!(real, claimed, "Reveal: claimed definition asserts != real");
          () } ,
      }
    }
⟧

def check_field_modes := aiur_fn⟦
  fn check_field_modes(real: Lists::List<Field>, claimed: Lists::List<Field>) -> () {
      match (*(claimed)) {
        Lists::Node::Nil => {
          match (*(real)) {
            Lists::Node::Nil => {  () } ,
          } } ,
        Lists::Node::Cons(cm, rest_claimed) => {
          match (*(real)) {
            Lists::Node::Cons(rm, rest_real) => {
              assert_eq!(rm, cm, "Reveal: claimed constructor field mode != real");
              check_field_modes(rest_real, rest_claimed) } ,
          } } ,
      }
    }
⟧

def check_opt_field_modes := aiur_fn⟦
  fn check_opt_field_modes(real: Lists::List<Field>,
                             opt: Options::Option<Lists::List<Field>>) -> () {
      match opt {
        Options::Option::None => {  () } ,
        Options::Option::Some(claimed) => {  check_field_modes(real, claimed) } ,
      }
    }
⟧

def check_opt_section_addr := aiur_fn⟦
  fn check_opt_section_addr(real_binders: Lists::List<Ixon::BinderBlock>,
                              opt: Options::Option<Bytes::AddressRef>) -> () {
      match opt {
        Options::Option::None => {  () } ,
        Options::Option::Some(claimed) => {
          let computed = section_addr(real_binders);
          assert_eq!(Bytes::address_eq(computed, claimed), 1,
            "Reveal: claimed binder section hash != hash of the real section");
          () } ,
      }
    }
⟧

def check_recr_rules := aiur_fn⟦
  fn check_recr_rules(real: Lists::List<Ixon::RecursorRule>,
                        claimed: Lists::List<RevealRecursorRule>,
                        pos: UInt64::U64) -> () {
      match (*(claimed)) {
        Lists::Node::Nil => {
          match (*(real)) {
            Lists::Node::Nil => {  () } ,
          } } ,
        Lists::Node::Cons(cr, rest_claimed) => {
          match (*(real)) {
            Lists::Node::Cons(rr, rest_real) => {
              match cr {
                RevealRecursorRule::Mk(c_idx, c_fields, c_rhs) => {
                  match rr {
                    Ixon::RecursorRule::Mk(r_fields, r_rhs) => {
                      assert_eq!(UInt64::eq(c_idx, pos), 1,
                        "Reveal: claimed recursor rule index != its position");
                      assert_eq!(UInt64::eq(r_fields, c_fields), 1,
                        "Reveal: claimed recursor rule field count != real");
                      check_opt_expr_addr(r_rhs, Options::Option::Some(c_rhs));
                      check_recr_rules(rest_real, rest_claimed,
                        UInt64::wrapping_succ(pos)) } ,
                  } } ,
              } } ,
          } } ,
      }
    }
⟧

def check_opt_recr_rules := aiur_fn⟦
  fn check_opt_recr_rules(real: Lists::List<Ixon::RecursorRule>,
                            opt: Options::Option<Lists::List<RevealRecursorRule>>) -> () {
      match opt {
        Options::Option::None => {  () } ,
        Options::Option::Some(claimed) => {
          check_recr_rules(real, claimed,
            [UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0]) } ,
      }
    }
⟧

def check_ctor_entry := aiur_fn⟦
  fn check_ctor_entry(real_list: Lists::List<Ixon::Constructor>,
                        idx: UInt64::U64,
                        info: RevealConstructorInfo) -> () {
      let real_ctor = WordLists::lookup_u64(real_list, idx);
      match info {
        RevealConstructorInfo::Mk(opt_unsafe, opt_lvls, opt_cidx,
                                  opt_params, opt_fields, opt_typ, opt_field_modes) => {
          match real_ctor {
            Ixon::Constructor::Mk(r_unsafe, r_lvls, r_cidx, r_params, r_fields, r_modes, r_typ) => {
              check_opt_bool(r_unsafe, opt_unsafe);
              check_opt_u64(r_lvls, opt_lvls);
              check_opt_u64(r_cidx, opt_cidx);
              check_opt_u64(r_params, opt_params);
              check_opt_u64(r_fields, opt_fields);
              check_opt_expr_addr(r_typ, opt_typ);
              check_opt_field_modes(r_modes, opt_field_modes) } ,
          } } ,
      }
    }
⟧

def check_ctor_entries := aiur_fn⟦
  fn check_ctor_entries(real_list: Lists::List<Ixon::Constructor>,
                          claimed: Lists::List<(UInt64::U64, RevealConstructorInfo)>) -> () {
      match (*(claimed)) {
        Lists::Node::Nil => {  () } ,
        Lists::Node::Cons(entry, rest) => {
          match entry {
            (idx, info) => {
              check_ctor_entry(real_list, idx, info);
              check_ctor_entries(real_list, rest) } ,
          } } ,
      }
    }
⟧

def check_opt_ctor_entries := aiur_fn⟦
  fn check_opt_ctor_entries(real_list: Lists::List<Ixon::Constructor>,
                              opt: Options::Option<Lists::List<(UInt64::U64, RevealConstructorInfo)>>) -> () {
      match opt {
        Options::Option::None => {  () } ,
        Options::Option::Some(claimed) => {  check_ctor_entries(real_list, claimed) } ,
      }
    }
⟧

def check_mut_const := aiur_fn⟦
  fn check_mut_const(real: Ixon::MutConst, claimed: RevealMutConstInfo) -> () {
      match real {
        Ixon::MutConst::Defn(d) => {
          match claimed {
            RevealMutConstInfo::Defn(opt_kind, opt_safety, opt_lvls,
                                     opt_typ, opt_value, opt_asserts) => {
              match d {
                Ixon::Definition::Mk(r_kind, r_safety, r_asserts, r_lvls, r_typ, r_value) => {
                  check_opt_def_kind(r_kind, opt_kind);
                  check_opt_def_safety(r_safety, opt_safety);
                  check_opt_u64(r_lvls, opt_lvls);
                  check_opt_expr_addr(r_typ, opt_typ);
                  check_opt_expr_addr(r_value, opt_value);
                  check_opt_def_asserts(r_asserts, opt_asserts) } ,
              } } ,
          } } ,
        Ixon::MutConst::Indc(i) => {
          match claimed {
            RevealMutConstInfo::Indc(opt_unsafe, opt_lvls,
                                     opt_params, opt_indices,
                                     opt_typ, opt_ctors) => {
              match i {
                Ixon::Inductive::Mk(r_unsafe, r_lvls, r_params,
                              r_indices, r_typ, r_ctors) => {
                  check_opt_bool(r_unsafe, opt_unsafe);
                  check_opt_u64(r_lvls, opt_lvls);
                  check_opt_u64(r_params, opt_params);
                  check_opt_u64(r_indices, opt_indices);
                  check_opt_expr_addr(r_typ, opt_typ);
                  check_opt_ctor_entries(r_ctors, opt_ctors) } ,
              } } ,
          } } ,
        Ixon::MutConst::Recr(r) => {
          match claimed {
            RevealMutConstInfo::Recr(opt_k, opt_unsafe, opt_lvls, opt_params,
                                     opt_indices, opt_motives, opt_minors,
                                     opt_typ, opt_rules) => {
              match r {
                Ixon::Recursor::Mk(r_k, r_unsafe, r_lvls, r_params, r_indices,
                             r_motives, r_minors, r_typ, r_rules) => {
                  check_opt_bool(r_k, opt_k);
                  check_opt_bool(r_unsafe, opt_unsafe);
                  check_opt_u64(r_lvls, opt_lvls);
                  check_opt_u64(r_params, opt_params);
                  check_opt_u64(r_indices, opt_indices);
                  check_opt_u64(r_motives, opt_motives);
                  check_opt_u64(r_minors, opt_minors);
                  check_opt_expr_addr(r_typ, opt_typ);
                  check_opt_recr_rules(r_rules, opt_rules) } ,
              } } ,
          } } ,
      }
    }
⟧

def check_muts_components := aiur_fn⟦
  fn check_muts_components(real: Lists::List<Ixon::MutConst>,
                             claimed: Lists::List<(UInt64::U64, RevealMutConstInfo)>) -> () {
      match (*(claimed)) {
        Lists::Node::Nil => {  () } ,
        Lists::Node::Cons(entry, rest_claimed) => {
          match entry {
            (idx, info) => {
              let real_mc = WordLists::lookup_u64(real, idx);
              check_mut_const(real_mc, info);
              check_muts_components(real, rest_claimed) } ,
          } } ,
      }
    }
⟧

def run_reveal := aiur_fn⟦
  fn run_reveal(comm_addr: Bytes::AddressRef, info: RevealConstantInfo,
                opt_binders: Options::Option<Bytes::AddressRef>) -> () {
      let c = Ingress::load_verified_constant(comm_addr);
      match c {
        Ixon::Constant::Mk(ci, _, _, _, binders) => {
          check_opt_section_addr(binders, opt_binders);
          match ci {
            Ixon::ConstantInfo::Defn(d) => {
              match info {
                RevealConstantInfo::Defn(opt_kind, opt_safety, opt_lvls,
                                         opt_typ, opt_value, opt_asserts) => {
                  match d {
                    Ixon::Definition::Mk(r_kind, r_safety, r_asserts, r_lvls, r_typ, r_value) => {
                      check_opt_def_kind(r_kind, opt_kind);
                      check_opt_def_safety(r_safety, opt_safety);
                      check_opt_u64(r_lvls, opt_lvls);
                      check_opt_expr_addr(r_typ, opt_typ);
                      check_opt_expr_addr(r_value, opt_value);
                      check_opt_def_asserts(r_asserts, opt_asserts) } ,
                  } } ,
              } } ,
            Ixon::ConstantInfo::Recr(r) => {
              match info {
                RevealConstantInfo::Recr(opt_k, opt_unsafe, opt_lvls, opt_params,
                                         opt_indices, opt_motives, opt_minors,
                                         opt_typ, opt_rules) => {
                  match r {
                    Ixon::Recursor::Mk(r_k, r_unsafe, r_lvls, r_params, r_indices,
                                 r_motives, r_minors, r_typ, r_rules) => {
                      check_opt_bool(r_k, opt_k);
                      check_opt_bool(r_unsafe, opt_unsafe);
                      check_opt_u64(r_lvls, opt_lvls);
                      check_opt_u64(r_params, opt_params);
                      check_opt_u64(r_indices, opt_indices);
                      check_opt_u64(r_motives, opt_motives);
                      check_opt_u64(r_minors, opt_minors);
                      check_opt_expr_addr(r_typ, opt_typ);
                      check_opt_recr_rules(r_rules, opt_rules) } ,
                  } } ,
              } } ,
            Ixon::ConstantInfo::Axio(a) => {
              match info {
                RevealConstantInfo::Axio(opt_unsafe, opt_lvls, opt_typ) => {
                  match a {
                    Ixon::Axiom::Mk(r_unsafe, r_lvls, r_typ) => {
                      check_opt_bool(r_unsafe, opt_unsafe);
                      check_opt_u64(r_lvls, opt_lvls);
                      check_opt_expr_addr(r_typ, opt_typ) } ,
                  } } ,
              } } ,
            Ixon::ConstantInfo::Quot(q) => {
              match info {
                RevealConstantInfo::Quot(opt_kind, opt_lvls, opt_typ) => {
                  match q {
                    Ixon::Quotient::Mk(r_kind, r_lvls, r_typ) => {
                      check_opt_quot_kind(r_kind, opt_kind);
                      check_opt_u64(r_lvls, opt_lvls);
                      check_opt_expr_addr(r_typ, opt_typ) } ,
                  } } ,
              } } ,
            Ixon::ConstantInfo::CPrj(p) => {
              match info {
                RevealConstantInfo::CPrj(opt_idx, opt_cidx, opt_block) => {
                  match p {
                    Ixon::ConstructorProj::Mk(r_idx, r_cidx, r_block) => {
                      check_opt_u64(r_idx, opt_idx);
                      check_opt_u64(r_cidx, opt_cidx);
                      check_opt_addr(r_block, opt_block) } ,
                  } } ,
              } } ,
            Ixon::ConstantInfo::RPrj(p) => {
              match info {
                RevealConstantInfo::RPrj(opt_idx, opt_block) => {
                  match p {
                    Ixon::RecursorProj::Mk(r_idx, r_block) => {
                      check_opt_u64(r_idx, opt_idx);
                      check_opt_addr(r_block, opt_block) } ,
                  } } ,
              } } ,
            Ixon::ConstantInfo::IPrj(p) => {
              match info {
                RevealConstantInfo::IPrj(opt_idx, opt_block) => {
                  match p {
                    Ixon::InductiveProj::Mk(r_idx, r_block) => {
                      check_opt_u64(r_idx, opt_idx);
                      check_opt_addr(r_block, opt_block) } ,
                  } } ,
              } } ,
            Ixon::ConstantInfo::DPrj(p) => {
              match info {
                RevealConstantInfo::DPrj(opt_idx, opt_block) => {
                  match p {
                    Ixon::DefinitionProj::Mk(r_idx, r_block) => {
                      check_opt_u64(r_idx, opt_idx);
                      check_opt_addr(r_block, opt_block) } ,
                  } } ,
              } } ,
            Ixon::ConstantInfo::Muts(real_mc_list) => {
              match info {
                RevealConstantInfo::Muts(claimed_components) => {
                  check_muts_components(real_mc_list, claimed_components) } ,
              } } ,
          } } ,
      }
    }
⟧

def run_contains := aiur_fn⟦
  fn run_contains(tree_root: Bytes::AddressRef, target: Bytes::AddressRef) -> () {
      let leaves = load_assumption_tree(tree_root);
      assert_eq!(KernelWhnf::se_addr_in(target, leaves), 1,
        "Contains: target is not a leaf of the claimed tree");
    }
⟧

  -- Eval-assumed `CheckEnv` walk: always traverses owned leaves under `rc` (never routing
  -- through `IxVMCompat::check_owned`, which does not carry `evalAssumptions`).
def run_check_env_eval := aiur_fn⟦
  fn run_check_env_eval(rc: KernelRoles::RoleCtx, env_root: Bytes::AddressRef,
                        asm: Options::Option<Bytes::AddressRef>) -> () {
      let owned = load_assumption_tree(env_root);
      match (*(owned)) {
        Lists::Node::Nil => {
          assert_eq!(0, 1, "CheckEnv: owned tree has no leaves");
          () } ,
        Lists::Node::Cons(_, _) => {  () } ,
      };
      assert_leaves_claimable(rc, owned);
      match asm {
        Options::Option::None => {  walk_leaves_transitive(rc, owned) } ,
        Options::Option::Some(r) => {
          let owned_set = addr_set_build(owned, RBTreeMap::RBTreeMap::Nil);
          let asm_set = addr_set_build(load_assumption_tree(r), RBTreeMap::RBTreeMap::Nil);
          env_walk_leaves(rc, owned, owned_set, asm_set) } ,
      }
    }
⟧

  -- Eval-assumed `Check` claim (validators 10 / 11): decodes `eval_root` after `asm`
  -- matching `Ix.DynamicLink.getEvalAssumedClaim`, loads verified `EvalAssumption` leaves,
  -- and runs the typing walk under `MkEval` / `AssumedEval`.
def run_check_claim_eval := aiur_fn⟦
  fn run_check_claim_eval(validator: Field, s: Bytes::Stream) -> () {
      let (binding, axioms, s) = get_claim_context(s);
      let (target, s2) = IxonDeserialize::get_address(s);
      let (asm, s3) = get_opt_addr(s2);
      let (eval_root, rest) = IxonDeserialize::get_address(s3);
      let Lists::Node::Nil = (*(rest));
      let rc = KernelRoles::load_role_ctx_eval(binding, validator, axioms, eval_root);
      assert_claimable(rc, target);
      match asm {
        Options::Option::None => {  run_check_transitive(rc, target) } ,
        Options::Option::Some(r) => {
          let asm_leaves = load_assumption_tree(r);
          let asm_set = addr_set_build(asm_leaves, RBTreeMap::RBTreeMap::Nil);
          env_walk(rc, target, RBTreeMap::RBTreeMap::Nil, asm_set, 2) } ,
      };
      check_axiom_leaves(rc, axioms, asm)
    }
⟧

  -- Eval-assumed `CheckEnv` claim (validators 10 / 11): decodes `eval_root` after `asm`
  -- matching `Ix.DynamicLink.getEvalAssumedClaim`, loads verified `EvalAssumption` leaves,
  -- and runs the environment walk under `MkEval` / `AssumedEval`.
def run_check_env_claim_eval := aiur_fn⟦
  fn run_check_env_claim_eval(validator: Field, s: Bytes::Stream) -> () {
      let (binding, axioms, s) = get_claim_context(s);
      let (root, s2) = IxonDeserialize::get_address(s);
      let (asm, s3) = get_opt_addr(s2);
      let (eval_root, rest) = IxonDeserialize::get_address(s3);
      let Lists::Node::Nil = (*(rest));
      let rc = KernelRoles::load_role_ctx_eval(binding, validator, axioms, eval_root);
      run_check_env_eval(rc, root, asm);
      check_axiom_leaves(rc, axioms, asm)
    }
⟧

def run_claim := aiur_fn⟦
  fn run_claim(digest: [Field; 8]) -> () {

      let (idx, len) = hint::<(Field, Field)>("ixvm.io.claim", digest);
      let bytes = IxByteStream::read_finite_byte_stream(0, idx, len);

      let h = Blake3::hash(bytes);
      assert_eq!(Blake3::pack_digest(h), digest,
        "claim: bytes do not hash to the public claim digest");

      let (tag, s) = IxonDeserialize::get_tagn4(bytes);
      let (flag, size) = tag;
      assert_eq!(flag, 14, "claim: wrong TagN flag");

      let [_, sz1, sz2, sz3, sz4, sz5, sz6, sz7] = size;
      assert_eq!(((((((UInt8::to_field(sz1) + UInt8::to_field(sz2)) + UInt8::to_field(sz3))
                    + UInt8::to_field(sz4)) + UInt8::to_field(sz5)) + UInt8::to_field(sz6))
                    + UInt8::to_field(sz7)), 0,
        "claim: TagN size exceeds a single byte");
      let variant = size[0];

      let (format, s) = IxonDeserialize::read_byte(s);
      assert_eq!(UInt8::to_field(format), 4, "claim: unsupported object format");
      let (validator, s) = IxonDeserialize::read_byte(s);
      match UInt8::to_field(variant) {
        3 => {
          assert_eq!(UInt8::to_field(validator), 3, "claim: wrong validator identity");
          let (binding, axioms, s) = get_claim_context(s);
          let rc = KernelRoles::load_role_ctx(binding, 3, axioms);
          let (input, s) = IxonDeserialize::get_address(s);
          let (output, s) = IxonDeserialize::get_address(s);
          let (asm, rest) = get_opt_addr(s);
          let Lists::Node::Nil = (*(rest));
          KernelEval::run_eval(rc, input, output, asm);
          check_axiom_leaves(rc, axioms, asm) } ,
        4 => {
          match UInt8::to_field(validator) {
            10 => {  run_check_claim_eval(10, s) } ,
            11 => {  run_check_claim_eval(11, s) } ,
            _ => {
              let (binding, axioms, s) = get_claim_context(s);
              let rc = KernelRoles::load_role_ctx(binding, UInt8::to_field(validator), axioms);
              let (target, s2) = IxonDeserialize::get_address(s);
              let (asm, rest) = get_opt_addr(s2);
              let Lists::Node::Nil = (*(rest));
              assert_claimable(rc, target);
              match asm {
                Options::Option::None => {  run_check_transitive(rc, target) } ,
                Options::Option::Some(r) => {
                  let asm_leaves = load_assumption_tree(r);
                  let asm_set = addr_set_build(asm_leaves, RBTreeMap::RBTreeMap::Nil);

                  env_walk(rc, target, RBTreeMap::RBTreeMap::Nil, asm_set, 2) } ,
              };
              check_axiom_leaves(rc, axioms, asm) } ,
          } } ,
        5 => {
          match UInt8::to_field(validator) {
            10 => {  run_check_env_claim_eval(10, s) } ,
            11 => {  run_check_env_claim_eval(11, s) } ,
            _ => {
              let (binding, axioms, s) = get_claim_context(s);
              let rc = KernelRoles::load_role_ctx(binding, UInt8::to_field(validator), axioms);
              let (root, s2) = IxonDeserialize::get_address(s);
              let (asm, rest) = get_opt_addr(s2);
              let Lists::Node::Nil = (*(rest));
              run_check_env(rc, root, asm);
              check_axiom_leaves(rc, axioms, asm) } ,
          } } ,
        6 => {
          assert_eq!(UInt8::to_field(validator), 0, "claim: wrong validator identity");
          let (comm, s2) = IxonDeserialize::get_address(s);
          let (info, s3) = get_reveal_info(s2);
          let (opt_binders, rest) = get_opt_addr(s3);
          let Lists::Node::Nil = (*(rest));
          run_reveal(comm, info, opt_binders) } ,
        7 => {
          assert_eq!(UInt8::to_field(validator), 0, "claim: wrong validator identity");
          let (tree, s2) = IxonDeserialize::get_address(s);
          let (target, rest) = IxonDeserialize::get_address(s2);
          let Lists::Node::Nil = (*(rest));
          run_contains(tree, target) } ,
        9 => {
          assert_eq!(UInt8::to_field(validator), 2, "claim: wrong resource validator identity");

          assert_eq!(0, 1, "claim: resource-v1 is not implemented by IxVM");
          () } ,
        10 => {

          assert_eq!(UInt8::to_field(validator), 3, "claim: wrong validator identity");
          let (spec, s2) = IxonDeserialize::get_address(s);
          assert_eq!(Bytes::address_eq(spec, KernelRoleSpec::spec_digest()), 1,
            "claim: specification digest is not this circuit's");
          let (binding, rest) = IxonDeserialize::get_address(s2);
          let Lists::Node::Nil = (*(rest));
          KernelRoles::validate_binding(binding) } ,
      }
    }
⟧

end

end IxVM_A

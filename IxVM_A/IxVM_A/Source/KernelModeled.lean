import Aiur.Modules.Function

/-! # IxVM module `KernelModeled`

The checked inductive route for mutual and nested inductive declarations: IxVM validates
every mutual or nested block directly against Lean's kernel rules without any prover-side
model advice or channel-7 hints.

* **The route** is a function of the inductive block alone (`block_is_modeled`): two or
  more types, or a syntactic nested occurrence in a constructor. Every other block takes
  the native route (`KernelCheck`), which the kernel's `nativeShape?` recognises: one
  type, one recursor.
* **Standalone block check (`check_modeled_block`)**: validates every member of a mutual
  or nested block (universe count, parameter count and defeq agreement, result universe
  agreement, former shape, well-scopedness, safety, no role), every constructor (G1 record
  pins, parameter agreement, return type, G2 syntactic uniform occurrences on the raw
  stored constructor before whnf/ζ, field universes, strict positivity + U4 + derived-aux
  containment), derives the exact ordered auxiliary list `derived = nested_walk(...)` (G3),
  and validates every auxiliary member (safety, result sort equals block sort, field
  universes `≤ lvl0`, strict positivity + U4 + return-index check).
* **Recursor family check (`check_family`)**: runs `check_modeled_block`, checks that the
  recursor family record has exactly one safe, non-K recursor per member of the flattened
  block in derived BFS order (G3 + G7), checks rule well-scoping and rule counts (G1),
  and compares every recursor type and every rule syntactically against the canonical
  reconstruction (`KernelCheck::check_recursor_canonical_at`, G5 + G6).
* **Use sites** (`KernelInfer`, `KernelInferOnly`, `KernelWhnf`, `KernelDefEq`) call
  `proj_ctor`, `proj_allowed_at`, `block_is_modeled` and `fire_ok`: `.proj` is allowed on
  native blocks and on 1-constructor, 0-index, never-zero-sort members of modeled blocks
  (`modeled_proj_eligible`); structure eta and unit-like conversion stay restricted to
  non-recursive native blocks; and the iota step of a modeled recursor compares the
  constructor's parameters and levels with the recursor's (`paramsBlind := false`).

Named Aiur declarations, elaborated together by `IxVM_A.Program`. -/

namespace IxVM_A

aiur_module KernelModeled where

  -- ## The route

def muts_indc_count := aiur_fn⟦
  fn muts_indc_count(members: Lists::List<Ixon::MutConst>) -> Field {
      match (*(members)) {
        Lists::Node::Nil => {  0 } ,
        Lists::Node::Cons(m, rest) => {
          match m {
            Ixon::MutConst::Indc(_) => {  muts_indc_count(rest) + 1 } ,
            _ => {  muts_indc_count(rest) } ,
          } } ,
      }
    }
⟧

def first_indc_pos := aiur_fn⟦
  fn first_indc_pos(members: Lists::List<Ixon::MutConst>, pos: Field) -> (Field, Field) {
      match (*(members)) {
        Lists::Node::Cons(m, rest) => {
          match m {
            Ixon::MutConst::Indc(ind) => {
              match ind {
                Ixon::Inductive::Mk(_, _, _, _, _, ctors) => {
                  (pos, Lists::length(ctors)) } ,
              } } ,
            _ => {  first_indc_pos(rest, pos + 1) } ,
          } } ,
      }
    }
⟧

  -- The route of an inductive block: 1 (modeled) for two or more types or a nested
  -- occurrence, 0 (native) otherwise; 0 for a record that is not an inductive block.

def block_is_modeled := aiur_fn⟦
  fn block_is_modeled(block: Bytes::AddressRef) -> Field {
      let c = Ingress::load_verified_constant(block);
      match c {
        Ixon::Constant::Mk(info, _, _, _, _) => {
          match info {
            Ixon::ConstantInfo::Muts(members) => {
              match muts_indc_count(members) {
                0 => {  0 } ,
                1 => {
                  let (pos, n_ctors) = first_indc_pos(members, 0);
                  let mems = Ingress::build_recur_addrs(members, block);
                  ctors_nested(block, pos, n_ctors, mems, 0) } ,
                _ => {  1 } ,
              } } ,
            _ => {  0 } ,
          } } ,
      }
    }
⟧

  -- Two or more types: the gate the structure-eta and unit-like sites need (a one-type
  -- nested block's structure is recursive, which `KernelWhnf::struct_is_rec`'s scan finds,
  -- and a field-less constructor has no nested occurrence).

def block_is_multi := aiur_fn⟦
  fn block_is_multi(block: Bytes::AddressRef) -> Field {
      let c = Ingress::load_verified_constant(block);
      match c {
        Ixon::Constant::Mk(info, _, _, _, _) => {
          match info {
            Ixon::ConstantInfo::Muts(members) => {
              match muts_indc_count(members) {
                0 => {  0 } ,
                1 => {  0 } ,
                _ => {  1 } ,
              } } ,
            _ => {  0 } ,
          } } ,
      }
    }
⟧

def ctors_nested := aiur_fn⟦
  fn ctors_nested(block: Bytes::AddressRef, pos: Field, n_ctors: Field,
                  mems: Lists::List<Bytes::AddressRef>, cidx: Field) -> Field {
      match n_ctors - cidx {
        0 => {  0 } ,
        _ => {
          let cci = (*(Ingress::get_ci_cprj(block, pos, cidx)));
          match cci {
            KernelTypes::KConstantInfo::Ctor(_, cty, _, _, _, np, _, _) => {
              let body = KernelCheck::peel_n_foralls(cty, np);
              -- most constructors mention no member: one pass of `se_mentions`, no loads
              let found = match KernelWhnf::se_mentions(body, mems) {
                0 => {  0 } ,
                _ => {  nested_scan(body, mems) } ,
              };
              match found {
                1 => {  1 } ,
                _ => {  ctors_nested(block, pos, n_ctors, mems, cidx + 1) } ,
              } } ,
          } } ,
      }
    }
⟧

  -- Does `e` contain an application `I a⃗` of an inductive `I` outside the block whose
  -- arguments mention a member? Syntactic, as Lean's nested detection is.

def nested_scan := aiur_fn⟦
  fn nested_scan(e: KernelTypes::KExpr, mems: Lists::List<Bytes::AddressRef>) -> Field {
      match (*(e)) {
        KernelTypes::KExprNode::App(_, _) => {
          let (head, args) = KernelTypes::collect_spine(e);
          let here = match (*(head)) {
            KernelTypes::KExprNode::Const(h, _) => {
              match KernelWhnf::se_addr_in(h, mems) {
                1 => {  0 } ,
                _ => {
                  -- the arguments first: `addr_is_inductive` loads the head
                  match nested_mentions(args, mems) {
                    1 => {  addr_is_inductive(h) } ,
                    _ => {  0 } ,
                  } } ,
              } } ,
            _ => {  nested_scan(head, mems) } ,
          };
          match here {
            1 => {  1 } ,
            _ => {  nested_scan_list(args, mems) } ,
          } } ,
        KernelTypes::KExprNode::Lam(t, b, _) => {
          match nested_scan(t, mems) {
            1 => {  1 } ,
            _ => {  nested_scan(b, mems) } ,
          } } ,
        KernelTypes::KExprNode::Forall(t, b, _) => {
          match nested_scan(t, mems) {
            1 => {  1 } ,
            _ => {  nested_scan(b, mems) } ,
          } } ,
        KernelTypes::KExprNode::Let(t, v, b) => {
          match nested_scan(t, mems) {
            1 => {  1 } ,
            _ => {
              match nested_scan(v, mems) {
                1 => {  1 } ,
                _ => {  nested_scan(b, mems) } ,
              } } ,
          } } ,
        KernelTypes::KExprNode::Proj(_, _, x) => {  nested_scan(x, mems) } ,
        _ => {  0 } ,
      }
    }
⟧

def nested_scan_list := aiur_fn⟦
  fn nested_scan_list(es: Lists::List<KernelTypes::KExpr>, mems: Lists::List<Bytes::AddressRef>) -> Field {
      match (*(es)) {
        Lists::Node::Nil => {  0 } ,
        Lists::Node::Cons(e, rest) => {
          match nested_scan(e, mems) {
            1 => {  1 } ,
            _ => {  nested_scan_list(rest, mems) } ,
          } } ,
      }
    }
⟧

def nested_mentions := aiur_fn⟦
  fn nested_mentions(es: Lists::List<KernelTypes::KExpr>, mems: Lists::List<Bytes::AddressRef>) -> Field {
      match (*(es)) {
        Lists::Node::Nil => {  0 } ,
        Lists::Node::Cons(e, rest) => {
          match KernelWhnf::se_mentions(e, mems) {
            1 => {  1 } ,
            _ => {  nested_mentions(rest, mems) } ,
          } } ,
      }
    }
⟧

def addr_is_inductive := aiur_fn⟦
  fn addr_is_inductive(a: Bytes::AddressRef) -> Field {
      match (*(Ingress::get_ci(a))) {
        KernelTypes::KConstantInfo::Induct(_, _, _, _, _, _, _, _) => {  1 } ,
        _ => {  0 } ,
      }
    }
⟧

  -- The inductive block a recursor's family eliminates: the block of its first
  -- motive's carrier.

def rec_family_block := aiur_fn⟦
  fn rec_family_block(rec_addr: Bytes::AddressRef) -> Bytes::AddressRef {
      match (*(Ingress::get_ci(rec_addr))) {
        KernelTypes::KConstantInfo::Rec(_, ty, np, _, _, _, _, _, _, _, _) => {
          let after = KernelCheck::peel_n_foralls(ty, np);
          match (*(after)) {
            KernelTypes::KExprNode::Forall(mdom, _, _) => {
              let carrier = last_binder_dom(mdom);
              let (head, _) = KernelTypes::collect_spine(carrier);
              match (*(head)) {
                KernelTypes::KExprNode::Const(t0, _) => {
                  match (*(Ingress::get_ci(t0))) {
                    KernelTypes::KConstantInfo::Induct(_, _, _, _, _, _, b, _) => {  b } ,
                  } } ,
              } } ,
          } } ,
      }
    }
⟧

def last_binder_dom := aiur_fn⟦
  fn last_binder_dom(e: KernelTypes::KExpr) -> KernelTypes::KExpr {
      match (*(e)) {
        KernelTypes::KExprNode::Forall(d, b, _) => {
          match (*(b)) {
            KernelTypes::KExprNode::Forall(_, _, _) => {  last_binder_dom(b) } ,
            _ => {  d } ,
          } } ,
      }
    }
⟧

  -- ## Use sites

  -- Legacy gate kept for observation name stability.

def assert_proj_allowed := aiur_fn⟦
  fn assert_proj_allowed(block: Bytes::AddressRef) -> () {
      assert_eq!(block_is_modeled(block), 0,
        "projection on a member of a mutual or nested block");
      ()
    }
⟧

  -- The structure's constructor, at a native block or a projection-eligible member of a
  -- modeled block: the projection sites call this in place of `Ingress::get_ci_cprj`,
  -- memoized per structure.

def proj_ctor := aiur_fn⟦
  fn proj_ctor(block: Bytes::AddressRef, ind_idx: Field) -> &KernelTypes::KConstantInfo {
      assert_eq!(proj_allowed_at(block, ind_idx), 1,
        "projection on a member of a mutual or nested block");
      Ingress::get_ci_cprj(block, ind_idx, 0)
    }
⟧

def ind_is_modeled := aiur_fn⟦
  fn ind_is_modeled(ind_addr: Bytes::AddressRef) -> Field {
      match (*(Ingress::get_ci(ind_addr))) {
        KernelTypes::KConstantInfo::Induct(_, _, _, _, _, _, b, _) => {  block_is_modeled(b) } ,
        _ => {  0 } ,
      }
    }
⟧

  -- The iota step's comparison at a modeled recursor (`paramsBlind := false`,
  -- `IxCK/Kernel/Core.lean` `iotaRec`, `recFireComparands`): the constructor's levels and
  -- parameters are the comparands the recursor's major domain gives, at the redex's
  -- levels and prefix arguments. 1 at a native recursor.

def fire_ok := aiur_fn⟦
  inline fn fire_ok(rc: KernelRoles::RoleCtx, nmot: Field, head: KernelTypes::KExpr,
                    us: Lists::List<KernelTypes::KLevel>, spine: Lists::List<KernelTypes::KExpr>,
                    major: KernelTypes::KExpr, types: Lists::List<KernelTypes::KExpr>) -> Field {
      match nmot - 1 {
        0 => {  1 } ,
        _ => {  fire_compare(rc, head, us, spine, major, types) } ,
      }
    }
⟧

  -- A recursor with several motives is a modeled family's: a native recursor has one
  -- (`KernelCheck::check_const`), a modeled family two or more (`check_recs`).

def fire_compare := aiur_fn⟦
  fn fire_compare(rc: KernelRoles::RoleCtx, head: KernelTypes::KExpr, us: Lists::List<KernelTypes::KLevel>,
                  spine: Lists::List<KernelTypes::KExpr>, major: KernelTypes::KExpr,
                  types: Lists::List<KernelTypes::KExpr>) -> Field {
      match (*(head)) {
        KernelTypes::KExprNode::Const(raddr, _) => {
          match block_is_modeled(rec_family_block(raddr)) {
            0 => {  1 } ,
            _ => {
              let (_, ilvls, pins, rp) = rec_comparands(raddr);
              let lv = KernelLevels::level_list_inst(ilvls, us);
              let substs = Lists::reverse(Lists::take(spine, rp));
              let pins_i = inst_pins(pins, us, substs);
              let (mh, margs) = KernelTypes::collect_spine(major);
              match (*(mh)) {
                KernelTypes::KExprNode::Const(_, usj) => {
                  match level_list_equal(usj, lv) {
                    0 => {  0 } ,
                    _ => {
                      defeq_list_ok(rc, Lists::take(margs, Lists::length(pins_i)), pins_i, types) } ,
                  } } ,
                _ => {  0 } ,
              } } ,
          } } ,
        _ => {  1 } ,
      }
    }
⟧

def rec_comparands := aiur_fn⟦
  fn rec_comparands(raddr: Bytes::AddressRef)
        -> (Bytes::AddressRef, Lists::List<KernelTypes::KLevel>, Lists::List<KernelTypes::KExpr>, Field) {
      match (*(Ingress::get_ci(raddr))) {
        KernelTypes::KConstantInfo::Rec(_, ty, np, ni, nmot, nmin, _, _, _, _, _) => {
          let (iaddr, ilvls, pins) = rec_major_pins(ty, np + nmot + nmin, ni);
          (iaddr, ilvls, pins, np + nmot + nmin) } ,
      }
    }
⟧

def inst_pins := aiur_fn⟦
  fn inst_pins(pins: Lists::List<KernelTypes::KExpr>, us: Lists::List<KernelTypes::KLevel>,
               substs: Lists::List<KernelTypes::KExpr>) -> Lists::List<KernelTypes::KExpr> {
      match (*(pins)) {
        Lists::Node::Nil => {  (&(Lists::Node::Nil)) } ,
        Lists::Node::Cons(p, rest) => {
          let pl = KernelLevels::expr_inst_levels(p, us);
          (&(Lists::Node::Cons(KernelSubst::expr_inst_many(pl, substs, 0),
                                inst_pins(rest, us, substs)))) } ,
      }
    }
⟧

def level_list_equal := aiur_fn⟦
  fn level_list_equal(a: Lists::List<KernelTypes::KLevel>, b: Lists::List<KernelTypes::KLevel>) -> Field {
      match (*(a)) {
        Lists::Node::Nil => {
          match (*(b)) {
            Lists::Node::Nil => {  1 } ,
            _ => {  0 } ,
          } } ,
        Lists::Node::Cons(x, xr) => {
          match (*(b)) {
            Lists::Node::Nil => {  0 } ,
            Lists::Node::Cons(y, yr) => {
              match KernelLevels::level_equal(x, y) {
                1 => {  level_list_equal(xr, yr) } ,
                _ => {  0 } ,
              } } ,
          } } ,
      }
    }
⟧

def defeq_list_ok := aiur_fn⟦
  fn defeq_list_ok(rc: KernelRoles::RoleCtx, xs: Lists::List<KernelTypes::KExpr>,
                   ys: Lists::List<KernelTypes::KExpr>, types: Lists::List<KernelTypes::KExpr>) -> Field {
      match (*(xs)) {
        Lists::Node::Nil => {
          match (*(ys)) {
            Lists::Node::Nil => {  1 } ,
            _ => {  0 } ,
          } } ,
        Lists::Node::Cons(x, xr) => {
          match (*(ys)) {
            Lists::Node::Nil => {  0 } ,
            Lists::Node::Cons(y, yr) => {
              match KernelDefEq::k_is_def_eq(rc, x, y, types) {
                1 => {  defeq_list_ok(rc, xr, yr, types) } ,
                _ => {  0 } ,
              } } ,
          } } ,
      }
    }
⟧

  -- The major premise's carrier, its levels, and its parameter arguments lowered into the
  -- rule-prefix context (`nestedRuleShape`): the domain is `I.{l⃗} a⃗ i⃗` with `i⃗` exactly
  -- the index variables, and no parameter argument mentions an index variable.

def rec_major_pins := aiur_fn⟦
  fn rec_major_pins(ty: KernelTypes::KExpr, rp: Field, ni: Field)
        -> (Bytes::AddressRef, Lists::List<KernelTypes::KLevel>, Lists::List<KernelTypes::KExpr>) {
      let after = KernelCheck::peel_n_foralls(ty, rp + ni);
      match (*(after)) {
        KernelTypes::KExprNode::Forall(dom, _, _) => {
          let (h, args) = KernelTypes::collect_spine(dom);
          match (*(h)) {
            KernelTypes::KExprNode::Const(iaddr, ilvls) => {
              match (*(Ingress::get_ci(iaddr))) {
                KernelTypes::KConstantInfo::Induct(_, _, inp, ini, _, _, _, _) => {
                  assert_eq!(ini, ni, "recursor index count differs from its major's");
                  assert_eq!(Lists::length(args), inp + ini,
                    "recursor major premise is not its inductive fully applied");
                  assert_index_vars(Lists::drop(args, inp), ni, 0);
                  (iaddr, ilvls, lower_pins(Lists::take(args, inp), ni)) } ,
              } } ,
          } } ,
      }
    }
⟧

def assert_index_vars := aiur_fn⟦
  fn assert_index_vars(args: Lists::List<KernelTypes::KExpr>, ni: Field, i: Field) -> () {
      match ni - i {
        0 => {  () } ,
        _ => {
          let Lists::Node::Cons(a, rest) = (*(args));
          match (*(a)) {
            KernelTypes::KExprNode::BVar(j) => {
              assert_eq!(j, (ni - 1) - i, "recursor major premise: an index argument is not its variable");
              assert_index_vars(rest, ni, i + 1) } ,
          } } ,
      }
    }
⟧

def lower_pins := aiur_fn⟦
  fn lower_pins(ps: Lists::List<KernelTypes::KExpr>, ni: Field) -> Lists::List<KernelTypes::KExpr> {
      match (*(ps)) {
        Lists::Node::Nil => {  (&(Lists::Node::Nil)) } ,
        Lists::Node::Cons(p, rest) => {
          assert_eq!(KernelSubst::has_bvar_in_range(p, 0, ni), 0,
            "recursor major premise: a parameter argument mentions an index");
          (&(Lists::Node::Cons(KernelSubst::expr_lower(p, ni, 0), lower_pins(rest, ni)))) } ,
      }
    }
⟧

  -- ## Checked inductive route: block safety, roles, and G2 uniformity

def muts_all_safe := aiur_fn⟦
  fn muts_all_safe(members: Lists::List<Ixon::MutConst>) -> Field {
      match (*(members)) {
        Lists::Node::Nil => {  1 } ,
        Lists::Node::Cons(m, rest) => {
          match m {
            Ixon::MutConst::Indc(ind) => {
              match ind {
                Ixon::Inductive::Mk(is_unsafe, _, _, _, _, _) => {
                  match is_unsafe {
                    0 => {  muts_all_safe(rest) } ,
                    _ => {  0 } ,
                  } } ,
              } } ,
            _ => {  0 } ,
          } } ,
      }
    }
⟧

  -- No address of the recursor family record is bound to a role: an honest table binds no role at
  -- a mutual or nested family's recursor (the condition the modeled type and constructor assert).

def assert_no_role := aiur_fn⟦
  fn assert_no_role(rc: KernelRoles::RoleCtx, xs: Lists::List<Bytes::AddressRef>) -> () {
      match (*(xs)) {
        Lists::Node::Nil => {  () } ,
        Lists::Node::Cons(x, rest) => {
          assert_eq!(KernelRoles::role_index_of(rc, x), 0,
            "a modeled recursor is bound to a role");
          assert_no_role(rc, rest) } ,
      }
    }
⟧

  -- No type address of the modeled block is bound to a role.

def assert_no_type_role := aiur_fn⟦
  fn assert_no_type_role(rc: KernelRoles::RoleCtx, xs: Lists::List<Bytes::AddressRef>) -> () {
      match (*(xs)) {
        Lists::Node::Nil => {  () } ,
        Lists::Node::Cons(x, rest) => {
          assert_eq!(KernelRoles::role_index_of(rc, x), 0,
            "a modeled inductive is bound to a role");
          assert_no_type_role(rc, rest) } ,
      }
    }
⟧

  -- Gate G2: Lean's syntactic uniform-occurrence check on raw stored constructor types
  -- BEFORE any whnf or ζ-expansion of `let` bindings. Every occurrence of any peer of
  -- `block_addrs` must be `T.{0..n_lvls-1} p_0 .. p_{n_params-1}` (over-application
  -- allowed; any remaining arguments are checked recursively).

def check_uniform_ind_occs := aiur_fn⟦
  fn check_uniform_ind_occs(e: KernelTypes::KExpr, block_addrs: Lists::List<Bytes::AddressRef>,
                            n_lvls: Field, n_params: Field, depth: Field) -> () {
      match KernelCheck::expr_mentions_block(e, block_addrs) {
        0 => {  () } ,
        _ => {
          match (*(e)) {
            KernelTypes::KExprNode::Const(caddr, us) => {
              match KernelCheck::caddr_is_peer(caddr, block_addrs) {
                1 => {
                  KernelCheck::assert_lvls_are_params(us, n_lvls, 0);
                  assert_eq!(n_params, 0,
                    "non-uniform inductive occurrence: under-applied");
                  () } ,
                _ => {  () } ,
              } } ,
            KernelTypes::KExprNode::App(_, _) => {
              let (head, args) = KernelTypes::collect_spine(e);
              match (*(head)) {
                KernelTypes::KExprNode::Const(caddr, us) => {
                  match KernelCheck::caddr_is_peer(caddr, block_addrs) {
                    1 => {
                      KernelCheck::assert_lvls_are_params(us, n_lvls, 0);
                      assert_eq!(UInt32::less_than_fields(Lists::length(args), n_params), 0,
                        "non-uniform inductive occurrence: under-applied");
                      assert_uniform_params(args, n_params, depth, 0);
                      check_uniform_ind_occs_list(Lists::drop(args, n_params),
                        block_addrs, n_lvls, n_params, depth) } ,
                    _ => {
                      check_uniform_ind_occs_list(args, block_addrs, n_lvls, n_params, depth) } ,
                  } } ,
                _ => {
                  check_uniform_ind_occs(head, block_addrs, n_lvls, n_params, depth);
                  check_uniform_ind_occs_list(args, block_addrs, n_lvls, n_params, depth) } ,
              } } ,
            KernelTypes::KExprNode::Lam(t, b, _) => {
              check_uniform_ind_occs(t, block_addrs, n_lvls, n_params, depth);
              check_uniform_ind_occs(b, block_addrs, n_lvls, n_params, depth + 1) } ,
            KernelTypes::KExprNode::Forall(t, b, _) => {
              check_uniform_ind_occs(t, block_addrs, n_lvls, n_params, depth);
              check_uniform_ind_occs(b, block_addrs, n_lvls, n_params, depth + 1) } ,
            KernelTypes::KExprNode::Let(t, v, b) => {
              check_uniform_ind_occs(t, block_addrs, n_lvls, n_params, depth);
              check_uniform_ind_occs(v, block_addrs, n_lvls, n_params, depth);
              check_uniform_ind_occs(b, block_addrs, n_lvls, n_params, depth + 1) } ,
            KernelTypes::KExprNode::Proj(_, _, e1) => {
              check_uniform_ind_occs(e1, block_addrs, n_lvls, n_params, depth) } ,
            _ => {  () } ,
          } } ,
      }
    }
⟧

def check_uniform_ind_occs_list := aiur_fn⟦
  fn check_uniform_ind_occs_list(es: Lists::List<KernelTypes::KExpr>,
                                 block_addrs: Lists::List<Bytes::AddressRef>,
                                 n_lvls: Field, n_params: Field, depth: Field) -> () {
      match (*(es)) {
        Lists::Node::Nil => {  () } ,
        Lists::Node::Cons(x, rest) => {
          check_uniform_ind_occs(x, block_addrs, n_lvls, n_params, depth);
          check_uniform_ind_occs_list(rest, block_addrs, n_lvls, n_params, depth) } ,
      }
    }
⟧

  -- The first `n_params` arguments of an occurrence under `depth` binders are the block's
  -- parameters, `BVar(depth - 1 - i)`, syntactically (Lean's `check_uniform_ind_occs`).

def assert_uniform_params := aiur_fn⟦
  fn assert_uniform_params(args: Lists::List<KernelTypes::KExpr>, n_params: Field, depth: Field,
                           i: Field) -> () {
      match n_params - i {
        0 => {  () } ,
        _ => {
          match (*(args)) {
            Lists::Node::Cons(arg, rest) => {
              let ok = match (*(arg)) {
                KernelTypes::KExprNode::BVar(j) => {  Fields::is_zero(j - ((depth - 1) - i)) } ,
                _ => {  0 } ,
              };
              assert_eq!(ok, 1,
                "non-uniform inductive occurrence: a parameter argument is not the block's parameter");
              assert_uniform_params(rest, n_params, depth, i + 1) } ,
          } } ,
      }
    }
⟧

def check_ctor_uniform_occs := aiur_fn⟦
  fn check_ctor_uniform_occs(ctor_ty: KernelTypes::KExpr, n_lvls: Field, n_params: Field,
                             block_addr: Bytes::AddressRef) -> () {
      let block_addrs = (&(Lists::Node::Cons(block_addr, (&(Lists::Node::Nil)))));
      -- parameter domains are checked definitionally equal to the block's
      -- (`check_param_agreement`), which cannot mention the block
      let body = KernelCheck::peel_n_foralls(ctor_ty, n_params);
      check_uniform_ind_occs(body, block_addrs, n_lvls, n_params, n_params)
    }
⟧

  -- ## Standalone checked block validation & recursor family check

  -- Validate a mutual or nested inductive block standalone (no recursor family or channel 7
  -- needed): returns `(type_addrs, np, bnl, univ_offset)`.

def check_modeled_block_info := aiur_fn⟦
  fn check_modeled_block_info(rc: KernelRoles::RoleCtx, block: Bytes::AddressRef)
        -> (Lists::List<Bytes::AddressRef>, Field, Field, Field) {
      let adv_rc = KernelRoles::role_ctx_without_axioms(rc);
      let bc = Ingress::load_verified_constant(block);
      match bc {
        Ixon::Constant::Mk(binfo, _, _, _, _) => {
          match binfo {
            Ixon::ConstantInfo::Muts(members) => {
              let n_types = Lists::length(members);
              assert_eq!(muts_indc_count(members), n_types,
                "modeled block: a member that is not an inductive");
              assert_eq!(muts_all_safe(members), 1,
                "modeled block: an unsafe inductive");
              let np = block_nparams(members);
              let type_addrs = Ingress::build_recur_addrs(members, block);
              assert_no_type_role(rc, type_addrs);
              let Lists::Node::Cons(t0, _) = (*(type_addrs));
              match (*(Ingress::get_ci(t0))) {
                KernelTypes::KConstantInfo::Induct(nl0, ty0, np0, ni0, _, _, _, _) => {
                  assert_eq!(np0, np, "modeled block: types disagree on the parameter count");
                  let lvl0 = KernelCheck::get_result_sort_level(adv_rc, ty0, np0 + ni0,
                    (&(Lists::Node::Nil)));
                  let univ_offset = KernelLevels::level_is_not_zero(lvl0);
                  let (_, ptypes) = KernelCheck::peel_n_foralls_with_types(ty0, np,
                    (&(Lists::Node::Nil)));
                  -- Pass 1: peer & constructor shapes, G1 pins, param agreement, G2, universes
                  peers_agree_shapes(rc, adv_rc, block, type_addrs, nl0, lvl0, ty0, np);
                  -- Pass 2: derive Lean's ordered auxiliary list (G3) at level offset 0
                  let derived = nested_walk(block, KernelCheck::build_flat_originals(block, 0), 0);
                  -- Pass 3: hole-abstracted strict positivity + U4 + recursive container-group check
                  let param_lvls = KernelCheck::build_param_lvls_range(0, nl0, 0);
                  let (types_root, root_ars, root_vals) =
                    build_root_holes(type_addrs, np, param_lvls, 0, ptypes,
                      (&(Lists::Node::Nil)), (&(Lists::Node::Nil)));
                  let n_types_f = Lists::length(type_addrs);
                  peers_check_pos(adv_rc, block, type_addrs, np, n_types_f, param_lvls,
                    derived, lvl0, types_root, root_ars, root_vals);
                  -- Pass 4: auxiliary member checks (safety, hole-abstracted `pArgs_seed` +
                  -- full container-group `check_cont_group` discharging `aux_seeds` in `env₀`)
                  check_aux_members(adv_rc, block, derived, np, n_types_f, param_lvls,
                    derived, lvl0, types_root, root_ars, root_vals);
                  (type_addrs, np, nl0, univ_offset) } ,
              } } ,
          } } ,
      }
    }
⟧

def check_modeled_block := aiur_fn⟦
  fn check_modeled_block(rc: KernelRoles::RoleCtx, block: Bytes::AddressRef) -> () {
      let (_, _, _, _) = check_modeled_block_info(rc, block);
      ()
    }
⟧

  -- Validate a mutual or nested block together with its recursor family record `rec_block`:
  -- runs `check_modeled_block_info`, checks ordered auxiliary correspondence (G3), one
  -- recursor per class in motive order (G7), and syntactic type + rule correspondence (G5 + G6).

def check_family := aiur_fn⟦
  fn check_family(rc: KernelRoles::RoleCtx, block: Bytes::AddressRef, rec_block: Bytes::AddressRef) -> () {
      let adv_rc = KernelRoles::role_ctx_without_axioms(rc);
      KernelRoles::assert_in_order(rc, rec_block);
      let (type_addrs, np, bnl, univ_offset) = check_modeled_block_info(rc, block);
      let rec_addrs = family_recs(rec_block);
      assert_no_role(rc, rec_addrs);
      let n_recs = Lists::length(rec_addrs);
      let flat = KernelCheck::build_flat_block(rec_block, block, univ_offset);
      check_nested_aux(block, flat);
      assert_eq!(n_recs, Lists::length(flat),
        "modeled recursor family record does not have one recursor per member of the flattened block");
      check_recs(adv_rc, type_addrs, block, rec_addrs, n_recs, 0, np, univ_offset, bnl, rec_addrs, 0)
    }
⟧

  -- Pass 1: every peer of the block shares level count, parameter count, parameter domains,
  -- result universe, former telescope shape, and valid constructors (G1 + G2 + universes).

def check_modeled_ctor_shapes := aiur_fn⟦
  fn check_modeled_ctor_shapes(rc: KernelRoles::RoleCtx, adv_rc: KernelRoles::RoleCtx,
                               block_addr: Bytes::AddressRef, ind_idx: Field,
                               nctors: Field, cidx: Field,
                               nl0: Field, np: Field, ni: Field,
                               ind_ty: KernelTypes::KExpr, lvl0: KernelTypes::KLevel) -> () {
      match nctors - cidx {
        0 => {  () } ,
        _ => {
          match (*(Ingress::get_ci_cprj(block_addr, ind_idx, cidx))) {
            KernelTypes::KConstantInfo::Ctor(c_nlvls, cty, c_block, c_ind_idx, c_cidx,
                                c_np, c_nf, c_unsafe) => {
              assert_eq!(Bytes::address_eq(c_block, block_addr), 1,
                "ctor belongs to a different block than its inductive");
              assert_eq!(c_ind_idx, ind_idx,
                "ctor points at a different member of the block");
              assert_eq!(c_cidx, cidx,
                "ctor's stored index differs from its position");
              assert_eq!(c_nlvls, nl0,
                "ctor universe count differs from the inductive's");
              assert_eq!(c_np, np,
                "ctor parameter count differs from the inductive's");
              assert_eq!(c_unsafe, 0,
                "ctor safety differs from the inductive's");
              KernelCheck::validate_expr_well_scoped(cty, 0, nl0);
              KernelInfer::k_ensure_sort(adv_rc, cty, (&(Lists::Node::Nil)));
              KernelCheck::assert_safety(0, cty);
              let ctor_addr = KernelCheck::projection_addr_ctor(ind_idx, cidx, block_addr);
              assert_eq!(KernelRoles::role_index_of(rc, ctor_addr), 0,
                "a modeled constructor is bound to a role");
              KernelCheck::check_param_agreement(adv_rc, ind_ty, cty, np);
              KernelCheck::check_ctor_return_type(cty, np, ni, c_nf, nl0, block_addr, ind_idx);
              check_ctor_uniform_occs(cty, nl0, np, block_addr);
              KernelCheck::check_field_universes(adv_rc, cty, np, lvl0);
              check_modeled_ctor_shapes(rc, adv_rc, block_addr, ind_idx, nctors, cidx + 1,
                nl0, np, ni, ind_ty, lvl0) } ,
          } } ,
      }
    }
⟧

def peers_agree_shapes := aiur_fn⟦
  fn peers_agree_shapes(rc: KernelRoles::RoleCtx, adv_rc: KernelRoles::RoleCtx,
                        block: Bytes::AddressRef, type_addrs: Lists::List<Bytes::AddressRef>,
                        nl0: Field, lvl0: KernelTypes::KLevel,
                        ty0: KernelTypes::KExpr, np0: Field) -> () {
      match (*(type_addrs)) {
        Lists::Node::Nil => {  () } ,
        Lists::Node::Cons(t, rest) => {
          match (*(Ingress::get_ci(t))) {
            KernelTypes::KConstantInfo::Induct(nl, ty, np, ni, nctors, is_unsafe, mblk, iidx) => {
              assert_eq!(is_unsafe, 0, "modeled block: an unsafe inductive");
              assert_eq!(Bytes::address_eq(mblk, block), 1,
                "modeled block: member belongs to another block");
              assert_eq!(nl, nl0, "modeled block: types disagree on the universe-parameter count");
              assert_eq!(np, np0, "modeled block: types disagree on the parameter count");
              KernelCheck::validate_expr_well_scoped(ty, 0, nl);
              assert_eq!(KernelCheck::expr_mentions_block(ty,
                (&(Lists::Node::Cons(block, (&(Lists::Node::Nil)))))), 0,
                "an inductive's type mentions a type of its own block");
              KernelInfer::k_ensure_sort(adv_rc, ty, (&(Lists::Node::Nil)));
              KernelCheck::assert_safety(0, ty);
              assert_eq!(KernelCheck::has_n_leading_foralls(ty, np), 1,
                "a modeled inductive's parameters are not syntactic binders");
              assert_eq!(KernelCheck::former_is_tele(ty, np + ni), 1,
                "a mutual or nested inductive's type is not a telescope of binders into a sort");
              KernelCheck::check_param_agreement(adv_rc, ty0, ty, np);
              let lvl = KernelCheck::get_result_sort_level(adv_rc, ty, np + ni,
                (&(Lists::Node::Nil)));
              assert_eq!(KernelLevels::level_equal(lvl, lvl0), 1,
                "modeled block: types land in different universes");
              check_modeled_ctor_shapes(rc, adv_rc, mblk, iidx, nctors, 0, nl0, np, ni, ty, lvl0);
              peers_agree_shapes(rc, adv_rc, block, rest, nl0, lvl0, ty0, np0) } ,
          } } ,
      }
    }
⟧

  -- Pass 3 & Pass 4 positivity: hole-abstracted strict positivity (`PosFieldD`/`PosTeleD`)
  -- with U4 tracked directly on forbidden recursive field binders, container safety/N2/N3/
  -- full-application/derived-aux containment, and `k_ensure_sort` + field universes on
  -- abstracted constructor types.

def aux_entry_in_lvl_eq := aiur_fn⟦
  fn aux_entry_in_lvl_eq(flat: Lists::List<(Bytes::AddressRef, Field, Lists::List<KernelTypes::KExpr>, Lists::List<KernelTypes::KLevel>)>,
                         addr: Bytes::AddressRef, sp: Lists::List<KernelTypes::KExpr>,
                         us: Lists::List<KernelTypes::KLevel>) -> Field {
      match (*(flat)) {
        Lists::Node::Nil => {  0 } ,
        Lists::Node::Cons(m, rest) => {
          match m {
            (a, is_aux, s, u) => {
              match is_aux * Bytes::address_eq(a, addr) {
                1 => {
                  match KernelCheck::spec_params_zeta_eq(s, sp) * level_list_equal(u, us) {
                    1 => {  1 } ,
                    _ => {  aux_entry_in_lvl_eq(rest, addr, sp, us) } ,
                  } } ,
                _ => {  aux_entry_in_lvl_eq(rest, addr, sp, us) } ,
              } } ,
          } } ,
      }
    }
⟧

def inst_former_params := aiur_fn⟦
  fn inst_former_params(t: KernelTypes::KExpr, sp: Lists::List<KernelTypes::KExpr>) -> KernelTypes::KExpr {
      match (*(sp)) {
        Lists::Node::Nil => {  t } ,
        Lists::Node::Cons(v, rest) => {
          match (*(t)) {
            KernelTypes::KExprNode::Forall(_, body, _) => {
              inst_former_params(KernelSubst::expr_inst1(body, v, 0), rest) } ,
          } } ,
      }
    }
⟧

def check_index_doms_no_holes := aiur_fn⟦
  fn check_index_doms_no_holes(e: KernelTypes::KExpr, ni: Field,
                               blocks: Lists::List<Bytes::AddressRef>,
                               np: Field, base_hi: Field, loc: Field) -> KernelTypes::KLevel {
      match ni {
        0 => {
          match (*(e)) {
            KernelTypes::KExprNode::Srt(s) => {  s } ,
          } } ,
        _ => {
          match (*(e)) {
            KernelTypes::KExprNode::Forall(dom, body, _) => {
              assert_eq!(KernelCheck::expr_mentions_block(dom, blocks), 0,
                "nested auxiliary member: index type mentions the block");
              assert_eq!(KernelSubst::has_bvar_in_range(dom, loc, loc + (base_hi - np)), 0,
                "nested auxiliary member: index type mentions the block");
              check_index_doms_no_holes(body, ni - 1, blocks, np, base_hi, loc + 1) } ,
          } } ,
      }
    }
⟧

def match_ph_app := aiur_fn⟦
  fn match_ph_app(e: KernelTypes::KExpr, blk: Bytes::AddressRef,
                  us: Lists::List<KernelTypes::KLevel>,
                  n_params: Field, loc: Field, rem: Field) -> (Field, Field) {
      match rem {
        0 => {
          match (*(e)) {
            KernelTypes::KExprNode::Const(caddr, lvls) => {
              match (*(Ingress::get_ci(caddr))) {
                KernelTypes::KConstantInfo::Induct(_, _, _, _, _, _, mblk, iidx) => {
                  match Bytes::address_eq(mblk, blk) * KernelCheck::level_list_struct_eq(lvls, us) {
                    1 => {  (1, iidx) } ,
                    _ => {  (0, 0) } ,
                  } } ,
                _ => {  (0, 0) } ,
              } } ,
            _ => {  (0, 0) } ,
          } } ,
        _ => {
          match (*(e)) {
            KernelTypes::KExprNode::App(f, a) => {
              match (*(a)) {
                KernelTypes::KExprNode::BVar(j) => {
                  match Fields::is_zero(j - (loc + (n_params - rem))) {
                    1 => {  match_ph_app(f, blk, us, n_params, loc, rem - 1) } ,
                    _ => {  (0, 0) } ,
                  } } ,
                _ => {  (0, 0) } ,
              } } ,
            _ => {  (0, 0) } ,
          } } ,
      }
    }
⟧

def abstract_ctor_holes := aiur_fn⟦
  fn abstract_ctor_holes(e: KernelTypes::KExpr, blk: Bytes::AddressRef,
                         us: Lists::List<KernelTypes::KLevel>,
                         n_params: Field, n_holes: Field,
                         pArgs: Lists::List<KernelTypes::KExpr>,
                         is_root: Field, loc: Field) -> KernelTypes::KExpr {
      match (*(e)) {
        KernelTypes::KExprNode::BVar(j) => {
          match UInt32::less_than_fields(j, loc) {
            1 => {  e } ,
            _ => {
              match is_root {
                1 => {  (&(KernelTypes::KExprNode::BVar(j + n_holes))) } ,
                _ => {
                  let p = (n_params - 1) - (j - loc);
                  KernelSubst::expr_lift(Lists::lookup(pArgs, p), loc + n_holes, 0) } ,
              } } ,
          } } ,
        KernelTypes::KExprNode::Srt(_) => {  e } ,
        KernelTypes::KExprNode::Lit(_) => {  e } ,
        KernelTypes::KExprNode::Const(_, _) => {
          let (matched, iidx) = match_ph_app(e, blk, us, n_params, loc, n_params);
          match matched {
            1 => {  (&(KernelTypes::KExprNode::BVar(loc + ((n_holes - 1) - iidx)))) } ,
            _ => {  e } ,
          } } ,
        KernelTypes::KExprNode::App(f, a) => {
          let (matched, iidx) = match_ph_app(e, blk, us, n_params, loc, n_params);
          match matched {
            1 => {  (&(KernelTypes::KExprNode::BVar(loc + ((n_holes - 1) - iidx)))) } ,
            _ => {
              (&(KernelTypes::KExprNode::App(
                abstract_ctor_holes(f, blk, us, n_params, n_holes, pArgs, is_root, loc),
                abstract_ctor_holes(a, blk, us, n_params, n_holes, pArgs, is_root, loc)))) } ,
          } } ,
        KernelTypes::KExprNode::Lam(t, b, bl) => {
          (&(KernelTypes::KExprNode::Lam(
            abstract_ctor_holes(t, blk, us, n_params, n_holes, pArgs, is_root, loc),
            abstract_ctor_holes(b, blk, us, n_params, n_holes, pArgs, is_root, loc + 1), bl))) } ,
        KernelTypes::KExprNode::Forall(t, b, bl) => {
          (&(KernelTypes::KExprNode::Forall(
            abstract_ctor_holes(t, blk, us, n_params, n_holes, pArgs, is_root, loc),
            abstract_ctor_holes(b, blk, us, n_params, n_holes, pArgs, is_root, loc + 1), bl))) } ,
        KernelTypes::KExprNode::Let(t, v, b) => {
          (&(KernelTypes::KExprNode::Let(
            abstract_ctor_holes(t, blk, us, n_params, n_holes, pArgs, is_root, loc),
            abstract_ctor_holes(v, blk, us, n_params, n_holes, pArgs, is_root, loc),
            abstract_ctor_holes(b, blk, us, n_params, n_holes, pArgs, is_root, loc + 1)))) } ,
        KernelTypes::KExprNode::Proj(s, i, e1) => {
          (&(KernelTypes::KExprNode::Proj(s, i,
            abstract_ctor_holes(e1, blk, us, n_params, n_holes, pArgs, is_root, loc)))) } ,
      }
    }
⟧

def abstract_sp_list := aiur_fn⟦
  fn abstract_sp_list(sp: Lists::List<KernelTypes::KExpr>,
                      block: Bytes::AddressRef, blocks: Lists::List<Bytes::AddressRef>,
                      param_lvls: Lists::List<KernelTypes::KLevel>,
                      np: Field, n_types: Field) -> Lists::List<KernelTypes::KExpr> {
      match (*(sp)) {
        Lists::Node::Nil => {  (&(Lists::Node::Nil)) } ,
        Lists::Node::Cons(s, rest) => {
          let a = abstract_ctor_holes(s, block, param_lvls, np, n_types,
            (&(Lists::Node::Nil)), 1, 0);
          assert_eq!(KernelCheck::expr_mentions_block(a, blocks), 0,
            "nested auxiliary member: non-uniform occurrence in container parameter");
          (&(Lists::Node::Cons(a,
            abstract_sp_list(rest, block, blocks, param_lvls, np, n_types)))) } ,
      }
    }
⟧

def has_any_bvar := aiur_fn⟦
  fn has_any_bvar(e: KernelTypes::KExpr, depth: Field, forb: Lists::List<Field>) -> Field {
      match (*(forb)) {
        Lists::Node::Nil => {  0 } ,
        Lists::Node::Cons(f, rest) => {
          match KernelSubst::expr_has_bvar_at(e, (depth - 1) - f) {
            1 => {  1 } ,
            _ => {  has_any_bvar(e, depth, rest) } ,
          } } ,
      }
    }
⟧

def expr_clean_for_pos := aiur_fn⟦
  fn expr_clean_for_pos(e: KernelTypes::KExpr, blocks: Lists::List<Bytes::AddressRef>,
                        depth: Field, np: Field, hi: Field, forb: Lists::List<Field>) -> Field {
      match KernelCheck::expr_mentions_block(e, blocks) {
        0 => {
          match KernelSubst::has_bvar_in_range(e, depth - hi, depth - np) {
            0 => {  1 - has_any_bvar(e, depth, forb) } ,
            _ => {  0 } ,
          } } ,
        _ => {  0 } ,
      }
    }
⟧

def args_all_clean := aiur_fn⟦
  fn args_all_clean(args: Lists::List<KernelTypes::KExpr>, blocks: Lists::List<Bytes::AddressRef>,
                    depth: Field, np: Field, hi: Field, forb: Lists::List<Field>) -> Field {
      match (*(args)) {
        Lists::Node::Nil => {  1 } ,
        Lists::Node::Cons(a, rest) => {
          match expr_clean_for_pos(a, blocks, depth, np, hi, forb) {
            1 => {  args_all_clean(rest, blocks, depth, np, hi, forb) } ,
            _ => {  0 } ,
          } } ,
      }
    }
⟧

def args_pargs_ok := aiur_fn⟦
  fn args_pargs_ok(args: Lists::List<KernelTypes::KExpr>, blocks: Lists::List<Bytes::AddressRef>,
                   depth: Field, hi: Field) -> Field {
      match (*(args)) {
        Lists::Node::Nil => {  1 } ,
        Lists::Node::Cons(d, rest) => {
          match KernelCheck::expr_mentions_block(d, blocks) {
            0 => {
              match KernelSubst::has_bvar_in_range(d, 0, depth - hi) {
                0 => {  args_pargs_ok(rest, blocks, depth, hi) } ,
                _ => {  0 } ,
              } } ,
            _ => {  0 } ,
          } } ,
      }
    }
⟧

def args_has_bvar_in_range := aiur_fn⟦
  fn args_has_bvar_in_range(args: Lists::List<KernelTypes::KExpr>, lo: Field, hi: Field) -> Field {
      match (*(args)) {
        Lists::Node::Nil => {  0 } ,
        Lists::Node::Cons(d, rest) => {
          match KernelSubst::has_bvar_in_range(d, lo, hi) {
            1 => {  1 } ,
            _ => {  args_has_bvar_in_range(rest, lo, hi) } ,
          } } ,
      }
    }
⟧

def subst_holes_concrete := aiur_fn⟦
  fn subst_holes_concrete(e: KernelTypes::KExpr, n_holes: Field,
                          hole_vals: Lists::List<KernelTypes::KExpr>,
                          loc: Field) -> KernelTypes::KExpr {
      match (*(e)) {
        KernelTypes::KExprNode::BVar(j) => {
          match UInt32::less_than_fields(j, loc) {
            1 => {  e } ,
            _ => {
              match UInt32::less_than_fields(j, loc + n_holes) {
                1 => {  KernelSubst::expr_lift(Lists::lookup(hole_vals, j - loc), loc, 0) } ,
                _ => {  (&(KernelTypes::KExprNode::BVar(j - n_holes))) } ,
              } } ,
          } } ,
        KernelTypes::KExprNode::Srt(_) => {  e } ,
        KernelTypes::KExprNode::Lit(_) => {  e } ,
        KernelTypes::KExprNode::Const(_, _) => {  e } ,
        KernelTypes::KExprNode::App(f, a) => {
          (&(KernelTypes::KExprNode::App(
            subst_holes_concrete(f, n_holes, hole_vals, loc),
            subst_holes_concrete(a, n_holes, hole_vals, loc)))) } ,
        KernelTypes::KExprNode::Lam(t, b, bl) => {
          (&(KernelTypes::KExprNode::Lam(
            subst_holes_concrete(t, n_holes, hole_vals, loc),
            subst_holes_concrete(b, n_holes, hole_vals, loc + 1), bl))) } ,
        KernelTypes::KExprNode::Forall(t, b, bl) => {
          (&(KernelTypes::KExprNode::Forall(
            subst_holes_concrete(t, n_holes, hole_vals, loc),
            subst_holes_concrete(b, n_holes, hole_vals, loc + 1), bl))) } ,
        KernelTypes::KExprNode::Let(t, v, b) => {
          (&(KernelTypes::KExprNode::Let(
            subst_holes_concrete(t, n_holes, hole_vals, loc),
            subst_holes_concrete(v, n_holes, hole_vals, loc),
            subst_holes_concrete(b, n_holes, hole_vals, loc + 1)))) } ,
        KernelTypes::KExprNode::Proj(s, i, e1) => {
          (&(KernelTypes::KExprNode::Proj(s, i,
            subst_holes_concrete(e1, n_holes, hole_vals, loc)))) } ,
      }
    }
⟧

def subst_holes_list := aiur_fn⟦
  fn subst_holes_list(es: Lists::List<KernelTypes::KExpr>, n_holes: Field,
                      hole_vals: Lists::List<KernelTypes::KExpr>) -> Lists::List<KernelTypes::KExpr> {
      match (*(es)) {
        Lists::Node::Nil => {  (&(Lists::Node::Nil)) } ,
        Lists::Node::Cons(e, rest) => {
          (&(Lists::Node::Cons(subst_holes_concrete(e, n_holes, hole_vals, 0),
                               subst_holes_list(rest, n_holes, hole_vals)))) } ,
      }
    }
⟧

def build_root_holes := aiur_fn⟦
  fn build_root_holes(type_addrs: Lists::List<Bytes::AddressRef>, np: Field,
                      param_lvls: Lists::List<KernelTypes::KLevel>, pos: Field,
                      acc_types: Lists::List<KernelTypes::KExpr>,
                      acc_ars: Lists::List<Field>,
                      acc_vals: Lists::List<KernelTypes::KExpr>)
        -> (Lists::List<KernelTypes::KExpr>, Lists::List<Field>, Lists::List<KernelTypes::KExpr>) {
      match (*(type_addrs)) {
        Lists::Node::Nil => {  (acc_types, acc_ars, acc_vals) } ,
        Lists::Node::Cons(t, rest) => {
          match (*(Ingress::get_ci(t))) {
            KernelTypes::KConstantInfo::Induct(_, ty, _, ni, _, _, _, _) => {
              let inst = KernelCheck::peel_n_foralls(ty, np);
              let inst_lifted = KernelSubst::expr_lift(inst, pos, 0);
              let val = KernelWhnf::apply_spine(
                (&(KernelTypes::KExprNode::Const(t, param_lvls))),
                bvars_desc(np, np));
              build_root_holes(rest, np, param_lvls, pos + 1,
                (&(Lists::Node::Cons(inst_lifted, acc_types))),
                (&(Lists::Node::Cons(ni, acc_ars))),
                (&(Lists::Node::Cons(val, acc_vals)))) } ,
          } } ,
      }
    }
⟧

def expr_has_hole_or_block := aiur_fn⟦
  fn expr_has_hole_or_block(e: KernelTypes::KExpr, blocks: Lists::List<Bytes::AddressRef>,
                            depth: Field, np: Field, hi: Field) -> Field {
      match KernelCheck::expr_mentions_block(e, blocks) {
        1 => {  1 } ,
        _ => {  KernelSubst::has_bvar_in_range(e, depth - hi, depth - np) } ,
      }
    }
⟧

def check_modeled_pos_aug := aiur_fn⟦
  fn check_modeled_pos_aug(rc: KernelRoles::RoleCtx, dom: KernelTypes::KExpr,
                           ws: KernelTypes::KExpr,
                           block: Bytes::AddressRef, blocks: Lists::List<Bytes::AddressRef>,
                           derived: Lists::List<(Bytes::AddressRef, Field, Lists::List<KernelTypes::KExpr>, Lists::List<KernelTypes::KLevel>)>,
                           np: Field, root_hi: Field, hi: Field,
                           holes_ar: Lists::List<Field>,
                           depth: Field, types: Lists::List<KernelTypes::KExpr>,
                           forb: Lists::List<Field>,
                           lvl0: KernelTypes::KLevel,
                           types_base: Lists::List<KernelTypes::KExpr>,
                           types_root: Lists::List<KernelTypes::KExpr>,
                           root_ars: Lists::List<Field>,
                           hole_vals: Lists::List<KernelTypes::KExpr>,
                           root_vals: Lists::List<KernelTypes::KExpr>) -> Field {
      match expr_has_hole_or_block(dom, blocks, depth, np, hi) {
        0 => {
          assert_eq!(has_any_bvar(dom, depth, forb), 0,
            "a later field or the constructor's result mentions a recursive field");
          assert_eq!(KernelCheck::kexpr_struct_eq(
            subst_holes_concrete(dom, hi - np, hole_vals, depth - hi), ws), 1,
            "modeled strict positivity: field normal form disagrees with recursor normalization");
          0 } ,
        _ => {
          let w = KernelWhnf::whnf(rc, dom, types);
          match expr_has_hole_or_block(w, blocks, depth, np, hi) {
            0 => {
              assert_eq!(has_any_bvar(w, depth, forb), 0,
                "a later field or the constructor's result mentions a recursive field");
              assert_eq!(KernelCheck::kexpr_struct_eq(
                subst_holes_concrete(w, hi - np, hole_vals, depth - hi), ws), 1,
                "modeled strict positivity: field normal form disagrees with recursor normalization");
              0 } ,
            _ => {
              match (*(w)) {
                KernelTypes::KExprNode::Forall(idom, ibody, w_bl) => {
                  assert_eq!(expr_clean_for_pos(idom, blocks, depth, np, hi, forb), 1,
                    "modeled strict positivity: block occurs left of an arrow");
                  match (*(ws)) {
                    KernelTypes::KExprNode::Forall(ws_dom, ws_body, ws_bl) => {
                      assert_eq!(KernelLevels::pw_eq(w_bl, ws_bl), 1,
                        "modeled strict positivity: field telescope binder disagrees with recursor normalization");
                      assert_eq!(KernelCheck::kexpr_struct_eq(
                        subst_holes_concrete(idom, hi - np, hole_vals, depth - hi), ws_dom), 1,
                        "modeled strict positivity: field telescope domain disagrees with recursor normalization");
                      check_modeled_pos_aug(rc, ibody, ws_body, block, blocks, derived, np, root_hi, hi,
                        holes_ar, depth + 1, (&(Lists::Node::Cons(idom, types))), forb,
                        lvl0, types_base, types_root, root_ars, hole_vals, root_vals) } ,
                  } } ,
                _ => {
                  assert_eq!(KernelCheck::kexpr_struct_eq(
                    subst_holes_concrete(w, hi - np, hole_vals, depth - hi), ws), 1,
                    "modeled strict positivity: field leaf disagrees with recursor normalization");
                  match KernelTypes::collect_spine(w) {
                    (head, args) => {
                      match (*(head)) {
                        KernelTypes::KExprNode::BVar(idx) => {
                          assert_eq!(UInt32::less_than_fields(idx, depth - hi), 0,
                            "modeled strict positivity: non-inductive head applied to block");
                          assert_eq!(UInt32::less_than_fields(idx, depth - np), 1,
                            "modeled strict positivity: non-inductive head applied to block");
                          let expected_ni = Lists::lookup(holes_ar, idx - (depth - hi));
                          assert_eq!(Lists::length(args), expected_ni,
                            "modeled strict positivity: inductive occurrence arity mismatch");
                          assert_eq!(args_all_clean(args, blocks, depth, np, hi, forb), 1,
                            "modeled strict positivity: block occurs in index argument");
                          1 } ,
                        KernelTypes::KExprNode::Const(caddr, us) => {
                          match (*(Ingress::get_ci(caddr))) {
                            KernelTypes::KConstantInfo::Induct(cnl, _, cnp, cni, _, c_uns, cblk, _) => {
                              assert_eq!(Bytes::address_eq(cblk, block), 0,
                                "modeled strict positivity: unabstracted block occurrence");
                              assert_eq!(c_uns, 0,
                                "modeled strict positivity: nested container is unsafe");
                              assert_eq!(Lists::length(us), cnl,
                                "modeled strict positivity: nested container level arity mismatch");
                              assert_eq!(Lists::length(args), cnp + cni,
                                "modeled strict positivity: nested container is not fully applied");
                              let pArgs_raw = Lists::take(args, cnp);
                              let iArgs = Lists::drop(args, cnp);
                              assert_eq!(args_all_clean(iArgs, blocks, depth, np, hi, forb), 1,
                                "modeled strict positivity: block occurs in nested container index");
                              assert_eq!(args_pargs_ok(pArgs_raw, blocks, depth, hi), 1,
                                "modeled strict positivity: nested container parameter uses local binder");
                              match args_has_bvar_in_range(pArgs_raw, depth - hi, depth - root_hi) {
                                0 => {
                                  let pArgs = occ_params_lower(pArgs_raw, depth - root_hi);
                                  let c_sp = subst_holes_list(pArgs, root_hi - np, root_vals);
                                  assert_eq!(aux_entry_in_lvl_eq(derived, caddr, c_sp, us), 1,
                                    "modeled strict positivity: nested container is not in derived auxiliaries");
                                  check_cont_group(rc, block, blocks, cblk, pArgs, c_sp, us,
                                    derived, np, root_hi, root_hi, root_ars, types_root,
                                    root_vals, lvl0, types_root, root_ars, root_vals);
                                  1 } ,
                                _ => {
                                  let pArgs = occ_params_lower(pArgs_raw, depth - hi);
                                  let c_sp = subst_holes_list(pArgs, hi - np, hole_vals);
                                  assert_eq!(aux_entry_in_lvl_eq(derived, caddr, c_sp, us), 1,
                                    "modeled strict positivity: nested container is not in derived auxiliaries");
                                  check_cont_group(rc, block, blocks, cblk, pArgs, c_sp, us,
                                    derived, np, root_hi, hi, holes_ar, types_base,
                                    hole_vals, lvl0, types_root, root_ars, root_vals);
                                  1 } ,
                              } } ,
                            _ => {
                              assert_eq!(0, 1,
                                "modeled strict positivity: non-inductive head applied to block");
                              0 } ,
                          } } ,
                        _ => {
                          assert_eq!(0, 1,
                            "modeled strict positivity: non-inductive head applied to block");
                          0 } ,
                      } } ,
                  } } ,
              } } ,
          } } ,
      }
    }
⟧

def check_modeled_pos_fields := aiur_fn⟦
  fn check_modeled_pos_fields(rc: KernelRoles::RoleCtx, ty: KernelTypes::KExpr,
                              nf: Field, target_slot: Field, target_ni: Field,
                              block: Bytes::AddressRef, blocks: Lists::List<Bytes::AddressRef>,
                              derived: Lists::List<(Bytes::AddressRef, Field, Lists::List<KernelTypes::KExpr>, Lists::List<KernelTypes::KLevel>)>,
                              np: Field, root_hi: Field, hi: Field,
                              holes_ar: Lists::List<Field>,
                              depth: Field, types: Lists::List<KernelTypes::KExpr>,
                              forb: Lists::List<Field>,
                              lvl0: KernelTypes::KLevel,
                              types_base: Lists::List<KernelTypes::KExpr>,
                              types_root: Lists::List<KernelTypes::KExpr>,
                              root_ars: Lists::List<Field>,
                              hole_vals: Lists::List<KernelTypes::KExpr>,
                              root_vals: Lists::List<KernelTypes::KExpr>) -> () {
      match nf {
        0 => {
          match KernelTypes::collect_spine(ty) {
            (rhead, rargs) => {
              match (*(rhead)) {
                KernelTypes::KExprNode::BVar(idx) => {
                  assert_eq!(idx, (depth - hi) + target_slot,
                    "modeled strict positivity: constructor return head mismatch");
                  assert_eq!(Lists::length(rargs), target_ni,
                    "modeled strict positivity: constructor return index arity mismatch");
                  assert_eq!(args_all_clean(rargs, blocks, depth, np, hi, forb), 1,
                    "modeled strict positivity: block occurs in constructor return index");
                  () } ,
              } } ,
          } } ,
        _ => {
          match (*(ty)) {
            KernelTypes::KExprNode::Forall(dom, body, _) => {
              let is_rec = match expr_has_hole_or_block(dom, blocks, depth, np, hi) {
                0 => {
                  assert_eq!(has_any_bvar(dom, depth, forb), 0,
                    "a later field or the constructor's result mentions a recursive field");
                  0 } ,
                _ => {
                  let dom_conc = subst_holes_concrete(dom, hi - np, hole_vals, depth - hi);
                  let ws = KernelCheck::whnf_tele(rc, dom_conc, (&(Lists::Node::Nil)));
                  check_modeled_pos_aug(rc, dom, ws, block, blocks, derived, np, root_hi, hi,
                    holes_ar, depth, types, forb, lvl0, types_base, types_root, root_ars,
                    hole_vals, root_vals) } ,
              };
              let next_forb = match is_rec {
                0 => {  forb } ,
                _ => {
                  assert_eq!(KernelSubst::expr_has_bvar_at(body, 0), 0,
                    "a later field or the constructor's result mentions a recursive field");
                  (&(Lists::Node::Cons(depth, forb))) } ,
              };
              check_modeled_pos_fields(rc, body, nf - 1, target_slot, target_ni,
                block, blocks, derived, np, root_hi, hi, holes_ar,
                depth + 1, (&(Lists::Node::Cons(dom, types))), next_forb,
                lvl0, types_base, types_root, root_ars, hole_vals, root_vals) } ,
          } } ,
      }
    }
⟧

def check_aux_field_universes := aiur_fn⟦
  fn check_aux_field_universes(rc: KernelRoles::RoleCtx, ty: KernelTypes::KExpr, nf: Field,
                               lvl0: KernelTypes::KLevel,
                               types: Lists::List<KernelTypes::KExpr>) -> () {
      match nf {
        0 => {  () } ,
        _ => {
          match (*(ty)) {
            KernelTypes::KExprNode::Forall(dom, body, _) => {
              let dom_level = KernelInfer::k_ensure_sort(rc, dom, types);
              assert_eq!(KernelLevels::level_leq(dom_level, lvl0), 1,
                "ctor field lives in a universe above the inductive's");
              check_aux_field_universes(rc, body, nf - 1, lvl0,
                (&(Lists::Node::Cons(dom, types)))) } ,
          } } ,
      }
    }
⟧

def check_modeled_ctor_pos := aiur_fn⟦
  fn check_modeled_ctor_pos(rc: KernelRoles::RoleCtx, block_addr: Bytes::AddressRef,
                            blocks: Lists::List<Bytes::AddressRef>,
                            ind_idx: Field, ni: Field, nctors: Field, cidx: Field,
                            np: Field, n_types: Field,
                            param_lvls: Lists::List<KernelTypes::KLevel>,
                            derived: Lists::List<(Bytes::AddressRef, Field, Lists::List<KernelTypes::KExpr>, Lists::List<KernelTypes::KLevel>)>,
                            lvl0: KernelTypes::KLevel,
                            types_root: Lists::List<KernelTypes::KExpr>,
                            root_ars: Lists::List<Field>,
                            root_vals: Lists::List<KernelTypes::KExpr>) -> () {
      match nctors - cidx {
        0 => {  () } ,
        _ => {
          match (*(Ingress::get_ci_cprj(block_addr, ind_idx, cidx))) {
            KernelTypes::KConstantInfo::Ctor(_, cty, _, _, _, _, c_nf, _) => {
              let body = KernelCheck::peel_n_foralls(cty, np);
              let openedCur = abstract_ctor_holes(body, block_addr, param_lvls, np, n_types,
                (&(Lists::Node::Nil)), 1, 0);
              assert_eq!(KernelCheck::expr_mentions_block(openedCur, blocks), 0,
                "non-uniform inductive occurrence in abstracted constructor");
              let _ = KernelInfer::k_ensure_sort(rc, openedCur, types_root);
              match KernelLevels::level_equal(lvl0, (&(KernelTypes::KLevelNode::Zero))) {
                1 => {  () } ,
                _ => {  check_aux_field_universes(rc, openedCur, c_nf, lvl0, types_root) } ,
              };
              let root_hi = np + n_types;
              check_modeled_pos_fields(rc, openedCur, c_nf, (n_types - 1) - ind_idx, ni,
                block_addr, blocks, derived, np, root_hi, root_hi, root_ars,
                root_hi, types_root, (&(Lists::Node::Nil)), lvl0,
                types_root, types_root, root_ars, root_vals, root_vals);
              check_modeled_ctor_pos(rc, block_addr, blocks, ind_idx, ni, nctors, cidx + 1,
                np, n_types, param_lvls, derived, lvl0, types_root, root_ars, root_vals) } ,
          } } ,
      }
    }
⟧

def peers_check_pos := aiur_fn⟦
  fn peers_check_pos(rc: KernelRoles::RoleCtx, block: Bytes::AddressRef,
                     type_addrs: Lists::List<Bytes::AddressRef>, np: Field, n_types: Field,
                     param_lvls: Lists::List<KernelTypes::KLevel>,
                     derived: Lists::List<(Bytes::AddressRef, Field, Lists::List<KernelTypes::KExpr>, Lists::List<KernelTypes::KLevel>)>,
                     lvl0: KernelTypes::KLevel,
                     types_root: Lists::List<KernelTypes::KExpr>,
                     root_ars: Lists::List<Field>,
                     root_vals: Lists::List<KernelTypes::KExpr>) -> () {
      match (*(type_addrs)) {
        Lists::Node::Nil => {  () } ,
        Lists::Node::Cons(t, rest) => {
          match (*(Ingress::get_ci(t))) {
            KernelTypes::KConstantInfo::Induct(_, _, _, ni, nctors, _, mblk, iidx) => {
              let blocks = (&(Lists::Node::Cons(block, (&(Lists::Node::Nil)))));
              check_modeled_ctor_pos(rc, mblk, blocks, iidx, ni, nctors, 0, np, n_types,
                param_lvls, derived, lvl0, types_root, root_ars, root_vals);
              peers_check_pos(rc, block, rest, np, n_types, param_lvls, derived, lvl0,
                types_root, root_ars, root_vals) } ,
          } } ,
      }
    }
⟧

def prepare_cont_holes := aiur_fn⟦
  fn prepare_cont_holes(block: Bytes::AddressRef, blocks: Lists::List<Bytes::AddressRef>,
                        cblk: Bytes::AddressRef,
                        members: Lists::List<(Bytes::AddressRef, Field, Lists::List<KernelTypes::KExpr>, Lists::List<KernelTypes::KLevel>)>,
                        pArgs: Lists::List<KernelTypes::KExpr>,
                        c_sp: Lists::List<KernelTypes::KExpr>,
                        us: Lists::List<KernelTypes::KLevel>,
                        np: Field, base_hi: Field, lvl0: KernelTypes::KLevel, pos: Field,
                        acc_types: Lists::List<KernelTypes::KExpr>,
                        acc_ars: Lists::List<Field>,
                        acc_vals: Lists::List<KernelTypes::KExpr>)
        -> (Lists::List<KernelTypes::KExpr>, Lists::List<Field>, Lists::List<KernelTypes::KExpr>) {
      match (*(members)) {
        Lists::Node::Nil => {  (acc_types, acc_ars, acc_vals) } ,
        Lists::Node::Cons(m, rest) => {
          match m {
            (aux_addr, _, _, _) => {
              match (*(Ingress::get_ci(aux_addr))) {
                KernelTypes::KConstantInfo::Induct(anl, aty, anp, ani, _, a_uns, ablk, _) => {
                  assert_eq!(a_uns, 0, "nested auxiliary member is unsafe");
                  assert_eq!(Bytes::address_eq(ablk, cblk), 1,
                    "nested auxiliary member belongs to another block");
                  assert_eq!(Lists::length(us), anl,
                    "nested auxiliary member level arity mismatch");
                  assert_eq!(Lists::length(pArgs), anp,
                    "nested auxiliary member parameter arity mismatch");
                  let aty_u = KernelLevels::expr_inst_levels(aty, us);
                  let aty_inst = inst_former_params(aty_u, pArgs);
                  let aux_lvl = check_index_doms_no_holes(aty_inst, ani, blocks, np, base_hi, 0);
                  assert_eq!(KernelLevels::level_equal(aux_lvl, lvl0), 1,
                    "nested auxiliary member lives in a different universe than its block");
                  let aty_lifted = KernelSubst::expr_lift(aty_inst, pos, 0);
                  let val = KernelWhnf::apply_spine(
                    (&(KernelTypes::KExprNode::Const(aux_addr, us))), c_sp);
                  prepare_cont_holes(block, blocks, cblk, rest, pArgs, c_sp, us, np, base_hi,
                    lvl0, pos + 1,
                    (&(Lists::Node::Cons(aty_lifted, acc_types))),
                    (&(Lists::Node::Cons(ani, acc_ars))),
                    (&(Lists::Node::Cons(val, acc_vals)))) } ,
              } } ,
          } } ,
      }
    }
⟧

def check_aux_ctors := aiur_fn⟦
  fn check_aux_ctors(rc: KernelRoles::RoleCtx, block: Bytes::AddressRef,
                     blocks: Lists::List<Bytes::AddressRef>,
                     cblk: Bytes::AddressRef, cblocks: Lists::List<Bytes::AddressRef>,
                     aidx: Field, anl: Field, anp: Field, ani: Field, anctors: Field,
                     ak: Field, c: Field,
                     pArgs: Lists::List<KernelTypes::KExpr>,
                     us: Lists::List<KernelTypes::KLevel>,
                     derived: Lists::List<(Bytes::AddressRef, Field, Lists::List<KernelTypes::KExpr>, Lists::List<KernelTypes::KLevel>)>,
                     np: Field, root_hi: Field, cont_hi: Field,
                     cont_ars: Lists::List<Field>,
                     cont_types: Lists::List<KernelTypes::KExpr>,
                     cont_vals: Lists::List<KernelTypes::KExpr>,
                     lvl0: KernelTypes::KLevel,
                     types_root: Lists::List<KernelTypes::KExpr>,
                     root_ars: Lists::List<Field>,
                     root_vals: Lists::List<KernelTypes::KExpr>) -> () {
      match anctors - c {
        0 => {  () } ,
        _ => {
          match (*(Ingress::get_ci_cprj(cblk, aidx, c))) {
            KernelTypes::KConstantInfo::Ctor(ac_nl, acty, _, _, _, ac_np, ac_nf, ac_uns) => {
              assert_eq!(ac_uns, 0, "nested auxiliary constructor is unsafe");
              assert_eq!(ac_nl, anl, "nested auxiliary constructor level arity mismatch");
              assert_eq!(ac_np, anp, "nested auxiliary constructor param arity mismatch");
              let acty_u = KernelLevels::expr_inst_levels(acty, us);
              let abody = KernelCheck::peel_n_foralls(acty_u, anp);
              let instCur = abstract_ctor_holes(abody, cblk, us, anp, ak, pArgs, 0, 0);
              assert_eq!(KernelCheck::expr_mentions_block(instCur, cblocks), 0,
                "nested auxiliary constructor has non-uniform container occurrence");
              let _ = KernelInfer::k_ensure_sort(rc, instCur, cont_types);
              check_modeled_pos_fields(rc, instCur, ac_nf, (ak - 1) - aidx, ani,
                block, blocks, derived, np, root_hi, cont_hi, cont_ars,
                cont_hi, cont_types, (&(Lists::Node::Nil)), lvl0,
                cont_types, types_root, root_ars, cont_vals, root_vals);
              check_aux_ctors(rc, block, blocks, cblk, cblocks, aidx, anl, anp, ani, anctors,
                ak, c + 1, pArgs, us, derived, np, root_hi, cont_hi, cont_ars,
                cont_types, cont_vals, lvl0, types_root, root_ars, root_vals) } ,
          } } ,
      }
    }
⟧

def check_cont_group_go := aiur_fn⟦
  fn check_cont_group_go(rc: KernelRoles::RoleCtx, block: Bytes::AddressRef,
                         blocks: Lists::List<Bytes::AddressRef>,
                         cblk: Bytes::AddressRef, cblocks: Lists::List<Bytes::AddressRef>,
                         members: Lists::List<(Bytes::AddressRef, Field, Lists::List<KernelTypes::KExpr>, Lists::List<KernelTypes::KLevel>)>,
                         ak: Field,
                         pArgs: Lists::List<KernelTypes::KExpr>,
                         us: Lists::List<KernelTypes::KLevel>,
                         derived: Lists::List<(Bytes::AddressRef, Field, Lists::List<KernelTypes::KExpr>, Lists::List<KernelTypes::KLevel>)>,
                         np: Field, root_hi: Field, cont_hi: Field,
                         cont_ars: Lists::List<Field>,
                         cont_types: Lists::List<KernelTypes::KExpr>,
                         cont_vals: Lists::List<KernelTypes::KExpr>,
                         lvl0: KernelTypes::KLevel,
                         types_root: Lists::List<KernelTypes::KExpr>,
                         root_ars: Lists::List<Field>,
                         root_vals: Lists::List<KernelTypes::KExpr>) -> () {
      match (*(members)) {
        Lists::Node::Nil => {  () } ,
        Lists::Node::Cons(m, rest) => {
          match m {
            (aux_addr, _, _, _) => {
              match (*(Ingress::get_ci(aux_addr))) {
                KernelTypes::KConstantInfo::Induct(anl, _, anp, ani, anctors, _, ablk, aidx) => {
                  check_aux_ctors(rc, block, blocks, ablk, cblocks, aidx, anl, anp, ani, anctors,
                    ak, 0, pArgs, us, derived, np, root_hi, cont_hi, cont_ars,
                    cont_types, cont_vals, lvl0, types_root, root_ars, root_vals);
                  check_cont_group_go(rc, block, blocks, cblk, cblocks, rest, ak, pArgs, us,
                    derived, np, root_hi, cont_hi, cont_ars, cont_types, cont_vals,
                    lvl0, types_root, root_ars, root_vals) } ,
              } } ,
          } } ,
      }
    }
⟧

def check_cont_group := aiur_fn⟦
  fn check_cont_group(rc: KernelRoles::RoleCtx, block: Bytes::AddressRef,
                      blocks: Lists::List<Bytes::AddressRef>,
                      cblk: Bytes::AddressRef,
                      pArgs: Lists::List<KernelTypes::KExpr>,
                      c_sp: Lists::List<KernelTypes::KExpr>,
                      us: Lists::List<KernelTypes::KLevel>,
                      derived: Lists::List<(Bytes::AddressRef, Field, Lists::List<KernelTypes::KExpr>, Lists::List<KernelTypes::KLevel>)>,
                      np: Field, root_hi: Field, base_hi: Field,
                      base_ars: Lists::List<Field>,
                      base_types: Lists::List<KernelTypes::KExpr>,
                      base_vals: Lists::List<KernelTypes::KExpr>,
                      lvl0: KernelTypes::KLevel,
                      types_root: Lists::List<KernelTypes::KExpr>,
                      root_ars: Lists::List<Field>,
                      root_vals: Lists::List<KernelTypes::KExpr>) -> () {
      let members = KernelCheck::build_flat_originals(cblk, 0);
      match (*(members)) {
        Lists::Node::Cons(m0, _) => {
          match m0 {
            (c0, _, _, _) => {
              let _ = KernelInfer::k_infer(rc,
                KernelWhnf::apply_spine((&(KernelTypes::KExprNode::Const(c0, us))), pArgs),
                base_types);
              let ak = Lists::length(members);
              let (cont_types, cont_ars, cont_vals) =
                prepare_cont_holes(block, blocks, cblk, members, pArgs, c_sp, us, np, base_hi,
                  lvl0, 0, base_types, base_ars, base_vals);
              let cblocks = (&(Lists::Node::Cons(cblk, (&(Lists::Node::Nil)))));
              check_cont_group_go(rc, block, blocks, cblk, cblocks, members, ak, pArgs, us,
                derived, np, root_hi, base_hi + ak, cont_ars, cont_types, cont_vals,
                lvl0, types_root, root_ars, root_vals) } ,
          } } ,
      }
    }
⟧

  -- Pass 4: verify every auxiliary entry in `derived` at hole-abstracted root context `types_root`
  -- (safety, `ablk ≠ block`, arities, and full container-group `check_cont_group` on `pArgs_seed`
  -- for each container group's head member `aidx == 0`) — 100% in `env₀` (no `T_m` needed) and
  -- directly discharging `UniformRecsProof.aux_seeds`.

def check_aux_members := aiur_fn⟦
  fn check_aux_members(rc: KernelRoles::RoleCtx, block: Bytes::AddressRef,
                       cur: Lists::List<(Bytes::AddressRef, Field, Lists::List<KernelTypes::KExpr>, Lists::List<KernelTypes::KLevel>)>,
                       np: Field, n_types: Field,
                       param_lvls: Lists::List<KernelTypes::KLevel>,
                       derived: Lists::List<(Bytes::AddressRef, Field, Lists::List<KernelTypes::KExpr>, Lists::List<KernelTypes::KLevel>)>,
                       lvl0: KernelTypes::KLevel,
                       types_root: Lists::List<KernelTypes::KExpr>,
                       root_ars: Lists::List<Field>,
                       root_vals: Lists::List<KernelTypes::KExpr>) -> () {
      match (*(cur)) {
        Lists::Node::Nil => {  () } ,
        Lists::Node::Cons(m, rest) => {
          match m {
            (aux_addr, is_aux, sp, us) => {
              match is_aux {
                0 => {
                  check_aux_members(rc, block, rest, np, n_types, param_lvls,
                    derived, lvl0, types_root, root_ars, root_vals) } ,
                _ => {
                  match (*(Ingress::get_ci(aux_addr))) {
                    KernelTypes::KConstantInfo::Induct(anl, _, anp, _, _, a_uns, ablk, aidx) => {
                      assert_eq!(a_uns, 0, "nested auxiliary member is unsafe");
                      assert_eq!(Bytes::address_eq(ablk, block), 0,
                        "nested auxiliary member belongs to the block itself");
                      assert_eq!(Lists::length(us), anl,
                        "nested auxiliary member level arity mismatch");
                      assert_eq!(Lists::length(sp), anp,
                        "nested auxiliary member parameter arity mismatch");
                      let blocks = (&(Lists::Node::Cons(block, (&(Lists::Node::Nil)))));
                      match aidx {
                        0 => {
                          let pArgs_seed = abstract_sp_list(sp, block, blocks, param_lvls, np, n_types);
                          let root_hi = np + n_types;
                          check_cont_group(rc, block, blocks, ablk, pArgs_seed, sp, us,
                            derived, np, root_hi, root_hi, root_ars, types_root,
                            root_vals, lvl0, types_root, root_ars, root_vals) } ,
                        _ => {  () } ,
                      };
                      check_aux_members(rc, block, rest, np, n_types, param_lvls,
                        derived, lvl0, types_root, root_ars, root_vals) } ,
                  } } ,
              } } ,
          } } ,
      }
    }
⟧

  -- ## The family: its auxiliary members

  -- The auxiliary members a nested block's recursor family has, derived from the block's
  -- constructors as Lean's kernel derives them when it reduces a nested block to a mutual one
  -- (`elim_nested_inductive`): in a constructor's type after its parameters, an occurrence
  -- `I Ds is` of an inductive `I` outside the block whose parameters `Ds` mention a type of
  -- the block, read outermost first and not inside an occurrence, adds every type of `I`'s
  -- block at `Ds` and at the occurrence's levels; their constructors, at `Ds`, are read in
  -- turn. The family's auxiliary members (`flat`, read off the family record) must match
  -- `derived` in exact order (G3).

def check_nested_aux := aiur_fn⟦
  fn check_nested_aux(block: Bytes::AddressRef,
                      flat: Lists::List<(Bytes::AddressRef, Field, Lists::List<KernelTypes::KExpr>, Lists::List<KernelTypes::KLevel>)>) -> () {
      let derived = nested_walk(block, flat_reals(flat), 0);
      assert_eq!(aux_count(derived), aux_count(flat),
        "modeled recursor family: its auxiliary members are not the constructors' nested occurrences");
      assert_eq!(aux_all_in(derived, flat), 1,
        "modeled recursor family: its auxiliary members are not the constructors' nested occurrences");
      ()
    }
⟧

  -- The block's own types among the entries, in order.

def flat_reals := aiur_fn⟦
  fn flat_reals(flat: Lists::List<(Bytes::AddressRef, Field, Lists::List<KernelTypes::KExpr>, Lists::List<KernelTypes::KLevel>)>)
        -> Lists::List<(Bytes::AddressRef, Field, Lists::List<KernelTypes::KExpr>, Lists::List<KernelTypes::KLevel>)> {
      match (*(flat)) {
        Lists::Node::Nil => {  (&(Lists::Node::Nil)) } ,
        Lists::Node::Cons(m, rest) => {
          match m {
            (_, is_aux, _, _) => {
              match is_aux {
                0 => {  (&(Lists::Node::Cons(m, flat_reals(rest)))) } ,
                _ => {  flat_reals(rest) } ,
              } } ,
          } } ,
      }
    }
⟧

  -- The worklist: the constructors of entry `i` onwards, each new entry appended.

def nested_walk := aiur_fn⟦
  fn nested_walk(block: Bytes::AddressRef,
                 acc: Lists::List<(Bytes::AddressRef, Field, Lists::List<KernelTypes::KExpr>, Lists::List<KernelTypes::KLevel>)>,
                 i: Field)
        -> Lists::List<(Bytes::AddressRef, Field, Lists::List<KernelTypes::KExpr>, Lists::List<KernelTypes::KLevel>)> {
      match Lists::length(acc) - i {
        0 => {  acc } ,
        _ => {
          let (addr, is_aux, sp, us) = Lists::lookup(acc, i);
          match (*(Ingress::get_ci(addr))) {
            KernelTypes::KConstantInfo::Induct(_, _, np, _, nctors, _, mblk, midx) => {
              nested_walk(block,
                ctors_scan(block, mblk, midx, nctors, 0, np, is_aux, sp, us, acc), i + 1) } ,
          } } ,
      }
    }
⟧

  -- The constructors `c..` of one entry: a type of the block at its own parameters, an
  -- auxiliary one at its parameters `sp`; both at the entry's levels `us`.

def ctors_scan := aiur_fn⟦
  fn ctors_scan(block: Bytes::AddressRef, mblk: Bytes::AddressRef, midx: Field, nctors: Field, c: Field,
                np: Field, is_aux: Field, sp: Lists::List<KernelTypes::KExpr>,
                us: Lists::List<KernelTypes::KLevel>,
                acc: Lists::List<(Bytes::AddressRef, Field, Lists::List<KernelTypes::KExpr>, Lists::List<KernelTypes::KLevel>)>)
        -> Lists::List<(Bytes::AddressRef, Field, Lists::List<KernelTypes::KExpr>, Lists::List<KernelTypes::KLevel>)> {
      match nctors - c {
        0 => {  acc } ,
        _ => {
          match (*(Ingress::get_ci_cprj(mblk, midx, c))) {
            KernelTypes::KConstantInfo::Ctor(_, cty, _, _, _, _, _, _) => {
              let t = KernelLevels::expr_inst_levels(cty, us);
              let body = match is_aux {
                0 => {  KernelCheck::peel_n_foralls_zeta(t, np) } ,
                _ => {  inst_ctor_params(t, sp) } ,
              };
              ctors_scan(block, mblk, midx, nctors, c + 1, np, is_aux, sp, us,
                         occ_scan(block, body, 0, acc)) } ,
          } } ,
      }
    }
⟧

  -- A constructor type's parameters, instantiated by `sp` (terms over the recursor's
  -- parameters), stepping through leading `let` bindings.

def inst_ctor_params := aiur_fn⟦
  fn inst_ctor_params(t: KernelTypes::KExpr, sp: Lists::List<KernelTypes::KExpr>) -> KernelTypes::KExpr {
      match (*(sp)) {
        Lists::Node::Nil => {  t } ,
        Lists::Node::Cons(v, rest) => {
          match (*(t)) {
            KernelTypes::KExprNode::Forall(_, body, _) => {
              inst_ctor_params(KernelSubst::expr_inst1(body, v, 0), rest) } ,
            KernelTypes::KExprNode::Let(_, lv, lb) => {
              inst_ctor_params(KernelSubst::expr_inst1(lb, lv, 0), sp) } ,
          } } ,
      }
    }
⟧

  -- The nested occurrences in `e`, under `d` binders of the constructor's type. A subterm
  -- that does not mention the block has none.

def occ_scan := aiur_fn⟦
  fn occ_scan(block: Bytes::AddressRef, e: KernelTypes::KExpr, d: Field,
              acc: Lists::List<(Bytes::AddressRef, Field, Lists::List<KernelTypes::KExpr>, Lists::List<KernelTypes::KLevel>)>)
        -> Lists::List<(Bytes::AddressRef, Field, Lists::List<KernelTypes::KExpr>, Lists::List<KernelTypes::KLevel>)> {
      let blocks = (&(Lists::Node::Cons(block, (&(Lists::Node::Nil)))));
      match occ_mentions_block(e, blocks) {
        0 => {  acc } ,
        _ => {
          match (*(e)) {
            KernelTypes::KExprNode::App(_, _) => {
              let (head, args) = KernelCheck::collect_spine_zeta(e);
              match (*(head)) {
                KernelTypes::KExprNode::Const(c, us) => {
                  match (*(Ingress::get_ci(c))) {
                    KernelTypes::KConstantInfo::Induct(_, _, cnp, _, _, _, cblk, _) => {
                      let nested = match Bytes::address_eq(cblk, block) {
                        1 => {  0 } ,
                        _ => {
                          match UInt32::less_than_fields(Lists::length(args), cnp) {
                            1 => {  0 } ,
                            _ => {  occ_any_mentions_block(Lists::take(args, cnp), blocks) } ,
                          } } ,
                      };
                      match nested {
                        1 => {
                          add_block_members(KernelCheck::build_flat_originals(cblk, 0),
                            occ_params_lower(Lists::take(args, cnp), d), us, acc) } ,
                        _ => {  occ_scan_list(block, args, d, acc) } ,
                      } } ,
                    _ => {  occ_scan_list(block, args, d, acc) } ,
                  } } ,
                _ => {  occ_scan_list(block, args, d, occ_scan(block, head, d, acc)) } ,
              } } ,
            KernelTypes::KExprNode::Lam(t, b, _) => {
              occ_scan(block, b, d + 1, occ_scan(block, t, d, acc)) } ,
            KernelTypes::KExprNode::Forall(t, b, _) => {
              occ_scan(block, b, d + 1, occ_scan(block, t, d, acc)) } ,
            KernelTypes::KExprNode::Let(_, v, b) => {
              occ_scan(block, KernelSubst::expr_inst1(b, v, 0), d, acc) } ,
            KernelTypes::KExprNode::Proj(_, _, x) => {  occ_scan(block, x, d, acc) } ,
            _ => {  acc } ,
          } } ,
      }
    }
⟧

def occ_scan_list := aiur_fn⟦
  fn occ_scan_list(block: Bytes::AddressRef, es: Lists::List<KernelTypes::KExpr>, d: Field,
                   acc: Lists::List<(Bytes::AddressRef, Field, Lists::List<KernelTypes::KExpr>, Lists::List<KernelTypes::KLevel>)>)
        -> Lists::List<(Bytes::AddressRef, Field, Lists::List<KernelTypes::KExpr>, Lists::List<KernelTypes::KLevel>)> {
      match (*(es)) {
        Lists::Node::Nil => {  acc } ,
        Lists::Node::Cons(x, rest) => {  occ_scan_list(block, rest, d, occ_scan(block, x, d, acc)) } ,
      }
    }
⟧

  -- An occurrence's parameters, from under `d` binders to the recursor's parameters: they
  -- mention no binder of the constructor's type (Lean's kernel refuses such a nested
  -- occurrence).

def occ_params_lower := aiur_fn⟦
  fn occ_params_lower(ds: Lists::List<KernelTypes::KExpr>, d: Field) -> Lists::List<KernelTypes::KExpr> {
      match (*(ds)) {
        Lists::Node::Nil => {  (&(Lists::Node::Nil)) } ,
        Lists::Node::Cons(x, rest) => {
          assert_eq!(KernelSubst::has_bvar_in_range(x, 0, d), 0,
            "nested occurrence: its parameters mention a local variable");
          (&(Lists::Node::Cons(KernelSubst::expr_lower(x, d, 0), occ_params_lower(rest, d)))) } ,
      }
    }
⟧

  -- Every type of an occurrence's block (`members`, as `build_flat_originals` lists them)
  -- at the occurrence's parameters and levels, unless already an entry.

def add_block_members := aiur_fn⟦
  fn add_block_members(members: Lists::List<(Bytes::AddressRef, Field, Lists::List<KernelTypes::KExpr>, Lists::List<KernelTypes::KLevel>)>,
                       sp: Lists::List<KernelTypes::KExpr>, us: Lists::List<KernelTypes::KLevel>,
                       acc: Lists::List<(Bytes::AddressRef, Field, Lists::List<KernelTypes::KExpr>, Lists::List<KernelTypes::KLevel>)>)
        -> Lists::List<(Bytes::AddressRef, Field, Lists::List<KernelTypes::KExpr>, Lists::List<KernelTypes::KLevel>)> {
      match (*(members)) {
        Lists::Node::Nil => {  acc } ,
        Lists::Node::Cons(m, rest) => {
          match m {
            (maddr, _, _, _) => {
              let acc2 = match aux_entry_in(acc, maddr, sp, us) {
                1 => {  acc } ,
                _ => {  Lists::snoc(acc, (maddr, 1, sp, us)) } ,
              };
              add_block_members(rest, sp, us, acc2) } ,
          } } ,
      }
    }
⟧

  -- Whether `(addr, sp, us)` is an auxiliary entry: the same type, structurally the same
  -- parameters and levels.

def aux_entry_in := aiur_fn⟦
  fn aux_entry_in(flat: Lists::List<(Bytes::AddressRef, Field, Lists::List<KernelTypes::KExpr>, Lists::List<KernelTypes::KLevel>)>,
                  addr: Bytes::AddressRef, sp: Lists::List<KernelTypes::KExpr>,
                  us: Lists::List<KernelTypes::KLevel>) -> Field {
      match (*(flat)) {
        Lists::Node::Nil => {  0 } ,
        Lists::Node::Cons(m, rest) => {
          match m {
            (a, is_aux, s, u) => {
              match is_aux * Bytes::address_eq(a, addr) {
                1 => {
                  match KernelCheck::spec_params_zeta_eq(s, sp) * KernelCheck::level_list_struct_eq(u, us) {
                    1 => {  1 } ,
                    _ => {  aux_entry_in(rest, addr, sp, us) } ,
                  } } ,
                _ => {  aux_entry_in(rest, addr, sp, us) } ,
              } } ,
          } } ,
      }
    }
⟧

def aux_count := aiur_fn⟦
  fn aux_count(flat: Lists::List<(Bytes::AddressRef, Field, Lists::List<KernelTypes::KExpr>, Lists::List<KernelTypes::KLevel>)>) -> Field {
      match (*(flat)) {
        Lists::Node::Nil => {  0 } ,
        Lists::Node::Cons(m, rest) => {
          match m {
            (_, is_aux, _, _) => {  aux_count(rest) + is_aux } ,
          } } ,
      }
    }
⟧

  -- `derived` and `flat` are the same entries in the same order: the family record's
  -- auxiliary members are the derived ones, in the derived order.

def aux_all_in := aiur_fn⟦
  fn aux_all_in(derived: Lists::List<(Bytes::AddressRef, Field, Lists::List<KernelTypes::KExpr>, Lists::List<KernelTypes::KLevel>)>,
                flat: Lists::List<(Bytes::AddressRef, Field, Lists::List<KernelTypes::KExpr>, Lists::List<KernelTypes::KLevel>)>) -> Field {
      match (*(derived)) {
        Lists::Node::Nil => {
          match (*(flat)) {
            Lists::Node::Nil => {  1 } ,
            _ => {  0 } ,
          } } ,
        Lists::Node::Cons(m, rest) => {
          match (*(flat)) {
            Lists::Node::Nil => {  0 } ,
            Lists::Node::Cons(m2, rest2) => {
              match m {
                (a, is_aux, s, u) => {
                  match m2 {
                    (a2, is_aux2, s2, u2) => {
                      let same_kind = match is_aux - is_aux2 {
                        0 => {  1 } ,
                        _ => {  0 } ,
                      };
                      let same = ((Bytes::address_eq(a, a2) * same_kind) *
                        KernelCheck::spec_params_zeta_eq(s, s2)) *
                        KernelCheck::level_list_struct_eq(u, u2);
                      match same {
                        1 => {  aux_all_in(rest, rest2) } ,
                        _ => {  0 } ,
                      } } ,
                  } } ,
              } } ,
          } } ,
      }
    }
⟧

def block_nparams := aiur_fn⟦
  fn block_nparams(members: Lists::List<Ixon::MutConst>) -> Field {
      match (*(members)) {
        Lists::Node::Cons(m, rest) => {
          match m {
            Ixon::MutConst::Indc(ind) => {
              match ind {
                Ixon::Inductive::Mk(_, _, params, _, _, _) => {
                  let np = UInt64::to_field(params);
                  assert_eq!(nparams_agree(rest, np), 1,
                    "modeled block: types disagree on the parameter count");
                  np } ,
              } } ,
          } } ,
      }
    }
⟧

def nparams_agree := aiur_fn⟦
  fn nparams_agree(members: Lists::List<Ixon::MutConst>, np: Field) -> Field {
      match (*(members)) {
        Lists::Node::Nil => {  1 } ,
        Lists::Node::Cons(m, rest) => {
          match m {
            Ixon::MutConst::Indc(ind) => {
              match ind {
                Ixon::Inductive::Mk(_, _, params, _, _, _) => {
                  match UInt64::to_field(params) - np {
                    0 => {  nparams_agree(rest, np) } ,
                    _ => {  0 } ,
                  } } ,
              } } ,
            _ => {  0 } ,
          } } ,
      }
    }
⟧

  -- The members of a recursor family record: a `muts` of recursors only, or a singleton
  -- recursor.

def family_recs := aiur_fn⟦
  fn family_recs(rec_block: Bytes::AddressRef) -> Lists::List<Bytes::AddressRef> {
      let c = Ingress::load_verified_constant(rec_block);
      match c {
        Ixon::Constant::Mk(info, _, _, _, _) => {
          match info {
            Ixon::ConstantInfo::Muts(members) => {
              assert_eq!(muts_recr_count(members), Lists::length(members),
                "modeled recursor family: a member that is not a recursor");
              Ingress::build_recur_addrs(members, rec_block) } ,
            Ixon::ConstantInfo::Recr(_) => {
              (&(Lists::Node::Cons(rec_block, (&(Lists::Node::Nil))))) } ,
          } } ,
      }
    }
⟧

def muts_recr_count := aiur_fn⟦
  fn muts_recr_count(members: Lists::List<Ixon::MutConst>) -> Field {
      match (*(members)) {
        Lists::Node::Nil => {  0 } ,
        Lists::Node::Cons(m, rest) => {
          match m {
            Ixon::MutConst::Recr(_) => {  muts_recr_count(rest) + 1 } ,
            _ => {  muts_recr_count(rest) } ,
          } } ,
      }
    }
⟧

  -- ## The family: recursors and their canonical rules

  -- Each member of the family record: safe, no K, the block's parameter count, one
  -- motive per member (a complete family), eliminating motive `k` at position `k`, its
  -- first motives' carriers the block's types in order; its type and rules well-scoped,
  -- safe, and syntactically matching the canonical reconstruction (`check_recursor_canonical_at`).

def check_recs := aiur_fn⟦
  fn check_recs(rc: KernelRoles::RoleCtx, type_addrs: Lists::List<Bytes::AddressRef>,
                block: Bytes::AddressRef, recs: Lists::List<Bytes::AddressRef>,
                n_recs: Field, k: Field, np: Field, univ_offset: Field, bnl: Field,
                fam: Lists::List<Bytes::AddressRef>, form: Field) -> () {
      match (*(recs)) {
        Lists::Node::Nil => {  () } ,
        Lists::Node::Cons(r, rest) => {
          let rci = (*(Ingress::get_ci(r)));
          match rci {
            KernelTypes::KConstantInfo::Rec(nl, ty, rnp, ni, nmot, nmin, rules, kf, r_uns, _, _) => {
              assert_eq!(kf, 0, "modeled recursor declares K");
              assert_eq!(r_uns, 0, "modeled recursor family has an unsafe member");
              assert_eq!(rnp, np, "modeled recursor parameter count differs from its block's");
              assert_eq!(nmot, n_recs, "modeled recursor family record is not one complete family");
              assert_eq!(UInt32::less_than_fields(1, nmot), 1,
                "a modeled recursor family with one motive");
              assert_eq!(UInt32::less_than_fields(Lists::length(type_addrs), nmot + 1), 1,
                "modeled recursor has fewer motives than its block has types");
              check_rec_motive(ty, (((rnp + nmot) + nmin) + ni) + 1, rnp + k);
              check_carriers(ty, rnp, type_addrs);
              KernelCheck::validate_expr_well_scoped(ty, 0, nl);
              KernelCheck::check_rec_rules_wellscoped(rules, (rnp + nmot) + nmin, nl);
              assert_eq!(expr_mentions_addrs(ty, fam), 0,
                "a modeled recursor's type mentions its own family");
              let (_, pdoms) = peel_collect(ty, rnp, (&(Lists::Node::Nil)));
              assert_eq!(KernelCheck::list_any_mentions_block(pdoms,
                (&(Lists::Node::Cons(block, (&(Lists::Node::Nil)))))), 0,
                "a modeled recursor's parameter domain names a member of its family");
              let (iaddr, _, pins) = rec_major_pins(ty, (rnp + nmot) + nmin, ni);
              let _pins_over_params = lower_pins(pins, nmot + nmin);
              let parent_ci = (*(Ingress::get_ci(iaddr)));
              match parent_ci {
                KernelTypes::KConstantInfo::Induct(_, _, _, _, inct, _, _, _) => {
                  assert_eq!(Lists::length(rules), inct,
                    "recursor rule count differs from its major's constructor count");
                  () } ,
              };
              KernelInfer::k_ensure_sort(rc, ty, (&(Lists::Node::Nil)));
              KernelCheck::assert_safety(0, ty);
              KernelCheck::assert_safety_rules(0, rules);
              let form2 = KernelCheck::check_recursor_canonical_at(rc, rci, r, parent_ci,
                iaddr, univ_offset, bnl, form);
              KernelCheck::check_rec_header_lets(ty, rnp, nmot, nmin, ni);
              check_recs(rc, type_addrs, block, rest, n_recs, k + 1, np,
                         univ_offset, bnl, fam, form2) } ,
          } } ,
      }
    }
⟧

  -- Whether `e` names one of `addrs`, as a constant or as a projection's structure.

def expr_mentions_addrs := aiur_fn⟦
  fn expr_mentions_addrs(e: KernelTypes::KExpr, addrs: Lists::List<Bytes::AddressRef>) -> Field {
      match (*(e)) {
        KernelTypes::KExprNode::Const(c, _) => {  KernelCheck::addr_list_contains(addrs, c) } ,
        KernelTypes::KExprNode::App(f, x) => {
          match expr_mentions_addrs(f, addrs) {
            0 => {  expr_mentions_addrs(x, addrs) } ,
            _ => {  1 } ,
          } } ,
        KernelTypes::KExprNode::Lam(t, b, _) => {
          match expr_mentions_addrs(t, addrs) {
            0 => {  expr_mentions_addrs(b, addrs) } ,
            _ => {  1 } ,
          } } ,
        KernelTypes::KExprNode::Forall(t, b, _) => {
          match expr_mentions_addrs(t, addrs) {
            0 => {  expr_mentions_addrs(b, addrs) } ,
            _ => {  1 } ,
          } } ,
        KernelTypes::KExprNode::Let(t, v, b) => {
          match expr_mentions_addrs(t, addrs) {
            0 => {
              match expr_mentions_addrs(v, addrs) {
                0 => {  expr_mentions_addrs(b, addrs) } ,
                _ => {  1 } ,
              } } ,
            _ => {  1 } ,
          } } ,
        KernelTypes::KExprNode::Proj(s, _, x) => {
          match KernelCheck::addr_list_contains(addrs, s) {
            0 => {  expr_mentions_addrs(x, addrs) } ,
            _ => {  1 } ,
          } } ,
        _ => {  0 } ,
      }
    }
⟧

def check_rec_motive := aiur_fn⟦
  fn check_rec_motive(ty: KernelTypes::KExpr, depth: Field, motive_pos: Field) -> () {
      let body = KernelCheck::peel_n_foralls(ty, depth);
      let (head, _) = KernelTypes::collect_spine(body);
      match (*(head)) {
        KernelTypes::KExprNode::BVar(j) => {
          assert_eq!(j, (depth - 1) - motive_pos, "modeled recursor eliminates another motive");
          () } ,
      }
    }
⟧

def check_carriers := aiur_fn⟦
  fn check_carriers(ty: KernelTypes::KExpr, np: Field, type_addrs: Lists::List<Bytes::AddressRef>) -> () {
      check_carriers_go(KernelCheck::peel_n_foralls(ty, np), type_addrs)
    }
⟧

def check_carriers_go := aiur_fn⟦
  fn check_carriers_go(e: KernelTypes::KExpr, type_addrs: Lists::List<Bytes::AddressRef>) -> () {
      match (*(type_addrs)) {
        Lists::Node::Nil => {  () } ,
        Lists::Node::Cons(t, rest) => {
          match (*(e)) {
            KernelTypes::KExprNode::Forall(mdom, body, _) => {
              let (head, _) = KernelTypes::collect_spine(last_binder_dom(mdom));
              match (*(head)) {
                KernelTypes::KExprNode::Const(c, _) => {
                  assert_eq!(Bytes::address_eq(c, t), 1,
                    "modeled recursor: a motive's carrier is not the block's type");
                  check_carriers_go(body, rest) } ,
              } } ,
          } } ,
      }
    }
⟧

  -- Peel `n` leading `∀`s, collecting their domains, innermost first, onto `ctx`.

def peel_collect := aiur_fn⟦
  fn peel_collect(e: KernelTypes::KExpr, n: Field, ctx: Lists::List<KernelTypes::KExpr>)
        -> (KernelTypes::KExpr, Lists::List<KernelTypes::KExpr>) {
      match n {
        0 => {  (e, ctx) } ,
        _ => {
          match (*(e)) {
            KernelTypes::KExprNode::Forall(d, b, _) => {
              peel_collect(b, n - 1, (&(Lists::Node::Cons(d, ctx)))) } ,
          } } ,
      }
    }
⟧

  -- `[BVar(top - 1), …, BVar(top - n)]`.

def bvars_desc := aiur_fn⟦
  fn bvars_desc(top: Field, n: Field) -> Lists::List<KernelTypes::KExpr> {
      match n {
        0 => {  (&(Lists::Node::Nil)) } ,
        _ => {
          (&(Lists::Node::Cons((&(KernelTypes::KExprNode::BVar(top - 1))),
                                bvars_desc(top - 1, n - 1)))) } ,
      }
    }
⟧

  -- Whether `e` mentions a peer of `block_addrs` after ζ-expanding `let` bindings, used
  -- solely by `occ_scan` so dead `let` bindings do not introduce phantom nested occurrences.

def occ_mentions_block := aiur_fn⟦
  fn occ_mentions_block(e: KernelTypes::KExpr, block_addrs: Lists::List<Bytes::AddressRef>) -> Field {
      match (*(e)) {
        KernelTypes::KExprNode::BVar(_) => {  0 } ,
        KernelTypes::KExprNode::Srt(_) => {  0 } ,
        KernelTypes::KExprNode::Const(caddr, _) => {  KernelCheck::caddr_is_peer(caddr, block_addrs) } ,
        KernelTypes::KExprNode::App(f, a) => {
          match occ_mentions_block(f, block_addrs) {
            1 => {  1 } ,
            _ => {  occ_mentions_block(a, block_addrs) } ,
          } } ,
        KernelTypes::KExprNode::Lam(t, b, _) => {
          match occ_mentions_block(t, block_addrs) {
            1 => {  1 } ,
            _ => {  occ_mentions_block(b, block_addrs) } ,
          } } ,
        KernelTypes::KExprNode::Forall(t, b, _) => {
          match occ_mentions_block(t, block_addrs) {
            1 => {  1 } ,
            _ => {  occ_mentions_block(b, block_addrs) } ,
          } } ,
        KernelTypes::KExprNode::Let(_, v, b) => {
          occ_mentions_block(KernelSubst::expr_inst1(b, v, 0), block_addrs) } ,
        KernelTypes::KExprNode::Lit(_) => {  0 } ,
        KernelTypes::KExprNode::Proj(_, _, e1) => {  occ_mentions_block(e1, block_addrs) } ,
      }
    }
⟧

def occ_any_mentions_block := aiur_fn⟦
  fn occ_any_mentions_block(es: Lists::List<KernelTypes::KExpr>,
                            block_addrs: Lists::List<Bytes::AddressRef>) -> Field {
      match (*(es)) {
        Lists::Node::Nil => {  0 } ,
        Lists::Node::Cons(e, rest) => {
          match occ_mentions_block(e, block_addrs) {
            1 => {  1 } ,
            _ => {  occ_any_mentions_block(rest, block_addrs) } ,
          } } ,
      }
    }
⟧

  -- ## Modeled structure projections

  -- Negative-occurrence scan on a block's constructors, mirroring IxCK's
  -- `BlockHasNegOcc` (`IxCK/Kernel/Frontend/InModel/Check.lean`): a block with any
  -- member mentioned in a Pi domain of any constructor field has no in-process
  -- projection models, so `modeled_proj_eligible` rejects it.

def field_has_neg := aiur_fn⟦
  fn field_has_neg(e: KernelTypes::KExpr, mems: Lists::List<Bytes::AddressRef>) -> Field {
      match (*(e)) {
        KernelTypes::KExprNode::Forall(dom, body, _) => {
          match KernelWhnf::se_mentions(dom, mems) {
            1 => {  1 } ,
            _ => {  field_has_neg(body, mems) } ,
          } } ,
        KernelTypes::KExprNode::Let(_, v, b) => {
          field_has_neg(KernelSubst::expr_inst1(b, v, 0), mems) } ,
        _ => {  0 } ,
      }
    }
⟧

def fields_have_neg := aiur_fn⟦
  fn fields_have_neg(ty: KernelTypes::KExpr, nf: Field, mems: Lists::List<Bytes::AddressRef>) -> Field {
      match nf {
        0 => {  0 } ,
        _ => {
          match (*(ty)) {
            KernelTypes::KExprNode::Forall(dom, body, _) => {
              match field_has_neg(dom, mems) {
                1 => {  1 } ,
                _ => {  fields_have_neg(body, nf - 1, mems) } ,
              } } ,
            KernelTypes::KExprNode::Let(_, v, b) => {
              fields_have_neg(KernelSubst::expr_inst1(b, v, 0), nf, mems) } ,
            _ => {  0 } ,
          } } ,
      }
    }
⟧

def ctors_have_neg := aiur_fn⟦
  fn ctors_have_neg(block: Bytes::AddressRef, pos: Field, n_ctors: Field,
                    mems: Lists::List<Bytes::AddressRef>, cidx: Field) -> Field {
      match n_ctors - cidx {
        0 => {  0 } ,
        _ => {
          match (*(Ingress::get_ci_cprj(block, pos, cidx))) {
            KernelTypes::KConstantInfo::Ctor(_, cty, _, _, _, np, nf, _) => {
              let body = KernelCheck::peel_n_foralls_zeta(cty, np);
              let found = match KernelWhnf::se_mentions(body, mems) {
                0 => {  0 } ,
                _ => {  fields_have_neg(body, nf, mems) } ,
              };
              match found {
                1 => {  1 } ,
                _ => {  ctors_have_neg(block, pos, n_ctors, mems, cidx + 1) } ,
              } } ,
          } } ,
      }
    }
⟧

def members_have_neg := aiur_fn⟦
  fn members_have_neg(block: Bytes::AddressRef, members: Lists::List<Ixon::MutConst>,
                      pos: Field, mems: Lists::List<Bytes::AddressRef>) -> Field {
      match (*(members)) {
        Lists::Node::Nil => {  0 } ,
        Lists::Node::Cons(m, rest) => {
          match m {
            Ixon::MutConst::Indc(ind) => {
              match ind {
                Ixon::Inductive::Mk(_, _, _, _, _, ctors) => {
                  match ctors_have_neg(block, pos, Lists::length(ctors), mems, 0) {
                    1 => {  1 } ,
                    _ => {  members_have_neg(block, rest, pos + 1, mems) } ,
                  } } ,
              } } ,
            _ => {  members_have_neg(block, rest, pos + 1, mems) } ,
          } } ,
      }
    }
⟧

def block_has_neg_occ := aiur_fn⟦
  fn block_has_neg_occ(block: Bytes::AddressRef) -> Field {
      let c = Ingress::load_verified_constant(block);
      match c {
        Ixon::Constant::Mk(info, _, _, _, _) => {
          match info {
            Ixon::ConstantInfo::Muts(members) => {
              let mems = Ingress::build_recur_addrs(members, block);
              members_have_neg(block, members, 0, mems) } ,
            _ => {  0 } ,
          } } ,
      }
    }
⟧

  -- Whether member `ind_idx` of a modeled block is eligible for `.proj`: one constructor,
  -- zero indices, never-zero declared sort, matching constructor parameter count and at
  -- least one field, and no syntactic negative occurrence in the block. Pure channel-2
  -- function of `(block, ind_idx)`.

def modeled_proj_eligible := aiur_fn⟦
  fn modeled_proj_eligible(block: Bytes::AddressRef, ind_idx: Field) -> Field {
      match (*(Ingress::get_ci_iprj(block, ind_idx))) {
        KernelTypes::KConstantInfo::Induct(nl, ty, np, ni, nctors, _, _, _) => {
          match Fields::is_zero(ni) * Fields::is_zero(nctors - 1) {
            1 => {
              match KernelWhnf::type_sort_never(ty, np, KernelCheck::build_param_lvls_range(0, nl, 0)) {
                1 => {
                  match (*(Ingress::get_ci_cprj(block, ind_idx, 0))) {
                    KernelTypes::KConstantInfo::Ctor(cnl, _, _, _, _, cnp, cnf, _) => {
                      let ok = (Fields::is_zero(cnl - nl) * Fields::is_zero(cnp - np))
                               * (1 - Fields::is_zero(cnf));
                      match ok {
                        1 => {  1 - block_has_neg_occ(block) } ,
                        _ => {  0 } ,
                      } } ,
                    _ => {  0 } ,
                  } } ,
                _ => {  0 } ,
              } } ,
            _ => {  0 } ,
          } } ,
        _ => {  0 } ,
      }
    }
⟧

  -- Whether `.proj` is allowed at member `ind_idx` of `block`: always 1 on native blocks,
  -- and `modeled_proj_eligible` on modeled blocks.

def proj_allowed_at := aiur_fn⟦
  fn proj_allowed_at(block: Bytes::AddressRef, ind_idx: Field) -> Field {
      match block_is_modeled(block) {
        0 => {  1 } ,
        _ => {  modeled_proj_eligible(block, ind_idx) } ,
      }
    }
⟧

end

end IxVM_A

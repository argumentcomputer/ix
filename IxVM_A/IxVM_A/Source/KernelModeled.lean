import Aiur.Modules.Function

namespace IxVM_A

aiur_module KernelModeled where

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

def proj_ctor := aiur_fn⟦
  fn proj_ctor(block: Bytes::AddressRef, ind_idx: Field) -> &KernelTypes::KConstantInfo {
      assert_eq!(proj_allowed_at(block, ind_idx), 1,
        "projection on a member of a mutual or nested block");
      Ingress::get_ci_cprj(block, ind_idx, 0)
    }
⟧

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

def projection_block := aiur_fn⟦
  fn projection_block(c: Ixon::Constant) -> Bytes::AddressRef {
      match c {
        Ixon::Constant::Mk(info, _, _, _, _) => {
          match info {
            Ixon::ConstantInfo::IPrj(p) => {
              match p { Ixon::InductiveProj::Mk(_, b) => {  b } , } } ,
            Ixon::ConstantInfo::CPrj(p) => {
              match p { Ixon::ConstructorProj::Mk(_, _, b) => {  b } , } } ,
            Ixon::ConstantInfo::RPrj(p) => {
              match p { Ixon::RecursorProj::Mk(_, b) => {  b } , } } ,
            Ixon::ConstantInfo::DPrj(p) => {
              match p { Ixon::DefinitionProj::Mk(_, b) => {  b } , } } ,
          } } ,
      }
    }
⟧

def assert_used_not_block := aiur_fn⟦
  fn assert_used_not_block(refs: Lists::List<Bytes::AddressRef>, used: Lists::List<Field>, i: Field) -> () {
      match (*(refs)) {
        Lists::Node::Nil => {  () } ,
        Lists::Node::Cons(r, rest) => {
          let (hit, next_used) = KernelClaim::sorted_pop(used, i);
          match hit {
            1 => {  KernelClaim::assert_not_block_ref(r) } ,
            _ => {  () } ,
          };
          assert_used_not_block(rest, next_used, i + 1) } ,
      }
    }
⟧

def assert_inner_refs_safe := aiur_fn⟦
  fn assert_inner_refs_safe(rc: KernelRoles::RoleCtx, refs: Lists::List<Bytes::AddressRef>,
                            used: Lists::List<Field>) -> () {
      KernelClaim::assert_safe_used_refs(rc, refs, used, 0, RBTreeMap::RBTreeMap::Nil);
      assert_used_not_block(refs, used, 0);
      assert_used_in_order(rc, refs, used, 0)
    }
⟧

def assert_used_in_order := aiur_fn⟦
  fn assert_used_in_order(rc: KernelRoles::RoleCtx, refs: Lists::List<Bytes::AddressRef>,
                          used: Lists::List<Field>, i: Field) -> () {
      match (*(refs)) {
        Lists::Node::Nil => {  () } ,
        Lists::Node::Cons(r, rest) => {
          let (hit, next_used) = KernelClaim::sorted_pop(used, i);
          match hit {
            1 => {  KernelRoles::assert_in_order(rc, r) } ,
            _ => {  () } ,
          };
          assert_used_in_order(rc, rest, next_used, i + 1) } ,
      }
    }
⟧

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

def block_elim := aiur_fn⟦
  fn block_elim(rc: KernelRoles::RoleCtx, type_addrs: Lists::List<Bytes::AddressRef>) -> (Field, Field) {
      let Lists::Node::Cons(t0, rest) = (*(type_addrs));
      match (*(Ingress::get_ci(t0))) {
        KernelTypes::KConstantInfo::Induct(nl, ty, np, ni, _, _, _, _) => {
          let lvl = KernelCheck::get_result_sort_level(rc, ty, np + ni, (&(Lists::Node::Nil)));
          peers_agree(rc, type_addrs, nl, lvl);
          (nl, KernelLevels::level_is_not_zero(lvl)) } ,
      }
    }
⟧

def check_modeled_pos_aug := aiur_fn⟦
  fn check_modeled_pos_aug(rc: KernelRoles::RoleCtx, dom: KernelTypes::KExpr,
                           blocks: Lists::List<Bytes::AddressRef>,
                           types: Lists::List<KernelTypes::KExpr>,
                           np: Field,
                           classes: Lists::List<(Bytes::AddressRef, Field, Lists::List<KernelTypes::KExpr>, Lists::List<KernelTypes::KLevel>)>) -> Field {
      match KernelCheck::expr_mentions_block(dom, blocks) {
        0 => { 0 } ,
        _ => {
          let w = KernelWhnf::whnf(rc, dom, types);
          match KernelCheck::expr_mentions_block(w, blocks) {
            0 => { 0 } ,
            _ => {
              match (*(w)) {
                KernelTypes::KExprNode::Forall(idom, ibody, _) => {
                  assert_eq!(KernelCheck::expr_mentions_block(idom, blocks), 0,
                    "modeled strict positivity: block occurs left of an arrow");
                  check_modeled_pos_aug(rc, ibody, blocks,
                    (&(Lists::Node::Cons(idom, types))), np, classes) } ,
                _ => {
                  match KernelTypes::collect_spine(w) {
                    (head, args) => {
                      match (*(head)) {
                        KernelTypes::KExprNode::Const(caddr, us) => {
                          match (*(Ingress::get_ci(caddr))) {
                            KernelTypes::KConstantInfo::Induct(_, _, cnp, _, _, _, cblk, _) => {
                              match KernelCheck::addr_list_contains(blocks, cblk) {
                                1 => {
                                  -- The context includes parameters, earlier fields and
                                  -- binders of the recursive field's telescope.
                                  KernelCheck::check_valid_ind_app(caddr, us, args, blocks,
                                    Lists::length(types));
                                  1 } ,
                                _ => {
                                  assert_eq!(UInt32::less_than_fields(Lists::length(args), cnp), 0,
                                    "modeled strict positivity: under-applied nested container");
                                  assert_eq!(KernelCheck::list_any_mentions_block(Lists::drop(args, cnp), blocks), 0,
                                    "modeled strict positivity: block occurs in nested container index");
                                  let cparams = occ_params_lower(Lists::take(args, cnp), Lists::length(types) - np);
                                  assert_eq!(aux_entry_in(classes, caddr, cparams, us), 1,
                                    "modeled strict positivity: nested container occurrence not in auxiliary classes");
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
                              blocks: Lists::List<Bytes::AddressRef>,
                              types: Lists::List<KernelTypes::KExpr>,
                              np: Field,
                              classes: Lists::List<(Bytes::AddressRef, Field, Lists::List<KernelTypes::KExpr>, Lists::List<KernelTypes::KLevel>)>) -> () {
      match (*(ty)) {
        KernelTypes::KExprNode::Forall(dom, body, _) => {
          let non_ord = check_modeled_pos_aug(rc, dom, blocks, types, np, classes);
          match non_ord {
            0 => { () } ,
            _ => {
              assert_eq!(KernelSubst::expr_has_bvar_at(body, 0), 0,
                "modeled strict positivity: a later field or result mentions a recursive field");
              () } ,
          };
          check_modeled_pos_fields(rc, body, blocks,
            (&(Lists::Node::Cons(dom, types))), np, classes) } ,
        KernelTypes::KExprNode::Let(_, v, b) => {
          check_modeled_pos_fields(rc, KernelSubst::expr_inst1(b, v, 0), blocks, types, np, classes) } ,
        _ => {  () } ,
      }
    }
⟧

def check_modeled_positivity := aiur_fn⟦
  fn check_modeled_positivity(rc: KernelRoles::RoleCtx, ctor_ty: KernelTypes::KExpr,
                              n_params: Field, block_addr: Bytes::AddressRef) -> () {
      let blocks = (&(Lists::Node::Cons(block_addr, (&(Lists::Node::Nil)))));
      let classes = reconstruct_flat(block_addr, 0);
      let (body, ptypes) = KernelCheck::peel_n_foralls_with_types(ctor_ty, n_params,
        (&(Lists::Node::Nil)));
      assert_eq!(KernelCheck::list_any_mentions_block(ptypes, blocks), 0,
        "modeled constructor parameter domain mentions block");
      check_modeled_pos_fields(rc, body, blocks, ptypes, n_params, classes)
    }
⟧

def check_uniform_occs := aiur_fn⟦
  fn check_uniform_occs(e: KernelTypes::KExpr, members: Lists::List<Bytes::AddressRef>,
                        nl: Field, np: Field, depth: Field, args: Lists::List<KernelTypes::KExpr>) -> () {
      match (*(e)) {
        KernelTypes::KExprNode::BVar(_) => {  () } ,
        KernelTypes::KExprNode::Srt(_) => {  () } ,
        KernelTypes::KExprNode::Lit(_) => {  () } ,
        KernelTypes::KExprNode::Const(addr, us) => {
          match KernelCheck::addr_list_contains(members, addr) {
            0 => {  () } ,
            _ => {
              assert_eq!(UInt32::less_than_fields(depth, np), 0,
                "modeled occurrence: too few enclosing binders for the parameters");
              KernelCheck::assert_lvls_are_params(us, nl, 0);
              KernelCheck::assert_occ_param_bvars(args, np, depth, 0) } ,
          } } ,
        KernelTypes::KExprNode::App(f, a) => {
          check_uniform_occs(f, members, nl, np, depth, (&(Lists::Node::Cons(a, args))));
          check_uniform_occs(a, members, nl, np, depth, (&(Lists::Node::Nil))) } ,
        KernelTypes::KExprNode::Lam(t, b, _) => {
          check_uniform_occs(t, members, nl, np, depth, (&(Lists::Node::Nil)));
          check_uniform_occs(b, members, nl, np, depth + 1, (&(Lists::Node::Nil))) } ,
        KernelTypes::KExprNode::Forall(t, b, _) => {
          check_uniform_occs(t, members, nl, np, depth, (&(Lists::Node::Nil)));
          check_uniform_occs(b, members, nl, np, depth + 1, (&(Lists::Node::Nil))) } ,
        KernelTypes::KExprNode::Let(t, v, b) => {
          check_uniform_occs(t, members, nl, np, depth, (&(Lists::Node::Nil)));
          check_uniform_occs(v, members, nl, np, depth, (&(Lists::Node::Nil)));
          check_uniform_occs(b, members, nl, np, depth + 1, (&(Lists::Node::Nil))) } ,
        KernelTypes::KExprNode::Proj(_, _, x) => {
          check_uniform_occs(x, members, nl, np, depth, (&(Lists::Node::Nil))) } ,
      }
    }
⟧

def check_modeled_ctor_guards := aiur_fn⟦
  fn check_modeled_ctor_guards(rc: KernelRoles::RoleCtx, block_addr: Bytes::AddressRef,
                               ind_idx: Field, nctors: Field, cidx: Field,
                               members: Lists::List<Bytes::AddressRef>, nl: Field,
                               np: Field, ind_ty: KernelTypes::KExpr,
                               lvl0: KernelTypes::KLevel, is_unsafe: Field) -> () {
      match nctors - cidx {
        0 => {  () } ,
        _ => {
          match (*(Ingress::get_ci_cprj(block_addr, ind_idx, cidx))) {
            KernelTypes::KConstantInfo::Ctor(_, cty, _, _, _, _, _, _) => {
              check_uniform_occs(cty, members, nl, np, 0, (&(Lists::Node::Nil)));
              KernelCheck::check_param_agreement(rc, ind_ty, cty, np);
              KernelCheck::check_field_universes(rc, cty, np, lvl0);
              match is_unsafe {
                0 => {  check_modeled_positivity(rc, cty, np, block_addr) } ,
                _ => {  () } ,
              };
              check_modeled_ctor_guards(rc, block_addr, ind_idx, nctors, cidx + 1,
                members, nl, np, ind_ty, lvl0, is_unsafe) } ,
          } } ,
      }
    }
⟧

def peers_agree := aiur_fn⟦
  fn peers_agree(rc: KernelRoles::RoleCtx, type_addrs: Lists::List<Bytes::AddressRef>,
                 nl0: Field, lvl0: KernelTypes::KLevel) -> () {
      peers_agree_go(rc, type_addrs, type_addrs, nl0, lvl0)
    }
⟧

def peers_agree_go := aiur_fn⟦
  fn peers_agree_go(rc: KernelRoles::RoleCtx, members: Lists::List<Bytes::AddressRef>,
                    todo: Lists::List<Bytes::AddressRef>, nl0: Field, lvl0: KernelTypes::KLevel) -> () {
      match (*(todo)) {
        Lists::Node::Nil => {  () } ,
        Lists::Node::Cons(t, rest) => {
          match (*(Ingress::get_ci(t))) {
            KernelTypes::KConstantInfo::Induct(nl, ty, np, ni, nctors, is_unsafe, mblk, iidx) => {
              assert_eq!(nl, nl0, "modeled block: types disagree on the universe-parameter count");
              -- block_nparams fixes the count. Compare each peer's domains with
              -- the first member, even if no constructor refers to the peer.
              match np {
                0 => {  () } ,
                _ => {
                  match iidx {
                    0 => {  () } ,
                    _ => {
                      let KernelTypes::KConstantInfo::Induct(_, first_ty, _, _, _, _, _, _) =
                        (*(Ingress::get_ci_iprj(mblk, 0)));
                      KernelCheck::check_param_agreement(rc, first_ty, ty, np) } ,
                  } } ,
              };
              let lvl = KernelCheck::get_result_sort_level(rc, ty, np + ni, (&(Lists::Node::Nil)));
              assert_eq!(KernelLevels::level_equal(lvl, lvl0), 1,
                "modeled block: types land in different universes");
              check_modeled_ctor_guards(rc, mblk, iidx, nctors, 0, members, nl0, np, ty, lvl0, is_unsafe);
              peers_agree_go(rc, members, rest, nl0, lvl0) } ,
          } } ,
      }
    }
⟧

def check_nested_aux := aiur_fn⟦
  fn check_nested_aux(block: Bytes::AddressRef,
                      flat: Lists::List<(Bytes::AddressRef, Field, Lists::List<KernelTypes::KExpr>, Lists::List<KernelTypes::KLevel>)>,
                      univ_offset: Field)
        -> Lists::List<(Bytes::AddressRef, Field, Lists::List<KernelTypes::KExpr>, Lists::List<KernelTypes::KLevel>)> {
      let derived = reconstruct_flat(block, univ_offset);
      assert_eq!(aux_count(derived), aux_count(flat),
        "modeled recursor family: its auxiliary members are not the constructors' nested occurrences");
      assert_eq!(aux_all_in(derived, flat), 1,
        "modeled recursor family: its auxiliary members are not the constructors' nested occurrences");
      derived
    }
⟧

def reconstruct_flat := aiur_fn⟦
  inline fn reconstruct_flat(block: Bytes::AddressRef, univ_offset: Field)
        -> Lists::List<(Bytes::AddressRef, Field, Lists::List<KernelTypes::KExpr>, Lists::List<KernelTypes::KLevel>)> {
      let originals = KernelCheck::build_flat_originals(block, univ_offset);
      nested_walk(block, originals, 0)
    }
⟧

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

def proj_allowed_at := aiur_fn⟦
  fn proj_allowed_at(block: Bytes::AddressRef, ind_idx: Field) -> Field {
      match block_is_modeled(block) {
        0 => {  1 } ,
        _ => {  modeled_proj_eligible(block, ind_idx) } ,
      }
    }
⟧

  -- A reverse lookup yields only a candidate address. No data enters
  -- through that lookup until the ordinary record is authenticated.

def family_locator := aiur_fn⟦
  fn family_locator(block: Bytes::AddressRef) -> Bytes::AddressRef {
      let candidate = hint::<[Field; 32]>("ixvm.io.family", Blake3::address_to_fields((*(block))));
      (&(Blake3::address_from_fields(candidate)))
    }
⟧

def check_modeled_block := aiur_fn⟦
  fn check_modeled_block(rc: KernelRoles::RoleCtx, block: Bytes::AddressRef) -> () {
      check_family(rc, block, family_locator(block))
    }
⟧

  -- Locate the original block through each recursor's first motive.
  -- An auxiliary recursor's major premise can name another block.

def check_family := aiur_fn⟦
  fn check_family(rc: KernelRoles::RoleCtx, block: Bytes::AddressRef, rec_block: Bytes::AddressRef) -> () {
      let clean = KernelRoles::role_ctx_without_axioms(rc);
      KernelRoles::assert_in_order(clean, rec_block);
      let Ixon::Constant::Mk(Ixon::ConstantInfo::Muts(members), _, _, _, _) =
        Ingress::load_verified_constant(block);
      let n_types = Lists::length(members);
      assert_eq!(muts_indc_count(members), n_types, "family contains a non-inductive member");
      let np = block_nparams(members);
      let originals = Ingress::build_recur_addrs(members, block);
      assert_no_type_role(clean, originals);
      let (bnl, off) = block_elim(clean, originals);
      check_originals(clean, block, originals, np, bnl, 0);
      let recs = family_recs(rec_block);
      let candidate = KernelCheck::build_flat_block(rec_block, block, off);
      let flat = check_nested_aux(block, candidate, off);
      let n = Lists::length(flat);
      assert_eq!(UInt32::less_than_fields(1, n), 1, "a nested or mutual family requires multiple motives");
      assert_eq!(Lists::length(recs), n, "missing or extra recursor in family");
      assert_no_role(clean, recs);
      let KernelTypes::KConstantInfo::Induct(_, first, _, ni0, _, _, _, _) =
        (*(Ingress::get_ci_iprj(block, 0)));
      let block_level = KernelCheck::get_result_sort_level(clean, first, np + ni0, (&(Lists::Node::Nil)));
      let (_, params) = KernelCheck::peel_n_foralls_with_types(first, np, (&(Lists::Node::Nil)));
      let classes = match off {
        0 => { flat } ,
        _ => { reconstruct_flat(block, 0) } ,
      };
      assert_eq!(Lists::length(classes), n, "different class counts at recursor levels");
      check_auxiliary_classes(clean, block, params, block_level, classes);
      check_family_refs(clean, block, rec_block);
      let own = KernelCheck::build_flat_own_params(flat);
      check_generated_recs(clean, block, rec_block, originals, flat, own, recs, recs, n, np, bnl, off, 0, 0)
    }
⟧

def check_originals := aiur_fn⟦
  fn check_originals(rc: KernelRoles::RoleCtx, block: Bytes::AddressRef,
                     addrs: Lists::List<Bytes::AddressRef>, np: Field, nl: Field, i: Field) -> () {
      match (*(addrs)) {
        Lists::Node::Nil => { () } ,
        Lists::Node::Cons(addr, rest) => {
          let KernelTypes::KConstantInfo::Induct(lvls, ty, params, ni, nc, uns, owner, idx) =
            (*(Ingress::get_ci(addr)));
          assert_eq!(uns, 0, "unsafe inductive");
          assert_eq!(Bytes::address_eq(owner, block), 1, "wrong inductive owner");
          assert_eq!(idx, i, "wrong inductive slot");
          assert_eq!(lvls, nl, "inductive level count differs");
          assert_eq!(params, np, "inductive parameter count differs");
          assert_eq!(KernelCheck::former_is_tele(ty, np + ni), 1, "non-telescope inductive former_ty");
          KernelCheck::validate_expr_well_scoped(ty, 0, nl);
          KernelCheck::assert_safety(0, ty);
          KernelInfer::k_ensure_sort(rc, ty, (&(Lists::Node::Nil)));
          assert_eq!(KernelCheck::expr_mentions_block(ty,
            (&(Lists::Node::Cons(block, (&(Lists::Node::Nil)))))), 0, "recursive inductive former_ty");
          KernelCheck::check_modeled_ctors(rc, np, ni, nc, nl, block, i, 0, 0);
          match modeled_proj_eligible(block, i) {
            0 => { () } ,
            _ => {
              let KernelTypes::KConstantInfo::Ctor(_, cty, _, _, _, _, fields, _) =
                (*(Ingress::get_ci_cprj(block, i, 0)));
              let (after, ctx) = KernelCheck::peel_n_foralls_with_types(cty, np, (&(Lists::Node::Nil)));
              let head = (&(KernelTypes::KExprNode::Const(addr,
                KernelCheck::build_param_lvls_range(0, nl, 0))));
              let subject = KernelCheck::build_apply_bvars_decreasing(head, np, np - 1, 0);
              check_projection_fields(rc, block, i, addr, KernelSubst::expr_lift(after, 1, 0),
                (&(Lists::Node::Cons(subject, ctx))), fields, 0) } ,
          };
          check_originals(rc, block, rest, np, nl, i + 1) } ,
      }
    }
⟧

  -- At each field the constructor telescope is specialized by the
  -- preceding projections of the same is_local structure value.

def check_projection_fields := aiur_fn⟦
  fn check_projection_fields(rc: KernelRoles::RoleCtx, block: Bytes::AddressRef, idx: Field,
                             addr: Bytes::AddressRef, after: KernelTypes::KExpr,
                             ctx: Lists::List<KernelTypes::KExpr>, fields: Field, i: Field) -> () {
      match fields - i {
        0 => { () } ,
        _ => {
          let self_var = (&(KernelTypes::KExprNode::BVar(0)));
          let domain = KernelInfer::peel_field_loop(after, i, 0, addr, self_var);
          KernelInfer::proj_guard(rc, block, idx, i);
          KernelInfer::k_ensure_sort(rc, domain, ctx);
          check_projection_fields(rc, block, idx, addr, after, ctx, fields, i + 1) } ,
      }
    }
⟧

  -- Validate external container fields after applying the occurrence's
  -- actual levels and parameters in the original block's context.

def check_auxiliary_classes := aiur_fn⟦
  fn check_auxiliary_classes(rc: KernelRoles::RoleCtx, block: Bytes::AddressRef,
                             params: Lists::List<KernelTypes::KExpr>,
                             block_level: KernelTypes::KLevel,
                             entries: Lists::List<(Bytes::AddressRef, Field, Lists::List<KernelTypes::KExpr>, Lists::List<KernelTypes::KLevel>)>) -> () {
      match (*(entries)) {
        Lists::Node::Nil => { () } ,
        Lists::Node::Cons(entry, rest) => {
          let (addr, aux, args, levels) = entry;
          match aux {
            0 => { () } ,
            _ => {
              let KernelTypes::KConstantInfo::Induct(nl, former_ty, np, ni, nc, uns, owner, slot) =
                (*(Ingress::get_ci(addr)));
              assert_eq!(uns, 0, "unsafe container");
              assert_eq!(Lists::length(levels), nl, "auxiliary level count");
              assert_eq!(Lists::length(args), np, "auxiliary parameter count");
              assert_eq!(KernelCheck::former_is_tele(former_ty, np + ni), 1, "non-telescope auxiliary former_ty");
              let former = inst_ctor_params(KernelLevels::expr_inst_levels(former_ty, levels), args);
              assert_eq!(KernelCheck::expr_mentions_block(former, (&(Lists::Node::Cons(block, (&(Lists::Node::Nil)))))), 0, "auxiliary container index mentions block");
              KernelInfer::k_ensure_sort(rc, former, params);
              let level = KernelCheck::get_result_sort_level(rc, former, ni, params);
              assert_eq!(KernelLevels::level_equal(level, block_level), 1, "auxiliary container sort differs");
              check_auxiliary_ctors(rc, block, params, args, levels, level, owner, slot, nc, 0) } ,
          };
          check_auxiliary_classes(rc, block, params, block_level, rest) } ,
      }
    }
⟧

def check_auxiliary_ctors := aiur_fn⟦
  fn check_auxiliary_ctors(rc: KernelRoles::RoleCtx, block: Bytes::AddressRef,
                           params: Lists::List<KernelTypes::KExpr>, args: Lists::List<KernelTypes::KExpr>,
                           levels: Lists::List<KernelTypes::KLevel>, level: KernelTypes::KLevel,
                           owner: Bytes::AddressRef, slot: Field, count: Field, j: Field) -> () {
      match count - j {
        0 => { () } ,
        _ => {
          let KernelTypes::KConstantInfo::Ctor(_, cty, _, _, idx, _, _, uns) =
            (*(Ingress::get_ci_cprj(owner, slot, j)));
          assert_eq!(uns, 0, "unsafe auxiliary constructor");
          assert_eq!(idx, j, "auxiliary constructor index differs");
          let body = inst_ctor_params(KernelLevels::expr_inst_levels(cty, levels), args);
          KernelInfer::k_ensure_sort(rc, body, params);
          let classes = reconstruct_flat(block, 0);
          check_modeled_pos_fields(rc, body, (&(Lists::Node::Cons(block, (&(Lists::Node::Nil))))),
            params, Lists::length(params), classes);
          match (*(level)) {
            KernelTypes::KLevelNode::Zero => { () } ,
            _ => { KernelCheck::check_field_universes_inner(rc, body, level, params) } ,
          };
          check_auxiliary_ctors(rc, block, params, args, levels, level, owner, slot, count, j + 1) } ,
      }
    }
⟧

def check_generated_header := aiur_fn⟦
  inline fn check_generated_header(rc: KernelRoles::RoleCtx, block: Bytes::AddressRef,
                                    rec_block: Bytes::AddressRef, originals: Lists::List<Bytes::AddressRef>,
                                    family: Lists::List<Bytes::AddressRef>, addr: Bytes::AddressRef,
                                    count: Field, np: Field, bnl: Field, off: Field, k: Field,
                                    ci: KernelTypes::KConstantInfo) -> () {
      let KernelTypes::KConstantInfo::Rec(nl, ty, rp, ni, nmot, nmin, rules, kbit, uns, owner, slot) = ci;
      assert_eq!(Bytes::address_eq(rec_block, owner), 1, "recursor belongs to another family");
      assert_eq!(k, slot, "recursor in the wrong slot");
      assert_eq!(Bytes::address_eq(rec_family_block(addr), block), 1, "recursor targets another block");
      assert_eq!(uns, 0, "unsafe recursor");
      assert_eq!(kbit, 0, "mutual or nested recursor declares K");
      assert_eq!(nl, bnl + off, "recursor level count differs");
      assert_eq!(rp, np, "recursor parameter count differs");
      assert_eq!(nmot, count, "recursor motive count differs");
      check_rec_motive(ty, np + nmot + nmin + ni + 1, np + k);
      check_carriers(ty, np, originals);
      KernelCheck::validate_expr_well_scoped(ty, 0, nl);
      assert_eq!(expr_mentions_addrs(ty, family), 0, "recursor former_ty mentions its family");
      KernelInfer::k_ensure_sort(rc, ty, (&(Lists::Node::Nil)));
      KernelCheck::assert_safety(0, ty);
      KernelCheck::assert_safety_rules(0, rules);
      KernelCheck::check_rec_header_lets(ty, np, nmot, nmin, ni);
      ()
    }
⟧

def check_generated_major := aiur_fn⟦
  inline fn check_generated_major(ty: KernelTypes::KExpr, np: Field, nmot: Field, nmin: Field,
                                   ni: Field, expected: Bytes::AddressRef, aux: Field,
                                   args: Lists::List<KernelTypes::KExpr>,
                                   levels: Lists::List<KernelTypes::KLevel>) -> () {
      let (target, actual_levels, pins) = rec_major_pins(ty, np + nmot + nmin, ni);
      assert_eq!(Bytes::address_eq(target, expected), 1, "major premise in wrong class");
      assert_eq!(KernelCheck::level_list_struct_eq(actual_levels, levels), 1,
        "major premise levels differ");
      let lowered = lower_pins(pins, nmot + nmin);
      match aux {
        0 => { KernelCheck::assert_first_args_are_param_bvars(lowered, np, 0, 0) } ,
        _ => {
          assert_eq!(KernelCheck::spec_params_zeta_eq(args, lowered), 1,
            "major premise parameters differ");
          () } ,
      };
      ()
    }
⟧

def check_generated_recs := aiur_fn⟦
  fn check_generated_recs(rc: KernelRoles::RoleCtx, block: Bytes::AddressRef,
                          rec_block: Bytes::AddressRef, originals: Lists::List<Bytes::AddressRef>,
                          flat: Lists::List<(Bytes::AddressRef, Field, Lists::List<KernelTypes::KExpr>, Lists::List<KernelTypes::KLevel>)>, own: Lists::List<Field>, family: Lists::List<Bytes::AddressRef>,
                          todo: Lists::List<Bytes::AddressRef>, count: Field, np: Field,
                          bnl: Field, off: Field, k: Field, form: Field) -> () {
      match (*(todo)) {
        Lists::Node::Nil => {
          assert_eq!(k, count, "incomplete generated family");
          () } ,
        Lists::Node::Cons(addr, rest) => {
          let ci = (*(Ingress::get_ci(addr)));
          let KernelTypes::KConstantInfo::Rec(nl, ty, _, ni, nmot, nmin, rules, _, _, _, _) = ci;
          check_generated_header(rc, block, rec_block, originals, family, addr, count, np, bnl, off, k, ci);
          let (expected, aux, args, levels) = Lists::lookup(flat, k);
          check_generated_major(ty, np, nmot, nmin, ni, expected, aux, args, levels);
          let KernelTypes::KConstantInfo::Induct(pnl, pty, _, pni, nc, _, pblk, pidx) =
            (*(Ingress::get_ci(expected)));
          let elim_level = match off {
            1 => { (&(KernelTypes::KLevelNode::Param(0))) } ,
            _ => { (&(KernelTypes::KLevelNode::Zero)) } ,
          };
          let next = KernelCheck::canonical_rules_at_pos(rc, flat, k, nc, pblk, pidx,
            np, nmot, nmin, KernelCheck::build_rec_lvls_list(nl, 0), family, own, rules,
            ty, pty, pnl, pni, elim_level, off, form);
          check_generated_recs(rc, block, rec_block, originals, flat, own, family, rest,
            count, np, bnl, off, k + 1, next) } ,
      }
    }
⟧

  -- A member of the current block is already checked in this invocation.
  -- All other used references are checked by the ordinary transitive walk.

def check_family_refs := aiur_fn⟦
  fn check_family_refs(rc: KernelRoles::RoleCtx, block: Bytes::AddressRef, rec_addr: Bytes::AddressRef) -> () {
      let c = Ingress::load_verified_constant(rec_addr);
      let Ixon::Constant::Mk(_, _, refs, _, _) = c;
      let used = KernelClaim::const_idxs_of(c);
      assert_inner_refs_safe(rc, refs, used);
      check_family_refs_from(rc, block, refs, used, 0)
    }
⟧

def check_family_refs_from := aiur_fn⟦
  fn check_family_refs_from(rc: KernelRoles::RoleCtx, block: Bytes::AddressRef,
                            refs: Lists::List<Bytes::AddressRef>, used: Lists::List<Field>, i: Field) -> () {
      match (*(refs)) {
        Lists::Node::Nil => { () } ,
        Lists::Node::Cons(a, rest) => {
          let (hit, pending) = KernelClaim::sorted_pop(used, i);
          match hit {
            1 => {
              KernelRoles::assert_ref_allowed(rc, a);
              let c = Ingress::load_verified_constant(a);
              let Ixon::Constant::Mk(info, _, _, _, _) = c;
              let is_local = match info {
                Ixon::ConstantInfo::IPrj(_) => { Bytes::address_eq(projection_block(c), block) } ,
                Ixon::ConstantInfo::CPrj(_) => { Bytes::address_eq(projection_block(c), block) } ,
                _ => { 0 } ,
              };
              match is_local {
                1 => { Ingress::get_ci(a); () } ,
                _ => {
                  match KernelRoles::walk_covered(rc, a) {
                    0 => { KernelClaim::run_check_transitive(KernelRoles::walk_ctx(rc, a), a) } ,
                    _ => { () } ,
                  } } ,
              } } ,
            _ => { () } ,
          };
          check_family_refs_from(rc, block, rest, pending, i + 1) } ,
      }
    }
⟧

end

end IxVM_A

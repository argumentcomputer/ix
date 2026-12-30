import Aiur.Modules.Function

/-! # IxVM module `KernelLevels`

Universe levels: normalization, comparison and instantiation.

Named Aiur declarations, elaborated together by `IxVM_A.Program`. -/

namespace IxVM_A

aiur_module KernelLevels where

aiur_decls⟦
module KernelLevels {
  enum NLVar {
      Mk(Field, Field)
    }

  enum NLEntry {
      Mk(Lists::List<Field>, Field, Lists::List<&NLVar>)
    }
}
⟧

def level_is_not_zero := aiur_fn⟦
  fn level_is_not_zero(l: KernelTypes::KLevel) -> Field {
      match (*(l)) {
        KernelTypes::KLevelNode::Zero => {  0 } ,
        KernelTypes::KLevelNode::Param(_) => {  0 } ,
        KernelTypes::KLevelNode::Succ(_) => {  1 } ,
        KernelTypes::KLevelNode::Max(a, b) => {  match (level_is_not_zero(a), level_is_not_zero(b)) {
          (0, 0) => {  0 } ,
          _ => {  1 } ,
        } } ,
        KernelTypes::KLevelNode::IMax(_, b) => {  level_is_not_zero(b) } ,
      }
    }
⟧

  -- The zero-ness datum of a level (IxCK's `Level.zeronessOf`), as the pair
  -- (1, []) for `never`, or (0, ps) for `ifAllZero ps` with `ps` strictly ascending:
  -- the level is zero exactly when every parameter in `ps` is. Canonical, so two
  -- levels have the same zero-ness exactly when their pairs are equal.

def zero_set := aiur_fn⟦
  fn zero_set(l: KernelTypes::KLevel) -> (Field, Lists::List<Field>) {
      match (*(l)) {
        KernelTypes::KLevelNode::Zero => {  (0, (&(Lists::Node::Nil))) } ,
        KernelTypes::KLevelNode::Succ(_) => {  (1, (&(Lists::Node::Nil))) } ,
        KernelTypes::KLevelNode::Param(i) => {  (0, (&(Lists::Node::Cons(i, (&(Lists::Node::Nil)))))) } ,
        KernelTypes::KLevelNode::Max(a, b) => {
          let (na, sa) = zero_set(a);
          match na {
            1 => {  (1, (&(Lists::Node::Nil))) } ,
            _ => {
              let (nb, sb) = zero_set(b);
              match nb {
                1 => {  (1, (&(Lists::Node::Nil))) } ,
                _ => {  (0, glist_union(sa, sb)) } ,
              } } ,
          } } ,
        KernelTypes::KLevelNode::IMax(_, b) => {  zero_set(b) } ,
      }
    }
⟧

  -- The ascending union of two strictly ascending lists.

def glist_union := aiur_fn⟦
  fn glist_union(xs: Lists::List<Field>, ys: Lists::List<Field>) -> Lists::List<Field> {
      match (*(xs)) {
        Lists::Node::Nil => {  ys } ,
        Lists::Node::Cons(x, rest) => {
          let (_ins, ys2) = glist_ordered_insert(x, ys);
          glist_union(rest, ys2) } ,
      }
    }
⟧

  -- Whether two binder data agree (the kernel's `m₁.pw = m₂.pw`): equal zero sets.

def pw_eq_ne := aiur_fn⟦
  fn pw_eq_ne(a: KernelTypes::KLevel, b: KernelTypes::KLevel) -> Field {
      let (na, sa) = zero_set(a);
      let (nb, sb) = zero_set(b);
      match na - nb {
        0 => {
          match na {
            1 => {  1 } ,
            _ => {  Fields::is_zero(glist_cmp(sa, sb)) } ,
          } } ,
        _ => {  0 } ,
      }
    }
⟧

def pw_eq := aiur_fn⟦
  fn pw_eq(a: KernelTypes::KLevel, b: KernelTypes::KLevel) -> Field {
      match ptr_eq(a, b) {
        1 => {  1 } ,
        _ => {  pw_eq_ne(a, b) } ,
      }
    }
⟧

def level_eq := aiur_fn⟦
  fn level_eq(a: KernelTypes::KLevel, b: KernelTypes::KLevel) -> Field {
      match (*(a)) {
        KernelTypes::KLevelNode::Zero => {
          match (*(b)) {
            KernelTypes::KLevelNode::Zero => {  1 } ,
            _ => {  0 } ,
          } } ,
        KernelTypes::KLevelNode::Succ(a1) => {
          match (*(b)) {
            KernelTypes::KLevelNode::Succ(b1) => {  level_eq(a1, b1) } ,
            _ => {  0 } ,
          } } ,
        KernelTypes::KLevelNode::Max(a1, a2) => {
          match (*(b)) {
            KernelTypes::KLevelNode::Max(b1, b2) => {  level_eq(a1, b1) * level_eq(a2, b2) } ,
            _ => {  0 } ,
          } } ,
        KernelTypes::KLevelNode::IMax(a1, a2) => {
          match (*(b)) {
            KernelTypes::KLevelNode::IMax(b1, b2) => {  level_eq(a1, b1) * level_eq(a2, b2) } ,
            _ => {  0 } ,
          } } ,
        KernelTypes::KLevelNode::Param(i) => {
          match (*(b)) {
            KernelTypes::KLevelNode::Param(j) => {  Fields::is_zero(i - j) } ,
            _ => {  0 } ,
          } } ,
      }
    }
⟧

def glist_cmp := aiur_fn⟦
  fn glist_cmp(a: Lists::List<Field>, b: Lists::List<Field>) -> Field {
      match (*(a)) {
        Lists::Node::Nil => {
          match (*(b)) {
            Lists::Node::Nil => {  0 } ,
            Lists::Node::Cons(_, _) => {  1 } ,
          } } ,
        Lists::Node::Cons(x, ar) => {
          match (*(b)) {
            Lists::Node::Nil => {  2 } ,
            Lists::Node::Cons(y, br) => {
              match UInt32::less_than_fields(x, y) {
                1 => {  1 } ,
                0 => {
                  match UInt32::less_than_fields(y, x) {
                    1 => {  2 } ,
                    0 => {  glist_cmp(ar, br) } ,
                  } } ,
              } } ,
          } } ,
      }
    }
⟧

def glist_subset := aiur_fn⟦
  fn glist_subset(xs: Lists::List<Field>, ys: Lists::List<Field>) -> Field {
      match (*(xs)) {
        Lists::Node::Nil => {  1 } ,
        Lists::Node::Cons(x, xr) => {
          match (*(ys)) {
            Lists::Node::Nil => {  0 } ,
            Lists::Node::Cons(y, yr) => {
              match UInt32::less_than_fields(x, y) {
                1 => {  0 } ,
                0 => {
                  match UInt32::less_than_fields(y, x) {
                    1 => {  glist_subset(xs, yr) } ,
                    0 => {  glist_subset(xr, yr) } ,
                  } } ,
              } } ,
          } } ,
      }
    }
⟧

def glist_eq_len := aiur_fn⟦
  fn glist_eq_len(a: Lists::List<Field>, b: Lists::List<Field>) -> Field {
      match (*(a)) {
        Lists::Node::Nil => {
          match (*(b)) {
            Lists::Node::Nil => {  1 } ,
            Lists::Node::Cons(_, _) => {  0 } ,
          } } ,
        Lists::Node::Cons(_, ar) => {
          match (*(b)) {
            Lists::Node::Nil => {  0 } ,
            Lists::Node::Cons(_, br) => {  glist_eq_len(ar, br) } ,
          } } ,
      }
    }
⟧

def glist_ordered_insert := aiur_fn⟦
  fn glist_ordered_insert(x: Field, l: Lists::List<Field>) -> (Field, Lists::List<Field>) {
      match (*(l)) {
        Lists::Node::Nil => {  (1, (&(Lists::Node::Cons(x, (&(Lists::Node::Nil)))))) } ,
        Lists::Node::Cons(h, r) => {
          match UInt32::less_than_fields(x, h) {
            1 => {  (1, (&(Lists::Node::Cons(x, l)))) } ,
            0 => {
              match UInt32::less_than_fields(h, x) {
                0 => {  (0, l) } ,
                1 => {
                  match glist_ordered_insert(x, r) {
                    (f, r2) => {  (f, (&(Lists::Node::Cons(h, r2)))) } ,
                  } } ,
              } } ,
          } } ,
      }
    }
⟧

def nlvars_add := aiur_fn⟦
  fn nlvars_add(vars: Lists::List<&NLVar>, idx: Field, k: Field) -> Lists::List<&NLVar> {
      match (*(vars)) {
        Lists::Node::Nil => {
          (&(Lists::Node::Cons((&(NLVar::Mk(idx, k))), (&(Lists::Node::Nil))))) } ,
        Lists::Node::Cons(v, rest) => {
          match (*(v)) {
            NLVar::Mk(vi, vo) => {
              match UInt32::less_than_fields(idx, vi) {
                1 => {  (&(Lists::Node::Cons((&(NLVar::Mk(idx, k))), vars))) } ,
                0 => {
                  match UInt32::less_than_fields(vi, idx) {
                    1 => {  (&(Lists::Node::Cons(v, nlvars_add(rest, idx, k)))) } ,
                    0 => {
                      match UInt32::less_than_fields(vo, k) {
                        1 => {  (&(Lists::Node::Cons((&(NLVar::Mk(vi, k))), rest))) } ,
                        0 => {  vars } ,
                      } } ,
                  } } ,
              } } ,
          } } ,
      }
    }
⟧

def nlvars_eq := aiur_fn⟦
  fn nlvars_eq(a: Lists::List<&NLVar>, b: Lists::List<&NLVar>) -> Field {
      match (*(a)) {
        Lists::Node::Nil => {
          match (*(b)) {
            Lists::Node::Nil => {  1 } ,
            Lists::Node::Cons(_, _) => {  0 } ,
          } } ,
        Lists::Node::Cons(x, ar) => {
          match (*(b)) {
            Lists::Node::Nil => {  0 } ,
            Lists::Node::Cons(y, br) => {
              match (*(x)) {
                NLVar::Mk(xi, xo) => {
                  match (*(y)) {
                    NLVar::Mk(yi, yo) => {
                      match xi - yi {
                        0 => {
                          match xo - yo {
                            0 => {  nlvars_eq(ar, br) } ,
                            _ => {  0 } ,
                          } } ,
                        _ => {  0 } ,
                      } } ,
                  } } ,
              } } ,
          } } ,
      }
    }
⟧

def nlvars_max_offset := aiur_fn⟦
  fn nlvars_max_offset(vars: Lists::List<&NLVar>) -> Field {
      match (*(vars)) {
        Lists::Node::Nil => {  0 } ,
        Lists::Node::Cons(v, rest) => {
          match (*(v)) {
            NLVar::Mk(_, vo) => {
              let m = nlvars_max_offset(rest);
              match UInt32::less_than_fields(m, vo) {
                1 => {  vo } ,
                0 => {  m } ,
              } } ,
          } } ,
      }
    }
⟧

def nlvars_subsume := aiur_fn⟦
  fn nlvars_subsume(xs: Lists::List<&NLVar>, ys: Lists::List<&NLVar>) -> Lists::List<&NLVar> {
      match (*(xs)) {
        Lists::Node::Nil => {  xs } ,
        Lists::Node::Cons(x, xr) => {
          match (*(ys)) {
            Lists::Node::Nil => {  xs } ,
            Lists::Node::Cons(y, yr) => {
              match (*(x)) {
                NLVar::Mk(xi, xo) => {
                  match (*(y)) {
                    NLVar::Mk(yi, yo) => {
                      match UInt32::less_than_fields(xi, yi) {
                        1 => {  (&(Lists::Node::Cons(x, nlvars_subsume(xr, ys)))) } ,
                        0 => {
                          match UInt32::less_than_fields(yi, xi) {
                            1 => {  nlvars_subsume(xs, yr) } ,
                            0 => {
                              match UInt32::less_than_fields(yo, xo) {
                                1 => {  (&(Lists::Node::Cons(x, nlvars_subsume(xr, yr)))) } ,
                                0 => {  nlvars_subsume(xr, yr) } ,
                              } } ,
                          } } ,
                      } } ,
                  } } ,
              } } ,
          } } ,
      }
    }
⟧

def nl_add_const := aiur_fn⟦
  fn nl_add_const(acc: Lists::List<&NLEntry>, path: Lists::List<Field>, k: Field) -> Lists::List<&NLEntry> {
      match k {
        0 => {  acc } ,
        1 => {
          match (*(path)) {
            Lists::Node::Nil => {  nl_add_const_go(acc, path, k) } ,
            Lists::Node::Cons(_, _) => {  acc } ,
          } } ,
        _ => {  nl_add_const_go(acc, path, k) } ,
      }
    }
⟧

def nl_add_const_go := aiur_fn⟦
  fn nl_add_const_go(acc: Lists::List<&NLEntry>, path: Lists::List<Field>, k: Field) -> Lists::List<&NLEntry> {
      match (*(acc)) {
        Lists::Node::Nil => {
          (&(Lists::Node::Cons(
            (&(NLEntry::Mk(path, k, (&(Lists::Node::Nil))))),
            (&(Lists::Node::Nil))))) } ,
        Lists::Node::Cons(e, rest) => {
          match (*(e)) {
            NLEntry::Mk(ep, ec, ev) => {
              match glist_cmp(path, ep) {
                0 => {
                  match UInt32::less_than_fields(ec, k) {
                    1 => {  (&(Lists::Node::Cons((&(NLEntry::Mk(ep, k, ev))), rest))) } ,
                    0 => {  acc } ,
                  } } ,
                1 => {
                  (&(Lists::Node::Cons(
                    (&(NLEntry::Mk(path, k, (&(Lists::Node::Nil))))), acc))) } ,
                _ => {  (&(Lists::Node::Cons(e, nl_add_const_go(rest, path, k)))) } ,
              } } ,
          } } ,
      }
    }
⟧

def nl_add_var := aiur_fn⟦
  fn nl_add_var(acc: Lists::List<&NLEntry>, path: Lists::List<Field>, idx: Field, k: Field) -> Lists::List<&NLEntry> {
      match (*(acc)) {
        Lists::Node::Nil => {
          (&(Lists::Node::Cons(
            (&(NLEntry::Mk(path, 0,
              (&(Lists::Node::Cons((&(NLVar::Mk(idx, k))), (&(Lists::Node::Nil)))))))),
            (&(Lists::Node::Nil))))) } ,
        Lists::Node::Cons(e, rest) => {
          match (*(e)) {
            NLEntry::Mk(ep, ec, ev) => {
              match glist_cmp(path, ep) {
                0 => {
                  (&(Lists::Node::Cons(
                    (&(NLEntry::Mk(ep, ec, nlvars_add(ev, idx, k)))), rest))) } ,
                1 => {
                  (&(Lists::Node::Cons(
                    (&(NLEntry::Mk(path, 0,
                      (&(Lists::Node::Cons((&(NLVar::Mk(idx, k))), (&(Lists::Node::Nil)))))))),
                    acc))) } ,
                _ => {  (&(Lists::Node::Cons(e, nl_add_var(rest, path, idx, k)))) } ,
              } } ,
          } } ,
      }
    }
⟧

def normalize_aux := aiur_fn⟦
  fn normalize_aux(l: KernelTypes::KLevel, path: Lists::List<Field>, k: Field,
                     acc: Lists::List<&NLEntry>) -> Lists::List<&NLEntry> {
      match (*(l)) {
        KernelTypes::KLevelNode::Zero => {  nl_add_const(acc, path, k) } ,
        KernelTypes::KLevelNode::Succ(inner) => {  normalize_aux(inner, path, k + 1, acc) } ,
        KernelTypes::KLevelNode::Max(a, b) => {
          normalize_aux(b, path, k, normalize_aux(a, path, k, acc)) } ,
        KernelTypes::KLevelNode::IMax(u, b) => {  normalize_imax_dispatch(u, b, path, k, acc) } ,
        KernelTypes::KLevelNode::Param(idx) => {
          match glist_ordered_insert(idx, path) {
            (1, new_path) => {
              nl_add_var(nl_add_const(acc, path, k), new_path, idx, k) } ,
            (0, _) => {
              match k {
                0 => {  acc } ,
                _ => {  nl_add_var(acc, path, idx, k) } ,
              } } ,
          } } ,
      }
    }
⟧

def normalize_imax_dispatch := aiur_fn⟦
  fn normalize_imax_dispatch(a: KernelTypes::KLevel, b: KernelTypes::KLevel, path: Lists::List<Field>, k: Field,
                               acc: Lists::List<&NLEntry>) -> Lists::List<&NLEntry> {
      match (*(b)) {
        KernelTypes::KLevelNode::Zero => {  nl_add_const(acc, path, k) } ,
        KernelTypes::KLevelNode::Succ(v) => {
          normalize_aux(v, path, k + 1, normalize_aux(a, path, k, acc)) } ,
        KernelTypes::KLevelNode::Max(v, w) => {

          normalize_imax_dispatch(a, w, path, k,
            normalize_imax_dispatch(a, v, path, k, acc)) } ,
        KernelTypes::KLevelNode::IMax(v, w) => {

          normalize_imax_dispatch(v, w, path, k,
            normalize_imax_dispatch(a, w, path, k, acc)) } ,
        KernelTypes::KLevelNode::Param(idx) => {
          match glist_ordered_insert(idx, path) {
            (1, new_path) => {

              normalize_aux(a, new_path, k,
                nl_add_var(nl_add_const(acc, path, k), new_path, idx, k)) } ,
            (0, _) => {
              let acc2 = match k {
                0 => {  acc } ,
                _ => {  nl_add_var(acc, path, idx, k) } ,
              };
              normalize_aux(a, path, k, acc2) } ,
          } } ,
      }
    }
⟧

def nl_subsumption_walk := aiur_fn⟦
  fn nl_subsumption_walk(rem: Lists::List<&NLEntry>,
                           snapshot: Lists::List<&NLEntry>) -> Lists::List<&NLEntry> {
      match (*(rem)) {
        Lists::Node::Nil => {  rem } ,
        Lists::Node::Cons(e, rest) => {
          (&(Lists::Node::Cons(
            nl_subsume_entry(e, snapshot),
            nl_subsumption_walk(rest, snapshot)))) } ,
      }
    }
⟧

def nl_subsume_entry := aiur_fn⟦
  fn nl_subsume_entry(e: &NLEntry, snap: Lists::List<&NLEntry>) -> &NLEntry {
      match (*(snap)) {
        Lists::Node::Nil => {  e } ,
        Lists::Node::Cons(s, srest) => {
          match (*(e)) {
            NLEntry::Mk(p1, c1, v1) => {
              match (*(s)) {
                NLEntry::Mk(p2, c2, v2) => {
                  match glist_subset(p2, p1) {
                    0 => {  nl_subsume_entry(e, srest) } ,
                    _ => {

                      let same = glist_eq_len(p1, p2);
                      let c1n = match c1 {
                        0 => {  0 } ,
                        _ => {
                          let or1 = match same {
                            1 => {  1 } ,
                            0 => {  UInt32::less_than_fields(c2, c1) } ,
                          };
                          let or2 = match (*(v2)) {
                            Lists::Node::Nil => {  1 } ,
                            Lists::Node::Cons(_, _) => {
                              UInt32::less_than_fields(nlvars_max_offset(v1) + 1, c1) } ,
                          };
                          match or1 * or2 {
                            0 => {  0 } ,
                            _ => {  c1 } ,
                          } } ,
                      };
                      let v1n = match same {
                        1 => {  v1 } ,
                        0 => {
                          match (*(v2)) {
                            Lists::Node::Nil => {  v1 } ,
                            Lists::Node::Cons(_, _) => {  nlvars_subsume(v1, v2) } ,
                          } } ,
                      };
                      nl_subsume_entry((&(NLEntry::Mk(p1, c1n, v1n))), srest) } ,
                  } } ,
              } } ,
          } } ,
      }
    }
⟧

def nl_skip_empty := aiur_fn⟦
  fn nl_skip_empty(l: Lists::List<&NLEntry>) -> Lists::List<&NLEntry> {
      match (*(l)) {
        Lists::Node::Nil => {  l } ,
        Lists::Node::Cons(e, rest) => {
          match (*(e)) {
            NLEntry::Mk(_, c, v) => {
              match c {
                0 => {
                  match (*(v)) {
                    Lists::Node::Nil => {  nl_skip_empty(rest) } ,
                    Lists::Node::Cons(_, _) => {  l } ,
                  } } ,
                _ => {  l } ,
              } } ,
          } } ,
      }
    }
⟧

def nl_eq := aiur_fn⟦
  fn nl_eq(a0: Lists::List<&NLEntry>, b0: Lists::List<&NLEntry>) -> Field {
      let a = nl_skip_empty(a0);
      let b = nl_skip_empty(b0);
      match (*(a)) {
        Lists::Node::Nil => {
          match (*(b)) {
            Lists::Node::Nil => {  1 } ,
            Lists::Node::Cons(_, _) => {  0 } ,
          } } ,
        Lists::Node::Cons(x, ar) => {
          match (*(b)) {
            Lists::Node::Nil => {  0 } ,
            Lists::Node::Cons(y, br) => {
              match (*(x)) {
                NLEntry::Mk(xp, xc, xv) => {
                  match (*(y)) {
                    NLEntry::Mk(yp, yc, yv) => {
                      match glist_cmp(xp, yp) {
                        0 => {
                          match xc - yc {
                            0 => {
                              match nlvars_eq(xv, yv) {
                                1 => {  nl_eq(ar, br) } ,
                                0 => {  0 } ,
                              } } ,
                            _ => {  0 } ,
                          } } ,
                        _ => {  0 } ,
                      } } ,
                  } } ,
              } } ,
          } } ,
      }
    }
⟧

def nl_covers_const := aiur_fn⟦
  fn nl_covers_const(l2: Lists::List<&NLEntry>, p1: Lists::List<Field>, c: Field) -> Field {
      match (*(l2)) {
        Lists::Node::Nil => {  0 } ,
        Lists::Node::Cons(e, rest) => {
          match (*(e)) {
            NLEntry::Mk(p2, c2, v2) => {
              match glist_subset(p2, p1) {
                0 => {  nl_covers_const(rest, p1, c) } ,
                _ => {
                  let hit = match UInt32::less_than_fields(c2, c) {
                    0 => {  1 } ,
                    1 => {  nlvars_any_offset_geq(v2, c) } ,
                  };
                  match hit {
                    1 => {  1 } ,
                    0 => {  nl_covers_const(rest, p1, c) } ,
                  } } ,
              } } ,
          } } ,
      }
    }
⟧

def nlvars_any_offset_geq := aiur_fn⟦
  fn nlvars_any_offset_geq(vars: Lists::List<&NLVar>, c: Field) -> Field {
      match (*(vars)) {
        Lists::Node::Nil => {  0 } ,
        Lists::Node::Cons(v, rest) => {
          match (*(v)) {
            NLVar::Mk(_, vo) => {
              match UInt32::less_than_fields(vo + 1, c) {
                0 => {  1 } ,
                1 => {  nlvars_any_offset_geq(rest, c) } ,
              } } ,
          } } ,
      }
    }
⟧

def nl_covers_var := aiur_fn⟦
  fn nl_covers_var(l2: Lists::List<&NLEntry>, p1: Lists::List<Field>, w: Field, off: Field) -> Field {
      match (*(l2)) {
        Lists::Node::Nil => {  0 } ,
        Lists::Node::Cons(e, rest) => {
          match (*(e)) {
            NLEntry::Mk(p2, _, v2) => {
              match glist_subset(p2, p1) {
                0 => {  nl_covers_var(rest, p1, w, off) } ,
                _ => {
                  match nlvars_dominates(v2, w, off) {
                    1 => {  1 } ,
                    0 => {  nl_covers_var(rest, p1, w, off) } ,
                  } } ,
              } } ,
          } } ,
      }
    }
⟧

def nlvars_dominates := aiur_fn⟦
  fn nlvars_dominates(vars: Lists::List<&NLVar>, w: Field, off: Field) -> Field {
      match (*(vars)) {
        Lists::Node::Nil => {  0 } ,
        Lists::Node::Cons(v, rest) => {
          match (*(v)) {
            NLVar::Mk(vi, vo) => {
              match vi - w {
                0 => {
                  match UInt32::less_than_fields(vo, off) {
                    0 => {  1 } ,
                    1 => {  nlvars_dominates(rest, w, off) } ,
                  } } ,
                _ => {  nlvars_dominates(rest, w, off) } ,
              } } ,
          } } ,
      }
    }
⟧

def nl_le := aiur_fn⟦
  fn nl_le(l1: Lists::List<&NLEntry>, l2: Lists::List<&NLEntry>) -> Field {
      match (*(l1)) {
        Lists::Node::Nil => {  1 } ,
        Lists::Node::Cons(e, rest) => {
          match (*(e)) {
            NLEntry::Mk(p1, c1, v1) => {
              let c_ok = match c1 {
                0 => {  1 } ,
                _ => {  nl_covers_const(l2, p1, c1) } ,
              };
              match c_ok {
                0 => {  0 } ,
                1 => {
                  match nl_le_vars(v1, l2, p1) {
                    0 => {  0 } ,
                    1 => {  nl_le(rest, l2) } ,
                  } } ,
              } } ,
          } } ,
      }
    }
⟧

def nl_le_vars := aiur_fn⟦
  fn nl_le_vars(vars: Lists::List<&NLVar>, l2: Lists::List<&NLEntry>, p1: Lists::List<Field>) -> Field {
      match (*(vars)) {
        Lists::Node::Nil => {  1 } ,
        Lists::Node::Cons(v, rest) => {
          match (*(v)) {
            NLVar::Mk(vi, vo) => {
              match nl_covers_var(l2, p1, vi, vo) {
                0 => {  0 } ,
                1 => {  nl_le_vars(rest, l2, p1) } ,
              } } ,
          } } ,
      }
    }
⟧

def level_normalize := aiur_fn⟦
  fn level_normalize(l: KernelTypes::KLevel) -> Lists::List<&NLEntry> {
      let seed = (&(Lists::Node::Cons(
        (&(NLEntry::Mk((&(Lists::Node::Nil)), 0, (&(Lists::Node::Nil))))),
        (&(Lists::Node::Nil)))));
      let raw = normalize_aux(l, (&(Lists::Node::Nil)), 0, seed);
      nl_subsumption_walk(raw, raw)
    }
⟧

def level_leq_ne := aiur_fn⟦
  fn level_leq_ne(a: KernelTypes::KLevel, b: KernelTypes::KLevel) -> Field {
      match level_eq(a, b) {
        1 => {  1 } ,
        0 => {
          match (*(a)) {
            KernelTypes::KLevelNode::Zero => {  1 } ,
            _ => {  nl_le(level_normalize(a), level_normalize(b)) } ,
          } } ,
      }
    }
⟧

def level_leq := aiur_fn⟦
  fn level_leq(a: KernelTypes::KLevel, b: KernelTypes::KLevel) -> Field {
      match ptr_eq(a, b) {
        1 => {  1 } ,
        _ => {  level_leq_ne(a, b) } ,
      }
    }
⟧

def level_equal_ne := aiur_fn⟦
  fn level_equal_ne(a: KernelTypes::KLevel, b: KernelTypes::KLevel) -> Field {
      match level_eq(a, b) {
        1 => {  1 } ,
        0 => {  nl_eq(level_normalize(a), level_normalize(b)) } ,
      }
    }
⟧

def level_equal := aiur_fn⟦
  fn level_equal(a: KernelTypes::KLevel, b: KernelTypes::KLevel) -> Field {
      match ptr_eq(a, b) {
        1 => {  1 } ,
        _ => {  level_equal_ne(a, b) } ,
      }
    }
⟧

def level_max := aiur_fn⟦
  fn level_max(a: KernelTypes::KLevel, b: KernelTypes::KLevel) -> KernelTypes::KLevel {
      match level_explicit_val(a) {
        (1, na) => {
          match level_explicit_val(b) {
            (1, nb) => {
              match UInt32::less_than_fields(na, nb) {
                1 => {  b } ,
                0 => {  a } ,
              } } ,
            _ => {  level_max_go(a, b) } ,
          } } ,
        _ => {  level_max_go(a, b) } ,
      }
    }
⟧

def level_max_go := aiur_fn⟦
  fn level_max_go(a: KernelTypes::KLevel, b: KernelTypes::KLevel) -> KernelTypes::KLevel {
      match level_struct_eq(a, b) {
        1 => {  a } ,
        0 => {
          match (*(a)) {
            KernelTypes::KLevelNode::Zero => {  b } ,
            _ => {
              match (*(b)) {
                KernelTypes::KLevelNode::Zero => {  a } ,
                _ => {
                  match level_max_subsumes(b, a) {
                    1 => {  b } ,
                    0 => {
                      match level_max_subsumes(a, b) {
                        1 => {  a } ,
                        0 => {  level_max_offsets(a, b) } ,
                      } } ,
                  } } ,
              } } ,
          } } ,
      }
    }
⟧

def level_struct_eq := aiur_fn⟦
  fn level_struct_eq(a: KernelTypes::KLevel, b: KernelTypes::KLevel) -> Field {
      match (*(a)) {
            KernelTypes::KLevelNode::Zero => {
              match (*(b)) {
                KernelTypes::KLevelNode::Zero => {  1 } ,
                _ => {  0 } ,
              } } ,
            KernelTypes::KLevelNode::Succ(x) => {
              match (*(b)) {
                KernelTypes::KLevelNode::Succ(y) => {  level_struct_eq(x, y) } ,
                _ => {  0 } ,
              } } ,
            KernelTypes::KLevelNode::Max(x1, x2) => {
              match (*(b)) {
                KernelTypes::KLevelNode::Max(y1, y2) => {
                  level_struct_eq(x1, y1) * level_struct_eq(x2, y2) } ,
                _ => {  0 } ,
              } } ,
            KernelTypes::KLevelNode::IMax(x1, x2) => {
              match (*(b)) {
                KernelTypes::KLevelNode::IMax(y1, y2) => {
                  level_struct_eq(x1, y1) * level_struct_eq(x2, y2) } ,
                _ => {  0 } ,
              } } ,
            KernelTypes::KLevelNode::Param(i) => {
              match (*(b)) {
                KernelTypes::KLevelNode::Param(j) => {
                  match i - j {
                    0 => {  1 } ,
                    _ => {  0 } ,
                  } } ,
                _ => {  0 } ,
              } } ,
          }
    }
⟧

def level_max_subsumes := aiur_fn⟦
  fn level_max_subsumes(m: KernelTypes::KLevel, x: KernelTypes::KLevel) -> Field {
      match (*(m)) {
        KernelTypes::KLevelNode::Max(l, r) => {
          match level_struct_eq(l, x) {
            1 => {  1 } ,
            0 => {  level_struct_eq(r, x) } ,
          } } ,
        _ => {  0 } ,
      }
    }
⟧

def level_max_offsets := aiur_fn⟦
  fn level_max_offsets(a: KernelTypes::KLevel, b: KernelTypes::KLevel) -> KernelTypes::KLevel {
      match level_offset_of(a, 0) {
        (base_a, off_a) => {
          match level_offset_of(b, 0) {
            (base_b, off_b) => {
              match level_struct_eq(base_a, base_b) {
                1 => {
                  match UInt32::less_than_fields(off_a, off_b) {
                    1 => {  b } ,
                    0 => {  a } ,
                  } } ,
                0 => {  (&(KernelTypes::KLevelNode::Max(a, b))) } ,
              } } ,
          } } ,
      }
    }
⟧

def level_explicit_val := aiur_fn⟦
  fn level_explicit_val(l: KernelTypes::KLevel) -> (Field, Field) {
      match (*(l)) {
        KernelTypes::KLevelNode::Zero => {  (1, 0) } ,
        KernelTypes::KLevelNode::Succ(inner) => {
          match level_explicit_val(inner) {
            (1, n) => {  (1, n + 1) } ,
            _ => {  (0, 0) } ,
          } } ,
        _ => {  (0, 0) } ,
      }
    }
⟧

def level_offset_of := aiur_fn⟦
  fn level_offset_of(l: KernelTypes::KLevel, k: Field) -> (KernelTypes::KLevel, Field) {
      match (*(l)) {
        KernelTypes::KLevelNode::Succ(inner) => {  level_offset_of(inner, k + 1) } ,
        _ => {  (l, k) } ,
      }
    }
⟧

def level_imax := aiur_fn⟦
  fn level_imax(a: KernelTypes::KLevel, b: KernelTypes::KLevel) -> KernelTypes::KLevel {
      match (*(b)) {
        KernelTypes::KLevelNode::Zero => {  (&(KernelTypes::KLevelNode::Zero)) } ,
        KernelTypes::KLevelNode::Succ(_) => {  level_max(a, b) } ,
        _ => {
          let not_zero = level_is_not_zero(b);
          match not_zero {
            1 => {  level_max(a, b) } ,
            0 => {
              match (*(a)) {
                KernelTypes::KLevelNode::Zero => {  b } ,
                _ => {
                  let eq = level_eq(a, b);
                  match eq {
                    1 => {  a } ,
                    0 => {  (&(KernelTypes::KLevelNode::IMax(a, b))) } ,
                  } } ,
              } } ,
          } } ,
      }
    }
⟧

def level_reduce := aiur_fn⟦
  fn level_reduce(l: KernelTypes::KLevel) -> KernelTypes::KLevel {
      match (*(l)) {
        KernelTypes::KLevelNode::Zero => {  (&(KernelTypes::KLevelNode::Zero)) } ,
        KernelTypes::KLevelNode::Param(i) => {  (&(KernelTypes::KLevelNode::Param(i))) } ,
        KernelTypes::KLevelNode::Succ(u) => {  (&(KernelTypes::KLevelNode::Succ(level_reduce(u)))) } ,
        KernelTypes::KLevelNode::Max(a, b) => {  level_max(level_reduce(a), level_reduce(b)) } ,
        KernelTypes::KLevelNode::IMax(a, b) => {  level_imax(level_reduce(a), level_reduce(b)) } ,
      }
    }
⟧

  -- Whether `l` needs level instantiation or reduction (`Param`, `Max`, or `IMax`).
  -- Answering 0 guarantees `l` is a pure `Zero`/`Succ` chain, so `level_inst_params(l, _)`
  -- is syntactically equal to `l` with zero allocation.

def level_has_param := aiur_fn⟦
  fn level_has_param(l: KernelTypes::KLevel) -> Field {
      match (*(l)) {
        KernelTypes::KLevelNode::Zero => {  0 } ,
        KernelTypes::KLevelNode::Succ(u) => {  level_has_param(u) } ,
        _ => {  1 } ,
      }
    }
⟧

def level_list_has_param := aiur_fn⟦
  fn level_list_has_param(lvls: Lists::List<KernelTypes::KLevel>) -> Field {
      match (*(lvls)) {
        Lists::Node::Nil => {  0 } ,
        Lists::Node::Cons(l, rest) => {
          match level_has_param(l) {
            1 => {  1 } ,
            _ => {  level_list_has_param(rest) } ,
          } } ,
      }
    }
⟧

def expr_has_level_param := aiur_fn⟦
  fn expr_has_level_param(e: KernelTypes::KExpr) -> Field {
      match (*(e)) {
        KernelTypes::KExprNode::BVar(_) => {  0 } ,
        KernelTypes::KExprNode::Lit(_) => {  0 } ,
        KernelTypes::KExprNode::Srt(l) => {  level_has_param(l) } ,
        KernelTypes::KExprNode::Const(_, lvls) => {  level_list_has_param(lvls) } ,
        KernelTypes::KExprNode::App(f, a) => {
          match expr_has_level_param(f) {
            1 => {  1 } ,
            _ => {  expr_has_level_param(a) } ,
          } } ,
        KernelTypes::KExprNode::Lam(ty, body, bl) => {  expr_has_level_param_binder(ty, body, bl) } ,
        KernelTypes::KExprNode::Forall(ty, body, bl) => {  expr_has_level_param_binder(ty, body, bl) } ,
        KernelTypes::KExprNode::Let(ty, val, body) => {  expr_has_level_param_let(ty, val, body) } ,
        KernelTypes::KExprNode::Proj(_, _, e1) => {  expr_has_level_param(e1) } ,
      }
    }
⟧

def expr_has_level_param_binder := aiur_fn⟦
  fn expr_has_level_param_binder(ty: KernelTypes::KExpr, body: KernelTypes::KExpr, bl: KernelTypes::KLevel) -> Field {
      match level_has_param(bl) {
        1 => {  1 } ,
        _ => {
          match expr_has_level_param(ty) {
            1 => {  1 } ,
            _ => {  expr_has_level_param(body) } ,
          } } ,
      }
    }
⟧

def expr_has_level_param_let := aiur_fn⟦
  fn expr_has_level_param_let(ty: KernelTypes::KExpr, val: KernelTypes::KExpr, body: KernelTypes::KExpr) -> Field {
      match expr_has_level_param(ty) {
        1 => {  1 } ,
        _ => {
          match expr_has_level_param(val) {
            1 => {  1 } ,
            _ => {  expr_has_level_param(body) } ,
          } } ,
      }
    }
⟧

def level_inst_params := aiur_fn⟦
  fn level_inst_params(l: KernelTypes::KLevel, params: Lists::List<KernelTypes::KLevel>) -> KernelTypes::KLevel {
      match level_has_param(l) {
        0 => {  l } ,
        _ => {
          match (*(l)) {
            KernelTypes::KLevelNode::Zero => {  l } ,
            KernelTypes::KLevelNode::Succ(u) => {  (&(KernelTypes::KLevelNode::Succ(level_inst_params(u, params)))) } ,
            KernelTypes::KLevelNode::Max(a, b) => {
              level_max(level_inst_params(a, params), level_inst_params(b, params)) } ,
            KernelTypes::KLevelNode::IMax(a, b) => {
              level_imax(level_inst_params(a, params), level_inst_params(b, params)) } ,
            KernelTypes::KLevelNode::Param(i) => {  Lists::lookup(params, i) } ,
          } } ,
      }
    }
⟧

def level_list_inst := aiur_fn⟦
  fn level_list_inst(lvls: Lists::List<KernelTypes::KLevel>, params: Lists::List<KernelTypes::KLevel>) -> Lists::List<KernelTypes::KLevel> {
      match level_list_has_param(lvls) {
        0 => {  lvls } ,
        _ => {
          match (*(lvls)) {
            Lists::Node::Nil => {  lvls } ,
            Lists::Node::Cons(l, rest) => {
              (&(Lists::Node::Cons(
                level_inst_params(l, params),
                level_list_inst(rest, params)))) } ,
          } } ,
      }
    }
⟧

def expr_inst_levels := aiur_fn⟦
  fn expr_inst_levels(e: KernelTypes::KExpr, params: Lists::List<KernelTypes::KLevel>) -> KernelTypes::KExpr {
      match (*(params)) {
        Lists::Node::Nil => {  e } ,
        _ => {
          match expr_has_level_param(e) {
            0 => {  e } ,
            _ => {  expr_inst_levels_walk(e, params) } ,
          } } ,
      }
    }
⟧

def expr_inst_levels_walk := aiur_fn⟦
  fn expr_inst_levels_walk(e: KernelTypes::KExpr, params: Lists::List<KernelTypes::KLevel>) -> KernelTypes::KExpr {
      match (*(e)) {
        KernelTypes::KExprNode::BVar(_) => {  e } ,
        KernelTypes::KExprNode::Srt(l) => {
          (&(KernelTypes::KExprNode::Srt(level_inst_params(l, params)))) } ,
        KernelTypes::KExprNode::Const(idx, lvls) => {
          (&(KernelTypes::KExprNode::Const(idx, level_list_inst(lvls, params)))) } ,
        KernelTypes::KExprNode::App(f, a) => {
          (&(KernelTypes::KExprNode::App(expr_inst_levels(f, params), expr_inst_levels(a, params)))) } ,
        KernelTypes::KExprNode::Lam(ty, body, bl) => {
          (&(KernelTypes::KExprNode::Lam(expr_inst_levels(ty, params), expr_inst_levels(body, params),
            level_inst_params(bl, params)))) } ,
        KernelTypes::KExprNode::Forall(ty, body, bl) => {
          (&(KernelTypes::KExprNode::Forall(expr_inst_levels(ty, params), expr_inst_levels(body, params),
            level_inst_params(bl, params)))) } ,
        KernelTypes::KExprNode::Let(ty, val, body) => {
          (&(KernelTypes::KExprNode::Let(
            expr_inst_levels(ty, params),
            expr_inst_levels(val, params),
            expr_inst_levels(body, params)))) } ,
        KernelTypes::KExprNode::Lit(_) => {  e } ,
        KernelTypes::KExprNode::Proj(tidx, fidx, e1) => {
          (&(KernelTypes::KExprNode::Proj(tidx, fidx, expr_inst_levels(e1, params)))) } ,
      }
    }
⟧

def klimbs_eq := aiur_fn⟦
  fn klimbs_eq(a: KernelTypes::KLimbs, b: KernelTypes::KLimbs) -> Field {
      match (*(a)) {
        Lists::Node::Nil => {
          match (*(b)) {
            Lists::Node::Nil => {  1 } ,
            _ => {  0 } ,
          } } ,
        Lists::Node::Cons(la, ra) => {
          match (*(b)) {
            Lists::Node::Nil => {  0 } ,
            Lists::Node::Cons(lb, rb) => {
              let eq = UInt64::eq(la, lb);
              match eq {
                1 => {  klimbs_eq(ra, rb) } ,
                0 => {  0 } ,
              } } ,
          } } ,
      }
    }
⟧

def bytestream_eq := aiur_fn⟦
  fn bytestream_eq(a: Bytes::Stream, b: Bytes::Stream) -> Field {
      match (*(a)) {
        Lists::Node::Nil => {
          match (*(b)) {
            Lists::Node::Nil => {  1 } ,
            _ => {  0 } ,
          } } ,
        Lists::Node::Cons(ba, ra) => {
          match (*(b)) {
            Lists::Node::Nil => {  0 } ,
            Lists::Node::Cons(bb, rb) => {
              match UInt8::to_field(ba) - UInt8::to_field(bb) {
                0 => {  bytestream_eq(ra, rb) } ,
                _ => {  0 } ,
              } } ,
          } } ,
      }
    }
⟧

def literal_eq := aiur_fn⟦
  fn literal_eq(a: KernelTypes::KLiteral, b: KernelTypes::KLiteral) -> Field {
      match a {
        KernelTypes::KLiteral::Nat(na) => {
          match b {
            KernelTypes::KLiteral::Nat(nb) => {  klimbs_eq(na, nb) } ,
            _ => {  0 } ,
          } } ,
        KernelTypes::KLiteral::Str(sa) => {
          match b {
            KernelTypes::KLiteral::Str(sb) => {  bytestream_eq(sa, sb) } ,
            _ => {  0 } ,
          } } ,
      }
    }
⟧

end

end IxVM_A

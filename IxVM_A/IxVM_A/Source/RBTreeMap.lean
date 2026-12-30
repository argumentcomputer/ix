import Aiur.Modules.Function

/-! # IxVM module `RBTreeMap`

Red-black maps keyed by addresses, ordered by all 32 address bytes (`canon_addr_cmp`).

Named Aiur declarations, elaborated together by `IxVM_A.Program`. -/

namespace IxVM_A

aiur_module RBTreeMap where

aiur_decls⟦
module RBTreeMap {
  enum RBTreeMap<V> {

      Node(Field, Bytes::AddressRef, V, &RBTreeMap::RBTreeMap<V>, &RBTreeMap::RBTreeMap<V>),
      Nil
    }
}
⟧

def rbtree_map_balance := aiur_fn⟦
  fn rbtree_map_balance<V>(color: Field, key: Bytes::AddressRef, value: V, left: RBTreeMap::RBTreeMap<V>, right: RBTreeMap::RBTreeMap<V>) -> RBTreeMap::RBTreeMap<V> {
      match color {
        1 => {  rbtree_map_balance_fix(key, value, left, right) } ,
        _ => {  RBTreeMap::RBTreeMap::Node(color, key, value, (&(left)), (&(right))) } ,
      }
    }
⟧

def rbtree_map_balance_left := aiur_fn⟦
  fn rbtree_map_balance_left<V>(key: Bytes::AddressRef, value: V, yk: Bytes::AddressRef, yv: V,
        ll: &RBTreeMap::RBTreeMap<V>, lr: &RBTreeMap::RBTreeMap<V>, right: RBTreeMap::RBTreeMap<V>)
        -> RBTreeMap::RBTreeMap<V> {
      match (*(ll)) {
        RBTreeMap::RBTreeMap::Node(0, xk, xv, a, b) => {
          RBTreeMap::RBTreeMap::Node(0, yk, yv,
            (&(RBTreeMap::RBTreeMap::Node(1, xk, xv, a, b))),
            (&(RBTreeMap::RBTreeMap::Node(1, key, value, lr, (&(right)))))) } ,
        _ => {
          match (*(lr)) {
            RBTreeMap::RBTreeMap::Node(0, zk, zv, b, c) => {
              RBTreeMap::RBTreeMap::Node(0, zk, zv,
                (&(RBTreeMap::RBTreeMap::Node(1, yk, yv, ll, b))),
                (&(RBTreeMap::RBTreeMap::Node(1, key, value, c, (&(right)))))) } ,
            _ => {
              rbtree_map_balance_right(key, value,
                RBTreeMap::RBTreeMap::Node(0, yk, yv, ll, lr), right) } ,
          } } ,
      }
    }
⟧

def rbtree_map_balance_right := aiur_fn⟦
  fn rbtree_map_balance_right<V>(key: Bytes::AddressRef, value: V, left: RBTreeMap::RBTreeMap<V>,
        right: RBTreeMap::RBTreeMap<V>) -> RBTreeMap::RBTreeMap<V> {
      match right {
        RBTreeMap::RBTreeMap::Node(0, zk, zv, rl, rr) => {
          match (*(rl)) {
            RBTreeMap::RBTreeMap::Node(0, yk, yv, b, c) => {
              RBTreeMap::RBTreeMap::Node(0, yk, yv,
                (&(RBTreeMap::RBTreeMap::Node(1, key, value, (&(left)), b))),
                (&(RBTreeMap::RBTreeMap::Node(1, zk, zv, c, rr)))) } ,
            _ => {
              match (*(rr)) {
                RBTreeMap::RBTreeMap::Node(0, wk, wv, c, d) => {
                  RBTreeMap::RBTreeMap::Node(0, zk, zv,
                    (&(RBTreeMap::RBTreeMap::Node(1, key, value, (&(left)), rl))),
                    (&(RBTreeMap::RBTreeMap::Node(1, wk, wv, c, d)))) } ,
                _ => {
                  RBTreeMap::RBTreeMap::Node(1, key, value, (&(left)), (&(right))) } ,
              } } ,
          } } ,
        _ => {
          RBTreeMap::RBTreeMap::Node(1, key, value, (&(left)), (&(right))) } ,
      }
    }
⟧

def rbtree_map_balance_fix := aiur_fn⟦
  fn rbtree_map_balance_fix<V>(key: Bytes::AddressRef, value: V, left: RBTreeMap::RBTreeMap<V>, right: RBTreeMap::RBTreeMap<V>) -> RBTreeMap::RBTreeMap<V> {
      match left {
        RBTreeMap::RBTreeMap::Node(0, yk, yv, ll, lr) => {
          rbtree_map_balance_left(key, value, yk, yv, ll, lr, right) } ,
        _ => {
          rbtree_map_balance_right(key, value, left, right) } ,
      }
    }
⟧

def rbtree_map_ins := aiur_fn⟦
  fn rbtree_map_ins<V>(key: Bytes::AddressRef, value: V, tree: RBTreeMap::RBTreeMap<V>) -> RBTreeMap::RBTreeMap<V> {
      match tree {
        RBTreeMap::RBTreeMap::Nil => {
          RBTreeMap::RBTreeMap::Node(0, key, value, (&(RBTreeMap::RBTreeMap::Nil)), (&(RBTreeMap::RBTreeMap::Nil))) } ,
        RBTreeMap::RBTreeMap::Node(color, k, v, left_ptr, right_ptr) => {
          match canon_addr_cmp(key, k) {
            0 => {  rbtree_map_balance(color, k, v, rbtree_map_ins(key, value, (*(left_ptr))), (*(right_ptr))) } ,
            1 => {  RBTreeMap::RBTreeMap::Node(color, key, value, left_ptr, right_ptr) } ,
            _ => {  rbtree_map_balance(color, k, v, (*(left_ptr)), rbtree_map_ins(key, value, (*(right_ptr)))) } ,
          } } ,
      }
    }
⟧

def rbtree_map_insert := aiur_fn⟦
  fn rbtree_map_insert<V>(key: Bytes::AddressRef, value: V, tree: RBTreeMap::RBTreeMap<V>) -> RBTreeMap::RBTreeMap<V> {
      let result = rbtree_map_ins(key, value, tree);
      match result {
        RBTreeMap::RBTreeMap::Node(_, k, v, left, right) => {  RBTreeMap::RBTreeMap::Node(1, k, v, left, right) } ,
      }
    }
⟧

def rbtree_map_lookup_or_default := aiur_fn⟦
  fn rbtree_map_lookup_or_default<V>(key: Bytes::AddressRef, tree: RBTreeMap::RBTreeMap<V>, default: V) -> V {
      match tree {
        RBTreeMap::RBTreeMap::Nil => {  default } ,
        RBTreeMap::RBTreeMap::Node(_, k, v, left_ptr, right_ptr) => {
          match canon_addr_cmp(key, k) {
            0 => {  rbtree_map_lookup_or_default(key, (*(left_ptr)), default) } ,
            1 => {  v } ,
            _ => {  rbtree_map_lookup_or_default(key, (*(right_ptr)), default) } ,
          } } ,
      }
    }
⟧


  -- Port divergence: address keys are values, never prover-chosen ROM addresses.
  -- The tree keeps main's balancing and compares all 32 address bytes.

def canon_ord_cmp_g := aiur_fn⟦
  fn canon_ord_cmp_g(a: Field, b: Field) -> Field {
      match a - b {
        0 => {  1 } ,
        _ => {
          match UInt32::less_than_fields(a, b) {
            1 => {  0 } ,
            0 => {  2 } ,
          } } ,
      }
    }
⟧

def canon_ord_then := aiur_fn⟦
  fn canon_ord_then(a: Field, b: Field) -> Field {
      match a {
        1 => {  b } ,
        _ => {  a } ,
      }
    }
⟧

def canon_addr_cmp_ne := aiur_fn⟦
  fn canon_addr_cmp_ne(x: Bytes::AddressRef, y: Bytes::AddressRef) -> Field {
      let xa = (*(x));
      let ya = (*(y));
      let xv = UInt8::to_field(xa[0]) * 16777216 + UInt8::to_field(xa[1]) * 65536 + UInt8::to_field(xa[2]) * 256 + UInt8::to_field(xa[3]);
      let yv = UInt8::to_field(ya[0]) * 16777216 + UInt8::to_field(ya[1]) * 65536 + UInt8::to_field(ya[2]) * 256 + UInt8::to_field(ya[3]);
      match xv - yv {
        0 => {
          match Bytes::address_eq_tail(x, y) {
            1 => {  1 } ,
            _ => {  canon_addr_cmp_tail(x, y) } ,
          } } ,
        _ => {
          match UInt32::less_than_fields(xv, yv) {
            1 => {  0 } ,
            0 => {  2 } ,
          } } ,
      }
    }
⟧

def canon_addr_cmp := aiur_fn⟦
  fn canon_addr_cmp(x: Bytes::AddressRef, y: Bytes::AddressRef) -> Field {
      match ptr_eq(x, y) {
        1 => {  1 } ,
        _ => {  canon_addr_cmp_ne(x, y) } ,
      }
    }
⟧

def canon_addr_cmp_tail := aiur_fn⟦
  fn canon_addr_cmp_tail(x: Bytes::AddressRef, y: Bytes::AddressRef) -> Field {
      let xa = (*(x));
      let ya = (*(y));
      canon_ord_then(canon_addr_chunk(UInt8::to_field(xa[4]), UInt8::to_field(xa[5]), UInt8::to_field(xa[6]), UInt8::to_field(xa[7]),
                                      UInt8::to_field(ya[4]), UInt8::to_field(ya[5]), UInt8::to_field(ya[6]), UInt8::to_field(ya[7])),
        canon_ord_then(canon_addr_chunk(UInt8::to_field(xa[8]), UInt8::to_field(xa[9]), UInt8::to_field(xa[10]), UInt8::to_field(xa[11]),
                                        UInt8::to_field(ya[8]), UInt8::to_field(ya[9]), UInt8::to_field(ya[10]), UInt8::to_field(ya[11])),
          canon_ord_then(canon_addr_chunk(UInt8::to_field(xa[12]), UInt8::to_field(xa[13]), UInt8::to_field(xa[14]), UInt8::to_field(xa[15]),
                                          UInt8::to_field(ya[12]), UInt8::to_field(ya[13]), UInt8::to_field(ya[14]), UInt8::to_field(ya[15])),
            canon_ord_then(canon_addr_chunk(UInt8::to_field(xa[16]), UInt8::to_field(xa[17]), UInt8::to_field(xa[18]), UInt8::to_field(xa[19]),
                                            UInt8::to_field(ya[16]), UInt8::to_field(ya[17]), UInt8::to_field(ya[18]), UInt8::to_field(ya[19])),
              canon_ord_then(canon_addr_chunk(UInt8::to_field(xa[20]), UInt8::to_field(xa[21]), UInt8::to_field(xa[22]), UInt8::to_field(xa[23]),
                                              UInt8::to_field(ya[20]), UInt8::to_field(ya[21]), UInt8::to_field(ya[22]), UInt8::to_field(ya[23])),
                canon_ord_then(canon_addr_chunk(UInt8::to_field(xa[24]), UInt8::to_field(xa[25]), UInt8::to_field(xa[26]), UInt8::to_field(xa[27]),
                                                UInt8::to_field(ya[24]), UInt8::to_field(ya[25]), UInt8::to_field(ya[26]), UInt8::to_field(ya[27])),
                  canon_ord_then(canon_addr_chunk(UInt8::to_field(xa[28]), UInt8::to_field(xa[29]), UInt8::to_field(xa[30]), UInt8::to_field(xa[31]),
                                                  UInt8::to_field(ya[28]), UInt8::to_field(ya[29]), UInt8::to_field(ya[30]), UInt8::to_field(ya[31])),
                                 canon_addr_cmp_tail2(x, y))))))))
    }
⟧

def canon_addr_cmp_tail2 := aiur_fn⟦
  fn canon_addr_cmp_tail2(x: Bytes::AddressRef, y: Bytes::AddressRef) -> Field {
      let xa = (*(x));
      let ya = (*(y));
      canon_ord_then(canon_addr_chunk(UInt8::to_field(xa[32]), UInt8::to_field(xa[33]), UInt8::to_field(xa[34]), UInt8::to_field(xa[35]),
                                      UInt8::to_field(ya[32]), UInt8::to_field(ya[33]), UInt8::to_field(ya[34]), UInt8::to_field(ya[35])),
        canon_ord_then(canon_addr_chunk(UInt8::to_field(xa[36]), UInt8::to_field(xa[37]), UInt8::to_field(xa[38]), UInt8::to_field(xa[39]),
                                        UInt8::to_field(ya[36]), UInt8::to_field(ya[37]), UInt8::to_field(ya[38]), UInt8::to_field(ya[39])),
          canon_ord_then(canon_addr_chunk(UInt8::to_field(xa[40]), UInt8::to_field(xa[41]), UInt8::to_field(xa[42]), UInt8::to_field(xa[43]),
                                          UInt8::to_field(ya[40]), UInt8::to_field(ya[41]), UInt8::to_field(ya[42]), UInt8::to_field(ya[43])),
            canon_ord_then(canon_addr_chunk(UInt8::to_field(xa[44]), UInt8::to_field(xa[45]), UInt8::to_field(xa[46]), UInt8::to_field(xa[47]),
                                            UInt8::to_field(ya[44]), UInt8::to_field(ya[45]), UInt8::to_field(ya[46]), UInt8::to_field(ya[47])),
              canon_ord_then(canon_addr_chunk(UInt8::to_field(xa[48]), UInt8::to_field(xa[49]), UInt8::to_field(xa[50]), UInt8::to_field(xa[51]),
                                              UInt8::to_field(ya[48]), UInt8::to_field(ya[49]), UInt8::to_field(ya[50]), UInt8::to_field(ya[51])),
                canon_ord_then(canon_addr_chunk(UInt8::to_field(xa[52]), UInt8::to_field(xa[53]), UInt8::to_field(xa[54]), UInt8::to_field(xa[55]),
                                                UInt8::to_field(ya[52]), UInt8::to_field(ya[53]), UInt8::to_field(ya[54]), UInt8::to_field(ya[55])),
                  canon_ord_then(canon_addr_chunk(UInt8::to_field(xa[56]), UInt8::to_field(xa[57]), UInt8::to_field(xa[58]), UInt8::to_field(xa[59]),
                                                  UInt8::to_field(ya[56]), UInt8::to_field(ya[57]), UInt8::to_field(ya[58]), UInt8::to_field(ya[59])),
                                 canon_addr_chunk(UInt8::to_field(xa[60]), UInt8::to_field(xa[61]), UInt8::to_field(xa[62]), UInt8::to_field(xa[63]),
                                                  UInt8::to_field(ya[60]), UInt8::to_field(ya[61]), UInt8::to_field(ya[62]), UInt8::to_field(ya[63])))))))))
    }
⟧

def canon_addr_chunk := aiur_fn⟦
  fn canon_addr_chunk(x0: Field, x1: Field, x2: Field, x3: Field,
                        y0: Field, y1: Field, y2: Field, y3: Field) -> Field {
      let xv = x0 * 16777216 + x1 * 65536 + x2 * 256 + x3;
      let yv = y0 * 16777216 + y1 * 65536 + y2 * 256 + y3;
      canon_ord_cmp_g(xv, yv)
    }
⟧

end

end IxVM_A

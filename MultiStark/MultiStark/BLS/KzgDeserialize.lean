import Aiur.Modules.Frontend

/-! Canonical source-wire grammar for native BLS12-381 Fr multi-stark keys and
proofs. Graph children precede parents, every scalar and G1 point (48 bytes,
canonical on-curve `E(Fq)` via `KzgIO::point`, with prime-order `G1` subgroup
membership enforced on the reduced deferred pairing operands) is canonical, G2
anchor pairs are 192 bytes (`2 × 96`), and domains support BLS12-381's 2-adicity
up to `2^32`. -/
namespace MultiStark.BLS.Source

def kzgDeserialize : Aiur.Modules.Program Nat := aiur⟦
module KzgDeserialize {
  enum Node { Const(Field), Var(Field, Field, Field), Public(Field), First, Last, Transition,
    Add(Field, Field), Sub(Field, Field), Mul(Field, Field), Neg(Field) }
  enum Lookup { Mk(Field, Lists::List<Field>) }
  enum Circuit { Mk([Field; 8], Lists::List<Node>, Lists::List<Field>, Lists::List<Lookup>, Field, Field) }
  type Commitment = Lists::List<Lists::List<BLS12381G1::Point>>;
  type Openings = Lists::List<Lists::List<Lists::List<Field>>>;
  enum Fixed { None, Some(Commitment) }
  enum FixedOpen { None, Some(Openings) }
  enum Key { Mk(KzgIO::Input, Field, Field, BLS12381G1::Point, KzgIO::Input, Lists::List<Circuit>, Fixed) }
  enum Proof { Mk(Lists::List<Field>, Lists::List<Field>, Commitment, Commitment, Commitment,
    Lists::List<Field>, Lists::List<BLS12381G1::Point>, Openings, Openings, Openings, FixedOpen) }
  enum Policy { Mk(KzgIO::Input, KzgIO::Digest, Field, KzgIO::Digest, Field) }

  fn check_child(child: Field, index: Field) -> () {
    assert_eq!(UInt32::less_than_fields(child, index), 1, "KZG graph child does not precede parent"); ()
  }

  fn node(input: KzgIO::Input, index: Field, widths: [Field;8]) -> (Node, KzgIO::Input, Field, Field) {
    let (tag, input) = KzgIO::tag(input);
    match tag {
      0 => {let (value, input) = KzgIO::scalar(input); (Node::Const(value), input, 0, 0)},
      1 => {
        let (source, input) = KzgIO::tag(input);
        let (offset, input) = KzgIO::tag(input);
        let (column, input) = KzgIO::u32(input);
        assert_eq!(offset * (offset - 1), 0, "KZG graph row offset");
        let (bound, main, fixed) = match source {0 => (widths[3], 0, offset), 1 => (widths[4], offset, 0), 2 => (widths[5], 0, 0)};
        assert_eq!(UInt32::less_than_fields(column, bound), 1, "KZG graph column");
        (Node::Var(source, offset, column), input, main, fixed)
      },
      2 => {let (index, input) = KzgIO::u32(input); assert_eq!(UInt32::less_than_fields(index, 4), 1, "KZG public column"); (Node::Public(index), input, 0, 0)},
      3 => (Node::First, input, 0, 0),
      4 => (Node::Last, input, 0, 0),
      5 => (Node::Transition, input, 0, 0),
      _ => {
        let (a, input) = KzgIO::u32(input);
        check_child(a, index);
        match tag {
          9 => (Node::Neg(a), input, 0, 0),
          _ => {
            let (b, input) = KzgIO::u32(input);
            check_child(b, index);
            match tag {6 => (Node::Add(a, b), input, 0, 0), 7 => (Node::Sub(a, b), input, 0, 0), 8 => (Node::Mul(a, b), input, 0, 0)}
          },
        }
      },
    }
  }

  fn nodes(input: KzgIO::Input, count: Field, index: Field, widths: [Field;8]) -> (Lists::List<Node>, KzgIO::Input, Field, Field) {
    match count {
      0 => (&(Lists::Node::Nil), input, 0, 0),
      _ => {
        let (head, input, main, fixed) = node(input, index, widths);
        let (tail, input, main_tail, fixed_tail) = nodes(input, count - 1, index + 1, widths);
        (&(Lists::Node::Cons(head, tail)), input,
          1 - (1 - main) * (1 - main_tail), 1 - (1 - fixed) * (1 - fixed_tail))
      },
    }
  }

  fn ids(input: KzgIO::Input, count: Field, bound: Field) -> (Lists::List<Field>, KzgIO::Input) {
    match count {
      0 => (&(Lists::Node::Nil), input),
      _ => {
        let (head, input) = KzgIO::u32(input); check_child(head, bound);
        let (tail, input) = ids(input, count - 1, bound);
        (&(Lists::Node::Cons(head, tail)), input)
      },
    }
  }

  fn lookups(input: KzgIO::Input, count: Field, bound: Field) -> (Lists::List<Lookup>, KzgIO::Input) {
    match count {
      0 => (&(Lists::Node::Nil), input),
      _ => {
        let (multiplicity, input) = KzgIO::u32(input); check_child(multiplicity, bound);
        let (width, input) = KzgIO::u32(input);
        let (args, input) = ids(input, width, bound);
        let (tail, input) = lookups(input, count - 1, bound);
        (&(Lists::Node::Cons(Lookup::Mk(multiplicity, args), tail)), input)
      },
    }
  }

  fn group_count(count: Field, size: Field) -> Field {
    match count {
      0 => 0,
      _ => match UInt32::less_than_fields(count, size) {
        1 => 1,
        0 => 1 + group_count(count - size, size),
      },
    }
  }

  fn quotient_degree(degree: Field, candidate: Field) -> Field {
    match UInt32::less_than_fields(degree, candidate + 2) {
      1 => candidate,
      0 => quotient_degree(degree, candidate * 2),
    }
  }

  fn supported_power(value: Field, candidate: Field, remaining: Field) -> () {
    match Fields::is_zero(value - candidate) {
      1 => (),
      0 => {assert_eq!(Fields::is_zero(remaining), 0, "KZG unsupported power of two"); supported_power(value, candidate * 2, remaining - 1)},
    }
  }

  inline fn field_max(a: Field, b: Field) -> Field {
    a + UInt32::less_than_fields(a, b) * (b - a)
  }

  inline fn prior_field(xs_rev: Lists::List<Field>, n: Field, child: Field) -> Field {
    Lists::lookup(xs_rev, n - 1 - child)
  }

  fn node_deg(nd: Node, ds: Lists::List<Field>, idx: Field) -> Field {
    match nd {
      Node::Const(_v) => 0,
      Node::Var(_s, _o, _c) => 1,
      Node::Public(_i) => 0,
      Node::First => 1,
      Node::Last => 1,
      Node::Transition => 0,
      Node::Add(a, b) => field_max(prior_field(ds, idx, a), prior_field(ds, idx, b)),
      Node::Sub(a, b) => field_max(prior_field(ds, idx, a), prior_field(ds, idx, b)),
      Node::Mul(a, b) => {
        let d = prior_field(ds, idx, a) + prior_field(ds, idx, b);
        UInt32::from_field(d);
        d
      },
      Node::Neg(a) => prior_field(ds, idx, a),
    }
  }

  fn build_degs(ns: Lists::List<Node>, ds: Lists::List<Field>, idx: Field) -> Lists::List<Field> {
    match *ns {
      Lists::Node::Nil => ds,
      Lists::Node::Cons(nd, rest) => {
        let d = node_deg(nd, ds, idx);
        build_degs(rest, &(Lists::Node::Cons(d, ds)), idx + 1)
      },
    }
  }

  fn node_tdeg(nd: Node, ts: Lists::List<Field>, idx: Field) -> Field {
    match nd {
      Node::Transition => 1,
      Node::Add(a, b) => field_max(prior_field(ts, idx, a), prior_field(ts, idx, b)),
      Node::Sub(a, b) => field_max(prior_field(ts, idx, a), prior_field(ts, idx, b)),
      Node::Mul(a, b) => {
        let d = prior_field(ts, idx, a) + prior_field(ts, idx, b);
        UInt32::from_field(d);
        d
      },
      Node::Neg(a) => prior_field(ts, idx, a),
      _ => 0,
    }
  }

  fn build_tdegs(ns: Lists::List<Node>, ts: Lists::List<Field>, idx: Field) -> Lists::List<Field> {
    match *ns {
      Lists::Node::Nil => ts,
      Lists::Node::Cons(nd, rest) => {
        let d = node_tdeg(nd, ts, idx);
        build_tdegs(rest, &(Lists::Node::Cons(d, ts)), idx + 1)
      },
    }
  }

  fn plain_prefix_len(ns: Lists::List<Node>, idx: Field) -> Field {
    match *ns {
      Lists::Node::Nil => idx,
      Lists::Node::Cons(nd, rest) => match nd {
        Node::Var(src, _o, _c) => match Fields::is_zero(src - 2) {
          1 => idx,
          0 => plain_prefix_len(rest, idx + 1),
        },
        Node::Public(_i) => idx,
        _ => plain_prefix_len(rest, idx + 1),
      },
    }
  }

  fn lookup_prefix_len(ns: Lists::List<Node>, idx: Field) -> Field {
    match *ns {
      Lists::Node::Nil => idx,
      Lists::Node::Cons(nd, rest) => match nd {
        Node::Var(src, _o, _c) => match Fields::is_zero(src - 2) {
          1 => idx,
          0 => lookup_prefix_len(rest, idx + 1),
        },
        Node::Public(_i) => idx,
        Node::First => idx,
        Node::Last => idx,
        Node::Transition => idx,
        _ => lookup_prefix_len(rest, idx + 1),
      },
    }
  }

  fn check_roots(roots: Lists::List<Field>, degs: Lists::List<Field>, tdegs: Lists::List<Field>,
      n: Field, cap: Field, acc: Field) -> Field {
    match *roots {
      Lists::Node::Nil => acc,
      Lists::Node::Cons(r, rest) => {
        assert_eq!(UInt32::less_than_fields(prior_field(tdegs, n, r), cap), 1,
          "KZG constraint exceeds quotient degree");
        check_roots(rest, degs, tdegs, n, cap, field_max(acc, prior_field(degs, n, r)))
      },
    }
  }

  fn args_max_deg(args: Lists::List<Field>, degs: Lists::List<Field>, n: Field, acc: Field) -> Field {
    match *args {
      Lists::Node::Nil => acc,
      Lists::Node::Cons(a, rest) => args_max_deg(rest, degs, n, field_max(acc, prior_field(degs, n, a))),
    }
  }

  fn lkp_group_p1(lks: Lists::List<Lookup>, rem: Field, degs: Lists::List<Field>, n: Field, sum: Field)
      -> (Lists::List<Lookup>, Lists::List<Field>, Field) {
    match rem {
      0 => (lks, &(Lists::Node::Nil), sum),
      _ => match *lks {
        Lists::Node::Nil => (lks, &(Lists::Node::Nil), sum),
        Lists::Node::Cons(lk, rest) => {
          let Lookup::Mk(_m, args) = lk;
          let md_l = args_max_deg(args, degs, n, 0);
          let s1 = sum + md_l;
          UInt32::from_field(s1);
          let (after, mds, total) = lkp_group_p1(rest, rem - 1, degs, n, s1);
          (after, &(Lists::Node::Cons(md_l, mds)), total)
        },
      },
    }
  }

  fn lkp_group_p2(lks: Lists::List<Lookup>, mds: Lists::List<Field>, degs: Lists::List<Field>,
      n: Field, total: Field, best: Field) -> Field {
    match *mds {
      Lists::Node::Nil => best,
      Lists::Node::Cons(md_l, mrest) => {
        let Lists::Node::Cons(lk, lrest) = *lks;
        let Lookup::Mk(m, _args) = lk;
        let term = prior_field(degs, n, m) + (total - md_l);
        UInt32::from_field(term);
        lkp_group_p2(lrest, mrest, degs, n, total, field_max(best, term))
      },
    }
  }

  fn derive_lookup_deg(lks: Lists::List<Lookup>, k: Field, degs: Lists::List<Field>, n: Field, best: Field) -> Field {
    match *lks {
      Lists::Node::Nil => best,
      Lists::Node::Cons(_lk, _rest) => {
        let (after, mds, total) = lkp_group_p1(lks, k, degs, n, 0);
        let prod = total + 1;
        UInt32::from_field(prod);
        let b1 = field_max(best, prod);
        let b2 = lkp_group_p2(lks, mds, degs, n, total, b1);
        derive_lookup_deg(after, k, degs, n, b2)
      },
    }
  }

  fn circuits(input: KzgIO::Input, count: Field, budget: Field, max_log: Field) -> (Lists::List<Circuit>, KzgIO::Input) {
    match count {
      0 => (&(Lists::Node::Nil), input),
      _ => {
        let (m0, input) = KzgIO::u32(input);
        let (m1, input) = KzgIO::u32(input);
        let (m2, input) = KzgIO::u32(input);
        let (m3, input) = KzgIO::u32(input);
        let (m4, input) = KzgIO::u32(input);
        let (m5, input) = KzgIO::u32(input);
        let (m6, input) = KzgIO::u32(input);
        let (m7, input) = KzgIO::u32(input);
        let shape = [m0,m1,m2,m3,m4,m5,m6,m7];
        assert_eq!(Fields::is_zero(m4), 0, "KZG zero main width");
        assert_eq!(UInt32::less_than_fields(0, m6), 1, "zero KZG lookup group size");
        assert_eq!(UInt32::less_than_fields(m6, 9), 1, "KZG lookup group too large");
        assert_eq!(UInt32::less_than_fields(m1, budget + 2), 1, "KZG quotient budget exceeded");
        assert_eq!(m7, quotient_degree(m1, 1), "KZG quotient degree metadata");
        assert_eq!(Fields::is_zero(m2), Fields::is_zero(m3), "KZG fixed shape metadata");
        match m2 { 0 => (), _ => supported_power(m2, 1, max_log) };
        let (node_count, input) = KzgIO::u32(input);
        let (nodes, input, main_next, fixed_next) = nodes(input, node_count, 0, shape);
        let plain_len = plain_prefix_len(nodes, 0);
        let lkp_len = lookup_prefix_len(nodes, 0);
        let (root_count, input) = KzgIO::u32(input);
        let (roots, input) = ids(input, root_count, plain_len);
        let (lookup_count, input) = KzgIO::u32(input);
        let (lookups, input) = lookups(input, lookup_count, lkp_len);
        let groups = group_count(lookup_count, m6);
        let groups = groups + Fields::is_zero(groups);
        assert_eq!(m5, groups, "KZG stage-two width metadata");
        assert_eq!(m0, root_count + groups, "KZG constraint count metadata");
        let degs = build_degs(nodes, &(Lists::Node::Nil), 0);
        let tdegs = build_tdegs(nodes, &(Lists::Node::Nil), 0);
        let user_md = check_roots(roots, degs, tdegs, node_count, m7 + 1, 0);
        let lkp_md = derive_lookup_deg(lookups, m6, degs, node_count, 1);
        assert_eq!(m1, field_max(user_md, lkp_md), "KZG max constraint degree metadata");
        let (tail, input) = circuits(input, count - 1, budget, max_log);
        (&(Lists::Node::Cons(Circuit::Mk(shape, nodes, roots, lookups, main_next, fixed_next), tail)), input)
      },
    }
  }

  fn scalars(input: KzgIO::Input, count: Field) -> (Lists::List<Field>, KzgIO::Input) {
    match count {
      0 => (&(Lists::Node::Nil), input),
      _ => {
        let (words, offset) = input;
        match offset {
          0 => {let (values, rest) = scalars_at0(words, count); (values, (rest, 0))},
          1 => {let (values, rest) = scalars_at1(words, count); (values, (rest, 1))},
          2 => {let (values, rest) = scalars_at2(words, count); (values, (rest, 2))},
          3 => {let (values, rest) = scalars_at3(words, count); (values, (rest, 3))},
        }
      },
    }
  }

  fn scalars_at0(words: KzgIO::Words, count: Field) -> (Lists::List<Field>, KzgIO::Words) {
    match count {
      0 => (&(Lists::Node::Nil), words),
      _ => {
        let (bytes, words) = KzgIO::read32_at0(words); let head = KzgIO::scalar_from_bytes(bytes);
        let (tail, words) = scalars_at0(words, count - 1);
        (&(Lists::Node::Cons(head, tail)), words)
      },
    }
  }

  fn scalars_at1(words: KzgIO::Words, count: Field) -> (Lists::List<Field>, KzgIO::Words) {
    match count {
      0 => (&(Lists::Node::Nil), words),
      _ => {
        let (bytes, words) = KzgIO::read32_at1(words); let head = KzgIO::scalar_from_bytes(bytes);
        let (tail, words) = scalars_at1(words, count - 1);
        (&(Lists::Node::Cons(head, tail)), words)
      },
    }
  }

  fn scalars_at2(words: KzgIO::Words, count: Field) -> (Lists::List<Field>, KzgIO::Words) {
    match count {
      0 => (&(Lists::Node::Nil), words),
      _ => {
        let (bytes, words) = KzgIO::read32_at2(words); let head = KzgIO::scalar_from_bytes(bytes);
        let (tail, words) = scalars_at2(words, count - 1);
        (&(Lists::Node::Cons(head, tail)), words)
      },
    }
  }

  fn scalars_at3(words: KzgIO::Words, count: Field) -> (Lists::List<Field>, KzgIO::Words) {
    match count {
      0 => (&(Lists::Node::Nil), words),
      _ => {
        let (bytes, words) = KzgIO::read32_at3(words); let head = KzgIO::scalar_from_bytes(bytes);
        let (tail, words) = scalars_at3(words, count - 1);
        (&(Lists::Node::Cons(head, tail)), words)
      },
    }
  }

  fn points(input: KzgIO::Input, count: Field) -> (Lists::List<BLS12381G1::Point>, KzgIO::Input) {
    match count {
      0 => (&(Lists::Node::Nil), input),
      _ => {let (head, input) = KzgIO::point(input); let (tail, input) = points(input, count - 1);
        (&(Lists::Node::Cons(head, tail)), input)},
    }
  }

  fn tags(input: KzgIO::Input, count: Field) -> (Lists::List<Field>, KzgIO::Input) {
    match count {
      0 => (&(Lists::Node::Nil), input),
      _ => {let (head, input) = KzgIO::tag(input); let (tail, input) = tags(input, count - 1);
        (&(Lists::Node::Cons(head, tail)), input)},
    }
  }

  fn scalar_rows(input: KzgIO::Input, count: Field) -> (Lists::List<Lists::List<Field>>, KzgIO::Input) {
    match count {
      0 => (&(Lists::Node::Nil), input),
      _ => {let (width, input) = KzgIO::u32(input); let (head, input) = scalars(input, width);
        let (tail, input) = scalar_rows(input, count - 1); (&(Lists::Node::Cons(head, tail)), input)},
    }
  }

  fn point_rows(input: KzgIO::Input, count: Field) -> (Lists::List<Lists::List<BLS12381G1::Point>>, KzgIO::Input) {
    match count {
      0 => (&(Lists::Node::Nil), input),
      _ => {let (width, input) = KzgIO::u32(input); let (head, input) = points(input, width);
        let (tail, input) = point_rows(input, count - 1); (&(Lists::Node::Cons(head, tail)), input)},
    }
  }

  fn opening_matrices(input: KzgIO::Input, count: Field) -> (Lists::List<Lists::List<Lists::List<Field>>>, KzgIO::Input) {
    match count {
      0 => (&(Lists::Node::Nil), input),
      _ => {let (width, input) = KzgIO::u32(input); let (head, input) = scalar_rows(input, width);
        let (tail, input) = opening_matrices(input, count - 1); (&(Lists::Node::Cons(head, tail)), input)},
    }
  }

  inline fn commitment(input: KzgIO::Input) -> (Commitment, KzgIO::Input) {
    let (count, input) = KzgIO::u32(input); point_rows(input, count)
  }
  inline fn openings(input: KzgIO::Input) -> (Openings, KzgIO::Input) {
    let (count, input) = KzgIO::u32(input); opening_matrices(input, count)
  }

  fn fixed(input: KzgIO::Input) -> Fixed {
    let (tag, input) = KzgIO::tag(input);
    match tag {
      0 => {KzgIO::finish(input); Fixed::None},
      1 => {let (fixed, input) = commitment(input); KzgIO::finish(input); Fixed::Some(fixed)},
    }
  }

  fn fixed_open(input: KzgIO::Input) -> FixedOpen {
    let (tag, input) = KzgIO::tag(input);
    match tag {
      0 => {KzgIO::finish(input); FixedOpen::None},
      1 => {let (fixed_open, input) = openings(input); KzgIO::finish(input); FixedOpen::Some(fixed_open)},
    }
  }

  inline fn key(input: KzgIO::Input) -> Key {
    let input = KzgIO::magic(input, [73,88,65,85,75,89,48,49]);
    let (seed, input) = KzgIO::blob(input);
    let (max_log, input) = KzgIO::u32(input);
    assert_eq!(UInt32::less_than_fields(max_log, 33), 1, "KZG trace cap exceeds Fr domain");
    assert_eq!(UInt32::less_than_fields(0, max_log), 1, "KZG trace cap below two rows");
    let (budget, input) = KzgIO::u32(input);
    supported_power(budget, 1, 32);
    let (generator, input) = KzgIO::point(input);
    let (_gx, _gy, g_inf) = BLS12381G1::coordinates(generator);
    assert_eq!(g_inf, 0, "KZG infinity generator");
    let (anchors, input) = KzgIO::read_bytes(input, 192);
    let (count, input) = KzgIO::u32(input);
    assert_eq!(Fields::is_zero(count), 0, "empty KZG system");
    let (circuits, input) = circuits(input, count, budget, max_log);
    Key::Mk(seed, max_log, budget, generator, anchors, circuits, fixed(input))
  }

  inline fn proof(input: KzgIO::Input) -> Proof {
    let input = KzgIO::magic(input, [73,88,65,85,80,70,48,49]);
    let (count, input) = KzgIO::u32(input); let (active, input) = tags(input, count);
    let (count, input) = KzgIO::u32(input); let (logs, input) = tags(input, count);
    let (main, input) = commitment(input); let (stage2, input) = commitment(input);
    let (quotient, input) = commitment(input);
    let (count, input) = KzgIO::u32(input); let (accumulators, input) = scalars(input, count);
    let (count, input) = KzgIO::u32(input); let (witnesses, input) = points(input, count);
    let (main_open, input) = openings(input); let (stage2_open, input) = openings(input);
    let (quotient_open, input) = openings(input);
    Proof::Mk(active,logs,main,stage2,quotient,accumulators,witnesses,main_open,stage2_open,quotient_open,fixed_open(input))
  }

  inline fn claims(input: KzgIO::Input) -> Lists::List<Lists::List<Field>> {
    let input = KzgIO::magic(input, [73,88,65,85,67,76,48,49]);
    let (count, input) = KzgIO::u32(input);
    let (claims, input) = scalar_rows(input, count); KzgIO::finish(input); claims
  }

  inline fn policy(input: KzgIO::Input) -> Policy {
    let input = KzgIO::magic(input, [73,88,65,85,75,76,48,49]);
    let (anchors, input) = KzgIO::read_bytes(input, 192);
    let (gl_digest, input) = KzgIO::digest(input); let (gl_entry, input) = KzgIO::u32(input);
    let (bn_digest, input) = KzgIO::digest(input); let (bn_entry, input) = KzgIO::u32(input);
    KzgIO::finish(input); Policy::Mk(anchors,gl_digest,gl_entry,bn_digest,bn_entry)
  }
}
⟧

end MultiStark.BLS.Source

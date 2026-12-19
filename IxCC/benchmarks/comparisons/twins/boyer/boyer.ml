(* IxCC benchmark twin, OCaml: fixture `boyer` (rung K3).

   Ports IxCC/benchmarks/fixtures/boyer/Boyer.lean: Gabriel / CompCert / CakeML
   / nofib / MLton Boyer-Moore term-rewriting tautology prover.

   Numeric domain: OCaml int (63-bit signed); test n = 6 (191794),
   bench n = 300 (9589700).

   Build: ocamlfind ocamlopt -O3 boyer.ml -o boyer *)

let sym_false = 0
let sym_true = 1
let sym_if = 2
let sym_not = 3
let sym_and = 4
let sym_or = 5
let sym_implies = 6
let sym_iff = 7
let sym_equal = 8
let sym_zero = 9
let sym_one = 10
let sym_two = 11
let sym_add1 = 12
let sym_sub1 = 13
let sym_zerop = 14
let sym_fix = 15
let sym_numberp = 16
let sym_plus = 17
let sym_difference = 18
let sym_times = 19
let sym_quotient = 20
let sym_remainder = 21
let sym_lessp = 22
let sym_nil = 23
let sym_cons = 24
let sym_append = 25
let sym_reverse = 26
let sym_member = 27
let sym_length = 28
let sym_f = 29
let sym_a = 30
let sym_b = 31
let sym_c = 32
let sym_d = 33
let sym_x = 34
let sym_y = 35
let sym_boolean = 36

type term =
  | Var of int
  | Prop of int * term list

let v0 = Var 0
let v1 = Var 1
let v2 = Var 2
let v3 = Var 3
let v4 = Var 4

let p0 h = Prop (h, [])
let p1 h a = Prop (h, [ a ])
let p2 h a b = Prop (h, [ a; b ])
let p3 h a b c = Prop (h, [ a; b; c ])

let t_false = p0 sym_false
let t_true = p0 sym_true
let t_zero = p0 sym_zero
let t_one = p0 sym_one
let t_two = p0 sym_two
let t_nil = p0 sym_nil
let t_a = p0 sym_a
let t_b = p0 sym_b
let t_c = p0 sym_c
let t_d = p0 sym_d
let t_x = p0 sym_x
let t_y = p0 sym_y

let rec term_eq a b =
  match (a, b) with
  | Var x, Var y -> x = y
  | Prop (h1, a1), Prop (h2, a2) -> h1 = h2 && terms_eq a1 a2
  | _ -> false

and terms_eq a b =
  match (a, b) with
  | [], [] -> true
  | x :: xs, y :: ys -> term_eq x y && terms_eq xs ys
  | _ -> false

let rec term_size = function
  | Var _ -> 1
  | Prop (_, args) -> 1 + terms_size args

and terms_size = function
  | [] -> 0
  | t :: ts -> term_size t + terms_size ts

let rec lookup_subst v = function
  | [] -> None
  | (w, t) :: rest -> if v = w then Some t else lookup_subst v rest

let rec apply_subst s = function
  | Var v -> (match lookup_subst v s with Some t -> t | None -> Var v)
  | Prop (h, args) -> Prop (h, apply_subst_list s args)

and apply_subst_list s = function
  | [] -> []
  | t :: ts -> apply_subst s t :: apply_subst_list s ts

let rec one_way_unify1 s pat t =
  match (pat, t) with
  | Var v, t -> (
      match lookup_subst v s with
      | Some t' -> if term_eq t t' then Some s else None
      | None -> Some ((v, t) :: s))
  | Prop (h1, a1), Prop (h2, a2) -> if h1 = h2 then one_way_unify_list s a1 a2 else None
  | _ -> None

and one_way_unify_list s ps ts =
  match (ps, ts) with
  | [], [] -> Some s
  | p :: ps, t :: ts -> (
      match one_way_unify1 s p t with
      | Some s' -> one_way_unify_list s' ps ts
      | None -> None)
  | _ -> None

let lemmas_implies = [ (p2 sym_implies v0 v1, p3 sym_if v0 (p3 sym_if v1 t_true t_false) t_true) ]
let lemmas_and = [ (p2 sym_and v0 v1, p3 sym_if v0 (p3 sym_if v1 t_true t_false) t_false) ]
let lemmas_or = [ (p2 sym_or v0 v1, p3 sym_if v0 t_true (p3 sym_if v1 t_true t_false)) ]
let lemmas_not = [ (p1 sym_not v0, p3 sym_if v0 t_false t_true) ]
let lemmas_iff = [ (p2 sym_iff v0 v1, p2 sym_and (p2 sym_implies v0 v1) (p2 sym_implies v1 v0)) ]
let lemmas_boolean = [ (p1 sym_boolean v0, p2 sym_or (p2 sym_equal v0 t_true) (p2 sym_equal v0 t_false)) ]
let lemmas_if = [ (p3 sym_if (p3 sym_if v0 v1 v2) v3 v4, p3 sym_if v0 (p3 sym_if v1 v3 v4) (p3 sym_if v2 v3 v4)) ]

let lemmas_equal =
  [ (p2 sym_equal (p2 sym_plus v0 v1) t_zero, p2 sym_and (p1 sym_zerop v0) (p1 sym_zerop v1));
    (p2 sym_equal (p2 sym_plus v0 v1) (p2 sym_plus v0 v2), p2 sym_equal (p1 sym_fix v1) (p1 sym_fix v2));
    (p2 sym_equal t_zero (p2 sym_difference v0 v1), p1 sym_not (p2 sym_lessp v1 v0));
    (p2 sym_equal v0 (p2 sym_difference v0 v1), p2 sym_and (p1 sym_numberp v0) (p2 sym_or (p2 sym_equal v0 t_zero) (p1 sym_zerop v1)));
    (p2 sym_equal (p2 sym_times v0 v1) t_zero, p2 sym_or (p1 sym_zerop v0) (p1 sym_zerop v1));
    (p2 sym_equal (p2 sym_append v0 v1) (p2 sym_append v0 v2), p2 sym_equal v1 v2);
    (p2 sym_equal v1 (p2 sym_times v0 v1), p2 sym_or (p2 sym_equal v1 t_zero) (p2 sym_and (p1 sym_numberp v1) (p2 sym_equal v0 t_one)));
    (p2 sym_equal v0 (p2 sym_times v0 v1), p2 sym_or (p2 sym_equal v0 t_zero) (p2 sym_and (p1 sym_numberp v0) (p2 sym_equal v1 t_one)));
    (p2 sym_equal (p2 sym_times v0 v1) t_one,
     p2 sym_and (p1 sym_not (p2 sym_equal v0 t_zero))
       (p2 sym_and (p1 sym_not (p2 sym_equal v1 t_zero))
         (p2 sym_and (p1 sym_numberp v0)
           (p2 sym_and (p1 sym_numberp v1)
             (p2 sym_and (p2 sym_equal (p1 sym_sub1 v0) t_zero)
                         (p2 sym_equal (p1 sym_sub1 v1) t_zero))))));
    (p2 sym_equal (p2 sym_difference v0 v1) (p2 sym_difference v2 v1),
     p3 sym_if (p2 sym_lessp v0 v1) (p1 sym_not (p2 sym_lessp v1 v2))
       (p3 sym_if (p2 sym_lessp v2 v1) (p1 sym_not (p2 sym_lessp v1 v0))
         (p2 sym_equal (p1 sym_fix v0) (p1 sym_fix v2))));
    (p2 sym_equal (p2 sym_lessp v0 v1) v2, p3 sym_if (p2 sym_lessp v0 v1) (p2 sym_equal t_true v2) (p2 sym_equal t_false v2));
    (p2 sym_equal v0 v0, t_true);
    (p2 sym_equal t_true t_false, t_false);
    (p2 sym_equal t_false t_true, t_false) ]

let lemmas_plus =
  [ (p2 sym_plus (p2 sym_plus v0 v1) v2, p2 sym_plus v0 (p2 sym_plus v1 v2));
    (p2 sym_plus (p2 sym_remainder v0 v1) (p2 sym_times v1 (p2 sym_quotient v0 v1)), p1 sym_fix v0);
    (p2 sym_plus v0 (p1 sym_add1 v1), p3 sym_if (p1 sym_numberp v1) (p1 sym_add1 (p2 sym_plus v0 v1)) (p1 sym_add1 v0));
    (p2 sym_plus v0 t_zero, p1 sym_fix v0);
    (p2 sym_plus t_zero v0, p1 sym_fix v0) ]

let lemmas_difference =
  [ (p2 sym_difference v0 v0, t_zero);
    (p2 sym_difference (p2 sym_plus v0 v1) v0, p1 sym_fix v1);
    (p2 sym_difference (p2 sym_plus v1 v0) v0, p1 sym_fix v1);
    (p2 sym_difference (p2 sym_plus v0 v1) (p2 sym_plus v0 v2), p2 sym_difference v1 v2);
    (p2 sym_difference (p2 sym_times v1 v2) (p2 sym_times v1 v0), p2 sym_times v1 (p2 sym_difference v2 v0));
    (p2 sym_difference (p1 sym_add1 (p2 sym_plus v1 v2)) v2, p1 sym_add1 v1);
    (p2 sym_difference (p1 sym_add1 (p1 sym_add1 v0)) t_two, p1 sym_fix v0) ]

let lemmas_times =
  [ (p2 sym_times v0 (p2 sym_plus v1 v2), p2 sym_plus (p2 sym_times v0 v1) (p2 sym_times v0 v2));
    (p2 sym_times (p2 sym_times v0 v1) v2, p2 sym_times v0 (p2 sym_times v1 v2));
    (p2 sym_times v0 (p2 sym_difference v2 v3), p2 sym_difference (p2 sym_times v2 v0) (p2 sym_times v3 v0));
    (p2 sym_times v0 (p1 sym_add1 v1), p3 sym_if (p1 sym_numberp v1) (p2 sym_plus v0 (p2 sym_times v0 v1)) (p1 sym_fix v0)) ]

let lemmas_remainder =
  [ (p2 sym_remainder v0 t_one, t_zero);
    (p2 sym_remainder v0 v0, t_zero);
    (p2 sym_remainder (p2 sym_times v0 v1) v0, t_zero);
    (p2 sym_remainder (p2 sym_times v0 v1) v1, t_zero) ]

let lemmas_quotient =
  [ (p2 sym_quotient (p2 sym_plus v0 (p2 sym_plus v0 v1)) t_two, p2 sym_plus v0 (p2 sym_quotient v1 t_two));
    (p2 sym_quotient (p2 sym_times v1 v0) v1, p3 sym_if (p1 sym_zerop v1) t_zero (p1 sym_fix v0)) ]

let lemmas_lessp =
  [ (p2 sym_lessp (p2 sym_remainder v0 v1) v1, p1 sym_not (p1 sym_zerop v1));
    (p2 sym_lessp (p2 sym_quotient v0 v1) v0,
     p2 sym_and (p1 sym_not (p1 sym_zerop v0))
       (p3 sym_if (p1 sym_zerop v1) t_true (p1 sym_not (p2 sym_equal v1 t_one))));
    (p2 sym_lessp (p2 sym_remainder v0 v1) v0,
     p2 sym_and (p1 sym_not (p1 sym_zerop v1))
       (p2 sym_and (p1 sym_not (p1 sym_zerop v0)) (p1 sym_not (p2 sym_lessp v0 v1))));
    (p2 sym_lessp (p2 sym_plus v0 v1) (p2 sym_plus v0 v2), p2 sym_lessp v1 v2);
    (p2 sym_lessp (p2 sym_times v0 v2) (p2 sym_times v1 v2), p2 sym_and (p1 sym_not (p1 sym_zerop v2)) (p2 sym_lessp v0 v1));
    (p2 sym_lessp v1 (p2 sym_plus v0 v1), p1 sym_not (p1 sym_zerop v0)) ]

let lemmas_zerop = [ (p1 sym_zerop v0, p2 sym_equal v0 t_zero) ]
let lemmas_fix = [ (p1 sym_fix v0, p3 sym_if (p1 sym_numberp v0) v0 t_zero) ]

let lemmas_numberp =
  [ (p1 sym_numberp (p2 sym_plus v0 v1), t_true);
    (p1 sym_numberp (p2 sym_times v0 v1), t_true);
    (p1 sym_numberp (p2 sym_difference v0 v1), t_true);
    (p1 sym_numberp (p2 sym_remainder v0 v1), t_true);
    (p1 sym_numberp (p2 sym_quotient v0 v1), t_true);
    (p1 sym_numberp (p1 sym_length v0), t_true);
    (p1 sym_numberp (p1 sym_add1 v0), t_true);
    (p1 sym_numberp t_zero, t_true) ]

let lemmas_append =
  [ (p2 sym_append (p2 sym_append v0 v1) v2, p2 sym_append v0 (p2 sym_append v1 v2));
    (p2 sym_append v0 t_nil, v0) ]

let lemmas_reverse =
  [ (p1 sym_reverse (p2 sym_append v0 v1), p2 sym_append (p1 sym_reverse v1) (p1 sym_reverse v0));
    (p1 sym_reverse t_nil, t_nil) ]

let lemmas_member =
  [ (p2 sym_member v0 (p2 sym_append v1 v2), p2 sym_or (p2 sym_member v0 v1) (p2 sym_member v0 v2));
    (p2 sym_member v0 (p1 sym_reverse v1), p2 sym_member v0 v1);
    (p2 sym_member v0 t_nil, t_false) ]

let lemmas_length =
  [ (p1 sym_length (p1 sym_reverse v0), p1 sym_length v0);
    (p1 sym_length (p2 sym_append v0 v1), p2 sym_plus (p1 sym_length v0) (p1 sym_length v1)) ]

let lemmas_for head =
  if head = sym_implies then lemmas_implies
  else if head = sym_and then lemmas_and
  else if head = sym_or then lemmas_or
  else if head = sym_not then lemmas_not
  else if head = sym_iff then lemmas_iff
  else if head = sym_boolean then lemmas_boolean
  else if head = sym_if then lemmas_if
  else if head = sym_equal then lemmas_equal
  else if head = sym_plus then lemmas_plus
  else if head = sym_difference then lemmas_difference
  else if head = sym_times then lemmas_times
  else if head = sym_remainder then lemmas_remainder
  else if head = sym_quotient then lemmas_quotient
  else if head = sym_lessp then lemmas_lessp
  else if head = sym_zerop then lemmas_zerop
  else if head = sym_fix then lemmas_fix
  else if head = sym_numberp then lemmas_numberp
  else if head = sym_append then lemmas_append
  else if head = sym_reverse then lemmas_reverse
  else if head = sym_member then lemmas_member
  else if head = sym_length then lemmas_length
  else []

let rec rewrite_with_lemmas rewr term = function
  | [] -> term
  | (lhs, rhs) :: rest -> (
      match one_way_unify1 [] lhs term with
      | Some s -> rewr (apply_subst s rhs)
      | None -> rewrite_with_lemmas rewr term rest)

let rec rewrite fuel = function
  | t when fuel = 0 -> t
  | Var v -> Var v
  | Prop (h, args) ->
      let rec map_args = function
        | [] -> []
        | a :: rest -> rewrite (fuel - 1) a :: map_args rest
      in
      let t' = Prop (h, map_args args) in
      rewrite_with_lemmas (rewrite (fuel - 1)) t' (lemmas_for h)

let rec mem_term x = function
  | [] -> false
  | y :: ys -> term_eq x y || mem_term x ys

let truep x lst =
  match x with Prop (h, []) -> if h = sym_true then true else mem_term x lst | _ -> mem_term x lst

let falsep x lst =
  match x with Prop (h, []) -> if h = sym_false then true else mem_term x lst | _ -> mem_term x lst

let rec tautologyp fuel x true_lst false_lst =
  if fuel = 0 then false
  else if truep x true_lst then true
  else if falsep x false_lst then false
  else
    match x with
    | Prop (h, [ a; b; c ]) when h = sym_if ->
        if truep a true_lst then tautologyp (fuel - 1) b true_lst false_lst
        else if falsep a false_lst then tautologyp (fuel - 1) c true_lst false_lst
        else
          tautologyp (fuel - 1) b (a :: true_lst) false_lst
          && tautologyp (fuel - 1) c true_lst (a :: false_lst)
    | _ -> false

let tautp t =
  let r = rewrite 128 t in
  (tautologyp 256 r [] [], term_size r)

let gabriel_subst =
  [ (0, p1 sym_f (p2 sym_plus (p2 sym_plus t_a t_b) (p2 sym_plus t_c t_zero)));
    (1, p1 sym_f (p2 sym_times (p2 sym_times t_a t_b) (p2 sym_plus t_c t_d)));
    (2, p1 sym_f (p1 sym_reverse (p2 sym_append (p2 sym_append t_a t_b) t_nil)));
    (3, p2 sym_equal (p2 sym_plus t_a t_b) (p2 sym_difference t_x t_y));
    (4, p2 sym_lessp (p2 sym_remainder t_a t_b) (p2 sym_member t_a (p1 sym_length t_b))) ]

let gabriel_formula =
  p2 sym_implies
    (p2 sym_and (p2 sym_implies v0 v1)
      (p2 sym_and (p2 sym_implies v1 v2)
        (p2 sym_and (p2 sym_implies v2 v3) (p2 sym_implies v3 v4))))
    (p2 sym_implies v0 v4)

let contrapositive_formula =
  p2 sym_implies
    (p2 sym_and (p2 sym_implies v0 v1) (p2 sym_implies v1 v2))
    (p2 sym_implies (p1 sym_not v2) (p1 sym_not v0))

let non_taut_formula =
  p2 sym_implies
    (p2 sym_and (p2 sym_implies v0 v1) (p2 sym_implies v2 v3))
    (p2 sym_implies v0 v4)

let mk_obligation idx =
  match idx mod 3 with
  | 0 -> apply_subst gabriel_subst gabriel_formula
  | 1 -> apply_subst gabriel_subst contrapositive_formula
  | _ -> apply_subst gabriel_subst non_taut_formula

let entry n =
  let iters = if n = 0 then 1 else n in
  let acc = ref 0 in
  for idx = 0 to iters - 1 do
    let ok, sz = tautp (mk_obligation idx) in
    acc := !acc + (sz * 3) + if ok then 1 else 0
  done;
  !acc

let usage () =
  prerr_endline "usage: boyer N";
  exit 1

let nat_arg s =
  if s <> "" && String.for_all (fun c -> c >= '0' && c <= '9') s then
    match int_of_string_opt s with Some n -> n | None -> usage ()
  else usage ()

let () =
  match Sys.argv with
  | [| _; n |] -> Printf.printf "%d\n" (entry (nat_arg n))
  | _ -> usage ()

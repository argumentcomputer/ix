(* IxCC benchmark twin, OCaml: fixture `knuth-bendix` (rung K3).

   Ports IxCC/benchmarks/fixtures/knuth-bendix/KnuthBendix.lean: exception-free
   Knuth-Bendix completion (`kb_no_exc`) of the free-group axioms under RPO
   (`U < * < I`, left-to-right lexicographic status).

   Numeric domain: OCaml int (63-bit signed); test n = 10 (118896),
   bench n = 1500 (17834500).

   Build: ocamlfind ocamlopt -O3 knuth_bendix.ml -o knuth_bendix *)

let sym_u = 0
let sym_mul = 1
let sym_inv = 2
let sym_a = 3
let sym_b = 4
let sym_c = 5

type term =
  | Var of int
  | App of int * term list

type rule = { lhs : term; rhs : term }

let rec term_eq a b =
  match (a, b) with
  | Var x, Var y -> x = y
  | App (f1, a1), App (f2, a2) -> f1 = f2 && terms_eq a1 a2
  | _ -> false

and terms_eq a b =
  match (a, b) with
  | [], [] -> true
  | x :: xs, y :: ys -> term_eq x y && terms_eq xs ys
  | _ -> false

let rec term_size = function
  | Var _ -> 1
  | App (_, args) -> 1 + terms_size args

and terms_size = function
  | [] -> 0
  | t :: ts -> term_size t + terms_size ts

let rec occurs v = function
  | Var w -> v = w
  | App (_, args) -> occurs_list v args

and occurs_list v = function
  | [] -> false
  | t :: ts -> occurs v t || occurs_list v ts

let rec max_var = function
  | Var v -> v + 1
  | App (_, args) -> max_var_list args

and max_var_list = function
  | [] -> 0
  | t :: ts -> max (max_var t) (max_var_list ts)

let rec shift_vars d = function
  | Var v -> Var (v + d)
  | App (f, args) -> App (f, shift_vars_list d args)

and shift_vars_list d = function
  | [] -> []
  | t :: ts -> shift_vars d t :: shift_vars_list d ts

let rec lookup_subst v = function
  | [] -> None
  | (w, t) :: rest -> if v = w then Some t else lookup_subst v rest

let rec apply_subst s = function
  | Var v -> (match lookup_subst v s with Some t -> t | None -> Var v)
  | App (f, args) -> App (f, apply_subst_list s args)

and apply_subst_list s = function
  | [] -> []
  | t :: ts -> apply_subst s t :: apply_subst_list s ts

let rec subst_one v rep = function
  | Var w -> if v = w then rep else Var w
  | App (f, args) -> App (f, subst_one_list v rep args)

and subst_one_list v rep = function
  | [] -> []
  | t :: ts -> subst_one v rep t :: subst_one_list v rep ts

let rec match_term s pat t =
  match (pat, t) with
  | Var v, t -> (
      match lookup_subst v s with
      | None -> Some ((v, t) :: s)
      | Some t' -> if term_eq t t' then Some s else None)
  | App (f1, a1), App (f2, a2) -> if f1 = f2 then match_args s a1 a2 else None
  | _ -> None

and match_args s ps ts =
  match (ps, ts) with
  | [], [] -> Some s
  | p :: ps, t :: ts -> (
      match match_term s p t with
      | Some s' -> match_args s' ps ts
      | None -> None)
  | _ -> None

let rec zip_terms a b =
  match (a, b) with
  | [], [] -> Some []
  | x :: xs, y :: ys -> (
      match zip_terms xs ys with
      | Some rest -> Some ((x, y) :: rest)
      | None -> None)
  | _ -> None

let rec map_subst_pairs v rep = function
  | [] -> []
  | (a, b) :: rest -> (subst_one v rep a, subst_one v rep b) :: map_subst_pairs v rep rest

let rec map_subst_env v rep = function
  | [] -> []
  | (w, t) :: rest -> (w, subst_one v rep t) :: map_subst_env v rep rest

let rec unify_loop fuel wl s =
  if fuel = 0 then None
  else
    match wl with
    | [] -> Some s
    | (t1, t2) :: rest ->
        if term_eq t1 t2 then unify_loop (fuel - 1) rest s
        else
          match (t1, t2) with
          | Var v, t ->
              if occurs v t then None
              else unify_loop (fuel - 1) (map_subst_pairs v t rest) ((v, t) :: map_subst_env v t s)
          | t, Var v ->
              if occurs v t then None
              else unify_loop (fuel - 1) (map_subst_pairs v t rest) ((v, t) :: map_subst_env v t s)
          | App (f1, a1), App (f2, a2) ->
              if f1 = f2 then
                match zip_terms a1 a2 with
                | Some pairs -> unify_loop (fuel - 1) (pairs @ rest) s
                | None -> None
              else None

let unify t1 t2 = unify_loop 128 [ (t1, t2) ] []

let rec rpo_gt fuel s0 t0 =
  if fuel = 0 then false
  else
    match s0 with
    | Var _ -> false
    | App (fs, sargs) ->
        let rec any_sub = function
          | [] -> false
          | si :: sis -> term_eq si t0 || rpo_gt (fuel - 1) si t0 || any_sub sis
        in
        if any_sub sargs then true
        else
          match t0 with
          | Var _ -> false
          | App (ft, targs) ->
              let rec all_gt = function
                | [] -> true
                | tj :: tjs -> rpo_gt (fuel - 1) s0 tj && all_gt tjs
              in
              let rec lex_gt xs ys =
                match (xs, ys) with
                | x :: xs, y :: ys ->
                    if term_eq x y then lex_gt xs ys else rpo_gt (fuel - 1) x y
                | _ -> false
              in
              if fs > ft then all_gt targs
              else if fs = ft then lex_gt sargs targs && all_gt targs
              else false

let rec try_rules rules t =
  match rules with
  | [] -> None
  | r :: rs -> (
      match match_term [] r.lhs t with
      | Some s -> Some (apply_subst s r.rhs)
      | None -> try_rules rs t)

let rec rewrite_once rules = function
  | Var _ -> None
  | App (f, args) as t -> (
      match rewrite_args rules args with
      | Some args' -> Some (App (f, args'))
      | None -> try_rules rules t)

and rewrite_args rules = function
  | [] -> None
  | a :: rest -> (
      match rewrite_once rules a with
      | Some a' -> Some (a' :: rest)
      | None -> (
          match rewrite_args rules rest with
          | Some rest' -> Some (a :: rest')
          | None -> None))

let rec normalize rules fuel t =
  if fuel = 0 then t
  else
    match rewrite_once rules t with
    | Some t' -> normalize rules (fuel - 1) t'
    | None -> t

let is_reducible rules t =
  match rewrite_once rules t with Some _ -> true | None -> false

let rec replace_at t path rep =
  match (t, path) with
  | _, [] -> rep
  | App (f, args), idx :: rest ->
      let rec go i = function
        | [] -> []
        | a :: tl -> if i = 0 then replace_at a rest rep :: tl else a :: go (i - 1) tl
      in
      App (f, go idx args)
  | _ -> t

let rec superpose_aux l1 r1 l2 r2 skip_root sub path acc =
  match sub with
  | Var _ -> acc
  | App (_, args) ->
      let acc1 =
        if skip_root && path = [] then acc
        else
          match unify sub l2 with
          | Some sigma ->
              let left = apply_subst sigma (replace_at l1 (List.rev path) r2) in
              let right = apply_subst sigma r1 in
              if term_eq left right then acc else (left, right) :: acc
          | None -> acc
      in
      let rec walk_args idx args a =
        match args with
        | [] -> a
        | arg :: rest ->
            let a' = superpose_aux l1 r1 l2 r2 skip_root arg (idx :: path) a in
            walk_args (idx + 1) rest a'
      in
      walk_args 0 args acc1

let critical_pairs r1 r2 same_rule =
  let shift = max (max_var r1.lhs) (max_var r1.rhs) in
  let l2 = shift_vars shift r2.lhs in
  let r2' = shift_vars shift r2.rhs in
  let p1 = superpose_aux r1.lhs r1.rhs l2 r2' same_rule r1.lhs [] [] in
  if same_rule then p1
  else
    let shift2 = max (max_var r2.lhs) (max_var r2.rhs) in
    let l1s = shift_vars shift2 r1.lhs in
    let r1s = shift_vars shift2 r1.rhs in
    superpose_aux r2.lhs r2.rhs l1s r1s false r2.lhs [] p1

let rec all_critical_pairs r_new rules acc =
  match rules with
  | [] -> acc
  | r :: rs -> all_critical_pairs r_new rs (critical_pairs r_new r false @ acc)

let rec inter_reduce r_new all_rules rules kept requeued =
  match rules with
  | [] -> (List.rev kept, requeued)
  | r :: rs ->
      if is_reducible [ r_new ] r.lhs then
        inter_reduce r_new all_rules rs kept ((r.lhs, r.rhs) :: requeued)
      else
        let rhs' = normalize all_rules 64 r.rhs in
        inter_reduce r_new all_rules rs ({ lhs = r.lhs; rhs = rhs' } :: kept) requeued

let pair_weight (a, b) = term_size a + term_size b

let rec insert_eq_sorted p = function
  | [] -> [ p ]
  | q :: qs -> if pair_weight p <= pair_weight q then p :: q :: qs else q :: insert_eq_sorted p qs

let rec enqueue_eqs ps queue =
  match ps with
  | [] -> queue
  | p :: rest -> enqueue_eqs rest (insert_eq_sorted p queue)

let rec kb_loop fuel rules queue =
  if fuel = 0 then rules
  else
    match queue with
    | [] -> rules
    | (m, n) :: rest ->
        let m' = normalize rules 64 m in
        let n' = normalize rules 64 n in
        if term_eq m' n' then kb_loop (fuel - 1) rules rest
        else
          let oriented =
            if rpo_gt 48 m' n' then Some { lhs = m'; rhs = n' }
            else if rpo_gt 48 n' m' then Some { lhs = n'; rhs = m' }
            else None
          in
          match oriented with
          | None -> kb_loop (fuel - 1) rules rest
          | Some r_new ->
              let all_rules = r_new :: rules in
              let kept, requeued = inter_reduce r_new all_rules rules [] [] in
              let rules' = r_new :: kept in
              let cps_self = critical_pairs r_new r_new true in
              let cps_other = all_critical_pairs r_new kept cps_self in
              let queue' = enqueue_eqs (requeued @ cps_other) rest in
              kb_loop (fuel - 1) rules' queue'

let t_u = App (sym_u, [])
let t_mul a b = App (sym_mul, [ a; b ])
let t_inv a = App (sym_inv, [ a ])
let t_a = App (sym_a, [])
let t_b = App (sym_b, [])
let t_c = App (sym_c, [])

let group_axioms v0 =
  let x = Var v0 and y = Var (v0 + 1) and z = Var (v0 + 2) in
  [ (t_mul t_u x, x); (t_mul (t_inv x) x, t_u); (t_mul (t_mul x y) z, t_mul x (t_mul y z)) ]

let rec rules_total_size = function
  | [] -> 0
  | r :: rs -> term_size r.lhs + term_size r.rhs + rules_total_size rs

let mk_test_word k =
  match k mod 3 with
  | 0 -> t_mul (t_inv (t_mul t_a (t_mul t_b t_c))) (t_mul t_a (t_mul t_b (t_mul t_c t_a)))
  | 1 -> t_inv (t_mul (t_inv t_a) (t_mul t_b (t_inv (t_mul t_c t_b))))
  | _ -> t_mul (t_mul (t_inv t_b) (t_inv t_a)) (t_mul (t_mul t_a t_b) (t_inv (t_inv t_c)))

let entry n =
  let iters = if n = 0 then 1 else n in
  let acc = ref 0 in
  for idx = 0 to iters - 1 do
    let rules = kb_loop 512 [] (group_axioms (idx mod 4)) in
    let w = normalize rules 128 (mk_test_word idx) in
    acc := !acc + (List.length rules * 1009) + (rules_total_size rules * 31) + term_size w
  done;
  !acc

let usage () =
  prerr_endline "usage: knuth_bendix N";
  exit 1

let nat_arg s =
  if s <> "" && String.for_all (fun c -> c >= '0' && c <= '9') s then
    match int_of_string_opt s with Some n -> n | None -> usage ()
  else usage ()

let () =
  match Sys.argv with
  | [| _; n |] -> Printf.printf "%d\n" (entry (nat_arg n))
  | _ -> usage ()

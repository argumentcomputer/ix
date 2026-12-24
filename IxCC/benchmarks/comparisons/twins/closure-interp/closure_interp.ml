type env =
  | Nil
  | Cons of int * env

let rec env_get e idx =
  match e with
  | Nil -> 1
  | Cons (v, next) -> if idx = 0 then v else env_get next (idx - 1)

type expr =
  | Lit of int
  | Var of int
  | Add of expr * expr
  | Mul of expr * expr
  | Xor of expr * expr
  | LetIn of expr * expr
  | IfNZ of expr * expr * expr
  | Pipe of expr * expr

let rec compile = function
  | Lit v -> fun _ -> v
  | Var idx -> fun env -> env_get env idx
  | Add (a, b) ->
    let fa = compile a and fb = compile b in
    fun env -> (fa env + fb env) mod 1000000007
  | Mul (a, b) ->
    let fa = compile a and fb = compile b in
    fun env -> (fa env * fb env) mod 1000000007
  | Xor (a, b) ->
    let fa = compile a and fb = compile b in
    fun env -> (fa env lxor fb env) mod 1000000007
  | LetIn (rhs, body) ->
    let fr = compile rhs and fb = compile body in
    fun env ->
      let v = fr env in
      fb (Cons (v, env))
  | IfNZ (c, t, e) ->
    let fc = compile c and ft = compile t and fe = compile e in
    fun env -> if fc env mod 2 = 0 then ft env else fe env
  | Pipe (x, body) ->
    let fx = compile x and fb = compile body in
    fun env ->
      let vx = fx env in
      fb (Cons (vx, Cons ((vx + 1) mod 1000000007, env)))

let compose_clos f g =
  fun env ->
    let v = g env in
    f (Cons (v, env))

let rec mk_expr d s =
  if d = 0 then
    if s mod 3 = 0 then Lit (s mod 97 + 1) else Var (s mod 5)
  else
    let s1 = (s * 31 + 7) mod 10007 in
    let s2 = (s * 17 + 13) mod 10007 in
    match s mod 6 with
    | 0 -> Add (mk_expr (d - 1) s1, mk_expr (d - 1) s2)
    | 1 -> Mul (mk_expr (d - 1) s1, mk_expr (d - 1) s2)
    | 2 -> Xor (mk_expr (d - 1) s1, mk_expr (d - 1) s2)
    | 3 -> LetIn (mk_expr (d - 1) s1, mk_expr (d - 1) s2)
    | 4 -> IfNZ (mk_expr (d - 1) s1, mk_expr (d - 1) s2, mk_expr (d - 1) (s1 + s2))
    | _ -> Pipe (mk_expr (d - 1) s1, mk_expr (d - 1) s2)

let () =
  if Array.length Sys.argv <> 2 then (prerr_endline "usage: closure-interp N"; exit 1);
  let n = int_of_string Sys.argv.(1) in
  let base = ref Nil in
  for k = 7 downto 0 do
    base := Cons (k * 13 + 5, !base)
  done;
  let acc = ref 17 in
  for r = 0 to n - 1 do
    let e1 = mk_expr 5 (r * 19 + 3) in
    let e2 = mk_expr 4 (r * 23 + 11) in
    let f = compose_clos (compile e1) (compile e2) in
    for j = 0 to 49 do
      let i = r * 50 + j in
      let env = Cons ((i * 7 + 3) mod 997, Cons ((!acc + i) mod 1009, !base)) in
      let res = f env in
      acc := (!acc * 131 + res) mod 1000000007
    done
  done;
  Printf.printf "%d\n" !acc

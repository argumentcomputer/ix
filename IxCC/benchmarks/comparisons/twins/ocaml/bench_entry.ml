(* Shared harness for the OCaml K1 twins (untrusted measurement code).

   It gives each K1 twin the two profiles of the C timing driver
   IxCC/benchmarks/runner/entry/driver.c:

     ./prog A1 [A2 ...]
       process profile: one call, and the result printed as the fixture's
       Lean `main` prints it (decimal, newline). Wrong arguments print the
       Lean usage line and exit 1.

     ./prog --entry REPS WARMUP A1 [A2 ...]
       entry profile: one untimed call gives the expected result, WARMUP - 1
       more untimed calls follow (WARMUP = 0 counts as 1, as in driver.c),
       then REPS calls run in one CLOCK_MONOTONIC interval. Before every
       call the argument array passes through [Sys.opaque_identity], so
       flambda can neither hoist a call out of the loop nor merge two calls.
       Every result is compared with the first (exit 1 with a message on a
       mismatch) and folded into the order-sensitive sink
       [sink = sink * 31 + v] (wrapping 64-bit, starting at the first result,
       over warm-up and timed calls, exactly as driver.c), and the program
       prints

         REPS RESULT NS_PER_OP SINK HEAP

       in driver.c's format ("%Lu %Lu %.3f %Lu %Lu"; RESULT and SINK as
       unsigned decimals; HEAP = 18446744073709551615, "not observed").
       Wrong arguments exit 2, as driver.c.

   Arguments are decimal naturals. [main] runs an [int -> ...] entry
   (OCaml's 63-bit int; each twin's header states why its values fit) and
   [main_int64] an [int64] entry (gcd, whose bench operands exceed max_int).

   Build, stock OCaml 5.4 with flambda and OxCaml 5.4.0+ox with flambda2
   alike (F is the fixture directory, I its name with '-' replaced by '_',
   e.g. twins/sum-loop/sum_loop.ml). The benchmark runner copies the three
   files into one build directory and runs there

     ocamlfind ocamlopt -O3 bench_clock.c bench_entry.ml I.ml -o OUT

   and the same build in place, from IxCC/benchmarks/comparisons, is

     ocamlfind ocamlopt -O3 -I twins/ocaml \
       twins/ocaml/bench_clock.c twins/ocaml/bench_entry.ml twins/F/I.ml \
       -o OUT

   ocamlopt compiles bench_clock.c with the C compiler OCaml was configured
   with and writes bench_clock.o to the current directory, and the
   .cmi/.cmx/.o of each .ml next to its source, so concurrent in-place
   builds of two fixtures would race on bench_entry.cmx; the runner's
   per-fixture copies keep them apart. No runtime variables are needed
   (env.json is empty). *)

external now_ns : unit -> (int [@untagged])
  = "ixbench_clock_now_ns_byte" "ixbench_clock_now_ns"
[@@noalloc]

(* driver.c's UINT64_MAX: this row does not observe the heap. *)
let heap_not_observed = -1L

let is_decimal s = s <> "" && String.for_all (fun c -> c >= '0' && c <= '9') s

let parse_int s = if is_decimal s then int_of_string_opt s else None

let parse_int64 s = if is_decimal s then Int64.of_string_opt s else None

let[@inline never] warmup_mismatch (v : int64) (expected : int64) : unit =
  Printf.eprintf "warm-up result %Lu differs from %Lu\n%!" v expected;
  exit 1

let[@inline never] timed_mismatch (v : int64) (expected : int64) (r : int) :
    unit =
  Printf.eprintf "result %Lu differs from %Lu at repetition %d\n%!" v expected r;
  exit 1

let report ~reps ~(result : int64) ~elapsed ~(sink : int64) =
  let per =
    if reps > 0 then float_of_int elapsed /. float_of_int reps else 0.0
  in
  Printf.printf "%Lu %Lu %.3f %Lu %Lu\n%!" (Int64.of_int reps) result per sink
    heap_not_observed

(* The argv dispatch shared by both result types: [process args] or
   [entry ~reps ~warmup args]. *)
let dispatch ~name ~args ~arity parse ~process ~entry =
  let argv = Sys.argv in
  let n = Array.length argv in
  if n >= 2 && argv.(1) = "--entry" then begin
    let usage () =
      Printf.eprintf "usage: %s --entry REPS WARMUP %s\n%!" name args;
      exit 2
    in
    if n <> 4 + arity then usage ();
    let get i = match parse argv.(i) with Some v -> v | None -> usage () in
    match (parse_int argv.(2), parse_int argv.(3)) with
    | Some reps, Some warmup ->
        let a = Array.init arity (fun i -> get (4 + i)) in
        entry ~reps ~warmup a
    | _ -> usage ()
  end
  else begin
    let usage () =
      Printf.eprintf "usage: %s %s\n%!" name args;
      exit 1
    in
    if n <> 1 + arity then usage ();
    let get i = match parse argv.(i) with Some v -> v | None -> usage () in
    process (Array.init arity (fun i -> get (1 + i)))
  end

let entry_int ~reps ~warmup (args : int array) (f : int array -> int) =
  let warmup = if warmup = 0 then 1 else warmup in
  let expected = f (Sys.opaque_identity args) in
  let sink = ref (Int64.of_int expected) in
  for _ = 2 to warmup do
    let v = f (Sys.opaque_identity args) in
    if v <> expected then warmup_mismatch (Int64.of_int v) (Int64.of_int expected);
    sink := Int64.add (Int64.mul !sink 31L) (Int64.of_int v)
  done;
  let start = now_ns () in
  for r = 0 to reps - 1 do
    let v = f (Sys.opaque_identity args) in
    if v <> expected then
      timed_mismatch (Int64.of_int v) (Int64.of_int expected) r;
    sink := Int64.add (Int64.mul !sink 31L) (Int64.of_int v)
  done;
  let stop = now_ns () in
  report ~reps ~result:(Int64.of_int expected) ~elapsed:(stop - start)
    ~sink:!sink

let entry_int64 ~reps ~warmup (args : int64 array) (f : int64 array -> int64) =
  let warmup = if warmup = 0 then 1 else warmup in
  let expected = f (Sys.opaque_identity args) in
  let sink = ref expected in
  for _ = 2 to warmup do
    let v = f (Sys.opaque_identity args) in
    if not (Int64.equal v expected) then warmup_mismatch v expected;
    sink := Int64.add (Int64.mul !sink 31L) v
  done;
  let start = now_ns () in
  for r = 0 to reps - 1 do
    let v = f (Sys.opaque_identity args) in
    if not (Int64.equal v expected) then timed_mismatch v expected r;
    sink := Int64.add (Int64.mul !sink 31L) v
  done;
  let stop = now_ns () in
  report ~reps ~result:expected ~elapsed:(stop - start) ~sink:!sink

(* [main ~name ~args ~arity f]: [name] and [args] form the Lean usage line
   ("usage: NAME ARGS"); [f] receives exactly [arity] naturals. *)
let main ~name ~args ~arity (f : int array -> int) =
  dispatch ~name ~args ~arity parse_int
    ~process:(fun a -> Printf.printf "%d\n%!" (f a))
    ~entry:(fun ~reps ~warmup a -> entry_int ~reps ~warmup a f)

let main_int64 ~name ~args ~arity (f : int64 array -> int64) =
  dispatch ~name ~args ~arity parse_int64
    ~process:(fun a -> Printf.printf "%Lu\n%!" (f a))
    ~entry:(fun ~reps ~warmup a -> entry_int64 ~reps ~warmup a f)

# Large Proofs, Decomposition & Heartbeat/RSS Triage

Read this before writing any proof file over ~300 lines, any kernel witness, or any multi-stage compiler correctness bridge.

## 12-Step Decomposition Playbook (Validator Over Heuristic)

1. **Settle the exact claim & threat model first.** Ask what a lazy or hostile program/input could return and still satisfy the theorem (e.g., silent missing-field fallback in metadata parsing, empty root list, truncated trailer, extra `PT_LOAD`).
2. **Enforce the spec/proof DAG firewall.** Keep data types, canonical wire codecs, and abstract specs in small leaf files with zero heavy proofs. Downstream consumers import specs, never proof bodies.
3. **Prefer typed Lean data / canonical `IxON` over JSON.** Every pin, manifest, diagnostic, and cert gets a typed Lean struct + proved round-trip (`decode_encode`). Missing fields become compile-time or strict-decode errors.
4. **Build the plain reference oracle first.** Write the simplest total recursive spec that mirrors the math, test it on fixtures and edge cases, and keep the fast implementation proved equivalent to it (never prove fast layout directly from scratch).
5. **Validator over heuristic.** Keep searches, register allocators, schedulers, and hint generators **outside** the trusted proof. Have a small decidable validator (`Bool` checker returning `true`) check the untrusted output, and prove `validator_sound : check x = true → Spec x`.
6. **Prove pure math / container lemmas without checker state.** Place list, bitvector, field, and `ByteArray` lemmas in reusable files that cite no `RoleTable`, `Env`, or `BinaryCert`.
7. **Cut big proofs linearly into explicit shared intermediates.** Do not chain 17 giant `decide +kernel` calls inside one declaration or let `env` unfold transitively across chunks. Store explicit post-chunk state defs (`env1a .. env9b1, synthEnv`) and prove each chunk as a parallel leaf shard, then glue linearly with `append_map` (precedent: `IxCK.Kernel.Binding.Witness`, commits `9b189daee2` + `5fc90f582d`: `329.7s / 59.3 GiB → 48.7s / 8.3 GiB`).
8. **Avoid quadratic kernel-term blowup.** Never run `decide` over a `HashSet` or `O(n²)` `List.Nodup` on 100+ items. Prove injectivity (`hInj : f x = f y → x = y`) and lift `List.Nodup.map` (fix from `9b189daee2` eliminating the 56 GiB RSS spike on `synthRoleTable_addrs_nodup`).
9. **Keep `simp` bounded and explicit.** Always write `simp only [exact, lemmas]` instead of bare `simp` or `simp [*]`; disable zeta-let explosion (`zetaHave := false` where applicable); replace linear eager-assumption backtracking with predicate dispatch.
10. **Shard files at ~500–1,500 lines and keep leaf lemmas independent.** Register every new `IxCK` shard in its `Audit.lean` (`#guard_module_axioms` + `checkImportsWith`). Parallel leaf shards let Lake elaborate them concurrently at bounded per-process RSS.
11. **Fence every capstone & run hygiene audits.** Close every top-level theorem with `#guard_kernel_axioms ... [propext, Classical.choice, Quot.sound]` or `#guard_msgs in #print axioms ...`, then verify `TrustLedger.auditHygiene`, `check-build-graph`, and `Scripts/CheckDocs.lean`.
12. **Finish by planting manual bugs.** Temporarily break a boundary check (off-by-one width wrap, dropped field check, swapped endianness, missing `hop_pins`, bad checksum, wrong `roleTable` pin), confirm the proof fails to compile or the negative test exits non-zero, then revert the bug.

## 6-Step Deterministic Heartbeat / RSS Triage

Run steps in order — stop as soon as the spike is isolated:

1. **Measure the exact bottleneck module** with `/run/current-system/sw/bin/time -v lake [-d IxCK|-d IxCC] build <Module>` (record elapsed wall time and `Maximum resident set size (kbytes)` — never guess).
2. **Isolate the slow declaration** by temporarily enabling `set_option profiler true` (and `set_option trace.Meta.isDefEq false` / `set_option profiler.threshold 50`) on just the suspected block to name the single theorem/def dominating time or memory.
3. **Inspect reduction & `decide` sites.** Check for `by decide` / `by decide +kernel` on large lists, `HashSet`, `ByteArray`, or deep `foldl` chains. Replace `Nodup`/uniqueness `decide` with an injectivity lemma; replace monolithic `checkDecls` with explicit chunk states + `append_map`.
4. **Kill `simp` / `isDefEq` backtracking.** Replace bare `simp` / `rw` on huge terms with `dsimp only`, `simp only [...]`, or a small `have step : lhs = rhs := ...` proof-cut that hides subterms behind a named hypothesis. Check for accidental unfolding of large `abbrev`s — prefer `def` with explicit unfolding lemmas.
5. **Break transitive elaboration dependencies.** Move pure definitions (`Defs.lean`) away from proof shards (`Chunks1a..Eqns3.lean`) so independent leaves import only `Defs` and compile in parallel instead of holding multiple proof states in one Lean process.
6. **Re-measure before/after & re-verify axioms.** Re-run step 1 on the target AND its `Audit` module (`IxCK.Kernel.Binding.Audit` or `IxCC` fence) to confirm identical exported declaration names/types, `[propext, Classical.choice, Quot.sound]`, and lower peak RSS / wall time.

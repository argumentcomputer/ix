# R10: modeled-route installs and model advice

Tree: `/home/sam/repos/ix.e2e-soundness`. Read-only, nothing executed. Line numbers are
`IxCK/Kernel/Inductives/Modeled.lean` unless another file is named. `checkModeledFO` is tied
to the spec `checkModeled` by `checkModeledFO_eq` (`IxCK/Kernel/Verify/NativeFast.lean:2633`).
I read the spec.

## 0. Route selection and what the semantics assume

- `FinalCheck.lean:510-516`: the modeled route is taken whenever `auxKey T .model` is in the
  environment, and otherwise only when `nativeParts?FO` fails. The model is advice, so **the
  prover picks the route** for any block the native route could also install.
- The modeled soundness layer interprets each public constant as its model:
  - members: `EnvFacts.consBlockMember` sets `cval := cvalModeled m.cval cvA.name`
    (`IxCK/Kernel/Semantics/EnvFactsCons.lean:~96`);
  - projections: `EnvFacts.consProjFn` sets `cval (projFnName T i) := cval (projModelName T i)`
    (`IxCK/Kernel/Semantics/ProjFnFacts.lean:87-89`);
  - `ProjPhaseInvS` (`IxCK/Kernel/Semantics/ProjPhase.lean:32-52`) states that public T, the
    constructor and the projections denote their models.
- So the theorems prove **consistency under a model-dependent reading of the public names**.
  They do not prove that the installed forms are the ones the bytes dictate. The stored
  projection type's denotation is taken from the model's type (`ProjFnFacts.lean:19-34, 108-124`).

## 1-2. Per constant kind: where the installed form comes from

| Kind | Type | Level params | Rules / reduction | Link to the model |
|---|---|---|---|---|
| Inductive type | (a): `cvA ← checkConstantVal` of the block conversion (389, 415) | (a) | caps: `ruleK`, `sortZ` are (b) from `cvT.type` (736-737). **`eta`, `unitlike` are (c)**: granted iff the model has a pinned eta or unitlike theorem (729-734, 599-683) | lps list-equal (399); type **syntactically** equal after renaming block names (401) |
| Constructor | (a) (389, 416) | (a) | none | same syntactic pin |
| Recursor | (a) (432, 457) | (a) | rhs is (a): `r.rhs` annotated (340, 363). Fire mode is (b) (355) | lps and type syntactic pin (399-401). Every rule needs a model `iota_j` theorem whose rhs is defeq to the **public** rhs (149, 317) and whose sides share a type slot (151) |
| Projection fn `projFnName T i` | **(c)**: `pty := mcv.type.renameConsts projBack` (504, 576, 585) | (c), list-equal to the family's lps (490) | rhs is (b) from the public constructor `cvj` (CheckerBase.lean:339-354); `fire` is (b) | see below |

### What ties `pty` to the bytes

1. Renaming roundtrip (505). This is syntactic, and it only says that `pty` is the model type
   read backwards.
2. `checkProjShape` (`CheckerBase.lean:320-333`), read end to end. It checks three things:
   - `recRulePlain pty nP nP nP` (the major domain is `T params` at the constructor's levels);
   - the `pty` telescope has `nP` binders;
   - the constructor residual has `nP` arguments and a constant head.

   **It says nothing about the codomain of `pty`.**
3. `checkProjRule` (`CheckerBase.lean:360-364`): the parameter domains of `pty` are defeq to
   the constructor's. Again, nothing about the codomain.
4. `checkProjIota` (525-566): the model statement `proj_i_m p (C_m p x) = x_i` is checked, and
   `checkIotaSidesTy` (40-53) requires the lhs type and the rhs type to be defeq to the slot.
   - Both checks run **in the model environment**, where `T_m`, `C_m` and `proj_j_m` are
     ordinary definitions and delta-unfold.
   - So the codomain is pinned only at constructor applications, and only up to model-world
     unfolding.
   - Nothing compares the codomain with the field type in the public environment, and `pty`
     is never type-checked publicly (`checkProjTy` 507-513 checks only resolution, scoping
     and the telescope).

### Recursors and the model laws

The checked laws are:
- the model recursor must inhabit the renamed public recursor type, which is an induction
  principle;
- one propositional iota theorem per rule, against the public rhs.

With large elimination, these imply that the model's constructors are injective and disjoint,
and that the model type is isomorphic to the inductive. There is no separate no-confusion or
injectivity check. For a recursor with small elimination these properties do not follow, but
Lean cannot prove them for such a type either.

**The installed recursor is determined by the bytes.** Advice only decides whether it is
accepted.

## 3. Native versus modeled for the same bytes

Native installs:
- a projection **table** (`.projInfo`) whose bodies come from the constructor
  (`structProjBodiesFO`, `NativeFast.lean:400`, `1214-1225`);
- caps from shape: eta iff no indices, not Prop, not recursive; unitlike iff zero fields
  (`NativeFast.lean:256-260`).

Modeled installs:
- projection **functions** under `projFnName` with the model's `pty`. `.proj` nodes do not use
  these functions (`CoreFinal.lean:1254, 2201` read only `findProj?`), so `.proj` on a modeled
  structure stays stuck or fails;
- caps from model theorems. These can be withheld, and they can exceed what Lean grants. For
  example, `unitlike` holds for any type the model proves subsingleton, such as a structure
  whose only field is a proof, while native requires zero fields.

There is no theorem that the two routes install the same constants. Each route has its own
soundness argument. So **acceptance depends on the route**: definitional equalities from eta
and unit-likeness, and whether `.proj` works, differ. I found no route to `False` (see §5).

## 4. Universe levels

- The public recursor's lps are `recLevelParams indLvls r.lvls`, and its universes are remapped
  by `large := r.lvls == indLvls+1`. All of this comes from the public recursor bytes
  (`ClaimVerify.lean:3078-3098`).
- The model records get `isLarge` from the same public `r.lvls`
  (`ClaimVerify.lean:4026-4055`). The remap is `IxonWire.lean:4978-4996, 5389-5398`.
- The kernel requires `cvm.levelParams = cvA.levelParams` and syntactic type equality
  (399-401). `renameConsts` does not touch levels.

So the motive universe and the lps of the installed recursor come from the bytes. A wrong
remap of the model fails closed.

The residual advice channel here is the **key**: `rKey := keyOfAddrWith rt st.modelKeys recBlock`
(`ClaimVerify.lean:4415, 4429`). That is C1's territory, and D1b's slot walk addresses it.

## 5. Verdicts

- **Inductive type and constructors: sound by check.** Type and lps come from the bytes with a
  syntactic pin (399-401), backed by `consBlockMember`. Caveat: the `eta` and `unitlike` caps
  depend on advice. That changes reduction behaviour and route-dependent acceptance, but it is
  semantically justified by the model theorems.
- **Recursors: sound by check.** Type, lps and rules come from the bytes. The iota theorems are
  checked by defeq in the model world. The installed form does not depend on advice.
- **Projection functions: OPEN for fidelity. Consistency holds by theorem** (`consProjFn`, under
  the reading public = model).

### Concrete input for the OPEN item

- Public bytes: `structure S where mk :: (a : Nat)`, with its recursor.
- Advice:
  - `S._model : Type := Nat`
  - `S.mk._model := fun a => a`
  - `S.rec._model := fun motive minor t => minor t`, with each iota theorem proved by `rfl`
  - `S._model.proj_0 : (s : S._model) → S._model := fun s => s`
  - its `projIota` theorem `∀ a, @Eq S._model (proj_0 (mk_m a)) a`, proved by `rfl`
  - optionally the eta theorem, also by `rfl`, which earns `eta`.
- Every check passes:
  - the slot `S._model ≡ Nat` by delta;
  - `recRulePlain` holds because the major domain is `S`;
  - with `nP = 0` the parameter checks are vacuous.
- Installed: `S.proj_0 : S → S`, with rule `S.proj_0 (S.mk a) ⇝ a : Nat`. Native would give
  `Nat`.
- In the public world this breaks subject reduction. It is consistent only because `S` denotes
  `Nat`.
- The `projFnName` keys are auxiliary and not reachable from `refs`, so as far as I can tell
  user terms cannot name them. The wrong `pty` then enters only through kernel-made eta and iota
  rescue terms (`etaProjs`, `etaFabArgs`, `structEtaProjCerts` in `Core.lean:538-555`), when they
  infer types of those terms.
- Whether such a term can steer acceptance, for example a proof-irrelevance decision, beyond
  what the model reading licenses: **not settled by reading.**

**Fixture.** Run `checkModeled` on that block plus the advice above. Assert that
`env.find? (projFnName S 0)` has type `S → S`; a correct fix rejects. Then push the same
leaf through `IxCCAiur.IxVM.verify`.

### Smallest fix

Build `pty` from the public constructor:

```
∀ p⃗ (s : T p⃗), fieldTy_i[x_j := projFnName T j p⃗ s]
```

This is the native `structProjBodiesFO` derivation with function applications in place of
`.proj` nodes. Install that, and keep the model only as the witness: check
`isDefEq env' (pty.renameConsts projFwd) mcv.type` in place of the copy at 504.
`consProjFn` keeps its denotation argument, with model-world defeq soundness in place of
`hround`.

Separately, consider deriving `eta` and `unitlike` from shape as native does. That removes the
remaining reduction behaviour that depends on advice. Both are IxCK changes, so the circuit
changes; batch them with the C1 re-pin.

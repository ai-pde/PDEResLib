# Formalization plan: abstract linear evolution by duality

**Scope (user, 2026-12-03): the abstract theory only.** The application to kinetic theory
(instances, kinetic glue, the [11] retrofit) is a later, separate task.

Plan for the pilot of `LINEAR-EVOLUTION-FRAMEWORK.md` (read it first; theorem numbers refer to
its §4). Location decided by the user: `PDEResLib/Toolkit/PDE/LinearEvolution/`.

## 0. Starting point

`Toolkit/PDE/LinearEvolution/Duality/DualityExistence.lean` (the time layer) already proves:

- `TimeDependent.norm_le_of_backward_energy_le`: backward Grönwall for test profiles,
  constant `backwardEnergyConst a b λ`;
- `TimeDependent.exists_inner_eq_of_backward_energy_le`: a solution in `L²(a, b; H)` (pivot space)
  representing a data functional bounded by `‖h φ (a)‖ + (α ∫ N)^{1/2}`;
- `TimeDependent.ae_eq_add_integral_of_forall_integral_mul_deriv_eq`: sense of the initial datum.

`KineticTheory/LinearCauchy/` instantiates it for kinetic problems in `L²(ν)`. What is missing,
and what [11] had to build by hand (`AMSY-Hk/Existence/`, about 20k lines), is:

1. a solution in the **energy space** `L²(0, T; V)` (not only the pivot), from a backward estimate
   that controls `∫‖h‖²_V`;
2. an **energy bound** uniform in the regularization, via truncations on which the energy identity
   is legitimate;
3. **limits** (regularization → 0, truncation → ∞) by weak compactness and lower semicontinuity;
4. **uniqueness** in a weaker norm.

## 1. Rules

- Write only new files in `PDEResLib/Toolkit/PDE/LinearEvolution/`. Do not edit existing files
  anywhere (including `DualityExistence.lean`, `KineticTheory/LinearCauchy/`, and anything in
  `KineticTheory/Equations/Boltzmann/Papers/`). Do not register modules in any `All.lean`.
- Do not read or write outside `/Users/weiran/pde_ai`; scratch files go in
  `PDEResLib/KineticTheory/Design-Note/Foundation/` and are deleted afterwards. No git.
- No `sorry`, `axiom`, `native_decide`; never `import Mathlib` (minimal imports). Lines ≤ 100
  characters, files ≤ 1500 lines. Aim for default heartbeats; never above 1M (split proofs).
- Mathlib naming and style; docstrings on every public declaration; the word "jet" never appears.
- Real scalars only (`ℝ`), real Hilbert spaces.
- Reuse the Toolkit: `GelfandTriple` (`Toolkit/FunctionalAnalysis/Duality/GelfandTriple.lean`),
  `W^{1,p}(a, b; X)`, `MemW`, `continuousRep`, the energy identity lemmas
  (`Toolkit/FunctionSpaces/TimeDependent/{Basic, Continuous, Calculus, LionsMagenes}.lean`), the
  duality principle (`Toolkit/FunctionalAnalysis/Duality/DualityExistence.lean`:
  `exists_apply_eq_of_norm_le`, `exists_inner_eq_of_norm_le`), weak compactness
  (`Toolkit/FunctionalAnalysis/WeakConvergence/`), Grönwall (`Toolkit/ODE/`). You may read, but
  not import, the [11] lemmas that solved these problems concretely (they are in the paper
  folder): `AMSY-Hk/Energy/ShortTime.lean`, `AMSY-Hk/Existence/AdjointHilbertEstimate.lean`,
  `InviscidCompactness.lean`, `InviscidWeakForm.lean`, `IterationContraction.lean`,
  `Energy/WeakTimeEnergy.lean`. Write their general versions here; they will replace the [11]
  copies in the later retrofit.
- Log every declaration in a new file
  `PDEResLib/KineticTheory/Design-Note/Foundation/statements/LINEAR-EVOLUTION.tsv`
  (header `kind\tname\tfile\tnote`).

## 2. Files and targets

### `Setting.lean`

- `structure LinearEvolutionData (V W H : Type*) ...` bundling: continuous injective dense
  inclusions `V →L[ℝ] W`, `W →L[ℝ] H`; the horizon `T > 0`; the dense core `D : Submodule ℝ V`;
  the forms (all real bilinear, as continuous bilinear maps where possible):
  - transport `τ : V →L[ℝ] H →L[ℝ] ℝ`, quasi-skew on `V`: `|τ u u| ≤ C_τ′ ‖u‖²_H` (changed
    2026-12-03 from exact skewness, for spaces with derivatives in a second variable; the error
    joins the Gårding constant);
  - collision `b : ℝ → V →L[ℝ] W →L[ℝ] ℝ`, strongly measurable in `t`,
    `‖b t‖ ≤ M t` with `M ∈ L²(0, T)`, Gårding `c‖u‖²_W − a t ‖u‖²_H ≤ b t u u` (`c > 0`,
    `a ≥ 0`, `a ∈ L¹(0, T)`);
  - viscosity `λ : V →L[ℝ] V →L[ℝ] ℝ`, symmetric, `‖u‖²_V − C_λ‖u‖²_H ≤ λ u u`.
- Tests: `h : ℝ → V` continuously differentiable into `H`, `h t = 0` for `t ≥ T`, with values in
  `D`; state this as a predicate `IsTest`.
- `IsWeakSolution u₀ F κ u`: for `u ∈ Lp V 2` (κ > 0) or `u ∈ Lp W 2` (κ = 0) on `(0, T)`, the
  weak form of §3 of the framework note, with the extra `κ λ(u, h)` term.
- Keep the structure lean: put the truncations (`P_N`) and the second triple of Theorem 5 in
  separate structures extending or accompanying it, so Theorems 1–2 do not carry them.

### `BackwardEstimate.lean` (Theorem 1)

For a test `h` and `κ > 0`, with `𝒬_κ h ∈ L²(0, T; V')` the adjoint image
(`−∂ₜh` paired in `H`, plus the adjoint forms):
`‖h 0‖²_H + κ ∫‖h‖²_V + c ∫‖h‖²_W ≤ C ‖𝒬_κ h‖²_{L²(0,T;V')}`, `C = C(c, C_λ, κ, ‖a‖_{L¹}, T)`.
Proof: differentiate `‖h t‖²_H`, use skewness, Gårding, coercivity, Young with the `V'`-`V`
pairing, then `norm_le_of_backward_energy_le` (or its `V`-dissipation analogue).

### `ViscousExistence.lean` (Theorem 2)

For `κ > 0`, `u₀ ∈ H`, `F ∈ L²(0, T; W')`: there is `u ∈ L²(0, T; V)` with `IsWeakSolution`.
Proof: the data functional `ℓ h = (u₀, h 0)_H + ∫⟨F, h⟩` is bounded by Theorem 1 by
`C ‖𝒬_κ h‖`; apply `exists_apply_eq_of_norm_le` on `L²(0, T; V)` (realize `L²(0, T; V')`
pairings as `StrongDual` of `L²(0, T; V)`).

### `Truncation.lean` (Theorem 3)

A structure `LinearEvolutionTruncation` with orthogonal projections `P N` on `H`, mapping `V`, `W`,
`D` into themselves, strongly convergent to the identity on `V`, `W`, `H`, commuting with the
transport form, and with transport bounded on `W` on each range
(`|τ (P N u) (P N v)| ≤ C N ‖u‖_W ‖v‖_W`). For the projected problem (all forms restricted to the
range of `P N`):
1. existence of a solution (Theorem 2 on the range);
2. `MemW` in the Gelfand triple `(W ∩ range, H ∩ range)`: the time derivative is in
   `L²(0, T; W')` because every form is bounded on `W` there;
3. energy bound `sup ‖u t‖²_H + c ∫‖u‖²_W ≤ e^{2∫a}(‖u₀‖²_H + C ∫‖F‖²_{W'})`, uniform in `N`
   and `κ` (energy identity from `Calculus.lean`, Gårding, Grönwall keeping the dissipation as
   in `ShortTime.energy_add_integral_dissipation_le_exp`).

### `Limit.lean` (Theorem 4)

Weak limits in `L²(0, T; W)` and weak-* (or weak, bounded) limits of the `H`-valued profiles;
passage to the limit in the weak form test by test (forms continuous in the solution); the
energy bound by lower semicontinuity of norms under weak convergence. Conclusion:
`exists_weak_solution` with `κ = 0` and the energy bound.

### `Uniqueness.lean` (Theorem 5, stretch goal)

A second triple `W ↪ V₋ ↪ H₋` with transport bounded `W → V₋'` and Gårding for `b` with respect
to `(V₋, H₋)`: two weak solutions with the same data coincide. Only if Theorems 1–4 are done
within the budget.

### `Example.lean` (sanity instance)

A small instance proving the hypotheses are satisfiable and the interface usable: for example
`V = W = H = EuclideanSpace ℝ (Fin n)` with a skew matrix as transport and a positive definite
matrix as collision, `P N = id`. Keep it under 150 lines.

## 3. Order and budget

1. `Setting`, `Example` (interface check first: if the example is awkward, fix the structure
   before proving anything).
2. `BackwardEstimate`, `ViscousExistence`.
3. `Truncation`, `Limit`.
4. `Uniqueness` if time remains.

Budget: about 2–4k lines and 4–5 hours. If `Truncation` or `Limit` is blocked for more than 45
minutes, stop after a clean `ViscousExistence`, and report precisely what blocks the rest (do not
add hypotheses that make the theorems vacuous, and do not weaken them silently).

## 4. Report

Files and line counts; the main statements (signatures); `#print axioms` of the main theorems
(only `propext`, `Classical.choice`, `Quot.sound`); build result; heartbeat settings used; how the
[11] Lemma 7.1 problem maps onto the structure replaced by: the list of hypotheses a user of the framework must verify, and interface choices
that may matter for later applications.

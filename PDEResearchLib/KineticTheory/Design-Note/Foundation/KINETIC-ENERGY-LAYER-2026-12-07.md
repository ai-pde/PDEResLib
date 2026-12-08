# Kinetic energy layer: energy identities for weak transport solutions (plan, 2026-12-07)

Status: **draft for the user's decision**. No code yet.

## 1. Problem

The Toolkit weak-solution layer (`Toolkit/PDE/WeakSolutions/`, built on
`Toolkit/FunctionSpaces/TimeDependent/LionsMagenes.lean`) gives the energy identity
`‖u(t)‖² = ‖u₀‖² + 2∫⟨u', u⟩` for curves with `u ∈ L²(V)`, `u' ∈ L²(V*)` (`MemW`). For a kinetic
equation `∂ₜf + v·∇ₓf = F` this does not apply directly, because `v·∇ₓf ∉ L²(V*)` for the energy
spaces used (no `x`-regularity, unbounded `v`). Every paper therefore repeats the same argument:

1. mollify in `x` (convolution commutes with `v·∇ₓ`), cut off in `v` (makes `v·∇ₓ` bounded after
   mollification);
2. apply the Toolkit energy identity to the regularized curve, where the transport term has
   zero diagonal by skew-symmetry;
3. pass to the limit using strong convergence of the regularizations and a uniform bound;
4. if the solution is only `L^∞` in `x` or carries a phase weight `W(t,x,v)`, transform the weak
   equation first; the commutator `(∂ₜW + v·∇ₓW)/W` then appears as a lower-order source.

The current copies:

| Copy | Lines | Content |
|---|---:|---|
| JFA `Section7/Energy/Transport/` (16 files) | 2,373 | translations, mollifier, velocity cutoff, transport regularization on the collision graph `B⁰`; abstract limit `energy_eq_of_regularized_memW` (`Forms/EnergyLimit.lean`); tested form (`Forms/TestedEnergy.lean`) |
| AA `Section4/Tests/` (8 files) | 1,073 | the same for the hard-potential graph `W K` (`hardComponentEnergy_eq`), plus component equations |
| ARMA `Uniqueness/` (about 12 files) | about 1,900 | graph energy, spatial Fourier cutoff `S_N(Dₓ)`, cutoff energy, weighted equation, damped cutoff energy and its limit, commutator energy, `L^∞ₓ` weights |
| AMSY `GlobalExistence/Polynomial`, `Supplementary` | partial | position mollifier and velocity cutoff on polynomial spaces |

Phases 5, 7 and 8 of ARMA, and every later kinetic paper, test weak formulations again.

## 2. Goal

One theorem that a paper cites in 50–150 lines. The paper supplies only what is genuinely
paper-specific:

- the solution lies in the energy space;
- the source is in `L²(0,T; V*)` (the collision estimate);
- the paper's weak form implies the canonical compact-test weak form.

## 3. Layers

### L0. Abstract regularized energy limit (Toolkit)

New file `Toolkit/PDE/WeakSolutions/RegularizedEnergy.lean` (promotion approved 2026-12-07,
"let's come back"):

- `energy_eq_of_regularized_memW`, moved from JFA `Forms/EnergyLimit.lean` unchanged in content;
- the abstract half of JFA `Forms/TestedEnergy.lean`: if a curve satisfies a weak equation on a
  dense test core `D` with a skew operator `T` on `D`, and bounded self-adjoint regularizations
  `A_k` map `D` into `D` and make `T A_k` bounded with zero diagonal, then each `A_k u` is `MemW`
  and the limit identity holds.

No kinetic content. 150–250 lines.

### L1. Kinetic regularization on an abstract energy space (kinetic)

The abstraction is the property that makes JFA's argument work, not a particular norm:

```
structure TransportEnergySpace (d : ℕ) where
  W : Type*                     -- Hilbert space, e.g. the collision graph B⁰, L²ₓ(Hˢ_v), ...
  J : W →L[ℝ] L²(ℝᵈ × ℝᵈ)       -- injective, dense range
  translate : ℝᵈ → W →L[ℝ] W     -- isometric, strongly continuous, compatible with J
  cutoff : ℕ → W →L[ℝ] W         -- velocity cutoffs χ(v/n): uniformly bounded, → id strongly,
                                 -- compatible with J, commuting with translate
  core ⊆ W                       -- compact smooth phase tests, preserved by both
```

(Field names indicative; final names follow Mathlib conventions, no person names.)

Generalized from JFA `Mollification/` (8 files) and `Forms/Velocity*.lean`:

- position convolution `η ⋆ₓ ·` as a Bochner average of translations; contraction; strong
  convergence; adjoint = reflected kernel; maps the core into itself;
- `v·∇ₓ(η ⋆ₓ χ_n u) = Σᵢ (∂ᵢη) ⋆ₓ (vᵢχ_n u)`: bounded and skew on the diagonal;
- the transport regularization `A_n = η_n ⋆ₓ χ_n` satisfies the hypotheses of L0.

### L2. Main theorem

`energy_eq_of_weakTransport`: for `E : TransportEnergySpace d`, `u ∈ L²(0,T; E.W)`,
`F ∈ L²(0,T; E.W*)` and the compact-test weak equation `∂ₜu + v·∇ₓu = F` with initial datum `u₀`:

- `u` has a continuous representative in `L²(ℝ²ᵈ)`;
- `‖J u(t)‖² = ‖u₀‖² + 2∫₀ᵗ F(u)` for all `t`;
- difference form for two solutions (uniqueness), and the version with a quadratic damping
  term `κ‖⟨v⟩ u‖²` (ARMA `DampedCutoffEnergy`, `DampedEnergyLimit`).

### L3. Weights

- **Velocity weights `W(v)`**: no new proof, since the weighted space is another
  `TransportEnergySpace`. Lemma: weighted instance from an instance plus a weight.
- **Phase and time weights `W(t,x,v)`**: transform the weak equation (ARMA
  `hasPhaseWeakEquation_mul_weight`) and get the energy identity with the extra term
  `-((∂ₜW + v·∇ₓW)/W) g²`. Hypothesis: `|∂ₜW + v·∇ₓW| ≤ C W m(v)` with a velocity multiplier
  `m`, which covers ARMA's `ϕ⁻¹(x,v)` with `α > 3/2` (Lemma 4.8, (4.11)) and the Gaussian
  `e^{(ρ-κt)⟨v⟩²}`.
- **`L^∞ₓ` classes**: `L^∞ₓ L²ᵥ` sits in the `ϕ⁻¹`-weighted `L²`; one embedding lemma.

300–500 lines.

### L4. Instances and retrofit

- JFA `B⁰`, AA `W K`, ARMA Gaussian and polynomial classes: one instance each (50–150 lines);
- delete the replaced files (JFA `Mollification/` and most of `Forms/`, AA `ComponentEnergy`,
  ARMA graph, cutoff, damped and weighted-equation files); repoint callers, no aliases;
- ARMA's spatial Fourier cutoff `S_N(Dₓ)` (route (a)) becomes unnecessary; retire it at the
  retrofit if nothing else uses it.

## 4. Decisions for the user

- **D1. Velocity-space abstraction.** (a) Abstract `W` with an embedding `J` into phase `L²`
  (covers the collision graphs `B⁰`, `W K` directly). (b) Bochner `L²ₓ(V_v)` for a velocity
  Hilbert space `V_v` (cleaner statement, but JFA/AA/ARMA spaces would need bridges).
  **Recommend (a).**
- **D2. Spatial regularizer.** (a) Convolution mollifier (JFA; no Fourier transform, preserves
  compact support and positivity, works on the torus). (b) Fourier cutoff `S_N(Dₓ)` (ARMA
  route (a), the paper's choice). One canonical choice only. **Recommend (a).**
- **D3. Canonical weak form and placement.** The compact-test predicate already exists in
  `Equations/Boltzmann/WeakSolutions/` (`PhaseTest`, `HasPhaseWeakEquation`, 442 lines, added
  by ARMA). It contains no collision; the source is abstract. **Recommend** moving it, with
  the new layer, to a kinetic-level folder `KineticTheory/WeakSolutions/`. This is a move in a
  shared folder, so it needs your approval. `KineticTheory/Calculus/` is the alternative, but
  its README limits imports to Mathlib and `KineticTheory.Basic`, and this layer imports the
  Toolkit.
- **D4. Domain.** `ℝᵈ` first (all four papers). The torus needs only a translation group on
  `𝕋ᵈ`; add it when a torus paper needs it.
- **D5. Timing.** See §6.

## 5. Estimate

| Layer | Bottom-up lines |
|---|---:|
| L0 Toolkit | 150–250 |
| L1 regularization | 700–1,100 |
| L2 main theorem, difference, damping | 200–350 |
| L3 weights, `L^∞ₓ` | 300–500 |
| **New layer** | **1,350–2,200** |
| Calibrated (×1.5–1.9) | **2,000–4,000; plan with about 3,000** |
| L4 instances | +200–600 |
| L4 deletions | −3,500 to −5,000 |

The net line change of the retrofit is negative. The main gain is in later work: ARMA
Phases 5, 7 and 8, and each later paper, should cite L2 instead of rebuilding about 1–2k lines.

## 6. Order and timing

1. Approve D1–D5 and this plan.
2. **Build L0–L3 as new files only**, in parallel with ARMA, so that ARMA Phase 5 can use it.
   No edits to any file ARMA imports. One agent; the coordinator does the full builds.
3. Validate on one instance before the rest: JFA `B⁰`, the original source of the argument.
   Prove that JFA's existing component energy identity follows from L2 in under 150 lines.
4. Tell ARMA through §R to use L2 from Phase 5 on.
5. **Retrofit** JFA, AA and ARMA Phase 4 at ARMA's final checkpoint (end of Phase 9), in one
   rebuild. The D3 move happens in the same rebuild.

## 7. Rules

- Regularization acts on a given solution; it is not Galerkin in `x`.
- Typed spaces with named instances; Mathlib naming; minimal imports; no person names.
- Hypotheses no stronger than the papers': every hypothesis of L2 must hold for the four
  existing copies, which step 3 of §6 checks for JFA and L4 checks for the others.
- Delete duplicates at the retrofit; no aliases.

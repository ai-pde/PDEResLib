# Completing Theorem 1.2 of [11] by the splitting route

Instructions for formalizing AMSY Theorem 1.2 (global existence, uniqueness, non-negativity and
exponential decay) in `Equations/Boltzmann/Papers/AMSY-Hk/`. Continue until the target theorem of Section 3
is proved with no `sorry`, then stop and report. The mathematical proof is in
`Equations/Boltzmann/Papers/AMSY-Hk/Design-Note/THM-1.2-WITHOUT-SEC5.md` (read it first; equation labels (S1), (S2), (E1),
(E2) refer to it). This note turns it into formalization steps on top of the Theorem 1.1 code.

## 1. Rules

The rules of `THM-1.1-COMPLETION.md` §1 apply unchanged: stay inside `/Users/weiran/pde_ai` and the
paper folder; do not edit `Spectral/`, `Spaces/RealStructure.lean` or `Existence/RealOperators.lean`
(import them freely); no `sorry`, `axiom`, `native_decide`, `import Mathlib`; lines ≤ 100
characters, files ≤ 1500 lines; hypotheses never stronger than the paper's; log every
declaration in `LOCAL-STATEMENTS.tsv` and every deviation in `README.md`; no git.

Additional rules for this task:

- **No new names containing "jet"** (the rename of `WeightedJet` to `PhaseSobolev` comes later).
- **Heartbeats.** Do not raise `maxHeartbeats` above 1M. If a declaration times out in
  `whnf`/`isDefEq`, introduce `irreducible_def`s with their `_apply` lemmas, or state the goal on
  the components (`PhaseL2`, Bessel spaces) instead of whole jets.
- **Reuse, do not re-prove.** Every collision estimate needed here already exists for Theorem 1.1
  (Props 2.2–3.4, the continuous Prop 3.2, the Step A collision bound, the frozen linear solver,
  the difference energy at lower weight). Generalize an existing lemma by adding a hypothesis or a
  term only when the new use needs it.
- **Proof completion.** Work through each proof obligation until it is discharged. Never use
  `sorry` or `axiom`.

## 2. What is already available

| Ingredient | Where |
|---|---|
| Local existence, uniqueness, non-negativity (Thm 1.1) | `Existence/LocalTheorem.lean` (`localWellPosedness`), `LocalStatement.lean` |
| Weak formulation, solution class | `Spaces/WeakForm.lean` (`IsWeakSolution`), `IsLocalSolution`, `HasVelocityDissipation` |
| Frozen linear solver (Lemma 7.1): Galerkin, viscosity, Riesz, κ → 0, energy bound (7.2) by l.s.c. | `Existence/Projected*`, `ViscousExistence`, `FrozenGalerkinLimit`, `Inviscid*` |
| Energy at lower weight for differences of weak solutions (Gelfand time derivative) | `Existence/IterationDifferenceEquation` (`frozenDifferenceEquation_memW`), `IterationEstimate` |
| Time trace and continuity bridges | `Existence/ProjectedTimeTrace.lean` |
| Collision estimates | Props 2.2 (`CollisionUpper`), 3.1, 3.3 (`MaxwellianExtension`), 3.4, continuous 3.2 (`Energy/ContinuousCoercivity`) |
| Real structure | `Spaces/RealStructure`, `Existence/RealOperators` |
| DMS decay in the Gaussian phase space | `Spectral/DMS/GaussianDecay.lean`, `exists_phaseSemigroup_decay`: `‖(1 − π) e^{t𝓛}‖ ≤ 2e^{−κt}` |
| Gaussian macroscopic projection `π`, weighted projection `P`, `P ∘ i = i ∘ π` | `Spectral/PhaseMacroProjection` (`phaseMacroProj`), `Spectral/WeightedMacroProjection` (`weightedPhaseMacroProj`, `weightedPhaseMacroCoeff`) |
| Gaussian space into polynomial weights | `Spectral/WeightedEmbedding` |
| H^s lower bound of the Dirichlet form on the microscopic part | B3: `NonCutoff/Linearized/TripleNormCoercivity` (Schwartz core), form-domain extension pattern in `Spectral/GaussianSpectrum/Dissipation` |

The hypotheses of `exists_phaseSemigroup_decay` (tail bound, `0 < s < 1`, `0 ≤ γ + 2s`, grazing
lower bound `c θ^{−1−2s} ≤ sin θ · b(cos θ)`, `kin = r^γ`) follow from those of
`localWellPosedness`. Derive them once in a small lemma.

## 3. Target statement

Add to a new file `Existence/GlobalStatement.lean` (the statement and the I3 correction were approved by the user on
2026-12-03; any later change needs approval):

```lean
/-- The perturbation has zero mass, momentum and energy: (1.7), with the misprint of [11]
corrected (audit item I3: the constraint is `∫∫ f (1, v, |v|²) = 0`). -/
def WeightedJet.HasZeroHydroMoments (f : WeightedJet 0 m₀ k) : Prop := …
  -- every `weightedPhaseMacroCoeff hk i` of the order-zero component vanishes

/-- AMSY Theorem 1.2. -/
def GlobalStabilityDecay (K : CollisionKernel 3) (s γ : ℝ) (m₀ : ℝ≥0) : Prop :=
  ∃ k₀ : ℝ, ∀ k : ℝ, k₀ ≤ k →
    ∃ ε₀ > (0 : ℝ), ∃ rate > (0 : ℝ), ∃ c > (0 : ℝ), ∃ δ₁ > (0 : ℝ),
      ∀ f₀ : WeightedJet 0 m₀ k, f₀.IsReal → f₀.HasNonnegativeDensity →
        f₀.HasZeroHydroMoments → ‖f₀‖ ≤ ε₀ →
        ∃ f : ℝ → WeightedJet 0 m₀ k,
          (∀ T > (0 : ℝ), IsLocalSolution K s γ T δ₁ f₀ f) ∧
          (∀ᵐ t ∂volume.restrict (Ioi 0), ‖f t‖ ≤ c * Real.exp (-rate * t) * ‖f₀‖) ∧
          ∀ g : ℝ → WeightedJet 0 m₀ k, (∀ T > (0 : ℝ), IsLocalSolution K s γ T δ₁ f₀ g) →
            g =ᵐ[volume.restrict (Ioi 0)] f
```

Final theorem `globalStabilityDecay` with exactly the hypotheses of `localWellPosedness`.
Deviations to record in `README.md`: (1.7) corrected as above (I3); uniqueness in the class of
`IsLocalSolution` on every interval (as in Thm 1.1); `‖f t‖` is the `Y_l` norm (= `‖F − μ‖_{Y_l}`).

## 4. Steps

Approximate sizes are for planning, not budgets.

**A. Conservation (0.5–1k).** For a weak solution in the class, the hydrodynamic moments of the
order-zero component are constant in time, so `HasZeroHydroMoments` holds for every t if it holds
at t = 0. Weak form with mode `n = 0` and tests `ψ χ_ρ` (ψ ∈ {1, vᵢ, |v|²}, χ_ρ a smooth cutoff,
Schwartz); the collision moment vanishes in the limit ρ → ∞ (collision invariants:
`CollisionGeometry/CollisionInvariants`; weighted bounds of `F = μ + f` make the cutoff error
vanish), and the transport moment vanishes at `n = 0`. Use `ProjectedTimeTrace` for the
pointwise-in-time statement.

**B. Uniform local theory and continuation (1–2k).**
1. `localWellPosedness_uniform`: the same theorem with `T` chosen before `f₀` (depending only on
   `k`, `δ₀` and the kernel). Re-read the proof of `localWellPosedness`; the time comes from the
   constants of `FrozenIterationBall`, so this should be a reorganization, not new mathematics.
   (A new theorem with a stronger conclusion: no approval needed.)
2. Time translation (the equation is autonomous) and gluing: two solutions on `[0, t₀]` and
   `[t₀, t₀ + T]` that agree at `t₀` give a solution on `[0, t₀ + T]` (use the trace lemmas).
3. Continuation: if a solution exists on `[0, T]` with `sup ‖f(t)‖ ≤ ε₀/2`, it extends to
   `[0, T + T₀]`. Global existence then follows from the a priori bound of Step G.

**C. The Gaussian part f₂ (1.5–3k).** Work in the Gaussian phase space with two x-derivatives,
`G₂ = {h : ∂ₓ^α h ∈ GaussianPhaseSpace 3, |α| ≤ 2}`, or equivalently mode-wise with weights ⟨n⟩⁴.
1. `exists_phaseSemigroup_decay` on `G₂`: the semigroup acts mode by mode, so it commutes with the
   derivative multipliers; lift the bound and `π` to `G₂`.
2. Bounded maps: `χ_R` (smooth velocity cutoff, x-independent) maps `Y_l` jets into `G₂` with norm
   `≤ C(R)`; the inclusion `G₂ → Y_l` is bounded (`WeightedEmbedding`). Both commute with `∂ₓ^α`
   and preserve real fields (`WeightedJet.IsReal.map`).
3. **Define f₂ without solving for f₁ first:** f₂ is the unique solution in `C([0, T]; G₂)` of the
   Volterra equation
   `f₂(t) = ∫₀ᵗ S_G(t − τ) M χ_R (f(τ) − f₂(τ)) dτ`
   (Picard iteration; `M χ_R` is bounded on `G₂` and `S_G` is uniformly bounded). Set
   `f₁ := f − f₂`. By construction f₂ is the Duhamel solution of (S2) with source `M χ_R f₁`.
4. Decay bound, Section 4(a) of the proof note: with `P f = 0` (Step A) and `π f₂ = −P f₁`
   (`P ∘ i = i ∘ π`), get
   `sup e^{λt}‖f₂‖_{G₂} ≤ C sup e^{λt}‖f₁‖_{Y_l}` and the `L²`-in-time version.
5. Dissipation (E2): energy inequality for the mild solution f₂ in `G₂`,
   `½‖f₂(t)‖² + ∫₀ᵗ 𝒟(f₂) ≤ ∫₀ᵗ ⟨M χ_R f₁, f₂⟩`, obtained for data and source in the generator
   domain and extended by density and lower semicontinuity of `𝒟`. Then the B3 H^s lower bound on
   the microscopic part (extended to the form domain by l.s.c., as in `Dissipation.lean`) gives
   `∫ e^{2λt} D_G(f₂) ≤ C ∫ e^{2λt} D_l(f₁)`.
6. Mild ⇒ weak: f₂ satisfies the weak form of (S2) against the separated tests of `IsWeakSolution`.
   The moment test `u ↦ ∫ û_n φ` is the `G₂` inner product with `μφ`, and `μφ` lies in the domain
   of the adjoint generator on mode n (Schwartz core of `Spectral/DMS/ModeOperator`).

**D. The polynomial part f₁ (2–4k).**
1. **Linear solver.** Solve, by the Theorem 1.1 machinery (Galerkin truncation, viscosity, Riesz,
   κ → 0), the linear problem
   `∂ₜw + v·∇ₓw = Q(μ + f, w) + Q(w, μ) − M χ_R w + Q(f, f₂)`, `w(0) = f₀`,
   with frozen background `f` (the solution) and the known source `Q(f, f₂)`. Compared with
   Lemma 7.1 there are two extra linear terms: `Q(w, μ)` (bounded by Prop 3.3) and `−M χ_R w`
   (bounded, nonpositive in the energy). Generalize the existing frozen solver by these terms
   rather than copying it. The source `Q(f, f₂)` pairs by Prop 2.2 with `σ = 0`, the weight loss
   `2s` going to the Gaussian factor f₂ (`D_G(f₂)`).
2. **Energy inequality (E1) by construction.** The approximations satisfy the energy identity; the
   estimate of Section 3 of the proof note (Prop 3.2 with `F = μ + f`, Prop 3.4 for the
   x-commutators, Prop 3.3 for `Q(·, μ)`, the `−Mχ_R` term absorbing the growth on `|v| ≤ R`, the
   `γ₀` term on `|v| > R`) holds for them uniformly, with the time weight `e^{2λt}`; pass to the
   limit by lower semicontinuity as for (7.2). Absorb `C‖f‖ D_l(w)` into the left side before the
   limit. Keep the constants `C_l` independent of `R` and `M` (check 1 of the proof note).
3. **Identification `w = f − f₂`.** Both are weak solutions of the same linear problem with the
   same datum (for `f − f₂`: subtract the weak form of (S2), Step C6, from that of f). Uniqueness:
   the difference solves the homogeneous linear problem; use the lower-weight energy of
   `frozenDifferenceEquation_memW` / `exists_frozen_difference_contraction`, extended by the two
   extra linear terms. Hence f₁ = f − f₂ satisfies (E1).

**E. Smallness inputs (0.3–0.6k).** `sup_x ‖f‖_{L¹_{3+γ+2s}} ≤ δ` from `‖f‖_{Y_l}` small
(`H²ₓ ⊂ L^∞ₓ`, `Spaces/TorusEmbedding`, `JetEmbedding`), with the weight conditions of check 2 of
the proof note. Include `k₀` large enough for every weight condition used.

**F. Closing the estimate (1–2k).** On `[0, T]`, with
`X(T) = sup e^{2λt}‖f₁‖²_{Y_l} + ∫₀ᵀ e^{2λt} D_l(f₁)`, combine (E1), (E2) and Step C4:
`X(T) ≤ ‖f₀‖² + C X(T)^{3/2}`, hence `X(T) ≤ 2‖f₀‖²` by continuity in T (X is continuous because
f₁ is continuous into `Y_l`, from the trace lemmas). Then
`‖f(t)‖ ≤ ‖f₁(t)‖ + C‖f₂(t)‖_{G₂} ≤ C e^{−λt}‖f₀‖` and `∫₀^∞ D_l(f) ≤ C‖f₀‖²`.
Choose in this order: `R` (absorption on `|v| > R`), `M`, the rate `λ < min(κ, c₁/4)`, then `ε₀`.

**G. Global theorem (0.5–1k).** Continuation (Step B3) with the bound of Step F gives a solution on
every `[0, T]`; the `IsLocalSolution` bounds hold with `δ₁` from Step F (total dissipation
`≤ C‖f₀‖² < δ₁²`); non-negativity on each interval from Thm 1.1; decay from Step F; uniqueness by
local uniqueness on consecutive intervals. Prove `globalStabilityDecay`.

## 5. Order of work

A, B1, C1–C2 first (small, independent). Then C3–C4 and D1 (the main constructions), then D2–D3,
C5–C6, E, F, G.

## 6. Out of scope

Thm 4.3, the enlargement (Thm 4.4, Cor 4.2), §5 and the norm `|||·|||` are not used. The cleanup
(jet rename, kernel-hypothesis bundling, heartbeats) is a separate task after Theorem 1.2. Do not
move files to shared folders.

Expected size: about 8–15k lines (the proof note estimated 5–10k before the Theorem 1.1
experience; the generalized linear solver and the Gaussian energy inequality are the uncertain
parts).

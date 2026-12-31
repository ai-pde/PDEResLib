import PDEResLib.KineticTheory.Landau.Implosion.Bridge.Main.Package

/-!
# Finite-time implosion for the Landau equation: the statement

The inhomogeneous Landau equation in `ℝ³_x × ℝ³_v` with Knudsen number `ε₀`,

  `∂_t f + v·∇_x f = ε₀⁻¹ Q(f, f)`   (BCGJVY (1.1)),

where `Q = Landau.collision γ` acts in `v` for each `(t, x)`. pde_ai's kernel is
`|z|^{γ+2}(I − ẑ⊗ẑ)`, while BCGJVY's is `(8π)⁻¹|z|^{γ+2}(I − ẑ⊗ẑ)`; the factor is absorbed into
the Knudsen number (`ε₀ ↦ 8π ε₀`), which only rescales `ε*` in the main theorem.

`landau_implosion` is BCGJVY Theorem 1.1, under three assumptions:

* an imploding Euler profile (`ImplodingProfile`, Shao–Wang–Wei–Zhang) with
  `(γ + 3)/(γ + 2) < r` (i.e. `ω(γ, r) > 0`, (2.11a)) and `r < 3 − √3` (the field
  `ImplodingProfile.r_lt`);
* Guo's coercivity of the linearized Landau operator, `∃ δ, SigmaCoercive 3 γ δ` ([47, Lemma 5]);
* local well-posedness of the augmented equation (10.1), `BridgeLocalWellPosed γ P`
  (BCGJVY Theorem 10.1, assumed by user decision), for the macroscopic package `bridgeMacro`
  built in `Bridge/All.lean` from the Euler linear stability (part B).

It is proved in `Bridge/All.lean` (`landau_implosion_of_assumptions`) from
`landau_implosion_of_framework` (`Construction/All.lean`).

The equation and the moments are in `KineticTheory/Landau/Operator/Equation.lean`; the profile
hypothesis in `FluidEquations/Euler/Compressible/Implosion/Profile.lean`.

**Correction to the paper.** BCGJVY Theorem 1.1 states that the initial energy density `e_in`
decays to `0` at infinity. This is incompatible with the other properties of the datum: the
construction has `f_in ≥ M/2` (9.20), and the density lower bound `ϱ_in ≥ c₁ > 0` together with
`ρ̄ = C̄³`, `Θ̄ = (3/5)C̄²` forces a temperature bounded below at infinity; the paper's proof (§9.3,
Step 1) only shows that `e_in` is bounded. The incompatibility is intrinsic: the Gaussian bound
gives `f_in ≤ c`, so `ϱ_in(x) ≥ c₁` forces `e_in(x) ≥ c∫_{B_R}|v|² dv > 0` with `c|B_R| = c₁`
(bathtub principle). The statement here has `e_in → e∞ > 0` instead (the momentum density does
decay to `0`).

**Velocity decay (final audit, 2026-11-18, settled).** The collision operator is built from
Bochner integrals (which are `0` for non-integrable integrands). `IsLandauSolution`
(`KineticTheory/Landau/Operator/Equation.lean`) therefore asks for Schwartz velocity slices
`f(t, x, ·) ∈ 𝓢(ℝ³)`, on which the collision integrals converge absolutely
(`IsLandauSolution.collision_integrable`, `KineticTheory/Landau/Operator/CollisionIntegrable.lean`).
-/

open MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace

noncomputable section

namespace KineticTheory.Landau.Implosion

open FluidEquations.CompressibleEuler.Implosion

/-- **BCGJVY Theorem 1.1**, assuming the Shao–Wang–Wei–Zhang profile `P` (with
`(γ + 3)/(γ + 2) < r < 3 − √3`), Guo's coercivity [47, Lemma 5] (`hcoer`) and BCGJVY Theorem 10.1
(`hlwp`, local well-posedness of (10.1), assumed by user decision). The energy conjunct is
corrected (`e_in → e∞ > 0`, see the module docstring). -/
theorem landau_implosion {γ : ℝ} (hγ : √3 < γ) (hγ2 : γ ≤ 2) (P : ImplodingProfile)
    (hr : (γ + 3) / (γ + 2) < P.r) (hcoer : ∃ δ : ℝ, Landau.SigmaCoercive 3 γ δ)
    (hlwp : BridgeLocalWellPosed γ P) :
    ∃ εs : ℝ, 0 < εs ∧ ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ εs →
      ∃ (fin : Vel 3 → Vel 3 → ℝ) (f : ℝ → Vel 3 → Vel 3 → ℝ),
        -- the initial datum
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : Vel 3 × Vel 3 ↦ fin p.1 p.2) ∧
        (∀ x v, 0 < fin x v) ∧
        (∃ c K : ℝ, 0 < K ∧ ∀ x v, fin x v ≤ c * Real.exp (-K * ‖v‖ ^ 2)) ∧
        (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ ∀ x, c₁ ≤ massDensity fin x ∧ massDensity fin x ≤ c₂) ∧
        (∃ K : ℝ, ∀ x, ‖momentumDensity fin x‖ ≤ K ∧ energyDensity fin x ≤ K) ∧
        Tendsto (fun x ↦ momentumDensity fin x) (cocompact (Vel 3)) (𝓝 0) ∧
        (∃ e : ℝ, 0 < e ∧ Tendsto (fun x ↦ energyDensity fin x) (cocompact (Vel 3)) (𝓝 e)) ∧
        -- the solution
        IsLandauSolution γ ε₀ 1 f ∧ (∀ x v, f 0 x v = fin x v) ∧
        -- (a) regularity: bounded, Hölder and gradient blowup at the origin, smooth elsewhere
        (∃ K : ℝ, ∀ t ∈ Ico (0 : ℝ) 1, ∀ x v, f t x v ≤ K) ∧
        (∀ (α : NNReal), 0 < α → α ≤ 1 → ∀ K : NNReal, ∃ t₀ < (1 : ℝ),
          ∀ t ∈ Ioo t₀ 1, ¬ HolderWith K α (fun x ↦ f t x 0)) ∧
        (∀ v (M : ℝ), ∃ t₀ < (1 : ℝ), ∀ t ∈ Ioo t₀ 1, ∃ x : Vel 3,
          ‖x‖ ≤ (1 - t) ^ (1 / P.r) ∧ M < ‖fderiv ℝ (fun y ↦ f t y v) x‖) ∧
        (∀ x : Vel 3, x ≠ 0 → ∀ v, ∀ j : ℕ, j ≤ 16 → ∃ K : ℝ, ∀ t ∈ Ico (0 : ℝ) 1,
          ‖iteratedFDeriv ℝ j (fun p : Vel 3 × Vel 3 ↦ f t p.1 p.2) (x, v)‖ ≤ K) ∧
        -- (b) hydrodynamic limit in self-similar variables (1.6)
        (∀ X V : Vel 3, Tendsto
          (fun t ↦ f t ((1 - t) ^ (1 / P.r) • X) ((1 - t) ^ (1 / P.r - 1) • V))
          (𝓝[<] 1) (𝓝 (profileMaxwellian P X V))) ∧
        -- (c) implosion of the hydrodynamic fields (1.7)
        (∀ X : Vel 3, Tendsto
          (fun t ↦ (1 - t) ^ (3 * (P.r - 1) / P.r) *
            massDensity (f t) ((1 - t) ^ (1 / P.r) • X)) (𝓝[<] 1) (𝓝 (P.rho X))) ∧
        (∀ X : Vel 3, Tendsto
          (fun t ↦ (1 - t) ^ (4 * (P.r - 1) / P.r) •
            momentumDensity (f t) ((1 - t) ^ (1 / P.r) • X)) (𝓝[<] 1)
            (𝓝 (P.rho X • P.vel X))) ∧
        (∀ X : Vel 3, Tendsto
          (fun t ↦ (1 - t) ^ (5 * (P.r - 1) / P.r) *
            energyDensity (f t) ((1 - t) ^ (1 / P.r) • X)) (𝓝[<] 1)
            (𝓝 (3 * P.rho X * P.theta X + P.rho X * ‖P.vel X‖ ^ 2))) :=
  landau_implosion_of_assumptions hγ hγ2 P hr hcoer hlwp

end KineticTheory.Landau.Implosion

end

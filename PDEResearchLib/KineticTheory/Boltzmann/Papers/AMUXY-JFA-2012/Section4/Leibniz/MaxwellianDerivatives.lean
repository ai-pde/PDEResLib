import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Background.BackgroundAngularLimit

/-! # The Maxwellian derivatives in the velocity Leibniz rule

The velocity Leibniz rule (4.4) of [AMUXY12],

  `∂^α_β Γ(f, g) = ∑ C T(∂^{α₁}_{β₁} f, ∂^{α₂}_{β₂} g, ∂^{β₃} μ^{1/2})`,

puts velocity derivatives on the Maxwellian factor of `Γ(f, g) = T(f, g, μ^{1/2})`. This file
defines these derivatives as iterated directional derivatives of the square-root Maxwellian, shows
that each is a Gaussian `G_{3/16}` times a Schwartz profile, and specializes the tested Leibniz rule
of `BackgroundAngularLimit` to them.

## Main definitions

* `AMUXY.JFA.maxwellianDerivative directions`: `∂_{e₁} ⋯ ∂_{e_k} μ^{1/2}` as a Schwartz function.

## Main results

* `AMUXY.JFA.maxwellianDerivative_gaussianProfile`: `∂^β μ^{1/2} = G_{3/16} r` with `r` Schwartz.
* `AMUXY.JFA.exists_maxwellianDerivative_bounds`: `|∂^β μ^{1/2}|, |∇∂^β μ^{1/2}| ≤ A G_{3/16}`.
* `IsPowerLawNonCutoff.maxwellianDerivative_pairing_lineDeriv_test`: one step of (4.4) in tested
  form, the new derivative on the background appending a direction to the list.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open PDEResLib
open scoped SchwartzMap RealInnerProductSpace LineDeriv

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann

open AMUXY.JFA

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "G" => backgroundGaussian

/-- Iterated directional derivatives of the square-root Maxwellian.
The directions can be repeated coordinate vectors. For `directions = [e₁, …, e_k]` this is
`∂_{e₁} ⋯ ∂_{e_k} μ^{1/2}`; the empty list gives `μ^{1/2}` itself. -/
def AMUXY.JFA.maxwellianDerivative (directions : List V) : S :=
  directions.foldr (fun e m => ∂_{e} m) (stdMaxwellianPowerRealSchwartz 3 (1 / 2) (by norm_num))

/-- A Gaussian times a Schwartz profile stays of this form after one directional derivative:
`∂_e (G_a r) = G_a q` with `q = ∂_e r - 2a ⟨v, e⟩ r`. -/
private theorem AMUXY.JFA.gaussianProfile_lineDeriv (a : ℝ) {m r : S}
    (hm : ∀ v : V, m v = G a v * r v) (e : V) :
    ∃ q : S, ∀ v : V, (∂_{e} m) v = G a v * q v := by
  let p : V → ℝ := fun v => inner ℝ v e
  let q : S := (∂_{e} r) - (2 * a) • SchwartzMap.smulLeftCLM ℝ p r
  refine ⟨q, fun v => ?_⟩
  have hp : p.HasTemperateGrowth := Function.hasTemperateGrowth_inner_left e
  have hmr : (m : V → ℝ) = fun w : V => G a w * r w := funext hm
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hmr,
    fderiv_fun_mul (hasFDerivAt_backgroundGaussian a v).differentiableAt
      r.differentiable.differentiableAt, (hasFDerivAt_backgroundGaussian a v).fderiv]
  simp only [q, sub_apply, smul_apply, smul_eq_mul,
    SchwartzMap.smulLeftCLM_apply_apply hp, SchwartzMap.lineDerivOp_apply_eq_fderiv,
    add_apply, innerSL_apply_apply, p]
  ring

/-- Every derivative of the square-root Maxwellian retains a fixed Gaussian
factor, with the remaining polynomial and decay in a Schwartz profile. -/
theorem AMUXY.JFA.maxwellianDerivative_gaussianProfile (directions : List V) :
    ∃ r : S, ∀ v : V, maxwellianDerivative directions v = G (3 / 16) v * r v := by
  induction directions with
  | nil =>
    let c := (2 * Real.pi) ^ (-(3 : ℝ) / 2)
    refine ⟨c ^ (3 / 8 : ℝ) • stdMaxwellianPowerRealSchwartz 3 (1 / 8) (by norm_num), ?_⟩
    intro v
    simp only [maxwellianDerivative, List.foldr_nil, smul_apply,
      stdMaxwellianPowerRealSchwartz_apply, smul_eq_mul, backgroundGaussian, stdMaxwellian_def]
    change (c * Real.exp (-‖v‖ ^ 2 / 2)) ^ (1 / 2 : ℝ) =
      Real.exp (-(3 / 16 * ‖v‖ ^ 2)) *
        (c ^ (3 / 8 : ℝ) * (c * Real.exp (-‖v‖ ^ 2 / 2)) ^ (1 / 8 : ℝ))
    have hc : 0 < c := by unfold c; positivity
    rw [Real.mul_rpow hc.le (Real.exp_nonneg _), Real.mul_rpow hc.le (Real.exp_nonneg _),
      ← Real.exp_mul, ← Real.exp_mul]
    calc
      _ = c ^ ((3 / 8 : ℝ) + 1 / 8) * Real.exp (-(3 / 16 * ‖v‖ ^ 2) +
          (-‖v‖ ^ 2 / 2) * (1 / 8)) := by
        rw [show (3 / 8 : ℝ) + 1 / 8 = 1 / 2 by norm_num]
        congr 2
        ring
      _ = _ := by rw [Real.rpow_add hc, Real.exp_add]; ring
  | cons e directions ih =>
    obtain ⟨r, hr⟩ := ih
    exact gaussianProfile_lineDeriv (3 / 16) hr e

/-- Bounds for a differentiated Maxwellian and its gradient in (4.4):
`|m(v)| ≤ A G_{3/16}(v)` and `‖∇m(v)‖ ≤ A G_{3/16}(v)` for `m = maxwellianDerivative directions`. -/
theorem AMUXY.JFA.exists_maxwellianDerivative_bounds (directions : List V) :
    ∃ A : ℝ, 0 ≤ A ∧
      (∀ v : V, ‖maxwellianDerivative directions v‖ ≤ A * G (3 / 16) v) ∧
      (∀ v : V, ‖fderiv ℝ (maxwellianDerivative directions) v‖ ≤ A * G (3 / 16) v) := by
  obtain ⟨r, hr⟩ := maxwellianDerivative_gaussianProfile directions
  obtain ⟨A, hA, h⟩ := exists_gaussianProfile_bounds (3 / 16) (by norm_num) r
  refine ⟨A, hA, fun v => (hr v).symm ▸ (h v).1, ?_⟩
  have he : (maxwellianDerivative directions : V → ℝ) = fun v => G (3 / 16) v * r v :=
    funext hr
  rw [he]
  exact fun v => (h v).2

/-- Tested velocity Leibniz rule for every Maxwellian derivative in (4.4):
`-(T(f, g, m), ∂_e h) = (T(∂_e f, g, m), h) + (T(f, ∂_e g, m), h) + (T(f, g, ∂_e m), h)` with
`m = maxwellianDerivative directions` and `∂_e m = maxwellianDerivative (e :: directions)`. -/
theorem NonCutoff.IsPowerLawNonCutoff.maxwellianDerivative_pairing_lineDeriv_test
    {K : CollisionKernel 3}
    {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (directions : List V) (e : V) (f g h : S) :
    -backgroundCollisionPairing K (maxwellianDerivative directions) f g (∂_{e} h : S) =
      backgroundCollisionPairing K (maxwellianDerivative directions) (∂_{e} f : S) g h +
        backgroundCollisionPairing K (maxwellianDerivative directions) f (∂_{e} g : S) h +
        backgroundCollisionPairing K (maxwellianDerivative (e :: directions)) f g h := by
  obtain ⟨A, hA, hm, hd⟩ := exists_maxwellianDerivative_bounds directions
  obtain ⟨B, hB, hm', hd'⟩ := exists_maxwellianDerivative_bounds (e :: directions)
  exact hK.backgroundCollisionPairing_lineDeriv_test e (maxwellianDerivative directions)
    f g h hA hB hm hd hm' hd'

end KineticTheory.Boltzmann

import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Leibniz.MaxwellianDerivatives
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Trilinear.LocalCommutators.LocalCommutatorRemainder

/-! # Local Gaussian factors for the weighted differentiated collision pairing

In the near-velocity part of the weight commutator for `T(f, g, m)` with `m = ∂^{β₃} μ^{1/2}`,
the two inputs and the test are damped by `μ^{1/40}` at their velocities `v_*`, `v` and `v'`.
Energy conservation `|v|² + |v_*|² = |v'|² + |v'_*|²` lets the three damping factors be
taken out of the background `m(v'_*)`, which leaves the residual background

  `R(w, y) = μ(w)^{-1/20} μ(y)^{-1/40} m(y)`,  `w = v'`, `y = v'_*`.

This file proves that `R` satisfies the two local gain-factor bounds needed in the commutator
remainder: `⟨w⟩^ℓ |R(w, y)|` is bounded and `⟨w⟩^ℓ |R(w, y) - R(w, u)| ≤ A |y - u|` near the
diagonal. Combined with the mean value bound for the weight increment `⟨v'⟩^ℓ - ⟨v⟩^ℓ` this gives
`HasLocalCommutatorGainBounds`.

## Main definitions

* `localBackgroundGaussian m w y`: the residual background `R(w, y)` above.

## Main results

* `exists_localBackgroundGaussian_bounds`: the bounded and Lipschitz estimates for `R`.
* `exists_localBackgroundGainBounds`: `HasLocalCommutatorGainBounds` for every Maxwellian
  derivative.
* `localBackgroundGaussian_factorization`:
  `m(v'_*) = μ(v_*)^{1/40} μ(v)^{1/40} μ(v')^{1/40} R(v', v'_*)`.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open Metric PDEResLib
open scoped ENNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "M" => stdMaxwellian 3
local notation "G" => backgroundGaussian

/-- The remaining background after damping the two inputs and the test
by `μ^(1/40)`. Energy conservation combines the two incoming Gaussian powers. Explicitly
`R(w, y) = μ(w)^{-1/20} μ(y)^{-1/40} m(y)`. -/
def localBackgroundGaussian (m : V → ℝ) (w y : V) : ℝ :=
  M w ^ (-(1 / 20 : ℝ)) * (M y ^ (-(1 / 40 : ℝ)) * m y)

/-- The damped Maxwellian derivative `F = μ^{-1/40} ∂^β μ^{1/2}` is differentiable, and `F` and
`∇F` are bounded by `A μ^{7/20}`. -/
private theorem exists_localBackgroundEnvelope (directions : List V) :
    let F (v : V) := M v ^ (-(1 / 40 : ℝ)) * maxwellianDerivative directions v
    ∃ A : ℝ, 0 ≤ A ∧ Differentiable ℝ F ∧
      ∀ v : V, ‖F v‖ ≤ A * M v ^ (7 / 20 : ℝ) ∧
        ‖fderiv ℝ F v‖ ≤ A * M v ^ (7 / 20 : ℝ) := by
  intro F
  obtain ⟨r, hr⟩ := maxwellianDerivative_gaussianProfile directions
  let c := (2 * Real.pi) ^ (-(3 : ℝ) / 2)
  let R := c ^ (-(1 / 40 : ℝ)) • r
  have hc : 0 < c := by unfold c; positivity
  have he : F = fun v : V => G (7 / 40) v * R v := by
    funext v
    unfold F R
    rw [hr, maxwellian_power_gaussian v (-(1 / 40 : ℝ))]
    simp only [smul_apply, smul_eq_mul, backgroundGaussian]
    change c ^ (-(1 / 40 : ℝ)) * Real.exp _ * (Real.exp _ * r v) = _
    rw [← mul_assoc, mul_assoc (c ^ _), ← Real.exp_add]
    ring_nf
  obtain ⟨C, hC, h₁⟩ := exists_gaussianProfile_bounds (7 / 40) (by norm_num) R
  refine ⟨C * (c ^ (7 / 20 : ℝ))⁻¹, by positivity, ?_, fun v => ?_⟩
  · rw [he]
    exact fun v => ((hasFDerivAt_backgroundGaussian _ v).differentiableAt.mul
      R.differentiable.differentiableAt)
  · have hm : M v ^ (7 / 20 : ℝ) = c ^ (7 / 20 : ℝ) * G (7 / 40) v := by
      rw [maxwellian_power_gaussian]
      unfold c backgroundGaussian
      congr 2
      ring
    rw [hm, ← mul_assoc, mul_assoc C, inv_mul_cancel₀ (Real.rpow_pos_of_pos hc _).ne', mul_one, he]
    exact h₁ v

/-- The two estimates needed for the local commutator after Gaussian damping.
The increment estimate uses the gradient on the segment joining the partners. For
`|w - y| ≤ 1` and `|w - u| ≤ 1`: `⟨w⟩^ℓ |R(w, y)| ≤ A` and
`⟨w⟩^ℓ |R(w, y) - R(w, u)| ≤ A |y - u|`. -/
theorem exists_localBackgroundGaussian_bounds (directions : List V) (ℓ : ℝ) :
    let R := localBackgroundGaussian (maxwellianDerivative directions)
    ∃ A : ℝ, 0 ≤ A ∧
      (∀ w y : V, ‖w - y‖ ≤ 1 → bracket w ^ ℓ * ‖R w y‖ ≤ A) ∧
      (∀ w u y : V, ‖w - u‖ ≤ 1 → ‖w - y‖ ≤ 1 →
        bracket w ^ ℓ * ‖R w y - R w u‖ ≤ A * ‖y - u‖) := by
  intro R
  obtain ⟨B, hB, hdiff, hBound⟩ := exists_localBackgroundEnvelope directions
  obtain ⟨C, hC, hC'⟩ := exists_local_bracket_maxwellian_product_le ℓ (7 / 20) (1 / 20)
    (by norm_num) (by norm_num)
  refine ⟨B * C, mul_nonneg hB hC, ?_, ?_⟩
  · intro w y h
    unfold R localBackgroundGaussian
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (stdMaxwellian_pos w).le _)]
    rw [← mul_assoc]
    have hA : 0 ≤ bracket w ^ ℓ * M w ^ (-(1 / 20 : ℝ)) :=
      mul_nonneg (bracket_rpow_nonneg _ _) (Real.rpow_nonneg (stdMaxwellian_pos _).le _)
    calc
      _ ≤ (bracket w ^ ℓ * M w ^ (-(1 / 20 : ℝ))) * (B * M y ^ (7 / 20 : ℝ)) :=
        mul_le_mul_of_nonneg_left (hBound y).1 hA
      _ = B * (bracket w ^ ℓ * M w ^ (-(1 / 20 : ℝ)) * M y ^ (7 / 20 : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hC' w y h) hB
  · intro w u y hu hy
    let F (v : V) := M v ^ (-(1 / 40 : ℝ)) * maxwellianDerivative directions v
    let A := bracket w ^ ℓ * M w ^ (-(1 / 20 : ℝ))
    have hA : 0 ≤ A := mul_nonneg (bracket_rpow_nonneg _ _)
      (Real.rpow_nonneg (stdMaxwellian_pos _).le _)
    let H (v : V) := A * F v
    have hHd : Differentiable ℝ H := hdiff.const_mul _
    have hH (z : V) (hz : z ∈ closedBall w 1) : ‖fderiv ℝ H z‖ ≤ B * C := by
      have hz' : ‖w - z‖ ≤ 1 := by
        simpa only [mem_closedBall, dist_eq_norm, norm_sub_rev z w] using hz
      have hd' := (hdiff z).hasFDerivAt.const_mul A
      rw [hd'.fderiv, norm_smul, Real.norm_of_nonneg hA]
      refine (mul_le_mul_of_nonneg_left (hBound z).2 hA).trans ?_
      rw [mul_left_comm A B]
      exact mul_le_mul_of_nonneg_left (hC' w z hz') hB
    have hu' : u ∈ closedBall w 1 := by simpa only [mem_closedBall, dist_eq_norm, norm_sub_rev u w]
    have hy' : y ∈ closedBall w 1 := by simpa only [mem_closedBall, dist_eq_norm, norm_sub_rev y w]
    have h := (convex_closedBall w 1).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hHd z) hH hu' hy'
    have he : H y - H u = bracket w ^ ℓ * (R w y - R w u) := by
      unfold H A R localBackgroundGaussian F
      ring
    rw [he, norm_mul, Real.norm_of_nonneg (bracket_rpow_nonneg _ _)] at h
    exact h

/-- The actual Maxwellian derivatives satisfy both local gain-factor bounds: with
`Δ = ⟨v'⟩^ℓ - ⟨v⟩^ℓ`, `|R Δ| ≤ D |v' - v|` and `|(R(v', v'_*) - R(v', v_*)) Δ| ≤ D |v' - v|²`. -/
theorem exists_localBackgroundGainBounds (directions : List V) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧
      HasLocalCommutatorGainBounds (localBackgroundGaussian (maxwellianDerivative directions)) ℓ D
        := by
  obtain ⟨B, hB, h₁, h₂⟩ := exists_localBackgroundGaussian_bounds directions ℓ
  exact exists_enorm_localCommutator_gain_factors_of_bounds ℓ hℓ _ hB h₁
    (fun w y u hy hu => h₂ w u y hu hy)

/-- The product of the three local Gaussian weights is absorbed by the
residual background, using energy conservation. -/
theorem localBackgroundGaussian_factorization (m : V → ℝ) (v u : V)
    (σ : sphere (0 : V) 1) :
    let w := postVel v u σ
    let y := postVelStar v u σ
    m y = M u ^ (1 / 40 : ℝ) * M v ^ (1 / 40 : ℝ) *
      M w ^ (1 / 40 : ℝ) * localBackgroundGaussian m w y := by
  intro w y
  have hbalance : M u ^ (1 / 40 : ℝ) * M v ^ (1 / 40 : ℝ) =
      M y ^ (1 / 40 : ℝ) * M w ^ (1 / 40 : ℝ) := by
    simpa only [mul_comm] using
      (stdMaxwellian_rpow_mul_post v u σ (norm_eq_of_mem_sphere σ) (1 / 40)).symm
  rw [hbalance]
  unfold localBackgroundGaussian
  calc
    _ = (M y ^ (1 / 40 : ℝ) * M y ^ (-(1 / 40 : ℝ))) *
        (M w ^ (1 / 40 : ℝ) * M w ^ (1 / 40 : ℝ) * M w ^ (-(1 / 20 : ℝ))) * m y := by
      simp only [← Real.rpow_add (stdMaxwellian_pos y), ← Real.rpow_add (stdMaxwellian_pos w)]
      norm_num
    _ = _ := by ring

end KineticTheory.Boltzmann.AMUXY.JFA

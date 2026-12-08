import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Coercivity.DifferentiatedParticleCoercivity
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.Sobolev
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Embeddings.Representative
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Weighted.DyadicProfile

/-! # Interpolation of the diagonal velocity error in (6.14)

This file proves the interpolation inequality (6.14) on p. 1004:
`‖W̃_l ∂_β h‖_{L²_{γ/2}} ≲ C_δ ‖W̃_l ∂_β h‖_{H^{-1}_{γ/2}} + δ ‖W̃_l ∂_β h‖_{H^s_{γ/2}}`
`≲ C_δ ∑_{|β'| = |β| - 1} ‖W̃_l ∂_{β'} h‖_{L²} + δ |||W̃_l ∂_β h|||`. It is used to absorb the
`L²_{γ/2}` loss of the coercivity estimate when `|β| ≥ 1`. The proof interpolates `L²` between
`H^{-1}` and `Hˢ` (Bessel potential spaces). The `H^{-1}` norm of a derivative is bounded by the
`L²` norm of the predecessor, and `Hˢ_{γ/2}` is bounded by the non-isotropic norm (Proposition 2.2).

## Main results

* `enorm_weightedLineDeriv_HnegOne_le`: `‖⟨v⟩^p ∂_e u‖_{H^{-1}} ≤ (2π + |p|) |e| ‖⟨v⟩^p u‖_{L²}`.
* `IsPowerLawNonCutoff.exists_weightedLineDeriv_interpolation`: (6.14) for one velocity derivative.

## Proof outline

For `F = ⟨v⟩^{p+γ/2} ∂_e u`, the Bessel interpolation inequality gives
`‖F‖²_{L²} ≤ R² ‖F‖²_{H^{-1}} + R^{-2s} ‖F‖²_{Hˢ}` for every `R > 0`. The weighted Sobolev bound
`‖⟨v⟩^{γ/2} G‖_{Hˢ} ≲ |||G|||` (Proposition 2.2) controls the second term by `|||⟨v⟩^p ∂_e u|||`.
`enorm_weightedLineDeriv_HnegOne_le` controls the first by `‖⟨v⟩^{p+γ/2} u‖`. Choosing
`R = (a/δ)^{1/(2s)}` makes the coefficient of the dissipation at most `δ`.

The `H^{-1}` bound writes `⟨v⟩^p ∂_e u = ∂_e(⟨v⟩^p u) - (∂_e ⟨v⟩^p) u`. The first term costs
`2π |e|` from `H⁰` to `H^{-1}`. The second is bounded in `L²` by `|p| |e| ‖⟨v⟩^p u‖`, since
`|∇⟨v⟩^p| ≤ |p| ⟨v⟩^p`.
-/

open Filter MeasureTheory PDEResLib
open scoped ENNReal LineDeriv SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "B" => fun t => BesselPotentialSpace V ℂ t 2
local notation "W" => weightedSchwartzCLM
local notation "U" => SchwartzMap.postcompCLM Complex.ofRealCLM
local notation "X" => fun t (u : S) => (BesselPotentialSpace.ofSchwartz (U u) : B t)

/-! ### The `H^{-1}` bound for a velocity derivative -/

/-- The `H⁰` Bessel norm of a Schwartz function is its `L²` norm. -/
private theorem AMUXY.JFA.enorm_Hzero (u : S) : ‖X 0 u‖ₑ = eLpNorm u 2 volume := by
  rw [BesselPotentialSpace.enorm_ofSchwartz_zero]
  apply eLpNorm_congr_norm_ae
  exact ae_of_all _ fun v => by simp [SchwartzMap.postcompCLM_apply]

/-- Product rule: `∂_e(⟨v⟩^p u) = ⟨v⟩^p ∂_e u + (∂_e ⟨v⟩^p) u`. -/
private theorem AMUXY.JFA.lineDeriv_weightedSchwartz (p : ℝ) (u : S) (e : V) (v : V) :
    (∂_{e} (W p u) : S) v = W p (∂_{e} u) v +
      fderiv ℝ (fun y : V => bracket y ^ p) v e * u v := by
  have hW : (W p u : V → ℝ) = (fun y : V => bracket y ^ p) * (u : V → ℝ) :=
    funext (weightedSchwartzCLM_apply p u)
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hW,
    fderiv_mul ((hasFDerivAt_bracket_rpow p v).differentiableAt)
      u.differentiable.differentiableAt,
    weightedSchwartzCLM_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

/-- The first velocity derivative of a weighted field in `H^{-1}` is controlled by the `L²` norm at
the predecessor weight: `‖⟨v⟩^p ∂_e u‖_{H^{-1}} ≤ (2π + |p|) |e| ‖⟨v⟩^p u‖_{L²}`. -/
theorem AMUXY.JFA.enorm_weightedLineDeriv_HnegOne_le (p : ℝ) (e : V) (u : S) :
    ‖X (-1) (W p (∂_{e} u))‖ₑ ≤ ENNReal.ofReal ((2 * Real.pi + |p|) * ‖e‖) *
      eLpNorm (W p u : V → ℝ) 2 volume := by
  let F := W p u
  let G := W p (∂_{e} u)
  let R : S := (∂_{e} F : S) - G
  have hR (v : V) : R v = fderiv ℝ (fun y : V => bracket y ^ p) v e * u v := by
    rw [sub_apply, lineDeriv_weightedSchwartz]
    exact add_sub_cancel_left _ _
  have hRnorm : eLpNorm R 2 volume ≤ ENNReal.ofReal (|p| * ‖e‖) * eLpNorm F 2 volume := by
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 2 F.continuous.aestronglyMeasurable
    refine ae_of_all _ fun v => ?_
    have hh : ‖fderiv ℝ (fun y : V => bracket y ^ p) v e‖ ≤ |p| * ‖e‖ * bracket v ^ p := by
      calc
        _ ≤ ‖fderiv ℝ (fun y : V => bracket y ^ p) v‖ * ‖e‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ ≤ (|p| * bracket v ^ (p - 1)) * ‖e‖ :=
          mul_le_mul_of_nonneg_right (norm_fderiv_bracketPower_le p v) (norm_nonneg _)
        _ ≤ _ := by
          rw [mul_right_comm]
          exact mul_le_mul_of_nonneg_left (bracket_rpow_mono (sub_le_self p zero_le_one))
            (mul_nonneg (abs_nonneg _) (norm_nonneg _))
    rw [hR, weightedSchwartzCLM_apply, enorm_mul, enorm_mul, ← ofReal_norm
      (fderiv ℝ (fun y : V => bracket y ^ p) v e), ← ofReal_norm (bracket v ^ p),
      Real.norm_of_nonneg (bracket_rpow_nonneg _ _)]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hh) le_rfl
  have hLine : X (0 - 1) (∂_{e} F) =
      BesselPotentialSpace.lineDerivCLM ℂ e (X 0 F) := by
    apply BesselPotentialSpace.toDistribution_injective
    rw [BesselPotentialSpace.toDistribution_ofSchwartz,
      BesselPotentialSpace.toDistribution_lineDerivCLM,
      BesselPotentialSpace.toDistribution_ofSchwartz,
      TemperedDistribution.lineDerivOp_toTemperedDistributionCLM_eq]
    congr 1
    ext v
    simp only [SchwartzMap.postcompCLM_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
    change Complex.ofRealCLM (fderiv ℝ (F : V → ℝ) v e) =
      fderiv ℝ ((Complex.ofRealCLM : ℝ → ℂ) ∘ (F : V → ℝ)) v e
    rw [(Complex.ofRealCLM.hasFDerivAt.comp v F.differentiable.differentiableAt.hasFDerivAt).fderiv]
    rfl
  have hD : ‖X (-1) (∂_{e} F)‖ₑ ≤
      ENNReal.ofReal (2 * Real.pi * ‖e‖) * eLpNorm F 2 volume := by
    have hL : ‖X (-1) (∂_{e} F)‖ₑ ≤
        ‖BesselPotentialSpace.lineDerivCLM ℂ e (X 0 F)‖ₑ :=
      BesselPotentialSpace.enorm_le_enorm_of_le (by norm_num) _ _
        (by rw [← hLine]; simp)
    refine hL.trans ?_
    rw [← enorm_Hzero F]
    have h := ENNReal.ofReal_le_ofReal (BesselPotentialSpace.norm_lineDerivCLM_le e (X 0 F))
    simpa only [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Real.pi * ‖e‖), ofReal_norm] using h
  have hIncl : BesselPotentialSpace.inclusion ℂ (by norm_num : (-1 : ℝ) ≤ 0) (X 0 R) = X (-1) R :=
    BesselPotentialSpace.inclusion_ofSchwartz _ _
  have hR' : ‖X (-1) R‖ₑ ≤ ENNReal.ofReal (|p| * ‖e‖) * eLpNorm F 2 volume := by
    rw [← hIncl]
    have hv := ENNReal.ofReal_le_ofReal
      (BesselPotentialSpace.norm_inclusion_apply_le (by norm_num : (-1 : ℝ) ≤ 0) (X 0 R))
    simp only [ofReal_norm] at hv
    exact hv.trans ((enorm_Hzero R).trans_le hRnorm)
  have hSub : X (-1) G = X (-1) (∂_{e} F) - X (-1) R := by
    apply BesselPotentialSpace.toDistribution_injective
    change BesselPotentialSpace.toDistributionₗ V ℂ (-1) 2 (X (-1) G) =
      BesselPotentialSpace.toDistributionₗ V ℂ (-1) 2 (X (-1) (∂_{e} F) - X (-1) R)
    rw [map_sub]
    change (X (-1) G).toDistribution =
      (X (-1) (∂_{e} F)).toDistribution - (X (-1) R).toDistribution
    simp only [BesselPotentialSpace.toDistribution_ofSchwartz, R, map_sub, sub_sub_cancel]
  rw [hSub]
  refine enorm_sub_le.trans ((add_le_add hD hR').trans_eq ?_)
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul]

/-! ### Interpolation (6.14) -/

/-- AMUXY JFA 2012, (6.14) (p. 1004). A small coefficient can be put on the full velocity
dissipation, while the other term contains one fewer derivative. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_weightedLineDeriv_interpolation
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (p : ℝ) (e : V)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : S,
      eLpNorm (W (p + γ / 2) (∂_{e} u) : V → ℝ) 2 volume ^ 2 ≤
        C * eLpNorm (W (p + γ / 2) u : V → ℝ) 2 volume ^ 2 +
          ENNReal.ofReal δ * nonIsotropicEnergy K (W p (∂_{e} u)) := by
  obtain ⟨b, hb, hlim⟩ := hK.grazing_asymptotic
  obtain ⟨A, hA, hSob⟩ := exists_weightedSobolev_add_velocityEnergy_le_nonIsotropicEnergy
    K hK.s_pos hK.s_lt_one hK.neg_three_lt_gamma hb hK.forward_supported
    hK.measurable_angular hK.angular_mass_finite hK.kinetic_power hlim
  let a := max 1 A.toReal
  have ha : 0 < a := zero_lt_one.trans_le (le_max_left _ _)
  let R := (a / δ) ^ (1 / (2 * s))
  have hR : 0 < R := Real.rpow_pos_of_pos (div_pos ha hδ) _
  have hr : R ^ (2 * s) = a / δ := by
    rw [← Real.rpow_mul (div_pos ha hδ).le,
      one_div_mul_cancel (by linarith [hK.s_pos]), Real.rpow_one]
  let c := ENNReal.ofReal ((2 * Real.pi + |p + γ / 2|) * ‖e‖)
  refine ⟨ENNReal.ofReal (R ^ (2 : ℕ)) * c ^ 2, by dsimp only [c]; finiteness, fun u => ?_⟩
  let F := W (p + γ / 2) (∂_{e} u)
  let G := W p (∂_{e} u)
  have hF : U F = SchwartzMap.smulLeftCLM ℂ (bracketWeight (γ / 2)) (U G) := by
    ext v
    rw [smulLeftCLM_bracketWeight_apply]
    simp only [F, G, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply,
      weightedSchwartzCLM_apply, Real.rpow_add (bracket_pos _), Complex.ofReal_mul,
        Complex.real_smul]
    ring
  have hHG : ‖X s F‖ₑ ^ 2 ≤ A * nonIsotropicEnergy K G := by
    have h := (show ‖(WeightedBesselPotentialSpace.ofSchwartz (U G) :
      WeightedBesselPotentialSpace V ℂ s (γ / 2) 2)‖ₑ ^ 2 ≤ _ from le_self_add).trans (hSob G)
    simpa only [WeightedBesselPotentialSpace.enorm_def,
      WeightedBesselPotentialSpace.toBessel_ofSchwartz,
      ← hF] using h
  have hδA : ENNReal.ofReal ((R ^ (2 * s))⁻¹) * A ≤ ENNReal.ofReal δ := by
    rw [hr, ← ENNReal.ofReal_toReal hA, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [inv_div]
    calc δ / a * A.toReal ≤ δ / a * a :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
      _ = δ := div_mul_cancel₀ _ ha.ne'
  have h := BesselPotentialSpace.norm_inclusion_sq_le_interp (F := ℂ)
    (show (-1 : ℝ) ≤ 0 by norm_num) hK.s_pos.le hR (X s F)
  have hh := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ofReal_norm, ofReal_norm,
    BesselPotentialSpace.inclusion_ofSchwartz, BesselPotentialSpace.inclusion_ofSchwartz,
    enorm_Hzero F] at hh
  refine hh.trans (add_le_add ?_ ?_)
  · have hl := enorm_weightedLineDeriv_HnegOne_le (p + γ / 2) e u
    change ENNReal.ofReal (R ^ (2 * (0 - -1 : ℝ))) * ‖X (-1) F‖ₑ ^ 2 ≤ _
    norm_num
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul' le_rfl (pow_le_pow_left' hl 2)
  · simpa only [sub_zero, ← mul_assoc] using
      (mul_le_mul' (le_refl (ENNReal.ofReal ((R ^ (2 * s))⁻¹))) hHG).trans
        (by rw [← mul_assoc]; exact mul_le_mul' hδA le_rfl)

end KineticTheory.Boltzmann

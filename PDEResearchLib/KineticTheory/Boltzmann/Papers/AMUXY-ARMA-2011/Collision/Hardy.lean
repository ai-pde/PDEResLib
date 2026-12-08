import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.GaussianLocalization.LocalHardy
import PDEResearchLib.Toolkit.MeasureTheory.Integrals.MinkowskiIntegralInequality
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Calculus.ChangeOfVariables.Linear
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # The Hardy estimate for the background in (2.12) -/

open Filter MeasureTheory Metric PDEResLib Set Topology
open scoped ENNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.ARMA

local notation "V" => Vel 3

private theorem enorm_le_ray_integral (f : 𝓢(V, ℝ)) (u x : V) (hx : x ≠ u) :
    ‖f x‖ₑ ≤ ‖x - u‖ₑ * ∫⁻ t in Ioi (1 : ℝ), ‖fderiv ℝ f (u + t • (x - u))‖ₑ := by
  let v := x - u
  have hv : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  let y (t : ℝ) := u + t • v
  let g (t : ℝ) := f (y t)
  let D (t : ℝ) := fderiv ℝ f (y t) v
  have hD (t : ℝ) : HasDerivAt g (D t) t := by
    have h := ((hasDerivAt_id t).smul_const v).const_add u
    exact (f.differentiable (y t)).hasFDerivAt.comp_hasDerivAt t (by simpa [y] using h)
  have hNorm : Tendsto (fun t : ℝ => ‖y t‖) atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro r
    filter_upwards [eventually_ge_atTop (0 : ℝ), eventually_ge_atTop ((r + ‖u‖) / ‖v‖)]
      with t ht htr
    have htr' := (div_le_iff₀ hv).1 htr
    have h := norm_sub_le (y t) u
    rw [show y t - u = t • v by simp [y, add_comm u], norm_smul, Real.norm_of_nonneg ht] at h
    linarith
  have hy : Tendsto y atTop (cocompact V) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_norm_atTop_iff_cobounded.1 hNorm
  have hg : Tendsto g atTop (𝓝 0) := f.tendsto_cocompact.comp hy
  have hlim : Tendsto (fun t => ‖g t - f x‖ₑ) atTop (𝓝 ‖f x‖ₑ) := by
    simpa only [zero_sub, enorm_neg] using (hg.sub_const (f x)).enorm
  apply le_of_tendsto hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have hDc : Continuous D := (f.smooth 1).continuous_fderiv one_ne_zero |>.comp
    (by dsimp [y]; fun_prop) |>.clm_apply continuous_const
  have he : g 1 = f x := by simp [g, y, v, add_sub_cancel]
  rw [← he, ← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun b _ => hD b)
    (hDc.intervalIntegrable 1 t), intervalIntegral.integral_of_le ht]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  let G (s : ℝ) := ‖fderiv ℝ f (y s)‖ₑ
  have hG : Measurable G := (((f.smooth 1).continuous_fderiv one_ne_zero).comp
    (show Continuous y by dsimp [y]; fun_prop)).measurable.enorm
  refine (lintegral_mono' (Measure.restrict_mono (Ioc_subset_Ioi_self : Ioc 1 t ⊆ _) le_rfl)
    (g := fun s => ‖x - u‖ₑ * G s) (fun s => ?_)).trans_eq (lintegral_const_mul _ hG)
  change ‖D s‖ₑ ≤ ‖x - u‖ₑ * ‖fderiv ℝ f (y s)‖ₑ
  rw [← ofReal_norm, ← ofReal_norm (fderiv ℝ f (y s)), ← ofReal_norm (x - u),
    ← ENNReal.ofReal_mul (norm_nonneg _), mul_comm]
  exact ENNReal.ofReal_le_ofReal ((fderiv ℝ f (y s)).le_opNorm v)

private theorem exists_lintegral_relative_rpow_schwartz_le_gradient {σ : ℝ}
    (hσ₃ : σ < 3 / 2) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (f : 𝓢(V, ℝ)) (u : V),
      (∫⁻ x, ‖x - u‖ₑ ^ (-(2 * σ)) * ‖f x‖ₑ ^ (2 : ℕ)) ≤
        C * ∫⁻ x, ‖x - u‖ₑ ^ (-(2 * (σ - 1))) * ‖fderiv ℝ f x‖ₑ ^ (2 : ℕ) := by
  let C := ENNReal.ofReal (1 / (3 / 2 - σ))
  refine ⟨C ^ 2, by dsimp [C]; finiteness, fun f u => ?_⟩
  let D (x : V) := ‖fderiv ℝ f x‖ₑ
  let H (x : V) := ‖x - u‖ₑ ^ (1 - σ)
  let F (p : V × ℝ) := H p.1 * D (u + p.2 • (p.1 - u))
  let R := ∫⁻ x, (H x * D x) ^ (2 : ℝ)
  have hD : Measurable D := (f.smooth 1).continuous_fderiv one_ne_zero |>.measurable.enorm
  have hH : Measurable H := by unfold H; fun_prop
  have hF : Measurable F := (hH.comp measurable_fst).mul (hD.comp (by fun_prop))
  have hpt : ∀ᵐ x : V, ‖x - u‖ₑ ^ (-(2 * σ)) * ‖f x‖ₑ ^ (2 : ℕ) ≤
      (∫⁻ t in Ioi (1 : ℝ), F (x, t)) ^ (2 : ℝ) := by
    filter_upwards [Measure.ae_ne volume u] with x hx
    have hr : ‖x - u‖ₑ ≠ 0 := enorm_ne_zero.mpr (sub_ne_zero.mpr hx)
    change _ ≤ (∫⁻ t in Ioi (1 : ℝ), H x * D (u + t • (x - u))) ^ (2 : ℝ)
    rw [lintegral_const_mul _ (f := fun t : ℝ => D (u + t • (x - u))) (hD.comp (by fun_prop))]
    have h := mul_le_mul_right (enorm_le_ray_integral f u x hx) (‖x - u‖ₑ ^ (-σ))
    have he : ‖x - u‖ₑ ^ (-σ) * ‖x - u‖ₑ = H x := by
      dsimp only [H]
      rw [show 1 - σ = -σ + 1 by ring, ENNReal.rpow_add (-σ) 1 hr (by finiteness),
        ENNReal.rpow_one]
    rw [← mul_assoc, he] at h
    have h2 := ENNReal.rpow_le_rpow h (by norm_num : 0 ≤ (2 : ℝ))
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (2 : ℝ)),
      ← ENNReal.rpow_mul, show -σ * 2 = -(2 * σ) by ring, ENNReal.rpow_ofNat] at h2
    exact h2
  have hM := Library.MinkowskiIntegral.lintegral_rpow_lintegral_le
    (μ := (volume : Measure V)) (ν := volume.restrict (Ioi (1 : ℝ))) hF (by norm_num : (1 : ℝ) ≤ 2)
  have hs (t : ℝ) (ht : t ∈ Ioi (1 : ℝ)) :
      (∫⁻ x, F (x, t) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
        ENNReal.ofReal (t ^ (σ - 5 / 2)) * R ^ (1 / 2 : ℝ) := by
    have ht₀ : 0 < t := zero_lt_one.trans ht
    have htn : ENNReal.ofReal t ≠ 0 := (ENNReal.ofReal_pos.mpr ht₀).ne'
    have hstep (x : V) : F (x, t) =
        (ENNReal.ofReal t ^ (σ - 1)) * (H (u + t • (x - u)) * D (u + t • (x - u))) := by
      have he : u + t • (x - u) - u = t • (x - u) := by abel
      dsimp only [F, H]
      rw [he, enorm_smul, Real.enorm_eq_ofReal ht₀.le, ENNReal.mul_rpow_of_ne_top
        ENNReal.ofReal_ne_top enorm_ne_top]
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.rpow_add (σ - 1) (1 - σ) htn
        ENNReal.ofReal_ne_top, show σ - 1 + (1 - σ) = 0 by ring, ENNReal.rpow_zero, one_mul]
    have hpow (x : V) : F (x, t) ^ (2 : ℝ) =
        ENNReal.ofReal t ^ ((σ - 1) * 2) *
          (H (u + t • (x - u)) * D (u + t • (x - u))) ^ (2 : ℝ) := by
      rw [hstep, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
    simp_rw [hpow]
    rw [lintegral_const_mul _ (f := fun x =>
      (H (u + t • (x - u)) * D (u + t • (x - u))) ^ (2 : ℝ))
      (((hH.mul hD).pow_const _).comp (by fun_prop)),
      lintegral_comp_homothety (μ := volume) u ht₀.ne' (fun x => (H x * D x) ^ (2 : ℝ))]
    change (_ * (ENNReal.ofReal |t ^ Module.finrank ℝ V|⁻¹ * R)) ^ (1 / 2 : ℝ) = _
    rw [show Module.finrank ℝ V = 3 by simp [finrank_euclideanSpace],
      abs_of_pos (pow_pos ht₀ 3), ← Real.rpow_natCast, ← Real.rpow_neg ht₀.le,
      ENNReal.ofReal_rpow_of_pos ht₀, ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg ht₀.le _), ← Real.rpow_add ht₀,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos ht₀ _), ← Real.rpow_mul ht₀.le]
    congr 3
    push_cast
    ring
  have hscalar : (∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (t ^ (σ - 5 / 2))) = C := by
    have hi := integrableOn_Ioi_rpow_of_lt (a := σ - 5 / 2) (by linarith) zero_lt_one
    rw [← ofReal_integral_eq_lintegral_ofReal hi ((ae_restrict_mem measurableSet_Ioi).mono
      fun t ht => Real.rpow_nonneg (zero_lt_one.trans ht).le _),
      integral_Ioi_rpow_of_lt (by linarith : σ - 5 / 2 < -1) zero_lt_one]
    congr 1
    rw [Real.one_rpow]
    calc
      -1 / (σ - 5 / 2 + 1) = -1 / (-(3 / 2 - σ)) := by
        congr 1
        ring
      _ = 1 / (3 / 2 - σ) := neg_div_neg_eq _ _
  have hbound := (ENNReal.rpow_le_rpow (lintegral_mono_ae hpt) (by norm_num : 0 ≤ (1 / 2 : ℝ)))
    |>.trans hM
  rw [setLIntegral_congr_fun measurableSet_Ioi hs, lintegral_mul_const _ (by fun_prop),
    hscalar] at hbound
  have h := pow_le_pow_left' hbound 2
  rw [← ENNReal.rpow_ofNat, ← ENNReal.rpow_ofNat, ENNReal.mul_rpow_of_nonneg _ _
    (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
    ENNReal.rpow_one, ENNReal.rpow_one, ENNReal.rpow_ofNat] at h
  refine h.trans_eq ?_
  congr 1
  unfold R H D
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.rpow_mul, show (1 - σ) * 2 = -(2 * (σ - 1)) by ring, ENNReal.rpow_ofNat]

/-- The centered Hardy inequality used in the final branch of Lemma 2.11, for the full range
of orders (0 < σ < 3/2). Above order one a radial integral reduces it to the Hardy estimate
for the gradient. -/
theorem exists_lintegral_relative_rpow_schwartz_le_bessel {σ : ℝ}
    (hσ : 0 < σ) (hσ₃ : σ < 3 / 2) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (f : 𝓢(V, ℝ)) (u : V),
      (∫⁻ x, ‖x - u‖ₑ ^ (-(2 * σ)) * ‖f x‖ₑ ^ (2 : ℕ)) ≤ C *
        ‖(BesselPotentialSpace.ofSchwartz (f.postcompCLM Complex.ofRealCLM) :
          BesselPotentialSpace V ℂ σ 2)‖ₑ ^ 2 := by
  rcases lt_or_ge σ 1 with h | h
  · exact JFA.exists_lintegral_relative_rpow_schwartz_le_bessel hσ h (by linarith)
  obtain ⟨A, hA, ha⟩ := exists_lintegral_relative_rpow_schwartz_le_gradient hσ₃
  obtain ⟨B, hB, hb⟩ := JFA.exists_lintegral_relative_rpow_fderiv_le_bessel
    (σ := σ - 1) (by linarith) (by linarith)
  refine ⟨A * B, by finiteness, fun f u => (ha f u).trans ?_⟩
  have he : σ - 1 + 1 = σ := sub_add_cancel _ _
  exact (mul_le_mul_right (he ▸ hb f u) A).trans_eq (by rw [mul_assoc])

end KineticTheory.Boltzmann.AMUXY.ARMA

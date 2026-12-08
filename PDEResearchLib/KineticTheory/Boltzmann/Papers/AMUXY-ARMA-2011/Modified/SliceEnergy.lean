import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Modified.Comparison
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.FormApproximation

/-! # Gaussian-background dissipation on the measurable velocity form domain -/

open Filter MeasureTheory Metric PDEResLib Set
open scoped ENNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.ARMA

open NonCutoff

local notation "V" => Vel 3
local notation "Z" => (V × V) × sphere (0 : V) 1
local notation "S" => 𝓢(V, ℝ)

private theorem collisionDifferenceEnergyWith_background_le_liminf
    (K : CollisionKernel 3) {a h f : V → ℝ} {F : ℕ → V → ℝ}
    (ha : Measurable a) (hh : Measurable h) (hF : ∀ n, Measurable (F n))
    (hf : ∀ᵐ v ∂(volume : Measure V), Tendsto (fun n => F n v) atTop (𝓝 (f v))) :
    collisionDifferenceEnergyWith K (fun v => a v * |f v|) h ≤
      liminf (fun n => collisionDifferenceEnergyWith K (fun v => a v * |F n v|) h) atTop := by
  unfold collisionDifferenceEnergyWith
  have hm (n : ℕ) : Measurable fun z : Z => ENNReal.ofReal (a z.1.2 * |F n z.1.2| *
      (h (postVel z.1.1 z.1.2 z.2) - h z.1.1) ^ 2) := by fun_prop
  refine le_trans ?_ (lintegral_liminf_le hm)
  apply lintegral_mono_ae
  filter_upwards [JFA.ae_velocity_collision_evaluations K hf] with z hz
  have h := (hz.2.1.abs.const_mul (a z.1.2)).mul_const
    ((h (postVel z.1.1 z.1.2 z.2) - h z.1.1) ^ 2)
  exact (ENNReal.tendsto_ofReal h).liminf_eq.symm.le

/-- The Gaussian-background difference estimate of Lemma 4.5 holds for
measurable L² backgrounds and tests in the non-isotropic form domain. -/
theorem exists_modified_background_differenceEnergy_le_of_memLp
    {K : CollisionKernel 3} {s γ ρ κ T : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hβ : -(3 / 2 : ℝ) < γ + 2 * s) (hκ : 0 ≤ κ) (hT : 0 < ρ - κ * T) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ t ≤ T, ∀ {f h : V → ℝ},
      MemLp f 2 (volume : Measure V) → Measurable h → nonIsotropicEnergy K h ≠ ⊤ →
      collisionDifferenceEnergyWith K (fun v => muKappa ρ κ t v * |f v|) h ≤
        C * eLpNorm f 2 volume * nonIsotropicEnergy K h := by
  obtain ⟨C, hC, hb⟩ := exists_modified_background_differenceEnergy_le hK hβ hκ hT
  refine ⟨C, hC, ?_⟩
  intro t ht f h hf hh hE
  let m := muKappa ρ κ t
  have hm : Measurable m := by unfold m muKappa; fun_prop
  let u := hf.toLp f
  let i := SchwartzMap.toLpCLM ℝ ℝ 2 (volume : Measure V)
  have hi : DenseRange i := SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  obtain ⟨x, hx, hxlim⟩ := mem_closure_iff_seq_limit.mp (hi u)
  choose F hF using hx
  have hlim : Tendsto (fun n => i (F n)) atTop (𝓝 u) :=
    hxlim.congr (fun n => (hF n).symm)
  obtain ⟨j, hj, hj'⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have hpoint : ∀ᵐ v ∂(volume : Measure V),
      Tendsto (fun n => F (j n) v) atTop (𝓝 (f v)) := by
    filter_upwards [hj', hf.coeFn_toLp, ae_all_iff.mpr
      (fun n => (F (j n)).coeFn_toLp 2 volume)] with v hv hu' hF'
    exact (hv.congr hF').congr' (Eventually.of_forall fun _ => rfl) |>.trans_eq (by rw [hu'])
  have hnorm (n : ℕ) : ‖i (F (j n))‖ₑ = eLpNorm (F (j n)) 2 (volume : Measure V) := by
    rw [Lp.enorm_def]
    exact eLpNorm_congr_ae ((F (j n)).coeFn_toLp 2 volume)
  have hN : Tendsto (fun n => eLpNorm (F (j n)) 2 (volume : Measure V))
      atTop (𝓝 (eLpNorm f 2 volume)) := by
    have h := (hlim.comp hj.tendsto_atTop).enorm
    rw [Lp.enorm_def, eLpNorm_congr_ae hf.coeFn_toLp] at h
    exact h.congr hnorm
  have hbound (H : S) : collisionDifferenceEnergyWith K (fun v => m v * |f v|) H ≤
      C * eLpNorm f 2 volume * nonIsotropicEnergy K H := by
    obtain ⟨A, hA, he⟩ := hK.exists_schwartz_energy_le_weightedSobolev
    have hE' : nonIsotropicEnergy K H ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) (he H)
    refine (collisionDifferenceEnergyWith_background_le_liminf K hm H.continuous.measurable
      (fun n => (F (j n)).continuous.measurable) hpoint).trans ?_
    refine (Filter.liminf_le_liminf (Eventually.of_forall fun n => hb t ht (F (j n)) H)).trans_eq ?_
    exact (ENNReal.Tendsto.mul_const
      (ENNReal.Tendsto.const_mul hN (Or.inr hC)) (Or.inr hE')).liminf_eq
  obtain ⟨H, hH, hlimH, hpointH⟩ := hK.exists_velocityFormCore hh hE
  have hlimE : Tendsto (fun n => nonIsotropicEnergy K (H n)) atTop
      (𝓝 (nonIsotropicEnergy K h)) := by
    have hroot := tendsto_nonIsotropicEnergy_rpow_half_of_tendsto_sub K
      (fun n => (H n).continuous.measurable) hh hH hE hlimH
    have hk : Tendsto (fun n => (nonIsotropicEnergy K (H n) ^ (1 / 2 : ℝ)) ^ (2 : ℝ))
        atTop (𝓝 ((nonIsotropicEnergy K h ^ (1 / 2 : ℝ)) ^ (2 : ℝ))) :=
      (ENNReal.continuous_rpow_const (y := (2 : ℝ))).continuousAt.tendsto.comp hroot
    simpa only [Function.comp_apply, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
      ENNReal.rpow_one] using hk
  have hf' := hf.aestronglyMeasurable.aemeasurable
  let F₀ := hf'.mk f
  have hF₀ : Measurable F₀ := hf'.measurable_mk
  have hEq (g : V → ℝ) : collisionDifferenceEnergyWith K (fun v => m v * |f v|) g =
      collisionDifferenceEnergyWith K (fun v => m v * |F₀ v|) g := by
    unfold collisionDifferenceEnergyWith
    apply lintegral_congr_ae
    filter_upwards [JFA.ae_velocity_collision_evaluations K hf'.ae_eq_mk] with z hz
    rw [hz.2.1]
  have hfL := JFA.collisionDifferenceEnergyWith_le_liminf K
    (hm.mul (continuous_abs.measurable.comp hF₀)) (fun n => (H n).continuous.measurable) hpointH
  change collisionDifferenceEnergyWith K (fun v => m v * |F₀ v|) h ≤ _ at hfL
  rw [← hEq h] at hfL
  have hfL' : collisionDifferenceEnergyWith K (fun v => m v * |f v|) h ≤
      liminf (fun n => collisionDifferenceEnergyWith K (fun v => m v * |f v|) (H n)) atTop := by
    exact hfL.trans_eq (congrArg (fun a : ℕ → ℝ≥0∞ => liminf a atTop)
      (funext fun n => (hEq (H n)).symm))
  refine hfL'.trans ((Filter.liminf_le_liminf (Eventually.of_forall fun n => hbound (H
    n))).trans_eq ?_)
  exact (ENNReal.Tendsto.const_mul hlimE
    (Or.inr (ENNReal.mul_ne_top hC hf.eLpNorm_ne_top))).liminf_eq

private theorem sq_sqrt_sub_sqrt_le_abs_sub {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (Real.sqrt x - Real.sqrt y) ^ 2 ≤ |x - y| := by
  wlog hxy : y ≤ x generalizing x y
  · rw [abs_sub_comm, show (Real.sqrt x - Real.sqrt y) ^ 2 =
      (Real.sqrt y - Real.sqrt x) ^ 2 by ring]
    exact this hy hx (le_of_not_ge hxy)
  rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
  have h := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hxy) (Real.sqrt_nonneg y)
  nlinarith only [h, Real.sq_sqrt hx, Real.sq_sqrt hy]

/-- The collision difference square root is continuous with respect to
L² convergence of the background and form-norm convergence of the test. -/
theorem tendsto_modified_differenceEnergy_root
    {K : CollisionKernel 3} {s γ ρ κ T : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hβ : -(3 / 2 : ℝ) < γ + 2 * s) (hκ : 0 ≤ κ) (hT : 0 < ρ - κ * T)
    {t : ℝ} (ht : t ≤ T) {f h : V → ℝ} {F H : ℕ → V → ℝ}
    (hf : Measurable f) (hh : Measurable h) (hF : ∀ n, Measurable (F n))
    (hH : ∀ n, Measurable (H n)) (hf₂ : MemLp f 2 volume) (hF₂ : ∀ n, MemLp (F n) 2 volume)
    (hE : nonIsotropicEnergy K h ≠ ⊤)
    (hFlim : Tendsto (fun n => eLpNorm (F n - f) 2 (volume : Measure V)) atTop (𝓝 0))
    (hHlim : Tendsto (fun n => nonIsotropicEnergy K (H n - h)) atTop (𝓝 0)) :
    Tendsto (fun n => collisionDifferenceEnergyWith K
      (fun v => muKappa ρ κ t v * |F n v|) (H n) ^ (1 / 2 : ℝ)) atTop
      (𝓝 (collisionDifferenceEnergyWith K (fun v => muKappa ρ κ t v * |f v|) h ^ (1 / 2 :
        ℝ))) := by
  obtain ⟨C, hC, hbound⟩ := exists_modified_background_differenceEnergy_le_of_memLp hK hβ
    hκ hT
  let μ := K.collisionMeasure
  let m := muKappa ρ κ t
  let X (f h : V → ℝ) (z : Z) := Real.sqrt (m z.1.2) * Real.sqrt |f z.1.2| *
    (h (postVel z.1.1 z.1.2 z.2) - h z.1.1)
  have hXm {f h : V → ℝ} (hf : Measurable f) (hh : Measurable h) :
      Measurable (X f h) := by unfold X m muKappa; fun_prop
  have hXsq (f h : V → ℝ) :
      eLpNorm (X f h) 2 μ ^ 2 = collisionDifferenceEnergyWith K (fun v => m v * |f v|) h := by
    rw [eLpNorm_two_sq, collisionDifferenceEnergyWith]
    apply lintegral_congr
    intro z
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
    have hm₀ : 0 ≤ m z.1.2 := (muKappa_pos _ _ _ _).le
    simp only [X, mul_pow, Real.sq_sqrt hm₀, Real.sq_sqrt (abs_nonneg _)]
  have hXeq (f h : V → ℝ) :
      eLpNorm (X f h) 2 μ =
        collisionDifferenceEnergyWith K (fun v => m v * |f v|) h ^ (1 / 2 : ℝ) := by
    rw [← hXsq, ← ENNReal.rpow_two, ← ENNReal.rpow_mul,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one]
  have hXmBound (n : ℕ) : eLpNorm (X (F n) h - X f h) 2 μ ≤
      (C * eLpNorm (F n - f) 2 volume * nonIsotropicEnergy K h) ^ (1 / 2 : ℝ) := by
    have he (z : Z) : ‖(X (F n) h - X f h) z‖ₑ ≤ ‖X (F n - f) h z‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs, Real.norm_eq_abs]
      apply ENNReal.ofReal_le_ofReal
      have hsq := sq_sqrt_sub_sqrt_le_abs_sub (abs_nonneg (F n z.1.2)) (abs_nonneg (f z.1.2))
      have hle : |Real.sqrt (|F n z.1.2|) - Real.sqrt (|f z.1.2|)| ≤
          Real.sqrt |(F n - f) z.1.2| := by
        apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
        rw [sq_abs, Real.sq_sqrt (abs_nonneg _)]
        exact hsq.trans (abs_abs_sub_abs_le_abs_sub _ _)
      rw [Pi.sub_apply]
      dsimp only [X]
      rw [show ∀ a b c d : ℝ, a * b * d - a * c * d = a * (b - c) * d by
        intros; ring]
      simp only [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle
        (Real.sqrt_nonneg _)) (abs_nonneg _)
    refine (eLpNorm_mono_enorm he).trans ?_
    rw [hXeq]
    exact ENNReal.rpow_le_rpow (hbound t ht ((hF₂ n).sub hf₂) hh hE) (by norm_num)
  have hN : Tendsto (fun n => eLpNorm (F n) 2 (volume : Measure V)) atTop
      (𝓝 (eLpNorm f 2 volume)) :=
    tendsto_eLpNorm_of_tendsto_eLpNorm_sub (fun n => (hF n).aestronglyMeasurable) hf₂ hFlim
  have h₁ : Tendsto (fun n => eLpNorm (X (F n) h - X f h) 2 μ) atTop (𝓝 0) := by
    have he := ENNReal.Tendsto.mul_const
      (ENNReal.Tendsto.const_mul hFlim (Or.inr hC)) (Or.inr hE)
    have hr : Tendsto (fun n => (C * eLpNorm (F n - f) 2 volume * nonIsotropicEnergy K h) ^
        (1 / 2 : ℝ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero, zero_mul, ENNReal.zero_rpow_of_pos
        (by norm_num : 0 < (1 / 2 : ℝ))]
        using (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).continuousAt.tendsto.comp he
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr (fun _ => bot_le) hXmBound
  have h₂ : Tendsto (fun n => eLpNorm (X (F n) (H n - h)) 2 μ) atTop (𝓝 0) := by
    have he := ENNReal.Tendsto.mul
      (ENNReal.Tendsto.const_mul hN (Or.inr hC)) (Or.inr ENNReal.zero_ne_top)
      hHlim (Or.inr (ENNReal.mul_ne_top hC hf₂.eLpNorm_ne_top))
    have hr : Tendsto (fun n => (C * eLpNorm (F n) 2 volume *
        nonIsotropicEnergy K (H n - h)) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero, ENNReal.zero_rpow_of_pos
        (by norm_num : 0 < (1 / 2 : ℝ))]
        using (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).continuousAt.tendsto.comp he
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [(tendsto_order.mp hHlim).2 ⊤ ENNReal.zero_lt_top] with n hn
    rw [hXeq]
    exact ENNReal.rpow_le_rpow (hbound t ht (hF₂ n) ((hH n).sub hh) hn.ne) (by norm_num)
  have hlim : Tendsto (fun n => eLpNorm (X (F n) (H n) - X f h) 2 μ) atTop (𝓝 0) := by
    have he (n : ℕ) : X (F n) (H n) - X f h =
        X (F n) (H n - h) + (X (F n) h - X f h) := by
      funext z
      dsimp only [Pi.add_apply, Pi.sub_apply, X]
      ring
    have hsum := h₂.add h₁
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => bot_le) fun n => ?_
    rw [he n]
    exact eLpNorm_add_le (hXm (hF n) ((hH n).sub hh)).aestronglyMeasurable
      ((hXm (hF n) hh).sub (hXm hf hh)).aestronglyMeasurable (by norm_num)
  have hfin : MemLp (X f h) 2 μ := by
    refine ⟨(hXm hf hh).aestronglyMeasurable, ?_⟩
    rw [hXeq]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      (ne_top_of_le_ne_top (by finiteness) (hbound t ht hf₂ hh hE))
  simpa only [hXeq] using tendsto_eLpNorm_of_tendsto_eLpNorm_sub
    (fun n => (hXm (hF n) (hH n)).aestronglyMeasurable) hfin hlim

end KineticTheory.Boltzmann.AMUXY.ARMA

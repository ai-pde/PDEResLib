import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.TestDiagonal

/-!
# Absolute backgrounds in the test-increment estimate

A smooth nonnegative square divided by a regularized absolute value
approximates the absolute background in AMUXY ARMA 2011, Lemma 2.7.
-/

open Filter Function MeasureTheory Metric PDEResLib Set
open scoped ENNReal NNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "Z" => (V × V) × sphere (0 : V) 1

/-- The regularized modulus `f² / √(f² + ε²)` of a Schwartz function is a Schwartz function. -/
private theorem exists_schwartz_regularized_abs (f : S) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : S, ∀ v, g v = f v ^ 2 / Real.sqrt (f v ^ 2 + ε ^ 2) := by
  let q (v : V) := ε⁻¹ * f v
  have hq : q.HasTemperateGrowth := (HasTemperateGrowth.const ε⁻¹).mul f.hasTemperateGrowth
  let w (t : ℝ) := (1 + ‖t‖ ^ 2) ^ (-(1 / 2 : ℝ))
  have hw : w.HasTemperateGrowth := hasTemperateGrowth_one_add_norm_sq_rpow ℝ _
  let g := SchwartzMap.smulLeftCLM ℝ (fun v ↦ q v * w (q v)) f
  have hg : (fun v ↦ q v * w (q v)).HasTemperateGrowth := hq.mul (hw.comp hq)
  refine ⟨g, fun v ↦ ?_⟩
  have he : f v ^ 2 + ε ^ 2 = ε ^ 2 * (1 + ‖q v‖ ^ 2) := by
    simp only [q, Real.norm_eq_abs, sq_abs]
    field_simp
    ring
  rw [he, Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε.le]
  simp only [g, SchwartzMap.smulLeftCLM_apply hg, smul_eq_mul, q, w]
  rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
  generalize Real.sqrt (1 + ‖ε⁻¹ * f v‖ ^ 2) = b
  ring

/-- The modulus of a Schwartz function is the pointwise limit of nonnegative Schwartz functions
below it. -/
private theorem exists_schwartz_tendsto_abs (f : S) :
    ∃ g : ℕ → S, (∀ n v, 0 ≤ g n v ∧ g n v ≤ |f v|) ∧
      ∀ v, Tendsto (fun n ↦ g n v) atTop (𝓝 |f v|) := by
  let ε (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  have hε (n : ℕ) : 0 < ε n := by unfold ε; positivity
  choose g hg using fun n ↦ exists_schwartz_regularized_abs f (hε n)
  refine ⟨g, ?_, fun v ↦ ?_⟩
  · intro n v
    rw [hg]
    have hd : 0 < Real.sqrt (f v ^ 2 + (ε n) ^ 2) := Real.sqrt_pos.2 (by positivity)
    refine ⟨div_nonneg (sq_nonneg _) hd.le, (div_le_iff₀ hd).2 ?_⟩
    have hs : |f v| ≤ Real.sqrt (f v ^ 2 + (ε n) ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs (f v)]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    exact (mul_le_mul_of_nonneg_left hs (abs_nonneg _)).trans_eq' (by rw [← pow_two, sq_abs])
  · by_cases hv : f v = 0
    · simp [hg, hv]
    have he : Tendsto ε atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have hpow : Tendsto (fun n ↦ f v ^ 2 + (ε n) ^ 2) atTop
        (𝓝 (f v ^ 2 + (0 : ℝ) ^ 2)) := tendsto_const_nhds.add (he.pow 2)
    have hs := hpow.sqrt
    have hl : Tendsto (fun n ↦ f v ^ 2 / Real.sqrt (f v ^ 2 + (ε n) ^ 2)) atTop
        (𝓝 (f v ^ 2 / Real.sqrt (f v ^ 2 + (0 : ℝ) ^ 2))) := tendsto_const_nhds.div hs
      (show Real.sqrt (f v ^ 2 + (0 : ℝ) ^ 2) ≠ 0 by positivity)
    have hlim : (f v) ^ 2 / Real.sqrt (f v ^ 2 + (0 : ℝ) ^ 2) = |f v| := by
      rw [zero_pow (by decide : 2 ≠ 0), add_zero, Real.sqrt_sq_eq_abs]
      exact (div_eq_iff (abs_ne_zero.mpr hv)).2 (by rw [← pow_two, sq_abs])
    simp_rw [hg]
    exact hlim ▸ hl

/-- AMUXY ARMA 2011, Lemma 2.7, diagonal bound for the pure comparison
kernel with an absolute Schwartz background. -/
theorem exists_collisionDifferenceEnergyWith_abs_le_sobolev
    {J : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0} (ht : HasAngularTailBound J s C)
    (hfwd : IsForwardSupported J) (hs₀ : 0 < s) (hs : s < 1) (hγ : -3 < γ)
    (hγ' : γ < -(3 / 2 : ℝ)) (hβ₀ : -(3 / 2 : ℝ) < γ + 2 * s) (hβ : γ + 2 * s < 0)
    (hkin : ∀ r ≥ 0, J.kin r = r ^ γ) (hk : Measurable J.kin) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ f h : S,
      collisionDifferenceEnergyWith J (fun v ↦ |f v|) h ≤
        M * (eLpNorm f 1 volume + eLpNorm f 2 volume) *
          ‖(BesselPotentialSpace.ofSchwartz (h.postcompCLM Complex.ofRealCLM) :
            PDEResLib.BesselPotentialSpace V ℂ s 2)‖ₑ ^ 2 := by
  obtain ⟨M, hM, hbound⟩ := exists_collisionDifferenceEnergyWith_le_sobolev_of_nonneg
    ht hfwd hs₀ hs hγ hγ' hβ₀ hβ hkin hk
  refine ⟨M, hM, fun f h ↦ ?_⟩
  obtain ⟨g, hg, htend⟩ := exists_schwartz_tendsto_abs f
  let A (n : ℕ) (x : Z) := ENNReal.ofReal
    (g n x.1.2 * (h (postVel x.1.1 x.1.2 x.2) - h x.1.1) ^ 2)
  have hA (n : ℕ) : Measurable (A n) := by
    have hg' := (g n).continuous.measurable
    have hh := h.continuous.measurable
    unfold A postVel
    fun_prop
  have he (x : Z) : liminf (fun n ↦ A n x) atTop =
      ENNReal.ofReal (|f x.1.2| * (h (postVel x.1.1 x.1.2 x.2) - h x.1.1) ^ 2) :=
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((htend x.1.2).mul_const _)).liminf_eq
  have hl (n : ℕ) (p : ℝ≥0∞) : eLpNorm (g n) p volume ≤ eLpNorm f p volume := by
    refine eLpNorm_mono_ae (g n).continuous.aestronglyMeasurable (ae_of_all _ fun v ↦ ?_)
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hg n v).1] using (hg n v).2
  unfold collisionDifferenceEnergyWith
  simp_rw [← he]
  refine (lintegral_liminf_le fun n ↦ hA n).trans ?_
  refine liminf_le_of_frequently_le' (Frequently.of_forall fun n ↦ ?_)
  exact (hbound (g n) h (fun v ↦ (hg n v).1)).trans (by
    gcongr <;> apply hl)

end KineticTheory.Boltzmann.AMUXY.JFA

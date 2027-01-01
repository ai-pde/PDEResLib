import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.FundamentalSolution.Gaussian
import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.FundamentalSolution.Mass

/-!
# The total mass of the fundamental solution

The fundamental solution of `∂ₜu − ∇·(A ∇u) = 0` on `ℝᵈ` is a probability density in the second
variable: `Γ(t, x; s, ·) ≥ 0` and `∫ Γ(t, x; s, y) dy = 1`.

## Main results

* `IsFundamentalSolution.integral_eq_one`: `∫ Γ(t, x; s, y) dy = 1` for all `(t, x)` and `s < t`.

## Implementation notes

The solutions of the adjoint equation keep their mass, and duality turns this into the identity for
almost every `x`. By the Gaussian upper bound the integral over a large ball is close to one,
uniformly for `x` in a bounded set. This integral is continuous in `x`, so that the bound holds for
every `x`.

## References

* D. G. Aronson, *Bounds for the fundamental solution of a parabolic equation*, Bulletin of the
  American Mathematical Society 73 (1967), 890–896.
-/

open MeasureTheory TopologicalSpace Set Metric Filter
open scoped ENNReal Topology InnerProductSpace

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

variable {d : ℕ+} {T₀ T₁ lam Lam s t : ℝ}
  {A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
  {Γ : ℝ → ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- The indicator function of a ball is square integrable. -/
private theorem memLp_indicator_ball (R : ℝ) :
    MemLp ((ball (0 : EuclideanSpace ℝ (Fin d)) R).indicator fun _ ↦ (1 : ℝ)) 2 volume :=
  memLp_indicator_const 2 measurableSet_ball.nullMeasurableSet 1 (.inr measure_ball_lt_top.ne)

/-- Duality: the integral over a ball of the potential of the indicator function of a ball. -/
private theorem IsFundamentalSolution.exists_setIntegral_eq (h : IsFundamentalSolution T₀ T₁ A Γ)
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam 0 A 0) (hs : s ∈ Ico T₀ T₁)
    (ht : t ∈ Ioo s T₁) (ρ : ℝ) :
    ∃ g : EuclideanSpace ℝ (Fin d) → ℝ, Integrable g volume ∧
      ∫ y, g y = volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) ρ) ∧
      ∀ R : ℝ, ∫ x in ball 0 ρ, (∫ y in ball 0 R, Γ s (t, x) y) = ∫ y in ball 0 R, g y := by
  have hAs := hA.mono (timeCylinder_mono hs.1 ht.2.le le_rfl)
  have hG := memLp_indicator_ball (d := d) ρ
  obtain ⟨v, Dv, vc, hv, hv0⟩ :=
    Parabolic.exists_isSolutionPath ht.1 hAs.reversedAdjoint (hG.toLp _)
  have hGe : vc s =ᵐ[volume] (ball 0 ρ).indicator fun _ ↦ (1 : ℝ) := hv0 ▸ hG.coeFn_toLp
  have hGi : Integrable (vc s) volume := ((integrable_indicator_iff measurableSet_ball).2
    (integrableOn_const measure_ball_lt_top.ne)).congr hGe.symm
  have hts : t ∈ Icc s t := right_mem_Icc.2 ht.1.le
  refine ⟨vc t, hv.integrable ht.1 hAs.reversedAdjoint hGi hts, ?_, fun R ↦ ?_⟩
  · rw [hv.integral_eq (ρ := ρ) ht.1 hAs.reversedAdjoint hGi ?_ hts, integral_congr_ae hGe]
    · exact integral_indicator_one measurableSet_ball
    · filter_upwards [hGe] with x hx hx'
      rw [hx, indicator_of_notMem fun h6 ↦ absurd (mem_ball_zero_iff.1 h6) (not_lt.2 hx')]
  have hF := memLp_indicator_ball (d := d) R
  obtain ⟨u, w, Du, Dw, uc, wc, hu, hw, hu0, hw0, hdual⟩ :=
    exists_isSolutionPath_adjoint ht.1 hAs (hF.toLp _) (hG.toLp _)
  obtain ⟨u', Du', uc', hu', hu0', h1⟩ := h.exists_isSolutionPath hA hs hF
  have h2 := hu'.coeFn_ae_eq (h.continuousOn s hs _ hF) h1 ht
  have e1 : uc' t = uc t := (hu'.mono le_rfl ht.2.le).eqOn hu ht.1 hAs (hu0'.trans hu0.symm) hts
  have e2 : wc t = vc t := hw.eqOn hv ht.1 hAs.reversedAdjoint (hw0.trans hv0.symm) hts
  rw [← e1, e2, L2.inner_def, L2.inner_def] at hdual
  have h3 : ∫ x, ⟪uc' t x, hG.toLp _ x⟫_ℝ = ∫ x in ball 0 ρ, ∫ y in ball 0 R, Γ s (t, x) y := by
    rw [← integral_mul_indicator_one measurableSet_ball]
    refine integral_congr_ae ?_
    filter_upwards [h2, hG.coeFn_toLp] with x j1 j2
    rw [j1, j2, integral_mul_indicator_one measurableSet_ball]
    exact mul_comm _ _
  have h4 : ∫ x, ⟪hF.toLp _ x, vc t x⟫_ℝ = ∫ y in ball 0 R, vc t y := by
    rw [← integral_mul_indicator_one measurableSet_ball]
    refine integral_congr_ae ?_
    filter_upwards [hF.coeFn_toLp] with x j1
    rw [j1]
    rfl
  rw [← h3, ← h4]
  exact hdual

/-- The integrals over the balls of radius `n` tend to the integral. -/
private theorem tendsto_setIntegral_ball {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : Integrable g volume) :
    Tendsto (fun n : ℕ ↦ ∫ y in ball 0 (n : ℝ), g y) atTop (𝓝 (∫ y, g y)) := by
  have h := tendsto_setIntegral_of_monotone (μ := volume) (f := g)
    (s := fun n : ℕ ↦ ball (0 : EuclideanSpace ℝ (Fin d)) n) (fun n ↦ measurableSet_ball)
    (fun m n hmn ↦ ball_subset_ball (by exact_mod_cast hmn)) hg.integrableOn
  rwa [iUnion_ball_nat, setIntegral_univ] at h

/-- The integral of `Γ(t, x; s, ·)` over a ball is continuous in `x`. -/
private theorem IsFundamentalSolution.continuous_setIntegral_ball
    (h : IsFundamentalSolution T₀ T₁ A Γ) (hs : s ∈ Ico T₀ T₁) (ht : t ∈ Ioo s T₁) (R : ℝ) :
    Continuous fun x ↦ ∫ y in ball 0 R, Γ s (t, x) y := by
  have h1 := (h.continuousOn s hs _ (memLp_indicator_ball R)).comp_continuous
    (Continuous.prodMk_right t) fun x ↦ ⟨ht, mem_univ _⟩
  simpa only [Function.comp_def, integral_mul_indicator_one measurableSet_ball] using h1

/-- The identity for almost every `x`. -/
private theorem IsFundamentalSolution.ae_integral_eq_one (h : IsFundamentalSolution T₀ T₁ A Γ)
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam 0 A 0) (hs : s ∈ Ico T₀ T₁)
    (ht : t ∈ Ioo s T₁) : ∀ᵐ x, ∫ y, Γ s (t, x) y = 1 := by
  have hz (x : EuclideanSpace ℝ (Fin d)) : (t, x) ∈ Ioo s T₁ ×ˢ univ := ⟨ht, mem_univ _⟩
  have hI (x) := h.integral_le_one hA hs (hz x)
  have hc := h.continuous_setIntegral_ball hs ht
  have h01 (R : ℝ) (x) : ‖∫ y in ball 0 R, Γ s (t, x) y‖ ≤ 1 := by
    have h1 := h.ae_nonneg hA hs (hz x)
    rw [Real.norm_of_nonneg (integral_nonneg_of_ae (ae_restrict_of_ae h1))]
    exact (setIntegral_le_integral (hI x).1 h1).trans (hI x).2
  have hlim (x) := tendsto_setIntegral_ball (hI x).1
  have hm : AEStronglyMeasurable (fun x ↦ ∫ y, Γ s (t, x) y) volume :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n : ℕ ↦ (hc n).aestronglyMeasurable)
      (.of_forall hlim)
  suffices key : ∀ k : ℕ, ∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) k),
      ∫ y, Γ s (t, x) y = 1 by
    have h1 := (ae_restrict_iUnion_iff _ _).2 key
    rwa [iUnion_ball_nat, Measure.restrict_univ] at h1
  intro k
  have hfin : IsFiniteMeasure (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) k)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  obtain ⟨g, hg, hg1, hg2⟩ := h.exists_setIntegral_eq hA hs ht k
  have h1 : Tendsto (fun n : ℕ ↦ ∫ x in ball 0 (k : ℝ), ∫ y in ball 0 (n : ℝ), Γ s (t, x) y)
      atTop (𝓝 (∫ x in ball 0 (k : ℝ), ∫ y, Γ s (t, x) y)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
      (fun n ↦ (hc n).aestronglyMeasurable) (integrable_const 1)
      (fun n ↦ .of_forall fun x ↦ h01 n x) (.of_forall hlim)
  have h2 := tendsto_setIntegral_ball hg
  simp only [hg2] at h1
  have h3 := tendsto_nhds_unique h1 h2
  rw [hg1] at h3
  have hi : Integrable (fun x ↦ ∫ y, Γ s (t, x) y)
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) k)) :=
    Integrable.of_bound hm.restrict 1
      (.of_forall fun x ↦ le_of_tendsto' (hlim x).norm fun n ↦ h01 n x)
  exact (integral_eq_iff_of_ae_le hi (integrable_const 1) (.of_forall fun x ↦ (hI x).2)).1
    (by simp [h3])

/-- A Gaussian centred at `x` is bounded by a wider Gaussian centred at `x₀`, if `|x − x₀| ≤ 1`:
the inequality of the exponents. -/
private theorem neg_mul_sq_div_le {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ)
    {x x₀ : EuclideanSpace ℝ (Fin d)} (hx : ‖x - x₀‖ ≤ 1) (y : EuclideanSpace ℝ (Fin d)) :
    -(c * ‖x - y‖ ^ 2 / τ) ≤ c / τ + -(c / (2 * τ) * ‖y - x₀‖ ^ 2) := by
  have h1 := norm_sub_sq_div_le (x := y) (y := x) (z := x₀) (K := 1 / τ) hτ (by
    rw [one_div_mul_cancel hτ.ne']
    exact pow_le_one₀ (norm_nonneg _) hx)
  rw [norm_sub_rev y x] at h1
  linear_combination c / 2 * h1

/-- **The fundamental solution is a probability density**: `∫ Γ(t, x; s, y) dy = 1` for every
`(t, x)`. -/
theorem IsFundamentalSolution.integral_eq_one (h : IsFundamentalSolution T₀ T₁ A Γ)
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam 0 A 0) (hs : s ∈ Ico T₀ T₁)
    {z : ℝ × EuclideanSpace ℝ (Fin d)} (hz : z ∈ Ioo s T₁ ×ˢ univ) : ∫ y, Γ s z y = 1 := by
  obtain ⟨t, x₀⟩ := z
  have ht : t ∈ Ioo s T₁ := hz.1
  have hz' (x : EuclideanSpace ℝ (Fin d)) : (t, x) ∈ Ioo s T₁ ×ˢ univ := ⟨ht, mem_univ _⟩
  refine le_antisymm (h.integral_le_one hA hs hz).2 ?_
  obtain ⟨C, c, hC, hc, hup⟩ := exists_kernel_le_gaussian d hA.lam_pos Lam
  have hτ : 0 < t - s := sub_pos.2 ht.1
  -- the Gaussian bound that is uniform for `x` near `x₀`
  set G : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ C * (t - s) ^ (-((d : ℝ) / 2)) *
    Real.exp (c / (t - s)) * Real.exp (-(c / (2 * (t - s)) * ‖y - x₀‖ ^ 2)) with hG
  have hGi : Integrable G volume := by
    refine Integrable.const_mul ?_ _
    exact (integrable_exp_neg_mul_norm_sq (d := d) (b := c / (2 * (t - s)))
      (by positivity)).comp_sub_right x₀
  have hΓG (x) (hx : x ∈ ball x₀ 1) : ∀ᵐ y, Γ s (t, x) y ≤ G y := by
    filter_upwards [hup T₀ T₁ A Γ h hA s hs (t, x) (hz' x)] with y hy
    refine hy.2.trans ?_
    rw [hG]
    beta_reduce
    rw [mul_assoc (C * _), ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
      (neg_mul_sq_div_le hc hτ (mem_ball_iff_norm.1 hx).le y)) (by positivity)
  have hlimG := tendsto_setIntegral_ball hGi
  have key (n : ℕ) : 1 - ((∫ y, G y) - ∫ y in ball 0 (n : ℝ), G y) ≤ ∫ y, Γ s (t, x₀) y := by
    have h1 : ∀ᵐ x ∂volume.restrict (ball x₀ 1),
        1 - ((∫ y, G y) - ∫ y in ball 0 (n : ℝ), G y) ≤ ∫ y in ball 0 (n : ℝ), Γ s (t, x) y := by
      filter_upwards [ae_restrict_of_ae (h.ae_integral_eq_one hA hs ht),
        ae_restrict_mem measurableSet_ball] with x h2 h3
      have hi := (h.integral_le_one hA hs (hz' x)).1
      have h4 := integral_add_compl (measurableSet_ball (x := 0) (ε := (n : ℝ))) hi
      have h5 := integral_add_compl (measurableSet_ball (x := 0) (ε := (n : ℝ))) hGi
      have h6 : ∫ y in (ball 0 (n : ℝ))ᶜ, Γ s (t, x) y ≤ ∫ y in (ball 0 (n : ℝ))ᶜ, G y :=
        integral_mono_ae hi.integrableOn hGi.integrableOn (ae_restrict_of_ae (hΓG x h3))
      linarith
    refine (le_of_ae_le_of_continuousOn (μ := volume) isOpen_ball continuousOn_const
      (h.continuous_setIntegral_ball hs ht n).continuousOn h1 (mem_ball_self one_pos)).trans ?_
    exact setIntegral_le_integral (h.integral_le_one hA hs hz).1 (h.ae_nonneg hA hs hz)
  have h1 : Tendsto (fun n : ℕ ↦ 1 - ((∫ y, G y) - ∫ y in ball 0 (n : ℝ), G y)) atTop (𝓝 1) := by
    have h2 := (hlimG.const_sub (∫ y, G y)).const_sub 1
    rwa [sub_self, sub_zero] at h2
  exact le_of_tendsto' h1 key

end EllipticRegularity.Parabolic

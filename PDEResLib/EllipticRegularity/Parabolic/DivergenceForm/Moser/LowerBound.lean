import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.Moser.Boundedness
import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.Moser.LogBound
import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.Moser.Logarithm

/-!
# Lower bounds for supersolutions by Moser's method

If a supersolution `u ≥ 0` on `Q_R(t, x)` satisfies `u ≥ 1` on a fixed fraction of the past region
`(t − R², t − R²/2] × B_{R/2}(x)`, then `u ≥ θ > 0` on `Q_{R/4}(t, x)`.

## Main results

* `Moser.exists_ae_le_of_isWeakSupersolution`: the lower bound.

## Implementation notes

The function `v = (−log(ε + u) + ε + u − 1)` for `ε + u ≤ 1`, and `v = 0` for `ε + u ≥ 1`, is a
nonnegative subsolution. The logarithmic estimate bounds its square mean on `Q_{R/2}`, with a
constant that does not depend on `ε`, and local boundedness bounds `v` on `Q_{R/4}`.

## References

* J. Moser, *A Harnack inequality for parabolic differential equations*, Communications on Pure and
  Applied Mathematics 17 (1964), 101–134.
-/

open MeasureTheory TopologicalSpace Set Metric Filter
open scoped ENNReal ContDiff

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

variable {d : ℕ+} {ε : ℝ}

/-- The truncated logarithm `−log(ε − s) + (ε − s) − 1`. -/
private def logFun (ε s : ℝ) : ℝ := -Real.log (ε - s) + (ε - s) - 1

/-- The derivatives of the truncated logarithm. -/
private theorem hasDerivAt_logFun (hε : 0 < ε) {s : ℝ} (hs : s ≤ 0) :
    HasDerivAt (logFun ε) ((ε - s)⁻¹ - 1) s ∧
      HasDerivAt (fun s ↦ (ε - s)⁻¹ - 1) (((ε - s) ^ 2)⁻¹) s := by
  have h0 : ε - s ≠ 0 := by linarith
  have h1 : HasDerivAt (fun s ↦ ε - s) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub ε
  refine ⟨?_, ?_⟩
  · refine (((h1.log h0).neg.add h1).sub_const 1).congr_deriv ?_
    rw [neg_div, neg_neg, one_div, ← sub_eq_add_neg]
  · refine ((h1.inv h0).sub_const 1).congr_deriv ?_
    rw [neg_neg, one_div]

/-- The affine extension of the truncated logarithm, with its properties. -/
private theorem exists_log_extension (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ H : ℝ → ℝ, IsConvexExtension (logFun ε) (fun s ↦ (ε - s)⁻¹ - 1) (ε - 1) 0 H ∧
      (∀ s, 0 ≤ H s) ∧ (∀ s ≤ ε - 1, H s = 0) ∧
      ∀ s ≤ 0, ∀ L, 0 ≤ L → H s ≤ L → Real.exp (-(L + 1)) - ε ≤ -s := by
  have ha0 : ε - 1 ≤ 0 := by linarith
  have hd (s : ℝ) (hs : s ∈ Icc (ε - 1) 0) := hasDerivAt_logFun hε hs.2
  obtain ⟨H, hH⟩ := exists_isConvexExtension ha0 (fun s hs ↦ (hd s hs).1)
    fun s hs ↦ (hd s hs).2.continuousAt.continuousWithinAt
  have hHa : H (ε - 1) = 0 := by
    rw [hH.eq_of_mem _ (left_mem_Icc.2 ha0), logFun]
    simp
  have hc (s : ℝ) (hs : s ≤ ε - 1) : clampTo (ε - 1) 0 s = ε - 1 := by
    rw [clampTo, max_eq_right hs, min_eq_left ha0]
  have ht (s t : ℝ) := hH.add_mul_sub_le ha0 (fun s hs ↦ (hd s hs).2)
    (fun s _ ↦ inv_nonneg.2 (sq_nonneg (ε - s))) s t
  have h0 (s : ℝ) : 0 ≤ H s := by
    have := ht (ε - 1) s
    rw [hc _ le_rfl, hHa] at this
    simpa using this
  refine ⟨H, hH, h0, fun s hs ↦ le_antisymm ?_ (h0 s), fun s hs L hL hHs ↦ ?_⟩
  · have := ht s (ε - 1)
    rw [hc _ hs, hHa] at this
    simpa using this
  · rcases le_total s (ε - 1) with h | h
    · have := Real.exp_le_one_iff.2 (by linarith : -(L + 1) ≤ 0)
      linarith
    · rw [hH.eq_of_mem _ ⟨h, hs⟩, logFun] at hHs
      have h1 : 0 < ε - s := by linarith
      have h2 : -(L + 1) ≤ Real.log (ε - s) := by linarith
      have := (Real.le_log_iff_exp_le h1).1 h2
      linarith

/-- The mean of the square on the half cylinder. -/
private theorem laverage_half_le {z : ℝ × EuclideanSpace ℝ (Fin d)} {R K : ℝ} (hR : 0 < R)
    (hK : 0 ≤ K) {F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (h : ∫⁻ y in cylinder z (R / 2), F y ≤ ENNReal.ofReal (K * R ^ 2) * volume (ball z.2 R)) :
    ⨍⁻ y in cylinder z (R / 2), F y ≤ ENNReal.ofReal (4 * 2 ^ (d : ℕ) * K) := by
  obtain ⟨h0, ht⟩ := volume_cylinder_ne_zero_and_ne_top z (half_pos hR)
  rw [setLAverage_eq]
  refine ENNReal.div_le_of_le_mul (h.trans_eq ?_)
  rw [cylinder, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, sub_sub_cancel,
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  conv_lhs => rw [show R = 2 * (R / 2) by ring, Measure.addHaar_ball_mul volume z.2 zero_le_two,
    finrank_euclideanSpace_fin, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  rw [Measure.addHaar_ball_center volume z.2]
  congr 2
  ring

/-- The first two derivatives of the truncated logarithm satisfy `0 ≤ g`, `g² ≤ g'`. -/
private theorem logFun_deriv_bounds (hε : 0 < ε) :
    ContinuousOn (fun s ↦ ((ε - s) ^ 2)⁻¹) (Icc (ε - 1) 0) ∧
      (∀ s ∈ Icc (ε - 1) 0, 0 ≤ (ε - s)⁻¹ - 1) ∧
      ∀ s ∈ Icc (ε - 1) 0, ((ε - s)⁻¹ - 1) ^ 2 ≤ ((ε - s) ^ 2)⁻¹ := by
  have hpos (s : ℝ) (hs : s ∈ Icc (ε - 1) 0) : 0 < ε - s := by linarith [hs.2]
  have hg0 (s : ℝ) (hs : s ∈ Icc (ε - 1) 0) : 0 ≤ (ε - s)⁻¹ - 1 :=
    sub_nonneg.2 ((one_le_inv₀ (hpos s hs)).2 (by linarith [hs.1]))
  refine ⟨((continuous_const.sub continuous_id).pow 2).continuousOn.inv₀
    fun s hs ↦ (pow_pos (hpos s hs) 2).ne', hg0, fun s hs ↦ ?_⟩
  have h2 : (ε - s)⁻¹ - 1 ≤ (ε - s)⁻¹ := by linarith
  rw [← inv_pow]
  exact pow_le_pow_left₀ (hg0 s hs) h2 2

/-- Functions `H ∘ u` with `H'' ≥ (H')²` are subsolutions with the logarithmic estimate. -/
private theorem isWeakSubsolution_and_hasLogEnergy {lam Lam B R a N : ℝ} {G g g' H : ℝ → ℝ}
    {z : ℝ × EuclideanSpace ℝ (Fin d)}
    {A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {b : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {w : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {Dw : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    (hw : IsWeakSubsolution (z.1 - R ^ 2) z.1 (openBall z.2 R) A b 0 0 w Dw)
    (hA : IsEllipticCoeff (timeCylinder (z.1 - R ^ 2) z.1 (openBall z.2 R)) lam Lam B A b)
    (haN : a ≤ N) (hH : IsConvexExtension G g a N H)
    (hg : ∀ t ∈ Icc a N, HasDerivAt g (g' t) t) (hg' : ContinuousOn g' (Icc a N))
    (hg0 : ∀ t ∈ Icc a N, 0 ≤ g t) (hga : g a = 0) (hgg : ∀ t ∈ Icc a N, g t ^ 2 ≤ g' t)
    (hwN : ∀ᵐ y ∂volume.restrict (cylinder z R), w y ≤ N) :
    ∃ Dv, IsWeakSubsolution (z.1 - R ^ 2) z.1 (openBall z.2 R) A b 0 0 (fun y ↦ H (w y)) Dv ∧
      HasLogEnergy lam Lam B z R (fun y ↦ H (w y)) Dv := by
  have hQ : volume (timeCylinder (z.1 - R ^ 2) z.1 (openBall z.2 R) :
      Set (ℝ × EuclideanSpace ℝ (Fin d))) ≠ ⊤ := volume_cylinder_ne_top _ _ _ _
  rw [restrict_cylinder] at hwN
  exact ⟨_, hw.comp_convex hA hQ haN hH hg hg' hg0 fun t ht ↦ (sq_nonneg _).trans (hgg t ht),
    fun η hη hηc hηs hη0 ↦ hw.exists_forall_log_energy_le hA hQ haN hH hg hg' hg0 hga hgg hwN hη
      hηc hηs hη0⟩

/-- **The logarithm of a supersolution** `u ≥ 0`: a nonnegative subsolution `v` that satisfies the
logarithmic estimate, vanishes where `u ≥ 1`, and bounds `u` from below where it is bounded. -/
private theorem exists_log_subsolution {lam Lam B R : ℝ} {z : ℝ × EuclideanSpace ℝ (Fin d)}
    {A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {b : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {Du : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    (hu : IsWeakSupersolution (z.1 - R ^ 2) z.1 (openBall z.2 R) A b 0 0 u Du)
    (hA : IsEllipticCoeff (timeCylinder (z.1 - R ^ 2) z.1 (openBall z.2 R)) lam Lam B A b)
    (hu0 : ∀ᵐ y ∂volume.restrict (cylinder z R), 0 ≤ u y) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
      (Dv : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ),
      Measurable v ∧ (∀ y, 0 ≤ v y) ∧
      IsWeakSubsolution (z.1 - R ^ 2) z.1 (openBall z.2 R) A b 0 0 v Dv ∧
      HasLogEnergy lam Lam B z R v Dv ∧ ∀ᵐ y ∂volume.restrict (cylinder z R),
        (1 ≤ u y → v y = 0) ∧ ∀ L, 0 ≤ L → v y ≤ L → Real.exp (-(L + 1)) - ε ≤ u y := by
  obtain ⟨H, hH, hH0, hHa, hHL⟩ := exists_log_extension hε hε1
  have ha0 : ε - 1 ≤ 0 := by linarith
  have hsub := hu.neg
  rw [neg_zero, neg_zero] at hsub
  obtain ⟨w, Dw, hw, hDw, huw, -, hws⟩ := hsub.exists_measurable
  rw [← restrict_cylinder] at huw
  have hw0 : ∀ᵐ y ∂volume.restrict (cylinder z R), w y ≤ 0 := by
    filter_upwards [hu0, huw] with y h1 h2
    rw [← h2, Pi.neg_apply]
    linarith
  have hd (s : ℝ) (hs : s ∈ Icc (ε - 1) 0) := hasDerivAt_logFun hε hs.2
  obtain ⟨hg', hg0, hgg⟩ := logFun_deriv_bounds hε
  obtain ⟨Dv, hv, hvL⟩ := isWeakSubsolution_and_hasLogEnergy hws hA ha0 hH
    (fun s hs ↦ (hd s hs).2) hg' hg0 (by simp) hgg hw0
  refine ⟨_, Dv, hH.contDiff.continuous.measurable.comp hw, fun y ↦ hH0 _, hv, hvL, ?_⟩
  filter_upwards [hw0, huw] with y h1 h2
  rw [Pi.neg_apply] at h2
  refine ⟨fun h3 ↦ hHa _ (by linarith), fun L hL h3 ↦ ?_⟩
  linarith [hHL (w y) h1 L hL h3]

/-- **The lower bound for supersolutions**: let `u ≥ 0` be a supersolution on `Q_R(z)` with `u ≥ 1`
on a fraction `μ₀` of the past region `(t − R², t − R²/2] × B_{R/2}(x)`. Then `u ≥ θ` on
`Q_{R/4}(z)`, with `θ = θ(d, lam, Lam, κ, μ₀) > 0`, where `κ` is a bound of `B R`. -/
theorem Moser.exists_ae_le_of_isWeakSupersolution (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam κ : ℝ)
    {μ₀ : ℝ} (hμ₀ : 0 < μ₀) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ ∀ {A : ℝ × EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
      {b : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
      {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
      {Du : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ} {B R : ℝ}
      {z : ℝ × EuclideanSpace ℝ (Fin d)},
      IsWeakSupersolution (z.1 - R ^ 2) z.1 (openBall z.2 R) A b 0 0 u Du →
      IsEllipticCoeff (timeCylinder (z.1 - R ^ 2) z.1 (openBall z.2 R)) lam Lam B A b →
      B * R ≤ κ → 0 < R → (∀ᵐ y ∂volume.restrict (cylinder z R), 0 ≤ u y) →
      ENNReal.ofReal μ₀ * volume (Ioc (z.1 - R ^ 2) (z.1 - R ^ 2 / 2) ×ˢ ball z.2 (R / 2)) ≤
        volume (Ioc (z.1 - R ^ 2) (z.1 - R ^ 2 / 2) ×ˢ ball z.2 (R / 2) ∩ {y | 1 ≤ u y}) →
      ∀ᵐ y ∂volume.restrict (cylinder z (R / 4)), θ ≤ u y := by
  obtain ⟨K, hK, hlog⟩ := exists_lintegral_sq_le_of_log_energy d hlam Lam κ hμ₀
  obtain ⟨C, hC, hbdd⟩ := Moser.exists_ae_rpow_two_le d hlam Lam κ
  set L : ℝ := √(C * (4 * 2 ^ (d : ℕ) * K)) with hL
  have hL0 : 0 ≤ L := Real.sqrt_nonneg _
  set ε : ℝ := Real.exp (-(L + 1)) / 2 with hεdef
  have hexp : Real.exp (-(L + 1)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by linarith
  refine ⟨ε, hε, hε1, fun {A b u Du B R z} hu hA hκ hR hu0 hinfo ↦ ?_⟩
  obtain ⟨v, Dv, hvm, hv0, hv, hvL, hvu⟩ := exists_log_subsolution hu hA hu0 hε hε1
  have hle := hlog hR hA.bound_nonneg hκ hvm hv.1 hv0 hvL ?_
  · have hR4 : cylinder z (R / 4) ⊆ cylinder z R :=
      cylinder_subset_cylinder z (by positivity) (by linarith)
    have hmono : z.1 - R ^ 2 ≤ z.1 - (R / 2) ^ 2 := by nlinarith [sq_nonneg R]
    have hball : openBall z.2 (R / 2) ≤ openBall z.2 R := ball_subset_ball (by linarith)
    have hκ2 : B * (R / 2) ≤ κ := by
      have := mul_nonneg hA.bound_nonneg hR.le
      linarith
    have h1 := hbdd (hv.mono hmono le_rfl hball) (hA.mono (timeCylinder_mono hmono le_rfl hball))
      hκ2 (half_pos hR)
    rw [show R / 2 / 2 = R / 4 by ring] at h1
    have h5 : ⨍⁻ y in cylinder z (R / 2), ENNReal.ofReal (v y) ^ (2 : ℝ) ≤
        ENNReal.ofReal (4 * 2 ^ (d : ℕ) * K) := by
      refine laverage_half_le hR hK.le (le_trans (le_of_eq ?_) hle)
      exact lintegral_congr fun y ↦ by rw [Real.eNorm_of_nonneg (hv0 _)]
    filter_upwards [h1, ae_restrict_of_ae_restrict_of_subset hR4 hvu] with y h2 h3
    have h6 := h2.trans (mul_le_mul' le_rfl h5)
    rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (hv0 _), ← ENNReal.ofReal_mul hC.le,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h6
    linarith [h3.2 L hL0 (Real.le_sqrt_of_sq_le h6)]
  · refine hinfo.trans (measure_mono_ae ?_)
    have hpast : Ioc (z.1 - R ^ 2) (z.1 - R ^ 2 / 2) ×ˢ ball z.2 (R / 2) ⊆ cylinder z R :=
      prod_mono (Ioc_subset_Ioc_right (by linarith [sq_nonneg R])) (ball_subset_ball (by linarith))
    filter_upwards [(ae_restrict_iff' (measurableSet_cylinder _ _)).1 hvu] with y h1 h2
    exact ⟨h2.1, (h1 (hpast h2.1)).1 h2.2⟩

end EllipticRegularity.Parabolic

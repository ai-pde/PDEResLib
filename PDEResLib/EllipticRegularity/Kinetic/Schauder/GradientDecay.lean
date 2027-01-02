import PDEResLib.EllipticRegularity.Elliptic.Schauder.FirstOrder
import PDEResLib.EllipticRegularity.Kinetic.Regularity.GradientEnergy
import PDEResLib.EllipticRegularity.Kinetic.Schauder.WeakDecay

/-!
# Decay of weak solutions to affine functions of the velocity

If the flux of a weak solution is close to `A ∇ᵥ f` for a constant matrix `A`, then an approximation
by an affine function of the velocity in the unit cylinder improves in a smaller one. The error of
the flux is proportional to the gradient, which the energy estimate bounds by the distance from the
affine function, its slope and the source.

## Main results

* `IsNearConstantFlux`: fluxes close to a constant matrix.
* `exists_affine_improvement`: the improvement of the approximation, at the unit scale.

## References

* M. Giaquinta, L. Martinazzi, *An Introduction to the Regularity Theory for Elliptic Systems,
  Harmonic Maps and Minimal Graphs*, Edizioni della Normale, 2012, Chapter 5.
-/

open MeasureTheory Filter Metric Set EllipticRegularity.Parabolic
open scoped Topology ContDiff ENNReal

noncomputable section

namespace EllipticRegularity.Kinetic

variable {d : ℕ}

/-- **The flux is close to a constant matrix**: `‖S − A H‖ ≤ η ‖H‖` and `|g| ≤ η ‖H‖ + M` almost
everywhere on `U`. -/
structure IsNearConstantFlux (U : Set (Phase d))
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (η M : ℝ)
    (H S : Phase d → EuclideanSpace ℝ (Fin d)) (g : Phase d → ℝ) : Prop where
  /-- The bound of the flux. -/
  flux : ∀ᵐ z ∂volume.restrict U, ‖S z - A (H z)‖ ≤ η * ‖H z‖
  /-- The bound of the source. -/
  source : ∀ᵐ z ∂volume.restrict U, |g z| ≤ η * ‖H z‖ + M

/-- A flux close to an elliptic matrix is elliptic. -/
private theorem IsNearConstantFlux.isEllipticSub {lam Lam η M : ℝ}
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} {U : Set (Phase d)}
    {f g : Phase d → ℝ} {H S : Phase d → EuclideanSpace ℝ (Fin d)}
    (hS : IsNearConstantFlux U A η M H S g) (hlow : ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A ξ) ξ)
    (hup : ‖A‖ ≤ Lam) (hη : η ≤ 1) (hη' : η ≤ lam / 2) (h : IsKineticSub U f H S g) :
    IsEllipticSub U (lam / 2) (|Lam| + 1) f H S fun _ ↦ M := by
  refine h.isEllipticSub ⟨hS.flux.mono fun z hz ↦ ?_, hS.flux.mono fun z hz ↦ ?_⟩
    (fun _ _ hK ↦ integrableOn_const hK.measure_lt_top.ne) (hS.source.mono fun z hz ↦ ?_)
  · have h1 := (abs_le.1 (abs_real_inner_le_norm (S z - A (H z)) (H z))).1
    have h2 := hlow (H z)
    have h3 := mul_le_mul_of_nonneg_right (hz.trans (mul_le_mul_of_nonneg_right hη'
      (norm_nonneg _))) (norm_nonneg (H z))
    rw [inner_sub_left] at h1
    linarith
  · have h1 := norm_le_norm_add_norm_sub' (S z) (A (H z))
    have h2 := A.le_of_opNorm_le (hup.trans (le_abs_self _)) (H z)
    have h3 := mul_le_mul_of_nonneg_right hη (norm_nonneg (H z))
    linarith
  · refine ((le_abs_self _).trans hz).trans ?_
    gcongr
    linarith [abs_nonneg Lam]

/-- The gradient of a solution which is close to an affine function of the velocity. -/
private theorem exists_eLpNorm_grad_le_of_affine (d : ℕ) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
      (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A ξ) ξ) → ‖A‖ ≤ Lam →
      ∀ (f g : Phase d → ℝ) (H S : Phase d → EuclideanSpace ℝ (Fin d)) (η M X c : ℝ)
      (l : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ),
      IsDivergenceSolution (ball 0 1) f H S g → IsNearConstantFlux (ball 0 1) A η M H S g →
      η ≤ 1 → η ≤ lam / 2 → 0 ≤ M → 0 < X →
      eLpNorm (fun y ↦ f y - (c + l y.2.2)) 2 (volume.restrict (ball 0 1)) ≤ ENNReal.ofReal X →
      eLpNorm H 2 (volume.restrict (closedBall 0 (1 / 2))) ≤
        ENNReal.ofReal (C * (X + ‖l‖ + M)) := by
  obtain ⟨C, hC, hgrad⟩ := exists_eLpNorm_grad_le d (half_pos hlam) (|Lam| + 1)
  obtain ⟨v, hv, hbd⟩ := exists_eLpNorm_le_of_ae_bound d
  refine ⟨C * (1 + v), by positivity, fun A hlow hup f g H S η M X c l h hS hη hη' hM hX hfX ↦ ?_⟩
  have h2 := h.sub_affine c 0 0
  simp only [zero_apply, add_zero, map_zero, sub_zero] at h2
  have hn : IsNearConstantFlux (ball 0 1) A η M (-H) (-S) (-g) :=
    ⟨by simpa [neg_add_eq_sub, norm_sub_rev] using hS.flux, by simpa using hS.source⟩
  have hB : closedBall (0 : Phase d) (3 / 4) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  refine (hgrad _ H S M (X + v * ‖l‖) hM (by positivity) (hS.isEllipticSub hlow hup hη hη' h2.sub)
    (hn.isEllipticSub hlow hup hη hη' h2.neg) ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · rw [show (fun y ↦ f y - c) = (fun y ↦ f y - (c + l y.2.2)) + fun y ↦ l y.2.2 from
      funext fun y ↦ by rw [Pi.add_apply]; ring, ENNReal.ofReal_add hX.le (by positivity)]
    refine (eLpNorm_add_le one_le_two).trans (add_le_add ((eLpNorm_mono_measure _
      (Measure.restrict_mono hB le_rfl)).trans hfX) (hbd _ _ ‖l‖ hB
        (by fun_prop : Continuous _).aestronglyMeasurable (ae_restrict_of_forall_mem
          measurableSet_closedBall fun y hy ↦ l.unit_le_opNorm _ ?_)))
    exact ((norm_snd_le y.2).trans (norm_snd_le y)).trans (mem_ball_zero_iff.1 (hB hy)).le
  · rw [mul_assoc]
    gcongr
    linarith [mul_nonneg hv hX.le, mul_nonneg hv hM, norm_nonneg l]

/-- The errors of the flux and of the source in terms of the gradient. -/
private theorem exists_eLpNorm_error_le (d : ℕ) :
    ∃ v : ℝ, 0 < v ∧ ∀ (B : Set (Phase d)) (A : EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d)) (g : Phase d → ℝ) (H S : Phase d → EuclideanSpace ℝ (Fin d))
      (η M G : ℝ), B ⊆ ball 0 1 → IsNearConstantFlux B A η M H S g →
      AEStronglyMeasurable H (volume.restrict B) → AEStronglyMeasurable S (volume.restrict B) →
      AEStronglyMeasurable g (volume.restrict B) → 0 ≤ η → 0 ≤ M → 0 ≤ G →
      eLpNorm H 2 (volume.restrict B) ≤ ENNReal.ofReal G →
      eLpNorm (fun z ↦ S z - A (H z)) 2 (volume.restrict B) ≤ ENNReal.ofReal (η * G + v * M) ∧
        eLpNorm g 2 (volume.restrict B) ≤ ENNReal.ofReal (η * G + v * M) := by
  obtain ⟨v, hv, hbd⟩ := exists_eLpNorm_le_of_ae_bound d
  refine ⟨v + 1, by positivity, fun B A g H S η M G hB hS mH mS mg hη hM hG hH ↦ ?_⟩
  have hηH : eLpNorm (fun z ↦ η * ‖H z‖) 2 (volume.restrict B) ≤ ENNReal.ofReal (η * G) := by
    rw [ENNReal.ofReal_mul hη]
    refine (eLpNorm_const_smul_le (c := η) (f := fun z ↦ ‖H z‖)).trans ?_
    rw [eLpNorm_norm _ mH, Real.eNorm_of_nonneg hη]
    exact mul_le_mul_right hH _
  refine ⟨((eLpNorm_mono_ae_real (mS.sub (A.continuous.comp_aestronglyMeasurable mH))
    hS.flux).trans hηH).trans (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by positivity))),
    (eLpNorm_mono_ae_real mg hS.source).trans ((eLpNorm_add_le one_le_two).trans
      ((add_le_add hηH (hbd _ _ M hB aestronglyMeasurable_const
        (.of_forall fun _ ↦ (Real.norm_of_nonneg hM).le))).trans ?_))⟩
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The sum of the errors in the improvement of the approximation. -/
private theorem improvement_error_le {C₁ C₂ K v η L M Y a D t : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hv : 0 ≤ v) (hM : 0 ≤ M) (hK : 0 ≤ K) (hD : 0 ≤ D) (hη : 0 ≤ η) (hL : 0 ≤ L) (hY : 0 ≤ Y)
    (ha : a ≤ 1) (hη1 : η ≤ 1) (h1 : C₁ * K * a ≤ t / 4) (h2 : C₁ * (1 + D) * C₂ * K * η ≤ t / 8) :
    C₁ * (K * Y + (η * (C₂ * (K * Y + L + M)) + v * M)) * a +
        C₁ * D * (η * (C₂ * (K * Y + L + M)) + v * M) + t / 8 * Y ≤
      t / 2 * Y + C₁ * (1 + D) * (C₂ + v) * (η * L + M) := by
  have k1 : C₁ * (η * (C₂ * (K * Y + L + M)) + v * M) * a ≤
      C₁ * (η * (C₂ * (K * Y + L + M)) + v * M) := mul_le_of_le_one_right (by positivity) ha
  have k2 := mul_le_mul_of_nonneg_right h1 hY
  have k3 := mul_le_mul_of_nonneg_right h2 hY
  have k4 : C₁ * (1 + D) * C₂ * (η * M) ≤ C₁ * (1 + D) * C₂ * M :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hM hη1) (by positivity)
  have k5 : 0 ≤ C₁ * (1 + D) * v * (η * L) := by positivity
  linarith

/-- **The approximation by affine functions of the velocity improves**, at the unit scale: an
approximation in the unit cylinder with the error `Y` gives one in the cylinder with the radius `θ`
with the error `θ^{1+α} Y/2`, up to a term with the slope and the data. -/
theorem exists_affine_improvement (d : ℕ) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) {α : ℝ}
    (hα : α < 1) :
    ∃ θ η₀ C : ℝ, 0 < θ ∧ θ < 1 ∧ 0 < η₀ ∧ 0 < C ∧
      ∀ A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
      (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A ξ) ξ) → ‖A‖ ≤ Lam →
      ∀ (f g : Phase d → ℝ) (H S : Phase d → EuclideanSpace ℝ (Fin d)) (η M Y c : ℝ)
      (l : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ),
      IsDivergenceSolution (ball 0 1) f H S g → IsNearConstantFlux (ball 0 1) A η M H S g →
      0 ≤ η → η ≤ η₀ → 0 ≤ M → 0 ≤ Y →
      eLpNorm (fun y ↦ f y - (c + l y.2.2)) 2 ((twoSidedKinetic d).avgMeasure 0 1) ≤
        ENNReal.ofReal Y →
      ∃ (c' : ℝ) (l' : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ),
        eLpNorm (fun y ↦ f y - (c' + l' y.2.2)) 2 ((twoSidedKinetic d).avgMeasure 0 θ) ≤
          ENNReal.ofReal (θ ^ (1 + α) / 2 * Y + C * (η * ‖l‖ + M)) := by
  obtain ⟨r, C₁, hr, hr1, hC₁, hdec⟩ := exists_affine_approx_of_isDivergenceSolution d hlam Lam
  obtain ⟨C₂, hC₂, hgrad⟩ := exists_eLpNorm_grad_le_of_affine d hlam Lam
  obtain ⟨K', hK', hball⟩ := exists_eLpNorm_avgMeasure_eq d one_pos
  obtain ⟨v, hv, herr⟩ := exists_eLpNorm_error_le d
  rw [cylTwo_zero_one] at hball
  set K := K'⁻¹
  have hK : 0 < K := inv_pos.2 hK'
  set D := (twoSidedKinetic d).dim
  obtain ⟨θ, hθ, hθr, hCθ⟩ := exists_mul_sq_le (C := C₁ * K) hα (lt_min hr one_half_pos)
  have hθ1 : θ < 1 := (hθr.trans (min_le_right _ _)).trans_lt one_half_lt_one
  set t := θ ^ (1 + α) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hθ _
  set E := C₁ * (1 + (1 / θ) ^ D) with hE
  have hE0 : 0 < E := by positivity
  refine ⟨θ, min (min 1 (lam / 2)) (t / 8 / (E * C₂ * K)), E * (C₂ + v), hθ,
    hθ1, by positivity, by positivity, fun A hlow hup f g H S η M Y c l h hS hη hη₀ hM hY
      hY' ↦ ?_⟩
  have hX : eLpNorm (fun y ↦ f y - (c + l y.2.2)) 2 (volume.restrict (ball 0 1)) ≤
      ENNReal.ofReal (K * Y) := by
    rw [ENNReal.ofReal_mul hK.le]
    exact (hball _).2.trans_le (mul_le_mul_right hY' _)
  rcases hY.eq_or_lt with rfl | hY0
  · refine ⟨c, l, ((CylinderGeometry.eLpNorm_avgMeasure_le one_le_two 0 hθ hθ1.le _).trans
      (mul_le_mul_right hY' _)).trans ?_⟩
    simp
  simp only [le_min_iff] at hη₀
  obtain ⟨⟨hη1, hη2⟩, hη3⟩ := hη₀
  rw [le_div_iff₀' (by positivity)] at hη3
  have hB : closedBall (0 : Phase d) (1 / 2) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  have hBm := Measure.restrict_mono hB (le_refl volume)
  have hBc : IsCompact (closedBall (0 : Phase d) (1 / 2)) := isCompact_closedBall _ _
  set G := C₂ * (K * Y + ‖l‖ + M) with hG
  have hG0 : 0 ≤ G := by positivity
  obtain ⟨hYS, hYg⟩ := herr _ A g H S η M G hB
    ⟨hS.flux.filter_mono (ae_mono hBm), hS.source.filter_mono (ae_mono hBm)⟩
    (h.sub.memLp_grad _ hB hBc).aestronglyMeasurable
    (h.sub.memLp_flux _ hB hBc).aestronglyMeasurable (h.memLp_source _ hB hBc).aestronglyMeasurable
    hη hM hG0 (hgrad A hlow hup f g H S η M _ c l h hS hη1 hη2 hM (by positivity) hX)
  obtain ⟨c', l', hc⟩ := hdec A hlow hup _ g _ _ (K * Y) (η * G + v * M) θ (t / 8 * Y)
    (h.sub_affine c l (A ((InnerProductSpace.toDual ℝ _).symm l))) (by positivity)
    (by positivity) ((eLpNorm_mono_measure _ hBm).trans hX)
    (by simpa only [map_sub, sub_sub_sub_cancel_right] using hYS) hYg hθ
    (hθr.trans (min_le_left _ _)) (by positivity)
  refine ⟨c + c', l + l', ?_⟩
  rw [show (fun y : Phase d ↦ f y - (c + c' + (l + l') y.2.2)) =
      fun y ↦ f y - (c + l y.2.2) - (c' + l' y.2.2) from
    funext fun y ↦ by rw [add_apply]; ring]
  refine hc.trans (ENNReal.ofReal_le_ofReal ?_)
  exact improvement_error_le hC₁.le hC₂.le hv.le hM hK.le (by positivity) hη (norm_nonneg l) hY
    (pow_le_one₀ hθ.le hθ1.le) hη1 hCθ hη3

end EllipticRegularity.Kinetic

import PDEResLib.EllipticRegularity.Kinetic.Equation.DivergenceSolutions
import PDEResLib.EllipticRegularity.Kinetic.Schauder.SmoothDecay

/-!
# Approximation of weak solutions by affine functions of the velocity

A weak solution of `(∂ₜ + v·∇ₓ) f = ∇ᵥ·S + g` with `S` close to `A H`, where `A` is a constant
matrix and `H` the weak velocity gradient of `f`, is approximated by smooth solutions. These differ
from a solution without source by a function which is small in `L²`, and the solution without source
is approximated by affine functions of the velocity.

## Main results

* `exists_affine_approx_of_isDivergenceSolution`: the approximation by affine functions.
* `exists_eLpNorm_avgMeasure_eq`: the averaged norm and the norm in `L²` on a two-sided cylinder.

## References

* C. Imbert, C. Mouhot, *The Schauder estimate in kinetic theory with application to a toy nonlinear
  model*, Ann. H. Lebesgue 4 (2021).
-/

open MeasureTheory Filter Metric Set EllipticRegularity.Parabolic
open scoped Topology ContDiff ENNReal

noncomputable section

namespace EllipticRegularity.Kinetic

variable {d : ℕ}

/-- The Kolmogorov equation with a source in divergence form near the origin, for sources which are
only smooth: cut off the sources. -/
private theorem exists_local_solution (d : ℕ) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
      (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A ξ) ξ) → ‖A‖ ≤ Lam →
      ∀ (G : Phase d → EuclideanSpace ℝ (Fin d)) (g : Phase d → ℝ), ContDiff ℝ ∞ G →
      ContDiff ℝ ∞ g → ∃ u : Phase d → ℝ, ContDiff ℝ ∞ u ∧
        (∀ z ∈ ball 0 (1 / 4), kolmogorovOp A u z = vDiv G z + g z) ∧
        eLpNorm u 2 volume ≤ C * (eLpNorm G 2 (volume.restrict (closedBall 0 (1 / 2))) +
          eLpNorm g 2 (volume.restrict (closedBall 0 (1 / 2)))) := by
  obtain ⟨C, hC, h⟩ := exists_kolmogorovOp_eq_vDiv d hlam Lam
  refine ⟨C, hC, fun A hlow hup G g hG hg ↦ ?_⟩
  let χ : ContDiffBump (0 : Phase d) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have h0 {z : Phase d} (hz : z ∉ closedBall 0 (1 / 2)) : χ z = 0 :=
    χ.zero_of_le_dist (not_le.1 hz).le
  have ht {z : Phase d} (hz : z.1 < -1) : χ z = 0 := h0 fun h ↦ by
    linarith [(abs_le.1 ((norm_fst_le z).trans (mem_closedBall_zero_iff.1 h))).1]
  have hn {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : Phase d → E}
      (hG : ContDiff ℝ ∞ G) : eLpNorm (fun z ↦ χ z • G z) 2 volume ≤
        eLpNorm G 2 (volume.restrict (closedBall 0 (1 / 2))) := by
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_closedBall.nullMeasurableSet]
    refine eLpNorm_mono (χ.contDiff.smul hG).continuous.aestronglyMeasurable fun z ↦ ?_
    by_cases hz : z ∈ closedBall 0 (1 / 2)
    · rw [indicator_of_mem hz, norm_smul, Real.norm_of_nonneg χ.nonneg]
      exact mul_le_of_le_one_left (norm_nonneg _) χ.le_one
    · simp [h0 hz]
  obtain ⟨u, hu, hLu, hun⟩ := h A hlow hup (fun z ↦ χ z • G z) (fun z ↦ χ z • g z)
    (χ.contDiff.smul hG) χ.hasCompactSupport.smul_right (χ.contDiff.smul hg)
    χ.hasCompactSupport.smul_right (fun z hz ↦ by simp [ht hz]) fun z hz ↦ by simp [ht hz]
  refine ⟨u, hu, fun z hz ↦ ?_, hun.trans (by gcongr; exacts [hn hG, hn hg])⟩
  have h1 : ∀ᶠ y in 𝓝 z, χ y = 1 := eventually_of_mem (isOpen_ball.mem_nhds hz) fun y hy ↦
    χ.one_of_mem_closedBall (ball_subset_closedBall hy)
  have h2 : (fun z ↦ χ z • G z) =ᶠ[𝓝 z] G := h1.mono fun y hy ↦ by simp [hy]
  have h3 := (abs_le.1 ((norm_fst_le z).trans (mem_ball_zero_iff.1 hz).le)).2
  rw [hLu z (by linarith), vDiv, h2.fderiv_eq, h1.self_of_nhds, one_smul]
  rfl

/-- The `L²` average over a two-sided cylinder and the norm in `L²` in terms of each other. -/
theorem exists_eLpNorm_avgMeasure_eq (d : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ K : ℝ, 0 < K ∧ ∀ u : Phase d → ℝ,
      eLpNorm u 2 ((twoSidedKinetic d).avgMeasure 0 θ) =
        ENNReal.ofReal K * eLpNorm u 2 (volume.restrict (cylTwo 0 θ)) ∧
      eLpNorm u 2 (volume.restrict (cylTwo 0 θ)) =
        ENNReal.ofReal K⁻¹ * eLpNorm u 2 ((twoSidedKinetic d).avgMeasure 0 θ) := by
  have h0 := CylinderGeometry.measure_cyl_ne_zero (G := twoSidedKinetic d) 0 hθ
  have ht := CylinderGeometry.measure_cyl_ne_top (G := twoSidedKinetic d) 0 hθ
  have h1 : volume (cylTwo (0 : Phase d) θ) ^ (-(1 / 2 : ℝ)) ≠ ⊤ := by
    simp [ENNReal.rpow_eq_top_iff, h0, ht]
  have hK := ENNReal.toReal_pos (by simp [ENNReal.rpow_eq_zero_iff, h0, ht]) h1
  have h2 (u : Phase d → ℝ) := CylinderGeometry.eLpNorm_two_avgMeasure_eq u (0 : Phase d) hθ
    (G := twoSidedKinetic d)
  rw [← ENNReal.ofReal_toReal h1] at h2
  refine ⟨_, hK, fun u ↦ ⟨h2 u, ?_⟩⟩
  rw [h2, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hK.ne',
    ENNReal.ofReal_one, one_mul]

/-- **Comparison with solutions without source.** A weak solution with `S` close to `A H` and small
`g` differs on the half ball from a smooth function `w`, which satisfies `L w = 0` near the origin,
by a multiple of the errors `S - A H` and `g`. -/
private theorem exists_comparison (d : ℕ) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
      (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A ξ) ξ) → ‖A‖ ≤ Lam →
      ∀ (f g : Phase d → ℝ) (H S : Phase d → EuclideanSpace ℝ (Fin d)) (Y δ : ℝ),
      IsDivergenceSolution (ball 0 1) f H S g → 0 ≤ Y → 0 < δ →
      eLpNorm (fun z ↦ S z - A (H z)) 2 (volume.restrict (closedBall 0 (1 / 2))) ≤
        ENNReal.ofReal Y →
      eLpNorm g 2 (volume.restrict (closedBall 0 (1 / 2))) ≤ ENNReal.ofReal Y →
      ∃ w : Phase d → ℝ, ContDiff ℝ ∞ w ∧ (∀ z ∈ ball 0 (1 / 4), kolmogorovOp A w z = 0) ∧
        eLpNorm (f - w) 2 (volume.restrict (closedBall 0 (1 / 2))) ≤
          ENNReal.ofReal (C * Y + δ) := by
  obtain ⟨C, hC, h1⟩ := exists_local_solution d hlam Lam
  refine ⟨C.toReal * 2, by positivity, fun A hlow hup f g H S Y δ h hY hδ hSY hgY ↦ ?_⟩
  have hBU : closedBall (0 : Phase d) (1 / 2) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  have hBc : IsCompact (closedBall (0 : Phase d) (1 / 2)) := isCompact_closedBall _ _
  obtain ⟨F, S', G, hF, hS', hG, heq, lF, lH, lS, lG⟩ := h.exists_approx isOpen_ball hBc hBU
  set ν := volume.restrict (closedBall (0 : Phase d) (1 / 2))
  have lim := lF.add (ENNReal.Tendsto.const_mul ((lS.add (ENNReal.Tendsto.const_mul
    (a := ENNReal.ofReal ‖A‖) lH (.inr ENNReal.ofReal_ne_top))).add lG) (.inr hC))
  simp only [mul_zero, add_zero] at lim
  obtain ⟨n, hn⟩ := (lim.eventually_le_const (ENNReal.ofReal_pos.2 hδ)).exists
  have hG' := contDiff_vGrad (hF n)
  have hv : ContDiff ℝ ∞ fun z ↦ A (vGrad (F n) z) := A.contDiff.comp hG'
  obtain ⟨u, hu, hLu, hun⟩ := h1 A hlow hup _ (G n) ((hS' n).sub hv) (hG n)
  refine ⟨F n - u, (hF n).sub hu, fun z hz ↦ ?_, ?_⟩
  · rw [show F n - u = fun y ↦ F n y + -1 * u y from funext fun y ↦ by rw [Pi.sub_apply]; ring,
      kolmogorovOp_add_const_mul _ ((hF n).of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
      (hu.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt, hLu z hz,
      kolmogorovOp_eq_transport_sub_vDiv (hF n), heq n z (ball_subset_closedBall
        (ball_subset_ball (by norm_num) hz))]
    simp only [vDiv, fderiv_fun_sub ((hS' n).differentiable (by simp) z)
      (hv.differentiable (by simp) z), sub_apply, PiLp.sub_apply, Finset.sum_sub_distrib]
    ring
  · have e1 : eLpNorm (fun z ↦ S' n z - A (vGrad (F n) z)) 2 ν ≤ ENNReal.ofReal Y +
        (eLpNorm (S' n - S) 2 ν + ENNReal.ofReal ‖A‖ * eLpNorm (vGrad (F n) - H) 2 ν) := by
      rw [show (fun z ↦ S' n z - A (vGrad (F n) z)) = (fun z ↦ S z - A (H z)) +
        ((S' n - S) - fun z ↦ A ((vGrad (F n) - H) z)) from funext fun z ↦ by
          simp only [Pi.add_apply, Pi.sub_apply, map_sub]; abel]
      refine (eLpNorm_add_le one_le_two).trans (add_le_add hSY ((eLpNorm_sub_le one_le_two).trans
        (add_le_add le_rfl (eLpNorm_le_mul_eLpNorm_of_ae_le_mul
          (A.continuous.comp_aestronglyMeasurable (hG'.continuous.aestronglyMeasurable.sub
            (h.sub.memLp_grad _ hBU hBc).aestronglyMeasurable))
          (.of_forall fun z ↦ A.le_opNorm _) 2))))
    have e2 : eLpNorm (G n) 2 ν ≤ ENNReal.ofReal Y + eLpNorm (G n - g) 2 ν := by
      have h2 := eLpNorm_add_le (f := g) (g := G n - g) (μ := ν) one_le_two
      rw [add_sub_cancel] at h2
      exact h2.trans (add_le_add hgY le_rfl)
    rw [show f - (F n - u) = u - (F n - f) by abel, ENNReal.ofReal_add (by positivity) hδ.le,
      mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hC, two_mul,
      ENNReal.ofReal_add hY hY]
    refine (eLpNorm_sub_le one_le_two).trans ((add_le_add_left ((eLpNorm_mono_measure _
      Measure.restrict_le_self).trans (hun.trans (mul_le_mul_right (add_le_add e1 e2) _))) _).trans
        (le_trans (le_of_eq ?_) (add_le_add_right hn _)))
    ring

/-- **Affine approximation of weak solutions.** Let `T f = ∇ᵥ·S + g` in the unit ball, with the weak
velocity gradient `H` of `f`. If `S` is close to `A H` for a constant elliptic matrix `A`, and `g`
is small, then an affine function of the velocity approximates `f` on the cylinder with the radius
`θ` up to the error `C (θ² X + θ^{-𝒬} Y)`, where `X` is the size of `f` and `Y` the size of `S − A
H` and `g`. -/
theorem exists_affine_approx_of_isDivergenceSolution (d : ℕ) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ r C : ℝ, 0 < r ∧ r ≤ 1 ∧ 0 < C ∧
      ∀ A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
      (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A ξ) ξ) → ‖A‖ ≤ Lam →
      ∀ (f g : Phase d → ℝ) (H S : Phase d → EuclideanSpace ℝ (Fin d)) (X Y θ ε : ℝ),
      IsDivergenceSolution (ball 0 1) f H S g → 0 ≤ X → 0 ≤ Y →
      eLpNorm f 2 (volume.restrict (closedBall 0 (1 / 2))) ≤ ENNReal.ofReal X →
      eLpNorm (fun z ↦ S z - A (H z)) 2 (volume.restrict (closedBall 0 (1 / 2))) ≤
        ENNReal.ofReal Y →
      eLpNorm g 2 (volume.restrict (closedBall 0 (1 / 2))) ≤ ENNReal.ofReal Y →
      0 < θ → θ ≤ r → 0 < ε →
      ∃ (c : ℝ) (l : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ),
        eLpNorm (fun y ↦ f y - (c + l y.2.2)) 2 ((twoSidedKinetic d).avgMeasure 0 θ) ≤
          ENNReal.ofReal (C * (X + Y) * θ ^ 2 + C * (1 / θ) ^ (twoSidedKinetic d).dim * Y + ε) := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_comparison d hlam Lam
  obtain ⟨C₂, hC₂, h2⟩ := exists_abs_le_of_isKolmogorov d hlam Lam (R := 1 / 4) (by norm_num)
  obtain ⟨r, C₃, hr, hr1, hC₃, h3⟩ := exists_affine_approx_of_isKolmogorov d hlam Lam
    (R := 1 / 4 / 2) (by norm_num)
  obtain ⟨K, hK, hKu⟩ := exists_eLpNorm_avgMeasure_eq d one_half_pos
  refine ⟨min r (1 / 2), C₃ * C₂ * (1 + C₁) + K * C₁, by positivity, (min_le_left _ _).trans hr1,
    by positivity, fun A hlow hup f g H S X Y θ ε h hX hY hfX hSY hgY hθ hθr hε ↦ ?_⟩
  set D := (twoSidedKinetic d).dim
  set P := C₃ * C₂ * θ ^ 2 + K * (1 / θ) ^ D with hP
  have hP0 : 0 < P := by positivity
  obtain ⟨w, cw, h0, hfw⟩ := h1 A hlow hup f g H S Y (ε / P) h hY (by positivity) hSY hgY
  set N := C₁ * Y + ε / P with hN
  have hwn : (eLpNorm w 2 (volume.restrict (ball 0 (1 / 4)))).toReal ≤ X + N := by
    have hsub : ball (0 : Phase d) (1 / 4) ⊆ closedBall 0 (1 / 2) :=
      ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((eLpNorm_mono_measure _
      (Measure.restrict_mono hsub le_rfl)).trans ?_)
    rw [← sub_sub_cancel f w, ENNReal.ofReal_add hX (by positivity)]
    exact (eLpNorm_sub_le one_le_two).trans (add_le_add hfX hfw)
  have hfw' : eLpNorm (f - w) 2 ((twoSidedKinetic d).avgMeasure 0 (1 / 2)) ≤
      ENNReal.ofReal (K * N) := by
    rw [(hKu _).1, ENNReal.ofReal_mul hK.le]
    exact mul_le_mul_right ((eLpNorm_mono_measure _ (Measure.restrict_mono ((cylTwo_zero_subset_ball
      one_half_lt_one.le).trans ball_subset_closedBall) le_rfl)).trans hfw) _
  obtain ⟨l, hl⟩ := h3 A hlow hup w (C₂ * (X + N))
    ⟨cw.contDiffOn, fun z hz ↦ h0 z (ball_subset_ball (by norm_num) hz)⟩
    fun z hz ↦ (h2 A hlow hup _ cw h0 z hz).trans (mul_le_mul_of_nonneg_left hwn hC₂.le)
  have h5 := CylinderGeometry.eLpNorm_sub_avgMeasure_le_of_ae_bound (G := twoSidedKinetic d)
    (h := w) (p := fun y ↦ w 0 + l y.2.2) one_le_two hθ (hθr.trans (min_le_right _ _))
    (by positivity) (by positivity) (cw.continuous.sub (by fun_prop)).aestronglyMeasurable hfw'
    (ae_restrict_of_forall_mem ((twoSidedKinetic d).measurableSet_cyl _ _)
      (hl θ (hθr.trans (min_le_left _ _))))
  refine ⟨w 0, l, h5.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have h6 : (1 / 2 / θ) ^ D ≤ (1 / θ) ^ D := Real.rpow_le_rpow (by positivity)
    (by gcongr; norm_num) (twoSidedKinetic d).dim_nonneg
  have h7 := mul_le_mul_of_nonneg_right h6 (by positivity : 0 ≤ K * N)
  have h8 : P * (ε / P) = ε := mul_div_cancel₀ _ hP0.ne'
  have h9 : 0 ≤ K * C₁ * ((X + Y) * θ ^ 2) + C₃ * C₂ * (1 + C₁) * ((1 / θ) ^ D * Y) +
    C₃ * C₂ * (C₁ * X + Y) * θ ^ 2 := by positivity
  linarith

end EllipticRegularity.Kinetic

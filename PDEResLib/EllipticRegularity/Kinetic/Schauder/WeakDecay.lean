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
    have h1 := (norm_fst_le z).trans (mem_closedBall_zero_iff.1 h)
    rw [Real.norm_eq_abs, abs_le] at h1
    linarith
  have hn {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : Phase d → E}
      (hG : ContDiff ℝ ∞ G) : eLpNorm (fun z ↦ χ z • G z) 2 volume ≤
        eLpNorm G 2 (volume.restrict (closedBall 0 (1 / 2))) := by
    have hm : MeasurableSet (closedBall (0 : Phase d) (1 / 2)) := measurableSet_closedBall
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict hm.nullMeasurableSet]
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

/-- The `L²` average over a two-sided cylinder in terms of the norm in `L²`. -/
private theorem exists_eLpNorm_avgMeasure_le (d : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ K : ℝ, 0 < K ∧ ∀ u : Phase d → ℝ, eLpNorm u 2 ((twoSidedKinetic d).avgMeasure 0 θ) =
      ENNReal.ofReal K * eLpNorm u 2 (volume.restrict (cylTwo 0 θ)) := by
  have h0 := CylinderGeometry.measure_cyl_ne_zero (G := twoSidedKinetic d) 0 hθ
  have ht := CylinderGeometry.measure_cyl_ne_top (G := twoSidedKinetic d) 0 hθ
  have h1 : volume (cylTwo (0 : Phase d) θ) ^ (-(1 / 2 : ℝ)) ≠ ⊤ := by
    simp [ENNReal.rpow_eq_top_iff, h0, ht]
  refine ⟨_, ENNReal.toReal_pos (by simp [ENNReal.rpow_eq_zero_iff, h0, ht]) h1, fun u ↦ ?_⟩
  rw [ENNReal.ofReal_toReal h1, CylinderGeometry.eLpNorm_two_avgMeasure_eq u 0 hθ]

/-- **Affine approximation of smooth functions** by comparison with a solution without source. -/
private theorem exists_affine_approx_of_contDiff (d : ℕ) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ r C : ℝ, 0 < r ∧ r ≤ 1 ∧ 0 < C ∧
      ∀ A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
      (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A ξ) ξ) → ‖A‖ ≤ Lam →
      ∀ (w g : Phase d → ℝ) (G : Phase d → EuclideanSpace ℝ (Fin d)) (X Y : ℝ), ContDiff ℝ ∞ w →
      ContDiff ℝ ∞ g → ContDiff ℝ ∞ G → 0 ≤ X → 0 ≤ Y →
      (∀ z ∈ closedBall 0 (1 / 2), kolmogorovOp A w z = vDiv G z + g z) →
      eLpNorm w 2 (volume.restrict (closedBall 0 (1 / 2))) ≤ ENNReal.ofReal X →
      eLpNorm G 2 (volume.restrict (closedBall 0 (1 / 2))) ≤ ENNReal.ofReal Y →
      eLpNorm g 2 (volume.restrict (closedBall 0 (1 / 2))) ≤ ENNReal.ofReal Y →
      ∃ (c : ℝ) (l : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ), ∀ θ, 0 < θ → θ ≤ r →
        eLpNorm (fun y ↦ w y - (c + l y.2.2)) 2 ((twoSidedKinetic d).avgMeasure 0 θ) ≤
          ENNReal.ofReal (C * (X + Y) * θ ^ 2 + C * (1 / θ) ^ (twoSidedKinetic d).dim * Y) := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_local_solution d hlam Lam
  obtain ⟨C₂, hC₂, h2⟩ := exists_abs_le_of_isKolmogorov d hlam Lam (R := 1 / 4) (by norm_num)
  obtain ⟨r, C₃, hr, hr1, hC₃, h3⟩ := exists_affine_approx_of_isKolmogorov d hlam Lam
    (R := 1 / 4 / 2) (by norm_num)
  set D := (twoSidedKinetic d).dim
  obtain ⟨K, hK, hKu⟩ := exists_eLpNorm_avgMeasure_le d one_pos
  refine ⟨r, C₃ * (C₂ * (1 + C₁.toReal * 2)) + K * (C₁.toReal * 2), hr, hr1, by positivity,
    fun A hlow hup w g G X Y hw hg hG hX hY heq hwX hGY hgY ↦ ?_⟩
  obtain ⟨u, hu, hLu, hun⟩ := h1 A hlow hup G g hG hg
  have hsub : ball (0 : Phase d) (1 / 4) ⊆ closedBall 0 (1 / 2) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))
  have hu2 : eLpNorm u 2 volume ≤ ENNReal.ofReal (C₁.toReal * 2 * Y) := by
    refine hun.trans ((mul_le_mul_right (add_le_add hGY hgY) _).trans_eq ?_)
    rw [← ENNReal.ofReal_add hY hY, mul_assoc, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hC₁, two_mul]
  have hh : ContDiff ℝ ∞ (w - u) := hw.sub hu
  have h0 (z : Phase d) (hz : z ∈ ball 0 (1 / 4)) : kolmogorovOp A (w - u) z = 0 := by
    have e : w - u = fun y ↦ w y + -1 * u y := funext fun y ↦ by rw [Pi.sub_apply]; ring
    rw [e, kolmogorovOp_add_const_mul _ (hw.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
      (hu.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt, heq z (hsub hz), hLu z hz]
    ring
  have hL : (eLpNorm (w - u) 2 (volume.restrict (ball 0 (1 / 4)))).toReal ≤
      X + C₁.toReal * 2 * Y := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((eLpNorm_sub_le one_le_two).trans ?_)
    rw [ENNReal.ofReal_add hX (by positivity)]
    exact add_le_add ((eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)).trans hwX)
      ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans hu2)
  obtain ⟨l, hl⟩ := h3 A hlow hup (w - u) (C₂ * (X + C₁.toReal * 2 * Y))
    ⟨hh.contDiffOn, fun z hz ↦ h0 z (ball_subset_ball (by norm_num) hz)⟩
    fun z hz ↦ (h2 A hlow hup _ hh h0 z hz).trans (mul_le_mul_of_nonneg_left hL hC₂.le)
  refine ⟨(w - u) 0, l, fun θ hθ hθr ↦ ?_⟩
  have e : (fun y ↦ w y - ((w - u) 0 + l y.2.2)) =
      (fun y ↦ (w - u) y - ((w - u) 0 + l y.2.2)) + u := funext fun y ↦ by
    simp only [Pi.add_apply, Pi.sub_apply]; ring
  have h4 := CylinderGeometry.eLpNorm_avgMeasure_le_of_ae_bound (G := twoSidedKinetic d) (s := 2)
    (z := 0) hθ (hh.continuous.sub (by fun_prop :
      Continuous fun y : Phase d ↦ (w - u) 0 + l y.2.2)).aestronglyMeasurable
    (ae_restrict_of_forall_mem ((twoSidedKinetic d).measurableSet_cyl _ _) (hl θ hθr))
  have h5 := (CylinderGeometry.eLpNorm_avgMeasure_le (G := twoSidedKinetic d) one_le_two 0 hθ
    (hθr.trans hr1) u).trans (mul_le_mul_right ((hKu u).trans_le (mul_le_mul_right
      ((eLpNorm_mono_measure u Measure.restrict_le_self).trans hu2) _)) _)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)] at h5
  rw [e]
  refine (eLpNorm_add_le one_le_two).trans ((add_le_add h4 h5).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  set c := C₁.toReal * 2
  have hc : 0 ≤ c := by positivity
  have h6 : C₃ * (C₂ * (X + c * Y)) * θ ^ 2 ≤ C₃ * (C₂ * ((1 + c) * (X + Y))) * θ ^ 2 := by
    gcongr
    linarith [mul_nonneg hc hX]
  have h7 : 0 ≤ K * c * ((X + Y) * θ ^ 2) + C₃ * (C₂ * (1 + c)) * ((1 / θ) ^ D * Y) := by
    positivity
  linarith

/-- **Smooth approximation of solutions** in the half ball, for the operator with a constant
matrix `A`. -/
private theorem IsDivergenceSolution.exists_kolmogorovOp_approx {f g : Phase d → ℝ}
    {H S : Phase d → EuclideanSpace ℝ (Fin d)} (h : IsDivergenceSolution (ball 0 1) f H S g)
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (F G : Phase d → ℝ) (S' : Phase d → EuclideanSpace ℝ (Fin d)), ContDiff ℝ ∞ F ∧
      ContDiff ℝ ∞ G ∧ ContDiff ℝ ∞ S' ∧
      (∀ z ∈ closedBall 0 (1 / 2), kolmogorovOp A F z = vDiv S' z + G z) ∧
      eLpNorm (F - f) 2 (volume.restrict (closedBall 0 (1 / 2))) ≤ ENNReal.ofReal δ ∧
      eLpNorm (G - g) 2 (volume.restrict (closedBall 0 (1 / 2))) ≤ ENNReal.ofReal δ ∧
      eLpNorm (S' - fun z ↦ S z - A (H z)) 2 (volume.restrict (closedBall 0 (1 / 2))) ≤
        ENNReal.ofReal δ := by
  have hBU : closedBall (0 : Phase d) (1 / 2) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  have hBc : IsCompact (closedBall (0 : Phase d) (1 / 2)) := isCompact_closedBall _ _
  obtain ⟨F, S', G, hF, hS', hG, heq, lF, lH, lS, lG⟩ := h.exists_approx isOpen_ball hBc hBU
  have hv (n : ℕ) := A.contDiff.comp (contDiff_vGrad (hF n))
  have lS2 : Tendsto (fun n ↦ eLpNorm ((fun z ↦ S' n z - A (vGrad (F n) z)) -
      fun z ↦ S z - A (H z)) 2 (volume.restrict (closedBall 0 (1 / 2)))) atTop (𝓝 0) := by
    have lA := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ‖A‖) lH (.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at lA
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using lS.add lA) (fun _ ↦ zero_le) fun n ↦ ?_
    rw [show ((fun z ↦ S' n z - A (vGrad (F n) z)) - fun z ↦ S z - A (H z)) =
        (S' n - S) - fun z ↦ A ((vGrad (F n) - H) z) from funext fun z ↦ by
      simp only [Pi.sub_apply, map_sub]; abel]
    have hm := (contDiff_vGrad (hF n)).continuous.aestronglyMeasurable.sub
      (h.sub.memLp_grad _ hBU hBc).aestronglyMeasurable
    exact (eLpNorm_sub_le one_le_two).trans (add_le_add le_rfl
      (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (A.continuous.comp_aestronglyMeasurable hm)
        (.of_forall fun z ↦ A.le_opNorm _) 2))
  have ev {u : ℕ → ℝ≥0∞} (hu : Tendsto u atTop (𝓝 0)) : ∀ᶠ n in atTop, u n ≤ ENNReal.ofReal δ :=
    hu.eventually_le_const (ENNReal.ofReal_pos.2 hδ)
  obtain ⟨n, n1, n2, n3⟩ := ((ev lF).and ((ev lG).and (ev lS2))).exists
  refine ⟨F n, G n, fun z ↦ S' n z - A (vGrad (F n) z), hF n, hG n, (hS' n).sub (hv n),
    fun z hz ↦ ?_, n1, n2, n3⟩
  have h1 := (hS' n).differentiable (by simp) z
  have h2 : DifferentiableAt ℝ (fun z ↦ A (vGrad (F n) z)) z := (hv n).differentiable (by simp) z
  rw [kolmogorovOp_eq_transport_sub_vDiv (hF n), heq n z hz]
  simp only [vDiv, fderiv_fun_sub h1 h2, sub_apply, PiLp.sub_apply, Finset.sum_sub_distrib]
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
  obtain ⟨r, C, hr, hr1, hC, hstep⟩ := exists_affine_approx_of_contDiff d hlam Lam
  refine ⟨min r (1 / 2), C, by positivity, (min_le_left _ _).trans hr1, hC,
    fun A hlow hup f g H S X Y θ ε h hX hY hfX hSY hgY hθ hθr hε ↦ ?_⟩
  set D := (twoSidedKinetic d).dim
  have hsub : cylTwo (0 : Phase d) θ ⊆ closedBall 0 (1 / 2) := fun q ⟨h1, h2, h3⟩ ↦ by
    simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, smul_zero] at h1 h2 h3
    have hθ2 : θ ≤ 1 / 2 := hθr.trans (min_le_right _ _)
    have hθ1 : θ ≤ 1 := by linarith
    exact mem_closedBall_zero_iff.2 (norm_phase_le_iff.2
      ⟨(h1.le.trans (pow_le_of_le_one hθ.le hθ1 two_ne_zero)).trans hθ2,
        (h2.le.trans (pow_le_of_le_one hθ.le hθ1 three_ne_zero)).trans hθ2, h3.le.trans hθ2⟩)
  obtain ⟨K, hK, hKu⟩ := exists_eLpNorm_avgMeasure_le d hθ
  -- the errors of the smooth approximation
  set M := C * 2 * θ ^ 2 + C * (1 / θ) ^ D with hM
  have hM0 : 0 < M := by positivity
  set δ := ε / (M + K) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨F, G, S', hF, hG, hS', heq, n1, n2, n3⟩ := h.exists_kolmogorovOp_approx A hδ0
  have add {E : Type} [NormedAddCommGroup E] {u v : Phase d → E} {X : ℝ} (hX : 0 ≤ X)
      (hv : eLpNorm v 2 (volume.restrict (closedBall 0 (1 / 2))) ≤ ENNReal.ofReal X)
      (hu : eLpNorm (u - v) 2 (volume.restrict (closedBall 0 (1 / 2))) ≤ ENNReal.ofReal δ) :
      eLpNorm u 2 (volume.restrict (closedBall 0 (1 / 2))) ≤ ENNReal.ofReal (X + δ) := by
    rw [← add_sub_cancel v u, ENNReal.ofReal_add hX hδ0.le]
    exact (eLpNorm_add_le one_le_two).trans (add_le_add hv hu)
  obtain ⟨c, l, hcl⟩ := hstep A hlow hup F G S' (X + δ) (Y + δ) hF hG hS' (by positivity)
    (by positivity) heq (add hX hfX n1) (add hY hSY n3) (add hY hgY n2)
  refine ⟨c, l, ?_⟩
  have h1 := (hKu (F - f)).trans_le (mul_le_mul_right ((eLpNorm_mono_measure _
    (Measure.restrict_mono hsub le_rfl)).trans n1) _)
  rw [← ENNReal.ofReal_mul hK.le] at h1
  rw [show (fun y ↦ f y - (c + l y.2.2)) = (fun y ↦ F y - (c + l y.2.2)) - (F - f) from
    funext fun y ↦ by simp only [Pi.sub_apply]; ring]
  refine (eLpNorm_sub_le one_le_two).trans ((add_le_add (hcl θ hθ (hθr.trans (min_le_left _ _)))
    h1).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have h2 : (M + K) * δ = ε := by rw [hδ]; field_simp
  linear_combination h2 + δ * hM

end EllipticRegularity.Kinetic

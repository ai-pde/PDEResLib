import PDEResLib.EllipticRegularity.Elliptic.Boundary.FlatEstimate
import PDEResLib.EllipticRegularity.Elliptic.Boundary.QuadraticApprox
import PDEResLib.EllipticRegularity.Elliptic.Schauder.SecondOrder
import PDEResLib.EllipticRegularity.Foundations.Mechanisms.WeightedAbsorption

/-!
# The `C^{2,α}` estimate up to a flat boundary

Let `u ∈ C²(B_R(x₀) ∩ H)` solve `tr(A D²u) + b·∇u + c u = f` in `B_R(x₀) ∩ H`, where `H` is a
half-space, with zero boundary values on `B_R(x₀) ∩ ∂H` and Hölder continuous coefficients and data.
If `D²u` is bounded, then the second derivatives are Hölder continuous in `B_{R/2}(x₀) ∩ H`, with
bounds by the maximum of `|u|` and the Hölder norm of `f`. The bound of `D²u` which is assumed does
not enter the estimates.

The matrix is frozen at each point of `B_R(x₀) ∩ H`, and the solution is approximated by polynomials
of degree two, uniformly up to `∂H`. The terms with `|D²u|` are absorbed with a weight which
vanishes on the curved part of the boundary only.

## Main results

* `norm_fderiv_le_of_closedBall_subset`: interpolation of the gradient on convex sets.
* `exists_local_hessian_estimate_halfSpace`: the estimate at one point.
* `exists_hessian_absorption_halfSpace`: the bound of `D²u` at one point with a small multiple of
  its supremum.
* `exists_hessian_holder_estimate_halfSpace`: the **`C^{2,α}` estimate up to a flat boundary**.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer,
  2001, Chapter 6.
-/

open MeasureTheory TopologicalSpace Set Filter Metric
open scoped ENNReal NNReal

noncomputable section

namespace EllipticRegularity

open PDEResLib

variable {d : ℕ+}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

/-- **Interpolation of the gradient on a convex set** `V`: if `V` contains a ball of radius `h` with
the center at a distance `≤ t` of `x`, then `|∇u(x)| ≤ 2S/h + K (h + t)`, where `|u| ≤ S` and
`|D²u| ≤ K` on `V`. -/
theorem norm_fderiv_le_of_closedBall_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} (hV : Convex ℝ V) {u : E → ℝ} {x m : E} {h t S K : ℝ} (hh : 0 < h)
    (hm : closedBall m h ⊆ V) (hx : x ∈ V) (hxm : ‖x - m‖ ≤ t)
    (hd : ∀ y ∈ V, DifferentiableAt ℝ u y) (hd2 : ∀ y ∈ V, DifferentiableAt ℝ (fderiv ℝ u) y)
    (hS : ∀ y ∈ V, |u y| ≤ S) (hK : ∀ y ∈ V, ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ K) :
    ‖fderiv ℝ u x‖ ≤ 2 * S / h + K * (h + t) := by
  have hK0 : 0 ≤ K := (norm_nonneg (fderiv ℝ (fderiv ℝ u) x)).trans (hK x hx)
  have h1 := norm_fderiv_le_of_norm_fderiv_fderiv_le hh (fun y hy ↦ hd y (hm hy))
    (fun y hy ↦ hd2 y (hm hy)) (fun y hy ↦ hS y (hm hy)) fun y hy ↦ hK y (hm hy)
  have h2 := hV.norm_image_sub_le_of_norm_fderiv_le hd2 hK (hm (mem_closedBall_self hh.le)) hx
  have h3 := norm_sub_norm_le (fderiv ℝ u x) (fderiv ℝ u m)
  have h4 : K * ‖x - m‖ ≤ K * t := by gcongr
  linarith

/-- The convex sets `B̄_r(z) ∩ H`. -/
theorem convex_closedBall_inter_halfSpace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    (z : E) (r : ℝ) (ℓ : E →L[ℝ] ℝ) (c : ℝ) : Convex ℝ (closedBall z r ∩ (halfSpace ℓ c : Set E)) :=
  (convex_closedBall z r).inter (convex_halfSpace_gt ℓ.isLinear c)

/-- The interpolation of the gradient on `B_r(x) ∩ H`. -/
theorem norm_fderiv_le_halfSpace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ℓ : E →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) {c : ℝ} {u : E → ℝ} {x : E} {t S K : ℝ}
    (ht : 0 < t) (hx : c < ℓ x)
    (hd : ∀ y ∈ closedBall x t ∩ halfSpace ℓ c, DifferentiableAt ℝ u y)
    (hd2 : ∀ y ∈ closedBall x t ∩ halfSpace ℓ c, DifferentiableAt ℝ (fderiv ℝ u) y)
    (hS : ∀ y ∈ closedBall x t ∩ halfSpace ℓ c, |u y| ≤ S)
    (hK : ∀ y ∈ closedBall x t ∩ halfSpace ℓ c, ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ K) :
    ‖fderiv ℝ u x‖ ≤ 8 * S / t + 2 * K * t := by
  have hxV : x ∈ closedBall x t ∩ halfSpace ℓ c := ⟨mem_closedBall_self ht.le, hx⟩
  have hK0 : 0 ≤ K := (norm_nonneg (fderiv ℝ (fderiv ℝ u) x)).trans (hK x hxV)
  obtain ⟨m, hm⟩ := hasInteriorBalls_halfSpace hℓ c t (S := halfSpace ℓ c) Subset.rfl x hx t ht
    le_rfl
  have h1 : closedBall m (t / 4) ⊆ ball m (1 / 2 * t) := closedBall_subset_ball (by linarith)
  have hmx : ‖x - m‖ ≤ t := by
    rw [norm_sub_rev]
    exact (mem_ball_iff_norm.1 (hm (mem_ball_self (by positivity))).1).le
  refine (norm_fderiv_le_of_closedBall_subset (convex_closedBall_inter_halfSpace x t ℓ c)
    (by positivity : 0 < t / 4) (h1.trans (hm.trans (inter_subset_inter_left _
      ball_subset_closedBall))) hxV hmx hd hd2 hS hK).trans ?_
  have h2 : 2 * S / (t / 4) = 8 * S / t := by field_simp; ring
  have h3 : 0 ≤ K * t := by positivity
  rw [h2]
  linarith

/-- The square mean over `B_r(z) ∩ W` of a function which is bounded there. -/
theorem eLpNorm_avgMeasure_restrict_le (W : Opens (𝔼 d)) {z : 𝔼 d} {r S : ℝ} (hr : 0 < r)
    {u : (𝔼 d) → ℝ} (hu : ContinuousOn u (ball z r ∩ W)) (hS : ∀ y ∈ ball z r ∩ W, |u y| ≤ S) :
    eLpNorm u 2 (((euclidean d).avgMeasure z r).restrict W) ≤ ENNReal.ofReal S := by
  have := CylinderGeometry.isProbabilityMeasure_avgMeasure (G := euclidean d) z hr
  have hm : MeasurableSet (ball z r ∩ W) := measurableSet_ball.inter W.isOpen.measurableSet
  have hμ : ((euclidean d).avgMeasure z r).restrict W =
      (volume (ball z r))⁻¹ • volume.restrict (ball z r ∩ W) := by
    change ((volume (ball z r))⁻¹ • volume.restrict (ball z r)).restrict W = _
    rw [Measure.restrict_smul, Measure.restrict_restrict W.isOpen.measurableSet, inter_comm]
  have hum : AEStronglyMeasurable u (((euclidean d).avgMeasure z r).restrict W) := by
    rw [hμ]
    exact (hu.aestronglyMeasurable hm).smul_measure _
  refine (eLpNorm_le_of_ae_bound (C := S) hum ?_).trans ?_
  · rw [hμ]
    refine Measure.ae_smul_measure ?_ _
    filter_upwards [ae_restrict_mem hm] with y hy using hS y hy
  · refine mul_le_of_le_one_left' (ENNReal.rpow_le_one ?_ (by positivity))
    exact (measure_mono (subset_univ _)).trans ((Measure.restrict_apply_le _ _).trans prob_le_one)

/-- **The estimate at one point** in a half-space. Let `|u| ≤ S`, `R |∇u| ≤ P₁` and `R² |D²u| ≤ P₂`
on `B̄_{σR}(z) ∩ H`, `σ ≤ 1`, and let `u` have zero boundary values. Then the Taylor polynomial of
degree two at `z` approximates `u` with an averaged error of the order `2 + α`. The size `Q`
contains `P₂` only with the factor `σ^{2+α}`. -/
theorem exists_local_hessian_estimate_halfSpace (d : ℕ+) {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ σ₀ C : ℝ, 0 < σ₀ ∧ σ₀ ≤ 1 ∧ 0 < C ∧ ∀ (U : Set (𝔼 d)) (z : 𝔼 d) (R σ κ Φ S P₁ P₂ : ℝ)
      (ℓ : (𝔼 d) →L[ℝ] ℝ) (a : ℝ) (A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (b : (𝔼 d) → 𝔼 d)
      (c f u : (𝔼 d) → ℝ), IsOpen U → closedBall z (σ * R) ∩ halfSpace ℓ a ⊆ U → ℓ ≠ 0 → a < ℓ z →
      0 < R → 0 < σ → σ ≤ 1 → 0 ≤ κ →
      IsSchauderCoeff (closedBall z (σ * R) ∩ halfSpace ℓ a) α lam Lam κ R A b c →
      (∀ ξ η, inner ℝ (A z ξ) η = inner ℝ ξ (A z η)) → ContDiffOn ℝ 2 u U →
      MemWkp volume ⟨ball z (σ * R), isOpen_ball⟩ 2 1 ((halfSpace ℓ a : Set (𝔼 d)).indicator u) →
      (∀ x ∈ closedBall z (σ * R) ∩ halfSpace ℓ a, hessianTrace (A x) (fderiv ℝ (fderiv ℝ u) x) +
        fderiv ℝ u x (b x) + c x * u x = f x) →
      (∀ x ∈ closedBall z (σ * R) ∩ halfSpace ℓ a, R ^ 2 * |f x| ≤ Φ) →
      (∀ x ∈ closedBall z (σ * R) ∩ halfSpace ℓ a, ∀ y ∈ closedBall z (σ * R) ∩ halfSpace ℓ a,
        R ^ 2 * |f x - f y| ≤ Φ * (‖x - y‖ / R) ^ α) →
      (∀ x ∈ closedBall z (σ * R) ∩ halfSpace ℓ a, |u x| ≤ S) →
      (∀ x ∈ closedBall z (σ * R) ∩ halfSpace ℓ a, R * ‖fderiv ℝ u x‖ ≤ P₁) →
      (∀ x ∈ closedBall z (σ * R) ∩ halfSpace ℓ a, R ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ P₂) →
      σ ^ 2 * (R ^ 2 * ‖fderiv ℝ (fderiv ℝ u) z‖) ≤ C * (S + σ ^ 2 * (2 * Φ + 3 * κ * P₁ +
        2 * κ * S) + σ ^ (2 + α) * ((d + 1) * κ * P₂)) ∧
      ∀ r, 0 < r → r ≤ σ₀ * (σ * R) →
        eLpNorm (u - quadPoly z (u z) (fderiv ℝ u z) (fderiv ℝ (fderiv ℝ u) z)) 2
          (((euclidean d).avgMeasure z r).restrict (halfSpace ℓ a)) ≤
            ENNReal.ofReal (C * (S + σ ^ 2 * (2 * Φ + 3 * κ * P₁ + 2 * κ * S) +
              σ ^ (2 + α) * ((d + 1) * κ * P₂)) * (r / (σ * R)) ^ (2 + α)) := by
  obtain ⟨σ₀, C₁, hσ₀, hσ₀1, hC₁, happ⟩ := exists_quadratic_approx_halfSpace d hα hα1 hlam Lam
  obtain ⟨K, hK, hcoeff⟩ := exists_quadratic_coeff_le_within (d : ℕ) one_le_two one_half_pos
    one_half_lt_one.le
  refine ⟨σ₀, C₁ + 1 / σ₀ ^ 2 * (K * (1 + C₁)), hσ₀, hσ₀1, by positivity,
    fun U z R σ κ Φ S P₁ P₂ ℓ a A b c f u hU hsub hℓ hz hR hσ hσ1 hκ hco hsym hu hu0 heq hf0 hf h0
      h1 h2 ↦ ?_⟩
  set ρ := σ * R with hρ
  have hρ0 : 0 < ρ := by positivity
  set H : Set (𝔼 d) := ((halfSpace ℓ a : Opens (𝔼 d)) : Set (𝔼 d)) with hH
  have hHo : IsOpen H := (halfSpace ℓ a).isOpen
  set V := closedBall z ρ ∩ H with hV
  have hzV : z ∈ V := ⟨mem_closedBall_self hρ0.le, hz⟩
  have hbV : ball z ρ ∩ H ⊆ V := inter_subset_inter_left _ ball_subset_closedBall
  have hbU : ball z ρ ∩ H ⊆ U := hbV.trans hsub
  have hbm : MeasurableSet (ball z ρ ∩ H) := measurableSet_ball.inter hHo.measurableSet
  have hS : 0 ≤ S := (abs_nonneg _).trans (h0 z hzV)
  have hΦ : 0 ≤ Φ := (by positivity : (0 : ℝ) ≤ R ^ 2 * |f z|).trans (hf0 z hzV)
  have hP₁ : 0 ≤ P₁ := (by positivity : (0 : ℝ) ≤ R * ‖fderiv ℝ u z‖).trans (h1 z hzV)
  have hP₂ : 0 ≤ P₂ :=
    (by positivity : (0 : ℝ) ≤ R ^ 2 * ‖fderiv ℝ (fderiv ℝ u) z‖).trans (h2 z hzV)
  set Q := S + σ ^ 2 * (2 * Φ + 3 * κ * P₁ + 2 * κ * S) + σ ^ (2 + α) * ((d + 1) * κ * P₂) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hSQ : S ≤ Q := by
    rw [hQ, add_assoc]
    exact le_add_of_nonneg_right (by positivity)
  set G := fun x ↦ hessianTrace (A z) (fderiv ℝ (fderiv ℝ u) x) with hG
  obtain ⟨hosc, hN⟩ := frozen_data_le hU (convex_closedBall_inter_halfSpace z ρ ℓ a) hsub hα.le
    hα1.le hR hκ hσ hσ1 hco hu heq hf0 hf h0 h1 h2 hzV inter_subset_left
  set M' := Φ + 2 * κ * P₁ + κ * S + (d + 1) * κ * P₂ with hM'
  have hum : MemWkp volume (⟨ball z ρ, isOpen_ball⟩ ⊓ halfSpace ℓ a) 2 1 u := by
    refine (hu0.mono_set (Ω' := ⟨ball z ρ, isOpen_ball⟩ ⊓ halfSpace ℓ a)
      inter_subset_left).congr_ae ?_
    exact (ae_restrict_iff' hbm).2 (ae_of_all _ fun x hx ↦ indicator_of_mem hx.2 u)
  have hsol : IsWeakSolution (⟨ball z ρ, isOpen_ball⟩ ⊓ halfSpace ℓ a) (fun _ ↦ A z) 0
      (fun x ↦ -G x) 0 u := isWeakSolution_of_contDiffOn (A z) (hu.mono hbU) hum
  have hGm : AEStronglyMeasurable (fun x ↦ -G x) (volume.restrict (ball z ρ ∩ H)) :=
    ((continuousOn_hessianTrace (A z) hU hu).mono hbU).neg.aestronglyMeasurable hbm
  have huX : ∀ r, 0 < r → r ≤ ρ →
      eLpNorm u 2 (((euclidean d).avgMeasure z r).restrict H) ≤ ENNReal.ofReal S := by
    intro r hr hrρ
    have hrs : ball z r ∩ H ⊆ ball z ρ ∩ H := inter_subset_inter_left _ (ball_subset_ball hrρ)
    exact eLpNorm_avgMeasure_restrict_le (halfSpace ℓ a) hr
      (hu.continuousOn.mono (hrs.trans hbU)) fun y hy ↦ h0 y (hbV (hrs hy))
  obtain ⟨c₀, l₀, B₀, hB₀, hp⟩ := happ z ρ (σ ^ α * M' / R ^ 2) S ℓ a (A z) (fun x ↦ -G x) u hρ0
    (by positivity) hS hℓ hz (hco.lower z hzV) (hco.upper z hzV) hsym hsol hu0 hGm
    (fun x hx ↦ hosc x (hbV hx)) (huX ρ hρ0 le_rfl)
  have hp' : ∀ r, 0 < r → r ≤ σ₀ * ρ → eLpNorm (u - quadPoly z c₀ l₀ B₀) 2
      (((euclidean d).avgMeasure z r).restrict H) ≤ ENNReal.ofReal (C₁ * Q * (r / ρ) ^ (2 + α)) :=
    fun r hr hrρ ↦ (hp r hr hrρ).trans (ENNReal.ofReal_le_ofReal (by gcongr))
  have hρ₀ : 0 < σ₀ * ρ := by positivity
  have hρ₀ρ : σ₀ * ρ ≤ ρ := mul_le_of_le_one_left hρ0.le hσ₀1
  obtain ⟨hc₀, hl₀, hBz⟩ := quadPoly_eq_taylor_of_approx_within one_le_two hα (hU.inter hHo)
    inter_subset_right (hu.mono inter_subset_left) ⟨hsub hzV, hz⟩ hρ₀
    (M := C₁ * Q * σ₀ ^ (2 + α)) (by positivity) hB₀ fun r hr hrρ ↦ (hp' r hr hrρ).trans_eq (by
      rw [mul_assoc (C₁ * Q), ← Real.mul_rpow hσ₀.le (by positivity)]
      congr 3
      field_simp)
  constructor
  · have h3 := hcoeff H H (σ₀ * ρ) (hasInteriorBalls_halfSpace hℓ a _ Subset.rfl) z hz (σ₀ * ρ) c₀
      l₀ B₀ hρ₀ le_rfl hB₀
    have h4 : quadPoly z c₀ l₀ B₀ = u - (u - quadPoly z c₀ l₀ B₀) := by rw [sub_sub_cancel]
    have h5 : eLpNorm (u - quadPoly z c₀ l₀ B₀) 2
        (((euclidean d).avgMeasure z (σ₀ * ρ)).restrict H) ≤ ENNReal.ofReal (C₁ * Q) := by
      refine (hp' (σ₀ * ρ) hρ₀ le_rfl).trans (ENNReal.ofReal_le_ofReal ?_)
      refine mul_le_of_le_one_right (by positivity) (Real.rpow_le_one (by positivity) ?_
        (by positivity))
      exact (div_le_one hρ0).2 hρ₀ρ
    rw [h4] at h3
    have h6 := h3.trans (mul_le_mul_right ((eLpNorm_sub_le one_le_two).trans
      (add_le_add (huX _ hρ₀ hρ₀ρ) h5)) _)
    rw [← ENNReal.ofReal_add hS (by positivity), ← ENNReal.ofReal_mul hK.le,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h6
    have h7 : (σ₀ * ρ) ^ 2 * ‖B₀‖ ≤ _ := ((le_max_right _ _).trans (le_max_right _ _)).trans h6
    rw [← hBz]
    calc σ ^ 2 * (R ^ 2 * ‖B₀‖) = 1 / σ₀ ^ 2 * ((σ₀ * ρ) ^ 2 * ‖B₀‖) := by
          rw [hρ]
          field_simp
      _ ≤ 1 / σ₀ ^ 2 * (K * (S + C₁ * Q)) := by gcongr
      _ ≤ 1 / σ₀ ^ 2 * (K * (Q + C₁ * Q)) + C₁ * Q := by
          have : 1 / σ₀ ^ 2 * (K * (S + C₁ * Q)) ≤ 1 / σ₀ ^ 2 * (K * (Q + C₁ * Q)) := by gcongr
          exact this.trans (le_add_of_nonneg_right (by positivity))
      _ = _ := by ring
  · intro r hr hrρ
    rw [← hc₀, ← hl₀, ← hBz]
    refine (hp' r hr hrρ).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
    exact le_add_of_nonneg_right (by positivity)

/-- **The absorption estimate.** For every `θ > 0` there is a constant `C` such that
`R² |D²u(z)| ≤ C (S + Φ) + θ R² sup |D²u|`, where the supremum is over `B̄_R(z) ∩ H`, for solutions
with zero boundary values and `|u| ≤ S`. -/
theorem exists_hessian_absorption_halfSpace (d : ℕ+) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {lam : ℝ}
    (hlam : 0 < lam) (Lam : ℝ) {κ θ : ℝ} (hκ : 0 ≤ κ) (hθ : 0 < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set (𝔼 d)) (z : 𝔼 d) (R Φ S P : ℝ) (ℓ : (𝔼 d) →L[ℝ] ℝ) (a : ℝ)
      (A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (b : (𝔼 d) → 𝔼 d) (c f u : (𝔼 d) → ℝ), IsOpen U →
      closedBall z R ∩ halfSpace ℓ a ⊆ U → ℓ ≠ 0 → a < ℓ z → 0 < R →
      IsSchauderCoeff (closedBall z R ∩ halfSpace ℓ a) α lam Lam κ R A b c →
      (∀ ξ η, inner ℝ (A z ξ) η = inner ℝ ξ (A z η)) → ContDiffOn ℝ 2 u U →
      MemWkp volume ⟨ball z R, isOpen_ball⟩ 2 1 ((halfSpace ℓ a : Set (𝔼 d)).indicator u) →
      (∀ x ∈ closedBall z R ∩ halfSpace ℓ a, hessianTrace (A x) (fderiv ℝ (fderiv ℝ u) x) +
        fderiv ℝ u x (b x) + c x * u x = f x) →
      (∀ x ∈ closedBall z R ∩ halfSpace ℓ a, R ^ 2 * |f x| ≤ Φ) →
      (∀ x ∈ closedBall z R ∩ halfSpace ℓ a, ∀ y ∈ closedBall z R ∩ halfSpace ℓ a,
        R ^ 2 * |f x - f y| ≤ Φ * (‖x - y‖ / R) ^ α) →
      (∀ x ∈ closedBall z R ∩ halfSpace ℓ a, |u x| ≤ S) →
      (∀ x ∈ closedBall z R ∩ halfSpace ℓ a, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ P) →
      R ^ 2 * ‖fderiv ℝ (fderiv ℝ u) z‖ ≤ C * (S + Φ) + θ * (R ^ 2 * P) := by
  obtain ⟨σ₀, C₁, hσ₀, hσ₀1, hC₁, hloc⟩ :=
    exists_local_hessian_estimate_halfSpace d hα hα1 hlam Lam
  obtain ⟨σ, hσ, hσ4, hσκ⟩ := exists_mul_rpow_le (a := C₁ * ((d + 1) * κ) / θ) hα (by positivity)
  obtain ⟨τ, hτ, hτ4, hτκ⟩ := exists_mul_rpow_le (a := 6 * κ * C₁ / θ) one_pos (by positivity)
  rw [Real.rpow_one] at hτκ
  refine ⟨C₁ * (1 / σ ^ 2 + 2 + 24 * κ / τ + 2 * κ), by positivity,
    fun U z R Φ S P ℓ a A b c f u hU hsub hℓ hz hR hco hsym hu hu0 heq hf0 hf h0 h2 ↦ ?_⟩
  set H : Set (𝔼 d) := ((halfSpace ℓ a : Opens (𝔼 d)) : Set (𝔼 d)) with hH
  have hzV : z ∈ closedBall z R ∩ H := ⟨mem_closedBall_self hR.le, hz⟩
  have hS : 0 ≤ S := (abs_nonneg _).trans (h0 z hzV)
  have hΦ : 0 ≤ Φ := (by positivity : (0 : ℝ) ≤ R ^ 2 * |f z|).trans (hf0 z hzV)
  have hP : 0 ≤ P := (norm_nonneg (fderiv ℝ (fderiv ℝ u) z)).trans (h2 z hzV)
  have hσR : σ * R ≤ R := mul_le_of_le_one_left hR.le (by linarith)
  have hV : closedBall z (σ * R) ∩ H ⊆ closedBall z R ∩ H :=
    inter_subset_inter_left _ (closedBall_subset_closedBall hσR)
  have hd : ∀ y ∈ closedBall z R ∩ H, DifferentiableAt ℝ u y ∧ DifferentiableAt ℝ (fderiv ℝ u) y :=
    fun y hy ↦ by
      have h1 := hu.contDiffAt (hU.mem_nhds (hsub hy))
      exact ⟨h1.differentiableAt two_ne_zero,
        (h1.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero⟩
  have hG : ∀ y ∈ closedBall z (σ * R) ∩ H,
      R * ‖fderiv ℝ u y‖ ≤ 8 * S / τ + 2 * τ * (R ^ 2 * P) := fun y hy ↦ by
    have h1 : closedBall y (τ * R) ∩ H ⊆ closedBall z R ∩ H :=
      inter_subset_inter_left _ (closedBall_subset_closedBall' (by
        have h3 : τ * R ≤ 1 / 4 * R := by gcongr
        have h4 : σ * R ≤ 1 / 4 * R := by gcongr
        linarith [mem_closedBall.1 hy.1]))
    have h3 := norm_fderiv_le_halfSpace hℓ (by positivity : 0 < τ * R) hy.2
      (fun w hw ↦ (hd w (h1 hw)).1) (fun w hw ↦ (hd w (h1 hw)).2) (fun w hw ↦ h0 w (h1 hw))
      fun w hw ↦ h2 w (h1 hw)
    calc R * ‖fderiv ℝ u y‖ ≤ R * (8 * S / (τ * R) + 2 * P * (τ * R)) := by gcongr
      _ = _ := by field_simp
  have hest := (hloc U z R σ κ Φ S (8 * S / τ + 2 * τ * (R ^ 2 * P)) (R ^ 2 * P) ℓ a A b c f u hU
    (hV.trans hsub) hℓ hz hR hσ (by linarith) hκ (hco.mono hα.le hκ hV hR le_rfl) hsym hu
    (hu0.mono_set (ball_subset_ball hσR)) (fun x hx ↦ heq x (hV hx)) (fun x hx ↦ hf0 x (hV hx))
    (fun x hx y hy ↦ hf x (hV hx) y (hV hy)) (fun x hx ↦ h0 x (hV hx)) hG
    fun x hx ↦ mul_le_mul_of_nonneg_left (h2 x (hV hx)) (by positivity)).1
  set P₂ := R ^ 2 * P with hP₂
  have hP₂0 : 0 ≤ P₂ := by positivity
  have h1 : σ ^ (2 + α) = σ ^ 2 * σ ^ α := by rw [Real.rpow_add hσ, Real.rpow_two]
  have h3 : R ^ 2 * ‖fderiv ℝ (fderiv ℝ u) z‖ ≤ C₁ * (S / σ ^ 2 + 2 * Φ + 24 * κ / τ * S +
      2 * κ * S) + 6 * κ * C₁ * τ * P₂ + C₁ * ((d + 1) * κ) * σ ^ α * P₂ := by
    refine le_of_mul_le_mul_left (hest.trans_eq ?_) (by positivity : 0 < σ ^ 2)
    rw [h1]
    field_simp
    ring
  have h4 : 6 * κ * C₁ * τ * P₂ ≤ 1 / 4 * θ * P₂ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hθ] at hτκ
    gcongr
  have h5 : C₁ * ((d + 1) * κ) * σ ^ α * P₂ ≤ 1 / 4 * θ * P₂ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hθ] at hσκ
    gcongr
  have h6 : C₁ * (S / σ ^ 2 + 2 * Φ + 24 * κ / τ * S + 2 * κ * S) ≤
      C₁ * (1 / σ ^ 2 + 2 + 24 * κ / τ + 2 * κ) * (S + Φ) := by
    rw [mul_assoc C₁ _ (S + Φ)]
    refine mul_le_mul_of_nonneg_left ?_ hC₁.le
    have h7 : 0 ≤ 1 / σ ^ 2 * Φ + 2 * S + 24 * κ / τ * Φ + 2 * κ * Φ := by positivity
    calc S / σ ^ 2 + 2 * Φ + 24 * κ / τ * S + 2 * κ * S ≤ S / σ ^ 2 + 2 * Φ + 24 * κ / τ * S +
          2 * κ * S + (1 / σ ^ 2 * Φ + 2 * S + 24 * κ / τ * Φ + 2 * κ * Φ) :=
          le_add_of_nonneg_right h7
      _ = _ := by ring
  have h8 : 0 ≤ θ * P₂ := by positivity
  linarith

/-- **The bound of the second derivatives up to a flat boundary.** The assumed bound `K` of `D²u`
does not enter the estimate. -/
theorem exists_hessian_bound_halfSpace (d : ℕ+) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {lam : ℝ}
    (hlam : 0 < lam) (Lam : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : 𝔼 d) (R Φ S K : ℝ) (ℓ : (𝔼 d) →L[ℝ] ℝ) (a : ℝ)
      (A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (b : (𝔼 d) → 𝔼 d) (c f u : (𝔼 d) → ℝ), 0 < R → ℓ ≠ 0 →
      IsSchauderCoeff (ball x₀ R ∩ halfSpace ℓ a) α lam Lam κ R A b c →
      (∀ x ∈ ball x₀ R ∩ halfSpace ℓ a, ∀ ξ η, inner ℝ (A x ξ) η = inner ℝ ξ (A x η)) →
      ContDiffOn ℝ 2 u (ball x₀ R ∩ halfSpace ℓ a) →
      (∀ x ∈ ball x₀ R ∩ halfSpace ℓ a, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ K) →
      MemWkp volume ⟨ball x₀ R, isOpen_ball⟩ 2 1 ((halfSpace ℓ a : Set (𝔼 d)).indicator u) →
      (∀ x ∈ ball x₀ R ∩ halfSpace ℓ a, hessianTrace (A x) (fderiv ℝ (fderiv ℝ u) x) +
        fderiv ℝ u x (b x) + c x * u x = f x) →
      (∀ x ∈ ball x₀ R ∩ halfSpace ℓ a, R ^ 2 * |f x| ≤ Φ) →
      (∀ x ∈ ball x₀ R ∩ halfSpace ℓ a, ∀ y ∈ ball x₀ R ∩ halfSpace ℓ a,
        R ^ 2 * |f x - f y| ≤ Φ * (‖x - y‖ / R) ^ α) →
      (∀ x ∈ ball x₀ R ∩ halfSpace ℓ a, |u x| ≤ S) →
      ∀ x ∈ ball x₀ R ∩ halfSpace ℓ a,
        (R - dist x x₀) ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ C * (S + Φ) := by
  obtain ⟨C₁, hC₁, habs⟩ := exists_hessian_absorption_halfSpace d hα hα1 hlam Lam hκ
    (θ := (1 / 2) ^ (2 + 1)) (by positivity)
  refine ⟨2 ^ (2 + 1) * C₁, by positivity,
    fun x₀ R Φ S K ℓ a A b c f u hR hℓ hco hsym hu hK hu0 heq hf0 hf h0 ↦ ?_⟩
  have hopen : IsOpen (ball x₀ R ∩ (halfSpace ℓ a : Set (𝔼 d))) :=
    isOpen_ball.inter (halfSpace ℓ a).isOpen
  have h1 := le_of_local_absorption (Ω := (halfSpace ℓ a : Set (𝔼 d))) (x₀ := x₀) (R := R)
    (a := C₁ * (S + Φ)) (k := 2) (g := fun x ↦ ‖fderiv ℝ (fderiv ℝ u) x‖)
    (fun x _ ↦ ContinuousLinearMap.opNorm_nonneg (fderiv ℝ (fderiv ℝ u) x)) hK
    fun z hz δ M hδ hδR hM ↦ by
      have hzR := mem_ball.1 hz.1
      have hz0 : (0 : ℝ) ≤ dist z x₀ := dist_nonneg
      have hδ' : δ ≤ R := by linarith
      have hsub : closedBall z δ ∩ (halfSpace ℓ a : Set (𝔼 d)) ⊆ ball x₀ R ∩ halfSpace ℓ a :=
        inter_subset_inter_left _ fun y hy ↦ by
          have h2 := dist_triangle y z x₀
          have h3 := mem_closedBall.1 hy
          exact mem_ball.2 (by linarith)
      have hΦ : 0 ≤ Φ := (by positivity : (0 : ℝ) ≤ R ^ 2 * |f z|).trans (hf0 z hz)
      exact habs _ z δ Φ S M ℓ a A b c f u hopen hsub hℓ hz.2 hδ (hco.mono hα.le hκ hsub hδ hδ')
        (hsym z hz) hu (hu0.mono_set (ball_subset_ball' (by linarith)))
        (fun x hx ↦ heq x (hsub hx)) (fun x hx ↦ le_trans (by gcongr) (hf0 x (hsub hx)))
        (fun x hx y hy ↦ le_trans (by gcongr) ((hf x (hsub hx) y (hsub hy)).trans (by gcongr)))
        (fun x hx ↦ h0 x (hsub hx)) hM
  intro x hx
  rw [mul_assoc]
  exact h1 x hx

/-- **`C^{2,α}` estimate up to a flat boundary.** Let `u ∈ C²` solve `tr(A D²u) + b·∇u + c u = f` in
`B_R(x₀) ∩ H`, where the coefficients are elliptic and Hölder continuous with the exponent
`α ∈ (0, 1)` and `A` is symmetric. Suppose that `D²u` is bounded, that the extension of `u` by zero
is in `H¹(B_R(x₀))`, and that `|u| ≤ S`, `R² |f| ≤ Φ` and `R² |f(x) − f(y)| ≤ Φ (|x − y|/R)^α`.
Then in `B_{R/2}(x₀) ∩ H`

`R |∇u| ≤ C (S + Φ)`, `R² |D²u| ≤ C (S + Φ)`, `R² |D²u(x) − D²u(y)| ≤ C (S + Φ) (|x − y|/R)^α`.

The constant depends only on `d`, `α`, the ellipticity constants and the bound `κ` of the
coefficients, and not on the bound `K` of `D²u`. -/
theorem exists_hessian_holder_estimate_halfSpace (d : ℕ+) {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : 𝔼 d) (R Φ S K : ℝ) (ℓ : (𝔼 d) →L[ℝ] ℝ) (a : ℝ)
      (A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (b : (𝔼 d) → 𝔼 d) (c f u : (𝔼 d) → ℝ), 0 < R → ℓ ≠ 0 →
      0 ≤ S → 0 ≤ Φ → IsSchauderCoeff (ball x₀ R ∩ halfSpace ℓ a) α lam Lam κ R A b c →
      (∀ x ∈ ball x₀ R ∩ halfSpace ℓ a, ∀ ξ η, inner ℝ (A x ξ) η = inner ℝ ξ (A x η)) →
      ContDiffOn ℝ 2 u (ball x₀ R ∩ halfSpace ℓ a) →
      (∀ x ∈ ball x₀ R ∩ halfSpace ℓ a, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ K) →
      MemWkp volume ⟨ball x₀ R, isOpen_ball⟩ 2 1 ((halfSpace ℓ a : Set (𝔼 d)).indicator u) →
      (∀ x ∈ ball x₀ R ∩ halfSpace ℓ a, hessianTrace (A x) (fderiv ℝ (fderiv ℝ u) x) +
        fderiv ℝ u x (b x) + c x * u x = f x) →
      (∀ x ∈ ball x₀ R ∩ halfSpace ℓ a, R ^ 2 * |f x| ≤ Φ) →
      (∀ x ∈ ball x₀ R ∩ halfSpace ℓ a, ∀ y ∈ ball x₀ R ∩ halfSpace ℓ a,
        R ^ 2 * |f x - f y| ≤ Φ * (‖x - y‖ / R) ^ α) →
      (∀ x ∈ ball x₀ R ∩ halfSpace ℓ a, |u x| ≤ S) →
      (∀ x ∈ ball x₀ (R / 2) ∩ halfSpace ℓ a, R * ‖fderiv ℝ u x‖ ≤ C * (S + Φ)) ∧
      (∀ x ∈ ball x₀ (R / 2) ∩ halfSpace ℓ a,
        R ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ C * (S + Φ)) ∧
      ∀ x ∈ ball x₀ (R / 2) ∩ halfSpace ℓ a, ∀ y ∈ ball x₀ (R / 2) ∩ halfSpace ℓ a,
        R ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
          C * (S + Φ) * (‖x - y‖ / R) ^ α := by
  obtain ⟨σ₀, C₁, hσ₀, hσ₀1, hC₁, hloc⟩ :=
    exists_local_hessian_estimate_halfSpace d hα hα1 hlam Lam
  obtain ⟨C₂, hC₂, hbd⟩ := exists_hessian_bound_halfSpace d hα hα1 hlam Lam hκ
  obtain ⟨C₃, hC₃, hcomp⟩ := exists_hessian_sub_le_of_approx_within (d : ℕ) one_le_two α
    one_half_pos one_half_lt_one.le
  set C₄ := 64 + 16 * C₂ with hC₄
  have hC₄0 : 0 < C₄ := by positivity
  set C₅ := 1 + (2 + 3 * κ * C₄ + 2 * κ) + (d + 1) * κ * C₄ with hC₅
  have hC₅0 : 0 < C₅ := by positivity
  refine ⟨C₄ + (8 / σ₀) ^ 2 * (C₃ * (C₁ * C₅ * σ₀ ^ (2 + α)) * (8 / σ₀) ^ α) +
    2 * C₄ * (16 / σ₀) ^ α, by positivity,
    fun x₀ R Φ S K ℓ a A b c f u hR hℓ hS hΦ hco hsym hu hK hu0 heq hf0 hf h0 ↦ ?_⟩
  set H : Set (𝔼 d) := ((halfSpace ℓ a : Opens (𝔼 d)) : Set (𝔼 d)) with hH
  have hopen : IsOpen (ball x₀ R ∩ H) := isOpen_ball.inter (halfSpace ℓ a).isOpen
  set N := S + Φ with hN
  have hN0 : 0 ≤ N := by positivity
  have hd : ∀ y ∈ ball x₀ R ∩ H, DifferentiableAt ℝ u y ∧ DifferentiableAt ℝ (fderiv ℝ u) y :=
    fun y hy ↦ by
      have h1 := hu.contDiffAt (hopen.mem_nhds hy)
      exact ⟨h1.differentiableAt two_ne_zero,
        (h1.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero⟩
  have hH : ∀ x ∈ closedBall x₀ (3 / 4 * R) ∩ H, R ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x‖ ≤
      16 * C₂ * N := fun x hx ↦ by
    have h1 := mem_closedBall.1 hx.1
    have h2 := hbd x₀ R Φ S K ℓ a A b c f u hR hℓ hco hsym hu hK hu0 heq hf0 hf h0 x
      ⟨mem_ball.2 (by linarith), hx.2⟩
    have h3 : (R / 4) ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ C₂ * N := by
      refine le_trans ?_ h2
      gcongr
      linarith
    linarith
  have hH' : ∀ x ∈ closedBall x₀ (5 / 8 * R) ∩ H, R ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ C₄ * N :=
    fun x hx ↦ (hH x ⟨closedBall_subset_closedBall (by linarith) hx.1, hx.2⟩).trans (by
      gcongr
      linarith)
  have hG : ∀ x ∈ closedBall x₀ (5 / 8 * R) ∩ H, R * ‖fderiv ℝ u x‖ ≤ C₄ * N := fun x hx ↦ by
    have h1 : closedBall x (R / 8) ∩ H ⊆ closedBall x₀ (3 / 4 * R) ∩ H :=
      inter_subset_inter_left _ (closedBall_subset_closedBall' (by
        linarith [mem_closedBall.1 hx.1]))
    have h2 : ∀ w ∈ closedBall x (R / 8) ∩ H, w ∈ ball x₀ R ∩ H := fun w hw ↦
      ⟨closedBall_subset_ball (by linarith) (h1 hw).1, hw.2⟩
    have h3 := norm_fderiv_le_halfSpace hℓ (by positivity : 0 < R / 8) hx.2
      (fun w hw ↦ (hd w (h2 w hw)).1) (fun w hw ↦ (hd w (h2 w hw)).2)
      (fun w hw ↦ h0 w (h2 w hw)) (K := 16 * C₂ * N / R ^ 2) fun w hw ↦
        (le_div_iff₀' (by positivity)).2 (hH w (h1 hw))
    calc R * ‖fderiv ℝ u x‖ ≤ R * (8 * S / (R / 8) + 2 * (16 * C₂ * N / R ^ 2) * (R / 8)) := by
          gcongr
      _ = 64 * S + 4 * C₂ * N := by
          field_simp
          ring
      _ ≤ _ := by
          have h4 : 0 ≤ C₂ * N := by positivity
          rw [hC₄, add_mul]
          linarith
  have hhalf : ball x₀ (R / 2) ∩ H ⊆ closedBall x₀ (5 / 8 * R) ∩ H :=
    inter_subset_inter_left _
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))
  -- the approximation by the Taylor polynomials
  set ρ := σ₀ * (1 / 8 * R) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hRρ : R = 8 / σ₀ * ρ := by
    rw [hρ]
    field_simp
  have happ : ∀ z ∈ ball x₀ (R / 2) ∩ H, ∀ r, 0 < r → r ≤ ρ →
      eLpNorm (u - quadPoly z (u z) (fderiv ℝ u z) (fderiv ℝ (fderiv ℝ u) z)) 2
        (((euclidean d).avgMeasure z r).restrict H) ≤
          ENNReal.ofReal (C₁ * C₅ * σ₀ ^ (2 + α) * N * (r / ρ) ^ (2 + α)) := fun z hz r hr hrρ ↦ by
    have hV : closedBall z (1 / 8 * R) ∩ H ⊆ closedBall x₀ (5 / 8 * R) ∩ H :=
      inter_subset_inter_left _ (closedBall_subset_closedBall' (by linarith [mem_ball.1 hz.1]))
    have hVR : closedBall z (1 / 8 * R) ∩ H ⊆ ball x₀ R ∩ H :=
      hV.trans (inter_subset_inter_left _ (closedBall_subset_ball (by linarith)))
    refine ((hloc (ball x₀ R ∩ H) z R (1 / 8) κ Φ S (C₄ * N) (C₄ * N) ℓ a A b c f u hopen hVR hℓ
      hz.2 hR (by norm_num) (by norm_num) hκ (hco.mono hα.le hκ hVR hR le_rfl)
      (hsym z (hVR ⟨mem_closedBall_self (by positivity), hz.2⟩)) hu
      (hu0.mono_set (ball_subset_ball' (by linarith [mem_ball.1 hz.1])))
      (fun x hx ↦ heq x (hVR hx)) (fun x hx ↦ hf0 x (hVR hx))
      (fun x hx y hy ↦ hf x (hVR hx) y (hVR hy)) (fun x hx ↦ h0 x (hVR hx))
      (fun x hx ↦ hG x (hV hx)) fun x hx ↦ hH' x (hV hx)).2 r hr hrρ).trans
        (ENNReal.ofReal_le_ofReal ?_)
    have h1 : ((1 : ℝ) / 8) ^ (2 + α) ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)
    have h2 : (r / (1 / 8 * R)) ^ (2 + α) = σ₀ ^ (2 + α) * (r / ρ) ^ (2 + α) := by
      rw [← Real.mul_rpow hσ₀.le (by positivity)]
      congr 1
      rw [hρ]
      field_simp
    have h3 : S + (1 / 8) ^ 2 * (2 * Φ + 3 * κ * (C₄ * N) + 2 * κ * S) +
        (1 / 8) ^ (2 + α) * ((d + 1) * κ * (C₄ * N)) ≤ C₅ * N := by
      calc _ ≤ N + 1 * (2 * N + 3 * κ * (C₄ * N) + 2 * κ * N) + 1 * ((d + 1) * κ * (C₄ * N)) := by
            gcongr
            · linarith
            · norm_num
            · linarith
            · linarith
        _ = _ := by rw [hC₅]; ring
    rw [h2]
    calc _ ≤ C₁ * (C₅ * N) * (σ₀ ^ (2 + α) * (r / ρ) ^ (2 + α)) := by gcongr
      _ = _ := by ring
  refine ⟨fun x hx ↦ (hG x (hhalf hx)).trans ?_, fun x hx ↦ (hH' x (hhalf hx)).trans ?_,
    fun x hx y hy ↦ ?_⟩
  · gcongr
    rw [add_assoc]
    exact le_add_of_nonneg_right (by positivity)
  · gcongr
    rw [add_assoc]
    exact le_add_of_nonneg_right (by positivity)
  set δ := (‖x - y‖ / R) ^ α with hδ
  have hδ0 : 0 ≤ δ := by positivity
  rcases eq_or_ne x y with hxy | hxy
  · subst hxy
    have h1 : ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) x‖ = 0 := by
      rw [sub_self]
      exact ContinuousLinearMap.opNorm_zero
    rw [h1, mul_zero]
    positivity
  have hdist : 0 < dist x y := dist_pos.2 hxy
  rcases le_or_gt (dist x y) (ρ / 2) with h | h
  · have hsymm : ∀ z ∈ ball x₀ (R / 2) ∩ H, ∀ v v', fderiv ℝ (fderiv ℝ u) z v v' =
        fderiv ℝ (fderiv ℝ u) z v' v := fun z hz v v' ↦
      ((hu.contDiffAt (hopen.mem_nhds ⟨ball_subset_ball (by linarith) hz.1,
        hz.2⟩)).isSymmSndFDerivAt (by simp)) v v'
    have h1 := hcomp H H x y ρ (C₁ * C₅ * σ₀ ^ (2 + α) * N) _ _ _ _ _ _ u
      (hasInteriorBalls_halfSpace hℓ a ρ Subset.rfl) hx.2 hy.2 hρ0 (by positivity)
      (hsymm x hx) (hsymm y hy) (happ x hx) (happ y hy) hdist h
    have h2 : (dist x y / ρ) ^ α = (8 / σ₀) ^ α * δ := by
      rw [hδ, ← Real.mul_rpow (by positivity) (by positivity), dist_eq_norm]
      congr 1
      rw [hRρ]
      field_simp
    rw [h2] at h1
    calc R ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ = (8 / σ₀) ^ 2 *
          (ρ ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖) := by rw [hRρ]; ring
      _ ≤ (8 / σ₀) ^ 2 * (C₃ * (C₁ * C₅ * σ₀ ^ (2 + α) * N) * ((8 / σ₀) ^ α * δ)) := by gcongr
      _ = (8 / σ₀) ^ 2 * (C₃ * (C₁ * C₅ * σ₀ ^ (2 + α)) * (8 / σ₀) ^ α) * N * δ := by ring
      _ ≤ _ := by
          gcongr
          have h3 : 0 ≤ 2 * C₄ * (16 / σ₀) ^ α := by positivity
          linarith
  · have h1 : 1 ≤ (16 / σ₀) ^ α * δ := by
      rw [hδ, ← Real.mul_rpow (by positivity) (by positivity)]
      refine Real.one_le_rpow ?_ hα.le
      rw [← mul_div_assoc, one_le_div hR, ← dist_eq_norm]
      calc R = 16 / σ₀ * (ρ / 2) := by rw [hRρ]; ring
        _ ≤ _ := by gcongr
    have h2 := norm_sub_le (fderiv ℝ (fderiv ℝ u) x) (fderiv ℝ (fderiv ℝ u) y)
    calc R ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
          R ^ 2 * (‖fderiv ℝ (fderiv ℝ u) x‖ + ‖fderiv ℝ (fderiv ℝ u) y‖) := by gcongr
      _ ≤ 2 * C₄ * N * 1 := by
          rw [mul_add]
          linarith [hH' x (hhalf hx), hH' y (hhalf hy)]
      _ ≤ 2 * C₄ * N * ((16 / σ₀) ^ α * δ) := by gcongr
      _ = 2 * C₄ * (16 / σ₀) ^ α * N * δ := by ring
      _ ≤ _ := by
          gcongr
          exact le_add_of_nonneg_left (by positivity)

end EllipticRegularity

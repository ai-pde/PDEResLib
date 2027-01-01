import PDEResLib.EllipticRegularity.Nonlocal.EvansKrylov.AnnulusWeight
import PDEResLib.EllipticRegularity.Nonlocal.EvansKrylov.PairDecay

/-!
# Decay of the increments at unit scale

Let `u` solve a concave nonlocal equation in `B_{1/2}` and let the size `Θ(x, x')` of the increments
of its second differences be at most `T |x − x'|^α`. Near the centre the constant improves:
`Θ(x, 0) ≤ (ε T + C (A + F)) |x|^α` for `|x| ≤ κ₀`, with `ε` as small as desired. Here `A` is the
Hölder constant of `u` on `ℝᵈ` and `F` measures the dependence of the equation on `x`. The constants
are uniform for `σ ∈ [σ₀, 2)`; for this the displacements `|y| < ρ`, which carry most of the weight
if `σ` is close to `2`, are replaced by the annulus `ρ ≤ |y| < 2ρ`.

## Main results

* `IsPointwiseConcaveSol.isNonlocalPucciSub_centredAverage`: the averages, truncated outside
  `B_{1/8}`, are subsolutions.
* `exists_incrementSize_le_pow`: the decay after `K` steps.
* `exists_incrementSize_le_unit`: the improvement of the constant.

## References

* L. Caffarelli, L. Silvestre, *The Evans–Krylov theorem for nonlocal fully nonlinear equations*,
  Ann. of Math. 174 (2011), §9.
* J. Serra, *C^{σ+α} regularity for concave nonlocal fully nonlinear elliptic equations with rough
  kernels*, Calc. Var. Partial Differential Equations 54 (2015), §2.
-/

open MeasureTheory Metric Set PDEResLib
open scoped fwdDiff

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

variable {ι : Type*} {σ σ₀ lam Lam F ρ A T S α c : ℝ} {k f : ι → EuclideanSpace ℝ (Fin d) → ℝ}
  {w u : EuclideanSpace ℝ (Fin d) → ℝ} {D : Set (EuclideanSpace ℝ (Fin d))}

/-- The increment of the average over `D` from the origin, set to zero outside `B_{1/8}`. -/
def centredAverage (w : EuclideanSpace ℝ (Fin d) → ℝ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  (ball 0 (1 / 8)).indicator fun z ↦ jumpAverage w D u z - jumpAverage w D u 0

/-- The averages of a Hölder continuous function over displacements `|y| ≥ ρ` are at most
`C A ρ^{α−σ}`. -/
theorem abs_jumpAverage_le_of_holder (hw : IsJumpWeight σ c w) (hd : 0 < d) (hc : 0 ≤ c)
    (hασ : α < σ) (hρ : 0 < ρ) (hD : D ⊆ (ball 0 ρ)ᶜ) (hDm : MeasurableSet D) (hA : 0 ≤ A)
    (huA : ∀ x y, |u x - u y| ≤ A * ‖x - y‖ ^ α) (x : E) :
    |jumpAverage w D u x| ≤
      c * (2 * A * (d * volume.real (ball (0 : E) 1) * ρ ^ (-(σ - α)) / (σ - α))) := by
  have hσα : 0 < σ - α := by linarith
  rw [jumpAverage, ← integral_compl_ball_kernel hd hσα hρ]
  have hK := integrableOn_compl_ball_kernel (d := d) hd hσα hρ
  calc |∫ y in D, secondDiff u x y * w y| ≤ ∫ y in D, c * (2 * A) * nlKernel d (σ - α) y := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le ((hK.mono_set hD).const_mul _) ?_
        filter_upwards [ae_restrict_mem hDm] with y hy
        have hy0 : 0 < ‖y‖ := hρ.trans_le (by simpa using hD hy)
        have h3 : ‖y‖ ^ α * nlKernel d σ y = nlKernel d (σ - α) y := by
          rw [nlKernel, nlKernel, ← Real.rpow_add hy0]; congr 1; ring
        have h4 : |secondDiff u x y| ≤ 2 * A * ‖y‖ ^ α := by
          have h5 := huA (x + y) x
          have h6 := huA (x - y) x
          rw [add_sub_cancel_left] at h5
          rw [sub_sub_cancel_left, norm_neg] at h6
          rw [abs_le] at h5 h6 ⊢
          simp only [secondDiff]
          constructor <;> linarith
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw.nonneg y), ← h3]
        calc _ ≤ 2 * A * ‖y‖ ^ α * (c * nlKernel d σ y) :=
              mul_le_mul h4 (hw.le y) (hw.nonneg y) (by positivity)
          _ = _ := by ring
    _ = c * (2 * A) * ∫ y in D, nlKernel d (σ - α) y := integral_const_mul _ _
    _ ≤ c * (2 * A) * ∫ y in (ball (0 : E) ρ)ᶜ, nlKernel d (σ - α) y :=
        mul_le_mul_of_nonneg_left (setIntegral_mono_set hK
          (.of_forall fun y ↦ nlKernel_nonneg _ y) (.of_forall hD)) (by positivity)
    _ = _ := mul_assoc _ _ _

/-- The integral `∫ |δ(u, x, y)| |y|^{−d−σ} dy` is bounded in `B_{1/2}`. -/
theorem exists_integral_abs_secondDiff_le (hσ2 : σ < 2) (hα : 0 ≤ α) (hT : 0 ≤ T)
    (hi : ∀ x ∈ ball (0 : E) (1 / 2), Integrable fun y ↦ secondDiff u x y * nlKernel d σ y)
    (hΘ : ∀ x ∈ ball (0 : E) (1 / 2), ∀ x' ∈ ball (0 : E) (1 / 2),
      incrementSize σ u x x' ≤ T * ‖x - x'‖ ^ α) :
    ∃ S, ∀ x ∈ ball (0 : E) (1 / 2), ∫ y, |secondDiff u x y| * nlKernel d σ y ≤ S := by
  have h0 : (0 : E) ∈ ball (0 : E) (1 / 2) := mem_ball_self (by norm_num)
  have h2 : 0 < 2 - σ := by linarith
  have habs : ∀ x ∈ ball (0 : E) (1 / 2), Integrable fun y ↦ |secondDiff u x y| * nlKernel d σ y :=
    fun x hx ↦ (hi x hx).abs.congr (.of_forall fun y ↦ by
      simp only [abs_mul, abs_of_nonneg (nlKernel_nonneg σ y)])
  refine ⟨(∫ y, |secondDiff u 0 y| * nlKernel d σ y) + T / (2 - σ), fun x hx ↦ ?_⟩
  have h1 := integrable_abs_secondDiff_sub (hi x hx) (hi 0 h0)
  have h3 : ∫ y, |secondDiff u x y - secondDiff u 0 y| * nlKernel d σ y ≤ T / (2 - σ) := by
    rw [le_div_iff₀ h2, mul_comm]
    refine (hΘ x hx 0 h0).trans (mul_le_of_le_one_right hT ?_)
    rw [mem_ball_zero_iff] at hx
    exact Real.rpow_le_one (norm_nonneg _) (by rw [sub_zero]; linarith) hα
  refine le_trans ?_ (add_le_add_right h3 _)
  rw [← integral_add (habs 0 h0) h1]
  refine integral_mono (habs x hx) ((habs 0 h0).add h1) fun y ↦ ?_
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (nlKernel_nonneg σ y)
  have := abs_add_le (secondDiff u 0 y) (secondDiff u x y - secondDiff u 0 y)
  rwa [add_sub_cancel] at this

/-- **The truncated averages are subsolutions** in `B_{1/16}`; the right-hand side is of the size
`C (F + A ρ^{α−σ})`, uniformly for `σ ∈ [σ₀, 2)`. -/
theorem IsPointwiseConcaveSol.isNonlocalPucciSub_centredAverage (hd : 0 < d) (hσ₀ : 0 < σ₀)
    (hσ : σ₀ ≤ σ) (hσ2 : σ < 2) (hα : 0 ≤ α) (hασ : α < σ) (hl : 0 ≤ lam) (hlL : lam ≤ Lam)
    (hk : ∀ a, IsJumpKernel σ lam Lam (k a))
    (hsol : IsPointwiseConcaveSol σ k f (ball 0 (1 / 2)) u) (hu : Continuous u)
    (hub : ∃ M, ∀ x, |u x| ≤ M) (hA : 0 ≤ A) (hT : 0 ≤ T) (hF : 0 ≤ F)
    (huA : ∀ x y, |u x - u y| ≤ A * ‖x - y‖ ^ α)
    (hΘ : ∀ x ∈ ball (0 : E) (1 / 2), ∀ x' ∈ ball (0 : E) (1 / 2),
      incrementSize σ u x x' ≤ T * ‖x - x'‖ ^ α)
    (hf : ∀ a, ∀ x ∈ ball (0 : E) (1 / 4), ∀ y ∈ ball (0 : E) (1 / 4),
      secondDiff (f a) x y ≤ F * ‖y‖ ^ 2)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hD : D ⊆ annulus d ρ (1 / 4)) (hDm : MeasurableSet D) :
    IsNonlocalPucciSub σ lam Lam
      (fun _ ↦ -(d * volume.real (ball (0 : E) 1) * (1 + 12 / σ₀) * F + tailConst d Lam σ₀ *
        (2 * (3 * (2 * A * (d * volume.real (ball (0 : E) 1) * ρ ^ (-(σ - α)) / (σ - α))))) *
          (1 / 8) ^ (-σ))) (ball 0 (1 / 16)) (centredAverage (annulusWeight d σ ρ) D u) := by
  have hσ' : 0 < σ := hσ₀.trans_le hσ
  have hσα : 0 < σ - α := by linarith
  have hW := isJumpWeight_annulusWeight (d := d) hσ'.le hσ2 ρ
  obtain ⟨M, hM⟩ := hub
  obtain ⟨S, hS⟩ := exists_integral_abs_secondDiff_le hσ2 hα hT hsol.integrable hΘ
  have hD1 : D ⊆ (ball 0 ρ)ᶜ := fun y hy ↦ (hD hy).1
  have hD2 : D ⊆ ball 0 (1 / 4) := fun y hy ↦ (hD hy).2
  obtain ⟨hsq, hsq'⟩ := setIntegral_sq_mul_annulusWeight_le (d := d) hd hσ₀ hσ hσ2 hρ hρ1
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) hD
  set G := 3 * (2 * A * (d * volume.real (ball (0 : E) 1) * ρ ^ (-(σ - α)) / (σ - α)))
  have hG : 0 ≤ G := by positivity
  set W := annulusWeight d σ ρ
  have hJ : ∀ z, |jumpAverage W D u z| ≤ G :=
    abs_jumpAverage_le_of_holder hW hd (by norm_num) hασ hρ hD1 hDm hA huA
  have h4 : ball (0 : E) (1 / 16) = ball 0 (1 / 8 / 2) := by norm_num
  have hw := hsol.isNonlocalPucciSub_jumpAverage (F := F) hW hd hσ' hσ2 hl hlL hk hu hM hS hρ hD1
    hDm hsq (Ω' := ball 0 (1 / 16)) (ball_subset_ball (by norm_num))
    (fun x hx y hy ↦ by
      have hy' := hD2 hy
      rw [mem_ball_zero_iff] at hx hy'
      constructor <;> rw [mem_ball_zero_iff]
      · linarith [norm_add_le x y]
      · linarith [norm_sub_le x y])
    fun a x hx y hy ↦ hf a x (ball_subset_ball (by norm_num) hx) y (hD2 hy)
  have hw₁ := hw.mono (g := fun _ ↦ -(d * volume.real (ball (0 : E) 1) * (1 + 12 / σ₀) * F))
    subset_rfl fun x _ ↦ by linarith [mul_le_mul_of_nonneg_right hsq' hF]
  have hw' : IsNonlocalPucciSub σ lam Lam
      (fun _ ↦ -(d * volume.real (ball (0 : E) 1) * (1 + 12 / σ₀) * F))
      (ball 0 (1 / 16)) fun z ↦ jumpAverage W D u z - jumpAverage W D u 0 := by
    have := (hw₁.neg.add_const hσ' (jumpAverage W D u 0)).neg
    simp only [neg_neg] at this
    convert this using 2
    ring
  rw [h4] at hw' ⊢
  have hc := continuous_jumpAverage hW hd hσ' hρ hD1 hu hM
  refine IsNonlocalPucciSub.congr_ball hd hσ₀ hσ hσ2 hl hlL (by norm_num : (0 : ℝ) < 1 / 8)
    (by positivity : 0 ≤ 2 * G) hw' ?_ (fun z hz ↦ ?_) fun z ↦ ?_
  · refine (integrableWeighted_const hσ' (2 * G)).mono
      ((hc.sub continuous_const).aestronglyMeasurable.indicator measurableSet_ball) fun z ↦ ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ 2 * G), centredAverage]
    by_cases hz : z ∈ ball (0 : E) (1 / 8)
    · rw [indicator_of_mem hz]
      linarith [abs_sub (jumpAverage W D u z) (jumpAverage W D u 0), hJ z, hJ 0]
    · rw [indicator_of_notMem hz, abs_zero]; positivity
  · rw [centredAverage, indicator_of_mem hz]
  · rw [centredAverage]
    by_cases hz : z ∈ ball (0 : E) (1 / 8)
    · rw [indicator_of_mem hz, sub_self, abs_zero]; positivity
    · rw [indicator_of_notMem hz, sub_zero]
      linarith [abs_sub (jumpAverage W D u z) (jumpAverage W D u 0), hJ z, hJ 0]

/-- The right-hand side of the equation of the truncated averages at the scale `R`, if the average
is over displacements `|y| ≥ τ R`. -/
private theorem rpow_mul_rhs_le {c₀ c₁ c₂ τ R : ℝ} (hσ₀ : 0 < σ₀) (hc₁ : 0 ≤ c₁) (hc₀ : 0 ≤ c₀)
    (hc₂ : 0 ≤ c₂) (hA : 0 ≤ A) (hF : 0 ≤ F) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hR : 0 < R) (hR1 : R ≤ 1)
    (hσ2 : σ < 2) (hα : 0 < α) (hασ₀ : α ≤ σ₀ / 2) (hσ : σ₀ ≤ σ) :
    R ^ σ * (c₂ * F + c₁ * (2 * (3 * (2 * A * (c₀ * (τ * R) ^ (-(σ - α)) / (σ - α))))) *
      (1 / 8) ^ (-σ)) ≤ (c₂ * F + c₁ * (1536 * c₀ / σ₀ * τ ^ (-2 : ℝ)) * A) * R ^ α := by
  have hσα : 0 < σ - α := by linarith
  have hασ : α < σ := by linarith
  have hRα : 0 < R ^ α := Real.rpow_pos_of_pos hR _
  have h1 : R ^ σ ≤ R ^ α := Real.rpow_le_rpow_of_exponent_ge hR hR1 hασ.le
  have h2 : R ^ σ * (τ * R) ^ (-(σ - α)) ≤ τ ^ (-2 : ℝ) * R ^ α := by
    rw [Real.mul_rpow hτ.le hR.le, mul_left_comm, ← Real.rpow_add hR,
      show σ + -(σ - α) = α by ring]
    refine mul_le_mul_of_nonneg_right ?_ hRα.le
    exact Real.rpow_le_rpow_of_exponent_ge hτ hτ1 (by linarith)
  have h3 : ((1 : ℝ) / 8) ^ (-σ) ≤ 64 := by
    rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg]
    calc (8 : ℝ) ^ σ ≤ 8 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hσ2.le
      _ = 64 := by norm_num
  have h4 : 1 / (σ - α) ≤ 2 / σ₀ := by
    rw [div_le_div_iff₀ hσα hσ₀]; linarith
  calc _ = c₂ * F * R ^ σ + c₁ * (12 * A * c₀) *
        (1 / 8) ^ (-σ) * (1 / (σ - α)) * (R ^ σ * (τ * R) ^ (-(σ - α))) := by
        ring
    _ ≤ c₂ * F * R ^ α + c₁ * (12 * A * c₀) * 64 * (2 / σ₀) *
        (τ ^ (-2 : ℝ) * R ^ α) := by gcongr
    _ = (c₂ * F + c₁ * (1536 * c₀ / σ₀ * τ ^ (-2 : ℝ)) * A) * R ^ α := by ring

/-- **All displacements and the annulus**: for every `ε > 0` there is `τ > 0`, uniform for
`σ ∈ [σ₀, 2)`, such that the integrals of the positive part over all displacements and over the
annulus `τ R ≤ |y| < 1/4`, against the weight `annulusWeight`, differ by at most
`(ε (A + T) + C A) R^α` for points of `B_{1/8}` at distance at most `R`. In one of the two
directions the error is `ε (A + T) R^α`. -/
private theorem exists_signedIncrement_annulus (hd : 0 < d) (hσ₀ : 0 < σ₀) (hα : 0 < α)
    (hα1 : α < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ ∀ σ : ℝ, σ₀ ≤ σ → σ < 2 → ∀ (A T : ℝ) (u : E → ℝ), 0 ≤ A → 0 ≤ T →
      Continuous u → (∀ x y, |u x - u y| ≤ A * ‖x - y‖ ^ α) →
      (∀ x ∈ ball (0 : E) (1 / 2), Integrable fun y ↦ secondDiff u x y * nlKernel d σ y) →
      (∀ x ∈ ball (0 : E) (1 / 2), ∀ x' ∈ ball (0 : E) (1 / 2),
        incrementSize σ u x x' ≤ T * ‖x - x'‖ ^ α) →
      ∀ R : ℝ, 0 < R → R ≤ 1 / 16 → ∀ z ∈ ball (0 : E) (1 / 8), ∀ z' ∈ ball (0 : E) (1 / 8),
        signedIncrement (annulusWeight d σ (τ * R)) (annulus d (τ * R) (1 / 4)) u z z' ≤
          signedIncrement (modelWeight d σ) univ u z z' + ε * (A + T) * R ^ α ∧
        (‖z - z'‖ ≤ R → signedIncrement (modelWeight d σ) univ u z z' ≤
          signedIncrement (annulusWeight d σ (τ * R)) (annulus d (τ * R) (1 / 4)) u z z' +
            (ε * (A + T) + 128 * (d * volume.real (ball (0 : E) 1)) / σ₀ * A) * R ^ α) := by
  obtain ⟨C, hC, hthird⟩ := exists_abs_fwdDiff_three_le_of_incrementSize_le (d := d) hd hσ₀ hα1
  set c₀ : ℝ := d * volume.real (ball (0 : E) 1)
  have hc₀ : 0 ≤ c₀ := by positivity
  obtain ⟨τ₁, hτ₁, hτ₁'⟩ : ∃ τ₁ : ℝ, 0 < τ₁ ∧ 3 * (C * c₀ / α) * τ₁ ^ α ≤ ε := by
    refine ⟨(ε / (3 * (C * c₀ / α) + 1)) ^ α⁻¹, by positivity, ?_⟩
    rw [Real.rpow_inv_rpow (by positivity) hα.ne', mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [show 0 ≤ 3 * (C * c₀ / α) by positivity]
  refine ⟨min τ₁ (1 / 2), by positivity, (min_le_right _ _).trans (by norm_num),
    fun σ hσ hσ2 A T u hA hT hu huA hi hΘ R hR hR16 z hz z' hz' ↦ ?_⟩
  set τ := min τ₁ (1 / 2)
  have hτ : 0 < τ := by positivity
  have hσ' : 0 < σ := hσ₀.trans_le hσ
  have hρ32 : τ * R ≤ 1 / 32 := by
    calc τ * R ≤ 1 / 2 * (1 / 16) := mul_le_mul (min_le_right _ _) hR16 hR.le (by norm_num)
      _ = 1 / 32 := by norm_num
  have hiz := hi z (ball_subset_ball (by norm_num) hz)
  have hiz' := hi z' (ball_subset_ball (by norm_num) hz')
  have hw := isJumpWeight_modelWeight (d := d) hσ2.le
  have hpt : ∀ w ∈ ball (0 : E) (1 / 8), ∀ y ∈ ball (0 : E) (τ * R),
      |Δ_[y]^[3] u (w - y)| ≤ C * (A + T) * ‖y‖ ^ (σ + α) ∧
      |Δ_[y]^[3] u (w - (2 : ℝ) • y)| ≤ C * (A + T) * ‖y‖ ^ (σ + α) := fun w hw y hy ↦ by
    rw [mem_ball_zero_iff] at hw hy
    have h1 := hthird σ hσ hσ2 α A T u hα.le le_rfl hA hT hu huA hi hΘ y (by linarith)
    refine ⟨h1 _ (mem_ball_zero_iff.2 ?_), h1 _ (mem_ball_zero_iff.2 ?_)⟩
    · linarith [norm_sub_le w y]
    · have := norm_sub_le w ((2 : ℝ) • y)
      rw [norm_smul, Real.norm_two] at this
      linarith
  have h1 := abs_signedIncrement_sub_annulusWeight_le (r := 1 / 4) hd hσ'.le hσ2 hα
    (by positivity : 0 < τ * R) (by linarith) hu hiz hiz' fun y hy ↦
      ⟨(hpt z hz y hy).1, (hpt z hz y hy).2, (hpt z' hz' y hy).1, (hpt z' hz' y hy).2⟩
  have h2 : 3 * (C * (A + T) * (c₀ * (τ * R) ^ α / α)) ≤ ε * (A + T) * R ^ α := by
    rw [Real.mul_rpow hτ.le hR.le]
    calc _ = 3 * (C * c₀ / α) * τ ^ α * ((A + T) * R ^ α) := by ring
      _ ≤ 3 * (C * c₀ / α) * τ₁ ^ α * ((A + T) * R ^ α) := by gcongr; exact min_le_left _ _
      _ ≤ ε * ((A + T) * R ^ α) := by gcongr
      _ = _ := by ring
  obtain ⟨h3, h4⟩ := abs_le.1 (h1.trans h2)
  rw [signedIncrement_univ_eq hw hu hiz hiz' (1 / 4)]
  refine ⟨by linarith [signedIncrement_nonneg hw (ball 0 (1 / 4))ᶜ u z z'], fun hzz ↦ ?_⟩
  -- large displacements
  have h5 := farIncrement_le (d := d) hd hσ' hσ2 huA (by norm_num : (0 : ℝ) < 1 / 4) z z'
  rw [setIntegral_abs_eq_signedIncrement_add hσ2.le hu hiz hiz'] at h5
  have h6 : (2 - σ) * (4 * A * ‖z - z'‖ ^ α * (c₀ * (1 / 4) ^ (-σ) / σ)) ≤
      128 * c₀ / σ₀ * A * R ^ α := by
    have h7 : ((1 : ℝ) / 4) ^ (-σ) ≤ 16 := by
      rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg]
      calc (4 : ℝ) ^ σ ≤ 4 ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hσ2.le
        _ = 16 := by norm_num
    calc _ ≤ 2 * (4 * A * R ^ α * (c₀ * 16 / σ₀)) := by
          have : 2 - σ ≤ 2 := by linarith
          have : 0 ≤ 2 - σ := by linarith
          gcongr
      _ = _ := by ring
  linarith [signedIncrement_nonneg hw (ball 0 (1 / 4))ᶜ u z' z]

/-- **Decay after `K` steps**: with `q = μ^γ`, the size of the increments in `B_{μ^K R}` is at most
`C₀ (T q^K + ε (A + T) + C (A + F)) R^α`. The constants `μ`, `γ`, `C₀` do not depend on `ε`, and `C`
does not depend on `K`. All constants are uniform for `σ ∈ [σ₀, 2)`. -/
theorem exists_incrementSize_le_pow (hd : 0 < d) (hl : 0 < lam) (hlL : lam ≤ Lam) (hσ₀ : 0 < σ₀) :
    ∃ μ γ C₀ : ℝ, 0 < μ ∧ μ < 1 ∧ 0 < γ ∧ 0 ≤ C₀ ∧ ∀ α : ℝ, 0 < α → α < 1 → α < γ → α ≤ σ₀ / 2 →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ σ : ℝ, σ₀ ≤ σ → σ < 2 →
      ∀ (k f : ι → E → ℝ) (u : E → ℝ) (A F T : ℝ), 0 ≤ A → 0 ≤ F → 0 < T →
        (∀ a, IsJumpKernel σ lam Lam (k a)) → IsPointwiseConcaveSol σ k f (ball 0 (1 / 2)) u →
        Continuous u → (∃ M, ∀ x, |u x| ≤ M) → (∀ x y, |u x - u y| ≤ A * ‖x - y‖ ^ α) →
        (∀ x ∈ ball (0 : E) (1 / 2), ∀ x' ∈ ball (0 : E) (1 / 2),
          incrementSize σ u x x' ≤ T * ‖x - x'‖ ^ α) →
        (∀ a, ∀ x ∈ ball (0 : E) (1 / 8), |f a x - f a 0| ≤ F * ‖x‖) →
        (∀ a, ∀ x ∈ ball (0 : E) (1 / 4), ∀ y ∈ ball (0 : E) (1 / 4),
          secondDiff (f a) x y ≤ F * ‖y‖ ^ 2) →
        ∀ (K : ℕ) (R : ℝ), 0 < R → R ≤ 1 / 16 → ∀ x ∈ ball (0 : E) (μ ^ K * R),
          incrementSize σ u x 0 ≤
            C₀ * (T * (μ ^ γ) ^ K + ε * (A + T) + C * (A + F)) * R ^ α := by
  have hL : 0 < Lam := hl.trans_le hlL
  obtain ⟨μ, γ, e, hμ, hμ1, hγ, he, hdecay⟩ := exists_family_decay.{0} (d := d) hd hl hlL hσ₀
    (div_pos hl hL) ((div_le_one hL).2 hlL)
  refine ⟨μ, γ, 2 * ((1 + Lam / lam) * (1 / e + 3)), hμ, hμ1, hγ, by positivity,
    fun α hα hα1 hαγ hασ₀ ε hε ↦ ?_⟩
  obtain ⟨τ, hτ, hτ1, hann⟩ := exists_signedIncrement_annulus (d := d) hd hσ₀ hα hα1 hε
  set c₀ : ℝ := d * volume.real (ball (0 : E) 1)
  have hc₀ : 0 ≤ c₀ := by positivity
  have hct := tailConst_nonneg d hL.le hσ₀.le
  set c₂ : ℝ := c₀ * (1 + 12 / σ₀)
  have hc₂ : 0 ≤ c₂ := by positivity
  set C₁ : ℝ := c₂ + tailConst d Lam σ₀ * (1536 * c₀ / σ₀ * τ ^ (-2 : ℝ))
  have hC₁ : 0 ≤ C₁ := by positivity
  set C₂ : ℝ := C₁ + 128 * c₀ / σ₀ + 1 / lam
  have hC₂ : 0 ≤ C₂ := by positivity
  refine ⟨C₂, hC₂, fun σ hσ hσ2 k f u A F T hA hF hT hk hsol hu hub huA hΘ hf1 hf2 K R hR hR16 x
    hx ↦ ?_⟩
  have hσ' : 0 < σ := hσ₀.trans_le hσ
  have hασ : α < σ := by linarith
  have hR1 : R ≤ 1 := by linarith
  have h0 : (0 : E) ∈ ball (0 : E) (1 / 8) := mem_ball_self (by norm_num)
  have h82 : ball (0 : E) (1 / 8) ⊆ ball 0 (1 / 2) := ball_subset_ball (by norm_num)
  have hR8 : ball (0 : E) R ⊆ ball 0 (1 / 8) := ball_subset_ball (by linarith)
  have hi0 := hsol.integrable 0 (h82 h0)
  have hRα : 0 < R ^ α := Real.rpow_pos_of_pos hR _
  have hRRα : R ≤ R ^ α := by simpa using
    Real.rpow_le_rpow_of_exponent_ge hR hR1 hα1.le
  have hann := hann σ hσ hσ2 A T u hA hT.le hu huA hsol.integrable hΘ R hR hR16
  set ρ : ℝ := τ * R
  have hρ : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 := (mul_le_of_le_one_left hR.le hτ1).trans hR1
  have hw := isJumpWeight_annulusWeight (d := d) hσ'.le hσ2 ρ
  have hw₀ := isJumpWeight_modelWeight (d := d) hσ2.le
  set w := annulusWeight d σ ρ
  set s := annulus d ρ (1 / 4)
  have hs : MeasurableSet s := measurableSet_annulus _ _
  set X : ℝ := ε * (A + T) * R ^ α
  have hX : 0 ≤ X := by positivity
  set Y : ℝ := (ε * (A + T) + 128 * c₀ / σ₀ * A) * R ^ α
  set Z : ℝ := (2 * (ε * (A + T)) + C₂ * (A + F)) * R ^ α
  have hZ0 : 0 ≤ Z := by positivity
  have hF1 : F * R / lam ≤ 1 / lam * F * R ^ α := by
    rw [show F * R / lam = 1 / lam * F * R by ring]
    gcongr
  have hZerr : X + Y + F * R / lam ≤ Z := by
    have h2 : 0 ≤ (C₁ * (A + F) + 128 * c₀ / σ₀ * F + 1 / lam * A) * R ^ α := by positivity
    simp only [X, Y, Z, C₂]
    linarith
  -- the truncated averages
  let I := {D : Set E // D ⊆ s ∧ MeasurableSet D}
  let W : I → E → ℝ := fun D ↦ centredAverage w D.1 u
  let c : I → I := fun D ↦ ⟨s \ D.1, sdiff_subset, hs.diff D.2.2⟩
  let P : E → ℝ := (ball 0 (1 / 8)).indicator fun z ↦ signedIncrement w s u z 0
  have hWin : ∀ (D : I) (z : E), z ∈ ball (0 : E) (1 / 8) →
      W D z = jumpAverage w D.1 u z - jumpAverage w D.1 u 0 := fun D z hz ↦ indicator_of_mem hz _
  have hPin : ∀ z ∈ ball (0 : E) (1 / 8), P z = signedIncrement w s u z 0 :=
    fun z hz ↦ indicator_of_mem hz _
  have hPT : ∀ z, P z ≤ T * ‖z‖ ^ α + X := fun z ↦ by
    by_cases hz : z ∈ ball (0 : E) (1 / 8)
    · rw [hPin z hz]
      have h1 := hΘ z (h82 hz) 0 (h82 h0)
      rw [incrementSize_eq_add hσ2.le hu (hsol.integrable z (h82 hz)) hi0, sub_zero] at h1
      linarith [(hann z hz 0 h0).1, signedIncrement_nonneg hw₀ univ u 0 z]
    · rw [show P z = 0 from indicator_of_notMem hz _]; positivity
  set q := (μ ^ γ) ^ K
  have hq : 0 < q := pow_pos (Real.rpow_pos_of_pos hμ _) _
  have hq1 : q ≤ 1 := pow_le_one₀ (Real.rpow_nonneg hμ.le _) (Real.rpow_le_one hμ.le hμ1.le hγ.le)
  set Q : ℝ := T * R ^ α + Z / (e * q) + Z
  have hQT : T * R ^ α + X ≤ Q := by
    have h2 : 0 ≤ Z / (e * q) := by positivity
    linarith [show 0 ≤ Y by positivity, show 0 ≤ F * R / lam by positivity]
  have hQ : 0 < Q := by positivity
  have hQe : Z ≤ e * (Q * q) := by
    have : e * (Q * q) = e * ((T * R ^ α + Z) * q) + Z := by simp only [Q]; field_simp; ring
    rw [this]
    linarith [show 0 ≤ e * ((T * R ^ α + Z) * q) by positivity]
  set B : ℝ := c₂ * F + tailConst d Lam σ₀ * (2 * (3 * (2 * A * (c₀ *
    ρ ^ (-(σ - α)) / (σ - α))))) * (1 / 8) ^ (-σ)
  have hσα : 0 < σ - α := by linarith
  have hB : 0 ≤ B := by positivity
  have hRB : R ^ σ * B ≤ Z := by
    refine (rpow_mul_rhs_le hσ₀ hct hc₀ hc₂ hA hF hτ hτ1 hR hR1 hσ2 hα hασ₀ hσ).trans
      (mul_le_mul_of_nonneg_right ?_ hRα.le)
    have h6 : 0 ≤ tailConst d Lam σ₀ * (1536 * c₀ / σ₀ * τ ^ (-2 : ℝ)) := by positivity
    have h7 : 0 ≤ (128 * c₀ / σ₀ + 1 / lam) * (A + F) := by positivity
    simp only [C₂, C₁]
    linarith [mul_nonneg h6 hF, mul_nonneg hc₂ hA, show 0 ≤ ε * (A + T) by positivity]
  -- comparison of the two parts
  have hcmp : ∀ z ∈ ball (0 : E) R, ∀ z' ∈ ball (0 : E) R, (∀ a, |f a z - f a z'| ≤ F * R) →
      signedIncrement (modelWeight d σ) univ u z z' ≤
        Lam / lam * signedIncrement (modelWeight d σ) univ u z' z + F * R / lam :=
    fun z hz z' hz' hfa ↦ by
      rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ hl]
      linarith [hsol.signedIncrement_le hσ2.le hl.le hlL hk hu (h82 (hR8 hz)) (h82 (hR8 hz')) hfa]
  have hf0 : ∀ z ∈ ball (0 : E) R, ∀ a, |f a z - f a 0| ≤ F * R := fun z hz a ↦
    (hf1 a z (hR8 hz)).trans (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 hz).le hF)
  have h0R : (0 : E) ∈ ball (0 : E) R := mem_ball_self hR
  have hP := hdecay σ hσ hσ2 W c P 0 R Q B Z K hR hQ hB
    (fun D ↦ (hsol.isNonlocalPucciSub_centredAverage hd hσ₀ hσ hσ2 hα.le hασ hl.le hlL hk hu hub hA
      hT.le hF huA hΘ hf2 hρ hρ1 D.2.1 D.2.2).mono (ball_subset_ball hR16) fun _ _ ↦ le_rfl)
    (fun D ↦ by rw [hWin D 0 h0, sub_self])
    (fun D z ↦ by
      by_cases hz : z ∈ ball (0 : E) (1 / 8)
      · rw [hWin D z hz, hPin z hz]
        exact jumpAverage_sub_le_signedIncrement hw hu (hsol.integrable z (h82 hz)) hi0 D.2.1
      · rw [show W D z = 0 from indicator_of_notMem hz _,
          show P z = 0 from indicator_of_notMem hz _])
    (fun z hz ↦ by
      obtain ⟨D, hDs, hDm, hD⟩ := exists_signedIncrement_le_jumpAverage_sub hw hu
        (hsol.integrable z (h82 (hR8 hz))) hi0 hs
      exact ⟨⟨D, hDs, hDm⟩, by rwa [hWin _ z (hR8 hz), hPin z (hR8 hz)]⟩)
    (fun D z hz ↦ by
      have h1 := jumpAverage_sub_add_compl hw hu (hsol.integrable z (h82 (hR8 hz))) hi0 D.2.1 D.2.2
      have h2 := (hann z (hR8 hz) 0 h0).1.trans (add_le_add_left (hcmp z hz 0 h0R (hf0 z hz)) _)
      have h3 := (hann 0 h0 z (hR8 hz)).2 (by simpa using (mem_ball_zero_iff.1 hz).le)
      rw [hWin _ z (hR8 hz), hWin _ z (hR8 hz), hPin z (hR8 hz)]
      have hκ1 : lam / Lam ≤ 1 := (div_le_one hL).2 hlL
      have h4 := mul_le_mul_of_nonneg_left h2 (div_pos hl hL).le
      have h5 : lam / Lam * (Lam / lam * signedIncrement (modelWeight d σ) univ u 0 z +
          F * R / lam + X) = signedIncrement (modelWeight d σ) univ u 0 z +
            lam / Lam * (F * R / lam + X) := by field_simp; ring
      have h6 := mul_le_of_le_one_left (by positivity : 0 ≤ F * R / lam + X) hκ1
      linarith)
    (fun z hz ↦ (hPT z).trans (le_trans (by
      have h0 := (mem_ball_zero_iff.1 hz).le
      gcongr) hQT))
    (fun z hz ↦ (hPT z).trans (by
      rw [dist_zero_right] at hz ⊢
      have h1 : (1 : ℝ) ≤ ‖z‖ / R := (one_le_div hR).2 hz
      have h2 : T * ‖z‖ ^ α = T * R ^ α * (‖z‖ / R) ^ α := by
        rw [mul_assoc, ← Real.mul_rpow hR.le (by positivity), mul_div_cancel₀ _ hR.ne']
      have h3 : (‖z‖ / R) ^ α ≤ (‖z‖ / R) ^ γ := Real.rpow_le_rpow_of_exponent_le h1 hαγ.le
      have h4 : X ≤ X * (‖z‖ / R) ^ γ := le_mul_of_one_le_right hX (Real.one_le_rpow h1 hγ.le)
      rw [h2]
      calc _ ≤ T * R ^ α * (‖z‖ / R) ^ γ + X * (‖z‖ / R) ^ γ := by gcongr
        _ = (T * R ^ α + X) * (‖z‖ / R) ^ γ := (add_mul _ _ _).symm
        _ ≤ _ := by gcongr))
    (hRB.trans hQe) hQe K le_rfl x hx
  -- conclusion
  have hxR : x ∈ ball (0 : E) R := ball_subset_ball
    (mul_le_of_le_one_left hR.le (pow_le_one₀ hμ.le hμ1.le)) hx
  have hPx : P x ≤ T * R ^ α * q + Z / e + Z := by
    refine hP.trans ?_
    have h1 : Q * q = T * R ^ α * q + Z / e + Z * q := by simp only [Q]; field_simp
    rw [h1]
    linarith [mul_le_of_le_one_right hZ0 hq1]
  rw [hPin x (hR8 hxR)] at hPx
  have h1 := (hann x (hR8 hxR) 0 h0).2 (by simpa using (mem_ball_zero_iff.1 hxR).le)
  have h3 := hcmp 0 h0R x hxR fun a ↦ by rw [abs_sub_comm]; exact hf0 x hxR a
  have h4 : signedIncrement (modelWeight d σ) univ u x 0 ≤ T * R ^ α * q + Z / e + 2 * Z := by
    linarith [show 0 ≤ F * R / lam by positivity]
  have h5 := mul_le_mul_of_nonneg_left h4 (div_pos hL hl).le
  have h6 : F * R / lam ≤ Z := by linarith [show 0 ≤ Y by positivity]
  rw [incrementSize_eq_add hσ2.le hu (hsol.integrable x (h82 (hR8 hxR))) hi0]
  have h7 : 0 ≤ (1 + Lam / lam) * (1 / e + 2) * (T * R ^ α * q) + Lam / lam * Z := by positivity
  calc _ ≤ (1 + Lam / lam) * (T * R ^ α * q + Z / e + 2 * Z) + Z := by linarith
    _ ≤ (1 + Lam / lam) * (1 / e + 3) * (T * R ^ α * q + Z) := by
        have h8 : (1 + Lam / lam) * (1 / e + 3) * (T * R ^ α * q + Z) =
          (1 + Lam / lam) * (T * R ^ α * q + Z / e + 2 * Z) + Z +
            ((1 + Lam / lam) * (1 / e + 2) * (T * R ^ α * q) + Lam / lam * Z) := by ring
        linarith
    _ ≤ (1 + Lam / lam) * (1 / e + 3) *
          (2 * ((T * q + ε * (A + T) + C₂ * (A + F)) * R ^ α)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h9 : 0 ≤ (T * q + C₂ * (A + F)) * R ^ α := by positivity
        simp only [Z]
        linarith
    _ = _ := by ring

/-- **Improvement of the constant at unit scale**: if `Θ(x, x') ≤ T |x − x'|^α` in `B_{1/2}`, then
`Θ(x, 0) ≤ (ε T + C (A + F)) |x|^α` for `|x| ≤ κ₀`, with `ε` as small as desired. The constants are
uniform for `σ ∈ [σ₀, 2)`. -/
theorem exists_incrementSize_le_unit (hd : 0 < d) (hl : 0 < lam) (hlL : lam ≤ Lam)
    (hσ₀ : 0 < σ₀) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ α : ℝ, 0 < α → α < 1 → α < γ → α ≤ σ₀ / 2 → ∀ ε : ℝ, 0 < ε →
      ∃ C κ₀ : ℝ, 0 ≤ C ∧ 0 < κ₀ ∧ κ₀ ≤ 1 / 16 ∧ ∀ σ : ℝ, σ₀ ≤ σ → σ < 2 →
      ∀ (k f : ι → E → ℝ) (u : E → ℝ) (A F T : ℝ), 0 ≤ A → 0 ≤ F → 0 ≤ T →
        (∀ a, IsJumpKernel σ lam Lam (k a)) → IsPointwiseConcaveSol σ k f (ball 0 (1 / 2)) u →
        Continuous u → (∃ M, ∀ x, |u x| ≤ M) → (∀ x y, |u x - u y| ≤ A * ‖x - y‖ ^ α) →
        (∀ x ∈ ball (0 : E) (1 / 2), ∀ x' ∈ ball (0 : E) (1 / 2),
          incrementSize σ u x x' ≤ T * ‖x - x'‖ ^ α) →
        (∀ a, ∀ x ∈ ball (0 : E) (1 / 8), |f a x - f a 0| ≤ F * ‖x‖) →
        (∀ a, ∀ x ∈ ball (0 : E) (1 / 4), ∀ y ∈ ball (0 : E) (1 / 4),
          secondDiff (f a) x y ≤ F * ‖y‖ ^ 2) →
        ∀ x : E, ‖x‖ ≤ κ₀ → incrementSize σ u x 0 ≤ (ε * T + C * (A + F)) * ‖x‖ ^ α := by
  obtain ⟨μ, γ, C₀, hμ, hμ1, hγ, hC₀, h⟩ := exists_incrementSize_le_pow (ι := ι) (d := d) hd hl hlL
    hσ₀
  refine ⟨γ, hγ, fun α hα hα1 hαγ hασ₀ ε hε ↦ ?_⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 2 * C₀ * (μ ^ (γ - α)) ^ K ≤ ε / 2 := by
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 2 / (2 * C₀ + 1) by positivity)
      (Real.rpow_lt_one hμ.le hμ1 (sub_pos.2 hαγ))
    refine ⟨K, ?_⟩
    rw [lt_div_iff₀ (by positivity)] at hK
    have : 0 ≤ (μ ^ (γ - α)) ^ K := pow_nonneg (Real.rpow_nonneg hμ.le _) _
    linarith
  have hμK : 0 < μ ^ K := pow_pos hμ K
  have hμK1 : μ ^ K ≤ 1 := pow_le_one₀ hμ.le hμ1.le
  set L : ℝ := 2 * C₀ / μ ^ K
  have hL : 0 ≤ L := by positivity
  set ε₁ : ℝ := ε / 2 / (L + 1)
  have hε₁ : 0 < ε₁ := by positivity
  have hε₁L : L * ε₁ ≤ ε / 2 := by
    simp only [ε₁]
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨C, hC, h⟩ := h α hα hα1 hαγ hασ₀ ε₁ hε₁
  refine ⟨L * (ε₁ + C), μ ^ K / 32, by positivity, by positivity, by linarith,
    fun σ hσ hσ2 k f u A F T₀ hA hF hT₀ hk hsol hu hub huA hΘ₀ hf1 hf2 x hx ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [incrementSize, Real.zero_rpow hα.ne']
  have hx0' : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hxα : 0 < ‖x‖ ^ α := Real.rpow_pos_of_pos hx0' _
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  set T : ℝ := T₀ + δ / ε with hTdef
  have hT : 0 < T := by positivity
  have hΘ : ∀ x ∈ ball (0 : E) (1 / 2), ∀ x' ∈ ball (0 : E) (1 / 2),
      incrementSize σ u x x' ≤ T * ‖x - x'‖ ^ α := fun x hx x' hx' ↦
    (hΘ₀ x hx x' hx').trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (Real.rpow_nonneg (norm_nonneg _) _))
  have h1 := h σ hσ hσ2 k f u A F T hA hF hT hk hsol hu hub huA hΘ hf1 hf2 K (2 * ‖x‖ / μ ^ K)
    (by positivity) (by rw [div_le_iff₀ hμK]; linarith) x
    (by rw [mem_ball_zero_iff, mul_div_cancel₀ _ hμK.ne']; linarith)
  have h2 : (2 : ℝ) ^ α ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le one_le_two hα1.le
  have h3 : (2 * ‖x‖ / μ ^ K) ^ α = 2 ^ α * ‖x‖ ^ α / (μ ^ K) ^ α := by
    rw [Real.div_rpow (by positivity) hμK.le, Real.mul_rpow two_pos.le hx0'.le]
  have h4 : μ ^ K ≤ (μ ^ K) ^ α := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hμK hμK1 hα1.le
  have h5 : (μ ^ γ) ^ K / (μ ^ K) ^ α = (μ ^ (γ - α)) ^ K := by
    rw [Real.rpow_sub hμ, div_pow, ← Real.rpow_natCast (μ ^ α), ← Real.rpow_mul hμ.le,
      ← Real.rpow_natCast μ, ← Real.rpow_mul hμ.le, mul_comm α]
  have h6 : (2 * ‖x‖ / μ ^ K) ^ α ≤ 2 / μ ^ K * ‖x‖ ^ α := by
    rw [h3, div_mul_eq_mul_div]
    gcongr
  have h7 : 0 ≤ ε₁ * (A + T) + C * (A + F) := by positivity
  refine h1.trans ?_
  calc _ = C₀ * T * 2 ^ α * ((μ ^ γ) ^ K / (μ ^ K) ^ α) * ‖x‖ ^ α +
        C₀ * (ε₁ * (A + T) + C * (A + F)) * (2 * ‖x‖ / μ ^ K) ^ α := by rw [h3]; ring
    _ ≤ C₀ * T * 2 * (μ ^ (γ - α)) ^ K * ‖x‖ ^ α +
        C₀ * (ε₁ * (A + T) + C * (A + F)) * (2 / μ ^ K * ‖x‖ ^ α) := by
        rw [h5]
        have : 0 ≤ (μ ^ (γ - α)) ^ K := pow_nonneg (Real.rpow_nonneg hμ.le _) _
        gcongr
    _ = (2 * C₀ * (μ ^ (γ - α)) ^ K * T + L * ε₁ * T + L * ε₁ * A + L * C * (A + F)) *
        ‖x‖ ^ α := by simp only [L]; ring
    _ ≤ (ε / 2 * T + ε / 2 * T + L * ε₁ * (A + F) + L * C * (A + F)) * ‖x‖ ^ α := by
        have h8 : L * ε₁ * A ≤ L * ε₁ * (A + F) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        gcongr
    _ = (ε * T₀ + L * (ε₁ + C) * (A + F)) * ‖x‖ ^ α + δ * ‖x‖ ^ α := by
        have h9 : ε * T = ε * T₀ + δ := by rw [hTdef]; field_simp
        linear_combination h9 * ‖x‖ ^ α
    _ ≤ (ε * T₀ + L * (ε₁ + C) * (A + F)) * ‖x‖ ^ α + δ := by
        have h10 : ‖x‖ ^ α ≤ 1 := Real.rpow_le_one hx0'.le (by linarith) hα.le
        linarith [mul_le_of_le_one_right hδ.le h10]

end EllipticRegularity

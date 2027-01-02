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
  have hK := integrableOn_compl_ball_kernel (d := d) hd hσα hρ
  rw [jumpAverage, ← integral_compl_ball_kernel hd hσα hρ, ← Real.norm_eq_abs]
  calc ‖∫ y in D, secondDiff u x y * w y‖ ≤ ∫ y in D, c * (2 * A) * nlKernel d (σ - α) y := by
        refine norm_integral_le_of_norm_le ((hK.mono_set hD).const_mul _) ?_
        filter_upwards [ae_restrict_mem hDm] with y hy
        have hy0 : 0 < ‖y‖ := hρ.trans_le (by simpa using hD hy)
        have h3 : nlKernel d (σ - α) y = ‖y‖ ^ α * nlKernel d σ y := by
          rw [nlKernel, nlKernel, ← Real.rpow_add hy0]
          congr 1
          ring
        have h4 : |secondDiff u x y| ≤ 2 * A * ‖y‖ ^ α := by
          have h5 : |u (x + y) - u x| ≤ A * ‖y‖ ^ α := by simpa using huA (x + y) x
          have h6 : |u (x - y) - u x| ≤ A * ‖y‖ ^ α := by simpa using huA (x - y) x
          rw [secondDiff, show u (x + y) + u (x - y) - 2 * u x =
            u (x + y) - u x + (u (x - y) - u x) by ring]
          linarith [abs_add_le (u (x + y) - u x) (u (x - y) - u x)]
        rw [norm_mul, Real.norm_of_nonneg (hw.nonneg y), h3]
        exact (mul_le_mul h4 (hw.le y) (hw.nonneg y) (by positivity)).trans_eq (by ring)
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
  have habs := fun x hx ↦ integrable_abs_mul_nlKernel (hi x hx)
  refine ⟨(∫ y, |secondDiff u 0 y| * nlKernel d σ y) + T / (2 - σ), fun x hx ↦ ?_⟩
  have h1 := integrable_abs_secondDiff_sub (hi x hx) (hi 0 h0)
  have h3 : ∫ y, |secondDiff u x y - secondDiff u 0 y| * nlKernel d σ y ≤ T / (2 - σ) := by
    rw [le_div_iff₀ (by linarith), mul_comm]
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
  have hG : 0 ≤ 2 * G := by positivity
  set W := annulusWeight d σ ρ
  have hJ (z : E) : |jumpAverage W D u z - jumpAverage W D u 0| ≤ 2 * G := by
    have h := abs_jumpAverage_le_of_holder hW hd (by norm_num) hασ hρ hD1 hDm hA huA
    exact (abs_sub _ _).trans ((add_le_add (h z) (h 0)).trans_eq (two_mul G).symm)
  have hw := hsol.isNonlocalPucciSub_jumpAverage (F := F) hW hd hσ' hσ2 hl hlL hk hu hM hS hρ hD1
    hDm hsq (Ω' := ball 0 (1 / 16)) (ball_subset_ball (by norm_num))
    (fun x hx y hy ↦ by
      have hy' := hD2 hy
      rw [mem_ball_zero_iff] at hx hy'
      constructor <;> rw [mem_ball_zero_iff]
      · linarith [norm_add_le x y]
      · linarith [norm_sub_le x y])
    fun a x hx y hy ↦ hf a x (ball_subset_ball (by norm_num) hx) y (hD2 hy)
  have hw' : IsNonlocalPucciSub σ lam Lam
      (fun _ ↦ -(d * volume.real (ball (0 : E) 1) * (1 + 12 / σ₀) * F))
      (ball 0 (1 / 8 / 2)) fun z ↦ jumpAverage W D u z - jumpAverage W D u 0 := by
    have := ((hw.neg.add_const hσ' (jumpAverage W D u 0)).neg).mono
      (g := fun _ ↦ -(d * volume.real (ball (0 : E) 1) * (1 + 12 / σ₀) * F))
      (ball_subset_ball (by norm_num) : ball (0 : E) (1 / 8 / 2) ⊆ ball 0 (1 / 16)) fun x _ ↦ by
        linarith [mul_le_mul_of_nonneg_right hsq' hF]
    simpa only [neg_add_rev, neg_neg, neg_add_eq_sub, neg_sub] using this
  have hc := continuous_jumpAverage hW hd hσ' hρ hD1 hu hM
  rw [show ball (0 : E) (1 / 16) = ball 0 (1 / 8 / 2) by norm_num]
  refine IsNonlocalPucciSub.congr_ball hd hσ₀ hσ hσ2 hl hlL (by norm_num : (0 : ℝ) < 1 / 8)
    hG hw' (integrableWeighted_of_bounded (B := 2 * G) hσ'
      ((hc.sub continuous_const).aestronglyMeasurable.indicator measurableSet_ball) fun z ↦ ?_)
    (fun z hz ↦ by rw [centredAverage, indicator_of_mem hz]) fun z ↦ ?_
  all_goals
    rw [centredAverage]
    by_cases hz : z ∈ ball (0 : E) (1 / 8)
  · rw [indicator_of_mem hz]
    exact hJ z
  · rwa [indicator_of_notMem hz, abs_zero]
  · rwa [indicator_of_mem hz, sub_self, abs_zero]
  · rw [indicator_of_notMem hz, sub_zero]
    exact hJ z

/-- The right-hand side of the equation of the truncated averages at the scale `R`, if the average
is over displacements `|y| ≥ τ R`. -/
private theorem rpow_mul_rhs_le {c₀ c₁ c₂ τ R : ℝ} (hσ₀ : 0 < σ₀) (hc₁ : 0 ≤ c₁) (hc₀ : 0 ≤ c₀)
    (hc₂ : 0 ≤ c₂) (hA : 0 ≤ A) (hF : 0 ≤ F) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hR : 0 < R) (hR1 : R ≤ 1)
    (hσ2 : σ < 2) (hα : 0 < α) (hασ₀ : α ≤ σ₀ / 2) (hσ : σ₀ ≤ σ) :
    R ^ σ * (c₂ * F + c₁ * (2 * (3 * (2 * A * (c₀ * (τ * R) ^ (-(σ - α)) / (σ - α))))) *
      (1 / 8) ^ (-σ)) ≤ (c₂ * F + c₁ * (1536 * c₀ / σ₀ * τ ^ (-2 : ℝ)) * A) * R ^ α := by
  have hσα : 0 < σ - α := by linarith
  have h1 : R ^ σ ≤ R ^ α := Real.rpow_le_rpow_of_exponent_ge hR hR1 (by linarith)
  have h2 : R ^ σ * (τ * R) ^ (-(σ - α)) ≤ τ ^ (-2 : ℝ) * R ^ α := by
    rw [Real.mul_rpow hτ.le hR.le, mul_left_comm, ← Real.rpow_add hR,
      show σ + -(σ - α) = α by ring]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hτ hτ1 (by linarith))
      (by positivity)
  have h3 : ((1 : ℝ) / 8) ^ (-σ) ≤ 64 :=
    (one_div_rpow_neg_le (by norm_num) hσ2.le).trans_eq (by norm_num)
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
  obtain ⟨τ, hτ, hτ1, hτε⟩ := exists_mul_rpow_le_of_pos hα (3 * (C * c₀ / α)) hε one_half_pos
  refine ⟨τ, hτ, hτ1.le.trans (by norm_num),
    fun σ hσ hσ2 A T u hA hT hu huA hi hΘ R hR hR16 z hz z' hz' ↦ ?_⟩
  have hσ' : 0 < σ := hσ₀.trans_le hσ
  have hρ32 : τ * R ≤ 1 / 32 :=
    (mul_le_mul hτ1.le hR16 hR.le (by norm_num)).trans_eq (by norm_num)
  have hiz := hi z (ball_subset_ball (by norm_num) hz)
  have hiz' := hi z' (ball_subset_ball (by norm_num) hz')
  have hw := isJumpWeight_modelWeight (d := d) hσ2.le
  have hpt (w : E) (hw : w ∈ ball (0 : E) (1 / 8)) (y : E) (hy : y ∈ ball (0 : E) (τ * R)) :
      |Δ_[y]^[3] u (w - y)| ≤ C * (A + T) * ‖y‖ ^ (σ + α) ∧
      |Δ_[y]^[3] u (w - (2 : ℝ) • y)| ≤ C * (A + T) * ‖y‖ ^ (σ + α) := by
    rw [mem_ball_zero_iff] at hw hy
    have h1 := hthird σ hσ hσ2 α A T u hα.le le_rfl hA hT hu huA hi hΘ y (by linarith)
    refine ⟨h1 _ (mem_ball_zero_iff.2 ?_), h1 _ (mem_ball_zero_iff.2 ?_)⟩
    · linarith [norm_sub_le w y]
    · have := norm_sub_le w ((2 : ℝ) • y)
      rw [norm_smul, Real.norm_two] at this
      linarith
  have h1 := abs_signedIncrement_sub_annulusWeight_le (r := 1 / 4) hd hσ'.le hσ2 hα
    (by positivity : 0 < τ * R) (by linarith) hu hiz hiz' fun y hy ↦
      ⟨(hpt z hz y hy).1, (hpt z hz y hy).2, hpt z' hz' y hy⟩
  have h2 : 3 * (C * (A + T) * (c₀ * (τ * R) ^ α / α)) ≤ ε * (A + T) * R ^ α := by
    rw [Real.mul_rpow hτ.le hR.le]
    calc _ = 3 * (C * c₀ / α) * τ ^ α * ((A + T) * R ^ α) := by ring
      _ ≤ ε * ((A + T) * R ^ α) := by gcongr
      _ = _ := (mul_assoc _ _ _).symm
  obtain ⟨h3, h4⟩ := abs_le.1 (h1.trans h2)
  rw [signedIncrement_univ_eq hw hu hiz hiz' (1 / 4)]
  refine ⟨by linarith [signedIncrement_nonneg hw (ball 0 (1 / 4))ᶜ u z z'], fun hzz ↦ ?_⟩
  -- large displacements
  have h5 := farIncrement_le (d := d) hd hσ' hσ2 huA (by norm_num : (0 : ℝ) < 1 / 4) z z'
  rw [setIntegral_abs_eq_signedIncrement_add hσ2.le hu hiz hiz'] at h5
  have h6 : (2 - σ) * (4 * A * ‖z - z'‖ ^ α * (c₀ * (1 / 4) ^ (-σ) / σ)) ≤
      128 * c₀ / σ₀ * A * R ^ α := by
    have h7 : ((1 : ℝ) / 4) ^ (-σ) ≤ 16 :=
      (one_div_rpow_neg_le (by norm_num) hσ2.le).trans_eq (by norm_num)
    have h8 : 2 - σ ≤ 2 := by linarith
    have h9 : 0 ≤ 2 - σ := by linarith
    calc _ ≤ 2 * (4 * A * R ^ α * (c₀ * 16 / σ₀)) := by gcongr
      _ = _ := by ring
  linarith [signedIncrement_nonneg hw (ball 0 (1 / 4))ᶜ u z' z]

/-- **Decay of the integrals of the positive part** against a weight `w` over a set `s` of
displacements. Let the truncated averages over subsets of `s` be subsolutions `𝓜⁺ ≥ −B` in `B_R`,
and let the integrals for the pairs `(z, 0)` and `(0, z)` be comparable up to `Z`. If the integral
for `(z, 0)` is at most `Q` in `B_R` and at most `Q (|z|/R)^γ` outside, then it is at most
`Q μ^{γ K}` in the ball of radius `μ^K R`, if `R^σ B` and `Z` are small. -/
private theorem exists_signedIncrement_decay (hd : 0 < d) (hl : 0 < lam) (hlL : lam ≤ Lam)
    (hσ₀ : 0 < σ₀) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ μ γ e : ℝ, 0 < μ ∧ μ < 1 ∧ 0 < γ ∧ 0 < e ∧ ∀ σ : ℝ, σ₀ ≤ σ → σ < 2 →
      ∀ (w u : E → ℝ) (c : ℝ) (s : Set E) (R Q B Z : ℝ) (K : ℕ), IsJumpWeight σ c w →
      MeasurableSet s → Continuous u →
      (∀ z ∈ ball (0 : E) (1 / 8), Integrable fun y ↦ secondDiff u z y * nlKernel d σ y) →
      0 < R → R ≤ 1 / 16 → 0 < Q → 0 ≤ B →
      (∀ D ⊆ s, MeasurableSet D →
        IsNonlocalPucciSub σ lam Lam (fun _ ↦ -B) (ball 0 (1 / 16)) (centredAverage w D u)) →
      (∀ z ∈ ball (0 : E) R, κ * signedIncrement w s u z 0 ≤ signedIncrement w s u 0 z + Z) →
      (∀ z ∈ ball (0 : E) R, signedIncrement w s u z 0 ≤ Q) →
      (∀ z ∈ ball (0 : E) (1 / 8), R ≤ ‖z‖ → signedIncrement w s u z 0 ≤ Q * (‖z‖ / R) ^ γ) →
      R ^ σ * B ≤ e * (Q * (μ ^ γ) ^ K) → Z ≤ e * (Q * (μ ^ γ) ^ K) →
      ∀ x ∈ ball (0 : E) (μ ^ K * R), signedIncrement w s u x 0 ≤ Q * (μ ^ γ) ^ K := by
  obtain ⟨μ, γ, e, hμ, hμ1, hγ, he, hdecay⟩ := exists_family_decay.{0} (d := d) hd hl hlL hσ₀ hκ hκ1
  refine ⟨μ, γ, e, hμ, hμ1, hγ, he, fun σ hσ hσ2 w u c s R Q B Z K hw hs hu hi hR hR16 hQ hB hsub
    hcmp hPQ hPg hRB hZ x hx ↦ ?_⟩
  have h0 : (0 : E) ∈ ball (0 : E) (1 / 8) := mem_ball_self (by norm_num)
  have hR8 : ball (0 : E) R ⊆ ball 0 (1 / 8) := ball_subset_ball (by linarith)
  let P : E → ℝ := (ball 0 (1 / 8)).indicator fun z ↦ signedIncrement w s u z 0
  have hWin (D : Set E) {z : E} (hz : z ∈ ball (0 : E) (1 / 8)) :
      centredAverage w D u z = jumpAverage w D u z - jumpAverage w D u 0 := indicator_of_mem hz _
  have hPin {z : E} (hz : z ∈ ball (0 : E) (1 / 8)) : P z = signedIncrement w s u z 0 :=
    indicator_of_mem hz _
  have hxR : x ∈ ball (0 : E) R :=
    ball_subset_ball (mul_le_of_le_one_left hR.le (pow_le_one₀ hμ.le hμ1.le)) hx
  rw [← hPin (hR8 hxR)]
  refine hdecay σ hσ hσ2 (fun D : {D : Set E // D ⊆ s ∧ MeasurableSet D} ↦ centredAverage w D.1 u)
    (fun D ↦ ⟨s \ D.1, sdiff_subset, hs.diff D.2.2⟩) P 0 R Q B Z K hR hQ hB
    (fun D ↦ (hsub D.1 D.2.1 D.2.2).mono (ball_subset_ball hR16) fun _ _ ↦ le_rfl)
    (fun D ↦ by rw [hWin D.1 h0, sub_self])
    (fun D z ↦ indicator_le_indicator' fun hz ↦
      jumpAverage_sub_le_signedIncrement hw hu (hi z hz) (hi 0 h0) D.2.1)
    (fun z hz ↦ ?_) (fun D z hz ↦ ?_)
    (fun z hz ↦ (hPin (hR8 hz)).trans_le (hPQ z hz)) (fun z hz ↦ ?_) hRB hZ K le_rfl x hx
  · obtain ⟨D, hDs, hDm, hD⟩ := exists_signedIncrement_le_jumpAverage_sub hw hu (hi z (hR8 hz))
      (hi 0 h0) hs
    exact ⟨⟨D, hDs, hDm⟩, by rwa [hWin _ (hR8 hz), hPin (hR8 hz)]⟩
  · have h1 := jumpAverage_sub_add_compl hw hu (hi z (hR8 hz)) (hi 0 h0) D.2.1 D.2.2
    rw [hWin _ (hR8 hz), hWin _ (hR8 hz), hPin (hR8 hz)]
    linarith [hcmp z hz]
  · rw [dist_zero_right] at hz ⊢
    by_cases hz8 : z ∈ ball (0 : E) (1 / 8)
    · exact (hPin hz8).trans_le (hPg z hz8 hz)
    · rw [show P z = 0 from indicator_of_notMem hz8 _]
      positivity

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
  obtain ⟨μ, γ, e, hμ, hμ1, hγ, he, hdecay⟩ := exists_signedIncrement_decay (d := d) hd hl hlL hσ₀
    (div_pos hl hL) ((div_le_one hL).2 hlL)
  refine ⟨μ, γ, 2 * ((1 + Lam / lam) * (1 / e + 3)), hμ, hμ1, hγ, by positivity,
    fun α hα hα1 hαγ hασ₀ ε hε ↦ ?_⟩
  obtain ⟨τ, hτ, hτ1, hann⟩ := exists_signedIncrement_annulus (d := d) hd hσ₀ hα hα1 hε
  set c₀ : ℝ := d * volume.real (ball (0 : E) 1)
  have hc₀ : 0 ≤ c₀ := by positivity
  have hct := tailConst_nonneg d hL.le hσ₀.le
  set c₂ : ℝ := c₀ * (1 + 12 / σ₀)
  have hc₂ : 0 ≤ c₂ := by positivity
  set c₁ : ℝ := tailConst d Lam σ₀ * (1536 * c₀ / σ₀ * τ ^ (-2 : ℝ))
  have hc₁ : 0 ≤ c₁ := by positivity
  set C₂ : ℝ := c₂ + c₁ + 128 * c₀ / σ₀ + 1 / lam
  have hC₂ : 0 ≤ C₂ := by positivity
  refine ⟨C₂, hC₂, fun σ hσ hσ2 k f u A F T hA hF hT hk hsol hu hub huA hΘ hf1 hf2 K R hR hR16 x
    hx ↦ ?_⟩
  have hσα : 0 < σ - α := by linarith
  have hR1 : R ≤ 1 := by linarith
  have h0 : (0 : E) ∈ ball (0 : E) (1 / 8) := mem_ball_self (by norm_num)
  have h82 : ball (0 : E) (1 / 8) ⊆ ball 0 (1 / 2) := ball_subset_ball (by norm_num)
  have hR8 : ball (0 : E) R ⊆ ball 0 (1 / 8) := ball_subset_ball (by linarith)
  have hi (z : E) (hz : z ∈ ball (0 : E) (1 / 8)) := hsol.integrable z (h82 hz)
  have hRα : 0 < R ^ α := Real.rpow_pos_of_pos hR _
  have hann := hann σ hσ hσ2 A T u hA hT.le hu huA hsol.integrable hΘ R hR hR16
  have hw₀ := isJumpWeight_modelWeight (d := d) hσ2.le
  set X : ℝ := ε * (A + T) * R ^ α
  have hX : 0 ≤ X := by positivity
  set Y : ℝ := (ε * (A + T) + 128 * c₀ / σ₀ * A) * R ^ α
  have hY : 0 ≤ Y := by positivity
  set V : ℝ := (c₂ * F + c₁ * A) * R ^ α
  have hV : 0 ≤ V := by positivity
  have hFR : 0 ≤ F * R / lam := by positivity
  set Z : ℝ := X + Y + F * R / lam + V with hZdef
  have hZ0 : 0 ≤ Z := by positivity
  set q := (μ ^ γ) ^ K
  have hq : 0 < q := by positivity
  have hq1 : q ≤ 1 := pow_le_one₀ (Real.rpow_nonneg hμ.le _) (Real.rpow_le_one hμ.le hμ1.le hγ.le)
  set Q : ℝ := T * R ^ α + Z / (e * q) + Z
  have hQT : T * R ^ α + X ≤ Q := by linarith [show 0 ≤ Z / (e * q) by positivity]
  have hQ : 0 < Q := by positivity
  have hQq : Q * q = T * R ^ α * q + Z / e + Z * q := by simp only [Q]; field_simp
  have hQe : Z ≤ e * (Q * q) := by
    rw [hQq, show e * (T * R ^ α * q + Z / e + Z * q) = e * (T * R ^ α * q + Z * q) + Z by
      field_simp; ring]
    exact le_add_of_nonneg_left (by positivity)
  have hRB := rpow_mul_rhs_le hσ₀ hct hc₀ hc₂ hA hF hτ hτ1 hR hR1 hσ2 hα hασ₀ hσ
  -- comparison of the two parts
  have hcmp (z : E) (hz : z ∈ ball (0 : E) R) (z' : E) (hz' : z' ∈ ball (0 : E) R)
      (hfa : ∀ a, |f a z - f a z'| ≤ F * R) : signedIncrement (modelWeight d σ) univ u z z' ≤
        Lam / lam * signedIncrement (modelWeight d σ) univ u z' z + F * R / lam := by
    rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ hl]
    linarith [hsol.signedIncrement_le hσ2.le hl.le hlL hk hu (h82 (hR8 hz)) (h82 (hR8 hz')) hfa]
  have hf0 (z : E) (hz : z ∈ ball (0 : E) R) (a : ι) : |f a z - f a 0| ≤ F * R :=
    (hf1 a z (hR8 hz)).trans (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 hz).le hF)
  have h0R : (0 : E) ∈ ball (0 : E) R := mem_ball_self hR
  have hnR {z : E} (hz : z ∈ ball (0 : E) R) : ‖z‖ ≤ R := (mem_ball_zero_iff.1 hz).le
  have hPT (z : E) (hz : z ∈ ball (0 : E) (1 / 8)) :
      signedIncrement (annulusWeight d σ (τ * R)) (annulus d (τ * R) (1 / 4)) u z 0 ≤
        T * ‖z‖ ^ α + X := by
    have h1 := hΘ z (h82 hz) 0 (h82 h0)
    rw [incrementSize_eq_add hσ2.le hu (hi z hz) (hi 0 h0), sub_zero] at h1
    linarith [(hann z hz 0 h0).1, signedIncrement_nonneg hw₀ univ u 0 z]
  have hP := hdecay σ hσ hσ2 (annulusWeight d σ (τ * R)) u 3 (annulus d (τ * R) (1 / 4)) R Q _ Z K
    (isJumpWeight_annulusWeight (by linarith) hσ2 _) (measurableSet_annulus _ _) hu hi hR hR16 hQ
    (by positivity) (fun D hDs hDm ↦ hsol.isNonlocalPucciSub_centredAverage hd hσ₀ hσ hσ2 hα.le
      (by linarith) hl.le hlL hk hu hub hA hT.le hF huA hΘ hf2 (by positivity)
      ((mul_le_of_le_one_left hR.le hτ1).trans hR1) hDs hDm)
    (fun z hz ↦ by
      have h2 := (hann z (hR8 hz) 0 h0).1.trans (add_le_add_left (hcmp z hz 0 h0R (hf0 z hz)) _)
      have h3 := (hann 0 h0 z (hR8 hz)).2 (by simpa using hnR hz)
      have h4 := mul_le_mul_of_nonneg_left h2 (div_pos hl hL).le
      have h5 : lam / Lam * (Lam / lam * signedIncrement (modelWeight d σ) univ u 0 z +
          F * R / lam + X) = signedIncrement (modelWeight d σ) univ u 0 z +
            lam / Lam * (F * R / lam + X) := by field_simp; ring
      have h6 := mul_le_of_le_one_left (add_nonneg hFR hX) ((div_le_one hL).2 hlL)
      linarith)
    (fun z hz ↦ (hPT z (hR8 hz)).trans (le_trans (by
      have := hnR hz
      gcongr) hQT))
    (fun z hz8 hz ↦ (hPT z hz8).trans (by
      have h1 : (1 : ℝ) ≤ ‖z‖ / R := (one_le_div hR).2 hz
      have h2 : T * ‖z‖ ^ α = T * R ^ α * (‖z‖ / R) ^ α := by
        rw [mul_assoc, ← Real.mul_rpow hR.le (by positivity), mul_div_cancel₀ _ hR.ne']
      have h4 : X ≤ X * (‖z‖ / R) ^ γ := le_mul_of_one_le_right hX (Real.one_le_rpow h1 hγ.le)
      rw [h2]
      calc _ ≤ T * R ^ α * (‖z‖ / R) ^ γ + X * (‖z‖ / R) ^ γ := by gcongr
        _ = (T * R ^ α + X) * (‖z‖ / R) ^ γ := (add_mul _ _ _).symm
        _ ≤ _ := by gcongr))
    (hRB.trans (le_trans (by linarith) hQe)) hQe x hx
  -- conclusion
  have hxR : x ∈ ball (0 : E) R := ball_subset_ball
    (mul_le_of_le_one_left hR.le (pow_le_one₀ hμ.le hμ1.le)) hx
  have h1 := (hann x (hR8 hxR) 0 h0).2 (by simpa using hnR hxR)
  have h3 := hcmp 0 h0R x hxR fun a ↦ by rw [abs_sub_comm]; exact hf0 x hxR a
  have h4 : signedIncrement (modelWeight d σ) univ u x 0 ≤ T * R ^ α * q + Z / e + 2 * Z := by
    linarith [mul_le_of_le_one_right hZ0 hq1]
  have h5 := mul_le_mul_of_nonneg_left h4 (div_pos hL hl).le
  rw [incrementSize_eq_add hσ2.le hu (hi x (hR8 hxR)) (hi 0 h0)]
  have h7 : 0 ≤ (1 + Lam / lam) * (1 / e + 2) * (T * R ^ α * q) + Lam / lam * Z := by positivity
  have hZ : Z ≤ (2 * (ε * (A + T)) + C₂ * (A + F)) * R ^ α := by
    have hF1 : F * R / lam ≤ 1 / lam * F * R ^ α := by
      rw [show F * R / lam = 1 / lam * F * R by ring]
      gcongr
      exact Real.self_le_rpow_of_le_one hR.le hR1 hα1.le
    have h2 : 0 ≤ (c₂ * A + c₁ * F + 128 * c₀ / σ₀ * F + 1 / lam * A) * R ^ α := by positivity
    simp only [X, Y, Z, V, C₂]
    linarith
  have h9 : 0 ≤ (T * q + C₂ * (A + F)) * R ^ α := by positivity
  calc _ ≤ (1 + Lam / lam) * (T * R ^ α * q + Z / e + 2 * Z) + Z +
          ((1 + Lam / lam) * (1 / e + 2) * (T * R ^ α * q) + Lam / lam * Z) := by linarith
    _ = (1 + Lam / lam) * (1 / e + 3) * (T * R ^ α * q + Z) := by ring
    _ ≤ (1 + Lam / lam) * (1 / e + 3) *
          (2 * ((T * q + ε * (A + T) + C₂ * (A + F)) * R ^ α)) := by
        gcongr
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
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (Real.rpow_lt_one hμ.le hμ1 (sub_pos.2 hαγ))).const_mul (2 * C₀)
    rw [mul_zero] at h1
    exact (h1.eventually (ge_mem_nhds (half_pos hε))).exists
  have hμK : 0 < μ ^ K := pow_pos hμ K
  have hμK1 : μ ^ K ≤ 1 := pow_le_one₀ hμ.le hμ1.le
  set L : ℝ := 2 * C₀ / μ ^ K
  have hL : 0 ≤ L := by positivity
  obtain ⟨ε₁, hε₁, hε₁L⟩ := exists_pos_mul_lt (half_pos hε) L
  obtain ⟨C, hC, h⟩ := h α hα hα1 hαγ hασ₀ ε₁ hε₁
  refine ⟨L * (ε₁ + C), μ ^ K / 32, by positivity, by positivity, by linarith,
    fun σ hσ hσ2 k f u A F T₀ hA hF hT₀ hk hsol hu hub huA hΘ₀ hf1 hf2 x hx ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [incrementSize, Real.zero_rpow hα.ne']
  have hx0' : 0 < ‖x‖ := norm_pos_iff.2 hx0
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  obtain ⟨T, hTdef⟩ : ∃ T, T = T₀ + δ / ε := ⟨_, rfl⟩
  have hT : 0 < T := by rw [hTdef]; positivity
  have h1 := h σ hσ hσ2 k f u A F T hA hF hT hk hsol hu hub huA (fun x hx x' hx' ↦
      (hΘ₀ x hx x' hx').trans (mul_le_mul_of_nonneg_right
        (hTdef.ge.trans' (le_add_of_nonneg_right (by positivity))) (by positivity)))
    hf1 hf2 K (2 * ‖x‖ / μ ^ K) (by positivity) (by rw [div_le_iff₀ hμK]; linarith) x
    (by rw [mem_ball_zero_iff, mul_div_cancel₀ _ hμK.ne']; linarith)
  have h2 : (2 : ℝ) ^ α ≤ 2 := Real.rpow_le_self_of_one_le one_le_two hα1.le
  have h3 : (2 * ‖x‖ / μ ^ K) ^ α = 2 ^ α * ‖x‖ ^ α / (μ ^ K) ^ α := by
    rw [Real.div_rpow (by positivity) hμK.le, Real.mul_rpow two_pos.le hx0'.le]
  have h4 := Real.self_le_rpow_of_le_one hμK.le hμK1 hα1.le
  have h5 : (μ ^ γ) ^ K / (μ ^ K) ^ α = (μ ^ (γ - α)) ^ K := by
    rw [Real.rpow_sub hμ, div_pow, Real.rpow_pow_comm hμ.le α]
  have h6 : (2 * ‖x‖ / μ ^ K) ^ α ≤ 2 / μ ^ K * ‖x‖ ^ α := by
    rw [h3, div_mul_eq_mul_div]
    gcongr
  have h8 : 0 ≤ L * ε₁ * F * ‖x‖ ^ α := by positivity
  refine h1.trans ?_
  calc _ = C₀ * T * 2 ^ α * ((μ ^ γ) ^ K / (μ ^ K) ^ α) * ‖x‖ ^ α +
        C₀ * (ε₁ * (A + T) + C * (A + F)) * (2 * ‖x‖ / μ ^ K) ^ α := by rw [h3]; ring
    _ ≤ C₀ * T * 2 * (μ ^ (γ - α)) ^ K * ‖x‖ ^ α +
        C₀ * (ε₁ * (A + T) + C * (A + F)) * (2 / μ ^ K * ‖x‖ ^ α) := by
        rw [h5]
        gcongr
    _ = (2 * C₀ * (μ ^ (γ - α)) ^ K + L * ε₁) * (T * ‖x‖ ^ α) +
        (L * ε₁ * A + L * C * (A + F)) * ‖x‖ ^ α := by simp only [L]; ring
    _ ≤ (ε / 2 + ε / 2) * (T * ‖x‖ ^ α) + (L * ε₁ * A + L * C * (A + F)) * ‖x‖ ^ α := by gcongr
    _ = (ε * T₀ + L * (ε₁ + C) * (A + F)) * ‖x‖ ^ α - L * ε₁ * F * ‖x‖ ^ α + δ * ‖x‖ ^ α := by
        rw [add_halves, hTdef]
        field_simp
        ring
    _ ≤ (ε * T₀ + L * (ε₁ + C) * (A + F)) * ‖x‖ ^ α + δ := by
        linarith [mul_le_of_le_one_right hδ.le
          (Real.rpow_le_one hx0'.le (by linarith) hα.le : ‖x‖ ^ α ≤ 1)]

end EllipticRegularity

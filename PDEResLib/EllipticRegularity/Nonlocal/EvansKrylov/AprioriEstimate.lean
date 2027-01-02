import PDEResLib.EllipticRegularity.Nonlocal.EvansKrylov.UnitDecay

/-!
# The a priori estimate of the nonlocal Evans–Krylov theorem

Solutions `u` of concave nonlocal equations `inf_a (∫ δ(u, x, y) k_a(y) dy + f_a(x)) = 0` with rough
kernels, which are Hölder continuous on `ℝᵈ`, satisfy an interior estimate of order `σ + α`. The
qualitative hypothesis is that the increments of the second differences are of the order
`|x − x'|^α`; the constant of this hypothesis does not enter the estimate.

## Main results

* `IsPointwiseConcaveSol.comp_affine`: scaling of the equation.
* `exists_incrementSize_weighted_le`: the weighted estimate of the increments.
* `exists_evansKrylov_apriori`: the a priori estimate.

## References

* L. Caffarelli, L. Silvestre, *The Evans–Krylov theorem for nonlocal fully nonlinear equations*,
  Ann. of Math. 174 (2011), §9.
* J. Serra, *C^{σ+α} regularity for concave nonlocal fully nonlinear elliptic equations with rough
  kernels*, Calc. Var. Partial Differential Equations 54 (2015), Theorem 1.1.
-/

open MeasureTheory Metric Set PDEResLib
open scoped fwdDiff Pointwise

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

variable {ι : Type*} {σ σ₀ lam Lam F A T α : ℝ} {k f : ι → EuclideanSpace ℝ (Fin d) → ℝ}
  {u : EuclideanSpace ℝ (Fin d) → ℝ} {Ω Ω' : Set (EuclideanSpace ℝ (Fin d))}

/-- The size of the increments is at most the sum of the sizes of the second differences. -/
theorem incrementSize_le_add (hσ : σ ≤ 2) {x x' : E}
    (hx : Integrable fun y ↦ secondDiff u x y * nlKernel d σ y)
    (hx' : Integrable fun y ↦ secondDiff u x' y * nlKernel d σ y) :
    incrementSize σ u x x' ≤ secondDiffSize σ u x + secondDiffSize σ u x' := by
  have i1 := integrable_abs_mul_nlKernel hx
  have i2 := integrable_abs_mul_nlKernel hx'
  rw [incrementSize, secondDiffSize, secondDiffSize, ← mul_add, ← integral_add i1 i2]
  refine mul_le_mul_of_nonneg_left (integral_mono (integrable_abs_secondDiff_sub hx hx')
    (i1.add i2) fun y ↦ ?_) (by linarith)
  exact (mul_le_mul_of_nonneg_right (abs_sub _ _) (nlKernel_nonneg σ y)).trans_eq (add_mul _ _ _)

/-- **Scaling of the class of kernels**. -/
theorem IsJumpKernel.comp_smul {k : E → ℝ} (hk : IsJumpKernel σ lam Lam k) {r : ℝ} (hr : 0 < r) :
    IsJumpKernel σ lam Lam fun y ↦ r ^ ((d : ℝ) + σ) * k (r • y) where
  measurable := (hk.measurable.comp (measurable_const_smul r)).const_mul _
  lower y := by
    have h1 := mul_le_mul_of_nonneg_left (hk.lower (r • y))
      (by positivity : 0 ≤ r ^ ((d : ℝ) + σ))
    rwa [mul_left_comm, rpow_mul_nlKernel_smul σ hr] at h1
  upper y := by
    have h1 := mul_le_mul_of_nonneg_left (hk.upper (r • y))
      (by positivity : 0 ≤ r ^ ((d : ℝ) + σ))
    rwa [mul_left_comm _ (_ * _), rpow_mul_nlKernel_smul σ hr] at h1

/-- **Scaling of the integrals of second differences** against a kernel. -/
theorem integral_secondDiff_comp_affine_mul (v : E → ℝ) (k : E → ℝ) (σ : ℝ) (a z : E) {r : ℝ}
    (hr : 0 < r) :
    ∫ y, secondDiff (fun z ↦ v (a + r • z)) z y * (r ^ ((d : ℝ) + σ) * k (r • y)) =
      r ^ σ * ∫ y, secondDiff v (a + r • z) y * k y :=
  integral_secondDiff_comp_affine_kernel id v k σ a z hr

/-- **Scaling of concave nonlocal equations**. -/
theorem IsPointwiseConcaveSol.comp_affine (hu : IsPointwiseConcaveSol σ k f Ω u) {a : E} {r : ℝ}
    (hr : 0 < r) (hΩ : ∀ z ∈ Ω', a + r • z ∈ Ω) :
    IsPointwiseConcaveSol σ (fun i y ↦ r ^ ((d : ℝ) + σ) * k i (r • y))
      (fun i z ↦ r ^ σ * f i (a + r • z)) Ω' fun z ↦ u (a + r • z) := by
  have hrσ : 0 < r ^ σ := Real.rpow_pos_of_pos hr _
  have key (z : E) (i : ι) : (∫ y, secondDiff (fun z ↦ u (a + r • z)) z y *
      (r ^ ((d : ℝ) + σ) * k i (r • y))) + r ^ σ * f i (a + r • z) =
        r ^ σ * ((∫ y, secondDiff u (a + r • z) y * k i y) + f i (a + r • z)) := by
    rw [integral_secondDiff_comp_affine_mul u (k i) σ a z hr, mul_add]
  refine ⟨fun z hz ↦ ?_, fun z hz i ↦ ?_, fun z hz ε hε ↦ ?_⟩
  · simp only [secondDiff_comp_affine]
    exact integrable_comp_smul_mul_nlKernel hr (hu.integrable _ (hΩ z hz))
  · rw [key]
    exact mul_nonneg hrσ.le (hu.nonneg _ (hΩ z hz) i)
  · obtain ⟨i, hi⟩ := hu.exists_le _ (hΩ z hz) (ε / r ^ σ) (by positivity)
    exact ⟨i, by rwa [key, ← le_div_iff₀' hrσ]⟩

/-- **Scaling of concave nonlocal equations**, in the opposite direction. -/
theorem IsPointwiseConcaveSol.of_comp_affine {a : E} {r : ℝ} (hr : 0 < r)
    (hu : IsPointwiseConcaveSol σ (fun i y ↦ r ^ ((d : ℝ) + σ) * k i (r • y))
      (fun i z ↦ r ^ σ * f i (a + r • z)) Ω' fun z ↦ u (a + r • z))
    (hΩ : ∀ x ∈ Ω, r⁻¹ • (x - a) ∈ Ω') : IsPointwiseConcaveSol σ k f Ω u := by
  have h := hu.comp_affine (a := -(r⁻¹ • a)) (r := r⁻¹) (Ω' := Ω) (inv_pos.2 hr) fun x hx ↦ by
    rw [neg_add_eq_sub, ← smul_sub]
    exact hΩ x hx
  have e1 (x : E) : a + r • (-(r⁻¹ • a) + r⁻¹ • x) = x := by
    rw [neg_add_eq_sub, ← smul_sub, smul_inv_smul₀ hr.ne', add_sub_cancel]
  have e2 (q t : ℝ) : r⁻¹ ^ q * (r ^ q * t) = t := by
    rw [Real.inv_rpow hr.le, inv_mul_cancel_left₀ (by positivity)]
  simpa only [e1, e2, smul_inv_smul₀ hr.ne'] using h

/-- **Scaling of the data** from a ball `B(a, r)`, `r ≤ 1`, to the unit ball: Hölder continuity,
Lipschitz bounds and semiconcavity keep their constants. -/
theorem concave_data_comp_affine {a : E} {r : ℝ} (hσ : 0 ≤ σ) (hα : 0 ≤ α) (hA : 0 ≤ A) (hF : 0 ≤ F)
    (hr : 0 < r) (hr1 : r ≤ 1) (huh : ∀ x y, |u x - u y| ≤ A * ‖x - y‖ ^ α)
    (hf1 : ∀ i, ∀ x ∈ ball a r, ∀ x' ∈ ball a r, |f i x - f i x'| ≤ F * ‖x - x'‖)
    (hf2 : ∀ i, ∀ x ∈ ball a r, ∀ y, x + y ∈ ball a r → x - y ∈ ball a r →
      secondDiff (f i) x y ≤ F * ‖y‖ ^ 2) :
    (∀ x y, |u (a + r • x) - u (a + r • y)| ≤ A * ‖x - y‖ ^ α) ∧
    (∀ i, ∀ x ∈ ball (0 : E) 1, ∀ x' ∈ ball (0 : E) 1,
      |r ^ σ * f i (a + r • x) - r ^ σ * f i (a + r • x')| ≤ F * ‖x - x'‖) ∧
    ∀ i, ∀ x ∈ ball (0 : E) 1, ∀ y, x + y ∈ ball (0 : E) 1 → x - y ∈ ball (0 : E) 1 →
      secondDiff (fun z ↦ r ^ σ * f i (a + r • z)) x y ≤ F * ‖y‖ ^ 2 := by
  have hmem1 (z : E) (hz : z ∈ ball (0 : E) 1) : a + r • z ∈ ball a r := by
    simpa using add_smul_mem_ball hr a hz
  have hrσ0 : 0 < r ^ σ := Real.rpow_pos_of_pos hr _
  have hrσ1 : r ^ σ ≤ 1 := Real.rpow_le_one hr.le hr1 hσ
  refine ⟨fun x y ↦ ?_, fun i x hx x' hx' ↦ ?_, fun i x hx y hy hy' ↦ ?_⟩
  · refine (huh _ _).trans (mul_le_mul_of_nonneg_left ?_ hA)
    rw [norm_add_smul_sub_add_smul _ hr.le, Real.mul_rpow hr.le (norm_nonneg _)]
    exact mul_le_of_le_one_left (by positivity) (Real.rpow_le_one hr.le hr1 hα)
  · rw [← mul_sub, abs_mul, abs_of_pos hrσ0]
    refine (mul_le_of_le_one_left (abs_nonneg _) hrσ1).trans
      ((hf1 i _ (hmem1 x hx) _ (hmem1 x' hx')).trans ?_)
    rw [norm_add_smul_sub_add_smul _ hr.le]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hr1) hF
  · have e1 : a + r • (x + y) = a + r • x + r • y := by module
    have e2 : a + r • (x - y) = a + r • x - r • y := by module
    have h1 := hf2 i _ (hmem1 x hx) (r • y) (e1 ▸ hmem1 _ hy) (e2 ▸ hmem1 _ hy')
    rw [norm_smul, Real.norm_of_nonneg hr.le] at h1
    rw [secondDiff_const_mul, secondDiff_comp_affine]
    have h3 : (r * ‖y‖) ^ 2 ≤ ‖y‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) hr1) 2
    calc _ ≤ r ^ σ * (F * ‖y‖ ^ 2) := by gcongr; exact h1.trans (by gcongr)
      _ ≤ _ := mul_le_of_le_one_left (by positivity) hrσ1

/-- **The weighted bound of the increments**: `s^{σ+α} Θ(x, x₀) ≤ S |x − x₀|^α` with
`s = 3/4 − |x₀|`, for `|x − x₀| ≤ s/8`. -/
private def HasWeightedIncrementBound (σ α S : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ x₀ ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 4), ∀ x, ‖x - x₀‖ ≤ (3 / 4 - ‖x₀‖) / 8 →
    (3 / 4 - ‖x₀‖) ^ (σ + α) * incrementSize σ u x x₀ ≤ S * ‖x - x₀‖ ^ α

/-- Balls `B(a, r)` with `|a| + 16 r ≤ 3/4` are contained in the unit ball. -/
private theorem ball_subset_unitBall {a : E} {r : ℝ} (hr : 0 < r) (ha : ‖a‖ + 16 * r ≤ 3 / 4) :
    ball a r ⊆ ball (0 : E) 1 :=
  ball_subset_ball' (by rw [dist_zero_right]; linarith)

/-- The increments of the rescaled function `u(a + r ·)` in `B_{1/2}` from the weighted bound. -/
private theorem HasWeightedIncrementBound.comp_affine {S r : ℝ} {a : E}
    (hS : HasWeightedIncrementBound σ α S u) (hσ2 : σ ≤ 2) (hσα : 0 ≤ σ + α) (hr : 0 < r)
    (ha : ‖a‖ + 16 * r ≤ 3 / 4) : ∀ x ∈ ball (0 : E) (1 / 2), ∀ x' ∈ ball (0 : E) (1 / 2),
      incrementSize σ (fun z ↦ u (a + r • z)) x x' ≤ S * ‖x - x'‖ ^ α := by
  intro x hx x' hx'
  rw [mem_ball_zero_iff] at hx hx'
  have hn := norm_add_smul_sub_add_smul a hr.le x x'
  have h1 : ‖a + r • x'‖ ≤ ‖a‖ + r / 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    nlinarith
  have h2 : r * ‖x - x'‖ ≤ r := mul_le_of_le_one_right hr.le (by linarith [norm_sub_le x x'])
  have h3 := (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hr.le
    (by linarith : r ≤ 3 / 4 - ‖a + r • x'‖) hσα) (incrementSize_nonneg hσ2 u _ _)).trans
      (hS _ (mem_ball_zero_iff.2 (by linarith)) (a + r • x) (by linarith))
  rw [hn, Real.mul_rpow hr.le (norm_nonneg _), Real.rpow_add hr] at h3
  rw [incrementSize_comp_affine σ u a hr]
  refine le_of_mul_le_mul_left ?_ (Real.rpow_pos_of_pos hr α)
  linarith

/-- **Third differences** of the rescaled function `u(a + r ·)` from the weighted bound of the
increments. -/
private theorem exists_abs_fwdDiff_three_scaled_le (hd : 0 < d) (hσ₀ : 0 < σ₀) (hα : 0 < α)
    (hα1 : α < 1) : ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, σ₀ ≤ σ → σ < 2 →
      ∀ (A S r : ℝ) (u : E → ℝ) (a : E), 0 ≤ A → 0 ≤ S → 0 < r → ‖a‖ + 16 * r ≤ 3 / 4 →
        (∀ x y, |u x - u y| ≤ A * ‖x - y‖ ^ α) →
        (∀ x ∈ ball (0 : E) 1, Integrable fun y ↦ secondDiff u x y * nlKernel d σ y) →
        HasWeightedIncrementBound σ α S u → ∀ h : E, ‖h‖ < 1 / 24 → ∀ y ∈ ball (0 : E) (1 / 4),
          |Δ_[h]^[3] (fun z ↦ u (a + r • z)) y| ≤ C * (A + S) * ‖h‖ ^ (σ + α) := by
  obtain ⟨C, hC, h⟩ := exists_abs_fwdDiff_three_le_of_incrementSize_le (d := d) hd hσ₀ hα1
  refine ⟨C, hC, fun σ hσ hσ2 A S r u a hA hS hr ha huh hi hw ↦ ?_⟩
  have hu : Continuous u := continuous_of_abs_sub_le_rpow hα huh
  refine h σ hσ hσ2 α A S _ hα.le le_rfl hA hS (by fun_prop) (fun x y ↦ (huh _ _).trans ?_)
    (fun z hz ↦ ?_) (hw.comp_affine hσ2.le (by linarith) hr ha)
  · rw [norm_add_smul_sub_add_smul _ hr.le]
    gcongr
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [norm_nonneg a])
  · simp only [secondDiff_comp_affine]
    exact integrable_comp_smul_mul_nlKernel hr (hi _ (ball_subset_unitBall hr ha (by
      simpa using add_smul_mem_ball hr a (ball_subset_ball (by norm_num) hz : z ∈ ball (0 : E) 1))))

/-- **The size of the second differences** from the weighted bound `S` of the increments, with a
small factor in front of `S`. -/
private theorem exists_rpow_mul_secondDiffSize_le (hd : 0 < d) (hσ₀ : 0 < σ₀) (hα : 0 < α)
    (hα1 : α < 1) {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, σ₀ ≤ σ → σ < 2 →
      ∀ (A S r : ℝ) (u : E → ℝ) (a : E), 0 ≤ S → 0 < r → ‖a‖ + 16 * r ≤ 3 / 4 →
        (∀ x, |u x| ≤ A) → (∀ x y, |u x - u y| ≤ A * ‖x - y‖ ^ α) →
        (∀ x ∈ ball (0 : E) 1, Integrable fun y ↦ secondDiff u x y * nlKernel d σ y) →
        HasWeightedIncrementBound σ α S u →
          r ^ σ * secondDiffSize σ u a ≤ δ * (A + S) + C * A := by
  obtain ⟨C₃, hC₃, hthird⟩ := exists_abs_fwdDiff_three_scaled_le (d := d) hd hσ₀ hα hα1
  obtain ⟨C₄, hC₄, hint⟩ := exists_secondDiffSize_le (d := d) hd hσ₀ hα hα1
    (div_pos hδ hC₃) (by norm_num : (0 : ℝ) < 1 / 48)
  refine ⟨C₄, hC₄, fun σ hσ hσ2 A S r u a hS hr ha huA huh hi hw ↦ ?_⟩
  have hA : 0 ≤ A := (abs_nonneg _).trans (huA 0)
  have hu : Continuous u := continuous_of_abs_sub_le_rpow hα huh
  have h5 := (hint σ hσ hσ2 (fun z ↦ u (a + r • z)) 0 A (C₃ * (A + S)) hA (by positivity)
    (by fun_prop : Continuous fun z ↦ u (a + r • z)).aestronglyMeasurable (fun y ↦ huA _)
    fun y hy z hz ↦ hthird σ hσ hσ2 A S r u a hA hS hr ha huh hi hw y (by linarith) z
      (ball_subset_ball (by norm_num) hz)).2
  rw [secondDiffSize_comp_affine σ u a hr, smul_zero, add_zero] at h5
  refine h5.trans (le_of_eq ?_)
  field_simp

/-- **Absorption**: if the weighted bound `S` implies the weighted bound `S/2 + b`, then the
weighted bound `2 b` holds, provided that the increments have some Hölder bound. -/
private theorem hasWeightedIncrementBound_of_absorb {b : ℝ} (hσ : σ ≤ 2) (hσα : 0 ≤ σ + α)
    (hα : 0 < α) (hT : ∃ T₀, ∀ x ∈ ball (0 : E) (3 / 4), ∀ x' ∈ ball (0 : E) (3 / 4),
      incrementSize σ u x x' ≤ T₀ * ‖x - x'‖ ^ α)
    (h : ∀ S, 0 ≤ S → HasWeightedIncrementBound σ α S u →
      HasWeightedIncrementBound σ α (S / 2 + b) u) : HasWeightedIncrementBound σ α (2 * b) u := by
  obtain ⟨T₀, hT₀⟩ := hT
  have hΘ0 := incrementSize_nonneg (d := d) hσ u
  let X : Set (E × E) := {p | p.1 ∈ ball (0 : E) (3 / 4) ∧ p.2 ≠ p.1 ∧
    ‖p.2 - p.1‖ ≤ (3 / 4 - ‖p.1‖) / 8}
  let w : E × E → ℝ := fun p ↦
    (3 / 4 - ‖p.1‖) ^ (σ + α) * incrementSize σ u p.2 p.1 / ‖p.2 - p.1‖ ^ α
  have hpos (p : E × E) (hp : p ∈ X) : 0 < ‖p.2 - p.1‖ ^ α :=
    Real.rpow_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hp.2.1)) _
  -- the weighted bound as a bound of the quotient `w`
  have hiff (S : ℝ) : HasWeightedIncrementBound σ α S u ↔ ∀ p ∈ X, w p ≤ S := by
    refine ⟨fun hS p hp ↦ (div_le_iff₀ (hpos p hp)).2 (hS _ hp.1 _ hp.2.2), fun hS x₀ hx₀ x hx ↦ ?_⟩
    rcases eq_or_ne x x₀ with rfl | hne
    · simp [incrementSize, Real.zero_rpow hα.ne']
    · exact (div_le_iff₀ (hpos (x₀, x) ⟨hx₀, hne, hx⟩)).1 (hS (x₀, x) ⟨hx₀, hne, hx⟩)
  have h1 := le_div_of_forall_le_mul_add (s := X) (a := w) (θ := 1 / 2) (S₀ := |T₀|) (b := b)
    (by norm_num) ((hiff _).1 fun x₀ hx₀ x hx ↦ ?_) fun S hS p hp ↦ ?_
  · exact (hiff _).2 fun p hp ↦ (h1 p hp).trans_eq (by ring)
  · have hx₀' := mem_ball_zero_iff.1 hx₀
    calc _ ≤ incrementSize σ u x x₀ := mul_le_of_le_one_left (hΘ0 _ _)
          (Real.rpow_le_one (by linarith) (by linarith [norm_nonneg x₀]) hσα)
      _ ≤ T₀ * ‖x - x₀‖ ^ α := hT₀ _ (mem_ball_zero_iff.2
          (by linarith [norm_sub_norm_le x x₀])) _ hx₀
      _ ≤ |T₀| * ‖x - x₀‖ ^ α := by gcongr; exact le_abs_self _
  · have hw0 : 0 ≤ w p := by
      have := hΘ0 p.2 p.1
      have := mem_ball_zero_iff.1 hp.1
      exact div_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _) (hΘ0 _ _)) (hpos p hp).le
    exact ((hiff _).1 (h S (hw0.trans (hS p hp)) ((hiff S).2 hS)) p hp).trans_eq (by ring)

/-- **The weighted estimate of the increments**: `s^{σ+α} Θ(x, x₀) ≤ C (A + F) |x − x₀|^α` with
`s = 3/4 − |x₀|`, for `|x − x₀| ≤ s/8`. -/
theorem exists_incrementSize_weighted_le (hd : 0 < d) (hl : 0 < lam) (hlL : lam ≤ Lam)
    (hσ₀ : 0 < σ₀) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ α : ℝ, 0 < α → α < 1 → α < γ → α ≤ σ₀ / 2 →
      ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, σ₀ ≤ σ → σ < 2 →
      ∀ (k f : ι → E → ℝ) (u : E → ℝ) (A F : ℝ), 0 ≤ F →
        (∀ i, IsJumpKernel σ lam Lam (k i)) → IsPointwiseConcaveSol σ k f (ball 0 1) u →
        (∀ x, |u x| ≤ A) → (∀ x y, |u x - u y| ≤ A * ‖x - y‖ ^ α) →
        (∀ i, ∀ x ∈ ball (0 : E) 1, ∀ x' ∈ ball (0 : E) 1, |f i x - f i x'| ≤ F * ‖x - x'‖) →
        (∀ i, ∀ x ∈ ball (0 : E) 1, ∀ y, x + y ∈ ball (0 : E) 1 → x - y ∈ ball (0 : E) 1 →
          secondDiff (f i) x y ≤ F * ‖y‖ ^ 2) →
        (∃ T₀, ∀ x ∈ ball (0 : E) (3 / 4), ∀ x' ∈ ball (0 : E) (3 / 4),
          incrementSize σ u x x' ≤ T₀ * ‖x - x'‖ ^ α) →
        ∀ x₀ ∈ ball (0 : E) (3 / 4), ∀ x, ‖x - x₀‖ ≤ (3 / 4 - ‖x₀‖) / 8 →
          (3 / 4 - ‖x₀‖) ^ (σ + α) * incrementSize σ u x x₀ ≤ C * (A + F) * ‖x - x₀‖ ^ α := by
  obtain ⟨γ, hγ, hunit⟩ := exists_incrementSize_le_unit (ι := ι) (d := d) hd hl hlL hσ₀
  refine ⟨γ, hγ, fun α hα hα1 hαγ hασ₀ ↦ ?_⟩
  obtain ⟨C₁, κ₀, hC₁, hκ₀, hκ₀1, hunit⟩ := hunit α hα hα1 hαγ hασ₀ (1 / 16384) (by norm_num)
  set δ : ℝ := κ₀ / 81920 with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨C₄, hC₄, hsize⟩ := exists_rpow_mul_secondDiffSize_le (d := d) hd hσ₀ hα hα1 hδ0
  refine ⟨2 * (4096 * (C₁ + 5 / κ₀ * (δ + C₄))), by positivity,
    fun σ hσ hσ2 k f u A F hF hk hsol huA huh hf1 hf2 hT ↦ ?_⟩
  have hσ' : 0 < σ := hσ₀.trans_le hσ
  have hσα : 0 ≤ σ + α := by linarith
  have hA : 0 ≤ A := (abs_nonneg _).trans (huA 0)
  have hu : Continuous u := continuous_of_abs_sub_le_rpow hα huh
  rw [mul_assoc 2]
  refine hasWeightedIncrementBound_of_absorb hσ2.le hσα hα hT fun S hS0 hS a ha x hxa ↦ ?_
  rw [mem_ball_zero_iff] at ha
  obtain ⟨r, hr⟩ : ∃ r, r = (3 / 4 - ‖a‖) / 16 := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; linarith
  have hr16 : 3 / 4 - ‖a‖ = 16 * r := by rw [hr]; ring
  have hsr : (3 / 4 - ‖a‖) ^ (σ + α) ≤ 4096 * r ^ (σ + α) := by
    rw [hr16, Real.mul_rpow (by norm_num) hr0.le]
    gcongr
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith : σ + α ≤ (3 : ℝ))).trans_eq (by norm_num)
  -- it suffices to bound the increment at the scale `r`
  suffices h : r ^ α * (r ^ σ * incrementSize σ u x a) ≤
      (S / 8192 + (C₁ + 5 / κ₀ * (δ + C₄)) * (A + F)) * ‖x - a‖ ^ α by
    calc _ ≤ 4096 * r ^ (σ + α) * incrementSize σ u x a :=
          mul_le_mul_of_nonneg_right hsr (incrementSize_nonneg hσ2.le u x a)
      _ = 4096 * (r ^ α * (r ^ σ * incrementSize σ u x a)) := by rw [Real.rpow_add hr0]; ring
      _ ≤ 4096 * ((S / 8192 + (C₁ + 5 / κ₀ * (δ + C₄)) * (A + F)) * ‖x - a‖ ^ α) := by gcongr
      _ = _ := by ring
  rcases le_or_gt ‖x - a‖ (κ₀ * r) with hnear | hfar
  · have hsub := ball_subset_unitBall (a := a) hr0 (by linarith)
    have hmem (z : E) (hz : z ∈ ball (0 : E) 1) : a + r • z ∈ ball a r := by
      simpa using add_smul_mem_ball hr0 a hz
    obtain ⟨g1, g2, g3⟩ := concave_data_comp_affine hσ'.le hα.le hA hF hr0
      (by linarith [norm_nonneg a]) huh (fun i x hx x' hx' ↦ hf1 i x (hsub hx) x' (hsub hx'))
      fun i x hx y hy hy' ↦ hf2 i x (hsub hx) y (hsub hy) (hsub hy')
    have g4 (i : ι) (z : E) (hz : z ∈ ball (0 : E) (1 / 8)) :
        |r ^ σ * f i (a + r • z) - r ^ σ * f i (a + r • (0 : E))| ≤ F * ‖z‖ := by
      simpa only [sub_zero] using g2 i z (ball_subset_ball (by norm_num) hz) 0
        (mem_ball_self one_pos)
    have g6 := hunit σ hσ hσ2 _ _ _ A F S hA hF hS0 (fun i ↦ (hk i).comp_smul hr0)
      (hsol.comp_affine hr0 fun z hz ↦ hsub (hmem z (ball_subset_ball (by norm_num) hz)))
      (by fun_prop) ⟨A, fun y ↦ huA _⟩ g1 (hS.comp_affine hσ2.le hσα hr0 (by linarith))
      g4 (fun i z hz y hy ↦ by
        rw [mem_ball_zero_iff] at hz hy
        exact g3 i z (mem_ball_zero_iff.2 (by linarith)) y
          (mem_ball_zero_iff.2 (by linarith [norm_add_le z y]))
          (mem_ball_zero_iff.2 (by linarith [norm_sub_le z y]))) (r⁻¹ • (x - a)) (by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hr0]
        linarith)
    rw [incrementSize_comp_affine σ u a hr0, smul_inv_smul₀ hr0.ne', add_sub_cancel, smul_zero,
      add_zero, norm_smul, Real.norm_of_nonneg (by positivity), Real.mul_rpow (by positivity)
      (norm_nonneg _), Real.inv_rpow hr0.le] at g6
    have h1 : 0 ≤ (S / 16384 + 5 / κ₀ * (δ + C₄) * (A + F)) * ‖x - a‖ ^ α := by positivity
    calc _ ≤ _ := mul_le_mul_of_nonneg_left g6 (Real.rpow_nonneg hr0.le α)
      _ = (1 / 16384 * S + C₁ * (A + F)) * ‖x - a‖ ^ α := by field_simp
      _ ≤ _ := by linarith
  · have hx1 : ‖x‖ ≤ ‖a‖ + 2 * r := by linarith [norm_sub_norm_le x a]
    have g1 := hsize σ hσ hσ2 A S r u a hS0 hr0 (by linarith) huA huh hsol.integrable hS
    have g2 := hsize σ hσ hσ2 A S (r / 2) u x hS0 (by positivity) (by linarith) huA huh
      hsol.integrable hS
    have g3 : r ^ σ ≤ 4 * (r / 2) ^ σ := by
      rw [Real.div_rpow hr0.le two_pos.le, mul_div_assoc', le_div_iff₀ (by positivity), mul_comm]
      gcongr
      exact two_rpow_le_four hσ2.le
    have g4 : r ^ σ * incrementSize σ u x a ≤ 5 * (δ * (A + S) + C₄ * A) := by
      have g6 := mul_le_mul_of_nonneg_left (incrementSize_le_add (u := u) hσ2.le
        (hsol.integrable x (mem_ball_zero_iff.2 (by linarith)))
        (hsol.integrable a (mem_ball_zero_iff.2 (by linarith)))) (Real.rpow_nonneg hr0.le σ)
      linarith [mul_le_mul_of_nonneg_right g3 (secondDiffSize_nonneg hσ2.le u x)]
    have g8 : r ^ α ≤ κ₀⁻¹ * ‖x - a‖ ^ α := by
      have g9 := Real.self_le_rpow_of_le_one hκ₀.le (by linarith) hα1.le
      have g10 := Real.rpow_le_rpow (by positivity) hfar.le hα.le
      rw [Real.mul_rpow hκ₀.le hr0.le] at g10
      rw [le_inv_mul_iff₀ hκ₀]
      exact (mul_le_mul_of_nonneg_right g9 (by positivity)).trans g10
    have g11 : 0 ≤ (S / 16384 + (5 / κ₀ * (δ + C₄) * F + C₁ * (A + F))) * ‖x - a‖ ^ α := by
      positivity
    calc _ ≤ κ₀⁻¹ * ‖x - a‖ ^ α * (5 * (δ * (A + S) + C₄ * A)) :=
          mul_le_mul g8 g4 (mul_nonneg (by positivity) (incrementSize_nonneg hσ2.le u x a))
            (by positivity)
      _ = (S / 16384 + 5 / κ₀ * (δ + C₄) * A) * ‖x - a‖ ^ α := by
          simp only [hδ]
          field_simp
          ring
      _ ≤ _ := by linarith

/-- **The a priori estimate of the nonlocal Evans–Krylov theorem.** Let `u` solve
`inf_i (∫ δ(u, x, y) k_i(y) dy + f_i(x)) = 0` in `B_1`, with kernels comparable to
`(2 − σ) |y|^{−d−σ}` and without any regularity, and `f_i` Lipschitz continuous and semiconcave with
the constant `F`. Let `|u| ≤ A` and `|u(x) − u(y)| ≤ A |x − y|^α` on `ℝᵈ`. If the increments of the
second differences are of the order `|x − x'|^α` in `B_{3/4}`, with a constant which does not enter
the estimate, then `|Δ_h³ u| ≤ C (A + F) |h|^{σ+α}` in `B_{1/2}`, and the size of the second
differences is at most `C (A + F)` there. The constant is uniform for `σ ∈ [σ₀, 2)`. -/
theorem exists_evansKrylov_apriori (hd : 0 < d) (hl : 0 < lam) (hlL : lam ≤ Lam)
    (hσ₀ : 0 < σ₀) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ α : ℝ, 0 < α → α < 1 → α < γ → α ≤ σ₀ / 2 →
      ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, σ₀ ≤ σ → σ < 2 →
      ∀ (k f : ι → E → ℝ) (u : E → ℝ) (A F : ℝ), 0 ≤ F →
        (∀ i, IsJumpKernel σ lam Lam (k i)) → IsPointwiseConcaveSol σ k f (ball 0 1) u →
        (∀ x, |u x| ≤ A) → (∀ x y, |u x - u y| ≤ A * ‖x - y‖ ^ α) →
        (∀ i, ∀ x ∈ ball (0 : E) 1, ∀ x' ∈ ball (0 : E) 1, |f i x - f i x'| ≤ F * ‖x - x'‖) →
        (∀ i, ∀ x ∈ ball (0 : E) 1, ∀ y, x + y ∈ ball (0 : E) 1 → x - y ∈ ball (0 : E) 1 →
          secondDiff (f i) x y ≤ F * ‖y‖ ^ 2) →
        (∃ T₀, ∀ x ∈ ball (0 : E) (3 / 4), ∀ x' ∈ ball (0 : E) (3 / 4),
          incrementSize σ u x x' ≤ T₀ * ‖x - x'‖ ^ α) →
        ∀ x ∈ ball (0 : E) (1 / 2), secondDiffSize σ u x ≤ C * (A + F) ∧
          ∀ h : E, |Δ_[h]^[3] u x| ≤ C * (A + F) * ‖h‖ ^ (σ + α) := by
  obtain ⟨γ, hγ, hw⟩ := exists_incrementSize_weighted_le (ι := ι) (d := d) hd hl hlL hσ₀
  refine ⟨γ, hγ, fun α hα hα1 hαγ hασ₀ ↦ ?_⟩
  obtain ⟨C₁, hC₁, hw⟩ := hw α hα hα1 hαγ hασ₀
  obtain ⟨C₃, hC₃, hthird⟩ := exists_abs_fwdDiff_three_scaled_le (d := d) hd hσ₀ hα hα1
  obtain ⟨C₄, hC₄, hsize⟩ := exists_rpow_mul_secondDiffSize_le (d := d) hd hσ₀ hα hα1 one_pos
  set c₆ : ℝ := (1 + (1 / 1536 : ℝ)⁻¹) ^ 3
  have hc₆ : 0 < c₆ := by positivity
  refine ⟨262144 * (C₃ * (1 + C₁)) + 4096 * (1 + C₁ + C₄) + 8 * c₆, by positivity,
    fun σ hσ hσ2 k f u A F hF hk hsol huA huh hf1 hf2 hT x hx ↦ ?_⟩
  have hw : HasWeightedIncrementBound σ α (C₁ * (A + F)) u :=
    hw σ hσ hσ2 k f u A F hF hk hsol huA huh hf1 hf2 hT
  have hA : 0 ≤ A := (abs_nonneg _).trans (huA 0)
  have hr : (0 : ℝ) < 1 / 64 := by norm_num
  have hx64 : ‖x‖ + 16 * (1 / 64) ≤ 3 / 4 := by linarith [mem_ball_zero_iff.1 hx]
  refine ⟨?_, fun h ↦ ?_⟩
  · have h6 := hsize σ hσ hσ2 A _ _ u x (by positivity) hr hx64 huA huh hsol.integrable hw
    have h7 : (1 / 4096 : ℝ) ≤ (1 / 64) ^ σ :=
      (by norm_num : (1 / 4096 : ℝ) = (1 / 64) ^ (2 : ℝ)).trans_le
        (Real.rpow_le_rpow_of_exponent_ge hr (by norm_num) hσ2.le)
    have h8 := mul_le_mul_of_nonneg_right h7 (secondDiffSize_nonneg (d := d) hσ2.le u x)
    have h9 : 0 ≤ (262144 * (C₃ * (1 + C₁)) + 8 * c₆) * (A + F) + 4096 * (1 + C₄) * F := by
      positivity
    linarith
  · have hhσ : 0 ≤ ‖h‖ ^ (σ + α) := by positivity
    rcases lt_or_ge ‖h‖ (1 / 1536) with hh | hh
    · have hn : ‖(64 : ℝ) • h‖ = 64 * ‖h‖ := by rw [norm_smul, Real.norm_ofNat]
      have h6 := hthird σ hσ hσ2 A _ _ u x hA (by positivity) hr hx64 huh hsol.integrable hw
        ((64 : ℝ) • h) (by rw [hn]; linarith) 0 (mem_ball_self (by norm_num))
      rw [fwdDiff_iter_comp_affine, smul_zero, add_zero, smul_smul, hn,
        show (1 / 64 : ℝ) * 64 = 1 by norm_num, one_smul] at h6
      have h7 : (64 * ‖h‖) ^ (σ + α) ≤ 262144 * ‖h‖ ^ (σ + α) := by
        rw [Real.mul_rpow (by norm_num) (norm_nonneg h)]
        gcongr
        exact (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (by linarith : σ + α ≤ (3 : ℝ))).trans_eq (by norm_num)
      have h8 : 0 ≤ ((4096 * (1 + C₁ + C₄) + 8 * c₆) * (A + F) + 262144 * C₃ * F) *
        ‖h‖ ^ (σ + α) := by positivity
      calc _ ≤ C₃ * (A + C₁ * (A + F)) * (262144 * ‖h‖ ^ (σ + α)) := h6.trans (by gcongr)
        _ ≤ _ := by linarith
    · refine (abs_fwdDiff_three_le_of_le (β := σ + α) huA (by norm_num) (by linarith)
        (by linarith) hh x).trans ?_
      have h8 : 0 ≤ ((262144 * (C₃ * (1 + C₁)) + 4096 * (1 + C₁ + C₄)) * (A + F) + 8 * c₆ * F) *
        ‖h‖ ^ (σ + α) := by positivity
      change 8 * A * c₆ * _ ≤ _
      linarith

/-- **The a priori estimate at the centre of a ball** `B(a, r)`, `r ≤ 1`: the increments of the
second differences, the size of the second differences, and the third differences. -/
theorem exists_evansKrylov_apriori_ball (hd : 0 < d) (hl : 0 < lam) (hlL : lam ≤ Lam)
    (hσ₀ : 0 < σ₀) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ α : ℝ, 0 < α → α < 1 → α < γ → α ≤ σ₀ / 2 → ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, σ₀ ≤ σ → σ < 2 →
      ∀ (k f : ι → E → ℝ) (u : E → ℝ) (A F : ℝ) (a : E), 0 ≤ F →
        (∀ i, IsJumpKernel σ lam Lam (k i)) → IsPointwiseConcaveSol σ k f (ball a r) u →
        (∀ x, |u x| ≤ A) → (∀ x y, |u x - u y| ≤ A * ‖x - y‖ ^ α) →
        (∀ i, ∀ x ∈ ball a r, ∀ x' ∈ ball a r, |f i x - f i x'| ≤ F * ‖x - x'‖) →
        (∀ i, ∀ x ∈ ball a r, ∀ y, x + y ∈ ball a r → x - y ∈ ball a r →
          secondDiff (f i) x y ≤ F * ‖y‖ ^ 2) →
        (∃ T₀, ∀ x ∈ ball a (3 / 4 * r), ∀ x' ∈ ball a (3 / 4 * r),
          incrementSize σ u x x' ≤ T₀ * ‖x - x'‖ ^ α) →
        (∀ x, ‖x - a‖ ≤ 3 / 32 * r → incrementSize σ u x a ≤ C * (A + F) * ‖x - a‖ ^ α) ∧
          secondDiffSize σ u a ≤ C * (A + F) ∧
          ∀ h : E, |Δ_[h]^[3] u a| ≤ C * (A + F) * ‖h‖ ^ (σ + α) := by
  obtain ⟨γ₁, hγ₁, hw⟩ := exists_incrementSize_weighted_le (ι := ι) (d := d) hd hl hlL hσ₀
  obtain ⟨γ₂, hγ₂, hap⟩ := exists_evansKrylov_apriori (ι := ι) (d := d) hd hl hlL hσ₀
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun α hα hα1 hαγ hασ₀ r hr hr1 ↦ ?_⟩
  obtain ⟨C₁, hC₁, hw⟩ := hw α hα hα1 (hαγ.trans_le (min_le_left _ _)) hασ₀
  obtain ⟨C₂, hC₂, hap⟩ := hap α hα hα1 (hαγ.trans_le (min_le_right _ _)) hασ₀
  refine ⟨(4 * C₁ + C₂) * (r ^ 3)⁻¹, by positivity,
    fun σ hσ hσ2 k f u A F a hF hk hsol huA huh hf1 hf2 ⟨T₀, hT⟩ ↦ ?_⟩
  have hσ0 : 0 < σ := hσ₀.trans_le hσ
  have hA : 0 ≤ A := (abs_nonneg _).trans (huA 0)
  have hrσ0 : 0 < r ^ σ := Real.rpow_pos_of_pos hr _
  -- the data in the unit ball
  have hmem1 (z : E) (hz : z ∈ ball (0 : E) 1) : a + r • z ∈ ball a r := by
    simpa using add_smul_mem_ball hr a hz
  have g1 := hsol.comp_affine hr hmem1
  obtain ⟨g2, g3, g4⟩ := concave_data_comp_affine hσ0.le hα.le hA hF hr hr1 huh hf1 hf2
  have g5 : ∃ T₀, ∀ x ∈ ball (0 : E) (3 / 4), ∀ x' ∈ ball (0 : E) (3 / 4),
      incrementSize σ (fun z ↦ u (a + r • z)) x x' ≤ T₀ * ‖x - x'‖ ^ α := by
    refine ⟨r ^ σ * (T₀ * r ^ α), fun x hx x' hx' ↦ ?_⟩
    have hmem {z : E} (hz : z ∈ ball (0 : E) (3 / 4)) : a + r • z ∈ ball a (3 / 4 * r) := by
      rw [mul_comm]
      exact add_smul_mem_ball hr a hz
    have h1 := hT _ (hmem hx) _ (hmem hx')
    rw [norm_add_smul_sub_add_smul _ hr.le, Real.mul_rpow hr.le (norm_nonneg _)] at h1
    rw [incrementSize_comp_affine σ u a hr]
    exact (mul_le_mul_of_nonneg_left h1 hrσ0.le).trans_eq (by ring)
  have hk' := fun i ↦ (hk i).comp_smul hr
  have h1 := hw σ hσ hσ2 _ _ _ A F hF hk' g1 (fun x ↦ huA _) g2 g3 g4 g5 0
    (mem_ball_self (by norm_num))
  obtain ⟨h2, h3⟩ := hap σ hσ hσ2 _ _ _ A F hF hk' g1 (fun x ↦ huA _) g2 g3 g4 g5 0
    (mem_ball_self (by norm_num))
  -- back to the ball `B(a, r)`
  have hr3 {s X Y : ℝ} (hs3 : s ≤ 3) (hX : 0 ≤ X) (h : r ^ s * Y ≤ X) : Y ≤ (r ^ 3)⁻¹ * X := by
    rw [← le_inv_mul_iff₀ (by positivity)] at h
    refine h.trans (mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) ?_) hX)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hr hr1 (by exact_mod_cast hs3)
  have hinv (q : ℝ) (v : E) : ‖r⁻¹ • v‖ ^ q = (r ^ q)⁻¹ * ‖v‖ ^ q := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), Real.mul_rpow (by positivity)
      (norm_nonneg _), Real.inv_rpow hr.le]
  refine ⟨fun x hx ↦ ?_, ?_, fun h ↦ ?_⟩
  · have h4 := h1 (r⁻¹ • (x - a)) (by
      rw [sub_zero, norm_smul, Real.norm_of_nonneg (by positivity), norm_zero, inv_mul_le_iff₀ hr]
      linarith)
    rw [incrementSize_comp_affine σ u a hr, smul_inv_smul₀ hr.ne', add_sub_cancel, smul_zero,
      add_zero, sub_zero, norm_zero, sub_zero, hinv] at h4
    have h5 : (1 / 4 : ℝ) ≤ (3 / 4) ^ (σ + α) :=
      (by norm_num : (1 / 4 : ℝ) ≤ (3 / 4) ^ (3 : ℝ)).trans
        (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith))
    have h6 := (mul_le_mul_of_nonneg_right h5 (mul_nonneg hrσ0.le
      (incrementSize_nonneg (d := d) hσ2.le u x a))).trans h4
    have h7 : r ^ (σ + α) * incrementSize σ u x a ≤ 4 * C₁ * (A + F) * ‖x - a‖ ^ α := by
      have h10 := mul_le_mul_of_nonneg_left h6 (Real.rpow_nonneg hr.le α)
      have h11 : r ^ α * (C₁ * (A + F) * ((r ^ α)⁻¹ * ‖x - a‖ ^ α)) =
          C₁ * (A + F) * ‖x - a‖ ^ α := by field_simp
      rw [h11] at h10
      rw [Real.rpow_add hr]
      linarith
    have h9 : 0 ≤ C₂ * (r ^ 3)⁻¹ * (A + F) * ‖x - a‖ ^ α := by positivity
    linarith [hr3 (by linarith) (by positivity) h7]
  · rw [secondDiffSize_comp_affine σ u a hr, smul_zero, add_zero] at h2
    have h5 : 0 ≤ 4 * C₁ * (r ^ 3)⁻¹ * (A + F) := by positivity
    linarith [hr3 (by linarith) (by positivity) h2]
  · have h4 := h3 (r⁻¹ • h)
    rw [fwdDiff_iter_comp_affine, smul_zero, add_zero, smul_inv_smul₀ hr.ne', hinv, mul_left_comm,
      le_inv_mul_iff₀ (by positivity)] at h4
    have h6 : 0 ≤ 4 * C₁ * (r ^ 3)⁻¹ * (A + F) * ‖h‖ ^ (σ + α) := by positivity
    linarith [hr3 (by linarith) (by positivity) h4]

end EllipticRegularity

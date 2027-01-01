import PDEResLib.EllipticRegularity.Nonlocal.EvansKrylov.ConcaveOperator

/-!
# The size of the increments of the second differences

The quantity `Θ(x, x') = (2 − σ) ∫ |δ(u, x, y) − δ(u, x', y)| |y|^{−d−σ} dy` controls the increments
of all linear operators of order `σ` applied to `u`. A bound `Θ(x, x') ≤ T |x − x'|^α` gives, by the
linear Schauder estimate, a bound of the third differences of `u` by `|h|^{σ+α}`. The third
differences compare the second differences for the displacements `y` and `2 y`. As a consequence the
integral over small displacements is determined, up to a small error, by the integral over an
annulus.

## Main results

* `exists_abs_fwdDiff_three_le_of_incrementSize_le`: third differences.
* `abs_setIntegral_posPart_sub_le`: the integrals over `|y| < ρ` and over `|y| < 2ρ`.
* `farIncrement_le`: the part of the integral over `|y| ≥ r`.
-/

open MeasureTheory Metric Set PDEResLib
open scoped fwdDiff Pointwise

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

variable {σ α A T : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}

/-- The size `(2 − σ) ∫ |δ(u, x, y) − δ(u, x', y)| |y|^{−d−σ} dy` of the increment of the second
differences between two points. -/
def incrementSize (σ : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) (x x' : EuclideanSpace ℝ (Fin d)) :
    ℝ :=
  (2 - σ) * ∫ y, |secondDiff u x y - secondDiff u x' y| * nlKernel d σ y

/-- The increments of the second differences are integrable against the kernel. -/
theorem integrable_abs_secondDiff_sub {x x' : E}
    (hx : Integrable fun y ↦ secondDiff u x y * nlKernel d σ y)
    (hx' : Integrable fun y ↦ secondDiff u x' y * nlKernel d σ y) :
    Integrable fun y ↦ |secondDiff u x y - secondDiff u x' y| * nlKernel d σ y :=
  integrable_abs_mul_nlKernel ((hx.sub hx').congr (.of_forall fun _ ↦ (sub_mul _ _ _).symm))

/-- The size of the increments is nonnegative. -/
theorem incrementSize_nonneg (hσ : σ ≤ 2) (u : E → ℝ) (x x' : E) : 0 ≤ incrementSize σ u x x' :=
  mul_nonneg (by linarith) (integral_nonneg fun y ↦ mul_nonneg (abs_nonneg _) (nlKernel_nonneg σ y))

/-- The size of the increments is symmetric. -/
theorem incrementSize_comm (σ : ℝ) (u : E → ℝ) (x x' : E) :
    incrementSize σ u x x' = incrementSize σ u x' x := by
  simp only [incrementSize, abs_sub_comm]

/-- The kernel `|y|^{−d−σ}` under dilations: integrability. -/
theorem integrable_comp_smul_mul_nlKernel {G : E → ℝ} {r : ℝ} (hr : 0 < r)
    (hG : Integrable fun y ↦ G y * nlKernel d σ y) :
    Integrable fun y ↦ G (r • y) * nlKernel d σ y :=
  ((hG.comp_smul hr.ne').const_mul (r ^ ((d : ℝ) + σ))).congr (.of_forall fun y ↦ by
    simp only [mul_left_comm _ (G _), rpow_mul_nlKernel_smul σ hr y])

/-- The kernel `|y|^{−d−σ}` under dilations: the integral is multiplied by `r^σ`. -/
theorem setIntegral_comp_smul_mul_nlKernel (σ : ℝ) (G : E → ℝ) (s : Set E) {r : ℝ} (hr : 0 < r) :
    ∫ y in s, G (r • y) * nlKernel d σ y = r ^ σ * ∫ y in r • s, G y * nlKernel d σ y := by
  have h (y : E) : G (r • y) * nlKernel d σ y =
      r ^ ((d : ℝ) + σ) * (G (r • y) * nlKernel d σ (r • y)) := by
    rw [mul_left_comm, rpow_mul_nlKernel_smul σ hr y]
  simp only [h]
  rw [integral_const_mul, Measure.setIntegral_comp_smul_of_pos volume
    (fun y ↦ G y * nlKernel d σ y) s hr, finrank_euclideanSpace_fin, smul_eq_mul, Real.rpow_add hr,
    Real.rpow_natCast, mul_comm (r ^ d), mul_assoc, mul_inv_cancel_left₀ (by positivity)]

/-- **Scaling** of the size of the increments. -/
theorem incrementSize_comp_affine (σ : ℝ) (u : E → ℝ) (a : E) {r : ℝ} (hr : 0 < r) (x x' : E) :
    incrementSize σ (fun z ↦ u (a + r • z)) x x' =
      r ^ σ * incrementSize σ u (a + r • x) (a + r • x') := by
  have h := setIntegral_comp_smul_mul_nlKernel σ
    (fun y ↦ |secondDiff u (a + r • x) y - secondDiff u (a + r • x') y|) univ hr
  rw [smul_set_univ₀ hr.ne', setIntegral_univ, setIntegral_univ] at h
  simp only [incrementSize, secondDiff_comp_affine, h, mul_left_comm]

/-- **Third differences are controlled by the size of the increments**: if
`Θ(x, x') ≤ T |x − x'|^α` in `B_{1/2}` and `u` is Hölder continuous with the exponent `α` and the
constant `A` on `ℝᵈ`, then `|Δ_h³ u| ≤ C (A + T) |h|^{σ+α}` in `B_{1/4}` for small `h`. -/
theorem exists_abs_fwdDiff_three_le_of_incrementSize_le (hd : 0 < d) {σ₀ α₀ : ℝ} (hσ₀ : 0 < σ₀)
    (hα₀ : α₀ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, σ₀ ≤ σ → σ < 2 → ∀ (α A T : ℝ) (u : E → ℝ), 0 ≤ α → α ≤ α₀ → 0 ≤ A →
      0 ≤ T → Continuous u → (∀ x y, |u x - u y| ≤ A * ‖x - y‖ ^ α) →
      (∀ x ∈ ball (0 : E) (1 / 2), Integrable fun y ↦ secondDiff u x y * nlKernel d σ y) →
      (∀ x ∈ ball (0 : E) (1 / 2), ∀ x' ∈ ball (0 : E) (1 / 2),
        incrementSize σ u x x' ≤ T * ‖x - x'‖ ^ α) →
      ∀ h : E, ‖h‖ < 1 / 24 → ∀ x ∈ ball (0 : E) (1 / 4),
        |Δ_[h]^[3] u x| ≤ C * (A + T) * ‖h‖ ^ (σ + α) := by
  obtain ⟨C, hC, hest⟩ := exists_schauder_translationInvariant (d := d) hd one_pos le_rfl hσ₀ hα₀
  refine ⟨C * 2 ^ 3, by positivity, fun σ hσ hσ2 α A T u hα hαα₀ hA hT hu huA hi hΘ h hh x hx ↦ ?_⟩
  have hσ0 : 0 < σ := hσ₀.trans_le hσ
  set k : E → ℝ := fun y ↦ (2 - σ) * nlKernel d σ y with hk
  have hkJ : IsJumpKernel σ 1 1 k :=
    ⟨(measurable_nlKernel σ).const_mul _, fun y ↦ by simp [hk], fun y ↦ by simp [hk]⟩
  have hmem (z : E) (hz : z ∈ ball (0 : E) 1) :
      (0 : E) + (1 / 2 : ℝ) • z ∈ ball (0 : E) (1 / 2) := by
    simpa using add_smul_mem_ball one_half_pos 0 hz
  have hn (x y : E) :
      ‖(0 + (1 / 2 : ℝ) • x) - (0 + (1 / 2 : ℝ) • y)‖ ^ α ≤ ‖x - y‖ ^ α := by
    rw [norm_add_smul_sub_add_smul _ one_half_pos.le]
    gcongr
    linarith [norm_nonneg (x - y)]
  -- the rescaled function `v = u(·/2)` in the unit ball
  have hv : Continuous fun z : E ↦ u (0 + (1 / 2 : ℝ) • z) := by fun_prop
  have hvi (x : E) (hx : x ∈ ball (0 : E) 1) :
      Integrable fun y ↦ secondDiff (fun z ↦ u (0 + (1 / 2 : ℝ) • z)) x y * nlKernel d σ y := by
    simpa only [secondDiff_comp_affine] using
      integrable_comp_smul_mul_nlKernel one_half_pos (hi _ (hmem x hx))
  have hfin := hest σ hσ hσ2 α A T k
    (fun x ↦ ∫ y, secondDiff (fun z ↦ u (0 + (1 / 2 : ℝ) • z)) x y * k y) _ hα hαα₀ hA hT
    hkJ.measurable hkJ.lower hkJ.upper hv.aestronglyMeasurable hv.continuousOn
    ⟨hvi, fun _ _ ↦ rfl⟩ (fun x y ↦ (huA _ _).trans (mul_le_mul_of_nonneg_left (hn x y) hA))
    (fun x hx y hy ↦ by
      refine (hkJ.abs_integral_secondDiff_sub_le hσ2.le zero_le_one hv.aestronglyMeasurable
        hv.aestronglyMeasurable (hvi x hx) (hvi y hy)).trans ?_
      have h1 := incrementSize_comp_affine σ u 0 one_half_pos x y
      rw [mul_one, ← incrementSize, h1]
      exact (mul_le_of_le_one_left (incrementSize_nonneg hσ2.le u _ _) (Real.rpow_le_one
        (by norm_num) (by norm_num) hσ0.le)).trans ((hΘ _ (hmem x hx) _ (hmem y hy)).trans
          (mul_le_mul_of_nonneg_left (hn x y) hT)))
    ((2 : ℝ) • h) (by rw [norm_smul, Real.norm_two]; linarith) ((2 : ℝ) • x) (by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_two]
      linarith [mem_ball_zero_iff.1 hx])
  rw [fwdDiff_iter_comp_affine, smul_smul, smul_smul, zero_add] at hfin
  norm_num only [one_smul, one_div, inv_mul_cancel₀] at hfin
  rw [norm_smul, Real.norm_two, Real.mul_rpow (by norm_num) (norm_nonneg _)] at hfin
  have h23 : (2 : ℝ) ^ (σ + α) ≤ 2 ^ 3 :=
    (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : σ + α ≤ 3)).trans_eq (by norm_num)
  calc |Δ_[h]^[3] u x| ≤ C * (A + T) * (2 ^ 3 * ‖h‖ ^ (σ + α)) := hfin.trans (by gcongr)
    _ = C * 2 ^ 3 * (A + T) * ‖h‖ ^ (σ + α) := by ring

/-- **Doubling of the displacements**: the integral of `(δ(u, x, y) − δ(u, x', y))⁺` over `|y| < ρ`
is `2^{σ−2}` times the integral over `|y| < 2ρ`, up to third differences. -/
theorem abs_setIntegral_posPart_sub_le (hd : 0 < d) (hα : 0 < α) {N ρ : ℝ} {x x' : E}
    (hρ : 0 < ρ)
    (hi : Integrable fun y ↦ max (secondDiff u x y - secondDiff u x' y) 0 * nlKernel d σ y)
    (hN : ∀ y ∈ ball (0 : E) ρ, |Δ_[y]^[3] u (x - y)| ≤ N * ‖y‖ ^ (σ + α) ∧
      |Δ_[y]^[3] u (x - (2 : ℝ) • y)| ≤ N * ‖y‖ ^ (σ + α) ∧
      |Δ_[y]^[3] u (x' - y)| ≤ N * ‖y‖ ^ (σ + α) ∧
      |Δ_[y]^[3] u (x' - (2 : ℝ) • y)| ≤ N * ‖y‖ ^ (σ + α)) :
    |(∫ y in ball (0 : E) ρ, max (secondDiff u x y - secondDiff u x' y) 0 * nlKernel d σ y) -
      2 ^ (σ - 2) * ∫ y in ball (0 : E) (2 * ρ),
        max (secondDiff u x y - secondDiff u x' y) 0 * nlKernel d σ y| ≤
      N * (d * volume.real (ball (0 : E) 1) * ρ ^ α / α) := by
  set G : E → ℝ := fun y ↦ max (secondDiff u x y - secondDiff u x' y) 0
  have hi2 : Integrable fun y ↦ G ((2 : ℝ) • y) * nlKernel d σ y :=
    integrable_comp_smul_mul_nlKernel two_pos hi
  have hle : ∀ᵐ y ∂volume.restrict (ball (0 : E) ρ), ‖G y * nlKernel d σ y -
      4⁻¹ * (G ((2 : ℝ) • y) * nlKernel d σ y)‖ ≤ N * ‖y‖ ^ (α - d) := by
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae (ae_ne_zero hd)]
      with y hy hy0
    obtain ⟨h1, h2, h3, h4⟩ := hN y hy
    have h5 : |G y - 4⁻¹ * G ((2 : ℝ) • y)| ≤ N * ‖y‖ ^ (σ + α) := by
      simp only [G]
      rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4⁻¹), mul_zero]
      refine (abs_max_sub_max_le_abs _ _ _).trans ?_
      rw [abs_le] at h1 h2 h3 h4 ⊢
      constructor <;> linarith [secondDiff_two_smul_sub u x y, secondDiff_two_smul_sub u x' y]
    have h9 : ‖y‖ ^ (α - d) = ‖y‖ ^ (σ + α) * nlKernel d σ y := by
      rw [nlKernel, ← Real.rpow_add (norm_pos_iff.2 hy0)]
      congr 1
      ring
    rw [← mul_assoc, ← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg
      (nlKernel_nonneg σ y), h9, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h5 (nlKernel_nonneg σ y)
  have hfin := norm_integral_le_of_norm_le ((integrableOn_ball_rpow hd hα hρ).const_mul N) hle
  rw [integral_sub hi.integrableOn (hi2.integrableOn.const_mul _), integral_const_mul,
    integral_const_mul, setIntegral_comp_smul_mul_nlKernel σ G _ two_pos, smul_ball two_ne_zero,
    smul_zero, Real.norm_two, integral_ball_rpow hd hα hρ.le, Real.norm_eq_abs, ← mul_assoc] at hfin
  rwa [Real.rpow_sub two_pos, div_eq_inv_mul, show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]

/-- **Large displacements**: the part of the integral over `|y| ≥ r` is bounded by the Hölder
constant of `u` on `ℝᵈ`. -/
theorem farIncrement_le (hd : 0 < d) (hσ : 0 < σ) (hσ2 : σ < 2)
    (huA : ∀ x y, |u x - u y| ≤ A * ‖x - y‖ ^ α) {r : ℝ} (hr : 0 < r) (x x' : E) :
    (2 - σ) * ∫ y in (ball (0 : E) r)ᶜ, |secondDiff u x y - secondDiff u x' y| * nlKernel d σ y ≤
      (2 - σ) * (4 * A * ‖x - x'‖ ^ α * (d * volume.real (ball (0 : E) 1) * r ^ (-σ) / σ)) := by
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  rw [← integral_compl_ball_kernel hd hσ hr, ← integral_const_mul]
  exact integral_mono_of_nonneg (.of_forall fun y ↦ mul_nonneg (abs_nonneg _)
    (nlKernel_nonneg σ y)) ((integrableOn_compl_ball_kernel hd hσ hr).const_mul _)
    (.of_forall fun y ↦ mul_le_mul_of_nonneg_right (abs_secondDiff_sub_secondDiff_le huA x x' y)
      (nlKernel_nonneg σ y))

/-- Powers with a larger exponent are controlled by powers with a smaller exponent on `[0, 2]`. -/
theorem rpow_le_two_mul_rpow {t a b : ℝ} (ht : 0 < t) (ht2 : t ≤ 2) (hab : a ≤ b)
    (ha : 0 ≤ a) (hb1 : b ≤ 1) : t ^ b ≤ 2 * t ^ a := by
  rcases le_total t 1 with h | h
  · exact (Real.rpow_le_rpow_of_exponent_ge ht h hab).trans
      (le_mul_of_one_le_left (by positivity) one_le_two)
  · calc t ^ b ≤ t := by simpa using Real.rpow_le_rpow_of_exponent_le h hb1
      _ ≤ 2 * 1 := by linarith
      _ ≤ 2 * t ^ a := by gcongr; exact Real.one_le_rpow h ha

/-- The version of `rpow_le_two_mul_rpow` for nonnegative numbers, for example norms. -/
theorem rpow_le_two_mul_rpow_of_nonneg {t a b : ℝ} (ht : 0 ≤ t) (ht2 : t ≤ 2) (hab : a ≤ b)
    (ha : 0 ≤ a) (hb1 : b ≤ 1) : t ^ b ≤ 2 * t ^ a := by
  rcases ht.eq_or_lt with rfl | ht
  · rcases ha.eq_or_lt with rfl | ha
    · simpa using (Real.rpow_le_one le_rfl zero_le_one hab).trans one_le_two
    · rw [Real.zero_rpow ha.ne', Real.zero_rpow (ha.trans_le hab).ne', mul_zero]
  · exact rpow_le_two_mul_rpow ht ht2 hab ha hb1

/-- Interpolation between two bounds. -/
private theorem le_mul_rpow_mul_rpow {X M a b θ : ℝ} (hX : 0 ≤ X) (hM : 0 ≤ M) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (h1 : X ≤ M * a) (h2 : X ≤ M * b) :
    X ≤ M * (a ^ (1 - θ) * b ^ θ) := by
  have e (c : ℝ) (hc : 0 ≤ c) : c ^ (1 - θ) * c ^ θ = c := by
    rw [← Real.rpow_add' hc (by norm_num), sub_add_cancel, Real.rpow_one]
  calc X = X ^ (1 - θ) * X ^ θ := (e X hX).symm
    _ ≤ (M * a) ^ (1 - θ) * (M * b) ^ θ := by
        gcongr
    _ = M ^ (1 - θ) * M ^ θ * (a ^ (1 - θ) * b ^ θ) := by
        rw [Real.mul_rpow hM ha, Real.mul_rpow hM hb]
        ring
    _ = _ := by rw [e M hM]

/-- Third differences of the increment `v(· + h) − v` of a function with the Hölder constant `B`:
the exponent of the step is lowered in favour of a power of `|h|`. -/
private theorem abs_fwdDiff_three_increment_le {v : E → ℝ} {β B N : ℝ} {h y z : E} (hσ : 0 ≤ σ)
    (hβ : 0 < β) (hB : 0 ≤ B) (hN : 0 ≤ N) (hvB : ∀ y z, |v y - v z| ≤ B * ‖y - z‖ ^ β)
    (h1 : |Δ_[y]^[3] v (z + h)| ≤ N * ‖y‖ ^ (σ + β)) (h2 : |Δ_[y]^[3] v z| ≤ N * ‖y‖ ^ (σ + β)) :
    |Δ_[y]^[3] (fun z ↦ v (z + h) - v z) z| ≤
      8 * (B + N) * (‖y‖ ^ (σ + β / 2) * ‖h‖ ^ (β * (β / 2 / (σ + β)))) := by
  have hσβ : 0 < σ + β := by linarith
  have e : Δ_[y]^[3] (fun z ↦ v (z + h) - v z) z = Δ_[y]^[3] v (z + h) - Δ_[y]^[3] v z := by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id, fwdDiff,
      add_right_comm _ _ h]
    ring
  refine (le_mul_rpow_mul_rpow (a := ‖y‖ ^ (σ + β)) (b := ‖h‖ ^ β) (M := 8 * (B + N))
    (θ := β / 2 / (σ + β)) (abs_nonneg _) (by positivity) (by positivity) (by positivity)
    (by positivity) ((div_le_one hσβ).2 (by linarith)) ?_ ?_).trans_eq ?_
  · have g3 : 0 ≤ (8 * B + 6 * N) * ‖y‖ ^ (σ + β) := by positivity
    rw [e]
    linarith [abs_sub (Δ_[y]^[3] v (z + h)) (Δ_[y]^[3] v z)]
  · refine (abs_fwdDiff_iter_le (B := B * ‖h‖ ^ β) y 3 fun j _ ↦ by
      simpa only [add_sub_cancel_left] using hvB (z + j • y + h) (z + j • y)).trans ?_
    have : 0 ≤ N * ‖h‖ ^ β := by positivity
    linarith
  · rw [← Real.rpow_mul (norm_nonneg y), ← Real.rpow_mul (norm_nonneg h),
      show (σ + β) * (1 - β / 2 / (σ + β)) = σ + β / 2 by
        rw [mul_sub, mul_div_cancel₀ _ hσβ.ne']
        ring]

/-- The size of the increments is the size of the second differences of a difference of
translates. -/
private theorem secondDiffSize_increment (σ : ℝ) (v : E → ℝ) (x x' : E) :
    secondDiffSize σ (fun z ↦ v (z + (x - x')) - v z) x' = incrementSize σ v x x' := by
  simp only [secondDiffSize, incrementSize, secondDiff_sub, secondDiff_comp_add, add_sub_cancel]

/-- **The size of the increments from third differences**, with a loss in the exponent: if `v` is
Hölder continuous with the exponent `β` on `ℝᵈ` and `|Δ_y³ v| ≤ N |y|^{σ+β}` near `x` and `x'`, then
`Θ(x, x') ≤ C (B + N) |x − x'|^{β²/6}`. -/
theorem exists_incrementSize_le_of_fwdDiff_three (hd : 0 < d) {β r : ℝ} (hσ0 : 0 < σ) (hσ : σ < 2)
    (hβ : 0 < β) (hβ1 : β < 1) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : E → ℝ) (x x' : E) (B N : ℝ), 0 ≤ B → 0 ≤ N → Continuous v →
      ‖x - x'‖ ≤ 2 → (∀ y z, |v y - v z| ≤ B * ‖y - z‖ ^ β) →
      (∀ y : E, ‖y‖ < r → ∀ z ∈ ball x r ∪ ball x' r, |Δ_[y]^[3] v z| ≤ N * ‖y‖ ^ (σ + β)) →
      incrementSize σ v x x' ≤ C * (B + N) * ‖x - x'‖ ^ (β ^ 2 / 6) := by
  obtain ⟨C, hC, hint⟩ := exists_secondDiffSize_le (d := d) hd hσ0 (α := β / 2) (by positivity)
    (by linarith) one_pos hr
  refine ⟨2 * (8 + C), by positivity, fun v x x' B N hB hN hv hxx hvB h3 ↦ ?_⟩
  rcases eq_or_ne x x' with rfl | hne
  · rw [show incrementSize σ v x x = 0 by simp [incrementSize]]
    positivity
  rw [← secondDiffSize_increment]
  set h : E := x - x' with hh'
  have hh : 0 < ‖h‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hθβ : β ^ 2 / 6 ≤ β * (β / 2 / (σ + β)) := by
    have h1 : 1 / 6 * β ≤ β / 2 / (σ + β) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    nlinarith
  have hθ1 : β / 2 / (σ + β) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have hhβ := rpow_le_two_mul_rpow hh hxx hθβ (by positivity) (by nlinarith)
  have hhβ' := rpow_le_two_mul_rpow hh hxx (by nlinarith : β ^ 2 / 6 ≤ β) (by positivity) hβ1.le
  set t : ℝ := ‖h‖ ^ (β ^ 2 / 6)
  have ht : 0 ≤ t := by positivity
  have hwt (z : E) : |v (z + h) - v z| ≤ 2 * B * t := by
    have h1 := hvB (z + h) z
    rw [add_sub_cancel_left] at h1
    linarith [mul_le_mul_of_nonneg_left hhβ' hB]
  have hw3 (y : E) (hy : ‖y‖ < r) (z : E) (hz : z ∈ ball x' r) :
      |Δ_[y]^[3] (fun z ↦ v (z + h) - v z) z| ≤ 16 * (B + N) * t * ‖y‖ ^ (σ + β / 2) := by
    have hz' : z + h ∈ ball x r := by
      rw [mem_ball, dist_eq_norm] at hz ⊢
      simpa only [h, add_sub_assoc, sub_sub_cancel_left, ← sub_eq_add_neg] using hz
    calc _ ≤ _ := abs_fwdDiff_three_increment_le hσ0.le hβ hB hN hvB (h3 y hy _ (.inl hz'))
          (h3 y hy z (.inr hz))
      _ ≤ 8 * (B + N) * (‖y‖ ^ (σ + β / 2) * (2 * t)) := by gcongr
      _ = _ := by ring
  have h4 := (hint σ le_rfl hσ _ x' (2 * B * t) (16 * (B + N) * t) (by positivity) (by positivity)
    (by fun_prop : Continuous fun z ↦ v (z + h) - v z).aestronglyMeasurable hwt hw3).2
  have h6 : 0 ≤ C * N * t := by positivity
  linarith

end EllipticRegularity

import PDEResLib.EllipticRegularity.Nonlocal.EvansKrylov.JumpAverages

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
open scoped fwdDiff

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
  (hx.sub hx').abs.congr (.of_forall fun y ↦ by
    simp only [Pi.sub_apply, ← sub_mul, abs_mul, abs_of_nonneg (nlKernel_nonneg σ y)])

/-- The size of the increments is nonnegative. -/
theorem incrementSize_nonneg (hσ : σ ≤ 2) (u : E → ℝ) (x x' : E) : 0 ≤ incrementSize σ u x x' :=
  mul_nonneg (by linarith) (integral_nonneg fun y ↦ mul_nonneg (abs_nonneg _) (nlKernel_nonneg σ y))

/-- The size of the increments is symmetric. -/
theorem incrementSize_comm (σ : ℝ) (u : E → ℝ) (x x' : E) :
    incrementSize σ u x x' = incrementSize σ u x' x := by
  simp only [incrementSize, abs_sub_comm]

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
  have h2σ : 0 < 2 - σ := by linarith
  have hσ0 : 0 < σ := hσ₀.trans_le hσ
  set k : E → ℝ := fun y ↦ (2 - σ) * nlKernel d σ y with hk
  have hsol : IsPointwiseNonlocalSol σ (fun _ ↦ k) (fun x ↦ ∫ y, secondDiff u x y * k y)
      (ball 0 (1 / 2)) u := ⟨hi, fun _ _ ↦ rfl⟩
  have hmem : ∀ z ∈ ball (0 : E) 1, (0 : E) + (1 / 2 : ℝ) • z ∈ ball (0 : E) (1 / 2) :=
    fun z hz ↦ by
      rw [zero_add, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith [mem_ball_zero_iff.1 hz]
  have hs := hsol.comp_affine (a := 0) (r := 1 / 2) (by norm_num) (Ω' := ball 0 1) hmem
  have hker : scaledKernel σ (fun _ ↦ k) (0 : E) (1 / 2) = fun _ ↦ k := by
    funext z y
    simp only [scaledKernel, hk]
    rw [mul_left_comm, rpow_mul_nlKernel_smul σ (by norm_num) y]
  rw [hker] at hs
  have hhalf : ∀ v : E, ‖(1 / 2 : ℝ) • v‖ ≤ ‖v‖ := fun v ↦ by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith [norm_nonneg v]
  have hg : ∀ x ∈ ball (0 : E) (1 / 2), ∀ x' ∈ ball (0 : E) (1 / 2),
      |(∫ y, secondDiff u x y * k y) - ∫ y, secondDiff u x' y * k y| ≤ T * ‖x - x'‖ ^ α :=
    fun x hx x' hx' ↦ by
      have e : ∀ x, ∫ y, secondDiff u x y * k y =
          (2 - σ) * ∫ y, secondDiff u x y * nlKernel d σ y := fun x ↦ by
        rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun y ↦ by ring)
      refine le_trans ?_ (hΘ x hx x' hx')
      rw [e, e, ← mul_sub, ← integral_sub (hi x hx) (hi x' hx'), abs_mul, abs_of_pos h2σ,
        incrementSize]
      refine mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans (le_of_eq ?_)) h2σ.le
      exact integral_congr_ae (.of_forall fun y ↦ by
        simp only [← sub_mul, abs_mul, abs_of_nonneg (nlKernel_nonneg σ y)])
  have hv : Continuous fun z : E ↦ u (0 + (1 / 2 : ℝ) • z) := by fun_prop
  have hfin := hest σ hσ hσ2 α A T k _ _ hα hαα₀ hA hT
    ((measurable_nlKernel σ).const_mul _) (fun y ↦ by simp [hk]) (fun y ↦ by simp [hk])
    hv.aestronglyMeasurable hv.continuousOn hs
    (fun x y ↦ by
      refine (huA _ _).trans ?_
      rw [add_sub_add_left_eq_sub, ← smul_sub]
      gcongr
      exact hhalf _)
    (fun x hx y hy ↦ by
      rw [← mul_sub, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by norm_num) _)]
      have h1 := hg _ (hmem x hx) _ (hmem y hy)
      rw [add_sub_add_left_eq_sub, ← smul_sub] at h1
      calc _ ≤ 1 * (T * ‖(1 / 2 : ℝ) • (x - y)‖ ^ α) :=
            mul_le_mul (Real.rpow_le_one (by norm_num) (by norm_num) hσ0.le) h1 (abs_nonneg _)
              zero_le_one
        _ ≤ T * ‖x - y‖ ^ α := by rw [one_mul]; gcongr; exact hhalf _)
    ((2 : ℝ) • h) (by rw [norm_smul, Real.norm_two]; linarith) ((2 : ℝ) • x) (by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_two]
      linarith [mem_ball_zero_iff.1 hx])
  rw [fwdDiff_iter_comp_affine, smul_smul, smul_smul, zero_add] at hfin
  norm_num only [one_smul, one_div, inv_mul_cancel₀] at hfin
  rw [norm_smul, Real.norm_two, Real.mul_rpow (by norm_num) (norm_nonneg _)] at hfin
  have h23 : (2 : ℝ) ^ (σ + α) ≤ 2 ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
  calc |Δ_[h]^[3] u x| ≤ C * (A + T) * (2 ^ (σ + α) * ‖h‖ ^ (σ + α)) := hfin
    _ ≤ C * (A + T) * (2 ^ 3 * ‖h‖ ^ (σ + α)) := by gcongr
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
  -- the change of variables
  have hcv : ∫ y in ball (0 : E) ρ, G ((2 : ℝ) • y) * nlKernel d σ y =
      2 ^ σ * ∫ y in ball (0 : E) (2 * ρ), G y * nlKernel d σ y := by
    have h1 := Measure.setIntegral_comp_smul_of_pos volume (fun y : E ↦ G y * nlKernel d σ y)
      (ball (0 : E) ρ) (two_pos : (0 : ℝ) < 2)
    rw [smul_ball two_ne_zero, smul_zero, Real.norm_two, finrank_euclideanSpace_fin,
      smul_eq_mul] at h1
    have h2 : ∀ y : E, G ((2 : ℝ) • y) * nlKernel d σ y =
        2 ^ ((d : ℝ) + σ) * (G ((2 : ℝ) • y) * nlKernel d σ ((2 : ℝ) • y)) := fun y ↦ by
      rw [mul_left_comm, rpow_mul_nlKernel_smul σ two_pos y]
    simp only [h2]
    rw [integral_const_mul, h1, ← mul_assoc, Real.rpow_add two_pos, Real.rpow_natCast]
    field_simp
  have hi2 : Integrable fun y ↦ G ((2 : ℝ) • y) * nlKernel d σ y := by
    refine ((hi.comp_smul two_ne_zero).const_mul (2 ^ ((d : ℝ) + σ))).congr
      (.of_forall fun y ↦ ?_)
    simp only [G]
    rw [mul_left_comm, rpow_mul_nlKernel_smul σ two_pos y]
  have hi3 : IntegrableOn (fun y : E ↦ ‖y‖ ^ (α - d)) (ball 0 ρ) := integrableOn_ball_rpow hd hα hρ
  have hle : ∀ᵐ y ∂volume.restrict (ball (0 : E) ρ), ‖G y * nlKernel d σ y -
      4⁻¹ * (G ((2 : ℝ) • y) * nlKernel d σ y)‖ ≤ N * ‖y‖ ^ (α - d) := by
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae (ae_ne_zero hd)]
      with y hy hy0
    obtain ⟨h1, h2, h3, h4⟩ := hN y hy
    have e1 := secondDiff_two_smul_sub u x y
    have e2 := secondDiff_two_smul_sub u x' y
    have h5 : |G y - 4⁻¹ * G ((2 : ℝ) • y)| ≤ N * ‖y‖ ^ (σ + α) := by
      have h6 : 4⁻¹ * G ((2 : ℝ) • y) =
          max (4⁻¹ * (secondDiff u x ((2 : ℝ) • y) - secondDiff u x' ((2 : ℝ) • y))) 0 := by
        simp only [G]
        rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4⁻¹), mul_zero]
      rw [h6]
      refine (abs_max_sub_max_le_abs _ _ _).trans ?_
      rw [abs_le] at h1 h2 h3 h4 ⊢
      constructor <;> linarith
    have h9 : ‖y‖ ^ (σ + α) * nlKernel d σ y = ‖y‖ ^ (α - d) := by
      rw [nlKernel, ← Real.rpow_add (norm_pos_iff.2 hy0)]; congr 1; ring
    rw [← mul_assoc, ← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg
      (nlKernel_nonneg σ y), ← h9, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h5 (nlKernel_nonneg σ y)
  have hfin := norm_integral_le_of_norm_le (hi3.const_mul N) hle
  rw [integral_sub hi.integrableOn (hi2.integrableOn.const_mul _), integral_const_mul,
    integral_const_mul, hcv, integral_ball_rpow hd hα hρ.le, Real.norm_eq_abs, ← mul_assoc] at hfin
  rwa [Real.rpow_sub two_pos, div_eq_inv_mul, show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]

/-- **Large displacements**: the part of the integral over `|y| ≥ r` is bounded by the Hölder
constant of `u` on `ℝᵈ`. -/
theorem farIncrement_le (hd : 0 < d) (hσ : 0 < σ) (hσ2 : σ < 2)
    (huA : ∀ x y, |u x - u y| ≤ A * ‖x - y‖ ^ α) {r : ℝ} (hr : 0 < r) (x x' : E) :
    (2 - σ) * ∫ y in (ball (0 : E) r)ᶜ, |secondDiff u x y - secondDiff u x' y| * nlKernel d σ y ≤
      (2 - σ) * (4 * A * ‖x - x'‖ ^ α * (d * volume.real (ball (0 : E) 1) * r ^ (-σ) / σ)) := by
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  rw [← integral_compl_ball_kernel hd hσ hr, ← integral_const_mul]
  have hpt : ∀ y, |secondDiff u x y - secondDiff u x' y| ≤ 4 * A * ‖x - x'‖ ^ α := fun y ↦ by
    have h1 := huA (x + y) (x' + y)
    have h2 := huA (x - y) (x' - y)
    have h3 := huA x x'
    rw [add_sub_add_right_eq_sub] at h1
    rw [sub_sub_sub_cancel_right] at h2
    rw [abs_le] at h1 h2 h3 ⊢
    simp only [secondDiff]
    constructor <;> linarith
  refine integral_mono_of_nonneg (.of_forall fun y ↦ mul_nonneg (abs_nonneg _)
    (nlKernel_nonneg σ y)) ((integrableOn_compl_ball_kernel hd hσ hr).const_mul _)
    (.of_forall fun y ↦ mul_le_mul_of_nonneg_right (hpt y) (nlKernel_nonneg σ y))

/-- Powers with a larger exponent are controlled by powers with a smaller exponent on `[0, 2]`. -/
theorem rpow_le_two_mul_rpow {t a b : ℝ} (ht : 0 < t) (ht2 : t ≤ 2) (hab : a ≤ b)
    (ha : 0 ≤ a) (hb1 : b ≤ 1) : t ^ b ≤ 2 * t ^ a := by
  have h1 : (t / 2) ^ b ≤ (t / 2) ^ a :=
    Real.rpow_le_rpow_of_exponent_ge (by positivity) (by linarith) hab
  have h2 : t ^ b = 2 ^ b * (t / 2) ^ b := by
    rw [← Real.mul_rpow (by norm_num) (by positivity), mul_div_cancel₀ _ two_ne_zero]
  have h3 : (2 : ℝ) ^ b ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hb1
  have h4 : (t / 2) ^ a ≤ t ^ a := Real.rpow_le_rpow (by positivity) (by linarith) ha
  rw [h2]
  exact mul_le_mul h3 (h1.trans h4) (by positivity) (by norm_num)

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
  · have : incrementSize σ v x x = 0 := by simp [incrementSize]
    rw [this]
    positivity
  set h : E := x - x'
  have hh : 0 < ‖h‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hβ2 : β ^ 2 / 6 ≤ 1 := by nlinarith
  set θ : ℝ := β / 2 / (σ + β)
  have hσβ : 0 < σ + β := by linarith
  have hθ : θ * (σ + β) = β / 2 := div_mul_cancel₀ _ hσβ.ne'
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < 1 := by rw [div_lt_one hσβ]; linarith
  have hθβ : β ^ 2 / 6 ≤ β * θ := by
    have h1 : 1 / 6 * β ≤ θ := by
      rw [le_div_iff₀ hσβ]
      nlinarith
    nlinarith
  have hhβ : ‖h‖ ^ (β * θ) ≤ 2 * ‖h‖ ^ (β ^ 2 / 6) :=
    rpow_le_two_mul_rpow hh hxx hθβ (by positivity) (by nlinarith)
  set t : ℝ := ‖h‖ ^ (β ^ 2 / 6)
  have ht : 0 ≤ t := by positivity
  set w : E → ℝ := fun z ↦ v (z + h) - v z
  have hwb : ∀ z, |w z| ≤ B * ‖h‖ ^ β := fun z ↦ by
    simpa only [w, add_sub_cancel_left] using hvB (z + h) z
  have hwt : ∀ z, |w z| ≤ 2 * B * t := fun z ↦ by
    have h1 := rpow_le_two_mul_rpow hh hxx (a := β ^ 2 / 6) (b := β) (by nlinarith) (by positivity)
      hβ1.le
    calc _ ≤ _ := hwb z
      _ ≤ B * (2 * t) := mul_le_mul_of_nonneg_left h1 hB
      _ = _ := by ring
  have hw3 : ∀ y : E, ‖y‖ < r → ∀ z ∈ ball x' r,
      |Δ_[y]^[3] w z| ≤ 16 * (B + N) * t * ‖y‖ ^ (σ + β / 2) := by
    intro y hy z hz
    have e : Δ_[y]^[3] w z = Δ_[y]^[3] v (z + h) - Δ_[y]^[3] v z := by
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id, fwdDiff, w,
        add_right_comm _ _ h]
      ring
    have hz' : z + h ∈ ball x r := by
      rw [mem_ball, dist_eq_norm] at hz ⊢
      simpa only [h, add_sub_assoc, sub_sub_cancel_left, ← sub_eq_add_neg] using hz
    have h1 : |Δ_[y]^[3] w z| ≤ 8 * (B + N) * ‖y‖ ^ (σ + β) := by
      rw [e]
      have g1 := h3 y hy _ (.inl hz')
      have g2 := h3 y hy z (.inr hz)
      have g3 : 0 ≤ (8 * B + 6 * N) * ‖y‖ ^ (σ + β) := by positivity
      linarith [abs_sub (Δ_[y]^[3] v (z + h)) (Δ_[y]^[3] v z)]
    have h2 : |Δ_[y]^[3] w z| ≤ 8 * (B + N) * ‖h‖ ^ β := by
      refine (abs_fwdDiff_iter_le y 3 fun j _ ↦ hwb (z + j • y)).trans ?_
      have : 0 ≤ N * ‖h‖ ^ β := by positivity
      linarith
    have hM : 0 ≤ 8 * (B + N) := by positivity
    calc |Δ_[y]^[3] w z| = |Δ_[y]^[3] w z| ^ (1 - θ) * |Δ_[y]^[3] w z| ^ θ := by
          rw [← Real.rpow_add' (abs_nonneg _) (by norm_num), sub_add_cancel, Real.rpow_one]
      _ ≤ (8 * (B + N) * ‖y‖ ^ (σ + β)) ^ (1 - θ) * (8 * (B + N) * ‖h‖ ^ β) ^ θ :=
          mul_le_mul (Real.rpow_le_rpow (abs_nonneg _) h1 (by linarith))
            (Real.rpow_le_rpow (abs_nonneg _) h2 hθ0.le) (by positivity) (by positivity)
      _ = 8 * (B + N) * ‖y‖ ^ (σ + β / 2) * ‖h‖ ^ (β * θ) := by
          rw [Real.mul_rpow hM (by positivity), Real.mul_rpow hM (by positivity),
            ← Real.rpow_mul (norm_nonneg y), ← Real.rpow_mul (norm_nonneg h),
            show (σ + β) * (1 - θ) = σ + β / 2 by linarith]
          have g1 : (8 * (B + N)) ^ (1 - θ) * (8 * (B + N)) ^ θ = 8 * (B + N) := by
            rw [← Real.rpow_add' hM (by norm_num), sub_add_cancel, Real.rpow_one]
          linear_combination ‖y‖ ^ (σ + β / 2) * ‖h‖ ^ (β * θ) * g1
      _ ≤ 8 * (B + N) * ‖y‖ ^ (σ + β / 2) * (2 * t) := by gcongr
      _ = _ := by ring
  have hwc : Continuous w := by fun_prop
  have h4 := (hint σ le_rfl hσ w x' (2 * B * t) (16 * (B + N) * t) (by positivity) (by positivity)
    hwc.aestronglyMeasurable hwt hw3).2
  have h5 : secondDiffSize σ w x' = incrementSize σ v x x' := by
    simp only [secondDiffSize, incrementSize]
    congr 3 with y
    have g1 : x' + y + h = x + y := by simp only [h]; abel
    have g2 : x' - y + h = x - y := by simp only [h]; abel
    have g3 : x' + h = x := by simp only [h]; abel
    congr 2
    simp only [secondDiff, w, g1, g2, g3]
    ring
  rw [h5] at h4
  have h6 : 0 ≤ C * N * t := by positivity
  linarith

end EllipticRegularity

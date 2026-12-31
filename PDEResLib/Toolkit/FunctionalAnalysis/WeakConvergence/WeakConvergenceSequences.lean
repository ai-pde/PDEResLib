import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Weak convergence of sequences: strong ⇒ weak, and orthonormal sequences

`xₙ ⇀ x` in a normed space `X` means `ℓ(xₙ) → ℓ(x)` for every continuous linear functional `ℓ`.
Strong convergence implies weak convergence. In a Hilbert space an orthonormal sequence converges
weakly to `0` (Bessel's inequality) but not strongly (its terms have norm `1`). Examples:
`sin(nx)` in `L²(0,2π)` (orthogonal, `‖sin(n·)‖² = π`) and the standard basis of `ℓ²`.
-/

open Filter Topology MeasureTheory Real
open scoped InnerProductSpace

namespace WeakConv

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Weak convergence** `xₙ ⇀ x`: `ℓ(xₙ) → ℓ(x)` for every `ℓ ∈ X*`. -/
def WeakTendsto (x : ℕ → X) (x₀ : X) : Prop :=
  ∀ ℓ : X →L[ℝ] ℝ, Tendsto (fun n ↦ ℓ (x n)) atTop (𝓝 (ℓ x₀))

/-- **Strong convergence implies weak convergence.** -/
theorem weakTendsto_of_tendsto {x : ℕ → X} {x₀ : X} (h : Tendsto x atTop (𝓝 x₀)) :
    WeakTendsto x x₀ :=
  fun ℓ ↦ (ℓ.continuous.tendsto x₀).comp h

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **An orthonormal sequence converges weakly to `0`** (Bessel: `Σ|⟪eₙ, y⟫|² ≤ ‖y‖²`, so
`⟪eₙ, y⟫ → 0`; every functional is `⟪·, y⟫` by Riesz). -/
theorem weakTendsto_zero_of_orthonormal {e : ℕ → H} (he : Orthonormal ℝ e) : WeakTendsto e 0 := by
  intro ℓ
  simp only [map_zero]
  -- Riesz: ℓ = ⟪y, ·⟫ for some y
  set y := (InnerProductSpace.toDual ℝ H).symm ℓ
  -- ℓ (e n) = ⟪y, e n⟫ = ⟪e n, y⟫
  have hℓ : ∀ n, ℓ (e n) = ⟪e n, y⟫_ℝ := fun n ↦ by
    rw [real_inner_comm]
    exact (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)).symm
  simp_rw [hℓ]
  -- Bessel: Σ ‖⟪eₙ, y⟫‖² is summable, so ‖⟪eₙ, y⟫‖² → 0
  have h2 : Tendsto (fun n ↦ ‖⟪e n, y⟫_ℝ‖ ^ 2) atTop (𝓝 0) :=
    (he.inner_products_summable y).tendsto_atTop_zero
  -- ‖a‖ = √(‖a‖²), and √ is continuous at 0, so ‖⟪eₙ, y⟫‖ → 0
  have h3 : Tendsto (fun n ↦ ‖⟪e n, y⟫_ℝ‖) atTop (𝓝 0) := by
    have : (fun n ↦ ‖⟪e n, y⟫_ℝ‖) = (fun n ↦ Real.sqrt (‖⟪e n, y⟫_ℝ‖ ^ 2)) := by
      ext n; exact (Real.sqrt_sq (norm_nonneg _)).symm
    rw [this, ← Real.sqrt_zero]
    exact (Real.continuous_sqrt.tendsto 0).comp h2
  -- From ‖a‖ → 0, get a → 0
  exact (tendsto_zero_iff_norm_tendsto_zero (f := fun n ↦ (⟪e n, y⟫_ℝ : ℝ))).mpr h3

omit [CompleteSpace H] in
/-- **An orthonormal sequence does not converge strongly** (to anything): its terms have norm `1`
and consecutive terms are at distance `√2`. -/
theorem not_tendsto_of_orthonormal {e : ℕ → H} (he : Orthonormal ℝ e) (y : H) :
    ¬ Tendsto e atTop (𝓝 y) := by
  intro h
  -- e(n+1) - e(n) → y - y = 0
  have hsub : Tendsto (fun n ↦ e (n + 1) - e n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ e (n + 1)) atTop (𝓝 y) := h.comp (tendsto_add_atTop_nat 1)
    simpa using h1.sub h
  -- But ‖e(n+1) - e(n)‖² = 2 for all n
  have hnorm_sq : ∀ n, ‖e (n + 1) - e n‖ ^ 2 = 2 := by
    intro n
    rw [norm_sub_sq_real, he.1 (n + 1), he.1 n, he.2 (Nat.succ_ne_self n)]
    norm_num
  -- ‖e(n+1) - e(n)‖ = √2
  have hnorm : ∀ n, ‖e (n + 1) - e n‖ = Real.sqrt 2 := by
    intro n; rw [← hnorm_sq n, Real.sqrt_sq (norm_nonneg _)]
  -- If the difference → 0, then ‖difference‖ → 0
  have hnorm_zero : Tendsto (fun n ↦ ‖e (n + 1) - e n‖) atTop (𝓝 0) :=
    tendsto_norm_zero.comp hsub
  -- But ‖difference‖ is constantly √2, contradiction with √2 ≠ 0
  simp_rw [hnorm] at hnorm_zero
  have : (0 : ℝ) = Real.sqrt 2 := tendsto_nhds_unique hnorm_zero tendsto_const_nhds
  linarith [Real.sqrt_pos.mpr (show (2 : ℝ) > 0 by norm_num)]

/-! ### The example `sin(nx)` in `L²(0, 2π)` -/

/-- The integral of `cos (k x)` over a period vanishes for a nonzero integer `k`. -/
-- Helper: ∫₀²π cos(kx) = 0 for nonzero integer k
private theorem integral_cos_int_mul {k : ℤ} (hk : k ≠ 0) :
    ∫ x in (0 : ℝ)..(2 * π), Real.cos ((k : ℝ) * x) = 0 := by
  have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  rw [intervalIntegral.integral_comp_mul_left _ hk']
  simp only [integral_cos, mul_zero]
  have hsin : Real.sin ((k : ℝ) * (2 * π)) = 0 := by
    have : (k : ℝ) * (2 * π) = ↑(2 * k) * π := by push_cast; ring
    rw [this, Real.sin_int_mul_pi]
  simp [hsin]

/-- The function `cos (c x)` is integrable on a period. -/
private theorem cos_mul_intervalIntegrable (c : ℝ) :
    IntervalIntegrable (fun x ↦ Real.cos (c * x)) volume (0 : ℝ) (2 * π) :=
  (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _

/-- `∫₀^{2π} sin(nx) sin(mx) dx = π δₙₘ` for `n, m ≥ 1`. -/
theorem integral_sin_mul_sin_two_pi {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    ∫ x in (0 : ℝ)..(2 * π), Real.sin (n * x) * Real.sin (m * x) = if n = m then π else 0 := by
  -- Product-to-sum: 2 sin(a) sin(b) = cos(a-b) - cos(a+b)
  have key : ∀ x : ℝ, Real.sin ((n : ℝ) * x) * Real.sin ((m : ℝ) * x) =
      (Real.cos (((n : ℝ) - m) * x) - Real.cos (((n : ℝ) + m) * x)) / 2 := by
    intro x
    have h := Real.two_mul_sin_mul_sin ((n : ℝ) * x) ((m : ℝ) * x)
    have h1 : (↑n * x - ↑m * x) = ((↑n - ↑m) * x) := by ring
    have h2 : (↑n * x + ↑m * x) = ((↑n + ↑m) * x) := by ring
    rw [h1, h2] at h; linarith
  simp_rw [key]
  rw [intervalIntegral.integral_div]
  split_ifs with h
  · -- Case n = m: ∫ (1 - cos(2nx))/2 = π
    subst h
    simp only [sub_self, zero_mul, Real.cos_zero]
    rw [intervalIntegral.integral_sub intervalIntegrable_const (cos_mul_intervalIntegrable _)]
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
    conv_lhs => rw [show ((n : ℝ) + n) = ((↑((n : ℤ) + n) : ℝ)) from by push_cast; ring]
    rw [integral_cos_int_mul (by omega : (n : ℤ) + n ≠ 0)]
    ring
  · -- Case n ≠ m: both integrals vanish
    rw [intervalIntegral.integral_sub (cos_mul_intervalIntegrable _) (cos_mul_intervalIntegrable _)]
    conv_lhs =>
      rw [show ((n : ℝ) - m) = ((↑((n : ℤ) - m) : ℝ)) from by push_cast; ring]
      rw [show ((n : ℝ) + m) = ((↑((n : ℤ) + m) : ℝ)) from by push_cast; ring]
    rw [integral_cos_int_mul (by omega : (n : ℤ) - m ≠ 0)]
    rw [integral_cos_int_mul (by omega : (n : ℤ) + m ≠ 0)]
    simp

/-- `sin(nx)` as an element of `L²(0,2π)` (the measure `volume.restrict (Ioc 0 (2π))`). -/
noncomputable def sinL2 (n : ℕ) : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (2 * π))) :=
  (MemLp.of_bound
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    1 (Filter.Eventually.of_forall fun x ↦ by
      simpa using Real.abs_sin_le_one ((n : ℝ) * x))).toLp _

/-- The element `sinL2 n` of `L²` is the function `sin (n x)`. -/
private theorem sinL2_ae (n : ℕ) :
    (sinL2 n : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) (2 * π))]
      fun x ↦ Real.sin ((n : ℝ) * x) := by
  exact MemLp.coeFn_toLp _

/-- The functions `sin (n x)` are orthogonal in `L²(0, 2π)`, with squared norm `π`. -/
theorem inner_sinL2 {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    ⟪sinL2 n, sinL2 m⟫_ℝ = if n = m then π else 0 := by
  -- L2 inner product = integral of pointwise inner product
  rw [MeasureTheory.L2.inner_def]
  -- Replace pointwise ⟪a,b⟫_ℝ = a * b and sinL2 coeFn with sin
  have : (fun x ↦ @inner ℝ _ _ ((sinL2 n : ℝ → ℝ) x) ((sinL2 m : ℝ → ℝ) x))
      =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) (2 * π))]
      fun x ↦ Real.sin ((n : ℝ) * x) * Real.sin ((m : ℝ) * x) := by
    filter_upwards [sinL2_ae n, sinL2_ae m] with x hxn hxm
    rw [hxn, hxm, Real.inner_apply]
  rw [MeasureTheory.integral_congr_ae this]
  -- Convert set integral over Ioc to interval integral
  rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : (0 : ℝ) ≤ 2 * π)]
  exact integral_sin_mul_sin_two_pi hn hm

/-- The normalised sines `sin(nx)/√π`, `n ≥ 1`, are orthonormal in `L²(0,2π)`. -/
theorem orthonormal_sinL2 :
    Orthonormal ℝ (fun n : ℕ ↦ (Real.sqrt π)⁻¹ • sinL2 (n + 1)) := by
  constructor
  · -- ‖(√π)⁻¹ • sinL2 (n+1)‖ = 1
    intro n
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr Real.pi_pos)]
    have hnorm : ‖sinL2 (n + 1)‖ = Real.sqrt π := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      congr 1
      have h := real_inner_self_eq_norm_sq (sinL2 (n + 1))
      rw [inner_sinL2 (by omega : 0 < n + 1) (by omega : 0 < n + 1)] at h
      simpa using h.symm
    rw [hnorm, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr Real.pi_pos)]
  · -- ⟪(√π)⁻¹ • sinL2 (n+1), (√π)⁻¹ • sinL2 (m+1)⟫ = 0 for n ≠ m
    intro i j hij
    simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    rw [inner_sinL2 (by omega : 0 < i + 1) (by omega : 0 < j + 1)]
    rw [ite_eq_right (show i + 1 ≠ j + 1 from by omega)]
    simp

/-- **`sin(nx) ⇀ 0` weakly in `L²(0,2π)`.** -/
theorem weakTendsto_sinL2 : WeakTendsto (fun n : ℕ ↦ sinL2 (n + 1)) 0 := by
  set e := fun n : ℕ ↦ (Real.sqrt π)⁻¹ • sinL2 (n + 1)
  have hweak : WeakTendsto e 0 := weakTendsto_zero_of_orthonormal orthonormal_sinL2
  intro ℓ
  simp only [map_zero]
  -- sinL2 (n+1) = √π • e n, so ℓ(sinL2 (n+1)) = √π • ℓ(e n)
  have heq : ∀ n, sinL2 (n + 1) = Real.sqrt π • e n := by
    intro n; simp [e, smul_smul, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr Real.pi_pos)]
  have h0 : Tendsto (fun n ↦ ℓ (e n)) atTop (𝓝 0) := by
    have := hweak ℓ; simpa using this
  change Tendsto (fun n ↦ ℓ (sinL2 (n + 1))) atTop (𝓝 0)
  simp_rw [heq, map_smul, smul_eq_mul]
  simpa [mul_zero] using h0.const_mul (Real.sqrt π)

/-- **`sin(nx)` does not converge strongly in `L²(0,2π)`.** -/
theorem not_tendsto_sinL2 (y : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (2 * π)))) :
    ¬ Tendsto (fun n : ℕ ↦ sinL2 (n + 1)) atTop (𝓝 y) := by
  set e := fun n : ℕ ↦ (Real.sqrt π)⁻¹ • sinL2 (n + 1)
  intro h
  have : Tendsto e atTop (𝓝 ((Real.sqrt π)⁻¹ • y)) := by
    exact h.const_smul (Real.sqrt π)⁻¹
  exact not_tendsto_of_orthonormal orthonormal_sinL2 _ this

/-! ### Another example: the standard basis of `ℓ²` -/

/-- The standard basis `eₙ = lp.single 2 n 1` of `ℓ²(ℕ)`. -/
noncomputable def stdBasis (n : ℕ) : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 n (1 : ℝ)

/-- The standard basis of `ℓ²` is orthonormal. -/
theorem orthonormal_stdBasis : Orthonormal ℝ stdBasis := by
  constructor
  · intro i
    simp only [stdBasis]
    rw [lp.norm_single (show (0 : ENNReal) < 2 from by norm_num)]
    simp
  · intro i j hij
    change ⟪stdBasis i, stdBasis j⟫_ℝ = 0
    unfold stdBasis
    rw [lp.inner_single_left (𝕜 := ℝ)]
    rw [show (lp.single (E := fun _ : ℕ ↦ ℝ) 2 j 1 : lp _ 2) i = (0 : ℝ) from
      lp.single_apply_ne 2 j 1 hij]
    simp

/-- The standard basis of `ℓ²` converges weakly to `0`. -/
theorem weakTendsto_stdBasis : WeakTendsto stdBasis 0 :=
  weakTendsto_zero_of_orthonormal orthonormal_stdBasis

/-- The standard basis of `ℓ²` has no strong limit. -/
theorem not_tendsto_stdBasis (y : lp (fun _ : ℕ ↦ ℝ) 2) : ¬ Tendsto stdBasis atTop (𝓝 y) :=
  not_tendsto_of_orthonormal orthonormal_stdBasis y

end WeakConv

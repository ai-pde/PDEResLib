import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».GlobalExistence.Conservation.MomentTests
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Bounds for dilated smooth tests of moments of degree at most two -/

open Filter PDEResLib
open scoped ContDiff NNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3

/-- A compactly supported test dilated with a prefactor of degree at most two
has a uniform second derivative bound. -/
theorem exists_norm_secondDerivative_dilation_le (φ : 𝓢(V, ℂ)) {j : ℕ} (hj : j ≤ 2) :
    ∃ C ≥ (0 : ℝ), ∀ r : ℝ, 1 ≤ r → ∀ v : V,
      ‖iteratedFDeriv ℝ 2 (fun v => (r ^ j : ℝ) • φ (r⁻¹ • v)) v‖ ≤ C := by
  let C := SchwartzMap.seminorm ℝ 0 2 φ
  refine ⟨C, apply_nonneg _ _, fun r hr v => ?_⟩
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hφ : ContDiff ℝ 2 (φ : V → ℂ) := φ.smooth 2
  have hDil : ContDiff ℝ 2 (fun v : V => φ (r⁻¹ • v)) := hφ.comp (contDiff_const_smul _)
  have hs :
      iteratedFDeriv ℝ 2 (fun v => (r ^ j : ℝ) • φ (r⁻¹ • v)) v =
        (r ^ j : ℝ) • ((r⁻¹ : ℝ) ^ 2 • iteratedFDeriv ℝ 2 (φ : V → ℂ) (r⁻¹ • v)) := by
    rw [iteratedFDeriv_const_smul_apply' hDil.contDiffAt,
      iteratedFDeriv_comp_const_smul r⁻¹ hφ]
  have hp : r ^ j * (r⁻¹) ^ 2 ≤ 1 := by
    rw [inv_pow, ← div_eq_mul_inv, div_le_one (pow_pos hr₀ _)]
    exact pow_le_pow_right₀ hr hj
  rw [hs, ← mul_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (r ^ j * (r⁻¹) ^ 2) * C :=
      mul_le_mul_of_nonneg_left (by
        simpa using SchwartzMap.le_seminorm ℝ 0 2 φ (r⁻¹ • v)) (by positivity)
    _ ≤ C := mul_le_of_le_one_left (apply_nonneg _ _) hp

/-- `Landau.cutoff 0 (((R : ℝ) + 1)⁻¹ • v)` equals `Landau.cutoff R v`. -/
private theorem cutoff_rescale (R : ℕ) (v : V) :
    Landau.cutoff 0 (((R : ℝ) + 1)⁻¹ • v) = Landau.cutoff R v := by
  unfold Landau.cutoff
  simp

/-- Uniform second derivatives of the localized collision invariants. -/
theorem exists_norm_secondDerivative_hydroMomentTest_le (i : HydroIdx 3) :
    ∃ C ≥ (0 : ℝ), ∀ R : ℕ, ∀ v : V,
      ‖iteratedFDeriv ℝ 2 (hydroMomentTest R i : V → ℂ) v‖ ≤ C := by
  have hR (R : ℕ) : (1 : ℝ) ≤ (R : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg R)
  cases i with
  | mass =>
    obtain ⟨C, hC, h⟩ := exists_norm_secondDerivative_dilation_le (hydroMomentTest 0 .mass)
      (j := 0) (by norm_num)
    refine ⟨C, hC, fun R v => ?_⟩
    have he : (hydroMomentTest R .mass : V → ℂ) =
        fun x => (((R : ℝ) + 1) ^ (0 : ℕ) : ℝ) •
          hydroMomentTest 0 .mass (((R : ℝ) + 1)⁻¹ • x) := by
      funext x
      simp only [hydroMomentTest_apply, hydroPoly, cutoff_rescale, pow_zero, one_smul]
    rw [he]
    exact h _ (hR R) v
  | mom j =>
    obtain ⟨C, hC, h⟩ := exists_norm_secondDerivative_dilation_le (hydroMomentTest 0 (.mom j))
      (j := 1) (by norm_num)
    refine ⟨C, hC, fun R v => ?_⟩
    let r : ℝ := (R : ℝ) + 1
    have hr : 0 < r := zero_lt_one.trans_le (hR R)
    have he : (hydroMomentTest R (.mom j) : V → ℂ) =
        fun x => r ^ (1 : ℕ) • hydroMomentTest 0 (.mom j) (r⁻¹ • x) := by
      funext x
      have hh : Landau.cutoff 0 (r⁻¹ • x) = Landau.cutoff R x := cutoff_rescale R x
      simp only [hydroMomentTest_apply, hydroPoly, Real.sqrt_one, div_one, PiLp.zero_apply,
        sub_zero, pow_one, PiLp.smul_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_mul,
        Complex.ofReal_inv, hh]
      field_simp [Complex.ofReal_ne_zero.2 hr.ne']
      <;> ring
    rw [he]
    exact h _ (hR R) v
  | energy =>
    let δ := (3 : ℝ) / Real.sqrt 6
    let χ := hydroMomentTest 0 .mass
    let ψ := hydroMomentTest 0 .energy + (δ : ℂ) • χ
    obtain ⟨C, hC, h⟩ := exists_norm_secondDerivative_dilation_le ψ (j := 2) le_rfl
    obtain ⟨C₀, hC₀, h₀⟩ := exists_norm_secondDerivative_dilation_le ((δ : ℂ) • χ)
      (j := 0) (by norm_num)
    refine ⟨C + C₀, add_nonneg hC hC₀, fun R v => ?_⟩
    let r : ℝ := (R : ℝ) + 1
    have hr : 0 < r := zero_lt_one.trans_le (hR R)
    have hψ (x : V) : ψ x = (Landau.cutoff 0 x : ℂ) * ((‖x‖ ^ 2 / Real.sqrt 6 : ℝ) : ℂ) := by
      have h6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
      dsimp [ψ, χ, δ]
      simp only [SchwartzMap.add_apply, SchwartzMap.smul_apply, smul_eq_mul, hydroMomentTest_apply,
        hydroPoly, sub_zero, div_one, mul_one, Complex.ofReal_div, Complex.ofReal_sub,
        Complex.ofReal_pow]
      push_cast
      simp only [Complex.real_smul]
      push_cast
      ring
    have he : (hydroMomentTest R .energy : V → ℂ) =
        fun x => r ^ (2 : ℕ) • ψ (r⁻¹ • x) - r ^ (0 : ℕ) • ((δ : ℂ) • χ) (r⁻¹ • x) := by
      funext x
      have hh : Landau.cutoff 0 (r⁻¹ • x) = Landau.cutoff R x := cutoff_rescale R x
      simp only [hψ, hydroMomentTest_apply, hydroPoly, SchwartzMap.smul_apply, χ,
        pow_zero, one_smul, smul_eq_mul, Complex.real_smul, hh, sub_zero, div_one,
        norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le, Complex.ofReal_div, Complex.ofReal_sub,
        Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv, mul_pow, mul_one]
      dsimp only [δ]
      push_cast
      have hz : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
      have h6 : (Real.sqrt 6 : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by norm_num)).ne'
      field_simp [hz, h6]
      <;> ring
    have hφ (z : 𝓢(V, ℂ)) (p : ℕ) :
        ContDiff ℝ 2 (fun x : V => r ^ p • z (r⁻¹ • x)) :=
      ((z.smooth 2).comp (contDiff_const_smul _)).const_smul _
    rw [he, fun_iteratedFDeriv_sub_apply (hφ ψ 2).contDiffAt
      (hφ ((δ : ℂ) • χ) 0).contDiffAt]
    exact (norm_sub_le _ _).trans (add_le_add (h _ (hR R) v) (h₀ _ (hR R) v))

/-- Once the spatial cutoff radius is large enough, a localized velocity
test agrees with the collision invariant in a neighborhood of any fixed velocity. -/
theorem hydroMomentTest_eventually_eq (i : HydroIdx 3) (v : V) :
    ∀ᶠ R : ℕ in atTop, (hydroMomentTest R i : V → ℂ) =ᶠ[𝓝 v]
      fun x => (hydroPoly (0 : V) 1 i x : ℂ) := by
  filter_upwards [Landau.cutoff_eventually_one v] with R hR
  filter_upwards [hR] with x hx
  simp [hydroMomentTest_apply, hx]

/-- The cutoffs of a hydrodynamic test have uniformly Lipschitz first derivatives. -/
theorem exists_lipschitz_fderiv_hydroMomentTest (i : HydroIdx 3) :
    ∃ L : ℝ≥0, ∀ R : ℕ, LipschitzWith L (fderiv ℝ (hydroMomentTest R i : V → ℂ)) := by
  obtain ⟨C, hC, h⟩ := exists_norm_secondDerivative_hydroMomentTest_le i
  refine ⟨⟨C, hC⟩, fun R => ?_⟩
  let φ : V → ℂ := hydroMomentTest R i
  have hφ : ContDiff ℝ 1 (fderiv ℝ φ) :=
    (contDiff_succ_iff_fderiv.1 ((hydroMomentTest R i).smooth 2)).2.2
  refine lipschitzWith_of_nnnorm_fderiv_le (hφ.differentiable one_ne_zero) fun v => ?_
  change ‖fderiv ℝ (fderiv ℝ φ) v‖ ≤ C
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  exact h R v

end KineticTheory.Boltzmann.AMSY

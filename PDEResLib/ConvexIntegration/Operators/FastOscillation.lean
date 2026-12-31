import PDEResLib.ConvexIntegration.Torus.Partition
import PDEResLib.ConvexIntegration.Torus.SmoothNorms
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Fast oscillations against slowly varying functions

**Lemma 2.6 of Modena–Székelyhidi** in a general form: for `F` Lipschitz with constant `L` (with
respect to the sup norm on `ℝ^ι`) and `G` continuous periodic,

  `|∫_𝕋 F(x) G(n x) dx − (∫_𝕋 F)(∫_𝕋 G)| ≤ (2 L / n) ∫_𝕋 |G|`

(`Torus.abs_integral_mul_nsmul_sub_le`). In particular, if `∫ G = 0`,
`|∫ F(x) G(n x) dx| ≤ (2 L / n) ‖G‖_{L¹}` (`Torus.abs_integral_mul_nsmul_le_of_integral_eq_zero`).

The proof partitions the cube into the `n^{|ι|}` small cubes of side `1/n`
(`setIntegral_cube_eq_sum_box`): on each of them `F` varies by at most `L/n`, while `G(n ·)` runs
through a full period. For `C¹` periodic `F` the Lipschitz constant is `sup ‖DF‖`
(`Torus.IsPeriodic.abs_sub_le_supNorm_fderiv_mul`).
-/

open MeasureTheory Set Filter
open scoped ContDiff

namespace Torus

variable {ι : Type*} [Fintype ι]

/-- A `C¹` periodic function is Lipschitz with constant `sup ‖DF‖` (sup norm on `ℝ^ι`). -/
theorem IsPeriodic.abs_sub_le_supNorm_fderiv_mul {F : (ι → ℝ) → ℝ} (hF : IsPeriodic F)
    (hc : ContDiff ℝ 1 F) (x y : (ι → ℝ)) :
    |F x - F y| ≤ supNorm (_root_.fderiv ℝ F) * ‖x - y‖ := by
  have hd : Differentiable ℝ F := hc.differentiable one_ne_zero
  have hbound : ∀ z, ‖_root_.fderiv ℝ F z‖ ≤ supNorm (_root_.fderiv ℝ F) :=
    hF.fderiv.norm_le_supNorm (hc.continuous_fderiv one_ne_zero)
  have := Convex.norm_image_sub_le_of_norm_fderiv_le (s := univ) (fun z _ ↦ hd z)
    (fun z _ ↦ hbound z) convex_univ (mem_univ y) (mem_univ x)
  simpa [Real.norm_eq_abs] using this

variable [DecidableEq ι]

omit [DecidableEq ι] in
/-- **Fast oscillation estimate** (Lemma 2.6, general form): for `L`-Lipschitz `F` and continuous
periodic `G`, `|∫ F(x) G(n x) dx − ∫F ∫G| ≤ (2L/n) ∫|G|`. -/
theorem abs_integral_mul_nsmul_sub_le {F G : (ι → ℝ) → ℝ} (hFc : Continuous F) {L : ℝ}
    (hL0 : 0 ≤ L) (hL : ∀ x y, |F x - F y| ≤ L * ‖x - y‖) (hG : IsPeriodic G) (hGc : Continuous G)
    {n : ℕ} (hn : n ≠ 0) :
    |(∫ x, F x * G ((n : ℝ) • x) ∂vol ι) - (∫ x, F x ∂vol ι) * ∫ x, G x ∂vol ι|
      ≤ 2 * L / n * ∫ x, |G x| ∂vol ι := by
  classical
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  set N : ℝ := (n : ℝ) ^ Fintype.card ι with hNdef
  have hN : 0 < N := by positivity
  set a := ∫ x, |G x| ∂vol ι with hadef
  set g := ∫ x, G x ∂vol ι with hgdef
  have ha0 : 0 ≤ a := integral_nonneg fun x ↦ abs_nonneg _
  have hga : |g| ≤ a := abs_integral_le_integral_abs
  -- the partition formulas
  have hGm : ∀ (m : ι → ℤ) (y : ι → ℝ),
      G ((n : ℝ) • ((n : ℝ)⁻¹ • (latticePt m + y))) = G y := by
    intro m y
    rw [smul_smul, mul_inv_cancel₀ hn'.ne', one_smul, hG.latticePt_add]
  have hP1 := setIntegral_cube_eq_sum_box (φ := fun x ↦ F x * G ((n : ℝ) • x))
    (hFc.mul (hGc.comp (continuous_const_smul _))) hn
  have hP2 := setIntegral_cube_eq_sum_box (φ := F) hFc hn
  simp only [hGm] at hP1
  -- the pieces
  set c : (ι → ℤ) → ℝ := fun m ↦ F ((n : ℝ)⁻¹ • latticePt m) with hcdef
  set A : (ι → ℤ) → ℝ := fun m ↦ ∫ y in cube ι, F ((n : ℝ)⁻¹ • (latticePt m + y)) * G y with hAdef
  set B : (ι → ℤ) → ℝ := fun m ↦ ∫ y in cube ι, F ((n : ℝ)⁻¹ • (latticePt m + y)) with hBdef
  -- `F` varies by at most `L / n` on each small cube
  have hvar : ∀ (m : ι → ℤ), ∀ y ∈ cube ι,
      |F ((n : ℝ)⁻¹ • (latticePt m + y)) - c m| ≤ L / n := by
    intro m y hy
    have h1 := hL ((n : ℝ)⁻¹ • (latticePt m + y)) ((n : ℝ)⁻¹ • latticePt m)
    have h2 : (n : ℝ)⁻¹ • (latticePt m + y) - (n : ℝ)⁻¹ • latticePt m = (n : ℝ)⁻¹ • y := by
      rw [smul_add]; abel
    rw [h2, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hn')] at h1
    calc |F ((n : ℝ)⁻¹ • (latticePt m + y)) - c m| ≤ L * ((n : ℝ)⁻¹ * ‖y‖) := h1
      _ ≤ L * ((n : ℝ)⁻¹ * 1) := by gcongr; exact norm_le_one_of_mem_cube hy
      _ = L / n := by ring
  have hFm : ∀ m : ι → ℤ, Continuous fun y ↦ F ((n : ℝ)⁻¹ • (latticePt m + y)) := fun m ↦
    hFc.comp ((continuous_const.add continuous_id).const_smul ((n : ℝ)⁻¹))
  have hA : ∀ m, |A m - c m * g| ≤ L / n * a := by
    intro m
    have heq : ∫ y in cube ι, (F ((n : ℝ)⁻¹ • (latticePt m + y)) - c m) * G y
        = A m - c m * g := by
      simp only [hAdef, hgdef]
      have h1 : ∀ y, (F ((n : ℝ)⁻¹ • (latticePt m + y)) - c m) * G y
          = F ((n : ℝ)⁻¹ • (latticePt m + y)) * G y - c m * G y := fun y ↦ by ring
      simp_rw [h1]
      have hi1 : Integrable (fun y ↦ F ((n : ℝ)⁻¹ • (latticePt m + y)) * G y) (vol ι) :=
        integrable_vol_of_continuous ((hFm m).mul hGc)
      have hi2 : Integrable (fun y ↦ c m * G y) (vol ι) :=
        integrable_vol_of_continuous (continuous_const.mul hGc)
      rw [integral_sub hi1 hi2, integral_const_mul]
    rw [← heq]
    refine abs_integral_le_integral_abs.trans ?_
    calc ∫ y in cube ι, |(F ((n : ℝ)⁻¹ • (latticePt m + y)) - c m) * G y|
        ≤ ∫ y in cube ι, L / n * |G y| := by
          refine setIntegral_mono_on
            (integrable_vol_of_continuous (((hFm m).sub continuous_const).mul hGc).abs)
            (integrable_vol_of_continuous (continuous_const.mul hGc.abs)) measurableSet_cube
            fun y hy ↦ ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hvar m y hy) (abs_nonneg _)
      _ = L / n * a := integral_const_mul _ _
  have hB : ∀ m, |B m - c m| ≤ L / n := by
    intro m
    have heq : ∫ y in cube ι, (F ((n : ℝ)⁻¹ • (latticePt m + y)) - c m) = B m - c m := by
      simp only [hBdef]
      rw [integral_sub (integrable_vol_of_continuous (hFm m)) (integrable_const _),
        integral_const]
      simp [measureReal_def]
    rw [← heq]
    refine abs_integral_le_integral_abs.trans ?_
    calc ∫ y in cube ι, |F ((n : ℝ)⁻¹ • (latticePt m + y)) - c m|
        ≤ ∫ y in cube ι, L / n := by
          refine setIntegral_mono_on
            (integrable_vol_of_continuous ((hFm m).sub continuous_const).abs)
            (integrable_const _) measurableSet_cube fun y hy ↦ hvar m y hy
      _ = L / n := by rw [integral_const]; simp [measureReal_def]
  -- assemble
  have hcard : ((box ι n).card : ℝ) = N := by rw [card_box]; push_cast; rfl
  rw [hP1, hP2]
  simp only [smul_eq_mul]
  have hsplit : N⁻¹ * (∑ m ∈ box ι n, A m) - N⁻¹ * (∑ m ∈ box ι n, B m) * g
      = N⁻¹ * ∑ m ∈ box ι n, ((A m - c m * g) + (c m - B m) * g) := by
    have : ∀ m, (A m - c m * g) + (c m - B m) * g = A m - B m * g := fun m ↦ by ring
    rw [Finset.sum_congr rfl fun m _ ↦ this m, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  rw [hsplit, abs_mul, abs_of_pos (inv_pos.2 hN)]
  calc N⁻¹ * |∑ m ∈ box ι n, ((A m - c m * g) + (c m - B m) * g)|
      ≤ N⁻¹ * ∑ m ∈ box ι n, (L / n * a + L / n * |g|) := by
        gcongr
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
        calc |(A m - c m * g) + (c m - B m) * g| ≤ |A m - c m * g| + |(c m - B m) * g| :=
              abs_add_le _ _
          _ ≤ L / n * a + L / n * |g| := by
              rw [abs_mul]
              refine add_le_add (hA m) ?_
              rw [abs_sub_comm]
              exact mul_le_mul_of_nonneg_right (hB m) (abs_nonneg _)
    _ = L / n * a + L / n * |g| := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard, ← mul_assoc, inv_mul_cancel₀ hN.ne', one_mul]
    _ ≤ L / n * a + L / n * a := by
        have : L / n * |g| ≤ L / n * a := mul_le_mul_of_nonneg_left hga (by positivity)
        linarith
    _ = 2 * L / n * a := by ring

omit [DecidableEq ι] in
/-- **Lemma 2.6**: for mean-zero continuous periodic `G` and `L`-Lipschitz `F`,
`|∫ F(x) G(n x) dx| ≤ (2L/n) ‖G‖_{L¹}`. -/
theorem abs_integral_mul_nsmul_le_of_integral_eq_zero {F G : (ι → ℝ) → ℝ} (hFc : Continuous F)
    {L : ℝ} (hL0 : 0 ≤ L) (hL : ∀ x y, |F x - F y| ≤ L * ‖x - y‖) (hG : IsPeriodic G)
    (hGc : Continuous G) (hG0 : ∫ x, G x ∂vol ι = 0) {n : ℕ} (hn : n ≠ 0) :
    |∫ x, F x * G ((n : ℝ) • x) ∂vol ι| ≤ 2 * L / n * ∫ x, |G x| ∂vol ι := by
  classical
  have := abs_integral_mul_nsmul_sub_le hFc hL0 hL hG hGc hn
  rwa [hG0, mul_zero, sub_zero] at this

end Torus

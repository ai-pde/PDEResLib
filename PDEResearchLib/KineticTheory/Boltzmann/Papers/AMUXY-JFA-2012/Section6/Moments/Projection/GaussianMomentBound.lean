import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.Maxwellian.PowerGaussian
import PDEResearchLib.Toolkit.MeasureTheory.Kernels.VolterraKernelL2Bound
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Basic.Lp
import PDEResearchLib.KineticTheory.Boltzmann.Basic

/-!
# The velocity integral in the Gaussian moment estimate

The proof of (6.7) (p. 993) bounds integrals of the form
`∫∫ μ^{1/8}_* (μ^{1/8} |f|) (μ^{1/8} |g|)_* μ^{1/8} |v − v_*|^{γ+1} dv_* dv` by
`‖⟨v⟩^l f‖_{L²} ‖⟨v⟩^m g‖_{L²}`. This file proves the underlying kernel estimate: a symmetric kernel
`|v − w|^α` times two Gaussian factors, with `α > −3`, has bounded row integrals, and Schur's test
gives the bilinear `L²` bound.

## Main results

* `gaussianRelativeKernel`: the kernel `|v − w|^α` times Gaussian factors.
* `exists_lintegral_gaussianRelativeKernel_mul_le`: the bilinear bound.
-/

open MeasureTheory PDEResLib
open scoped ENNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3

/-- A relative power between two Gaussian factors. -/
def gaussianRelativeKernel (α ρ : ℝ) (v w : V) : ℝ≥0∞ :=
  ENNReal.ofReal (‖v - w‖ ^ α * Real.exp (-(ρ * ‖v‖ ^ 2)) * Real.exp (-(ρ * ‖w‖ ^ 2)))

/-- The Gaussian relative kernel is symmetric. -/
private theorem gaussianRelativeKernel_swap (α ρ : ℝ) (v w : V) :
    gaussianRelativeKernel α ρ w v = gaussianRelativeKernel α ρ v w := by
  unfold gaussianRelativeKernel
  rw [norm_sub_rev w v, mul_right_comm]

/-- For `α > −3`, the row integrals of the Gaussian relative kernel are bounded uniformly in `v`. -/
private theorem exists_lintegral_gaussianRelativeKernel_le {α ρ : ℝ}
    (hα : -3 < α) (hρ : 0 < ρ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ v : V, (∫⁻ w, gaussianRelativeKernel α ρ v w) ≤ C := by
  obtain ⟨C, hC, hBound⟩ := exists_lintegral_norm_rpow_mul_bracket_mul_gaussian_le
    (E := V) α 0 0 (by simpa [finrank_euclideanSpace_fin] using hα) hρ
  obtain ⟨A, hA, hAbsorb⟩ := bracket_pow_mul_exp_le (E := V) (2 * ⌈|α|⌉₊) hρ
  have hv (v : V) : bracket v ^ α * Real.exp (-(ρ * ‖v‖ ^ 2)) ≤ A :=
    (mul_le_mul_of_nonneg_right (bracket_rpow_le_pow v α) (Real.exp_nonneg _)).trans
      ((hAbsorb v).trans (mul_le_of_le_one_right hA
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))))
  refine ⟨C * ENNReal.ofReal A, by finiteness, fun v => ?_⟩
  rw [← lintegral_add_right_eq_self (gaussianRelativeKernel α ρ v) v]
  have he (z : V) : gaussianRelativeKernel α ρ v (z + v) =
      ENNReal.ofReal (Real.exp (-(ρ * ‖v‖ ^ 2))) *
        ENNReal.ofReal (‖z‖ ^ α * Real.exp (-(ρ * ‖z + v‖ ^ 2))) := by
    rw [gaussianRelativeKernel, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
      norm_sub_rev v (z + v), add_sub_cancel_right, ← mul_assoc, mul_comm (Real.exp _)]
  simp_rw [he, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have h := hBound v
  simp only [Real.rpow_zero, mul_one, add_zero] at h
  refine (mul_le_mul_right h _).trans ?_
  rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (by rw [mul_comm]; exact hv v)) _

/-- Schur's test for a symmetric kernel with bounded row integrals:
`∫∫ k(v, w) |f(w)| |g(v)| ≤ C ‖f‖_{L²} ‖g‖_{L²}`. -/
private theorem lintegral_schur_symm {k : V × V → ℝ≥0∞}
    (hk : Measurable k) (hSymm : ∀ v w : V, k (w, v) = k (v, w))
    {C : ℝ≥0∞} (hC : ∀ v : V, (∫⁻ w, k (v, w)) ≤ C)
    {f g : V → ℝ} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ v : V, ∫⁻ w : V, k (v, w) * ‖f w‖ₑ * ‖g v‖ₑ) ≤
      C * eLpNorm f 2 volume * eLpNorm g 2 volume := by
  let F (z : V × V) := k z ^ (1 / 2 : ℝ) * ‖f z.2‖ₑ
  let G (z : V × V) := k z ^ (1 / 2 : ℝ) * ‖g z.1‖ₑ
  have hF : Measurable F := (hk.pow_const _).mul (hf.enorm.comp measurable_snd)
  have hG : Measurable G := (hk.pow_const _).mul (hg.enorm.comp measurable_fst)
  have hp := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.prod volume)
    Real.HolderConjugate.two_two hF.aemeasurable hG.aemeasurable
  simp only [Pi.mul_apply, ENNReal.rpow_two] at hp
  have hK (x : ℝ≥0∞) : x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
    rw [← sq, VolterraKernel.rpow_half_pow_two]
  have hP (z : V × V) : F z * G z = k z * ‖f z.2‖ₑ * ‖g z.1‖ₑ := by
    dsimp only [F, G]
    rw [mul_assoc, mul_left_comm ‖f z.2‖ₑ, ← mul_assoc, ← mul_assoc, hK]
  have hL (a : V → ℝ) (ha : Measurable a) :
      (∫⁻ z : V × V, (k z ^ (1 / 2 : ℝ) * ‖a z.1‖ₑ) ^ (2 : ℕ) ∂volume.prod volume) ≤
        C * eLpNorm a 2 volume ^ 2 := by
    have hM : Measurable (fun z : V × V => (k z ^ (1 / 2 : ℝ) * ‖a z.1‖ₑ) ^ (2 : ℕ)) :=
      ((hk.pow_const _).mul (ha.enorm.comp measurable_fst)).pow_const _
    rw [lintegral_prod _ hM.aemeasurable, eLpNorm_two_sq,
      ← lintegral_const_mul _ (ha.enorm.pow_const (2 : ℕ))]
    apply lintegral_mono
    intro v
    simp only [mul_pow, VolterraKernel.rpow_half_pow_two]
    have hk' : Measurable (fun y : V => k (v, y)) :=
      hk.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_mul_const _ hk']
    exact mul_le_mul_left (hC v) _
  have hLF : (∫⁻ z : V × V, F z ^ 2 ∂volume.prod volume) ≤ C * eLpNorm f 2 volume ^ 2 := by
    rw [← lintegral_prod_swap (fun z : V × V => F z ^ 2)]
    simpa only [Prod.swap, F, hSymm] using hL f hf
  have hM : Measurable (fun z : V × V => k z * ‖f z.2‖ₑ * ‖g z.1‖ₑ) :=
    (hk.mul (hf.enorm.comp measurable_snd)).mul (hg.enorm.comp measurable_fst)
  rw [← lintegral_prod _ hM.aemeasurable, ← lintegral_congr hP]
  refine hp.trans ((mul_le_mul' (ENNReal.rpow_le_rpow hLF (by norm_num))
    (ENNReal.rpow_le_rpow (hL g hg) (by norm_num))).trans_eq ?_)
  have hpow (x : ℝ≥0∞) : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (1 / 2 : ℝ)), hpow]
  calc
    _ = (C ^ (1 / 2 : ℝ) * C ^ (1 / 2 : ℝ)) * eLpNorm f 2 volume * eLpNorm g 2 volume := by
      ac_rfl
    _ = _ := by rw [hK]

/-- The two Gaussian factors absorb the growth of any locally integrable
relative power. The resulting bilinear bound uses two ordinary L² norms. -/
theorem exists_lintegral_gaussianRelativeKernel_mul_le {α ρ : ℝ} (hα : -3 < α) (hρ : 0 < ρ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (f g : V → ℝ), Measurable f → Measurable g →
      (∫⁻ v : V, ∫⁻ w : V, gaussianRelativeKernel α ρ v w * ‖f w‖ₑ * ‖g v‖ₑ) ≤
        C * eLpNorm f 2 volume * eLpNorm g 2 volume := by
  obtain ⟨C, hC, hBound⟩ := exists_lintegral_gaussianRelativeKernel_le hα hρ
  have hm : Measurable (fun z : V × V => gaussianRelativeKernel α ρ z.1 z.2) := by
    unfold gaussianRelativeKernel
    fun_prop
  exact ⟨C, hC, fun _ _ hf hg =>
    lintegral_schur_symm hm (gaussianRelativeKernel_swap α ρ) hBound hf hg⟩

end KineticTheory.Boltzmann.AMUXY.JFA

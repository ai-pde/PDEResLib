import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.SobolevInequality.TestFunctionBound
import Mathlib.Analysis.InnerProductSpace.NormPow

/-!
# The Gagliardo–Nirenberg–Sobolev inequality from its endpoint case

Evans' derivation of the Gagliardo–Nirenberg–Sobolev inequality for `1 < p < n` from its endpoint
case `p = 1`, with the endpoint inequality as a hypothesis, so that the constant is explicit in
terms of the endpoint constant `Cₙ`. Here `E` is a real normed space of finite dimension `n`, `μ`
an additive Haar measure, `F` a real Hilbert space, `1/p* = 1/p - 1/n` and `γ = p(n-1)/(n-p)`.

If `‖v‖_{L^{n/(n-1)}} ≤ Cₙ ‖Dv‖_{L¹}` for all real `v ∈ C¹_c(E)` (or all real `v ∈ W^{1,1}(E)`),
then `‖u‖_{L^{p*}} ≤ Cₙ γ ‖Du‖_{Lᵖ}` for every `u ∈ C¹_c(E; F)`, every `u ∈ W^{1,p}(E; F)` and
every `u ∈ W₀^{1,p}(Ω; F)`.

The proof applies the endpoint inequality to `v = |u|^γ`, uses
`|D(|u|^γ)| ≤ γ |u|^{γ-1} |Du|` and Hölder's inequality with exponents `p/(p-1)` and `p`; since
`γ n/(n-1) = (γ-1) p/(p-1) = p*`, this gives `‖u‖_{p*}^γ ≤ Cₙ γ ‖u‖_{p*}^{γ-1} ‖Du‖_p`. It is the
argument of Mathlib's `MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq_inner`, with Mathlib's
endpoint constant replaced by `Cₙ`.

## Main results

* `PDEResLib.eLpNorm_le_eLpNorm_fderiv_of_eq_of_endpoint`: the `C¹_c` statement.
* `PDEResLib.MemWkp.eLpNorm_le_eLpNorm_weakIteratedFDeriv_of_endpoint` and
  `PDEResLib.MemWkpZero.eLpNorm_le_eLpNorm_weakIteratedFDeriv_of_endpoint`: the statements on
  `W^{1,p}(E; F)` and `W₀^{1,p}(Ω; F)`, from the endpoint inequality on `W^{1,1}(E)`.
-/

open MeasureTheory TopologicalSpace Filter Module
open scoped ENNReal NNReal

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {n' : ℝ≥0} {Cn : ℝ≥0} {p p' : ℝ≥0}

omit [CompleteSpace F] [μ.IsAddHaarMeasure] in
/-- **Gagliardo–Nirenberg–Sobolev from the endpoint inequality**, `C¹_c` form (Evans' argument):
if `‖v‖_{L^{n'}} ≤ Cₙ ‖Dv‖_{L¹}` for all real `v ∈ C¹_c(E)`, `n' = n/(n-1)` the Hölder conjugate of
`n = dim E`, then for `1 < p` and `1/p' = 1/p - 1/n`, every `u ∈ C¹_c(E; F)` with values in a
Hilbert space satisfies `‖u‖_{L^{p'}} ≤ Cₙ γ ‖Du‖_{Lᵖ}`, `γ = p(n-1)/(n-p)`. -/
theorem eLpNorm_le_eLpNorm_fderiv_of_eq_of_endpoint [IsFiniteMeasureOnCompacts μ]
    (hn : NNReal.HolderConjugate (finrank ℝ E) n')
    (hend : ∀ v : E → ℝ, ContDiff ℝ 1 v → HasCompactSupport v →
      eLpNorm v n' μ ≤ Cn * eLpNorm (fderiv ℝ v) 1 μ)
    {u : E → F} (hu : ContDiff ℝ 1 u) (h2u : HasCompactSupport u) (hp : 1 < p)
    (hp' : (p' : ℝ)⁻¹ = p⁻¹ - (finrank ℝ E : ℝ)⁻¹) :
    eLpNorm u p' μ ≤
      Cn * Real.toNNReal (p * ((finrank ℝ E : ℝ) - 1) / ((finrank ℝ E : ℝ) - p)) *
        eLpNorm (fderiv ℝ u) p μ := by
  by_cases hp'0 : p' = 0
  · simp [hp'0, eLpNorm_exponent_zero hu.continuous.aestronglyMeasurable]
  set n := finrank ℝ E
  have h1n : (1 : ℝ) < n := by exact_mod_cast hn.lt
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have h2p : (p : ℝ) < n := by
    have : 0 < p⁻¹ - (n : ℝ)⁻¹ :=
      NNReal.coe_lt_coe.mpr (pos_iff_ne_zero.mpr (inv_ne_zero hp'0)) |>.trans_eq hp'
    rw [NNReal.coe_inv, sub_pos] at this
    exact (inv_lt_inv₀ (by linarith) (by linarith)).1 this
  have h2n : (0 : ℝ) < n - 1 := by linarith
  have hnp : (0 : ℝ) < n - p := by linarith
  have h3p : (p : ℝ) - 1 ≠ 0 := (sub_pos.2 hp1).ne'
  let q := Real.conjExponent p
  have hq : Real.HolderConjugate p q := .conjExponent hp
  have h2q : 1 / (n' : ℝ) - 1 / q = 1 / (p' : ℝ) := by
    simp_rw -zeta [one_div, hp']
    rw [← hq.one_sub_inv, ← hn.coe.one_sub_inv, sub_sub_sub_cancel_left]
    simp only [NNReal.coe_natCast, NNReal.coe_inv]
  let γ : ℝ≥0 := .mk (p * (n - 1) / (n - p)) (by positivity)
  have h0γ : (γ : ℝ) = p * (n - 1) / (n - p) := rfl
  have h1γ : 1 < (γ : ℝ) := by
    rwa [h0γ, one_lt_div hnp, mul_sub, mul_one, sub_lt_sub_iff_right, lt_mul_iff_one_lt_left]
    exact zero_lt_one.trans h1n
  have h2γ : γ * n' = p' := by
    rw [← NNReal.coe_inj, ← inv_inj, hp', NNReal.coe_mul, h0γ, hn.coe.conjugate_eq]
    simp [field]
  have h3γ : (γ - 1) * q = p' := by
    rw [← inv_inj, hp', h0γ, hq.conjugate_eq]
    have : (p : ℝ) * (n - 1) - (n - p) = n * (p - 1) := by ring
    simp [field, this]
  have h4γ : (γ : ℝ) ≠ 0 := (zero_lt_one.trans h1γ).ne'
  by_cases h3u : ∫⁻ x, ‖u x‖ₑ ^ (p' : ℝ) ∂μ = 0
  · rw [eLpNorm_nnreal_eq_lintegral hp'0 hu.continuous.aestronglyMeasurable, h3u,
      ENNReal.zero_rpow_of_pos] <;> positivity
  have h4u : ∫⁻ x, ‖u x‖ₑ ^ (p' : ℝ) ∂μ ≠ ∞ := by
    refine lintegral_rpow_eNorm_lt_top_of_eLpNorm'_lt_top
      ((NNReal.coe_pos.trans pos_iff_ne_zero).mpr hp'0) ?_ |>.ne
    rw [← eLpNorm_nnreal_eq_eLpNorm' hp'0 hu.continuous.aestronglyMeasurable]
    exact hu.continuous.memLp_of_hasCompactSupport (μ := μ) h2u |>.eLpNorm_lt_top
  have h5u : (∫⁻ x, ‖u x‖ₑ ^ (p' : ℝ) ∂μ) ^ (1 / q) ≠ 0 :=
    ENNReal.rpow_pos (pos_iff_ne_zero.mpr h3u) h4u |>.ne'
  have h6u : (∫⁻ x, ‖u x‖ₑ ^ (p' : ℝ) ∂μ) ^ (1 / q) ≠ ∞ := by finiteness
  have h7u := hu.continuous -- for fun_prop
  let v : E → ℝ := fun x ↦ ‖u x‖ ^ (γ : ℝ)
  have hv : ContDiff ℝ 1 v := hu.norm_rpow h1γ
  have h2v : HasCompactSupport v := h2u.norm.rpow_const h4γ
  have :=
  calc (∫⁻ x, ‖u x‖ₑ ^ (p' : ℝ) ∂μ) ^ (1 / (n' : ℝ)) = eLpNorm v n' μ := by
        rw [← h2γ, eLpNorm_nnreal_eq_lintegral hn.symm.pos.ne' (by fun_prop)]
        simp (discharger := positivity) [v, Real.eNorm_rpow_of_nonneg, ENNReal.rpow_mul]
    _ ≤ Cn * eLpNorm (fderiv ℝ v) 1 μ := hend v hv h2v
    _ = Cn * ∫⁻ x, ‖fderiv ℝ v x‖ₑ ∂μ := by rw [eLpNorm_one_eq_lintegral_eNorm (by fun_prop)]
    _ ≤ Cn * γ * ∫⁻ x, ‖u x‖ₑ ^ ((γ : ℝ) - 1) * ‖fderiv ℝ u x‖ₑ ∂μ := by
      rw [mul_assoc, ← lintegral_const_mul γ]
      · gcongr
        simp_rw [← mul_assoc]
        exact eNorm_fderiv_norm_rpow_le (hu.differentiable one_ne_zero) h1γ
      fun_prop
    _ ≤ Cn * γ * ((∫⁻ x, ‖u x‖ₑ ^ (p' : ℝ) ∂μ) ^ (1 / q) *
        (∫⁻ x, ‖fderiv ℝ u x‖ₑ ^ (p : ℝ) ∂μ) ^ (1 / (p : ℝ))) := by
        gcongr
        convert!
          ENNReal.lintegral_mul_le_Lp_mul_Lq μ (.symm <| .conjExponent <| show 1 < (p : ℝ) from hp)
            ?_ ?_ using 5
        · simp [γ, n, q, ← ENNReal.rpow_mul, ← h3γ]
        · borelize F
          fun_prop
        · fun_prop
    _ = Cn * γ * (∫⁻ x, ‖fderiv ℝ u x‖ₑ ^ (p : ℝ) ∂μ) ^ (1 / (p : ℝ)) *
      (∫⁻ x, ‖u x‖ₑ ^ (p' : ℝ) ∂μ) ^ (1 / q) := by ring
  have hγ : (γ : ℝ≥0) = (p * (n - 1) / (n - p) : ℝ).toNNReal := by
    rw [← NNReal.coe_inj, h0γ, Real.coe_toNNReal _ (by positivity)]
  calc
    eLpNorm u p' μ
      = (∫⁻ x, ‖u x‖ₑ ^ (p' : ℝ) ∂μ) ^ (1 / (p' : ℝ)) :=
      eLpNorm_nnreal_eq_lintegral hp'0 (by fun_prop)
    _ ≤ Cn * γ * (∫⁻ x, ‖fderiv ℝ u x‖ₑ ^ (p : ℝ) ∂μ) ^ (1 / (p : ℝ)) := by
      rwa [← h2q, ENNReal.rpow_sub _ _ h3u h4u, ENNReal.div_le_iff h5u h6u]
    _ = _ := by
      rw [eLpNorm_nnreal_eq_lintegral (zero_lt_one.trans hp).ne' (by fun_prop), ← hγ]

/-- **Gagliardo–Nirenberg–Sobolev on `W^{1,p}(E; F)` from the endpoint inequality on
`W^{1,1}(E)`**: if `‖v‖_{L^{n'}} ≤ Cₙ ‖Dv‖_{L¹}` for every real `v ∈ W^{1,1}(E)` (`n'` the Hölder
conjugate of `n = dim E`), then for `1 < p` and `1/p' = 1/p - 1/n`, every `u ∈ W^{1,p}(E; F)`
with values in a Hilbert space satisfies `‖u‖_{L^{p'}} ≤ Cₙ γ ‖Du‖_{Lᵖ}`, `γ = p(n-1)/(n-p)`. -/
theorem MemWkp.eLpNorm_le_eLpNorm_weakIteratedFDeriv_of_endpoint
    (hn : NNReal.HolderConjugate (finrank ℝ E) n')
    (hend : ∀ v : E → ℝ, MemWkp μ ⊤ 1 1 v →
      eLpNorm v n' μ ≤ Cn * eLpNorm (weakIteratedFDeriv μ ⊤ 1 v) 1 μ)
    {u : E → F} (hu : MemWkp μ ⊤ p 1 u) (hp : 1 < p)
    (hp' : (p' : ℝ)⁻¹ = p⁻¹ - (finrank ℝ E : ℝ)⁻¹) :
    eLpNorm u p' μ ≤
      Cn * Real.toNNReal (p * ((finrank ℝ E : ℝ) - 1) / ((finrank ℝ E : ℝ) - p)) *
        eLpNorm (weakIteratedFDeriv μ ⊤ 1 u) p μ :=
  hu.eLpNorm_le_of_forall_contDiff (by exact_mod_cast hp.le) ENNReal.coe_ne_top _
    fun _ hφ hφc ↦ by
      push_cast
      exact eLpNorm_le_eLpNorm_fderiv_of_eq_of_endpoint hn
        (fun _ hv hvc ↦ eLpNorm_le_eLpNorm_fderiv_of_forall_memWkp hend hv hvc) hφ hφc hp hp'

/-- **Gagliardo–Nirenberg–Sobolev on `W₀^{1,p}(Ω; F)` from the endpoint inequality on
`W^{1,1}(E)`**: under the hypotheses of `MemWkp.eLpNorm_le_eLpNorm_weakIteratedFDeriv_of_endpoint`,
every `u ∈ W₀^{1,p}(Ω; F)` satisfies `‖u‖_{L^{p'}(Ω)} ≤ Cₙ γ ‖Du‖_{Lᵖ(Ω)}`. -/
theorem MemWkpZero.eLpNorm_le_eLpNorm_weakIteratedFDeriv_of_endpoint {Ω : Opens E}
    (hn : NNReal.HolderConjugate (finrank ℝ E) n')
    (hend : ∀ v : E → ℝ, MemWkp μ ⊤ 1 1 v →
      eLpNorm v n' μ ≤ Cn * eLpNorm (weakIteratedFDeriv μ ⊤ 1 v) 1 μ)
    {u : E → F} (hu : MemWkpZero μ Ω p 1 u) (hp : 1 < p)
    (hp' : (p' : ℝ)⁻¹ = p⁻¹ - (finrank ℝ E : ℝ)⁻¹) :
    eLpNorm u p' (μ.restrict Ω) ≤
      Cn * Real.toNNReal (p * ((finrank ℝ E : ℝ) - 1) / ((finrank ℝ E : ℝ) - p)) *
        eLpNorm (weakIteratedFDeriv μ Ω 1 u) p (μ.restrict Ω) :=
  hu.eLpNorm_le_of_forall_contDiff (by exact_mod_cast hp.le) _ fun _ hφ hφc ↦ by
    push_cast
    exact eLpNorm_le_eLpNorm_fderiv_of_eq_of_endpoint hn
      (fun _ hv hvc ↦ eLpNorm_le_eLpNorm_fderiv_of_forall_memWkp hend hv hvc) hφ hφc hp hp'

end PDEResLib

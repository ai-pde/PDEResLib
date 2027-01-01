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

* `PDEResLib.eLpNorm_fderiv_norm_rpow_le`: `‖D(‖u‖^γ)‖_{L^r} ≤ γ ‖u‖_{L^{q(γ-1)}}^{γ-1} ‖Du‖_{Lᵖ}`,
  `1/r = 1/q + 1/p`.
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

omit [FiniteDimensional ℝ E] [CompleteSpace F] [μ.IsAddHaarMeasure] in
/-- **The derivative of a power of the norm in `L^r`**: for `u ∈ C¹(E; F)` with values in a Hilbert
space, `1 < γ` and `1/r = 1/q + 1/p`,
`‖D(‖u‖^γ)‖_{L^r} ≤ γ ‖u‖_{L^{q(γ-1)}}^{γ-1} ‖Du‖_{Lᵖ}`. -/
theorem eLpNorm_fderiv_norm_rpow_le [SecondCountableTopology E] {u : E → F} (hu : ContDiff ℝ 1 u)
    {γ : ℝ} (hγ : 1 < γ) (q p r : ℝ≥0∞) [ENNReal.HolderTriple q p r] :
    eLpNorm (fderiv ℝ fun x ↦ ‖u x‖ ^ γ) r μ ≤ ENNReal.ofReal γ *
      (eLpNorm u (q * ENNReal.ofReal (γ - 1)) μ ^ (γ - 1) * eLpNorm (fderiv ℝ u) p μ) := by
  have hg : Continuous fun x ↦ ‖u x‖ ^ (γ - 1) :=
    hu.continuous.norm.rpow_const fun _ ↦ .inr (by linarith)
  have hum := hu.continuous.aestronglyMeasurable (μ := μ)
  have hDu := (hu.continuous_fderiv one_ne_zero).aestronglyMeasurable (μ := μ)
  rw [← eLpNorm_norm_rpow u hum (by linarith)]
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    ((hu.norm_rpow hγ).continuous_fderiv one_ne_zero).aestronglyMeasurable
    (g := (fun x ↦ ‖u x‖ ^ (γ - 1)) • fderiv ℝ u) (.of_forall fun x ↦ ?_) r).trans
    (mul_le_mul' le_rfl (eLpNorm_smul_le_mul_eLpNorm hg.aestronglyMeasurable hDu))
  rw [Pi.smul_apply', norm_smul, Real.norm_of_nonneg (by positivity), ← mul_assoc]
  exact norm_fderiv_norm_rpow_le (hu.differentiable one_ne_zero) hγ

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
  have hum := hu.continuous.aestronglyMeasurable (μ := μ)
  rcases eq_or_ne p' 0 with rfl | hp'0
  · simp [eLpNorm_exponent_zero hum]
  set n := finrank ℝ E
  have h1n : (1 : ℝ) < n := by exact_mod_cast hn.lt
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hpn : (p : ℝ) < n := by
    have h : (0 : ℝ) < (p' : ℝ)⁻¹ := by positivity
    rw [hp', NNReal.coe_inv, sub_pos] at h
    exact (inv_lt_inv₀ (by linarith) (by linarith)).1 h
  have hnp : (0 : ℝ) < n - p := by linarith
  have hp1' : (0 : ℝ) < p - 1 := by linarith
  set γ : ℝ := p * (n - 1) / (n - p) with hγdef
  have hγ : 1 < γ := by rw [hγdef, one_lt_div hnp]; nlinarith
  have hp'R : (p' : ℝ) = n * p / (n - p) := by
    rw [← inv_inj, hp', NNReal.coe_inv]
    field_simp
  -- the exponents: `n' γ = p'` and `q (γ - 1) = p'`, `q = p / (p - 1)`
  set q : ℝ≥0 := p / (p - 1)
  have hqR : (q : ℝ) = p / (p - 1) := by
    rw [NNReal.coe_div, NNReal.coe_sub hp.le, NNReal.coe_one]
  have h1 : (n' : ℝ≥0∞) * ENNReal.ofReal γ = p' := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal (p := p'), ← ENNReal.ofReal_mul
      n'.coe_nonneg, hp'R, hn.coe.conjugate_eq, NNReal.coe_natCast, hγdef]
    congr 1
    have : (n : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  have h2 : (q : ℝ≥0∞) * ENNReal.ofReal (γ - 1) = p' := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal (p := p'), ← ENNReal.ofReal_mul
      q.coe_nonneg, hp'R, hqR, hγdef]
    congr 1
    field_simp
    ring
  have hq0 : q ≠ 0 := by
    rw [← NNReal.coe_ne_zero, hqR]
    positivity
  have : ENNReal.HolderTriple q p 1 := ⟨by
    rw [inv_one, ← ENNReal.coe_inv hq0, ← ENNReal.coe_inv (by positivity),
      ← ENNReal.coe_add, ← ENNReal.coe_one, ENNReal.coe_inj, ← NNReal.coe_inj]
    push_cast
    rw [hqR]
    field_simp
    ring⟩
  -- the endpoint inequality for `‖u‖^γ`, and Hölder's inequality for its derivative
  have hv := hend (fun x ↦ ‖u x‖ ^ γ) (hu.norm_rpow hγ)
    (h2u.norm.rpow_const (by linarith : γ ≠ 0))
  rw [eLpNorm_norm_rpow u hum (by linarith), h1] at hv
  have hd := eLpNorm_fderiv_norm_rpow_le (μ := μ) hu hγ q p 1
  rw [h2] at hd
  -- divide by `‖u‖_{p'}^{γ - 1}`
  rcases eq_or_ne (eLpNorm u p' μ) 0 with h0 | h0
  · simp [h0]
  have ht : eLpNorm u p' μ ≠ ∞ :=
    (hu.continuous.memLp_of_hasCompactSupport h2u).eLpNorm_ne_top
  refine (ENNReal.mul_le_mul_iff_right (ENNReal.rpow_pos (pos_iff_ne_zero.2 h0) ht).ne'
    (ENNReal.rpow_ne_top_of_nonneg (by linarith : 0 ≤ γ - 1) ht)).1 ?_
  calc eLpNorm u p' μ ^ (γ - 1) * eLpNorm u p' μ
      = eLpNorm u p' μ ^ (γ - 1) * eLpNorm u p' μ ^ (1 : ℝ) := by rw [ENNReal.rpow_one]
    _ = eLpNorm u p' μ ^ γ := by rw [← ENNReal.rpow_add _ _ h0 ht, sub_add_cancel]
    _ ≤ _ := hv.trans (mul_le_mul' le_rfl hd)
    _ = _ := by rw [ENNReal.ofReal]; ring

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

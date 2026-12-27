import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Leibniz.Leibniz
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Space

/-!
# Multiplication by a smooth function on the bundled Sobolev spaces

Let `E` be a finite-dimensional real inner-product space with an additive Haar measure `μ`,
`Ω ⊆ E` open, `F` a real Banach space and `1 ≤ p ≤ ∞`. For `ψ ∈ C^k(Ω)` with
`‖D^i ψ x‖ ≤ M` on `Ω` for `i ≤ k`, multiplication by `ψ` is a bounded operator on the Sobolev
space `W^{k,p}(Ω; F)` (`Sobolev/Basic/Space.lean`), by the Leibniz rule
(`Sobolev/Calculus/Leibniz/Leibniz.lean`).

## Main definitions

* `PDEResLib.WkpSpace.smulCLM μ Ω p k F hψ hM`: `u ↦ ψ • u` as a continuous linear map
  `W^{k,p}(Ω; F) →L[ℝ] W^{k,p}(Ω; F)`.

## Main results

* `PDEResLib.WkpSpace.coeFn_smulCLM`: `smulCLM … u = ψ • u` a.e. on `Ω`.
* `PDEResLib.WkpSpace.norm_smulCLM_apply_le`, `PDEResLib.WkpSpace.norm_smulCLM_le`:
  `‖ψ • u‖_{W^{k,p}} ≤ C(k, n) max(M, 0) ‖u‖_{W^{k,p}}` with
  `C(k, n) = Σ_{j ≤ k} 2^j √(n^j)`, `n = dim E`. The factor `2^j` counts the terms of the
  Leibniz formula and `√(n^j)` compares the operator norm with the Frobenius norm used by the
  bundled spaces.
-/

open MeasureTheory TopologicalSpace Filter Set Module
open scoped ContDiff ENNReal NNReal Finset

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω : Opens E} {p : ℝ≥0∞} {k : ℕ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {ψ : E → ℝ} {M : ℝ}

namespace WkpSpace

variable (μ Ω p k F) in
/-- Multiplication by `ψ ∈ C^k(Ω)` with bounded derivatives on `W^{k,p}(Ω; F)`, as a linear map.
See `WkpSpace.smulCLM` for the continuous linear map. -/
def smulₗ (hψ : ContDiffOn ℝ k ψ Ω) (hM : ∀ i ≤ k, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ i ψ x‖ ≤ M) :
    WkpSpace μ Ω p k F →ₗ[ℝ] WkpSpace μ Ω p k F where
  toFun u := ofMemWkp (u.memWkp.contDiffOn_smul hψ hM)
  map_add' u v := by
    refine ext (Lp.ext ?_)
    filter_upwards [coeFn_ofMemWkp ((u + v).memWkp.contDiffOn_smul hψ hM),
      coeFn_ofMemWkp (u.memWkp.contDiffOn_smul hψ hM),
      coeFn_ofMemWkp (v.memWkp.contDiffOn_smul hψ hM),
      Lp.coeFn_add (ofMemWkp (u.memWkp.contDiffOn_smul hψ hM)).toLp
        (ofMemWkp (v.memWkp.contDiffOn_smul hψ hM)).toLp,
      Lp.coeFn_add u.toLp v.toLp] with x h1 h2 h3 h4 h5
    rw [h1]
    refine Eq.trans ?_ h4.symm
    rw [Pi.add_apply, h2, h3, ← smul_add]
    congr 1
  map_smul' c u := by
    refine ext (Lp.ext ?_)
    filter_upwards [coeFn_ofMemWkp ((c • u).memWkp.contDiffOn_smul hψ hM),
      coeFn_ofMemWkp (u.memWkp.contDiffOn_smul hψ hM),
      Lp.coeFn_smul c (ofMemWkp (u.memWkp.contDiffOn_smul hψ hM)).toLp,
      Lp.coeFn_smul c u.toLp] with x h1 h2 h3 h4
    rw [h1]
    refine Eq.trans ?_ h3.symm
    rw [Pi.smul_apply, h2, smul_comm]
    congr 1

/-- `smulₗ` is multiplication by `ψ`, a.e. on `Ω`. -/
theorem coeFn_smulₗ (hψ : ContDiffOn ℝ k ψ Ω)
    (hM : ∀ i ≤ k, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ i ψ x‖ ≤ M) (u : WkpSpace μ Ω p k F) :
    (smulₗ μ Ω p k F hψ hM u : E → F) =ᵐ[μ.restrict Ω] fun x => ψ x • u x :=
  coeFn_ofMemWkp (u.memWkp.contDiffOn_smul hψ hM)

variable [Fact (1 ≤ p)]

/-- The Leibniz estimate for one weak differential, in the norm of the bundled space:
`‖D^j (ψ • u)‖ ≤ 2^j √(n^j) max(M, 0) ‖u‖`. -/
private theorem norm_derivLp_smulₗ_le (hψ : ContDiffOn ℝ k ψ Ω)
    (hM : ∀ i ≤ k, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ i ψ x‖ ≤ M) (u : WkpSpace μ Ω p k F) {j : ℕ}
    (hj : j ≤ k) :
    ‖derivLp j hj (smulₗ μ Ω p k F hψ hM u)‖ ≤
      2 ^ j * √((finrank ℝ E : ℝ) ^ j) * max M 0 * ‖u‖ := by
  have hp : 1 ≤ p := Fact.out
  set w := smulₗ μ Ω p k F hψ hM u
  have hw : weakIteratedFDeriv μ Ω j w =ᵐ[μ.restrict Ω]
      weakIteratedFDeriv μ Ω j (fun x => ψ x • u x) :=
    weakIteratedFDeriv_congr_ae (coeFn_smulₗ hψ hM u)
  -- the operator norms of the weak differentials of `u` are bounded by `‖u‖`
  have hu : ∀ i ≤ k, eLpNorm (weakIteratedFDeriv μ Ω i u) p (μ.restrict Ω) ≤
      ENNReal.ofReal ‖u‖ := fun i hi => by
    refine (eLpNorm_mono (u.memWkp.memLp_weakIteratedFDeriv hi).aestronglyMeasurable
      (fun x => FrobeniusMultilinear.norm_le_norm_toFrobenius _)).trans ?_
    rw [← enorm_derivLp i hi, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (norm_derivLp_le i hi u)
  have h1 : ‖derivLp j hj w‖ₑ ≤ ENNReal.ofReal (√((finrank ℝ E : ℝ) ^ j)) *
      (ENNReal.ofReal M * ∑ _s : Finset (Fin j), ENNReal.ofReal ‖u‖) := by
    rw [enorm_derivLp]
    have hm := FrobeniusMultilinear.continuous_toFrobenius.comp_aestronglyMeasurable
      (w.memWkp.memLp_weakIteratedFDeriv hj).aestronglyMeasurable
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm (Eventually.of_forall fun x =>
      FrobeniusMultilinear.norm_toFrobenius_le _) p).trans ?_
    rw [eLpNorm_congr_ae hw]
    gcongr
    refine (u.memWkp.eLpNorm_weakIteratedFDeriv_contDiffOn_smul_le hp hψ hM hj).trans ?_
    gcongr with s
    exact hu _ (((Finset.card_le_univ sᶜ).trans_eq (Fintype.card_fin j)).trans hj)
  have h2 : ‖derivLp j hj w‖ = (‖derivLp j hj w‖ₑ).toReal := by
    rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)]
  rw [h2]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.sum_lt_top.2 fun _ _ => ENNReal.ofReal_lt_top).ne)) h1).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
    nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_ofReal', ENNReal.toReal_natCast]
  push_cast
  ring

/-- **The norm of a smooth multiplier**: `‖ψ • u‖_{W^{k,p}} ≤ C(k, n) max(M, 0) ‖u‖_{W^{k,p}}`,
`C(k, n) = Σ_{j ≤ k} 2^j √(n^j)`, `n = dim E`. -/
private theorem norm_smulₗ_le (hψ : ContDiffOn ℝ k ψ Ω)
    (hM : ∀ i ≤ k, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ i ψ x‖ ≤ M) (u : WkpSpace μ Ω p k F) :
    ‖smulₗ μ Ω p k F hψ hM u‖ ≤
      (∑ j ∈ Finset.range (k + 1), 2 ^ j * √((finrank ℝ E : ℝ) ^ j)) * max M 0 * ‖u‖ := by
  rw [norm_def]
  refine (PiLp.norm_le_sum_norm _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
  simp only [toPiLp_apply]
  exact Finset.sum_le_sum fun j _ => norm_derivLp_smulₗ_le hψ hM u (Nat.lt_succ_iff.1 j.2)

variable (μ Ω p k F) in
/-- **Multiplication by a smooth function** `ψ ∈ C^k(Ω)` with `‖D^i ψ‖ ≤ M` on `Ω` (`i ≤ k`), as a
continuous linear map `W^{k,p}(Ω; F) →L[ℝ] W^{k,p}(Ω; F)`. -/
def smulCLM (hψ : ContDiffOn ℝ k ψ Ω) (hM : ∀ i ≤ k, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ i ψ x‖ ≤ M) :
    WkpSpace μ Ω p k F →L[ℝ] WkpSpace μ Ω p k F :=
  (smulₗ μ Ω p k F hψ hM).mkContinuous _ (norm_smulₗ_le hψ hM)

/-- `smulCLM` is multiplication by `ψ`, a.e. on `Ω`. -/
theorem coeFn_smulCLM (hψ : ContDiffOn ℝ k ψ Ω)
    (hM : ∀ i ≤ k, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ i ψ x‖ ≤ M) (u : WkpSpace μ Ω p k F) :
    (smulCLM μ Ω p k F hψ hM u : E → F) =ᵐ[μ.restrict Ω] fun x => ψ x • u x :=
  coeFn_smulₗ hψ hM u

/-- **The Leibniz estimate in `W^{k,p}`**:
`‖ψ • u‖_{W^{k,p}} ≤ C(k, n) max(M, 0) ‖u‖_{W^{k,p}}`, `C(k, n) = Σ_{j ≤ k} 2^j √(n^j)`,
`n = dim E`. -/
theorem norm_smulCLM_apply_le (hψ : ContDiffOn ℝ k ψ Ω)
    (hM : ∀ i ≤ k, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ i ψ x‖ ≤ M) (u : WkpSpace μ Ω p k F) :
    ‖smulCLM μ Ω p k F hψ hM u‖ ≤
      (∑ j ∈ Finset.range (k + 1), 2 ^ j * √((finrank ℝ E : ℝ) ^ j)) * max M 0 * ‖u‖ :=
  norm_smulₗ_le hψ hM u

/-- The operator norm of `smulCLM`: `‖u ↦ ψ • u‖ ≤ C(k, n) max(M, 0)`. -/
theorem norm_smulCLM_le (hψ : ContDiffOn ℝ k ψ Ω)
    (hM : ∀ i ≤ k, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ i ψ x‖ ≤ M) :
    ‖smulCLM μ Ω p k F hψ hM‖ ≤
      (∑ j ∈ Finset.range (k + 1), 2 ^ j * √((finrank ℝ E : ℝ) ^ j)) * max M 0 :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) (norm_smulₗ_le hψ hM)

end WkpSpace

end PDEResLib

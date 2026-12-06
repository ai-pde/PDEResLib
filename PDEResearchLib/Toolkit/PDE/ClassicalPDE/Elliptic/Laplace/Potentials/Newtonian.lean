import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Green.Representation
import PDEResearchLib.Toolkit.FunctionalAnalysis.Distributions.TestFunctionPairing

/-!
# The Newtonian potential

Let `E` be a finite-dimensional real inner product space of dimension `n`, `Δ` Mathlib's
Laplacian and `Φ` the fundamental solution of `−Δ` (`Potentials/FundamentalSolution.lean`). The
**Newtonian potential** of `f : E → ℝ` is the convolution

  `(Φ ∗ f)(x) = ∫ Φ(x − y) f(y) dy`;

for `n = 2` it is the logarithmic potential `−(1/2π) ∫ log ‖x − y‖ f(y) dy`.

## Main results

* `PDEResLib.Laplace.newtonianPotential`, `newtonianPotential_eq_convolution` (Mathlib's
  convolution), `integrable_newtonianPotential_integrand`: the integral defining `Φ ∗ f` is a
  genuine Lebesgue integral for `f` continuous with compact support;
* `contDiff_newtonianPotential`: `Φ ∗ f ∈ C^k` for `f ∈ C^k_c` (`Φ` is locally integrable);
* `laplacian_newtonianPotential` (**Poisson's equation**, Evans Thm 2.2.1, `n ≥ 2`):
  `Δ(Φ ∗ f) = −f` for `f ∈ C²_c`;
* `integral_inner_gradient_newtonianPotential` (**weak form of Poisson's equation**): for every
  `ψ ∈ C²_c(Ω)`, `∫_Ω ⟪∇(Φ ∗ f), ∇ψ⟫ = ∫_Ω f ψ`.

## Implementation notes

Derivatives fall on `f`: `D(Φ ∗ g) v = Φ ∗ (Dg v)` for `g ∈ C¹_c`
(Mathlib's `HasCompactSupport.hasFDerivAt_convolution_right`), so `Δ(Φ ∗ f) = Φ ∗ Δf`, and
`(Φ ∗ Δf)(x) = ∫ Φ(y − x) Δf(y) dy = −f(x)` is the representation formula for `C²_c` functions
(`representation_of_hasCompactSupport`).
-/

open MeasureTheory Measure Set Filter Metric Module Topology InnerProductSpace
open scoped ContDiff RealInnerProductSpace Laplacian Convolution
open PDEResLib.TestFunctionPairing

noncomputable section

namespace PDEResLib.Laplace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The **Newtonian potential** `(Φ ∗ f)(x) = ∫ Φ(x − y) f(y) dy` (for `n = 2`, the logarithmic
potential). -/
def newtonianPotential (f : E → ℝ) (x : E) : ℝ := ∫ y, fundamentalSolution (x - y) * f y

/-- `Φ ∗ f` is Mathlib's convolution. -/
theorem newtonianPotential_eq_convolution (f : E → ℝ) :
    newtonianPotential f = fundamentalSolution ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f := by
  funext x
  rw [convolution_lsmul_swap]
  rfl

/-- **The Newtonian potential is a genuine integral**: for `f` continuous with compact support and
every `x`, the integrand `y ↦ Φ(x − y) f(y)` is Lebesgue integrable. -/
theorem integrable_newtonianPotential_integrand {f : E → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) (x : E) :
    Integrable (fun y => fundamentalSolution (x - y) * f y) := by
  have h := (hfc.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ)
    locallyIntegrable_fundamentalSolution hf x).comp_sub_left x
  simpa [ContinuousLinearMap.lsmul_apply, smul_eq_mul, sub_sub_cancel] using h

/-- **Regularity**: `Φ ∗ f ∈ C^k` for `f ∈ C^k_c`. -/
theorem contDiff_newtonianPotential {f : E → ℝ} {k : ℕ∞} (hf : ContDiff ℝ k f)
    (hfs : HasCompactSupport f) : ContDiff ℝ k (newtonianPotential f) := by
  rw [newtonianPotential_eq_convolution]
  exact hfs.contDiff_convolution_right (L := ContinuousLinearMap.lsmul ℝ ℝ)
    locallyIntegrable_fundamentalSolution hf

/-- Directional derivatives fall on `g`: `D(Φ ∗ g)(x) v = (Φ ∗ Dg(·) v)(x)` for `g ∈ C¹_c`. -/
private theorem fderiv_convolution_apply {g : E → ℝ} (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) (x v : E) :
    fderiv ℝ (fundamentalSolution ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x v =
      (fundamentalSolution ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun y => fderiv ℝ g y v)
        x := by
  rw [(hgc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
      locallyIntegrable_fundamentalSolution hg x).fderiv,
    convolution_precompR_apply _ locallyIntegrable_fundamentalSolution (hgc.fderiv ℝ)
      (hg.continuous_fderiv one_ne_zero)]

/-- **Poisson's equation for the Newtonian potential** (Evans, Thm 2.2.1, `n ≥ 2`): for
`f ∈ C²_c(E)`, `Δ(Φ ∗ f)(x) = −f(x)` for every `x`. -/
theorem laplacian_newtonianPotential (hn : 2 ≤ finrank ℝ E) {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hfs : HasCompactSupport f) (x : E) : Δ (newtonianPotential f) x = -f x := by
  set C : (E → ℝ) → E → ℝ := fun g => fundamentalSolution ⋆[ContinuousLinearMap.lsmul ℝ ℝ,
    volume] g with hC
  set b := stdOrthonormalBasis ℝ E
  -- first and second directional derivatives of `f`
  set d1 : E → E → ℝ := fun v y => fderiv ℝ f y v
  set d2 : E → E → ℝ := fun v y => fderiv ℝ (d1 v) y v
  have hd1 : ∀ v, ContDiff ℝ 1 (d1 v) := fun v => contDiff_dirDeriv hf v
  have hd1c : ∀ v, HasCompactSupport (d1 v) := fun v => hasCompactSupport_dirDeriv hfs v
  have hd2 : ∀ v, Continuous (d2 v) := fun v => (contDiff_dirDeriv (n := 0) (hd1 v) v).continuous
  have hd2c : ∀ v, HasCompactSupport (d2 v) := fun v => hasCompactSupport_dirDeriv (hd1c v) v
  -- `D(Φ ∗ f)(·) v = Φ ∗ ∂ᵥ f`
  have hD : ∀ v, (fun y => fderiv ℝ (C f) y v) = C (d1 v) := fun v =>
    funext fun y => fderiv_convolution_apply (hf.of_le (by norm_num)) hfs y v
  have hCf : ContDiff ℝ 2 (C f) := by
    simpa [hC, ← newtonianPotential_eq_convolution] using contDiff_newtonianPotential hf hfs
  have hDd : DifferentiableAt ℝ (fderiv ℝ (C f)) x :=
    ((hCf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) x
  -- `Δ(Φ ∗ f) = Φ ∗ Δf`
  have hΔ : Δ (C f) x = ∑ i, C (d2 (b i)) x := by
    rw [laplacian_eq_sum_fderiv2 b]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← fderiv_apply_const hDd, hD, fderiv_convolution_apply (hd1 _) (hd1c _)]
  have hint : ∀ i, Integrable (fun t => fundamentalSolution t * d2 (b i) (x - t)) := fun i =>
    (hd2c (b i)).convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ)
      locallyIntegrable_fundamentalSolution (hd2 (b i)) x
  have hlapf : ∀ y, Δ f y = ∑ i, d2 (b i) y := fun y => by
    rw [laplacian_eq_sum_fderiv2 b]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (fderiv_apply_const ((hf.fderiv_right (m := 1) (by norm_num)).differentiable
      one_ne_zero y) (b i) (b i)).symm
  have hsum : ∑ i, C (d2 (b i)) x = ∫ t, fundamentalSolution t * Δ f (x - t) := by
    simp only [hC, convolution_lsmul, smul_eq_mul, hlapf, Finset.mul_sum]
    exact (integral_finsetSum _ fun i _ => hint i).symm
  -- change of variables and the representation formula
  have hsym : ∫ t, fundamentalSolution t * Δ f (x - t) =
      ∫ y, fundamentalSolution (y - x) * Δ f y := by
    rw [← integral_sub_left_eq_self _ volume x]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [sub_sub_cancel, fundamentalSolution, norm_sub_rev]
  rw [newtonianPotential_eq_convolution, hΔ, hsum, hsym,
    representation_of_hasCompactSupport hn hf hfs x, neg_neg]

/-- **Weak form of Poisson's equation for the Newtonian potential** (`n ≥ 2`): for `f ∈ C²_c` and
every `ψ ∈ C²_c` with `tsupport ψ ⊆ Ω`, `∫_Ω ⟪∇(Φ ∗ f), ∇ψ⟫ = ∫_Ω f ψ`. -/
theorem integral_inner_gradient_newtonianPotential (hn : 2 ≤ finrank ℝ E) {Ω : Set E}
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (hfs : HasCompactSupport f) {ψ : E → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hψs : HasCompactSupport ψ) (hψΩ : tsupport ψ ⊆ Ω) :
    ∫ x in Ω, ⟪gradient (newtonianPotential f) x, gradient ψ x⟫ = ∫ x in Ω, f x * ψ x := by
  set u := newtonianPotential f with hu_def
  have hu : ContDiff ℝ 2 u := contDiff_newtonianPotential hf hfs
  -- a ball containing the support of `ψ`
  obtain ⟨R, hR0, hRsupp⟩ := hψs.isCompact.isBounded.subset_ball_lt 0 0
  have hψ_zero : ∀ x, x ∉ ball (0 : E) R → ψ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hRsupp h)
  have hgradψ_zero : ∀ x, x ∉ ball (0 : E) R → gradient ψ x = 0 := fun x hx =>
    gradient_eq_zero_of_notMem_tsupport fun h => hx (hRsupp h)
  -- Green's first identity on `B(0,R)` with `ψ` and `u`
  have hgreen := (hasCkBoundary_ball (0 : E) R 1).setIntegral_mul_laplacian_add_inner_gradient_eq
    isBounded_ball isOpen_univ (subset_univ _) (hψ.of_le (by norm_num)).contDiffOn hu.contDiffOn
  have hbdry : ∫ x, ψ x * ⟪gradient u x, outwardNormal (ball (0 : E) R) x⟫
      ∂boundaryMeasure (ball (0 : E) R) = 0 := by
    refine integral_eq_zero_of_ae (ae_mem_frontier_boundaryMeasure.mono fun x hx => ?_)
    rw [frontier_ball 0 hR0.ne', mem_sphere, dist_zero_right] at hx
    dsimp only
    rw [hψ_zero x (fun h => by
      rw [mem_ball, dist_zero_right] at h; linarith), zero_mul, Pi.zero_apply]
  rw [hbdry] at hgreen
  -- split the volume integral and use `Δu = −f`
  have hcG : Continuous (gradient u) :=
    (toDual ℝ E).symm.continuous.comp (hu.continuous_fderiv (by norm_num))
  have hcGψ : Continuous (gradient ψ) :=
    (toDual ℝ E).symm.continuous.comp (hψ.continuous_fderiv (by norm_num))
  have hint1 : IntegrableOn (fun x => ψ x * Δ u x) (ball (0 : E) R) :=
    integrableOn_ball_of_continuousOn (hψ.continuous.mul hu.continuous_laplacian).continuousOn
  have hint2 : IntegrableOn (fun x => ⟪gradient ψ x, gradient u x⟫) (ball (0 : E) R) :=
    integrableOn_ball_of_continuousOn (hcGψ.inner hcG).continuousOn
  rw [integral_add hint1 hint2] at hgreen
  have hΔ : ∫ x in ball (0 : E) R, ψ x * Δ u x = -∫ x in ball (0 : E) R, f x * ψ x := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_ball fun x _ => ?_
    rw [hu_def, laplacian_newtonianPotential hn hf hfs x]
    ring
  -- both integrals over `Ω` are integrals over `B(0,R)`
  have hΩ1 : ∫ x in Ω, ⟪gradient u x, gradient ψ x⟫ =
      ∫ x in ball (0 : E) R, ⟪gradient ψ x, gradient u x⟫ := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => ?_),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => ?_)]
    · exact integral_congr_ae (Eventually.of_forall fun x => real_inner_comm _ _)
    · rw [hgradψ_zero x hx, inner_zero_left]
    · rw [gradient_eq_zero_of_notMem_tsupport (fun h => hx (hψΩ h)), inner_zero_right]
  have hΩ2 : ∫ x in Ω, f x * ψ x = ∫ x in ball (0 : E) R, f x * ψ x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => ?_),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => ?_)]
    · rw [hψ_zero x hx, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hψΩ h)), mul_zero]
  rw [hΩ1, hΩ2]
  linarith [hgreen, hΔ]

end PDEResLib.Laplace

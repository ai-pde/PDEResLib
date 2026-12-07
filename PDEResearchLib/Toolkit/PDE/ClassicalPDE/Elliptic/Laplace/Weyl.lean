import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Harmonic.Estimates
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Operator.Invariance
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.MaximumPrinciple.Weak
import PDEResearchLib.Toolkit.Calculus.Differentiation.ConvolutionSmoothFactor
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Weyl's lemma

Let `E` be a finite-dimensional real inner product space, `Δ` Mathlib's Laplacian and `Ω ⊆ E`
open. A function `u` is *weakly harmonic* on `Ω` (`PDEResLib.Laplace.IsWeaklyHarmonicOn`) if it is
locally integrable on `Ω` and `∫_Ω u Δφ = 0` for every test function `φ ∈ 𝓓(Ω, ℝ)`. **Weyl's
lemma**: a weakly harmonic function agrees almost everywhere on `Ω` with a `C^∞` harmonic
function, namely its canonical representative `harmonicRep u x = lim_{r ↓ 0} ⨍_{B(x,r)} u`.

The proof is the classical one. On a closed ball `K = B̄(x₀, R) ⊆ Ω` we mollify `v = 1_K u` with
the radial kernels `η_ε` of `MeanValue/Smoothness`: `v ⋆ η_ε` is smooth and, by the weak
harmonicity, classically harmonic on `B(x₀, R − ε)` (the Laplacian falls on the kernel,
`ConvolutionSmoothFactor.laplacian_convolution_right`). The mean value property of a harmonic
function against the radial weight `η_δ` (`PDEResLib.Laplace.integral_radialKernel_mul_of_harmonic`)
reads `(v ⋆ η_ε) ⋆ η_δ = c_δ · (v ⋆ η_ε)` with `c_δ = ∫ η_δ`; associativity and commutativity of
convolution then give `(v ⋆ η_ε)/c_ε = (v ⋆ η_δ)/c_δ` on `B(x₀, R/2)` for all small `ε, δ`.
Finally the Lebesgue differentiation theorem shows `(v ⋆ η_ε)/c_ε → v` a.e. as `ε ↓ 0`. All
results hold in every dimension, `dim E = 1` included.

## Main definitions

* `PDEResLib.Laplace.IsWeaklyHarmonicOn u Ω`: `u ∈ L¹_loc(Ω)` and `∫_Ω u Δφ = 0` for all
  `φ ∈ 𝓓(Ω, ℝ)`.
* `PDEResLib.Laplace.harmonicRep u`: the limit of the ball averages of `u`; it is well defined
  without hypotheses and depends only on the a.e. class of `u` (`harmonicRep_congr_ae`).

## Main results

* `PDEResLib.Laplace.IsWeaklyHarmonicOn.smooth_harmonic_harmonicRep_and_ae_eq`: **Weyl's lemma**:
  `harmonicRep u` is `C^∞` and harmonic on `Ω` and equals `u` a.e. on `Ω`;
  `exists_smooth_harmonic_rep_ball` is the local statement on a ball.
* `PDEResLib.Laplace.harmonic_of_weakly_harmonic_continuousOn`: a continuous weakly harmonic
  function is itself `C^∞` and harmonic.
* `harmonicRep_eqOn_of_ae_eq` (uniqueness of the continuous representative), whence
  `harmonicRep_add`, `harmonicRep_const_mul`.
* Interior estimates: `harmonicRep_eq_setAverage_ball`, `abs_harmonicRep_mul_volume_le`,
  `norm_gradient_harmonicRep_le_integral`, and for `u ∈ L²(U)` the bounds
  `abs_harmonicRep_le_L2` and `norm_gradient_harmonicRep_le_L2`.
* Weak Dirichlet problem: `eq_zero_of_weaklyHarmonic_of_boundary_zero` and the uniqueness
  theorem `eqOn_closure_of_weakPoisson` for continuous weak solutions of `Δu = f`.
* `PDEResLib.Laplace.integral_laplacian_eq_zero`: `∫ Δφ = 0` for compactly supported `C²` `φ`.
-/

open MeasureTheory Measure Set Filter Metric Module Topology TopologicalSpace InnerProductSpace
  Distributions
open scoped ENNReal Convolution ContDiff Laplacian

noncomputable section

namespace PDEResLib.Laplace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Local notation for `(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)`. -/
local notation "𝓛" => (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)

/-- `u` is **weakly harmonic** on the open set `Ω`: `u` is locally integrable on `Ω` and
`∫_Ω u Δφ = 0` for every test function `φ ∈ 𝓓(Ω, ℝ)`. -/
def IsWeaklyHarmonicOn (u : E → ℝ) (Ω : Opens E) : Prop :=
  LocallyIntegrableOn u Ω ∧ ∀ φ : 𝓓(Ω, ℝ), ∫ x in Ω, u x * Δ (φ : E → ℝ) x = 0

/-! ### Preliminaries on the Laplacian -/

/-- Restricting the weak formulation to a set `K ⊆ Ω` containing the support of `φ`:
`∫_Ω u Δφ = ∫ (1_K u) Δφ`. -/
theorem setIntegral_mul_laplacian_eq_indicator {Ω K : Set E} (hΩ : MeasurableSet Ω)
    (hKΩ : K ⊆ Ω) (u φ : E → ℝ) (hφ : tsupport φ ⊆ K) :
    ∫ x in Ω, u x * Δ φ x = ∫ x, K.indicator u x * Δ φ x := by
  rw [← integral_indicator hΩ]
  congr 1
  funext x
  by_cases hx : x ∈ tsupport φ
  · have hxK := hφ hx
    simp only [indicator_of_mem (hKΩ hxK), indicator_of_mem hxK]
  · have h0 : Δ φ x = 0 := laplacian_eq_zero_of_notMem_tsupport hx
    by_cases hxΩ : x ∈ Ω
    · simp only [indicator_of_mem hxΩ, h0, mul_zero]
    · simp only [indicator_of_notMem hxΩ, h0, mul_zero]

/-- **`∫ Δφ = 0` for a compactly supported `C²` function** (each `∂ᵢ(∂ᵢφ)` integrates to zero). -/
theorem integral_laplacian_eq_zero {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) : ∫ x, Δ φ x = 0 := by
  set b := stdOrthonormalBasis ℝ E
  have hφ1 : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  have hg : ∀ i, ContDiff ℝ 1 (fun y => fderiv ℝ φ y (b i)) := fun i =>
    hφ1.clm_apply contDiff_const
  have hgc : ∀ i, HasCompactSupport (fun y => fderiv ℝ φ y (b i)) := fun i =>
    (hφc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : E →L[ℝ] ℝ => L (b i)) rfl
  have heq : ∀ i x, fderiv ℝ (fderiv ℝ φ) x (b i) (b i) =
      fderiv ℝ (fun y => fderiv ℝ φ y (b i)) x (b i) := fun i x => by
    rw [fderiv_clm_apply (hφ1.differentiable one_ne_zero x) (differentiableAt_const _)]
    simp
  have hterm : ∀ i, Integrable (fun x => fderiv ℝ (fderiv ℝ φ) x (b i) (b i)) := fun i => by
    simp_rw [heq i]
    exact ((hg i).continuous_fderiv one_ne_zero).clm_apply continuous_const
      |>.integrable_of_hasCompactSupport (((hgc i).fderiv (𝕜 := ℝ)).comp_left
        (g := fun L : E →L[ℝ] ℝ => L (b i)) rfl)
  simp_rw [laplacian_eq_sum_fderiv2 b φ]
  rw [integral_finsetSum _ fun i _ => hterm i]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp_rw [heq i]
  have hint : Integrable (fun x => fderiv ℝ (fun y => fderiv ℝ φ y (b i)) x (b i)) := by
    simpa only [heq i] using hterm i
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : E => (1 : ℝ)) (g := fun y => fderiv ℝ φ y (b i)) (v := b i)
    (by simp) (by simpa only [one_mul] using hint)
    (by simpa only [one_mul] using (hg i).continuous.integrable_of_hasCompactSupport (hgc i))
    (fun _ _ => differentiableAt_const _) (fun x _ => (hg i).differentiable one_ne_zero x)
  simpa using h

/-! ### The radial kernels -/

section Kernel

variable {ε : ℝ} (hε : 0 < ε)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `radialKernel ε hε y` is bounded above by `1`. -/
theorem radialKernel_le_one (y : E) : radialKernel ε hε y ≤ 1 :=
  (radialBump ε hε).le_one

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- If `t` lies outside `ball x ε`, then `radialKernel ε hε (x - t)` vanishes. -/
theorem radialKernel_sub_eq_zero {x t : E} (h : t ∉ ball x ε) : radialKernel ε hε (x - t) = 0 := by
  apply radialKernel_eq_zero
  rw [← dist_eq_norm, dist_comm]
  exact not_lt.mp fun h' => h (mem_ball.mpr h')

/-- `∫ t in ball x ε, radialKernel ε hε (x - t)` is the integral `∫ t, radialKernel (E := E) ε hε
t`. -/
theorem setIntegral_radialKernel_sub (x : E) :
    ∫ t in ball x ε, radialKernel ε hε (x - t) = ∫ t, radialKernel (E := E) ε hε t := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => radialKernel_sub_eq_zero hε ht,
    integral_sub_left_eq_self _ volume x]

/-- The mass `c_ε = ∫ η_ε` is positive. -/
theorem integral_radialKernel_pos' : 0 < ∫ t, radialKernel (E := E) ε hε t := by
  have h := integral_radialKernel_pos hε (0 : E)
  rwa [setIntegral_radialKernel_sub hε] at h

/-- `|B(x, ε/2)| ≤ ∫ η_ε` (the kernel equals `1` on `B(x, ε/2)`). -/
theorem volume_ball_half_le_integral_radialKernel (x : E) :
    volume.real (ball x (ε / 2)) ≤ ∫ t, radialKernel (E := E) ε hε t := by
  have hηc : Continuous (fun t : E => radialKernel ε hε (x - t)) :=
    (contDiff_radialKernel ε hε).continuous.comp (continuous_const.sub continuous_id)
  have h1 : ∫ t in ball x (ε / 2), radialKernel ε hε (x - t) = volume.real (ball x (ε / 2)) := by
    have heq : EqOn (fun t : E => radialKernel ε hε (x - t)) (fun _ => (1 : ℝ))
        (ball x (ε / 2)) := by
      intro t ht
      refine radialKernel_eq_one ε hε ?_
      rw [← dist_eq_norm, dist_comm]
      exact (mem_ball.mp ht).le
    rw [setIntegral_congr_fun isOpen_ball.measurableSet heq, setIntegral_const, smul_eq_mul,
      mul_one]
  have h2 : ∫ t in ball x (ε / 2), radialKernel ε hε (x - t)
      ≤ ∫ t in ball x ε, radialKernel ε hε (x - t) :=
    setIntegral_mono_set (integrableOn_ball_of_continuousOn hηc.continuousOn)
      (ae_of_all _ fun t => radialKernel_nonneg ε hε _)
      (ball_subset_ball (by linarith)).eventuallyLE
  rwa [h1, setIntegral_radialKernel_sub hε] at h2

include hε in
/-- `|B̄(x, ε)| = 2ⁿ |B(x, ε/2)|`, `n = dim E`. -/
theorem volume_closedBall_eq_two_pow_mul (x : E) :
    volume.real (closedBall x ε) = 2 ^ finrank ℝ E * volume.real (ball x (ε / 2)) := by
  rw [measureReal_def, measureReal_def, Measure.addHaar_closedBall volume x hε.le,
    Measure.addHaar_ball_of_pos volume x (by positivity : (0 : ℝ) < ε / 2),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity), div_pow]
  field_simp

end Kernel

/-! ### Mollifications of a weakly harmonic function -/

/-- **Mollifications are harmonic in the interior**: for `K ⊆ Ω` compact and `B̄(x, ε) ⊆ K`,
`Δ((1_K u) ⋆ η_ε)(x) = 0`. -/
theorem laplacian_indicator_convolution_eq_zero {Ω : Opens E} {u : E → ℝ}
    (hweak : IsWeaklyHarmonicOn u Ω) {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) {ε : ℝ}
    (hε : 0 < ε) {x : E} (hx : closedBall x ε ⊆ K) :
    Δ (K.indicator u ⋆[𝓛, volume] radialKernel ε hε) x = 0 := by
  set η : E → ℝ := radialKernel ε hε with hη_def
  have hηs : ContDiff ℝ ∞ η := contDiff_radialKernel ε hε
  have hηc : HasCompactSupport η := hasCompactSupport_radialKernel ε hε
  have hv : Integrable (K.indicator u) :=
    (hweak.1.integrableOn_compact_subset hKΩ hK).integrable_indicator hK.measurableSet
  rw [ConvolutionSmoothFactor.laplacian_convolution_right hv.locallyIntegrable hηs hηc x,
    convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have hφs : ContDiff ℝ ∞ (fun s => η (x - s)) := hηs.comp (contDiff_const.sub contDiff_id)
  have hφc : HasCompactSupport (fun s => η (x - s)) :=
    hηc.comp_homeomorph (Homeomorph.subLeft x)
  have hφsupp : tsupport (fun s => η (x - s)) ⊆ closedBall x ε := by
    refine closure_minimal ?_ isClosed_closedBall
    intro s hs
    rw [Function.mem_support] at hs
    rw [mem_closedBall, dist_comm, dist_eq_norm]
    by_contra h
    exact hs (radialKernel_eq_zero ε hε (not_le.mp h).le)
  have h := hweak.2 ⟨fun s => η (x - s), hφs, hφc, hφsupp.trans (hx.trans hKΩ)⟩
  change ∫ t in Ω, u t * Δ (fun s => η (x - s)) t = 0 at h
  have hK' := setIntegral_mul_laplacian_eq_indicator Ω.isOpen.measurableSet hKΩ u _
    (hφsupp.trans hx)
  rw [hK'] at h
  simpa only [laplacian_comp_sub_left] using h

/-- `∫ η_δ(x − t) (v ⋆ η_ε)(t) dt = (v ⋆ (η_ε ⋆ η_δ))(x)` (associativity of convolution). -/
theorem integral_radialKernel_mul_convolution {v : E → ℝ} (hv : Integrable v) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (x : E) :
    ∫ t, radialKernel (E := E) δ hδ (x - t) * (v ⋆[𝓛, volume] radialKernel ε hε) t
      = (v ⋆[𝓛, volume] (radialKernel ε hε ⋆[𝓛, volume] radialKernel δ hδ)) x := by
  set ηε : E → ℝ := radialKernel ε hε with hηε_def
  set ηδ : E → ℝ := radialKernel δ hδ with hηδ_def
  have hεs : Continuous ηε := (contDiff_radialKernel ε hε).continuous
  have hδs : Continuous ηδ := (contDiff_radialKernel δ hδ).continuous
  have hεc : HasCompactSupport ηε := hasCompactSupport_radialKernel ε hε
  have hδc : HasCompactSupport ηδ := hasCompactSupport_radialKernel δ hδ
  have h1 : ∫ t, ηδ (x - t) * (v ⋆[𝓛, volume] ηε) t
      = ((v ⋆[𝓛, volume] ηε) ⋆[𝓛, volume] ηδ) x := by
    rw [convolution_def]
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    congr 1
    funext t
    ring
  rw [h1]
  refine convolution_assoc 𝓛 𝓛 𝓛 𝓛 (fun a b c => ?_) hv.aestronglyMeasurable
    hεs.aestronglyMeasurable hδs.aestronglyMeasurable ?_ ?_ ?_
  · simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, mul_assoc]
  · exact Eventually.of_forall fun y => hεc.convolutionExists_right 𝓛 hv.locallyIntegrable hεs y
  · exact Eventually.of_forall fun y => hδc.norm.convolutionExists_right
      (ContinuousLinearMap.mul ℝ ℝ) hεs.norm.locallyIntegrable hδs.norm y
  · have hcs : HasCompactSupport
        ((fun t => ‖ηε t‖) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] fun t => ‖ηδ t‖) :=
      hεc.norm.convolution _ hδc.norm
    have hcont : Continuous
        ((fun t => ‖ηε t‖) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] fun t => ‖ηδ t‖) :=
      hδc.norm.continuous_convolution_right _ hεs.norm.locallyIntegrable hδs.norm
    exact hcs.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ) hv.norm.locallyIntegrable
      hcont x

/-- `|(v ⋆ η_ε)(x) − v(x) c_ε| ≤ ∫_{B̄(x,ε)} |v(t) − v(x)| dt` (the kernel is `0 ≤ η_ε ≤ 1` and
supported in `B̄(0, ε)`). -/
theorem abs_convolution_radialKernel_sub_le {v : E → ℝ} (hv : Integrable v) {ε : ℝ}
    (hε : 0 < ε) (x : E) :
    |(v ⋆[𝓛, volume] radialKernel ε hε) x - v x * ∫ t, radialKernel (E := E) ε hε t|
      ≤ ∫ t in closedBall x ε, |v t - v x| := by
  set η : E → ℝ := radialKernel ε hε with hη_def
  have hηs : Continuous η := (contDiff_radialKernel ε hε).continuous
  have hηc : HasCompactSupport η := hasCompactSupport_radialKernel ε hε
  have hηint : Integrable η := hηs.integrable_of_hasCompactSupport hηc
  have hint1 : Integrable (fun t => v t * η (x - t)) := by
    have h := hηc.convolutionExists_right 𝓛 hv.locallyIntegrable hηs x
    simpa only [ConvolutionExistsAt, ContinuousLinearMap.lsmul_apply, smul_eq_mul] using h
  have hint2 : Integrable (fun t => v x * η (x - t)) := (hηint.comp_sub_left x).const_mul (v x)
  have hdiff : (v ⋆[𝓛, volume] η) x - v x * ∫ t, η t = ∫ t, (v t - v x) * η (x - t) := by
    rw [convolution_def]
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [← integral_sub_left_eq_self η volume x, ← integral_const_mul,
      ← integral_sub hint1 hint2]
    congr 1
    funext t
    ring
  rw [hdiff]
  have hg : Integrable ((closedBall x ε).indicator fun t => |v t - v x|) := by
    refine IntegrableOn.integrable_indicator ?_ isClosed_closedBall.measurableSet
    have hc : IntegrableOn (fun _ : E => v x) (closedBall x ε) volume :=
      integrableOn_const measure_closedBall_lt_top.ne
    exact (Integrable.sub hv.integrableOn hc).abs
  have h := norm_integral_le_of_norm_le (f := fun t => (v t - v x) * η (x - t)) hg
    (Eventually.of_forall fun t => ?_)
  · rwa [integral_indicator isClosed_closedBall.measurableSet, Real.norm_eq_abs] at h
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (radialKernel_nonneg ε hε _)]
    by_cases ht : t ∈ closedBall x ε
    · rw [indicator_of_mem ht]
      exact mul_le_of_le_one_right (abs_nonneg _) (radialKernel_le_one hε _)
    · rw [indicator_of_notMem ht, radialKernel_sub_eq_zero hε
        (fun h' => ht (ball_subset_closedBall h')), mul_zero]

/-- The normalised mollification is controlled by the local average of `|v − v(x)|`:
`|(v ⋆ η_ε)(x)/c_ε − v(x)| ≤ 2ⁿ ⨍_{B̄(x,ε)} |v − v(x)|`, `n = dim E`. -/
theorem abs_convolution_radialKernel_div_sub_le {v : E → ℝ} (hv : Integrable v) {ε : ℝ}
    (hε : 0 < ε) (x : E) :
    |(v ⋆[𝓛, volume] radialKernel ε hε) x / (∫ t, radialKernel (E := E) ε hε t) - v x|
      ≤ 2 ^ finrank ℝ E * ⨍ t in closedBall x ε, ‖v t - v x‖ := by
  set c : ℝ := ∫ t, radialKernel (E := E) ε hε t with hc_def
  set A : ℝ := (v ⋆[𝓛, volume] radialKernel ε hε) x with hA_def
  set V : ℝ := volume.real (closedBall x ε) with hV_def
  set I : ℝ := ∫ t in closedBall x ε, |v t - v x| with hI_def
  have hc : 0 < c := integral_radialKernel_pos' hε
  have hV : 0 < V := by
    rw [hV_def, volume_closedBall_eq_two_pow_mul hε]
    exact mul_pos (by positivity) (measureReal_ball_pos x (by positivity))
  have hratio : V ≤ 2 ^ finrank ℝ E * c := by
    rw [hV_def, volume_closedBall_eq_two_pow_mul hε]
    exact mul_le_mul_of_nonneg_left (volume_ball_half_le_integral_radialKernel hε x)
      (by positivity)
  have hI : 0 ≤ I := integral_nonneg fun t => abs_nonneg _
  have h1 : |A - v x * c| ≤ I := abs_convolution_radialKernel_sub_le hv hε x
  have h2 : |A / c - v x| = |A - v x * c| / c := by
    rw [← abs_of_pos hc, ← abs_div, abs_of_pos hc]
    congr 1
    field_simp
  have h3 : ⨍ t in closedBall x ε, ‖v t - v x‖ = V⁻¹ * I := by
    rw [setAverage_eq, smul_eq_mul]
    simp only [Real.norm_eq_abs, hV_def, hI_def]
  rw [h2, h3, div_le_iff₀ hc]
  calc |A - v x * c| ≤ I := h1
    _ = V⁻¹ * I * V := by field_simp
    _ ≤ V⁻¹ * I * (2 ^ finrank ℝ E * c) :=
        mul_le_mul_of_nonneg_left hratio (mul_nonneg (inv_nonneg.mpr hV.le) hI)
    _ = 2 ^ finrank ℝ E * (V⁻¹ * I) * c := by ring

/-! ### The local statement -/

/-- **Weyl's lemma on a ball**: if `u` is weakly harmonic on `Ω` and `B̄(x₀, R) ⊆ Ω`, there is a
`C^∞` function `h`, harmonic on `B(x₀, R/2)`, with `u = h` a.e. on `B(x₀, R/2)`. -/
theorem exists_smooth_harmonic_rep_ball {Ω : Opens E} {u : E → ℝ}
    (hweak : IsWeaklyHarmonicOn u Ω) {x₀ : E} {R : ℝ} (hR : 0 < R) (hB : closedBall x₀ R ⊆ Ω) :
    ∃ h : E → ℝ, ContDiff ℝ ∞ h ∧ (∀ x ∈ ball x₀ (R / 2), Δ h x = 0) ∧
      ∀ᵐ x, x ∈ ball x₀ (R / 2) → u x = h x := by
  set K : Set E := closedBall x₀ R with hK_def
  have hKc : IsCompact K := isCompact_closedBall x₀ R
  set v : E → ℝ := K.indicator u with hv_def
  have hv : Integrable v :=
    (hweak.1.integrableOn_compact_subset hB hKc).integrable_indicator hKc.measurableSet
  -- the mollifications `v ⋆ η_ε`
  have hsmooth : ∀ {ε : ℝ} (hε : 0 < ε), ContDiff ℝ ∞ (v ⋆[𝓛, volume] radialKernel ε hε) :=
    fun hε => (hasCompactSupport_radialKernel _ hε).contDiff_convolution_right 𝓛
      hv.locallyIntegrable (contDiff_radialKernel _ hε)
  have hharm : ∀ {ε : ℝ} (hε : 0 < ε), ∀ y ∈ ball x₀ (R - ε),
      Δ (v ⋆[𝓛, volume] radialKernel ε hε) y = 0 := by
    intro ε hε y hy
    apply laplacian_indicator_convolution_eq_zero hweak hKc hB hε
    exact closedBall_subset_closedBall' (by linarith [mem_ball.mp hy])
  -- independence of `ε` on `B(x₀, R/2)`
  have hindep : ∀ {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ), ε ≤ R / 4 → δ ≤ R / 4 →
      ∀ x ∈ ball x₀ (R / 2),
      (v ⋆[𝓛, volume] radialKernel ε hε) x * ∫ t, radialKernel (E := E) δ hδ t
        = (v ⋆[𝓛, volume] radialKernel δ hδ) x * ∫ t, radialKernel (E := E) ε hε t := by
    intro ε δ hε hδ hεR hδR x hx
    have hx' := mem_ball.mp hx
    have h1 := integral_radialKernel_mul_of_harmonic isOpen_ball
      ((hsmooth hε).contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top)) (hharm hε) hδ
      (closedBall_subset_ball' (by linarith))
    have h2 := integral_radialKernel_mul_of_harmonic isOpen_ball
      ((hsmooth hδ).contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top)) (hharm hδ) hε
      (closedBall_subset_ball' (by linarith))
    rw [← h1, ← h2, integral_radialKernel_mul_convolution hv hε hδ x,
      integral_radialKernel_mul_convolution hv hδ hε x,
      ConvolutionSmoothFactor.convolution_comm (radialKernel ε hε) (radialKernel δ hδ)]
  -- the representative
  have hε₀ : (0 : ℝ) < R / 4 := by positivity
  set c₀ : ℝ := ∫ t, radialKernel (E := E) (R / 4) hε₀ t with hc₀_def
  have hc₀ : 0 < c₀ := integral_radialKernel_pos' hε₀
  set w₀ : E → ℝ := v ⋆[𝓛, volume] radialKernel (R / 4) hε₀ with hw₀_def
  refine ⟨c₀⁻¹ • w₀, (hsmooth hε₀).const_smul c₀⁻¹, fun x hx => ?_, ?_⟩
  · rw [laplacian_smul _ ((hsmooth hε₀).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)),
      hharm hε₀ x (ball_subset_ball (by linarith) hx), smul_zero]
  · -- Lebesgue differentiation
    have hLeb := IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub (volume : Measure E)
      hv.locallyIntegrable 1
    filter_upwards [hLeb] with x hx hxB
    set ε : ℕ → ℝ := fun k => R / (4 * ((k : ℝ) + 1)) with hε_def
    have hεpos : ∀ k, 0 < ε k := fun k => by positivity
    have hεle : ∀ k, ε k ≤ R / 4 := by
      intro k
      show R / (4 * ((k : ℝ) + 1)) ≤ R / 4
      apply div_le_div_of_nonneg_left hR.le (by norm_num)
      linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have hεlim : Tendsto ε atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall fun k => hεpos k)
      have h1 : Tendsto (fun k : ℕ => (R / 4) * (1 / ((k : ℝ) + 1))) atTop (𝓝 ((R / 4) * 0)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.const_mul _
      rw [mul_zero] at h1
      refine h1.congr fun k => ?_
      show (R / 4) * (1 / ((k : ℝ) + 1)) = R / (4 * ((k : ℝ) + 1))
      field_simp
    have hA := hx (fun _ => x) ε hεlim (Eventually.of_forall fun k => by
      rw [mem_closedBall, dist_self, one_mul]
      exact (hεpos k).le)
    have hxK : x ∈ K := ball_subset_closedBall (ball_subset_ball (by linarith) hxB)
    have hvx : v x = u x := indicator_of_mem hxK u
    have hbound : ∀ k, |(c₀⁻¹ • w₀) x - v x|
        ≤ 2 ^ finrank ℝ E * ⨍ t in closedBall x (ε k), ‖v t - v x‖ := by
      intro k
      have hk := hindep hε₀ (hεpos k) le_rfl (hεle k) x hxB
      have hck : 0 < ∫ t, radialKernel (E := E) (ε k) (hεpos k) t :=
        integral_radialKernel_pos' (hεpos k)
      have hhx : (c₀⁻¹ • w₀) x = (v ⋆[𝓛, volume] radialKernel (ε k) (hεpos k)) x
          / ∫ t, radialKernel (E := E) (ε k) (hεpos k) t := by
        rw [Pi.smul_apply, smul_eq_mul, eq_div_iff hck.ne', inv_mul_eq_div, div_mul_eq_mul_div,
          div_eq_iff hc₀.ne']
        exact hk
      rw [hhx]
      exact abs_convolution_radialKernel_div_sub_le hv (hεpos k) x
    have hlim : Tendsto (fun k => 2 ^ finrank ℝ E * ⨍ t in closedBall x (ε k), ‖v t - v x‖)
        atTop (𝓝 0) := by
      have := hA.const_mul (2 ^ finrank ℝ E : ℝ)
      rwa [mul_zero] at this
    have hle : |(c₀⁻¹ • w₀) x - v x| ≤ 0 := ge_of_tendsto' hlim hbound
    rw [← hvx]
    exact (sub_eq_zero.mp (abs_nonpos_iff.mp hle)).symm

/-! ### The canonical representative -/

/-- The **canonical representative** `ũ(x) = lim_{r ↓ 0} ⨍_{B(x,r)} u` (limit of ball averages). -/
def harmonicRep (u : E → ℝ) (x : E) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) fun r => ⨍ y in ball x r, u y

/-- If `h ∈ C²(O)` is harmonic on the open set `O` and `u = h` a.e. on `O`, the ball averages of
`u` at `x ∈ O` are eventually equal to `h(x)` (mean value property). -/
theorem setAverage_ball_eventually_eq {O : Set E} (hO : IsOpen O) {h : E → ℝ}
    (hh : ContDiffOn ℝ 2 h O) (hharm : ∀ y ∈ O, Δ h y = 0) {u : E → ℝ}
    (hae : ∀ᵐ y, y ∈ O → u y = h y) {x : E} (hx : x ∈ O) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ⨍ y in ball x r, u y = h x := by
  obtain ⟨ρ, hρ, hρO⟩ := Metric.isOpen_iff.mp hO x hx
  filter_upwards [Ioo_mem_nhdsGT (half_pos hρ)] with r hr
  have hB : closedBall x r ⊆ O := (closedBall_subset_ball (by linarith [hr.2])).trans hρO
  rw [mean_value_ball hO (ball_subset_closedBall.trans hB) hh hharm (hh.continuousOn.mono hB) hr.1]
  exact average_congr ((ae_restrict_iff' isOpen_ball.measurableSet).mpr
    (hae.mono fun y hy hyB => hy (hB (ball_subset_closedBall hyB))))

/-- **Uniqueness of the continuous representative**: if `h ∈ C²(O)` is harmonic on the open set
`O` and `u = h` a.e. on `O`, then `harmonicRep u = h` on `O`. -/
theorem harmonicRep_eqOn_of_ae_eq {O : Set E} (hO : IsOpen O) {h : E → ℝ}
    (hh : ContDiffOn ℝ 2 h O) (hharm : ∀ y ∈ O, Δ h y = 0) {u : E → ℝ}
    (hae : ∀ᵐ y, y ∈ O → u y = h y) : EqOn (harmonicRep u) h O := fun _ hx =>
  Tendsto.limUnder_eq (tendsto_const_nhds.congr'
    ((setAverage_ball_eventually_eq hO hh hharm hae hx).mono fun _ hr => hr.symm))

/-- Under the same hypotheses, the ball averages converge to `harmonicRep u x`. -/
theorem tendsto_setAverage_ball_of_ae_eq {O : Set E} (hO : IsOpen O) {h : E → ℝ}
    (hh : ContDiffOn ℝ 2 h O) (hharm : ∀ y ∈ O, Δ h y = 0) {u : E → ℝ}
    (hae : ∀ᵐ y, y ∈ O → u y = h y) {x : E} (hx : x ∈ O) :
    Tendsto (fun r => ⨍ y in ball x r, u y) (𝓝[>] (0 : ℝ)) (𝓝 (harmonicRep u x)) := by
  rw [harmonicRep_eqOn_of_ae_eq hO hh hharm hae hx]
  exact tendsto_const_nhds.congr'
    ((setAverage_ball_eventually_eq hO hh hharm hae hx).mono fun _ hr => hr.symm)

/-- The canonical representative only depends on the a.e. class of `u` on `Ω`. -/
theorem harmonicRep_congr_ae {Ω : Set E} (hΩ : IsOpen Ω) {u v : E → ℝ}
    (huv : ∀ᵐ x, x ∈ Ω → u x = v x) : EqOn (harmonicRep u) (harmonicRep v) Ω := by
  intro x hx
  obtain ⟨ρ, hρ, hρO⟩ := Metric.isOpen_iff.mp hΩ x hx
  have hev : (fun r => ⨍ y in ball x r, u y) =ᶠ[𝓝[>] (0 : ℝ)] fun r => ⨍ y in ball x r, v y := by
    filter_upwards [Ioo_mem_nhdsGT hρ] with r hr
    exact average_congr ((ae_restrict_iff' isOpen_ball.measurableSet).mpr
      (huv.mono fun y hy hyB => hy (hρO (ball_subset_ball hr.2.le hyB))))
  unfold harmonicRep limUnder
  rw [map_congr hev]

/-! ### Weyl's lemma -/

/-- **Weyl's lemma**: if `u` is weakly harmonic on the open set `Ω`, its canonical representative
`harmonicRep u` is `C^∞` and harmonic on `Ω`, and `u = harmonicRep u` a.e. on `Ω`. -/
theorem IsWeaklyHarmonicOn.smooth_harmonic_harmonicRep_and_ae_eq {Ω : Opens E} {u : E → ℝ}
    (hweak : IsWeaklyHarmonicOn u Ω) :
    ContDiffOn ℝ ∞ (harmonicRep u) Ω ∧ (∀ x ∈ Ω, Δ (harmonicRep u) x = 0) ∧
      ∀ᵐ x, x ∈ Ω → u x = harmonicRep u x := by
  have hloc : ∀ x₀ : E, ∃ r : ℝ, x₀ ∈ Ω → 0 < r ∧ ball x₀ r ⊆ Ω ∧
      ∃ h : E → ℝ, ContDiff ℝ ∞ h ∧ (∀ x ∈ ball x₀ r, Δ h x = 0) ∧
        (∀ᵐ x, x ∈ ball x₀ r → u x = h x) ∧ EqOn (harmonicRep u) h (ball x₀ r) := by
    intro x₀
    by_cases hx₀ : x₀ ∈ Ω
    · obtain ⟨R, hR, hRΩ⟩ := Metric.isOpen_iff.mp Ω.isOpen x₀ hx₀
      have hB : closedBall x₀ (R / 2) ⊆ Ω := (closedBall_subset_ball (by linarith)).trans hRΩ
      obtain ⟨h, hhs, hharm, hae⟩ :=
        exists_smooth_harmonic_rep_ball hweak (by positivity : (0 : ℝ) < R / 2) hB
      refine ⟨R / 2 / 2, fun _ => ⟨by positivity,
        (ball_subset_ball (by linarith)).trans hRΩ, h, hhs, hharm, hae, ?_⟩⟩
      exact harmonicRep_eqOn_of_ae_eq isOpen_ball
        (hhs.contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top)) hharm hae
    · exact ⟨0, fun h => absurd h hx₀⟩
  choose r hr using hloc
  refine ⟨?_, ?_, ?_⟩
  · refine contDiffOn_of_locally_contDiffOn fun x₀ hx₀ => ?_
    obtain ⟨hr0, -, h, hhs, -, -, heq⟩ := hr x₀ hx₀
    refine ⟨ball x₀ (r x₀), isOpen_ball, mem_ball_self hr0, ?_⟩
    exact (hhs.contDiffOn.mono inter_subset_right).congr fun x hx => heq hx.2
  · intro x hx
    obtain ⟨hr0, -, h, -, hharm, -, heq⟩ := hr x hx
    rw [(laplacian_congr_nhds (eventuallyEq_of_mem (ball_mem_nhds x hr0) heq)).self_of_nhds]
    exact hharm x (mem_ball_self hr0)
  · obtain ⟨t, htΩ, htc, hcover⟩ := TopologicalSpace.countable_cover_nhdsWithin
      (f := fun x => ball x (r x)) (s := (Ω : Set E))
      fun x hx => mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (hr x hx).1)
    have hall : ∀ᵐ x, ∀ i ∈ t, x ∈ ball i (r i) → u x = harmonicRep u x := by
      rw [ae_ball_iff htc]
      intro i hi
      obtain ⟨-, -, h, -, -, hae, heq⟩ := hr i (htΩ hi)
      filter_upwards [hae] with x hx hxB
      rw [hx hxB, heq hxB]
    filter_upwards [hall] with x hx hxΩ
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hcover hxΩ)
    exact hx i hi hxi

/-- **Weyl's lemma for continuous functions**: a continuous weakly harmonic function on the open
set `Ω` is itself `C^∞` and harmonic on `Ω`. -/
theorem harmonic_of_weakly_harmonic_continuousOn {Ω : Opens E} {u : E → ℝ}
    (hu : ContinuousOn u Ω) (hweak : IsWeaklyHarmonicOn u Ω) :
    ContDiffOn ℝ ∞ u Ω ∧ ∀ x ∈ Ω, Δ u x = 0 := by
  obtain ⟨hs, hh, hae⟩ := hweak.smooth_harmonic_harmonicRep_and_ae_eq
  have heq : EqOn u (harmonicRep u) Ω :=
    Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' Ω.isOpen.measurableSet).mpr hae) Ω.isOpen hu
      hs.continuousOn
  refine ⟨hs.congr heq, fun x hx => ?_⟩
  rw [(laplacian_congr_nhds (eventuallyEq_of_mem (Ω.isOpen.mem_nhds hx) heq)).self_of_nhds]
  exact hh x hx

/-- Linearity of the canonical representative on `Ω`: `(u + v)~ = ũ + ṽ`. -/
theorem harmonicRep_add {Ω : Opens E} {u v : E → ℝ} (hwu : IsWeaklyHarmonicOn u Ω)
    (hwv : IsWeaklyHarmonicOn v Ω) :
    EqOn (harmonicRep (fun x => u x + v x)) (fun x => harmonicRep u x + harmonicRep v x) Ω := by
  obtain ⟨hus, huh, huae⟩ := hwu.smooth_harmonic_harmonicRep_and_ae_eq
  obtain ⟨hvs, hvh, hvae⟩ := hwv.smooth_harmonic_harmonicRep_and_ae_eq
  refine harmonicRep_eqOn_of_ae_eq (h := harmonicRep u + harmonicRep v) Ω.isOpen
    ((hus.add hvs).of_le (WithTop.coe_le_coe.mpr le_top)) (fun x hx => ?_) ?_
  · rw [ContDiffAt.laplacian_add
      ((hus.contDiffAt (Ω.isOpen.mem_nhds hx)).of_le (WithTop.coe_le_coe.mpr le_top))
      ((hvs.contDiffAt (Ω.isOpen.mem_nhds hx)).of_le (WithTop.coe_le_coe.mpr le_top)),
      huh x hx, hvh x hx, add_zero]
  · filter_upwards [huae, hvae] with x hxu hxv hxΩ
    rw [hxu hxΩ, hxv hxΩ, Pi.add_apply]

/-- Homogeneity of the canonical representative on `Ω`: `(c u)~ = c ũ`. -/
theorem harmonicRep_const_mul {Ω : Opens E} {u : E → ℝ} (hwu : IsWeaklyHarmonicOn u Ω) (c : ℝ) :
    EqOn (harmonicRep (fun x => c * u x)) (fun x => c * harmonicRep u x) Ω := by
  obtain ⟨hus, huh, huae⟩ := hwu.smooth_harmonic_harmonicRep_and_ae_eq
  refine harmonicRep_eqOn_of_ae_eq (h := c • harmonicRep u) Ω.isOpen
    ((hus.const_smul c).of_le (WithTop.coe_le_coe.mpr le_top)) (fun x hx => ?_) ?_
  · rw [laplacian_smul _ ((hus.contDiffAt (Ω.isOpen.mem_nhds hx)).of_le
      (WithTop.coe_le_coe.mpr le_top)), huh x hx, smul_zero]
  · filter_upwards [huae] with x hxu hxΩ
    rw [hxu hxΩ, Pi.smul_apply, smul_eq_mul]

/-! ### Interior estimates in terms of `L¹` and `L²` norms -/

/-- `ũ(x) = ⨍_{B(x,r)} u` whenever `B̄(x, r) ⊆ Ω`. -/
theorem harmonicRep_eq_setAverage_ball {Ω : Opens E} {u : E → ℝ}
    (hweak : IsWeaklyHarmonicOn u Ω) {x : E} {r : ℝ} (hr : 0 < r) (hB : closedBall x r ⊆ Ω) :
    harmonicRep u x = ⨍ y in ball x r, u y := by
  obtain ⟨hs, hh, hae⟩ := hweak.smooth_harmonic_harmonicRep_and_ae_eq
  rw [mean_value_ball Ω.isOpen (ball_subset_closedBall.trans hB)
    (hs.of_le (WithTop.coe_le_coe.mpr le_top)) hh (hs.continuousOn.mono hB) hr]
  exact average_congr ((ae_restrict_iff' isOpen_ball.measurableSet).mpr
    (hae.mono fun y hy hyB => (hy (hB (ball_subset_closedBall hyB))).symm))

/-- **`L¹` point bound**: `|ũ(x)| |B(x,r)| ≤ ∫_{B(x,r)} |u|` whenever `B̄(x, r) ⊆ Ω`. -/
theorem abs_harmonicRep_mul_volume_le {Ω : Opens E} {u : E → ℝ}
    (hweak : IsWeaklyHarmonicOn u Ω) {x : E} {r : ℝ} (hr : 0 < r) (hB : closedBall x r ⊆ Ω) :
    |harmonicRep u x| * volume.real (ball x r) ≤ ∫ y in ball x r, |u y| := by
  obtain ⟨hs, hh, hae⟩ := hweak.smooth_harmonic_harmonicRep_and_ae_eq
  have h := abs_mul_volume_le_integral_abs Ω.isOpen hr hB
    (hs.of_le (WithTop.coe_le_coe.mpr le_top)) hh
  rwa [setIntegral_congr_ae (g := fun y => |u y|) isOpen_ball.measurableSet
    (hae.mono fun y hy hyB => by rw [hy (hB (ball_subset_closedBall hyB))])] at h

/-- **`L¹` interior gradient bound** (from `PDEResLib.Laplace.norm_gradient_le_integral`):
`‖∇ũ(x)‖ ≤ (2^{n+1} n / (α r^{n+1})) ∫_{B(x,r)} |u|` whenever `B̄(x, r) ⊆ Ω`, where
`n = dim E` and `α = |B(0,1)|`. -/
theorem norm_gradient_harmonicRep_le_integral {Ω : Opens E} {u : E → ℝ}
    (hweak : IsWeaklyHarmonicOn u Ω) {x : E} {r : ℝ} (hr : 0 < r) (hB : closedBall x r ⊆ Ω) :
    ‖gradient (harmonicRep u) x‖ ≤ (2 ^ (finrank ℝ E + 1) * finrank ℝ E /
        (volume.real (ball (0 : E) 1) * r ^ (finrank ℝ E + 1))) * ∫ y in ball x r, |u y| := by
  obtain ⟨hs, hh, hae⟩ := hweak.smooth_harmonic_harmonicRep_and_ae_eq
  have h := norm_gradient_le_integral Ω.isOpen hr hB (hs.of_le (WithTop.coe_le_coe.mpr le_top)) hh
  rwa [setIntegral_congr_ae (g := fun y => |u y|) isOpen_ball.measurableSet
    (hae.mono fun y hy hyB => by rw [hy (hB (ball_subset_closedBall hyB))])] at h

section L2

variable {U : Set E}

/-- A ball has finite measure for the restriction of the volume to any set. -/
theorem measure_restrict_ball_ne_top (U : Set E) (x : E) (r : ℝ) :
    (volume.restrict U) (ball x r) ≠ ⊤ := by
  rw [Measure.restrict_apply isOpen_ball.measurableSet]
  exact ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne

/-- For a ball `B ⊆ U`, the `L²(U)`-norm of `1_B` is `|B|^{1/2}`. -/
theorem norm_indicatorConstLp_ball {x : E} {r : ℝ} (hB : ball x r ⊆ U) :
    ‖indicatorConstLp 2 isOpen_ball.measurableSet (measure_restrict_ball_ne_top U x r) (1 : ℝ)‖
      = Real.sqrt (volume.real (ball x r)) := by
  rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, norm_one, one_mul, measureReal_def,
    measureReal_def, Measure.restrict_apply isOpen_ball.measurableSet, inter_eq_left.mpr hB,
    ENNReal.toReal_ofNat, Real.sqrt_eq_rpow]

/-- **Cauchy–Schwarz on a ball**: `|∫_B f| ≤ |B|^{1/2} ‖f‖_{L²(U)}` for `f ∈ L²(U)`, `B ⊆ U`. -/
theorem abs_setIntegral_ball_le_norm (f : Lp ℝ 2 (volume.restrict U)) {x : E} {r : ℝ}
    (hB : ball x r ⊆ U) :
    |∫ y in ball x r, f y| ≤ Real.sqrt (volume.real (ball x r)) * ‖f‖ := by
  have h1 : ∫ y in ball x r, f y = ∫ y in ball x r, f y ∂(volume.restrict U) := by
    rw [Measure.restrict_restrict isOpen_ball.measurableSet, inter_eq_left.mpr hB]
  rw [h1, ← L2.inner_indicatorConstLp_one isOpen_ball.measurableSet
    (measure_restrict_ball_ne_top U x r) f, ← norm_indicatorConstLp_ball hB]
  exact abs_real_inner_le_norm _ _

/-- `∫_B |u| ≤ |B|^{1/2} ‖u‖_{L²(U)}` for `u ∈ L²(U)`, `B ⊆ U`. -/
theorem setIntegral_ball_abs_le_norm (u : Lp ℝ 2 (volume.restrict U)) {x : E} {r : ℝ}
    (hB : ball x r ⊆ U) :
    ∫ y in ball x r, |u y| ≤ Real.sqrt (volume.real (ball x r)) * ‖u‖ := by
  have h1 : ∫ y in ball x r, |u y| = ∫ y in ball x r, (|u| : Lp ℝ 2 _) y :=
    (integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hB (Lp.coeFn_abs u))).symm
  rw [h1, ← norm_abs_eq_norm u]
  exact (le_abs_self _).trans (abs_setIntegral_ball_le_norm |u| hB)

/-- **`L²` point bound** (mean value property + Cauchy–Schwarz): for `u ∈ L²(U)` weakly harmonic
on `U` and `B̄(x, r) ⊆ U`, `|ũ(x)| ≤ |B(x,r)|^{-1/2} ‖u‖_{L²(U)}`. -/
theorem abs_harmonicRep_le_L2 {U : Opens E} (u : Lp ℝ 2 (volume.restrict (U : Set E)))
    (hweak : IsWeaklyHarmonicOn u U) {x : E} {r : ℝ} (hr : 0 < r)
    (hB : closedBall x r ⊆ U) :
    |harmonicRep u x| ≤ (Real.sqrt (volume.real (ball x r)))⁻¹ * ‖u‖ := by
  have hvol : 0 < volume.real (ball x r) := measureReal_ball_pos x hr
  have hsq : 0 < Real.sqrt (volume.real (ball x r)) := Real.sqrt_pos.mpr hvol
  rw [harmonicRep_eq_setAverage_ball hweak hr hB, setAverage_eq, smul_eq_mul, abs_mul,
    abs_of_pos (inv_pos.mpr hvol)]
  have h := abs_setIntegral_ball_le_norm u (ball_subset_closedBall.trans hB)
  calc (volume.real (ball x r))⁻¹ * |∫ y in ball x r, u y|
      ≤ (volume.real (ball x r))⁻¹ * (Real.sqrt (volume.real (ball x r)) * ‖u‖) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = (Real.sqrt (volume.real (ball x r)))⁻¹ * ‖u‖ := by
        field_simp
        rw [Real.sq_sqrt hvol.le]

/-- **`L²` interior gradient bound**: for `u ∈ L²(U)` weakly harmonic on `U` and `B̄(x, r) ⊆ U`,
`‖∇ũ(x)‖ ≤ (2^{n+1} n / (α r^{n+1})) |B(x,r)|^{1/2} ‖u‖_{L²(U)}`. -/
theorem norm_gradient_harmonicRep_le_L2 {U : Opens E} (u : Lp ℝ 2 (volume.restrict (U : Set E)))
    (hweak : IsWeaklyHarmonicOn u U) {x : E} {r : ℝ} (hr : 0 < r) (hB : closedBall x r ⊆ U) :
    ‖gradient (harmonicRep u) x‖ ≤ (2 ^ (finrank ℝ E + 1) * finrank ℝ E /
        (volume.real (ball (0 : E) 1) * r ^ (finrank ℝ E + 1)))
      * Real.sqrt (volume.real (ball x r)) * ‖u‖ := by
  refine (norm_gradient_harmonicRep_le_integral hweak hr hB).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (setIntegral_ball_abs_le_norm u (ball_subset_closedBall.trans hB)) (by positivity)

end L2

/-! ### The weak Dirichlet problem -/

/-- A continuous function on `closure Ω` (`Ω` bounded, open and nonempty), weakly harmonic on `Ω`
and vanishing on `∂Ω = closure Ω \ Ω`, vanishes on `closure Ω` (Weyl + weak maximum principle). -/
theorem eq_zero_of_weaklyHarmonic_of_boundary_zero [Nontrivial E] {Ω : Opens E}
    (hbdd : Bornology.IsBounded (Ω : Set E)) (hne : (Ω : Set E).Nonempty) {w : E → ℝ}
    (hw : ContinuousOn w (closure Ω)) (hweak : IsWeaklyHarmonicOn w Ω)
    (hbd : ∀ y ∈ closure (Ω : Set E) \ Ω, w y = 0) : ∀ x ∈ closure (Ω : Set E), w x = 0 := by
  obtain ⟨hsmooth, hharm⟩ := harmonic_of_weakly_harmonic_continuousOn (hw.mono subset_closure) hweak
  have h2 : ∀ x ∈ Ω, ContDiffAt ℝ 2 w x := fun x hx =>
    (hsmooth.contDiffAt (Ω.isOpen.mem_nhds hx)).of_le (WithTop.coe_le_coe.mpr le_top)
  intro x hx
  have hle := le_boundary_sup_of_laplacian_nonneg Ω.isOpen hbdd hne hw h2
    (fun y hy => (hharm y hy).ge) hx
  have hge := boundary_inf_le_of_laplacian_nonpos Ω.isOpen hbdd hne hw h2
    (fun y hy => (hharm y hy).le) hx
  have hS : sSup (w '' (closure (Ω : Set E) \ Ω)) ≤ 0 :=
    Real.sSup_nonpos fun _ ⟨y, hy, hy'⟩ => hy' ▸ (hbd y hy).le
  have hI : 0 ≤ sInf (w '' (closure (Ω : Set E) \ Ω)) :=
    Real.sInf_nonneg fun _ ⟨y, hy, hy'⟩ => hy' ▸ (hbd y hy).ge
  linarith

/-- **Uniqueness for the weak Dirichlet–Poisson problem** on a bounded open `Ω`: if
`u₁, u₂ ∈ C(closure Ω)` satisfy `∫_Ω uᵢ Δφ = ∫_Ω f φ` for every `φ ∈ 𝓓(Ω, ℝ)` and `u₁ = u₂` on
`∂Ω`, then `u₁ = u₂` on `closure Ω`. -/
theorem eqOn_closure_of_weakPoisson [Nontrivial E] {Ω : Opens E}
    (hbdd : Bornology.IsBounded (Ω : Set E)) (hne : (Ω : Set E).Nonempty) {u₁ u₂ f : E → ℝ}
    (h₁ : ContinuousOn u₁ (closure Ω)) (h₂ : ContinuousOn u₂ (closure Ω))
    (hw₁ : ∀ φ : 𝓓(Ω, ℝ), ∫ x in Ω, u₁ x * Δ (φ : E → ℝ) x = ∫ x in Ω, f x * φ x)
    (hw₂ : ∀ φ : 𝓓(Ω, ℝ), ∫ x in Ω, u₂ x * Δ (φ : E → ℝ) x = ∫ x in Ω, f x * φ x)
    (hbd : ∀ y ∈ closure (Ω : Set E) \ Ω, u₁ y = u₂ y) :
    ∀ x ∈ closure (Ω : Set E), u₁ x = u₂ x := by
  have hK : IsCompact (closure (Ω : Set E)) := hbdd.isCompact_closure
  have h₁₂ : ContinuousOn (fun x => u₁ x - u₂ x) (closure Ω) := h₁.sub h₂
  have hweak : IsWeaklyHarmonicOn (fun x => u₁ x - u₂ x) Ω := by
    refine ⟨(h₁₂.mono subset_closure).locallyIntegrableOn Ω.isOpen.measurableSet, fun φ => ?_⟩
    have hΔ : Continuous (Δ (φ : E → ℝ)) :=
      (φ.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).continuous_laplacian
    have hi₁ : IntegrableOn (fun x => u₁ x * Δ (φ : E → ℝ) x) Ω :=
      ((h₁.mul hΔ.continuousOn).integrableOn_compact hK).mono_set subset_closure
    have hi₂ : IntegrableOn (fun x => u₂ x * Δ (φ : E → ℝ) x) Ω :=
      ((h₂.mul hΔ.continuousOn).integrableOn_compact hK).mono_set subset_closure
    calc ∫ x in Ω, (u₁ x - u₂ x) * Δ (φ : E → ℝ) x
        = ∫ x in Ω, (u₁ x * Δ (φ : E → ℝ) x - u₂ x * Δ (φ : E → ℝ) x) :=
          setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ => by ring
      _ = (∫ x in Ω, u₁ x * Δ (φ : E → ℝ) x) - ∫ x in Ω, u₂ x * Δ (φ : E → ℝ) x :=
          integral_sub hi₁ hi₂
      _ = 0 := by rw [hw₁ φ, hw₂ φ, sub_self]
  have h := eq_zero_of_weaklyHarmonic_of_boundary_zero hbdd hne h₁₂ hweak
    (fun y hy => by simp [hbd y hy])
  intro x hx
  exact sub_eq_zero.mp (h x hx)

end PDEResLib.Laplace

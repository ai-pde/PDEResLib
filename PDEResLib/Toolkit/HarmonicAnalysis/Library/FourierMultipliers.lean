import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Library.SmoothDomains
import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.LaplacianCalculusApparatus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic
import Mathlib.Topology.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Distribution.FourierMultiplier
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import PDEResLib.Toolkit.HarmonicAnalysis.Library.FourierTransform
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! ## L116: Order-zero symbols, annular cutoffs and kernel bounds of Fourier multipliers; homogeneous kernels on annuli -/

/-! ### Polar coordinates for homogeneous integrands

Ported from `PDE/FunctionalAnalysis/PrincipalValueHomogeneousND.lean` (reference snapshot). -/

namespace Library
open RefRoot

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff
set_option linter.unusedSectionVars false
namespace Distrib.PVHomogeneous
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
/-- Local notation for `Module.finrank ℝ`. -/
local notation "dim" => Module.finrank ℝ
/-- **Polar coordinates for product functions.** If `G (r u) = g u * h r` for `u` on the unit
sphere and `r > 0`, then `∫ G = (∫_S g dσ) · ∫_0^∞ r^{d−1} h r dr`. No integrability is needed. -/
theorem integral_eq_toSphere_mul (G : E → ℝ) (g : sphere (0 : E) 1 → ℝ) (h : ℝ → ℝ)
    (hG : ∀ (u : sphere (0 : E) 1) (r : ℝ), 0 < r → G (r • (u : E)) = g u * h r) :
    ∫ x, G x = (∫ u, g u ∂(volume : Measure E).toSphere) *
      ∫ r in Ioi (0 : ℝ), r ^ (dim E - 1) * h r := by
  calc ∫ x, G x
      = ∫ x : ({(0 : E)}ᶜ : Set E), G x.1 ∂((volume : Measure E).comap (↑)) := by
        rw [integral_subtype_comap (measurableSet_singleton _).compl G, restrict_compl_singleton]
    _ = ∫ p, g p.1 * h p.2.1
          ∂((volume : Measure E).toSphere.prod (Measure.volumeIoiPow (dim E - 1))) := by
        rw [← (volume : Measure E).measurePreserving_homeomorphUnitSphereProd.integral_comp
          (Homeomorph.measurableEmbedding _) (fun p => g p.1 * h p.2.1)]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        set p := homeomorphUnitSphereProd E x with hp
        have h1 : (p.2.1 • (p.1 : E)) = (x : E) := by
          have := congrArg Subtype.val ((homeomorphUnitSphereProd E).symm_apply_apply x)
          rwa [homeomorphUnitSphereProd_symm_apply_coe] at this
        have := hG p.1 p.2.1 p.2.2
        rw [h1] at this
        exact this
    _ = (∫ u, g u ∂(volume : Measure E).toSphere) *
          ∫ r : Ioi (0 : ℝ), h r.1 ∂(Measure.volumeIoiPow (dim E - 1)) :=
        by exact integral_prod_mul (L := ℝ) g (fun r : Ioi (0 : ℝ) => h r.1)
    _ = _ := by
        congr 1
        simp only [Measure.volumeIoiPow, ENNReal.ofReal]
        rw [integral_withDensity_eq_integral_smul, integral_subtype_comap measurableSet_Ioi
          (fun a => Real.toNNReal (a ^ (dim E - 1)) • h a),
          setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_]
        · rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hx.out.le _), smul_eq_mul]
        · exact (measurable_subtype_coe.pow_const _).real_toNNReal

/-- Integrability in polar coordinates for product functions. -/
theorem integrable_of_toSphere_mul (G : E → ℝ) (g : sphere (0 : E) 1 → ℝ) (h : ℝ → ℝ)
    (hG : ∀ (u : sphere (0 : E) 1) (r : ℝ), 0 < r → G (r • (u : E)) = g u * h r)
    (hg : Integrable g (volume : Measure E).toSphere)
    (hh : IntegrableOn (fun r : ℝ => r ^ (dim E - 1) * h r) (Ioi (0 : ℝ))) :
    Integrable G (volume : Measure E) := by
  have hh' : Integrable (fun r : Ioi (0 : ℝ) => h r.1) (Measure.volumeIoiPow (dim E - 1)) := by
    rw [integrableOn_iff_comap_subtypeVal measurableSet_Ioi] at hh
    simp only [Measure.volumeIoiPow]
    rw [integrable_withDensity_iff_integrable_smul' (by fun_prop)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine hh.congr (Eventually.of_forall fun r => ?_)
    simp only [Function.comp_apply, smul_eq_mul]
    rw [ENNReal.toReal_ofReal (pow_nonneg r.2.out.le _)]
  have hprod : Integrable (fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) => g p.1 * h p.2.1)
      ((volume : Measure E).toSphere.prod (Measure.volumeIoiPow (dim E - 1))) :=
    hg.mul_prod hh'
  rw [← (volume : Measure E).measurePreserving_homeomorphUnitSphereProd.integrable_comp_emb
    (Homeomorph.measurableEmbedding _)] at hprod
  rw [← restrict_compl_singleton (μ := (volume : Measure E)) 0, ← IntegrableOn,
    integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl]
  refine hprod.congr (Eventually.of_forall fun x => ?_)
  simp only [Function.comp_apply]
  set p := homeomorphUnitSphereProd E x with hp
  have h1 : (p.2.1 • (p.1 : E)) = (x : E) := by
    have := congrArg Subtype.val ((homeomorphUnitSphereProd E).symm_apply_apply x)
    rwa [homeomorphUnitSphereProd_symm_apply_coe] at this
  have := hG p.1 p.2.1 p.2.2
  rw [h1] at this
  exact this.symm

/-- `{x : E | ε < ‖x‖}` is measurable. -/
theorem measurableSet_gtNorm (ε : ℝ) : MeasurableSet {x : E | ε < ‖x‖} :=
  measurableSet_lt measurable_const measurable_norm

/-- If `0 ≤ r`, then the norm of `r • (u : E)` equals `r`. -/
theorem norm_smul_sphere (u : sphere (0 : E) 1) {r : ℝ} (hr : 0 ≤ r) : ‖r • (u : E)‖ = r := by
  rw [norm_smul_of_nonneg hr, mem_sphere_zero_iff_norm.mp u.2, mul_one]

end Distrib.PVHomogeneous

end Library

/-! ### Integrals of powers of the norm outside a ball

Ported from `PDE/HarmonicAnalysis/HomogeneousKernelAnnulusBounds.lean` (reference snapshot). -/

namespace Library
open RefRoot

open MeasureTheory Set Filter Topology Metric
open scoped NNReal
set_option linter.unusedSectionVars false
namespace HomogeneousKernelAnnulus
section General
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
/-- Local notation for `Module.finrank ℝ`. -/
local notation "dim" => Module.finrank ℝ
/-- `((dim E - 1 : ℕ) : ℝ)` equals `(dim E : ℝ) - 1`. -/
theorem natCast_finrank_sub_one : ((dim E - 1 : ℕ) : ℝ) = (dim E : ℝ) - 1 := by
  rw [Nat.cast_sub (Module.finrank_pos (R := ℝ) (M := E)), Nat.cast_one]

/-- The radial factor `r^{d−1} · r^β = r^{d−1+β}` for `r > 0`. -/
theorem pow_mul_rpow_eq {β r : ℝ} (hr : 0 < r) :
    r ^ (dim E - 1) * r ^ β = r ^ ((dim E : ℝ) - 1 + β) := by
  rw [Real.rpow_add hr, ← Real.rpow_natCast, natCast_finrank_sub_one (E := E)]

/-- `‖y‖^β` is integrable on `{s < ‖y‖}` for `β < −d`, `s > 0`. -/
theorem integrableOn_rpow_norm_gtNorm {β : ℝ} (hβ : β < -(dim E : ℝ)) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun y : E => ‖y‖ ^ β) {y | s < ‖y‖} := by
  rw [← integrable_indicator_iff (Distrib.PVHomogeneous.measurableSet_gtNorm s)]
  refine Distrib.PVHomogeneous.integrable_of_toSphere_mul _ (fun _ => (1 : ℝ))
    ((Ioi s).indicator fun r => r ^ β) ?_ (integrable_const 1) ?_
  · intro u r hr
    have hn : ‖r • (u : E)‖ = r := Distrib.PVHomogeneous.norm_smul_sphere u hr.le
    by_cases hmem : r ∈ Ioi s
    · have hx : r • (u : E) ∈ {y : E | s < ‖y‖} := by
        show s < ‖r • (u : E)‖
        rw [hn]; exact hmem
      rw [indicator_of_mem hx, indicator_of_mem hmem, hn, one_mul]
    · have hx : r • (u : E) ∉ {y : E | s < ‖y‖} := by
        show ¬ (s < ‖r • (u : E)‖)
        rw [hn]; exact hmem
      rw [indicator_of_notMem hx, indicator_of_notMem hmem, mul_zero]
  · have h1 : IntegrableOn (fun r : ℝ => r ^ ((dim E : ℝ) - 1 + β)) (Ioi s) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) hs
    have h2 : IntegrableOn ((Ioi s).indicator fun r : ℝ => r ^ ((dim E : ℝ) - 1 + β)) (Ioi 0) :=
      ((integrable_indicator_iff measurableSet_Ioi).mpr h1).integrableOn
    refine h2.congr_fun (fun r hr => ?_) measurableSet_Ioi
    have hr' : 0 < r := hr
    by_cases hmem : r ∈ Ioi s
    · simp only [indicator_of_mem hmem]
      exact (pow_mul_rpow_eq (E := E) hr').symm
    · simp [indicator_of_notMem hmem]

/-- **Polar coordinates on an exterior domain**: for `β < −d`,
`∫_{|y|>s} |y|^β = σ · (−s^{d+β}/(d+β))`. -/
theorem setIntegral_rpow_norm_gtNorm {β : ℝ} (hβ : β < -(dim E : ℝ)) {s : ℝ} (hs : 0 < s) :
    ∫ y in {y : E | s < ‖y‖}, ‖y‖ ^ β =
      (volume : Measure E).toSphere.real univ * (-s ^ ((dim E : ℝ) + β) / ((dim E : ℝ) + β)) := by
  rw [← integral_indicator (Distrib.PVHomogeneous.measurableSet_gtNorm s)]
  rw [Distrib.PVHomogeneous.integral_eq_toSphere_mul
    ({y : E | s < ‖y‖}.indicator fun y => ‖y‖ ^ β) (fun _ => (1 : ℝ))
    ((Ioi s).indicator fun r => r ^ β)]
  · rw [integral_const, smul_eq_mul, mul_one]
    congr 1
    calc ∫ r in Ioi (0 : ℝ), r ^ (dim E - 1) * (Ioi s).indicator (fun r => r ^ β) r
        = ∫ r in Ioi (0 : ℝ), (Ioi s).indicator (fun r => r ^ ((dim E : ℝ) - 1 + β)) r := by
          refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
          have hr' : 0 < r := hr
          by_cases hmem : r ∈ Ioi s
          · simp only [indicator_of_mem hmem]
            exact pow_mul_rpow_eq (E := E) hr'
          · simp [indicator_of_notMem hmem]
      _ = ∫ r in Ioi s, r ^ ((dim E : ℝ) - 1 + β) := by
          have hI : Ioi (0 : ℝ) ∩ Ioi s = Ioi s :=
            inter_eq_right.mpr fun r hr => lt_trans hs hr
          rw [setIntegral_indicator measurableSet_Ioi, hI]
      _ = -s ^ ((dim E : ℝ) - 1 + β + 1) / ((dim E : ℝ) - 1 + β + 1) :=
          integral_Ioi_rpow_of_lt (by linarith) hs
      _ = -s ^ ((dim E : ℝ) + β) / ((dim E : ℝ) + β) := by
          have : (dim E : ℝ) - 1 + β + 1 = (dim E : ℝ) + β := by ring
          rw [this]
  · intro u r hr
    have hn : ‖r • (u : E)‖ = r := Distrib.PVHomogeneous.norm_smul_sphere u hr.le
    by_cases hmem : r ∈ Ioi s
    · have hx : r • (u : E) ∈ {y : E | s < ‖y‖} := by
        show s < ‖r • (u : E)‖
        rw [hn]; exact hmem
      rw [indicator_of_mem hx, indicator_of_mem hmem, hn, one_mul]
    · have hx : r • (u : E) ∉ {y : E | s < ‖y‖} := by
        show ¬ (s < ‖r • (u : E)‖)
        rw [hn]; exact hmem
      rw [indicator_of_notMem hx, indicator_of_notMem hmem, mul_zero]

/-- `∫_{|y|>s} |y|^{α−d−1} = σ s^{α−1}/(1 − α)` for `α < 1`. -/
theorem setIntegral_rpow_norm_gtNorm_eq {α : ℝ} (hα1 : α < 1) {s : ℝ} (hs : 0 < s) :
    ∫ y in {y : E | s < ‖y‖}, ‖y‖ ^ (α - dim E - 1) =
      (volume : Measure E).toSphere.real univ * (s ^ (α - 1) / (1 - α)) := by
  rw [setIntegral_rpow_norm_gtNorm (by linarith) hs]
  congr 1
  have : (dim E : ℝ) + (α - dim E - 1) = α - 1 := by ring
  rw [this, show (1 : ℝ) - α = -(α - 1) by ring, div_neg, neg_div]

end General
section EuclideanSpace
open Heat
/-- `Module.finrank ℝ (E N)` equals `N`. -/
theorem finrank_E (N : ℕ) : Module.finrank ℝ (E N) = N := finrank_euclideanSpace_fin

/-- The total mass `σ_N = volume.toSphere univ` of Mathlib's surface measure on the unit sphere of
`ℝ^N` (a finite constant depending only on `N`). -/
noncomputable def unitSphereArea (N : ℕ) : ℝ := (volume : Measure (E N)).toSphere.real univ

/-- `unitSphereArea N` is nonnegative. -/
theorem unitSphereArea_nonneg (N : ℕ) : 0 ≤ unitSphereArea N := measureReal_nonneg

/-- `‖y‖^{α−N−1}` is integrable on `{s < ‖y‖}` for `α < 1`, `s > 0`, `N ≥ 1`. -/
theorem integrableOn_rpow_norm_gtNorm_E {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα1 : α < 1) {s : ℝ}
    (hs : 0 < s) :
    IntegrableOn (fun y : E N => ‖y‖ ^ (α - N - 1)) {y | s < ‖y‖} := by
  haveI : Nontrivial (E N) := by
    have h : (EuclideanSpace.single (⟨0, by omega⟩ : Fin N) (1 : ℝ) : E N) ≠ 0 := by
      intro h
      have := congrArg (fun v : E N => v ⟨0, by omega⟩) h
      simp at this
    exact nontrivial_of_ne _ _ h
  refine integrableOn_rpow_norm_gtNorm (E := E N) ?_ hs
  rw [finrank_E]; linarith

/-- `∫_{|y|>s} |y|^{α−N−1} = σ_N s^{α−1}/(1 − α)` on `ℝ^N` (`N ≥ 1`, `α < 1`). -/
theorem setIntegral_rpow_norm_gtNorm_eq_E {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα1 : α < 1) {s : ℝ}
    (hs : 0 < s) :
    ∫ y in {y : E N | s < ‖y‖}, ‖y‖ ^ (α - N - 1) = unitSphereArea N * (s ^ (α - 1) / (1 - α)) := by
  haveI : Nontrivial (E N) := by
    have h : (EuclideanSpace.single (⟨0, by omega⟩ : Fin N) (1 : ℝ) : E N) ≠ 0 := by
      intro h
      have := congrArg (fun v : E N => v ⟨0, by omega⟩) h
      simp at this
    exact nontrivial_of_ne _ _ h
  have := setIntegral_rpow_norm_gtNorm_eq (E := E N) hα1 hs
  rwa [finrank_E] at this

end EuclideanSpace
end HomogeneousKernelAnnulus

end Library

namespace Library

open MeasureTheory Set Filter Topology

namespace HomogeneousKernelAnnulus

end HomogeneousKernelAnnulus

end Library

/-! ### Annular cutoff profiles and Fourier multipliers

Ported from `PDE/HarmonicAnalysis/AnnularCutoffMultiplier.lean` (reference snapshot). -/

namespace Library
open RefRoot

open MeasureTheory SchwartzMap
open scoped ContDiff FourierTransform SchwartzMap ENNReal
noncomputable section
namespace AnnularCutoff
variable {V : Type*} [NormedAddCommGroup V]
/-- A smooth profile `η` with `η = 1` on `[1, ∞)` and `η = 0` on `(−∞, 1/2]`. -/
structure IsProfile (η : ℝ → ℝ) : Prop where
  /-- `η` is smooth. -/
  smooth : ContDiff ℝ ∞ η
  /-- For every `t : ℝ`, if `1` is bounded above by `t`, then `η t` equals one. -/
  eq_one : ∀ t : ℝ, 1 ≤ t → η t = 1
  /-- For every `t : ℝ`, if `t` is bounded above by `1 / 2`, then `η t` vanishes. -/
  eq_zero : ∀ t : ℝ, t ≤ 1 / 2 → η t = 0

/-- The smooth radial cutoff `Ψ_ε(w) = η(‖w‖/ε) η(1/(ε‖w‖))`: equal to `1` on
`ε < ‖w‖ < ε⁻¹` and supported in `ε/2 < ‖w‖ < 2ε⁻¹`. -/
def cutoff (η : ℝ → ℝ) (ε : ℝ) (w : V) : ℝ := η (‖w‖ / ε) * η (1 / (ε * ‖w‖))

variable {η : ℝ → ℝ}
/-- Assume `IsProfile η`, `0 < ε`, and `‖w‖ ≤ ε / 2`. Then `cutoff η ε w` vanishes. -/
theorem cutoff_eq_zero_of_le (hη : IsProfile η) {ε : ℝ} (hε : 0 < ε) {w : V}
    (h : ‖w‖ ≤ ε / 2) : cutoff η ε w = 0 := by
  unfold cutoff
  rw [hη.eq_zero (‖w‖ / ε) (by rw [div_le_iff₀ hε]; linarith), zero_mul]

/-- Assume `IsProfile η`, `0 < ε`, and `2 * ε⁻¹ ≤ ‖w‖`. Then `cutoff η ε w` vanishes. -/
theorem cutoff_eq_zero_of_ge (hη : IsProfile η) {ε : ℝ} (hε : 0 < ε) {w : V}
    (h : 2 * ε⁻¹ ≤ ‖w‖) : cutoff η ε w = 0 := by
  unfold cutoff
  have hw : 0 < ‖w‖ := lt_of_lt_of_le (by positivity) h
  rw [hη.eq_zero (1 / (ε * ‖w‖)) (by
    rw [div_le_iff₀ (by positivity)]
    calc (1 : ℝ) = (1 / 2) * (ε * (2 * ε⁻¹)) := by field_simp
      _ ≤ 1 / 2 * (ε * ‖w‖) := by gcongr), mul_zero]

/-- The support of the cutoff lies in the annulus `ε/2 < ‖w‖ < 2ε⁻¹`. -/
theorem norm_mem_of_cutoff_ne_zero (hη : IsProfile η) {ε : ℝ} (hε : 0 < ε) {w : V}
    (h : cutoff η ε w ≠ 0) : ε / 2 < ‖w‖ ∧ ‖w‖ < 2 * ε⁻¹ := by
  constructor
  · by_contra h'
    exact h (cutoff_eq_zero_of_le hη hε (not_lt.1 h'))
  · by_contra h'
    exact h (cutoff_eq_zero_of_ge hη hε (not_lt.1 h'))

/-- A profile is bounded. -/
theorem exists_bound (hη : IsProfile η) : ∃ B : ℝ, 1 ≤ B ∧ ∀ t : ℝ, |η t| ≤ B := by
  obtain ⟨B₀, hB₀⟩ := (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hη.smooth.continuous.continuousOn
  refine ⟨max 1 B₀, le_max_left _ _, fun t => ?_⟩
  rcases le_or_gt t (1 / 2) with ht | ht
  · rw [hη.eq_zero t ht, abs_zero]; exact le_trans zero_le_one (le_max_left _ _)
  rcases le_or_gt 1 t with ht1 | ht1
  · rw [hη.eq_one t ht1, abs_one]; exact le_max_left _ _
  · exact le_trans (hB₀ t ⟨ht.le, ht1.le⟩) (le_max_right _ _)

/-- Uniform bound for the cutoff family: `|Ψ_ε(w)| ≤ B²` for all `ε` and `w`. -/
theorem abs_cutoff_le (hη : IsProfile η) : ∃ B : ℝ, 1 ≤ B ∧ ∀ (ε : ℝ) (w : V), |cutoff η ε w| ≤ B := by
  obtain ⟨B, hB1, hB⟩ := exists_bound hη
  refine ⟨B * B, by nlinarith, fun ε w => ?_⟩
  unfold cutoff
  rw [abs_mul]
  exact mul_le_mul (hB _) (hB _) (abs_nonneg _) (by linarith)

variable [InnerProductSpace ℝ V]
/-- Smoothness of `w ↦ Ψ_ε(w) g(w)` for `g` smooth away from the origin. -/
theorem contDiff_cutoff_mul (hη : IsProfile η) {ε : ℝ} (hε : 0 < ε) {g : V → ℝ}
    (hg : ∀ w : V, w ≠ 0 → ContDiffAt ℝ ∞ g w) :
    ContDiff ℝ ∞ (fun w => cutoff η ε w * g w) := by
  rw [contDiff_iff_contDiffAt]
  intro w
  rcases lt_or_ge ‖w‖ (ε / 2) with hw | hw
  · -- locally zero
    have hev : (fun v : V => cutoff η ε v * g v) =ᶠ[nhds w] fun _ => (0 : ℝ) := by
      have hball : Metric.ball w (ε / 2 - ‖w‖) ∈ nhds w :=
        Metric.ball_mem_nhds w (by linarith)
      filter_upwards [hball] with v hv
      rw [Metric.mem_ball, dist_eq_norm] at hv
      have : ‖v‖ ≤ ε / 2 := by
        calc ‖v‖ = ‖(v - w) + w‖ := by rw [sub_add_cancel]
          _ ≤ ‖v - w‖ + ‖w‖ := norm_add_le _ _
          _ ≤ ε / 2 := by linarith
      rw [cutoff_eq_zero_of_le hη hε this, zero_mul]
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev
  · have hw0 : w ≠ 0 := by
      intro h; rw [h, norm_zero] at hw; linarith
    have hn : ContDiffAt ℝ ∞ (fun v : V => ‖v‖) w := contDiffAt_norm ℝ hw0
    have h1 : ContDiffAt ℝ ∞ (fun v : V => η (‖v‖ / ε)) w :=
      hη.smooth.contDiffAt.comp w (hn.div_const ε)
    have h2 : ContDiffAt ℝ ∞ (fun v : V => η (1 / (ε * ‖v‖))) w := by
      refine hη.smooth.contDiffAt.comp w ?_
      refine (contDiffAt_const (c := (1 : ℝ))).div (contDiffAt_const.mul hn) ?_
      exact mul_ne_zero hε.ne' (norm_ne_zero_iff.2 hw0)
    exact (h1.mul h2).mul (hg w hw0)

/-- If `IsProfile η` and `0 < ε`, then `(cutoff η ε : V → ℝ)` is smooth. -/
theorem contDiff_cutoff (hη : IsProfile η) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (cutoff η ε : V → ℝ) := by
  have := contDiff_cutoff_mul hη hε (g := fun _ : V => (1 : ℝ)) (fun _ _ => contDiffAt_const)
  simpa using this

/-- If `IsProfile η` and `0 < ε`, then the map `fun w => cutoff η ε w * g w` has compact support.
-/
theorem hasCompactSupport_cutoff_mul [FiniteDimensional ℝ V] (hη : IsProfile η) {ε : ℝ}
    (hε : 0 < ε) (g : V → ℝ) : HasCompactSupport (fun w => cutoff η ε w * g w) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : V) (2 * ε⁻¹)) ?_
  intro w hw
  rw [Function.mem_support] at hw
  have h : cutoff η ε w ≠ 0 := fun h0 => hw (by rw [h0, zero_mul])
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_mem_of_cutoff_ne_zero hη hε h).2.le

end AnnularCutoff
namespace FourierMultiplierL2ND
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

end FourierMultiplierL2ND
end

end Library

/-! ### Symbols of order zero

Ported from `PDE/HarmonicAnalysis/SymbolClassZero.lean` (reference snapshot). -/

namespace Library
open RefRoot

open Set Filter Topology
open scoped ContDiff
noncomputable section
namespace SymbolClassZero
section General
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
/-- A **symbol of order `0`** up to order `N` with constants `A`: `C^N` away from the origin with
`‖w‖^j ‖D^j a(w)‖ ≤ A j` for `j ≤ N`, `w ≠ 0` (derivatives within `{0}ᶜ`). -/
structure IsSymbolZero (N : ℕ) (A : ℕ → ℝ) (a : V → F) : Prop where
  /-- `a` is of differentiability order `N` on `{0}ᶜ`. -/
  contDiffOn : ContDiffOn ℝ N a {0}ᶜ
  /-- For every `j : ℕ`, if `j` is bounded above by `N`, then for every `w : V`, if `w` is
  nonzero, then `‖w‖ ^ j * ‖iteratedFDerivWithin ℝ j a {0}ᶜ w‖` is bounded above by `A j`. -/
  bound : ∀ j : ℕ, j ≤ N → ∀ w : V, w ≠ 0 →
    ‖w‖ ^ j * ‖iteratedFDerivWithin ℝ j a {0}ᶜ w‖ ≤ A j

/-- Derivatives over `ℝ` within `({0}ᶜ : Set V)` are unique. -/
theorem uniqueDiffOn_punctured : UniqueDiffOn ℝ ({0}ᶜ : Set V) :=
  isOpen_compl_singleton.uniqueDiffOn

/-- If `w ≠ 0`, then `w` belongs to `({0}ᶜ : Set V)`. -/
theorem mem_punctured {w : V} (hw : w ≠ 0) : w ∈ ({0}ᶜ : Set V) :=
  Set.mem_compl_singleton_iff.mpr hw

variable {N : ℕ} {A : ℕ → ℝ}
/-- Assume `IsSymbolZero N A a`, `j ≤ N`, and `w ≠ 0`. Then `A j` is nonnegative. -/
theorem IsSymbolZero.nonneg {a : V → F} (h : IsSymbolZero N A a) {j : ℕ} (hj : j ≤ N) {w : V}
    (hw : w ≠ 0) : 0 ≤ A j :=
  le_trans (by positivity) (h.bound j hj w hw)

/-- Away from the origin the derivatives within `{0}ᶜ` are the ordinary ones. -/
theorem IsSymbolZero.norm_iteratedFDeriv_le {a : V → F} (h : IsSymbolZero N A a) {j : ℕ}
    (hj : j ≤ N) {w : V} (hw : w ≠ 0) : ‖w‖ ^ j * ‖iteratedFDeriv ℝ j a w‖ ≤ A j := by
  rw [← iteratedFDerivWithin_of_isOpen j isOpen_compl_singleton (mem_punctured hw)]
  exact h.bound j hj w hw

/-- The order-zero symbol estimates remain valid through any smaller derivative order. -/
theorem IsSymbolZero.of_le {a : V → F} (h : IsSymbolZero N A a) {M : ℕ} (hM : M ≤ N) :
    IsSymbolZero M A a :=
  ⟨h.contDiffOn.of_le (by exact_mod_cast hM), fun j hj w hw => h.bound j (hj.trans hM) w hw⟩

/-- Pointwise equal functions satisfy the same order-zero symbol estimates. -/
theorem IsSymbolZero.congr {a b : V → F} (h : IsSymbolZero N A a) (hab : ∀ w, a w = b w) :
    IsSymbolZero N A b := by
  have : a = b := funext hab
  exact this ▸ h

/-- The Leibniz constants `Σ_i C(n,i) A_i B_{n−i}`. -/
def mulConst (A B : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * A i * B (n - i)

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
/-- **Leibniz**: products of symbols of order `0` are symbols of order `0`. -/
theorem IsSymbolZero.mul {a b : V → 𝔸} {B : ℕ → ℝ} (ha : IsSymbolZero N A a)
    (hb : IsSymbolZero N B b) : IsSymbolZero N (mulConst A B) (fun w => a w * b w) where
  contDiffOn := ha.contDiffOn.mul hb.contDiffOn
  bound := by
    intro n hn w hw
    have hL := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) ha.contDiffOn hb.contDiffOn
      uniqueDiffOn_punctured (mem_punctured hw) (n := n) (by exact_mod_cast hn)
    calc ‖w‖ ^ n * ‖iteratedFDerivWithin ℝ n (fun y => a y * b y) {0}ᶜ w‖
        ≤ ‖w‖ ^ n * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
            ‖iteratedFDerivWithin ℝ i a {0}ᶜ w‖ * ‖iteratedFDerivWithin ℝ (n - i) b {0}ᶜ w‖ := by
          gcongr
      _ = ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
            ((‖w‖ ^ i * ‖iteratedFDerivWithin ℝ i a {0}ᶜ w‖) *
              (‖w‖ ^ (n - i) * ‖iteratedFDerivWithin ℝ (n - i) b {0}ᶜ w‖)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi' : i ≤ n := Finset.mem_range_succ_iff.mp hi
          have : ‖w‖ ^ n = ‖w‖ ^ i * ‖w‖ ^ (n - i) := by
            rw [← pow_add, Nat.add_sub_cancel' hi']
          rw [this]; ring
      _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * A i * B (n - i) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' : i ≤ n := Finset.mem_range_succ_iff.mp hi
          have h1 := ha.bound i (hi'.trans hn) w hw
          have h2 := hb.bound (n - i) ((Nat.sub_le n i).trans hn) w hw
          have h12 := mul_le_mul h1 h2 (by positivity) (ha.nonneg (hi'.trans hn) hw)
          rw [mul_assoc ((n.choose i : ℝ)) (A i)]
          exact mul_le_mul_of_nonneg_left h12 (by positivity)

/-- A real symbol of order `0` is a complex one with the same constants. -/
theorem IsSymbolZero.ofReal {a : V → ℝ} (ha : IsSymbolZero N A a) :
    IsSymbolZero N A (fun w => ((a w : ℝ) : ℂ)) where
  contDiffOn := Complex.ofRealCLM.contDiff.comp_contDiffOn ha.contDiffOn
  bound := by
    intro j hj w hw
    have hfun : (fun w => ((a w : ℝ) : ℂ)) = Complex.ofRealLI ∘ a := rfl
    rw [hfun, Complex.ofRealLI.norm_iteratedFDerivWithin_comp_left
      (ha.contDiffOn.contDiffWithinAt (mem_punctured hw)) uniqueDiffOn_punctured
      (mem_punctured hw) (by exact_mod_cast hj)]
    exact ha.bound j hj w hw

/-- Subtracting a constant. -/
theorem IsSymbolZero.sub_const {a : V → F} (ha : IsSymbolZero N A a) (c : F) :
    IsSymbolZero N (fun j => A j + ‖c‖) (fun w => a w - c) where
  contDiffOn := ha.contDiffOn.sub contDiffOn_const
  bound := by
    intro j hj w hw
    have hfun : (fun w => a w - c) = a - fun _ => c := rfl
    rw [hfun, iteratedFDerivWithin_sub_apply
      ((ha.contDiffOn.contDiffWithinAt (mem_punctured hw)).of_le (by exact_mod_cast hj))
      contDiffWithinAt_const uniqueDiffOn_punctured (mem_punctured hw)]
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp only [pow_zero, one_mul]
      have h0 := ha.bound 0 (Nat.zero_le _) w hw
      simp only [pow_zero, one_mul, norm_iteratedFDerivWithin_zero] at h0
      calc ‖iteratedFDerivWithin ℝ 0 a {0}ᶜ w - iteratedFDerivWithin ℝ 0 (fun _ => c) {0}ᶜ w‖
          ≤ ‖iteratedFDerivWithin ℝ 0 a {0}ᶜ w‖ +
              ‖iteratedFDerivWithin ℝ 0 (fun _ => c) {0}ᶜ w‖ := norm_sub_le _ _
        _ ≤ A 0 + ‖c‖ := by
            rw [norm_iteratedFDerivWithin_zero, norm_iteratedFDerivWithin_zero]
            exact add_le_add h0 le_rfl
    · rw [iteratedFDerivWithin_const_of_ne hj0.ne' c, Pi.zero_apply, sub_zero]
      exact le_add_of_le_of_nonneg (ha.bound j hj w hw) (norm_nonneg c)

/-- Differences of symbols of order `0`. -/
theorem IsSymbolZero.sub {a b : V → F} {B : ℕ → ℝ} (ha : IsSymbolZero N A a)
    (hb : IsSymbolZero N B b) : IsSymbolZero N (fun j => A j + B j) (fun w => a w - b w) where
  contDiffOn := ha.contDiffOn.sub hb.contDiffOn
  bound := by
    intro j hj w hw
    have hfun : (fun w => a w - b w) = a - b := rfl
    rw [hfun, iteratedFDerivWithin_sub_apply
      ((ha.contDiffOn.contDiffWithinAt (mem_punctured hw)).of_le (by exact_mod_cast hj))
      ((hb.contDiffOn.contDiffWithinAt (mem_punctured hw)).of_le (by exact_mod_cast hj))
      uniqueDiffOn_punctured (mem_punctured hw)]
    calc ‖w‖ ^ j * ‖iteratedFDerivWithin ℝ j a {0}ᶜ w - iteratedFDerivWithin ℝ j b {0}ᶜ w‖
        ≤ ‖w‖ ^ j * (‖iteratedFDerivWithin ℝ j a {0}ᶜ w‖ +
            ‖iteratedFDerivWithin ℝ j b {0}ᶜ w‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
      _ = ‖w‖ ^ j * ‖iteratedFDerivWithin ℝ j a {0}ᶜ w‖ +
          ‖w‖ ^ j * ‖iteratedFDerivWithin ℝ j b {0}ᶜ w‖ := mul_add _ _ _
      _ ≤ A j + B j := add_le_add (ha.bound j hj w hw) (hb.bound j hj w hw)

variable [FiniteDimensional ℝ V]
/-- A function which is `C^N` away from the origin and homogeneous of degree `0` is a symbol of
order `0`. -/
theorem isSymbolZero_of_homogeneous {a : V → F} (N : ℕ) (ha : ContDiffOn ℝ N a {0}ᶜ)
    (hhom : ∀ t : ℝ, 0 < t → ∀ w : V, a (t • w) = a w) :
    ∃ A : ℕ → ℝ, IsSymbolZero N A a := by
  have hC : ∀ j : ℕ, ∃ C : ℝ, j ≤ N → ∀ θ ∈ Metric.sphere (0 : V) 1,
      ‖iteratedFDerivWithin ℝ j a {0}ᶜ θ‖ ≤ C := by
    intro j
    by_cases hj : j ≤ N
    · have hsub : Metric.sphere (0 : V) 1 ⊆ {0}ᶜ := fun θ hθ h0 => by
        rw [mem_sphere_zero_iff_norm] at hθ
        rw [h0, norm_zero] at hθ
        exact zero_ne_one hθ
      obtain ⟨C, hC⟩ := (isCompact_sphere (0 : V) 1).exists_bound_of_continuousOn
        ((ha.continuousOn_iteratedFDerivWithin (by exact_mod_cast hj)
          uniqueDiffOn_punctured).mono hsub)
      exact ⟨C, fun _ => hC⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose C hC using hC
  refine ⟨C, ha, fun j hj w hw => ?_⟩
  have hw0 : 0 < ‖w‖ := norm_pos_iff.mpr hw
  set t : ℝ := ‖w‖⁻¹ with ht_def
  have ht : 0 < t := inv_pos.mpr hw0
  set g : V →L[ℝ] V := t • ContinuousLinearMap.id ℝ V with hg_def
  have hgapp : ∀ v, g v = t • v := fun v => by simp [hg_def]
  have hcomp : a = a ∘ g := by
    funext v
    simp only [Function.comp_apply, hgapp]
    exact (hhom t ht v).symm
  have hpre : g ⁻¹' ({0}ᶜ : Set V) = {0}ᶜ := by
    ext v
    simp [hgapp, ht.ne']
  have hθ : g w ∈ Metric.sphere (0 : V) 1 := by
    rw [mem_sphere_zero_iff_norm, hgapp, norm_smul, Real.norm_eq_abs, abs_of_pos ht, ht_def,
      inv_mul_cancel₀ hw0.ne']
  have hθ' : g w ∈ ({0}ᶜ : Set V) := by
    show g w ≠ 0
    rw [hgapp]
    exact smul_ne_zero ht.ne' hw
  have key := g.iteratedFDerivWithin_comp_right ha uniqueDiffOn_punctured
    (by rw [hpre]; exact uniqueDiffOn_punctured) hθ' (i := j) (by exact_mod_cast hj)
  rw [hpre, ← hcomp] at key
  rw [key]
  have hgnorm : ‖g‖ ≤ t := ContinuousLinearMap.opNorm_le_bound g ht.le fun v => by
    rw [hgapp, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  have h1 := hC j hj (g w) hθ
  have hCnn : 0 ≤ C j := le_trans (norm_nonneg _) h1
  calc ‖w‖ ^ j * ‖(iteratedFDerivWithin ℝ j a {0}ᶜ (g w)).compContinuousLinearMap fun _ => g‖
      ≤ ‖w‖ ^ j * (‖iteratedFDerivWithin ℝ j a {0}ᶜ (g w)‖ * ∏ _i : Fin j, ‖g‖) := by
        gcongr
        exact ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖w‖ ^ j * (C j * t ^ j) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact mul_le_mul h1 (pow_le_pow_left₀ (norm_nonneg _) hgnorm j) (by positivity) hCnn
    _ = C j := by
        rw [ht_def, inv_pow, mul_comm (C j), ← mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero _ hw0.ne'), one_mul]

/-- **Dilation families.** If `f` is `C^N` away from `0`, bounded by `M`, equal to `c₁` on
`{0 < ‖w‖ < r₁}` and to `c₂` on `{r₂ < ‖w‖}`, then `w ↦ f(tw)` is a symbol of order `0` with
constants independent of `t > 0`. -/
theorem exists_isSymbolZero_dilation {f : V → F} (N : ℕ) (hf : ContDiffOn ℝ N f {0}ᶜ)
    {M : ℝ} (hM : ∀ w, ‖f w‖ ≤ M) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) {c₁ c₂ : F}
    (hlow : ∀ w : V, w ≠ 0 → ‖w‖ < r₁ → f w = c₁) (hhigh : ∀ w : V, r₂ < ‖w‖ → f w = c₂) :
    ∃ A : ℕ → ℝ, ∀ t : ℝ, 0 < t → IsSymbolZero N A (fun w => f (t • w)) := by
  set K : Set V := {w | r₁ ≤ ‖w‖ ∧ ‖w‖ ≤ r₂} with hK_def
  have hK : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    · exact (Metric.isBounded_closedBall (x := (0 : V)) (r := r₂)).subset fun w hw => by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hw.2
  have hKs : K ⊆ {0}ᶜ := fun w hw h0 => by
    have := hw.1
    rw [h0, norm_zero] at this
    linarith
  have hC : ∀ j : ℕ, ∃ C : ℝ, j ≤ N → ∀ w ∈ K, ‖iteratedFDerivWithin ℝ j f {0}ᶜ w‖ ≤ C := by
    intro j
    by_cases hj : j ≤ N
    · obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
        ((hf.continuousOn_iteratedFDerivWithin (by exact_mod_cast hj)
          uniqueDiffOn_punctured).mono hKs)
      exact ⟨C, fun _ => hC⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose C hC using hC
  refine ⟨fun j => if j = 0 then M else r₂ ^ j * |C j|, fun t ht => ?_⟩
  set g : V →L[ℝ] V := t • ContinuousLinearMap.id ℝ V with hg_def
  have hgapp : ∀ v, g v = t • v := fun v => by simp [hg_def]
  have hpre : g ⁻¹' ({0}ᶜ : Set V) = {0}ᶜ := by
    ext v
    simp [hgapp, ht.ne']
  have hcomp : (fun w => f (t • w)) = f ∘ g := by
    funext v
    simp [hgapp]
  refine ⟨?_, ?_⟩
  · rw [hcomp]
    exact hf.comp g.contDiff.contDiffOn (fun v hv => by
      show g v ≠ 0
      rw [hgapp]
      exact smul_ne_zero ht.ne' (Set.mem_compl_singleton_iff.mp hv))
  · intro j hj w hw
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp only [if_true, pow_zero, one_mul, norm_iteratedFDerivWithin_zero]
      exact hM _
    · rw [if_neg hj0.ne']
      have hgw : g w ∈ ({0}ᶜ : Set V) := by
        show g w ≠ 0
        rw [hgapp]
        exact smul_ne_zero ht.ne' hw
      have key := g.iteratedFDerivWithin_comp_right hf uniqueDiffOn_punctured
        (by rw [hpre]; exact uniqueDiffOn_punctured) hgw (i := j) (by exact_mod_cast hj)
      rw [hpre] at key
      rw [hcomp, key]
      have hnorm : ‖g w‖ = t * ‖w‖ := by
        rw [hgapp, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      have hgnorm : ‖g‖ ≤ t := ContinuousLinearMap.opNorm_le_bound g ht.le fun v => by
        rw [hgapp, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      by_cases hmid : g w ∈ K
      · have h1 := hC j hj (g w) hmid
        have h1' : ‖iteratedFDerivWithin ℝ j f {0}ᶜ (g w)‖ ≤ |C j| := h1.trans (le_abs_self _)
        calc ‖w‖ ^ j * ‖(iteratedFDerivWithin ℝ j f {0}ᶜ (g w)).compContinuousLinearMap
              fun _ => g‖
            ≤ ‖w‖ ^ j * (‖iteratedFDerivWithin ℝ j f {0}ᶜ (g w)‖ * ∏ _i : Fin j, ‖g‖) := by
              gcongr
              exact ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
          _ ≤ ‖w‖ ^ j * (|C j| * t ^ j) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
              exact mul_le_mul h1' (pow_le_pow_left₀ (norm_nonneg _) hgnorm j) (by positivity)
                (abs_nonneg _)
          _ = (t * ‖w‖) ^ j * |C j| := by ring
          _ ≤ r₂ ^ j * |C j| := by
              have h2 : t * ‖w‖ ≤ r₂ := by rw [← hnorm]; exact hmid.2
              exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h2 j)
                (abs_nonneg _)
      · -- `f` is locally constant near `g w`, so the derivative vanishes
        have hzero : iteratedFDerivWithin ℝ j f {0}ᶜ (g w) = 0 := by
          have hmid' : ‖g w‖ < r₁ ∨ r₂ < ‖g w‖ := by
            by_contra hcon
            exact hmid ⟨le_of_not_gt fun h => hcon (Or.inl h), le_of_not_gt fun h => hcon (Or.inr h)⟩
          have hgw0 : g w ≠ 0 := hgw
          rcases hmid' with h | h
          · have hev : f =ᶠ[𝓝[({0}ᶜ : Set V)] (g w)] fun _ => c₁ := by
              have hopen : {v : V | ‖v‖ < r₁} ∈ 𝓝 (g w) :=
                (isOpen_lt continuous_norm continuous_const).mem_nhds h
              filter_upwards [nhdsWithin_le_nhds hopen, self_mem_nhdsWithin] with v hv hv0
              exact hlow v hv0 hv
            rw [hev.iteratedFDerivWithin_eq (hlow _ hgw0 h) j,
              iteratedFDerivWithin_const_of_ne hj0.ne']
            rfl
          · have hev : f =ᶠ[𝓝[({0}ᶜ : Set V)] (g w)] fun _ => c₂ := by
              have hopen : {v : V | r₂ < ‖v‖} ∈ 𝓝 (g w) :=
                (isOpen_lt continuous_const continuous_norm).mem_nhds h
              filter_upwards [nhdsWithin_le_nhds hopen] with v hv
              exact hhigh v hv
            rw [hev.iteratedFDerivWithin_eq (hhigh _ h) j,
              iteratedFDerivWithin_const_of_ne hj0.ne']
            rfl
        rw [hzero]
        have h0 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
          (0 : ContinuousMultilinearMap ℝ (fun _ : Fin j => V) F) (fun _ => g)
        rw [norm_zero, zero_mul] at h0
        have h0' : ‖(0 : ContinuousMultilinearMap ℝ (fun _ : Fin j => V) F).compContinuousLinearMap
            fun _ => g‖ = 0 := le_antisymm h0 (norm_nonneg _)
        rw [h0', mul_zero]
        exact mul_nonneg (pow_nonneg (by linarith) j) (abs_nonneg _)

omit [FiniteDimensional ℝ V] in
/-- Schwartz functions are symbols of order `0`, with the seminorms `‖w‖^j ‖D^j g‖ ≤ p_{j,j}(g)`
as constants. -/
theorem isSymbolZero_schwartz (g : SchwartzMap V F) (N : ℕ) :
    IsSymbolZero N (fun j => SchwartzMap.seminorm ℝ j j g) (g : V → F) where
  contDiffOn := (g.smooth N).contDiffOn
  bound := fun j _ w hw => by
    rw [iteratedFDerivWithin_of_isOpen j isOpen_compl_singleton (mem_punctured hw)]
    exact g.le_seminorm ℝ j j w

end General
section Cutoff
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
open AnnularCutoff
/-- `w ↦ η(‖w‖)` is `C^∞` away from the origin. -/
theorem contDiffOn_profile_norm {η : ℝ → ℝ} (hη : IsProfile η) :
    ContDiffOn ℝ ∞ (fun w : V => η ‖w‖) {0}ᶜ := fun w hw =>
  (hη.smooth.contDiffAt.comp w
    (contDiffAt_norm ℝ (Set.mem_compl_singleton_iff.mp hw))).contDiffWithinAt

/-- `w ↦ η(1/‖w‖)` is `C^∞` away from the origin. -/
theorem contDiffOn_profile_inv_norm {η : ℝ → ℝ} (hη : IsProfile η) :
    ContDiffOn ℝ ∞ (fun w : V => η (1 / ‖w‖)) {0}ᶜ := fun w hw => by
  have hw0 : w ≠ 0 := Set.mem_compl_singleton_iff.mp hw
  refine (hη.smooth.contDiffAt.comp w ?_).contDiffWithinAt
  exact (contDiffAt_const (c := (1 : ℝ))).div (contDiffAt_norm ℝ hw0) (norm_ne_zero_iff.mpr hw0)

/-- The dilation family `w ↦ η(t‖w‖)` (`= η(‖w‖/ε)` for `t = ε⁻¹`) is a symbol of order `0`
uniformly in `t > 0`. -/
theorem exists_isSymbolZero_profileLow {η : ℝ → ℝ} (hη : IsProfile η) (N : ℕ) :
    ∃ A : ℕ → ℝ, ∀ t : ℝ, 0 < t → IsSymbolZero N A (fun w : V => η (t * ‖w‖)) := by
  obtain ⟨B, -, hB⟩ := exists_bound hη
  obtain ⟨A, hA⟩ := exists_isSymbolZero_dilation (f := fun w : V => η ‖w‖) N
    ((contDiffOn_profile_norm hη).of_le (by exact_mod_cast (le_top : (N : ℕ∞) ≤ ⊤))) (M := B)
    (fun w => by rw [Real.norm_eq_abs]; exact hB _) (r₁ := 1 / 2) (r₂ := 1) (by norm_num)
    (by norm_num) (c₁ := 0) (c₂ := 1)
    (fun w _ hw => hη.eq_zero _ hw.le) (fun w hw => hη.eq_one _ hw.le)
  refine ⟨A, fun t ht => (hA t ht).congr fun w => ?_⟩
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos ht]

/-- The dilation family `w ↦ η(1/(t‖w‖))` is a symbol of order `0` uniformly in `t > 0`. -/
theorem exists_isSymbolZero_profileHigh {η : ℝ → ℝ} (hη : IsProfile η) (N : ℕ) :
    ∃ A : ℕ → ℝ, ∀ t : ℝ, 0 < t → IsSymbolZero N A (fun w : V => η (1 / (t * ‖w‖))) := by
  obtain ⟨B, -, hB⟩ := exists_bound hη
  obtain ⟨A, hA⟩ := exists_isSymbolZero_dilation (f := fun w : V => η (1 / ‖w‖)) N
    ((contDiffOn_profile_inv_norm hη).of_le (by exact_mod_cast (le_top : (N : ℕ∞) ≤ ⊤))) (M := B)
    (fun w => by rw [Real.norm_eq_abs]; exact hB _) (r₁ := 1) (r₂ := 2) (by norm_num) (by norm_num)
    (c₁ := 1) (c₂ := 0)
    (fun w hw0 hw => hη.eq_one _ (by
      rw [le_div_iff₀ (norm_pos_iff.mpr hw0), one_mul]; exact hw.le))
    (fun w hw => hη.eq_zero _ (by
      have : 0 < ‖w‖ := by linarith
      rw [div_le_iff₀ this]; linarith))
  refine ⟨A, fun t ht => (hA t ht).congr fun w => ?_⟩
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos ht]

/-- **The annular cutoffs `Ψ_ε` are symbols of order `0` uniformly in `ε > 0`.** -/
theorem exists_isSymbolZero_cutoff {η : ℝ → ℝ} (hη : IsProfile η) (N : ℕ) :
    ∃ A : ℕ → ℝ, ∀ ε : ℝ, 0 < ε → IsSymbolZero N A (cutoff η ε : V → ℝ) := by
  obtain ⟨A₁, hA₁⟩ := exists_isSymbolZero_profileLow (V := V) hη N
  obtain ⟨A₂, hA₂⟩ := exists_isSymbolZero_profileHigh (V := V) hη N
  refine ⟨mulConst A₁ A₂, fun ε hε => ((hA₁ ε⁻¹ (inv_pos.mpr hε)).mul (hA₂ ε hε)).congr
    fun w => ?_⟩
  simp only [cutoff, div_eq_inv_mul]

end Cutoff
end SymbolClassZero
end

end Library

/-! ### Kernel bounds for order-zero symbols

Ported from `PDE/HarmonicAnalysis/SymbolZeroKernelBounds.lean` (reference snapshot). -/

namespace Library
open RefRoot

open MeasureTheory Real Set Filter Topology SymbolClassZero AnnularCutoff Metric
open scoped FourierTransform ContDiff
noncomputable section
namespace SymbolZeroKernel
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
/-- `(n : ℕ∞ω) ≤ ∞` (`∞ = ((⊤ : ℕ∞) : ℕ∞ω)`). -/
theorem natCast_le_infty (n : ℕ) : ((n : ℕ) : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

/-- If `f` is integrable and `g` is integrable, then the inverse Fourier transform of `f + g`
equals `𝓕⁻ f + 𝓕⁻ g`. -/
theorem fourierInv_add {f g : V → E} (hf : Integrable f) (hg : Integrable g) :
    𝓕⁻ (f + g) = 𝓕⁻ f + 𝓕⁻ g :=
  VectorFourier.fourierIntegral_add Real.continuous_fourierChar
    (by exact (continuous_inner (𝕜 := ℝ) (E := V)).neg) hf hg

/-- The Fourier transform of `c • f` equals `c • 𝓕 f`. -/
theorem fourier_const_smul' (c : ℂ) (f : V → E) : 𝓕 (c • f) = c • 𝓕 f :=
  VectorFourier.fourierIntegral_const_smul _ _ _ _ _

/-- The inverse Fourier transform of `-f` equals `-𝓕⁻ f`. -/
theorem fourierInv_neg' (f : V → E) : 𝓕⁻ (-f) = -𝓕⁻ f := by
  ext w
  simp only [Pi.neg_apply, Real.fourierInv_eq, smul_neg, integral_neg]

/-- If `f` is integrable and `g` is integrable, then the inverse Fourier transform of `f - g`
equals `𝓕⁻ f - 𝓕⁻ g`. -/
theorem fourierInv_sub {f g : V → E} (hf : Integrable f) (hg : Integrable g) :
    𝓕⁻ (f - g) = 𝓕⁻ f - 𝓕⁻ g := by
  rw [sub_eq_add_neg, fourierInv_add hf hg.neg, fourierInv_neg', sub_eq_add_neg]

/-- If `f` is integrable and `fun v => ‖v‖ * ‖f v‖` is integrable, then `𝓕⁻ f` is differentiable.
-/
theorem differentiable_fourierInv {f : V → E} (hf : Integrable f)
    (hf' : Integrable fun v => ‖v‖ * ‖f v‖) : Differentiable ℝ (𝓕⁻ f) := by
  rw [Real.fourierInv_eq_fourier_comp_neg]
  refine Real.differentiable_fourier hf.comp_neg ?_
  have := hf'.comp_neg
  simpa only [norm_neg] using this

/-- If `f` is continuous and `f` has compact support, then `fun v => ‖v‖ ^ k * ‖f v‖` is
integrable. -/
theorem integrable_pow_mul_norm_of_hasCompactSupport {f : V → E} (hf : Continuous f)
    (hc : HasCompactSupport f) (k : ℕ) : Integrable fun v => ‖v‖ ^ k * ‖f v‖ :=
  Continuous.integrable_of_hasCompactSupport (by fun_prop)
    ((hc.comp_left norm_zero).mul_left (f := fun v : V => ‖v‖ ^ k))

/-- If `f` is continuous and `f` has compact support, then `𝓕⁻ f` is differentiable. -/
theorem differentiable_fourierInv_of_hasCompactSupport {f : V → E} (hf : Continuous f)
    (hc : HasCompactSupport f) : Differentiable ℝ (𝓕⁻ f) :=
  differentiable_fourierInv (hf.integrable_of_hasCompactSupport hc)
    (by simpa only [pow_one] using integrable_pow_mul_norm_of_hasCompactSupport hf hc 1)

/-- `fourierSMulRight (innerSL ℝ) f` is integrable for continuous compactly supported `f`. -/
theorem integrable_fourierSMulRight' {f : V → E} (hf : Continuous f) (hc : HasCompactSupport f) :
    Integrable fun v => VectorFourier.fourierSMulRight (innerSL ℝ) f v := by
  refine Integrable.mono'
    ((integrable_pow_mul_norm_of_hasCompactSupport hf hc 1).const_mul (2 * π * ‖innerSL ℝ (E := V)‖))
    hf.aestronglyMeasurable.fourierSMulRight (ae_of_all _ fun v => ?_)
  rw [pow_one]
  calc ‖VectorFourier.fourierSMulRight (innerSL ℝ) f v‖
      ≤ 2 * π * ‖innerSL ℝ (E := V)‖ * ‖v‖ * ‖f v‖ := VectorFourier.norm_fourierSMulRight_le _ _ _
    _ = 2 * π * ‖innerSL ℝ (E := V)‖ * (‖v‖ * ‖f v‖) := by ring

/-- `‖∇(𝓕⁻ f)(x)‖ ≤ ‖∇(𝓕 f)(−x)‖`. -/
theorem norm_fderiv_fourierInv_le {f : V → E} (hf : Differentiable ℝ (𝓕 f)) (x : V) :
    ‖fderiv ℝ (𝓕⁻ f) x‖ ≤ ‖fderiv ℝ (𝓕 f) (-x)‖ := by
  have h1 : 𝓕⁻ f = 𝓕 f ∘ fun y : V => -y := by
    funext y
    exact Real.fourierInv_eq_fourier_neg f y
  rw [h1]
  have hneg : HasFDerivAt (fun y : V => -y) (-ContinuousLinearMap.id ℝ V) x :=
    (hasFDerivAt_id x).neg
  rw [((hf (-x)).hasFDerivAt.comp x hneg).fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [norm_neg]
  exact mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le

/-- `iteratedFDeriv ℝ (n + 2) (L : V → G) x` vanishes. -/
theorem iteratedFDeriv_clm_add_two {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : V →L[ℝ] G) (n : ℕ) (x : V) : iteratedFDeriv ℝ (n + 2) (L : V → G) x = 0 := by
  induction n generalizing x with
  | zero =>
    have h1 : iteratedFDeriv ℝ 1 (L : V → G) =
        fun _ => (continuousMultilinearCurryFin1 ℝ V G).symm L := by
      funext y
      ext m
      rw [iteratedFDeriv_one_apply, L.fderiv]
      simp
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, h1, fderiv_fun_const,
      Pi.zero_apply, LinearIsometryEquiv.map_zero]
  | succ n ih =>
    have h2 : iteratedFDeriv ℝ (n + 2) (L : V → G) = fun _ => 0 := funext ih
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, h2, fderiv_fun_const,
      Pi.zero_apply, LinearIsometryEquiv.map_zero]

/-- Derivatives vanish where the function vanishes on a ball. -/
theorem iteratedFDeriv_eq_zero_of_ball {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : V → G} {w : V} {r : ℝ} (hr : 0 < r) (h : ∀ v ∈ ball w r, g v = 0) (N : ℕ) :
    iteratedFDeriv ℝ N g w = 0 := by
  have hev : g =ᶠ[𝓝 w] fun _ => 0 := by
    filter_upwards [ball_mem_nhds w hr] with v hv
    exact h v hv
  rw [(hev.iteratedFDeriv ℝ N).eq_of_nhds, iteratedFDeriv_fun_zero]
  rfl

/-- Integral of a nonnegative function supported in a closed ball and bounded a.e. there. -/
theorem integral_le_of_closedBall {g : V → ℝ} {R C : ℝ} (hg0 : ∀ w, 0 ≤ g w)
    (hg : ∀ᵐ w, w ∈ closedBall (0 : V) R → g w ≤ C) (hsupp : ∀ w : V, R < ‖w‖ → g w = 0) :
    ∫ w, g w ≤ C * volume.real (closedBall (0 : V) R) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall (0 : V) R) (f := g)
    fun w hw => hsupp w (by rwa [mem_closedBall, dist_zero_right, not_le] at hw)]
  have h := norm_setIntegral_le_of_norm_le_const_ae' (μ := volume) (s := closedBall (0 : V) R)
    (f := g) (C := C) measure_closedBall_lt_top
    (hg.mono fun w hw hw' => by rw [Real.norm_eq_abs, abs_of_nonneg (hg0 w)]; exact hw hw')
  rw [Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

/-- **Exterior decay integral**: if `‖w‖^{d+1} ‖g w‖ ≤ K` for `‖w‖ > s` and `g = 0` for
`‖w‖ ≤ s`, then `∫ ‖g‖ ≤ K σ / s`, `σ = |S^{d−1}|`. -/
theorem integral_norm_le_of_decay [Nontrivial V] {g : V → E} (hg : Integrable g) {K s : ℝ}
    (hs : 0 < s)
    (hdecay : ∀ w : V, s < ‖w‖ → ‖w‖ ^ (Module.finrank ℝ V + 1) * ‖g w‖ ≤ K)
    (hzero : ∀ w : V, ‖w‖ ≤ s → g w = 0) :
    ∫ w, ‖g w‖ ≤ K * ((volume : Measure V).toSphere.real univ * s⁻¹) := by
  have hSmeas : MeasurableSet {w : V | s < ‖w‖} := measurableSet_lt measurable_const measurable_norm
  have hβ : (-((Module.finrank ℝ V + 1 : ℕ) : ℝ)) < -(Module.finrank ℝ V : ℝ) := by
    push_cast; linarith
  have hmaj : ∀ w : V, ‖g w‖ ≤ {w : V | s < ‖w‖}.indicator
      (fun w => K * ‖w‖ ^ (-((Module.finrank ℝ V + 1 : ℕ) : ℝ))) w := by
    intro w
    by_cases hw : s < ‖w‖
    · rw [Set.indicator_of_mem (show w ∈ {w : V | s < ‖w‖} from hw)]
      have hw0 : 0 < ‖w‖ := hs.trans hw
      have hpos : 0 < ‖w‖ ^ (Module.finrank ℝ V + 1) := pow_pos hw0 _
      rw [Real.rpow_neg (norm_nonneg _), Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hpos]
      calc ‖g w‖ * ‖w‖ ^ (Module.finrank ℝ V + 1)
          = ‖w‖ ^ (Module.finrank ℝ V + 1) * ‖g w‖ := mul_comm _ _
        _ ≤ K := hdecay w hw
    · rw [Set.indicator_apply, if_neg (show w ∉ {w : V | s < ‖w‖} from hw),
        hzero w (not_lt.mp hw), norm_zero]
  have hint_maj : Integrable ({w : V | s < ‖w‖}.indicator
      fun w => K * ‖w‖ ^ (-((Module.finrank ℝ V + 1 : ℕ) : ℝ))) := by
    rw [integrable_indicator_iff hSmeas]
    exact (HomogeneousKernelAnnulus.integrableOn_rpow_norm_gtNorm hβ hs).const_mul _
  calc ∫ w, ‖g w‖
      ≤ ∫ w, {w : V | s < ‖w‖}.indicator
          (fun w => K * ‖w‖ ^ (-((Module.finrank ℝ V + 1 : ℕ) : ℝ))) w :=
        integral_mono hg.norm hint_maj hmaj
    _ = K * ∫ w in {w : V | s < ‖w‖}, ‖w‖ ^ (-((Module.finrank ℝ V + 1 : ℕ) : ℝ)) := by
        rw [integral_indicator hSmeas, integral_const_mul]
    _ = K * ((volume : Measure V).toSphere.real univ * s⁻¹) := by
        rw [HomogeneousKernelAnnulus.setIntegral_rpow_norm_gtNorm hβ hs]
        congr 2
        have h1 : (Module.finrank ℝ V : ℝ) + (-((Module.finrank ℝ V + 1 : ℕ) : ℝ)) = -1 := by
          push_cast; ring
        rw [h1, Real.rpow_neg_one, neg_div_neg_eq, div_one]

/-- `w ↦ η(t‖w‖)` is `C^∞` (it vanishes near the origin). -/
theorem contDiff_profile_mul_norm {η : ℝ → ℝ} (hη : IsProfile η) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞ (fun w : V => η (t * ‖w‖)) := by
  rw [contDiff_iff_contDiffAt]
  intro w
  rcases lt_or_ge ‖w‖ (1 / (2 * t)) with hw | hw
  · have hev : (fun v : V => η (t * ‖v‖)) =ᶠ[𝓝 w] fun _ => (0 : ℝ) := by
      have hball : ball w (1 / (2 * t) - ‖w‖) ∈ 𝓝 w := ball_mem_nhds w (by linarith)
      filter_upwards [hball] with v hv
      rw [mem_ball, dist_eq_norm] at hv
      have h1 : ‖v‖ ≤ 1 / (2 * t) := by
        calc ‖v‖ = ‖(v - w) + w‖ := by rw [sub_add_cancel]
          _ ≤ ‖v - w‖ + ‖w‖ := norm_add_le _ _
          _ ≤ 1 / (2 * t) := by linarith
      apply hη.eq_zero
      calc t * ‖v‖ ≤ t * (1 / (2 * t)) := by gcongr
        _ = 1 / 2 := by rw [mul_one_div, mul_comm 2 t, ← div_div, div_self ht.ne']
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev
  · have hw0 : w ≠ 0 := by
      intro h
      rw [h, norm_zero] at hw
      have : (0 : ℝ) < 1 / (2 * t) := by positivity
      linarith
    exact hη.smooth.contDiffAt.comp w (contDiffAt_const.mul (contDiffAt_norm ℝ hw0))

/-- The symbol constants of `w ↦ ⟪y,w⟫ · H(w)` of order `1`: `Σ_i C(N,i) M_{N−i}`. -/
def gradConst (M : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * M (N - i)

/-- Derivative bounds for the linear functional `w ↦ ⟪y, w⟫` (as a complex-valued map):
`‖w‖^i ‖D^i ⟪y,·⟫ (w)‖ ≤ ‖y‖ ‖w‖` for every `i`. -/
theorem pow_mul_norm_iteratedFDeriv_inner_le (y w : V) (i : ℕ) :
    ‖w‖ ^ i * ‖iteratedFDeriv ℝ i
      (fun v : V => ((inner ℝ y v : ℝ) : ℂ)) w‖ ≤ ‖y‖ * ‖w‖ := by
  set T : V →L[ℝ] ℂ := Complex.ofRealCLM.comp (innerSL ℝ y) with hT
  have hTapp : (fun v : V => ((inner ℝ y v : ℝ) : ℂ)) = T := by
    funext v; simp [hT]
  have hTnorm : ‖T‖ ≤ ‖y‖ := by
    refine ContinuousLinearMap.opNorm_le_bound T (norm_nonneg _) fun v => ?_
    rw [hT, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Complex.norm_real,
      innerSL_apply_apply, Real.norm_eq_abs]
    exact abs_real_inner_le_norm y v
  rw [hTapp]
  rcases i with _ | _ | n
  · rw [pow_zero, one_mul, norm_iteratedFDeriv_zero, hT, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, Complex.norm_real, innerSL_apply_apply, Real.norm_eq_abs]
    exact abs_real_inner_le_norm y w
  · rw [pow_one, norm_iteratedFDeriv_one, T.fderiv, mul_comm]
    exact mul_le_mul_of_nonneg_right hTnorm (norm_nonneg _)
  · rw [iteratedFDeriv_clm_add_two T n w, norm_zero, mul_zero]
    positivity

/-- **Gradient kernel bound.** For a profile `η` and symbol constants `A` there is
`C = C(d, A, η)` such that every smooth compactly supported symbol `a` of order `0` (up to order
`d+2`, constants `A`) has `‖x‖^{d+1} ‖∇(𝓕⁻ a)(x)‖ ≤ C` for all `x ≠ 0`. -/
theorem exists_norm_fderiv_fourierInv_le {η : ℝ → ℝ} (hη : IsProfile η) (A : ℕ → ℝ) :
    ∃ C : ℝ, ∀ a : V → ℂ, ContDiff ℝ ∞ a → HasCompactSupport a →
      IsSymbolZero (Module.finrank ℝ V + 2) A a →
      ∀ x : V, x ≠ 0 → ‖x‖ ^ (Module.finrank ℝ V + 1) * ‖fderiv ℝ (𝓕⁻ a) x‖ ≤ C := by
  obtain ⟨Aη, hAη⟩ := exists_isSymbolZero_profileLow (V := V) hη (Module.finrank ℝ V + 2)
  obtain ⟨B, -, hB⟩ := exists_bound hη
  refine ⟨2 * π * (A 0 * (1 + B) * volume.real (ball (0 : V) 1)) +
    2 * π * (4 * (volume : Measure V).toSphere.real univ *
      gradConst (mulConst A Aη) (Module.finrank ℝ V + 2)),
    fun a ha hac hsym x hx => ?_⟩
  haveI : Nontrivial V := nontrivial_of_ne x 0 hx
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  obtain ⟨φ, hφdef⟩ : ∃ φ : V → ℝ, φ = fun w => η (‖x‖ * ‖w‖) := ⟨_, rfl⟩
  have hφsym : IsSymbolZero (Module.finrank ℝ V + 2) Aη φ := hφdef ▸ hAη ‖x‖ hx0
  have hφsmooth : ContDiff ℝ ∞ φ := hφdef ▸ contDiff_profile_mul_norm hη hx0
  have hφzero : ∀ w : V, ‖x‖ * ‖w‖ ≤ 1 / 2 → φ w = 0 := fun w hw => by
    rw [hφdef]; exact hη.eq_zero _ hw
  have hφone : ∀ w : V, 1 ≤ ‖x‖ * ‖w‖ → φ w = 1 := fun w hw => by
    rw [hφdef]; exact hη.eq_one _ hw
  have hφbound : ∀ w : V, |φ w| ≤ B := fun w => by rw [hφdef]; exact hB _
  obtain ⟨L, hLdef⟩ : ∃ L : V → ℂ, L = fun w => a w * ((1 - φ w : ℝ) : ℂ) := ⟨_, rfl⟩
  obtain ⟨H, hHdef⟩ : ∃ H : V → ℂ, H = fun w => a w * ((φ w : ℝ) : ℂ) := ⟨_, rfl⟩
  have hsplit : a = L + H := by
    funext w
    rw [hLdef, hHdef, Pi.add_apply]
    push_cast
    ring
  have hLc : Continuous L := by
    rw [hLdef]
    exact ha.continuous.mul (Complex.continuous_ofReal.comp (continuous_const.sub
      hφsmooth.continuous))
  have hHc : Continuous H := by
    rw [hHdef]
    exact ha.continuous.mul (Complex.continuous_ofReal.comp hφsmooth.continuous)
  have hLs : HasCompactSupport L := by rw [hLdef]; exact hac.mul_right
  have hHs : HasCompactSupport H := by rw [hHdef]; exact hac.mul_right
  have hLint : Integrable L := hLc.integrable_of_hasCompactSupport hLs
  have hHint0 : Integrable H := hHc.integrable_of_hasCompactSupport hHs
  have hHmom : Integrable fun v => ‖v‖ * ‖H v‖ := by
    simpa only [pow_one] using integrable_pow_mul_norm_of_hasCompactSupport hHc hHs 1
  have hsumF : 𝓕⁻ a = fun y => 𝓕⁻ L y + 𝓕⁻ H y := by
    rw [hsplit, fourierInv_add hLint hHint0]; rfl
  have hfderiv : fderiv ℝ (𝓕⁻ a) x = fderiv ℝ (𝓕⁻ L) x + fderiv ℝ (𝓕⁻ H) x := by
    rw [hsumF]
    exact fderiv_add (differentiable_fourierInv_of_hasCompactSupport hLc hLs x)
      (differentiable_fourierInv_of_hasCompactSupport hHc hHs x)
  -- low frequencies
  have hA0 : ∀ w : V, w ≠ 0 → ‖a w‖ ≤ A 0 := fun w hw => by
    have := hsym.bound 0 (Nat.zero_le _) w hw
    simpa only [pow_zero, one_mul, norm_iteratedFDerivWithin_zero] using this
  have hae : ∀ᵐ w : V, w ≠ 0 := by
    have : ({0}ᶜ : Set V) ∈ ae (volume : Measure V) :=
      compl_mem_ae_iff.mpr (measure_singleton 0)
    filter_upwards [this] with w hw
    exact hw
  have hLbound : ∀ᵐ w : V, ‖L w‖ ≤ A 0 * (1 + B) := by
    filter_upwards [hae] with w hw
    rw [hLdef]
    simp only []
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |1 - φ w| ≤ 1 + B := by
      calc |1 - φ w| ≤ |1| + |φ w| := abs_sub _ _
        _ ≤ 1 + B := by rw [abs_one]; exact add_le_add le_rfl (hφbound w)
    exact mul_le_mul (hA0 w hw) h1 (abs_nonneg _) (le_trans (norm_nonneg _) (hA0 w hw))
  have hLsupp : ∀ w : V, ‖x‖⁻¹ < ‖w‖ → L w = 0 := fun w hw => by
    have h1 : 1 ≤ ‖x‖ * ‖w‖ := by
      calc (1 : ℝ) = ‖x‖ * ‖x‖⁻¹ := (mul_inv_cancel₀ hx0.ne').symm
        _ ≤ ‖x‖ * ‖w‖ := by gcongr
    rw [hLdef]
    simp only []
    rw [hφone w h1, sub_self, Complex.ofReal_zero, mul_zero]
  have hLow : ‖fderiv ℝ (𝓕⁻ L) x‖ ≤ 2 * π * ((‖x‖⁻¹ * (A 0 * (1 + B))) *
      (‖x‖⁻¹ ^ Module.finrank ℝ V * volume.real (ball (0 : V) 1))) := by
    rw [← norm_iteratedFDeriv_one]
    refine (FourierIteratedDerivBound.norm_iteratedFDeriv_fourierInv_le hLc.aestronglyMeasurable
      (fun k _ => integrable_pow_mul_norm_of_hasCompactSupport hLc hLs k) x).trans ?_
    rw [pow_one, ← Measure.addHaar_real_closedBall volume (0 : V) (inv_nonneg.mpr hx0.le)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simp only [pow_one]
    refine integral_le_of_closedBall (fun w => by positivity) ?_ ?_
    · filter_upwards [hLbound] with w hw hwball
      rw [mem_closedBall, dist_zero_right] at hwball
      exact mul_le_mul hwball hw (norm_nonneg _) (inv_nonneg.mpr hx0.le)
    · intro w hw
      rw [hLsupp w hw, norm_zero, mul_zero]
  -- high frequencies: reduce to the scalar symbols `⟪y,·⟫ H`
  have hHsym : IsSymbolZero (Module.finrank ℝ V + 2) (mulConst A Aη) H := by
    rw [hHdef]; exact hsym.mul hφsym.ofReal
  have hHsmooth : ContDiff ℝ ∞ H := by
    rw [hHdef]; exact ha.mul (Complex.ofRealCLM.contDiff.comp hφsmooth)
  set s : ℝ := 1 / (4 * ‖x‖) with hs_def
  have hs : 0 < s := by positivity
  have hs2 : ‖x‖ * (2 * s) = 1 / 2 := by
    rw [hs_def, mul_one_div, ← mul_div_assoc, div_eq_iff (by positivity)]
    ring
  have hHzero : ∀ v : V, ‖v‖ < 2 * s → H v = 0 := fun v hv => by
    have hφv : φ v = 0 := hφzero v (by
      have : ‖x‖ * ‖v‖ < ‖x‖ * (2 * s) := by gcongr
      linarith)
    rw [hHdef]
    simp only []
    rw [hφv, Complex.ofReal_zero, mul_zero]
  have hs_inv : s⁻¹ = 4 * ‖x‖ := by rw [hs_def, one_div, inv_inv]
  set σ : ℝ := (volume : Measure V).toSphere.real univ with hσ
  set M₁ : ℝ := gradConst (mulConst A Aη) (Module.finrank ℝ V + 2) with hM₁
  have hM₁nn : 0 ≤ M₁ := by
    rw [hM₁, gradConst]
    refine Finset.sum_nonneg fun i hi => ?_
    have hi' : i ≤ Module.finrank ℝ V + 2 := Finset.mem_range_succ_iff.mp hi
    exact mul_nonneg (by positivity) (hHsym.nonneg ((Nat.sub_le _ _).trans le_rfl) hx)
  -- the directional bound
  have hdir : ∀ y : V, ‖x‖ ^ (Module.finrank ℝ V + 1) *
      ‖𝓕 (fun v => ((inner ℝ y v : ℝ) : ℂ) * H v) (-x)‖ ≤ 4 * σ * M₁ * ‖y‖ := by
    intro y
    obtain ⟨G, hGdef⟩ : ∃ G : V → ℂ, G = fun v => ((inner ℝ y v : ℝ) : ℂ) * H v := ⟨_, rfl⟩
    have hℓsmooth : ContDiff ℝ ∞ (fun v : V => ((inner ℝ y v : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_const.inner ℝ contDiff_id)
    have hGsmooth : ContDiff ℝ ∞ G := by rw [hGdef]; exact hℓsmooth.mul hHsmooth
    have hGs : HasCompactSupport G := by rw [hGdef]; exact hHs.mul_left
    have hGint : ∀ j, Integrable (iteratedFDeriv ℝ j G) := fun j =>
      (hGsmooth.continuous_iteratedFDeriv (natCast_le_infty _))
        |>.integrable_of_hasCompactSupport (hGs.iteratedFDeriv j)
    have hGdecay := FourierDecayTopOrder.pow_mul_norm_fourier_le
      (N := Module.finrank ℝ V + 2)
      (hGsmooth.of_le (natCast_le_infty _))
      (fun j _ => hGint j) (-x)
    rw [norm_neg] at hGdecay
    -- Leibniz bound for `D^{d+2} G` away from the origin
    have hGpoint : ∀ w : V, s < ‖w‖ →
        ‖w‖ ^ (Module.finrank ℝ V + 1) * ‖iteratedFDeriv ℝ (Module.finrank ℝ V + 2) G w‖ ≤
          ‖y‖ * M₁ := by
      intro w hw
      have hw0 : 0 < ‖w‖ := hs.trans hw
      have hL := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := ∞) hℓsmooth hHsmooth w
        (n := Module.finrank ℝ V + 2)
        (natCast_le_infty _)
      have hmain : ‖w‖ ^ (Module.finrank ℝ V + 2) *
          ‖iteratedFDeriv ℝ (Module.finrank ℝ V + 2) G w‖ ≤ ‖y‖ * M₁ * ‖w‖ := by
        rw [hGdef]
        calc ‖w‖ ^ (Module.finrank ℝ V + 2) *
              ‖iteratedFDeriv ℝ (Module.finrank ℝ V + 2)
                (fun v => ((inner ℝ y v : ℝ) : ℂ) * H v) w‖
            ≤ ‖w‖ ^ (Module.finrank ℝ V + 2) *
              ∑ i ∈ Finset.range (Module.finrank ℝ V + 2 + 1),
                ((Module.finrank ℝ V + 2).choose i : ℝ) *
                  ‖iteratedFDeriv ℝ i (fun v : V => ((inner ℝ y v : ℝ) : ℂ)) w‖ *
                  ‖iteratedFDeriv ℝ (Module.finrank ℝ V + 2 - i) H w‖ :=
              mul_le_mul_of_nonneg_left hL (by positivity)
          _ = ∑ i ∈ Finset.range (Module.finrank ℝ V + 2 + 1),
                ((Module.finrank ℝ V + 2).choose i : ℝ) *
                  ((‖w‖ ^ i * ‖iteratedFDeriv ℝ i (fun v : V => ((inner ℝ y v : ℝ) : ℂ)) w‖) *
                  (‖w‖ ^ (Module.finrank ℝ V + 2 - i) *
                    ‖iteratedFDeriv ℝ (Module.finrank ℝ V + 2 - i) H w‖)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i hi => ?_
              have hi' : i ≤ Module.finrank ℝ V + 2 := Finset.mem_range_succ_iff.mp hi
              have : ‖w‖ ^ (Module.finrank ℝ V + 2) =
                  ‖w‖ ^ i * ‖w‖ ^ (Module.finrank ℝ V + 2 - i) := by
                rw [← pow_add, Nat.add_sub_cancel' hi']
              rw [this]; ring
          _ ≤ ∑ i ∈ Finset.range (Module.finrank ℝ V + 2 + 1),
                ((Module.finrank ℝ V + 2).choose i : ℝ) *
                  ((‖y‖ * ‖w‖) * mulConst A Aη (Module.finrank ℝ V + 2 - i)) := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hi' : i ≤ Module.finrank ℝ V + 2 := Finset.mem_range_succ_iff.mp hi
              have h1 := pow_mul_norm_iteratedFDeriv_inner_le y w i
              have h2 := hHsym.norm_iteratedFDeriv_le (j := Module.finrank ℝ V + 2 - i)
                (Nat.sub_le _ _) (w := w) (norm_pos_iff.mp hw0)
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul h1 h2 (by positivity) (by positivity)) (by positivity)
          _ = ‖y‖ * M₁ * ‖w‖ := by
              rw [hM₁, gradConst, Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              ring
      have h' : (‖w‖ ^ (Module.finrank ℝ V + 1) *
          ‖iteratedFDeriv ℝ (Module.finrank ℝ V + 2) G w‖) * ‖w‖ ≤ (‖y‖ * M₁) * ‖w‖ := by
        calc (‖w‖ ^ (Module.finrank ℝ V + 1) *
              ‖iteratedFDeriv ℝ (Module.finrank ℝ V + 2) G w‖) * ‖w‖
            = ‖w‖ ^ (Module.finrank ℝ V + 2) *
              ‖iteratedFDeriv ℝ (Module.finrank ℝ V + 2) G w‖ := by ring
          _ ≤ ‖y‖ * M₁ * ‖w‖ := hmain
      exact le_of_mul_le_mul_right h' hw0
    have hGzero : ∀ w : V, ‖w‖ ≤ s → iteratedFDeriv ℝ (Module.finrank ℝ V + 2) G w = 0 := by
      intro w hw
      refine iteratedFDeriv_eq_zero_of_ball hs (fun v hv => ?_) _
      rw [mem_ball, dist_eq_norm] at hv
      have hv' : ‖v‖ < 2 * s := by
        calc ‖v‖ = ‖(v - w) + w‖ := by rw [sub_add_cancel]
          _ ≤ ‖v - w‖ + ‖w‖ := norm_add_le _ _
          _ < 2 * s := by linarith
      rw [hGdef]
      simp only []
      rw [hHzero v hv', mul_zero]
    have hGintegral := integral_norm_le_of_decay (hGint _) hs hGpoint hGzero
    have h := hGdecay.trans hGintegral
    rw [hs_inv] at h
    have hpow : (2 * π) ^ (Module.finrank ℝ V + 2) *
        ‖x‖ ^ (Module.finrank ℝ V + 2) * ‖𝓕 G (-x)‖ ≥
        ‖x‖ ^ (Module.finrank ℝ V + 1) * ‖𝓕 G (-x)‖ * ‖x‖ := by
      have h1 : (1 : ℝ) ≤ (2 * π) ^ (Module.finrank ℝ V + 2) :=
        one_le_pow₀ (by linarith [Real.two_le_pi])
      calc ‖x‖ ^ (Module.finrank ℝ V + 1) * ‖𝓕 G (-x)‖ * ‖x‖
          = 1 * (‖x‖ ^ (Module.finrank ℝ V + 2) * ‖𝓕 G (-x)‖) := by ring
        _ ≤ (2 * π) ^ (Module.finrank ℝ V + 2) * (‖x‖ ^ (Module.finrank ℝ V + 2) * ‖𝓕 G (-x)‖) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = _ := by ring
    have h' : ‖x‖ ^ (Module.finrank ℝ V + 1) * ‖𝓕 G (-x)‖ * ‖x‖ ≤ (4 * σ * M₁ * ‖y‖) * ‖x‖ := by
      calc ‖x‖ ^ (Module.finrank ℝ V + 1) * ‖𝓕 G (-x)‖ * ‖x‖
          ≤ (2 * π) ^ (Module.finrank ℝ V + 2) * ‖x‖ ^ (Module.finrank ℝ V + 2) * ‖𝓕 G (-x)‖ :=
            hpow
        _ ≤ ‖y‖ * M₁ * (σ * (4 * ‖x‖)) := h
        _ = (4 * σ * M₁ * ‖y‖) * ‖x‖ := by ring
    rw [hGdef] at h'
    exact le_of_mul_le_mul_right h' hx0
  -- assemble the operator-norm bound for `∇(𝓕⁻ H)(x)`
  have hHdiff : Differentiable ℝ (𝓕 H) := Real.differentiable_fourier hHint0 hHmom
  have hHigh : ‖x‖ ^ (Module.finrank ℝ V + 1) * ‖fderiv ℝ (𝓕⁻ H) x‖ ≤ 2 * π * (4 * σ * M₁) := by
    have hpos : 0 < ‖x‖ ^ (Module.finrank ℝ V + 1) := pow_pos hx0 _
    have hbound : ‖fderiv ℝ (𝓕 H) (-x)‖ ≤
        2 * π * (4 * σ * M₁) / ‖x‖ ^ (Module.finrank ℝ V + 1) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
      rw [Real.fderiv_fourier hHint0 hHmom,
        Real.fourier_continuousLinearMap_apply (integrable_fourierSMulRight' hHc hHs)]
      have heq : (fun v => VectorFourier.fourierSMulRight (innerSL ℝ) H v y) =
          (-(2 * π * Complex.I)) • fun v => ((inner ℝ y v : ℝ) : ℂ) * H v := by
        funext v
        rw [VectorFourier.fourierSMulRight_apply, Pi.smul_apply, innerSL_apply_apply,
          real_inner_comm, Complex.real_smul]
      rw [heq, fourier_const_smul', Pi.smul_apply, norm_smul, norm_neg,
        div_mul_eq_mul_div, le_div_iff₀ hpos]
      have h2pi : ‖(2 * π * Complex.I : ℂ)‖ = 2 * π := by simp [abs_of_pos Real.pi_pos]
      rw [h2pi]
      have := hdir y
      calc 2 * π * ‖𝓕 (fun v => ((inner ℝ y v : ℝ) : ℂ) * H v) (-x)‖ *
            ‖x‖ ^ (Module.finrank ℝ V + 1)
          = 2 * π * (‖x‖ ^ (Module.finrank ℝ V + 1) *
              ‖𝓕 (fun v => ((inner ℝ y v : ℝ) : ℂ) * H v) (-x)‖) := by ring
        _ ≤ 2 * π * (4 * σ * M₁ * ‖y‖) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = 2 * π * (4 * σ * M₁) * ‖y‖ := by ring
    calc ‖x‖ ^ (Module.finrank ℝ V + 1) * ‖fderiv ℝ (𝓕⁻ H) x‖
        ≤ ‖x‖ ^ (Module.finrank ℝ V + 1) * ‖fderiv ℝ (𝓕 H) (-x)‖ :=
          mul_le_mul_of_nonneg_left (norm_fderiv_fourierInv_le hHdiff x) (by positivity)
      _ ≤ ‖x‖ ^ (Module.finrank ℝ V + 1) *
          (2 * π * (4 * σ * M₁) / ‖x‖ ^ (Module.finrank ℝ V + 1)) :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = 2 * π * (4 * σ * M₁) := by field_simp
  -- conclusion
  have hne : ‖x‖ ^ (Module.finrank ℝ V + 1) ≠ 0 := pow_ne_zero _ hx0.ne'
  calc ‖x‖ ^ (Module.finrank ℝ V + 1) * ‖fderiv ℝ (𝓕⁻ a) x‖
      = ‖x‖ ^ (Module.finrank ℝ V + 1) * ‖fderiv ℝ (𝓕⁻ L) x + fderiv ℝ (𝓕⁻ H) x‖ := by
        rw [hfderiv]
    _ ≤ ‖x‖ ^ (Module.finrank ℝ V + 1) * (‖fderiv ℝ (𝓕⁻ L) x‖ + ‖fderiv ℝ (𝓕⁻ H) x‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ = ‖x‖ ^ (Module.finrank ℝ V + 1) * ‖fderiv ℝ (𝓕⁻ L) x‖ +
        ‖x‖ ^ (Module.finrank ℝ V + 1) * ‖fderiv ℝ (𝓕⁻ H) x‖ := mul_add _ _ _
    _ ≤ 2 * π * (A 0 * (1 + B) * volume.real (ball (0 : V) 1)) + 2 * π * (4 * σ * M₁) := by
        refine add_le_add ?_ hHigh
        calc ‖x‖ ^ (Module.finrank ℝ V + 1) * ‖fderiv ℝ (𝓕⁻ L) x‖
            ≤ ‖x‖ ^ (Module.finrank ℝ V + 1) * (2 * π * ((‖x‖⁻¹ * (A 0 * (1 + B))) *
                (‖x‖⁻¹ ^ Module.finrank ℝ V * volume.real (ball (0 : V) 1)))) :=
              mul_le_mul_of_nonneg_left hLow (by positivity)
          _ = (‖x‖ ^ (Module.finrank ℝ V + 1) * (‖x‖ ^ (Module.finrank ℝ V + 1))⁻¹) *
              (2 * π * (A 0 * (1 + B) * volume.real (ball (0 : V) 1))) := by
              rw [inv_pow, pow_succ, mul_inv]; ring
          _ = 2 * π * (A 0 * (1 + B) * volume.real (ball (0 : V) 1)) := by
              rw [mul_inv_cancel₀ hne, one_mul]

end SymbolZeroKernel
end

end Library

/-! ### Fourier cutoffs as approximate identities

Ported from `PDE/HarmonicAnalysis/FourierCutoffApproxIdentity.lean` (reference snapshot). -/

namespace Library
open RefRoot

open MeasureTheory Real Set Filter Topology SymbolClassZero AnnularCutoff SymbolZeroKernel Metric
  SchwartzMap
open scoped FourierTransform ContDiff ENNReal SchwartzMap
noncomputable section
namespace FourierCutoffApproxIdentity
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
/-- **Dominated convergence in `L^p`, `1 < p < ∞`**: if `‖F_i x‖ ≤ M` and `‖x‖^d ‖F_i x‖ ≤ M`
eventually (uniformly in `x`) and `F_i x → 0` pointwise, then `‖F_i‖_{L^p} → 0` (`d = dim V ≥ 1`). -/
theorem tendsto_eLpNorm_zero_of_decay [Nontrivial V] {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {F : ι → V → ℂ} {p : ℝ≥0∞} (hp : 1 < p) (hp' : p ≠ ⊤)
    (hmeas : ∀ᶠ i in l, AEStronglyMeasurable (F i) volume) {M : ℝ}
    (hbound : ∀ᶠ i in l, ∀ x, ‖F i x‖ ≤ M ∧ ‖x‖ ^ Module.finrank ℝ V * ‖F i x‖ ≤ M)
    (hlim : ∀ x, Tendsto (fun i => F i x) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (F i) p volume) l (𝓝 0) := by
  have hd1 : 1 ≤ Module.finrank ℝ V := Module.finrank_pos
  set q : ℝ := p.toReal with hq
  have hq1 : 1 < q := by
    have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp').mpr hp
    simpa using this
  have hq0 : 0 < q := by linarith
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  -- the real dominating function
  set M' : ℝ := 2 ^ Module.finrank ℝ V * max M 0 with hM'
  have hM'nn : 0 ≤ M' := by positivity
  have hdom : ∀ᶠ i in l, ∀ x, ‖F i x‖ ≤ M' / (1 + ‖x‖) ^ Module.finrank ℝ V := by
    filter_upwards [hbound] with i hi x
    obtain ⟨h1, h2⟩ := hi x
    have hMnn : M ≤ max M 0 := le_max_left _ _
    have hpos : 0 < (1 + ‖x‖) ^ Module.finrank ℝ V := by positivity
    rw [le_div_iff₀ hpos]
    rcases le_or_gt ‖x‖ 1 with hx | hx
    · have : (1 + ‖x‖) ^ Module.finrank ℝ V ≤ 2 ^ Module.finrank ℝ V :=
        pow_le_pow_left₀ (by positivity) (by linarith) _
      calc ‖F i x‖ * (1 + ‖x‖) ^ Module.finrank ℝ V ≤ max M 0 * 2 ^ Module.finrank ℝ V :=
            mul_le_mul (h1.trans hMnn) this (by positivity) (le_max_right _ _)
        _ = M' := by rw [hM']; ring
    · have : (1 + ‖x‖) ^ Module.finrank ℝ V ≤
          2 ^ Module.finrank ℝ V * ‖x‖ ^ Module.finrank ℝ V := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (by linarith) _
      calc ‖F i x‖ * (1 + ‖x‖) ^ Module.finrank ℝ V
          ≤ ‖F i x‖ * (2 ^ Module.finrank ℝ V * ‖x‖ ^ Module.finrank ℝ V) :=
            mul_le_mul_of_nonneg_left this (norm_nonneg _)
        _ = 2 ^ Module.finrank ℝ V * (‖x‖ ^ Module.finrank ℝ V * ‖F i x‖) := by ring
        _ ≤ 2 ^ Module.finrank ℝ V * max M 0 :=
            mul_le_mul_of_nonneg_left (h2.trans hMnn) (by positivity)
  -- the `ℝ≥0∞`-valued dominating function `bound x = M'^q (1 + ‖x‖)^{-dq}`
  set bound : V → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (M' ^ q * (1 + ‖x‖) ^ (-((Module.finrank ℝ V : ℝ) * q))) with hbound_def
  have hbound_eq : ∀ x, ENNReal.ofReal (M' / (1 + ‖x‖) ^ Module.finrank ℝ V) ^ q = bound x := by
    intro x
    have h1 : (0 : ℝ) ≤ (1 + ‖x‖) ^ Module.finrank ℝ V := by positivity
    rw [hbound_def]
    show ENNReal.ofReal (M' / (1 + ‖x‖) ^ Module.finrank ℝ V) ^ q =
      ENNReal.ofReal (M' ^ q * (1 + ‖x‖) ^ (-((Module.finrank ℝ V : ℝ) * q)))
    rw [ENNReal.ofReal_rpow_of_nonneg (div_nonneg hM'nn h1) hq0.le,
      Real.div_rpow hM'nn h1, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      Real.rpow_neg (by positivity), div_eq_mul_inv]
  have hfin : ∫⁻ x, bound x ≠ ⊤ := by
    have hr : (Module.finrank ℝ V : ℝ) < (Module.finrank ℝ V : ℝ) * q := by
      have : (1 : ℝ) ≤ Module.finrank ℝ V := by exact_mod_cast hd1
      nlinarith
    have hfin' := finite_integral_one_add_norm (E := V) (μ := volume) hr
    have hfun : bound = fun x => ENNReal.ofReal (M' ^ q) *
        ENNReal.ofReal ((1 + ‖x‖) ^ (-((Module.finrank ℝ V : ℝ) * q))) :=
      funext fun x => ENNReal.ofReal_mul (by positivity)
    rw [hfun, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin'.ne
  -- dominated convergence for `∫⁻ ‖F i‖ₑ^q`
  have hL : Tendsto (fun i => ∫⁻ x, ‖F i x‖ₑ ^ q) l (𝓝 0) := by
    have := tendsto_lintegral_filter_of_dominated_convergence' (μ := volume)
      (F := fun i x => ‖F i x‖ₑ ^ q) (f := fun _ => 0) bound
      (hmeas.mono fun i hi => hi.enorm.pow_const q)
      (hdom.mono fun i hi => ae_of_all _ fun x => by
        rw [← hbound_eq x, ← ofReal_norm_eq_enorm]
        exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hi x)) hq0.le)
      hfin
      (ae_of_all _ fun x => by
        have h := ((ENNReal.continuous_rpow_const (y := q)).comp
          (continuous_enorm (E := ℂ))).tendsto (0 : ℂ)
        have h' := h.comp (hlim x)
        simp only [Function.comp_apply, enorm_zero, ENNReal.zero_rpow_of_pos hq0] at h'
        exact h')
    simpa using this
  -- conclude: `eLpNorm = (∫⁻ ‖F‖ₑ^q)^(1/q)`
  have hcont := (ENNReal.continuous_rpow_const (y := 1 / q)).tendsto 0
  have := hcont.comp hL
  rw [ENNReal.zero_rpow_of_pos (by positivity)] at this
  refine this.congr' (hmeas.mono fun i hi => ?_)
  simp only [Function.comp_apply, eLpNorm_eq_eLpNorm' hp0 hp' hi, eLpNorm', hq]

/-- If `f` is integrable, then the inverse Fourier transform of `f` is continuous. -/
theorem continuous_fourierInv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : V → E}
    (hf : Integrable f) : Continuous (𝓕⁻ f) := by
  rw [Real.fourierInv_eq_fourier_comp_neg]
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (by exact continuous_inner (𝕜 := ℝ) (E := V)) hf.comp_neg

/-- If `‖D^i ψ‖ ≤ C i` everywhere (`i ≤ N`) and `G` is Schwartz, then `D^N(ψ G)` is integrable with
`∫ ‖D^N(ψ G)‖ ≤ Σ_i C(N,i) C_i ∫ ‖D^{N−i} G‖`. -/
theorem integrable_and_integral_norm_iteratedFDeriv_mul_le {ψ : V → ℂ} (hψ : ContDiff ℝ ∞ ψ)
    {C : ℕ → ℝ} {N : ℕ} (hC : ∀ i, i ≤ N → ∀ w, ‖iteratedFDeriv ℝ i ψ w‖ ≤ C i) (G : 𝓢(V, ℂ)) :
    Integrable (iteratedFDeriv ℝ N fun w => ψ w * G w) ∧
    ∫ w, ‖iteratedFDeriv ℝ N (fun w => ψ w * G w) w‖ ≤
      ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * C i *
        ∫ w, ‖iteratedFDeriv ℝ (N - i) (G : V → ℂ) w‖ := by
  set m : V → ℝ := fun w => ∑ i ∈ Finset.range (N + 1),
    (N.choose i : ℝ) * C i * ‖iteratedFDeriv ℝ (N - i) (G : V → ℂ) w‖ with hm
  have hpt : ∀ w, ‖iteratedFDeriv ℝ N (fun w => ψ w * G w) w‖ ≤ m w := by
    intro w
    refine (norm_iteratedFDeriv_mul_le (𝕜 := ℝ) hψ (G.smooth ⊤) w
      (natCast_le_infty N)).trans ?_
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' : i ≤ N := Finset.mem_range_succ_iff.mp hi
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact mul_le_mul_of_nonneg_right (hC i hi' w) (norm_nonneg _)
  have hmint : Integrable m := by
    rw [hm]
    refine integrable_finsetSum _ fun i _ => ?_
    exact (FourierL1Kernel.integrable_norm_iteratedFDeriv G (N - i)).const_mul _
  have hcont : Continuous (iteratedFDeriv ℝ N fun w => ψ w * G w) :=
    (hψ.mul (G.smooth ⊤)).continuous_iteratedFDeriv (natCast_le_infty N)
  have hint : Integrable (iteratedFDeriv ℝ N fun w => ψ w * G w) :=
    Integrable.mono' hmint hcont.aestronglyMeasurable (ae_of_all _ hpt)
  refine ⟨hint, ?_⟩
  calc ∫ w, ‖iteratedFDeriv ℝ N (fun w => ψ w * G w) w‖ ≤ ∫ w, m w :=
        integral_mono hint.norm hmint hpt
    _ = _ := by
        rw [hm, integral_finsetSum _ fun i _ =>
          (FourierL1Kernel.integrable_norm_iteratedFDeriv G (N - i)).const_mul _]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_const_mul]

/-- A symbol of order `0` vanishing on the unit ball has all its derivatives bounded by its
symbol constants, everywhere. -/
theorem norm_iteratedFDeriv_le_of_isSymbolZero_of_ball {ψ : V → ℂ} {N : ℕ} {A : ℕ → ℝ}
    (hψ : IsSymbolZero N A ψ) (hzero : ∀ w : V, ‖w‖ < 1 → ψ w = 0) {i : ℕ} (hi : i ≤ N) (w : V) :
    ‖iteratedFDeriv ℝ i ψ w‖ ≤ max (A i) 0 := by
  rcases lt_or_ge ‖w‖ 1 with hw | hw
  · have : iteratedFDeriv ℝ i ψ w = 0 := by
      refine iteratedFDeriv_eq_zero_of_ball (r := 1 - ‖w‖) (by linarith) (fun v hv => ?_) i
      rw [mem_ball, dist_eq_norm] at hv
      refine hzero v ?_
      calc ‖v‖ = ‖(v - w) + w‖ := by rw [sub_add_cancel]
        _ ≤ ‖v - w‖ + ‖w‖ := norm_add_le _ _
        _ < 1 := by linarith
    rw [this, norm_zero]
    exact le_max_right _ _
  · have hw0 : w ≠ 0 := by
      intro h; rw [h, norm_zero] at hw; linarith
    calc ‖iteratedFDeriv ℝ i ψ w‖ ≤ ‖w‖ ^ i * ‖iteratedFDeriv ℝ i ψ w‖ :=
          le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hw)
      _ ≤ A i := hψ.norm_iteratedFDeriv_le hi hw0
      _ ≤ max (A i) 0 := le_max_left _ _

section Pieces
variable {η : ℝ → ℝ} (hη : IsProfile η)
include hη
/-- `w ↦ η(‖w‖/ε)` is a symbol of order `0` uniformly in `ε > 0`. -/
theorem exists_isSymbolZero_profileDiv (N : ℕ) :
    ∃ A : ℕ → ℝ, ∀ ε : ℝ, 0 < ε → IsSymbolZero N A (fun w : V => η (‖w‖ / ε)) := by
  obtain ⟨A, hA⟩ := exists_isSymbolZero_profileLow (V := V) hη N
  exact ⟨A, fun ε hε => (hA ε⁻¹ (inv_pos.mpr hε)).congr fun w => by rw [div_eq_inv_mul]⟩

/-- If `0 < ε`, then `(fun w : V => η (‖w‖ / ε))` is smooth. -/
theorem contDiff_profileDiv {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (fun w : V => η (‖w‖ / ε)) := by
  have hfun : (fun w : V => η (‖w‖ / ε)) = fun w => η (ε⁻¹ * ‖w‖) := by
    funext w; rw [div_eq_inv_mul]
  rw [hfun]
  exact contDiff_profile_mul_norm hη (inv_pos.mpr hε)

/-- `Ψ_ε − η(‖·‖/ε)` vanishes on the unit ball when `ε ≤ 1`. -/
theorem cutoff_sub_profileDiv_eq_zero {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {w : V} (hw : ‖w‖ < 1) :
    cutoff η ε w - η (‖w‖ / ε) = 0 := by
  rcases eq_or_ne w 0 with rfl | hw0
  · rw [cutoff_eq_zero_of_le hη hε (by rw [norm_zero]; positivity), norm_zero, zero_div,
      hη.eq_zero 0 (by norm_num), sub_zero]
  · have hw0' : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have h2 : η (1 / (ε * ‖w‖)) = 1 := by
      refine hη.eq_one _ ?_
      rw [le_div_iff₀ (by positivity), one_mul]
      calc ε * ‖w‖ ≤ 1 * 1 := mul_le_mul hε1 hw.le (norm_nonneg _) zero_le_one
        _ = 1 := mul_one 1
    unfold cutoff
    rw [h2, mul_one, sub_self]

/-- `Ψ_ε − η(‖·‖/ε)` vanishes at `w ≠ 0` once `ε ≤ ‖w‖⁻¹`. -/
theorem cutoff_sub_profileDiv_eq_zero_of_le {ε : ℝ} (hε : 0 < ε) {w : V} (hw0 : w ≠ 0)
    (hw : ε ≤ ‖w‖⁻¹) : cutoff η ε w - η (‖w‖ / ε) = 0 := by
  have hw0' : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have h2 : η (1 / (ε * ‖w‖)) = 1 := by
    refine hη.eq_one _ ?_
    rw [le_div_iff₀ (by positivity), one_mul]
    calc ε * ‖w‖ ≤ ‖w‖⁻¹ * ‖w‖ := mul_le_mul_of_nonneg_right hw (norm_nonneg _)
      _ = 1 := inv_mul_cancel₀ hw0'.ne'
  unfold cutoff
  rw [h2, mul_one, sub_self]

/-- `η(‖w‖/ε) − 1 = 0` once `ε ≤ ‖w‖`. -/
theorem profileDiv_sub_one_eq_zero {ε : ℝ} (hε : 0 < ε) {w : V} (hw : ε ≤ ‖w‖) :
    η (‖w‖ / ε) - 1 = 0 := by
  rw [hη.eq_one _ (by rw [le_div_iff₀ hε, one_mul]; exact hw), sub_self]

end Pieces
/-- If `‖u_ε w‖ ≤ K ‖G w‖` with `G` integrable and `u_ε w → 0` for a.e. `w` along `𝓝[>] 0`,
then `∫ ‖u_ε‖ → 0`. -/
theorem tendsto_integral_norm_zero {u : ℝ → V → ℂ} {G : V → ℂ} (hG : Integrable G) {K : ℝ}
    (hmeas : ∀ ε, 0 < ε → AEStronglyMeasurable (u ε) volume)
    (hbound : ∀ ε, 0 < ε → ∀ w, ‖u ε w‖ ≤ K * ‖G w‖)
    (hlim : ∀ᵐ w, Tendsto (fun ε => u ε w) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun ε => ∫ w, ‖u ε w‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ := volume) (l := 𝓝[>] (0 : ℝ))
    (F := fun ε w => ‖u ε w‖) (f := fun _ => (0 : ℝ)) (fun w => K * ‖G w‖)
    (eventually_nhdsWithin_of_forall fun ε hε => (hmeas ε hε).norm)
    (eventually_nhdsWithin_of_forall fun ε hε => ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hbound ε hε w)
    (hG.norm.const_mul K)
    (hlim.mono fun w hw => by simpa using hw.norm)
  simpa using h

end FourierCutoffApproxIdentity
end

end Library

/-! ### Bounded Fourier multipliers on `L²`

`T_m f = 𝓕⁻(m · 𝓕 f)` for `m ∈ L^∞`, built from Mathlib's Plancherel isometry and Hölder
product; its Fourier-side characterization and adjoint. Adapted from the reference snapshot
`PDE/Background/HarmonicAnalysis/FourierMultiplierL2.lean`, `FourierMultiplierAdjoint.lean`. -/

namespace Library

section
open MeasureTheory
open scoped FourierTransform ENNReal ComplexConjugate

namespace FourierMultiplierL2ND

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

end FourierMultiplierL2ND
end

end Library

/-! ### Polar coordinates for product functions; powers of the norm outside a ball -/

namespace Library

open MeasureTheory Set Metric

section PolarProducts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

end PolarProducts

end Library

/-! ### Fourier multipliers on Schwartz functions: products with temperate symbols, `L²` bounds

* `SchwartzMultiplier.exists_schwartzMap_mul_of_hasTemperateGrowth`: a Schwartz function times a
  function of temperate growth is a Schwartz function;
* `SchwartzMultiplier.norm_toLp_fourierMultiplierCLM_le_deriv`: for a temperate symbol with
  `|σ(ξ)| ≤ C · 2π|ξ|`, Mathlib's multiplier `T_σ f = 𝓕⁻(σ 𝓕f)` satisfies
  `‖T_σ f‖_{L²} ≤ C ‖f'‖_{L²}` on `𝓢(ℝ, ℂ)` (Plancherel and `𝓕(f') = 2πiξ 𝓕f`).
-/

namespace Library

section
open MeasureTheory SchwartzMap
open scoped FourierTransform ContDiff

noncomputable section

namespace SchwartzMultiplier

end SchwartzMultiplier

end

end

end Library

/-! ### Truncated `0`-homogeneous symbols: uniform order-zero and Calderón–Zygmund kernel bounds;
the `L²` bound of bounded multipliers on Schwartz functions -/

namespace Library

section
open MeasureTheory Set Filter Topology Metric SchwartzMap
open scoped ContDiff FourierTransform ENNReal RealInnerProductSpace

noncomputable section

namespace SymbolClassZero

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

end SymbolClassZero

namespace SymbolZeroKernel

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

end SymbolZeroKernel

namespace FourierMultiplierL2ND

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

end FourierMultiplierL2ND

end

end

end Library

namespace Library

open MeasureTheory Filter Topology Set
open scoped FourierTransform ENNReal ContDiff

namespace AnnularCutoff

section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

end

end AnnularCutoff

namespace FourierL1Kernel

section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

end

end FourierL1Kernel

namespace SymbolZeroKernel

section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

end

end SymbolZeroKernel

end Library

import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Haar.Basic
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SmoothDomains
import PDEResearchLib.Toolkit.FunctionSpaces.Holder.Library.HolderSpaces

/-!
# Smooth cutoffs, global smooth extension, and integration by parts against test functions

Adapted from the reference PDE snapshot:
`PDE/Background/CalculusMeasureTheory/SmoothCutoffExtension.lean` (whole, with proofs; contains
the grounded node `SmoothCutoff.exists_global_extension`, `ref:8ff7f6ab0d0ec67c0397e412`) and
`PDE/Regularity/Elliptic/DivergenceForm/InteriorH2Estimate.lean` (`integral_mul_pd_eq_neg`,
restated for an arbitrary direction in an arbitrary finite-dimensional space).
-/

namespace Library

/-! ## L15: Smooth cutoffs and global smooth extension -/

section
-- Adapted from reference `PDE/Background/CalculusMeasureTheory/SmoothCutoffExtension.lean`
/-!
# Smooth cutoff extension: neighbourhood-smooth functions become globally smooth

A function `f` which is `C^∞` on an open set `O` containing a closed set `K` agrees on `K` with
a globally `C^∞` function `g = χ f`, where `χ` is a smooth Urysohn cutoff equal to `1` near `K`
and vanishing near `Oᶜ` (Mathlib's `exists_contMDiffMap_zero_one_nhds_of_isClosed` on the
model space). This is the **coefficient cutoff bridge** used to pass from coefficients that are
smooth on a neighbourhood of `Ū` (the extension reading of `C^∞(Ū)`) to coefficients that are
globally `C^∞` and agree with the original ones on `Ū`; every library result stated for
globally `C¹`/`C^∞` coefficients then applies to problems posed on `U`.

## Main declarations

* `SmoothCutoff.exists_contDiff_zero_one_nhds` — smooth Urysohn lemma on a finite-dimensional
  normed space: `χ ∈ C^∞`, `χ = 0` near a closed `s`, `χ = 1` near a closed `t` disjoint from
  `s`, `0 ≤ χ ≤ 1`;
* `SmoothCutoff.exists_global_extension` — `f ∈ C^∞(O)`, `K ⊆ O` closed, `O` open:
  `∃ g ∈ C^∞(E), g = f` on `K`;
* `SmoothCutoff.exists_global_extension_closure` — the same for `K = closure U`.
-/

open Set Filter Topology
open scoped ContDiff Manifold

namespace SmoothCutoff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Smooth Urysohn lemma** on a finite-dimensional real normed space: for disjoint closed
sets `s, t` there is `χ ∈ C^∞(E, ℝ)` with values in `[0,1]`, vanishing on a neighbourhood of
`s` and equal to `1` on a neighbourhood of `t`. -/
theorem exists_contDiff_zero_one_nhds {s t : Set E} (hs : IsClosed s) (ht : IsClosed t)
    (hd : Disjoint s t) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ (∀ᶠ x in 𝓝ˢ s, χ x = 0) ∧ (∀ᶠ x in 𝓝ˢ t, χ x = 1) ∧
      ∀ x, χ x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨f, h0, h1, hf⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, E) hs ht hd (n := ⊤)
  exact ⟨f, contMDiff_iff_contDiff.mp f.contMDiff, h0, h1, hf⟩

end SmoothCutoff
end

section
open Set Filter Topology Metric
open scoped ContDiff Manifold

namespace SmoothCutoff

section Topological

variable {X : Type*} [TopologicalSpace X] {f : X → ℝ} {O : Set X}

end Topological

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- [tbnode: ref:6719f040e993b89ddb6549cd] **Cutoff products are globally `Cᵏ`.** If `O` is
open, `χ ∈ Cᵏ(E)` has `tsupport χ ⊆ O` and `f` is `Cᵏ` on `O`, then `χ f` (which vanishes off
`tsupport χ`) is `Cᵏ` on all of `E`, for every smoothness order `k` (including `∞` and `ω`).
Generalizes `GeneralizedDivergenceStandalone.contDiff_cutoff_mul` (`k = 1`, `E = EN m`).
Reference: `SmoothCutoff.contDiff_cutoff_mul_of_contDiffOn`
(`PDE/Background/CalculusMeasureTheory/DivergenceTheorem/ContDiffCutoffExtension.lean`). -/
theorem contDiff_cutoff_mul_of_contDiffOn {k : WithTop ℕ∞} {χ f : E → ℝ} {O : Set E}
    (hO : IsOpen O) (hχ : ContDiff ℝ k χ) (hχO : tsupport χ ⊆ O) (hf : ContDiffOn ℝ k f O) :
    ContDiff ℝ k (fun y => χ y * f y) := by
  rw [← contDiffOn_univ]
  refine contDiffOn_of_locally_contDiffOn fun x _ => ?_
  by_cases hx : x ∈ O
  · exact ⟨O, hO, hx, (hχ.contDiffOn.mul hf).mono inter_subset_right⟩
  · refine ⟨(tsupport χ)ᶜ, (isClosed_tsupport χ).isOpen_compl, fun h => hx (hχO h), ?_⟩
    refine (contDiffOn_const (c := (0 : ℝ))).congr fun y hy => ?_
    rw [image_eq_zero_of_notMem_tsupport hy.2, zero_mul]

variable [FiniteDimensional ℝ E]

/-- [tbnode: ref:0d31b904728637122cdc9b48] **Smooth cutoff function with compact support**
(Evans App. C.5). If `K ⊆ O ⊆ E` with `K` compact and `O` open (`E` finite-dimensional), there
is `ζ ∈ C^∞(E)` with `ζ ≡ 1` on `K`, `0 ≤ ζ ≤ 1`, compact support, and `tsupport ζ` contained
in a compact `L ⊆ O` (so `ζ ∈ C_c^∞(O)` and `ζ = 0` near `∂O`). The `C^∞` counterpart of
`GeneralizedDivergenceStandalone.exists_cutoff'`, on any finite-dimensional space.
Reference: `SmoothCutoff.exists_smooth_cutoff` (`PDE/Background/Calculus/PartitionOfUnity.lean`).
[uses: Library.SmoothCutoff.exists_contDiff_zero_one_nhds] -/
theorem exists_cutoff_of_isCompact {K O : Set E} (hK : IsCompact K) (hO : IsOpen O)
    (hKO : K ⊆ O) :
    ∃ ζ : E → ℝ, ContDiff ℝ ∞ ζ ∧ EqOn ζ 1 K ∧ (∀ x, ζ x ∈ Icc (0 : ℝ) 1) ∧
      HasCompactSupport ζ ∧ tsupport ζ ⊆ O ∧
      ∃ L : Set E, IsCompact L ∧ tsupport ζ ⊆ L ∧ L ⊆ O := by
  obtain ⟨L, hL, hKL, hLO⟩ := exists_compact_between hK hO hKO
  obtain ⟨ζ, hζ, h0, h1, h01⟩ := Library.SmoothCutoff.exists_contDiff_zero_one_nhds
    isOpen_interior.isClosed_compl hK.isClosed
    (disjoint_compl_left_iff_subset.mpr hKL)
  have hsupp : tsupport ζ ⊆ L := by
    refine closure_minimal (fun x hx => ?_) hL.isClosed
    by_contra hxL
    exact hx (h0.self_of_nhdsSet x fun h => hxL (interior_subset h))
  exact ⟨ζ, hζ, fun x hx => h1.self_of_nhdsSet x hx, h01, HasCompactSupport.intro hL
    (fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hsupp h)),
    hsupp.trans hLO, L, hL, hsupp, hLO⟩

end Normed

end SmoothCutoff

end

section
open Set
end

section
open Set Filter Topology

namespace SmoothCutoff

end SmoothCutoff

end

section
open Set

namespace SmoothCutoff

end SmoothCutoff

end

section
open Set Metric HolderSpace
open scoped ContDiff

namespace SmoothCutoff

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable [FiniteDimensional ℝ E]

/-- [tbnode: ref:d600e5d6a9c4c82083542c1f] **Smooth cutoff on a ball**: for `x₀ ∈ E` (finite
dimensional) and `0 < r < R` there is a compactly supported `C^∞` function `φ : E → [0, 1]` with
`tsupport φ ⊆ B(x₀, R)` (so `⊆ B̄(x₀, R)`) and `φ = 1` on `B̄(x₀, r)`.
Reference: `GeneralizedDivergenceStandalone.exists_smooth_cutoff_closedBall`
(`PDE/Background/CalculusMeasureTheory/C1BoundaryFundamentalLemmaSmooth.lean`, lines 37–45),
there on `EN m` with support in the closed ball.
[uses: Library.SmoothCutoff.exists_cutoff_of_isCompact] -/
theorem exists_smooth_cutoff_ball (x₀ : E) {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∃ φ : E → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ ball x₀ R ∧
      EqOn φ 1 (closedBall x₀ r) ∧ ∀ x, φ x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨φ, hφ, h1, h01, hc, hsupp, -⟩ :=
    exists_cutoff_of_isCompact (isCompact_closedBall x₀ r) isOpen_ball (closedBall_subset_ball hrR)
  exact ⟨φ, hφ, hc, hsupp, h1, h01⟩

end Normed

variable {n : ℕ}


/-- [tbnode: ref:d2eef02a503fb0f34497cf7d] **A translation-invariant family of cutoffs**: for
`0 < r < R` there are `C₀ ≥ 0` and functions `η y` (`y ∈ ℝⁿ`), each `C^∞` with compact support in
`B(y, R)`, values in `[0, 1]`, `η y = 1` on `B̄(y, r)`, and `|∇η y|² = Σᵢ (∂ᵢ η y)² ≤ C₀²`
everywhere, with `C₀` independent of `y`.
Reference: `Elliptic.exists_cutoff_family`
(`PDE/Regularity/Elliptic/DivergenceForm/InteriorH2Estimate.lean`, lines 103–157).
[uses: exists_smooth_cutoff_ball, Library.HolderSpace.partialDeriv] -/
theorem exists_cutoff_family {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∃ (C₀ : ℝ) (η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ), 0 ≤ C₀ ∧
      ∀ y : EuclideanSpace ℝ (Fin n), ContDiff ℝ ∞ (η y) ∧ HasCompactSupport (η y) ∧
        tsupport (η y) ⊆ ball y R ∧ (∀ x, η y x ∈ Icc (0 : ℝ) 1) ∧
        (∀ x ∈ closedBall y r, η y x = 1) ∧ ∀ x, ∑ i, partialDeriv i (η y) x ^ 2 ≤ C₀ ^ 2 := by
  obtain ⟨φ, hφ, hc, hsupp, h1, h01⟩ :=
    exists_smooth_cutoff_ball (0 : EuclideanSpace ℝ (Fin n)) hr hrR
  have hcont : Continuous fun x => ∑ i, partialDeriv i φ x ^ 2 :=
    continuous_finsetSum _ fun i _ =>
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2
  have hcs : HasCompactSupport fun x => ∑ i, partialDeriv i φ x ^ 2 := by
    have hs : ∀ i, HasCompactSupport (partialDeriv i φ) := fun i => hc.fderiv_apply (𝕜 := ℝ) _
    refine IsCompact.of_isClosed_subset (isCompact_iUnion fun i => hs i) (isClosed_tsupport _) ?_
    refine closure_minimal (fun x hx => ?_) (isClosed_iUnion_of_finite fun i => isClosed_tsupport _)
    by_contra hnot
    simp only [mem_iUnion, not_exists] at hnot
    apply hx
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [image_eq_zero_of_notMem_tsupport (hnot i)]
    ring
  obtain ⟨M, hM⟩ := hcont.bounded_above_of_compact_support hcs
  refine ⟨Real.sqrt |M|, fun y x => φ (x - y), Real.sqrt_nonneg _, fun y => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact hφ.comp (contDiff_id.sub contDiff_const)
  · exact hc.comp_homeomorph (Homeomorph.subRight y)
  · have : tsupport (fun x => φ (x - y)) = (Homeomorph.subRight y) ⁻¹' tsupport φ :=
      tsupport_comp_eq_preimage φ (Homeomorph.subRight y)
    rw [this]
    intro x hx
    have := mem_ball_zero_iff.mp (hsupp hx)
    rw [mem_ball, dist_eq_norm]
    simpa using this
  · exact fun x => h01 _
  · intro x hx
    have : x - y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r := by
      rw [mem_closedBall, dist_eq_norm] at hx
      simpa using hx
    simpa using h1 this
  · intro x
    have hpd : ∀ i, partialDeriv i (fun x => φ (x - y)) x = partialDeriv i φ (x - y) := by
      intro i
      simp only [partialDeriv]
      rw [fderiv_comp_sub]
    simp only [hpd]
    rw [Real.sq_sqrt (abs_nonneg _)]
    have := hM (x - y)
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans (this.trans (le_abs_self M))

end SmoothCutoff

end

section
open Set Filter Topology Metric MeasureTheory
open scoped ContDiff

section Bump

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- [tbnode: ref:3181a547036587d1775f7b96] **Unit-mass bump in a ball**: for
every `x₀` and `r > 0` there is a nonnegative `ψ ∈ C_c^∞(E)` with `tsupport ψ ⊆ B(x₀, r)` and
`∫ ψ dμ = 1`, for any additive Haar measure `μ` (Lebesgue measure on `ℝⁿ` in the reference).
Reuse rationale: the normalised weight of mean-zero/Lagrange-multiplier arguments, mollifier
constructions and degree theory; Mathlib only has the bundled `ContDiffBump.normed`.
Source: `PDE/Background/FunctionalAnalysis/MeanZeroTestFunctionsND.lean`, lines 36–45. -/
theorem exists_testFunction_integral_one_ball (μ : Measure E) [μ.IsAddHaarMeasure] (x₀ : E)
    {r : ℝ} (hr : 0 < r) :
    ∃ ψ : E → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ ball x₀ r ∧
      (∀ x, 0 ≤ ψ x) ∧ ∫ x, ψ x ∂μ = 1 := by
  let φ : ContDiffBump x₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
  refine ⟨φ.normed μ, φ.contDiff_normed, φ.hasCompactSupport_normed, ?_,
    fun x => φ.nonneg_normed x, φ.integral_normed⟩
  rw [φ.tsupport_normed_eq]
  exact closedBall_subset_ball (by show r / 2 < r; linarith)

end Bump

end

section

open Set

namespace Sobolev

end Sobolev

end

section

open Set

namespace Sobolev

end Sobolev

end

section

open Set Filter Topology

end

section
open MeasureTheory Set Filter Topology
open scoped ContDiff

end

section
open Set Filter Topology
open scoped ContDiff

end

section
open Set Filter Topology
open scoped ContDiff

namespace SmoothCutoff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

end SmoothCutoff

end

section
open Set MeasureTheory
open scoped ContDiff

/-- [tbnode: ref:65b5d517d8da4d56975cac97] **Unit-mass bump in an interval**: for `a < b` there is
a nonnegative `ψ ∈ C_c^∞(ℝ)` with `tsupport ψ ⊆ (a, b)` and `∫ ψ = 1` — the one-dimensional
instance of `Library.exists_testFunction_integral_one_ball`.
Reference: `DuBoisReymond.exists_testFunction_integral_one`
(`PDE/Background/FunctionalAnalysis/DuBoisReymond1D.lean`).
[uses: Library.exists_testFunction_integral_one_ball] -/
theorem exists_testFunction_integral_one_Ioo {a b : ℝ} (hab : a < b) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ioo a b ∧
      (∀ x, 0 ≤ ψ x) ∧ ∫ x, ψ x = 1 := by
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ :=
    exists_testFunction_integral_one_ball volume ((a + b) / 2) (show 0 < (b - a) / 2 by linarith)
  refine ⟨ψ, h1, h2, ?_, h4, h5⟩
  rw [Real.ball_eq_Ioo] at h3
  convert h3 using 2 <;> ring

end

section
open Set
open scoped ContDiff

end

section
open scoped ContDiff

namespace SmoothCutoff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

end SmoothCutoff

end

section
open Set Metric
open scoped ContDiff

namespace SmoothCutoff

end SmoothCutoff

end

section
/-! ## L6: Integration by parts against test functions supported in an open set -/

open MeasureTheory Set Filter Topology
open scoped ContDiff

/-- [tbnode: ref:3080fbdea6add79c141b104a] **Integration by parts against a test function
supported in an open set**: on a finite-dimensional real normed space `E` with an additive Haar
measure `μ`, if `U` is open, `g` is `C¹` on `U` and `φ ∈ C¹(E)` has compact support contained in
`U`, then for every direction `v`, `∫ g ∂ᵥφ dμ = −∫ ∂ᵥg φ dμ` (with `∂ᵥ = fderiv ℝ · x v`).
Stated for an arbitrary direction (the reference states it for the coordinate directions of
`EuclideanSpace ℝ (Fin d)`, `Elliptic.integral_mul_pd_eq_neg` in
`PDE/Regularity/Elliptic/DivergenceForm/InteriorH2Estimate.lean`), so that it applies verbatim both
on `EuclideanSpace`/`EN m` and on the coordinate model `Fin d → ℝ` (`v = Pi.single k 1`).
Proof plan: replace `g` by `χ g` for a smooth cutoff `χ = 1` on `tsupport φ`, supported in `U`
(`exists_smooth_tsupport_subset`), which is globally `C¹` with compact support; then apply
Mathlib's `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable` (or
`integral_bilinear_hasFDerivAt_right_eq_neg_left_of_integrable`) to `χ g` and `φ`, and note that
`χ g = g`, `∂ᵥ(χ g) = ∂ᵥg` on a neighbourhood of `tsupport φ`. -/
theorem integral_mul_fderiv_eq_neg_of_tsupport_subset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {U : Set E} (hU : IsOpen U) {g φ : E → ℝ}
    (hg : ContDiffOn ℝ 1 g U) (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hφU : tsupport φ ⊆ U) (v : E) :
    ∫ x, g x * fderiv ℝ φ x v ∂μ = - ∫ x, fderiv ℝ g x v * φ x ∂μ := by
  -- Adapted from reference `integral_mul_dirDeriv_eq_neg`
  -- (`PDE/Background/FunctionalAnalysis/TestFunctionPairingND.lean`).
  have hint : ∀ {a h : E → ℝ}, ContinuousOn a U → Continuous h → HasCompactSupport h →
      tsupport h ⊆ U → Integrable (fun x => a x * h x) μ := by
    intro a h ha hh hhc hhU
    have hcont : Continuous (fun x => a x * h x) := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x ∈ U
      · exact (ha.continuousAt (hU.mem_nhds hx)).mul hh.continuousAt
      · have hx' : x ∉ tsupport h := fun h' => hx (hhU h')
        have hev : (fun _ : E => (0 : ℝ)) =ᶠ[𝓝 x] fun y => a y * h y := by
          filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx'] with y hy
          simp [hy]
        exact continuousAt_const.congr hev
    exact hcont.integrable_of_hasCompactSupport hhc.mul_left
  have hφ' : Continuous (fun x => fderiv ℝ φ x v) :=
    ((hφ.fderiv_right (m := 0) le_rfl).clm_apply contDiff_const).continuous
  have hφ'c : HasCompactSupport (fun x => fderiv ℝ φ x v) :=
    hφc.mono' ((subset_tsupport _).trans (tsupport_fderiv_apply_subset ℝ v))
  have hg' : ContinuousOn (fun x => fderiv ℝ g x v) U :=
    (hg.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_ ?_ ?_
  · exact hint hg' hφ.continuous hφc hφU
  · exact hint hg.continuousOn hφ' hφ'c ((tsupport_fderiv_apply_subset ℝ v).trans hφU)
  · exact hint hg.continuousOn hφ.continuous hφc hφU
  · intro x hx
    exact (hg.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hφU hx))
  · intro x _
    exact (hφ.differentiable one_ne_zero).differentiableAt

end

section
open MeasureTheory Set Filter Topology
open scoped ContDiff

end



/-! ## L44: Positivity of integrals and the one-sided fundamental lemma -/

section
open MeasureTheory Set Filter Topology
open scoped ContDiff

end

section
open MeasureTheory Set Filter Topology
open scoped ContDiff

end

section
open MeasureTheory Set Bornology

end

end Library

namespace Library

section
open MeasureTheory Set Filter Topology
open scoped ContDiff

end

end Library

namespace Library

section
open MeasureTheory Set

end

end Library

namespace Library

section
open MeasureTheory Set Filter Topology
open scoped ContDiff

end

end Library

namespace Library

section
open MeasureTheory Set

end

end Library

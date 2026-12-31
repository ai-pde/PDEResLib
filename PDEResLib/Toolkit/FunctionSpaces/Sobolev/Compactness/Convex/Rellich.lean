import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Zero.Rellich
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Approximation.Dilation.Convex

/-!
# The Rellich–Kondrachov theorem on bounded convex sets

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `Ω ⊆ E` a
bounded convex open set, `F` a finite-dimensional real normed space and `1 ≤ p < ∞`. Bounded
subsets of the full Sobolev space `W^{1,p}(Ω; F)` (no boundary condition) are relatively compact
in `Lᵖ(Ω; F)`. This covers every ball (of any norm on `E`) and every box, and more generally every
affine image of a bounded convex open set.

## Main results

* `PDEResLib.totallyBounded_setOf_memWkp_of_convex`: the `Lᵖ(Ω)`-classes of the
  `f ∈ W^{1,p}(Ω; F)` with `‖f‖_{Lᵖ(Ω)} ≤ M` and `‖Df‖_{Lᵖ(Ω)} ≤ M` form a totally bounded subset
  of `Lᵖ(Ω; F)`.
* **Sequence form**: `PDEResLib.MemWkp.exists_subseq_tendsto_eLpNorm_of_convex`.
* **Operator form** (inner-product space `E`, bundled spaces):
  `PDEResLib.WkpSpace.isCompactOperator_toLpCLM_of_convex` (`W^{1,p}(Ω; F) → Lᵖ(Ω; F)` is
  compact), its sequence form `PDEResLib.WkpSpace.exists_subseq_tendsto_toLp_of_convex`, and the
  case of balls `PDEResLib.WkpSpace.isCompactOperator_toLpCLM_ball`.
* **Domain-independent reductions** of the bundled forms to total boundedness:
  `PDEResLib.WkpSpace.isCompactOperator_toLpCLM_of_totallyBounded`,
  `PDEResLib.WkpSpace.exists_subseq_tendsto_toLp_of_totallyBounded`,
  `PDEResLib.WkpSpace.tendsto_toLp_of_forall_dual_of_totallyBounded`,
  `PDEResLib.WkpSpace.tendsto_toLp_of_inner_of_totallyBounded`, for any Banach space `F`; the
  cone-condition and Lipschitz instances are in `Cone/Rellich.lean` and `Lipschitz/Rellich.lean`.
* **Weak implies strong**: `PDEResLib.WkpSpace.tendsto_toLp_of_convex_of_forall_dual` (a bounded
  sequence of `W^{1,p}(Ω; F)` converging weakly in `Lᵖ(Ω; F)` converges strongly) and its Hilbert
  form `PDEResLib.WkpSpace.tendsto_toLp_of_convex_of_inner` (`p = 2`, pairings with `L²`).

## Implementation notes

**No extension operator.** Translate the dilation centre to a point `c ∈ Ω` and let
`T x = c + a (x - c)`, `a < 1`. By convexity `T` maps a neighbourhood `K = cthickening r₀ Ω` of
`closure Ω` into `Ω`, so `f ∘ T` is defined, and approximable by the smooth functions
`(ρ_ε ⋆ f) ∘ T`, on `K`; and `‖f - f ∘ T‖_{Lᵖ(Ω)} ≤ C (1 - a) ‖Df‖_{Lᵖ(Ω)}` (the dilation
estimate `PDEResLib.MemWkp.eLpNorm_sub_comp_homothety_le`). Hence every bounded subset of
`W^{1,p}(Ω)` is uniformly approximated in `Lᵖ(Ω)` by a family of functions `C¹` near
`closure Ω` with bounded `W^{1,p}(K)` norms, which is totally bounded by the compactness criterion
`PDEResLib.totallyBounded_setOf_contDiffOn`. This replaces the reflection extension across the
boundary of a cube and the transport along affine maps.
-/

open MeasureTheory Set Filter Topology Metric TopologicalSpace Module
open scoped ENNReal NNReal Convolution

noncomputable section

namespace PDEResLib

section Unbundled

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

include E p in
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fact (1 ≤ p)] in
/-- The dilation error is at most `ε / 4` for gradients of size at most `M` (step in the proof of
`totallyBounded_setOf_memWkp_of_convex`). -/
private theorem totallyBounded_setOf_memWkp_of_convex_hsmall (M : ℝ) {R : ℝ} (hR0 : 0 ≤ R) {n : ℕ}
    (hn_def : n = finrank ℝ E) {B : ℝ} (hB_def : B = ((2 : ℝ) ^ n) ^ (1 / p.toReal)) (hB0 : 0 ≤ B)
    {ε : ℝ} (hε : ε > 0) {η : ℝ} (hη_def : η = min (1 / 2) (ε / (4 * (R * B * |M| + 1))))
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) {a : ℝ} (ha_def : a = 1 - η) {cT : ℝ≥0∞}
    (hcT_def : cT = ENNReal.ofReal |a ^ n|⁻¹ ^ (1 / p.toReal)) (hcT : cT ≤ ENNReal.ofReal B) :
    ∀ D : ℝ≥0∞, D ≤ ENNReal.ofReal M → ENNReal.ofReal (R * (1 - a)) * cT * D ≤ ENNReal.ofReal (ε /
    4) := by
  subst hcT_def ha_def hη_def hB_def hn_def
  set n : ℕ := finrank ℝ E with hn_def
  set B : ℝ := ((2 : ℝ) ^ n) ^ (1 / p.toReal) with hB_def
  set η : ℝ := min (1 / 2) (ε / (4 * (R * B * |M| + 1))) with hη_def
  set a : ℝ := 1 - η with ha_def
  set cT : ℝ≥0∞ := ENNReal.ofReal |a ^ n|⁻¹ ^ (1 / p.toReal) with hcT_def
  intro D hD
  calc ENNReal.ofReal (R * (1 - a)) * cT * D
      ≤ ENNReal.ofReal (R * η) * ENNReal.ofReal B * ENNReal.ofReal |M| := by
        gcongr
        · simp [a]
        · exact hD.trans (ENNReal.ofReal_le_ofReal (le_abs_self M))
    _ = ENNReal.ofReal (R * η * B * |M|) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (ε / 4) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : η ≤ ε / (4 * (R * B * |M| + 1)) := min_le_right _ _
        have h2 : R * η * B * |M| = η * (R * B * |M|) := by ring
        rw [h2]
        calc η * (R * B * |M|) ≤ ε / (4 * (R * B * |M| + 1)) * (R * B * |M|) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ ≤ ε / (4 * (R * B * |M| + 1)) * (R * B * |M| + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = ε / 4 := by field_simp

omit [FiniteDimensional ℝ F] [Fact (1 ≤ p)] in
/-- Bound of the `L^p` norm of the dilated mollification on the thickened domain (step in the proof
of `totallyBounded_setOf_memWkp_of_convex`). -/
private theorem totallyBounded_setOf_memWkp_of_convex_hχK (hp : p ≠ ⊤) {M : ℝ} (hp1 : 1 ≤ p)
    (hp0 : p ≠ 0) {c : E} (R ε : ℝ)
    (ha0 : 0 < 1 - min (1 / 2) (ε / (4 * (R * (2 ^ finrank ℝ E) ^ (1 / p.toReal) * |M| + 1))))
    (hcT : ENNReal.ofReal |(1 - min (1 / 2) (ε / (4 * (R * (2 ^ finrank ℝ E) ^ (1 / p.toReal) * |M|
    + 1)))) ^ finrank ℝ E|⁻¹ ^ (1 / p.toReal) ≤ ENNReal.ofReal ((2 ^ finrank ℝ E) ^ (1 / p.toReal)))
    (r₀ : ℝ) (hKm : MeasurableSet (cthickening r₀ (↑Ω : Set E)))
    (hTKΩ : (fun x ↦ c + (1 - min (1 / 2) (ε / (4 * (R * (2 ^ finrank ℝ E) ^ (1 / p.toReal) * |M| +
    1)))) • (x - c)) '' cthickening r₀ (↑Ω : Set E) ⊆ (↑Ω : Set E))
    (hTKm : MeasurableSet ((fun x ↦ c + (1 - min (1 / 2) (ε / (4 * (R * (2 ^ finrank ℝ E) ^ (1 /
    p.toReal) * |M| + 1)))) • (x - c)) '' cthickening r₀ (↑Ω : Set E))) {f : E → F}
    (hfM : eLpNorm f p (μ.restrict (↑Ω : Set E)) ≤ ENNReal.ofReal M) {j : ℕ}
    (hjα : eLpNorm ((bumpOfRadius E (1 / ((↑j : ℝ) + 1))).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ,
    μ] f - f) p (μ.restrict ((fun x ↦ c + (1 - min (1 / 2) (ε / (4 * (R * (2 ^ finrank ℝ E) ^ (1 /
    p.toReal) * |M| + 1)))) • (x - c)) '' cthickening r₀ (↑Ω : Set E))) ≤ ENNReal.ofReal (min 1 (ε /
    (4 * ((2 ^ finrank ℝ E) ^ (1 / p.toReal) + 1)))))
    (hMaps : ∀ x ∈ cthickening r₀ (↑Ω : Set E), c + (1 - min (1 / 2) (ε / (4 * (R * (2 ^ finrank ℝ
    E) ^ (1 / p.toReal) * |M| + 1)))) • (x - c) ∈ (fun x ↦ c + (1 - min (1 / 2) (ε / (4 * (R * (2 ^
    finrank ℝ E) ^ (1 / p.toReal) * |M| + 1)))) • (x - c)) '' cthickening r₀ (↑Ω : Set E))
    (hM1 : ENNReal.ofReal ((2 ^ finrank ℝ E) ^ (1 / p.toReal)) * (ENNReal.ofReal 1 + ENNReal.ofReal
    M) ≤ ENNReal.ofReal ((2 ^ finrank ℝ E) ^ (1 / p.toReal) * (|M| + 1)))
    (hψTKm : AEStronglyMeasurable ((bumpOfRadius E (1 / ((↑j : ℝ) + 1))).normed μ
    ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) (μ.restrict ((fun x ↦ c + (1 - min (1 / 2) (ε / (4 * (R *
    (2 ^ finrank ℝ E) ^ (1 / p.toReal) * |M| + 1)))) • (x - c)) '' cthickening r₀ (↑Ω : Set E)))) :
    eLpNorm (fun x ↦ ((bumpOfRadius E (1 / ((↑j : ℝ) + 1))).normed μ ⋆[ContinuousLinearMap.lsmul ℝ
    ℝ, μ] f) (c + (1 - min (1 / 2) (ε / (4 * (R * (2 ^ finrank ℝ E) ^ (1 / p.toReal) * |M| + 1)))) •
    (x - c))) p (μ.restrict (cthickening r₀ (↑Ω : Set E))) ≤ ENNReal.ofReal ((2 ^ finrank ℝ E) ^ (1
    / p.toReal) * (|M| + 1)) := by
  set n : ℕ := finrank ℝ E with hn_def
  set B : ℝ := ((2 : ℝ) ^ n) ^ (1 / p.toReal) with hB_def
  set η : ℝ := min (1 / 2) (ε / (4 * (R * B * |M| + 1))) with hη_def
  set a : ℝ := 1 - η with ha_def
  set T : E → E := fun x ↦ c + a • (x - c) with hT_def
  set cT : ℝ≥0∞ := ENNReal.ofReal |a ^ n|⁻¹ ^ (1 / p.toReal) with hcT_def
  set K : Set E := cthickening r₀ (Ω : Set E) with hK_def
  set TK : Set E := T '' K with hTK_def
  set φ : ℕ → ContDiffBump (0 : E) := fun n ↦ bumpOfRadius E (1 / ((n : ℝ) + 1)) with hφ_def
  set ψ : ℕ → E → F := fun j ↦ (φ j).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f with hψ_def
  set ε' : ℝ := min 1 (ε / (4 * (B + 1))) with hε'_def
  set χ : E → F := fun x ↦ ψ j (T x) with hχ_def
  calc eLpNorm χ p (μ.restrict K) ≤ cT * eLpNorm (ψ j) p (μ.restrict TK) :=
        by
          have hcomp := eLpNorm_comp_homothety_le (μ := μ) c ha0.ne' hp0 hp hKm hTKm hMaps hψTKm
          exact hcomp
    _ ≤ ENNReal.ofReal B * (ENNReal.ofReal 1 + ENNReal.ofReal M) := by
        gcongr
        refine (eLpNorm_le_eLpNorm_sub_add hp1).trans
          (add_le_add (hjα.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))) ?_)
        exact (eLpNorm_mono_measure _ (Measure.restrict_mono hTKΩ le_rfl)).trans hfM
    _ ≤ _ := hM1

omit [Fact (1 ≤ p)] in
/-- Bound of the `L^p` norm of the derivative of the dilated mollification on the thickened domain
(step in the proof of `totallyBounded_setOf_memWkp_of_convex`). -/
private theorem totallyBounded_setOf_memWkp_of_convex_hDχK (hp : p ≠ ⊤) {M : ℝ} (hp1 : 1 ≤ p)
    (hp0 : p ≠ 0) {c : E} (R ε : ℝ)
    (ha0 : 0 < 1 - min (1 / 2) (ε / (4 * (R * (2 ^ finrank ℝ E) ^ (1 / p.toReal) * |M| + 1))))
    (ha1 : 1 - min (1 / 2) (ε / (4 * (R * (2 ^ finrank ℝ E) ^ (1 / p.toReal) * |M| + 1))) < 1)
    (hcT : ENNReal.ofReal |(1 - min (1 / 2) (ε / (4 * (R * (2 ^ finrank ℝ E) ^ (1 / p.toReal) * |M|
    + 1)))) ^ finrank ℝ E|⁻¹ ^ (1 / p.toReal) ≤ ENNReal.ofReal ((2 ^ finrank ℝ E) ^ (1 / p.toReal)))
    (r₀ : ℝ) (hKm : MeasurableSet (cthickening r₀ (↑Ω : Set E)))
    (hTKΩ : (fun x ↦ c + (1 - min (1 / 2) (ε / (4 * (R * (2 ^ finrank ℝ E) ^ (1 / p.toReal) * |M| +
    1)))) • (x - c)) '' cthickening r₀ (↑Ω : Set E) ⊆ (↑Ω : Set E))
    (hTKm : MeasurableSet ((fun x ↦ c + (1 - min (1 / 2) (ε / (4 * (R * (2 ^ finrank ℝ E) ^ (1 /
    p.toReal) * |M| + 1)))) • (x - c)) '' cthickening r₀ (↑Ω : Set E))) (δ₀ : ℝ)
    (hKU : cthickening r₀ (↑Ω : Set E) ⊆ (fun x ↦ c + (1 - min (1 / 2) (ε / (4 * (R * (2 ^ finrank ℝ
    E) ^ (1 / p.toReal) * |M| + 1)))) • (x - c)) ⁻¹' (↑(shrinkOpens Ω δ₀) : Set E)) {f : E → F}
    (hDfM : eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict (↑Ω : Set E)) ≤ ENNReal.ofReal M)
    {j : ℕ}
    (hjβ : eLpNorm (fun x ↦ iteratedFDeriv ℝ 1 ((bumpOfRadius E (1 / ((↑j : ℝ) + 1))).normed μ
    ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x - weakIteratedFDeriv μ Ω 1 f x) p (μ.restrict ((fun x ↦
    c + (1 - min (1 / 2) (ε / (4 * (R * (2 ^ finrank ℝ E) ^ (1 / p.toReal) * |M| + 1)))) • (x - c))
    '' cthickening r₀ (↑Ω : Set E))) ≤ ENNReal.ofReal 1)
    (hMaps : ∀ x ∈ cthickening r₀ (↑Ω : Set E), c + (1 - min (1 / 2) (ε / (4 * (R * (2 ^ finrank ℝ
    E) ^ (1 / p.toReal) * |M| + 1)))) • (x - c) ∈ (fun x ↦ c + (1 - min (1 / 2) (ε / (4 * (R * (2 ^
    finrank ℝ E) ^ (1 / p.toReal) * |M| + 1)))) • (x - c)) '' cthickening r₀ (↑Ω : Set E))
    (hM1 : ENNReal.ofReal ((2 ^ finrank ℝ E) ^ (1 / p.toReal)) * (ENNReal.ofReal 1 + ENNReal.ofReal
    M) ≤ ENNReal.ofReal ((2 ^ finrank ℝ E) ^ (1 / p.toReal) * (|M| + 1)))
    (hderiv : ∀ x ∈ (fun x ↦ c + (1 - min (1 / 2) (ε / (4 * (R * (2 ^ finrank ℝ E) ^ (1 / p.toReal)
    * |M| + 1)))) • (x - c)) ⁻¹' (↑(shrinkOpens Ω δ₀) : Set E), fderiv ℝ (fun x ↦ ((bumpOfRadius E
    (1 / ((↑j : ℝ) + 1))).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) (c + (1 - min (1 / 2) (ε /
    (4 * (R * (2 ^ finrank ℝ E) ^ (1 / p.toReal) * |M| + 1)))) • (x - c))) x = (1 - min (1 / 2) (ε /
    (4 * (R * (2 ^ finrank ℝ E) ^ (1 / p.toReal) * |M| + 1)))) • fderiv ℝ ((bumpOfRadius E (1 / ((↑j
    : ℝ) + 1))).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) (c + (1 - min (1 / 2) (ε / (4 * (R *
    (2 ^ finrank ℝ E) ^ (1 / p.toReal) * |M| + 1)))) • (x - c)))
    (hDψTKm : AEStronglyMeasurable (fderiv ℝ ((bumpOfRadius E (1 / ((↑j : ℝ) + 1))).normed μ
    ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f)) (μ.restrict ((fun x ↦ c + (1 - min (1 / 2) (ε / (4 * (R
    * (2 ^ finrank ℝ E) ^ (1 / p.toReal) * |M| + 1)))) • (x - c)) '' cthickening r₀ (↑Ω : Set E))))
    (hDχm : AEStronglyMeasurable (fderiv ℝ fun x ↦ ((bumpOfRadius E (1 / ((↑j : ℝ) + 1))).normed μ
    ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) (c + (1 - min (1 / 2) (ε / (4 * (R * (2 ^ finrank ℝ E) ^
    (1 / p.toReal) * |M| + 1)))) • (x - c))) (μ.restrict (cthickening r₀ (↑Ω : Set E))))
    (hD1 : ContinuousOn (iteratedFDeriv ℝ 1 ((bumpOfRadius E (1 / ((↑j : ℝ) + 1))).normed μ
    ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f)) ((fun x ↦ c + (1 - min (1 / 2) (ε / (4 * (R * (2 ^
    finrank ℝ E) ^ (1 / p.toReal) * |M| + 1)))) • (x - c)) '' cthickening r₀ (↑Ω : Set E))) :
    eLpNorm (fderiv ℝ fun x ↦ ((bumpOfRadius E (1 / ((↑j : ℝ) + 1))).normed μ
    ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) (c + (1 - min (1 / 2) (ε / (4 * (R * (2 ^ finrank ℝ E) ^
    (1 / p.toReal) * |M| + 1)))) • (x - c))) p (μ.restrict (cthickening r₀ (↑Ω : Set E))) ≤
    ENNReal.ofReal ((2 ^ finrank ℝ E) ^ (1 / p.toReal) * (|M| + 1)) := by
  set n : ℕ := finrank ℝ E with hn_def
  set B : ℝ := ((2 : ℝ) ^ n) ^ (1 / p.toReal) with hB_def
  set η : ℝ := min (1 / 2) (ε / (4 * (R * B * |M| + 1))) with hη_def
  set a : ℝ := 1 - η with ha_def
  set T : E → E := fun x ↦ c + a • (x - c) with hT_def
  set cT : ℝ≥0∞ := ENNReal.ofReal |a ^ n|⁻¹ ^ (1 / p.toReal) with hcT_def
  set K : Set E := cthickening r₀ (Ω : Set E) with hK_def
  set TK : Set E := T '' K with hTK_def
  set U : Set E := T ⁻¹' (shrinkOpens Ω δ₀ : Set E) with hU_def
  set φ : ℕ → ContDiffBump (0 : E) := fun n ↦ bumpOfRadius E (1 / ((n : ℝ) + 1)) with hφ_def
  set ψ : ℕ → E → F := fun j ↦ (φ j).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f with hψ_def
  set χ : E → F := fun x ↦ ψ j (T x) with hχ_def
  calc eLpNorm (fderiv ℝ χ) p (μ.restrict K)
      ≤ eLpNorm (fun x ↦ fderiv ℝ (ψ j) (T x)) p (μ.restrict K) := by
        refine eLpNorm_mono_ae hDχm (ae_restrict_of_forall_mem hKm fun x hx ↦ ?_)
        rw [hderiv x (hKU hx), norm_smul, Real.norm_of_nonneg ha0.le]
        exact mul_le_of_le_one_left (norm_nonneg _) ha1.le
    _ ≤ cT * eLpNorm (fderiv ℝ (ψ j)) p (μ.restrict TK) :=
        by
          have hcomp := eLpNorm_comp_homothety_le (μ := μ) c ha0.ne' hp0 hp hKm hTKm hMaps
            hDψTKm
          exact hcomp
    _ = cT * eLpNorm (iteratedFDeriv ℝ 1 (ψ j)) p (μ.restrict TK) := by
        congr 1
        exact eLpNorm_congr_norm_ae hDψTKm (hD1.aestronglyMeasurable hTKm)
          (Eventually.of_forall fun x ↦
          (norm_iteratedFDeriv_one _).symm)
    _ ≤ ENNReal.ofReal B * (ENNReal.ofReal 1 + ENNReal.ofReal M) := by
        gcongr
        refine (eLpNorm_le_eLpNorm_sub_add hp1).trans (add_le_add hjβ ?_)
        exact (eLpNorm_mono_measure _ (Measure.restrict_mono hTKΩ le_rfl)).trans hDfM
    _ ≤ _ := hM1

omit [Fact (1 ≤ p)] in
/-- Bound of the `L^p` distance between the dilated function and its dilated mollification (step in
the proof of `totallyBounded_setOf_memWkp_of_convex`). -/
private theorem totallyBounded_setOf_memWkp_of_convex_h2 (hp : p ≠ ⊤) (M : ℝ) (hp0 : p ≠ 0)
    (hΩm : MeasurableSet (↑Ω : Set E)) (c : E) (R ε : ℝ)
    (ha0 : 0 < 1 - min (1 / 2) (ε / (4 * (R * (2 ^ finrank ℝ E) ^ (1 / p.toReal) * |M| + 1))))
    (hcT : ENNReal.ofReal |(1 - min (1 / 2) (ε / (4 * (R * (2 ^ finrank ℝ E) ^ (1 / p.toReal) * |M|
    + 1)))) ^ finrank ℝ E|⁻¹ ^ (1 / p.toReal) ≤ ENNReal.ofReal ((2 ^ finrank ℝ E) ^ (1 / p.toReal)))
    (r₀ : ℝ) (hΩK : (↑Ω : Set E) ⊆ cthickening r₀ (↑Ω : Set E))
    (hTKΩ : (fun x ↦ c + (1 - min (1 / 2) (ε / (4 * (R * (2 ^ finrank ℝ E) ^ (1 / p.toReal) * |M| +
    1)))) • (x - c)) '' cthickening r₀ (↑Ω : Set E) ⊆ (↑Ω : Set E))
    (hTKm : MeasurableSet ((fun x ↦ c + (1 - min (1 / 2) (ε / (4 * (R * (2 ^ finrank ℝ E) ^ (1 /
    p.toReal) * |M| + 1)))) • (x - c)) '' cthickening r₀ (↑Ω : Set E))) {f : E → F}
    (hf : MemWkp μ Ω p 1 f) {j : ℕ}
    (hjα : eLpNorm ((bumpOfRadius E (1 / ((↑j : ℝ) + 1))).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ,
    μ] f - f) p (μ.restrict ((fun x ↦ c + (1 - min (1 / 2) (ε / (4 * (R * (2 ^ finrank ℝ E) ^ (1 /
    p.toReal) * |M| + 1)))) • (x - c)) '' cthickening r₀ (↑Ω : Set E))) ≤ ENNReal.ofReal (min 1 (ε /
    (4 * ((2 ^ finrank ℝ E) ^ (1 / p.toReal) + 1)))))
    (hψTKm : AEStronglyMeasurable ((bumpOfRadius E (1 / ((↑j : ℝ) + 1))).normed μ
    ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) (μ.restrict ((fun x ↦ c + (1 - min (1 / 2) (ε / (4 * (R *
    (2 ^ finrank ℝ E) ^ (1 / p.toReal) * |M| + 1)))) • (x - c)) '' cthickening r₀ (↑Ω : Set E))))
    (hχΩm : AEStronglyMeasurable (fun x ↦ ((bumpOfRadius E (1 / ((↑j : ℝ) + 1))).normed μ
    ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) (c + (1 - min (1 / 2) (ε / (4 * (R * (2 ^ finrank ℝ E) ^
    (1 / p.toReal) * |M| + 1)))) • (x - c))) (μ.restrict (↑Ω : Set E)))
    (hfT : AEStronglyMeasurable (fun x ↦ f (c + (1 - min (1 / 2) (ε / (4 * (R * (2 ^ finrank ℝ E) ^
    (1 / p.toReal) * |M| + 1)))) • (x - c))) (μ.restrict (↑Ω : Set E))) : eLpNorm (fun x ↦ f (c + (1
    - min (1 / 2) (ε / (4 * (R * (2 ^ finrank ℝ E) ^ (1 / p.toReal) * |M| + 1)))) • (x - c)) -
    ((bumpOfRadius E (1 / ((↑j : ℝ) + 1))).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) (c + (1 -
    min (1 / 2) (ε / (4 * (R * (2 ^ finrank ℝ E) ^ (1 / p.toReal) * |M| + 1)))) • (x - c))) p
    (μ.restrict (↑Ω : Set E)) ≤ ENNReal.ofReal ((2 ^ finrank ℝ E) ^ (1 / p.toReal)) * ENNReal.ofReal
    (min 1 (ε / (4 * ((2 ^ finrank ℝ E) ^ (1 / p.toReal) + 1)))) := by
  set n : ℕ := finrank ℝ E with hn_def
  set B : ℝ := ((2 : ℝ) ^ n) ^ (1 / p.toReal) with hB_def
  set η : ℝ := min (1 / 2) (ε / (4 * (R * B * |M| + 1))) with hη_def
  set a : ℝ := 1 - η with ha_def
  set T : E → E := fun x ↦ c + a • (x - c) with hT_def
  set cT : ℝ≥0∞ := ENNReal.ofReal |a ^ n|⁻¹ ^ (1 / p.toReal) with hcT_def
  set K : Set E := cthickening r₀ (Ω : Set E) with hK_def
  set TK : Set E := T '' K with hTK_def
  set φ : ℕ → ContDiffBump (0 : E) := fun n ↦ bumpOfRadius E (1 / ((n : ℝ) + 1)) with hφ_def
  set ψ : ℕ → E → F := fun j ↦ (φ j).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f with hψ_def
  set ε' : ℝ := min 1 (ε / (4 * (B + 1))) with hε'_def
  set χ : E → F := fun x ↦ ψ j (T x) with hχ_def
  calc eLpNorm (fun x ↦ f (T x) - χ x) p (μ.restrict Ω)
      ≤ cT * eLpNorm (f - ψ j) p (μ.restrict TK) := by
        have hm : AEStronglyMeasurable (fun x ↦ (f - ψ j) (c + a • (x - c)))
            (μ.restrict Ω) := hfT.sub hχΩm
        have hcomp := eLpNorm_comp_homothety_le (μ := μ) c ha0.ne' hp0 hp hΩm hTKm
          (fun x hx ↦ ⟨x, hΩK hx, rfl⟩) (g := f - ψ j)
          ((hf.aestronglyMeasurable.mono_measure (Measure.restrict_mono hTKΩ le_rfl)).sub hψTKm)
        exact hcomp
    _ ≤ ENNReal.ofReal B * ENNReal.ofReal ε' := by
        gcongr
        rw [eLpNorm_sub_comm]
        exact hjα

/-- **Rellich–Kondrachov on bounded convex sets, total boundedness**: for `Ω` bounded, convex and
open, `1 ≤ p < ∞`, `F` finite-dimensional and `M : ℝ`, the `Lᵖ(Ω)`-classes of the
`f ∈ W^{1,p}(Ω; F)` with `‖f‖_{Lᵖ(Ω)} ≤ M` and `‖Df‖_{Lᵖ(Ω)} ≤ M` form a totally bounded subset
of `Lᵖ(Ω; F)`. -/
theorem totallyBounded_setOf_memWkp_of_convex (hp : p ≠ ∞) (hΩc : Convex ℝ (Ω : Set E))
    (hΩb : Bornology.IsBounded (Ω : Set E)) (M : ℝ) :
    TotallyBounded {u : Lp F p (μ.restrict Ω) | ∃ f : E → F, MemWkp μ Ω p 1 f ∧
      eLpNorm f p (μ.restrict Ω) ≤ ENNReal.ofReal M ∧
      eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω) ≤ ENNReal.ofReal M ∧
      u =ᵐ[μ.restrict Ω] f} := by
  have hp1 : 1 ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hq0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hΩm : MeasurableSet (Ω : Set E) := Ω.isOpen.measurableSet
  rcases (Ω : Set E).eq_empty_or_nonempty with hΩe | ⟨c, hc⟩
  · refine (Set.Subsingleton.finite fun u _ v _ ↦ Lp.ext
      (ae_restrict_of_forall_mem hΩm fun x hx ↦ ?_)).totallyBounded
    rw [hΩe] at hx
    exact hx.elim
  obtain ⟨R, hR⟩ : ∃ R, ∀ x ∈ (Ω : Set E), ‖x - c‖ ≤ R := by
    obtain ⟨R, hR⟩ := hΩb.subset_closedBall c
    exact ⟨R, fun x hx ↦ by simpa [dist_eq_norm] using hR hx⟩
  have hR0 : 0 ≤ R := by simpa using hR c hc
  set n := finrank ℝ E
  set B : ℝ := ((2 : ℝ) ^ n) ^ (1 / p.toReal)
  have hB0 : 0 ≤ B := by positivity
  have hcint : c ∈ interior (Ω : Set E) := by rwa [Ω.isOpen.interior_eq]
  have hcl : IsCompact (closure (Ω : Set E)) := hΩb.isCompact_closure
  refine totallyBounded_of_forall_exists_dist_lt fun ε hε ↦ ?_
  -- the dilation ratio `a = 1 - η`
  set η : ℝ := min (1 / 2) (ε / (4 * (R * B * |M| + 1)))
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η ≤ 1 / 2 := min_le_left _ _
  set a : ℝ := 1 - η
  have ha0 : 0 < a := by simp only [a]; linarith
  have ha1 : a < 1 := by simp only [a]; linarith
  have ha2 : 1 / 2 ≤ a := by simp only [a]; linarith
  set T : E → E := fun x ↦ c + a • (x - c)
  have hTc : Continuous T :=
    continuous_const.add (continuous_const.smul (continuous_id.sub continuous_const))
  -- the constant of the change of variables under `T`
  set cT : ℝ≥0∞ := ENNReal.ofReal |a ^ n|⁻¹ ^ (1 / p.toReal)
  have hcT : cT ≤ ENNReal.ofReal B := by
    simp only [cT, B]
    rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
    refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) (by positivity)
    rw [abs_of_pos (pow_pos ha0 n), ← inv_pow]
    exact pow_le_pow_left₀ (by positivity) (by rw [inv_le_comm₀ ha0 two_pos]; linarith) n
  have hcT' : ENNReal.ofReal (a ^ n)⁻¹ ^ (1 / p.toReal) = cT := by
    simp only [cT, abs_of_pos (pow_pos ha0 n)]
  -- the dilation term is small
  have hsmall : ∀ D : ℝ≥0∞, D ≤ ENNReal.ofReal M → ENNReal.ofReal (R * (1 - a)) * cT * D ≤
      ENNReal.ofReal (ε / 4) := totallyBounded_setOf_memWkp_of_convex_hsmall M hR0 rfl rfl hB0 hε
      rfl hη0 hη1 rfl rfl hcT
  -- `T` maps a neighbourhood `K` of `closure Ω` into `Ω`
  have hTcl : ∀ y ∈ closure (Ω : Set E), T y ∈ (Ω : Set E) := fun y hy ↦ by
    have h := hΩc.add_smul_sub_mem_interior' hy hcint (t := 1 - a) ⟨by linarith, by linarith⟩
    rw [Ω.isOpen.interior_eq] at h
    convert h using 1
    simp only [T]
    module
  obtain ⟨r₀, hr₀, hr₀sub⟩ := hcl.exists_cthickening_subset_open (Ω.isOpen.preimage hTc) hTcl
  rw [cthickening_closure] at hr₀sub
  set K := cthickening r₀ (Ω : Set E)
  have hK : IsCompact K := isCompact_of_isClosed_isBounded isClosed_cthickening hΩb.cthickening
  have hKm : MeasurableSet K := isClosed_cthickening.measurableSet
  have hΩK : (Ω : Set E) ⊆ K := self_subset_cthickening _
  set TK := T '' K
  have hTK : IsCompact TK := hK.image hTc
  have hTKΩ : TK ⊆ Ω := by
    rintro _ ⟨x, hx, rfl⟩
    exact hr₀sub hx
  have hTKm : MeasurableSet TK := hTK.isClosed.measurableSet
  obtain ⟨δ₀, hδ₀, hTKδ⟩ := hTK.exists_subset_shrinkOpens hTKΩ
  set U := T ⁻¹' (shrinkOpens Ω δ₀ : Set E)
  have hU : IsOpen U := (shrinkOpens Ω δ₀).isOpen.preimage hTc
  have hKU : K ⊆ U := fun x hx ↦ hTKδ ⟨x, hx, rfl⟩
  have hT := totallyBounded_setOf_contDiffOn (μ := μ) (F := F) hp hΩb hΩm hU hr₀ hKU
    (B * (|M| + 1))
  refine ⟨_, hT, ?_⟩
  rintro u ⟨f, hf, hfM, hDfM, hu⟩
  -- mollify `f` and pick a scale `j`
  set φ : ℕ → ContDiffBump (0 : E) := fun n ↦ bumpOfRadius E (1 / ((n : ℝ) + 1))
  have hφ : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0) :=
    (tendsto_bumpOfRadius_rOut E).comp (tendsto_nhdsWithin_iff.2
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        .of_forall fun _ ↦ Set.mem_Ioi.2 Nat.one_div_pos_of_nat⟩)
  set ψ : ℕ → E → F := fun j ↦ (φ j).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f
  have hloc : LocallyIntegrableOn f Ω μ := locallyIntegrableOn_of_memLp_restrict hf.memLp hp1
  have hα := tendsto_eLpNorm_restrict_normed_convolution_sub (μ := μ) hTK hTKΩ hφ hp1 hp
    hf.memLp
  have hβ := hf.tendsto_eLpNorm_restrict_iteratedFDeriv_normed_convolution_sub hp1 hp hTK hTKΩ
    hφ le_rfl
  set ε' : ℝ := min 1 (ε / (4 * (B + 1)))
  have hε' : 0 < ε' := lt_min one_pos (by positivity)
  obtain ⟨j, hjδ, hjα, hjβ⟩ := ((hφ.eventually (Iio_mem_nhds hδ₀)).and
    ((ENNReal.tendsto_nhds_zero.1 hα _ (ENNReal.ofReal_pos.2 hε')).and
      (ENNReal.tendsto_nhds_zero.1 hβ _ (ENNReal.ofReal_pos.2 one_pos)))).exists
  have hjδ' : (φ j).rOut ≤ δ₀ := le_of_lt hjδ
  have hψs : ContDiffOn ℝ 1 (ψ j) (shrinkOpens Ω δ₀) :=
    ((contDiffOn_normed_convolution (φ j) hloc).of_le
      (by exact_mod_cast le_top)).mono (shrinkOpens_anti hjδ')
  -- the approximant `χ = ψ j ∘ T`, smooth on `U ⊇ K`
  set χ : E → F := fun x ↦ ψ j (T x)
  have hTsmooth : ContDiff ℝ 1 T :=
    contDiff_const.add (contDiff_const.smul (contDiff_id.sub contDiff_const))
  have hχ : ContDiffOn ℝ 1 χ U := hψs.comp hTsmooth.contDiffOn fun x hx ↦ hx
  have hψTK : ContinuousOn (ψ j) TK := hψs.continuousOn.mono hTKδ
  have hfTK : AEStronglyMeasurable f (μ.restrict TK) :=
    hf.aestronglyMeasurable.mono_measure (Measure.restrict_mono hTKΩ le_rfl)
  have hMaps : ∀ x ∈ K, c + a • (x - c) ∈ TK := fun x hx ↦ ⟨x, hx, rfl⟩
  have hM1 : ENNReal.ofReal B * (ENNReal.ofReal 1 + ENNReal.ofReal M) ≤
      ENNReal.ofReal (B * (|M| + 1)) :=
    calc ENNReal.ofReal B * (ENNReal.ofReal 1 + ENNReal.ofReal M)
        ≤ ENNReal.ofReal B * (ENNReal.ofReal 1 + ENNReal.ofReal |M|) := by
          gcongr; exact le_abs_self M
      _ = ENNReal.ofReal (B * (|M| + 1)) := by
          rw [← ENNReal.ofReal_add zero_le_one (abs_nonneg _), ← ENNReal.ofReal_mul hB0,
            add_comm (1 : ℝ)]
  have hχKm : AEStronglyMeasurable χ (μ.restrict K) :=
    (hχ.continuousOn.mono hKU).aestronglyMeasurable hKm
  have hχpull : AEStronglyMeasurable (fun x ↦ ψ j (c + a • (x - c))) (μ.restrict K) := hχKm
  have hψTKm := hψTK.aestronglyMeasurable (μ := μ) hTKm
  have hχK : eLpNorm χ p (μ.restrict K) ≤ ENNReal.ofReal (B * (|M| + 1)) :=
      totallyBounded_setOf_memWkp_of_convex_hχK hp hp1 hp0 R ε ha0 hcT r₀ hKm hTKΩ hTKm hfM hjα
      hMaps hM1 hψTKm
  -- the differential of `χ`
  have hderiv : ∀ x ∈ U, fderiv ℝ χ x = a • fderiv ℝ (ψ j) (T x) := by
    intro x hx
    have hTd : HasFDerivAt T (a • ContinuousLinearMap.id ℝ E) x :=
      (((hasFDerivAt_id x).sub_const c).const_smul a).const_add c
    have hψd : DifferentiableAt ℝ (ψ j) (T x) :=
      (hψs.differentiableOn one_ne_zero).differentiableAt
        ((shrinkOpens Ω δ₀).isOpen.mem_nhds hx)
    rw [show χ = ψ j ∘ T from rfl, fderiv_comp x hψd hTd.differentiableAt, hTd.fderiv]
    ext v
    simp
  have hDψ : ContinuousOn (fderiv ℝ (ψ j)) (shrinkOpens Ω δ₀) :=
    hψs.continuousOn_fderiv_of_isOpen (shrinkOpens Ω δ₀).isOpen le_rfl
  have hDψTKm := (hDψ.mono hTKδ).aestronglyMeasurable (μ := μ) hTKm
  have hDψTm : AEStronglyMeasurable (fun x ↦ fderiv ℝ (ψ j) (T x)) (μ.restrict K) :=
    ((hDψ.comp hTc.continuousOn (fun _ hx ↦ hx)).mono hKU).aestronglyMeasurable hKm
  have hDψpull : AEStronglyMeasurable (fun x ↦ fderiv ℝ (ψ j) (c + a • (x - c)))
      (μ.restrict K) := hDψTm
  have hDχm := ((hχ.continuousOn_fderiv_of_isOpen hU le_rfl).mono hKU).aestronglyMeasurable
    (μ := μ) hKm
  have hD1 : ContinuousOn (iteratedFDeriv ℝ 1 (ψ j)) TK := by
    have h1 : iteratedFDeriv ℝ 1 (ψ j) = fun x ↦
        (continuousMultilinearCurryFin1 ℝ E F).symm (fderiv ℝ (ψ j) x) := by
      ext x m
      simp
    rw [h1]
    exact ((continuousMultilinearCurryFin1 ℝ E F).symm.continuous.comp_continuousOn
      hDψ).mono hTKδ
  have hDχK : eLpNorm (fderiv ℝ χ) p (μ.restrict K) ≤ ENNReal.ofReal (B * (|M| + 1)) :=
      totallyBounded_setOf_memWkp_of_convex_hDχK hp hp1 hp0 R ε ha0 ha1 hcT r₀ hKm hTKΩ hTKm δ₀ hKU
      hDfM hjβ hMaps hM1 hderiv hDψTKm hDχm hD1
  -- `χ` is a member of the totally bounded family, and is close to `f`
  have hχΩm : AEStronglyMeasurable χ (μ.restrict Ω) :=
    (hχ.continuousOn.mono (hΩK.trans hKU)).aestronglyMeasurable hΩm
  have hχmem : MemLp χ p (μ.restrict Ω) :=
    (memLp_iff_eLpNorm_of_ne_zero hp0).2 <|
      ((eLpNorm_mono_measure _ (Measure.restrict_mono hΩK le_rfl)).trans hχK).trans_lt
      ENNReal.ofReal_lt_top
  refine ⟨hχmem.toLp χ, ⟨χ, hχ, hχK, hDχK, hχmem.coeFn_toLp⟩, ?_⟩
  have hfT : AEStronglyMeasurable (fun x ↦ f (T x)) (μ.restrict Ω) :=
    AEStronglyMeasurable.comp_homothety Ω.isOpen.measurableSet hf.aestronglyMeasurable c ha0.ne'
      fun x hx ↦ hTKΩ ⟨x, hΩK hx, rfl⟩
  have hae : ⇑u - ⇑(hχmem.toLp χ) =ᵐ[μ.restrict Ω]
      (fun x ↦ f x - f (T x)) + fun x ↦ f (T x) - χ x := by
    filter_upwards [hu, hχmem.coeFn_toLp] with x h1 h2
    simp only [Pi.sub_apply, Pi.add_apply, h1, h2]
    abel
  have hdil := hf.eLpNorm_sub_comp_homothety_le hp1 hp hΩc hc hR ha0 ha1.le
  rw [hcT'] at hdil
  have h2 : eLpNorm (fun x ↦ f (T x) - χ x) p (μ.restrict Ω) ≤ ENNReal.ofReal B * ENNReal.ofReal ε'
      := totallyBounded_setOf_memWkp_of_convex_h2 hp M hp0 hΩm c R ε ha0 hcT r₀ hΩK hTKΩ hTKm hf hjα
      hψTKm hχΩm hfT
  have htot : eLpNorm ((fun x ↦ f x - f (T x)) + fun x ↦ f (T x) - χ x) p (μ.restrict Ω) ≤
      ENNReal.ofReal (ε / 4) + ENNReal.ofReal B * ENNReal.ofReal ε' :=
    (eLpNorm_add_le hp1).trans
      (add_le_add (hdil.trans (hsmall _ hDfM)) h2)
  rw [Lp.dist_def, eLpNorm_congr_ae hae]
  have hBε : B * ε' ≤ ε / 4 :=
    calc B * ε' ≤ B * (ε / (4 * (B + 1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) hB0
      _ ≤ (B + 1) * (ε / (4 * (B + 1))) := by gcongr; linarith
      _ = ε / 4 := by field_simp
  calc (eLpNorm ((fun x ↦ f x - f (T x)) + fun x ↦ f (T x) - χ x) p (μ.restrict Ω)).toReal
      ≤ (ENNReal.ofReal (ε / 4) + ENNReal.ofReal B * ENNReal.ofReal ε').toReal :=
        ENNReal.toReal_mono (by finiteness) htot
    _ = ε / 4 + B * ε' := by
        rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal hB0,
          ENNReal.toReal_ofReal hε'.le]
    _ < ε := by linarith

/-- **Rellich–Kondrachov on bounded convex sets, sequence form**: for `Ω` bounded, convex and open,
`1 ≤ p < ∞` and `F` finite-dimensional, a sequence `fₙ ∈ W^{1,p}(Ω; F)` with `‖fₙ‖_{Lᵖ(Ω)} ≤ M`
and `‖Dfₙ‖_{Lᵖ(Ω)} ≤ M` has a subsequence converging in `Lᵖ(Ω; F)`. -/
theorem MemWkp.exists_subseq_tendsto_eLpNorm_of_convex (hp : p ≠ ∞)
    (hΩc : Convex ℝ (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E)) {f : ℕ → E → F}
    (hf : ∀ n, MemWkp μ Ω p 1 (f n)) {M : ℝ}
    (hfM : ∀ n, eLpNorm (f n) p (μ.restrict Ω) ≤ ENNReal.ofReal M)
    (hDfM : ∀ n, eLpNorm (weakIteratedFDeriv μ Ω 1 (f n)) p (μ.restrict Ω) ≤ ENNReal.ofReal M) :
    ∃ (g : E → F) (φ : ℕ → ℕ), StrictMono φ ∧ MemLp g p (μ.restrict Ω) ∧
      Tendsto (fun n ↦ eLpNorm (f (φ n) - g) p (μ.restrict Ω)) atTop (𝓝 0) :=
  exists_subseq_tendsto_eLpNorm_of_totallyBounded
    (totallyBounded_setOf_memWkp_of_convex (μ := μ) (F := F) hp hΩc hΩb M)
    (fun n ↦ (hf n).memLp) fun n ↦ ⟨f n, hf n, hfM n, hDfM n, (hf n).memLp.coeFn_toLp⟩

end Unbundled

/-! ### The bundled spaces -/

section BundledReduction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The image of the ball of radius `R` of `W^{1,p}(Ω; F)` in `Lᵖ(Ω; F)` lies in the set of
`Lᵖ(Ω)`-classes of the `f ∈ W^{1,p}(Ω; F)` with `‖f‖_{Lᵖ}, ‖Df‖_{Lᵖ} ≤ R`. -/
theorem WkpSpace.toLp_mem_setOf_memWkp {R : ℝ} {u : WkpSpace μ Ω p 1 F} (hu : ‖u‖ ≤ R) :
    u.toLp ∈ {v : Lp F p (μ.restrict Ω) | ∃ f : E → F, MemWkp μ Ω p 1 f ∧
      eLpNorm f p (μ.restrict Ω) ≤ ENNReal.ofReal R ∧
      eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω) ≤ ENNReal.ofReal R ∧
      v =ᵐ[μ.restrict Ω] f} := by
  refine ⟨u, u.memWkp, ?_, ?_, EventuallyEq.rfl⟩
  · rw [WkpSpace.coeFn_def, ← Lp.eNorm_def, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((WkpSpace.norm_toLp_le u).trans hu)
  · calc eLpNorm (weakIteratedFDeriv μ Ω 1 u) p (μ.restrict Ω)
        ≤ ‖WkpSpace.derivLp 1 le_rfl u‖ₑ := by
          rw [WkpSpace.enorm_derivLp]
          exact eLpNorm_mono (u.memWkp.memLp_weakIteratedFDeriv le_rfl).aestronglyMeasurable
            fun x ↦ FrobeniusMultilinear.norm_le_norm_toFrobenius _
      _ ≤ ENNReal.ofReal R := by
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal ((WkpSpace.norm_derivLp_le 1 le_rfl u).trans hu)

/-- **A compact inclusion `W^{1,p}(Ω) → Lᵖ(Ω)` from total boundedness**: if, for every `R`, the
`Lᵖ(Ω)`-classes of the `f ∈ W^{1,p}(Ω; F)` with `‖f‖_{Lᵖ(Ω)}, ‖Df‖_{Lᵖ(Ω)} ≤ R` form a totally
bounded set, then the inclusion `W^{1,p}(Ω; F) → Lᵖ(Ω; F)` is a compact operator. -/
theorem WkpSpace.isCompactOperator_toLpCLM_of_totallyBounded
    (hT : ∀ R : ℝ, TotallyBounded {v : Lp F p (μ.restrict Ω) | ∃ f : E → F, MemWkp μ Ω p 1 f ∧
      eLpNorm f p (μ.restrict Ω) ≤ ENNReal.ofReal R ∧
      eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω) ≤ ENNReal.ofReal R ∧
      v =ᵐ[μ.restrict Ω] f}) :
    IsCompactOperator (WkpSpace.toLpCLM ℝ μ Ω p 1 F) := by
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall
    (WkpSpace.toLpCLM ℝ μ Ω p 1 F).toLinearMap one_pos).2 ?_
  refine ((hT 1).subset ?_).closure.isCompact_of_isClosed isClosed_closure
  rintro _ ⟨u, hu, rfl⟩
  exact WkpSpace.toLp_mem_setOf_memWkp (mem_closedBall_zero_iff.1 hu)

/-- **Bounded sequences of `W^{1,p}(Ω)` subconverge in `Lᵖ(Ω)`** under the total boundedness
hypothesis of `PDEResLib.WkpSpace.isCompactOperator_toLpCLM_of_totallyBounded`. -/
theorem WkpSpace.exists_subseq_tendsto_toLp_of_totallyBounded
    (hT : ∀ R : ℝ, TotallyBounded {v : Lp F p (μ.restrict Ω) | ∃ f : E → F, MemWkp μ Ω p 1 f ∧
      eLpNorm f p (μ.restrict Ω) ≤ ENNReal.ofReal R ∧
      eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω) ≤ ENNReal.ofReal R ∧
      v =ᵐ[μ.restrict Ω] f})
    (u : ℕ → WkpSpace μ Ω p 1 F) {C : ℝ} (hC : ∀ n, ‖u n‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (a : Lp F p (μ.restrict Ω)), StrictMono φ ∧
      Tendsto (fun n ↦ (u (φ n)).toLp) atTop (𝓝 a) := by
  obtain ⟨a, -, φ, hφ, hlim⟩ := ((hT C).closure.isCompact_of_isClosed isClosed_closure
    ).tendsto_subseq fun n ↦ subset_closure (WkpSpace.toLp_mem_setOf_memWkp (hC n))
  exact ⟨φ, a, hφ, hlim⟩

/-- **Weak convergence in `Lᵖ` of a bounded sequence of `W^{1,p}` is strong** under the total
boundedness hypothesis of `PDEResLib.WkpSpace.isCompactOperator_toLpCLM_of_totallyBounded`. -/
theorem WkpSpace.tendsto_toLp_of_forall_dual_of_totallyBounded
    (hT : ∀ R : ℝ, TotallyBounded {v : Lp F p (μ.restrict Ω) | ∃ f : E → F, MemWkp μ Ω p 1 f ∧
      eLpNorm f p (μ.restrict Ω) ≤ ENNReal.ofReal R ∧
      eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω) ≤ ENNReal.ofReal R ∧
      v =ᵐ[μ.restrict Ω] f})
    (u : ℕ → WkpSpace μ Ω p 1 F) {C : ℝ} (hC : ∀ n, ‖u n‖ ≤ C) (a : Lp F p (μ.restrict Ω))
    (hweak : ∀ ℓ : StrongDual ℝ (Lp F p (μ.restrict Ω)),
      Tendsto (fun n ↦ ℓ (u n).toLp) atTop (𝓝 (ℓ a))) :
    Tendsto (fun n ↦ (u n).toLp) atTop (𝓝 a) :=
  tendsto_of_totallyBounded_of_forall_dual (hT C)
    (fun n ↦ WkpSpace.toLp_mem_setOf_memWkp (hC n)) hweak

end BundledReduction

section Bundled

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Rellich–Kondrachov on bounded convex sets, operator form**: for `Ω` bounded, convex and open,
`1 ≤ p < ∞` and `F` finite-dimensional, the inclusion `W^{1,p}(Ω; F) → Lᵖ(Ω; F)` is a compact
operator. -/
theorem WkpSpace.isCompactOperator_toLpCLM_of_convex (hp : p ≠ ∞) (hΩc : Convex ℝ (Ω : Set E))
    (hΩb : Bornology.IsBounded (Ω : Set E)) :
    IsCompactOperator (WkpSpace.toLpCLM ℝ μ Ω p 1 F) :=
  WkpSpace.isCompactOperator_toLpCLM_of_totallyBounded
    (totallyBounded_setOf_memWkp_of_convex hp hΩc hΩb)

/-- **Rellich–Kondrachov on bounded convex sets, bundled sequence form**: for `Ω` bounded, convex
and open, `1 ≤ p < ∞` and `F` finite-dimensional, every bounded sequence of `W^{1,p}(Ω; F)` has a
subsequence whose classes converge in `Lᵖ(Ω; F)`. -/
theorem WkpSpace.exists_subseq_tendsto_toLp_of_convex (hp : p ≠ ∞)
    (hΩc : Convex ℝ (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E))
    (u : ℕ → WkpSpace μ Ω p 1 F) {C : ℝ} (hC : ∀ n, ‖u n‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (a : Lp F p (μ.restrict Ω)), StrictMono φ ∧
      Tendsto (fun n ↦ (u (φ n)).toLp) atTop (𝓝 a) :=
  WkpSpace.exists_subseq_tendsto_toLp_of_totallyBounded
    (totallyBounded_setOf_memWkp_of_convex hp hΩc hΩb) u hC

/-- **Rellich–Kondrachov on balls**: for every ball `B(x₀, r)` of the norm of `E`, `1 ≤ p < ∞` and
`F` finite-dimensional, the inclusion `W^{1,p}(B(x₀, r); F) → Lᵖ(B(x₀, r); F)` is compact. -/
theorem WkpSpace.isCompactOperator_toLpCLM_ball (hp : p ≠ ∞) (x₀ : E) (r : ℝ) :
    IsCompactOperator (WkpSpace.toLpCLM ℝ μ ⟨ball x₀ r, isOpen_ball⟩ p 1 F) :=
  WkpSpace.isCompactOperator_toLpCLM_of_convex hp (convex_ball x₀ r) isBounded_ball

/-- **Weak convergence in `Lᵖ` of a bounded sequence of `W^{1,p}` is strong** on bounded convex
sets: for `1 ≤ p < ∞` and `F` finite-dimensional, a bounded sequence of `W^{1,p}(Ω; F)` whose
classes converge to `a` weakly in `Lᵖ(Ω; F)` converges to `a` in `Lᵖ(Ω; F)`. -/
theorem WkpSpace.tendsto_toLp_of_convex_of_forall_dual (hp : p ≠ ∞)
    (hΩc : Convex ℝ (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E))
    (u : ℕ → WkpSpace μ Ω p 1 F) {C : ℝ} (hC : ∀ n, ‖u n‖ ≤ C) (a : Lp F p (μ.restrict Ω))
    (hweak : ∀ ℓ : StrongDual ℝ (Lp F p (μ.restrict Ω)),
      Tendsto (fun n ↦ ℓ (u n).toLp) atTop (𝓝 (ℓ a))) :
    Tendsto (fun n ↦ (u n).toLp) atTop (𝓝 a) :=
  WkpSpace.tendsto_toLp_of_forall_dual_of_totallyBounded
    (totallyBounded_setOf_memWkp_of_convex hp hΩc hΩb) u hC a hweak

end Bundled

section HilbertReduction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {Ω : Opens E}

/-- **Weak convergence in `L²` of a bounded sequence of `H¹` is strong** under the total
boundedness hypothesis of `PDEResLib.WkpSpace.isCompactOperator_toLpCLM_of_totallyBounded`
(`p = 2`): a bounded sequence `uₙ` of `H¹(Ω; F)` with `⟪uₙ, g⟫_{L²} → ⟪a, g⟫_{L²}` for every
`g ∈ L²(Ω; F)` converges to `a` in `L²(Ω; F)`. -/
theorem WkpSpace.tendsto_toLp_of_inner_of_totallyBounded
    (hT : ∀ R : ℝ, TotallyBounded {v : Lp F 2 (μ.restrict Ω) | ∃ f : E → F, MemWkp μ Ω 2 1 f ∧
      eLpNorm f 2 (μ.restrict Ω) ≤ ENNReal.ofReal R ∧
      eLpNorm (weakIteratedFDeriv μ Ω 1 f) 2 (μ.restrict Ω) ≤ ENNReal.ofReal R ∧
      v =ᵐ[μ.restrict Ω] f})
    (u : ℕ → WkpSpace μ Ω 2 1 F) {C : ℝ} (hC : ∀ n, ‖u n‖ ≤ C) (a : Lp F 2 (μ.restrict Ω))
    (hweak : ∀ g : Lp F 2 (μ.restrict Ω),
      Tendsto (fun n ↦ inner ℝ (u n).toLp g) atTop (𝓝 (inner ℝ a g))) :
    Tendsto (fun n ↦ (u n).toLp) atTop (𝓝 a) := by
  refine WkpSpace.tendsto_toLp_of_forall_dual_of_totallyBounded hT u hC a fun ℓ ↦ ?_
  set g := (InnerProductSpace.toDual ℝ (Lp F 2 (μ.restrict Ω))).symm ℓ
  have h : ∀ v, ℓ v = inner ℝ v g := fun v ↦ by
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  simp_rw [h]
  exact hweak g

end HilbertReduction

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {Ω : Opens E}

/-- **Weak convergence in `L²` of a bounded sequence of `H¹` is strong** on bounded convex sets:
for a finite-dimensional inner-product space `F`, a bounded sequence `uₙ` of `H¹(Ω; F)` with
`⟪uₙ, g⟫_{L²} → ⟪a, g⟫_{L²}` for every `g ∈ L²(Ω; F)` converges to `a` in `L²(Ω; F)`. -/
theorem WkpSpace.tendsto_toLp_of_convex_of_inner (hΩc : Convex ℝ (Ω : Set E))
    (hΩb : Bornology.IsBounded (Ω : Set E)) (u : ℕ → WkpSpace μ Ω 2 1 F) {C : ℝ}
    (hC : ∀ n, ‖u n‖ ≤ C) (a : Lp F 2 (μ.restrict Ω))
    (hweak : ∀ g : Lp F 2 (μ.restrict Ω),
      Tendsto (fun n ↦ inner ℝ (u n).toLp g) atTop (𝓝 (inner ℝ a g))) :
    Tendsto (fun n ↦ (u n).toLp) atTop (𝓝 a) :=
  WkpSpace.tendsto_toLp_of_inner_of_totallyBounded
    (totallyBounded_setOf_memWkp_of_convex ENNReal.ofNat_ne_top hΩc hΩb) u hC a hweak

end Hilbert

end PDEResLib

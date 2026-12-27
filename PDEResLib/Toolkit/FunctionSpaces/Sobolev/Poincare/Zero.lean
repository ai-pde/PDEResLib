import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.SobolevInequality.TestFunctionBound
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Poincare.Slab

/-!
# The Poincaré inequality on `W₀^{1,p}(Ω; F)`

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `F` a real
Banach space, `Ω ⊆ E` open and `1 ≤ p ≤ ∞`. If `Ω` lies in the slab `{a ≤ ℓ x ≤ b}` for a
continuous linear functional `ℓ` and `ℓ v = 1`, every `f ∈ W₀^{1,p}(Ω; F)` satisfies
`‖f‖_{Lᵖ(Ω)} ≤ (b - a) ‖∂_v f‖_{Lᵖ(Ω)}`, where `∂_v f = Df (·) v` is the weak derivative along `v`.
For bounded `Ω` this gives `‖f‖_{Lᵖ(Ω)} ≤ C ‖Df‖_{Lᵖ(Ω)}`.

## Main results

* `PDEResLib.MemWkpZero.eLpNorm_le_of_subset_slab`: `‖f‖_{Lᵖ(Ω)} ≤ (b - a) ‖∂_v f‖_{Lᵖ(Ω)}` for
  `Ω ⊆ {a ≤ ℓ ≤ b}`; `PDEResLib.MemWkpZero.eLpNorm_le_of_subset_abs_le`: the constant `2R` for
  `Ω ⊆ {|ℓ| ≤ R}`; `PDEResLib.MemWkpZero.eLpNorm_le_of_subset_slab'`: the same bound with the full
  weak differential, `‖f‖_{Lᵖ(Ω)} ≤ (b - a) ‖v‖ ‖Df‖_{Lᵖ(Ω)}` (operator norm).
* `PDEResLib.MemWkpZero.eLpNorm_le_of_subset_closedBall`: `‖f‖_{Lᵖ(Ω)} ≤ 2r ‖Df‖_{Lᵖ(Ω)}` for
  `Ω ⊆ closedBall c r`, and `PDEResLib.exists_eLpNorm_le_of_isBounded`: for bounded `Ω` there is
  `C > 0` with `‖f‖_{Lᵖ(Ω)} ≤ C ‖Df‖_{Lᵖ(Ω)}` on `W₀^{1,p}(Ω; F)`.
* Bundled forms (inner-product space `E`, derivatives in the norm of `FrobeniusMultilinear`):
  `PDEResLib.WkpZero.exists_norm_toLp_le_of_isBounded` (`‖u‖_{Lᵖ} ≤ C ‖Du‖_{Lᵖ}` on
  `WkpZero μ Ω p 1 F ⊆ W^{1,p}(Ω; F)`, any Banach space `F`) and
  `PDEResLib.HkZero.exists_norm_toLp_sq_le_of_isBounded` (`‖u‖²_{L²} ≤ C ‖Du‖²_{L²}` on `H¹₀(Ω; F)`,
  Hilbert space `F`: the hypothesis form of the Lax–Milgram theory).

## Implementation notes

The bound for test functions (`Sobolev/Poincare/Slab.lean`) extends to `W₀^{1,p}(Ω; F)` by
`PDEResLib.MemWkpZero.eLpNorm_le_of_forall_testFunction`
(`Sobolev/Embeddings/SobolevInequality/TestFunctionBound.lean`). The bounded case needs `E`
nontrivial: on `E = {0}` the constant `1` lies in `W₀^{1,p}` and has zero differential.
-/

open MeasureTheory Set Filter Topology TopologicalSpace Distributions
open scoped ENNReal

namespace PDEResLib

section Slab

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {Ω : Opens E} {p : ℝ≥0∞} {f : E → F}

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- The order-`0` derivatives measure the values: `‖D⁰φ x - D⁰f x‖ = ‖φ x - f x‖`. -/
theorem norm_iteratedFDeriv_zero_sub_weakIteratedFDeriv_zero (φ : E → F) (x : E) :
    ‖iteratedFDeriv ℝ 0 φ x - weakIteratedFDeriv μ Ω 0 f x‖ = ‖φ x - f x‖ := by
  rw [iteratedFDeriv_zero_eq_comp, weakIteratedFDeriv_zero_apply, Function.comp_apply, ← map_sub,
    LinearIsometryEquiv.norm_map]

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- The order-`1` derivatives dominate the derivatives along `v`:
`‖Dφ x v - Df x v‖ ≤ ‖v‖ ‖D¹φ x - D¹f x‖`. -/
theorem norm_fderiv_apply_sub_weakIteratedFDeriv_le (φ : E → F) (x v : E) :
    ‖fderiv ℝ φ x v - weakIteratedFDeriv μ Ω 1 f x (fun _ => v)‖ ≤
      ‖v‖ * ‖iteratedFDeriv ℝ 1 φ x - weakIteratedFDeriv μ Ω 1 f x‖ := by
  have h := (iteratedFDeriv ℝ 1 φ x - weakIteratedFDeriv μ Ω 1 f x).le_opNorm fun _ => v
  simpa [iteratedFDeriv_one_apply, mul_comm] using h

/-- **Poincaré inequality on `W₀^{1,p}` in a slab**: if `Ω ⊆ {a ≤ ℓ x ≤ b}` and `ℓ v = 1`, then
`‖f‖_{Lᵖ(Ω)} ≤ (b - a) ‖∂_v f‖_{Lᵖ(Ω)}` for every `f ∈ W₀^{1,p}(Ω; F)`, `1 ≤ p ≤ ∞`, where
`∂_v f x = D f x v` is the weak derivative along `v`. -/
theorem MemWkpZero.eLpNorm_le_of_subset_slab (hf : MemWkpZero μ Ω p 1 f) (hp : 1 ≤ p)
    (ℓ : E →L[ℝ] ℝ) {v : E} (hv : ℓ v = 1) {a b : ℝ} (hΩ : (Ω : Set E) ⊆ ℓ ⁻¹' Icc a b) :
    eLpNorm f p (μ.restrict Ω) ≤ ENNReal.ofReal (b - a) *
      eLpNorm (fun x => weakIteratedFDeriv μ Ω 1 f x (fun _ => v)) p (μ.restrict Ω) := by
  have key := hf.eLpNorm_le_of_forall_testFunction (q := p) hp Measure.AbsolutelyContinuous.rfl
    (Nat.zero_le 1) (continuousMultilinearCurryFin0 ℝ E F : (E [×0]→L[ℝ] F) →L[ℝ] F)
    (Finset.univ : Finset Unit) (j := fun _ => 1) (fun _ _ => le_rfl)
    (fun _ => ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => E) F fun _ => v)
    (fun _ => Real.toNNReal (b - a)) fun φ => ?_
  · simpa [ENNReal.ofReal] using key
  · simpa [ENNReal.ofReal, iteratedFDeriv_one_apply] using
      eLpNorm_testFunction_le_of_subset_slab φ ℓ hv hΩ hp

/-- **Poincaré inequality on `W₀^{1,p}` in a symmetric slab**: if `Ω ⊆ {|ℓ x| ≤ R}` and
`ℓ v = 1`, then `‖f‖_{Lᵖ(Ω)} ≤ 2R ‖∂_v f‖_{Lᵖ(Ω)}` for every `f ∈ W₀^{1,p}(Ω; F)`,
`1 ≤ p ≤ ∞`. -/
theorem MemWkpZero.eLpNorm_le_of_subset_abs_le (hf : MemWkpZero μ Ω p 1 f) (hp : 1 ≤ p)
    (ℓ : E →L[ℝ] ℝ) {v : E} (hv : ℓ v = 1) {R : ℝ} (hΩ : (Ω : Set E) ⊆ {x | |ℓ x| ≤ R}) :
    eLpNorm f p (μ.restrict Ω) ≤ ENNReal.ofReal (2 * R) *
      eLpNorm (fun x => weakIteratedFDeriv μ Ω 1 f x (fun _ => v)) p (μ.restrict Ω) := by
  have h := hf.eLpNorm_le_of_subset_slab hp ℓ hv (a := -R) (b := R)
    fun x hx => abs_le.1 (hΩ hx)
  rwa [sub_neg_eq_add, ← two_mul] at h

/-- **Poincaré inequality on `W₀^{1,p}` in a slab, full differential**: if `Ω ⊆ {a ≤ ℓ x ≤ b}`
and `ℓ v = 1`, then `‖f‖_{Lᵖ(Ω)} ≤ (b - a) ‖v‖ ‖Df‖_{Lᵖ(Ω)}` (operator norm). -/
theorem MemWkpZero.eLpNorm_le_of_subset_slab' (hf : MemWkpZero μ Ω p 1 f) (hp : 1 ≤ p)
    (ℓ : E →L[ℝ] ℝ) {v : E} (hv : ℓ v = 1) {a b : ℝ} (hΩ : (Ω : Set E) ⊆ ℓ ⁻¹' Icc a b) :
    eLpNorm f p (μ.restrict Ω) ≤
      ENNReal.ofReal ((b - a) * ‖v‖) * eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω) := by
  refine (hf.eLpNorm_le_of_subset_slab hp ℓ hv hΩ).trans ?_
  rcases le_or_gt a b with hab | hab
  · rw [ENNReal.ofReal_mul (by linarith), mul_assoc]
    gcongr
    have hm := (hf.memWkp.memLp_weakIteratedFDeriv le_rfl).aestronglyMeasurable
    have hvm := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => E) F
      (fun _ => v)).continuous.comp_aestronglyMeasurable hm
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hvm (Eventually.of_forall fun x => ?_) p
    have h := (weakIteratedFDeriv μ Ω 1 f x).le_opNorm fun _ => v
    simpa [mul_comm] using h
  · simp [ENNReal.ofReal_of_nonpos (by linarith : b - a ≤ 0)]

/-- **Poincaré inequality on `W₀^{1,p}` in a ball**: if `E` is nontrivial and
`Ω ⊆ closedBall c r`, then `‖f‖_{Lᵖ(Ω)} ≤ 2r ‖Df‖_{Lᵖ(Ω)}` (operator norm) for every
`f ∈ W₀^{1,p}(Ω; F)`, `1 ≤ p ≤ ∞`. -/
theorem MemWkpZero.eLpNorm_le_of_subset_closedBall [Nontrivial E] (hf : MemWkpZero μ Ω p 1 f)
    (hp : 1 ≤ p) {c : E} {r : ℝ} (hΩ : (Ω : Set E) ⊆ Metric.closedBall c r) :
    eLpNorm f p (μ.restrict Ω) ≤
      ENNReal.ofReal (2 * r) * eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  obtain ⟨ℓ, hℓv, hΩℓ⟩ := exists_subset_slab_of_subset_closedBall hv hΩ
  have h := hf.eLpNorm_le_of_subset_slab' hp ℓ hℓv hΩℓ
  rwa [show (ℓ c + r / ‖v‖ - (ℓ c - r / ‖v‖)) * ‖v‖ = 2 * r by
    field_simp [norm_ne_zero_iff.2 hv]; ring] at h

/-- **Poincaré inequality on `W₀^{1,p}` for bounded `Ω`**: if `E` is nontrivial and `Ω` is bounded,
there is `C > 0` with `‖f‖_{Lᵖ(Ω)} ≤ C ‖Df‖_{Lᵖ(Ω)}` (operator norm) for every
`f ∈ W₀^{1,p}(Ω; F)` and every `1 ≤ p ≤ ∞`. -/
theorem exists_eLpNorm_le_of_isBounded [Nontrivial E] (hΩ : Bornology.IsBounded (Ω : Set E)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℝ≥0∞) (f : E → F), 1 ≤ p → MemWkpZero μ Ω p 1 f →
      eLpNorm f p (μ.restrict Ω) ≤
        ENNReal.ofReal C * eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω) := by
  obtain ⟨r, hr, hΩr⟩ := hΩ.subset_closedBall_lt 0 0
  exact ⟨2 * r, by positivity, fun p f hp hf => hf.eLpNorm_le_of_subset_closedBall hp hΩr⟩

end Slab

/-! ### The bundled spaces -/

section Bundled

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {Ω : Opens E}

/-- **Poincaré inequality on the bundled `W₀^{1,p}(Ω; F)`, `Ω` bounded**: if `E` is nontrivial and
`Ω` is bounded, there is `C > 0` with `‖u‖_{Lᵖ(Ω)} ≤ C ‖Du‖_{Lᵖ(Ω)}` for every
`u ∈ W₀^{1,p}(Ω; F)`, the differential being measured pointwise in the norm of
`FrobeniusMultilinear` (the Frobenius norm for Hilbert-valued `F`). -/
theorem WkpZero.exists_norm_toLp_le_of_isBounded [Nontrivial E]
    (hΩ : Bornology.IsBounded (Ω : Set E)) {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ∃ C : ℝ, 0 < C ∧ ∀ u : WkpZero μ Ω p 1 F,
      ‖(u : WkpSpace μ Ω p 1 F).toLp‖ ≤
        C * ‖WkpSpace.derivLp 1 le_rfl (u : WkpSpace μ Ω p 1 F)‖ := by
  obtain ⟨C, hC, h⟩ := exists_eLpNorm_le_of_isBounded (μ := μ) (F := F) hΩ
  refine ⟨C, hC, fun u => ?_⟩
  set w : WkpSpace μ Ω p 1 F := u.1
  have h1 := h p w Fact.out (mem_WkpZero_iff.1 u.2)
  have h2 : eLpNorm (weakIteratedFDeriv μ Ω 1 w) p (μ.restrict Ω) ≤
      ‖WkpSpace.derivLp 1 le_rfl w‖ₑ := by
    rw [WkpSpace.enorm_derivLp]
    exact eLpNorm_mono (w.memWkp.memLp_weakIteratedFDeriv le_rfl).aestronglyMeasurable
      fun x => FrobeniusMultilinear.norm_le_norm_toFrobenius _
  have h3 : eLpNorm w.toLp p (μ.restrict Ω) ≤
      ENNReal.ofReal C * ‖WkpSpace.derivLp 1 le_rfl w‖ₑ :=
    h1.trans (by gcongr)
  rw [Lp.norm_def]
  calc (eLpNorm w.toLp p (μ.restrict Ω)).toReal
      ≤ (ENNReal.ofReal C * ‖WkpSpace.derivLp 1 le_rfl w‖ₑ).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top enorm_ne_top) h3
    _ = C * ‖WkpSpace.derivLp 1 le_rfl w‖ := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le, toReal_enorm]

end Bundled

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {Ω : Opens E}

/-- **Poincaré inequality on `H¹₀(Ω; F)`, `Ω` bounded**: if `E` is nontrivial and `Ω` is
bounded, there is `C > 0` with `‖u‖²_{L²(Ω)} ≤ C ‖Du‖²_{L²(Ω)} = C Σₖ ‖∂_{eₖ} u‖²_{L²(Ω)}` for
every `u ∈ H¹₀(Ω; F)` (`(eₖ)` an orthonormal basis of `E`). -/
theorem HkZero.exists_norm_toLp_sq_le_of_isBounded [Nontrivial E]
    (hΩ : Bornology.IsBounded (Ω : Set E)) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : H1Zero μ Ω F,
      ‖(u : WkpSpace μ Ω 2 1 F).toLp‖ ^ 2 ≤
        C * ‖WkpSpace.derivLp 1 le_rfl (u : WkpSpace μ Ω 2 1 F)‖ ^ 2 := by
  obtain ⟨C, hC, h⟩ := WkpZero.exists_norm_toLp_le_of_isBounded (μ := μ) (F := F) hΩ (p := 2)
  refine ⟨C ^ 2, pow_pos hC 2, fun u => ?_⟩
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h u) 2

end Hilbert

end PDEResLib

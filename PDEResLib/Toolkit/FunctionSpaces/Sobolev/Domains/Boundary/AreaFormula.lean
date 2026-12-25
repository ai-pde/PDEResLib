import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Boundary.Measure
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# The area formula

The **area formula** for maps with injective derivative between finite-dimensional real inner
product spaces, and its specialisation to graphs over hyperplanes, which computes the boundary
measure `boundaryMeasure Ω = μHE[n - 1]|∂Ω` of a domain with differentiable chart graphs.

Let `f : U → V` be injective on a measurable set `s`, differentiable within `s` with injective
derivative `f' x`. Then, with `d = dim U` and the norm determinant (Jacobian)
`normDet (f' x) = √(det ((f' x)† f' x))`,

  `μHE[d] (f '' s) = ∫_s normDet (f' x) dμHE[d](x)`.

For a graph map `Φ y = y + g y • v` over `H = ker ℓ` (`ℓ v = 1`) the derivative is
`h ↦ h + Dg(y) h • v`, injective since `π ∘ Φ = id` (`π` the projection onto `H` along `v`), and
its Jacobian is `J(y) = ‖Dg(y) ∘ π - ℓ‖ / ‖ℓ‖` (basis-free; `√(1 + ‖Dg(y)‖²)` for an orthogonal
chart `ℓ = ⟪ν, ·⟫`, `v = ν`). On the cylinder of a chart this gives
`σ|_{cylinder} = Φ_* (J ν|_{ball})`, `ν = μHE[n - 1]` the Haar measure of `H`, that is

  `∫_{∂Ω ∩ cylinder} f dσ = ∫_{ball} f (Φ y) J(y) dν(y)`.

## Main results

* `euclideanHausdorffMeasure_image_le_of_dist_le`: `μHE[d] (f '' t) ≤ K ^ d μHE[d] (g '' t)` if
  `dist (f x) (f y) ≤ K dist (g x) (g y)` on `t`.
* `ApproximatesLinearOn.euclideanHausdorffMeasure_image_le`,
  `ApproximatesLinearOn.le_euclideanHausdorffMeasure_image`: a map `δ`-close to a `K`-antilipschitz
  linear map `A` scales `μHE[d]` by `normDet A` up to the factors `(1 ± δ K) ^ d`.
* `ContinuousLinearMap.continuous_normDet`, `ContinuousLinearMap.normDet_pos`.
* `ApproximatesLinearOn.ae_norm_fderiv_sub_le`: Mathlib's a.e. derivative bound for maps close to
  a linear map, for maps `E → F` into any normed space.
* `lintegral_normDet_fderiv_eq_euclideanHausdorffMeasure_image`: **the area formula**;
  `map_withDensity_normDet_fderiv_eq`: its measure form.
* `normDet_subtypeL_add_smulRight`, `normDet_subtypeL_add_smulRight_orthogonal`: the Jacobian of a
  graph map.
* `euclideanHausdorffMeasure_image_graphAlong`: **the area formula for graphs** over `ker ℓ`.
* `GraphChart.boundaryMeasure_restrict_cylinder_eq`,
  `GraphChart.setLIntegral_boundaryMeasure_cylinder`,
  `GraphChart.setIntegral_boundaryMeasure_cylinder`: **the boundary measure in a chart** with
  differentiable graph function (measure, lower-integral and Bochner forms).

## Implementation notes

* Design: `Core/Design-Note/TRACES-DESIGN-2026-11-25.md`, wave T3a: proved by local
  linearisation from Mathlib (`exists_partition_approximatesLinearOn_of_hasFDerivWithinAt`,
  `LinearMap.euclideanHausdorffMeasure_image`, Lipschitz bounds for Hausdorff measure), not
  ported from the old Riemann-sum proof.
* The proof follows Mathlib's change of variables (`MeasureTheory/Function/Jacobian.lean`), with
  two changes: the linear pieces are compared through the pointwise distance comparison above
  (no ball coverings), and since injective derivatives have positive `normDet`, all errors are
  multiplicative, `(1 + η)²`, so no finiteness of `μ s` and no exhaustion is needed.
* Measurability of the images `f '' (s ∩ t)` is the Lusin–Souslin theorem.
* The Jacobian of a graph map is computed from the Gram determinant in an orthonormal basis of
  `ker ℓ` (`LinearMap.normDet_sq_eq_det_gram`): it is `1 + X Y` with `X Y` of rank `2`, and
  Sylvester's identity `det (1 + X Y) = det (1 + Y X)` reduces it to a `2 × 2` determinant.
* Only differentiability of the graph function over the ball is assumed (no continuity of the
  derivative); `C¹` charts are the case used for the normal (`Domains/Boundary/Normal.lean`).
-/

open MeasureTheory Measure Set Metric Module Filter Topology Function
open scoped NNReal ENNReal Pointwise

namespace PDEResLib

/-! ### Hausdorff measure under a pointwise comparison of distances -/

section Comparison

variable {X Y Z : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]

/-- If `dist (f x) (f y) ≤ K * dist (g x) (g y)` on `t`, then
`μHE[d] (f '' t) ≤ K ^ d * μHE[d] (g '' t)`: the map `g x ↦ f x` is well defined and
`K`-Lipschitz on `g '' t`. -/
theorem euclideanHausdorffMeasure_image_le_of_dist_le {f : X → Y} {g : X → Z} {t : Set X}
    {K : ℝ≥0} (h : ∀ x ∈ t, ∀ y ∈ t, dist (f x) (f y) ≤ K * dist (g x) (g y)) (d : ℕ) :
    μHE[d] (f '' t) ≤ (K : ℝ≥0∞) ^ d * μHE[d] (g '' t) := by
  classical
  rcases t.eq_empty_or_nonempty with rfl | ⟨x₀, -⟩
  · simp
  haveI : Nonempty X := ⟨x₀⟩
  have hφ : ∀ x ∈ t, f (invFunOn g t (g x)) = f x := by
    intro x hx
    have h1 : invFunOn g t (g x) ∈ t := invFunOn_mem ⟨x, hx, rfl⟩
    have h2 : g (invFunOn g t (g x)) = g x := invFunOn_eq ⟨x, hx, rfl⟩
    have h3 := h _ h1 x hx
    rw [h2, dist_self, mul_zero] at h3
    exact dist_le_zero.1 h3
  have hL : LipschitzOnWith K (f ∘ invFunOn g t) (g '' t) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [comp_apply, comp_apply, hφ x hx, hφ y hy]
    exact h x hx y hy
  have himg : (f ∘ invFunOn g t) '' (g '' t) = f '' t := by
    rw [image_image]
    exact image_congr fun x hx => hφ x hx
  have hH := hL.hausdorffMeasure_image_le (d := (d : ℝ)) (Nat.cast_nonneg d)
  rw [himg, ENNReal.rpow_natCast] at hH
  simp only [euclideanHausdorffMeasure_def, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
  calc _ ≤ _ * ((K : ℝ≥0∞) ^ d * μH[(d : ℝ)] (g '' t)) := mul_le_mul_right hH _
    _ = _ := by ring

end Comparison

/-! ### Maps close to a linear map -/

section Linear

variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [MeasurableSpace U] [BorelSpace U] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **Upper bound for a map close to a linear map**: if `f` approximates `A` on `t` up to `δ`
and `A` is `K`-antilipschitz, then `f` scales `μHE[dim U]` on `t` by at most
`(1 + δ K) ^ (dim U) * normDet A`. -/
theorem _root_.ApproximatesLinearOn.euclideanHausdorffMeasure_image_le {f : U → V}
    {A : U →L[ℝ] V} {t : Set U} {δ K : ℝ≥0} (hf : ApproximatesLinearOn f A t δ)
    (hA : AntilipschitzWith K A) :
    μHE[finrank ℝ U] (f '' t) ≤ ((1 + δ * K : ℝ≥0) : ℝ≥0∞) ^ finrank ℝ U *
      (ENNReal.ofReal (A : U →ₗ[ℝ] V).normDet * μHE[finrank ℝ U] t) := by
  have h : ∀ x ∈ t, ∀ y ∈ t, dist (f x) (f y) ≤ (1 + δ * K : ℝ≥0) * dist (A x) (A y) := by
    intro x hx y hy
    have h1 := hf x hx y hy
    have h2 := A.bound_of_antilipschitz hA (x - y)
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    calc ‖f x - f y‖ ≤ ‖f x - f y - A (x - y)‖ + ‖A (x - y)‖ := norm_le_norm_sub_add _ _
      _ ≤ δ * (K * ‖A (x - y)‖) + ‖A (x - y)‖ := by gcongr; exact h1.trans (by gcongr)
      _ = _ := by push_cast; ring
  refine (euclideanHausdorffMeasure_image_le_of_dist_le h _).trans_eq ?_
  rw [← ContinuousLinearMap.coe_coe A, LinearMap.euclideanHausdorffMeasure_image]

/-- **Lower bound for a map close to a linear map**: if `f` approximates `A` on `t` up to `δ`,
`A` is `K`-antilipschitz and `δ K < 1`, then `f` scales `μHE[dim U]` on `t` by at least
`(1 - δ K) ^ (dim U) * normDet A`. -/
theorem _root_.ApproximatesLinearOn.le_euclideanHausdorffMeasure_image {f : U → V}
    {A : U →L[ℝ] V} {t : Set U} {δ K : ℝ≥0} (hf : ApproximatesLinearOn f A t δ)
    (hA : AntilipschitzWith K A) (hδ : δ * K < 1) :
    ((1 - δ * K : ℝ≥0) : ℝ≥0∞) ^ finrank ℝ U *
      (ENNReal.ofReal (A : U →ₗ[ℝ] V).normDet * μHE[finrank ℝ U] t) ≤
      μHE[finrank ℝ U] (f '' t) := by
  have hc : (1 - δ * K : ℝ≥0) ≠ 0 := (tsub_pos_of_lt hδ).ne'
  have hc' : ((1 - δ * K : ℝ≥0) : ℝ) = 1 - δ * K := by
    rw [NNReal.coe_sub hδ.le]
    push_cast
    ring
  have h : ∀ x ∈ t, ∀ y ∈ t,
      dist (A x) (A y) ≤ ((1 - δ * K : ℝ≥0)⁻¹ : ℝ≥0) * dist (f x) (f y) := by
    intro x hx y hy
    have h1 := hf x hx y hy
    have h2 := A.bound_of_antilipschitz hA (x - y)
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, NNReal.coe_inv, hc']
    have hpos : (0 : ℝ) < 1 - δ * K := by
      rw [← hc']
      exact NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc)
    rw [le_inv_mul_iff₀ hpos]
    have h3 : ‖A (x - y)‖ ≤ ‖f x - f y‖ + δ * (K * ‖A (x - y)‖) := by
      calc ‖A (x - y)‖ = ‖(f x - f y) - (f x - f y - A (x - y))‖ := by congr 1; abel
        _ ≤ ‖f x - f y‖ + ‖f x - f y - A (x - y)‖ := norm_sub_le _ _
        _ ≤ _ := by gcongr; exact h1.trans (by gcongr)
    linarith
  have hH := euclideanHausdorffMeasure_image_le_of_dist_le h (finrank ℝ U)
  rw [← ContinuousLinearMap.coe_coe A, LinearMap.euclideanHausdorffMeasure_image] at hH
  calc _ ≤ ((1 - δ * K : ℝ≥0) : ℝ≥0∞) ^ finrank ℝ U *
        ((((1 - δ * K : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) ^ finrank ℝ U * μHE[finrank ℝ U] (f '' t)) := by
        gcongr
    _ = _ := by
      rw [← mul_assoc, ← mul_pow, ← ENNReal.coe_mul, mul_inv_cancel₀ hc, ENNReal.coe_one,
        one_pow, one_mul]

end Linear

/-! ### The norm determinant -/

section NormDet

variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- `normDet A = √(det (A† A))`. -/
theorem _root_.ContinuousLinearMap.normDet_eq_sqrt_det (A : U →L[ℝ] V) :
    (A : U →ₗ[ℝ] V).normDet = √((ContinuousLinearMap.adjoint A ∘L A).det) := by
  rw [← A.normDet_sq, RCLike.ofReal_real_eq_id, id, Real.sqrt_sq (LinearMap.normDet_nonneg _)]

/-- The norm determinant depends continuously on the map. -/
theorem _root_.ContinuousLinearMap.continuous_normDet :
    Continuous fun A : U →L[ℝ] V => (A : U →ₗ[ℝ] V).normDet := by
  simp_rw [ContinuousLinearMap.normDet_eq_sqrt_det]
  exact Real.continuous_sqrt.comp (ContinuousLinearMap.continuous_det.comp
    ((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := U) (F := V)).continuous.clm_comp
      continuous_id))

omit [FiniteDimensional ℝ V] in
/-- The norm determinant of an injective map is positive. -/
theorem _root_.ContinuousLinearMap.normDet_pos {A : U →L[ℝ] V} (hA : Injective A) :
    0 < (A : U →ₗ[ℝ] V).normDet :=
  (LinearMap.normDet_nonneg _).lt_of_ne' (((A : U →ₗ[ℝ] V).normDet_ne_zero_tfae.out 0 4).2 hA)

end NormDet

/-! ### Derivatives of maps close to a linear map -/

section Derivative

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {s : Set E}

/-- If a differentiable function `f` is approximated by a linear map `A` on a set `s`, up to `δ`,
then at almost every `x` in `s` one has `‖f' x - A‖ ≤ δ`. This is Mathlib's
`ApproximatesLinearOn.norm_fderiv_sub_le` for maps into any normed space `F` (Mathlib states it
for `F = E`; the proof is the same). -/
theorem _root_.ApproximatesLinearOn.ae_norm_fderiv_sub_le {A : E →L[ℝ] F} {δ : ℝ≥0}
    (hf : ApproximatesLinearOn f A s δ) (hs : MeasurableSet s) (f' : E → E →L[ℝ] F)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) : ∀ᵐ x ∂μ.restrict s, ‖f' x - A‖₊ ≤ δ := by
  filter_upwards [Besicovitch.ae_tendsto_measure_inter_div μ s, ae_restrict_mem hs]
  intro x hx xs
  apply ContinuousLinearMap.opNorm_le_bound _ δ.2 fun z => ?_
  suffices H : ∀ ε, 0 < ε → ‖(f' x - A) z‖ ≤ (δ + ε) * (‖z‖ + ε) + ‖f' x - A‖ * ε by
    have :
      Tendsto (fun ε : ℝ => ((δ : ℝ) + ε) * (‖z‖ + ε) + ‖f' x - A‖ * ε) (𝓝[>] 0)
        (𝓝 ((δ + 0) * (‖z‖ + 0) + ‖f' x - A‖ * 0)) :=
      Tendsto.mono_left (Continuous.tendsto (by fun_prop) 0) nhdsWithin_le_nhds
    simp only [add_zero, mul_zero] at this
    apply le_of_tendsto_of_tendsto tendsto_const_nhds this
    filter_upwards [self_mem_nhdsWithin]
    exact H
  intro ε εpos
  have B₁ : ∀ᶠ r in 𝓝[>] (0 : ℝ), (s ∩ ({x} + r • closedBall z ε)).Nonempty :=
    Measure.eventually_nonempty_inter_smul_of_density_one μ s x hx _ measurableSet_closedBall
      (measure_closedBall_pos μ z εpos).ne'
  obtain ⟨ρ, ρpos, hρ⟩ :
    ∃ ρ > 0, ball x ρ ∩ s ⊆ {y : E | ‖f y - f x - (f' x) (y - x)‖ ≤ ε * ‖y - x‖} :=
    mem_nhdsWithin_iff.1 ((hf' x xs).isLittleO.def εpos)
  have B₂ : ∀ᶠ r in 𝓝[>] (0 : ℝ), {x} + r • closedBall z ε ⊆ ball x ρ := by
    apply nhdsWithin_le_nhds
    exact eventually_singleton_add_smul_subset isBounded_closedBall (ball_mem_nhds x ρpos)
  obtain ⟨r, ⟨y, ⟨ys, hy⟩⟩, rρ, rpos⟩ :
    ∃ r : ℝ,
      (s ∩ ({x} + r • closedBall z ε)).Nonempty ∧ {x} + r • closedBall z ε ⊆ ball x ρ ∧ 0 < r :=
    (B₁.and (B₂.and self_mem_nhdsWithin)).exists
  obtain ⟨a, az, ya⟩ : ∃ a, a ∈ closedBall z ε ∧ y = x + r • a := by
    simp only [mem_smul_set, image_add_left, mem_preimage, singleton_add] at hy
    rcases hy with ⟨a, az, ha⟩
    exact ⟨a, az, by simp only [ha, add_neg_cancel_left]⟩
  have norm_a : ‖a‖ ≤ ‖z‖ + ε :=
    calc
      ‖a‖ = ‖z + (a - z)‖ := by simp only [add_sub_cancel]
      _ ≤ ‖z‖ + ‖a - z‖ := norm_add_le _ _
      _ ≤ ‖z‖ + ε := by grw [mem_closedBall_iff_norm.1 az]
  have I : r * ‖(f' x - A) a‖ ≤ r * (δ + ε) * (‖z‖ + ε) :=
    calc
      r * ‖(f' x - A) a‖ = ‖(f' x - A) (r • a)‖ := by
        simp only [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg rpos.le]
      _ = ‖f y - f x - A (y - x) - (f y - f x - (f' x) (y - x))‖ := by
        simp only [ya, add_sub_cancel_left, sub_sub_sub_cancel_left, FunLike.coe_sub,
          Pi.sub_apply, map_smul, smul_sub]
      _ ≤ ‖f y - f x - A (y - x)‖ + ‖f y - f x - (f' x) (y - x)‖ := norm_sub_le _ _
      _ ≤ δ * ‖y - x‖ + ε * ‖y - x‖ := (add_le_add (hf _ ys _ xs) (hρ ⟨rρ hy, ys⟩))
      _ = r * (δ + ε) * ‖a‖ := by
        simp only [ya, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg rpos.le]
        ring
      _ ≤ r * (δ + ε) * (‖z‖ + ε) := by gcongr
  calc
    ‖(f' x - A) z‖ = ‖(f' x - A) a + (f' x - A) (z - a)‖ := by
      congr 1
      simp only [FunLike.coe_sub, map_sub, Pi.sub_apply]
      abel
    _ ≤ ‖(f' x - A) a‖ + ‖(f' x - A) (z - a)‖ := norm_add_le _ _
    _ ≤ (δ + ε) * (‖z‖ + ε) + ‖f' x - A‖ * ‖z - a‖ := by
      apply add_le_add
      · rw [mul_assoc] at I; exact (mul_le_mul_iff_right₀ rpos).1 I
      · apply ContinuousLinearMap.le_opNorm
    _ ≤ (δ + ε) * (‖z‖ + ε) + ‖f' x - A‖ * ε := by
      rw [mem_closedBall_iff_norm'] at az
      gcongr

end Derivative

/-! ### The area formula -/

section AreaFormula

variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [MeasurableSpace U] [BorelSpace U] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {f : U → V} {f' : U → U →L[ℝ] V} {s : Set U}

/-- For an injective `A` and `η > 0`, a precision `δ > 0` for which every `B` that is `δ`-close
to `A` has `normDet B` within the factor `1 + η` of `normDet A`, and every map approximating `A`
up to `δ` scales `μHE[dim U]` by `normDet A` up to the factor `1 + η`. -/
private theorem exists_approx_constant (A : U →L[ℝ] V) {η : ℝ≥0} (hη : 0 < η) :
    ∃ δ : ℝ≥0, 0 < δ ∧ (Injective A →
      (∀ B : U →L[ℝ] V, ‖B - A‖ ≤ δ →
        ENNReal.ofReal (A : U →ₗ[ℝ] V).normDet ≤
          ((1 + η : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (B : U →ₗ[ℝ] V).normDet ∧
        ENNReal.ofReal (B : U →ₗ[ℝ] V).normDet ≤
          ((1 + η : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (A : U →ₗ[ℝ] V).normDet) ∧
      (∀ (t : Set U) (g : U → V), ApproximatesLinearOn g A t δ →
        μHE[finrank ℝ U] (g '' t) ≤ ((1 + η : ℝ≥0) : ℝ≥0∞) *
          (ENNReal.ofReal (A : U →ₗ[ℝ] V).normDet * μHE[finrank ℝ U] t)) ∧
      (∀ (t : Set U) (g : U → V), ApproximatesLinearOn g A t δ →
        ENNReal.ofReal (A : U →ₗ[ℝ] V).normDet * μHE[finrank ℝ U] t ≤
          ((1 + η : ℝ≥0) : ℝ≥0∞) * μHE[finrank ℝ U] (g '' t))) := by
  by_cases hA : Injective A
  swap
  · exact ⟨1, one_pos, fun h => absurd h hA⟩
  obtain ⟨K, -, hK⟩ := (A : U →ₗ[ℝ] V).exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hA)
  have hK' : AntilipschitzWith K A := hK
  set D := (A : U →ₗ[ℝ] V).normDet with hD_def
  have hD : 0 < D := A.normDet_pos hA
  have hη1 : (1 : ℝ) < 1 + η := lt_add_of_pos_right 1 (NNReal.coe_pos.2 hη)
  -- continuity of the norm determinant at `A`
  have h1 : ∀ᶠ B : U →L[ℝ] V in 𝓝 A, D < (1 + η) * (B : U →ₗ[ℝ] V).normDet ∧
      (B : U →ₗ[ℝ] V).normDet < (1 + η) * D := by
    have hc := (ContinuousLinearMap.continuous_normDet (U := U) (V := V)).continuousAt (x := A)
    have hlt : D / (1 + η) < D := div_lt_self hD hη1
    have hgt : D < (1 + η) * D := lt_mul_left hD hη1
    filter_upwards [hc.eventually (lt_mem_nhds hlt), hc.eventually (gt_mem_nhds hgt)]
      with B hB1 hB2
    exact ⟨(div_lt_iff₀' (by linarith)).1 hB1, hB2⟩
  obtain ⟨ρ, hρ, hρB⟩ := Metric.eventually_nhds_iff.1 h1
  -- the constants of the linear approximation bounds
  have h2 : ∀ᶠ δ in 𝓝 (0 : ℝ≥0), (1 + δ * K) ^ finrank ℝ U < 1 + η ∧ δ * K < 1 ∧
      1 < (1 + η) * (1 - δ * K) ^ finrank ℝ U ∧ (δ : ℝ) < ρ := by
    refine Eventually.and ?_ (Eventually.and ?_ (Eventually.and ?_ ?_))
    · refine Tendsto.eventually_lt_const (v := 1) (lt_add_of_pos_right 1 hη) ?_
      have := (show Continuous fun δ : ℝ≥0 => (1 + δ * K) ^ finrank ℝ U by fun_prop).tendsto 0
      simpa using this
    · refine Tendsto.eventually_lt_const (v := 0) one_pos ?_
      have := (show Continuous fun δ : ℝ≥0 => δ * K by fun_prop).tendsto 0
      simpa using this
    · refine Tendsto.eventually_const_lt (v := 1 + η) (lt_add_of_pos_right 1 hη) ?_
      have := (show Continuous fun δ : ℝ≥0 => (1 + η) * (1 - δ * K) ^ finrank ℝ U by
        fun_prop).tendsto 0
      simpa using this
    · refine Tendsto.eventually_lt_const (v := 0) hρ ?_
      have := NNReal.continuous_coe.tendsto 0
      simpa using this
  obtain ⟨δ, ⟨hδ1, hδ2, hδ3, hδ4⟩, hδpos⟩ :=
    ((h2.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin).exists (f := 𝓝[>] 0)
  refine ⟨δ, hδpos, fun _ => ⟨fun B hB => ?_, fun t g hg => ?_, fun t g hg => ?_⟩⟩
  · obtain ⟨hB1, hB2⟩ := hρB (show dist B A < ρ by rw [dist_eq_norm]; linarith)
    have hc : ((1 + η : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 + η) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      push_cast
      rfl
    rw [hc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    exact ⟨ENNReal.ofReal_le_ofReal hB1.le, ENNReal.ofReal_le_ofReal hB2.le⟩
  · refine (hg.euclideanHausdorffMeasure_image_le hK').trans ?_
    gcongr
    rw [← ENNReal.coe_pow]
    exact ENNReal.coe_le_coe.2 hδ1.le
  · have h := hg.le_euclideanHausdorffMeasure_image hK' hδ2
    calc _ = 1 * (ENNReal.ofReal D * μHE[finrank ℝ U] t) := (one_mul _).symm
      _ ≤ ((1 + η : ℝ≥0) : ℝ≥0∞) * ((1 - δ * K : ℝ≥0) : ℝ≥0∞) ^ finrank ℝ U *
          (ENNReal.ofReal D * μHE[finrank ℝ U] t) := by
        gcongr
        rw [← ENNReal.coe_pow, ← ENNReal.coe_mul, ← ENNReal.coe_one]
        exact ENNReal.coe_le_coe.2 hδ3.le
      _ ≤ _ := by
        rw [mul_assoc]
        gcongr

/-- `a ≤ b` if `a ≤ (1 + η)² b` for every `η > 0`. -/
private theorem le_of_forall_le_one_add_sq_mul {a b : ℝ≥0∞}
    (h : ∀ η : ℝ≥0, 0 < η → a ≤ ((1 + η : ℝ≥0) : ℝ≥0∞) ^ 2 * b) : a ≤ b := by
  have h1 : Tendsto (fun η : ℝ≥0 => ((1 + η : ℝ≥0) : ℝ≥0∞) ^ 2) (𝓝 0) (𝓝 1) := by
    have : Continuous fun η : ℝ≥0 => ((1 + η : ℝ≥0) : ℝ≥0∞) ^ 2 :=
      (ENNReal.continuous_pow 2).comp
        (ENNReal.continuous_coe.comp (continuous_const.add continuous_id))
    simpa using this.tendsto 0
  have hT := (ENNReal.Tendsto.mul_const (b := b) h1 (Or.inl one_ne_zero)).mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))
  rw [one_mul] at hT
  exact ge_of_tendsto hT (eventually_nhdsWithin_of_forall fun η hη => h η hη)

/-- The area formula up to the factor `(1 + η)²`, upper bound. -/
private theorem euclideanHausdorffMeasure_image_le_mul_lintegral (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) (hinj : ∀ x ∈ s, Injective (f' x))
    {η : ℝ≥0} (hη : 0 < η) :
    μHE[finrank ℝ U] (f '' s) ≤ ((1 + η : ℝ≥0) : ℝ≥0∞) ^ 2 *
      ∫⁻ x in s, ENNReal.ofReal (f' x : U →ₗ[ℝ] V).normDet ∂μHE[finrank ℝ U] := by
  rcases s.eq_empty_or_nonempty with rfl | hs_ne
  · simp
  choose δ hδpos hδ using fun A : U →L[ℝ] V => exists_approx_constant A hη
  obtain ⟨t, A, t_disj, t_meas, t_cover, ht, hA⟩ :=
    exists_partition_approximatesLinearOn_of_hasFDerivWithinAt f s f' hf' δ
      fun A => (hδpos A).ne'
  have hAinj : ∀ n, Injective (A n) := fun n => by
    obtain ⟨y, hy, hAy⟩ := hA hs_ne n
    rw [hAy]
    exact hinj y hy
  set c : ℝ≥0∞ := ((1 + η : ℝ≥0) : ℝ≥0∞)
  calc μHE[finrank ℝ U] (f '' s) ≤ μHE[finrank ℝ U] (⋃ n, f '' (s ∩ t n)) := by
        refine measure_mono ?_
        rw [← image_iUnion, ← inter_iUnion]
        exact image_mono (subset_inter Subset.rfl t_cover)
    _ ≤ ∑' n, μHE[finrank ℝ U] (f '' (s ∩ t n)) := measure_iUnion_le _
    _ ≤ ∑' n, c * (ENNReal.ofReal (A n : U →ₗ[ℝ] V).normDet *
          μHE[finrank ℝ U] (s ∩ t n)) :=
        ENNReal.tsum_le_tsum fun n => (hδ (A n) (hAinj n)).2.1 _ _ (ht n)
    _ = ∑' n, ∫⁻ _ in s ∩ t n, c * ENNReal.ofReal (A n : U →ₗ[ℝ] V).normDet
          ∂μHE[finrank ℝ U] := by
        simp only [setLIntegral_const, mul_assoc]
    _ ≤ ∑' n, ∫⁻ x in s ∩ t n, c ^ 2 * ENNReal.ofReal (f' x : U →ₗ[ℝ] V).normDet
          ∂μHE[finrank ℝ U] := by
        refine ENNReal.tsum_le_tsum fun n => lintegral_mono_ae ?_
        filter_upwards [(ht n).ae_norm_fderiv_sub_le _ (hs.inter (t_meas n)) f'
          fun x hx => (hf' x hx.1).mono inter_subset_left] with x hx
        have hB := ((hδ (A n) (hAinj n)).1 (f' x) (by exact_mod_cast hx)).1
        calc _ ≤ c * (c * ENNReal.ofReal (f' x : U →ₗ[ℝ] V).normDet) := by gcongr
          _ = _ := by ring
    _ = ∫⁻ x in s, c ^ 2 * ENNReal.ofReal (f' x : U →ₗ[ℝ] V).normDet ∂μHE[finrank ℝ U] := by
        rw [← lintegral_iUnion (fun n => hs.inter (t_meas n))
          (pairwise_disjoint_mono t_disj fun n => inter_subset_right), ← inter_iUnion,
          inter_eq_self_of_subset_left t_cover]
    _ = _ := lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.coe_ne_top)

/-- The area formula up to the factor `(1 + η)²`, lower bound. -/
private theorem lintegral_le_mul_euclideanHausdorffMeasure_image (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) (hinj : ∀ x ∈ s, Injective (f' x))
    (hf : InjOn f s) {η : ℝ≥0} (hη : 0 < η) :
    ∫⁻ x in s, ENNReal.ofReal (f' x : U →ₗ[ℝ] V).normDet ∂μHE[finrank ℝ U] ≤
      ((1 + η : ℝ≥0) : ℝ≥0∞) ^ 2 * μHE[finrank ℝ U] (f '' s) := by
  rcases s.eq_empty_or_nonempty with rfl | hs_ne
  · simp
  choose δ hδpos hδ using fun A : U →L[ℝ] V => exists_approx_constant A hη
  obtain ⟨t, A, t_disj, t_meas, t_cover, ht, hA⟩ :=
    exists_partition_approximatesLinearOn_of_hasFDerivWithinAt f s f' hf' δ
      fun A => (hδpos A).ne'
  have hAinj : ∀ n, Injective (A n) := fun n => by
    obtain ⟨y, hy, hAy⟩ := hA hs_ne n
    rw [hAy]
    exact hinj y hy
  have s_eq : s = ⋃ n, s ∩ t n := by
    rw [← inter_iUnion]
    exact Subset.antisymm (subset_inter Subset.rfl t_cover) inter_subset_left
  set c : ℝ≥0∞ := ((1 + η : ℝ≥0) : ℝ≥0∞)
  calc ∫⁻ x in s, ENNReal.ofReal (f' x : U →ₗ[ℝ] V).normDet ∂μHE[finrank ℝ U]
        = ∑' n, ∫⁻ x in s ∩ t n, ENNReal.ofReal (f' x : U →ₗ[ℝ] V).normDet
          ∂μHE[finrank ℝ U] := by
        conv_lhs => rw [s_eq]
        exact lintegral_iUnion (fun n => hs.inter (t_meas n))
          (pairwise_disjoint_mono t_disj fun n => inter_subset_right) _
    _ ≤ ∑' n, ∫⁻ _ in s ∩ t n, c * ENNReal.ofReal (A n : U →ₗ[ℝ] V).normDet
          ∂μHE[finrank ℝ U] := by
        refine ENNReal.tsum_le_tsum fun n => lintegral_mono_ae ?_
        filter_upwards [(ht n).ae_norm_fderiv_sub_le _ (hs.inter (t_meas n)) f'
          fun x hx => (hf' x hx.1).mono inter_subset_left] with x hx
        exact ((hδ (A n) (hAinj n)).1 (f' x) (by exact_mod_cast hx)).2
    _ = ∑' n, c * (ENNReal.ofReal (A n : U →ₗ[ℝ] V).normDet * μHE[finrank ℝ U] (s ∩ t n)) := by
        simp only [setLIntegral_const, mul_assoc]
    _ ≤ ∑' n, c * (c * μHE[finrank ℝ U] (f '' (s ∩ t n))) :=
        ENNReal.tsum_le_tsum fun n =>
          mul_le_mul_right ((hδ (A n) (hAinj n)).2.2 _ _ (ht n)) _
    _ = c ^ 2 * ∑' n, μHE[finrank ℝ U] (f '' (s ∩ t n)) := by
        rw [← ENNReal.tsum_mul_left]
        congr 1
        ext n
        ring
    _ = _ := by
      congr 1
      conv_rhs => rw [s_eq, image_iUnion]
      refine (measure_iUnion (fun i j hij => ?_) fun i => ?_).symm
      · exact Disjoint.image (Disjoint.mono inter_subset_right inter_subset_right (t_disj hij)) hf
          inter_subset_left inter_subset_left
      · exact (hs.inter (t_meas i)).image_of_continuousOn_injOn
          (fun x hx => ((hf' x hx.1).mono inter_subset_left).continuousWithinAt)
          (hf.mono inter_subset_left)

/-- **The area formula** for a map `f : U → V` between finite-dimensional real inner product
spaces that is injective on a measurable set `s` and differentiable within `s`, with injective
derivative `f' x` at every point of `s`: the `(dim U)`-dimensional Hausdorff measure of `f '' s`
is the integral over `s` of the norm determinant (Jacobian) `normDet (f' x) = √(det (f' x)† f' x)`
of the derivative. -/
theorem lintegral_normDet_fderiv_eq_euclideanHausdorffMeasure_image (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) (hinj : ∀ x ∈ s, Injective (f' x))
    (hf : InjOn f s) :
    ∫⁻ x in s, ENNReal.ofReal (f' x : U →ₗ[ℝ] V).normDet ∂μHE[finrank ℝ U] =
      μHE[finrank ℝ U] (f '' s) :=
  le_antisymm
    (le_of_forall_le_one_add_sq_mul fun _ hη =>
      lintegral_le_mul_euclideanHausdorffMeasure_image hs hf' hinj hf hη)
    (le_of_forall_le_one_add_sq_mul fun _ hη =>
      euclideanHausdorffMeasure_image_le_mul_lintegral hs hf' hinj hη)

/-- **The area formula, measure form**: under the hypotheses of the area formula, the
pushforward under `f` of `μHE[dim U]` on `s` with density `normDet (f' x)` is `μHE[dim U]` on
`f '' s`. -/
theorem map_withDensity_normDet_fderiv_eq (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) (hinj : ∀ x ∈ s, Injective (f' x))
    (hf : InjOn f s) :
    (((μHE[finrank ℝ U] : Measure U).restrict s).withDensity
        fun x => ENNReal.ofReal (f' x : U →ₗ[ℝ] V).normDet).map f =
      (μHE[finrank ℝ U] : Measure V).restrict (f '' s) := by
  classical
  have hfc : ContinuousOn f s := fun x hx => (hf' x hx).continuousWithinAt
  have hu : Measurable (s.piecewise f 0) :=
    hfc.measurable_piecewise continuous_zero.continuousOn hs
  have hfu : ∀ x ∈ s, s.piecewise f 0 x = f x := fun x hx => piecewise_eq_of_mem _ _ _ hx
  have h'f : AEMeasurable f (((μHE[finrank ℝ U] : Measure U).restrict s).withDensity
      fun x => ENNReal.ofReal (f' x : U →ₗ[ℝ] V).normDet) :=
    ⟨s.piecewise f 0, hu, (withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_of_forall_mem hs fun x hx => (hfu x hx).symm)⟩
  ext t ht
  have hpre : MeasurableSet (f ⁻¹' t ∩ s) := by
    have : f ⁻¹' t ∩ s = s.piecewise f 0 ⁻¹' t ∩ s := by
      ext x
      simp only [mem_inter_iff, mem_preimage, and_congr_left_iff]
      intro hx
      rw [hfu x hx]
    rw [this]
    exact (hu ht).inter hs
  rw [map_apply_of_aemeasurable h'f ht, restrict_apply ht, withDensity_apply',
    Measure.restrict_restrict' hs, lintegral_normDet_fderiv_eq_euclideanHausdorffMeasure_image
      hpre (fun x hx => (hf' x hx.2).mono inter_subset_right) (fun x hx => hinj x hx.2)
      (hf.mono inter_subset_right), image_preimage_inter]

end AreaFormula

/-! ### The Jacobian of a graph map -/

section GraphJacobian

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ℓ : E →L[ℝ] ℝ} {v : E}

/-- The square of the Jacobian of a graph map: for `L : ker ℓ →L ℝ` with Riesz vector `a`,
`normDet (h ↦ h + L h • v) ^ 2 = (1 + ⟪a, v⟫) ^ 2 + ‖L‖ ^ 2 / ‖ℓ‖ ^ 2`. -/
private theorem sq_normDet_subtypeL_add_smulRight (hv : ℓ v = 1)
    (L : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) →L[ℝ] ℝ) :
    (((LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)).subtypeL + L.smulRight v :
        LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) →L[ℝ] E) :
        LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) →ₗ[ℝ] E).normDet ^ 2 =
      (1 + ⟪(((InnerProductSpace.toDual ℝ (LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ))).symm L :
        LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)) : E), v⟫) ^ 2 + ‖L‖ ^ 2 / ‖ℓ‖ ^ 2 := by
  have hℓ : ℓ ≠ 0 := fun h => by simp [h] at hv
  have hℓn : 0 < ‖ℓ‖ := norm_pos_iff.2 hℓ
  -- the Riesz vectors of `L` (in `ker ℓ`) and of `ℓ` (in `E`)
  set a : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) :=
    (InnerProductSpace.toDual ℝ (LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ))).symm L
  set ℓs : E := (InnerProductSpace.toDual ℝ E).symm ℓ
  have ha : ∀ h : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ), L h = ⟪(a : E), h⟫ :=
    fun h => (InnerProductSpace.toDual_symm_apply).symm
  have hℓs : ∀ x : E, ℓ x = ⟪ℓs, x⟫ := fun x => (InnerProductSpace.toDual_symm_apply).symm
  have hℓsn : ‖ℓs‖ = ‖ℓ‖ := (InnerProductSpace.toDual ℝ E).symm.norm_map ℓ
  have haℓs : ⟪(a : E), ℓs⟫ = 0 := by rw [real_inner_comm, ← hℓs]; exact a.2
  -- `v = y + ‖ℓ‖⁻² ℓs` with `y ∈ ker ℓ`
  set s : ℝ := (‖ℓ‖ ^ 2)⁻¹
  have hy : v - s • ℓs ∈ LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) := by
    change ℓ (v - s • ℓs) = 0
    rw [map_sub, map_smul, hv, hℓs ℓs, real_inner_self_eq_norm_sq, hℓsn, smul_eq_mul,
      inv_mul_cancel₀ (by positivity), sub_self]
  set y : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) := ⟨v - s • ℓs, hy⟩
  have hvy : v = (y : E) + s • ℓs := by simp [y]
  have hinner : ∀ h : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ), ⟪(h : E), v⟫ = ⟪(h : E), y⟫ := by
    intro h
    rw [hvy, inner_add_right, inner_smul_right, real_inner_comm ℓs (h : E), ← hℓs,
      apply_coe_ker, mul_zero, add_zero]
  have hent : ∀ h k : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ),
      ⟪(h : E) + L h • v, (k : E) + L k • v⟫ =
        ⟪(h : E), k⟫ + L k * ⟪(h : E), y⟫ + L h * ⟪(k : E), y⟫ + L h * L k * ‖v‖ ^ 2 := by
    intro h k
    rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_left,
      inner_smul_right, inner_smul_right, real_inner_comm (k : E) v, hinner, hinner,
      real_inner_self_eq_norm_sq]
    simp only [conj_trivial]
    ring
  -- the Gram determinant in an orthonormal basis of `ker ℓ`, by Sylvester's identity
  set b := stdOrthonormalBasis ℝ (LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ))
  set d := finrank ℝ (LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ))
  have hsum : ∀ x z : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ),
      ∑ j, ⟪(b j : E), x⟫ * ⟪(b j : E), z⟫ = ⟪(x : E), z⟫ := by
    intro x z
    rw [← Submodule.coe_inner, ← b.sum_inner_mul_inner x z]
    exact Finset.sum_congr rfl fun j _ => by rw [Submodule.coe_inner, Submodule.coe_inner,
      real_inner_comm (b j : E) (x : E)]
  set X : Matrix (Fin d) (Fin 2) ℝ := Matrix.of fun i k => ![⟪(b i : E), a⟫, ⟪(b i : E), y⟫] k
  set Y : Matrix (Fin 2) (Fin d) ℝ :=
    Matrix.of fun k j => ![‖v‖ ^ 2 * ⟪(b j : E), a⟫ + ⟪(b j : E), y⟫, ⟪(b j : E), a⟫] k
  have hgram : Matrix.gram ℝ (fun i => (((LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)).subtypeL +
      L.smulRight v : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) →L[ℝ] E) :
        LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) →ₗ[ℝ] E) (b i)) = 1 + X * Y := by
    ext i j
    have hij : ⟪(b i : E), b j⟫ = if i = j then 1 else 0 := by
      rw [← Submodule.coe_inner]
      exact orthonormal_iff_ite.1 b.orthonormal i j
    rw [Matrix.gram, Matrix.of_apply]
    simp only [ContinuousLinearMap.coe_coe, _root_.add_apply,
      Submodule.subtypeL_apply, ContinuousLinearMap.smulRight_apply]
    rw [hent, ha, ha, hij, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply,
      Fin.sum_univ_two]
    simp only [X, Y, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [real_inner_comm (a : E), real_inner_comm (a : E)]
    ring
  have hYX : 1 + Y * X = !![1 + ‖v‖ ^ 2 * ‖(a : E)‖ ^ 2 + ⟪(a : E), y⟫,
      ‖v‖ ^ 2 * ⟪(a : E), y⟫ + ‖(y : E)‖ ^ 2; ‖(a : E)‖ ^ 2, 1 + ⟪(a : E), y⟫] := by
    have h1 := hsum a a
    have h2 := hsum a y
    have h3 := hsum y y
    have h4 := hsum y a
    rw [real_inner_self_eq_norm_sq] at h1 h3
    rw [real_inner_comm] at h4
    ext k l
    fin_cases k <;> fin_cases l <;>
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, X, Y, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.isValue, if_true,
      add_mul, Finset.sum_add_distrib, mul_assoc,
      ← Finset.mul_sum, h1, h2, h3, h4] <;> norm_num [add_assoc]
  have hsq := ((((LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)).subtypeL + L.smulRight v :
    LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) →L[ℝ] E) :
      LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) →ₗ[ℝ] E)).normDet_sq_eq_det_gram b
  rw [hgram, Matrix.det_one_add_mul_comm, hYX, Matrix.det_fin_two_of,
    RCLike.ofReal_real_eq_id, id] at hsq
  have hvn : ‖v‖ ^ 2 = ‖(y : E)‖ ^ 2 + s := by
    rw [hvy, @norm_add_sq_real, inner_smul_right, real_inner_comm, ← hℓs, apply_coe_ker,
      norm_smul, hℓsn, Real.norm_eq_abs, mul_pow, sq_abs]
    simp only [s]
    field_simp
    ring
  have hLa : ‖L‖ = ‖(a : E)‖ :=
    ((InnerProductSpace.toDual ℝ (LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ))).symm.norm_map L).symm
  rw [hsq, hLa, hinner a, hvn]
  simp only [s]
  field_simp
  ring

/-- **The Jacobian of a graph map.** The derivative of the graph map `y ↦ y + g y • v` over
`H = ker ℓ` is `h ↦ h + L h • v` (`L` the derivative of `g`); its norm determinant is
`‖L ∘ π - ℓ‖ / ‖ℓ‖`, where `π` is the projection onto `H` along `v`. For an orthogonal chart
(`ℓ = ⟪ν, ·⟫`, `v = ν`, `‖ν‖ = 1`) this is `√(1 + ‖L‖²)`
(`normDet_subtypeL_add_smulRight_orthogonal`). -/
theorem normDet_subtypeL_add_smulRight (hv : ℓ v = 1)
    (L : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) →L[ℝ] ℝ) :
    (((LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)).subtypeL + L.smulRight v :
        LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) →L[ℝ] E) :
        LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) →ₗ[ℝ] E).normDet =
      ‖L ∘L kerProjAlong ℓ hv - ℓ‖ / ‖ℓ‖ := by
  have hℓ : ℓ ≠ 0 := fun h => by simp [h] at hv
  have hℓn : 0 < ‖ℓ‖ := norm_pos_iff.2 hℓ
  set a : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) :=
    (InnerProductSpace.toDual ℝ (LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ))).symm L
  set ℓs : E := (InnerProductSpace.toDual ℝ E).symm ℓ
  have ha : ∀ h : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ), L h = ⟪(a : E), h⟫ :=
    fun h => (InnerProductSpace.toDual_symm_apply).symm
  have hℓs : ∀ x : E, ℓ x = ⟪ℓs, x⟫ := fun x => (InnerProductSpace.toDual_symm_apply).symm
  have hℓsn : ‖ℓs‖ = ‖ℓ‖ := (InnerProductSpace.toDual ℝ E).symm.norm_map ℓ
  have haℓs : ⟪(a : E), ℓs⟫ = 0 := by rw [real_inner_comm, ← hℓs]; exact a.2
  -- `ψ = L ∘ π - ℓ` is the functional of `a - (1 + ⟪a, v⟫) ℓs`
  have hψ : L ∘L kerProjAlong ℓ hv - ℓ =
      InnerProductSpace.toDual ℝ E ((a : E) - (1 + ⟪(a : E), v⟫) • ℓs) := by
    ext x
    have h1 : L (kerProjAlong ℓ hv x) = ⟪(a : E), x⟫ - ℓ x * ⟪(a : E), v⟫ := by
      rw [ha, coe_kerProjAlong, inner_sub_right, inner_smul_right]
    simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply, h1,
      InnerProductSpace.toDual_apply_apply, inner_sub_left, inner_smul_left, conj_trivial,
      ← hℓs]
    ring
  have hψn : ‖L ∘L kerProjAlong ℓ hv - ℓ‖ ^ 2 =
      ‖(a : E)‖ ^ 2 + (1 + ⟪(a : E), v⟫) ^ 2 * ‖ℓ‖ ^ 2 := by
    rw [hψ, LinearIsometryEquiv.norm_map, @norm_sub_sq_real, norm_smul, inner_smul_right,
      haℓs, hℓsn, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hLa : ‖L‖ = ‖(a : E)‖ :=
    ((InnerProductSpace.toDual ℝ (LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ))).symm.norm_map L).symm
  rw [← sq_eq_sq₀ (LinearMap.normDet_nonneg _) (by positivity),
    sq_normDet_subtypeL_add_smulRight hv, div_pow, hψn, hLa]
  field_simp
  ring

/-- **The Jacobian of an orthogonal graph map**: over `(ℝ ∙ ν)ᗮ = ker ⟪ν, ·⟫` along a unit
normal `ν`, the norm determinant of `h ↦ h + L h • ν` is `√(1 + ‖L‖²)`. -/
theorem normDet_subtypeL_add_smulRight_orthogonal {ν : E} (hν : ‖ν‖ = 1)
    (L : LinearMap.ker (innerSL ℝ ν : E →ₗ[ℝ] ℝ) →L[ℝ] ℝ) :
    (((LinearMap.ker (innerSL ℝ ν : E →ₗ[ℝ] ℝ)).subtypeL + L.smulRight ν :
        LinearMap.ker (innerSL ℝ ν : E →ₗ[ℝ] ℝ) →L[ℝ] E) :
        LinearMap.ker (innerSL ℝ ν : E →ₗ[ℝ] ℝ) →ₗ[ℝ] E).normDet = √(1 + ‖L‖ ^ 2) := by
  have hv : innerSL ℝ ν ν = 1 := by
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, hν, one_pow]
  have h0 : ⟪(((InnerProductSpace.toDual ℝ (LinearMap.ker (innerSL ℝ ν : E →ₗ[ℝ] ℝ))).symm L :
      LinearMap.ker (innerSL ℝ ν : E →ₗ[ℝ] ℝ)) : E), ν⟫ = 0 := by
    rw [real_inner_comm, ← innerSL_apply_apply]
    exact ((InnerProductSpace.toDual ℝ (LinearMap.ker (innerSL ℝ ν : E →ₗ[ℝ] ℝ))).symm L).2
  rw [← Real.sqrt_sq (LinearMap.normDet_nonneg _), sq_normDet_subtypeL_add_smulRight hv, h0,
    innerSL_apply_norm, hν]
  norm_num

end GraphJacobian

/-! ### The area formula for graphs -/

section GraphMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ℓ : E →L[ℝ] ℝ} {v : E}
  {g : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) → ℝ}

/-- The derivative of the graph map `y ↦ y + g y • v` is `h ↦ h + g' h • v`. -/
theorem hasFDerivWithinAt_graphAlong {g' : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) →L[ℝ] ℝ}
    {A : Set (LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ))} {y : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)}
    (hg : HasFDerivWithinAt g g' A y) :
    HasFDerivWithinAt (graphAlong ℓ v g)
      ((LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)).subtypeL + g'.smulRight v) A y :=
  (LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)).subtypeL.hasFDerivWithinAt.add (hg.smul_const v)

/-- The graph map is injective: `π ∘ graphAlong = id`. -/
theorem injective_graphAlong (hv : ℓ v = 1) : Injective (graphAlong ℓ v g) :=
  fun y y' h => by simpa using congrArg (kerProjAlong ℓ hv) h

/-- The derivative `h ↦ h + L h • v` of a graph map is injective. -/
theorem injective_subtypeL_add_smulRight (hv : ℓ v = 1)
    (L : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) →L[ℝ] ℝ) :
    Injective ((LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)).subtypeL + L.smulRight v) :=
  fun h h' e => by simpa using congrArg (kerProjAlong ℓ hv) e

/-- The graph map of a continuous function is a measurable embedding. -/
theorem measurableEmbedding_graphAlong [MeasurableSpace E] [BorelSpace E] (hv : ℓ v = 1)
    (hg : Continuous g) :
    MeasurableEmbedding (graphAlong ℓ v g) := by
  have hr : range (graphAlong ℓ v g) = {x | g (kerProjAlong ℓ hv x) = ℓ x} := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      simp [apply_graphAlong hv]
    · intro hx
      refine ⟨kerProjAlong ℓ hv x, ?_⟩
      rw [graphAlong_apply, show g (kerProjAlong ℓ hv x) = ℓ x from hx, coe_kerProjAlong_add_smul]
  refine MeasurableEmbedding.of_measurable_inverse (continuous_graphAlong hg).measurable ?_
    (kerProjAlong ℓ hv).continuous.measurable fun y => kerProjAlong_graphAlong hv y
  rw [hr]
  exact (isClosed_eq (hg.comp (kerProjAlong ℓ hv).continuous) ℓ.continuous).measurableSet

/-- The Jacobian `y ↦ ‖Dg(y) ∘ π - ℓ‖ / ‖ℓ‖` of a chart is measurable. -/
theorem GraphChart.measurable_jacobian [MeasurableSpace E] [BorelSpace E]
    {R : ∀ H : Submodule ℝ E, (H → ℝ) → Prop} {Ω : Set E} (c : GraphChart R Ω) :
    Measurable fun y => ‖fderiv ℝ c.g y ∘L kerProjAlong c.ℓ c.hv - c.ℓ‖ / ‖c.ℓ‖ := by
  have hF : Continuous fun L : LinearMap.ker (c.ℓ : E →ₗ[ℝ] ℝ) →L[ℝ] ℝ =>
      ‖L ∘L kerProjAlong c.ℓ c.hv - c.ℓ‖ / ‖c.ℓ‖ := by
    fun_prop
  exact hF.measurable.comp (measurable_fderiv ℝ c.g)

end GraphMap

section Graph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ℓ : E →L[ℝ] ℝ} {v : E}
  {g : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) → ℝ}

/-- **The area formula for graphs.** Let `Φ y = y + g y • v` be the graph map of `g` over the
hyperplane `H = ker ℓ` (`ℓ v = 1`), with `g` differentiable within a measurable `A ⊆ H` with
derivative `g' y`. Then the `(n-1)`-dimensional Hausdorff measure of the graph over `A` is
`∫_A ‖g' y ∘ π - ℓ‖ / ‖ℓ‖ dν(y)`, where `π` is the projection onto `H` along `v` and
`ν = μHE[n-1]` is Haar measure on `H`. For an orthogonal chart the Jacobian is
`√(1 + ‖g' y‖²)` (`normDet_subtypeL_add_smulRight_orthogonal`). -/
theorem euclideanHausdorffMeasure_image_graphAlong (hv : ℓ v = 1)
    {g' : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) → LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) →L[ℝ] ℝ}
    {A : Set (LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ))} (hA : MeasurableSet A)
    (hg : ∀ y ∈ A, HasFDerivWithinAt g (g' y) A y) :
    μHE[finrank ℝ E - 1] (graphAlong ℓ v g '' A) =
      ∫⁻ y in A, ENNReal.ofReal (‖g' y ∘L kerProjAlong ℓ hv - ℓ‖ / ‖ℓ‖)
        ∂μHE[finrank ℝ E - 1] := by
  rw [← finrank_ker_eq hv, ← lintegral_normDet_fderiv_eq_euclideanHausdorffMeasure_image hA
    (fun y hy => hasFDerivWithinAt_graphAlong (hg y hy))
    (fun y _ => injective_subtypeL_add_smulRight hv _) (injective_graphAlong hv).injOn]
  simp only [normDet_subtypeL_add_smulRight hv]

end Graph

/-! ### The boundary measure in a chart -/

section Chart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {R : ∀ H : Submodule ℝ E, (H → ℝ) → Prop} {Ω : Set E}

/-- **The boundary measure in a chart** (area formula). On a subcylinder of a chart whose graph
function `g` is differentiable over the ball, the boundary measure is the pushforward under the
graph map of `J dν` restricted to the ball, with `ν = μHE[n-1]` the Haar measure of `ker ℓ` and
Jacobian `J y = ‖Dg(y) ∘ π - ℓ‖ / ‖ℓ‖` (`= √(1 + ‖Dg(y)‖²)` for an orthogonal chart). -/
theorem GraphChart.boundaryMeasure_restrict_cylinder_eq (c : GraphChart R Ω) {ρ η : ℝ}
    (hρ : ρ ≤ c.r) (hη0 : 0 < η) (hη : η ≤ c.h)
    (hg : ∀ y ∈ ball (kerProjAlong c.ℓ c.hv c.center) ρ, DifferentiableAt ℝ c.g y) :
    (boundaryMeasure Ω).restrict (c.cylinder ρ η) =
      (((μHE[finrank ℝ E - 1] : Measure (LinearMap.ker (c.ℓ : E →ₗ[ℝ] ℝ))).restrict
        (ball (kerProjAlong c.ℓ c.hv c.center) ρ)).withDensity fun y =>
          ENNReal.ofReal (‖fderiv ℝ c.g y ∘L kerProjAlong c.ℓ c.hv - c.ℓ‖ / ‖c.ℓ‖)).map
        (graphAlong c.ℓ c.v c.g) := by
  have hΦ := (continuous_graphAlong (ℓ := c.ℓ) (v := c.v) c.continuous_g).measurable
  ext A hA
  rw [restrict_apply hA, map_apply hΦ hA, withDensity_apply _ (hΦ hA),
    Measure.restrict_restrict (hΦ hA), boundaryMeasure_apply,
    show A ∩ c.cylinder ρ η ∩ frontier Ω = A ∩ frontier Ω ∩ c.cylinder ρ η by
      rw [inter_assoc, inter_comm (c.cylinder ρ η), ← inter_assoc],
    c.inter_frontier_inter_cylinder_eq_image A hρ hη0 hη]
  exact euclideanHausdorffMeasure_image_graphAlong c.hv ((hΦ hA).inter measurableSet_ball)
    fun y hy => (hg y hy.2).hasFDerivAt.hasFDerivWithinAt

/-- **Integrals over the boundary in a chart** (area formula, lower integral form):
`∫_{∂Ω ∩ cylinder} f dσ = ∫_{ball} f (Φ y) J y dν(y)` for every `f ≥ 0`, with `Φ` the graph
map, `ν = μHE[n-1]` on `ker ℓ` and `J y = ‖Dg(y) ∘ π - ℓ‖ / ‖ℓ‖`. -/
theorem GraphChart.setLIntegral_boundaryMeasure_cylinder (c : GraphChart R Ω) {ρ η : ℝ}
    (hρ : ρ ≤ c.r) (hη0 : 0 < η) (hη : η ≤ c.h)
    (hg : ∀ y ∈ ball (kerProjAlong c.ℓ c.hv c.center) ρ, DifferentiableAt ℝ c.g y)
    (f : E → ℝ≥0∞) :
    ∫⁻ x in c.cylinder ρ η, f x ∂boundaryMeasure Ω =
      ∫⁻ y in ball (kerProjAlong c.ℓ c.hv c.center) ρ,
        ENNReal.ofReal (‖fderiv ℝ c.g y ∘L kerProjAlong c.ℓ c.hv - c.ℓ‖ / ‖c.ℓ‖) *
          f (graphAlong c.ℓ c.v c.g y) ∂μHE[finrank ℝ E - 1] := by
  rw [c.boundaryMeasure_restrict_cylinder_eq hρ hη0 hη hg,
    (measurableEmbedding_graphAlong c.hv c.continuous_g).lintegral_map]
  exact lintegral_withDensity_eq_lintegral_mul_non_measurable _
    (ENNReal.measurable_ofReal.comp c.measurable_jacobian)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _

/-- **Integrals over the boundary in a chart** (area formula, Bochner form):
`∫_{∂Ω ∩ cylinder} F dσ = ∫_{ball} J y • F (Φ y) dν(y)` for every `F : E → G`, with `Φ` the
graph map, `ν = μHE[n-1]` on `ker ℓ` and `J y = ‖Dg(y) ∘ π - ℓ‖ / ‖ℓ‖`. -/
theorem GraphChart.setIntegral_boundaryMeasure_cylinder (c : GraphChart R Ω) {ρ η : ℝ}
    (hρ : ρ ≤ c.r) (hη0 : 0 < η) (hη : η ≤ c.h)
    (hg : ∀ y ∈ ball (kerProjAlong c.ℓ c.hv c.center) ρ, DifferentiableAt ℝ c.g y)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (F : E → G) :
    ∫ x in c.cylinder ρ η, F x ∂boundaryMeasure Ω =
      ∫ y in ball (kerProjAlong c.ℓ c.hv c.center) ρ,
        (‖fderiv ℝ c.g y ∘L kerProjAlong c.ℓ c.hv - c.ℓ‖ / ‖c.ℓ‖) •
          F (graphAlong c.ℓ c.v c.g y) ∂μHE[finrank ℝ E - 1] := by
  rw [c.boundaryMeasure_restrict_cylinder_eq hρ hη0 hη hg,
    (measurableEmbedding_graphAlong c.hv c.continuous_g).integral_map]
  refine (integral_withDensity_eq_integral_smul
    (measurable_real_toNNReal.comp c.measurable_jacobian) _).trans
    (integral_congr_ae (Eventually.of_forall fun y => ?_))
  simp only [comp_apply, NNReal.smul_def,
    Real.coe_toNNReal _ (div_nonneg (norm_nonneg _) (norm_nonneg _))]

end Chart

end PDEResLib

import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Boundary.Measure
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.LinearAlgebra.Transvection.Basic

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
* `tangentConeAt_eq_univ_of_density_one`: at a density point of `s` every vector is tangent to `s`.
* `ApproximatesLinearOn.ae_norm_fderiv_sub_le`: Mathlib's a.e. derivative bound for maps close to
  a linear map, for maps `E → F` into any normed space.
* `lintegral_normDet_fderiv_eq_euclideanHausdorffMeasure_image`: **the area formula**;
  `map_withDensity_normDet_fderiv_eq`: its measure form.
* `abs_det_mul_norm_eq_normDet_mul_norm`: `|det S| ‖w‖` is the Jacobian of `S` on `wᗮ` times
  `‖S w‖`, if `S w` is orthogonal to `S (wᗮ)`.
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
* The Jacobian of a graph map is computed by base times height
  (`abs_det_mul_norm_eq_normDet_mul_norm`): the map extends to a product of two transvections of
  `E` that sends the normal of `ker ℓ` to a normal of the graph.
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
  have : Nonempty X := ⟨x₀⟩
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
    exact image_congr fun x hx ↦ hφ x hx
  have hH := hL.hausdorffMeasure_image_le (d := (d : ℝ)) (Nat.cast_nonneg d)
  rw [himg, ENNReal.rpow_natCast] at hH
  simp only [euclideanHausdorffMeasure_def, smul_apply, ENNReal.smul_def, smul_eq_mul]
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
    simp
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
    Continuous fun A : U →L[ℝ] V ↦ (A : U →ₗ[ℝ] V).normDet := by
  simp_rw [ContinuousLinearMap.normDet_eq_sqrt_det]
  exact Real.continuous_sqrt.comp (ContinuousLinearMap.continuous_det.comp
    ((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := U) (F := V)).continuous.clm_comp
      continuous_id))

omit [FiniteDimensional ℝ V] in
/-- The norm determinant of an injective map is positive. -/
theorem _root_.ContinuousLinearMap.normDet_pos {A : U →L[ℝ] V} (hA : Injective A) :
    0 < (A : U →ₗ[ℝ] V).normDet :=
  (LinearMap.normDet_nonneg _).lt_of_ne' (((A : U →ₗ[ℝ] V).normDet_ne_zero_tfae.out 1 5).2 hA)

end NormDet

/-! ### Derivatives of maps close to a linear map -/

section Derivative

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {s : Set E}

/-- At a point of density one of `s` every vector is tangent to `s`. -/
theorem tangentConeAt_eq_univ_of_density_one {x : E}
    (hx : Tendsto (fun r ↦ μ (s ∩ closedBall x r) / μ (closedBall x r)) (𝓝[>] 0) (𝓝 1)) :
    tangentConeAt ℝ s x = univ := by
  refine eq_univ_of_forall fun z ↦ mem_tangentConeAt_of_frequently (𝓝 z ×ˢ 𝓝[>] (0 : ℝ))
    (fun p ↦ p.2⁻¹) (fun p ↦ p.2 • p.1) ?_ ?_ ?_
  · simpa using (tendsto_snd.mono_right nhdsWithin_le_nhds).smul
      (tendsto_fst (f := 𝓝 z) (g := 𝓝[>] (0 : ℝ)))
  · refine frequently_iff.2 fun hU ↦ ?_
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 hU
    obtain ⟨ε, hε, hεA⟩ := nhds_basis_closedBall.mem_iff.1 hA
    obtain ⟨r, ⟨y, hys, hy⟩, hr⟩ := ((eventually_nonempty_inter_smul_of_density_one μ s x hx _
      measurableSet_closedBall (measure_closedBall_pos μ z hε).ne').and hB).exists
    obtain ⟨_, rfl, _, ⟨a, ha, rfl⟩, rfl⟩ := hy
    exact ⟨(a, r), hAB ⟨hεA ha, hr⟩, hys⟩
  · refine tendsto_fst.congr' ?_
    filter_upwards [tendsto_snd.eventually self_mem_nhdsWithin] with p hp
    rw [inv_smul_smul₀ (ne_of_gt hp)]

/-- If a differentiable function `f` is approximated by a linear map `A` on a set `s`, up to `δ`,
then at almost every `x` in `s` one has `‖f' x - A‖ ≤ δ`. This is Mathlib's
`ApproximatesLinearOn.norm_fderiv_sub_le` for maps into any normed space `F` (Mathlib states it
for `F = E`). -/
theorem _root_.ApproximatesLinearOn.ae_norm_fderiv_sub_le {A : E →L[ℝ] F} {δ : ℝ≥0}
    (hf : ApproximatesLinearOn f A s δ) (hs : MeasurableSet s) (f' : E → E →L[ℝ] F)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) : ∀ᵐ x ∂μ.restrict s, ‖f' x - A‖₊ ≤ δ := by
  filter_upwards [Besicovitch.ae_tendsto_measure_inter_div μ s, ae_restrict_mem hs] with x hx xs
  refine ContinuousLinearMap.opNorm_le_bound _ δ.2 fun z ↦ ?_
  obtain ⟨α, l, _, c, d, hd, hds, hcd⟩ := exists_fun_of_mem_tangentConeAt
    (tangentConeAt_eq_univ_of_density_one μ hx ▸ mem_univ z)
  refine le_of_tendsto_of_tendsto (((hf' x xs).sub A.hasFDerivWithinAt).lim hd hds hcd).norm
    (hcd.norm.const_mul (δ : ℝ)) (hds.mono fun n hn ↦ ?_)
  have h := hf _ hn x xs
  rw [add_sub_cancel_left] at h
  calc ‖c n • ((f - A) (x + d n) - (f - A) x)‖ = ‖c n‖ * ‖f (x + d n) - f x - A (d n)‖ := by
        rw [norm_smul, Pi.sub_apply, Pi.sub_apply, map_add, sub_sub_sub_comm, add_sub_cancel_left]
    _ ≤ ‖c n‖ * (δ * ‖d n‖) := by gcongr
    _ = δ * ‖c n • d n‖ := by rw [norm_smul, mul_left_comm]

end Derivative

/-! ### The area formula -/

section AreaFormula

variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [MeasurableSpace U] [BorelSpace U] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {f : U → V} {f' : U → U →L[ℝ] V} {s : Set U}

/-- **The area formula near an injective linear map `A`, up to the factor `c ^ 2`**: for `c > 1`
there is a precision `δ > 0` such that both inequalities hold on every measurable set on which
`f` approximates `A` up to `δ`. -/
private theorem exists_approx_constant (A : U →L[ℝ] V) {c : ℝ≥0∞} (hc : 1 < c) (hc' : c ≠ ∞) :
    ∃ δ : ℝ≥0, 0 < δ ∧ (Injective A → ∀ (t : Set U) (f : U → V) (f' : U → U →L[ℝ] V),
      MeasurableSet t → ApproximatesLinearOn f A t δ →
      (∀ x ∈ t, HasFDerivWithinAt f (f' x) t x) →
      μHE[finrank ℝ U] (f '' t) ≤
          c ^ 2 * ∫⁻ x in t, ENNReal.ofReal (f' x : U →ₗ[ℝ] V).normDet ∂μHE[finrank ℝ U] ∧
        ∫⁻ x in t, ENNReal.ofReal (f' x : U →ₗ[ℝ] V).normDet ∂μHE[finrank ℝ U] ≤
          c ^ 2 * μHE[finrank ℝ U] (f '' t)) := by
  by_cases hA : Injective A
  swap
  · exact ⟨1, one_pos, fun h ↦ absurd h hA⟩
  obtain ⟨K, -, hK⟩ := (A : U →ₗ[ℝ] V).exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hA)
  have hK' : AntilipschitzWith K A := hK
  set J : (U →L[ℝ] V) → ℝ≥0∞ := fun B ↦ ENNReal.ofReal (B : U →ₗ[ℝ] V).normDet
  have hJ : Continuous J := ENNReal.continuous_ofReal.comp ContinuousLinearMap.continuous_normDet
  have hJA : J A < c * J A := by
    simpa using ENNReal.mul_lt_mul_left (ENNReal.ofReal_pos.2 (A.normDet_pos hA)).ne'
      ENNReal.ofReal_ne_top hc
  obtain ⟨ρ, hρ, hρB⟩ := Metric.eventually_nhds_iff.1
    ((hJ.continuousAt.eventually_lt_const hJA).and
      ((ENNReal.continuous_const_mul hc').comp hJ |>.continuousAt.eventually_const_lt hJA))
  have hT (g : ℝ≥0 → ℝ≥0) (hg : Continuous g) :
      Tendsto (fun δ ↦ (g δ : ℝ≥0∞)) (𝓝[>] 0) (𝓝 (g 0)) :=
    ((ENNReal.continuous_coe.comp hg).tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨δ, h1, h2, h3, h4, hδ⟩ := (((hT (fun δ ↦ (1 + δ * K) ^ finrank ℝ U)
      (by fun_prop)).eventually_lt_const (by simpa using hc)).and
    (((hT (fun δ ↦ δ * K) (by fun_prop)).eventually_lt_const (u := 1) (by simp)).and
    (((hT (fun δ ↦ (1 - δ * K) ^ finrank ℝ U) (by fun_prop)).eventually_const_lt (u := c⁻¹)
      (by simpa using hc)).and
    (((hT id continuous_id).eventually_lt_const (u := ENNReal.ofReal ρ) (by simpa using hρ)).and
      self_mem_nhdsWithin)))).exists
  refine ⟨δ, hδ, fun _ t f f' ht hf hf' ↦ ?_⟩
  have hJf : ∀ᵐ x ∂(μHE[finrank ℝ U]).restrict t, J (f' x) < c * J A ∧ J A < c * J (f' x) := by
    filter_upwards [hf.ae_norm_fderiv_sub_le _ ht f' hf'] with x hx
    exact hρB ((dist_eq_norm _ _).trans_le hx |>.trans_lt (ENNReal.lt_ofReal_iff_toReal_lt
      ENNReal.coe_ne_top |>.1 h4))
  have hc0 : ∀ a, c * (c⁻¹ * a) = a := fun a ↦ by
    rw [← mul_assoc, ENNReal.mul_inv_cancel (by positivity) hc', one_mul]
  constructor
  · calc _ ≤ c * (J A * μHE[finrank ℝ U] t) :=
          (hf.euclideanHausdorffMeasure_image_le hK').trans (by gcongr; exact_mod_cast h1.le)
      _ = c * ∫⁻ _ in t, J A ∂μHE[finrank ℝ U] := by rw [setLIntegral_const]
      _ ≤ c * ∫⁻ x in t, c * J (f' x) ∂μHE[finrank ℝ U] := by
          gcongr 1; exact lintegral_mono_ae (hJf.mono fun x hx ↦ hx.2.le)
      _ = _ := by rw [lintegral_const_mul' _ _ hc', sq, mul_assoc]
  · calc _ ≤ ∫⁻ _ in t, c * J A ∂μHE[finrank ℝ U] := lintegral_mono_ae (hJf.mono fun x hx ↦ hx.1.le)
      _ = c * (c * (c⁻¹ * (J A * μHE[finrank ℝ U] t))) := by rw [setLIntegral_const, hc0, mul_assoc]
      _ ≤ c * (c * μHE[finrank ℝ U] (f '' t)) := by
          gcongr
          refine le_trans ?_ (hf.le_euclideanHausdorffMeasure_image hK' (by exact_mod_cast h2))
          gcongr; exact_mod_cast h3.le
      _ = _ := by rw [sq, mul_assoc]

/-- `a ≤ b` if `a ≤ c ^ 2 b` for every finite `c > 1`. -/
private theorem le_of_forall_le_sq_mul {a b : ℝ≥0∞}
    (h : ∀ c : ℝ≥0∞, 1 < c → c ≠ ∞ → a ≤ c ^ 2 * b) : a ≤ b := by
  have h1 : Tendsto (fun c : ℝ≥0∞ ↦ c ^ 2 * b) (𝓝[>] 1) (𝓝 (1 ^ 2 * b)) :=
    (ENNReal.Tendsto.mul_const ((ENNReal.continuous_pow 2).tendsto 1)
      (Or.inl (by simp))).mono_left nhdsWithin_le_nhds
  rw [one_pow, one_mul] at h1
  have : (𝓝[>] (1 : ℝ≥0∞)).NeBot := nhdsGT_neBot_of_exists_gt ⟨∞, ENNReal.one_lt_top⟩
  refine ge_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (gt_mem_nhds ENNReal.one_lt_top)] with c hc hc' using h c hc hc'.ne

/-- **The area formula** for a map `f : U → V` between finite-dimensional real inner product
spaces that is injective on a measurable set `s` and differentiable within `s`, with injective
derivative `f' x` at every point of `s`: the `(dim U)`-dimensional Hausdorff measure of `f '' s`
is the integral over `s` of the norm determinant (Jacobian) `normDet (f' x) = √(det (f' x)† f' x)`
of the derivative. -/
theorem lintegral_normDet_fderiv_eq_euclideanHausdorffMeasure_image (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) (hinj : ∀ x ∈ s, Injective (f' x))
    (hf : InjOn f s) :
    ∫⁻ x in s, ENNReal.ofReal (f' x : U →ₗ[ℝ] V).normDet ∂μHE[finrank ℝ U] =
      μHE[finrank ℝ U] (f '' s) := by
  rcases s.eq_empty_or_nonempty with rfl | hs_ne
  · simp
  suffices H : ∀ c : ℝ≥0∞, 1 < c → c ≠ ∞ → μHE[finrank ℝ U] (f '' s) ≤ c ^ 2 *
        ∫⁻ x in s, ENNReal.ofReal (f' x : U →ₗ[ℝ] V).normDet ∂μHE[finrank ℝ U] ∧
      ∫⁻ x in s, ENNReal.ofReal (f' x : U →ₗ[ℝ] V).normDet ∂μHE[finrank ℝ U] ≤
        c ^ 2 * μHE[finrank ℝ U] (f '' s) from
    le_antisymm (le_of_forall_le_sq_mul fun c h h' ↦ (H c h h').2)
      (le_of_forall_le_sq_mul fun c h h' ↦ (H c h h').1)
  intro c hc hc'
  choose δ hδ0 hδ using fun A : U →L[ℝ] V ↦ exists_approx_constant A hc hc'
  obtain ⟨t, A, t_disj, t_meas, t_cover, ht, hA⟩ :=
    exists_partition_approximatesLinearOn_of_hasFDerivWithinAt f s f' hf' δ
      fun A ↦ (hδ0 A).ne'
  have hst : s = ⋃ n, s ∩ t n := by rw [← inter_iUnion, inter_eq_self_of_subset_left t_cover]
  have hd : Pairwise (Disjoint on fun n ↦ s ∩ t n) :=
    pairwise_disjoint_mono t_disj fun n ↦ inter_subset_right
  have hm n : MeasurableSet (s ∩ t n) := hs.inter (t_meas n)
  have hd' n : ∀ x ∈ s ∩ t n, HasFDerivWithinAt f (f' x) (s ∩ t n) x :=
    fun x hx ↦ (hf' x hx.1).mono inter_subset_left
  have hμ : μHE[finrank ℝ U] (f '' s) = ∑' n, μHE[finrank ℝ U] (f '' (s ∩ t n)) := by
    conv_lhs => rw [hst, image_iUnion]
    exact measure_iUnion (fun i j hij ↦ (hd hij).image hf inter_subset_left inter_subset_left)
      fun n ↦ (hm n).image_of_continuousOn_injOn (fun x hx ↦ (hd' n x hx).continuousWithinAt)
        (hf.mono inter_subset_left)
  have hI : ∫⁻ x in s, ENNReal.ofReal (f' x : U →ₗ[ℝ] V).normDet ∂μHE[finrank ℝ U] =
      ∑' n, ∫⁻ x in s ∩ t n, ENNReal.ofReal (f' x : U →ₗ[ℝ] V).normDet ∂μHE[finrank ℝ U] := by
    conv_lhs => rw [hst, lintegral_iUnion hm hd]
  have key n := hδ (A n) (by obtain ⟨y, hy, h⟩ := hA hs_ne n; exact h ▸ hinj y hy) _ f f' (hm n)
    (ht n) (hd' n)
  rw [hμ, hI, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  exact ⟨tsum_le_tsum fun n ↦ (key n).1, tsum_le_tsum fun n ↦ (key n).2⟩

/-- **The area formula, measure form**: under the hypotheses of the area formula, the
pushforward under `f` of `μHE[dim U]` on `s` with density `normDet (f' x)` is `μHE[dim U]` on
`f '' s`. -/
theorem map_withDensity_normDet_fderiv_eq (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) (hinj : ∀ x ∈ s, Injective (f' x))
    (hf : InjOn f s) :
    (((μHE[finrank ℝ U] : Measure U).restrict s).withDensity
        fun x ↦ ENNReal.ofReal (f' x : U →ₗ[ℝ] V).normDet).map f =
      (μHE[finrank ℝ U] : Measure V).restrict (f '' s) := by
  classical
  have hfc : ContinuousOn f s := fun x hx ↦ (hf' x hx).continuousWithinAt
  have hu : Measurable (s.piecewise f 0) :=
    hfc.measurable_piecewise continuous_zero.continuousOn hs
  have hfu : ∀ x ∈ s, s.piecewise f 0 x = f x := fun x hx ↦ piecewise_eq_of_mem _ _ _ hx
  have h'f : AEMeasurable f (((μHE[finrank ℝ U] : Measure U).restrict s).withDensity
      fun x ↦ ENNReal.ofReal (f' x : U →ₗ[ℝ] V).normDet) :=
    ⟨s.piecewise f 0, hu, (withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_of_forall_mem hs fun x hx ↦ (hfu x hx).symm)⟩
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
      hpre (fun x hx ↦ (hf' x hx.2).mono inter_subset_right) (fun x hx ↦ hinj x hx.2)
      (hf.mono inter_subset_right), image_preimage_inter]

end AreaFormula

/-! ### The Jacobian of a graph map -/

section GraphJacobian

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ℓ : E →L[ℝ] ℝ} {v : E}

/-- **Base times height**: if `S w` is orthogonal to the image under `S` of the
hyperplane `wᗮ`, then `|det S| ‖w‖` is the Jacobian of `S` on `wᗮ` times `‖S w‖`. -/
theorem abs_det_mul_norm_eq_normDet_mul_norm (S : E →ₗ[ℝ] E) {w : E} (hw : w ≠ 0)
    {H : Submodule ℝ E} (hH : ∀ x, x ∈ H ↔ ⟪w, x⟫ = 0) (hS : ∀ x ∈ H, ⟪S w, S x⟫ = 0) :
    |LinearMap.det S| * ‖w‖ = (S ∘ₗ H.subtype).normDet * ‖S w‖ := by
  have hT : ∀ x y, ⟪LinearMap.adjoint S (S x), y⟫ = ⟪S x, S y⟫ :=
    fun x y ↦ LinearMap.adjoint_inner_left S y (S x)
  have hw0 : ‖w‖ ^ 2 ≠ 0 := by positivity
  have hle : H ≤ H.comap (LinearMap.adjoint S ∘ₗ S) := fun x hx ↦ by
    rw [Submodule.mem_comap, LinearMap.comp_apply, hH, real_inner_comm, hT, real_inner_comm]
    exact hS x hx
  have hr : (LinearMap.adjoint S ∘ₗ S).restrict hle =
      LinearMap.adjoint (S ∘ₗ H.subtype) ∘ₗ (S ∘ₗ H.subtype) := by
    refine LinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left]
    exact hT x y
  have hq : H.mapQ H (LinearMap.adjoint S ∘ₗ S) hle = (‖S w‖ ^ 2 / ‖w‖ ^ 2) • LinearMap.id := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun x ↦ (Submodule.Quotient.eq H).2 ?_)
    have h1 := hS (x - (⟪w, x⟫ / ‖w‖ ^ 2) • w) ((hH _).2 (by
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hw0,
        sub_self]))
    rw [map_sub, map_smul, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      sub_eq_zero] at h1
    change _ - (‖S w‖ ^ 2 / ‖w‖ ^ 2) • x ∈ H
    rw [hH, inner_sub_right, LinearMap.comp_apply, real_inner_comm, hT, real_inner_comm, h1,
      inner_smul_right]
    ring
  have hf : finrank ℝ (E ⧸ H) = 1 := by
    have h1 : H = (ℝ ∙ w)ᗮ := by ext x; rw [hH, Submodule.mem_orthogonal_singleton_iff_inner_right]
    have h2 := (ℝ ∙ w).finrank_add_finrank_orthogonal
    have h3 := H.finrank_quotient_add_finrank
    rw [finrank_span_singleton hw, ← h1] at h2
    lia
  have h := LinearMap.det_eq_det_mul_det H _ hle
  rw [hr, hq, LinearMap.det_smul, hf, LinearMap.det_id, ← LinearMap.normDet_sq,
    ← LinearMap.normDet_sq, RCLike.ofReal_real_eq_id, id, id, mul_one, pow_one] at h
  rw [← LinearMap.normDet_eq_abs_det, ← sq_eq_sq₀ (mul_nonneg (LinearMap.normDet_nonneg _)
    (norm_nonneg _)) (mul_nonneg (LinearMap.normDet_nonneg _) (norm_nonneg _)), mul_pow, h]
  field_simp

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
  have hℓ : ℓ ≠ 0 := fun h ↦ by simp [h] at hv
  set f : E →L[ℝ] ℝ := L ∘L kerProjAlong ℓ hv
  have hfv : f v = 0 := by simp [f]
  have hfH : ∀ x : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ), f x = L x := fun x ↦ by simp [f]
  set w : E := (InnerProductSpace.toDual ℝ E).symm ℓ
  set m : E := (InnerProductSpace.toDual ℝ E).symm (f - ℓ)
  have hw : ∀ x, ⟪w, x⟫ = ℓ x := fun x ↦ InnerProductSpace.toDual_symm_apply
  have hm : ∀ x, ⟪m, x⟫ = f x - ℓ x := fun x ↦ InnerProductSpace.toDual_symm_apply
  have hwn : ‖w‖ = ‖ℓ‖ := (InnerProductSpace.toDual ℝ E).symm.norm_map ℓ
  have hmn : ‖m‖ = ‖f - ℓ‖ := (InnerProductSpace.toDual ℝ E).symm.norm_map _
  have hℓw : ℓ w = ‖ℓ‖ ^ 2 := by rw [← hw, real_inner_self_eq_norm_sq, hwn]
  have hmm : f m - ℓ m = ‖f - ℓ‖ ^ 2 := by rw [← hm, real_inner_self_eq_norm_sq, hmn]
  set u : E := (‖ℓ‖ ^ 2)⁻¹ • (m - f m • v - w)
  set S : E →ₗ[ℝ] E := LinearMap.transvection (f : E →ₗ[ℝ] ℝ) v ∘ₗ
    LinearMap.transvection (ℓ : E →ₗ[ℝ] ℝ) u
  have hS : ∀ x, S x = x + ℓ x • u + f (x + ℓ x • u) • v := fun x ↦ rfl
  have hSH : ∀ x : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ), S x = x + L x • v := fun x ↦ by
    rw [hS, show ℓ x = 0 from x.2, zero_smul, add_zero, hfH]
  have hSw : S w = m := by
    have h1 : w + ℓ w • u = m - f m • v := by
      rw [hℓw, smul_inv_smul₀ (by positivity)]; abel
    rw [hS, h1, map_sub, map_smul, hfv]; simp
  have hdet : LinearMap.det S = - (‖f - ℓ‖ ^ 2 / ‖ℓ‖ ^ 2) := by
    have h1 : ℓ u = (‖ℓ‖ ^ 2)⁻¹ * (-‖f - ℓ‖ ^ 2 - ‖ℓ‖ ^ 2) := by
      simp only [u, map_smul, map_sub, hv, hℓw, smul_eq_mul, ← hmm]; ring
    rw [LinearMap.det_comp, LinearMap.transvection.det, LinearMap.transvection.det,
      ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe, hfv, h1]
    field_simp
    ring
  have h := abs_det_mul_norm_eq_normDet_mul_norm S
    (norm_ne_zero_iff.1 (hwn ▸ norm_ne_zero_iff.2 hℓ)) (H := LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ))
    (fun x ↦ by rw [hw]; rfl) fun x hx ↦ by
      rw [hSw, hSH ⟨x, hx⟩, hm, map_add, map_add, map_smul, map_smul, hfv, hv, hfH ⟨x, hx⟩,
        show ℓ x = 0 from hx]
      simp
  rw [hSw, hdet, hwn, hmn, abs_neg, abs_of_nonneg (by positivity)] at h
  have hSA : S ∘ₗ (LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)).subtype =
      ((LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)).subtypeL + L.smulRight v :
        LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) →L[ℝ] E) := LinearMap.ext hSH
  have hne : ‖f - ℓ‖ ≠ 0 := norm_ne_zero_iff.2 fun h0 ↦ by
    simpa [hfv, hv] using congr($h0 v)
  rw [hSA] at h
  refine mul_right_cancel₀ hne (h.symm.trans ?_)
  field_simp

/-- **The Jacobian of an orthogonal graph map**: over `(ℝ ∙ ν)ᗮ = ker ⟪ν, ·⟫` along a unit
normal `ν`, the norm determinant of `h ↦ h + L h • ν` is `√(1 + ‖L‖²)`. -/
theorem normDet_subtypeL_add_smulRight_orthogonal {ν : E} (hν : ‖ν‖ = 1)
    (L : LinearMap.ker (innerSL ℝ ν : E →ₗ[ℝ] ℝ) →L[ℝ] ℝ) :
    (((LinearMap.ker (innerSL ℝ ν : E →ₗ[ℝ] ℝ)).subtypeL + L.smulRight ν :
        LinearMap.ker (innerSL ℝ ν : E →ₗ[ℝ] ℝ) →L[ℝ] E) :
        LinearMap.ker (innerSL ℝ ν : E →ₗ[ℝ] ℝ) →ₗ[ℝ] E).normDet = √(1 + ‖L‖ ^ 2) := by
  have hv : innerSL ℝ ν ν = 1 := by
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, hν, one_pow]
  set a := (InnerProductSpace.toDual ℝ (LinearMap.ker (innerSL ℝ ν : E →ₗ[ℝ] ℝ))).symm L
  have ha : ⟪ν, (a : E)⟫ = 0 := a.2
  have hL : L ∘L kerProjAlong (innerSL ℝ ν) hv - innerSL ℝ ν = innerSL ℝ ((a : E) - ν) := by
    ext x
    have h : L (kerProjAlong (innerSL ℝ ν) hv x) = ⟪(a : E), x - ⟪ν, x⟫ • ν⟫ :=
      (InnerProductSpace.toDual_symm_apply).symm
    change L (kerProjAlong (innerSL ℝ ν) hv x) - ⟪ν, x⟫ = ⟪(a : E) - ν, x⟫
    rw [h, inner_sub_right, inner_smul_right, real_inner_comm ν (a : E), ha, mul_zero, sub_zero,
      inner_sub_left]
  have hLa : ‖L‖ = ‖(a : E)‖ := ((InnerProductSpace.toDual ℝ _).symm.norm_map L).symm
  rw [normDet_subtypeL_add_smulRight hv, hL, innerSL_apply_norm, innerSL_apply_norm, hν, div_one,
    hLa, ← Real.sqrt_sq (norm_nonneg ((a : E) - ν)), @norm_sub_sq_real, real_inner_comm, ha, hν]
  ring_nf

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
  fun y y' h ↦ by simpa using congrArg (kerProjAlong ℓ hv) h

/-- The derivative `h ↦ h + L h • v` of a graph map is injective. -/
theorem injective_subtypeL_add_smulRight (hv : ℓ v = 1)
    (L : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) →L[ℝ] ℝ) :
    Injective ((LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)).subtypeL + L.smulRight v) :=
  fun h h' e ↦ by simpa using congrArg (kerProjAlong ℓ hv) e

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
    (kerProjAlong ℓ hv).continuous.measurable fun y ↦ kerProjAlong_graphAlong hv y
  rw [hr]
  exact (isClosed_eq (hg.comp (kerProjAlong ℓ hv).continuous) ℓ.continuous).measurableSet

/-- The Jacobian `y ↦ ‖Dg(y) ∘ π - ℓ‖ / ‖ℓ‖` of a chart is measurable. -/
theorem GraphChart.measurable_jacobian [MeasurableSpace E] [BorelSpace E]
    {R : ∀ H : Submodule ℝ E, (H → ℝ) → Prop} {Ω : Set E} (c : GraphChart R Ω) :
    Measurable fun y ↦ ‖fderiv ℝ c.g y ∘L kerProjAlong c.ℓ c.hv - c.ℓ‖ / ‖c.ℓ‖ := by fun_prop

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
    (fun y hy ↦ hasFDerivWithinAt_graphAlong (hg y hy))
    (fun y _ ↦ injective_subtypeL_add_smulRight hv _) (injective_graphAlong hv).injOn]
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
        (ball (kerProjAlong c.ℓ c.hv c.center) ρ)).withDensity fun y ↦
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
    fun y hy ↦ (hg y hy.2).hasFDerivAt.hasFDerivWithinAt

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
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) _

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
    (integral_congr_ae (Eventually.of_forall fun y ↦ ?_))
  simp only [comp_apply, NNReal.smul_def,
    Real.coe_toNNReal _ (div_nonneg (norm_nonneg _) (norm_nonneg _))]

end Chart

end PDEResLib

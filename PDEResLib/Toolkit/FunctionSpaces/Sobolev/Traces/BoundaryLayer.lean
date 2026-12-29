import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Traces.ChartInequality
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.BoundaryLayer.Cover
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Approximation.MeyersSerrin

/-!
# Boundary-layer estimates on Lipschitz domains

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `F` a real
Banach space and `1 ≤ p < ∞`. This file bounds `Lᵖ` integrals over thin layers next to a graph,
and over the boundary layer of a bounded Lipschitz domain, linearly in the width of the layer.

* **Band estimate.** For a band `S = graphBand ℓ hv g z ρ a b` above a continuous graph and a
  sub-band `S'` between the heights `a ≤ a' ≤ b' ≤ b`,

    `(b - a) ∫_{S'} ‖u‖ᵖ ≤ (b' - a') 2^{p-1} ∫_S (‖u‖ᵖ + (b - a)ᵖ ‖∂_v u‖ᵖ)`

  for `u ∈ W^{1,p}(Ω)` with `S ⊆ Ω` (`∂_v u = Du · v`, the derivative along the transversal).
* **Boundary-layer estimate.** For a bounded Lipschitz domain there is `C` with

    `∫_{Ω ∩ {dist(·, ∂Ω) < δ}} ‖u‖ᵖ ≤ C δ ∫_Ω (‖u‖ᵖ + ‖Du‖ᵖ)` for all `δ ≥ 0`, `u ∈ W^{1,p}(Ω)`,

  with an explicit constant on a Lipschitz atlas.

## Main results

* `PDEResLib.ofReal_mul_lintegral_Ioo_le`: the one-dimensional estimate on `(a, b)`.
* `PDEResLib.setLIntegral_graphBand_eq`: Tonelli over bands.
* `PDEResLib.lintegral_graphBand_le_of_contDiffOn`: the band estimate for `u` of class `C¹` on the
  band; `PDEResLib.lintegral_graphBand_le`: for `u ∈ W^{1,p}(Ω)` (any open `Ω ⊇ S`);
  `PDEResLib.lintegral_graphBand_le_lintegral_add`: the same with the full differential.
* `GraphChart.lintegral_band_le`: the strip estimate in a chart, `η ∫_{band ρ 0 s} ‖u‖ᵖ ≤
  s 2^{p-1} max 1 (η ‖v‖)ᵖ ∫_{band ρ 0 η} (‖u‖ᵖ + ‖Du‖ᵖ)` for `s ≤ η ≤ h`, `ρ ≤ r`;
  `GraphChart.lintegral_band_le_enorm`: its bundled form with `2 ‖u‖ᵖ_{W^{1,p}}`.
* `LipschitzAtlas.lintegral_layer_le`: the boundary-layer estimate with explicit constant, for
  `δ ≤ layerWidth`; `LipschitzAtlas.lintegral_layer_le_all`: for all `δ`, with the explicit
  constant `LipschitzAtlas.layerConst`.
* `HasLipschitzBoundary.exists_lintegral_layer_le`: existence form, for all `δ`.
* `HasLipschitzBoundary.exists_integral_layer_le`, `exists_integral_layer_sq_le`: bundled forms
  `∫_{layer δ} ‖u‖ᵖ ≤ C δ ‖u‖ᵖ_{W^{1,p}}` and `∫_{layer δ} ‖u‖² ≤ C δ ‖u‖²_{H¹}`, through
  `WkpSpace.lintegral_enorm_rpow_add_le`: `∫_Ω (‖u‖ᵖ + ‖Du‖ᵖ) ≤ 2 ‖u‖ᵖ_{W^{1,p}}`.

## Implementation notes

* Design: `Core/Domains/DESIGN.md`, wave D2E. This file is placed in `Traces/` beside the chart
  trace inequality, whose Tonelli over graph regions it reuses; `Domains/` stays geometric (the
  band cover is `Domains/BoundaryLayer/Cover.lean`).
* The proof integrates the one-dimensional estimate along the transversal `v` (Tonelli in graph
  coordinates). Functions of `W^{1,p}(Ω)` are reached by the Meyers–Serrin theorem on `Ω`, so no
  smoothing inside the band, no margin and no hypothesis on `∂Ω` is needed for the band estimate.
* The boundary layer is `Ω ∩ thickening δ (frontier Ω)`; for the old form with `infDist` see
  `setOf_infDist_frontier_lt_subset`. All integrals are lower Lebesgue integrals; the `p = 2`
  statement is the case `p = 2` of the `Lᵖ` one.
-/

open MeasureTheory Measure Set Metric Module Filter Topology Bornology TopologicalSpace
open scoped NNReal ENNReal

noncomputable section

namespace PDEResLib

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-! ### The one-dimensional estimate -/

section OneDim

variable {f f' : ℝ → F} {a b : ℝ}

/-- `‖f s‖ ≤ ‖f t‖ + ∫_a^b ‖f'‖` for `s, t ∈ (a, b)`, if `f' = df/dt` is continuous on `(a, b)`. -/
theorem enorm_le_enorm_add_lintegral_of_mem_Ioo (hf : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hf' : ContinuousOn f' (Ioo a b)) {s t : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) :
    ‖f s‖ₑ ≤ ‖f t‖ₑ + ∫⁻ τ in Ioo a b, ‖f' τ‖ₑ := by
  have hsub : uIcc t s ⊆ Ioo a b := ordConnected_Ioo.uIcc_subset ht hs
  have hftc : ∫ τ in t..s, f' τ = f s - f t :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ hτ ↦ hf τ (hsub hτ))
      (hf'.mono hsub).intervalIntegrable
  have h1 : f s = f t + ∫ τ in t..s, f' τ := by rw [hftc, add_sub_cancel]
  rw [h1]
  refine (eNorm_add_le _ _).trans (add_le_add le_rfl ?_)
  have h2 : ‖∫ τ in t..s, f' τ‖ₑ = ‖∫ τ in uIoc t s, f' τ‖ₑ := by
    simp only [← ofReal_norm, intervalIntegral.norm_integral_eq_norm_integral_uIoc]
  rw [h2]
  exact (eNorm_integral_le_lintegral_eNorm _).trans
    (lintegral_mono_set (uIoc_subset_uIcc.trans hsub))

omit [NormedSpace ℝ F] [CompleteSpace F] in
/-- Hölder on `(a, b)`: `(∫_a^b ‖f'‖)ᵖ ≤ (b - a)^{p-1} ∫_a^b ‖f'‖ᵖ` for `1 ≤ p`. -/
theorem lintegral_enorm_rpow_le (hf' : ContinuousOn f' (Ioo a b)) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ τ in Ioo a b, ‖f' τ‖ₑ) ^ p ≤
      ENNReal.ofReal (b - a) ^ (p - 1) * ∫⁻ τ in Ioo a b, ‖f' τ‖ₑ ^ p := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hm : AEStronglyMeasurable f' (volume.restrict (Ioo a b)) :=
    hf'.aestronglyMeasurable measurableSet_Ioo
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := ENNReal.ofReal p)
    (by simpa using hp) hm
  rw [eLpNorm_one_eq_lintegral_eNorm (by fun_prop), eLpNorm_eq_lintegral_rpow_eNorm_toReal
    (by simpa using zero_lt_one.trans_le hp) ENNReal.ofReal_ne_top (by fun_prop),
    ENNReal.toReal_ofReal hp0, Measure.restrict_apply_univ, Real.volume_Ioo,
    ENNReal.toReal_one, div_one] at h1
  calc (∫⁻ τ in Ioo a b, ‖f' τ‖ₑ) ^ p
      ≤ ((∫⁻ τ in Ioo a b, ‖f' τ‖ₑ ^ p) ^ (1 / p) * ENNReal.ofReal (b - a) ^ (1 - 1 / p)) ^ p :=
        ENNReal.rpow_le_rpow h1 hp0
    _ = (∫⁻ τ in Ioo a b, ‖f' τ‖ₑ ^ p) ^ (1 / p * p) *
          ENNReal.ofReal (b - a) ^ ((1 - 1 / p) * p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    _ = _ := by
        have hp' : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
        rw [show 1 / p * p = 1 by field_simp, show (1 - 1 / p) * p = p - 1 by field_simp,
          ENNReal.rpow_one, mul_comm]

/-- **One-dimensional layer estimate**: for `f` with derivative `f'` continuous on `(a, b)`,
`a ≤ a' ≤ b' ≤ b` and `1 ≤ p`,
`(b - a) ∫_{a'}^{b'} ‖f‖ᵖ ≤ (b' - a') 2^{p-1} ∫_a^b (‖f‖ᵖ + (b - a)ᵖ ‖f'‖ᵖ)`.
No boundary values and no integrability are assumed. -/
theorem ofReal_mul_lintegral_Ioo_le (hf : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hf' : ContinuousOn f' (Ioo a b)) {p : ℝ} (hp : 1 ≤ p) {a' b' : ℝ} (ha : a ≤ a')
    (hb : b' ≤ b) :
    ENNReal.ofReal (b - a) * ∫⁻ t in Ioo a' b', ‖f t‖ₑ ^ p ≤
      ENNReal.ofReal (b' - a') * 2 ^ (p - 1) *
        ∫⁻ t in Ioo a b, (‖f t‖ₑ ^ p + ENNReal.ofReal (b - a) ^ p * ‖f' t‖ₑ ^ p) := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  set H := ENNReal.ofReal (b - a)
  set J := ∫⁻ τ in Ioo a b, ‖f' τ‖ₑ ^ p
  set X := ∫⁻ t in Ioo a b, (‖f t‖ₑ ^ p + H ^ p * ‖f' t‖ₑ ^ p) with hXdef
  have hfc : ContinuousOn f (Ioo a b) := fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt
  have hfm : AEMeasurable (fun t ↦ ‖f t‖ₑ ^ p) (volume.restrict (Ioo a b)) :=
    ((ENNReal.continuous_rpow_const.comp_continuousOn hfc.eNorm).aemeasurable measurableSet_Ioo)
  have hX : X = (∫⁻ t in Ioo a b, ‖f t‖ₑ ^ p) + H ^ p * J := by
    rw [hXdef, lintegral_add_left' hfm, lintegral_const_mul' _ _
      (ENNReal.rpow_ne_top_of_nonneg hp0 ENNReal.ofReal_ne_top)]
  have hH : H * H ^ (p - 1) = H ^ p := by
    have h1 := ENNReal.rpow_add_of_nonneg (x := H) 1 (p - 1) zero_le_one (by linarith)
    rw [ENNReal.rpow_one, add_sub_cancel] at h1
    exact h1.symm
  -- the pointwise bound `(b - a) ‖f s‖ᵖ ≤ 2^{p-1} X`
  have hpt : ∀ s ∈ Ioo a b, H * ‖f s‖ₑ ^ p ≤ 2 ^ (p - 1) * X := by
    intro s hs
    have h1 : ∀ t ∈ Ioo a b, ‖f s‖ₑ ^ p ≤ 2 ^ (p - 1) * (‖f t‖ₑ ^ p + H ^ (p - 1) * J) := by
      intro t ht
      calc ‖f s‖ₑ ^ p ≤ (‖f t‖ₑ + ∫⁻ τ in Ioo a b, ‖f' τ‖ₑ) ^ p :=
            ENNReal.rpow_le_rpow (enorm_le_enorm_add_lintegral_of_mem_Ioo hf hf' hs ht) hp0
        _ ≤ 2 ^ (p - 1) * (‖f t‖ₑ ^ p + (∫⁻ τ in Ioo a b, ‖f' τ‖ₑ) ^ p) :=
            ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp
        _ ≤ _ := by gcongr; exact lintegral_enorm_rpow_le hf' hp
    calc H * ‖f s‖ₑ ^ p = ∫⁻ _ in Ioo a b, ‖f s‖ₑ ^ p := by
          rw [setLIntegral_const, Real.volume_Ioo, mul_comm]
      _ ≤ ∫⁻ t in Ioo a b, 2 ^ (p - 1) * (‖f t‖ₑ ^ p + H ^ (p - 1) * J) :=
          setLIntegral_mono' measurableSet_Ioo h1
      _ = 2 ^ (p - 1) * ((∫⁻ t in Ioo a b, ‖f t‖ₑ ^ p) + H * (H ^ (p - 1) * J)) := by
          rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith)
            ENNReal.ofNat_ne_top), lintegral_add_left' hfm, setLIntegral_const,
            Real.volume_Ioo, mul_comm (H ^ (p - 1) * J)]
      _ = 2 ^ (p - 1) * X := by rw [hX, ← mul_assoc, hH]
  calc H * ∫⁻ t in Ioo a' b', ‖f t‖ₑ ^ p = ∫⁻ t in Ioo a' b', H * ‖f t‖ₑ ^ p :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ _ in Ioo a' b', 2 ^ (p - 1) * X :=
        setLIntegral_mono' measurableSet_Ioo fun s hs ↦
          hpt s ⟨ha.trans_lt hs.1, hs.2.trans_le hb⟩
    _ = _ := by rw [setLIntegral_const, Real.volume_Ioo, mul_comm, mul_assoc]

end OneDim

/-! ### Bands: Tonelli and the estimate for `C¹` functions -/

section Band

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {ℓ : E →L[ℝ] ℝ} {v : E}

omit [NormedSpace ℝ F] [CompleteSpace F] in
/-- **Tonelli over bands**: if the graph coordinates push `μ` forward to `c • ν.prod volume`, then
`∫_{graphBand z ρ a b} G dμ = c ∫_{ball (π z) ρ} ∫_a^b G (y + (g y + t) • v) dt dν(y)`. -/
theorem setLIntegral_graphBand_eq (hv : ℓ v = 1) {g : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) → ℝ}
    (hg : Measurable g) {μ : Measure E} {ν : Measure (LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ))}
    {c : ℝ≥0} (hμ : μ.map (kerProdEquivAlong ℓ hv) = c • ν.prod volume) (z : E) (ρ a b : ℝ)
    {G : E → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x in graphBand ℓ hv g z ρ a b, G x ∂μ =
      c * ∫⁻ y in ball (kerProjAlong ℓ hv z) ρ, (∫⁻ t in Ioo a b, G ((y : E) + (g y + t) • v)) ∂ν :=
  setLIntegral_graphRegion_eq hv hg hμ measurableSet_ball measurableSet_Ioo hG

omit [MeasurableSpace E] [BorelSpace E] in
/-- The point `y + (g y + t) • v` lies in the band if `π z`-ball contains `y` and `t ∈ (a, b)`. -/
theorem coe_add_smul_mem_graphBand (hv : ℓ v = 1) {g : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) → ℝ}
    {z : E} {ρ a b : ℝ} {y : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)} (hy : y ∈ ball (kerProjAlong ℓ hv z) ρ)
    {t : ℝ} (ht : t ∈ Ioo a b) : (y : E) + (g y + t) • v ∈ graphBand ℓ hv g z ρ a b := by
  refine ⟨by rwa [kerProjAlong_coe_add_smul], ?_⟩
  rw [kerProjAlong_coe_add_smul]
  simpa [hv] using ht

omit [NormedSpace ℝ E] [BorelSpace E] in
/-- The indicator of an open set `S` of a function continuous on `S` is measurable. -/
private theorem measurable_indicator_of_continuousOn {S : Set E} (hS : IsOpen S) {G : E → ℝ≥0∞}
    (hG : ContinuousOn G S) [OpensMeasurableSpace E] : Measurable (S.indicator G) := by
  classical
  rw [← piecewise_eq_indicator]
  exact hG.measurable_piecewise continuousOn_const hS.measurableSet

variable [FiniteDimensional ℝ E]

/-- **Band estimate for `C¹` functions**: for a continuous graph, `a ≤ a' ≤ b' ≤ b`, `1 ≤ p`, an
additive Haar measure `μ` and `u` of class `C¹` on the band `S = graphBand z ρ a b`, with the
sub-band `S' = graphBand z ρ a' b'`,
`(b - a) ∫_{S'} ‖u‖ᵖ ≤ (b' - a') 2^{p-1} ∫_S (‖u‖ᵖ + (b - a)ᵖ ‖Du · v‖ᵖ)`. -/
theorem lintegral_graphBand_le_of_contDiffOn (hv : ℓ v = 1)
    {g : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) → ℝ} (hg : Continuous g) (μ : Measure E)
    [μ.IsAddHaarMeasure] {p : ℝ} (hp : 1 ≤ p) (z : E) {ρ a a' b' b : ℝ} (ha : a ≤ a')
    (hb : b' ≤ b) {u : E → F} (hu : ContDiffOn ℝ 1 u (graphBand ℓ hv g z ρ a b)) :
    ENNReal.ofReal (b - a) * ∫⁻ x in graphBand ℓ hv g z ρ a' b', ‖u x‖ₑ ^ p ∂μ ≤
      ENNReal.ofReal (b' - a') * 2 ^ (p - 1) * ∫⁻ x in graphBand ℓ hv g z ρ a b,
        (‖u x‖ₑ ^ p + ENNReal.ofReal (b - a) ^ p * ‖fderiv ℝ u x v‖ₑ ^ p) ∂μ := by
  have := isAddHaarMeasure_euclideanHausdorffMeasure_ker hv
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  set ν := (μHE[finrank ℝ E - 1] : Measure (LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)))
  obtain ⟨c, -, hμ⟩ := exists_map_kerProdEquivAlong_eq_smul hv μ ν
  set S := graphBand ℓ hv g z ρ a b
  set S' := graphBand ℓ hv g z ρ a' b'
  set B := ball (kerProjAlong ℓ hv z) ρ
  set H := ENNReal.ofReal (b - a)
  set D := ENNReal.ofReal (b' - a') * 2 ^ (p - 1)
  have hSo : IsOpen S := isOpen_graphBand hg z ρ a b
  have hSS : S' ⊆ S := graphBand_mono le_rfl ha hb
  have hDt : D ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top)
  have hHp : H ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp0 ENNReal.ofReal_ne_top
  have hDu : ContinuousOn (fderiv ℝ u) S := hu.continuousOn_fderiv_of_isOpen hSo le_rfl
  have hc1 : ContinuousOn (fun x ↦ ‖u x‖ₑ ^ p) S :=
    ENNReal.continuous_rpow_const.comp_continuousOn hu.continuousOn.eNorm
  have hc2 : ContinuousOn (fun x ↦ ‖u x‖ₑ ^ p + H ^ p * ‖fderiv ℝ u x v‖ₑ ^ p) S :=
    hc1.add ((ENNReal.continuous_const_mul hHp).comp_continuousOn
      (ENNReal.continuous_rpow_const.comp_continuousOn (hDu.clm_apply continuousOn_const).eNorm))
  set G₁ : E → ℝ≥0∞ := S.indicator fun x ↦ ‖u x‖ₑ ^ p
  set G : E → ℝ≥0∞ := S.indicator fun x ↦ ‖u x‖ₑ ^ p + H ^ p * ‖fderiv ℝ u x v‖ₑ ^ p
  have hmem : ∀ y ∈ B, ∀ t ∈ Ioo a b, (y : E) + (g y + t) • v ∈ S := fun y hy t ht ↦
    coe_add_smul_mem_graphBand hv hy ht
  -- the one-dimensional estimate on each fibre
  have hfib : ∀ y ∈ B, H * ∫⁻ t in Ioo a' b', G₁ ((y : E) + (g y + t) • v) ≤
      D * ∫⁻ t in Ioo a b, G ((y : E) + (g y + t) • v) := by
    intro y hy
    set φ : ℝ → E := fun t ↦ (y : E) + (g y + t) • v
    have hφ : Continuous φ :=
      continuous_const.add ((continuous_const.add continuous_id).smul continuous_const)
    have hderiv : ∀ t ∈ Ioo a b, HasDerivAt (fun t ↦ u (φ t)) (fderiv ℝ u (φ t) v) t := by
      intro t ht
      have h1 : HasDerivAt φ v t := by
        have := (((hasDerivAt_id t).const_add (g y)).smul_const v).const_add (y : E)
        simp only [id_eq, one_smul] at this
        exact this
      exact ((hu.differentiableOn one_ne_zero (φ t) (hmem y hy t ht)).differentiableAt
        (hSo.mem_nhds (hmem y hy t ht))).hasFDerivAt.comp_hasDerivAt t h1
    have hcont : ContinuousOn (fun t ↦ fderiv ℝ u (φ t) v) (Ioo a b) :=
      (hDu.comp hφ.continuousOn fun t ht ↦ hmem y hy t ht).clm_apply continuousOn_const
    have e1 : ∫⁻ t in Ioo a' b', G₁ (φ t) = ∫⁻ t in Ioo a' b', ‖u (φ t)‖ₑ ^ p :=
      setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦
        indicator_of_mem (hmem y hy t ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩) _
    have e2 : ∫⁻ t in Ioo a b, G (φ t) =
        ∫⁻ t in Ioo a b, (‖u (φ t)‖ₑ ^ p + H ^ p * ‖fderiv ℝ u (φ t) v‖ₑ ^ p) :=
      setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ indicator_of_mem (hmem y hy t ht) _
    rw [e1, e2]
    exact ofReal_mul_lintegral_Ioo_le hderiv hcont hp ha hb
  have hL : ∫⁻ x in S', ‖u x‖ₑ ^ p ∂μ = ∫⁻ x in S', G₁ x ∂μ :=
    setLIntegral_congr_fun (isOpen_graphBand hg z ρ a' b').measurableSet fun x hx ↦
      (indicator_of_mem (hSS hx) (fun x ↦ ‖u x‖ₑ ^ p)).symm
  have hR : ∫⁻ x in S, (‖u x‖ₑ ^ p + H ^ p * ‖fderiv ℝ u x v‖ₑ ^ p) ∂μ = ∫⁻ x in S, G x ∂μ :=
    setLIntegral_congr_fun hSo.measurableSet fun x hx ↦
      (indicator_of_mem hx (fun x ↦ ‖u x‖ₑ ^ p + H ^ p * ‖fderiv ℝ u x v‖ₑ ^ p)).symm
  rw [hL, hR, setLIntegral_graphBand_eq hv hg.measurable hμ z ρ a' b'
    (measurable_indicator_of_continuousOn hSo hc1), setLIntegral_graphBand_eq hv hg.measurable hμ z
    ρ a b (measurable_indicator_of_continuousOn hSo hc2)]
  calc H * (c * ∫⁻ y in B, (∫⁻ t in Ioo a' b', G₁ ((y : E) + (g y + t) • v)) ∂ν)
      = c * ∫⁻ y in B, H * (∫⁻ t in Ioo a' b', G₁ ((y : E) + (g y + t) • v)) ∂ν := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        ring
    _ ≤ c * ∫⁻ y in B, D * (∫⁻ t in Ioo a b, G ((y : E) + (g y + t) • v)) ∂ν := by
        gcongr c * ?_
        exact setLIntegral_mono' measurableSet_ball hfib
    _ = D * (c * ∫⁻ y in B, (∫⁻ t in Ioo a b, G ((y : E) + (g y + t) • v)) ∂ν) := by
        rw [lintegral_const_mul' _ _ hDt]
        ring

end Band

/-! ### Bands: the estimate in `W^{1,p}` -/

section Sobolev

/-- If `f n → f₀` in `Lᵖ(ν)`, `1 ≤ p < ∞`, then `∫ ‖f n‖ᵖ dν → ∫ ‖f₀‖ᵖ dν`. -/
private theorem tendsto_lintegral_enorm_rpow {α G : Type*} [MeasurableSpace α]
    [NormedAddCommGroup G] {ν : Measure α} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ⊤)
    {f : ℕ → α → G} {f₀ : α → G} (hf : ∀ n, AEStronglyMeasurable (f n) ν) (hf₀ : MemLp f₀ p ν)
    (hlim : Tendsto (fun n ↦ eLpNorm (f n - f₀) p ν) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫⁻ x, ‖f n x‖ₑ ^ p.toReal ∂ν) atTop (𝓝 (∫⁻ x, ‖f₀ x‖ₑ ^ p.toReal ∂ν)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have key : ∀ h : α → G, AEStronglyMeasurable h ν →
      ∫⁻ x, ‖h x‖ₑ ^ p.toReal ∂ν = eLpNorm h p ν ^ p.toReal := fun h hh ↦ by
    rw [lintegral_rpow_eNorm_eq_rpow_eLpNorm' (ENNReal.toReal_pos hp0 hp'),
      eLpNorm_eq_eLpNorm' hp0 hp' hh]
  simp_rw [fun n ↦ key _ (hf n), key _ hf₀.aestronglyMeasurable]
  refine (ENNReal.continuous_rpow_const.tendsto _).comp ?_
  set a := eLpNorm f₀ p ν
  have hup : ∀ n, eLpNorm (f n) p ν ≤ a + eLpNorm (f n - f₀) p ν := fun n ↦ by
    calc eLpNorm (f n) p ν = eLpNorm (f₀ + (f n - f₀)) p ν := by rw [add_sub_cancel]
      _ ≤ _ := eLpNorm_add_le hp
  have hlow : ∀ n, a - eLpNorm (f n - f₀) p ν ≤ eLpNorm (f n) p ν := fun n ↦ by
    rw [tsub_le_iff_right]
    calc a = eLpNorm (f n - (f n - f₀)) p ν := by rw [sub_sub_cancel]
      _ ≤ _ := eLpNorm_sub_le hp
  have h1 : Tendsto (fun n ↦ a - eLpNorm (f n - f₀) p ν) atTop (𝓝 a) := by
    simpa using ENNReal.Tendsto.sub tendsto_const_nhds hlim (Or.inl hf₀.eLpNorm_ne_top)
  have h2 : Tendsto (fun n ↦ a + eLpNorm (f n - f₀) p ν) atTop (𝓝 a) := by
    simpa using tendsto_const_nhds.add hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2 hlow hup

/-- A squeeze for `Lᵖ` errors: if `‖A n x‖ ≤ C ‖B n x‖` and `‖B n‖_{Lᵖ(ν')} → 0`, then
`‖A n‖_{Lᵖ(ν)} → 0` for `ν ≤ ν'`. -/
private theorem tendsto_eLpNorm_of_le {α G G' : Type*} [MeasurableSpace α] [NormedAddCommGroup G]
    [NormedAddCommGroup G'] {ν ν' : Measure α} (hνν' : ν ≤ ν') {p : ℝ≥0∞} {A : ℕ → α → G}
    {B : ℕ → α → G'} {C : ℝ} (hA : ∀ n, AEStronglyMeasurable (A n) ν)
    (hAB : ∀ n x, ‖A n x‖ ≤ C * ‖B n x‖)
    (hB : Tendsto (fun n ↦ eLpNorm (B n) p ν') atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (A n) p ν) atTop (𝓝 0) := by
  have hC := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) hB (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at hC
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hC (fun _ ↦ bot_le)
    fun n ↦ ?_
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hA n) (ae_of_all _ (hAB n)) p).trans ?_
  gcongr

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {p : ℝ≥0∞} {ℓ : E →L[ℝ] ℝ} {v : E}

/-- **Band estimate in `W^{1,p}`**: for a continuous graph, `a ≤ a' ≤ b' ≤ b`, `1 ≤ p < ∞` and
`u ∈ W^{1,p}(Ω; F)` with the band `S = graphBand z ρ a b` inside `Ω`, with
`S' = graphBand z ρ a' b'` and `∂_v u = Du · v` the weak derivative along the transversal,
`(b - a) ∫_{S'} ‖u‖ᵖ ≤ (b' - a') 2^{p-1} ∫_S (‖u‖ᵖ + (b - a)ᵖ ‖∂_v u‖ᵖ)`. -/
theorem lintegral_graphBand_le (hv : ℓ v = 1) {g : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) → ℝ}
    (hg : Continuous g) (hp : 1 ≤ p) (hp' : p ≠ ⊤) (z : E) {ρ a a' b' b : ℝ} (ha : a ≤ a')
    (hb : b' ≤ b) (hS : graphBand ℓ hv g z ρ a b ⊆ Ω) {u : E → F} (hu : MemWkp μ Ω p 1 u) :
    ENNReal.ofReal (b - a) * ∫⁻ x in graphBand ℓ hv g z ρ a' b', ‖u x‖ₑ ^ p.toReal ∂μ ≤
      ENNReal.ofReal (b' - a') * 2 ^ (p.toReal - 1) * ∫⁻ x in graphBand ℓ hv g z ρ a b,
        (‖u x‖ₑ ^ p.toReal + ENNReal.ofReal (b - a) ^ p.toReal * ‖weakFDeriv μ Ω u x v‖ₑ ^ p.toReal)
          ∂μ := by
  have hq : 1 ≤ p.toReal := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono hp' hp
  set q := p.toReal
  set S := graphBand ℓ hv g z ρ a b
  set S' := graphBand ℓ hv g z ρ a' b'
  set H := ENNReal.ofReal (b - a)
  set D := ENNReal.ofReal (b' - a') * 2 ^ (q - 1)
  have hSo : IsOpen S := isOpen_graphBand hg z ρ a b
  have hSS : S' ⊆ S := graphBand_mono le_rfl ha hb
  have hS'm : MeasurableSet S' := (isOpen_graphBand hg z ρ a' b').measurableSet
  have hDt : D ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top)
  have hHq : H ^ q ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top
  have hμS : μ.restrict S ≤ μ.restrict Ω := Measure.restrict_mono hS le_rfl
  have hμS' : μ.restrict S' ≤ μ.restrict Ω := Measure.restrict_mono (hSS.trans hS) le_rfl
  obtain ⟨w, hw, hlim⟩ := hu.exists_contDiffOn_tendsto hp hp'
  have hwS : ∀ n, ContDiffOn ℝ 1 (w n) S := fun n ↦
    ((hw n).1.of_le (by exact_mod_cast le_top)).mono hS
  have hDw : ∀ n, ContinuousOn (fderiv ℝ (w n)) S := fun n ↦
    (hwS n).continuousOn_fderiv_of_isOpen hSo le_rfl
  -- the estimate for the smooth approximants
  have hn : ∀ n, H * ∫⁻ x in S', ‖w n x‖ₑ ^ q ∂μ ≤ D * ((∫⁻ x in S, ‖w n x‖ₑ ^ q ∂μ) +
      H ^ q * ∫⁻ x in S, ‖fderiv ℝ (w n) x v‖ₑ ^ q ∂μ) := fun n ↦ by
    have h := lintegral_graphBand_le_of_contDiffOn hv hg μ hq z ha hb (hwS n)
    have hm : AEMeasurable (fun x ↦ ‖w n x‖ₑ ^ q) (μ.restrict S) :=
      (ENNReal.continuous_rpow_const.comp_continuousOn (hwS n).continuousOn.eNorm).aemeasurable
        hSo.measurableSet
    rwa [lintegral_add_left' hm, lintegral_const_mul' _ _ hHq] at h
  -- convergence of the three integrals
  have hu0 : ∀ n x, ‖w n x - u x‖ ≤
      1 * ‖iteratedFDeriv ℝ 0 (w n) x - weakIteratedFDeriv μ Ω 0 u x‖ := fun n x ↦ by
    have h := (iteratedFDeriv ℝ 0 (w n) x - weakIteratedFDeriv μ Ω 0 u x).le_opNorm Fin.elim0
    simpa [weakIteratedFDeriv_zero_apply] using h
  have hu1 : ∀ n x, ‖fderiv ℝ (w n) x v - weakFDeriv μ Ω u x v‖ ≤
      ‖v‖ * ‖iteratedFDeriv ℝ 1 (w n) x - weakIteratedFDeriv μ Ω 1 u x‖ := fun n x ↦ by
    have h := (iteratedFDeriv ℝ 1 (w n) x - weakIteratedFDeriv μ Ω 1 u x).le_opNorm fun _ ↦ v
    rw [_root_.sub_apply, iteratedFDeriv_one_apply, ← weakFDeriv_apply] at h
    simpa [mul_comm] using h
  have hT : ∀ {T : Set E}, MeasurableSet T → T ⊆ S → Tendsto (fun n ↦ ∫⁻ x in T, ‖w n x‖ₑ ^ q ∂μ)
      atTop (𝓝 (∫⁻ x in T, ‖u x‖ₑ ^ q ∂μ)) := fun {T} hT hTS ↦
    tendsto_lintegral_enorm_rpow hp hp'
      (fun n ↦ ((hwS n).continuousOn.mono hTS).aestronglyMeasurable hT)
      (hu.memLp.mono_measure (Measure.restrict_mono (hTS.trans hS) le_rfl))
      (tendsto_eLpNorm_of_le (Measure.restrict_mono (hTS.trans hS) le_rfl)
        (fun n ↦ (((hwS n).continuousOn.mono hTS).aestronglyMeasurable hT).sub
          (hu.memLp.aestronglyMeasurable.mono_measure
            (Measure.restrict_mono (hTS.trans hS) le_rfl))) hu0 (hlim 0 (by simp)))
  have hTD : Tendsto (fun n ↦ ∫⁻ x in S, ‖fderiv ℝ (w n) x v‖ₑ ^ q ∂μ) atTop
      (𝓝 (∫⁻ x in S, ‖weakFDeriv μ Ω u x v‖ₑ ^ q ∂μ)) := by
    have hm : MemLp (fun x ↦ weakFDeriv μ Ω u x v) p (μ.restrict Ω) :=
      (ContinuousLinearMap.apply ℝ F v).comp_memLp' (hu.memLp_weakFDeriv le_rfl)
    exact tendsto_lintegral_enorm_rpow hp hp'
      (fun n ↦ ((hDw n).clm_apply continuousOn_const).aestronglyMeasurable hSo.measurableSet)
      (hm.mono_measure hμS) (tendsto_eLpNorm_of_le hμS (fun n ↦
        (((hDw n).clm_apply continuousOn_const).aestronglyMeasurable hSo.measurableSet).sub
          (hm.aestronglyMeasurable.mono_measure hμS)) hu1 (hlim 1 le_rfl))
  have hum : AEMeasurable (fun x ↦ ‖u x‖ₑ ^ q) (μ.restrict S) :=
    ((hu.memLp.aestronglyMeasurable.mono_measure hμS).eNorm).pow_const q
  rw [lintegral_add_left' hum, lintegral_const_mul' _ _ hHq]
  exact le_of_tendsto_of_tendsto' (ENNReal.Tendsto.const_mul (hT hS'm hSS)
    (Or.inr ENNReal.ofReal_ne_top)) (ENNReal.Tendsto.const_mul ((hT hSo.measurableSet le_rfl).add
      (ENNReal.Tendsto.const_mul hTD (Or.inr hHq))) (Or.inr hDt)) hn

/-- **Band estimate in `W^{1,p}`**, with the full weak differential: under the hypotheses of
`lintegral_graphBand_le`,
`(b - a) ∫_{S'} ‖u‖ᵖ ≤ (b' - a') 2^{p-1} max 1 ((b - a) ‖v‖)ᵖ ∫_S (‖u‖ᵖ + ‖Du‖ᵖ)`. -/
theorem lintegral_graphBand_le_lintegral_add (hv : ℓ v = 1)
    {g : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) → ℝ} (hg : Continuous g) (hp : 1 ≤ p) (hp' : p ≠ ⊤)
    (z : E) {ρ a a' b' b : ℝ} (ha : a ≤ a') (hb : b' ≤ b) (hS : graphBand ℓ hv g z ρ a b ⊆ Ω)
    {u : E → F} (hu : MemWkp μ Ω p 1 u) :
    ENNReal.ofReal (b - a) * ∫⁻ x in graphBand ℓ hv g z ρ a' b', ‖u x‖ₑ ^ p.toReal ∂μ ≤
      ENNReal.ofReal (b' - a') * 2 ^ (p.toReal - 1) *
        max 1 ((ENNReal.ofReal (b - a) * ‖v‖ₑ) ^ p.toReal) *
          ∫⁻ x in graphBand ℓ hv g z ρ a b, (‖u x‖ₑ ^ p.toReal + ‖weakFDeriv μ Ω u x‖ₑ ^ p.toReal)
            ∂μ := by
  have hq0 : 0 ≤ p.toReal := ENNReal.toReal_nonneg
  set M := max 1 ((ENNReal.ofReal (b - a) * ‖v‖ₑ) ^ p.toReal)
  have hMt : M ≠ ⊤ := (max_lt ENNReal.one_lt_top (ENNReal.rpow_lt_top_of_nonneg hq0
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top eNorm_ne_top))).ne
  refine (lintegral_graphBand_le hv hg hp hp' z ha hb hS hu).trans ?_
  rw [mul_assoc _ M, ← lintegral_const_mul' _ _ hMt]
  gcongr with x
  rw [mul_add]
  refine add_le_add (le_mul_of_one_le_left' (le_max_left _ _)) ?_
  calc ENNReal.ofReal (b - a) ^ p.toReal * ‖weakFDeriv μ Ω u x v‖ₑ ^ p.toReal
      ≤ ENNReal.ofReal (b - a) ^ p.toReal * (‖weakFDeriv μ Ω u x‖ₑ * ‖v‖ₑ) ^ p.toReal := by
        gcongr
        exact (weakFDeriv μ Ω u x).le_opENorm v
    _ = (ENNReal.ofReal (b - a) * ‖v‖ₑ) ^ p.toReal * ‖weakFDeriv μ Ω u x‖ₑ ^ p.toReal := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq0, ENNReal.mul_rpow_of_nonneg _ _ hq0]
        ring
    _ ≤ M * ‖weakFDeriv μ Ω u x‖ₑ ^ p.toReal := by gcongr; exact le_max_right _ _

/-- **Strip estimate in a chart**: for a cylinder chart of `Ω` (any class), `ρ ≤ r`,
`s ≤ η ≤ h`, `1 ≤ p < ∞` and `u ∈ W^{1,p}(Ω; F)`,
`η ∫_{band ρ 0 s} ‖u‖ᵖ ≤ s 2^{p-1} max 1 (η ‖v‖)ᵖ ∫_{band ρ 0 η} (‖u‖ᵖ + ‖Du‖ᵖ)`. The bands are
the parts of `Ω` in the cylinders of heights `s` and `η` (`GraphChart.inter_cylinder_eq_band`). -/
theorem GraphChart.lintegral_band_le {R : ∀ H : Submodule ℝ E, (H → ℝ) → Prop}
    (c : GraphChart R (Ω : Set E)) (hp : 1 ≤ p) (hp' : p ≠ ⊤) {ρ s η : ℝ} (hρ : ρ ≤ c.r)
    (hs : s ≤ η) (hη : η ≤ c.h) {u : E → F} (hu : MemWkp μ Ω p 1 u) :
    ENNReal.ofReal η * ∫⁻ x in c.band ρ 0 s, ‖u x‖ₑ ^ p.toReal ∂μ ≤
      ENNReal.ofReal s * 2 ^ (p.toReal - 1) * max 1 ((ENNReal.ofReal η * ‖c.v‖ₑ) ^ p.toReal) *
        ∫⁻ x in c.band ρ 0 η, (‖u x‖ₑ ^ p.toReal + ‖weakFDeriv μ Ω u x‖ₑ ^ p.toReal) ∂μ := by
  have h := lintegral_graphBand_le_lintegral_add c.hv c.continuous_g hp hp' c.center le_rfl hs
    (c.band_subset hρ le_rfl hη) hu (ρ := ρ) (μ := μ)
  simp only [sub_zero] at h
  exact h

end Sobolev

/-! ### The boundary-layer estimate -/

section Layer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {p : ℝ≥0∞}

namespace LipschitzAtlas

/-- **Boundary-layer estimate**, explicit form: for a Lipschitz atlas of an open set `Ω`,
`1 ≤ p < ∞`, `u ∈ W^{1,p}(Ω; F)` and `δ ≤ layerWidth`,
`h ∫_{Ω ∩ thickening δ ∂Ω} ‖u‖ᵖ ≤ K δ 2^{p-1} (Σ_i max 1 (h ‖v_i‖)ᵖ) ∫_Ω (‖u‖ᵖ + ‖Du‖ᵖ)`,
with `h` the height of the atlas, `K = depthFactor` and `v_i` the transversals of the charts. -/
theorem lintegral_layer_le (A : LipschitzAtlas (Ω : Set E)) (hp : 1 ≤ p) (hp' : p ≠ ⊤)
    {u : E → F} (hu : MemWkp μ Ω p 1 u) {δ : ℝ} (hδ : δ ≤ A.layerWidth) :
    ENNReal.ofReal A.h *
      ∫⁻ x in (Ω : Set E) ∩ thickening δ (frontier (Ω : Set E)), ‖u x‖ₑ ^ p.toReal ∂μ ≤
      A.depthFactor * ENNReal.ofReal δ * 2 ^ (p.toReal - 1) *
        (∑ i, max 1 ((ENNReal.ofReal A.h * ‖(A.chart i).v‖ₑ) ^ p.toReal)) *
          ∫⁻ x in Ω, (‖u x‖ₑ ^ p.toReal + ‖weakFDeriv μ Ω u x‖ₑ ^ p.toReal) ∂μ := by
  set q := p.toReal
  set X := ∫⁻ x in Ω, (‖u x‖ₑ ^ q + ‖weakFDeriv μ Ω u x‖ₑ ^ q) ∂μ
  set K : ℝ := (A.depthFactor : ℝ)
  set M : A.ι → ℝ≥0∞ := fun i ↦ max 1 ((ENNReal.ofReal A.h * ‖(A.chart i).v‖ₑ) ^ q)
  rcases le_or_gt δ 0 with hδ0 | hδ0
  · simp [thickening_of_nonpos hδ0]
  have hK : 0 ≤ K := A.depthFactor.val_nonneg
  have hKδ : K * δ ≤ A.h :=
    (mul_le_mul_of_nonneg_left hδ hK).trans A.depthFactor_mul_layerWidth_le
  have hband : ∀ i, ENNReal.ofReal A.h * ∫⁻ x in (A.chart i).band A.r 0 (K * δ), ‖u x‖ₑ ^ q ∂μ ≤
      ENNReal.ofReal (K * δ) * 2 ^ (q - 1) * M i * X := fun i ↦ by
    have h := (A.chart i).lintegral_band_le hp hp' (A.chart_r i).ge hKδ (A.chart_h i).ge hu
    refine h.trans (mul_le_mul_right (lintegral_mono_set ?_) _)
    exact (A.chart i).band_subset (A.chart_r i).ge le_rfl (A.chart_h i).ge
  calc ENNReal.ofReal A.h *
        ∫⁻ x in (Ω : Set E) ∩ thickening δ (frontier (Ω : Set E)), ‖u x‖ₑ ^ q ∂μ
      ≤ ENNReal.ofReal A.h * ∫⁻ x in ⋃ i, (A.chart i).band A.r 0 (K * δ), ‖u x‖ₑ ^ q ∂μ :=
        mul_le_mul_right (lintegral_mono_set (A.inter_thickening_subset_of_le Ω.isOpen hδ)) _
    _ ≤ ENNReal.ofReal A.h * ∑ i, ∫⁻ x in (A.chart i).band A.r 0 (K * δ), ‖u x‖ₑ ^ q ∂μ :=
        mul_le_mul_right ((lintegral_iUnion_le _ _).trans_eq (tsum_fintype _)) _
    _ ≤ ∑ i, ENNReal.ofReal (K * δ) * 2 ^ (q - 1) * M i * X := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ ↦ hband i
    _ = _ := by
        rw [ENNReal.ofReal_mul hK, ENNReal.ofReal_coe_nnreal, ← Finset.sum_mul, ← Finset.mul_sum]

/-- The constant of the boundary-layer estimate for all widths `δ` (`lintegral_layer_le_all`):
`max (K 2^{p-1} (Σ_i max 1 (h ‖v_i‖)ᵖ) / h) (1 / layerWidth)`. -/
noncomputable def layerConst {Ω : Set E} (A : LipschitzAtlas Ω) (p : ℝ) : ℝ≥0∞ :=
  max ((ENNReal.ofReal A.h)⁻¹ * A.depthFactor * 2 ^ (p - 1) *
    ∑ i, max 1 ((ENNReal.ofReal A.h * ‖(A.chart i).v‖ₑ) ^ p)) (ENNReal.ofReal A.layerWidth)⁻¹

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The constant of the boundary-layer estimate is finite. -/
theorem layerConst_ne_top {Ω : Set E} (A : LipschitzAtlas Ω) {p : ℝ} (hp : 1 ≤ p) :
    A.layerConst p ≠ ⊤ := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  refine max_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 A.h_pos).ne') ENNReal.coe_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top)) ?_)
    (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 A.layerWidth_pos).ne')
  exact ENNReal.sum_ne_top.2 fun i _ ↦ (max_lt ENNReal.one_lt_top (ENNReal.rpow_lt_top_of_nonneg
    hp0 (ENNReal.mul_ne_top ENNReal.ofReal_ne_top eNorm_ne_top))).ne

/-- **Boundary-layer estimate for all widths**: for a Lipschitz atlas of an open set `Ω`,
`1 ≤ p < ∞`, `u ∈ W^{1,p}(Ω; F)` and every `δ`,
`∫_{Ω ∩ thickening δ ∂Ω} ‖u‖ᵖ ≤ C δ ∫_Ω (‖u‖ᵖ + ‖Du‖ᵖ)` with `C = layerConst`. -/
theorem lintegral_layer_le_all (A : LipschitzAtlas (Ω : Set E)) (hp : 1 ≤ p) (hp' : p ≠ ⊤)
    {u : E → F} (hu : MemWkp μ Ω p 1 u) (δ : ℝ) :
    ∫⁻ x in (Ω : Set E) ∩ thickening δ (frontier (Ω : Set E)), ‖u x‖ₑ ^ p.toReal ∂μ ≤
      A.layerConst p.toReal * ENNReal.ofReal δ *
        ∫⁻ x in Ω, (‖u x‖ₑ ^ p.toReal + ‖weakFDeriv μ Ω u x‖ₑ ^ p.toReal) ∂μ := by
  set q := p.toReal
  set L := ∫⁻ x in (Ω : Set E) ∩ thickening δ (frontier (Ω : Set E)), ‖u x‖ₑ ^ q ∂μ
  set X := ∫⁻ x in Ω, (‖u x‖ₑ ^ q + ‖weakFDeriv μ Ω u x‖ₑ ^ q) ∂μ with hXdef
  rcases le_or_gt δ A.layerWidth with hδ | hδ
  · have hh0 : ENNReal.ofReal A.h ≠ 0 := (ENNReal.ofReal_pos.2 A.h_pos).ne'
    calc L = (ENNReal.ofReal A.h)⁻¹ * (ENNReal.ofReal A.h * L) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hh0 ENNReal.ofReal_ne_top, one_mul]
      _ ≤ (ENNReal.ofReal A.h)⁻¹ * (A.depthFactor * ENNReal.ofReal δ * 2 ^ (q - 1) *
            (∑ i, max 1 ((ENNReal.ofReal A.h * ‖(A.chart i).v‖ₑ) ^ q)) * X) :=
          mul_le_mul_right (A.lintegral_layer_le hp hp' hu hδ) _
      _ = (ENNReal.ofReal A.h)⁻¹ * A.depthFactor * 2 ^ (q - 1) *
            (∑ i, max 1 ((ENNReal.ofReal A.h * ‖(A.chart i).v‖ₑ) ^ q)) * ENNReal.ofReal δ * X := by
          ring
      _ ≤ _ := by
          gcongr
          exact le_max_left _ _
  · have hw0 : ENNReal.ofReal A.layerWidth ≠ 0 := (ENNReal.ofReal_pos.2 A.layerWidth_pos).ne'
    have hum : AEMeasurable (fun x ↦ ‖u x‖ₑ ^ q) (μ.restrict Ω) :=
      hu.memLp.aestronglyMeasurable.eNorm.pow_const q
    calc L ≤ ∫⁻ x in Ω, ‖u x‖ₑ ^ q ∂μ := lintegral_mono_set inter_subset_left
      _ ≤ X := by
          rw [hXdef, lintegral_add_left' hum]
          exact le_self_add
      _ = (ENNReal.ofReal A.layerWidth)⁻¹ * ENNReal.ofReal A.layerWidth * X := by
          rw [ENNReal.inv_mul_cancel hw0 ENNReal.ofReal_ne_top, one_mul]
      _ ≤ A.layerConst q * ENNReal.ofReal δ * X := by
          gcongr
          exact le_max_right _ _

end LipschitzAtlas

variable (μ) in
/-- **Boundary-layer estimate** on a bounded Lipschitz domain: for `1 ≤ p < ∞` there is `C` with
`∫_{Ω ∩ {dist(·, ∂Ω) < δ}} ‖u‖ᵖ ≤ C δ ∫_Ω (‖u‖ᵖ + ‖Du‖ᵖ)` for every `δ` and every
`u ∈ W^{1,p}(Ω; F)`. -/
theorem HasLipschitzBoundary.exists_lintegral_layer_le (h : HasLipschitzBoundary (Ω : Set E))
    (hb : IsBounded (Ω : Set E)) (hp : 1 ≤ p) (hp' : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ u : E → F, MemWkp μ Ω p 1 u → ∀ δ : ℝ,
      ∫⁻ x in (Ω : Set E) ∩ thickening δ (frontier (Ω : Set E)), ‖u x‖ₑ ^ p.toReal ∂μ ≤
        C * ENNReal.ofReal δ *
          ∫⁻ x in Ω, (‖u x‖ₑ ^ p.toReal + ‖weakFDeriv μ Ω u x‖ₑ ^ p.toReal) ∂μ := by
  obtain ⟨A⟩ := h.nonempty_atlas hb
  have hq : 1 ≤ p.toReal := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono hp' hp
  refine ⟨(A.layerConst p.toReal).toNNReal, fun u hu δ ↦ ?_⟩
  rw [ENNReal.coe_toNNReal (A.layerConst_ne_top hq)]
  exact A.lintegral_layer_le_all hp hp' hu δ

end Layer

/-! ### Bundled forms -/

section Bundled

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- `∫_Ω (‖u‖ᵖ + ‖Du‖ᵖ) ≤ 2 ‖u‖ᵖ_{W^{1,p}}` for `u ∈ W^{1,p}(Ω; F)`, `p < ∞`: the right-hand
sides of the band and layer estimates are bounded by the Sobolev norm. -/
theorem WkpSpace.lintegral_enorm_rpow_add_le (hp' : p ≠ ⊤) (u : WkpSpace μ Ω p 1 F) :
    ∫⁻ x in Ω, (‖u x‖ₑ ^ p.toReal + ‖weakFDeriv μ Ω u x‖ₑ ^ p.toReal) ∂μ ≤
      2 * ‖u‖ₑ ^ p.toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp'
  set q := p.toReal
  have h1 : ∫⁻ x in Ω, ‖u x‖ₑ ^ q ∂μ ≤ ‖u‖ₑ ^ q := by
    rw [lintegral_rpow_eNorm_eq_rpow_eLpNorm' hq, ← eLpNorm_eq_eLpNorm' hp0 hp' (by fun_prop)]
    gcongr
    rw [WkpSpace.coeFn_def, ← Lp.eNorm_def, eNorm_le_iff_norm_le]
    exact WkpSpace.norm_toLp_le u
  have h2 : ∫⁻ x in Ω, ‖weakFDeriv μ Ω u x‖ₑ ^ q ∂μ ≤ ‖u‖ₑ ^ q := by
    have hfin := (u.memWkp.memLp_weakIteratedFDeriv (j := 1) le_rfl).eLpNorm_ne_top
    rw [lintegral_rpow_eNorm_eq_rpow_eLpNorm' hq, ← eLpNorm_eq_eLpNorm' hp0 hp'
        (u.memWkp.memLp_weakFDeriv le_rfl).aestronglyMeasurable,
      eLpNorm_weakFDeriv]
    gcongr
    rw [← ofReal_norm, ← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal (WkpSpace.toReal_eLpNorm_le_norm u le_rfl)
  rw [lintegral_add_left' (u.memWkp.memLp.aestronglyMeasurable.eNorm.pow_const q), two_mul]
  exact add_le_add h1 h2

/-- **Strip estimate in a chart**, bundled form (the old `BandData.integral_inner_rpow_le`): for a
cylinder chart of `Ω`, `ρ ≤ r`, `s ≤ η ≤ h`, `1 ≤ p < ∞`, an additive Haar measure `μ` and
`u ∈ W^{1,p}(Ω; F)`, `η ∫_{band ρ 0 s} ‖u‖ᵖ ≤ 2 s 2^{p-1} max 1 (η ‖v‖)ᵖ ‖u‖ᵖ_{W^{1,p}}`. -/
theorem GraphChart.lintegral_band_le_enorm {μ : Measure E} [μ.IsAddHaarMeasure]
    {R : ∀ H : Submodule ℝ E, (H → ℝ) → Prop} (c : GraphChart R (Ω : Set E)) (hp' : p ≠ ⊤)
    {ρ s η : ℝ} (hρ : ρ ≤ c.r) (hs : s ≤ η) (hη : η ≤ c.h) (u : WkpSpace μ Ω p 1 F) :
    ENNReal.ofReal η * ∫⁻ x in c.band ρ 0 s, ‖u x‖ₑ ^ p.toReal ∂μ ≤
      ENNReal.ofReal s * 2 ^ (p.toReal - 1) * max 1 ((ENNReal.ofReal η * ‖c.v‖ₑ) ^ p.toReal) *
        (2 * ‖u‖ₑ ^ p.toReal) :=
  (c.lintegral_band_le Fact.out hp' hρ hs hη u.memWkp).trans (mul_le_mul_right
    ((lintegral_mono_set (c.band_subset hρ le_rfl hη)).trans (u.lintegral_enorm_rpow_add_le hp'))
    _)

/-- **Boundary-layer estimate**, bundled form (the old `exists_strip_bound_Lp`): on a bounded
Lipschitz domain, for `1 ≤ p < ∞` there is `C` with
`∫_{Ω ∩ {dist(·, ∂Ω) < δ}} ‖u‖ᵖ ≤ C δ ‖u‖ᵖ_{W^{1,p}}` for all `δ ≥ 0` and `u ∈ W^{1,p}(Ω; F)`. -/
theorem HasLipschitzBoundary.exists_integral_layer_le (h : HasLipschitzBoundary (Ω : Set E))
    (hb : IsBounded (Ω : Set E)) (μ : Measure E) [μ.IsAddHaarMeasure] (hp' : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ δ : ℝ, 0 ≤ δ → ∀ u : WkpSpace μ Ω p 1 F,
      ∫ x in (Ω : Set E) ∩ thickening δ (frontier (Ω : Set E)), ‖u x‖ ^ p.toReal ∂μ ≤
        C * δ * ‖u‖ ^ p.toReal := by
  obtain ⟨C, hC⟩ := h.exists_lintegral_layer_le (F := F) μ hb Fact.out hp'
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp'
  refine ⟨2 * C, fun δ hδ u ↦ ?_⟩
  set q := p.toReal
  set S := (Ω : Set E) ∩ thickening δ (frontier (Ω : Set E))
  have hX := u.lintegral_enorm_rpow_add_le hp'
  have hS : AEMeasurable (fun x ↦ ‖u x‖ₑ ^ q) (μ.restrict S) :=
    ((u.memWkp.memLp.aestronglyMeasurable.mono_measure
      (Measure.restrict_mono inter_subset_left le_rfl)).eNorm).pow_const q
  have hI : ∫ x in S, ‖u x‖ ^ q ∂μ = (∫⁻ x in S, ‖u x‖ₑ ^ q ∂μ).toReal := by
    rw [← integral_toReal hS
      (ae_of_all _ fun x ↦ ENNReal.rpow_lt_top_of_nonneg hq.le eNorm_ne_top)]
    congr 1
    ext x
    rw [← ENNReal.toReal_rpow, toReal_eNorm]
  have hfin : (C : ℝ≥0∞) * ENNReal.ofReal δ * (2 * ‖u‖ₑ ^ q) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.rpow_ne_top_of_nonneg hq.le eNorm_ne_top))
  rw [hI]
  calc (∫⁻ x in S, ‖u x‖ₑ ^ q ∂μ).toReal
      ≤ ((C : ℝ≥0∞) * ENNReal.ofReal δ * (2 * ‖u‖ₑ ^ q)).toReal :=
        ENNReal.toReal_mono hfin ((hC u u.memWkp δ).trans (mul_le_mul_right hX _))
    _ = _ := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
          toReal_eNorm, ENNReal.toReal_ofReal hδ, ENNReal.coe_toReal, ENNReal.toReal_ofNat]
        push_cast
        ring

/-- **Boundary-layer estimate for `H¹`**, bundled form (the old `exists_strip_bound`, the case
`p = 2` of `exists_integral_layer_le`): on a bounded Lipschitz domain there is `C` with
`∫_{Ω ∩ {dist(·, ∂Ω) < δ}} ‖u‖² ≤ C δ ‖u‖²_{H¹}` for all `δ ≥ 0` and `u ∈ H¹(Ω; F)`. -/
theorem HasLipschitzBoundary.exists_integral_layer_sq_le (h : HasLipschitzBoundary (Ω : Set E))
    (hb : IsBounded (Ω : Set E)) (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ C : ℝ≥0, ∀ δ : ℝ, 0 ≤ δ → ∀ u : WkpSpace μ Ω 2 1 F,
      ∫ x in (Ω : Set E) ∩ thickening δ (frontier (Ω : Set E)), ‖u x‖ ^ 2 ∂μ ≤ C * δ * ‖u‖ ^ 2 := by
  obtain ⟨C, hC⟩ := h.exists_integral_layer_le (F := F) (p := 2) hb μ ENNReal.ofNat_ne_top
  refine ⟨C, fun δ hδ u ↦ ?_⟩
  have h := hC δ hδ u
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  exact h

end Bundled

end PDEResLib

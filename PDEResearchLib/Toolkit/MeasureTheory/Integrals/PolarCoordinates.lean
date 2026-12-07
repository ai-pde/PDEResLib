import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Geometry.Euclidean.Volume.Measure

/-!
# Polar coordinates for `Measure.toSphere`

Let `E` be a nontrivial finite-dimensional real normed space of dimension `n` with an additive
Haar measure `μ`. Mathlib's `measurePreserving_homeomorphUnitSphereProd` identifies `μ` on
`E \ {0}` with the product of the sphere measure `μ.toSphere` and `rⁿ⁻¹ dr` on `(0, ∞)`, but
integrates only radial functions explicitly (`integral_fun_norm_addHaar`). This file gives the
general Fubini formulas in polar coordinates, and the scaling of the Euclidean Hausdorff measure
`μHE[d]` from the unit sphere to the sphere `sphere c r`.

## Main results

* `PDEResLib.integral_eq_integral_toSphere_integral_Ioi`:
  `∫ f dμ = ∫_{S} ∫_{(0,∞)} rⁿ⁻¹ f(r ω) dr dμ.toSphere(ω)` for integrable `f`;
  `PDEResLib.integral_eq_integral_Ioi_integral_toSphere`: the other order of integration.
* `PDEResLib.lintegral_eq_lintegral_toSphere_lintegral_Ioi`,
  `PDEResLib.lintegral_eq_lintegral_Ioi_lintegral_toSphere`: the same for measurable
  `ℝ≥0∞`-valued `f`.
* `PDEResLib.integrable_toSphere_prod_iff`: integrability in polar coordinates.
* `PDEResLib.lintegral_fun_norm_eq_toSphere_mul`: radial functions,
  `∫⁻ f(‖x‖) dμ = μ.toSphere(S) ∫⁻_{(0,∞)} rⁿ⁻¹ f(r) dr`;
  `PDEResLib.integral_eq_integral_toSphere_mul_integral_Ioi`: product functions
  `G(r u) = g(u) h(r)`, `∫ G dμ = (∫_S g dμ.toSphere) ∫_{(0,∞)} rⁿ⁻¹ h(r) dr` (no integrability).
* `PDEResLib.euclideanHausdorffMeasure_restrict_sphere`:
  `μHE[d].restrict (sphere c r) = rᵈ • (μHE[d].restrict (sphere 0 1)).map (c + r • ·)`, with the
  integral form `PDEResLib.setIntegral_sphere_eq_smul`, the lower-integral form
  `PDEResLib.setLIntegral_sphere_eq_mul` and the measure of spheres
  `PDEResLib.euclideanHausdorffMeasure_sphere_eq_mul`, `PDEResLib.measureReal_sphere_eq_mul`.

## Implementation notes

The identification of `μ.toSphere` with the surface measure `μHE[n - 1]` on the unit sphere
(for `μ = volume` on an inner product space) needs the divergence theorem and lives in
`Toolkit/FunctionSpaces/Sobolev/Domains/Boundary/Sphere.lean`. Design:
`Toolkit/FunctionSpaces/Sobolev/Design-Note/POLAR-COORDINATES-2026-11-26.md`.
-/

open MeasureTheory Measure Set Metric Module
open scoped ENNReal Pointwise NNReal

noncomputable section

namespace PDEResLib

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ### Integrals against `volumeIoiPow` -/

/-- Integrals against `volumeIoiPow n` are integrals over `(0, ∞)` with the weight `rⁿ`. -/
theorem integral_volumeIoiPow (n : ℕ) (g : ℝ → F) :
    ∫ r : Ioi (0 : ℝ), g r ∂volumeIoiPow n = ∫ r in Ioi (0 : ℝ), r ^ n • g r := by
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul,
    integral_subtype_comap measurableSet_Ioi fun a ↦ Real.toNNReal (a ^ n) • g a,
    setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_]
  · rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hx.out.le _)]
  · exact (measurable_subtype_coe.pow_const _).real_toNNReal

/-- Lower integrals against `volumeIoiPow n` are lower integrals over `(0, ∞)` with the weight
`rⁿ`. -/
theorem lintegral_volumeIoiPow (n : ℕ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ r : Ioi (0 : ℝ), g r ∂volumeIoiPow n =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ n) * g r := by
  rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  exact lintegral_subtype_comap measurableSet_Ioi fun r => ENNReal.ofReal (r ^ n) * g r

/-! ### Fubini in polar coordinates -/

omit [MeasurableSpace E] [BorelSpace E] in
/-- `(fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) => f (p.2.1 • (p.1 : E))) ∘ homeomorphUnitSphereProd
E` is given pointwise by `fun x : ({0}ᶜ : Set E) => f x`. -/
private theorem comp_homeomorphUnitSphereProd {α : Type*} (f : E → α) :
    (fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) => f (p.2.1 • (p.1 : E))) ∘
      homeomorphUnitSphereProd E = fun x : ({0}ᶜ : Set E) => f x := by
  ext x
  simp only [Function.comp_apply]
  rw [← homeomorphUnitSphereProd_symm_apply_coe, Homeomorph.symm_apply_apply]

variable [FiniteDimensional ℝ E] [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]

omit [NormedSpace ℝ F] in
/-- **Integrability in polar coordinates**: `f` is integrable iff `(ω, r) ↦ f (r ω)` is integrable
for `μ.toSphere ⊗ rⁿ⁻¹ dr`. -/
theorem integrable_toSphere_prod_iff {f : E → F} :
    Integrable (fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) => f (p.2.1 • (p.1 : E)))
      (μ.toSphere.prod (volumeIoiPow (finrank ℝ E - 1))) ↔ Integrable f μ := by
  rw [← μ.measurePreserving_homeomorphUnitSphereProd.integrable_comp_emb
    (Homeomorph.measurableEmbedding _), comp_homeomorphUnitSphereProd]
  exact (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).symm.trans
    (by rw [IntegrableOn, restrict_compl_singleton])

/-- `∫ f dμ` as an integral over `sphere 0 1 × (0, ∞)` against `μ.toSphere ⊗ rⁿ⁻¹ dr`. -/
theorem integral_eq_integral_toSphere_prod (f : E → F) :
    ∫ x, f x ∂μ = ∫ p, f (p.2.1 • (p.1 : E))
      ∂(μ.toSphere.prod (volumeIoiPow (finrank ℝ E - 1))) := by
  rw [← μ.measurePreserving_homeomorphUnitSphereProd.integral_comp
    (Homeomorph.measurableEmbedding _),
    ← Function.comp_def (f := fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) => f (p.2.1 • (p.1 : E))),
    comp_homeomorphUnitSphereProd,
    integral_subtype_comap (measurableSet_singleton _).compl fun x => f x,
    restrict_compl_singleton]

/-- `∫⁻ f dμ` as a lower integral over `sphere 0 1 × (0, ∞)` against `μ.toSphere ⊗ rⁿ⁻¹ dr`. -/
theorem lintegral_eq_lintegral_toSphere_prod (f : E → ℝ≥0∞) :
    ∫⁻ x, f x ∂μ = ∫⁻ p, f (p.2.1 • (p.1 : E))
      ∂(μ.toSphere.prod (volumeIoiPow (finrank ℝ E - 1))) := by
  rw [← μ.measurePreserving_homeomorphUnitSphereProd.lintegral_comp_emb
    (Homeomorph.measurableEmbedding _),
    ← Function.comp_def (f := fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) => f (p.2.1 • (p.1 : E))),
    comp_homeomorphUnitSphereProd,
    lintegral_subtype_comap (measurableSet_singleton _).compl fun x => f x,
    restrict_compl_singleton]

/-- **Polar coordinates** (sphere outside): for integrable `f`,
`∫ f dμ = ∫_S ∫_{(0,∞)} rⁿ⁻¹ f(r ω) dr dμ.toSphere(ω)`. -/
theorem integral_eq_integral_toSphere_integral_Ioi {f : E → F} (hf : Integrable f μ) :
    ∫ x, f x ∂μ = ∫ ω : sphere (0 : E) 1,
      (∫ r in Ioi (0 : ℝ), r ^ (finrank ℝ E - 1) • f (r • (ω : E))) ∂μ.toSphere := by
  rw [integral_eq_integral_toSphere_prod, integral_prod _ ((integrable_toSphere_prod_iff μ).2 hf)]
  exact integral_congr_ae (ae_of_all _ fun ω => integral_volumeIoiPow _ fun r => f (r • (ω : E)))

/-- **Polar coordinates** (radius outside): for integrable `f`,
`∫ f dμ = ∫_{(0,∞)} rⁿ⁻¹ ∫_S f(r ω) dμ.toSphere(ω) dr`. -/
theorem integral_eq_integral_Ioi_integral_toSphere {f : E → F} (hf : Integrable f μ) :
    ∫ x, f x ∂μ = ∫ r in Ioi (0 : ℝ),
      r ^ (finrank ℝ E - 1) • ∫ ω : sphere (0 : E) 1, f (r • (ω : E)) ∂μ.toSphere := by
  rw [integral_eq_integral_toSphere_prod,
    integral_prod_symm _ ((integrable_toSphere_prod_iff μ).2 hf),
    integral_volumeIoiPow (g := fun r => ∫ ω : sphere (0 : E) 1, f (r • (ω : E)) ∂μ.toSphere)]

/-- **Polar coordinates for lower integrals** (sphere outside). -/
theorem lintegral_eq_lintegral_toSphere_lintegral_Ioi {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂μ = ∫⁻ ω : sphere (0 : E) 1,
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (finrank ℝ E - 1)) * f (r • (ω : E)))
        ∂μ.toSphere := by
  rw [lintegral_eq_lintegral_toSphere_prod, lintegral_prod _ (by fun_prop)]
  exact lintegral_congr fun ω => lintegral_volumeIoiPow _ (g := fun r => f (r • (ω : E)))
    (by fun_prop)

/-- **Polar coordinates for lower integrals** (radius outside). -/
theorem lintegral_eq_lintegral_Ioi_lintegral_toSphere {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂μ = ∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ (finrank ℝ E - 1)) *
        ∫⁻ ω : sphere (0 : E) 1, f (r • (ω : E)) ∂μ.toSphere := by
  have hm : Measurable fun p : sphere (0 : E) 1 × ℝ => f (p.2 • (p.1 : E)) := by fun_prop
  rw [lintegral_eq_lintegral_toSphere_prod, lintegral_prod_symm _ (by fun_prop),
    lintegral_volumeIoiPow _
      (g := fun r => ∫⁻ ω : sphere (0 : E) 1, f (r • (ω : E)) ∂μ.toSphere)
      hm.lintegral_prod_left']

/-! ### Radial functions and product functions -/

/-- **Lower integrals of radial functions**:
`∫⁻ f(‖x‖) dμ = μ.toSphere(S) ∫⁻_{(0,∞)} rⁿ⁻¹ f(r) dr`. -/
theorem lintegral_fun_norm_eq_toSphere_mul {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f ‖x‖ ∂μ =
      μ.toSphere univ * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (finrank ℝ E - 1)) * f r := by
  rw [lintegral_eq_lintegral_Ioi_lintegral_toSphere μ (f := fun x => f ‖x‖) (by fun_prop),
    ← lintegral_const_mul _ (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
  simp_rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hr.le]
  rw [lintegral_const]
  ring

/-- **Polar coordinates for product functions**: if `G(r u) = g(u) h(r)` for `u` on the unit
sphere and `r > 0`, then `∫ G dμ = (∫_S g dμ.toSphere) ∫_{(0,∞)} rⁿ⁻¹ h(r) dr`. No integrability
is needed. -/
theorem integral_eq_integral_toSphere_mul_integral_Ioi {L : Type*} [RCLike L] (G : E → L)
    (g : sphere (0 : E) 1 → L) (h : ℝ → L)
    (hG : ∀ (u : sphere (0 : E) 1) (r : ℝ), 0 < r → G (r • (u : E)) = g u * h r) :
    ∫ x, G x ∂μ = (∫ u, g u ∂μ.toSphere) *
      ∫ r in Ioi (0 : ℝ), r ^ (finrank ℝ E - 1) • h r := by
  rw [integral_eq_integral_toSphere_prod μ G, ← integral_volumeIoiPow,
    ← integral_prod_mul (L := L) g (fun r : Ioi (0 : ℝ) => h r)]
  exact integral_congr_ae (ae_of_all _ fun p => hG p.1 p.2 p.2.2)

/-! ### Scaling of the surface measure of spheres -/

omit [FiniteDimensional ℝ E] [Nontrivial E] in
/-- **Scaling of spheres**: `μHE[d]` on `sphere c r` is the push-forward of `μHE[d]` on the unit
sphere under `ω ↦ c + r ω`, multiplied by `rᵈ`. -/
theorem euclideanHausdorffMeasure_restrict_sphere (d : ℕ) (c : E) {r : ℝ} (hr : 0 < r) :
    (μHE[d] : Measure E).restrict (sphere c r) =
      ENNReal.ofReal (r ^ d) •
        ((μHE[d] : Measure E).restrict (sphere 0 1)).map (fun ω => c + r • ω) := by
  have hm : Measurable (fun ω : E => c + r • ω) := by fun_prop
  ext t ht
  rw [restrict_apply ht, Measure.smul_apply, map_apply hm ht, restrict_apply (hm ht)]
  have himg : t ∩ sphere c r = c +ᵥ (r • ((fun ω : E => c + r • ω) ⁻¹' t ∩ sphere 0 1)) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_sphere_iff_norm, sub_zero, Set.mem_vadd_set,
      Set.mem_smul_set, vadd_eq_add]
    constructor
    · rintro ⟨hx, hxn⟩
      refine ⟨r • r⁻¹ • (x - c), ⟨r⁻¹ • (x - c), ⟨?_, ?_⟩, rfl⟩, ?_⟩
      · rwa [smul_inv_smul₀ hr.ne', add_sub_cancel]
      · rw [norm_smul, hxn, Real.norm_of_nonneg (inv_nonneg.2 hr.le), inv_mul_cancel₀ hr.ne']
      · rw [smul_inv_smul₀ hr.ne', add_sub_cancel]
    · rintro ⟨y, ⟨ω, ⟨hω, hωn⟩, rfl⟩, rfl⟩
      refine ⟨hω, ?_⟩
      rw [add_sub_cancel_left, norm_smul, hωn, Real.norm_of_nonneg hr.le, mul_one]
  rw [himg, measure_vadd, euclideanHausdorffMeasure_smul₀ d hr.ne', ENNReal.smul_def, smul_eq_mul,
    Real.nnnorm_of_nonneg hr.le, ENNReal.ofReal_pow hr.le, ENNReal.coe_pow, smul_eq_mul]
  congr 2
  exact (ENNReal.ofReal_eq_coe_nnreal hr.le).symm

omit [FiniteDimensional ℝ E] [Nontrivial E] in
/-- If `r ≠ 0`, then `(fun ω : E => c + r • ω)` is a measurable embedding. -/
private theorem measurableEmbedding_add_smul (c : E) {r : ℝ} (hr : r ≠ 0) :
    MeasurableEmbedding (fun ω : E => c + r • ω) :=
  (Homeomorph.addLeft c).measurableEmbedding.comp (Homeomorph.smulOfNeZero r hr).measurableEmbedding

omit [FiniteDimensional ℝ E] [Nontrivial E] in
/-- **Scaling of sphere integrals**:
`∫_{sphere c r} f dμHE[d] = rᵈ ∫_{sphere 0 1} f(c + r ω) dμHE[d](ω)`. -/
theorem setIntegral_sphere_eq_smul (d : ℕ) (c : E) {r : ℝ} (hr : 0 < r) (f : E → F) :
    ∫ x in sphere c r, f x ∂μHE[d] = r ^ d • ∫ ω in sphere (0 : E) 1, f (c + r • ω) ∂μHE[d] := by
  rw [euclideanHausdorffMeasure_restrict_sphere d c hr, integral_smul_measure,
    (measurableEmbedding_add_smul c hr.ne').integral_map, ENNReal.toReal_ofReal (by positivity)]

omit [FiniteDimensional ℝ E] [Nontrivial E] in
/-- **Scaling of sphere lower integrals**:
`∫⁻_{sphere c r} f dμHE[d] = rᵈ ∫⁻_{sphere 0 1} f(c + r ω) dμHE[d](ω)`. -/
theorem setLIntegral_sphere_eq_mul (d : ℕ) (c : E) {r : ℝ} (hr : 0 < r) (f : E → ℝ≥0∞) :
    ∫⁻ x in sphere c r, f x ∂μHE[d] =
      ENNReal.ofReal (r ^ d) * ∫⁻ ω in sphere (0 : E) 1, f (c + r • ω) ∂μHE[d] := by
  rw [euclideanHausdorffMeasure_restrict_sphere d c hr, lintegral_smul_measure,
    (measurableEmbedding_add_smul c hr.ne').lintegral_map, smul_eq_mul]

omit [FiniteDimensional ℝ E] [Nontrivial E] in
/-- **Scaling of the measure of spheres**: `μHE[d] (sphere c r) = rᵈ μHE[d] (sphere 0 1)`. -/
theorem euclideanHausdorffMeasure_sphere_eq_mul (d : ℕ) (c : E) {r : ℝ} (hr : 0 < r) :
    (μHE[d] : Measure E) (sphere c r) =
      ENNReal.ofReal (r ^ d) * (μHE[d] : Measure E) (sphere 0 1) := by
  simpa using setLIntegral_sphere_eq_mul d c hr (fun _ => 1)

omit [FiniteDimensional ℝ E] [Nontrivial E] in
/-- **Scaling of the measure of spheres**, real form:
`μHE[d].real (sphere c r) = rᵈ μHE[d].real (sphere 0 1)`. -/
theorem measureReal_sphere_eq_mul (d : ℕ) (c : E) {r : ℝ} (hr : 0 < r) :
    (μHE[d] : Measure E).real (sphere c r) = r ^ d * (μHE[d] : Measure E).real (sphere 0 1) := by
  rw [measureReal_def, euclideanHausdorffMeasure_sphere_eq_mul d c hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), measureReal_def]

end PDEResLib

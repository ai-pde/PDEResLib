import PDEResLib.EllipticRegularity.Kinetic.Equation.EllipticSubsolutions

/-!
# Products of kinetic subsolutions with cutoffs

## Main results

* `IsKineticSub.mul_cutoff`: the product of a subsolution on `U` and a cutoff with support in `U`
  is a subsolution on the whole space.
* `memLp_smul_of_support_left`, `integrable_mul_of_support`, `integrable_inner_of_support`:
  integrability of products with a continuous function supported in a compact set.
* `IsKineticSub.integrable_test`, `IsKineticSub.integrable_weakGrad`: integrability of the terms in
  the definition of a subsolution.
-/

open MeasureTheory Set Filter Topology Metric PDEResLib
open scoped ENNReal ContDiff

noncomputable section

namespace EllipticRegularity.Kinetic

variable {d : ℕ}

/-- The product of a locally `Lᵖ` scalar function and a continuous field supported in `K`. -/
private theorem memLp_smul_of_support {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {p : ℝ≥0∞} {K : Set (Phase d)} (hK : IsCompact K) {a : Phase d → ℝ} {c : Phase d → V}
    (ha : MemLp a p (volume.restrict K)) (hc : Continuous c) (h0 : ∀ z ∉ K, c z = 0) :
    MemLp (fun z ↦ a z • c z) p volume := by
  have hc' : MemLp c ⊤ volume := hc.memLp_of_hasCompactSupport (.intro hK h0)
  exact memLp_of_forall_notMem_eq_zero hK.measurableSet
    (MemLp.smul (q := ⊤) ha (hc'.restrict K)) fun z hz ↦ by simp [h0 z hz]

/-- The product of a continuous function supported in `K` and a locally `Lᵖ` field. -/
theorem memLp_smul_of_support_left {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {p : ℝ≥0∞} {K : Set (Phase d)} (hK : IsCompact K) {a : Phase d → V} {c : Phase d → ℝ}
    (ha : MemLp a p (volume.restrict K)) (hc : Continuous c) (h0 : ∀ z ∉ K, c z = 0) :
    MemLp (fun z ↦ c z • a z) p volume := by
  have hc' : MemLp c ⊤ volume := hc.memLp_of_hasCompactSupport (.intro hK h0)
  exact memLp_of_forall_notMem_eq_zero hK.measurableSet
    (MemLp.smul (p := ⊤) (hc'.restrict K) ha) fun z hz ↦ by simp [h0 z hz]

/-- The inner product of a locally square integrable field and a continuous field supported in
`K` is integrable. -/
theorem integrable_inner_of_support {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {K : Set (Phase d)} (hK : IsCompact K) {a c : Phase d → V}
    (ha : MemLp a 2 (volume.restrict K)) (hc : Continuous c) (h0 : ∀ z ∉ K, c z = 0) :
    Integrable fun z ↦ inner ℝ (a z) (c z) :=
  IntegrableOn.integrable_of_forall_notMem_eq_zero (integrable_inner_of_memLp ha
    ((hc.memLp_of_hasCompactSupport (.intro hK h0)).restrict K)) fun z hz ↦ by simp [h0 z hz]

/-- Products of cutoffs are test functions. -/
theorem IsTest.mul {U V : Set (Phase d)} {η φ : Phase d → ℝ} (hη : IsTest U η) (hφ : IsTest V φ) :
    IsTest U fun z ↦ η z * φ z :=
  ⟨hη.contDiff.mul hφ.contDiff, hη.hasCompactSupport.mul_right,
    (tsupport_mul_subset_left).trans hη.tsupport_subset⟩

/-- The product of a locally square integrable function and a continuous function supported in `K`
is integrable. -/
theorem integrable_mul_of_support {K : Set (Phase d)} (hK : IsCompact K) {a c : Phase d → ℝ}
    (ha : MemLp a 2 (volume.restrict K)) (hc : Continuous c) (h0 : ∀ z ∉ K, c z = 0) :
    Integrable fun z ↦ a z * c z := by
  simpa [mul_comm] using integrable_inner_of_support hK ha hc h0

/-- The product of a function integrable on `K` and a continuous function supported in `K` is
integrable. -/
theorem integrable_mul_of_integrableOn_support {K : Set (Phase d)} (hK : IsCompact K)
    {a c : Phase d → ℝ} (ha : IntegrableOn a K) (hc : Continuous c) (h0 : ∀ z ∉ K, c z = 0) :
    Integrable fun z ↦ a z * c z :=
  memLp_one_iff_integrable.1 (memLp_smul_of_support hK (memLp_one_iff_integrable.2 ha) hc h0)

/-- The terms of the weak form of a subsolution are integrable. -/
theorem IsKineticSub.integrable_test {U : Set (Phase d)} {f g φ : Phase d → ℝ}
    {H S : Phase d → EuclideanSpace ℝ (Fin d)} (h : IsKineticSub U f H S g) (hφ : IsTest U φ) :
    Integrable (fun z ↦ f z * transport φ z) ∧ Integrable (fun z ↦ inner ℝ (S z) (vGrad φ z)) ∧
      Integrable fun z ↦ g z * φ z := by
  have hK := hφ.hasCompactSupport.isCompact
  have hU := hφ.tsupport_subset
  obtain ⟨i1, i2⟩ := hφ.integrable_mul_transport (h.memLp _ hU hK) (h.memLp_flux _ hU hK)
  exact ⟨i1, i2, hφ.integrable_mul (h.integrableOn _ hU hK)⟩

/-- The terms in the definition of the weak velocity gradient are integrable. -/
theorem IsKineticSub.integrable_weakGrad {U : Set (Phase d)} {f g φ : Phase d → ℝ}
    {H S : Phase d → EuclideanSpace ℝ (Fin d)} (h : IsKineticSub U f H S g) (hφ : IsTest U φ)
    (w : EuclideanSpace ℝ (Fin d)) : Integrable (fun z ↦ f z * inner ℝ (vGrad φ z) w) ∧
      Integrable fun z ↦ φ z * inner ℝ (H z) w := by
  have hK := hφ.hasCompactSupport.isCompact
  have cφ := hφ.contDiff
  refine ⟨integrable_mul_of_support hK (h.memLp _ hφ.tsupport_subset hK) (by fun_prop)
    fun z hz ↦ by simp [vGrad_of_notMem_tsupport hz], ?_⟩
  simpa only [mul_comm] using integrable_mul_of_support hK ((h.memLp_grad _ hφ.tsupport_subset
    hK).inner_const w) cφ.continuous fun z ↦ image_eq_zero_of_notMem_tsupport

/-- The velocity gradient of `η f` in the weak sense. -/
private theorem IsKineticSub.weakGrad_mul_cutoff {U : Set (Phase d)} {f g : Phase d → ℝ}
    {H S : Phase d → EuclideanSpace ℝ (Fin d)} (h : IsKineticSub U f H S g) {η φ : Phase d → ℝ}
    (hη : IsTest U η) (hφ : IsTest univ φ) (w : EuclideanSpace ℝ (Fin d)) :
    ∫ z, η z * f z * inner ℝ (vGrad φ z) w =
      -∫ z, φ z * inner ℝ (η z • H z + f z • vGrad η z) w := by
  have hK := hη.hasCompactSupport.isCompact
  have cη := hη.contDiff
  have cφ := hφ.contDiff
  obtain ⟨i1, i2⟩ := h.integrable_weakGrad (hη.mul hφ) w
  have i3 := integrable_mul_of_support hK (h.memLp _ hη.tsupport_subset hK)
    (c := fun z ↦ φ z * inner ℝ (vGrad η z) w) (by fun_prop) fun z hz ↦ by
      simp [vGrad_of_notMem_tsupport hz]
  have e := congrArg (· - ∫ z, f z * (φ z * inner ℝ (vGrad η z) w)) (h.weakGrad _ (hη.mul hφ) w)
  simp only [← neg_add', ← integral_sub i1 i3, ← integral_add i2 i3] at e
  convert e using 3 with z
  · simp only [vGrad_mul (cη.differentiable (by simp) z) (cφ.differentiable (by simp) z),
      inner_add_left, real_inner_smul_left]
    ring
  · funext z
    simp only [inner_add_left, real_inner_smul_left]
    ring

/-- The weak inequality for `η f`. -/
private theorem IsKineticSub.le_mul_cutoff {U : Set (Phase d)} {f g : Phase d → ℝ}
    {H S : Phase d → EuclideanSpace ℝ (Fin d)} (h : IsKineticSub U f H S g) {η φ : Phase d → ℝ}
    (hη : IsTest U η) (h0 : ∀ z, 0 ≤ η z) (hφ : IsTest univ φ) (hφ0 : ∀ z, 0 ≤ φ z) :
    ∫ z, (-(η z * f z * transport φ z) + inner ℝ (η z • S z) (vGrad φ z)) ≤
      ∫ z, (η z * g z + f z * transport η z - inner ℝ (S z) (vGrad η z)) * φ z := by
  have hK := hη.hasCompactSupport.isCompact
  have cη := hη.contDiff
  have cφ := hφ.contDiff
  obtain ⟨i1, i2, i3⟩ := h.integrable_test (hη.mul hφ)
  have j1 := integrable_mul_of_support hK (h.memLp _ hη.tsupport_subset hK)
    (c := fun z ↦ φ z * transport η z) (by fun_prop) fun z hz ↦ by
      simp [transport_of_notMem_tsupport hz]
  have j2 := integrable_inner_of_support hK (h.memLp_flux _ hη.tsupport_subset hK)
    (c := fun z ↦ φ z • vGrad η z) (by fun_prop) fun z hz ↦ by
      simp [vGrad_of_notMem_tsupport hz]
  have e := add_le_add_left (h.le _ (hη.mul hφ) fun z ↦ mul_nonneg (h0 z) (hφ0 z))
    (∫ z, (f z * (φ z * transport η z) - inner ℝ (S z) (φ z • vGrad η z)))
  rw [← integral_add (i1.fun_neg.fun_add i2) (j1.sub' j2),
    ← integral_add i3 (j1.sub' j2)] at e
  convert e using 3 with z
  · have dη := cη.differentiable (by simp) z
    have dφ := cφ.differentiable (by simp) z
    simp only [transport_mul dη dφ, vGrad_mul dη dφ, inner_add_right, real_inner_smul_right,
      real_inner_smul_left]
    ring
  · simp only [real_inner_smul_right]
    ring

/-- **Cutoffs.** For a cutoff `η ≥ 0` with compact support in `U`, the function `η f` is a
subsolution on the whole space. -/
theorem IsKineticSub.mul_cutoff {U : Set (Phase d)} {f g : Phase d → ℝ}
    {H S : Phase d → EuclideanSpace ℝ (Fin d)} (h : IsKineticSub U f H S g) {η : Phase d → ℝ}
    (hη : IsTest U η) (h0 : ∀ z, 0 ≤ η z) :
    IsKineticSub univ (fun z ↦ η z * f z) (fun z ↦ η z • H z + f z • vGrad η z)
      (fun z ↦ η z • S z)
      (fun z ↦ η z * g z + f z * transport η z - inner ℝ (S z) (vGrad η z)) := by
  have hK := hη.hasCompactSupport.isCompact
  have hU := hη.tsupport_subset
  have cη := hη.contDiff
  have hm {p : ℝ≥0∞} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {a : Phase d → V}
      (ha : MemLp a p (volume.restrict (tsupport η))) := memLp_smul_of_support_left hK ha
    cη.continuous fun z ↦ image_eq_zero_of_notMem_tsupport
  have hg := memLp_one_iff_integrable.1 (hm (memLp_one_iff_integrable.2 (h.integrableOn _ hU hK)))
  obtain ⟨i1, i2, -⟩ := h.integrable_test hη
  exact ⟨fun K _ _ ↦ (hm (h.memLp _ hU hK)).restrict K, fun K _ _ ↦ ((hm (h.memLp_grad _ hU hK)).add
      (memLp_smul_of_support hK (h.memLp _ hU hK) (by fun_prop)
        fun z ↦ vGrad_of_notMem_tsupport)).restrict K,
    fun K _ _ ↦ (hm (h.memLp_flux _ hU hK)).restrict K,
    fun K _ _ ↦ ((hg.add i1).sub i2).integrableOn,
    fun φ hφ w ↦ h.weakGrad_mul_cutoff hη hφ w, fun φ hφ hφ0 ↦ h.le_mul_cutoff hη h0 hφ hφ0⟩

end EllipticRegularity.Kinetic

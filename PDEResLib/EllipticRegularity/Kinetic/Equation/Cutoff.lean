import PDEResLib.EllipticRegularity.Kinetic.Equation.EllipticSubsolutions

/-!
# Products of kinetic subsolutions with cutoffs

## Main results

* `IsKineticSub.mul_cutoff`: the product of a subsolution on `U` and a cutoff with support in `U`
  is a subsolution on the whole space.
* `memLp_smul_of_support_left`, `integrable_mul_of_support`, `integrable_inner_of_support`:
  integrability of products with a continuous function supported in a compact set.
-/

open MeasureTheory Set Filter Topology Metric PDEResLib
open scoped ENNReal ContDiff

noncomputable section

namespace EllipticRegularity.Kinetic

variable {d : ℕ}

/-- The product of a locally `Lᵖ` scalar function and a continuous field supported in `K`. -/
private theorem memLp_smul_of_support {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [SecondCountableTopology V] {p : ℝ≥0∞} {K : Set (Phase d)} (hK : IsCompact K)
    {a : Phase d → ℝ} {c : Phase d → V} (ha : MemLp a p (volume.restrict K)) (hc : Continuous c)
    (h0 : ∀ z ∉ K, c z = 0) : MemLp (fun z ↦ a z • c z) p volume := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine memLp_of_forall_notMem_eq_zero hK.measurableSet (ha.of_le_mul (c := B)
    (ha.aestronglyMeasurable.smul hc.aestronglyMeasurable) ?_) fun z hz ↦ by simp [h0 z hz]
  filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hB z hz) (norm_nonneg _)

/-- The product of a continuous function supported in `K` and a locally `Lᵖ` field. -/
theorem memLp_smul_of_support_left {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {p : ℝ≥0∞} {K : Set (Phase d)} (hK : IsCompact K) {a : Phase d → V} {c : Phase d → ℝ}
    (ha : MemLp a p (volume.restrict K)) (hc : Continuous c) (h0 : ∀ z ∉ K, c z = 0) :
    MemLp (fun z ↦ c z • a z) p volume := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine memLp_of_forall_notMem_eq_zero hK.measurableSet (ha.of_le_mul (c := B)
    (hc.aestronglyMeasurable.smul ha.aestronglyMeasurable) ?_) fun z hz ↦ by simp [h0 z hz]
  filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hB z hz) (norm_nonneg _)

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

/-- The velocity gradient of `η f` in the weak sense. -/
private theorem IsKineticSub.weakGrad_mul_cutoff {U : Set (Phase d)} {f g : Phase d → ℝ}
    {H S : Phase d → EuclideanSpace ℝ (Fin d)} (h : IsKineticSub U f H S g) {η φ : Phase d → ℝ}
    (hη : IsTest U η) (hφ : IsTest univ φ) (w : EuclideanSpace ℝ (Fin d)) :
    ∫ z, η z * f z * inner ℝ (vGrad φ z) w =
      -∫ z, φ z * inner ℝ (η z • H z + f z • vGrad η z) w := by
  have hK := hη.hasCompactSupport.isCompact
  have cη := hη.contDiff
  have dη := cη.differentiable (by simp)
  have e0 {z : Phase d} (hz : z ∉ tsupport η) := And.intro (image_eq_zero_of_notMem_tsupport hz)
    (And.intro (vGrad_of_notMem_tsupport hz) (transport_of_notMem_tsupport hz))
  have hf := h.memLp _ hη.tsupport_subset hK
  have cV := continuous_vGrad cη
  have cφ := hφ.contDiff
  have dφ := cφ.differentiable (by simp)
  have i1 := integrable_mul_of_support hK hf (c := fun z ↦ inner ℝ (vGrad (fun z ↦ η z * φ z) z) w)
    (((continuous_vGrad (cη.mul cφ))).inner continuous_const) fun z hz ↦ by
      simp [vGrad_mul (dη z) (dφ z), e0 hz]
  have i2 := integrable_mul_of_support hK hf (c := fun z ↦ φ z * inner ℝ (vGrad η z) w)
    (by fun_prop) fun z hz ↦ by simp [e0 hz]
  have i3 :=
    integrable_inner_of_support hK (h.memLp_grad _ hη.tsupport_subset hK)
      (c := fun z ↦ (η z * φ z) • w)
    (by fun_prop) fun z hz ↦ by simp [e0 hz]
  simp only [real_inner_smul_right] at i3
  have l : ∫ z, η z * f z * inner ℝ (vGrad φ z) w = _ :=
    (integral_congr_ae (.of_forall fun z ↦ ?_)).trans (integral_sub i1 i2)
  · have r : ∫ z, φ z * inner ℝ (η z • H z + f z • vGrad η z) w = _ :=
      (integral_congr_ae (.of_forall fun z ↦ ?_)).trans (integral_add i3 i2)
    · rw [l, r, h.weakGrad _ (hη.mul hφ) w]
      ring
    · simp only [inner_add_left, real_inner_smul_left]
      ring
  · simp only [vGrad_mul (dη z) (dφ z), inner_add_left, real_inner_smul_left]
    ring

/-- The weak inequality for `η f`. -/
private theorem IsKineticSub.le_mul_cutoff {U : Set (Phase d)} {f g : Phase d → ℝ}
    {H S : Phase d → EuclideanSpace ℝ (Fin d)} (h : IsKineticSub U f H S g) {η φ : Phase d → ℝ}
    (hη : IsTest U η) (h0 : ∀ z, 0 ≤ η z) (hφ : IsTest univ φ) (hφ0 : ∀ z, 0 ≤ φ z) :
    ∫ z, (-(η z * f z * transport φ z) + inner ℝ (η z • S z) (vGrad φ z)) ≤
      ∫ z, (η z * g z + f z * transport η z - inner ℝ (S z) (vGrad η z)) * φ z := by
  have hK := hη.hasCompactSupport.isCompact
  have cη := hη.contDiff
  have dη := cη.differentiable (by simp)
  have e0 {z : Phase d} (hz : z ∉ tsupport η) := And.intro (image_eq_zero_of_notMem_tsupport hz)
    (And.intro (vGrad_of_notMem_tsupport hz) (transport_of_notMem_tsupport hz))
  have hf := h.memLp _ hη.tsupport_subset hK
  have cV := continuous_vGrad cη
  have cT := continuous_transport cη
  have hg := memLp_one_iff_integrable.2 (h.integrableOn _ hη.tsupport_subset hK)
  have cφ := hφ.contDiff
  have dφ := cφ.differentiable (by simp)
  have iT := (integrable_mul_of_support hK hf (c := transport fun z ↦ η z * φ z)
    (continuous_transport (cη.mul cφ)) fun z hz ↦ by
      simp [transport_mul (dη z) (dφ z), e0 hz]).neg
  have iS := integrable_inner_of_support hK (h.memLp_flux _ hη.tsupport_subset hK)
    (c := vGrad fun z ↦ η z * φ z) (continuous_vGrad (cη.mul cφ)) fun z hz ↦ by
      simp [vGrad_mul (dη z) (dφ z), e0 hz]
  have jT := integrable_mul_of_support hK hf (c := fun z ↦ φ z * transport η z) (by fun_prop)
    fun z hz ↦ by simp [e0 hz]
  have jS :=
    integrable_inner_of_support hK (h.memLp_flux _ hη.tsupport_subset hK)
      (c := fun z ↦ φ z • vGrad η z)
    (by fun_prop) fun z hz ↦ by simp [e0 hz]
  have iG : Integrable fun z ↦ (η z * φ z) • g z := memLp_one_iff_integrable.1
    (memLp_smul_of_support_left hK hg (by fun_prop) fun z hz ↦ by simp [e0 hz])
  have h1 := add_le_add_left (h.le _ (hη.mul hφ) fun z ↦ mul_nonneg (h0 z) (hφ0 z))
    (∫ z, (f z * (φ z * transport η z) - inner ℝ (S z) (φ z • vGrad η z)))
  have iG' : Integrable fun z ↦ g z * (η z * φ z) := by simpa [mul_comm] using iG
  have i : Integrable fun z ↦ -(f z * transport (fun z ↦ η z * φ z) z) +
    inner ℝ (S z) (vGrad (fun z ↦ η z * φ z) z) := iT.add iS
  have j : Integrable fun z ↦ f z * (φ z * transport η z) - inner ℝ (S z) (φ z • vGrad η z) :=
    jT.sub jS
  rw [← integral_add i j, ← integral_add iG' j] at h1
  refine (Eq.trans_le ?_ h1).trans_eq ?_ <;> refine integral_congr_ae (.of_forall fun z ↦ ?_)
  · simp only [transport_mul (dη z) (dφ z), vGrad_mul (dη z) (dφ z), inner_add_right,
      real_inner_smul_right, real_inner_smul_left]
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
  have e0 {z : Phase d} (hz : z ∉ tsupport η) : η z = 0 := image_eq_zero_of_notMem_tsupport hz
  have e1 {z : Phase d} (hz : z ∉ tsupport η) : vGrad η z = 0 := vGrad_of_notMem_tsupport hz
  have e2 {z : Phase d} (hz : z ∉ tsupport η) : transport η z = 0 := transport_of_notMem_tsupport hz
  have cV := continuous_vGrad cη
  have cT := continuous_transport cη
  have hf := h.memLp _ hU hK
  have hg := memLp_one_iff_integrable.2 (h.integrableOn _ hU hK)
  have hgη : Integrable fun z ↦ η z * g z :=
    memLp_one_iff_integrable.1 (memLp_smul_of_support_left hK hg cη.continuous fun _ ↦ e0)
  have hfT := integrable_mul_of_support hK hf cT fun _ ↦ e2
  have hSV := integrable_inner_of_support hK (h.memLp_flux _ hU hK) cV fun _ ↦ e1
  refine ⟨fun K' _ _ ↦ (memLp_smul_of_support_left hK hf cη.continuous fun _ ↦ e0).restrict K',
    fun K' _ _ ↦ ((memLp_smul_of_support_left hK (h.memLp_grad _ hU hK) cη.continuous
      fun _ ↦ e0).add (memLp_smul_of_support hK hf cV fun _ ↦ e1)).restrict K',
    fun K' _ _ ↦ (memLp_smul_of_support_left hK (h.memLp_flux _ hU hK) cη.continuous
      fun _ ↦ e0).restrict K', fun K' _ _ ↦ ((hgη.add hfT).sub hSV).integrableOn,
    fun φ hφ w ↦ h.weakGrad_mul_cutoff hη hφ w, fun φ hφ hφ0 ↦ h.le_mul_cutoff hη h0 hφ hφ0⟩

end EllipticRegularity.Kinetic

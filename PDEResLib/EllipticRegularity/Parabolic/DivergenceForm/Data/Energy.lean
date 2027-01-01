import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.CauchyProblem.Comparison
import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.Nash.WeightedEnergy

/-!
# Energy estimates with data on the whole space

Let `u` be a weak subsolution of `∂ₜu − ∇·(A ∇u) + b·∇u = f − ∇·F` on `(T₀, T₁) × ℝᵈ` with square
integrable data. For `k ≥ 0` the truncation `(u − k)₊` satisfies the energy inequality with the
source `(2 / lam) 1_{u > k} |F|² + 2 |f| (u − k)₊`. If the initial value is zero, then this bounds
the square integrals of `(u − k)₊` and of its gradient.

## Main results

* `IsWeakSubsolution.exists_forall_truncation_le`: the energy inequality with data.
* `IsWeakSubsolution.truncation_bounds`: the bounds for zero initial value.

## References

* O. A. Ladyzhenskaya, V. A. Solonnikov, N. N. Ural'tseva, *Linear and Quasilinear Equations of
  Parabolic Type*, American Mathematical Society, 1968, Chapter III.
-/

open MeasureTheory TopologicalSpace Set Filter
open scoped ENNReal Topology ContDiff Distributions

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

variable {d : ℕ+} {T₀ T₁ lam Lam B k : ℝ}
  {A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
  {b F : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {f u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
  {Du : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}

/-- **The source of the energy inequality** for the truncation at the level `k`:
`(2 / lam) 1_{u > k} |F|² + 2 |f| (u − k)₊`. -/
def energySource (lam k : ℝ) (f u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (F : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  2 / lam * {z | k < u z}.indicator (fun z ↦ ‖F z‖ ^ 2) z + 2 * (|f z| * max (u z - k) 0)

/-- The source is nonnegative. -/
theorem energySource_nonneg (hlam : 0 < lam) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    0 ≤ energySource lam k f u F z := by
  have h1 : 0 ≤ {z | k < u z}.indicator (fun z ↦ ‖F z‖ ^ 2) z :=
    indicator_nonneg (fun _ _ ↦ sq_nonneg _) z
  have h2 : 0 ≤ max (u z - k) 0 := le_max_right _ _
  unfold energySource
  positivity

/-- The source is integrable. -/
theorem integrableOn_energySource (hu : MemL2H1 T₀ T₁ ⊤ u Du) (hk : 0 ≤ k)
    (hf : MemLp f 2 (volume.restrict (Ioo T₀ T₁ ×ˢ univ)))
    (hF : MemLp F 2 (volume.restrict (Ioo T₀ T₁ ×ˢ univ))) :
    IntegrableOn (energySource lam k f u F) (Ioo T₀ T₁ ×ˢ univ) := by
  have hum : AEMeasurable u (volume.restrict (Ioo T₀ T₁ ×ˢ univ)) :=
    hu.memLp.aestronglyMeasurable.aemeasurable
  have hs : NullMeasurableSet {z | k < u z} (volume.restrict (Ioo T₀ T₁ ×ˢ univ)) :=
    nullMeasurableSet_lt aemeasurable_const hum
  have h1 : IntegrableOn (fun z ↦ ‖F z‖ ^ 2) (Ioo T₀ T₁ ×ˢ univ) := hF.norm.integrable_sq
  have h2 : MemLp (fun z ↦ max (u z - k) 0) 2 (volume.restrict (Ioo T₀ T₁ ×ˢ univ)) :=
    (hu.posPart_sub_of_nonneg hk).memLp
  exact ((h1.indicator₀ hs).const_mul _).add ((hf.abs.integrable_mul h2).const_mul 2)

/-- The pointwise lower bound of the tested field. -/
private theorem tested_field_ge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ℓ : E →L[ℝ] ℝ} {V Φ β : E} {lam B f w : ℝ} (hlam : 0 < lam)
    (hV : lam * ‖ℓ‖ ^ 2 ≤ ℓ V) (hβ : ‖β‖ ≤ B) (hw : 0 ≤ w) :
    lam * ‖ℓ‖ ^ 2 - (2 / lam * ‖Φ‖ ^ 2 + 2 * (|f| * w)) - 2 * B ^ 2 / lam * w ^ 2 ≤
      2 * (ℓ (V - Φ) + (ℓ β - f) * w) := by
  -- Young's inequality
  have hY (y : ℝ) : ‖ℓ‖ * y ≤ lam / 4 * ‖ℓ‖ ^ 2 + y ^ 2 / lam := by
    have e : lam / 4 * ‖ℓ‖ ^ 2 + y ^ 2 / lam - ‖ℓ‖ * y = (lam * ‖ℓ‖ - 2 * y) ^ 2 / (4 * lam) := by
      field_simp
      ring
    rw [← sub_nonneg, e]
    positivity
  have h1 : ℓ Φ ≤ ‖ℓ‖ * ‖Φ‖ := (le_abs_self _).trans (ℓ.le_opNorm Φ)
  have h2 : -ℓ β * w ≤ ‖ℓ‖ * B * w :=
    mul_le_mul_of_nonneg_right ((neg_le_abs _).trans ((ℓ.le_opNorm β).trans (by gcongr))) hw
  have h3 : f * w ≤ |f| * w := mul_le_mul_of_nonneg_right (le_abs_self f) hw
  rw [map_sub]
  linear_combination 2 * hV + 2 * h1 + 2 * hY ‖Φ‖ + 2 * h2 + 2 * hY (B * w) + 2 * h3

/-- The weak formulation of a subsolution on the whole space, in terms of the field
`A ∇u − F` and the source `b·∇u − f`. -/
theorem IsWeakSubsolution.integral_field_nonpos (h : IsWeakSubsolution T₀ T₁ ⊤ A b f F u Du)
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam B A b)
    (hf : MemLp f 2 (volume.restrict (Ioo T₀ T₁ ×ˢ univ)))
    (hF : MemLp F 2 (volume.restrict (Ioo T₀ T₁ ×ˢ univ)))
    (φ : 𝓓(timeCylinder T₀ T₁ (⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) (hφ : ∀ z, 0 ≤ φ z) :
    ∫ z in Ioo T₀ T₁ ×ˢ univ, (-(u z * fderiv ℝ φ z (1, 0)) +
      fderiv ℝ φ z (0, A z (gradOf (Du z)) - F z) + (Du z (b z) - f z) * φ z) ≤ 0 := by
  have h1 := h.2 φ hφ
  have h2 := h.1.integrable_weakForm hA φ
  have h3 := integrable_dataForm (Ω := ⊤) hf hF φ
  rw [weakForm, dataForm, ← sub_nonpos, ← integral_sub h2 h3] at h1
  refine le_of_eq_of_le (integral_congr_ae (.of_forall fun z ↦ ?_)) h1
  have e : ((0 : ℝ), A z (gradOf (Du z)) - F z) = (0, A z (gradOf (Du z))) - (0, F z) := by simp
  beta_reduce
  rw [e, map_sub]
  ring

/-- **The energy inequality with data** for the truncations `(u − k)₊`, `k ≥ 0`, of a subsolution
of `∂ₜu − ∇·(A ∇u) + b·∇u = f − ∇·F` on the whole space. -/
theorem IsWeakSubsolution.exists_forall_truncation_le (h : IsWeakSubsolution T₀ T₁ ⊤ A b f F u Du)
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam B A b)
    (hf : MemLp f 2 (volume.restrict (Ioo T₀ T₁ ×ˢ univ)))
    (hF : MemLp F 2 (volume.restrict (Ioo T₀ T₁ ×ˢ univ))) (hk : 0 ≤ k) :
    ∃ S : Set ℝ, (∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), t ∈ S) ∧ S ⊆ Ioo T₀ T₁ ∧
      ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≤ t₂ → (∫ x, max (u (t₂, x) - k) 0 ^ 2) +
        lam * ∫ z in Ioc t₁ t₂ ×ˢ univ, ‖{z | k < u z}.indicator Du z‖ ^ 2 ≤
        (∫ x, max (u (t₁, x) - k) 0 ^ 2) + (∫ z in Ioc t₁ t₂ ×ˢ univ, energySource lam k f u F z) +
          2 * B ^ 2 / lam * ∫ z in Ioc t₁ t₂ ×ˢ univ, max (u z - k) 0 ^ 2 := by
  have hlam := hA.lam_pos
  have hw := h.1.posPart_sub_of_nonneg hk
  have hi : IntegrableOn (fun z ↦ max (u z - k) 0 ^ 2) (Ioo T₀ T₁ ×ˢ univ) := hw.memLp.integrable_sq
  have hDi : IntegrableOn (fun z ↦ ‖{z | k < u z}.indicator Du z‖ ^ 2) (Ioo T₀ T₁ ×ˢ univ) :=
    hw.memLp_deriv.norm.integrable_sq
  have hsi := integrableOn_energySource (lam := lam) h.1 hk hf hF
  obtain ⟨hK, S, hS, hST, -, hle⟩ := exists_forall_weighted_slice_le_of_field
    (P := fun z ↦ Du z (b z) - f z) (R := fun z ↦ A z (gradOf (Du z)) - F z) h.1.memLp
    ((h.1.memLp_drift hA).sub hf) ((h.1.memLp_flux hA).sub hF) (h.integral_field_nonpos hA hf hF) hw
    (H := fun y ↦ max (y - k) 0 ^ 2 / 2) (fun z ↦ le_max_right _ _)
    (fun z y ↦ half_posPart_sq_add_le k (u z) y) (hi.div_const 2) (η := fun _ ↦ 1) contDiff_const
    (fun _ ↦ zero_le_one) (N := 1) (fun _ ↦ le_rfl) (N' := 0) (fun _ ↦ by simp)
  simp only [one_mul, one_smul, fderiv_fun_const, smul_zero, add_zero] at hK hle
  refine ⟨S, hS, hST, fun t₁ h1 t₂ h2 h12 ↦ ?_⟩
  have h3 := hle t₁ h1 t₂ h2 h12
  have hsub : Ioc t₁ t₂ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ioo T₀ T₁ ×ˢ univ :=
    prod_mono (fun t ht ↦ ⟨(hST h1).1.trans ht.1, ht.2.trans_lt (hST h2).2⟩) Subset.rfl
  have h4 : ∫ z in Ioc t₁ t₂ ×ˢ univ, (lam * ‖{z | k < u z}.indicator Du z‖ ^ 2 -
      energySource lam k f u F z - 2 * B ^ 2 / lam * max (u z - k) 0 ^ 2) ≤
      ∫ z in Ioc t₁ t₂ ×ˢ univ, 2 * ({z | k < u z}.indicator Du z (A z (gradOf (Du z)) - F z) +
        (Du z (b z) - f z) * max (u z - k) 0) := by
    refine setIntegral_mono_ae_restrict (IntegrableOn.mono_set (((hDi.const_mul lam).sub hsi).sub
      (hi.const_mul _)) hsub) (IntegrableOn.mono_set (hK.const_mul 2) hsub) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hA.ae_mul_sq_le_apply,
      ae_restrict_of_ae_restrict_of_subset hsub hA.drift_le] with z hz hz'
    by_cases h6 : k < u z
    · rw [energySource, indicator_of_mem (show z ∈ {z | k < u z} from h6),
        indicator_of_mem (show z ∈ {z | k < u z} from h6)]
      exact tested_field_ge hlam (hz (Du z)) hz' (le_max_right _ _)
    · rw [energySource, indicator_of_notMem (show z ∉ {z | k < u z} from h6),
        indicator_of_notMem (show z ∉ {z | k < u z} from h6),
        max_eq_right (by linarith [not_lt.1 h6])]
      simp
  have i1 : IntegrableOn (fun z ↦ lam * ‖{z | k < u z}.indicator Du z‖ ^ 2) (Ioc t₁ t₂ ×ˢ univ) :=
    IntegrableOn.mono_set (hDi.const_mul lam) hsub
  have i2 : IntegrableOn (fun z ↦ 2 * B ^ 2 / lam * max (u z - k) 0 ^ 2) (Ioc t₁ t₂ ×ˢ univ) :=
    IntegrableOn.mono_set (hi.const_mul _) hsub
  have i3 : IntegrableOn (fun z ↦ lam * ‖{z | k < u z}.indicator Du z‖ ^ 2 -
      energySource lam k f u F z) (Ioc t₁ t₂ ×ˢ univ) := i1.sub (hsi.mono_set hsub)
  rw [integral_sub i3 i2, integral_sub i1 (hsi.mono_set hsub),
    integral_const_mul, integral_const_mul, integral_const_mul] at h4
  rw [integral_div, integral_div] at h3
  linarith

/-- A subset of full measure of an interval is dense in the closed interval. -/
private theorem Icc_subset_closure {T₀ T₁ : ℝ} (hT : T₀ < T₁) {S : Set ℝ}
    (hS : ∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), t ∈ S) : Icc T₀ T₁ ⊆ closure S := by
  have h := Measure.dense_of_ae ((ae_restrict_iff' measurableSet_Ioo).1 hS)
  rw [← closure_Ioo hT.ne]
  exact closure_minimal ((h.open_subset_closure_inter isOpen_Ioo).trans
    (closure_mono fun t ht ↦ ht.2 ht.1)) isClosed_closure

/-- The bounds that follow from an energy inequality with a source, when the initial energy
vanishes. -/
private theorem bounds_of_energy {T₀ T₁ lam K : ℝ} {S : Set ℝ} {y m g : ℝ → ℝ} (hT : T₀ < T₁)
    (hlam : 0 < lam) (hK : 0 ≤ K) (hS : ∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), t ∈ S)
    (hST : S ⊆ Ioo T₀ T₁) (hyi : IntegrableOn y (Ioo T₀ T₁)) (hmi : IntegrableOn m (Ioo T₀ T₁))
    (hgi : IntegrableOn g (Ioo T₀ T₁)) (hy0 : ∀ t, 0 ≤ y t) (hm0 : ∀ t, 0 ≤ m t)
    (hg0 : ∀ t, 0 ≤ g t)
    (h : ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≤ t₂ → y t₂ + lam * ∫ t in Ioc t₁ t₂, g t ≤
      y t₁ + (∫ t in Ioc t₁ t₂, m t) + K * ∫ t in Ioc t₁ t₂, y t)
    (hlim : Tendsto y (𝓝 T₀ ⊓ ae (volume.restrict (Ioo T₀ T₁))) (𝓝 0)) :
    (∀ t ∈ S, y t ≤ (∫ t in Ioo T₀ T₁, m t) * Real.exp (K * (T₁ - T₀))) ∧
      lam * ∫ t in Ioo T₀ T₁, g t ≤
        (∫ t in Ioo T₀ T₁, m t) * (1 + K * (T₁ - T₀) * Real.exp (K * (T₁ - T₀))) := by
  have := neBot_nhds_inf_ae hT
  set M := ∫ t in Ioo T₀ T₁, m t
  have hM : 0 ≤ M := integral_nonneg hm0
  have hsub {t₁ t₂ : ℝ} (h1 : t₁ ∈ S) (h2 : t₂ ∈ S) : Ioc t₁ t₂ ⊆ Ioo T₀ T₁ := fun t ht ↦
    ⟨(hST h1).1.trans ht.1, ht.2.trans_lt (hST h2).2⟩
  have hy (t : ℝ) (ht : t ∈ S) : y t ≤ M * Real.exp (K * (T₁ - T₀)) := by
    have h1 := (hlim.add_const M).mul_const (Real.exp (K * (T₁ - T₀)))
    rw [zero_add] at h1
    refine ge_of_tendsto h1 ?_
    filter_upwards [eventually_mem_and_le (hST ht).1 hS] with t₁ h2
    refine (le_mul_exp_of_forall_le_add_integral_add hK hS hST hyi hmi (fun s₁ h3 s₂ h4 h5 ↦ ?_)
      hy0 hm0 t₁ h2.1 t ht h2.2).trans ?_
    · exact (le_add_of_nonneg_right (mul_nonneg hlam.le (integral_nonneg hg0))).trans
        (h s₁ h3 s₂ h4 h5)
    · have h3 := (hST ht).2
      have h4 := (hST h2.1).1
      have h5 := hy0 t₁
      gcongr
  refine ⟨hy, ?_⟩
  have hyM : ∫ t in Ioo T₀ T₁, y t ≤ (T₁ - T₀) * (M * Real.exp (K * (T₁ - T₀))) := by
    have h1 : ∫ t in Ioo T₀ T₁, y t ≤ ∫ _ in Ioo T₀ T₁, M * Real.exp (K * (T₁ - T₀)) :=
      integral_mono_ae hyi (integrable_const _) (hS.mono hy)
    rwa [setIntegral_const, Real.volume_real_Ioo_of_le hT.le, smul_eq_mul] at h1
  -- the bound on inner time intervals
  have hin (s : ℝ) (hs : s ∈ S) (t : ℝ) (ht : t ∈ S) : lam * ∫ r in Ioc s t, g r ≤
      M * (1 + K * (T₁ - T₀) * Real.exp (K * (T₁ - T₀))) := by
    have h1 := hlim.add_const (M * (1 + K * (T₁ - T₀) * Real.exp (K * (T₁ - T₀))))
    rw [zero_add] at h1
    refine ge_of_tendsto h1 ?_
    filter_upwards [eventually_mem_and_le (hST hs).1 hS, eventually_mem_and_le (hST ht).1 hS]
      with r h2 h3
    have h4 := h r h2.1 t ht h3.2
    have h5 : ∫ r in Ioc s t, g r ≤ ∫ r in Ioc r t, g r :=
      setIntegral_mono_set (hgi.mono_set (hsub h2.1 ht)) (.of_forall hg0)
        (.of_forall (Ioc_subset_Ioc_left h2.2))
    have h6 : ∫ r in Ioc r t, m r ≤ M :=
      setIntegral_mono_set hmi (.of_forall hm0) (.of_forall (hsub h2.1 ht))
    have h7 : ∫ r in Ioc r t, y r ≤ ∫ r in Ioo T₀ T₁, y r :=
      setIntegral_mono_set hyi (.of_forall hy0) (.of_forall (hsub h2.1 ht))
    have h8 := mul_le_mul_of_nonneg_left (h7.trans hyM) hK
    have h9 := mul_le_mul_of_nonneg_left h5 hlam.le
    have h10 := hy0 t
    linarith
  obtain ⟨a, ha, ha'⟩ := mem_closure_iff_seq_limit.1
    (Icc_subset_closure hT hS (left_mem_Icc.2 hT.le))
  obtain ⟨c, hc, hc'⟩ := mem_closure_iff_seq_limit.1
    (Icc_subset_closure hT hS (right_mem_Icc.2 hT.le))
  have h1 := ((aecover_Ioo_of_Ioc (μ := volume) ha' hc').integral_tendsto_of_countably_generated
    hgi).const_mul lam
  refine le_of_tendsto' h1 fun n ↦ ?_
  rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.2 (hsub (ha n) (hc n))]
  exact hin _ (ha n) _ (hc n)

/-- Fubini's theorem for time intervals and the whole space. -/
theorem setIntegral_prod_univ {s : Set ℝ} {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : IntegrableOn g (s ×ˢ univ)) :
    IntegrableOn (fun t ↦ ∫ x, g (t, x)) s ∧
      ∫ z in s ×ˢ univ, g z = ∫ t in s, ∫ x, g (t, x) := by
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at hg
  refine ⟨hg.integral_prod_left, ?_⟩
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ, integral_prod _ hg]

/-- `(y − k)₊² ≤ y²` for `k ≥ 0`. -/
theorem posPart_sub_sq_le (hk : 0 ≤ k) (y : ℝ) : max (y - k) 0 ^ 2 ≤ y ^ 2 := by
  refine sq_le_sq.2 ?_
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le ((sub_le_self _ hk).trans (le_abs_self _)) (abs_nonneg _)

/-- The energy of the truncations tends to zero at the initial time for zero initial value. -/
theorem HasInitialValue.tendsto_integral_posPart (h : HasInitialValue T₀ T₁ ⊤ u 0)
    (hu : MemLp u 2 (volume.restrict (Ioo T₀ T₁ ×ˢ univ))) (hk : 0 ≤ k) :
    Tendsto (fun t ↦ ∫ x, max (u (t, x) - k) 0 ^ 2)
      (𝓝 T₀ ⊓ ae (volume.restrict (Ioo T₀ T₁))) (𝓝 0) := by
  have hslice : ∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), MemLp (fun x ↦ u (t, x)) 2 volume := by
    simpa using ae_memLp_slice (Ω := ⊤) hu
  have h1 : Tendsto (fun t ↦ eLpNorm (fun x ↦ u (t, x)) 2 volume)
      (𝓝 T₀ ⊓ ae (volume.restrict (Ioo T₀ T₁))) (𝓝 0) := by
    simpa [HasInitialValue] using h
  have h2 := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1).pow 2
  rw [ENNReal.toReal_zero, zero_pow two_ne_zero] at h2
  refine squeeze_zero' (.of_forall fun t ↦ integral_nonneg fun x ↦ sq_nonneg _) ?_ h2
  filter_upwards [hslice.filter_mono inf_le_right] with t ht
  rw [Function.comp_apply, ← L2Convergence.integral_sq_eq_sq_toReal_eLpNorm_two ht]
  exact integral_mono_of_nonneg (.of_forall fun x ↦ sq_nonneg _) ht.integrable_sq
    (.of_forall fun x ↦ posPart_sub_sq_le hk _)

/-- **The energy estimate with data** for the truncations `(u − k)₊`, `k ≥ 0`, of a subsolution on
the whole space with initial value zero. -/
theorem IsWeakSubsolution.truncation_bounds (h : IsWeakSubsolution T₀ T₁ ⊤ A b f F u Du)
    (hT : T₀ < T₁) (hA : IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam B A b)
    (hf : MemLp f 2 (volume.restrict (Ioo T₀ T₁ ×ˢ univ)))
    (hF : MemLp F 2 (volume.restrict (Ioo T₀ T₁ ×ˢ univ))) (hi : HasInitialValue T₀ T₁ ⊤ u 0)
    (hk : 0 ≤ k) :
    (∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), ∫ x, max (u (t, x) - k) 0 ^ 2 ≤
      (∫ z in Ioo T₀ T₁ ×ˢ univ, energySource lam k f u F z) *
        Real.exp (2 * B ^ 2 / lam * (T₁ - T₀))) ∧
      lam * ∫ z in Ioo T₀ T₁ ×ˢ univ, ‖{z | k < u z}.indicator Du z‖ ^ 2 ≤
        (∫ z in Ioo T₀ T₁ ×ˢ univ, energySource lam k f u F z) *
          (1 + 2 * B ^ 2 / lam * (T₁ - T₀) * Real.exp (2 * B ^ 2 / lam * (T₁ - T₀))) := by
  have hlam := hA.lam_pos
  have hw := h.1.posPart_sub_of_nonneg hk
  have hi1 : IntegrableOn (fun z ↦ max (u z - k) 0 ^ 2) (Ioo T₀ T₁ ×ˢ univ) :=
    hw.memLp.integrable_sq
  have hi2 : IntegrableOn (fun z ↦ ‖{z | k < u z}.indicator Du z‖ ^ 2) (Ioo T₀ T₁ ×ˢ univ) :=
    hw.memLp_deriv.norm.integrable_sq
  have hi3 := integrableOn_energySource (lam := lam) h.1 hk hf hF
  obtain ⟨S, hS, hST, hle⟩ := h.exists_forall_truncation_le hA hf hF hk
  have key := bounds_of_energy hT hlam (K := 2 * B ^ 2 / lam) (by positivity) hS hST
    (setIntegral_prod_univ hi1).1 (setIntegral_prod_univ hi3).1 (setIntegral_prod_univ hi2).1
    (fun t ↦ integral_nonneg fun x ↦ sq_nonneg _)
    (fun t ↦ integral_nonneg fun x ↦ energySource_nonneg hlam _)
    (fun t ↦ integral_nonneg fun x ↦ sq_nonneg _) (fun t₁ h1 t₂ h2 h12 ↦ ?_)
    (hi.tendsto_integral_posPart h.1.memLp hk)
  · rw [(setIntegral_prod_univ hi2).2, (setIntegral_prod_univ hi3).2]
    exact ⟨hS.mono key.1, key.2⟩
  · have hsub : Ioc t₁ t₂ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ioo T₀ T₁ ×ˢ univ :=
      prod_mono (fun t ht ↦ ⟨(hST h1).1.trans ht.1, ht.2.trans_lt (hST h2).2⟩) Subset.rfl
    have h3 := hle t₁ h1 t₂ h2 h12
    rwa [(setIntegral_prod_univ (hi1.mono_set hsub)).2,
      (setIntegral_prod_univ (hi2.mono_set hsub)).2,
      (setIntegral_prod_univ (hi3.mono_set hsub)).2] at h3

end EllipticRegularity.Parabolic

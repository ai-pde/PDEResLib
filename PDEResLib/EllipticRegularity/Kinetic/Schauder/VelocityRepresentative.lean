import PDEResLib.EllipticRegularity.Kinetic.Geometry.LebesgueDifferentiation
import PDEResLib.EllipticRegularity.Kinetic.Schauder.VelocityApproximation

/-!
# Representatives from approximation by affine functions of the velocity

If a function is approximated at every point `z` of a set by an affine function `c(z) + ℓ(z)(v −
v₀)` of the velocity, with an error of the order `r^{1+α}` on the cylinders `Q_r(z)`, then `c` is a
representative of the function, `ℓ` is its differential in the velocity, and `ℓ` is Hölder
continuous.

## Main results

* `IsVelocityExpansion`, `exists_isVelocityExpansion`: the first-order expansion of `c`.
* `IsVelocityExpansion.hasFDerivAt`, `IsVelocityExpansion.continuousOn`: the field `ℓ` is the
  differential in the velocity, and it is continuous.
* `IsVelocityAffineApprox.ae_eq`: the function is equal to `c` almost everywhere.
* `IsKineticSub.ae_eq_of_hasFDerivAt`: the weak velocity gradient is the classical one.

## References

* M. Giaquinta, L. Martinazzi, *An Introduction to the Regularity Theory for Elliptic Systems,
  Harmonic Maps and Minimal Graphs*, Edizioni della Normale, 2012, Chapter 5.
-/

open MeasureTheory Filter Metric Set TopologicalSpace EllipticRegularity.Parabolic
open scoped Topology ContDiff ENNReal

noncomputable section

namespace EllipticRegularity.Kinetic

variable {d : ℕ}

/-- **Approximation at the points of `S`**: on the two-sided cylinders `Q_r(z)`, `z ∈ S`, `r ≤ ρ`,
the function `f` has the distance `M (r/ρ)^{1+α}` in the average from `c(z) + ℓ(z)(v − v₀)`. -/
def IsVelocityAffineApprox (α ρ M : ℝ) (S : Set (Phase d)) (f c : Phase d → ℝ)
    (l : Phase d → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) : Prop :=
  ∀ z ∈ S, ∀ r, 0 < r → r ≤ ρ → eLpNorm (fun y ↦ f y - (c z + l z (y.2.2 - z.2.2))) 2
    ((twoSidedKinetic d).avgMeasure z r) ≤ ENNReal.ofReal (M * (r / ρ) ^ (1 + α))

/-- **First-order expansion in the velocity** on the set `S`: `ρ |ℓ|`, the Hölder seminorm of `ℓ`
and the remainder are bounded by `M`, on the scale `ρ`. -/
structure IsVelocityExpansion (α ρ M : ℝ) (S : Set (Phase d)) (c : Phase d → ℝ)
    (l : Phase d → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) : Prop where
  /-- The bound of the gradient. -/
  norm_le : ∀ z ∈ S, ρ * ‖l z‖ ≤ M
  /-- The Hölder bound of the gradient. -/
  norm_sub_le : ∀ z ∈ S, ∀ r, 0 < r → ∀ w ∈ cylTwo z r ∩ S, ρ * ‖l w - l z‖ ≤ M * (r / ρ) ^ α
  /-- The bound of the remainder. -/
  remainder_le : ∀ z ∈ S, ∀ r, 0 < r → ∀ w ∈ cylTwo z r ∩ S,
    |c w - c z - l z (w.2.2 - z.2.2)| ≤ M * (r / ρ) ^ (1 + α)

/-- **Comparison at two points.** -/
private theorem exists_velocity_affine_compare (d : ℕ) (α : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Set (Phase d)) (ρ M : ℝ) (f c : Phase d → ℝ)
      (l : Phase d → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ), 0 < ρ → 0 ≤ M →
      IsVelocityAffineApprox α ρ M S f c l → ∀ z ∈ S, ∀ r, 0 < r → r ≤ 1 / 2 * ρ →
      ∀ w ∈ cylTwo z r ∩ S, ρ * ‖l w - l z‖ ≤ C * M * (r / ρ) ^ α ∧
        |c w - c z - l z (w.2.2 - z.2.2)| ≤ C * M * (r / ρ) ^ (1 + α) := by
  obtain ⟨K, hK0, hK⟩ := exists_twoSided_affine_coeff_le d one_le_two
  refine ⟨K * (1 + 2 ^ (twoSidedKinetic d).dim * 2 ^ (1 + α)), by positivity,
    fun S ρ M f c l hρ hM h z hz r hr hrρ w ⟨hw, hwS⟩ ↦ ?_⟩
  have h1 : (fun y : Phase d ↦ c z + l z (w.2.2 - z.2.2) - c w + (l z - l w) (y.2.2 - w.2.2)) =
      (fun y ↦ c z + l z (y.2.2 - z.2.2)) - fun y ↦ c w + l w (y.2.2 - w.2.2) := by
    ext y
    simp only [Pi.sub_apply, sub_apply, map_sub]
    ring
  have h3 := hK w r (c z + l z (w.2.2 - z.2.2) - c w) (l z - l w) hr
  rw [h1] at h3
  have h2 := CylinderGeometry.le_of_two_approximations (G := twoSidedKinetic d) (Ω := univ)
    one_le_two hr hρ (cylTwo_subset_cylTwo_two_mul hw) hK0.le hM
    (by rw [Measure.restrict_univ]; exact h z hz (2 * r) (by positivity) (by linarith))
    (by rw [Measure.restrict_univ]; exact h w hwS r hr (by linarith))
    (by rwa [Measure.restrict_univ])
  rw [norm_sub_rev, sub_sub, abs_sub_comm]
  exact ⟨mul_le_rpow_of_mul_le_rpow hr hρ ((le_max_right _ _).trans h2),
    (le_max_left _ _).trans h2⟩

/-- **The first-order expansion from the approximation** by affine functions. -/
theorem exists_isVelocityExpansion (d : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Set (Phase d)) (ρ M X : ℝ) (f c : Phase d → ℝ)
      (l : Phase d → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ), 0 < ρ → 0 ≤ M → 0 ≤ X →
      IsVelocityAffineApprox α ρ M S f c l →
      (∀ z ∈ S, eLpNorm f 2 ((twoSidedKinetic d).avgMeasure z ρ) ≤ ENNReal.ofReal X) →
      IsVelocityExpansion α ρ (C * (X + M)) S c l := by
  obtain ⟨C₁, hC₁, hcompare⟩ := exists_velocity_affine_compare d α
  obtain ⟨K, hK, hcoeff⟩ := exists_twoSided_affine_coeff_le d one_le_two
  refine ⟨C₁ + 4 * K * 2 ^ (1 + α), by positivity, fun S ρ M X f c l hρ hM hX h hf ↦ ?_⟩
  have hcmp := hcompare S ρ M f c l hρ hM h
  have hcl : ∀ z ∈ S, max |c z| (ρ * ‖l z‖) ≤ K * (X + M) := fun z hz ↦ by
    have h3 := h z hz ρ hρ le_rfl
    rw [div_self hρ.ne', Real.one_rpow, mul_one] at h3
    exact le_mul_add_of_eLpNorm_sub_le one_le_two hK.le hX hM (hcoeff z ρ (c z) (l z) hρ)
      (hf z hz) h3
  set N := X + M
  have hN : 0 ≤ N := by positivity
  have hl := fun z hz ↦ (le_max_right _ _).trans (hcl z hz)
  have hc := fun z hz ↦ (le_max_left _ _).trans (hcl z hz)
  have hMN : C₁ * M ≤ C₁ * N := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hX) hC₁.le
  have hCN : 0 ≤ C₁ * N := by positivity
  have hKN : 0 ≤ K * N := by positivity
  have h2 : 2 ^ α * (K * N) ≤ 2 ^ (1 + α) * (K * N) := by gcongr <;> linarith
  have h21 : K * N ≤ 2 ^ (1 + α) * (K * N) :=
    le_mul_of_one_le_left hKN (Real.one_le_rpow one_le_two (by positivity))
  refine ⟨fun z hz ↦ (hl z hz).trans (by linarith), fun z hz r hr w hw ↦ ?_,
    fun z hz r hr w hw ↦ ?_⟩
  · refine (le_mul_rpow_of_near hα.le hρ one_half_pos hCN hKN hr.le ?_ fun hrρ ↦
      (hcmp z hz r hr hrρ w hw).1.trans (by gcongr)).trans
        (mul_le_mul_of_nonneg_right ?_ (by positivity))
    · linarith [mul_le_mul_of_nonneg_left (norm_sub_le (l w) (l z)) hρ.le, hl z hz, hl w hw.2]
    · rw [one_div_one_div]
      linarith
  · rcases le_or_gt r (1 / 2 * ρ) with hrρ | hrρ
    · exact (hcmp z hz r hr hrρ w hw).2.trans
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    · have hq : 1 ≤ 2 * (r / ρ) := by linarith [(lt_div_iff₀ hρ).2 hrρ]
      have h3 := Real.self_le_rpow_of_one_le hq (by linarith : 1 ≤ 1 + α)
      rw [Real.mul_rpow zero_le_two (by positivity)] at h3
      have h4 : |l z (w.2.2 - z.2.2)| ≤ K * N * (r / ρ) := by
        calc |l z (w.2.2 - z.2.2)| ≤ ‖l z‖ * r := (l z).le_opNorm_of_le hw.1.2.2.le
          _ = ρ * ‖l z‖ * (r / ρ) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_right (hl z hz) (by positivity)
      have h5 := (abs_sub _ _).trans (add_le_add (abs_sub (c w) (c z)) h4)
      have h6 := mul_le_mul_of_nonneg_left hq hKN
      have h7 := mul_le_mul_of_nonneg_left h3 hKN
      have h8 : 0 ≤ C₁ * N * (r / ρ) ^ (1 + α) := by positivity
      linarith [hc w hw.2, hc z hz]

/-- A Hölder bound on the two-sided cylinders gives continuity. -/
theorem continuousOn_of_cylTwo_le {F : Type*} [NormedAddCommGroup F] {g : Phase d → F}
    {S : Set (Phase d)} {α K : ℝ} (hα : 0 < α)
    (h : ∀ z ∈ S, ∀ r, 0 < r → ∀ w ∈ cylTwo z r ∩ S, ‖g w - g z‖ ≤ K * r ^ α) :
    ContinuousOn g S := fun z hz ↦ by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨r, hr0, -, hr⟩ := exists_mul_rpow_le_of_pos hα K (half_pos hε) one_pos
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ((isOpen_cylTwo z r).mem_nhds
    (by simp [mem_cylTwo, hr0]))] with w hw hwr
  rw [dist_eq_norm]
  linarith [h z hz r hr0 w ⟨hwr, hw⟩]

namespace IsVelocityExpansion

variable {α ρ M : ℝ} {S : Set (Phase d)} {c : Phase d → ℝ}
  {l : Phase d → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}

/-- The field `ℓ` is the differential in the velocity. -/
theorem hasFDerivAt (h : IsVelocityExpansion α ρ M S c l) (hα : 0 < α) (hρ : 0 < ρ) (hS : IsOpen S)
    {z : Phase d} (hz : z ∈ S) : HasFDerivAt (fun w ↦ c (z.1, z.2.1, w)) (l z) z.2.2 := by
  refine hasFDerivAt_of_norm_sub_le_rpow (K := M * (2 / ρ) ^ (1 + α)) hα ?_
  have hc : Continuous fun w : EuclideanSpace ℝ (Fin d) ↦ ((z.1, z.2.1, w) : Phase d) := by fun_prop
  filter_upwards [(hS.preimage hc).mem_nhds hz] with w hw
  rcases eq_or_ne w z.2.2 with rfl | hne
  · simp [(by positivity : 1 + α ≠ 0)]
  have hr : 0 < ‖w - z.2.2‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  refine (h.remainder_le z hz (2 * ‖w - z.2.2‖) (by positivity) _ ⟨⟨?_, ?_, ?_⟩, hw⟩).trans_eq ?_
  · simp [hr]
  · simp [hr]
  · change ‖w - z.2.2‖ < _
    linarith
  · rw [mul_assoc, ← Real.mul_rpow (by positivity) hr.le, mul_div_right_comm]

/-- The field `ℓ` is continuous. -/
theorem continuousOn (h : IsVelocityExpansion α ρ M S c l) (hα : 0 < α) (hρ : 0 < ρ) :
    ContinuousOn l S :=
  continuousOn_of_cylTwo_le (K := M / ρ ^ α / ρ) hα fun z hz r hr w hw ↦ by
    have h1 := (le_div_iff₀' hρ).2 (h.norm_sub_le z hz r hr w hw)
    rw [Real.div_rpow hr.le hρ.le] at h1
    exact h1.trans_eq (by ring)

/-- The expansion with a larger constant, and with a field which is equal to `ℓ` on `S`. -/
theorem mono_const (h : IsVelocityExpansion α ρ M S c l) (hρ : 0 < ρ) {M' : ℝ} (hM : M ≤ M')
    {l' : Phase d → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ} (hl : ∀ z ∈ S, l' z = l z) :
    IsVelocityExpansion α ρ M' S c l' := by
  refine ⟨fun z hz ↦ ?_, fun z hz r hr w hw ↦ ?_, fun z hz r hr w hw ↦ ?_⟩
  · exact hl z hz ▸ (h.norm_le z hz).trans hM
  · rw [hl z hz, hl w hw.2]
    exact (h.norm_sub_le z hz r hr w hw).trans (by gcongr)
  · rw [hl z hz]
    exact (h.remainder_le z hz r hr w hw).trans (by gcongr)

/-- The expansion on a larger scale. -/
theorem rescale (h : IsVelocityExpansion α ρ M S c l) (hα : 0 < α) (hρ : 0 < ρ) {s : ℝ}
    (hs : 1 ≤ s) : IsVelocityExpansion α (s * ρ) (s ^ (1 + α) * M) S c l := by
  have hs0 : 0 < s := one_pos.trans_le hs
  have e {r : ℝ} (hr : 0 < r) (β : ℝ) : (r / ρ) ^ β = s ^ β * (r / (s * ρ)) ^ β := by
    rw [← Real.mul_rpow hs0.le (by positivity)]
    congr 1
    field_simp
  have e1 : s ^ (1 + α) = s * s ^ α := by rw [Real.rpow_add hs0, Real.rpow_one]
  refine ⟨fun z hz ↦ ?_, fun z hz r hr w hw ↦ ?_, fun z hz r hr w hw ↦ ?_⟩
  · rw [mul_assoc]
    gcongr
    · exact e1 ▸ le_mul_of_one_le_right hs0.le (Real.one_le_rpow hs hα.le)
    · exact h.norm_le z hz
  · have h1 := mul_le_mul_of_nonneg_left (h.norm_sub_le z hz r hr w hw) hs0.le
    rw [e hr] at h1
    rw [e1]
    linarith
  · have h1 := h.remainder_le z hz r hr w hw
    rw [e hr] at h1
    linarith

end IsVelocityExpansion

/-- Averages over the cylinders are bounded by averages over the two-sided cylinders. -/
private theorem exists_eLpNorm_avgMeasure_le_twoSided (d : ℕ) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (g : Phase d → ℝ) (z : Phase d) (r : ℝ), 0 < r →
      eLpNorm g 1 ((kinetic d).avgMeasure z r) ≤
        K * eLpNorm g 1 ((twoSidedKinetic d).avgMeasure z r) := by
  have h0 := CylinderGeometry.measure_cyl_ne_zero (G := twoSidedKinetic d) 0 one_pos
  have ht := CylinderGeometry.measure_cyl_ne_top (G := twoSidedKinetic d) 0 one_pos
  have h0' := CylinderGeometry.measure_cyl_ne_zero (G := kinetic d) 0 one_pos
  set K := (volume (cyl (0 : Phase d) 1))⁻¹ * volume (cylTwo (0 : Phase d) 1) with hK
  refine ⟨K, ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 h0') ht, fun g z r hr ↦ ?_⟩
  have h1 : (kinetic d).avgMeasure 0 1 ≤ K • (twoSidedKinetic d).avgMeasure 0 1 := by
    rw [CylinderGeometry.avgMeasure, CylinderGeometry.avgMeasure, smul_smul, hK, mul_assoc,
      ENNReal.mul_inv_cancel h0 ht, mul_one]
    gcongr
    exact cyl_subset_cylTwo 0 1
  have h2 := CylinderGeometry.eLpNorm_comp_map (G := kinetic d) 1 z hr one_pos g
  have h3 := CylinderGeometry.eLpNorm_comp_map (G := twoSidedKinetic d) 1 z hr one_pos g
  rw [mul_one] at h2 h3
  rw [← h2, ← h3]
  exact (eLpNorm_mono_measure _ h1).trans_eq (eLpNorm_one_smul_measure _)

/-- An integrable function is equal to `c` almost everywhere on `S`. -/
private theorem IsVelocityAffineApprox.ae_eq_of_integrable {α ρ M : ℝ} {S : Set (Phase d)}
    {f c : Phase d → ℝ} {l : Phase d → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    (h : IsVelocityAffineApprox α ρ M S f c l) (hα : 0 < α) (hρ : 0 < ρ) (hf : Integrable f) :
    ∀ᵐ z, z ∈ S → f z = c z := by
  obtain ⟨K, hK, hKle⟩ := exists_eLpNorm_avgMeasure_le_twoSided d
  filter_upwards [ae_tendsto_average hf] with z hz hzS
  have hid : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ht := (ENNReal.Tendsto.const_mul ((tendsto_ofReal_mul_rpow hid M ρ
    (by positivity : 0 < 1 + α)).add (ENNReal.tendsto_ofReal (hid.const_mul ‖l z‖)))
      (.inr hK)).add hz
  simp only [mul_zero, ENNReal.ofReal_zero, add_zero] at ht
  refine sub_eq_zero.1 (eNorm_eq_zero.1 (nonpos_iff_eq_zero.1 (ge_of_tendsto ht ?_)))
  filter_upwards [Ioc_mem_nhdsGT hρ] with r ⟨hr, hrρ⟩
  have := CylinderGeometry.isProbabilityMeasure_avgMeasure (G := kinetic d) z hr
  have := CylinderGeometry.isProbabilityMeasure_avgMeasure (G := twoSidedKinetic d) z hr
  have h1 : eLpNorm (fun y ↦ f y - f z) 1 ((kinetic d).avgMeasure z r) = kineticAverage f z r := by
    have hm : AEStronglyMeasurable (fun y ↦ f y - f z) ((kinetic d).avgMeasure z r) :=
      (hf.aestronglyMeasurable.restrict.sub aestronglyMeasurable_const).smul_measure _
    rw [eLpNorm_one_eq_lintegral_eNorm hm, CylinderGeometry.avgMeasure, lintegral_smul_measure,
      kineticAverage, ENNReal.div_eq_inv_mul]
    rfl
  have h2 : eLpNorm (fun y ↦ f y - c z) 1 ((twoSidedKinetic d).avgMeasure z r) ≤
      ENNReal.ofReal (M * (r / ρ) ^ (1 + α)) + ENNReal.ofReal (‖l z‖ * r) := by
    rw [show (fun y ↦ f y - c z) = (fun y ↦ f y - (c z + l z (y.2.2 - z.2.2))) +
      fun y ↦ l z (y.2.2 - z.2.2) from funext fun y ↦ by rw [Pi.add_apply]; ring]
    exact (eLpNorm_add_le le_rfl).trans (add_le_add ((eLpNorm_le_eLpNorm_of_exponent_le
      one_le_two).trans (h z hzS r hr hrρ)) (CylinderGeometry.eLpNorm_avgMeasure_le_of_ae_bound hr
        (by fun_prop : Continuous _).aestronglyMeasurable (ae_restrict_of_forall_mem
          ((twoSidedKinetic d).measurableSet_cyl _ _) fun y hy ↦ (l z).le_opNorm_of_le hy.2.2.le)))
  calc ‖f z - c z‖ₑ = eLpNorm ((fun y ↦ f y - c z) - fun y ↦ f y - f z) 1
        ((kinetic d).avgMeasure z r) := by simp [Pi.sub_def, eLpNorm_const']
    _ ≤ _ := (eLpNorm_sub_le le_rfl).trans (add_le_add ((hKle _ z r hr).trans
      (mul_le_mul_right h2 K)) h1.le)

/-- **The approximated function** is equal to `c` almost everywhere on `S`. -/
theorem IsVelocityAffineApprox.ae_eq {α ρ M : ℝ} {S T : Set (Phase d)} {f c : Phase d → ℝ}
    {l : Phase d → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ} (h : IsVelocityAffineApprox α ρ M S f c l)
    (hα : 0 < α) (hρ : 0 < ρ) (hT : MeasurableSet T) (hf : IntegrableOn f T)
    (hST : ∀ z ∈ S, cylTwo z ρ ⊆ T) : ∀ᵐ z, z ∈ S → f z = c z := by
  have h1 : IsVelocityAffineApprox α ρ M S (T.indicator f) c l := fun z hz r hr hrρ ↦ by
    refine (eLpNorm_congr_ae ((CylinderGeometry.ae_avgMeasure_iff z hr).2 ?_)).trans_le
      (h z hz r hr hrρ)
    filter_upwards [ae_restrict_mem ((twoSidedKinetic d).measurableSet_cyl z r)] with y hy
    rw [indicator_of_mem (hST z hz ((twoSidedKinetic d).cyl_mono z hrρ hy))]
  filter_upwards [h1.ae_eq_of_integrable hα hρ (hf.integrable_indicator hT)] with z hz hzS
  rw [← hz hzS, indicator_of_mem (hST z hzS (by simp [mem_cylTwo, hρ]))]

/-- **The weak velocity gradient** of a function which is differentiable in the velocity. -/
theorem IsKineticSub.ae_eq_of_hasFDerivAt {U : Set (Phase d)} {f g c : Phase d → ℝ}
    {H S : Phase d → EuclideanSpace ℝ (Fin d)} {l : Phase d → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    (h : IsKineticSub U f H S g) (hU : IsOpen U) (hfc : f =ᵐ[volume.restrict U] c)
    (hl : ContinuousOn l U)
    (hc : ∀ z ∈ U, HasFDerivAt (fun w ↦ c (z.1, z.2.1, w)) (l z) z.2.2) :
    ∀ᵐ z ∂volume.restrict U, H z = (InnerProductSpace.toDual ℝ _).symm (l z) := by
  have h' := h.congr hfc
  set L := fun z ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (l z)
  have hL : ContinuousOn L U :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp_continuousOn hl
  have hi {K : Set (Phase d)} (hK : K ⊆ U) (hKc : IsCompact K) :
      IntegrableOn (fun z ↦ H z - L z) K := by
    have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hKc.measure_lt_top.ne
    exact ((h.memLp_grad K hK hKc).integrable one_le_two).sub
      ((hL.mono hK).integrableOn_compact hKc)
  refine (ae_restrict_iff' hU.measurableSet).2 ((hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((locallyIntegrableOn_iff hU.isLocallyClosed).2 fun K ↦ hi) fun φ h1 h2 h3 ↦ ?_).mono
      fun z hz hzU ↦ sub_eq_zero.1 (hz hzU))
  have h0 (z : Phase d) : z ∉ tsupport φ → φ z = 0 := image_eq_zero_of_notMem_tsupport
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [real_inner_comm, ← integral_inner (memLp_one_iff_integrable.1 (memLp_smul_of_support_left h2
    (memLp_one_iff_integrable.2 (hi h3 h2)) h1.continuous h0)) w]
  obtain ⟨i1, i2⟩ := h'.integrable_weakGrad ⟨h1, h2, h3⟩ w
  have i3 := integrable_mul_of_support h2 (h'.memLp _ h3 h2) h1.continuous h0
  have i4 := integrable_mul_of_integrableOn_support h2
    (((hl.clm_apply continuousOn_const).mono h3).integrableOn_compact h2 : IntegrableOn
      (fun z ↦ l z w) _) h1.continuous h0
  have e1 := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := (volume : Measure (Phase d))) (f := c) (f' := fun z ↦ l z w) (g := φ)
    (g' := fun z ↦ inner ℝ (vGrad φ z) w) (v := (0, 0, w)) (B := ContinuousLinearMap.mul ℝ ℝ)
    i4 i1 i3 (fun z hz ↦ by
      simpa [HasLineDerivAt, Prod.add_def] using (hc z (h3 hz)).hasLineDerivAt w) fun z _ ↦ by
        rw [inner_vGrad]
        exact (h1.differentiable (by simp) z).hasFDerivAt.hasLineDerivAt _
  have e2 := h'.weakGrad φ ⟨h1, h2, h3⟩ w
  simp only [ContinuousLinearMap.mul_apply', mul_comm (l _ w)] at e1 i4
  simp only [L, real_inner_comm _ w, real_inner_smul_left, inner_sub_left, mul_sub,
    InnerProductSpace.toDual_symm_apply, inner_zero_left]
  rw [integral_sub i2 i4]
  linarith

end EllipticRegularity.Kinetic

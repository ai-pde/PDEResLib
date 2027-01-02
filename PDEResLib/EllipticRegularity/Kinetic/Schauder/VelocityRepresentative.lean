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
  set N := X + M with hN
  have hN0 : 0 ≤ N := by positivity
  have hMN : C₁ * M ≤ C₁ * N := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hX) hC₁.le
  have h2 : (2 : ℝ) ^ α ≤ 2 ^ (1 + α) := by gcongr <;> linarith
  have h21 : (1 : ℝ) ≤ 2 ^ (1 + α) := Real.one_le_rpow one_le_two (by positivity)
  have hcl : ∀ z ∈ S, max |c z| (ρ * ‖l z‖) ≤ K * N := fun z hz ↦ by
    have h3 := h z hz ρ hρ le_rfl
    rw [div_self hρ.ne', Real.one_rpow, mul_one] at h3
    exact le_mul_add_of_eLpNorm_sub_le one_le_two hK.le hX hM (hcoeff z ρ (c z) (l z) hρ)
      (hf z hz) h3
  have hl := fun z hz ↦ (le_max_right _ _).trans (hcl z hz)
  have hc := fun z hz ↦ (le_max_left _ _).trans (hcl z hz)
  have hKN : 0 ≤ K * N := by positivity
  refine ⟨fun z hz ↦ (hl z hz).trans ?_, fun z hz r hr w hw ↦ ?_, fun z hz r hr w hw ↦ ?_⟩
  · nlinarith [mul_nonneg hC₁.le hN0]
  · refine (le_mul_rpow_of_near hα.le hρ one_half_pos (by positivity : 0 ≤ C₁ * N) hKN hr.le ?_
      fun hrρ ↦ (hcmp z hz r hr hrρ w hw).1.trans
        (mul_le_mul_of_nonneg_right hMN (by positivity))).trans ?_
    · linarith [mul_le_mul_of_nonneg_left (norm_sub_le (l w) (l z)) hρ.le, hl z hz, hl w hw.2]
    · rw [one_div_one_div]
      gcongr
      nlinarith
  · rcases le_or_gt r (1 / 2 * ρ) with hrρ | hrρ
    · refine (hcmp z hz r hr hrρ w hw).2.trans ?_
      exact mul_le_mul_of_nonneg_right (hMN.trans (by nlinarith)) (by positivity)
    · have hq : 1 ≤ 2 * (r / ρ) := by
        rw [← mul_div_assoc, one_le_div hρ]
        linarith
      have h3 : 2 * (r / ρ) ≤ 2 ^ (1 + α) * (r / ρ) ^ (1 + α) := by
        rw [← Real.mul_rpow zero_le_two (by positivity)]
        simpa using Real.rpow_le_rpow_of_exponent_le hq (by linarith : 1 ≤ 1 + α)
      have h4 : |l z (w.2.2 - z.2.2)| ≤ K * N * (r / ρ) := by
        calc |l z (w.2.2 - z.2.2)| ≤ ‖l z‖ * r := (l z).le_opNorm_of_le hw.1.2.2.le
          _ = ρ * ‖l z‖ * (r / ρ) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_right (hl z hz) (by positivity)
      have h5 := (abs_sub _ _).trans (add_le_add (abs_sub (c w) (c z)) h4)
      have h6 := mul_le_mul_of_nonneg_left hq hKN
      have h7 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 4 * (K * N))
      have h8 : 0 ≤ C₁ * N * (r / ρ) ^ (1 + α) := by positivity
      have h9 : 0 ≤ K * N * (r / ρ) := by positivity
      linarith [hc w hw.2, hc z hz]

/-- A Hölder bound on the two-sided cylinders gives continuity. -/
theorem continuousOn_of_cylTwo_le {F : Type*} [NormedAddCommGroup F] {g : Phase d → F}
    {S : Set (Phase d)} {α K : ℝ} (hα : 0 < α)
    (h : ∀ z ∈ S, ∀ r, 0 < r → ∀ w ∈ cylTwo z r ∩ S, ‖g w - g z‖ ≤ K * r ^ α) :
    ContinuousOn g S := fun z hz ↦ by
  have ht : Tendsto (fun r : ℝ ↦ K * r ^ α) (𝓝[>] 0) (𝓝 0) := by
    simpa [hα.ne'] using ((Real.continuousAt_rpow_const 0 α (.inr hα.le)).tendsto.const_mul
      K).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨r, hr, hr0⟩ := ((ht.eventually_lt_const hε).and self_mem_nhdsWithin).exists
  have hr0 : 0 < r := hr0
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ((isOpen_cylTwo z r).mem_nhds
    (by simp [mem_cylTwo, hr0]))] with w hw hwr
  rw [dist_eq_norm]
  exact (h z hz r hr0 w ⟨hwr, hw⟩).trans_lt hr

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
  have ht := (hz.add (ENNReal.Tendsto.const_mul (tendsto_ofReal_mul_rpow hid M ρ
    (by positivity : 0 < 1 + α)) (.inr hK))).add
      (ENNReal.tendsto_ofReal (hid.const_mul ‖l z‖))
  rw [mul_zero, mul_zero, ENNReal.ofReal_zero, add_zero, add_zero] at ht
  have h0 : ‖f z - c z‖ₑ ≤ 0 := by
    refine ge_of_tendsto ht ?_
    filter_upwards [Ioc_mem_nhdsGT hρ] with r ⟨hr, hrρ⟩
    have := CylinderGeometry.isProbabilityMeasure_avgMeasure (G := kinetic d) z hr
    have := CylinderGeometry.isProbabilityMeasure_avgMeasure (G := twoSidedKinetic d) z hr
    have hm : AEStronglyMeasurable (fun y ↦ f y - f z) ((kinetic d).avgMeasure z r) :=
      (hf.aestronglyMeasurable.restrict.sub aestronglyMeasurable_const).smul_measure _
    have h1 : eLpNorm (fun y ↦ f y - f z) 1 ((kinetic d).avgMeasure z r) =
        kineticAverage f z r := by
      rw [eLpNorm_one_eq_lintegral_eNorm hm, CylinderGeometry.avgMeasure,
        lintegral_smul_measure, kineticAverage, ENNReal.div_eq_inv_mul]
      rfl
    have h2 := (hKle (fun y ↦ f y - (c z + l z (y.2.2 - z.2.2))) z r hr).trans (mul_le_mul_right
      ((eLpNorm_le_eLpNorm_of_exponent_le one_le_two).trans (h z hzS r hr hrρ)) K)
    have h3 : eLpNorm (fun y : Phase d ↦ l z (y.2.2 - z.2.2)) 1 ((kinetic d).avgMeasure z r) ≤
        ENNReal.ofReal (‖l z‖ * r) :=
      CylinderGeometry.eLpNorm_avgMeasure_le_of_ae_bound hr
        (Continuous.aestronglyMeasurable (by fun_prop)) (ae_restrict_of_forall_mem
          (measurableSet_cyl _ _) fun y hy ↦ (l z).le_opNorm_of_le (mem_cyl.1 hy).2.2.2.le)
    have h4 : eLpNorm (fun _ : Phase d ↦ f z - c z) 1 ((kinetic d).avgMeasure z r) =
        ‖f z - c z‖ₑ := by
      simp [eLpNorm_const', measure_univ]
    rw [← h4, ← h1, show (fun _ : Phase d ↦ f z - c z) = ((fun y ↦ f y - (c z + l z
      (y.2.2 - z.2.2))) - fun y ↦ f y - f z) + fun y ↦ l z (y.2.2 - z.2.2) from
        funext fun y ↦ by simp only [Pi.add_apply, Pi.sub_apply]; ring]
    refine (eLpNorm_add_le le_rfl).trans (add_le_add ((eLpNorm_sub_le le_rfl).trans ?_) h3)
    rw [add_comm]
    exact add_le_add le_rfl h2
  exact sub_eq_zero.1 (eNorm_eq_zero.1 (nonpos_iff_eq_zero.1 h0))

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
  have hfK {K : Set (Phase d)} (hK : K ⊆ U) : f =ᵐ[volume.restrict K] c :=
    ae_restrict_of_ae_restrict_of_subset hK hfc
  have hw (w : EuclideanSpace ℝ (Fin d)) : ∀ᵐ z, z ∈ U → inner ℝ (H z) w - l z w = 0 := by
    have hlw : ContinuousOn (fun z ↦ l z w) U := hl.clm_apply continuousOn_const
    have hi {K : Set (Phase d)} (hK : K ⊆ U) (hKc : IsCompact K) :
        MemLp (fun z ↦ inner ℝ (H z) w) 2 (volume.restrict K) :=
      (h.memLp_grad K hK hKc).inner_const w
    refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((locallyIntegrableOn_iff hU.isLocallyClosed).2 fun K hK hKc ↦ ?_) fun φ h1 h2 h3 ↦ ?_
    · have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2
        hKc.measure_lt_top.ne
      exact ((hi hK hKc).integrable one_le_two).sub ((hlw.mono hK).integrableOn_compact hKc)
    have h0 {z : Phase d} (hz : z ∉ tsupport φ) : φ z = 0 := image_eq_zero_of_notMem_tsupport hz
    have hcK : MemLp c 2 (volume.restrict (tsupport φ)) := (h.memLp _ h3 h2).ae_eq (hfK h3)
    have i1 := integrable_mul_of_support h2 hcK (c := fun z ↦ inner ℝ (vGrad φ z) w) (by fun_prop)
      fun z hz ↦ by simp [vGrad_of_notMem_tsupport hz]
    have i2 := integrable_mul_of_support h2 hcK h1.continuous fun z hz ↦ h0 hz
    have i3 := integrable_mul_of_integrableOn_support h2 ((hlw.mono h3).integrableOn_compact h2)
      h1.continuous fun z hz ↦ h0 hz
    have i4 := integrable_mul_of_support h2 (hi h3 h2) h1.continuous fun z hz ↦ h0 hz
    have e1 := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (μ := (volume : Measure (Phase d))) (f := φ) (f' := fun z ↦ inner ℝ (vGrad φ z) w) (g := c)
      (g' := fun z ↦ l z w) (v := (0, 0, w)) (B := ContinuousLinearMap.mul ℝ ℝ)
      (by simpa [mul_comm] using i1) (by simpa [mul_comm] using i3) (by simpa [mul_comm] using i2)
      (fun z _ ↦ by
        rw [inner_vGrad]
        exact (h1.differentiable (by simp) z).hasFDerivAt.hasLineDerivAt _) fun z hz ↦ by
        have h4 := (hc z (h3 hz)).hasLineDerivAt w
        simpa [HasLineDerivAt, Prod.add_def] using h4
    have e2 := h.weakGrad φ ⟨h1, h2, h3⟩ w
    have e3 : ∫ z, f z * inner ℝ (vGrad φ z) w = ∫ z, inner ℝ (vGrad φ z) w * c z := by
      refine integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' (isClosed_tsupport φ).measurableSet).1 (hfK h3)] with z hz
      by_cases hzK : z ∈ tsupport φ
      · rw [hz hzK, mul_comm]
      · simp [vGrad_of_notMem_tsupport hzK]
    simp only [ContinuousLinearMap.mul_apply'] at e1
    rw [e3] at e2
    simp only [smul_eq_mul, mul_sub]
    rw [integral_sub (by simpa only [mul_comm] using i4) (by simpa only [mul_comm] using i3)]
    linarith
  rw [ae_restrict_iff' hU.measurableSet]
  filter_upwards [ae_all_iff.2 fun i : Fin d ↦ hw (EuclideanSpace.single i 1)] with z hz hzU
  refine PiLp.ext fun i ↦ ?_
  have h1 := sub_eq_zero.1 (hz i hzU)
  rw [← InnerProductSpace.toDual_symm_apply, EuclideanSpace.inner_single_right,
    EuclideanSpace.inner_single_right] at h1
  simpa using h1

end EllipticRegularity.Kinetic

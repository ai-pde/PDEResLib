import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.DeGiorgi.Energy
import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.Equation.Operations

/-!
# The energy estimate for truncations of parabolic subsolutions

For a weak subsolution `u` of `∂ₜu − ∇·(A ∇u) + b·∇u ≤ 0` and a spatial cutoff `η`, the truncation
`w = (u − k)₊` satisfies
`∫ η² w(t₂)² + lam ∫_{t₁}^{t₂} ∫ η² |∇w|² ≤ ∫ η² w(t₁)² + ∫_{t₁}^{t₂} ∫ C (|∇η|² + η²) w²`
for almost all times `t₁ ≤ t₂`.

## Main results

* `IsWeakSubsolution.exists_forall_energy_le`: the estimate, with values in `[0, ∞]`.

## References

* O. A. Ladyzhenskaya, V. A. Solonnikov, N. N. Ural'tseva, *Linear and Quasilinear Equations of
  Parabolic Type*, American Mathematical Society, 1968, Chapter III.
-/

open MeasureTheory TopologicalSpace Set Filter
open scoped Distributions ENNReal Topology ContDiff

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {T₀ T₁ : ℝ} {Ω : Opens E} {A : ℝ × E → E →L[ℝ] E}
  {b : ℝ × E → E} {u : ℝ × E → ℝ} {Du : ℝ × E → E →L[ℝ] ℝ} {lam Lam B : ℝ} {η : E → ℝ}

/-- The function `(y − k)₊² / 2` is convex, with derivative `(y − k)₊`. -/
theorem half_posPart_sq_add_le (k y y' : ℝ) :
    max (y - k) 0 ^ 2 / 2 + max (y - k) 0 * (y' - y) ≤ max (y' - k) 0 ^ 2 / 2 := by
  rcases le_total (y - k) 0 with h | h
  · rw [max_eq_right h]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_mul,
      add_zero]
    positivity
  · rw [max_eq_left h]
    have h1 := le_max_left (y' - k) 0
    nlinarith [sq_nonneg (max (y' - k) 0 - (y - k)), mul_le_mul_of_nonneg_left h1 h]

/-- The integral of a nonnegative integrable function as an integral with values in `[0, ∞]`. -/
private theorem ofReal_integral {X : Type*} [MeasurableSpace X] {ν : Measure X} {g : X → ℝ}
    (hg : Integrable g ν) (h0 : ∀ x, 0 ≤ g x) :
    ENNReal.ofReal (∫ x, g x ∂ν) = ∫⁻ x, ENNReal.ofReal (g x) ∂ν :=
  ofReal_integral_eq_lintegral_ofReal hg (.of_forall h0)

/-- The pointwise lower bound of the tested equation. -/
private theorem ae_tested_ge (hA : IsEllipticCoeff (timeCylinder T₀ T₁ Ω) lam Lam B A b)
    (hη : ContDiff ℝ ∞ η) (hη0 : ∀ x, 0 ≤ η x) (k : ℝ) :
    ∀ᵐ z ∂volume.restrict (timeCylinder T₀ T₁ Ω : Set (ℝ × E)),
      lam / 2 * (η z.2 ^ 2 * ‖{z | k < u z}.indicator Du z‖ ^ 2) -
        (4 * Lam ^ 2 / lam * ‖fderiv ℝ η z.2‖ ^ 2 + B ^ 2 / lam * η z.2 ^ 2) *
          max (u z - k) 0 ^ 2 ≤
      (η z.2 ^ 2 • {z | k < u z}.indicator Du z +
        max (u z - k) 0 • fderiv ℝ (fun x ↦ η x ^ 2) z.2) (A z (gradOf (Du z))) +
        Du z (b z) * (η z.2 ^ 2 * max (u z - k) 0) := by
  have hDψ (x : E) : fderiv ℝ (fun x ↦ η x ^ 2) x = (2 * η x) • fderiv ℝ η x := by
    simpa using fderiv_fun_pow 2 (hη.differentiable (by simp) x)
  filter_upwards [hA.lower, hA.upper, hA.drift_le] with z hl hU hBz
  rw [hDψ]
  by_cases hz : k < u z
  · have hDz : {z | k < u z}.indicator Du z = Du z := indicator_of_mem hz _
    set G := gradOf (Du z)
    have hn : ‖Du z‖ = ‖G‖ := (norm_gradOf _).symm
    have hP : lam * ‖G‖ ^ 2 ≤ Du z (A z G) := by
      rw [← inner_gradOf, real_inner_comm]
      exact hl G
    have hQ : -(‖fderiv ℝ η z.2‖ * (Lam * ‖G‖)) ≤ fderiv ℝ η z.2 (A z G) :=
      (abs_le.1 (((fderiv ℝ η z.2).le_opNorm _).trans (mul_le_mul_of_nonneg_left
        ((A z).le_of_opNorm_le hU G) (norm_nonneg _)))).1
    have hR : -(‖G‖ * B) ≤ Du z (b z) := by
      rw [← hn]
      exact (abs_le.1 (((Du z).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hBz (norm_nonneg _)))).1
    have := young_absorb hA.lam_pos (hη0 z.2) (le_max_right (u z - k) 0) hP hQ hR
    simpa [hDz, hn] using this
  · have hDz : {z | k < u z}.indicator Du z = 0 := indicator_of_notMem hz _
    have hwz : max (u z - k) 0 = 0 := max_eq_right (by linarith [not_lt.1 hz])
    simp [hDz, hwz]

/-- The three integrands of the energy estimate are integrable. -/
private theorem energy_integrable {w : ℝ × E → ℝ} {Dw : ℝ × E → E →L[ℝ] ℝ}
    (hw : MemL2H1 T₀ T₁ Ω w Dw) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (c₀ c₁ c₂ : ℝ) :
    IntegrableOn (fun z ↦ c₀ * (η z.2 ^ 2 * ‖Dw z‖ ^ 2)) (timeCylinder T₀ T₁ Ω) ∧
    IntegrableOn (fun z ↦ (c₁ * ‖fderiv ℝ η z.2‖ ^ 2 + c₂ * η z.2 ^ 2) * w z ^ 2)
      (timeCylinder T₀ T₁ Ω) ∧
    ∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), IntegrableOn (fun x ↦ η x ^ 2 * w (t, x) ^ 2) Ω := by
  have hw2 : IntegrableOn (fun z ↦ w z ^ 2) (timeCylinder T₀ T₁ Ω) := hw.memLp.integrable_sq
  have hDw2 : IntegrableOn (fun z ↦ ‖Dw z‖ ^ 2) (timeCylinder T₀ T₁ Ω) :=
    hw.memLp_deriv.norm.integrable_sq
  have hηD : Continuous fun x ↦ ‖fderiv ℝ η x‖ := (hη.continuous_fderiv (by simp)).norm
  have hc : Continuous fun x ↦ c₁ * ‖fderiv ℝ η x‖ ^ 2 + c₂ * η x ^ 2 :=
    ((hηD.pow 2).const_mul _).add ((hη.continuous.pow 2).const_mul _)
  have hcc : HasCompactSupport fun x ↦ c₁ * ‖fderiv ℝ η x‖ ^ 2 + c₂ * η x ^ 2 := by
    refine HasCompactSupport.intro hηc.isCompact fun x hx ↦ ?_
    have h1 : fderiv ℝ η x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
      hx (tsupport_fderiv_subset ℝ h)
    simp [h1, image_eq_zero_of_notMem_tsupport hx]
  have hη2 : Continuous fun x ↦ η x ^ 2 := hη.continuous.pow 2
  have hη2c : HasCompactSupport fun x ↦ η x ^ 2 := hηc.comp_left (g := fun y ↦ y ^ 2) (by simp)
  obtain ⟨M, hM⟩ := hη2c.exists_bound_of_continuous hη2
  obtain ⟨M', hM'⟩ := hcc.exists_bound_of_continuous hc
  refine ⟨Integrable.const_mul (Integrable.bdd_mul hDw2 (hη2.comp
    continuous_snd).aestronglyMeasurable (.of_forall fun z ↦ hM z.2)) c₀,
    Integrable.bdd_mul hw2 (hc.comp continuous_snd).aestronglyMeasurable
      (.of_forall fun z ↦ hM' z.2), ?_⟩
  rw [IntegrableOn, restrict_timeCylinder] at hw2
  filter_upwards [hw2.prod_right_ae] with t ht
  exact Integrable.bdd_mul ht hη2.aestronglyMeasurable (.of_forall hM)

/-- The lower bound of the tested equation, integrated over a subset of the cylinder. -/
private theorem two_mul_integral_tested_ge
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ Ω) lam Lam B A b) (hη : ContDiff ℝ ∞ η)
    (hη0 : ∀ x, 0 ≤ η x) (k : ℝ) {s : Set (ℝ × E)} (hs : s ⊆ timeCylinder T₀ T₁ Ω)
    (h1 : IntegrableOn (fun z ↦ lam * (η z.2 ^ 2 * ‖{z | k < u z}.indicator Du z‖ ^ 2)) s)
    (h2 : IntegrableOn (fun z ↦ (8 * Lam ^ 2 / lam * ‖fderiv ℝ η z.2‖ ^ 2 +
      2 * B ^ 2 / lam * η z.2 ^ 2) * max (u z - k) 0 ^ 2) s)
    (h3 : IntegrableOn (fun z ↦ (η z.2 ^ 2 • {z | k < u z}.indicator Du z +
      max (u z - k) 0 • fderiv ℝ (fun x ↦ η x ^ 2) z.2) (A z (gradOf (Du z))) +
        Du z (b z) * (η z.2 ^ 2 * max (u z - k) 0)) s) :
    (∫ z in s, lam * (η z.2 ^ 2 * ‖{z | k < u z}.indicator Du z‖ ^ 2)) -
      ∫ z in s, (8 * Lam ^ 2 / lam * ‖fderiv ℝ η z.2‖ ^ 2 + 2 * B ^ 2 / lam * η z.2 ^ 2) *
        max (u z - k) 0 ^ 2 ≤
      2 * ∫ z in s, ((η z.2 ^ 2 • {z | k < u z}.indicator Du z +
        max (u z - k) 0 • fderiv ℝ (fun x ↦ η x ^ 2) z.2) (A z (gradOf (Du z))) +
          Du z (b z) * (η z.2 ^ 2 * max (u z - k) 0)) := by
  rw [← integral_sub h1 h2, ← integral_const_mul]
  refine integral_mono_ae (h1.sub h2) (h3.const_mul 2) ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hs
    (ae_tested_ge (u := u) (Du := Du) hA hη hη0 k)] with z hz
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hz zero_le_two)
  ring

/-- The tested equation between two times, for the truncations. -/
private theorem exists_forall_slice_sq_le (h : IsWeakSubsolution T₀ T₁ Ω A b 0 0 u Du)
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ Ω) lam Lam B A b)
    (hQ : volume (timeCylinder T₀ T₁ Ω : Set (ℝ × E)) ≠ ⊤) (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (hηΩ : tsupport η ⊆ Ω) (k : ℝ) :
    IntegrableOn (fun z ↦ ((η z.2 ^ 2 • {z | k < u z}.indicator Du z +
        max (u z - k) 0 • fderiv ℝ (fun x ↦ η x ^ 2) z.2) (A z (gradOf (Du z))) +
          Du z (b z) * (η z.2 ^ 2 * max (u z - k) 0))) (timeCylinder T₀ T₁ Ω) ∧
    ∃ S : Set ℝ, (∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), t ∈ S) ∧ S ⊆ Ioo T₀ T₁ ∧
      ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≤ t₂ → (∫ x in Ω, η x ^ 2 * (max (u (t₂, x) - k) 0 ^ 2 / 2)) +
        ∫ z in Ioc t₁ t₂ ×ˢ (Ω : Set E), ((η z.2 ^ 2 • {z | k < u z}.indicator Du z +
        max (u z - k) 0 • fderiv ℝ (fun x ↦ η x ^ 2) z.2) (A z (gradOf (Du z))) +
          Du z (b z) * (η z.2 ^ 2 * max (u z - k) 0)) ≤
        ∫ x in Ω, η x ^ 2 * (max (u (t₁, x) - k) 0 ^ 2 / 2) := by
  have hw := h.1.posPart_sub_const hQ k
  have hs : Function.support (fun x ↦ η x ^ 2) ⊆ Function.support η := fun x hx hx0 ↦
    hx (by simp [hx0])
  have hw2 : IntegrableOn (fun z ↦ max (u z - k) 0 ^ 2) (timeCylinder T₀ T₁ Ω) :=
    hw.memLp.integrable_sq
  exact exists_forall_slice_le (H := fun y ↦ max (y - k) 0 ^ 2 / 2)
    (P := fun z ↦ Du z (b z)) (R := fun z ↦ A z (gradOf (Du z)))
    (w := fun z ↦ max (u z - k) 0) (Dw := {z | k < u z}.indicator Du) (ζ := fun x ↦ η x ^ 2)
    h.1.memLp (h.1.memLp_drift hA) (h.1.memLp_flux hA) h.integral_tested_le hw
    (fun z ↦ le_max_right _ _) (fun z y ↦ half_posPart_sq_add_le k (u z) y) (hw2.div_const 2)
    (hη.pow 2) (hηc.mono hs) ((closure_mono hs).trans hηΩ) fun x ↦ sq_nonneg _

/-- **The energy estimate** for the truncations of a weak subsolution, between almost all pairs of
times. The exceptional set of times depends on the level `k` and the cutoff `η`. -/
theorem IsWeakSubsolution.exists_forall_energy_le (h : IsWeakSubsolution T₀ T₁ Ω A b 0 0 u Du)
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ Ω) lam Lam B A b)
    (hQ : volume (timeCylinder T₀ T₁ Ω : Set (ℝ × E)) ≠ ⊤) (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (hηΩ : tsupport η ⊆ Ω) (hη0 : ∀ x, 0 ≤ η x) (k : ℝ) :
    ∃ S : Set ℝ, (∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), t ∈ S) ∧ S ⊆ Ioo T₀ T₁ ∧
      ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≤ t₂ →
        (∫⁻ x in Ω, ENNReal.ofReal (η x ^ 2 * max (u (t₂, x) - k) 0 ^ 2)) +
          ∫⁻ z in Ioc t₁ t₂ ×ˢ (Ω : Set E),
            ENNReal.ofReal (lam * (η z.2 ^ 2 * ‖{z | k < u z}.indicator Du z‖ ^ 2)) ≤
        (∫⁻ x in Ω, ENNReal.ofReal (η x ^ 2 * max (u (t₁, x) - k) 0 ^ 2)) +
          ∫⁻ z in Ioc t₁ t₂ ×ˢ (Ω : Set E),
            ENNReal.ofReal ((8 * Lam ^ 2 / lam * ‖fderiv ℝ η z.2‖ ^ 2 +
              2 * B ^ 2 / lam * η z.2 ^ 2) * max (u z - k) 0 ^ 2) := by
  have hlam := hA.lam_pos
  have hw := h.1.posPart_sub_const hQ k
  obtain ⟨hK, S, hS, hST, hle⟩ := exists_forall_slice_sq_le h hA hQ hη hηc hηΩ k
  obtain ⟨i1, i2, hslice⟩ := energy_integrable hw hη hηc lam (8 * Lam ^ 2 / lam)
    (2 * B ^ 2 / lam)
  set S' : Set ℝ := {t | IntegrableOn (fun x ↦ η x ^ 2 * max (u (t, x) - k) 0 ^ 2) Ω}
  have hS' : ∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), t ∈ S ∩ S' := by
    filter_upwards [hS, hslice] with t h1 h2
    exact ⟨h1, h2⟩
  refine ⟨S ∩ S', hS', inter_subset_left.trans hST, ?_⟩
  rintro t₁ ⟨h1, j1⟩ t₂ ⟨h2, j2⟩ h12
  have hsub : Ioc t₁ t₂ ×ˢ (Ω : Set E) ⊆ timeCylinder T₀ T₁ Ω := prod_mono (fun t ht ↦
    ⟨(hST h1).1.trans ht.1, ht.2.trans_lt (hST h2).2⟩) Subset.rfl
  have k1 := i1.mono_set hsub
  have k2 := i2.mono_set hsub
  have hmain := hle t₁ h1 t₂ h2 h12
  have hlow := two_mul_integral_tested_ge hA hη hη0 k hsub k1 k2 (hK.mono_set hsub)
  have e (t : ℝ) : ∫ x in Ω, η x ^ 2 * (max (u (t, x) - k) 0 ^ 2 / 2) =
      (∫ x in Ω, η x ^ 2 * max (u (t, x) - k) 0 ^ 2) / 2 := by
    rw [← integral_div]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    ring
  rw [e, e] at hmain
  have hreal : (∫ x in Ω, η x ^ 2 * max (u (t₂, x) - k) 0 ^ 2) +
      ∫ z in Ioc t₁ t₂ ×ˢ (Ω : Set E), lam * (η z.2 ^ 2 * ‖{z | k < u z}.indicator Du z‖ ^ 2) ≤
      (∫ x in Ω, η x ^ 2 * max (u (t₁, x) - k) 0 ^ 2) + ∫ z in Ioc t₁ t₂ ×ˢ (Ω : Set E),
        (8 * Lam ^ 2 / lam * ‖fderiv ℝ η z.2‖ ^ 2 + 2 * B ^ 2 / lam * η z.2 ^ 2) *
        max (u z - k) 0 ^ 2 := by
    linarith
  have p1 (t : ℝ) (x : E) : 0 ≤ η x ^ 2 * max (u (t, x) - k) 0 ^ 2 := by positivity
  have p2 (z : ℝ × E) : 0 ≤ lam * (η z.2 ^ 2 * ‖{z | k < u z}.indicator Du z‖ ^ 2) := by positivity
  have p3 (z : ℝ × E) : 0 ≤ (8 * Lam ^ 2 / lam * ‖fderiv ℝ η z.2‖ ^ 2 +
      2 * B ^ 2 / lam * η z.2 ^ 2) * max (u z - k) 0 ^ 2 := by positivity
  have := ENNReal.ofReal_le_ofReal hreal
  rwa [ENNReal.ofReal_add (integral_nonneg (p1 t₂)) (integral_nonneg p2),
    ENNReal.ofReal_add (integral_nonneg (p1 t₁)) (integral_nonneg p3), ofReal_integral j2 (p1 t₂),
    ofReal_integral j1 (p1 t₁), ofReal_integral k1 p2, ofReal_integral k2 p3] at this

end EllipticRegularity.Parabolic

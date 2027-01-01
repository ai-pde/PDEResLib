import PDEResLib.EllipticRegularity.Parabolic.Schauder.FirstOrder
import PDEResLib.EllipticRegularity.Parabolic.SobolevRegularity.CylinderComparison
import PDEResLib.EllipticRegularity.Parabolic.SobolevRegularity.GradientComparison

/-!
# Integrability of the gradients of solutions of parabolic equations

Let `u` be a weak solution of `∂ₜu − ∇·(A ∇u) + b·∇u = f − ∇·F`, where `A` is close to a constant
matrix or continuous. If `f` and `F` are in `L^p`, `2 < p < ∞`, then so is `∇u`. The estimates hold
on backward cylinders up to the final time.

## Main results

* `exists_lintegral_gradient_rpow_le`: the higher integrability for systems of data which may
  contain small multiples of the gradients.
* `exists_eLpNorm_deriv_le_of_isWeakSolution`: the interior `L^p` estimate of the gradient.
* `IsWeakSolution.memLp_deriv_of_continuousOn`: the `L^p` regularity for continuous coefficients.

## References

* E. Acerbi, G. Mingione, *Gradient estimates for a class of parabolic systems*, Duke Math. J. 136
  (2007).
-/

open MeasureTheory TopologicalSpace Set Metric Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib CylinderGeometry

variable {d : ℕ+}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

/-- Integrability on the open cylinder as integrability on the backward cylinder. -/
theorem MemL2H1.memLp_cylinder {z : ℝ × 𝔼 d} {R : ℝ} {u : ℝ × (𝔼 d) → ℝ}
    {Du : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] ℝ} (h : MemL2H1 (z.1 - R ^ 2) z.1 (openBall z.2 R) u Du) :
    MemLp u 2 (volume.restrict (cylinder z R)) ∧ MemLp Du 2 (volume.restrict (cylinder z R)) := by
  rw [restrict_cylinder]
  exact ⟨h.memLp, h.memLp_deriv⟩

/-- **Higher integrability of gradients.** Let `wᵢ` solve `∂ₜwᵢ − ∇·(A₀ ∇wᵢ) = fᵢ − ∇·Fᵢ` in
`Q_{2R}(Z)`, and let `Φ = ∑ |∇wᵢ|²`. If `∑ (|Fᵢ|² + R² |fᵢ|²) ≤ δ Φ + G` with a small `δ`, then
`∫_{Q_R} Φ^s ≤ C (|Q_{2R}| (⨍_{Q_{2R}} Φ)^s + ∫_{Q_{2R}} G^s)`. -/
theorem exists_lintegral_gradient_rpow_le (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) {s : ℝ}
    (hs : 1 < s) :
    ∃ δ C : ℝ≥0, 0 < δ ∧ ∀ {ι : Type*} [Fintype ι] (A₀ : (𝔼 d) →L[ℝ] 𝔼 d),
      (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ) → ‖A₀‖ ≤ Lam → ∀ (Z : ℝ × 𝔼 d) (R : ℝ)
      (F : ι → ℝ × (𝔼 d) → 𝔼 d) (f w : ι → ℝ × (𝔼 d) → ℝ)
      (Dw : ι → ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] ℝ) (G : ℝ × (𝔼 d) → ℝ≥0∞), 0 < R →
      (∀ i, IsWeakSolution (Z.1 - (2 * R) ^ 2) Z.1 (openBall Z.2 (2 * R)) (fun _ ↦ A₀) 0 (f i) (F i)
        (w i) (Dw i)) →
      (∀ i, MemLp (f i) 2 (volume.restrict (cylinder Z (2 * R)))) →
      (∀ i, MemLp (F i) 2 (volume.restrict (cylinder Z (2 * R)))) →
      AEMeasurable G (volume.restrict (cylinder Z (2 * R))) →
      (∀ᵐ y ∂volume.restrict (cylinder Z (2 * R)),
        ∑ i, (‖F i y‖ₑ ^ 2 + ENNReal.ofReal R ^ 2 * ‖f i y‖ₑ ^ 2) ≤
          δ * ∑ i, ‖Dw i y‖ₑ ^ 2 + G y) →
      ∫⁻ y in cylinder Z R, (∑ i, ‖Dw i y‖ₑ ^ 2) ^ s ≤
        C * (volume (cylinder Z (2 * R)) * ((volume (cylinder Z (2 * R)))⁻¹ *
          ∫⁻ y in cylinder Z (2 * R), ∑ i, ‖Dw i y‖ₑ ^ 2) ^ s +
            ∫⁻ y in cylinder Z (2 * R), G y ^ s) := by
  obtain ⟨C₀, hC₀, hcomp⟩ := exists_gradient_comparison d hlam Lam
  obtain ⟨δ, C, hδ, hmain⟩ := exists_lintegral_sum_rpow_le_of_cylinder_comparison d hC₀ hs
  refine ⟨δ, C, hδ, fun {ι} _ A₀ hlow hup Z R F f w Dw G hR hw hf hF hG hdata ↦ ?_⟩
  have hLp := fun i ↦ (hw i).1.memLp_cylinder.2
  refine hmain (fun i y ↦ ‖Dw i y‖ₑ ^ 2)
    (fun i y ↦ ‖F i y‖ₑ ^ 2 + ENNReal.ofReal R ^ 2 * ‖f i y‖ₑ ^ 2) G Z R hR
    (fun i ↦ (hLp i).aestronglyMeasurable.eNorm.pow_const 2)
    (fun i ↦ ((hF i).aestronglyMeasurable.eNorm.pow_const 2).add
      (((hf i).aestronglyMeasurable.eNorm.pow_const 2).const_mul _)) hG (fun i ↦ ?_) hdata
    fun i z r hr hrR h0 h1 hball ↦ ?_
  · exact ((eLpNorm_two_sq_eq_lintegral (hLp i).aestronglyMeasurable).symm.trans_lt
      (ENNReal.pow_lt_top (hLp i).eLpNorm_lt_top)).ne
  have hres : volume.restrict (cylinder z (2 * r)) ≤ volume.restrict (cylinder Z (2 * R)) := by
    rw [restrict_cylinder Z]
    exact restrict_cylinder_le h0 h1 hball
  obtain ⟨W, hWm, hW1, hW2⟩ := hcomp A₀ hlow hup z r (F i) (f i) (w i) (Dw i) hr
    ((hw i).mono h0 h1 hball) ((hf i).mono_measure hres) ((hF i).mono_measure hres)
  refine ⟨W, hWm, ?_, hW2.trans ?_⟩
  · filter_upwards [hW1] with y hy
    refine hy.trans ?_
    gcongr
  · gcongr

/-- **Interior `L^p` estimate of the gradient**, `2 < p < ∞`. Let `u` be a weak solution of
`∂ₜu − ∇·(A ∇u) + b·∇u = f − ∇·F` in `Q_{2R}(Z)`. If `|A − A₀| ≤ ω₀` for a constant matrix `A₀` and
`R |b| ≤ ω₀`, then
`(⨍_{Q_R} |∇u|^p)^{1/p} ≤ C ((⨍_{Q_{2R}} |∇u|²)^{1/2} + (⨍_{Q_{2R}} |F|^p)^{1/p} +
R (⨍_{Q_{2R}} |f|^p)^{1/p})`. -/
theorem exists_eLpNorm_deriv_le_of_isWeakSolution (d : ℕ+) {lam : ℝ} (hlam : 0 < lam)
    (Lam : ℝ) {p : ℝ≥0} (hp : 2 < p) :
    ∃ ω₀ C : ℝ, 0 < ω₀ ∧ 0 < C ∧ ∀ (Z : ℝ × 𝔼 d) (R : ℝ) (A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d)
      (A₀ : (𝔼 d) →L[ℝ] 𝔼 d) (b F : ℝ × (𝔼 d) → 𝔼 d) (f u : ℝ × (𝔼 d) → ℝ)
      (Du : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] ℝ) (B : ℝ), 0 < R →
      IsWeakSolution (Z.1 - (2 * R) ^ 2) Z.1 (openBall Z.2 (2 * R)) A b f F u Du →
      IsEllipticCoeff (timeCylinder (Z.1 - (2 * R) ^ 2) Z.1 (openBall Z.2 (2 * R))) lam Lam B A b →
      (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ) → ‖A₀‖ ≤ Lam →
      (∀ᵐ y ∂volume.restrict (cylinder Z (2 * R)), ‖A y - A₀‖ ≤ ω₀) → B * R ≤ ω₀ →
      MemLp f 2 (volume.restrict (cylinder Z (2 * R))) →
      MemLp F 2 (volume.restrict (cylinder Z (2 * R))) →
      eLpNorm Du p ((parabolic d).avgMeasure Z R) ≤ ENNReal.ofReal C *
        (eLpNorm Du 2 ((parabolic d).avgMeasure Z (2 * R)) +
          eLpNorm F p ((parabolic d).avgMeasure Z (2 * R)) +
          ENNReal.ofReal R * eLpNorm f p ((parabolic d).avgMeasure Z (2 * R))) := by
  have hp' : (2 : ℝ) < p := by exact_mod_cast hp
  have hs1 : (1 : ℝ) < p / 2 := by linarith
  obtain ⟨δ, C₀, hδ, hmain⟩ := exists_lintegral_gradient_rpow_le d hlam Lam hs1
  obtain ⟨K, hK, hnorm⟩ := exists_eLpNorm_le_of_lintegral_rpow_le_data (parabolic d) hp C₀
  obtain ⟨ω₀, hω0, hωδ⟩ := exists_mul_ofReal_sq_eq (c := 4) (by norm_num) hδ one_pos
  rw [one_mul, ENNReal.coe_ofNat] at hωδ
  refine ⟨ω₀, K, hω0, hK, fun Z R A A₀ b F f u Du B hR hu hA hlow hup hω hBR hf hF ↦ ?_⟩
  have hA₀ := isEllipticCoeff_const hlam hlow hup
    (timeCylinder (Z.1 - (2 * R) ^ 2) Z.1 (openBall Z.2 (2 * R)))
  have hfr := hu.change_coeff hA hA₀ (by rwa [← restrict_cylinder]) (by rwa [← restrict_cylinder])
  have mdr := hu.1.memLp_drift hA
  have mfl := (hu.1.memLp_flux hA).sub (hu.1.memLp_flux hA₀)
  have hB := hA.drift_le
  rw [← restrict_cylinder] at mdr mfl hB
  have mF := hF.aestronglyMeasurable
  have mf := hf.aestronglyMeasurable
  have mf' : MemLp (fun y ↦ f y - Du y (b y - (0 : ℝ × (𝔼 d) → 𝔼 d) y)) 2
      (volume.restrict (cylinder Z (2 * R))) := by
    have h1 := hf.sub mdr
    simp only [Pi.zero_apply, sub_zero]
    exact h1
  have h1 := hmain (ι := Unit) A₀ hlow hup Z R
    (fun _ y ↦ F y - (A y - A₀) (gradOf (Du y)))
    (fun _ y ↦ f y - Du y (b y - (0 : ℝ × (𝔼 d) → 𝔼 d) y)) (fun _ ↦ u) (fun _ ↦ Du)
    (fun x ↦ 2 * ‖F x‖ₑ ^ 2 + 2 * (ENNReal.ofReal R * ‖f x‖ₑ) ^ 2) hR
    (fun _ ↦ hfr) (fun _ ↦ mf') (fun _ ↦ hF.sub mfl)
    (((mF.eNorm.pow_const 2).const_mul 2).add (((mf.eNorm.const_mul _).pow_const 2).const_mul 2)) ?_
  · simp only [Finset.univ_unique, Finset.sum_singleton] at h1
    exact hnorm Z R R Du F f hR hR.le hu.1.memLp_cylinder.2.aestronglyMeasurable mF mf h1
  · filter_upwards [hω, hB] with y hy1 hy2
    simp only [Finset.univ_unique, Finset.sum_singleton, Pi.zero_apply, sub_zero]
    rw [← hωδ]
    refine enorm_sq_add_le_of_perturbation ?_ ?_
    · rw [sub_sub_cancel_left, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hω0.le, norm_neg,
        ← norm_gradOf (Du y)]
      exact ENNReal.ofReal_le_ofReal ((A y - A₀).le_of_opNorm_le hy1 _)
    · rw [sub_sub_cancel_left, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hω0.le,
        ← ENNReal.ofReal_mul hR.le, norm_neg]
      refine ENNReal.ofReal_le_ofReal ?_
      calc R * ‖Du y (b y)‖ ≤ R * (‖Du y‖ * B) := by gcongr; exact (Du y).le_opNorm_of_le hy2
        _ = B * R * ‖Du y‖ := by ring
        _ ≤ _ := by gcongr

/-- **Backward cylinders at the points of a cylinder which contains its final time.** For small `R`
the backward cylinder of radius `R` with a slightly later vertex is a neighborhood of `z` in
`(T₀, T₁] × Ω`, and the concentric cylinder of radius `M R` is contained in a given neighborhood. -/
theorem eventually_cylinder_nhds {T₀ T₁ M : ℝ} {Ω : Opens (𝔼 d)} (hM : 1 ≤ M) {z : ℝ × 𝔼 d}
    (hz : z ∈ Ioc T₀ T₁ ×ˢ (Ω : Set (𝔼 d))) {V : Set (ℝ × 𝔼 d)}
    (hV : V ∈ 𝓝[Ioc T₀ T₁ ×ˢ (Ω : Set (𝔼 d))] z) :
    ∀ᶠ R in 𝓝[>] (0 : ℝ), T₀ ≤ (pastVertex T₁ z (R / 2)).1 - (M * R) ^ 2 ∧
      (pastVertex T₁ z (R / 2)).1 ≤ T₁ ∧ ball z.2 (M * R) ⊆ Ω ∧
      cylinder (pastVertex T₁ z (R / 2)) (M * R) ⊆ V ∧ z ∈ cylinder (pastVertex T₁ z (R / 2)) R ∧
      cylinder (pastVertex T₁ z (R / 2)) R ∈ 𝓝[Ioc T₀ T₁ ×ˢ (Ω : Set (𝔼 d))] z := by
  obtain ⟨O, hO, hzO, hOV⟩ := mem_nhdsWithin.1 hV
  obtain ⟨δ, hδ, -, hδO⟩ := (eventually_parabolicBall_subset hO hzO).exists
  obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.1 Ω.isOpen z.2 hz.2
  have hM0 : 0 < M := one_pos.trans_le hM
  have e1 : ∀ᶠ R in 𝓝[>] (0 : ℝ), (M * R) ^ 2 < z.1 - T₀ := by
    have h1 : Tendsto (fun R : ℝ ↦ (M * R) ^ 2) (𝓝 0) (𝓝 ((M * 0) ^ 2)) :=
      (by fun_prop : Continuous fun R : ℝ ↦ (M * R) ^ 2).tendsto 0
    rw [mul_zero, zero_pow two_ne_zero] at h1
    exact nhdsWithin_le_nhds (h1.eventually_lt_const (sub_pos.2 hz.1.1))
  have e2 : ∀ᶠ R in 𝓝[>] (0 : ℝ), M * R < min δ ε := by
    have h1 : Tendsto (fun R : ℝ ↦ M * R) (𝓝 0) (𝓝 (M * 0)) :=
      (continuous_const_mul M).tendsto 0
    rw [mul_zero] at h1
    exact nhdsWithin_le_nhds (h1.eventually_lt_const (lt_min hδ hε))
  filter_upwards [e1, e2, self_mem_nhdsWithin] with R h1 h2 hR
  have hR : 0 < R := hR
  have hv := pastVertex_fst_mem hz.1.2 (R / 2)
  have hv2 : (pastVertex T₁ z (R / 2)).1 ≤ z.1 + (R / 2) ^ 2 := min_le_left _ _
  have hvT : (pastVertex T₁ z (R / 2)).1 ≤ T₁ := min_le_right _ _
  have hδ2 : M * R < δ := h2.trans_le (min_le_left _ _)
  have hRM : R ≤ M * R := le_mul_of_one_le_left hR.le hM
  have hΩ : ball z.2 (M * R) ⊆ Ω := (ball_subset_ball (h2.le.trans (min_le_right _ _))).trans hεΩ
  refine ⟨by linarith [hv.1], hvT, hΩ, fun y hy ↦ hOV ⟨hδO ⟨⟨?_, ?_⟩, ?_⟩, ⟨?_, ?_⟩, hΩ hy.2⟩, ?_,
    ?_⟩
  · have h3 : (M * R) ^ 2 ≤ δ ^ 2 := by gcongr
    linarith [hy.1.1, hv.1]
  · have h3 : (R / 2) ^ 2 < δ ^ 2 := by
      gcongr
      linarith
    linarith [hy.1.2]
  · exact ball_subset_ball hδ2.le hy.2
  · linarith [hy.1.1, hv.1]
  · exact hy.1.2.trans hvT
  · exact ⟨⟨by nlinarith, hv.1⟩, mem_ball_self hR⟩
  · refine mem_nhdsWithin.2 ⟨parabolicBall z (R / 2), isOpen_parabolicBall z _,
      mem_parabolicBall_self z (by positivity), fun y hy ↦ ⟨⟨?_, ?_⟩, ?_⟩⟩
    · nlinarith [hy.1.1.1]
    · exact le_min hy.1.1.2.le hy.2.1.2
    · exact ball_subset_ball (by linarith) hy.1.2

/-- Continuous coefficients satisfy the ellipticity bounds at every point of `(T₀, T₁] × Ω`. -/
theorem IsEllipticCoeff.of_continuousOn {T₀ T₁ lam Lam B : ℝ} {Ω : Opens (𝔼 d)}
    {A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d} {b : ℝ × (𝔼 d) → 𝔼 d}
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ Ω) lam Lam B A b)
    (hc : ContinuousOn A (Ioc T₀ T₁ ×ˢ (Ω : Set (𝔼 d)))) {z : ℝ × 𝔼 d}
    (hz : z ∈ Ioc T₀ T₁ ×ˢ (Ω : Set (𝔼 d))) :
    (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A z ξ) ξ) ∧ ‖A z‖ ≤ Lam := by
  obtain ⟨R, h0, h1, h2, h3, h4, -⟩ :=
    (eventually_cylinder_nhds le_rfl hz self_mem_nhdsWithin).exists
  rw [one_mul] at h0 h2 h3
  exact IsEllipticCoeff.of_continuousOn_cylinder (hA.mono (timeCylinder_mono h0 h1 h2)) (hc.mono h3)
    h4

/-- **`L^p` regularity of the gradient for continuous coefficients**, `2 < p < ∞`. Let `u` be a weak
solution of `∂ₜu − ∇·(A ∇u) + b·∇u = f − ∇·F` in `(T₀, T₁) × Ω`, where `A` is elliptic and
continuous on `(T₀, T₁] × Ω`, `b` is bounded, and `f, F ∈ L^p`. Then `∇u ∈ L^p(K)` for every compact
subset `K` of `(T₀, T₁] × Ω`. -/
theorem IsWeakSolution.memLp_deriv_of_continuousOn {T₀ T₁ lam Lam B : ℝ} {Ω : Opens (𝔼 d)}
    {A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d} {b F : ℝ × (𝔼 d) → 𝔼 d} {f u : ℝ × (𝔼 d) → ℝ}
    {Du : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] ℝ} {p : ℝ≥0} (hp : 2 < p)
    (hu : IsWeakSolution T₀ T₁ Ω A b f F u Du)
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ Ω) lam Lam B A b)
    (hc : ContinuousOn A (Ioc T₀ T₁ ×ˢ (Ω : Set (𝔼 d))))
    (hf : MemLp f p (volume.restrict (timeCylinder T₀ T₁ Ω)))
    (hF : MemLp F p (volume.restrict (timeCylinder T₀ T₁ Ω))) {K : Set (ℝ × 𝔼 d)}
    (hK : IsCompact K) (hKΩ : K ⊆ Ioc T₀ T₁ ×ˢ (Ω : Set (𝔼 d))) :
    MemLp Du p (volume.restrict K) := by
  obtain ⟨ω₀, C, hω₀, hC, hmain⟩ := exists_eLpNorm_deriv_le_of_isWeakSolution d hA.lam_pos Lam hp
  refine memLp_restrict_of_isCompact hK fun z hz ↦ ?_
  obtain ⟨hlow, hup⟩ := hA.of_continuousOn hc (hKΩ hz)
  have hV : {y | ‖A y - A z‖ < ω₀} ∈ 𝓝[Ioc T₀ T₁ ×ˢ (Ω : Set (𝔼 d))] z :=
    ((hc z (hKΩ hz)).sub continuousWithinAt_const).norm.eventually_lt_const (by simpa using hω₀)
  have hBR : ∀ᶠ R in 𝓝[>] (0 : ℝ), B * R < ω₀ := by
    have h1 : Tendsto (fun R : ℝ ↦ B * R) (𝓝 0) (𝓝 (B * 0)) :=
      (continuous_const_mul B).tendsto 0
    rw [mul_zero] at h1
    exact nhdsWithin_le_nhds (h1.eventually_lt_const hω₀)
  obtain ⟨R, ⟨h0, h1, h2, h3, -, h5⟩, hR1, hR⟩ :=
    ((eventually_cylinder_nhds one_le_two (hKΩ hz) hV).and (hBR.and self_mem_nhdsWithin)).exists
  have hR : 0 < R := hR
  have h2R : 0 < 2 * R := by positivity
  set v := pastVertex T₁ z (R / 2) with hv
  have hres : volume.restrict (cylinder v (2 * R)) ≤ volume.restrict (timeCylinder T₀ T₁ Ω) :=
    restrict_cylinder_le h0 h1 h2
  have hfin : IsFiniteMeasure (volume.restrict (cylinder v (2 * R))) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (volume_cylinder_ne_zero_and_ne_top v h2R).2.lt_top⟩
  have hp2 : (2 : ℝ≥0∞) ≤ p := by exact_mod_cast hp.le
  have hf' := hf.mono_measure hres
  have hF' := hF.mono_measure hres
  have hu' := hu.mono h0 h1 (show openBall z.2 (2 * R) ≤ Ω from h2)
  have key := hmain v R A (A z) b F f u Du B hR hu' (hA.mono (timeCylinder_mono h0 h1 h2)) hlow hup
    ((ae_restrict_iff' (measurableSet_cylinder _ _)).2 (ae_of_all _ fun y hy ↦ (h3 hy).le)) hR1.le
    (hf'.mono_exponent hp2) (hF'.mono_exponent hp2)
  refine ⟨cylinder v R, nhdsWithin_mono _ hKΩ h5, ?_⟩
  refine memLp_restrict_of_eLpNorm_avgMeasure_lt_top (G := parabolic d) (two_pos.trans hp).ne' hR
    (key.trans_lt ?_) (ae_eq_refl _)
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2
    ⟨ENNReal.add_lt_top.2
      ⟨((memLp_avgMeasure_iff (G := parabolic d) h2R).2 hu'.1.memLp_cylinder.2).eLpNorm_lt_top,
        ((memLp_avgMeasure_iff (G := parabolic d) h2R).2 hF').eLpNorm_lt_top⟩,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        ((memLp_avgMeasure_iff (G := parabolic d) h2R).2 hf').eLpNorm_lt_top⟩)

end EllipticRegularity.Parabolic

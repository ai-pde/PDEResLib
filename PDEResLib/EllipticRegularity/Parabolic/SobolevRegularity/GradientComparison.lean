import PDEResLib.EllipticRegularity.Foundations.Geometry.AverageNorms
import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.Moser.Boundedness
import PDEResLib.EllipticRegularity.Parabolic.HigherRegularity.ParabolicSpace
import PDEResLib.EllipticRegularity.Parabolic.Schauder.EnergyComparison
import PDEResLib.EllipticRegularity.Parabolic.Schauder.FrozenCoefficients
import PDEResLib.EllipticRegularity.Parabolic.Schauder.Mollification

/-!
# Comparison of gradients with solutions of equations with constant coefficients

The gradient of a solution of `∂ₜh = ∇·(A₀ ∇h)` with a constant matrix `A₀` is bounded by its `L²`
average over a larger backward cylinder. A solution of an equation with data is compared with the
solution of the equation without data and the same values on the parabolic boundary.

## Main results

* `exists_enorm_sq_le_of_isCaloric`: the mean value estimate for smooth solutions.
* `exists_ae_enorm_deriv_sq_le_of_const`: the bound of the gradient for constant coefficients.
* `exists_gradient_comparison`: the comparison of gradients.

## References

* E. Acerbi, G. Mingione, *Gradient estimates for a class of parabolic systems*, Duke Math. J. 136
  (2007).
-/

open MeasureTheory TopologicalSpace Set Metric Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

variable {d : ℕ+}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

/-- Integrability on the open cylinder as integrability on the backward cylinder. -/
theorem MemL2H1.memLp_cylinder {z : ℝ × 𝔼 d} {R : ℝ} {u : ℝ × (𝔼 d) → ℝ}
    {Du : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] ℝ} (h : MemL2H1 (z.1 - R ^ 2) z.1 (openBall z.2 R) u Du) :
    MemLp u 2 (volume.restrict (cylinder z R)) ∧ MemLp Du 2 (volume.restrict (cylinder z R)) := by
  rw [restrict_cylinder]
  exact ⟨h.memLp, h.memLp_deriv⟩

/-- Smooth solutions near a closed backward cylinder are weak solutions. -/
theorem IsCaloric.isWeakSolution {A₀ : (𝔼 d) →L[ℝ] 𝔼 d} {v : ℝ × (𝔼 d) → ℝ}
    {U : Set (ℝ × 𝔼 d)} (hv : IsCaloric A₀ v U) (hU : IsOpen U) {z : ℝ × 𝔼 d} {r : ℝ}
    (hsub : closedCylinder z r ⊆ U) :
    IsWeakSolution (z.1 - r ^ 2) z.1 (openBall z.2 r) (fun _ ↦ A₀) 0 0 0 v (spaceFDeriv v) := by
  have h2 := (hv.isC21On hU).isWeakSolution hU A₀ (Ω := openBall z.2 r) isBounded_ball
    ((Set.prod_mono Subset.rfl closure_ball_subset_closedBall).trans hsub)
  refine ⟨h2.1, fun φ ↦ (h2.2 φ).trans (setIntegral_congr_fun
    (timeCylinder (z.1 - r ^ 2) z.1 (openBall z.2 r)).isOpen.measurableSet fun y hy ↦ ?_)⟩
  have h3 : y ∈ U := hsub ⟨Ioo_subset_Icc_self hy.1, ball_subset_closedBall hy.2⟩
  simp only [hv.timeDeriv_eq y h3, sub_self, Pi.zero_apply]

/-- **The mean value estimate for smooth solutions**: `|v(z)|² ≤ C ⨍_{Q_r(z)} |v|²`. -/
theorem exists_enorm_sq_le_of_isCaloric (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ C : ℝ≥0, ∀ (A₀ : (𝔼 d) →L[ℝ] 𝔼 d), (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ) → ‖A₀‖ ≤ Lam →
      ∀ (U : Set (ℝ × 𝔼 d)) (v : ℝ × (𝔼 d) → ℝ) (z : ℝ × 𝔼 d) (r : ℝ), IsOpen U →
      IsCaloric A₀ v U → 0 < r → closedCylinder z r ⊆ U →
      ‖v z‖ₑ ^ 2 ≤ C * ((volume (cylinder z r))⁻¹ * ∫⁻ y in cylinder z r, ‖v y‖ₑ ^ 2) := by
  obtain ⟨C, hC, H⟩ := Moser.exists_ae_rpow_two_le d hlam Lam 0
  refine ⟨C.toNNReal, fun A₀ hlow hup U v z r hU hv hr hsub ↦ ?_⟩
  have hA := isEllipticCoeff_const hlam hlow hup (timeCylinder (z.1 - r ^ 2) z.1 (openBall z.2 r))
  have hw := hv.isWeakSolution hU hsub
  set K := ENNReal.ofReal C * ((volume (cylinder z r))⁻¹ * ∫⁻ y in cylinder z r, ‖v y‖ₑ ^ 2) with hK
  have hav : ∀ g : ℝ × (𝔼 d) → ℝ, (∀ y, |g y| = |v y|) →
      ENNReal.ofReal C * ⨍⁻ y in cylinder z r, ENNReal.ofReal (g y) ^ (2 : ℝ) ≤ K := fun g hg ↦ by
    rw [setLAverage_eq, ENNReal.div_eq_inv_mul, hK]
    gcongr with y
    rw [ENNReal.rpow_ofNat, Real.eNorm_eq_ofReal_abs, ← hg y]
    gcongr
    exact le_abs_self _
  have h1 := H hw.isWeakSubsolution hA (by simp) hr
  have h2 := H (u := -v) (by simpa using hw.neg.isWeakSubsolution) hA (by simp) hr
  have h3 : ∀ᵐ y ∂volume.restrict (cylinder z (r / 2)), ‖v y‖ₑ ^ 2 ≤ K := by
    filter_upwards [h1, h2] with y hy1 hy2
    rcases le_total 0 (v y) with h | h
    · rw [Real.eNorm_eq_ofReal h, ← ENNReal.rpow_ofNat]
      exact hy1.trans (hav v fun _ ↦ rfl)
    · rw [Real.eNorm_eq_ofReal_abs, abs_of_nonpos h, ← ENNReal.rpow_ofNat]
      exact hy2.trans (hav (-v) fun _ ↦ abs_neg _)
  change _ ≤ K
  rcases eq_or_ne K ∞ with hKt | hKt
  · exact hKt ▸ le_top
  have h4 : ∀ y, ‖v y‖ₑ ^ 2 ≤ K ↔ |v y| ≤ √K.toReal := fun y ↦ by
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
      ENNReal.ofReal_le_iff_le_toReal hKt, Real.le_sqrt (abs_nonneg _) ENNReal.toReal_nonneg]
  have hsub' : cylinder z (r / 2) ⊆ U := ((cylinder_subset_cylinder z (half_pos hr).le
    (half_le_self hr.le)).trans (cylinder_subset_closedCylinder z r)).trans hsub
  exact (h4 z).2 (forall_abs_le_of_ae (half_pos hr) (hv.contDiffOn.continuousOn.mono hsub')
    (h3.mono fun y ↦ (h4 y).1) z (mem_cylinder_self z (half_pos hr)))

/-- The norm of a linear form in an orthonormal basis. -/
theorem enorm_sq_eq_sum_apply {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] (b : OrthonormalBasis ι ℝ E) (l : E →L[ℝ] ℝ) :
    ‖l‖ₑ ^ 2 = ∑ i, ‖l (b i)‖ₑ ^ 2 := by
  have h1 : ‖l‖ ^ 2 = ∑ i, ‖l (b i)‖ ^ 2 := by
    rw [← norm_gradOf, ← b.sum_sq_norm_inner_right]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_comm, inner_gradOf]
  simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [h1, ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by positivity]

/-- **Pointwise bounds pass to limits in `L²`**: if `f n → g` in `L²(ν)` and
`|f n|² ≤ K ‖f n‖²_{L²(ν)}` almost everywhere with respect to `ν' ≪ ν`, then the same holds for
`g`. -/
theorem ae_enorm_sq_le_of_tendsto_eLpNorm {X : Type*} [MeasurableSpace X] {ν ν' : Measure X}
    (hν : ν' ≪ ν) {f : ℕ → X → ℝ} {g : X → ℝ} {K : ℝ≥0∞} (hK : K ≠ ∞)
    (hf : ∀ n, ∀ᵐ y ∂ν', ‖f n y‖ₑ ^ 2 ≤ K * eLpNorm (f n) 2 ν ^ 2)
    (hlim : Tendsto (fun n ↦ eLpNorm (fun y ↦ f n y - g y) 2 ν) atTop (𝓝 0)) :
    ∀ᵐ y ∂ν', ‖g y‖ₑ ^ 2 ≤ K * eLpNorm g 2 ν ^ 2 := by
  obtain ⟨ns, hns, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hlim).exists_seq_tendsto_ae
  have hrhs := ENNReal.Tendsto.const_mul (a := K) (((ENNReal.continuous_pow 2).tendsto _).comp
    ((hlim.comp hns.tendsto_atTop).add_const (eLpNorm g 2 ν))) (Or.inr hK)
  rw [zero_add] at hrhs
  filter_upwards [hν.ae_le hae, ae_all_iff.2 hf] with y hy hfy
  refine le_of_tendsto_of_tendsto' (((ENNReal.continuous_pow 2).tendsto _).comp hy.eNorm) hrhs
    fun n ↦ (hfy (ns n)).trans ?_
  have h : f (ns n) = (fun y ↦ f (ns n) y - g y) + g := by
    ext y
    simp
  dsimp only [Function.comp_apply]
  gcongr
  nth_rw 1 [h]
  exact eLpNorm_add_le one_le_two

/-- The mean value estimate on a cylinder inside the domain: `|v|² ≤ C ∫_{Q_ρ(z)} |v|² / |Q_{2r}|`
in `Q_{3r/2}(z)` for `ρ = 15 r / 8` and a smooth solution `v` near `Q_ρ(z)`. -/
private theorem exists_enorm_sq_le_of_isCaloric_cylinder (d : ℕ+) {lam : ℝ} (hlam : 0 < lam)
    (Lam : ℝ) :
    ∃ C : ℝ≥0, ∀ (A₀ : (𝔼 d) →L[ℝ] 𝔼 d), (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ) → ‖A₀‖ ≤ Lam →
      ∀ (U : Set (ℝ × 𝔼 d)) (v : ℝ × (𝔼 d) → ℝ) (z : ℝ × 𝔼 d) (r : ℝ), IsOpen U →
      IsCaloric A₀ v U → 0 < r → cylinder z (15 / 8 * r) ⊆ U → ∀ y ∈ cylinder z (3 / 2 * r),
      ‖v y‖ₑ ^ 2 ≤ C * (volume (cylinder z (2 * r)))⁻¹ *
        eLpNorm v 2 (volume.restrict (cylinder z (15 / 8 * r))) ^ 2 := by
  obtain ⟨C, H⟩ := exists_enorm_sq_le_of_isCaloric d hlam Lam
  refine ⟨C * Real.toNNReal (8 ^ (parabolic d).dim),
    fun A₀ hlow hup U v z r hU hv hr hsub y hy ↦ ?_⟩
  have h1 : closedCylinder y (r / 4) ⊆ cylinder z (15 / 8 * r) := fun w hw ↦ by
    refine ⟨⟨by nlinarith [hw.1.1, hy.1.1], hw.1.2.trans hy.1.2⟩, ?_⟩
    rw [mem_ball]
    linarith [dist_triangle w.2 y.2 z.2, mem_closedBall.1 hw.2, mem_ball.1 hy.2]
  have h2 : (volume (cylinder y (r / 4)))⁻¹ =
      Real.toNNReal (8 ^ (parabolic d).dim) * (volume (cylinder z (2 * r)))⁻¹ := by
    have h3 : volume (cylinder y (r / 4)) = volume (cylinder z (r / 4)) :=
      ((parabolic d).measure_cyl y (by positivity)).trans
        ((parabolic d).measure_cyl z (by positivity)).symm
    rw [h3]
    refine ((parabolic d).inv_measure_cyl z (by positivity) (by positivity : 0 < 2 * r)).trans ?_
    rw [show 2 * r / (r / 4) = 8 by field_simp; norm_num]
    rfl
  refine (H A₀ hlow hup U v y (r / 4) hU hv (by positivity) (h1.trans hsub)).trans ?_
  rw [h2, eLpNorm_two_sq_eq_lintegral ((hv.contDiffOn.continuousOn.mono hsub).aestronglyMeasurable
    (measurableSet_cylinder z _)), ENNReal.coe_mul, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul' le_rfl (lintegral_mono_set ((cylinder_subset_closedCylinder y _).trans h1))

/-- **The gradient for constant coefficients.** A weak solution of `∂ₜh = ∇·(A₀ ∇h)` in `Q_{2r}(z)`
satisfies `|∇h|² ≤ C ⨍_{Q_{2r}(z)} |∇h|²` in `Q_{3r/2}(z)`. -/
theorem exists_ae_enorm_deriv_sq_le_of_const (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ C : ℝ≥0, ∀ (A₀ : (𝔼 d) →L[ℝ] 𝔼 d), (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ) → ‖A₀‖ ≤ Lam →
      ∀ (z : ℝ × 𝔼 d) (r : ℝ) (h : ℝ × (𝔼 d) → ℝ) (Dh : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] ℝ), 0 < r →
      IsWeakSolution (z.1 - (2 * r) ^ 2) z.1 (openBall z.2 (2 * r)) (fun _ ↦ A₀) 0 0 0 h Dh →
      ∀ᵐ y ∂volume.restrict (cylinder z (3 / 2 * r)), ‖Dh y‖ₑ ^ 2 ≤
        C * ((volume (cylinder z (2 * r)))⁻¹ * ∫⁻ y in cylinder z (2 * r), ‖Dh y‖ₑ ^ 2) := by
  obtain ⟨C, H⟩ := exists_enorm_sq_le_of_isCaloric_cylinder d hlam Lam
  refine ⟨d * C, fun A₀ hlow hup z r h Dh hr hh ↦ ?_⟩
  set b := stdOrthonormalBasis ℝ (𝔼 d)
  have mDh := hh.1.memLp_cylinder.2.aestronglyMeasurable
  set V := (volume (cylinder z (2 * r)))⁻¹
  have hVt : V ≠ ∞ := ENNReal.inv_ne_top.2 (volume_cylinder_ne_zero_and_ne_top z (by positivity)).1
  have hρ2 := Measure.restrict_mono (cylinder_subset_cylinder z (by positivity)
    (by linarith : 15 / 8 * r ≤ 2 * r)) (le_refl (volume : Measure (ℝ × 𝔼 d)))
  have hρ1 := Measure.restrict_mono (cylinder_subset_cylinder z (by positivity)
    (by linarith : 3 / 2 * r ≤ 15 / 8 * r)) (le_refl (volume : Measure (ℝ × 𝔼 d)))
  obtain ⟨S, U, hSU, -, hSt⟩ := hh.exists_isCaloric_tendsto_eLpNorm (z := z) (r := 2 * r)
    (ρ := 15 / 8 * r) (by positivity) (by linarith)
  have hone (i) : ∀ᵐ y ∂volume.restrict (cylinder z (3 / 2 * r)), ‖Dh y (b i)‖ₑ ^ 2 ≤
      C * V * ∫⁻ y in cylinder z (2 * r), ‖Dh y‖ₑ ^ 2 := by
    refine (ae_enorm_sq_le_of_tendsto_eLpNorm hρ1.absolutelyContinuous
      (ENNReal.mul_ne_top ENNReal.coe_ne_top hVt) (fun n ↦ ?_) (hSt (b i))).mono fun y hy ↦
        hy.trans (mul_le_mul' le_rfl ?_)
    · obtain ⟨hUo, hcal, hUs⟩ := hSU n
      exact (ae_restrict_mem (measurableSet_cylinder z _)).mono
        (H A₀ hlow hup (U n) _ z r hUo (hcal.spaceFDeriv_apply hUo (b i)) hr hUs)
    · rw [← eLpNorm_two_sq_eq_lintegral mDh]
      gcongr
      exact (eLpNorm_apply_le_of_norm_eq_one (b.norm_eq_one i) (mDh.mono_measure hρ2)).trans
        (eLpNorm_mono_measure _ hρ2)
  filter_upwards [ae_all_iff.2 hone] with y hy
  rw [enorm_sq_eq_sum_apply b]
  refine (Finset.sum_le_sum fun i _ ↦ hy i).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, finrank_euclideanSpace_fin,
    nsmul_eq_mul]
  push_cast
  ring

/-- **Comparison of gradients.** Let `w` solve `∂ₜw − ∇·(A₀ ∇w) = f − ∇·F` in `Q_{2r}(z)` with a
constant matrix `A₀`, and let `H = |F|² + r² |f|²`. There is `W` with
`|∇w|² ≤ C ⨍_{Q_{2r}} (|∇w|² + H) + W` in `Q_{3r/2}(z)` and `∫_{Q_{2r}} W ≤ C ∫_{Q_{2r}} H`. -/
theorem exists_gradient_comparison (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ C : ℝ≥0, 1 ≤ C ∧ ∀ (A₀ : (𝔼 d) →L[ℝ] 𝔼 d), (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ) →
      ‖A₀‖ ≤ Lam → ∀ (z : ℝ × 𝔼 d) (r : ℝ) (F : ℝ × (𝔼 d) → 𝔼 d) (f w : ℝ × (𝔼 d) → ℝ)
      (Dw : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] ℝ), 0 < r →
      IsWeakSolution (z.1 - (2 * r) ^ 2) z.1 (openBall z.2 (2 * r)) (fun _ ↦ A₀) 0 f F w Dw →
      MemLp f 2 (volume.restrict (cylinder z (2 * r))) →
      MemLp F 2 (volume.restrict (cylinder z (2 * r))) → ∃ W : ℝ × (𝔼 d) → ℝ≥0∞,
      AEMeasurable W (volume.restrict (cylinder z (2 * r))) ∧
      (∀ᵐ y ∂volume.restrict (cylinder z (3 / 2 * r)), ‖Dw y‖ₑ ^ 2 ≤
        C * ((volume (cylinder z (2 * r)))⁻¹ * ∫⁻ y in cylinder z (2 * r),
          (‖Dw y‖ₑ ^ 2 + (‖F y‖ₑ ^ 2 + ENNReal.ofReal r ^ 2 * ‖f y‖ₑ ^ 2))) + W y) ∧
      ∫⁻ y in cylinder z (2 * r), W y ≤
        C * ∫⁻ y in cylinder z (2 * r), (‖F y‖ₑ ^ 2 + ENNReal.ofReal r ^ 2 * ‖f y‖ₑ ^ 2) := by
  obtain ⟨C₁, hgrad⟩ := exists_ae_enorm_deriv_sq_le_of_const d hlam Lam
  obtain ⟨K, hK, hcomp⟩ := exists_parabolic_comparison d hlam
  set C₂ : ℝ≥0 := 2 * K.toNNReal ^ 2 * 2 ^ 2 with hC₂
  refine ⟨1 + (4 * C₁ + 4 * C₁ * C₂ + 2 * C₂), le_self_add,
    fun A₀ hlow hup z r F f w Dw hr hw hf hF ↦ ?_⟩
  have hA := isEllipticCoeff_const hlam hlow hup
    (timeCylinder (z.1 - (2 * r) ^ 2) z.1 (openBall z.2 (2 * r)))
  obtain ⟨h, Dh, hh, -, hle⟩ := hcomp z (2 * r) (fun _ ↦ A₀) A₀ 0 F f w Dw Lam 0 0 (by positivity)
    hw hA hA (ae_of_all _ fun _ ↦ by simp) le_rfl hf hF
  have mDg := hw.1.memLp_cylinder.2.sub hh.1.memLp_cylinder.2
  rw [zero_mul, add_zero, ENNReal.ofReal_zero, zero_mul, add_zero,
    ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_assoc 2] at hle
  have hen := lintegral_sq_le_of_eLpNorm_le mDg.aestronglyMeasurable hF.aestronglyMeasurable
    hf.aestronglyMeasurable ENNReal.ofReal_ne_top one_le_two hle
  refine exists_enorm_sq_le_average_add
    (cylinder_subset_cylinder z (by positivity) (by linarith))
    hw.1.memLp_cylinder.2.aestronglyMeasurable mDg.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    (hgrad A₀ hlow hup z r h Dh hr hh) (C₂ := C₂) ?_ le_add_self
  · rw [Pi.sub_apply]
    abel
  · rw [hC₂]
    push_cast
    exact hen

end EllipticRegularity.Parabolic

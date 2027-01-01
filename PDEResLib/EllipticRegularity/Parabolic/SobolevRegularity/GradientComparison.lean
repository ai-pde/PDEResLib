import PDEResLib.EllipticRegularity.Foundations.Geometry.AverageNorms
import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.Moser.Boundedness
import PDEResLib.EllipticRegularity.Parabolic.HigherRegularity.ParabolicSpace
import PDEResLib.EllipticRegularity.Parabolic.Schauder.EnergyComparison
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

/-- Constant coefficients without drift. -/
theorem isEllipticCoeff_const {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {lam Lam : ℝ} {A₀ : E →L[ℝ] E}
    (hlam : 0 < lam) (hlow : ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ) (hup : ‖A₀‖ ≤ Lam)
    (Q : Opens (ℝ × E)) : IsEllipticCoeff Q lam Lam 0 (fun _ ↦ A₀) 0 :=
  ⟨hlam, aestronglyMeasurable_const, ae_of_all _ fun _ ↦ hlow, ae_of_all _ fun _ ↦ hup,
    aestronglyMeasurable_zero, ae_of_all _ fun _ ↦ by simp, le_rfl⟩

/-- Smooth solutions near a closed backward cylinder are weak solutions. -/
theorem IsCaloric.isWeakSolution {A₀ : (𝔼 d) →L[ℝ] 𝔼 d} {v : ℝ × (𝔼 d) → ℝ}
    {U : Set (ℝ × 𝔼 d)} (hv : IsCaloric A₀ v U) (hU : IsOpen U) {z : ℝ × 𝔼 d} {r : ℝ}
    (hsub : closedCylinder z r ⊆ U) :
    IsWeakSolution (z.1 - r ^ 2) z.1 (openBall z.2 r) (fun _ ↦ A₀) 0 0 0 v (spaceFDeriv v) := by
  have h1 : IsC21On v U := (hv.contDiffOn.of_le (WithTop.coe_le_coe.2 le_top)).isC21On hU
  have h2 := h1.isWeakSolution hU A₀ (Ω := openBall z.2 r) isBounded_ball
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
  by_contra! hcon
  have hz : z ∈ U := hsub (mem_closedCylinder_self z hr.le)
  have hcont : ContinuousAt (fun y ↦ ‖v y‖ₑ ^ 2) z :=
    (ENNReal.continuous_pow 2).continuousAt.comp
      (hv.contDiffOn.continuousOn.continuousAt (hU.mem_nhds hz)).eNorm
  obtain ⟨V, hV, hVo, hzV⟩ := _root_.mem_nhds_iff.1 (hcont.eventually_const_lt hcon)
  obtain ⟨δ, hδ, -, hδV⟩ := (eventually_parabolicBall_subset hVo hzV).exists
  set ρ := min (δ / 2) (r / 2) with hρ
  have hρ0 : 0 < ρ := by positivity
  have h4 : cylinder z ρ ⊆ V := fun y hy ↦ hδV <| by
    have h5 : ρ ≤ δ / 2 := min_le_left _ _
    exact ⟨⟨by nlinarith [hy.1.1], by nlinarith [hy.1.2]⟩, ball_subset_ball (by linarith) hy.2⟩
  have h6 : NeZero (volume.restrict (cylinder z ρ)) :=
    ⟨by rw [Ne, Measure.restrict_eq_zero]; exact (volume_cylinder_ne_zero_and_ne_top z hρ0).1⟩
  obtain ⟨y, hy1, hy2⟩ := ((ae_restrict_mem (measurableSet_cylinder z ρ)).and
    (ae_restrict_of_ae_restrict_of_subset
      (cylinder_subset_cylinder z hρ0.le (min_le_right _ _)) h3)).exists
  exact absurd hy2 (not_le.2 (hV (h4 hy1)))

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

/-- **The gradient for constant coefficients.** A weak solution of `∂ₜh = ∇·(A₀ ∇h)` in `Q_{2r}(z)`
satisfies `|∇h|² ≤ C ⨍_{Q_{2r}(z)} |∇h|²` in `Q_{3r/2}(z)`. -/
theorem exists_ae_enorm_deriv_sq_le_of_const (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ C : ℝ≥0, ∀ (A₀ : (𝔼 d) →L[ℝ] 𝔼 d), (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ) → ‖A₀‖ ≤ Lam →
      ∀ (z : ℝ × 𝔼 d) (r : ℝ) (h : ℝ × (𝔼 d) → ℝ) (Dh : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] ℝ), 0 < r →
      IsWeakSolution (z.1 - (2 * r) ^ 2) z.1 (openBall z.2 (2 * r)) (fun _ ↦ A₀) 0 0 0 h Dh →
      ∀ᵐ y ∂volume.restrict (cylinder z (3 / 2 * r)), ‖Dh y‖ₑ ^ 2 ≤
        C * ((volume (cylinder z (2 * r)))⁻¹ * ∫⁻ y in cylinder z (2 * r), ‖Dh y‖ₑ ^ 2) := by
  obtain ⟨C, H⟩ := exists_enorm_sq_le_of_isCaloric d hlam Lam
  set c : ℝ≥0 := Real.toNNReal (8 ^ (parabolic d).dim) with hc
  refine ⟨d * (C * c), fun A₀ hlow hup z r h Dh hr hh ↦ ?_⟩
  set b := stdOrthonormalBasis ℝ (𝔼 d) with hb
  have mDh : MemLp Dh 2 (volume.restrict (cylinder z (2 * r))) := by
    rw [restrict_cylinder]
    exact hh.1.memLp_deriv
  set V := (volume (cylinder z (2 * r)))⁻¹ with hV
  set I := ∫⁻ y in cylinder z (2 * r), ‖Dh y‖ₑ ^ 2 with hI
  have hVt : V ≠ ∞ := ENNReal.inv_ne_top.2 (volume_cylinder_ne_zero_and_ne_top z (by positivity)).1
  have h2r : 0 < 2 * r := by positivity
  set ρ := 15 / 8 * r with hρ
  have hρ2 : cylinder z ρ ⊆ cylinder z (2 * r) :=
    cylinder_subset_cylinder z (by positivity) (by linarith)
  obtain ⟨S, U, hSU, -, hSt⟩ := hh.exists_isCaloric_tendsto_eLpNorm (z := z) (r := 2 * r) (ρ := ρ)
    (by positivity) (by linarith)
  have hone : ∀ i, ∀ᵐ y ∂volume.restrict (cylinder z (3 / 2 * r)),
      ‖Dh y (b i)‖ₑ ^ 2 ≤ C * c * (V * I) := by
    intro i
    set N := eLpNorm (fun y ↦ Dh y (b i)) 2 (volume.restrict (cylinder z ρ)) with hN
    have mDi : AEStronglyMeasurable (fun y ↦ Dh y (b i)) (volume.restrict (cylinder z ρ)) :=
      ((ContinuousLinearMap.apply ℝ ℝ (b i)).continuous.comp_aestronglyMeasurable
        mDh.aestronglyMeasurable).mono_measure (Measure.restrict_mono hρ2 le_rfl)
    have hNI : N ^ 2 ≤ I := by
      rw [hN, eLpNorm_two_sq_eq_lintegral mDi, hI]
      refine (lintegral_mono fun y ↦ ?_).trans (lintegral_mono_set hρ2)
      gcongr
      rw [← ofReal_norm, ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal (((Dh y).le_opNorm _).trans_eq ?_)
      rw [b.norm_eq_one, mul_one]
    have hsmooth : ∀ n, ContinuousOn (fun y ↦ spaceFDeriv (S n) y (b i)) (U n) := fun n ↦
      ((hSU n).2.1.spaceFDeriv_apply (hSU n).1 (b i)).contDiffOn.continuousOn
    have hn : ∀ n, ∀ y ∈ cylinder z (3 / 2 * r), ‖spaceFDeriv (S n) y (b i)‖ₑ ^ 2 ≤
        C * c * V * (eLpNorm (fun y ↦ spaceFDeriv (S n) y (b i) - Dh y (b i)) 2
          (volume.restrict (cylinder z ρ)) + N) ^ 2 := by
      intro n y hy
      obtain ⟨hUo, hcal, hUs⟩ := hSU n
      have s1 : closedCylinder y (r / 4) ⊆ cylinder z ρ := fun w hw ↦ by
        refine ⟨⟨by nlinarith [hw.1.1, hy.1.1], hw.1.2.trans hy.1.2⟩, ?_⟩
        rw [mem_ball]
        linarith [dist_triangle w.2 y.2 z.2, mem_closedBall.1 hw.2, mem_ball.1 hy.2]
      have h1 := H A₀ hlow hup (U n) _ y (r / 4) hUo (hcal.spaceFDeriv_apply hUo (b i))
        (by positivity) (s1.trans hUs)
      have h2 : (volume (cylinder y (r / 4)))⁻¹ = c * V := by
        have h3 : volume (cylinder y (r / 4)) = volume (cylinder z (r / 4)) :=
          ((parabolic d).measure_cyl y (by positivity)).trans
            ((parabolic d).measure_cyl z (by positivity)).symm
        rw [h3]
        refine ((parabolic d).inv_measure_cyl z (by positivity) h2r).trans ?_
        rw [show 2 * r / (r / 4) = 8 by field_simp; norm_num]
        rfl
      have mS : AEStronglyMeasurable (fun y ↦ spaceFDeriv (S n) y (b i))
          (volume.restrict (cylinder z ρ)) :=
        ((hsmooth n).mono hUs).aestronglyMeasurable (measurableSet_cylinder z ρ)
      have h4 : eLpNorm (fun y ↦ spaceFDeriv (S n) y (b i)) 2 (volume.restrict (cylinder z ρ)) ≤
          eLpNorm (fun y ↦ spaceFDeriv (S n) y (b i) - Dh y (b i)) 2
            (volume.restrict (cylinder z ρ)) + N := by
        refine (le_of_eq ?_).trans (eLpNorm_add_le one_le_two)
        congr 1
        ext w
        simp
      calc _ ≤ C * (c * V * ∫⁻ y in cylinder z ρ, ‖spaceFDeriv (S n) y (b i)‖ₑ ^ 2) := by
            rw [← h2]
            refine h1.trans ?_
            gcongr
            exact (cylinder_subset_closedCylinder y _).trans s1
        _ = C * c * V * eLpNorm (fun y ↦ spaceFDeriv (S n) y (b i)) 2
              (volume.restrict (cylinder z ρ)) ^ 2 := by
            rw [eLpNorm_two_sq_eq_lintegral mS]
            ring
        _ ≤ _ := by gcongr
    obtain ⟨ns, hns, hlim⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (f := fun n y ↦
      spaceFDeriv (S n) y (b i)) (g := fun y ↦ Dh y (b i)) two_ne_zero
        (hSt (b i))).exists_seq_tendsto_ae
    have h32 : cylinder z (3 / 2 * r) ⊆ cylinder z ρ :=
      cylinder_subset_cylinder z (by positivity) (by linarith)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset h32 hlim,
      ae_restrict_mem (measurableSet_cylinder z _)] with y hy hyc
    have hlhs : Tendsto (fun n ↦ ‖spaceFDeriv (S (ns n)) y (b i)‖ₑ ^ 2) atTop
        (𝓝 (‖Dh y (b i)‖ₑ ^ 2)) := ((ENNReal.continuous_pow 2).tendsto _).comp hy.eNorm
    have hrhs := ENNReal.Tendsto.const_mul (a := C * c * V)
      (((ENNReal.continuous_pow 2).tendsto _).comp
        (((hSt (b i)).comp hns.tendsto_atTop).add_const N))
      (Or.inr (by finiteness))
    rw [zero_add] at hrhs
    calc _ ≤ C * c * V * N ^ 2 := le_of_tendsto_of_tendsto' hlhs hrhs fun n ↦ hn (ns n) y hyc
      _ ≤ C * c * V * I := by gcongr
      _ = _ := by ring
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
  have mD : ∀ {u : ℝ × (𝔼 d) → ℝ} {Du : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] ℝ},
      MemL2H1 (z.1 - (2 * r) ^ 2) z.1 (openBall z.2 (2 * r)) u Du →
        MemLp Du 2 (volume.restrict (cylinder z (2 * r))) := fun h ↦ by
    rw [restrict_cylinder]
    exact h.memLp_deriv
  have mDg := (mD hw.1).sub (mD hh.1)
  rw [zero_mul, add_zero, ENNReal.ofReal_zero, zero_mul, add_zero,
    ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_assoc 2] at hle
  have hen := lintegral_sq_le_of_eLpNorm_le mDg.aestronglyMeasurable hF.aestronglyMeasurable
    hf.aestronglyMeasurable ENNReal.ofReal_ne_top one_le_two hle
  refine exists_enorm_sq_le_average_add
    (cylinder_subset_cylinder z (by positivity) (by linarith)) (mD hw.1).aestronglyMeasurable
    mDg.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_) (hgrad A₀ hlow hup z r h Dh hr hh)
    (C₂ := C₂) ?_ le_add_self
  · rw [Pi.sub_apply]
    abel
  · rw [hC₂]
    push_cast
    exact hen

end EllipticRegularity.Parabolic

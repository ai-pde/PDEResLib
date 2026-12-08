import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.PaperWeakForm.CollisionBound
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Preliminaries.VelocityCutoff
import PDEResearchLib.KineticTheory.Landau.CoercivityDensity

/-!
# Velocity cutoffs of Schwartz tests

For a Schwartz test `φ`, `cutoffTest j φ = χ_j φ` with `χ_j(v) = χ(v / (j + 1))` the cutoff of
`Landau.cutoff` is a compactly supported Schwartz test, equal to `φ` on the ball of radius `j + 1`.
The tests `χ_j φ` satisfy the hypotheses `IsCollisionTest` with constants independent of `j`
(`exists_isCollisionTest_cutoffTest`), and the weak collision terms converge:
`⟨Q(F, G), χ_j φ⟩ → ⟨Q(F, G), φ⟩` for inputs with integrable cube moments
(`tendsto_weakCollision_cutoffTest`).
-/

open MeasureTheory Metric Filter PDEResLib
open scoped SchwartzMap ENNReal NNReal Topology ContDiff

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(Vel 3, ℂ)

/-- The velocity cutoff `χ_j φ` of a Schwartz test. -/
def cutoffTest (j : ℕ) (φ : S) : S :=
  SchwartzMap.smulLeftCLM ℂ (fun v : V => (Landau.cutoff j v : ℂ)) φ

/-- The cutoff test is the pointwise product `χ_j φ`. -/
theorem cutoffTest_apply (j : ℕ) (φ : S) (v : V) :
    cutoffTest j φ v = (Landau.cutoff j v : ℂ) * φ v := by
  rw [cutoffTest, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_cutoff j),
    smul_eq_mul]

/-- The cutoff test is the pointwise product `χ_j φ`. -/
theorem coe_cutoffTest (j : ℕ) (φ : S) :
    (cutoffTest j φ : V → ℂ) = fun v => (Landau.cutoff j v : ℂ) * φ v :=
  funext (cutoffTest_apply j φ)

/-- The cutoff test has compact support. -/
theorem hasCompactSupport_cutoffTest (j : ℕ) (φ : S) : HasCompactSupport (cutoffTest j φ) := by
  rw [coe_cutoffTest]
  exact ((Landau.hasCompactSupport_cutoff j).comp_left Complex.ofReal_zero).mul_right

/-- The cutoff test agrees with `φ` on the ball of radius `j + 1`. -/
theorem cutoffTest_eq_of_norm_le {j : ℕ} (φ : S) {v : V} (hv : ‖v‖ ≤ j + 1) :
    cutoffTest j φ v = φ v := by
  rw [cutoffTest_apply, cutoff_eq_one_of_le hv, Complex.ofReal_one, one_mul]

/-- The cutoff tests converge pointwise. -/
theorem tendsto_cutoffTest (φ : S) (v : V) :
    Tendsto (fun j => cutoffTest j φ v) atTop (𝓝 (φ v)) := by
  obtain ⟨N, hN⟩ := exists_nat_gt ‖v‖
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with j hj
  refine (cutoffTest_eq_of_norm_le φ ?_).symm
  have : (N : ℝ) ≤ j := by exact_mod_cast hj
  linarith

/-! ### Derivative bounds uniform in the cutoff -/

private theorem exists_norm_iteratedFDeriv_cutoff_le (i : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ) (v : V), ‖iteratedFDeriv ℝ i (Landau.cutoff (d := 3) j) v‖ ≤ C := by
  let b := Landau.cutoffBump 3
  have hb : ContDiff ℝ i b := b.contDiff
  obtain ⟨C, hC⟩ := (hb.continuous_iteratedFDeriv le_rfl).bounded_above_of_compact_support
    (b.hasCompactSupport.iteratedFDeriv i)
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ⟨C, hC₀, fun j v => ?_⟩
  let L : V →L[ℝ] V := ((j : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ V
  have hL : ‖L‖ ≤ 1 := by
    refine (norm_smul_le (((j : ℝ) + 1)⁻¹) (ContinuousLinearMap.id ℝ V)).trans ?_
    rw [Real.norm_of_nonneg (by positivity)]
    refine mul_le_one₀ ?_ (norm_nonneg _) ContinuousLinearMap.norm_id_le
    exact inv_le_one_of_one_le₀ (by have := j.cast_nonneg (α := ℝ); linarith)
  have he : Landau.cutoff (d := 3) j = b ∘ L := rfl
  rw [he, L.iteratedFDeriv_comp_right hb v le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine (mul_le_mul (hC _) (Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => hL)
    (Finset.prod_nonneg fun _ _ => norm_nonneg _) hC₀).trans_eq (mul_one C)

private theorem exists_norm_iteratedFDeriv_cutoffTest_le (φ : S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ) (v : V) (i : ℕ), i ≤ 2 →
      ‖iteratedFDeriv ℝ i (cutoffTest j φ : V → ℂ) v‖ ≤ C := by
  obtain ⟨C₀, h₀, hC₀⟩ := exists_norm_iteratedFDeriv_cutoff_le 0
  obtain ⟨C₁, h₁, hC₁⟩ := exists_norm_iteratedFDeriv_cutoff_le 1
  obtain ⟨C₂, h₂, hC₂⟩ := exists_norm_iteratedFDeriv_cutoff_le 2
  let A := C₀ + C₁ + C₂
  let P := SchwartzMap.seminorm ℝ 0 0 φ + SchwartzMap.seminorm ℝ 0 1 φ +
    SchwartzMap.seminorm ℝ 0 2 φ
  have hA : ∀ (j : ℕ) (v : V) (l : ℕ), l ≤ 2 →
      ‖iteratedFDeriv ℝ l (fun x => (Landau.cutoff (d := 3) j x : ℂ)) v‖ ≤ A := by
    intro j v l hl
    have hc : ContDiff ℝ 2 (Landau.cutoff (d := 3) j) :=
      contDiff_infty.1 (Landau.contDiff_cutoff j) 2
    rw [show (fun x => (Landau.cutoff (d := 3) j x : ℂ)) =
        Complex.ofRealLI ∘ Landau.cutoff (d := 3) j from rfl,
      Complex.ofRealLI.norm_iteratedFDeriv_comp_left hc.contDiffAt (by exact_mod_cast hl)]
    interval_cases l
    · exact (hC₀ j v).trans (by linarith)
    · exact (hC₁ j v).trans (by linarith)
    · exact (hC₂ j v).trans (by linarith)
  have hP : ∀ (v : V) (l : ℕ), l ≤ 2 → ‖iteratedFDeriv ℝ l (φ : V → ℂ) v‖ ≤ P := by
    intro v l hl
    have h00 := apply_nonneg (SchwartzMap.seminorm ℝ 0 0) φ
    have h01 := apply_nonneg (SchwartzMap.seminorm ℝ 0 1) φ
    have h02 := apply_nonneg (SchwartzMap.seminorm ℝ 0 2) φ
    interval_cases l
    · exact (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ φ 0 v).trans (by linarith)
    · exact (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ φ 1 v).trans (by linarith)
    · exact (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ φ 2 v).trans (by linarith)
  have hA₀ : 0 ≤ A := by positivity
  have hP₀ : 0 ≤ P := (norm_nonneg _).trans (hP 0 0 (by norm_num))
  refine ⟨3 * (4 * A * P), by positivity, fun j v i hi => ?_⟩
  have hc : ContDiff ℝ 2 fun x => (Landau.cutoff (d := 3) j x : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_infty.1 (Landau.contDiff_cutoff j) 2)
  have hφ : ContDiff ℝ 2 (φ : V → ℂ) := φ.smooth 2
  rw [coe_cutoffTest]
  refine (norm_iteratedFDeriv_mul_le hc hφ v (by exact_mod_cast hi)).trans ?_
  have hterm : ∀ l ∈ Finset.range (i + 1), (i.choose l : ℝ) *
      ‖iteratedFDeriv ℝ l (fun x => (Landau.cutoff (d := 3) j x : ℂ)) v‖ *
      ‖iteratedFDeriv ℝ (i - l) (φ : V → ℂ) v‖ ≤ 4 * A * P := by
    intro l hl
    have hl' : l ≤ 2 := by rw [Finset.mem_range] at hl; omega
    have hch : (i.choose l : ℝ) ≤ 4 := by
      have := Nat.choose_le_two_pow i l
      have h4 : 2 ^ i ≤ 4 := by
        calc 2 ^ i ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) hi
          _ = 4 := by norm_num
      exact_mod_cast this.trans h4
    have h1 := hA j v l hl'
    have h2 := hP v (i - l) (by omega)
    calc _ ≤ 4 * A * P := by gcongr
      _ = _ := rfl
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  gcongr
  exact_mod_cast (show i + 1 ≤ 3 by omega)

/-- The cutoffs `χ_j φ` satisfy the test hypotheses with constants independent of `j`. -/
theorem exists_isCollisionTest_cutoffTest (φ : S) :
    ∃ (C₀ C₁ : ℝ) (B : ℝ≥0), ∀ j, IsCollisionTest (cutoffTest j φ) C₀ C₁ B := by
  obtain ⟨C, hC₀, hC⟩ := exists_norm_iteratedFDeriv_cutoffTest_le φ
  refine ⟨C, C, ⟨C, hC₀⟩, fun j => ?_⟩
  let ψ := cutoffTest j φ
  refine ⟨ψ.differentiable, (SchwartzMap.fderivCLM ℝ V ℂ ψ).continuous, fun v => ?_,
    fun v => ?_, ?_⟩
  · have h := hC j v 0 (by norm_num)
    rwa [norm_iteratedFDeriv_zero] at h
  · have h := hC j v 1 (by norm_num)
    rwa [norm_iteratedFDeriv_one] at h
  · apply lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
      (SchwartzMap.fderivCLM ℝ V ℂ ψ).differentiable
    intro v
    have h := hC j v 2 (by norm_num)
    rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] at h
    exact h

/-! ### Convergence of the weak collision term -/

private theorem norm_postVel_le (v w : V) (σ : sphere (0 : V) 1) :
    ‖postVel v w (σ : V)‖ ≤ ‖v‖ + ‖w‖ := by
  unfold postVel
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_eq_of_mem_sphere σ, Real.norm_of_nonneg (by norm_num),
    Real.norm_of_nonneg (by positivity)]
  have h₁ := norm_add_le v w
  have h₂ := norm_sub_le v w
  linarith

/-- The inner integrand of the weak collision term only depends on the test on the ball of
radius `|v| + |v⋆|`. -/
theorem collisionKernelIntegrand_congr {K : CollisionKernel 3} {χ ψ : V → ℂ} {R : ℝ}
    (h : ∀ u, ‖u‖ < R → χ u = ψ u) {v w : V} (hvw : ‖v‖ + ‖w‖ < R) :
    collisionKernelIntegrand K χ v w = collisionKernelIntegrand K ψ v w := by
  have hv : ‖v‖ < R := by linarith [norm_nonneg w]
  have hd : fderiv ℝ χ v = fderiv ℝ ψ v := by
    refine Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_of_mem
      (isOpen_lt continuous_norm continuous_const |>.mem_nhds hv) fun u hu => h u hu)
  unfold collisionKernelIntegrand angularRemainder
  rw [hd]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  have hσ : ‖postVel v w (σ : V)‖ < R := (norm_postVel_le v w σ).trans_lt hvw
  simp only [h _ hσ, h _ hv]

/-- The weak collision terms of the cutoffs converge. -/
theorem tendsto_weakCollision_cutoffTest {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0}
    (hK : HasAngularTailBound K s C) (hk : Measurable K.kin) (hs : s < 1) (hγ : 0 ≤ γ)
    (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (φ : S) {F G : V → ℝ}
    (hF : MemLp (fun v => bracket v ^ (3 : ℕ) * F v) 1 volume)
    (hG : MemLp (fun v => bracket v ^ (3 : ℕ) * G v) 1 volume) :
    Tendsto (fun j => weakCollision K F G (cutoffTest j φ)) atTop
      (𝓝 (weakCollision K F G φ)) := by
  obtain ⟨C₀, C₁, B, hχ⟩ := exists_isCollisionTest_cutoffTest φ
  let I (χ : V → ℂ) (z : V × V) := (F z.2 * G z.1) • collisionKernelIntegrand K χ z.1 z.2
  have he (χ : V → ℂ) (hi : Integrable (I χ) (volume.prod volume)) :
      weakCollision K F G χ = ∫ z, I χ z ∂(volume.prod volume) := by
    rw [integral_prod _ hi]
    rfl
  have hi (j : ℕ) := integrable_collisionKernelIntegrand_prod hK hk hs hγ hγ₁ hkin (hχ j) hF hG
  have hiφ := integrable_collisionKernelIntegrand_prod hK hk hs hγ hγ₁ hkin
    (isCollisionTest_schwartz φ) hF hG
  simp_rw [he _ (hi _), he _ hiφ]
  have h₀ := (memLp_one_iff_integrable.mp hG).norm.mul_prod (memLp_one_iff_integrable.mp hF).norm
  refine tendsto_integral_of_dominated_convergence _ (fun j => (hi j).aestronglyMeasurable)
    (h₀.const_mul (collisionTestConst C s C₀ C₁ B)) (fun j => ae_of_all _ fun z => ?_)
    (ae_of_all _ fun z => ?_)
  · change ‖(F z.2 * G z.1) • collisionKernelIntegrand K (cutoffTest j φ) z.1 z.2‖ ≤ _
    rw [norm_smul, norm_mul]
    refine (mul_le_mul_of_nonneg_left (norm_collisionKernelIntegrand_le hK hs hγ hγ₁ hkin
      (hχ j).differentiable (hχ j).bound (hχ j).bound_fderiv (hχ j).lipschitz_fderiv z.1 z.2)
        (by positivity)).trans_eq ?_
    simp only [norm_mul, Real.norm_of_nonneg (pow_nonneg (bracket_pos _).le 3)]
    ring
  · obtain ⟨N, hN⟩ := exists_nat_gt (‖z.1‖ + ‖z.2‖)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with j hj
    have hj' : (N : ℝ) ≤ j := by exact_mod_cast hj
    change I φ z = I (cutoffTest j φ) z
    unfold I
    rw [collisionKernelIntegrand_congr (R := j + 1) (fun u hu =>
      (cutoffTest_eq_of_norm_le φ hu.le).symm) (by linarith)]

end KineticTheory.Boltzmann.AMSY

import PDEResLib.EllipticRegularity.Parabolic.CauchyDirichlet.ScaledAverages
import PDEResLib.EllipticRegularity.Parabolic.CauchyDirichlet.TimeFactors

/-!
# Functions with a given initial velocity
 For a bounded function `φ ∈ C^α(ℝⁿ)` and a kernel `ρ` of mass one, the function `w(t, x) = θ(t) ∫
φ(x − √θ(t) y) ρ(y) dy`, where `θ(t) = a (1 − e^{−t/a})`, belongs to `C^{2+α,1+α/2}((0, ∞) × ℝⁿ)`.
As `t → 0`, the functions `w`, `Dw` and `D²w` tend to zero, and `∂ₜw` tends to `φ`. The scale
`√θ(t)` is less than `√a`, so that the values of `w` depend only on the values of `φ` at small
distances in the directions of the support of `ρ`.

## Main definitions

* `boundedClock a t`: the function `θ(t) = a (1 − e^{−t/a})`.
* `velocityLift a ρ φ`: the function `w`.

## Main results

* `exists_parabolicHolderTwoBound_velocityLift`: the regularity.
* `tendsto_velocityLift`: the values of the function and its derivatives at the initial time.
-/

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

/-! ### The bounded clock -/

section Clock

variable {a t s : ℝ}

/-- The function `θ(t) = a (1 − e^{−t/a})`, which is equal to `t` up to the second order at the time
zero, and which is bounded by `a`. -/
def boundedClock (a t : ℝ) : ℝ := a * (1 - Real.exp (-(t / a)))

/-- The initial value. -/
theorem boundedClock_zero (a : ℝ) : boundedClock a 0 = 0 := by simp [boundedClock]

/-- The function is positive for positive times. -/
theorem boundedClock_pos (ha : 0 < a) (ht : 0 < t) : 0 < boundedClock a t := by
  have h1 : Real.exp (-(t / a)) < 1 :=
    (Real.exp_lt_exp.2 (neg_neg_of_pos (by positivity))).trans_eq Real.exp_zero
  exact mul_pos ha (sub_pos.2 h1)

/-- The function is less than `a`. -/
theorem boundedClock_lt (ha : 0 < a) (t : ℝ) : boundedClock a t < a :=
  mul_lt_of_lt_one_right ha (sub_lt_self _ (Real.exp_pos _))

/-- The derivative is `e^{−t/a}`. -/
theorem hasDerivAt_boundedClock (ha : 0 < a) (t : ℝ) :
    HasDerivAt (boundedClock a) (Real.exp (-(t / a))) t := by
  have h1 := (((((hasDerivAt_id t).div_const a).neg).exp).const_sub 1).const_mul a
  refine h1.congr_deriv ?_
  simp only [id_eq, Pi.neg_apply]
  field_simp

/-- The function is Lipschitz continuous for positive times. -/
theorem abs_boundedClock_sub_le (ha : 0 < a) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    |boundedClock a t - boundedClock a s| ≤ |t - s| := by
  have h1 := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (C := 1)
    (fun r _ ↦ (hasDerivAt_boundedClock ha r).hasDerivWithinAt) (fun r hr ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
      exact div_nonneg hr ha.le) hs ht
  rwa [one_mul] at h1

/-- The square root is Hölder continuous. -/
theorem abs_sqrt_sub_sqrt_le (ht : 0 ≤ t) (hs : 0 ≤ s) : |√t - √s| ≤ √|t - s| := by
  refine Real.le_sqrt_of_sq_le ?_
  have h1 : |t - s| = |√t - √s| * (√t + √s) := by
    rw [← abs_of_nonneg (by positivity : 0 ≤ √t + √s), ← abs_mul]
    congr 1
    nlinarith [Real.mul_self_sqrt ht, Real.mul_self_sqrt hs]
  rw [h1, sq]
  gcongr
  exact abs_sub_le_iff.2 ⟨by linarith [Real.sqrt_nonneg s], by linarith [Real.sqrt_nonneg t]⟩

end Clock

/-! ### The function -/

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {η : E → G} {ρ φ : E → ℝ} {α N a : ℝ}

/-- The averages with the scale `√θ(t)`. -/
def clockAverage (a : ℝ) (η : E → G) (φ : E → ℝ) (z : ℝ × E) : G :=
  scaledAverage η φ √(boundedClock a z.1) z.2

/-- **The parabolic Hölder bound of the averages** with the scale `√θ(t)`. -/
theorem parabolicHolderBound_clockAverage (ha : 0 < a) (hη : Continuous η)
    (hηc : HasCompactSupport η) (hφ : HolderBound α N φ univ) (hα : 0 < α) (hα1 : α ≤ 1) :
    ParabolicHolderBound α ((∫ y, (1 + ‖y‖) * ‖η y‖) * N) (clockAverage a η φ)
      (Ici 0 ×ˢ univ) := by
  refine ⟨mul_nonneg (integral_nonneg fun y ↦ by positivity) hφ.nonneg, fun z _ ↦
    norm_scaledAverage_le hη hηc hφ _ _, fun y hy z hz ↦ ?_⟩
  refine norm_scaledAverage_sub_le hη hηc hφ hα hα1 ?_ (le_max_right _ _)
  have h1 : ∀ {t : ℝ}, 0 ≤ t → 0 ≤ boundedClock a t := fun {t} ht ↦ by
    rcases ht.eq_or_lt with h | h
    · rw [← h, boundedClock_zero]
    · exact (boundedClock_pos ha h).le
  exact ((abs_sqrt_sub_sqrt_le (h1 hy.1) (h1 hz.1)).trans (Real.sqrt_le_sqrt
    (abs_boundedClock_sub_le ha hy.1 hz.1))).trans (le_max_left _ _)

/-- The initial values of the averages. -/
theorem tendsto_clockAverage (ha : 0 < a) (hη : Continuous η) (hηc : HasCompactSupport η)
    (hφ : HolderBound α N φ univ) (hα : 0 < α) (hα1 : α ≤ 1) (x : E) :
    Tendsto (clockAverage a η φ) (𝓝[Ioi 0 ×ˢ univ] (0, x)) (𝓝 (φ x • ∫ y, η y)) := by
  have h1 : clockAverage a η φ (0, x) = φ x • ∫ y, η y := by
    rw [clockAverage, boundedClock_zero, Real.sqrt_zero, scaledAverage_zero]
  rw [← h1]
  have h2 := parabolicHolderBound_clockAverage ha hη hηc hφ hα hα1
  set C := (∫ y, (1 + ‖y‖) * ‖η y‖) * N
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h3 : Tendsto (fun z : ℝ × E ↦ C * parabolicDist (0, x) z ^ α) (𝓝[Ioi 0 ×ˢ univ] (0, x))
      (𝓝 0) := by
    have h4 : Continuous fun z : ℝ × E ↦ C * parabolicDist (0, x) z ^ α :=
      continuous_const.mul ((continuous_parabolicDist (0, x)).rpow_const fun _ ↦ Or.inr hα.le)
    have h5 := h4.tendsto (0, x)
    rw [parabolicDist_self, Real.zero_rpow hα.ne', mul_zero] at h5
    exact h5.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ h3
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [norm_sub_rev]
  exact HolderBound.norm_sub_le (X := ParabolicSpace E) h2 (0, x) ⟨self_mem_Ici, mem_univ _⟩ z
    ⟨(mem_Ioi.1 hz.1).le, mem_univ _⟩

/-- The function `w(t, x) = θ(t) ∫ φ(x − √θ(t) y) ρ(y) dy` with the **initial velocity** `φ`. -/
def velocityLift (a : ℝ) (ρ φ : E → ℝ) (z : ℝ × E) : ℝ :=
  boundedClock a z.1 • clockAverage a ρ φ z

/-- The differentials of the averages. -/
theorem hasFDerivAt_clockAverage (ha : 0 < a) (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (hφ : Continuous φ) {z : ℝ × E} (hz : 0 < z.1) :
    HasFDerivAt (fun x ↦ clockAverage a η φ (z.1, x))
      ((√(boundedClock a z.1))⁻¹ • clockAverage a (fderiv ℝ η) φ z) z.2 :=
  hasFDerivAt_scaledAverage hη hηc hφ (Real.sqrt_pos.2 (boundedClock_pos ha hz)) z.2

/-- **The spatial differential** is `√θ(t)` times an average. -/
theorem spaceFDeriv_velocityLift (ha : 0 < a) (hρ : ContDiff ℝ 1 ρ) (hρc : HasCompactSupport ρ)
    (hφ : Continuous φ) {z : ℝ × E} (hz : 0 < z.1) : spaceFDeriv (velocityLift a ρ φ) z =
      √(boundedClock a z.1) • clockAverage a (fderiv ℝ ρ) φ z := by
  have h1 := ((hasFDerivAt_clockAverage ha hρ hρc hφ hz).const_smul (boundedClock a z.1)).fderiv
  refine h1.trans ?_
  have h2 := boundedClock_pos ha hz
  rw [smul_smul]
  congr 1
  nth_rw 1 [← Real.mul_self_sqrt h2.le]
  rw [mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.2 h2).ne', mul_one]

/-- **The second spatial differential** is an average. -/
theorem spaceFDeriv_spaceFDeriv_velocityLift (ha : 0 < a) (hρ : ContDiff ℝ 2 ρ)
    (hρc : HasCompactSupport ρ) (hφ : Continuous φ) {z : ℝ × E} (hz : 0 < z.1) :
    spaceFDeriv (spaceFDeriv (velocityLift a ρ φ)) z =
      clockAverage a (fderiv ℝ (fderiv ℝ ρ)) φ z := by
  have h1 : (fun x ↦ spaceFDeriv (velocityLift a ρ φ) (z.1, x)) =
      fun x ↦ √(boundedClock a z.1) • clockAverage a (fderiv ℝ ρ) φ (z.1, x) := funext fun x ↦
    spaceFDeriv_velocityLift ha (hρ.of_le one_le_two) hρc hφ (z := (z.1, x)) hz
  have h2 := ((hasFDerivAt_clockAverage ha (hρ.fderiv_right (m := 1) le_rfl)
    (hρc.fderiv (𝕜 := ℝ)) hφ hz).const_smul √(boundedClock a z.1)).fderiv
  rw [spaceFDeriv, h1]
  refine h2.trans ?_
  rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 (boundedClock_pos ha hz)).ne', one_smul]

/-- **The time derivative.** -/
theorem hasDerivAt_velocityLift (ha : 0 < a) (hρ : ContDiff ℝ 1 ρ) (hρc : HasCompactSupport ρ)
    (hφ : HolderBound α N φ univ) (hα : 0 < α) {z : ℝ × E} (hz : 0 < z.1) :
    HasDerivAt (fun t ↦ velocityLift a ρ φ (t, z.2)) (Real.exp (-(z.1 / a)) •
      (clockAverage a ρ φ z + (1 / 2 : ℝ) • clockAverage a (scaleKernel ρ) φ z)) z.1 := by
  have h1 := boundedClock_pos ha hz
  have h2 := hasDerivAt_boundedClock ha z.1
  have h3 := (hasDerivAt_scaledAverage hρ hρc hφ hα (Real.sqrt_pos.2 h1) z.2).scomp z.1
    (h2.sqrt h1.ne')
  refine (h2.smul h3).congr_deriv ?_
  simp only [clockAverage, smul_eq_mul]
  have key : ∀ θ σ e p q : ℝ, 0 < σ → σ * σ = θ →
      θ * (e / (2 * σ) * (σ⁻¹ * q)) + e * p = e * (p + 1 / 2 * q) := by
    rintro _ σ e p q hσ rfl
    field_simp
    ring
  exact key _ _ _ _ _ (Real.sqrt_pos.2 h1) (Real.mul_self_sqrt h1.le)

/-! ### Regularity and initial values -/

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The Hölder bounds of the factors which depend on the time only. -/
private theorem exists_clock_bounds (ha : 0 < a) (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ P, ParabolicHolderBound α P (fun z : ℝ × E ↦ boundedClock a z.1) (Ioi 0 ×ˢ univ) ∧
      ParabolicHolderBound α P (fun z : ℝ × E ↦ √(boundedClock a z.1)) (Ioi 0 ×ˢ univ) ∧
      ParabolicHolderBound α P (fun z : ℝ × E ↦ Real.exp (-(z.1 / a))) (Ioi 0 ×ˢ univ) := by
  have h1 : ParabolicHolderBound α (2 * a + 1) (fun z : ℝ × E ↦ boundedClock a z.1)
      (Ioi 0 ×ˢ univ) :=
    parabolicHolderBound_comp_fst hα hα1 zero_le_one ha.le (fun t ht ↦ by
      rw [abs_of_pos (boundedClock_pos ha ht)]
      exact (boundedClock_lt ha t).le) (fun t ht s hs ↦ by
      rw [one_mul]
      exact abs_boundedClock_sub_le ha (mem_Ioi.1 ht).le (mem_Ioi.1 hs).le) univ
  have h2 : ParabolicHolderBound α (2 * √a + 1) (fun z : ℝ × E ↦ √(boundedClock a z.1))
      (Ioi 0 ×ˢ univ) := by
    have h3 : ∀ t : ℝ, √(boundedClock a t) ≤ √a := fun t ↦
      Real.sqrt_le_sqrt (boundedClock_lt ha t).le
    refine ⟨by positivity, fun z _ ↦ ?_, fun y hy z hz ↦ ?_⟩
    · rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      linarith [h3 z.1, Real.sqrt_nonneg a]
    · change |√(boundedClock a y.1) - √(boundedClock a z.1)| ≤
        (2 * √a + 1) * parabolicDist y z ^ α
      have h4 : |√(boundedClock a y.1) - √(boundedClock a z.1)| ≤ parabolicDist y z :=
        ((abs_sqrt_sub_sqrt_le (boundedClock_pos ha hy.1).le (boundedClock_pos ha hz.1).le).trans
          (Real.sqrt_le_sqrt (abs_boundedClock_sub_le ha (mem_Ioi.1 hy.1).le
            (mem_Ioi.1 hz.1).le))).trans (le_max_left _ _)
      have h5 := parabolicDist_nonneg y z
      rcases le_total (parabolicDist y z) 1 with h6 | h6
      · have h7 : parabolicDist y z ≤ parabolicDist y z ^ α := by
          conv_lhs => rw [← Real.rpow_one (parabolicDist y z)]
          exact Real.rpow_le_rpow_of_exponent_ge' h5 h6 hα hα1
        have h8 := Real.rpow_nonneg h5 α
        nlinarith [Real.sqrt_nonneg a]
      · have h7 := Real.one_le_rpow h6 hα
        have h8 : |√(boundedClock a y.1) - √(boundedClock a z.1)| ≤ √a :=
          abs_le.2 ⟨by linarith [h3 z.1, Real.sqrt_nonneg (boundedClock a y.1)],
            by linarith [h3 y.1, Real.sqrt_nonneg (boundedClock a z.1)]⟩
        nlinarith [Real.sqrt_nonneg a]
  have h3 : ParabolicHolderBound α (2 * 1 + a⁻¹) (fun z : ℝ × E ↦ Real.exp (-(z.1 / a)))
      (Ioi 0 ×ˢ univ) := by
    refine parabolicHolderBound_comp_fst (p := fun t ↦ Real.exp (-(t / a))) hα hα1 (by positivity)
      zero_le_one (fun t ht ↦ ?_) (fun t ht s hs ↦ ?_) univ
    · rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
      exact div_nonneg (mem_Ioi.1 ht).le ha.le
    · refine (abs_exp_neg_sub_le (div_nonneg (mem_Ioi.1 ht).le ha.le)
        (div_nonneg (mem_Ioi.1 hs).le ha.le)).trans_eq ?_
      rw [← sub_div, abs_div, abs_of_pos ha, div_eq_inv_mul]
  refine ⟨(2 * a + 1) + (2 * √a + 1) + (2 * 1 + a⁻¹),
    HolderBound.mono (X := ParabolicSpace E) h1 Subset.rfl ?_,
    HolderBound.mono (X := ParabolicSpace E) h2 Subset.rfl ?_,
    HolderBound.mono (X := ParabolicSpace E) h3 Subset.rfl ?_⟩ <;>
  linarith [Real.sqrt_nonneg a, inv_pos.2 ha]

/-- **The regularity**: the function belongs to `C^{2+α,1+α/2}((0, ∞) × E)`. -/
theorem exists_parabolicHolderTwoBound_velocityLift (ha : 0 < a) (hρ : ContDiff ℝ 2 ρ)
    (hρc : HasCompactSupport ρ) (hφ : HolderBound α N φ univ) (hα : 0 < α) (hα1 : α ≤ 1) :
    IsC21On (velocityLift a ρ φ) (Ioi 0 ×ˢ univ) ∧
      ∃ K, ParabolicHolderTwoBound α K (velocityLift a ρ φ) (Ioi 0 ×ˢ univ) := by
  have hφc := continuous_of_holderBound hφ hα
  have hρ1 : ContDiff ℝ 1 ρ := hρ.of_le one_le_two
  have hsub : Ioi (0 : ℝ) ×ˢ (univ : Set E) ⊆ Ici 0 ×ˢ univ := prod_mono Ioi_subset_Ici_self
    Subset.rfl
  have hopen : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set E)) := isOpen_Ioi.prod isOpen_univ
  have hD1 : ContDiff ℝ 1 (fderiv ℝ ρ) := hρ.fderiv_right (m := 1) le_rfl
  have hDc : HasCompactSupport (fderiv ℝ ρ) := hρc.fderiv (𝕜 := ℝ)
  obtain ⟨P, h1, h2, h3⟩ := exists_clock_bounds (E := E) ha hα.le hα1
  -- the bounds of the averages
  have k0 := (parabolicHolderBound_clockAverage ha hρ.continuous hρc hφ hα hα1).mono hsub le_rfl
  have k1 := (parabolicHolderBound_clockAverage ha hD1.continuous hDc hφ hα hα1).mono hsub le_rfl
  have k2 := (parabolicHolderBound_clockAverage ha (hD1.continuous_fderiv one_ne_zero)
    (hDc.fderiv (𝕜 := ℝ)) hφ hα hα1).mono hsub le_rfl
  have k3 := (parabolicHolderBound_clockAverage ha (continuous_scaleKernel hρ1)
    (hasCompactSupport_scaleKernel hρc) hφ hα hα1).mono hsub le_rfl
  have m0 : ParabolicHolderBound α _ (velocityLift a ρ φ) (Ioi 0 ×ˢ univ) :=
    ParabolicHolderBound.smul h1 k0
  have m1 := HolderBound.congr (X := ParabolicSpace E) (ParabolicHolderBound.smul h2 k1)
    fun z hz ↦ spaceFDeriv_velocityLift ha hρ1 hρc hφc hz.1
  have m2 := HolderBound.congr (X := ParabolicSpace E) k2
    fun z hz ↦ spaceFDeriv_spaceFDeriv_velocityLift ha hρ hρc hφc hz.1
  have m3 := HolderBound.congr (X := ParabolicSpace E) (ParabolicHolderBound.smul h3
    (HolderBound.add (X := ParabolicSpace E) k0 (HolderBound.const_smul (X := ParabolicSpace E)
      k3 (1 / 2)))) fun z hz ↦ (hasDerivAt_velocityLift ha hρ1 hρc hφ hα hz.1).deriv
  obtain ⟨K, hK⟩ := ParabolicHolderTwoBound.exists_of_bounds m0 m1 m2 m3
  refine ⟨hK.isC21On hα hopen (fun z hz ↦
    (hasDerivAt_velocityLift ha hρ1 hρc hφ hα hz.1).differentiableAt) fun z hz ↦ ?_, K, hK⟩
  have h4 : ContDiff ℝ 2 (scaledAverage ρ φ √(boundedClock a z.1)) :=
    contDiff_scaledAverage (n := 2) hρ hρc hφc (Real.sqrt_pos.2 (boundedClock_pos ha hz.1))
  exact (h4.const_smul (boundedClock a z.1)).contDiffAt

/-- **The initial values** of the function and its derivatives: `w`, `Dw` and `D²w` tend to zero,
and `∂ₜw` tends to `φ`. -/
theorem tendsto_velocityLift (ha : 0 < a) (hρ : ContDiff ℝ 2 ρ) (hρc : HasCompactSupport ρ)
    (hρ1 : ∫ y, ρ y = 1) (hφ : HolderBound α N φ univ) (hα : 0 < α) (hα1 : α ≤ 1) (x : E) :
    Tendsto (velocityLift a ρ φ) (𝓝[Ioi 0 ×ˢ univ] (0, x)) (𝓝 0) ∧
      Tendsto (spaceFDeriv (velocityLift a ρ φ)) (𝓝[Ioi 0 ×ˢ univ] (0, x)) (𝓝 0) ∧
      Tendsto (spaceFDeriv (spaceFDeriv (velocityLift a ρ φ))) (𝓝[Ioi 0 ×ˢ univ] (0, x)) (𝓝 0) ∧
      Tendsto (timeDeriv (velocityLift a ρ φ)) (𝓝[Ioi 0 ×ˢ univ] (0, x)) (𝓝 (φ x)) := by
  have hφc := continuous_of_holderBound hφ hα
  have hρ' : ContDiff ℝ 1 ρ := hρ.of_le one_le_two
  have hD1 : ContDiff ℝ 1 (fderiv ℝ ρ) := hρ.fderiv_right (m := 1) le_rfl
  have hDc : HasCompactSupport (fderiv ℝ ρ) := hρc.fderiv (𝕜 := ℝ)
  have hmem : ∀ᶠ z in 𝓝[Ioi 0 ×ˢ univ] ((0 : ℝ), x), 0 < z.1 :=
    eventually_mem_nhdsWithin.mono fun z hz ↦ hz.1
  have hclock : Tendsto (fun z : ℝ × E ↦ boundedClock a z.1) (𝓝[Ioi 0 ×ˢ univ] (0, x)) (𝓝 0) := by
    have h1 : Continuous fun z : ℝ × E ↦ boundedClock a z.1 := by
      unfold boundedClock
      fun_prop
    have h2 := h1.tendsto (0, x)
    rw [boundedClock_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have k0 := tendsto_clockAverage ha hρ.continuous hρc hφ hα hα1 x
  have k1 := tendsto_clockAverage ha hD1.continuous hDc hφ hα hα1 x
  have k2 := tendsto_clockAverage ha (hD1.continuous_fderiv one_ne_zero)
    (hDc.fderiv (𝕜 := ℝ)) hφ hα hα1 x
  have k3 := tendsto_clockAverage ha (continuous_scaleKernel hρ')
    (hasCompactSupport_scaleKernel hρc) hφ hα hα1 x
  rw [integral_scaleKernel_eq_zero hρ' hρc, smul_zero] at k3
  rw [hρ1, smul_eq_mul, mul_one] at k0
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 := hclock.smul k0
    rwa [zero_smul] at h1
  · have h1 := ((Real.continuous_sqrt.tendsto 0).comp hclock).smul k1
    rw [Real.sqrt_zero, zero_smul] at h1
    exact h1.congr' (hmem.mono fun z hz ↦ (spaceFDeriv_velocityLift ha hρ' hρc hφc hz).symm)
  · rw [integral_fderiv_eq_zero hD1 hDc, smul_zero] at k2
    exact k2.congr' (hmem.mono fun z hz ↦
      (spaceFDeriv_spaceFDeriv_velocityLift ha hρ hρc hφc hz).symm)
  · have h1 : Tendsto (fun z : ℝ × E ↦ Real.exp (-(z.1 / a))) (𝓝[Ioi 0 ×ˢ univ] (0, x))
        (𝓝 1) := by
      have h2 : Continuous fun z : ℝ × E ↦ Real.exp (-(z.1 / a)) := by fun_prop
      have h3 := h2.tendsto (0, x)
      simp only [zero_div, neg_zero, Real.exp_zero] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    have h2 := h1.smul (k0.add (k3.const_smul (1 / 2 : ℝ)))
    rw [smul_zero, add_zero, one_smul] at h2
    exact h2.congr' (hmem.mono fun z hz ↦ (hasDerivAt_velocityLift ha hρ' hρc hφ hα hz).deriv.symm)

end EllipticRegularity.Parabolic

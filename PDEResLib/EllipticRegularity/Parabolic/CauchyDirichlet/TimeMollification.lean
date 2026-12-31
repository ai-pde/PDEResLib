import Mathlib.Analysis.Calculus.ContDiff.Convolution
import PDEResLib.EllipticRegularity.Parabolic.CauchyDirichlet.SmoothData

/-!
# Mollification in time from the past
 Averages `∫ ρ(s) f(t − s, x) ds` with a smooth kernel `ρ` which vanishes for `s < 0` depend only on
the values of `f` at earlier times. They keep the parabolic Hölder bounds of `f`, are smooth in
time, and vanish up to the time zero if `f` does. Kernels with a small support give approximations.

## Main definitions

* `timeConv ρ f`: the average in time.

## Main results

* `parabolicHolderBound_timeConv`: the Hölder bound of the averages.
* `isTimeSmooth_timeConv`: the time derivatives of the averages.
* `exists_timeConv_approximation`: the approximation of Hölder functions.
-/

open Metric Set Filter Bornology TopologicalSpace MeasureTheory
open scoped Topology ContDiff

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

variable {E : Type*} [NormedAddCommGroup E] {α N : ℝ} {ρ : ℝ → ℝ} {f : ℝ × E → ℝ} {S : Set E}

/-- The **average in time** `∫ ρ(s) f(t − s, x) ds`. -/
def timeConv (ρ : ℝ → ℝ) (f : ℝ × E → ℝ) (z : ℝ × E) : ℝ := ∫ s, ρ s * f (z.1 - s, z.2)

/-- The slices in time of Hölder functions are continuous. -/
theorem ParabolicHolderBound.continuous_slice (hf : ParabolicHolderBound α N f (univ ×ˢ S))
    (hα : 0 < α) {x : E} (hx : x ∈ S) : Continuous fun t ↦ f (t, x) := by
  refine continuous_iff_continuousAt.2 fun t ↦ tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h1 : ∀ r, ‖f (r, x) - f (t, x)‖ ≤ N * √|r - t| ^ α := fun r ↦ by
    have h2 := HolderBound.norm_sub_le (X := ParabolicSpace E) hf (r, x) ⟨mem_univ _, hx⟩ (t, x)
      ⟨mem_univ _, hx⟩
    have h3 : parabolicDist (r, x) (t, x) = √|r - t| := by
      rw [parabolicDist, dist_self, max_eq_left (Real.sqrt_nonneg _)]
    exact h2.trans_eq (congrArg (fun q ↦ N * q ^ α) h3)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) h1 ?_
  have h2 : Continuous fun r : ℝ ↦ N * √|r - t| ^ α :=
    continuous_const.mul ((by fun_prop : Continuous fun r : ℝ ↦ √|r - t|).rpow_const
      fun _ ↦ Or.inr hα.le)
  simpa [Real.zero_rpow hα.ne'] using h2.tendsto t

/-- The products with kernels are integrable. -/
theorem integrable_mul_slice (hρ : Continuous ρ) (hρc : HasCompactSupport ρ)
    (hf : ParabolicHolderBound α N f (univ ×ˢ S)) (hα : 0 < α) (t : ℝ) {x : E} (hx : x ∈ S) :
    Integrable fun s ↦ ρ s * f (t - s, x) :=
  (hρ.mul ((hf.continuous_slice hα hx).comp (continuous_const.sub continuous_id))
    ).integrable_of_hasCompactSupport hρc.mul_right

/-- The bound of an integral with a kernel. -/
theorem abs_integral_mul_le (hρ : Continuous ρ) (hρc : HasCompactSupport ρ) {g : ℝ → ℝ} {r : ℝ}
    (hg : ∀ s ∈ Function.support ρ, |g s| ≤ r) : |∫ s, ρ s * g s| ≤ (∫ s, |ρ s|) * r := by
  rw [← integral_mul_const, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((hρ.integrable_of_hasCompactSupport hρc).abs.mul_const r)
    (.of_forall fun s ↦ ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  by_cases hs : ρ s = 0
  · simp [hs]
  · gcongr
    exact hg s hs

/-- **The Hölder bound of the averages.** -/
theorem parabolicHolderBound_timeConv (hρ : Continuous ρ) (hρc : HasCompactSupport ρ)
    (hf : ParabolicHolderBound α N f (univ ×ˢ S)) (hα : 0 < α) :
    ParabolicHolderBound α ((∫ s, |ρ s|) * N) (timeConv ρ f) (univ ×ˢ S) := by
  refine ⟨mul_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)
    (HolderBound.nonneg (X := ParabolicSpace E) hf), fun z hz ↦ ?_, fun y hy z hz ↦ ?_⟩
  · exact abs_integral_mul_le hρ hρc fun s _ ↦
      HolderBound.norm_le (X := ParabolicSpace E) hf (z.1 - s, z.2) ⟨mem_univ _, hz.2⟩
  · change ‖timeConv ρ f y - timeConv ρ f z‖ ≤ (∫ s, |ρ s|) * N * parabolicDist y z ^ α
    have h1 : timeConv ρ f y - timeConv ρ f z =
        ∫ s, ρ s * (f (y.1 - s, y.2) - f (z.1 - s, z.2)) := by
      change (∫ s, ρ s * f (y.1 - s, y.2)) - ∫ s, ρ s * f (z.1 - s, z.2) = _
      rw [← integral_sub (integrable_mul_slice hρ hρc hf hα _ hy.2)
        (integrable_mul_slice hρ hρc hf hα _ hz.2)]
      exact integral_congr_ae (.of_forall fun s ↦ (mul_sub _ _ _).symm)
    rw [h1, mul_assoc]
    refine abs_integral_mul_le hρ hρc fun s _ ↦ ?_
    have h2 := HolderBound.norm_sub_le (X := ParabolicSpace E) hf (y.1 - s, y.2)
      ⟨mem_univ _, hy.2⟩ (z.1 - s, z.2) ⟨mem_univ _, hz.2⟩
    have h3 : parabolicDist (y.1 - s, y.2) (z.1 - s, z.2) = parabolicDist y z := by
      simp only [parabolicDist, sub_sub_sub_cancel_right]
    exact h2.trans_eq (congrArg (fun q ↦ N * q ^ α) h3)

/-- **The time derivative of the averages.** -/
theorem hasDerivAt_timeConv (hρ : ContDiff ℝ 1 ρ) (hρc : HasCompactSupport ρ)
    (hf : ParabolicHolderBound α N f (univ ×ˢ S)) (hα : 0 < α) (t : ℝ) {x : E} (hx : x ∈ S) :
    HasDerivAt (fun r ↦ timeConv ρ f (r, x)) (timeConv (deriv ρ) f (t, x)) t :=
  hρc.hasDerivAt_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hρ
    (hf.continuous_slice hα hx).locallyIntegrable t

omit [NormedAddCommGroup E] in
/-- The averages vanish as long as the function does. -/
theorem timeConv_eq_zero (hρ : ∀ s < 0, ρ s = 0) {t : ℝ} (ht : t ≤ 0) {x : E}
    (hf : ∀ t ≤ 0, f (t, x) = 0) : timeConv ρ f (t, x) = 0 := by
  refine integral_eq_zero_of_ae (.of_forall fun s ↦ ?_)
  rcases lt_or_ge s 0 with hs | hs
  · simp [hρ s hs]
  · simp [hf (t - s) (by linarith)]

/-- **The averages with a kernel of mass one** differ from the function by at most `N ε^{α/2}`, if
the kernel vanishes outside of `(0, ε)`. -/
theorem abs_timeConv_sub_le (hρ : Continuous ρ) (hρc : HasCompactSupport ρ) (hρ0 : ∀ s, 0 ≤ ρ s)
    (hρ1 : ∫ s, ρ s = 1) {ε : ℝ} (hρε : Function.support ρ ⊆ Ioo 0 ε)
    (hf : ParabolicHolderBound α N f (univ ×ˢ S)) (hα : 0 < α) {z : ℝ × E}
    (hz : z ∈ univ ×ˢ S) : |timeConv ρ f z - f z| ≤ N * √ε ^ α := by
  have h1 : timeConv ρ f z - f z = ∫ s, ρ s * (f (z.1 - s, z.2) - f z) := by
    have h2 : f z = ∫ s, ρ s * f z := by rw [integral_mul_const, hρ1, one_mul]
    conv_lhs => rw [h2]
    rw [timeConv, ← integral_sub (integrable_mul_slice hρ hρc hf hα _ hz.2)
      ((hρ.integrable_of_hasCompactSupport hρc).mul_const _)]
    exact integral_congr_ae (.of_forall fun s ↦ (mul_sub _ _ _).symm)
  have h3 : ∫ s, |ρ s| = 1 := by
    rw [← hρ1]
    exact integral_congr_ae (.of_forall fun s ↦ abs_of_nonneg (hρ0 s))
  have h4 := abs_integral_mul_le (r := N * √ε ^ α) hρ hρc (g := fun s ↦ f (z.1 - s, z.2) - f z)
    fun s hs ↦ by
      have h5 := hρε hs
      have h6 := HolderBound.norm_sub_le (X := ParabolicSpace E) hf (z.1 - s, z.2)
        ⟨mem_univ _, hz.2⟩ z hz
      have h7 : parabolicDist (z.1 - s, z.2) z ≤ √ε := by
        rw [parabolicDist, dist_self, max_eq_left (Real.sqrt_nonneg _), sub_sub_cancel_left,
          abs_neg, abs_of_pos h5.1]
        exact Real.sqrt_le_sqrt h5.2.le
      have hN := HolderBound.nonneg (X := ParabolicSpace E) hf
      refine h6.trans (mul_le_mul_of_nonneg_left ?_ hN)
      exact Real.rpow_le_rpow (parabolicDist_nonneg _ _) h7 hα.le
  rwa [h3, one_mul, ← h1] at h4

/-- Smooth kernels of mass one with a support in `(0, ε)`. -/
theorem exists_kernel {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ (∀ s, 0 ≤ ρ s) ∧ ∫ s, ρ s = 1 ∧
      Function.support ρ ⊆ Ioo 0 ε := by
  let φ : ContDiffBump (ε / 2) := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  refine ⟨φ.normed volume, φ.contDiff_normed, φ.hasCompactSupport_normed, φ.nonneg_normed,
    φ.integral_normed, ?_⟩
  rw [φ.support_normed_eq, Real.ball_eq_Ioo]
  exact Ioo_subset_Ioo (by change 0 ≤ ε / 2 - ε / 2; linarith)
    (by change ε / 2 + ε / 2 ≤ ε; linarith)

section Smooth

variable {d : ℕ+} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}

/-- **The averages are smooth in time.** -/
theorem isTimeSmooth_timeConv (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ)
    (hρ0 : ∀ s < 0, ρ s = 0)
    (hf : ParabolicHolderBound α N f (univ ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))))) (hα : 0 < α)
    (hf0 : ∀ t ≤ 0, ∀ x ∈ Ω, f (t, x) = 0) :
    IsTimeSmooth α Ω fun k t x ↦ timeConv (iteratedDeriv k ρ) f (t, x) := by
  have hk : ∀ k, ContDiff ℝ ∞ (iteratedDeriv k ρ) := fun k ↦
    iteratedDeriv_eq_iterate (𝕜 := ℝ) (f := ρ) ▸ hρ.iterate_deriv k
  have hkc : ∀ k, HasCompactSupport (iteratedDeriv k ρ) := fun k ↦ by
    induction k with
    | zero => rwa [iteratedDeriv_zero]
    | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv
  have hk0 : ∀ k, ∀ s < 0, iteratedDeriv k ρ s = 0 := fun k ↦ by
    induction k with
    | zero => rwa [iteratedDeriv_zero]
    | succ k ih =>
      intro s hs
      rw [iteratedDeriv_succ]
      have h1 : iteratedDeriv k ρ =ᶠ[𝓝 s] fun _ ↦ 0 :=
        eventually_of_mem (Iio_mem_nhds hs) fun r hr ↦ ih r hr
      rw [h1.deriv_eq, deriv_const]
  refine ⟨fun k t ht x hx ↦ timeConv_eq_zero (hk0 k) ht fun t ht ↦ hf0 t ht x hx,
    fun k t x hx ↦ ?_, fun k ↦ ⟨(∫ s, |iteratedDeriv k ρ s|) * N, fun t ↦ ?_⟩⟩
  · have h1 := hasDerivAt_timeConv ((hk k).of_le (by norm_num)) (hkc k) hf hα t hx
    rwa [← iteratedDeriv_succ] at h1
  · exact ((parabolicHolderBound_timeConv (hk k).continuous (hkc k) hf hα).slice t).mono
      (fun x hx ↦ ⟨mem_univ _, hx⟩) le_rfl

/-- **Approximation by functions which are smooth in time**, with the same Hölder bound. -/
theorem exists_timeConv_approximation
    (hf : ParabolicHolderBound α N f (univ ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))))) (hα : 0 < α)
    (hf0 : ∀ t ≤ 0, ∀ x ∈ Ω, f (t, x) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ F, IsTimeSmooth α Ω F ∧
      ParabolicHolderBound α N (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ F 0 z.1 z.2)
        (univ ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
      ∀ z ∈ univ ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))), |F 0 z.1 z.2 - f z| ≤ N * √ε ^ α := by
  obtain ⟨ρ, h1, h2, h3, h4, h5⟩ := exists_kernel hε
  have h6 : ∫ s, |ρ s| = 1 := by
    rw [← h4]
    exact integral_congr_ae (.of_forall fun s ↦ abs_of_nonneg (h3 s))
  refine ⟨_, isTimeSmooth_timeConv h1 h2 (fun s hs ↦ ?_) hf hα hf0, ?_, fun z hz ↦ ?_⟩
  · by_contra h
    exact (h5 h).1.not_gt hs
  · have h7 := parabolicHolderBound_timeConv h1.continuous h2 hf hα
    rw [h6, one_mul] at h7
    simpa only [iteratedDeriv_zero] using h7
  · simpa only [iteratedDeriv_zero] using abs_timeConv_sub_le h1.continuous h2 h3 h4 h5 hf hα hz

end Smooth

end EllipticRegularity.Parabolic

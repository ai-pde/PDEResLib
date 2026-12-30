import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.FundamentalSolution.Gaussian
import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.FundamentalSolution.HarnackChain
import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.FundamentalSolution.Mass

/-!
# The Gaussian lower bound of the fundamental solution

The fundamental solution of `∂ₜu − ∇·(A ∇u) = 0` with bounded measurable elliptic coefficients
satisfies `Γ(t, x; s, y) ≥ c (t − s)^{−d/2} exp(−C |x − y|² / (t − s))`, where `c` and `C` depend
only on the dimension and the ellipticity constants.

## Main results

* `exists_gaussian_le_kernel`: **the Gaussian lower bound** of the fundamental solution.

## Implementation notes

The solution whose initial value is the indicator function of a small set `S` keeps the mass `|S|`.
By the Gaussian upper bound most of the mass at time `(s + t) / 2` is at distance at most a multiple
of `√(t − s)` from `S`, so that the solution is at least a multiple of `(t − s)^{−d/2} |S|` at some
point there. The Harnack inequality on the whole space gives the lower bound at `(t, x)`.

## References

* D. G. Aronson, *Bounds for the fundamental solution of a parabolic equation*, Bulletin of the
  American Mathematical Society 73 (1967), 890–896.
* E. B. Fabes, D. W. Stroock, *A new proof of Moser's parabolic Harnack inequality using the old
  ideas of Nash*, Archive for Rational Mechanics and Analysis 96 (1986), 327–338.
-/

open MeasureTheory TopologicalSpace Set Metric Filter
open scoped ENNReal Topology

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

variable {d : ℕ+} {T₀ T₁ lam Lam s r : ℝ}
  {A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
  {Γ : ℝ → ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- The integral of a Gaussian function of width `σ`. -/
private theorem integral_exp_neg_div (b : ℝ) {σ : ℝ} (hσ : 0 < σ) (y : EuclideanSpace ℝ (Fin d)) :
    ∫ w, Real.exp (-(b * (‖w - y‖ ^ 2 / σ ^ 2))) =
      σ ^ (d : ℕ) * ∫ v : EuclideanSpace ℝ (Fin d), Real.exp (-(b * ‖v‖ ^ 2)) := by
  rw [integral_sub_right_eq_self (μ := volume)
    (fun w : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-(b * (‖w‖ ^ 2 / σ ^ 2)))) y]
  have h := Measure.integral_comp_smul (volume : Measure (EuclideanSpace ℝ (Fin d)))
    (fun v ↦ Real.exp (-(b * ‖v‖ ^ 2))) σ⁻¹
  rw [finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_pos (by positivity), smul_eq_mul] at h
  rw [← h]
  refine integral_congr_ae (.of_forall fun v ↦ ?_)
  beta_reduce
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hσ.le, mul_pow, inv_pow, div_eq_inv_mul]

/-- The square integrable indicator function of a set in a ball. -/
private theorem memLp_indicator_of_subset_ball {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : MeasurableSet S) {y : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hSR : S ⊆ ball y R) :
    MemLp (S.indicator fun _ ↦ (1 : ℝ)) 2 volume :=
  memLp_indicator_const 2 hS.nullMeasurableSet 1
    (.inr ((measure_mono hSR).trans_lt measure_ball_lt_top).ne)

/-- **Conservation of mass** for the initial value `1_S`. -/
private theorem IsFundamentalSolution.integral_setIntegral_eq (h : IsFundamentalSolution T₀ T₁ A Γ)
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam 0 A 0) (hs : s ∈ Ico T₀ T₁)
    (hr : r ∈ Ioo s T₁) {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S)
    {y : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hSR : S ⊆ ball y R) :
    Integrable (fun w ↦ ∫ y, Γ s (r, w) y * S.indicator (fun _ ↦ (1 : ℝ)) y) volume ∧
      ∫ w, ∫ y, Γ s (r, w) y * S.indicator (fun _ ↦ (1 : ℝ)) y = volume.real S := by
  have hf := memLp_indicator_of_subset_ball hS hSR
  have hSf : volume S ≠ ⊤ := ((measure_mono hSR).trans_lt measure_ball_lt_top).ne
  obtain ⟨u, Du, uc, hu, hu0, h1⟩ := h.exists_isSolutionPath hA hs hf
  have h2 := hu.coeFn_ae_eq (h.continuousOn s hs _ hf) h1 hr
  have hAs := hA.mono (timeCylinder_mono hs.1 le_rfl le_rfl)
  have h3 : uc s =ᵐ[volume] S.indicator fun _ ↦ (1 : ℝ) := hu0 ▸ hf.coeFn_toLp
  have h4 : Integrable (S.indicator fun _ ↦ (1 : ℝ)) volume :=
    (integrable_indicator_iff hS).2 (integrableOn_const hSf)
  have h5 : ∀ᵐ x, ‖y‖ + R ≤ ‖x‖ → uc s x = 0 := by
    filter_upwards [h3] with x hx hx'
    rw [hx, indicator_of_notMem]
    intro h6
    have h7 := mem_ball_iff_norm.1 (hSR h6)
    linarith [norm_le_norm_add_norm_sub' x y]
  have hrT : r ∈ Icc s T₁ := Ioo_subset_Icc_self hr
  have h6 := hu.integrable hs.2 hAs (h4.congr h3.symm) hrT
  refine ⟨h6.congr h2, ?_⟩
  rw [← integral_congr_ae h2, hu.integral_eq hs.2 hAs (h4.congr h3.symm) h5 hrT,
    integral_congr_ae h3]
  exact integral_indicator_one hS

/-- **A point where the solution is large**: at time `r` the solution with initial value `1_S` is at
least `δ (r − s)^{−d/2} |S|` at some point at distance at most `M √(r − s)`. -/
private theorem exists_point_le_setIntegral (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ M δ : ℝ, 0 ≤ M ∧ 0 < δ ∧ ∀ (T₀ T₁ : ℝ)
      (A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (Γ : ℝ → ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
      IsFundamentalSolution T₀ T₁ A Γ →
      IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam 0 A 0 →
      ∀ s ∈ Ico T₀ T₁, ∀ r ∈ Ioo s T₁, ∀ (y₀ : EuclideanSpace ℝ (Fin d))
        (S : Set (EuclideanSpace ℝ (Fin d))), MeasurableSet S → S ⊆ ball y₀ √(r - s) →
        ∃ w, ‖w - y₀‖ ≤ M * √(r - s) ∧ δ * (√(r - s) ^ (d : ℕ))⁻¹ * volume.real S ≤
          ∫ y, Γ s (r, w) y * S.indicator (fun _ ↦ (1 : ℝ)) y := by
  obtain ⟨C, c, hC, hc, hup⟩ := exists_abs_le_integral_gaussian d hlam Lam
  set J := ∫ v : EuclideanSpace ℝ (Fin d), Real.exp (-(c / 4 * ‖v‖ ^ 2)) with hJ
  have hJ0 : 0 ≤ J := integral_nonneg fun v ↦ (Real.exp_pos _).le
  set K := C * Real.exp c with hK
  have hK0 : 0 < K := by positivity
  set L := Real.log (4 * K * J + 1) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith [show 0 ≤ 4 * K * J by positivity])
  have hLe : K * Real.exp (-L) * J ≤ 1 / 4 := by
    have h1 : 0 < 4 * K * J + 1 := by positivity
    rw [Real.exp_neg, hL, Real.exp_log h1, mul_right_comm, ← div_eq_mul_inv, div_le_iff₀ h1]
    linarith
  set M := √(4 / c * L) with hM
  have hM2 : M ^ 2 = 4 / c * L := Real.sq_sqrt (by positivity)
  set β := volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) with hβ
  have hM0 : 0 ≤ M := Real.sqrt_nonneg _
  have hδ0 : 0 < 4 * (M ^ (d : ℕ) * β + 1) := by positivity
  refine ⟨M, (4 * (M ^ (d : ℕ) * β + 1))⁻¹, hM0, inv_pos.2 hδ0,
    fun T₀ T₁ A Γ hΓ hA s hs r hr y₀ S hS hSR ↦ ?_⟩
  have hh : 0 < r - s := sub_pos.2 hr.1
  set σ := √(r - s) with hσ
  have hσ0 : 0 < σ := Real.sqrt_pos.2 hh
  have hσ2 : σ ^ 2 = r - s := Real.sq_sqrt hh.le
  set g : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun w ↦ ∫ y, Γ s (r, w) y * S.indicator (fun _ ↦ (1 : ℝ)) y with hg
  obtain ⟨hgi, hgS⟩ := hΓ.integral_setIntegral_eq hA hs hr hS hSR
  have hSf : volume S ≠ ⊤ := ((measure_mono hSR).trans_lt measure_ball_lt_top).ne
  set m := volume.real S with hm
  have hm0 : 0 ≤ m := measureReal_nonneg
  set δ := (4 * (M ^ (d : ℕ) * β + 1))⁻¹ with hδ
  -- the Gaussian upper bound around `y₀`
  have hpow : (r - s) ^ (-((d : ℝ) / 2)) = (σ ^ (d : ℕ))⁻¹ := by
    rw [← hσ2, ← Real.rpow_natCast σ 2, ← Real.rpow_mul hσ0.le, ← Real.rpow_natCast σ d,
      ← Real.rpow_neg hσ0.le]
    congr 1
    push_cast
    ring
  have hgu (w) : g w ≤ (σ ^ (d : ℕ))⁻¹ * m *
      (K * Real.exp (-(c / 2 * (‖w - y₀‖ ^ 2 / σ ^ 2)))) := by
    have h1 := hup T₀ T₁ A Γ hΓ hA s hs (r, w) ⟨hr, mem_univ _⟩ _
      (memLp_indicator_of_subset_ball hS hSR)
    have h2 : ∫ y, Real.exp (-(c * ‖w - y‖ ^ 2 / (r - s))) * |S.indicator (fun _ ↦ (1 : ℝ)) y| ≤
        ∫ y, S.indicator (fun _ ↦ Real.exp c *
          Real.exp (-(c / 2 * (‖w - y₀‖ ^ 2 / σ ^ 2)))) y := by
      refine integral_mono_of_nonneg (.of_forall fun y ↦ by positivity)
        ((integrable_indicator_iff hS).2 (integrableOn_const hSf)) (.of_forall fun y ↦ ?_)
      beta_reduce
      by_cases hy : y ∈ S
      · rw [indicator_of_mem hy, indicator_of_mem hy, abs_one, mul_one, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h3 : ‖y - y₀‖ ≤ σ := (mem_ball_iff_norm.1 (hSR hy)).le
        have h4 : ‖w - y₀‖ ≤ ‖w - y‖ + ‖y - y₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        have h5 : ‖w - y₀‖ ^ 2 ≤ 2 * ‖w - y‖ ^ 2 + 2 * σ ^ 2 := by
          nlinarith [sq_nonneg (‖w - y‖ - ‖y - y₀‖), norm_nonneg (w - y₀), norm_nonneg (y - y₀),
            pow_le_pow_left₀ (norm_nonneg _) h4 2, pow_le_pow_left₀ (norm_nonneg _) h3 2]
        have h6 : ‖w - y₀‖ ^ 2 / σ ^ 2 ≤ 2 * (‖w - y‖ ^ 2 / σ ^ 2) + 2 := by
          rw [div_le_iff₀ (by positivity)]
          have : ‖w - y‖ ^ 2 / σ ^ 2 * σ ^ 2 = ‖w - y‖ ^ 2 := by field_simp
          nlinarith
        rw [← hσ2, mul_div_assoc]
        nlinarith
      · rw [indicator_of_notMem hy, indicator_of_notMem hy, abs_zero, mul_zero]
    rw [integral_indicator hS, setIntegral_const, smul_eq_mul] at h2
    refine (le_abs_self _).trans (h1.trans ?_)
    rw [hpow]
    calc _ ≤ C * (σ ^ (d : ℕ))⁻¹ * (volume.real S *
          (Real.exp c * Real.exp (-(c / 2 * (‖w - y₀‖ ^ 2 / σ ^ 2))))) := by gcongr
      _ = _ := by
        rw [hK, hm]
        ring
  -- if the solution is small near `y₀`, then the mass is too small
  by_contra! hcon
  have hbd (w) : g w ≤ (σ ^ (d : ℕ))⁻¹ * m *
      ((closedBall y₀ (M * σ)).indicator (fun _ ↦ δ) w +
        K * Real.exp (-L) * Real.exp (-(c / 4 * (‖w - y₀‖ ^ 2 / σ ^ 2)))) := by
    have h0 : 0 ≤ (σ ^ (d : ℕ))⁻¹ * m := by positivity
    by_cases hw : ‖w - y₀‖ ≤ M * σ
    · rw [indicator_of_mem (mem_closedBall_iff_norm.2 hw)]
      refine (hcon w hw).le.trans ?_
      calc δ * (σ ^ (d : ℕ))⁻¹ * m = (σ ^ (d : ℕ))⁻¹ * m * (δ + 0) := by ring
        _ ≤ _ := by gcongr; positivity
    · rw [indicator_of_notMem fun h ↦ hw (mem_closedBall_iff_norm.1 h), zero_add]
      refine (hgu w).trans (mul_le_mul_of_nonneg_left ?_ h0)
      rw [mul_assoc K, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK0.le
      have h1 : M ^ 2 ≤ ‖w - y₀‖ ^ 2 / σ ^ 2 := by
        rw [le_div_iff₀ (by positivity), ← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (not_le.1 hw).le 2
      have h2 : L = c / 4 * M ^ 2 := by
        rw [hM2]
        field_simp
      rw [h2]
      nlinarith
  have hball : volume (closedBall y₀ (M * σ)) ≠ ⊤ := measure_closedBall_lt_top.ne
  have hi1 : Integrable ((closedBall y₀ (M * σ)).indicator fun _ ↦ δ) volume :=
    (integrable_indicator_iff measurableSet_closedBall).2 (integrableOn_const hball)
  have hi2 : Integrable (fun w ↦ Real.exp (-(c / 4 * (‖w - y₀‖ ^ 2 / σ ^ 2)))) volume := by
    refine ((integrable_exp_neg_mul_norm_sq (d := d) (b := c / 4 / σ ^ 2)
      (by positivity)).comp_sub_right y₀).congr (.of_forall fun w ↦ ?_)
    beta_reduce
    congr 2
    ring
  have h1 : m ≤ (σ ^ (d : ℕ))⁻¹ * m * (δ * (β * (M * σ) ^ (d : ℕ)) +
      K * Real.exp (-L) * (σ ^ (d : ℕ) * J)) := by
    have h2 := integral_mono hgi ((hi1.add (hi2.const_mul (K * Real.exp (-L)))).const_mul
      ((σ ^ (d : ℕ))⁻¹ * m)) hbd
    have h3 : volume.real (closedBall y₀ (M * σ)) = (M * σ) ^ (d : ℕ) * β := by
      rw [measureReal_def, Measure.addHaar_closedBall volume _ (by positivity),
        finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
        hβ, measureReal_def]
    rw [hgS, integral_const_mul] at h2
    simp only [Pi.add_apply] at h2
    rw [integral_add hi1 (hi2.const_mul _), integral_const_mul, integral_exp_neg_div _ hσ0,
      integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, h3] at h2
    refine h2.trans_eq ?_
    ring
  have hm1 : m ≤ m * (δ * (M ^ (d : ℕ) * β) + K * Real.exp (-L) * J) := by
    refine h1.trans_eq ?_
    rw [mul_pow]
    field_simp
  have h2 : δ * (M ^ (d : ℕ) * β) ≤ 1 / 4 := by
    rw [hδ, inv_mul_le_iff₀ hδ0]
    linarith
  have hm2 : m = 0 := by nlinarith
  have h3 := hcon y₀ (by simpa using by positivity)
  rw [hm2, mul_zero] at h3
  exact absurd h3 (not_lt.2 (hΓ.integral_mul_nonneg hA hs ⟨hr, mem_univ _⟩
    (memLp_indicator_of_subset_ball hS hSR) (indicator_nonneg fun _ _ ↦ zero_le_one)))

/-- The lower bound for the integrals over small sets. -/
private theorem exists_le_setIntegral (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (T₀ T₁ : ℝ)
      (A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (Γ : ℝ → ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
      IsFundamentalSolution T₀ T₁ A Γ →
      IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam 0 A 0 →
      ∀ s ∈ Ico T₀ T₁, ∀ z ∈ Ioo s T₁ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d))),
      ∀ (y₀ : EuclideanSpace ℝ (Fin d)) (S : Set (EuclideanSpace ℝ (Fin d))), MeasurableSet S →
        S ⊆ ball y₀ √((z.1 - s) / 2) →
        c * (√((z.1 - s) / 2) ^ (d : ℕ))⁻¹ *
          Real.exp (-(C * (‖z.2 - y₀‖ ^ 2 / ((z.1 - s) / 2)))) * volume.real S ≤
            ∫ y in S, Γ s z y := by
  obtain ⟨M, δ, hM, hδ, hpt⟩ := exists_point_le_setIntegral d hlam Lam
  obtain ⟨C, K, hC, hK, hH⟩ := exists_harnack_whole_space d hlam Lam
  refine ⟨δ * (C * Real.exp (2 * K * M ^ 2))⁻¹, 2 * K, by positivity, by positivity,
    fun T₀ T₁ A Γ hΓ hA s hs z hz y₀ S hS hSR ↦ ?_⟩
  obtain ⟨⟨hz1, hz2⟩, -⟩ := hz
  set h := (z.1 - s) / 2 with hh
  have hh0 : 0 < h := by
    rw [hh]
    linarith
  have hrs : s + h - s = h := add_sub_cancel_left s h
  have hr : s + h ∈ Ioo s T₁ := ⟨by linarith, by linarith⟩
  obtain ⟨w, hw, hle⟩ := hpt T₀ T₁ A Γ hΓ hA s hs (s + h) hr y₀ S hS (by rwa [hrs])
  rw [hrs] at hw hle
  have hf := memLp_indicator_of_subset_ball hS hSR
  obtain ⟨u, Du, uc, hu, -, h1⟩ := hΓ.exists_isSolutionPath hA hs hf
  have h2 := hH s T₁ A u _ Du hu.isWeakSolution (hA.mono (timeCylinder_mono hs.1 le_rfl le_rfl))
    (hΓ.continuousOn s hs _ hf) h1
    (fun z hz ↦ hΓ.integral_mul_nonneg hA hs hz hf (indicator_nonneg fun _ _ ↦ zero_le_one))
    (s + h) z.1 w z.2 (by linarith) (by linarith) hz2
  rw [show z.1 - (s + h) = h by linarith] at h2
  have h3 := hle.trans h2
  have e : ∫ y, Γ s (z.1, z.2) y * S.indicator (fun _ ↦ (1 : ℝ)) y = ∫ y in S, Γ s z y := by
    rw [← integral_indicator hS]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ S <;> simp [hy]
  rw [e] at h3
  have hI : 0 ≤ ∫ y in S, Γ s z y := by
    rw [← e]
    exact hΓ.integral_mul_nonneg hA hs ⟨⟨hz1, hz2⟩, mem_univ _⟩ hf
      (indicator_nonneg fun _ _ ↦ zero_le_one)
  -- the distance of the points
  set q := ‖z.2 - y₀‖ ^ 2 / h with hq
  have h4 : ‖z.2 - w‖ ^ 2 / h ≤ 2 * q + 2 * M ^ 2 := by
    have j1 : ‖z.2 - w‖ ≤ ‖z.2 - y₀‖ + ‖w - y₀‖ := by
      rw [norm_sub_rev w y₀]
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    have j2 : ‖w - y₀‖ ^ 2 ≤ M ^ 2 * h := by
      refine (pow_le_pow_left₀ (norm_nonneg _) hw 2).trans_eq ?_
      rw [mul_pow, Real.sq_sqrt hh0.le]
    have j3 : q * h = ‖z.2 - y₀‖ ^ 2 := by
      rw [hq]
      field_simp
    rw [div_le_iff₀ hh0]
    nlinarith [sq_nonneg (‖z.2 - y₀‖ - ‖w - y₀‖), pow_le_pow_left₀ (norm_nonneg _) j1 2]
  have h5 : Real.exp (K * (‖z.2 - w‖ ^ 2 / h)) ≤
      Real.exp (2 * K * M ^ 2) * Real.exp (2 * K * q) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_left h4 hK.le).trans_eq ?_)
    ring
  have h6 : δ * (√h ^ (d : ℕ))⁻¹ * volume.real S ≤
      C * (Real.exp (2 * K * M ^ 2) * Real.exp (2 * K * q)) * ∫ y in S, Γ s z y :=
    h3.trans (by gcongr)
  calc _ = (C * Real.exp (2 * K * M ^ 2) * Real.exp (2 * K * q))⁻¹ *
        (δ * (√h ^ (d : ℕ))⁻¹ * volume.real S) := by
        rw [Real.exp_neg, mul_inv (C * _)]
        ring
    _ ≤ _ := by
        rw [inv_mul_le_iff₀ (by positivity)]
        exact h6.trans_eq (by ring)

/-- **The Gaussian lower bound of the fundamental solution**, due to Aronson:
`Γ(t, x; s, y) ≥ c (t − s)^{−d/2} exp(−C |x − y|² / (t − s))` for almost every `y`, where `c` and
`C` depend only on the dimension and the ellipticity constants. -/
theorem exists_gaussian_le_kernel (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (T₀ T₁ : ℝ)
      (A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (Γ : ℝ → ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
      IsFundamentalSolution T₀ T₁ A Γ →
      IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam 0 A 0 →
      ∀ s ∈ Ico T₀ T₁, ∀ z ∈ Ioo s T₁ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d))),
        ∀ᵐ y, c * (z.1 - s) ^ (-((d : ℝ) / 2)) * Real.exp (-(C * ‖z.2 - y‖ ^ 2 / (z.1 - s))) ≤
          Γ s z y := by
  obtain ⟨c, C, hc, hC, hle⟩ := exists_le_setIntegral d hlam Lam
  refine ⟨c * Real.exp (-(2 * C)), 4 * C, by positivity, by positivity,
    fun T₀ T₁ A Γ hΓ hA s hs z hz ↦ ?_⟩
  have hτ : 0 < z.1 - s := sub_pos.2 hz.1.1
  set h := (z.1 - s) / 2 with hh
  have hh0 : 0 < h := half_pos hτ
  set R := √h with hR
  have hR0 : 0 < R := Real.sqrt_pos.2 hh0
  have hR2 : R ^ 2 = h := Real.sq_sqrt hh0.le
  set G : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ c * Real.exp (-(2 * C)) *
    (z.1 - s) ^ (-((d : ℝ) / 2)) * Real.exp (-(4 * C * ‖z.2 - y‖ ^ 2 / (z.1 - s))) with hG
  have hGc : Continuous G := by fun_prop
  have hpow : (z.1 - s) ^ (-((d : ℝ) / 2)) ≤ (R ^ (d : ℕ))⁻¹ := by
    have h1 : (R ^ (d : ℕ))⁻¹ = h ^ (-((d : ℝ) / 2)) := by
      rw [← hR2, ← Real.rpow_natCast R 2, ← Real.rpow_mul hR0.le, ← Real.rpow_natCast R d,
        ← Real.rpow_neg hR0.le]
      congr 1
      push_cast
      ring
    rw [h1]
    exact Real.rpow_le_rpow_of_nonpos hh0 (by linarith) (by
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg _
      linarith)
  -- the bound on balls
  have key (y₀ : EuclideanSpace ℝ (Fin d)) : ∀ᵐ y ∂volume.restrict (ball y₀ R), G y ≤ Γ s z y := by
    have hΓi : IntegrableOn (Γ s z) (ball y₀ R) :=
      (hΓ.integral_le_one hA hs hz).1.integrableOn
    have hGi : IntegrableOn G (ball y₀ R) :=
      (hGc.continuousOn.integrableOn_compact (isCompact_closedBall y₀ R)).mono_set
        ball_subset_closedBall
    refine ae_le_of_forall_setIntegral_le hGi hΓi fun S hS _ ↦ ?_
    rw [Measure.restrict_restrict hS]
    have hS' := hS.inter (measurableSet_ball (x := y₀) (ε := R))
    have hSf : volume (S ∩ ball y₀ R) ≠ ⊤ :=
      ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
    refine le_trans ?_ (hle T₀ T₁ A Γ hΓ hA s hs z hz y₀ _ hS' inter_subset_right)
    rw [mul_comm _ (volume.real _), ← smul_eq_mul, ← setIntegral_const]
    refine setIntegral_mono_on (hGi.mono_set inter_subset_right) (integrableOn_const hSf) hS'
      fun y hy ↦ ?_
    have h1 : ‖y - y₀‖ ≤ R := (mem_ball_iff_norm.1 hy.2).le
    have h2 : ‖z.2 - y₀‖ ≤ ‖z.2 - y‖ + ‖y - y₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    have h3 : ‖z.2 - y₀‖ ^ 2 ≤ 2 * ‖z.2 - y‖ ^ 2 + 2 * h := by
      nlinarith [sq_nonneg (‖z.2 - y‖ - ‖y - y₀‖), pow_le_pow_left₀ (norm_nonneg _) h2 2,
        pow_le_pow_left₀ (norm_nonneg _) h1 2]
    have h4 : ‖z.2 - y₀‖ ^ 2 / h ≤ 2 * (‖z.2 - y‖ ^ 2 / h) + 2 := by
      have e : ‖z.2 - y‖ ^ 2 / h * h = ‖z.2 - y‖ ^ 2 := by field_simp
      rw [div_le_iff₀ hh0]
      linarith
    have h5 : 4 * C * ‖z.2 - y‖ ^ 2 / (z.1 - s) = 2 * C * (‖z.2 - y‖ ^ 2 / h) := by
      rw [hh]
      field_simp
      ring
    have h6 : Real.exp (-(2 * C)) * Real.exp (-(4 * C * ‖z.2 - y‖ ^ 2 / (z.1 - s))) ≤
        Real.exp (-(C * (‖z.2 - y₀‖ ^ 2 / h))) := by
      rw [← Real.exp_add, h5]
      refine Real.exp_le_exp.2 ?_
      nlinarith [mul_le_mul_of_nonneg_left h4 hC.le]
    calc G y = c * (z.1 - s) ^ (-((d : ℝ) / 2)) *
          (Real.exp (-(2 * C)) * Real.exp (-(4 * C * ‖z.2 - y‖ ^ 2 / (z.1 - s)))) := by
          rw [hG]
          ring
      _ ≤ _ := by gcongr
  -- countably many balls cover the space
  have h1 : ∀ᵐ y, ∀ n : ℕ, y ∈ ball (denseSeq (EuclideanSpace ℝ (Fin d)) n) R → G y ≤ Γ s z y :=
    ae_all_iff.2 fun n ↦ (ae_restrict_iff' measurableSet_ball).1 (key _)
  filter_upwards [h1] with y hy
  obtain ⟨n, hn⟩ := (denseRange_denseSeq (EuclideanSpace ℝ (Fin d))).exists_dist_lt y hR0
  exact hy n hn

end EllipticRegularity.Parabolic

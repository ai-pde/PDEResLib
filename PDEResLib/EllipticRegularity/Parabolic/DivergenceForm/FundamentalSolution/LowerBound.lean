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
  have h := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (EuclideanSpace ℝ (Fin d)))
    (fun v ↦ Real.exp (-(b * ‖v‖ ^ 2))) hσ.le
  simpa [norm_smul, mul_pow, div_eq_inv_mul] using h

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

/-- The pointwise bound in `exists_point_le_of_integral_eq`: outside the ball of radius `M σ` half
of the exponent gives the factor `exp(−c M²/2)`. -/
private theorem le_indicator_add_gaussian {c K M δ σ m g : ℝ} {w y₀ : EuclideanSpace ℝ (Fin d)}
    (hc : 0 < c) (hM : 0 ≤ M) (hσ : 0 < σ) (hm : 0 < m)
    (hg : g ≤ (σ ^ (d : ℕ))⁻¹ * m * (K * Real.exp (-(c * (‖w - y₀‖ ^ 2 / σ ^ 2)))))
    (hcon : ‖w - y₀‖ ≤ M * σ → g < δ * (σ ^ (d : ℕ))⁻¹ * m) :
    g ≤ (σ ^ (d : ℕ))⁻¹ * m * ((closedBall y₀ (M * σ)).indicator (fun _ ↦ δ) w +
      |K| * Real.exp (-(c / 2 * M ^ 2)) * Real.exp (-(c / 2 * (‖w - y₀‖ ^ 2 / σ ^ 2)))) := by
  by_cases hw : ‖w - y₀‖ ≤ M * σ
  · rw [indicator_of_mem (mem_closedBall_iff_norm.2 hw)]
    calc g ≤ (σ ^ (d : ℕ))⁻¹ * m * (δ + 0) := (hcon hw).le.trans_eq (by ring)
      _ ≤ _ := by gcongr; positivity
  · rw [indicator_of_notMem fun h ↦ hw (mem_closedBall_iff_norm.1 h), zero_add, mul_assoc |K|,
      ← Real.exp_add]
    have h1 : M ^ 2 ≤ ‖w - y₀‖ ^ 2 / σ ^ 2 := by
      rw [le_div_iff₀ (by positivity), ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (not_le.1 hw).le 2
    refine hg.trans ?_
    gcongr
    · exact le_abs_self K
    · nlinarith

/-- **A function below a Gaussian function takes large values near its centre**: if `∫ g = m` and
`g(w) ≤ K σ^{−d} m exp(−c |w − y₀|² / σ²)`, then `g(w) ≥ δ σ^{−d} m` at some point with
`|w − y₀| ≤ M σ`, where `M` and `δ` depend only on `K`, `c` and the dimension. -/
private theorem exists_point_le_of_integral_eq (d : ℕ+) {c : ℝ} (hc : 0 < c) (K : ℝ) :
    ∃ M δ : ℝ, 0 ≤ M ∧ 0 < δ ∧ ∀ (σ m : ℝ) (y₀ : EuclideanSpace ℝ (Fin d))
      (g : EuclideanSpace ℝ (Fin d) → ℝ), 0 < σ → 0 < m → Integrable g → ∫ w, g w = m →
      (∀ w, g w ≤ (σ ^ (d : ℕ))⁻¹ * m * (K * Real.exp (-(c * (‖w - y₀‖ ^ 2 / σ ^ 2))))) →
      ∃ w, ‖w - y₀‖ ≤ M * σ ∧ δ * (σ ^ (d : ℕ))⁻¹ * m ≤ g w := by
  set J := ∫ v : EuclideanSpace ℝ (Fin d), Real.exp (-(c / 2 * ‖v‖ ^ 2))
  have hlim : Tendsto (fun M : ℝ ↦ |K| * Real.exp (-(c / 2 * M ^ 2)) * J) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_pow_atTop two_ne_zero).const_mul_atTop (half_pos hc))).const_mul |K|).mul_const J
  obtain ⟨M, hM, hMJ⟩ := ((eventually_ge_atTop 0).and
    (hlim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))).exists
  set β := volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hδ : 0 < 4 * (M ^ (d : ℕ) * β + 1) := by positivity
  refine ⟨M, (4 * (M ^ (d : ℕ) * β + 1))⁻¹, hM, inv_pos.2 hδ,
    fun σ m y₀ g hσ hm hgi hgm hg ↦ ?_⟩
  set δ := (4 * (M ^ (d : ℕ) * β + 1))⁻¹ with hδd
  by_contra! hcon
  have hi1 : Integrable ((closedBall y₀ (M * σ)).indicator fun _ ↦ δ) volume :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const measure_closedBall_lt_top.ne)
  have hi2 : Integrable (fun w ↦ Real.exp (-(c / 2 * (‖w - y₀‖ ^ 2 / σ ^ 2)))) volume := by
    refine ((integrable_exp_neg_mul_norm_sq (d := d) (b := c / 2 / σ ^ 2)
      (by positivity)).comp_sub_right y₀).congr (.of_forall fun w ↦ ?_)
    beta_reduce
    congr 2
    ring
  have h2 := integral_mono hgi ((hi1.add (hi2.const_mul (|K| * Real.exp (-(c / 2 * M ^ 2))))
    ).const_mul ((σ ^ (d : ℕ))⁻¹ * m)) fun w ↦
      le_indicator_add_gaussian hc hM hσ hm (hg w) (hcon w)
  simp only [Pi.add_apply] at h2
  rw [hgm, integral_const_mul, integral_add hi1 (hi2.const_mul _), integral_const_mul,
    integral_exp_neg_div _ hσ, integral_indicator measurableSet_closedBall, setIntegral_const,
    smul_eq_mul, Measure.addHaar_real_closedBall volume _ (by positivity),
    finrank_euclideanSpace_fin] at h2
  have h3 : m ≤ m * (δ * (M ^ (d : ℕ) * β) + |K| * Real.exp (-(c / 2 * M ^ 2)) * J) := by
    refine h2.trans_eq ?_
    change (σ ^ (d : ℕ))⁻¹ * m * ((M * σ) ^ (d : ℕ) * β * δ +
      |K| * Real.exp (-(c / 2 * M ^ 2)) * (σ ^ (d : ℕ) * J)) = _
    rw [mul_pow]
    field_simp
  have h4 : δ * (M ^ (d : ℕ) * β) ≤ 1 / 4 := by
    rw [hδd, inv_mul_le_iff₀ hδ]
    linarith
  nlinarith

/-- The Gaussian upper bound of the solution with initial value `1_S`, for a set `S` in the ball of
radius `√(r − s)` around `y₀`. -/
private theorem exists_setIntegral_le_gaussian (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ K c : ℝ, 0 < c ∧ ∀ (T₀ T₁ : ℝ)
      (A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (Γ : ℝ → ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
      IsFundamentalSolution T₀ T₁ A Γ →
      IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam 0 A 0 →
      ∀ s ∈ Ico T₀ T₁, ∀ r ∈ Ioo s T₁, ∀ (y₀ : EuclideanSpace ℝ (Fin d))
        (S : Set (EuclideanSpace ℝ (Fin d))), MeasurableSet S → S ⊆ ball y₀ √(r - s) → ∀ w,
        ∫ y, Γ s (r, w) y * S.indicator (fun _ ↦ (1 : ℝ)) y ≤
          (√(r - s) ^ (d : ℕ))⁻¹ * volume.real S *
            (K * Real.exp (-(c * (‖w - y₀‖ ^ 2 / √(r - s) ^ 2)))) := by
  obtain ⟨C, c, hC, hc, hup⟩ := exists_abs_le_integral_gaussian d hlam Lam
  refine ⟨C * Real.exp c, c / 2, half_pos hc, fun T₀ T₁ A Γ hΓ hA s hs r hr y₀ S hS hSR w ↦ ?_⟩
  have hh : 0 < r - s := sub_pos.2 hr.1
  have h1 := hup T₀ T₁ A Γ hΓ hA s hs (r, w) ⟨hr, mem_univ _⟩ _
    (memLp_indicator_of_subset_ball hS hSR)
  have h2 : ∫ y, Real.exp (-(c * ‖w - y‖ ^ 2 / (r - s))) * |S.indicator (fun _ ↦ (1 : ℝ)) y| ≤
      ∫ y, S.indicator (fun _ ↦ Real.exp (c - c / 2 * (‖w - y₀‖ ^ 2 / (r - s)))) y := by
    refine integral_mono_of_nonneg (.of_forall fun y ↦ by positivity)
      ((integrable_indicator_iff hS).2 (integrableOn_const
        ((measure_mono hSR).trans_lt measure_ball_lt_top).ne)) (.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ S
    · have h3 := norm_sub_sq_div_le (x := w) (y := y) (z := y₀) (K := 1) hh (by
        rw [one_mul, ← Real.sq_sqrt hh.le]
        exact pow_le_pow_left₀ (norm_nonneg _) (mem_ball_iff_norm.1 (hSR hy)).le 2)
      simp only [indicator_of_mem hy, abs_one, mul_one, mul_div_assoc]
      exact Real.exp_le_exp.2 (by nlinarith)
    · simp [indicator_of_notMem hy]
  rw [integral_indicator hS, setIntegral_const, smul_eq_mul] at h2
  refine (le_abs_self _).trans (h1.trans ?_)
  rw [Real.rpow_neg hh.le, Real.rpow_div_two_eq_sqrt _ hh.le, Real.rpow_natCast, Real.sq_sqrt hh.le]
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
  rw [sub_eq_add_neg c, Real.exp_add]
  ring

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
  obtain ⟨K, c, hc, hup⟩ := exists_setIntegral_le_gaussian d hlam Lam
  obtain ⟨M, δ, hM, hδ, hpt⟩ := exists_point_le_of_integral_eq d hc K
  refine ⟨M, δ, hM, hδ, fun T₀ T₁ A Γ hΓ hA s hs r hr y₀ S hS hSR ↦ ?_⟩
  obtain ⟨hgi, hgS⟩ := hΓ.integral_setIntegral_eq hA hs hr hS hSR
  rcases (measureReal_nonneg (μ := volume) (s := S)).eq_or_lt with hm | hm
  · refine ⟨y₀, by simpa using by positivity, ?_⟩
    rw [← hm, mul_zero]
    exact hΓ.integral_mul_nonneg hA hs ⟨hr, mem_univ _⟩ (memLp_indicator_of_subset_ball hS hSR)
      (indicator_nonneg fun _ _ ↦ zero_le_one)
  · exact hpt _ _ y₀ _ (Real.sqrt_pos.2 (sub_pos.2 hr.1)) hm hgi hgS
      (hup T₀ T₁ A Γ hΓ hA s hs r hr y₀ S hS hSR)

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
  have hh0 : 0 < h := half_pos (sub_pos.2 hz1)
  have hrs : s + h - s = h := add_sub_cancel_left s h
  obtain ⟨w, hw, hle⟩ := hpt T₀ T₁ A Γ hΓ hA s hs (s + h) ⟨by linarith, by linarith⟩ y₀ S hS
    (by rwa [hrs])
  rw [hrs] at hw hle
  have hf := memLp_indicator_of_subset_ball hS hSR
  have hpos {z : ℝ × EuclideanSpace ℝ (Fin d)}
      (hz : z ∈ Ioo s T₁ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d)))) :=
    hΓ.integral_mul_nonneg hA hs hz hf (indicator_nonneg fun _ _ ↦ zero_le_one)
  obtain ⟨u, Du, uc, hu, -, h1⟩ := hΓ.exists_isSolutionPath hA hs hf
  have h2 := hH s T₁ A u _ Du hu.isWeakSolution (hA.mono (timeCylinder_mono hs.1 le_rfl le_rfl))
    (hΓ.continuousOn s hs _ hf) h1 (fun z hz ↦ hpos hz)
    (s + h) z.1 w z.2 (by linarith) (by linarith) hz2
  rw [show z.1 - (s + h) = h by linarith] at h2
  have e : ∫ y, Γ s (z.1, z.2) y * S.indicator (fun _ ↦ (1 : ℝ)) y = ∫ y in S, Γ s z y :=
    integral_mul_indicator_one hS _
  have hI := hpos (z := z) ⟨⟨hz1, hz2⟩, mem_univ _⟩
  rw [e] at h2 hI
  -- the distance of the points
  have h4 := norm_sub_sq_div_le (x := z.2) (y := y₀) (z := w) (K := M ^ 2) hh0 (by
    simpa only [norm_sub_rev, mul_pow, Real.sq_sqrt hh0.le] using
      pow_le_pow_left₀ (norm_nonneg _) hw 2)
  have h5 : Real.exp (K * (‖z.2 - w‖ ^ 2 / h)) ≤
      Real.exp (2 * K * M ^ 2) * Real.exp (2 * K * (‖z.2 - y₀‖ ^ 2 / h)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_left h4 hK.le).trans_eq (by ring))
  calc _ = (C * (Real.exp (2 * K * M ^ 2) * Real.exp (2 * K * (‖z.2 - y₀‖ ^ 2 / h))))⁻¹ *
        (δ * (√h ^ (d : ℕ))⁻¹ * volume.real S) := by
        rw [Real.exp_neg, ← mul_assoc C, mul_inv (C * _)]
        ring
    _ ≤ _ := (inv_mul_le_iff₀ (by positivity)).2 (hle.trans (h2.trans (by gcongr)))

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
  have hR0 : 0 < √h := Real.sqrt_pos.2 hh0
  set G : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ c * Real.exp (-(2 * C)) *
    (z.1 - s) ^ (-((d : ℝ) / 2)) * Real.exp (-(4 * C * ‖z.2 - y‖ ^ 2 / (z.1 - s)))
  have hGc : Continuous G := by fun_prop
  have hpow : (z.1 - s) ^ (-((d : ℝ) / 2)) ≤ (√h ^ (d : ℕ))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_div_two_eq_sqrt _ hh0.le, ← Real.rpow_neg hh0.le]
    exact Real.rpow_le_rpow_of_nonpos hh0 (by linarith) (neg_nonpos.2 (by positivity))
  -- the bound on balls
  have key (y₀ : EuclideanSpace ℝ (Fin d)) :
      ∀ᵐ y ∂volume.restrict (ball y₀ √h), G y ≤ Γ s z y := by
    have hGi : IntegrableOn G (ball y₀ √h) :=
      (hGc.continuousOn.integrableOn_compact (isCompact_closedBall y₀ _)).mono_set
        ball_subset_closedBall
    refine ae_le_of_forall_setIntegral_le hGi (hΓ.integral_le_one hA hs hz).1.integrableOn
      fun S hS _ ↦ ?_
    rw [Measure.restrict_restrict hS]
    have hS' := hS.inter (measurableSet_ball (x := y₀) (ε := √h))
    refine le_trans ?_ (hle T₀ T₁ A Γ hΓ hA s hs z hz y₀ _ hS' inter_subset_right)
    rw [mul_comm _ (volume.real _), ← smul_eq_mul, ← setIntegral_const]
    refine setIntegral_mono_on (hGi.mono_set inter_subset_right) (integrableOn_const
      ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne) hS' fun y hy ↦ ?_
    have h4 := norm_sub_sq_div_le (x := z.2) (y := y) (z := y₀) (K := 1) hh0 (by
      rw [one_mul, ← Real.sq_sqrt hh0.le]
      exact pow_le_pow_left₀ (norm_nonneg _) (mem_ball_iff_norm.1 hy.2).le 2)
    have h5 : 4 * C * ‖z.2 - y‖ ^ 2 / (z.1 - s) = 2 * C * (‖z.2 - y‖ ^ 2 / h) := by
      rw [hh]
      field_simp
      ring
    have h6 : Real.exp (-(2 * C)) * Real.exp (-(4 * C * ‖z.2 - y‖ ^ 2 / (z.1 - s))) ≤
        Real.exp (-(C * (‖z.2 - y₀‖ ^ 2 / h))) := by
      rw [← Real.exp_add, h5]
      exact Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left h4 hC.le])
    calc G y = c * (z.1 - s) ^ (-((d : ℝ) / 2)) *
          (Real.exp (-(2 * C)) * Real.exp (-(4 * C * ‖z.2 - y‖ ^ 2 / (z.1 - s)))) := by ring
      _ ≤ _ := by gcongr
  rw [← Measure.restrict_univ (μ := volume)]
  exact ae_restrict_of_forall_nhds .univ fun y _ ↦ ⟨_, ball_mem_nhds y hR0, key y⟩

end EllipticRegularity.Parabolic

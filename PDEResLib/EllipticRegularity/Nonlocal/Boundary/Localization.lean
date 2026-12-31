import PDEResLib.EllipticRegularity.Nonlocal.Boundary.Growth
import PDEResLib.EllipticRegularity.Nonlocal.Schauder.Nonlinear

/-!
# Scaling, localization, and interior estimates with growth

For operators with homogeneous kernels, viscosity solutions are preserved by dilations, and a
solution `u` can be replaced by `u − w` with a function `w` which vanishes in the region considered,
if `L w` is added to the right-hand side. This gives an interior estimate of order `s` for solutions
which are not bounded on the whole space, but satisfy `|u(z)| ≤ M (1 + |z|)^s`.

## Main results

* `IsNonlocalUpperSub.comp_affine`, `IsNonlocalLowerSuper.comp_affine`: dilations.
* `IsNonlocalUpperSub.sub_of_eqOn_zero`: localization.
* `exists_abs_sub_le_of_growth`: the interior estimate with growth.
-/

open MeasureTheory Metric Set Filter Topology PDEResLib
open scoped fwdDiff

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {σ s lam Lam : ℝ} {k f u w : EuclideanSpace ℝ (Fin d) → ℝ}
  {I : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
  {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-! ### Restriction and dilations -/

/-- Subsolutions on smaller sets with smaller right-hand sides. -/
theorem IsNonlocalUpperSub.mono (h : IsNonlocalUpperSub σ I f Ω u) {Ω' : Set E} (hΩ : Ω' ⊆ Ω)
    {g : E → ℝ} (hg : ∀ x ∈ Ω', g x ≤ f x) : IsNonlocalUpperSub σ I g Ω' u :=
  ⟨h.1, h.2.1.mono hΩ, fun x hx N hN hxN hNΩ φ hφ hM hφx hle ↦
    (hg x hx).trans (h.2.2 x (hΩ hx) N hN hxN (hNΩ.trans hΩ) φ hφ hM hφx hle)⟩

/-- Supersolutions on smaller sets with larger right-hand sides. -/
theorem IsNonlocalLowerSuper.mono (h : IsNonlocalLowerSuper σ I f Ω u) {Ω' : Set E} (hΩ : Ω' ⊆ Ω)
    {g : E → ℝ} (hg : ∀ x ∈ Ω', f x ≤ g x) : IsNonlocalLowerSuper σ I g Ω' u :=
  ⟨h.1, h.2.1.mono hΩ, fun x hx N hN hxN hNΩ φ hφ hM hφx hle ↦
    (h.2.2 x (hΩ hx) N hN hxN (hNΩ.trans hΩ) φ hφ hM hφx hle).trans (hg x hx)⟩

/-- **Dilations of subsolutions**: `J` is the operator `I` in the dilated variables. For `J = I` the
operator is homogeneous of order `σ`. -/
theorem IsNonlocalUpperSub.comp_affine (hσ : 0 ≤ σ) (hu : IsNonlocalUpperSub σ I f Ω u) (a : E)
    {r : ℝ} (hr : 0 < r) {J : (E → ℝ) → E → ℝ}
    (hI : ∀ (v : E → ℝ) (z : E), J (fun y ↦ v (a + r • y)) z = r ^ σ * I v (a + r • z))
    {Ω' : Set E} (hΩ : ∀ z ∈ Ω', a + r • z ∈ Ω) :
    IsNonlocalUpperSub σ J (fun z ↦ r ^ σ * f (a + r • z)) Ω' fun z ↦ u (a + r • z) := by
  classical
  refine ⟨hu.1.comp_affine hσ a hr, fun x hx c hc ↦ ?_,
    fun x hx N hN hxN hNΩ φ hφ ⟨M, hM⟩ hφx hφu ↦ ?_⟩
  · have h1 : Tendsto (fun y : E ↦ a + r • y) (𝓝[Ω'] x) (𝓝[Ω] (a + r • x)) :=
      tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous fun y : E ↦ a + r • y).tendsto
      x).mono_left
        nhdsWithin_le_nhds, eventually_of_mem self_mem_nhdsWithin hΩ⟩
    exact h1.eventually (hu.2.1 _ (hΩ x hx) c hc)
  · set S : E → E := fun y ↦ r⁻¹ • (y - a) with hS
    have hSa : ∀ y : E, S (a + r • y) = y := fun y ↦ by
      simp [S, smul_smul, inv_mul_cancel₀ hr.ne']
    have haS : ∀ y : E, a + r • S y = y := fun y ↦ by
      simp [S, smul_smul, mul_inv_cancel₀ hr.ne']
    have hc : ContDiff ℝ 2 S := by fun_prop
    have h1 := hu.2.2 (a + r • x) (hΩ x hx) (S ⁻¹' N) (hN.preimage hc.continuous)
      (by rwa [mem_preimage, hSa]) (fun y hy ↦ by simpa only [haS] using hΩ _ (hNΩ hy))
      (fun y ↦ φ (S y)) (hφ.comp hc.contDiffOn fun y hy ↦ hy) ⟨M, fun y hy ↦ hM _ hy⟩
      (by simpa only [hSa] using hφx) fun y hy ↦ by simpa only [haS] using hφu _ hy
    have h2 : N.piecewise φ (fun z ↦ u (a + r • z)) =
        fun y ↦ (S ⁻¹' N).piecewise (fun y ↦ φ (S y)) u (a + r • y) := by
      funext y
      by_cases hy : y ∈ N <;> simp [hy, hSa]
    have h3 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hr.le σ)
    rw [← hI, ← h2] at h3
    exact h3

/-- **Dilations of supersolutions**: `J` is the operator `I` in the dilated variables. For `J = I`
the operator is homogeneous of order `σ`. -/
theorem IsNonlocalLowerSuper.comp_affine (hσ : 0 ≤ σ) (hu : IsNonlocalLowerSuper σ I f Ω u) (a : E)
    {r : ℝ} (hr : 0 < r) {J : (E → ℝ) → E → ℝ}
    (hI : ∀ (v : E → ℝ) (z : E), J (fun y ↦ v (a + r • y)) z = r ^ σ * I v (a + r • z))
    {Ω' : Set E} (hΩ : ∀ z ∈ Ω', a + r • z ∈ Ω) :
    IsNonlocalLowerSuper σ J (fun z ↦ r ^ σ * f (a + r • z)) Ω' fun z ↦ u (a + r • z) := by
  have h1 := (hu.neg.comp_affine hσ a hr (J := fun v x ↦ -J (fun y ↦ -v y) x) (fun v z ↦ by
    rw [hI (fun y ↦ -v y) z, mul_neg]) hΩ).neg
  simpa using h1

/-- **Operators with homogeneous kernels are homogeneous** of order `σ`. -/
theorem IsStableKernel.linearNonlocal_comp_affine (hk : IsStableKernel σ lam Lam k) (v : E → ℝ)
    (a : E) {r : ℝ} (hr : 0 < r) (z : E) :
    linearNonlocal (fun _ ↦ k) (fun y ↦ v (a + r • y)) z =
      r ^ σ * linearNonlocal (fun _ ↦ k) v (a + r • z) := by
  simp only [linearNonlocal, secondDiff_comp_affine]
  have h1 : ∀ y : E, k y = r ^ ((d : ℝ) + σ) * k (r • y) := fun y ↦ by
    rw [hk.map_smul r y hr, ← mul_assoc, ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero,
      one_mul]
  have h2 : ∀ y : E, secondDiff v (a + r • z) (r • y) * k y =
      r ^ ((d : ℝ) + σ) * (secondDiff v (a + r • z) (r • y) * k (r • y)) := fun y ↦ by
    conv_lhs => rw [h1 y]
    ring
  simp_rw [h2]
  rw [integral_const_mul,
    Measure.integral_comp_smul volume (fun y ↦ secondDiff v (a + r • z) y * k y) r,
    finrank_euclideanSpace_fin, smul_eq_mul, abs_of_pos (by positivity), ← mul_assoc]
  congr 1
  rw [Real.rpow_add hr, Real.rpow_natCast]
  field_simp

/-- Dilations of viscosity solutions for homogeneous kernels. -/
theorem IsStableKernel.isNonlocalViscSol_comp_affine (hk : IsStableKernel σ lam Lam k)
    (hσ : 0 ≤ σ) (hu : IsNonlocalViscSol σ (linearNonlocal fun _ ↦ k) f Ω u) (a : E) {r : ℝ}
    (hr : 0 < r) {Ω' : Set E} (hΩ : ∀ z ∈ Ω', a + r • z ∈ Ω) :
    IsNonlocalViscSol σ (linearNonlocal fun _ ↦ k) (fun z ↦ r ^ σ * f (a + r • z)) Ω'
      fun z ↦ u (a + r • z) := by
  obtain ⟨h1, h2⟩ := isNonlocalViscSol_iff.1 hu
  exact isNonlocalViscSol_iff.2
    ⟨h1.comp_affine hσ a hr (fun v z ↦ hk.linearNonlocal_comp_affine v a hr z) hΩ,
      h2.comp_affine hσ a hr (fun v z ↦ hk.linearNonlocal_comp_affine v a hr z) hΩ⟩

/-! ### Localization -/

/-- **Localization of subsolutions**: a function `w` which vanishes in `Ω` can be subtracted, if
`L w` is subtracted from the right-hand side. -/
theorem IsNonlocalUpperSub.sub_of_eqOn_zero (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2) (hl : 0 ≤ lam)
    (hk : IsStableKernel σ lam Lam k)
    (hu : IsNonlocalUpperSub σ (linearNonlocal fun _ ↦ k) f Ω u) (hw : IntegrableWeighted σ w)
    (hw0 : ∀ x ∈ Ω, w x = 0) (hint : ∀ x ∈ Ω, Integrable fun y ↦ secondDiff w x y * k y) :
    IsNonlocalUpperSub σ (linearNonlocal fun _ ↦ k)
      (fun x ↦ f x - linearNonlocal (fun _ ↦ k) w x) Ω fun x ↦ u x - w x := by
  classical
  have hsub : IntegrableWeighted σ fun x ↦ u x - w x := by
    simpa only [sub_eq_add_neg] using hu.1.add hw.neg
  refine ⟨hsub, fun x hx c hc ↦ ?_, fun x hx N hN hxN hNΩ φ hφ hM hφx hφu ↦ ?_⟩
  · simp only [hw0 x hx, sub_zero] at hc
    filter_upwards [hu.2.1 x hx c hc, self_mem_nhdsWithin] with y hy hyΩ
    rwa [hw0 y hyΩ, sub_zero]
  · have h1 := hu.2.2 x hx N hN hxN hNΩ φ hφ hM (by simp only [hφx, hw0 x hx, sub_zero]) fun y hy ↦
      by
      have := hφu y hy
      simp only [hw0 y (hNΩ hy), sub_zero] at this
      exact this
    have hT := isNonlocalAdmissible_piecewise hσ0 hu.1 hN hxN hφ hM
    have iT := hk.integrable_mul hσ.le hl (hT.integrable hd hσ0 hσ)
      (aestronglyMeasurable_secondDiff hT.weighted.aestronglyMeasurable x)
    have e : N.piecewise φ (fun x ↦ u x - w x) =
        fun z ↦ 1 * N.piecewise φ u z + (-1) * w z := by
      funext z
      by_cases hz : z ∈ N
      · simp [hz, hw0 z (hNΩ hz)]
      · simp [hz, sub_eq_add_neg]
    rw [e, (linearNonlocal_const_mul_add_const_mul iT (hint x hx) 1 (-1)).2]
    linarith

/-- **Localization of supersolutions**. -/
theorem IsNonlocalLowerSuper.sub_of_eqOn_zero (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2)
    (hl : 0 ≤ lam) (hk : IsStableKernel σ lam Lam k)
    (hu : IsNonlocalLowerSuper σ (linearNonlocal fun _ ↦ k) f Ω u) (hw : IntegrableWeighted σ w)
    (hw0 : ∀ x ∈ Ω, w x = 0) (hint : ∀ x ∈ Ω, Integrable fun y ↦ secondDiff w x y * k y) :
    IsNonlocalLowerSuper σ (linearNonlocal fun _ ↦ k)
      (fun x ↦ f x - linearNonlocal (fun _ ↦ k) w x) Ω fun x ↦ u x - w x := by
  have h0 := hu.neg
  rw [linearNonlocal_reflect] at h0
  have h1 := (h0.sub_of_eqOn_zero hd hσ0 hσ hl hk hw.neg (fun x hx ↦ by rw [hw0 x hx, neg_zero])
    fun x hx ↦ by
      simp only [secondDiff_neg, neg_mul]
      exact (hint x hx).neg).neg
  rw [linearNonlocal_reflect] at h1
  convert h1 using 1
  · funext x
    rw [linearNonlocal_neg]
    ring
  · funext x
    ring

/-! ### The interior estimate with growth -/

/-- The cutoff function `min(1, 4 − 2|z|)₊`: `1` on `B_{3/2}` and `0` outside `B_2`. -/
def growthCutoff (z : E) : ℝ := max (min 1 (4 - 2 * ‖z‖)) 0

/-- The cutoff takes values in `[0, 1]`. -/
theorem growthCutoff_mem (z : E) : 0 ≤ growthCutoff z ∧ growthCutoff z ≤ 1 :=
  ⟨le_max_right _ _, max_le (min_le_left _ _) zero_le_one⟩

/-- The cutoff is continuous. -/
theorem continuous_growthCutoff : Continuous (growthCutoff (d := d)) := by
  unfold growthCutoff
  fun_prop

/-- The cutoff is `1` on `B_{3/2}`. -/
theorem growthCutoff_eq_one {z : E} (hz : ‖z‖ ≤ 3 / 2) : growthCutoff z = 1 := by
  rw [growthCutoff, min_eq_left (by linarith), max_eq_left zero_le_one]

/-- The cutoff vanishes outside `B_2`. -/
theorem growthCutoff_eq_zero {z : E} (hz : 2 ≤ ‖z‖) : growthCutoff z = 0 :=
  max_eq_right ((min_le_right _ _).trans (by linarith))

/-- **Functions which vanish near the ball and have growth `s`**: the operator is bounded and
continuous there. -/
theorem linearNonlocal_of_growth (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1) (hl : 0 ≤ lam)
    (hlL : lam ≤ Lam) (hk : IsStableKernel (2 * s) lam Lam k) {M : ℝ} (hM : 0 ≤ M)
    (hw : Continuous w) (hw0 : ∀ z, ‖z‖ ≤ 3 / 2 → w z = 0)
    (hwM : ∀ z, |w z| ≤ M * (1 + ‖z‖) ^ s) :
    (∀ x ∈ ball (0 : E) 1, Integrable fun y ↦ secondDiff w x y * k y) ∧
      ContinuousOn (linearNonlocal (fun _ ↦ k) w) (ball 0 1) ∧
        ∀ x ∈ ball (0 : E) 1, |linearNonlocal (fun _ ↦ k) w x| ≤
          40 * M * ((2 - 2 * s) * Lam) *
            ∫ y : E, min (‖y‖ ^ (2 : ℝ)) (‖y‖ ^ s) * nlKernel d (2 * s) y := by
  have hL : 0 ≤ Lam := hl.trans hlL
  have h2s : 0 ≤ 2 - 2 * s := by linarith
  have hpt : ∀ z y : E, ‖z‖ ≤ 1 + ‖y‖ →
      |w z| ≤ 20 * M * min (‖y‖ ^ (2 : ℝ)) (‖y‖ ^ s) := fun z y hz ↦ by
    have h0 : 0 ≤ 20 * M * min (‖y‖ ^ (2 : ℝ)) (‖y‖ ^ s) := by positivity
    by_cases hz1 : ‖z‖ ≤ 3 / 2
    · rwa [hw0 z hz1, abs_zero]
    have hy : 1 / 2 ≤ ‖y‖ := by linarith
    have hy0 : 0 < ‖y‖ := by linarith
    have h1 : (1 + ‖z‖) ^ s ≤ 5 * ‖y‖ ^ s := by
      have a1 : (1 + ‖z‖) ^ s ≤ (5 * ‖y‖) ^ s :=
        Real.rpow_le_rpow (by positivity) (by linarith) hs.le
      have a2 : (5 : ℝ) ^ s ≤ 5 := by
        have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 5) hs1.le
        rwa [Real.rpow_one] at this
      rw [Real.mul_rpow (by norm_num) hy0.le] at a1
      exact a1.trans (mul_le_mul_of_nonneg_right a2 (by positivity))
    have h2 : ‖y‖ ^ s ≤ 4 * min (‖y‖ ^ (2 : ℝ)) (‖y‖ ^ s) := by
      rw [mul_min_of_nonneg _ _ (by norm_num)]
      refine le_min ?_ (by linarith [(by positivity : 0 ≤ ‖y‖ ^ s)])
      rw [Real.rpow_two]
      rcases le_total ‖y‖ 1 with h | h
      · exact (Real.rpow_le_one hy0.le h hs.le).trans (by nlinarith)
      · have := Real.rpow_le_rpow_of_exponent_le h (by linarith : s ≤ 2)
        rw [Real.rpow_two] at this
        nlinarith [sq_nonneg ‖y‖]
    calc |w z| ≤ M * (5 * ‖y‖ ^ s) := (hwM z).trans (mul_le_mul_of_nonneg_left h1 hM)
      _ ≤ M * (5 * (4 * min (‖y‖ ^ (2 : ℝ)) (‖y‖ ^ s))) := by gcongr
      _ = _ := by ring
  have hx0 : ∀ x ∈ ball (0 : E) 1, w x = 0 := fun x hx ↦
    hw0 x (by rw [mem_ball_zero_iff] at hx; linarith)
  have hsd : ∀ x ∈ ball (0 : E) 1, ∀ y, |secondDiff w x y| ≤
      40 * M * min (‖y‖ ^ (2 : ℝ)) (‖y‖ ^ s) := fun x hx y ↦ by
    have hx1 := mem_ball_zero_iff.1 hx
    rw [secondDiff, hx0 x hx, mul_zero, sub_zero]
    refine (abs_add_le _ _).trans ?_
    have h1 := hpt (x + y) y ((norm_add_le x y).trans (by linarith))
    have h2 := hpt (x - y) y ((norm_sub_le x y).trans (by linarith))
    linarith
  have hmeas : ∀ x : E, AEStronglyMeasurable (fun y ↦ secondDiff w x y) volume := fun x ↦
    aestronglyMeasurable_secondDiff hw.aestronglyMeasurable x
  have iM := (integrable_min_rpow_mul_nlKernel (d := d) (σ := 2 * s) (p := 2) (q := s) hd
    (by linarith) (by linarith)).const_mul (40 * M * ((2 - 2 * s) * Lam))
  have hbd : ∀ x ∈ ball (0 : E) 1, ∀ y, ‖secondDiff w x y * k y‖ ≤ 40 * M * ((2 - 2 * s) * Lam) *
      (min (‖y‖ ^ (2 : ℝ)) (‖y‖ ^ s) * nlKernel d (2 * s) y) := fun x hx y ↦ by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have := mul_le_mul (hsd x hx y) (hk.abs_le (by linarith) hl y) (abs_nonneg _) (by positivity)
    linarith
  refine ⟨fun x hx ↦ iM.mono' ((hmeas x).mul hk.measurable.aestronglyMeasurable)
    (ae_of_all _ (hbd x hx)), ?_, fun x hx ↦ ?_⟩
  · refine continuousOn_of_dominated (fun x _ ↦ (hmeas x).mul hk.measurable.aestronglyMeasurable)
      (fun x hx ↦ ae_of_all _ (hbd x hx)) iM (ae_of_all _ fun y ↦ ?_)
    unfold secondDiff
    exact (by fun_prop : Continuous fun x ↦ (w (x + y) + w (x - y) - 2 * w x) * k y).continuousOn
  · rw [linearNonlocal, ← Real.norm_eq_abs, ← integral_const_mul]
    exact norm_integral_le_of_norm_le iM (ae_of_all _ (hbd x hx))

/-- Functions with growth `s` are integrable against the weight of order `2 s`. -/
theorem integrableWeighted_of_growth (hs : 0 < s) (hw : Continuous w) {M : ℝ}
    (hwM : ∀ z, |w z| ≤ M * (1 + ‖z‖) ^ s) : IntegrableWeighted (2 * s) w := by
  have h1 : Integrable fun y : E ↦ (1 + ‖y‖) ^ (-((d : ℝ) + s)) :=
    integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; linarith)
  refine (h1.const_mul M).mono' (hw.aestronglyMeasurable.mul
    (continuous_weight _).aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
  have h2 : 0 < 1 + ‖y‖ := by positivity
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_right (hwM y) (by positivity)).trans_eq ?_
  rw [mul_assoc, ← Real.rpow_add h2]
  congr 2
  ring

/-- **The interior estimate of order `s` with growth.** Let `L u = f` in `B_2`, `|f| ≤ F`, for an
operator with a homogeneous kernel of order `2 s`, and `|u(z)| ≤ M (1 + |z|)^s` on `ℝᵈ`. Then
`|u(z) − u(0)| ≤ C (M + F) |z|^s` for `|z| < 1/4`. -/
theorem exists_abs_sub_le_of_growth (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1) (hl : 0 < lam)
    (hlL : lam ≤ Lam) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k f u : E → ℝ) (M F : ℝ), 0 ≤ F → IsStableKernel (2 * s) lam Lam k →
      Continuous u → (∀ z, |u z| ≤ M * (1 + ‖z‖) ^ s) → ContinuousOn f (ball 0 2) →
      (∀ x ∈ ball (0 : E) 2, |f x| ≤ F) →
      IsNonlocalViscSol (2 * s) (linearNonlocal fun _ ↦ k) f (ball 0 2) u →
      ∀ z ∈ ball (0 : E) (1 / 4), |u z - u 0| ≤ C * (M + F) * ‖z‖ ^ s := by
  have hσ0 : 0 < 2 * s := by linarith
  have hσ : 2 * s < 2 := by linarith
  obtain ⟨C, hC, h⟩ := exists_abs_sub_le_rpow_of_isNonlocalViscSol (d := d) hd hl hlL hσ0 hs1
  set J := ∫ y : E, min (‖y‖ ^ (2 : ℝ)) (‖y‖ ^ s) * nlKernel d (2 * s) y with hJ
  have hJ0 : 0 ≤ J :=
    integral_nonneg fun y ↦ mul_nonneg (by positivity) (nlKernel_nonneg (2 * s) y)
  have hL0 : 0 < Lam := hl.trans_le hlL
  have h2s : 0 < 2 - 2 * s := by linarith
  set B := 40 * ((2 - 2 * s) * Lam) * J with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨C * (8 + 2 * B), by positivity, fun k f u M F hF hk huc huM hfc hfF hu z hz ↦ ?_⟩
  have hM : 0 ≤ M := by
    have := (abs_nonneg _).trans (huM 0)
    rwa [norm_zero, add_zero, Real.one_rpow, mul_one] at this
  set w : E → ℝ := fun z ↦ (1 - growthCutoff z) * u z with hw
  have hwc : Continuous w := (continuous_const.sub continuous_growthCutoff).mul huc
  have hw0 : ∀ z, ‖z‖ ≤ 3 / 2 → w z = 0 := fun z hz ↦ by
    simp only [hw]
    rw [growthCutoff_eq_one hz, sub_self, zero_mul]
  have hwM : ∀ z, |w z| ≤ M * (1 + ‖z‖) ^ s := fun z ↦ by
    obtain ⟨h1, h2⟩ := growthCutoff_mem z
    simp only [hw]
    rw [abs_mul, abs_of_nonneg (by linarith)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans (huM z)
  obtain ⟨t1, t2, t3⟩ := linearNonlocal_of_growth hd hs hs1 hl.le hlL hk hM hwc hw0 hwM
  have hww := integrableWeighted_of_growth hs hwc hwM
  have hB12 : ball (0 : E) 1 ⊆ ball 0 2 := ball_subset_ball (by norm_num)
  have hzero : ∀ x ∈ ball (0 : E) 1, w x = 0 := fun x hx ↦
    hw0 x (by rw [mem_ball_zero_iff] at hx; linarith)
  obtain ⟨u1, u2⟩ := isNonlocalViscSol_iff.1 hu
  have hu' : IsNonlocalViscSol (2 * s) (linearNonlocal fun _ ↦ k)
      (fun x ↦ f x - linearNonlocal (fun _ ↦ k) w x) (ball 0 1) fun x ↦ u x - w x := by
    have u1' : IsNonlocalUpperSub (2 * s) (linearNonlocal fun _ ↦ k) f (ball 0 1) u :=
      ⟨u1.1, u1.2.1.mono hB12, fun x hx N hN hxN hNΩ ↦
        u1.2.2 x (hB12 hx) N hN hxN (hNΩ.trans hB12)⟩
    have u2' : IsNonlocalLowerSuper (2 * s) (linearNonlocal fun _ ↦ k) f (ball 0 1) u :=
      ⟨u2.1, u2.2.1.mono hB12, fun x hx N hN hxN hNΩ ↦
        u2.2.2 x (hB12 hx) N hN hxN (hNΩ.trans hB12)⟩
    exact isNonlocalViscSol_iff.2 ⟨u1'.sub_of_eqOn_zero hd hσ0 hσ hl.le hk hww hzero t1,
      u2'.sub_of_eqOn_zero hd hσ0 hσ hl.le hk hww hzero t1⟩
  have hvb : ∀ x, |u x - w x| ≤ 3 * M := fun x ↦ by
    have e : u x - w x = growthCutoff x * u x := by simp only [hw]; ring
    obtain ⟨h1, h2⟩ := growthCutoff_mem x
    rw [e, abs_mul, abs_of_nonneg h1]
    rcases le_or_gt 2 ‖x‖ with hx | hx
    · rw [growthCutoff_eq_zero hx, zero_mul]
      positivity
    · refine (mul_le_of_le_one_left (abs_nonneg _) h2).trans ((huM x).trans ?_)
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ hM
      calc (1 + ‖x‖) ^ s ≤ 3 ^ s := Real.rpow_le_rpow (by positivity) (by linarith) hs.le
        _ ≤ 3 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hs1.le
        _ = 3 := Real.rpow_one 3
  have hfb : ∀ x ∈ ball (0 : E) 1, |f x - linearNonlocal (fun _ ↦ k) w x| ≤ F + B * M :=
    fun x hx ↦ (abs_sub _ _).trans (add_le_add (hfF x (hB12 hx)) ((t3 x hx).trans_eq (by
      rw [hB]; ring)))
  have hz' := mem_ball_zero_iff.1 hz
  have h1 := h (2 * s) le_rfl hσ 0 s (6 * M) (2 * (F + B * M)) (linearNonlocal fun _ ↦ k)
    (fun x ↦ f x - linearNonlocal (fun _ ↦ k) w x) (fun x ↦ u x - w x) hs.le le_rfl (by linarith)
    (by positivity) (by positivity) (hk.isNonlocalElliptic hd hσ0 hσ hl.le hlL _)
    (isTranslationInvariant_linearNonlocal k) ((hfc.mono hB12).sub t2) hu'
    (fun x y ↦ by
      rw [Real.rpow_zero, mul_one]
      exact (abs_sub _ _).trans (by linarith [hvb x, hvb y]))
    (fun x hx y hy ↦ by
      rw [Real.rpow_zero, mul_one]
      exact (abs_sub _ _).trans (by linarith [hfb x hx, hfb y hy])) z hz' 0
    (mem_ball_self (by norm_num))
  simp only [zero_add] at h1
  rw [hw0 z (by linarith), hw0 0 (by rw [norm_zero]; norm_num), sub_zero, sub_zero] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have h2 : 6 * M + 2 * (F + B * M) ≤ (8 + 2 * B) * (M + F) := by
    nlinarith [mul_nonneg hB0 hF]
  calc _ ≤ C * ((8 + 2 * B) * (M + F)) := mul_le_mul_of_nonneg_left h2 hC.le
    _ = _ := by ring

end EllipticRegularity

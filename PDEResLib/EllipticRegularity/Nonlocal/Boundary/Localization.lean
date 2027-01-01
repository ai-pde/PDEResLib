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
  · have h0 : Continuous fun y : E ↦ a + r • y := by fun_prop
    have h1 : Tendsto (fun y : E ↦ a + r • y) (𝓝[Ω'] x) (𝓝[Ω] (a + r • x)) :=
      tendsto_nhdsWithin_iff.2 ⟨(h0.tendsto x).mono_left nhdsWithin_le_nhds,
        eventually_of_mem self_mem_nhdsWithin hΩ⟩
    exact h1.eventually (hu.2.1 _ (hΩ x hx) c hc)
  · set S : E → E := fun y ↦ r⁻¹ • (y - a)
    have hSa (y : E) : S (a + r • y) = y := by simp [S, inv_smul_smul₀ hr.ne']
    have haS (y : E) : a + r • S y = y := by simp [S, smul_inv_smul₀ hr.ne']
    have hc : ContDiff ℝ 2 S := by fun_prop
    have h1 := hu.2.2 (a + r • x) (hΩ x hx) (S ⁻¹' N) (hN.preimage hc.continuous)
      (by rwa [mem_preimage, hSa]) (fun y hy ↦ by simpa only [haS] using hΩ _ (hNΩ hy))
      (fun y ↦ φ (S y)) (hφ.comp hc.contDiffOn fun y hy ↦ hy) ⟨M, fun y hy ↦ hM _ hy⟩
      (by simpa only [hSa] using hφx) fun y hy ↦ by simpa only [haS] using hφu _ hy
    have h2 : N.piecewise φ (fun z ↦ u (a + r • z)) =
        fun y ↦ (S ⁻¹' N).piecewise (fun y ↦ φ (S y)) u (a + r • y) := by
      funext y
      by_cases hy : y ∈ N <;> simp [hy, hSa]
    rw [h2, hI]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)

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

/-- **Dilations of viscosity solutions**, for operators which are homogeneous of order `σ` under the
dilation. -/
theorem IsNonlocalViscSol.comp_affine (hσ : 0 ≤ σ) (hu : IsNonlocalViscSol σ I f Ω u) (a : E)
    {r : ℝ} (hr : 0 < r) {J : (E → ℝ) → E → ℝ}
    (hI : ∀ (v : E → ℝ) (z : E), J (fun y ↦ v (a + r • y)) z = r ^ σ * I v (a + r • z))
    {Ω' : Set E} (hΩ : ∀ z ∈ Ω', a + r • z ∈ Ω) :
    IsNonlocalViscSol σ J (fun z ↦ r ^ σ * f (a + r • z)) Ω' fun z ↦ u (a + r • z) :=
  isNonlocalViscSol_iff.2 ((isNonlocalViscSol_iff.1 hu).imp
    (fun h ↦ h.comp_affine hσ a hr hI hΩ) fun h ↦ h.comp_affine hσ a hr hI hΩ)

/-- **Operators with homogeneous kernels are homogeneous** of order `σ`. -/
theorem IsStableKernel.linearNonlocal_comp_affine (hk : IsStableKernel σ lam Lam k) (v : E → ℝ)
    (a : E) {r : ℝ} (hr : 0 < r) (z : E) :
    linearNonlocal (fun _ ↦ k) (fun y ↦ v (a + r • y)) z =
      r ^ σ * linearNonlocal (fun _ ↦ k) v (a + r • z) := by
  have h := integral_secondDiff_comp_affine_kernel id v k σ a z hr
  simpa only [linearNonlocal, id, hk.map_smul r _ hr, ← mul_assoc (r ^ ((d : ℝ) + σ)),
    ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero, one_mul] using h

/-- Dilations of viscosity solutions for homogeneous kernels. -/
theorem IsStableKernel.isNonlocalViscSol_comp_affine (hk : IsStableKernel σ lam Lam k)
    (hσ : 0 ≤ σ) (hu : IsNonlocalViscSol σ (linearNonlocal fun _ ↦ k) f Ω u) (a : E) {r : ℝ}
    (hr : 0 < r) {Ω' : Set E} (hΩ : ∀ z ∈ Ω', a + r • z ∈ Ω) :
    IsNonlocalViscSol σ (linearNonlocal fun _ ↦ k) (fun z ↦ r ^ σ * f (a + r • z)) Ω'
      fun z ↦ u (a + r • z) :=
  hu.comp_affine hσ a hr (fun v z ↦ hk.linearNonlocal_comp_affine v a hr z) hΩ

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
  refine ⟨hu.1.sub hw, fun x hx c hc ↦ ?_, fun x hx N hN hxN hNΩ φ hφ hM hφx hφu ↦ ?_⟩
  · simp only [hw0 x hx, sub_zero] at hc
    filter_upwards [hu.2.1 x hx c hc, self_mem_nhdsWithin] with y hy hyΩ
    rwa [hw0 y hyΩ, sub_zero]
  · have h1 := hu.2.2 x hx N hN hxN hNΩ φ hφ hM (by simp only [hφx, hw0 x hx, sub_zero]) fun y hy ↦
      by simpa only [hw0 y (hNΩ hy), sub_zero] using hφu y hy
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
  simpa only [linearNonlocal_neg, neg_sub_neg, neg_sub] using h1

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

/-- Functions which vanish on `B_{3/2}` and have growth `s`, at points of norm at most `1 + |y|`. -/
private theorem abs_le_min_of_growth (hs : 0 < s) (hs1 : s < 1) {M : ℝ} (hM : 0 ≤ M)
    (hw0 : ∀ z, ‖z‖ ≤ 3 / 2 → w z = 0) (hwM : ∀ z, |w z| ≤ M * (1 + ‖z‖) ^ s) {z y : E}
    (hz : ‖z‖ ≤ 1 + ‖y‖) : |w z| ≤ 20 * M * min (‖y‖ ^ (2 : ℝ)) (‖y‖ ^ s) := by
  by_cases hz1 : ‖z‖ ≤ 3 / 2
  · rw [hw0 z hz1, abs_zero]
    positivity
  have hy : 1 / 2 ≤ ‖y‖ := by linarith
  have h1 : (1 + ‖z‖) ^ s ≤ 5 * ‖y‖ ^ s :=
    (Real.rpow_le_rpow (by positivity) (by linarith) hs.le).trans
      (mul_rpow_le_mul_rpow (by norm_num) (norm_nonneg y) hs1.le)
  have h2 := rpow_le_sq_mul_min (c := 2) one_le_two (norm_nonneg y) (by linarith) hs.le
    (by linarith : s ≤ 2)
  calc |w z| ≤ M * (5 * (2 ^ 2 * min (‖y‖ ^ (2 : ℝ)) (‖y‖ ^ s))) :=
        (hwM z).trans (mul_le_mul_of_nonneg_left (h1.trans (by linarith)) hM)
    _ = _ := by ring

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
  have hsd (x : E) (hx : x ∈ ball (0 : E) 1) (y : E) :
      |secondDiff w x y| ≤ 40 * M * min (‖y‖ ^ (2 : ℝ)) (‖y‖ ^ s) := by
    have hx1 := mem_ball_zero_iff.1 hx
    rw [secondDiff, hw0 x (by linarith), mul_zero, sub_zero]
    refine (abs_add_le _ _).trans ?_
    linarith [abs_le_min_of_growth (y := y) hs hs1 hM hw0 hwM
      ((norm_add_le x y).trans (by linarith)), abs_le_min_of_growth (y := y) hs hs1 hM hw0 hwM
      ((norm_sub_le x y).trans (by linarith))]
  have hmeas (x : E) : AEStronglyMeasurable (fun y ↦ secondDiff w x y) volume :=
    aestronglyMeasurable_secondDiff hw.aestronglyMeasurable x
  refine ⟨fun x hx ↦ (hk.integrable_mul_of_le hd (by linarith) hl (by linarith) (by linarith)
    (hmeas x) (hsd x hx)).1, ?_, fun x hx ↦ hk.abs_integral_mul_le hd (by linarith) hl
      (by linarith) (by linarith) (by positivity) (hsd x hx)⟩
  refine continuousOn_of_dominated (fun x _ ↦ (hmeas x).mul hk.measurable.aestronglyMeasurable)
    (fun x hx ↦ ae_of_all _ fun y ↦ hk.norm_mul_le_of_le (by linarith) hl (by positivity)
      (hsd x hx y)) ((integrable_min_rpow_mul_nlKernel hd (by linarith) (by linarith)).const_mul _)
      (ae_of_all _ fun y ↦ ?_)
  unfold secondDiff
  fun_prop

/-- Functions with growth `s` are integrable against the weight of order `2 s`. -/
theorem integrableWeighted_of_growth (hs : 0 < s) (hw : Continuous w) {M : ℝ}
    (hwM : ∀ z, |w z| ≤ M * (1 + ‖z‖) ^ s) : IntegrableWeighted (2 * s) w := by
  have h1 : Integrable fun y : E ↦ (1 + ‖y‖) ^ (-((d : ℝ) + s)) :=
    integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; linarith)
  refine (h1.const_mul M).mono' (hw.aestronglyMeasurable.mul
    (continuous_weight _).aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity),
    show -((d : ℝ) + s) = s + -((d : ℝ) + 2 * s) by ring, Real.rpow_add (by positivity),
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hwM y) (by positivity)

/-- **Cutting off a solution with growth `s`**: the product of `u` with the cutoff function is
bounded, and it solves the equation in `B_1` with a bounded and continuous right-hand side. -/
private theorem exists_cutoff_of_growth (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1) (hl : 0 < lam)
    (hlL : lam ≤ Lam) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (k f u : E → ℝ) (M F : ℝ), 0 ≤ M → IsStableKernel (2 * s) lam Lam k →
      Continuous u → (∀ z, |u z| ≤ M * (1 + ‖z‖) ^ s) → ContinuousOn f (ball 0 2) →
      (∀ x ∈ ball (0 : E) 2, |f x| ≤ F) →
      IsNonlocalViscSol (2 * s) (linearNonlocal fun _ ↦ k) f (ball 0 2) u → ∃ g v : E → ℝ,
        ContinuousOn g (ball 0 1) ∧ (∀ x ∈ ball (0 : E) 1, |g x| ≤ F + B * M) ∧
          (∀ x, |v x| ≤ 3 * M) ∧ (∀ x ∈ ball (0 : E) 1, v x = u x) ∧
            IsNonlocalViscSol (2 * s) (linearNonlocal fun _ ↦ k) g (ball 0 1) v := by
  have hσ0 : 0 < 2 * s := by linarith
  have hσ : 2 * s < 2 := by linarith
  have hL0 : 0 < Lam := hl.trans_le hlL
  refine ⟨40 * ((2 - 2 * s) * Lam) *
      ∫ y : E, min (‖y‖ ^ (2 : ℝ)) (‖y‖ ^ s) * nlKernel d (2 * s) y,
    mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by linarith) hL0.le))
      (integral_nonneg fun y ↦ mul_nonneg (by positivity) (nlKernel_nonneg (2 * s) y)),
    fun k f u M F hM hk huc huM hfc hfF hu ↦ ?_⟩
  set w : E → ℝ := fun z ↦ (1 - growthCutoff z) * u z with hw
  have hwc : Continuous w := (continuous_const.sub continuous_growthCutoff).mul huc
  have hw0 (z : E) (hz : ‖z‖ ≤ 3 / 2) : w z = 0 := by
    simp only [hw, growthCutoff_eq_one hz, sub_self, zero_mul]
  have hwM (z : E) : |w z| ≤ M * (1 + ‖z‖) ^ s := by
    obtain ⟨h1, h2⟩ := growthCutoff_mem z
    rw [abs_mul, abs_of_nonneg (by linarith)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans (huM z)
  obtain ⟨t1, t2, t3⟩ := linearNonlocal_of_growth hd hs hs1 hl.le hlL hk hM hwc hw0 hwM
  have hww := integrableWeighted_of_growth hs hwc hwM
  have hB12 : ball (0 : E) 1 ⊆ ball 0 2 := ball_subset_ball (by norm_num)
  have hzero (x : E) (hx : x ∈ ball (0 : E) 1) : w x = 0 :=
    hw0 x (by linarith [mem_ball_zero_iff.1 hx])
  obtain ⟨u1, u2⟩ := isNonlocalViscSol_iff.1 (hu.mono hB12)
  refine ⟨fun x ↦ f x - linearNonlocal (fun _ ↦ k) w x, fun x ↦ u x - w x, (hfc.mono hB12).sub t2,
    fun x hx ↦ (abs_sub _ _).trans (add_le_add (hfF x (hB12 hx)) ((t3 x hx).trans_eq (by ring))),
    fun x ↦ ?_, fun x hx ↦ by simp only [hzero x hx, sub_zero],
    isNonlocalViscSol_iff.2 ⟨u1.sub_of_eqOn_zero hd hσ0 hσ hl.le hk hww hzero t1,
      u2.sub_of_eqOn_zero hd hσ0 hσ hl.le hk hww hzero t1⟩⟩
  obtain ⟨h1, h2⟩ := growthCutoff_mem x
  change |u x - w x| ≤ 3 * M
  rw [show u x - w x = growthCutoff x * u x by simp only [hw]; ring, abs_mul, abs_of_nonneg h1]
  rcases le_or_gt 2 ‖x‖ with hx | hx
  · rw [growthCutoff_eq_zero hx, zero_mul]
    positivity
  refine (mul_le_of_le_one_left (abs_nonneg _) h2).trans ((huM x).trans ?_)
  rw [mul_comm]
  gcongr
  calc (1 + ‖x‖) ^ s ≤ 3 ^ s := Real.rpow_le_rpow (by positivity) (by linarith) hs.le
    _ ≤ 3 := Real.rpow_le_self_of_one_le (by norm_num) hs1.le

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
  obtain ⟨B, hB, hcut⟩ := exists_cutoff_of_growth (d := d) hd hs hs1 hl hlL
  refine ⟨C * (8 + 2 * B), by positivity, fun k f u M F hF hk huc huM hfc hfF hu z hz ↦ ?_⟩
  have hM : 0 ≤ M := by simpa using (abs_nonneg _).trans (huM 0)
  obtain ⟨g, v, hgc, hgb, hvb, hvu, hv⟩ := hcut k f u M F hM hk huc huM hfc hfF hu
  have h1 := h (2 * s) le_rfl hσ 0 s (6 * M) (2 * (F + B * M)) (linearNonlocal fun _ ↦ k) g v hs.le
    le_rfl (by linarith) (by positivity) (by positivity) (hk.isNonlocalElliptic hd hσ0 hσ hl.le hlL
      _) (isTranslationInvariant_linearNonlocal k) hgc hv
    (fun x y ↦ by
      rw [Real.rpow_zero, mul_one]
      exact (abs_sub _ _).trans (by linarith [hvb x, hvb y]))
    (fun x hx y hy ↦ by
      rw [Real.rpow_zero, mul_one]
      exact (abs_sub _ _).trans (by linarith [hgb x hx, hgb y hy])) z (mem_ball_zero_iff.1 hz) 0
    (mem_ball_self (by norm_num))
  rw [zero_add, hvu z (ball_subset_ball (by norm_num) hz), hvu 0 (mem_ball_self one_pos)] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hB hF]) hC.le

end EllipticRegularity

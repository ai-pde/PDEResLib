import PDEResLib.EllipticRegularity.Nonlocal.Viscosity.KrylovSafonov
import PDEResLib.EllipticRegularity.Nonlocal.ViscosityDirichlet.Perron

/-!
# The interior Hölder estimate with separate bounds near and far

The nonlocal Hölder estimate on a ball `B_ρ(x)` for functions `w` which are bounded by `W` on a ball
`B_D(x)`, `D ≥ 2ρ`, and by a possibly much larger constant `G` on `ℝᵈ`. The values outside `B_D(x)`
only contribute `G (ρ/D)^σ`.

## Main results

* `isNonlocalPucciSub_of_integrable`, `isNonlocalPucciSuper_of_integrable`: functions which satisfy
  the extremal inequalities pointwise, with absolutely convergent integrals, are viscosity sub- and
  supersolutions.
* `IsNonlocalPucciSub.congr_ball`, `IsNonlocalPucciSuper.congr_ball`: a change of the function
  outside `B_D(x)` by at most `G` changes the right-hand side on `B_{D/2}(x)` by `C G D^{−σ}`.
* `exists_holder_isNonlocalPucci_near_far`: the Hölder estimate.
-/

open MeasureTheory Metric Set

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {σ lam Lam : ℝ} {f w v : EuclideanSpace ℝ (Fin d) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- **Pointwise subsolutions are viscosity subsolutions**: it suffices that the integrals converge
absolutely. No differentiability is needed. -/
theorem isNonlocalPucciSub_of_integrable (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2) (hl : 0 ≤ lam)
    (hlL : lam ≤ Lam) (hw : IntegrableWeighted σ w) (hc : ContinuousOn w Ω)
    (hint : ∀ x ∈ Ω, Integrable fun y ↦ secondDiff w x y * nlKernel d σ y)
    (h : ∀ x ∈ Ω, f x ≤ nonlocalPucciPlus σ lam Lam w x) : IsNonlocalPucciSub σ lam Lam f Ω w := by
  classical
  refine ⟨hw, hc, fun x hx N hN hxN hNΩ φ hφ hM hφx hφu ↦ (h x hx).trans ?_⟩
  rw [nonlocalPucciPlus_eq, nonlocalPucciPlus_eq]
  have h1 := (isNonlocalAdmissible_piecewise hσ0 hw hN hxN hφ hM).integrable_comp hd hσ0 hσ
    (pucciPlusFn_continuous (lam := lam) (Lam := Lam)) (abs_pucciPlusFn_le hl hlL)
  have h2 := integrable_comp_mul_kernel (hint x hx)
    (aestronglyMeasurable_secondDiff hw.aestronglyMeasurable x)
    (pucciPlusFn_continuous (lam := lam) (Lam := Lam)) (abs_pucciPlusFn_le hl hlL)
  have hle : ∀ z, w z ≤ N.piecewise φ w z := fun z ↦ by
    by_cases hz : z ∈ N
    · simpa [hz] using hφu z hz
    · simp [hz]
  refine mul_le_mul_of_nonneg_left (integral_mono (by convert h2) (by convert h1) fun y ↦ ?_)
    (by linarith)
  refine mul_le_mul_of_nonneg_right (pucciPlusFn_mono hl (hl.trans hlL) ?_) (nlKernel_nonneg σ y)
  have hx' : N.piecewise φ w x = w x := by simp [hxN, hφx]
  simp only [secondDiff, hx']
  linarith [hle (x + y), hle (x - y)]

/-- **Pointwise supersolutions are viscosity supersolutions**: it suffices that the integrals
converge absolutely. -/
theorem isNonlocalPucciSuper_of_integrable (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2) (hl : 0 ≤ lam)
    (hlL : lam ≤ Lam) (hw : IntegrableWeighted σ w) (hc : ContinuousOn w Ω)
    (hint : ∀ x ∈ Ω, Integrable fun y ↦ secondDiff w x y * nlKernel d σ y)
    (h : ∀ x ∈ Ω, nonlocalPucciMinus σ lam Lam w x ≤ f x) :
    IsNonlocalPucciSuper σ lam Lam f Ω w := by
  have h1 := (isNonlocalPucciSub_of_integrable (f := fun x ↦ -f x) hd hσ0 hσ hl hlL hw.neg hc.neg
    (fun x hx ↦ by simpa [secondDiff_neg] using (hint x hx).neg)
    fun x hx ↦ by rw [nonlocalPucciPlus_neg]; exact neg_le_neg (h x hx)).neg
  simpa using h1

/-- The dimensional constant `2 Λ d |B_1| 2^{d+3} / σ₀` for tails. -/
def tailConst (d : ℕ) (Lam σ₀ : ℝ) : ℝ :=
  16 * Lam * (d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)) / σ₀

/-- The constant for tails is nonnegative. -/
theorem tailConst_nonneg (d : ℕ) {σ₀ : ℝ} (hL : 0 ≤ Lam) (hσ₀ : 0 ≤ σ₀) :
    0 ≤ tailConst d Lam σ₀ := by
  unfold tailConst
  positivity

/-- **Changes far away**: if `w` is a subsolution in `B_{D/2}(x)` and `v = w` in `B_D(x)`,
`|w − v| ≤ G` on `ℝᵈ`, then `v` is a subsolution in `B_{D/2}(x)` with a right-hand side changed by
`C G D^{−σ}`. -/
theorem IsNonlocalPucciSub.congr_ball (hd : 0 < d) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (hσ0 : σ₀ ≤ σ)
    (hσ : σ < 2) (hl : 0 ≤ lam) (hlL : lam ≤ Lam) {x : E} {D G B : ℝ} (hD : 0 < D) (hG : 0 ≤ G)
    (hw : IsNonlocalPucciSub σ lam Lam (fun _ ↦ -B) (ball x (D / 2)) w)
    (hv : IntegrableWeighted σ v) (heq : EqOn w v (ball x D)) (hwv : ∀ z, |w z - v z| ≤ G) :
    IsNonlocalPucciSub σ lam Lam (fun _ ↦ -(B + tailConst d Lam σ₀ * G * D ^ (-σ)))
      (ball x (D / 2)) v := by
  classical
  have hσ' : 0 < σ := hσ₀.trans_le hσ0
  have hL : 0 ≤ Lam := hl.trans hlL
  have hsub : ball x (D / 2) ⊆ ball x D := ball_subset_ball (by linarith)
  refine ⟨hv, hw.2.1.congr fun z hz ↦ (heq (hsub hz)).symm, fun z hz N hN hzN hNΩ φ hφ hM hφz hφu ↦
    ?_⟩
  have h1 := hw.2.2 z hz N hN hzN hNΩ φ hφ hM (by rw [hφz, heq (hsub hz)])
    fun y hy ↦ by rw [heq (hsub (hNΩ hy))]; exact hφu y hy
  set V := N.piecewise φ w with hV
  set V' := N.piecewise φ v with hV'
  have hVV : ∀ y, V y - V' y = if y ∈ ball x D then 0 else w y - v y := fun y ↦ by
    by_cases hy : y ∈ N
    · simp [V, V', hy, hsub (hNΩ hy)]
    · by_cases hy' : y ∈ ball x D
      · simp [V, V', hy, hy', heq hy', -mem_ball]
      · simp [V, V', hy, hy', -mem_ball]
  have hVz : V z - V' z = 0 := by rw [hVV, ite_eq_left (hsub hz)]
  have hbd : ∀ y, |V y - V' y| ≤ G := fun y ↦ by
    rw [hVV]
    split_ifs
    · simpa using hG
    · exact hwv y
  have hnear : ∀ y : E, ‖y‖ < D / 2 → V (z + y) - V' (z + y) = 0 := fun y hy ↦ by
    rw [hVV, ite_eq_left]
    rw [mem_ball, dist_eq_norm] at hz ⊢
    calc ‖z + y - x‖ = ‖(z - x) + y‖ := by congr 1; abel
      _ ≤ ‖z - x‖ + ‖y‖ := norm_add_le _ _
      _ < D := by linarith
  have aw := (isNonlocalAdmissible_piecewise hσ' hw.1 hN hzN hφ hM).integrable_comp hd hσ' hσ
    (pucciPlusFn_continuous (lam := lam) (Lam := Lam)) (abs_pucciPlusFn_le hl hlL)
  have av := (isNonlocalAdmissible_piecewise hσ' hv hN hzN hφ hM).integrable_comp hd hσ' hσ
    (pucciPlusFn_continuous (lam := lam) (Lam := Lam)) (abs_pucciPlusFn_le hl hlL)
  have hr : (0 : ℝ) < D / 2 := half_pos hD
  have htail : IntegrableOn (fun y : E ↦ 2 * Lam * G * nlKernel d σ y) (ball 0 (D / 2))ᶜ :=
    (integrableOn_compl_ball_kernel (d := d) hd hσ' hr).const_mul (2 * Lam * G)
  have hle : ∀ y, pucciPlusFn lam Lam (secondDiff V z y) * nlKernel d σ y ≤
      pucciPlusFn lam Lam (secondDiff V' z y) * nlKernel d σ y +
        (ball (0 : E) (D / 2))ᶜ.indicator (fun y ↦ 2 * Lam * G * nlKernel d σ y) y := fun y ↦ by
    have hk := nlKernel_nonneg (d := d) σ y
    have e1 : secondDiff V z y = secondDiff V' z y +
        ((V (z + y) - V' (z + y)) + (V (z + -y) - V' (z + -y))) := by
      simp only [secondDiff, ← sub_eq_add_neg]
      linarith
    by_cases hy : y ∈ ball (0 : E) (D / 2)
    · have hy' : ‖y‖ < D / 2 := by simpa using hy
      rw [indicator_of_notMem (notMem_compl_iff.2 hy), add_zero, e1, hnear y hy',
        hnear (-y) (by rwa [norm_neg]), add_zero, add_zero]
    · rw [indicator_of_mem (mem_compl hy), ← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ hk
      set t := secondDiff V' z y
      set s := (V (z + y) - V' (z + y)) + (V (z + -y) - V' (z + -y)) with hs
      have hsG : |s| ≤ 2 * G := (abs_add_le _ _).trans (by linarith [hbd (z + y), hbd (z + -y)])
      have h3 := pucciMinusFn_add_le hlL (-(t + s)) s
      rw [show -(t + s) + s = -t by ring, pucciMinusFn_neg, pucciMinusFn_neg] at h3
      have h4 := (le_abs_self _).trans (abs_pucciPlusFn_le hl hlL s)
      have h5 := mul_le_mul_of_nonneg_left hsG hL
      rw [e1]
      linarith
  have hint : ∫ y, pucciPlusFn lam Lam (secondDiff V z y) * nlKernel d σ y ≤
      (∫ y, pucciPlusFn lam Lam (secondDiff V' z y) * nlKernel d σ y) +
        2 * Lam * G * (d * volume.real (ball (0 : E) 1) * (D / 2) ^ (-σ) / σ) := by
    rw [← integral_compl_ball_kernel hd hσ' hr, ← integral_const_mul,
      ← integral_indicator measurableSet_ball.compl,
      ← integral_add av (htail.integrable_indicator measurableSet_ball.compl)]
    exact integral_mono aw (av.add (htail.integrable_indicator measurableSet_ball.compl)) hle
  rw [nonlocalPucciPlus_eq] at h1 ⊢
  have h2σ : 0 ≤ 2 - σ := by linarith
  have h6 := mul_le_mul_of_nonneg_left hint h2σ
  have h7 : (2 - σ) * (2 * Lam * G * (d * volume.real (ball (0 : E) 1) * (D / 2) ^ (-σ) / σ)) ≤
      tailConst d Lam σ₀ * G * D ^ (-σ) := by
    have h8 : (D / 2) ^ (-σ) ≤ 4 * D ^ (-σ) := by
      rw [Real.div_rpow hD.le zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two, neg_neg,
        mul_comm]
      have : (2 : ℝ) ^ σ ≤ 2 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hσ.le
      norm_num at this
      gcongr
    calc _ ≤ 2 * (2 * Lam * G * (d * volume.real (ball (0 : E) 1) * (4 * D ^ (-σ)) / σ₀)) := by
          gcongr
          linarith
      _ = _ := by unfold tailConst; ring
  linarith

/-- **Changes far away**, for supersolutions. -/
theorem IsNonlocalPucciSuper.congr_ball (hd : 0 < d) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (hσ0 : σ₀ ≤ σ)
    (hσ : σ < 2) (hl : 0 ≤ lam) (hlL : lam ≤ Lam) {x : E} {D G B : ℝ} (hD : 0 < D) (hG : 0 ≤ G)
    (hw : IsNonlocalPucciSuper σ lam Lam (fun _ ↦ B) (ball x (D / 2)) w)
    (hv : IntegrableWeighted σ v) (heq : EqOn w v (ball x D)) (hwv : ∀ z, |w z - v z| ≤ G) :
    IsNonlocalPucciSuper σ lam Lam (fun _ ↦ B + tailConst d Lam σ₀ * G * D ^ (-σ))
      (ball x (D / 2)) v := by
  have h1 := (hw.neg.congr_ball hd hσ₀ hσ0 hσ hl hlL hD hG hv.neg
    (fun z hz ↦ congrArg Neg.neg (heq hz)) fun z ↦ by
      rw [neg_sub_neg, abs_sub_comm]; exact hwv z).neg
  simpa using h1

/-- **The interior Hölder estimate with separate bounds near and far**: if `w` satisfies the
extremal inequalities with right-hand side `B` in `B_{D/2}(x)`, `|w| ≤ W` on `B_D(x)` and `|w| ≤ G`
on `ℝᵈ`, then for `ρ ≤ D/2`, `|w(y) − w(y')| ≤ C (|y − y'|/ρ)^β (W + ρ^σ (B + G D^{−σ}))` on
`B_{ρ/2}(x)`. The constants are uniform for `σ ∈ [σ₀, 2)`. -/
theorem exists_holder_isNonlocalPucci_near_far (hd : 0 < d) {σ₀ : ℝ} (hl : 0 < lam)
    (hlL : lam ≤ Lam) (hσ₀ : 0 < σ₀) :
    ∃ β C : ℝ, 0 < β ∧ 0 < C ∧ ∀ σ : ℝ, σ₀ ≤ σ → σ < 2 → ∀ (B W G D ρ : ℝ) (w : E → ℝ) (x : E),
      0 ≤ B → 0 ≤ G → 0 < ρ → ρ ≤ D / 2 →
      IsNonlocalPucciSub σ lam Lam (fun _ ↦ -B) (ball x (D / 2)) w →
      IsNonlocalPucciSuper σ lam Lam (fun _ ↦ B) (ball x (D / 2)) w →
      (∀ y ∈ ball x D, |w y| ≤ W) → (∀ y, |w y| ≤ G) →
      ∀ y ∈ ball x (ρ / 2), ∀ y' ∈ ball x (ρ / 2),
        |w y - w y'| ≤ C * (dist y y' / ρ) ^ β * (W + ρ ^ σ * (B + G * D ^ (-σ))) := by
  obtain ⟨β, C, hβ, hC, h⟩ := holder_isNonlocalPucci (d := d) hd hl hlL hσ₀
  have hT := tailConst_nonneg d (hl.le.trans hlL) hσ₀.le
  set T := tailConst d Lam σ₀ with hTdef
  refine ⟨β, C * (1 + T), hβ, by positivity,
    fun σ hσ0 hσ B W G D ρ w x hB hG hρ hρD hsub hsup hW hwG y hy y' hy' ↦ ?_⟩
  have hD : 0 < D := by linarith
  have hσ' : 0 < σ := hσ₀.trans_le hσ0
  have hW0 : 0 ≤ W := (abs_nonneg _).trans (hW x (mem_ball_self hD))
  -- the truncated function
  set v : E → ℝ := fun z ↦ max (min (w z) W) (-W) with hv
  have hvW : ∀ z, |v z| ≤ W := fun z ↦
    abs_le.2 ⟨le_max_right _ _, max_le (min_le_right _ _) (by linarith)⟩
  have heq : EqOn w v (ball x D) := fun z hz ↦ by
    have := abs_le.1 (hW z hz)
    simp only [hv, min_eq_left this.2, max_eq_left this.1]
  have hwv : ∀ z, |w z - v z| ≤ G := fun z ↦ by
    have h1 := abs_le.1 (hwG z)
    simp only [hv]
    rcases le_total (w z) W with h2 | h2
    · rw [min_eq_left h2]
      rcases le_total (-W) (w z) with h3 | h3
      · rw [max_eq_left h3, sub_self, abs_zero]; exact hG
      · rw [max_eq_right h3, abs_of_nonpos (by linarith)]; linarith
    · rw [min_eq_right h2, max_eq_left (by linarith), abs_of_nonneg (by linarith)]; linarith
  have hvm : AEStronglyMeasurable v volume :=
    ((continuous_id.min continuous_const).max continuous_const).comp_aestronglyMeasurable
      hsub.1.aestronglyMeasurable
  have hvi : IntegrableWeighted σ v := integrableWeighted_of_abs_le hσ' hvm hvW
  set B' := B + T * G * D ^ (-σ) with hB'
  have hB'0 : 0 ≤ B' := by positivity
  have hss : ball x (ρ * 1) ⊆ ball x (D / 2) := ball_subset_ball (by linarith)
  have s1 := ((hsub.congr_ball hd hσ₀ hσ0 hσ hl.le hlL hD hG hvi heq hwv).mono hss
    fun _ _ ↦ le_rfl).comp_affine hσ'.le hρ
  have s2 := ((hsup.congr_ball hd hσ₀ hσ0 hσ hl.le hlL hD hG hvi heq hwv).mono hss
    fun _ _ ↦ le_rfl).comp_affine hσ'.le hρ
  have hmem : ∀ z ∈ ball x (ρ / 2), ρ⁻¹ • (z - x) ∈ ball (0 : E) (1 / 2) := fun z hz ↦ by
    rw [mem_ball, dist_eq_norm] at hz
    rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hρ.le,
      inv_mul_lt_iff₀ hρ]
    linarith
  have hback : ∀ z : E, x + ρ • ρ⁻¹ • (z - x) = z := fun z ↦ by
    rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul, add_sub_cancel]
  have key := h σ hσ0 hσ (ρ ^ σ * B') W (fun z ↦ v (x + ρ • z)) (by positivity)
    (s1.mono subset_rfl fun _ _ ↦ (le_of_eq (by simp only [hB', hTdef]; ring))) s2 (fun z ↦ hvW _)
    _ (hmem y hy) _
    (hmem y' hy')
  simp only [hback] at key
  have hyD : ball x (ρ / 2) ⊆ ball x D := ball_subset_ball (by linarith)
  rw [← heq (hyD hy), ← heq (hyD hy'), dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right,
    norm_smul, norm_inv, Real.norm_of_nonneg hρ.le, ← dist_eq_norm, inv_mul_eq_div] at key
  refine key.trans ?_
  have h9 : W + ρ ^ σ * B' ≤ (1 + T) * (W + ρ ^ σ * (B + G * D ^ (-σ))) := by
    have e : (1 + T) * (W + ρ ^ σ * (B + G * D ^ (-σ))) - (W + ρ ^ σ * B') =
      T * W + T * (ρ ^ σ * B) + ρ ^ σ * (G * D ^ (-σ)) := by rw [hB']; ring
    have : 0 ≤ T * W + T * (ρ ^ σ * B) + ρ ^ σ * (G * D ^ (-σ)) := by positivity
    linarith
  calc _ ≤ C * (dist y y' / ρ) ^ β * ((1 + T) * (W + ρ ^ σ * (B + G * D ^ (-σ)))) := by gcongr
    _ = _ := by ring

end EllipticRegularity

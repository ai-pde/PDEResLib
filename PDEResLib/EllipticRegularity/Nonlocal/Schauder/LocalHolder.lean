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
  have h1 := (isNonlocalAdmissible_piecewise hσ0 hw hN hxN hφ hM).integrable_comp hd hσ0 hσ
    (pucciPlusFn_continuous (lam := lam) (Lam := Lam)) (abs_pucciPlusFn_le hl hlL)
  have h2 := integrable_comp_mul_kernel (hint x hx)
    (aestronglyMeasurable_secondDiff hw.aestronglyMeasurable x)
    (pucciPlusFn_continuous (lam := lam) (Lam := Lam)) (abs_pucciPlusFn_le hl hlL)
  have hle : w ≤ N.piecewise φ w := le_piecewise hφu fun _ _ ↦ le_rfl
  rw [nonlocalPucciPlus_eq, nonlocalPucciPlus_eq]
  refine mul_le_mul_of_nonneg_left (integral_mono h2 (by convert h1) fun y ↦
    mul_le_mul_of_nonneg_right (pucciPlusFn_mono hl (hl.trans hlL) ?_) (nlKernel_nonneg σ y))
    (by linarith)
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

/-- The constant `2^σ` for orders `σ ≤ 2`. -/
theorem two_rpow_le_four (hσ : σ ≤ 2) : (2 : ℝ) ^ σ ≤ 4 :=
  (Real.rpow_le_rpow_of_exponent_le one_le_two hσ).trans_eq (by norm_num)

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
  have hr : 0 < D / 2 := half_pos hD
  have hsub : ball x (D / 2) ⊆ ball x D := ball_subset_ball (by linarith)
  refine ⟨hv, hw.2.1.congr fun z hz ↦ (heq (hsub hz)).symm, fun z hz N hN hzN hNΩ φ hφ hM hφz hφu ↦
    ?_⟩
  have h1 := hw.2.2 z hz N hN hzN hNΩ φ hφ hM (by rw [hφz, heq (hsub hz)])
    fun y hy ↦ by rw [heq (hsub (hNΩ hy))]; exact hφu y hy
  have hVV (y : E) (hy : y ∈ ball x D) : N.piecewise φ w y - N.piecewise φ v y = 0 := by
    by_cases hy' : y ∈ N
    · simp [hy']
    · simp [hy', heq hy]
  have h2 := (isNonlocalElliptic_nonlocalPucciPlus hd hσ' hσ hl hlL univ).le_add_integral_compl_ball
    hd hσ' hσ hl hlL (mem_univ z) (isNonlocalAdmissible_piecewise hσ' hw.1 hN hzN hφ hM)
    (isNonlocalAdmissible_piecewise hσ' hv hN hzN hφ hM) hr hG (fun y hy ↦ by
      rw [hVV z (hsub hz), hVV y (ball_subset_ball' (by linarith [mem_ball.1 hz]) hy)]) fun y ↦ by
      rw [hVV z (hsub hz), zero_add]
      by_cases hy : y ∈ N
      · simpa [hy] using hG
      · simpa [hy] using (le_abs_self _).trans (hwv y)
  have h8 : (D / 2) ^ (-σ) ≤ 4 * D ^ (-σ) := by
    refine (rpow_neg_le_of_le_mul hD hr two_pos hσ'.le (by linarith)).trans ?_
    gcongr
    exact two_rpow_le_four hσ.le
  have h7 : (2 - σ) * Lam * (2 * G * ∫ y in (ball (0 : E) (D / 2))ᶜ, nlKernel d σ y) ≤
      tailConst d Lam σ₀ * G * D ^ (-σ) := by
    rw [integral_compl_ball_kernel hd hσ' hr]
    calc _ ≤ 2 * Lam * (2 * G * (d * volume.real (ball (0 : E) 1) * (4 * D ^ (-σ)) / σ₀)) := by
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
  set T := tailConst d Lam σ₀
  refine ⟨β, C * (1 + T), hβ, by positivity,
    fun σ hσ0 hσ B W G D ρ w x hB hG hρ hρD hsub hsup hW hwG y hy y' hy' ↦ ?_⟩
  have hD : 0 < D := by linarith
  have hσ' : 0 < σ := hσ₀.trans_le hσ0
  have hW0 : 0 ≤ W := (abs_nonneg _).trans (hW x (mem_ball_self hD))
  -- the truncated function
  set v : E → ℝ := fun z ↦ max (min (w z) W) (-W) with hv
  have hvW (z : E) : |v z| ≤ W :=
    abs_le.2 ⟨le_max_right _ _, max_le (min_le_right _ _) (by linarith)⟩
  have heq : EqOn w v (ball x D) := fun z hz ↦ by
    have := abs_le.1 (hW z hz)
    simp only [hv, min_eq_left this.2, max_eq_left this.1]
  have hwv (z : E) : |w z - v z| ≤ G := by
    have h1 := abs_le.1 (hwG z)
    have h2 : v z ≤ w z + G := max_le ((min_le_left _ _).trans (by linarith)) (by linarith)
    have h3 : w z - G ≤ v z := le_max_of_le_left (le_min (by linarith) (by linarith))
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hvi : IntegrableWeighted σ v := integrableWeighted_of_abs_le hσ'
    (((continuous_id.min continuous_const).max continuous_const).comp_aestronglyMeasurable
      hsub.1.aestronglyMeasurable) hvW
  have hss : ball x (ρ * 1) ⊆ ball x (D / 2) := ball_subset_ball (by linarith)
  have hB' : 1 * (ρ ^ σ * (B + T * G * D ^ (-σ))) ≤
      (1 + T) * (ρ ^ σ * (B + G * D ^ (-σ))) := by
    have : 0 ≤ ρ ^ σ * (T * B + G * D ^ (-σ)) := by positivity
    linarith
  have hmem (z : E) (hz : z ∈ ball x (ρ / 2)) : ρ⁻¹ • (z - x) ∈ ball (0 : E) (1 / 2) :=
    inv_smul_sub_mem_ball hρ (by rwa [mul_one_div])
  have key := h σ hσ0 hσ _ W _ (by positivity)
    ((hsub.congr_ball hd hσ₀ hσ0 hσ hl.le hlL hD hG hvi heq hwv).const_mul_comp_affine hσ'.le hρ
      one_pos hss hB')
    ((hsup.congr_ball hd hσ₀ hσ0 hσ hl.le hlL hD hG hvi heq hwv).const_mul_comp_affine hσ'.le hρ
      one_pos hss hB') (fun z ↦ by rw [one_mul]; exact hvW _) _ (hmem y hy) _ (hmem y' hy')
  have hyD : ball x (ρ / 2) ⊆ ball x D := ball_subset_ball (by linarith)
  simp only [one_mul, smul_inv_smul₀ hρ.ne', add_sub_cancel] at key
  rw [← heq (hyD hy), ← heq (hyD hy'), dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right,
    norm_smul, norm_inv, Real.norm_of_nonneg hρ.le, ← dist_eq_norm, inv_mul_eq_div] at key
  have h9 : 0 ≤ T * W := by positivity
  calc _ ≤ C * (dist y y' / ρ) ^ β * ((1 + T) * (W + ρ ^ σ * (B + G * D ^ (-σ)))) :=
        key.trans (by gcongr; linarith)
    _ = _ := by ring

end EllipticRegularity

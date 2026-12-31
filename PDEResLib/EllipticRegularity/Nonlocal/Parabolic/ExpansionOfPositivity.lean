import PDEResLib.EllipticRegularity.Nonlocal.Parabolic.LongRange
import PDEResLib.EllipticRegularity.Nonlocal.Parabolic.Positivity

/-!
# Expansion of positivity with the long-range gain
 Let `u ≥ 0` in `[t₀, t₀ + S r^{2s}] × B_r(x₀)` be a weak supersolution of `∂ₜu + L_{K(t)} u ≥ −N`.
If `u(t₀) ≥ a` on a fixed fraction of `B_{r/2}(x₀)`, then

  `u(t, x) + C₁ ∫_{t₀}^t m(−u(τ)) dτ + N (t − t₀) ≥ θ (a + c₁ ∫_{t₀}^t m(u(τ)) dτ)`
 for `t ≥ t₀ + τ₀ r^{2s}` and almost every `x ∈ B_{r/4}(x₀)`, where `m(v) = ∫_{ℝᵈ ∖ B_r(x₀)} v₊(y)
|y − x₀|^{−d−2s} dy`. The values of `u` outside the ball are transported into the ball at once, and
their contribution is linear in `u`. This is the source of the Harnack inequalities, without
estimates for the logarithm of `u`.

The proof subtracts a function of time from the restriction of `u` to the ball, which gives a
nonnegative supersolution with right-hand side `0`, and applies the decay estimate for the parabolic
De Giorgi class.
-/

open MeasureTheory Metric Set Filter Topology PDEResLib
open scoped ENNReal NNReal Interval

noncomputable section

namespace EllipticRegularity

variable {d : ℕ} {s : ℝ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **Expansion of positivity** for nonnegative supersolutions with right-hand side `0`. -/
theorem exists_expansion_of_nonneg (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1) {lam Lam A : ℝ}
    (hlam : 0 < lam) (hA : 0 ≤ A) (hLam : 0 ≤ Lam) (R₀ : ℝ) {μ₀ τ₀ S : ℝ} (hμ₀ : 0 < μ₀)
    (hμ₁ : μ₀ ≤ 1) (hτ₀ : 0 < τ₀) (hS : τ₀ ≤ S) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ (K : ℝ → E → E → ℝ) (x₀ : E) (t₀ r a : ℝ) (w : ℝ → E → ℝ),
      IsParabolicNonlocalKernel s lam Lam A K → 0 < r → r ≤ R₀ →
      IsParabolicNonlocalSuper s (Icc t₀ (t₀ + r ^ (2 * s) * S)) (ball x₀ r) K 0 w →
      (∀ t ∈ Icc t₀ (t₀ + r ^ (2 * s) * S), ∀ᵐ x : E, 0 ≤ w t x) → 0 ≤ a →
      ENNReal.ofReal μ₀ * volume (ball x₀ r) ≤ volume {y | y ∈ ball x₀ r ∧ a ≤ w t₀ y} →
      ∀ t ∈ Icc (t₀ + r ^ (2 * s) * τ₀) (t₀ + r ^ (2 * s) * S),
        ∀ᵐ x ∂volume.restrict (ball x₀ (r / 2)), θ * a ≤ w t x := by
  have hR₀' : 0 ≤ max R₀ 0 := le_max_right _ _
  have hC := caccioppoliConst_nonneg (d := d) hs1 hlam hLam hA hR₀'
  obtain ⟨θ, ε₀, hθ, hθ1, hε₀, h⟩ := exists_decay_of_memPFDGPlus (d := d) hd hs hs1
    (half_pos hlam) (mul_nonneg (half_pos hlam).le hC) hμ₀ hμ₁ hτ₀ hS
  refine ⟨θ, hθ, hθ1, fun K x₀ t₀ r a w hK hr hrR hw hw0 ha hmeas t ht ↦ ?_⟩
  have hl : 0 < r ^ (2 * s) := by positivity
  have htI : t ∈ Icc t₀ (t₀ + r ^ (2 * s) * S) :=
    ⟨(le_add_of_nonneg_right (by positivity)).trans ht.1, ht.2⟩
  rcases ha.eq_or_lt with rfl | ha
  · filter_upwards [ae_restrict_of_ae (hw0 t htI)] with x hx
    rwa [mul_zero]
  have hsub : IsParabolicNonlocalSub s (Icc t₀ (t₀ + r ^ (2 * s) * S)) (ball x₀ r) K 0
      fun t x ↦ -w t x := by
    have e : (fun (t : ℝ) (x : E) ↦ -(0 : ℝ → E → ℝ) t x) = 0 := by
      funext t x
      simp
    exact e ▸ hw.neg
  have hP := hsub.memPFDGPlus hd hs hs1 hK (hrR.trans (le_max_left R₀ 0))
  have hI : ∀ τ ∈ Icc 0 S, t₀ + r ^ (2 * s) * τ ∈ Icc t₀ (t₀ + r ^ (2 * s) * S) := fun τ hτ ↦
    ⟨le_add_of_nonneg_right (mul_nonneg hl.le hτ.1), by gcongr; exact hτ.2⟩
  have hB : ∀ y ∈ ball (0 : E) 1, x₀ + r • y ∈ ball x₀ r := fun y hy ↦ by
    rw [mem_ball_zero_iff] at hy
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    nlinarith
  set v : ℝ → E → ℝ := fun τ y ↦ a⁻¹ * -w (t₀ + r ^ (2 * s) * τ) (x₀ + r • y) + 1 with hv
  have hvP := (hP.comp_affine hr t₀ x₀ hI hB).affine (inv_pos.2 ha) 1
  have hvm : Measurable (Function.uncurry v) := by
    refine ((hw.1.measurable.comp (f := fun p : ℝ × E ↦ (t₀ + r ^ (2 * s) * p.1, x₀ + r • p.2))
      (by fun_prop)).neg.const_mul a⁻¹).add_const 1
  have hv1 : ∀ τ ∈ Icc 0 S, ∀ᵐ y : E, v τ y ≤ 1 := fun τ hτ ↦ by
    have h1 := ((measurePreserving_add_left volume x₀).quasiMeasurePreserving.comp
      (Measure.quasiMeasurePreserving_smul volume hr.ne')).ae (hw0 _ (hI τ hτ))
    filter_upwards [h1] with y hy
    have : 0 ≤ a⁻¹ * w (t₀ + r ^ (2 * s) * τ) (x₀ + r • y) := mul_nonneg (inv_pos.2 ha).le hy
    simp only [hv]
    linarith
  have hvt : ∀ᵐ τ ∂volume.restrict (Icc 0 S),
      fractionalTail d s (fun y ↦ max (v τ y - 1) 0) 0 1 ≤ ENNReal.ofReal ε₀ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    refine le_trans (le_of_eq ?_) zero_le
    rw [fractionalTail_eq, tailIntegral, lintegral_congr_ae (g := fun _ ↦ 0), lintegral_zero,
      mul_zero]
    filter_upwards [ae_restrict_of_ae (hv1 τ hτ)] with y hy
    rw [max_eq_right (by linarith), eNorm_zero, zero_mul]
  have hvm0 : ENNReal.ofReal μ₀ * volume (ball (0 : E) 1) ≤
      volume {y | y ∈ ball (0 : E) 1 ∧ v 0 y ≤ 0} := by
    have e1 := setLIntegral_ball_eq_comp_affine (d := d) 1 x₀ 0 hr 1
    simp only [smul_zero, add_zero, mul_one, Pi.one_apply, setLIntegral_one] at e1
    rw [e1, volume_eq_preimage_affine x₀ hr {y | y ∈ ball x₀ r ∧ a ≤ w t₀ y},
      mul_left_comm] at hmeas
    refine ((ENNReal.mul_le_mul_iff_right (by simp [hr]) ENNReal.ofReal_ne_top).1 hmeas).trans
      (measure_mono fun y hy ↦ ⟨?_, ?_⟩)
    · have h1 : x₀ + r • y ∈ ball x₀ r := hy.1
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le] at h1
      rw [mem_ball_zero_iff]
      nlinarith
    · have h1 : a ≤ w t₀ (x₀ + r • y) := hy.2
      have h2 : 1 ≤ a⁻¹ * w t₀ (x₀ + r • y) := by rwa [inv_mul_eq_div, one_le_div ha]
      simp only [hv, mul_zero, add_zero]
      linarith
  have hτ : (t - t₀) / r ^ (2 * s) ∈ Icc τ₀ S :=
    ⟨by rw [le_div_iff₀ hl]; linarith [ht.1], by rw [div_le_iff₀ hl]; linarith [ht.2]⟩
  have hmain := h v hvm hvP (fun τ hτ ↦ ae_restrict_of_ae (hv1 τ hτ)) hvt hvm0 _ hτ
  have e2 : t₀ + r ^ (2 * s) * ((t - t₀) / r ^ (2 * s)) = t := by field_simp; ring
  simp only [hv, e2] at hmain
  rw [show r / 2 = r * (1 / 2) by ring]
  filter_upwards [(ae_restrict_cyl_iff (G := euclidean d) hr one_half_pos (z := x₀)
    (P := fun x ↦ a⁻¹ * -w t x + 1 ≤ 1 - θ)).mpr hmain] with x hx
  have h3 : θ ≤ a⁻¹ * w t x := by linarith
  rwa [inv_mul_eq_div, le_div_iff₀ ha] at h3

/-- **Expansion of positivity with the long-range gain.** Let `u ≥ 0` in `[t₀, t₀ + S r^{2s}] ×
B_r(x₀)` be a supersolution for `−N`, with `u(t₀) ≥ a` on a fraction `μ₀` of `B_{r/2}(x₀)`. After
the time `τ₀ r^{2s}`, the function `u` is bounded below on `B_{r/4}(x₀)` by a multiple of `a` and of
the integral in time of the far mass of `u`, up to the far mass of `−u` and the right-hand side. -/
theorem exists_expansion_add_farMass (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1) {lam Lam A : ℝ}
    (hlam : 0 < lam) (hA : 0 ≤ A) (hLam : 0 ≤ Lam) (R₀ : ℝ) {μ₀ τ₀ S : ℝ} (hμ₀ : 0 < μ₀)
    (hμ₁ : μ₀ ≤ 1) (hτ₀ : 0 < τ₀) (hS : τ₀ ≤ S) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ (K : ℝ → E → E → ℝ) (x₀ : E) (t₀ r a N : ℝ) (Ω : Set E)
      (u : ℝ → E → ℝ), IsParabolicNonlocalKernel s lam Lam A K → 0 < r → r ≤ R₀ → ball x₀ r ⊆ Ω →
      0 ≤ N → IsParabolicNonlocalSuper s (Icc t₀ (t₀ + r ^ (2 * s) * S)) Ω K (fun _ _ ↦ -N) u →
      (∀ t ∈ Icc t₀ (t₀ + r ^ (2 * s) * S), ∀ᵐ x ∂volume.restrict (ball x₀ r), 0 ≤ u t x) → 0 ≤ a →
      ENNReal.ofReal μ₀ * volume (ball x₀ (r / 2)) ≤
        volume {y | y ∈ ball x₀ (r / 2) ∧ a ≤ u t₀ y} →
      ∀ t ∈ Icc (t₀ + r ^ (2 * s) * τ₀) (t₀ + r ^ (2 * s) * S),
        ∀ᵐ x ∂volume.restrict (ball x₀ (r / 4)),
          θ * (a + lam * (3 / 2) ^ (-((d : ℝ) + 2 * s)) * ∫ τ in t₀..t, farMass s x₀ r (u τ)) ≤
            u t x + Lam * 2 ^ ((d : ℝ) + 2 * s) * (∫ τ in t₀..t, farMass s x₀ r fun y ↦ -u τ y) +
              N * (t - t₀) := by
  have h2 : (0 : ℝ) < 2 ^ (2 * s) := by positivity
  obtain ⟨θ, hθ, hθ1, h⟩ := exists_expansion_of_nonneg (d := d) hd hs hs1 hlam hA hLam R₀ hμ₀ hμ₁
    (mul_pos h2 hτ₀) (mul_le_mul_of_nonneg_left hS h2.le)
  refine ⟨θ, hθ, hθ1, fun K x₀ t₀ r a N Ω u hK hr hrR hΩ hN hu hu0 ha hmeas t ht ↦ ?_⟩
  have hl : 0 < r ^ (2 * s) := by positivity
  have hscale : ∀ σ : ℝ, (r / 2) ^ (2 * s) * (2 ^ (2 * s) * σ) = r ^ (2 * s) * σ := fun σ ↦ by
    rw [Real.div_rpow hr.le two_pos.le]
    field_simp
  set c₁ : ℝ := lam * (3 / 2) ^ (-((d : ℝ) + 2 * s)) with hc₁
  set C₁ : ℝ := Lam * 2 ^ ((d : ℝ) + 2 * s) with hC₁
  have hc₁0 : 0 ≤ c₁ := by positivity
  have hC₁0 : 0 ≤ C₁ := by positivity
  set T := t₀ + r ^ (2 * s) * S with hT
  have ht0 : t₀ ≤ t := (le_add_of_nonneg_right (by positivity)).trans ht.1
  have ht0T : t₀ ≤ T := ht0.trans ht.2
  -- the two right-hand sides
  have hi1 := (hu.1.integrableOn_farMass hs Subset.rfl x₀ hr).const_mul c₁
  have hi2 := ((hu.1.neg.integrableOn_farMass hs Subset.rfl x₀ hr).const_mul C₁).add
    (integrable_const N)
  set p₁ : ℝ → ℝ := (Icc t₀ t).indicator fun τ ↦ c₁ * farMass s x₀ r (u τ) with hp₁
  set p₂ : ℝ → ℝ := (Icc t₀ T).indicator fun τ ↦ C₁ * farMass s x₀ r (fun y ↦ -u τ y) + N with hp₂
  have hp₁i : Integrable p₁ := (integrable_indicator_iff measurableSet_Icc).2
    (IntegrableOn.mono_set hi1 (Icc_subset_Icc_right ht.2))
  have hp₂i : Integrable p₂ := (integrable_indicator_iff measurableSet_Icc).2 hi2
  have hp₁0 : ∀ τ, 0 ≤ p₁ τ := indicator_nonneg fun τ _ ↦ mul_nonneg hc₁0 (farMass_nonneg _ _ _ _)
  have hp₂0 : ∀ τ, 0 ≤ p₂ τ := indicator_nonneg fun τ _ ↦
    add_nonneg (mul_nonneg hC₁0 (farMass_nonneg _ _ _ _)) hN
  set P₁ : ℝ → ℝ := fun τ ↦ ∫ σ in t₀..τ, p₁ σ with hP₁
  set P₂ : ℝ → ℝ := fun τ ↦ ∫ σ in t₀..τ, p₂ σ with hP₂
  have hint : ∀ {p : ℝ → ℝ}, Integrable p → ∀ a b, IntervalIntegrable p volume a b :=
    fun hp a b ↦ hp.intervalIntegrable
  -- the integral of `p₁` is largest at the time `t`
  have hG : ∀ τ, P₁ τ ≤ P₁ t := fun τ ↦ by
    rcases le_total τ t with hτ | hτ
    · have := intervalIntegral.integral_add_adjacent_intervals (hint hp₁i t₀ τ) (hint hp₁i τ t)
      have h3 : 0 ≤ ∫ σ in τ..t, p₁ σ := intervalIntegral.integral_nonneg hτ fun σ _ ↦ hp₁0 σ
      simp only [hP₁]
      linarith
    · have := intervalIntegral.integral_add_adjacent_intervals (hint hp₁i t₀ t) (hint hp₁i t τ)
      have h3 : ∫ σ in t..τ, p₁ σ = 0 := by
        rw [intervalIntegral.integral_of_le hτ]
        refine setIntegral_eq_zero_of_forall_eq_zero fun σ hσ ↦ ?_
        exact indicator_of_notMem (fun h : σ ∈ Icc t₀ t ↦ absurd h.2 (not_le.2 hσ.1)) _
      simp only [hP₁]
      linarith
  have hP₂0 : ∀ τ ∈ Icc t₀ T, 0 ≤ P₂ τ := fun τ hτ ↦
    intervalIntegral.integral_nonneg hτ.1 fun σ _ ↦ hp₂0 σ
  -- the auxiliary supersolution
  set w : ℝ → E → ℝ := fun τ x ↦ (ball x₀ r).indicator (u τ) x - (P₁ τ - P₂ τ - P₁ t) with hw
  have hw1 : IsParabolicNonlocalSuper s (Icc t₀ T) (ball x₀ (r / 2)) K
      (fun τ _ ↦ p₁ τ - p₂ τ) fun τ ↦ (ball x₀ r).indicator (u τ) := by
    refine hu.indicator_ball hs hK hr hΩ (p₀ := fun _ ↦ -N)
      (fun a b _ ↦ continuousOn_const.integrableOn_Icc)
      (fun a b _ ↦ (hp₁i.sub hp₂i).integrableOn) ?_
    filter_upwards [hu.1.ae_integrableWeighted Subset.rfl, ae_restrict_mem measurableSet_Icc]
      with τ h3 h4
    rw [farGain_eq hs lam Lam h3 x₀ hr, hp₂, indicator_of_mem h4]
    have h5 : p₁ τ ≤ c₁ * farMass s x₀ r (u τ) :=
      indicator_le_self' (fun _ _ ↦ mul_nonneg hc₁0 (farMass_nonneg _ _ _ _)) τ
    linarith
  have hw2 : IsParabolicNonlocalSuper s (Icc t₀ T) (ball x₀ (r / 2)) K 0 w := by
    refine hw1.sub_primitive hs (P := fun τ ↦ P₁ τ - P₂ τ - P₁ t) ?_ fun a b _ _ ↦ ?_
    · exact ((intervalIntegral.continuous_primitive (hint hp₁i) t₀).sub
        (intervalIntegral.continuous_primitive (hint hp₂i) t₀)).sub continuous_const
    · rw [intervalIntegral.integral_sub (hint hp₁i a b) (hint hp₂i a b)]
      simp only [hP₁, hP₂]
      rw [← intervalIntegral.integral_interval_sub_left (hint hp₁i t₀ b) (hint hp₁i t₀ a),
        ← intervalIntegral.integral_interval_sub_left (hint hp₂i t₀ b) (hint hp₂i t₀ a)]
      ring
  have hw0 : ∀ τ ∈ Icc t₀ T, ∀ᵐ x : E, 0 ≤ w τ x := fun τ hτ ↦ by
    filter_upwards [(ae_restrict_iff' measurableSet_ball).1 (hu0 τ hτ)] with x hx
    have h3 : 0 ≤ (ball x₀ r).indicator (u τ) x := by
      by_cases hxr : x ∈ ball x₀ r
      · rw [indicator_of_mem hxr]
        exact hx hxr
      · rw [indicator_of_notMem hxr]
    simp only [hw]
    linarith [hG τ, hP₂0 τ hτ]
  have hG0 : 0 ≤ P₁ t := by simpa [hP₁] using hG t₀
  have hsub : ball x₀ (r / 2) ⊆ ball x₀ r := ball_subset_ball (by linarith)
  have hmain := h K x₀ t₀ (r / 2) (a + P₁ t) w hK (half_pos hr) (by linarith)
    (by rw [hscale]; exact hw2) (by rw [hscale]; exact hw0) (add_nonneg ha hG0)
    (hmeas.trans (measure_mono fun y hy ↦ ⟨hy.1, by
      have h3 : a ≤ u t₀ y := hy.2
      simp only [hw, hP₁, hP₂, indicator_of_mem (hsub hy.1), intervalIntegral.integral_same]
      linarith⟩)) t (by rw [hscale, hscale]; exact ht)
  rw [show r / 2 / 2 = r / 4 by ring] at hmain
  have e1 : P₁ t = c₁ * ∫ τ in t₀..t, farMass s x₀ r (u τ) := by
    simp only [hP₁]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
    rw [uIcc_of_le ht0] at hσ
    exact indicator_of_mem hσ _
  have e2 : P₂ t = C₁ * (∫ τ in t₀..t, farMass s x₀ r fun y ↦ -u τ y) + N * (t - t₀) := by
    have h3 : P₂ t = ∫ τ in t₀..t, (C₁ * farMass s x₀ r (fun y ↦ -u τ y) + N) := by
      refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
      rw [uIcc_of_le ht0] at hσ
      exact indicator_of_mem (show σ ∈ Icc t₀ T from ⟨hσ.1, hσ.2.trans ht.2⟩) _
    rw [h3, intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul, mul_comm N]
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht0).2
        (((hu.1.neg.integrableOn_farMass hs Subset.rfl x₀ hr).mono_set
          (Icc_subset_Icc_right ht.2)).const_mul C₁)
    · exact intervalIntegrable_const
  filter_upwards [hmain, ae_restrict_mem measurableSet_ball] with x hx hxb
  rw [← e1]
  have h3 : w t x = u t x + P₂ t := by
    simp only [hw, indicator_of_mem (ball_subset_ball (by linarith : r / 4 ≤ r) hxb)]
    ring
  rw [h3, e2] at hx
  linarith

end EllipticRegularity

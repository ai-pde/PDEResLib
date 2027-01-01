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

/-- The fraction of the unit ball on which the rescaled function `1 − a⁻¹ v(x₀ + r ·)` is not
positive. -/
private theorem mul_volume_le_rescaled {x₀ : E} {r a : ℝ} (hr : 0 < r) (ha : 0 < a) {v : E → ℝ}
    {m : ℝ≥0∞} (h : m * volume (ball x₀ r) ≤ volume {y | y ∈ ball x₀ r ∧ a ≤ v y}) :
    m * volume (ball (0 : E) 1) ≤
      volume {y | y ∈ ball (0 : E) 1 ∧ a⁻¹ * -v (x₀ + r • y) + 1 ≤ 0} := by
  have e1 : (fun y ↦ x₀ + r • y) ⁻¹' ball x₀ r = ball (0 : E) 1 := by
    simpa only [mul_one] using preimage_affine_ball_zero x₀ hr 1
  rw [volume_eq_preimage_affine x₀ hr (ball x₀ r), volume_eq_preimage_affine x₀ hr
    {y | y ∈ ball x₀ r ∧ a ≤ v y}, mul_left_comm, e1] at h
  refine ((ENNReal.mul_le_mul_iff_right (by simp [hr]) ENNReal.ofReal_ne_top).1 h).trans
    (measure_mono fun y hy ↦ ⟨e1 ▸ hy.1, ?_⟩)
  have h3 : 1 ≤ a⁻¹ * v (x₀ + r • y) := by rw [inv_mul_eq_div, one_le_div ha]; exact hy.2
  linarith

/-- The primitive from `t₀` of a nonnegative function on `[t₀, t]`, extended by zero, is largest at
the time `t`. -/
private theorem intervalIntegral_indicator_le {t₀ t : ℝ} {p : ℝ → ℝ} (hp0 : ∀ τ, 0 ≤ p τ)
    (hpi : Integrable ((Icc t₀ t).indicator p)) (τ : ℝ) :
    ∫ σ in t₀..τ, (Icc t₀ t).indicator p σ ≤ ∫ σ in t₀..t, (Icc t₀ t).indicator p σ := by
  rw [← sub_nonneg, intervalIntegral.integral_interval_sub_left hpi.intervalIntegrable
    hpi.intervalIntegrable]
  rcases le_total τ t with hτ | hτ
  · exact intervalIntegral.integral_nonneg hτ fun σ _ ↦ indicator_nonneg (fun σ _ ↦ hp0 σ) σ
  · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hτ,
      setIntegral_eq_zero_of_forall_eq_zero fun σ (hσ : σ ∈ Ioc t τ) ↦
        indicator_of_notMem (fun h : σ ∈ Icc t₀ t ↦ hσ.1.not_ge h.2) _, neg_zero]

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
  have hI : ∀ τ ∈ Icc 0 S, t₀ + r ^ (2 * s) * τ ∈ Icc t₀ (t₀ + r ^ (2 * s) * S) := fun τ hτ ↦
    ⟨le_add_of_nonneg_right (mul_nonneg hl.le hτ.1), by gcongr; exact hτ.2⟩
  obtain ⟨σ, rfl⟩ : ∃ σ, t = t₀ + r ^ (2 * s) * σ := ⟨(t - t₀) / r ^ (2 * s), by field_simp; ring⟩
  have hσ : σ ∈ Icc τ₀ S := ⟨le_of_mul_le_mul_left (le_of_add_le_add_left ht.1) hl,
    le_of_mul_le_mul_left (le_of_add_le_add_left ht.2) hl⟩
  rcases ha.eq_or_lt with rfl | ha
  · filter_upwards [ae_restrict_of_ae (hw0 _ (hI σ ⟨hτ₀.le.trans hσ.1, hσ.2⟩))] with x hx
    rwa [mul_zero]
  have hP := hw.neg_of_zero.memPFDGPlus hd hs hs1 hK (hrR.trans (le_max_left R₀ 0))
  have hB : ∀ y ∈ ball (0 : E) 1, x₀ + r • y ∈ ball x₀ r := fun y hy ↦ by
    simpa only [mul_one] using add_smul_mem_ball hr x₀ hy
  set v : ℝ → E → ℝ := fun τ y ↦ a⁻¹ * -w (t₀ + r ^ (2 * s) * τ) (x₀ + r • y) + 1 with hv
  have hvP := (hP.comp_affine hr t₀ x₀ hI hB).affine (inv_pos.2 ha) 1
  have hwm := hw.1.measurable
  have hvm : Measurable (Function.uncurry v) := by fun_prop
  have hv1 : ∀ τ ∈ Icc 0 S, ∀ᵐ y : E, v τ y ≤ 1 := fun τ hτ ↦ by
    filter_upwards [((measurePreserving_add_left volume x₀).quasiMeasurePreserving.comp
      (Measure.quasiMeasurePreserving_smul volume hr.ne')).ae (hw0 _ (hI τ hτ))] with y hy
    have : 0 ≤ a⁻¹ * w (t₀ + r ^ (2 * s) * τ) (x₀ + r • y) := mul_nonneg (inv_pos.2 ha).le hy
    simp only [hv]
    linarith
  have hvt : ∀ᵐ τ ∂volume.restrict (Icc 0 S),
      fractionalTail d s (fun y ↦ max (v τ y - 1) 0) 0 1 ≤ ENNReal.ofReal ε₀ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    refine (fractionalTail_mono_ae (v := 0) ?_ 0 1).trans (by simp [fractionalTail])
    filter_upwards [hv1 τ hτ] with y hy
    rw [max_eq_right (by linarith), Pi.zero_apply]
  have hvm0 : ENNReal.ofReal μ₀ * volume (ball (0 : E) 1) ≤
      volume {y | y ∈ ball (0 : E) 1 ∧ v 0 y ≤ 0} := by
    simpa only [hv, mul_zero, add_zero] using mul_volume_le_rescaled hr ha hmeas
  rw [show r / 2 = r * (1 / 2) by ring]
  filter_upwards [(ae_restrict_cyl_iff (G := euclidean d) hr one_half_pos (z := x₀)
    (P := fun x ↦ a⁻¹ * -w (t₀ + r ^ (2 * s) * σ) x + 1 ≤ 1 - θ)).mpr
      (h v hvm hvP (fun τ hτ ↦ ae_restrict_of_ae (hv1 τ hτ)) hvt hvm0 σ hσ)] with x hx
  have h3 : θ ≤ a⁻¹ * w (t₀ + r ^ (2 * s) * σ) x := by linarith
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
  have hscale (σ : ℝ) : (r / 2) ^ (2 * s) * (2 ^ (2 * s) * σ) = r ^ (2 * s) * σ := by
    rw [← mul_assoc, ← Real.mul_rpow (by positivity) two_pos.le, div_mul_cancel₀ _ two_ne_zero]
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
  have hp₂0 : ∀ τ, 0 ≤ p₂ τ := indicator_nonneg fun τ _ ↦
    add_nonneg (mul_nonneg hC₁0 (farMass_nonneg _ _ _ _)) hN
  set G : ℝ → ℝ := fun τ ↦ ∫ σ in t₀..τ, (p₁ σ - p₂ σ) with hG
  have hG' (τ : ℝ) : G τ = (∫ σ in t₀..τ, p₁ σ) - ∫ σ in t₀..τ, p₂ σ :=
    intervalIntegral.integral_sub hp₁i.intervalIntegrable hp₂i.intervalIntegrable
  -- the integral of `p₁` is largest at the time `t`
  set P := ∫ σ in t₀..t, p₁ σ with hP
  have hP1 : ∀ τ, ∫ σ in t₀..τ, p₁ σ ≤ P := intervalIntegral_indicator_le
    (fun τ ↦ mul_nonneg hc₁0 (farMass_nonneg _ _ _ _)) hp₁i
  have hP0 : 0 ≤ P := by simpa using hP1 t₀
  -- the auxiliary supersolution
  set w : ℝ → E → ℝ := fun τ x ↦ (ball x₀ r).indicator (u τ) x - (G τ - P) with hw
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
    have hi (a b : ℝ) := (hp₁i.sub hp₂i).intervalIntegrable (a := a) (b := b)
    refine hw1.sub_primitive hs (P := fun τ ↦ G τ - P)
      ((intervalIntegral.continuous_primitive hi t₀).sub continuous_const) fun a b _ _ ↦ ?_
    rw [sub_sub_sub_cancel_right]
    exact (intervalIntegral.integral_interval_sub_left (hi t₀ b) (hi t₀ a)).symm
  have hw0 : ∀ τ ∈ Icc t₀ T, ∀ᵐ x : E, 0 ≤ w τ x := fun τ hτ ↦ by
    filter_upwards [(ae_restrict_iff' measurableSet_ball).1 (hu0 τ hτ)] with x hx
    have h3 : 0 ≤ (ball x₀ r).indicator (u τ) x := indicator_apply_nonneg hx
    linarith [hG' τ, hP1 τ, intervalIntegral.integral_nonneg (μ := volume) hτ.1 fun σ _ ↦ hp₂0 σ]
  have hmain := h K x₀ t₀ (r / 2) (a + P) w hK (half_pos hr) (by linarith)
  simp only [hscale, show r / 2 / 2 = r / 4 by ring] at hmain
  have e1 : P = c₁ * ∫ τ in t₀..t, farMass s x₀ r (u τ) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral_indicator_Icc ht0 le_rfl _
  have e2 : ∫ σ in t₀..t, p₂ σ =
      C₁ * (∫ τ in t₀..t, farMass s x₀ r fun y ↦ -u τ y) + N * (t - t₀) := by
    rw [hp₂, intervalIntegral_indicator_Icc ht0 ht.2, intervalIntegral.integral_add
      ((hu.1.neg.intervalIntegrable_farMass hs ht0 (Icc_subset_Icc_right ht.2) x₀ hr).const_mul C₁)
      intervalIntegrable_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul, mul_comm N]
  have hmeas' : ENNReal.ofReal μ₀ * volume (ball x₀ (r / 2)) ≤
      volume {y | y ∈ ball x₀ (r / 2) ∧ a + P ≤ w t₀ y} :=
    hmeas.trans (measure_mono fun y hy ↦ ⟨hy.1, by
      simp only [hw, hG, indicator_of_mem (ball_subset_ball (half_le_self hr.le) hy.1),
        intervalIntegral.integral_same]
      linarith [show a ≤ u t₀ y from hy.2]⟩)
  filter_upwards [hmain hw2 hw0 (add_nonneg ha hP0) hmeas' t ht,
    ae_restrict_mem measurableSet_ball] with x hx hxb
  simp only [hw, indicator_of_mem (ball_subset_ball (by linarith : r / 4 ≤ r) hxb), hG', e2] at hx
  rw [← e1]
  linarith

end EllipticRegularity

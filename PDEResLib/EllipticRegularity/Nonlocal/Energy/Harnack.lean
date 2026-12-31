import PDEResLib.EllipticRegularity.Elliptic.Euclidean.WeakHarnack
import PDEResLib.EllipticRegularity.Elliptic.Euclidean.LocalMaximum
import PDEResLib.EllipticRegularity.Nonlocal.Energy.Class

/-!
# The Harnack inequality for fractional De Giorgi classes

A function in the fractional De Giorgi class of `B_R(x)` which is nonnegative in `B_R(x)`, but not
necessarily outside, satisfies the Harnack inequality in smaller balls `B_r(x)`, with the additional
term `(r/R)^{2s} Tail(u₋; x, R)`.

## Main results

* `exists_weakHarnack_of_memFDGMinus`: the **weak Harnack inequality** for the lower class.
* `exists_tail_posPart_le`: the tail of `u₊` is bounded by the supremum of `u` on a ball and the
  tail of `u₋`, for the lower class.
* `exists_harnack_of_mem_fdgClass`: the **Harnack inequality**.

## Implementation notes

The weak Harnack inequality follows from expansion of positivity, which is the
measure-to-pointwise estimate `exists_ae_le_one_sub_of_memFDGPlus` applied to `(t − u)/t`. For the
Harnack inequality the tail of `u₊` in the local boundedness estimate is controlled by the good term
of the Caccioppoli inequality, and the supremum is absorbed.

## References

* A. Di Castro, T. Kuusi, G. Palatucci, *Nonlocal Harnack inequalities*, J. Funct. Anal. 267 (2014).
* M. Cozzi, *Regularity results and Harnack inequalities for minimizers and solutions of nonlocal
  problems: a unified approach via fractional De Giorgi classes*, J. Funct. Anal. 272 (2017).
-/

open MeasureTheory Metric Set
open scoped ENNReal

noncomputable section

namespace EllipticRegularity

variable {d : ℕ} {s H : ℝ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The tail is monotone for a.e. inequalities. -/
theorem fractionalTail_mono_ae {u v : E → ℝ} (huv : ∀ᵐ y : E, |u y| ≤ |v y|) (z : E) (r : ℝ) :
    fractionalTail d s u z r ≤ fractionalTail d s v z r := by
  unfold fractionalTail
  refine mul_le_mul' le_rfl (lintegral_mono_ae ((ae_restrict_of_ae huv).mono fun y hy ↦ ?_))
  refine mul_le_mul' ?_ le_rfl
  simpa only [Real.eNorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal hy

/-- **The tail at another centre**: if `v = 0` a.e. on `B_R(x)` and `|z − x| ≤ σ R` with `σ < 1`,
then `Tail(v; z, ρ) ≤ (ρ/R)^{2s} (1 − σ)^{−d−2s} Tail(v; x, R)`. -/
theorem fractionalTail_le_of_dist_le (hs : 0 ≤ s) {v : E → ℝ} {x z : E} {R ρ σ : ℝ} (hR : 0 < R)
    (hρ : 0 ≤ ρ) (hσ1 : σ < 1) (hz : dist z x ≤ σ * R)
    (hv : ∀ᵐ y ∂volume.restrict (ball x R), v y = 0) :
    fractionalTail d s v z ρ ≤
      ENNReal.ofReal ((ρ / R) ^ (2 * s) * (1 - σ) ^ (-((d : ℝ) + 2 * s))) *
        fractionalTail d s v x R := by
  have hσ : 0 < 1 - σ := by linarith
  have hq : 0 ≤ (d : ℝ) + 2 * s := by positivity
  have h1 : tailIntegral d s v z ρ ≤
      ENNReal.ofReal ((1 - σ) ^ (-((d : ℝ) + 2 * s))) * tailIntegral d s v x R := by
    set g : E → ℝ≥0∞ := fun y ↦ ‖v y‖ₑ * ENNReal.ofReal (‖y - z‖ ^ (-((d : ℝ) + 2 * s)))
    have h0 : ∫⁻ y in ball x R, g y = 0 := by
      rw [lintegral_congr_ae (g := fun _ ↦ 0) (hv.mono fun y hy ↦ by simp [g, hy]), lintegral_zero]
    calc tailIntegral d s v z ρ ≤ ∫⁻ y, g y := setLIntegral_le_lintegral _ _
      _ = ∫⁻ y in (ball x R)ᶜ, g y := by
        rw [← lintegral_add_compl g (measurableSet_ball (x := x) (ε := R)), h0, zero_add]
      _ ≤ ∫⁻ y in (ball x R)ᶜ, ENNReal.ofReal ((1 - σ) ^ (-((d : ℝ) + 2 * s))) *
          (‖v y‖ₑ * ENNReal.ofReal (‖y - x‖ ^ (-((d : ℝ) + 2 * s)))) := by
        refine setLIntegral_mono' measurableSet_ball.compl fun y hyR ↦ ?_
        simp only [g]
        rw [mul_left_comm]
        refine mul_le_mul' le_rfl ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow hσ.le (norm_nonneg _)]
        have hyx : R ≤ ‖y - x‖ := by simpa [dist_eq_norm] using hyR
        have hyx0 : 0 < ‖y - x‖ := hR.trans_le hyx
        refine ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith))
        have h2 : ‖y - x‖ ≤ ‖y - z‖ + ‖z - x‖ := by
          simpa using norm_add_le (y - z) (z - x)
        rw [dist_eq_norm] at hz
        rcases le_total 0 σ with h0 | h0
        · nlinarith
        · nlinarith [norm_nonneg (z - x)]
      _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  rw [fractionalTail_eq, fractionalTail_eq]
  calc _ ≤ ENNReal.ofReal (ρ ^ (2 * s)) *
        (ENNReal.ofReal ((1 - σ) ^ (-((d : ℝ) + 2 * s))) * tailIntegral d s v x R) := by gcongr
    _ = _ := by
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), Real.div_rpow hρ hR.le]
      congr 2
      field_simp

/-! ### Expansion of positivity -/

/-- **Expansion of positivity** for the lower fractional De Giorgi class: if `u ≥ 0` on `B_r(z)`,
`u ≥ t` on a fraction `μ₀` of the ball, and `Tail(u₋; z, r) ≤ ε₀ t`, then `u ≥ θ t` on
`B_{r/2}(z)`. -/
theorem exists_expansion_positivity_of_memFDGMinus (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (hH : 0 ≤ H) {μ₀ : ℝ} (hμ₀ : 0 < μ₀) :
    ∃ θ ε₀ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ 0 < ε₀ ∧ ∀ (z : E) (r : ℝ), 0 < r → ∀ u : E → ℝ, Measurable u →
      ∫⁻ x in ball z r, ENNReal.ofReal (u x ^ 2) < ⊤ → MemFDGMinus s H (ball z r) u →
      (∀ᵐ y ∂volume.restrict (ball z r), 0 ≤ u y) → ∀ t, 0 < t →
      fractionalTail d s (fun y ↦ max (-u y) 0) z r ≤ ENNReal.ofReal (ε₀ * t) →
      ENNReal.ofReal μ₀ * volume (ball z r) ≤ volume {y | y ∈ ball z r ∧ t ≤ u y} →
      ∀ᵐ y ∂volume.restrict (ball z (r / 2)), θ * t ≤ u y := by
  obtain ⟨θ, ε₀, hθ, hε₀, h⟩ := exists_ae_le_one_sub_of_memFDGPlus d hd hs hs1 hH hμ₀
  refine ⟨min θ 1, ε₀, lt_min hθ one_pos, min_le_right _ _, hε₀,
    fun z r hr u hu hu2 hP hu0 t ht hT hm ↦ ?_⟩
  set w : E → ℝ := fun y ↦ t⁻¹ * -u (z + r • y) + 1
  have haff : Measurable fun y : E ↦ z + r • y := (measurableEmbedding_affine z hr.ne').measurable
  have hpre : (fun y : E ↦ z + r • y) ⁻¹' ball z r = ball 0 1 := by
    have := preimage_affine_ball z (0 : E) hr 1
    rwa [smul_zero, add_zero, mul_one] at this
  have hw2 : ∫⁻ x in ball (0 : E) 1, ENNReal.ofReal (w x ^ 2) < ⊤ := by
    refine lintegral_sq_affine_lt_top (u := fun y ↦ -u (z + r • y)) ?_ _ _
    have h1 := setLIntegral_ball_eq_comp_affine (fun x ↦ ENNReal.ofReal (u x ^ 2)) z 0 hr 1
    rw [smul_zero, add_zero, mul_one] at h1
    rw [h1] at hu2
    simpa only [neg_sq] using ENNReal.lt_top_of_mul_ne_top_right hu2.ne (by simp [hr])
  have h1 : ∀ᵐ y ∂volume.restrict (ball (0 : E) 1), 0 ≤ u (z + r • y) := by
    refine (ae_restrict_cyl_iff (G := euclidean d) hr one_pos (P := fun y ↦ 0 ≤ u y)).1 ?_
    rwa [mul_one]
  have key := h w (((hu.comp haff).neg.const_mul _).add_const _) hw2
    ((MemFDGPlus.comp_affine hr hP).affine (inv_nonneg.2 ht.le) 1)
    (h1.mono fun y hy ↦ by
      have : 0 ≤ t⁻¹ * u (z + r • y) := by positivity
      simp only [w]
      linarith) ?_ ?_
  · have h2 := (ae_restrict_cyl_iff (G := euclidean d) hr one_half_pos (z := z)
      (P := fun y ↦ min θ 1 * t ≤ u y)).2 (key.mono fun y hy ↦ by
        simp only [w] at hy
        have h3 : θ ≤ t⁻¹ * u (z + r • y) := by linarith
        rw [inv_mul_eq_div, le_div_iff₀ ht] at h3
        exact (mul_le_mul_of_nonneg_right (min_le_left _ _) ht.le).trans h3)
    rwa [← div_eq_mul_one_div] at h2
  · have e : (fun y ↦ max (w y - 1) 0) =
        fun y ↦ (fun x ↦ t⁻¹ * max (-u x) 0) (z + r • y) := by
      funext y
      simp only [w, add_sub_cancel_right]
      rw [mul_max_of_nonneg _ _ (inv_nonneg.2 ht.le), mul_zero]
    rw [e, fractionalTail_scale (fun x ↦ t⁻¹ * max (-u x) 0) z hr zero_le_one, mul_one,
      fractionalTail_smul,
      Real.eNorm_eq_ofReal (inv_nonneg.2 ht.le)]
    refine (mul_le_mul' le_rfl hT).trans_eq ?_
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 ht.le)]
    congr 1
    field_simp
  · have e : {y : E | y ∈ ball (0 : E) 1 ∧ w y ≤ 0} =
        (fun y ↦ z + r • y) ⁻¹' {y | y ∈ ball z r ∧ t ≤ u y} := by
      ext y
      rw [mem_ofPred_eq, ← hpre]
      refine and_congr_right fun _ ↦ ?_
      simp only [w]
      rw [mul_neg, neg_add_le_iff_le_add, add_zero, inv_mul_eq_div, one_le_div ht]
    rw [e, ← hpre, volume_preimage_affine z hr, volume_preimage_affine z hr, mul_left_comm]
    exact mul_le_mul' le_rfl hm

variable (d) in
/-- **The weak Harnack inequality for the lower fractional De Giorgi class**: for `u ≥ 0` on
`B_R(x)` and `r ≤ σ R`, `σ < 1`,
`(⨍_{B_r(x)} u^ε)^{1/ε} ≤ C (u(y) + (r/R)^{2s} Tail(u₋; x, R))` for almost every `y ∈ B_r(x)`. -/
theorem exists_weakHarnack_of_memFDGMinus (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1) (hH : 0 ≤ H)
    {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) :
    ∃ ε C : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 < C ∧ ∀ (x : EuclideanSpace ℝ (Fin d)) (R r T : ℝ), 0 < r →
      r ≤ σ * R → 0 ≤ T → ∀ u : EuclideanSpace ℝ (Fin d) → ℝ, Measurable u →
      ∫⁻ y in ball x R, ENNReal.ofReal (u y ^ 2) < ⊤ → MemFDGMinus s H (ball x R) u →
      (∀ᵐ y ∂volume.restrict (ball x R), 0 ≤ u y) →
      fractionalTail d s (fun y ↦ max (-u y) 0) x R ≤ ENNReal.ofReal T →
      ∀ᵐ y ∂volume.restrict (ball x r),
        (⨍⁻ y' in ball x r, ENNReal.ofReal (u y' ^ ε) ∂volume) ^ (1 / ε) ≤
          ENNReal.ofReal (C * (u y + (r / R) ^ (2 * s) * T)) := by
  obtain ⟨θ, ε₀, hθ, hθ1, hε₀, hexp⟩ :=
    exists_expansion_positivity_of_memFDGMinus (d := d) hd hs hs1 hH positivityFraction_pos
  set κ := √σ
  have hκ : 0 < κ := Real.sqrt_pos.2 hσ
  have hκ1 : κ < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hσ.le hσ1
  have hκσ : κ * κ = σ := Real.mul_self_sqrt hσ.le
  obtain ⟨ε, C, hε, hε1, hC, h⟩ := exists_weakHarnack_of_expandsPositivity d hθ hθ1 hκ hκ1
  set c := κ⁻¹ ^ (2 * s) * (1 - κ) ^ (-((d : ℝ) + 2 * s)) / ε₀
  have hκ' : 0 < 1 - κ := by linarith
  have hc : 0 < c := by positivity
  refine ⟨ε, C * (1 + c), hε, hε1, by positivity,
    fun x R r T hr hrR hT u hu hu2 hP hu0 hTail ↦ ?_⟩
  have hR : 0 < R := pos_of_mul_pos_right (hr.trans_le hrR) hσ.le
  set r' := r / κ
  have hr' : 0 < r' := by positivity
  have hr'R : r' ≤ κ * R := by
    rw [div_le_iff₀ hκ]
    calc r ≤ σ * R := hrR
      _ = κ * R * κ := by rw [← hκσ]; ring
  have hsub : ball x r' ⊆ ball x R := ball_subset_ball (by nlinarith)
  have hκr : κ * r' = r := mul_div_cancel₀ _ hκ.ne'
  set X := (r / R) ^ (2 * s) * T
  have hX : 0 ≤ X := by positivity
  have hexp' : ExpandsPositivity (ball x r') u (c * X) (positivityFraction d) θ := by
    intro z ρ hρ hzρ t ht hNt hm
    have hzsub : ball z (ρ / 2) ⊆ ball x R :=
      (ball_subset_ball (by linarith)).trans (hzρ.trans hsub)
    have hρr : ρ ≤ r' := radius_le_of_ball_subset (d := ⟨d, hd⟩) hr' hzρ
    have hzx : dist z x ≤ κ * R := (mem_ball.1 (hzρ (mem_ball_self hρ))).le.trans hr'R
    have key := hexp z (ρ / 2) (by positivity) u hu ((lintegral_mono_set hzsub).trans_lt hu2)
      (MemFDGPlus.mono hP hzsub) (ae_restrict_of_ae_restrict_of_subset hzsub hu0) t ht ?_ hm
    · rwa [div_div, show (2 : ℝ) * 2 = 4 by norm_num] at key
    · refine (fractionalTail_le_of_dist_le hs.le hR (by positivity) hκ1 hzx
        (hu0.mono fun y hy ↦ max_eq_right (by linarith))).trans ?_
      refine (mul_le_mul' le_rfl hTail).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc (ρ / 2 / R) ^ (2 * s) * (1 - κ) ^ (-((d : ℝ) + 2 * s)) * T
          ≤ (r' / R) ^ (2 * s) * (1 - κ) ^ (-((d : ℝ) + 2 * s)) * T := by
            gcongr
            linarith
        _ = ε₀ * (c * X) := by
            rw [show r' / R = κ⁻¹ * (r / R) by simp only [r']; ring,
              Real.mul_rpow (by positivity) (by positivity)]
            simp only [c, X]
            field_simp
        _ ≤ ε₀ * t := by gcongr
  have key := h x r' hr' u (c * X) (by positivity) hu.aemeasurable
    (ae_restrict_of_ae_restrict_of_subset hsub hu0) hexp'
  rw [hκr] at key
  filter_upwards [key, ae_restrict_of_ae_restrict_of_subset
    (ball_subset_ball (by nlinarith : r ≤ R)) hu0] with y hy hy0
  refine hy.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  have h1 : 0 ≤ c * u y := by positivity
  linarith

/-! ### The tail of the positive part -/

/-- The tail of `u₊` at unit scale. -/
private theorem exists_tail_posPart_le_unit (hd : 0 < d) (hs : 0 < s) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : E → ℝ, Measurable u → MemFDGMinus s H (ball (0 : E) 1) u →
      ∀ M T : ℝ, 0 < M → 0 ≤ T → (∀ᵐ y ∂volume.restrict (ball (0 : E) 1), 0 ≤ u y ∧ u y ≤ M) →
      fractionalTail d s (fun y ↦ max (-u y) 0) 0 1 ≤ ENNReal.ofReal T →
      fractionalTail d s (fun y ↦ max (u y) 0) 0 (1 / 2) ≤ ENNReal.ofReal (C * (M + T)) := by
  obtain ⟨F, -, hF⟩ := exists_fractionalTail d hs
  set q : ℝ := (d : ℝ) + 2 * s with hq
  have hq0 : 0 ≤ q := by positivity
  have hFC := F.C_pos
  set V := volume.real (ball (0 : E) 1)
  have hV : 0 < V := volume_real_ball_pos d
  have hVhalf : volume (ball (0 : E) (1 / 2)) = ENNReal.ofReal ((1 / 2) ^ d * V) :=
    volume_ball_eq _ one_half_pos
  have hV1 : volume (ball (0 : E) 1) = ENNReal.ofReal V := by
    rw [volume_ball_eq _ one_pos, one_pow, one_mul]
  -- the constant in the bound of the tail integral of `(u − 2M)₊`
  set c₁ := H * (16 * V + 2 ^ q * (2 * V) * (2 * F.C + 1)) with hc₁
  have hc₁0 : 0 ≤ c₁ := by positivity
  set c₂ := 2 ^ (-q) * ((1 / 2) ^ d * V) with hc₂
  have hc₂0 : 0 < c₂ := by positivity
  refine ⟨c₁ / c₂ + 2 * F.C, by positivity, fun u hu hP M T hM hT huM hTail ↦ ?_⟩
  set g : E → ℝ := fun y ↦ max (u y - 2 * M) 0
  set h : E → ℝ := fun y ↦ max (2 * M - u y) 0
  -- the Caccioppoli inequality for `−u` at the level `−2M`
  have hcac := hP 0 1 subset_rfl (1 / 2) one_half_pos one_half_lt_one (-(2 * M))
  have e1 : (fun x : E ↦ max (-u x - -(2 * M)) 0) = h := by
    funext x
    simp only [h]
    congr 1
    ring
  have e2 : ∀ y, max (-(2 * M) - -u y) 0 = g y := fun y ↦ by
    simp only [g]
    congr 1
    ring
  simp only [show ∀ x, max (-u x - -(2 * M)) 0 = h x from congrFun e1] at hcac
  have hhb : ∀ᵐ y ∂volume.restrict (ball (0 : E) 1), h y ≤ 2 * M := huM.mono fun y hy ↦
    max_le (by linarith [hy.1]) (by positivity)
  -- the lower bound of the good term
  have hlow : ENNReal.ofReal (M * c₂) * tailIntegral d s g 0 (1 / 2) ≤
      fdgGoodTerm s (fun x ↦ -u x) (-(2 * M)) 0 (1 / 2) := by
    have h1 : ∀ᵐ x ∂volume.restrict (ball (0 : E) (1 / 2)),
        ENNReal.ofReal M * (ENNReal.ofReal (2 ^ (-q)) * tailIntegral d s g 0 (1 / 2)) ≤
          ENNReal.ofReal (h x) * ∫⁻ y, ENNReal.ofReal (g y * ‖x - y‖ ^ (-q)) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by norm_num)) huM,
        ae_restrict_mem measurableSet_ball] with x hx hxb
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal
        (le_max_of_le_left (by linarith [hx.2]))) ?_
      rw [tailIntegral, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (setLIntegral_mono' measurableSet_ball.compl fun y hy ↦ ?_).trans
        (setLIntegral_le_lintegral _ _)
      have hy' : 1 / 2 ≤ ‖y‖ := by simpa using hy
      have hx' : ‖x‖ < 1 / 2 := by simpa using hxb
      have hg : 0 ≤ g y := le_max_right _ _
      rw [Real.eNorm_eq_ofReal hg, sub_zero, ← ENNReal.ofReal_mul hg,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rcases eq_or_ne x y with hxy | hxy
      · rw [hxy] at hx'
        linarith
      have h2 : (2 * ‖y‖) ^ (-q) ≤ ‖x - y‖ ^ (-q) :=
        Real.rpow_le_rpow_of_nonpos (norm_pos_iff.2 (sub_ne_zero.2 hxy))
          ((norm_sub_le x y).trans (by linarith)) (by linarith)
      calc 2 ^ (-q) * (g y * ‖y‖ ^ (-q)) = g y * (2 * ‖y‖) ^ (-q) := by
            rw [Real.mul_rpow two_pos.le (norm_nonneg _)]
            ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 hg
    have h2 := lintegral_mono_ae h1
    rw [setLIntegral_const, hVhalf] at h2
    simp only [fdgGoodTerm, e2, congrFun e1]
    refine le_trans (le_of_eq ?_) h2
    rw [hc₂, ENNReal.ofReal_mul hM.le, ENNReal.ofReal_mul (by positivity)]
    ring
  -- the upper bound of the right side
  have hsq : ∫⁻ x in ball (0 : E) 1, ENNReal.ofReal (h x ^ 2) ≤ ENNReal.ofReal (4 * M ^ 2 * V) := by
    refine (lintegral_mono_ae (hhb.mono fun x hx ↦ ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (le_max_right _ _) hx 2))).trans_eq ?_
    rw [setLIntegral_const, hV1, ← ENNReal.ofReal_mul (by positivity)]
    ring_nf
  have hone : ∫⁻ x in ball (0 : E) 1, ENNReal.ofReal (h x) ≤ ENNReal.ofReal (2 * M * V) := by
    refine (lintegral_mono_ae (hhb.mono fun x hx ↦ ENNReal.ofReal_le_ofReal hx)).trans_eq ?_
    rw [setLIntegral_const, hV1, ← ENNReal.ofReal_mul (by positivity)]
  have hTh : fractionalTail d s h 0 1 ≤ ENNReal.ofReal (T + 2 * M * F.C) := by
    rw [← hF] at hTail ⊢
    refine (F.tail_le_of_abs_le (c₁ := 1) (c₂ := 2 * M) zero_le_one (by positivity)
      (u := fun y ↦ max (-u y) 0) (fun y ↦ ?_) 0 one_pos).trans ?_
    · change |max (2 * M - u y) 0| ≤ 1 * |max (-u y) 0| + 2 * M
      rw [abs_of_nonneg (le_max_right _ _), abs_of_nonneg (le_max_right _ _), one_mul]
      exact max_le (by linarith [le_max_left (-u y) 0]) (by positivity)
    · rw [ENNReal.ofReal_one, one_mul, ENNReal.ofReal_add hT (by positivity)]
      gcongr
  have hup : fdgGoodTerm s (fun x ↦ -u x) (-(2 * M)) 0 (1 / 2) ≤
      ENNReal.ofReal (M * (c₁ * (M + T))) := by
    refine (le_add_self.trans hcac).trans ?_
    rw [show (1 : ℝ) ^ (2 * (1 - s)) / (1 - 1 / 2) ^ 2 = 4 by rw [Real.one_rpow]; norm_num,
      show ((1 : ℝ) / (1 - 1 / 2)) ^ ((d : ℝ) + 2 * s) * 1 ^ (-(2 * s)) = 2 ^ q by
        rw [Real.one_rpow, mul_one]; norm_num [hq]]
    calc _ ≤ ENNReal.ofReal H * (ENNReal.ofReal 4 * ENNReal.ofReal (4 * M ^ 2 * V) +
          ENNReal.ofReal (2 ^ q) * ENNReal.ofReal (2 * M * V) *
            ENNReal.ofReal (T + 2 * M * F.C)) := by gcongr
      _ = ENNReal.ofReal (H * (4 * (4 * M ^ 2 * V) + 2 ^ q * (2 * M * V) *
            (T + 2 * M * F.C))) := by
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
            (by positivity), ← ENNReal.ofReal_mul hH]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : 0 ≤ M * T * V := by positivity
          have h2 : 0 ≤ (2 : ℝ) ^ q * V * F.C * M * T := by positivity
          have h4 : 0 ≤ (2 : ℝ) ^ q * V * M ^ 2 := by positivity
          have h3 : 4 * (4 * M ^ 2 * V) + 2 ^ q * (2 * M * V) * (T + 2 * M * F.C) ≤
              M * ((16 * V + 2 ^ q * (2 * V) * (2 * F.C + 1)) * (M + T)) := by
            linear_combination 16 * h1 + 4 * h2 + 2 * h4
          calc _ ≤ H * (M * ((16 * V + 2 ^ q * (2 * V) * (2 * F.C + 1)) * (M + T))) :=
                mul_le_mul_of_nonneg_left h3 hH
            _ = _ := by rw [hc₁]; ring
  have hg : fractionalTail d s g 0 (1 / 2) ≤ ENNReal.ofReal (c₁ / c₂ * (M + T)) := by
    have h1 : tailIntegral d s g 0 (1 / 2) ≤ ENNReal.ofReal (c₁ / c₂ * (M + T)) := by
      have h2 := hlow.trans hup
      have h3 : M * (c₁ * (M + T)) = M * c₂ * (c₁ / c₂ * (M + T)) := by field_simp
      rw [h3, ENNReal.ofReal_mul (by positivity : 0 ≤ M * c₂)] at h2
      exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 (by positivity)).ne'
        ENNReal.ofReal_ne_top).1 h2
    rw [fractionalTail_eq]
    refine (mul_le_of_le_one_left' ?_).trans h1
    exact ENNReal.ofReal_le_one.2 (Real.rpow_le_one (by norm_num) (by norm_num) (by positivity))
  rw [← hF] at hg ⊢
  refine (F.tail_le_of_abs_le (c₁ := 1) (c₂ := 2 * M) zero_le_one (by positivity) (u := g)
    (fun y ↦ ?_) 0 one_half_pos).trans ?_
  · change |max (u y) 0| ≤ 1 * |max (u y - 2 * M) 0| + 2 * M
    rw [abs_of_nonneg (le_max_right _ _), abs_of_nonneg (le_max_right _ _), one_mul]
    exact max_le (by linarith [le_max_left (u y - 2 * M) 0])
      (add_nonneg (le_max_right _ _) (by positivity))
  · rw [ENNReal.ofReal_one, one_mul]
    refine (add_le_add hg le_rfl).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 0 ≤ F.C * T := by positivity
    linarith

/-- **The tail of the positive part**: if `0 ≤ u ≤ M` on `B_ρ(z)` and `u` is in the lower class,
then `Tail(u₊; z, ρ/2) ≤ C (M + Tail(u₋; z, ρ))`. The values of `u` far from `z` are controlled by
the good term of the Caccioppoli inequality. -/
theorem exists_tail_posPart_le (hd : 0 < d) (hs : 0 < s) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : E) (ρ : ℝ), 0 < ρ → ∀ u : E → ℝ, Measurable u →
      MemFDGMinus s H (ball z ρ) u → ∀ M T : ℝ, 0 < M → 0 ≤ T →
      (∀ᵐ y ∂volume.restrict (ball z ρ), 0 ≤ u y ∧ u y ≤ M) →
      fractionalTail d s (fun y ↦ max (-u y) 0) z ρ ≤ ENNReal.ofReal T →
      fractionalTail d s (fun y ↦ max (u y) 0) z (ρ / 2) ≤ ENNReal.ofReal (C * (M + T)) := by
  obtain ⟨C, hC, h⟩ := exists_tail_posPart_le_unit (d := d) hd hs hH
  refine ⟨C, hC, fun z ρ hρ u hu hP M T hM hT huM hTail ↦ ?_⟩
  have hP' : MemFDGMinus s H (ball (0 : E) 1) fun y ↦ u (z + ρ • y) :=
    MemFDGPlus.comp_affine (u := fun x ↦ -u x) hρ hP
  have key := h (fun y ↦ u (z + ρ • y))
    (hu.comp (measurableEmbedding_affine z hρ.ne').measurable) hP'
    M T hM hT ?_ ?_
  · rwa [fractionalTail_scale (fun y ↦ max (u y) 0) z hρ (by norm_num), ← div_eq_mul_one_div]
      at key
  · refine (ae_restrict_cyl_iff (G := euclidean d) hρ one_pos
      (P := fun y ↦ 0 ≤ u y ∧ u y ≤ M)).1 ?_
    rwa [mul_one]
  · rwa [fractionalTail_scale (fun y ↦ max (-u y) 0) z hρ zero_le_one, mul_one]

/-! ### The Harnack inequality -/

/-- **Local boundedness with half of the supremum**, for functions of the fractional De Giorgi class
which are nonnegative on `B_R(x)`. The number `T` bounds the tails of `u₋` on the balls in
`B_R(x)`. -/
private theorem exists_ae_le_half_add_aux (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : E) (R T : ℝ), 0 ≤ T → ∀ u ∈ fdgClass (d := d) s H x R,
      (∀ᵐ y ∂volume.restrict (ball x R), 0 ≤ u y) →
      (∀ z ρ, 0 < ρ → ball z ρ ⊆ ball x R →
        fractionalTail d s (fun y ↦ max (-u y) 0) z ρ ≤ ENNReal.ofReal T) →
      ∀ r t a M : ℝ, r < t → t ≤ R → 0 ≤ a → 0 < M →
        ∫⁻ y in ball x t, ENNReal.ofReal (max (u y) 0 ^ 2) ≤ ENNReal.ofReal a →
        (∀ᵐ y ∂volume.restrict (ball x t), u y ≤ M) →
        ∀ᵐ y ∂volume.restrict (ball x r), u y ≤ 1 / 2 * M + C *
          ((a / ((t - r) ^ d * volume.real (ball (0 : E) 1))) ^ (1 / 2 : ℝ) + T) := by
  obtain ⟨C₁, β, hC₁, -, hbd⟩ := ae_le_of_memFDGPlus d hd hs hs1 hH
  obtain ⟨C₂, hC₂, htail⟩ := exists_tail_posPart_le (d := d) hd hs hH
  set δ := min 1 (1 / (2 * C₂))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδC : δ * C₂ ≤ 1 / 2 := by
    have := min_le_right 1 (1 / (2 * C₂))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  set c := C₁ * δ ^ (-β)
  have hc : 0 < c := by positivity
  have hV := volume_real_ball_pos d
  set V := volume.real (ball (0 : E) 1)
  refine ⟨1 / 2 + c * ((2 : ℝ) ^ d) ^ (1 / 2 : ℝ), by positivity,
    fun x R T hT u hu hu0 hTail r t a M hrt htR ha hM hI huM ↦ ?_⟩
  have hρ : 0 < t - r := sub_pos.2 hrt
  set ρ := t - r
  refine ae_restrict_of_forall_ball measurableSet_ball fun z hz ↦ ⟨ρ / 4, by positivity, ?_⟩
  have hzt : ball z (ρ / 2) ⊆ ball x t :=
    ball_subset_ball' (by simp only [ρ]; linarith [mem_ball.1 hz])
  have hzR : ball z (ρ / 2) ⊆ ball x R := hzt.trans (ball_subset_ball htR)
  have h1 := hbd z (ρ / 2) (by positivity) u hu.1 ((lintegral_mono_set hzR).trans_lt hu.2.1)
    (hu.2.2.1.mono hzR) δ hδ hδ1
  have h2 := htail z (ρ / 2) (by positivity) u hu.1 (MemFDGPlus.mono hu.2.2.2 hzR) M T hM hT
    ((ae_restrict_of_ae_restrict_of_subset hzR hu0).and
      (ae_restrict_of_ae_restrict_of_subset hzt huM)) (hTail z _ (by positivity) hzR)
  set b := a / (ρ ^ d * V)
  have hb : 0 ≤ b := by positivity
  have h3 : ⨍⁻ y in ball z (ρ / 2), ENNReal.ofReal (max (u y) 0 ^ 2) ∂volume ≤
      ENNReal.ofReal (2 ^ d * b) := by
    rw [setLAverage_eq, volume_ball_eq z (by positivity : 0 < ρ / 2)]
    refine (ENNReal.div_le_div_right ((lintegral_mono_set hzt).trans hI) _).trans_eq ?_
    rw [← ENNReal.ofReal_div_of_pos (by positivity)]
    congr 1
    change a / ((ρ / 2) ^ d * V) = 2 ^ d * (a / (ρ ^ d * V))
    rw [div_pow]
    field_simp
  rw [show ρ / 2 / 2 = ρ / 4 by ring] at h1 h2
  filter_upwards [h1] with y hy
  have h4 : ENNReal.ofReal (u y) ≤ ENNReal.ofReal (δ * (C₂ * (M + T)) +
      c * (((2 : ℝ) ^ d) ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ))) := by
    refine hy.trans ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hδ.le,
      ENNReal.ofReal_mul hc.le, ← Real.mul_rpow (by positivity) hb,
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    gcongr
  have h5 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h4
  have h6 := mul_le_mul_of_nonneg_right hδC (by positivity : 0 ≤ M + T)
  have h7 : 0 ≤ b ^ (1 / 2 : ℝ) := by positivity
  have h8 : 0 ≤ c * ((2 : ℝ) ^ d) ^ (1 / 2 : ℝ) * T := by positivity
  linarith

/-- Functions of the fractional De Giorgi class with finite tails are bounded from above on smaller
balls. -/
theorem exists_ae_le_of_mem_fdgClass (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1) (hH : 0 ≤ H) {x : E}
    {R r : ℝ} (hrR : r < R) {u : E → ℝ} (hu : u ∈ fdgClass (d := d) s H x R)
    (hfin : ∀ z ρ, 0 < ρ → fractionalTail d s u z ρ < ⊤) :
    ∃ M : ℝ, ∀ᵐ y ∂volume.restrict (ball x r), u y ≤ M := by
  obtain ⟨C, β, -, -, hbd⟩ := ae_le_of_memFDGPlus d hd hs hs1 hH
  have key : ∃ M : ℝ, ∀ᵐ y ∂volume.restrict (closedBall x r), u y ≤ M := by
    refine (isCompact_closedBall x r).induction_on
      (p := fun S ↦ ∃ M : ℝ, ∀ᵐ y ∂volume.restrict S, u y ≤ M) ⟨0, by simp⟩
      (fun S S' hSS' ⟨M, hM⟩ ↦ ⟨M, ae_restrict_of_ae_restrict_of_subset hSS' hM⟩)
      (fun S S' ⟨M, hM⟩ ⟨M', hM'⟩ ↦ ⟨max M M', (ae_restrict_union_iff _ _ _).2
        ⟨hM.mono fun y hy ↦ hy.trans (le_max_left _ _),
          hM'.mono fun y hy ↦ hy.trans (le_max_right _ _)⟩⟩) fun z hz ↦ ?_
    have hρ : 0 < R - r := sub_pos.2 hrR
    have hsub : ball z (R - r) ⊆ ball x R :=
      ball_subset_ball' (by linarith [mem_closedBall.1 hz])
    have h1 := hbd z (R - r) hρ u hu.1 ((lintegral_mono_set hsub).trans_lt hu.2.1)
      (hu.2.2.1.mono hsub) 1 one_pos le_rfl
    refine ⟨ball z ((R - r) / 2), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (by positivity)),
      _, h1.mono fun y hy ↦ (ENNReal.ofReal_le_iff_le_toReal ?_).1 hy⟩
    refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top
      (hfin z _ (by positivity)).ne (fractionalTail_mono (fun y ↦ ?_) z _)),
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ?_)⟩
    · rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self _) (abs_nonneg _)
    · rw [setLAverage_eq]
      refine ENNReal.div_ne_top (ne_top_of_le_ne_top hu.2.1.ne ((lintegral_mono fun y ↦ ?_).trans
        (lintegral_mono_set hsub))) (measure_ball_pos _ _ hρ).ne'
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← sq_abs (u y)]
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le (le_abs_self _) (abs_nonneg _)) 2
  exact key.imp fun M hM ↦ ae_restrict_of_ae_restrict_of_subset ball_subset_closedBall hM

/-- **The local maximum principle with a small exponent**: for `u ≥ 0` on `B_R(x)` in the fractional
De Giorgi class, `u ≤ C ((⨍_{B_R} u₊^ε)^{1/ε} + T)` a.e. on `B_{R/2}(x)`, where `T` bounds the tails
of `u₋` on the balls in `B_R(x)`. The tail of `u₊` does not appear. -/
theorem exists_ae_le_rpow_of_mem_fdgClass (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1) (hH : 0 ≤ H)
    {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : E) (R T : ℝ), 0 < R → 0 ≤ T → ∀ u ∈ fdgClass (d := d) s H x R,
      (∀ᵐ y ∂volume.restrict (ball x R), 0 ≤ u y) →
      (∀ z ρ, 0 < ρ → fractionalTail d s u z ρ < ⊤) →
      (∀ z ρ, 0 < ρ → ball z ρ ⊆ ball x R →
        fractionalTail d s (fun y ↦ max (-u y) 0) z ρ ≤ ENNReal.ofReal T) →
      ∀ᵐ y ∂volume.restrict (ball x (R / 2)),
        u y ≤ C * (((⨍⁻ y' in ball x R, ENNReal.ofReal (max (u y') 0 ^ ε) ∂volume) ^
          (1 / ε)).toReal + T) := by
  obtain ⟨C₀, hC₀, hrec⟩ := exists_ae_le_half_add_aux (d := d) hd hs hs1 hH
  obtain ⟨C, hC, h⟩ := exists_ae_le_rpow_of_forall_le_half_add ⟨d, hd⟩ hε hε2 hC₀
  refine ⟨C, hC, fun x R T hR hT u hu hu0 hfin hTail ↦ h T hT x R hR u ?_
    (exists_ae_le_of_mem_fdgClass hd hs hs1 hH (by linarith) hu hfin)
    fun r t a M hrt ht ha hM hI huM ↦ ?_⟩
  · refine ((lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal ?_).trans_lt hu.2.1).ne
    rw [Real.rpow_two, ← sq_abs (u y)]
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le (le_abs_self _) (abs_nonneg _)) 2
  · simp only [Real.rpow_two] at hI
    have h1 : ∀ n : ℕ, ∀ᵐ y ∂volume.restrict (ball x r), u y ≤ 1 / 2 * (M + 1 / ((n : ℝ) + 1)) +
        C₀ * ((a / ((t - r) ^ d * volume.real (ball (0 : E) 1))) ^ (1 / 2 : ℝ) + T) := fun n ↦ by
      have hn := Nat.one_div_pos_of_nat (α := ℝ) (n := n)
      exact hrec x R T hT u hu hu0 hTail r t a _ hrt (by linarith) ha (by positivity) hI
        (huM.mono fun y hy ↦ by linarith)
    filter_upwards [ae_all_iff.2 h1] with y hy
    have hlim := (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add M).const_mul
      (1 / 2 : ℝ)).add_const
        (C₀ * ((a / ((t - r) ^ d * volume.real (ball (0 : E) 1))) ^ (1 / 2 : ℝ) + T))
    rw [add_zero] at hlim
    exact ge_of_tendsto' hlim hy

variable (d) in
/-- **The Harnack inequality for fractional De Giorgi classes**: if `u ≥ 0` on `B_R(x)` and
`r ≤ σ R`, `σ < 1`, then `u(y') ≤ C (u(y) + (r/R)^{2s} Tail(u₋; x, R))` for almost all `y`, `y'` in
`B_r(x)`. The function may be negative outside `B_R(x)`, and the last term is necessary then. -/
theorem exists_harnack_of_mem_fdgClass (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1) (hH : 0 ≤ H)
    {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : EuclideanSpace ℝ (Fin d)) (R r T : ℝ), 0 < r → r ≤ σ * R → 0 ≤ T →
      ∀ u ∈ fdgClass (d := d) s H x R, (∀ᵐ y ∂volume.restrict (ball x R), 0 ≤ u y) →
      (∀ z ρ, 0 < ρ → fractionalTail d s u z ρ < ⊤) →
      fractionalTail d s (fun y ↦ max (-u y) 0) x R ≤ ENNReal.ofReal T →
      ∀ᵐ y ∂volume.restrict (ball x r), ∀ᵐ y' ∂volume.restrict (ball x r),
        u y' ≤ C * (u y + (r / R) ^ (2 * s) * T) := by
  set κ := √σ
  have hκ : 0 < κ := Real.sqrt_pos.2 hσ
  have hκ1 : κ < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hσ.le hσ1
  have hκ' : 0 < 1 - κ := by linarith
  have hκσ : κ * κ = σ := Real.mul_self_sqrt hσ.le
  obtain ⟨ε, C₁, hε, hε1, hC₁, hweak⟩ := exists_weakHarnack_of_memFDGMinus d hd hs hs1 hH hκ hκ1
  obtain ⟨C₂, hC₂, hmax⟩ :=
    exists_ae_le_rpow_of_mem_fdgClass (d := d) hd hs hs1 hH hε (hε1.trans_lt one_lt_two)
  -- the constants of the radii `r₂ = r/κ` and `δ = r₂ − r`
  set c₀ := κ⁻¹ ^ (2 * s)
  set c₁ := (1 - κ) ^ (-((d : ℝ) + 2 * s))
  set c₂ := ((1 - κ)⁻¹ ^ d) ^ (1 / ε)
  have hc₀ : 0 < c₀ := by positivity
  have hc₁ : 0 < c₁ := by positivity
  have hc₂ : 0 < c₂ := by positivity
  refine ⟨C₂ * (c₂ * C₁ * (1 + c₀) + c₀ * c₁), by positivity,
    fun x R r T hr hrR hT u hu hu0 hfin hTail ↦ ?_⟩
  have hR : 0 < R := pos_of_mul_pos_right (hr.trans_le hrR) hσ.le
  set r₂ := r / κ
  have hr₂ : 0 < r₂ := by positivity
  have hκr : κ * r₂ = r := mul_div_cancel₀ _ hκ.ne'
  have hr₂R : r₂ ≤ κ * R := by
    rw [div_le_iff₀ hκ]
    calc r ≤ σ * R := hrR
      _ = κ * R * κ := by rw [← hκσ]; ring
  set δ := (1 - κ) * r₂ with hδ
  have hδ0 : 0 < δ := by positivity
  have hδr : r + δ = r₂ := by rw [hδ, ← hκr]; ring
  have hsub₂ : ball x r₂ ⊆ ball x R := ball_subset_ball (by nlinarith)
  have hsub : ball x r ⊆ ball x r₂ := ball_subset_ball (by linarith)
  set X := (r / R) ^ (2 * s) * T with hX
  have hX0 : 0 ≤ X := by positivity
  have hr₂X : (r₂ / R) ^ (2 * s) * T = c₀ * X := by
    rw [show r₂ / R = κ⁻¹ * (r / R) by simp only [r₂]; ring,
      Real.mul_rpow (by positivity) (by positivity), mul_assoc]
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
      (hweak x R r₂ T hr₂ hr₂R hT u hu.1 hu.2.1 hu.2.2.2 hu0 hTail),
    ae_restrict_of_ae_restrict_of_subset (hsub.trans hsub₂) hu0] with y hy hy0
  rw [hr₂X] at hy
  set Y := C₁ * (u y + c₀ * X)
  have hY : 0 ≤ Y := by positivity
  refine ae_restrict_of_forall_ball measurableSet_ball fun z hz ↦ ⟨δ / 2, by positivity, ?_⟩
  have hzsub : ball z δ ⊆ ball x r₂ := ball_subset_ball' (by linarith [mem_ball.1 hz])
  have hzR := hzsub.trans hsub₂
  have hav : (⨍⁻ y' in ball z δ, ENNReal.ofReal (max (u y') 0 ^ ε) ∂volume) ^ (1 / ε) ≤
      ENNReal.ofReal (c₂ * Y) := by
    have h1 : ∫⁻ y' in ball z δ, ENNReal.ofReal (max (u y') 0 ^ ε) ≤
        ∫⁻ y' in ball x r₂, ENNReal.ofReal (u y' ^ ε) := by
      refine (lintegral_mono_set hzsub).trans_eq (lintegral_congr_ae ?_)
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub₂ hu0] with y' hy'
      rw [max_eq_left hy']
    have h2 : ⨍⁻ y' in ball z δ, ENNReal.ofReal (max (u y') 0 ^ ε) ∂volume ≤
        ENNReal.ofReal ((1 - κ)⁻¹ ^ d) *
          ⨍⁻ y' in ball x r₂, ENNReal.ofReal (u y' ^ ε) ∂volume := by
      have h3 : volume (ball x r₂) = ENNReal.ofReal ((1 - κ)⁻¹ ^ d) * volume (ball z δ) := by
        rw [volume_ball_eq x hr₂, volume_ball_eq z hδ0, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [← mul_assoc, ← mul_pow, hδ, inv_mul_cancel_left₀ hκ'.ne']
      rw [setLAverage_eq, setLAverage_eq, h3, ← mul_div_assoc,
        ENNReal.mul_div_mul_left _ _ (ENNReal.ofReal_pos.2 (by positivity)).ne'
          ENNReal.ofReal_ne_top]
      exact ENNReal.div_le_div_right h1 _
    calc _ ≤ (ENNReal.ofReal ((1 - κ)⁻¹ ^ d) *
          ⨍⁻ y' in ball x r₂, ENNReal.ofReal (u y' ^ ε) ∂volume) ^ (1 / ε) := by gcongr
      _ = ENNReal.ofReal c₂ *
          (⨍⁻ y' in ball x r₂, ENNReal.ofReal (u y' ^ ε) ∂volume) ^ (1 / ε) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
      _ ≤ ENNReal.ofReal c₂ * ENNReal.ofReal Y := by gcongr
      _ = _ := (ENNReal.ofReal_mul hc₂.le).symm
  have htail : ∀ z' ρ, 0 < ρ → ball z' ρ ⊆ ball z δ →
      fractionalTail d s (fun y ↦ max (-u y) 0) z' ρ ≤ ENNReal.ofReal (c₀ * c₁ * X) := by
    intro z' ρ hρ hz'
    have hz'x := hz'.trans hzsub
    have hρr : ρ ≤ r₂ := radius_le_of_ball_subset (d := ⟨d, hd⟩) hr₂ hz'x
    refine (fractionalTail_le_of_dist_le hs.le hR hρ.le hκ1
      ((mem_ball.1 (hz'x (mem_ball_self hρ))).le.trans hr₂R)
      (hu0.mono fun y hy ↦ max_eq_right (by linarith))).trans ?_
    refine (mul_le_mul' le_rfl hTail).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (ρ / R) ^ (2 * s) * c₁ * T ≤ (r₂ / R) ^ (2 * s) * c₁ * T := by gcongr
      _ = c₁ * ((r₂ / R) ^ (2 * s) * T) := by ring
      _ = _ := by rw [hr₂X]; ring
  refine (hmax z δ (c₀ * c₁ * X) hδ0 (by positivity) u
    ((isScaleInvariantClass_fdgClass d).restrict x R z δ hδ0 hzR hu)
    (ae_restrict_of_ae_restrict_of_subset hzR hu0) hfin htail).mono fun y' hy' ↦ hy'.trans ?_
  rw [mul_assoc C₂]
  refine mul_le_mul_of_nonneg_left ?_ hC₂.le
  refine (add_le_add_left (ENNReal.toReal_le_of_le_ofReal (by positivity) hav) _).trans ?_
  have h1 : 0 ≤ c₂ * C₁ * c₀ * u y := by positivity
  have h2 : 0 ≤ c₂ * C₁ * X := by positivity
  have h3 : 0 ≤ c₀ * c₁ * u y := by positivity
  simp only [Y]
  linarith

end EllipticRegularity

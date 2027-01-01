import PDEResLib.EllipticRegularity.Nonlocal.Energy.Class
import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.DeGiorgi.Holder

/-!
# Hölder representatives for fractional De Giorgi classes

The Hölder theorem of `Nonlocal/Energy/Class.lean` on balls of any radius, for a continuous
representative and with the bound in terms of the `L²` average and the tail.

## Main results

* `exists_holder_representative_of_abs_le`: for `|u| ≤ M` on `B_R(z)` with tail at most `M`.
* `ae_abs_le_of_mem_fdgClass`: `|u| ≤ C ((⨍_{B_R} u²)^{1/2} + Tail(u; z, R/2))` on `B_{R/2}(z)`.
* `exists_holder_representative_fdgClass`: the two results combined.

## References

* A. Di Castro, T. Kuusi, G. Palatucci, *Local behavior of fractional p-minimizers*, Ann. Inst. H.
  Poincaré Anal. Non Linéaire 33 (2016), Theorem 1.2.
* M. Cozzi, *Regularity results and Harnack inequalities for minimizers and solutions of nonlocal
  problems: a unified approach via fractional De Giorgi classes*, J. Funct. Anal. 272 (2017).
-/

open MeasureTheory Metric

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **Hölder continuity for fractional De Giorgi classes on `B_R(z)`**, for functions which are
bounded by `M` on the ball and have tail at most `M`. -/
theorem exists_holder_representative_of_abs_le (hd : 0 < d) {s H : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hH : 0 ≤ H) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ (z : E) (R : ℝ), 0 < R → ∀ u ∈ fdgClass (d := d) s H z R, ∀ M : ℝ,
      (∀ᵐ y ∂volume.restrict (ball z R), |u y| ≤ M) →
      fractionalTail d s u z R ≤ ENNReal.ofReal M →
      ∃ v : E → ℝ, u =ᵐ[volume.restrict (ball z (R / 2))] v ∧
        ∀ x ∈ ball z (R / 2), ∀ y ∈ ball z (R / 2),
          |v x - v y| ≤ C * (dist x y / R) ^ α * M := by
  obtain ⟨α, C, hα, hC, h⟩ := exists_holder_fdgClass (d := d) hd hs hs1 hH
  refine ⟨α, 2 * (C + 2 ^ α) * 3 ^ α, hα, by positivity, fun z R hR u hu M hM hT ↦ ?_⟩
  set w : E → ℝ := fun y ↦ u (z + R • y)
  have hw : w ∈ fdgClass (d := d) s H 0 1 :=
    (isScaleInvariantClass_fdgClass d).rescale z R hR u hu
  have hwM : ∀ᵐ y ∂volume.restrict (ball (0 : E) 1), |w y| ≤ M := by
    refine (ae_restrict_cyl_iff (G := euclidean d) hR one_pos (P := fun y ↦ |u y| ≤ M)).1 ?_
    rw [mul_one]
    exact hM
  have hM0 : 0 ≤ M := nonneg_of_ae_abs_le_euclideanBall one_pos hwM
  have hwT : fractionalTail d s w 0 1 ≤ ENNReal.ofReal M := by
    rw [fractionalTail_scale u z hR zero_le_one, mul_one]
    exact hT
  have hdec := h w hw M hwM hwT
  obtain ⟨v, huv, hv⟩ := exists_holderOnWith_of_oscillation_decay (μ := volume)
    (U := ball (0 : E) (1 / 2)) isOpen_ball (u := w) (M := M) (K := C * M) (s := 1 / 2) hM0
    (by positivity) hα one_half_pos
    (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by norm_num)) hwM)
    fun x hx r hr hr2 ↦ by
      obtain ⟨c, hc⟩ := hdec x hx r hr hr2
      exact ⟨c, hc.mono fun y hy ↦ hy.trans (le_of_eq (by ring))⟩
  refine ⟨fun x ↦ v (R⁻¹ • (x - z)), ?_, fun x hx y hy ↦ ?_⟩
  · have := (ae_restrict_cyl_iff (G := euclidean d) hR one_half_pos (z := z)
      (P := fun y ↦ u y = v (R⁻¹ • (y - z)))).2 (huv.mono fun y hy ↦ by
        change u (z + R • y) = v (R⁻¹ • (z + R • y - z))
        rw [add_sub_cancel_left, inv_smul_smul₀ hR.ne']
        exact hy)
    rwa [← div_eq_mul_one_div] at this
  · have hmem {x : E} (hx : x ∈ ball z (R / 2)) : R⁻¹ • (x - z) ∈ ball (0 : E) (1 / 2) := by
      rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hR.le, ← dist_eq_norm,
        inv_mul_lt_iff₀ hR]
      linarith [mem_ball.1 hx]
    refine (hv _ (hmem hx) _ (hmem hy)).trans (le_of_eq ?_)
    have e : dist (R⁻¹ • (x - z)) (R⁻¹ • (y - z)) = dist x y / R := by
      rw [dist_smul₀, dist_sub_right, norm_inv, Real.norm_of_nonneg hR.le]
      ring
    have e2 : M / (1 / 2 : ℝ) ^ α = 2 ^ α * M := by
      rw [one_div, Real.inv_rpow two_pos.le, div_inv_eq_mul, mul_comm]
    rw [e, e2]
    ring

/-- **Local boundedness**: `|u| ≤ C N` on `B_{R/2}(z)` if `(⨍_{B_R} u²)^{1/2} ≤ N` and
`Tail(u; z, R/2) ≤ N`. -/
theorem ae_abs_le_of_mem_fdgClass (hd : 0 < d) {s H : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hH : 0 ≤ H) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (z : E) (R : ℝ), 0 < R → ∀ u ∈ fdgClass (d := d) s H z R, ∀ N : ℝ, 0 ≤ N →
      (⨍⁻ x in ball z R, ENNReal.ofReal (u x ^ 2) ∂volume) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal N →
      fractionalTail d s u z (R / 2) ≤ ENNReal.ofReal N →
      ∀ᵐ y ∂volume.restrict (ball z (R / 2)), |u y| ≤ C * N := by
  obtain ⟨C, β, hC, hβ, h⟩ := ae_le_of_memFDGPlus (d := d) hd hs hs1 hH
  refine ⟨1 + C, by linarith, fun z R hR u hu N hN hA hT ↦ ?_⟩
  have key (w : E → ℝ) (hw : Measurable w) (hw2 : ∀ x, w x ^ 2 = u x ^ 2)
      (hwabs : ∀ x, |w x| = |u x|) (hwP : MemFDGPlus s H (ball z R) w) :
      ∀ᵐ y ∂volume.restrict (ball z (R / 2)), w y ≤ (1 + C) * N := by
    have h1 := h z R hR w hw (by simpa only [hw2] using hu.2.1) hwP 1 one_pos le_rfl
    filter_upwards [h1] with y hy
    refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (hy.trans ?_)
    have t1 : fractionalTail d s (fun y ↦ max (w y) 0) z (R / 2) ≤ ENNReal.ofReal N := by
      refine (fractionalTail_mono (fun y ↦ ?_) z _).trans hT
      rw [abs_of_nonneg (le_max_right _ _), ← hwabs]
      exact max_le (le_abs_self _) (abs_nonneg _)
    have t2 : (⨍⁻ x in ball z R, ENNReal.ofReal (max (w x) 0 ^ 2) ∂volume) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal N := by
      refine le_trans (ENNReal.rpow_le_rpow (lintegral_mono fun x ↦ ?_) (by norm_num)) hA
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← hw2, ← sq_abs (w x)]
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le (le_abs_self _) (abs_nonneg _)) 2
    rw [Real.one_rpow, mul_one, ENNReal.ofReal_one, one_mul, add_mul, one_mul,
      ENNReal.ofReal_add hN (by positivity), ENNReal.ofReal_mul hC.le]
    exact add_le_add t1 (mul_le_mul' le_rfl t2)
  filter_upwards [key u hu.1 (fun _ ↦ rfl) (fun _ ↦ rfl) hu.2.2.1,
    key (fun x ↦ -u x) hu.1.neg (fun x ↦ neg_sq _) (fun x ↦ abs_neg _) hu.2.2.2] with y h1 h2
  exact abs_le.2 ⟨by linarith, h1⟩

/-- **Hölder continuity for fractional De Giorgi classes** in terms of the `L²` average and the
tail: `|v(x) − v(y)| ≤ C (|x − y|/R)^α N` on `B_{R/4}(z)` if `(⨍_{B_R} u²)^{1/2} ≤ N` and
`Tail(u; z, R/2) ≤ N`. -/
theorem exists_holder_representative_fdgClass (hd : 0 < d) {s H : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hH : 0 ≤ H) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ (z : E) (R : ℝ), 0 < R → ∀ u ∈ fdgClass (d := d) s H z R, ∀ N : ℝ,
      0 ≤ N →
      (⨍⁻ x in ball z R, ENNReal.ofReal (u x ^ 2) ∂volume) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal N →
      fractionalTail d s u z (R / 2) ≤ ENNReal.ofReal N →
      ∃ v : E → ℝ, u =ᵐ[volume.restrict (ball z (R / 4))] v ∧
        ∀ x ∈ ball z (R / 4), ∀ y ∈ ball z (R / 4),
          |v x - v y| ≤ C * (dist x y / R) ^ α * N := by
  obtain ⟨C₁, hC₁, h1⟩ := ae_abs_le_of_mem_fdgClass (d := d) hd hs hs1 hH
  obtain ⟨α, C₂, hα, hC₂, h2⟩ := exists_holder_representative_of_abs_le (d := d) hd hs hs1 hH
  refine ⟨α, C₂ * 2 ^ α * C₁, hα, by positivity, fun z R hR u hu N hN hA hT ↦ ?_⟩
  have hu' : u ∈ fdgClass (d := d) s H z (R / 2) :=
    (isScaleInvariantClass_fdgClass d).restrict z R z (R / 2) (by positivity)
      (ball_subset_ball (by linarith)) hu
  obtain ⟨v, huv, hv⟩ := h2 z (R / 2) (by positivity) u hu' (C₁ * N) (h1 z R hR u hu N hN hA hT)
    (hT.trans (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left hN hC₁)))
  rw [show R / 2 / 2 = R / 4 by ring] at huv hv
  refine ⟨v, huv, fun x hx y hy ↦ (hv x hx y hy).trans (le_of_eq ?_)⟩
  rw [show dist x y / (R / 2) = 2 * (dist x y / R) by field_simp,
    Real.mul_rpow two_pos.le (by positivity)]
  ring

end EllipticRegularity

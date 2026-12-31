import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.DeGiorgi.Harnack
import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.DeGiorgi.Holder

/-!
# Liouville's theorem for equations in divergence form

Weak solutions of `−∇·(A ∇u) = 0` in the whole space `ℝᵈ`, with bounded measurable elliptic
coefficients, are constant if they grow slowly or are bounded from below.

## Main results

* `exists_forall_ae_eq_const_of_growth`: **Liouville's theorem** for solutions with
  `|u(x)| ≤ K (1 + |x|)^β`, where `β` is less than a positive exponent that depends only on the
  dimension and the ellipticity constants.
* `exists_ae_eq_const_of_ae_ge`, `exists_ae_eq_const_of_ae_le`: Liouville's theorem for solutions
  bounded from one side.

## Implementation notes

A solution in the whole space is a function which is a weak solution in every ball around the
origin, so it is only locally in `H¹`. There is no drift: the constants of the Harnack inequality
depend on a bound of `B R`, and here the radius `R` tends to infinity.

## References

* J. Moser, *On Harnack's theorem for elliptic differential equations*, Comm. Pure Appl. Math.,
  1961.
-/

open MeasureTheory TopologicalSpace Set Metric Filter
open scoped ENNReal Topology

noncomputable section

namespace EllipticRegularity

open PDEResLib

/-- The average of `|u|²` over a ball is at most `M²` if `|u| ≤ M` there. -/
private theorem toReal_average_sq_le {d : ℕ+} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {R M : ℝ} (hM : 0 ≤ M)
    (h : ∀ᵐ y ∂volume.restrict (ball x R), |u y| ≤ M) :
    ((⨍⁻ y in ball x R, ENNReal.ofReal (|u y| ^ (2 : ℝ)) ∂volume) ^ (1 / (2 : ℝ))).toReal ≤ M := by
  refine ENNReal.toReal_le_of_le_ofReal hM ?_
  have h1 : ⨍⁻ y in ball x R, ENNReal.ofReal (|u y| ^ (2 : ℝ)) ∂volume ≤
      ENNReal.ofReal (M ^ (2 : ℝ)) := by
    rw [setLAverage_eq]
    refine ENNReal.div_le_of_le_mul ((lintegral_mono_ae (h.mono fun y hy ↦
      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) hy (by norm_num)))).trans ?_)
    rw [setLIntegral_const]
  calc _ ≤ ENNReal.ofReal (M ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by gcongr
    _ = _ := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.rpow_mul hM]
      norm_num

/-- **Liouville's theorem with growth**: there is an exponent `α > 0`, depending only on the
dimension and the ellipticity constants, such that every weak solution of `−∇·(A ∇u) = 0` in `ℝᵈ`
with `|u(x)| ≤ K (1 + |x|)^β`, `0 ≤ β < α`, is constant. -/
theorem exists_forall_ae_eq_const_of_growth (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ α : ℝ, 0 < α ∧ ∀ (A : EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (u : EuclideanSpace ℝ (Fin d) → ℝ), IsEllipticCoeff ⊤ lam Lam A →
      (∀ R : ℝ, 0 < R → IsWeakSolution ⟨ball 0 R, isOpen_ball⟩ A 0 0 0 u) →
      ∀ K β : ℝ, 0 ≤ β → β < α → (∀ᵐ x, |u x| ≤ K * (1 + ‖x‖) ^ β) →
        ∃ c : ℝ, u =ᵐ[volume] fun _ ↦ c := by
  obtain ⟨α, C, hα, hC, h⟩ := exists_holder_representative_of_isWeakSolution d hlam Lam 0
  refine ⟨α, hα, fun A u hA hu K β hβ hβα hgrow ↦ ?_⟩
  -- the estimate on the ball of radius `n + 1`
  have hn (n : ℕ) : ∃ v : EuclideanSpace ℝ (Fin d) → ℝ,
      u =ᵐ[volume.restrict (ball 0 (((n : ℝ) + 1) / 4))] v ∧
      ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (((n : ℝ) + 1) / 4),
      ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (((n : ℝ) + 1) / 4),
        |v x - v y| ≤ C * (dist x y / ((n : ℝ) + 1)) ^ α * (|K| * (1 + ((n : ℝ) + 1)) ^ β) := by
    have hR : (0 : ℝ) < n + 1 := by positivity
    obtain ⟨v, hv, hvh⟩ := h _ A 0 u 0 (hu _ hR) (hA.mono le_top) aestronglyMeasurable_const
      (ae_of_all _ fun _ ↦ by simp) le_rfl 0 _ hR subset_rfl (by simp)
    refine ⟨v, hv, fun x hx y hy ↦ (hvh x hx y hy).trans ?_⟩
    refine mul_le_mul_of_nonneg_left (toReal_average_sq_le (by positivity) ?_) (by positivity)
    filter_upwards [ae_restrict_of_ae hgrow, ae_restrict_mem measurableSet_ball] with y hy hyR
    have hyR' : ‖y‖ ≤ n + 1 := (mem_ball_zero_iff.1 hyR).le
    calc |u y| ≤ K * (1 + ‖y‖) ^ β := hy
      _ ≤ |K| * (1 + ((n : ℝ) + 1)) ^ β := by gcongr; exact le_abs_self K
  choose v hv hvh using hn
  have hall : ∀ᵐ x, ∀ n : ℕ, x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (((n : ℝ) + 1) / 4) →
      u x = v n x :=
    ae_all_iff.2 fun n ↦ (ae_restrict_iff' measurableSet_ball).1 (hv n)
  obtain ⟨x₀, hx₀⟩ := hall.exists
  refine ⟨u x₀, hall.mono fun x hx ↦ ?_⟩
  -- the bound tends to zero
  have hlim : Tendsto (fun n : ℕ ↦ C * dist x x₀ ^ α * |K| * 2 ^ β * ((n : ℝ) + 1) ^ (β - α))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(α - β))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (sub_pos.2 hβα)).comp
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    simpa [neg_sub] using h1.const_mul (C * dist x x₀ ^ α * |K| * 2 ^ β)
  have hbound : ∀ᶠ n : ℕ in atTop, |u x - u x₀| ≤
      C * dist x x₀ ^ α * |K| * 2 ^ β * ((n : ℝ) + 1) ^ (β - α) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (4 * (‖x‖ + ‖x₀‖))] with n hn
    have hR : (0 : ℝ) < n + 1 := by positivity
    have hxn : x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (((n : ℝ) + 1) / 4) :=
      mem_ball_zero_iff.2 (by linarith [norm_nonneg x₀])
    have hx₀n : x₀ ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (((n : ℝ) + 1) / 4) :=
      mem_ball_zero_iff.2 (by linarith [norm_nonneg x])
    rw [hx n hxn, hx₀ n hx₀n]
    refine (hvh n x hxn x₀ hx₀n).trans ?_
    have h1 : (1 + ((n : ℝ) + 1)) ^ β ≤ 2 ^ β * ((n : ℝ) + 1) ^ β := by
      rw [← Real.mul_rpow (by norm_num) hR.le]
      gcongr
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    calc C * (dist x x₀ / ((n : ℝ) + 1)) ^ α * (|K| * (1 + ((n : ℝ) + 1)) ^ β)
        ≤ C * (dist x x₀ / ((n : ℝ) + 1)) ^ α * (|K| * (2 ^ β * ((n : ℝ) + 1) ^ β)) := by gcongr
      _ = _ := by
        rw [Real.div_rpow dist_nonneg hR.le, Real.rpow_sub hR]
        ring
  have h0 := ge_of_tendsto hlim hbound
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h0)

/-- **Liouville's theorem for solutions bounded from below**: a weak solution of `−∇·(A ∇u) = 0` in
`ℝᵈ` with `u ≥ m` is constant. -/
theorem exists_ae_eq_const_of_ae_ge {d : ℕ+} {lam Lam m : ℝ}
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hA : IsEllipticCoeff ⊤ lam Lam A)
    (hu : ∀ R : ℝ, 0 < R → IsWeakSolution ⟨ball 0 R, isOpen_ball⟩ A 0 0 0 u)
    (hm : ∀ᵐ x, m ≤ u x) : ∃ c : ℝ, u =ᵐ[volume] fun _ ↦ c := by
  obtain ⟨C, hC, h⟩ := exists_harnack_of_isWeakSolution d hA.lam_pos Lam 0 (σ := 1 / 2)
    (by norm_num) (by norm_num)
  have hn (n : ℕ) : ∀ᵐ y ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d))
      (1 / 2 * ((n : ℝ) + 1))), ∀ᵐ y' ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d))
      (1 / 2 * ((n : ℝ) + 1))), u y' - m ≤ C * (u y - m) := by
    have hR : (0 : ℝ) < n + 1 := by positivity
    exact h _ A 0 (fun y ↦ u y - m) 0 ((hu _ hR).sub_const measure_ball_lt_top.ne m)
      (hA.mono le_top) aestronglyMeasurable_const (ae_of_all _ fun _ ↦ by simp) le_rfl 0 _ hR
      subset_rfl (by simp) (ae_restrict_of_ae (hm.mono fun y hy ↦ sub_nonneg.2 hy))
  have hall : ∀ᵐ y, ∀ n : ℕ, y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2 * ((n : ℝ) + 1)) →
      ∀ᵐ y' ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2 * ((n : ℝ) + 1))),
        u y' - m ≤ C * (u y - m) :=
    ae_all_iff.2 fun n ↦ (ae_restrict_iff' measurableSet_ball).1 (hn n)
  obtain ⟨y, hy, hym⟩ := (hall.and hm).exists
  -- so `u` is bounded
  have hbd : ∀ᵐ y', u y' - m ≤ C * (u y - m) := by
    have h1 : ∀ᵐ y', ∀ n : ℕ, y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2 * ((n : ℝ) + 1)) →
        y' ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2 * ((n : ℝ) + 1)) →
          u y' - m ≤ C * (u y - m) := by
      refine ae_all_iff.2 fun n ↦ ?_
      by_cases hyn : y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2 * ((n : ℝ) + 1))
      · exact ((ae_restrict_iff' measurableSet_ball).1 (hy n hyn)).mono fun y' hy' _ ↦ hy'
      · exact ae_of_all _ fun y' hy' ↦ absurd hy' hyn
    refine h1.mono fun y' hy' ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (2 * (‖y‖ + ‖y'‖))
    exact hy' n (mem_ball_zero_iff.2 (by linarith [norm_nonneg y']))
      (mem_ball_zero_iff.2 (by linarith [norm_nonneg y]))
  obtain ⟨α, hα, hL⟩ := exists_forall_ae_eq_const_of_growth d hA.lam_pos Lam
  refine hL A u hA hu (|m| + C * (u y - m)) 0 le_rfl hα ?_
  have hCy : 0 ≤ C * (u y - m) := mul_nonneg hC.le (sub_nonneg.2 hym)
  filter_upwards [hbd, hm] with y' h1 h2
  rw [Real.rpow_zero, mul_one]
  exact abs_le.2 ⟨by linarith [neg_abs_le m], by linarith [le_abs_self m]⟩

/-- **Liouville's theorem for solutions bounded from above**: a weak solution of `−∇·(A ∇u) = 0` in
`ℝᵈ` with `u ≤ m` is constant. -/
theorem exists_ae_eq_const_of_ae_le {d : ℕ+} {lam Lam m : ℝ}
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hA : IsEllipticCoeff ⊤ lam Lam A)
    (hu : ∀ R : ℝ, 0 < R → IsWeakSolution ⟨ball 0 R, isOpen_ball⟩ A 0 0 0 u)
    (hm : ∀ᵐ x, u x ≤ m) : ∃ c : ℝ, u =ᵐ[volume] fun _ ↦ c := by
  obtain ⟨c, hc⟩ := exists_ae_eq_const_of_ae_ge (u := -u) hA
    (fun R hR ↦ by simpa using (hu R hR).neg) (hm.mono fun x hx ↦ neg_le_neg hx)
  exact ⟨-c, hc.mono fun x hx ↦ neg_eq_iff_eq_neg.1 hx⟩

end EllipticRegularity

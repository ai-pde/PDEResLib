import PDEResearchLib.KineticTheory.Boltzmann.WeakForm
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.Basic

/-!
# Angular kernel classes for upper-bound estimates

The upper bounds for the non-cutoff Boltzmann operator (He 2018, *Sharp bounds for Boltzmann and
Landau collision operators*, §2; AMUXY) use the angular singularity only through integrated bounds
near `θ = 0`. With `θ` the deviation angle (`cos θ = ⟪ẑ, σ⟫`), the weakest class used is the
**angular tail bound** of order `2s`,

  `∫_x^π sin^{d−2}θ b(cos θ) dθ ≤ C x^{−2s}`   for `0 < x ≤ π`,

from which every angular estimate of He §2 follows by the layer-cake formula
(`NonCutoff/AngularMoments`). Forward support (`b(cos θ) = 0` for `θ > π/2`) is a separate class:
the angular moment bounds do not use it, He's bilinear estimates do.

## Main definitions

* `IsForwardSupported K`: `b(cos θ) = 0` for `θ ∈ (π/2, π]`;
* `HasAngularTailBound K s C`: `b` measurable and the tail bound above with constant `C`;
* `IsAngularUpperBoundNearZero K s`: `b` measurable, `sin^{d−2}θ b(cos θ) ≤ C θ^{−1−2s}` on some
  `(0, θ₀]`, and `sin^{d−2}θ b(cos θ)` integrable on `(θ₀, π]` (the class of decision 5 of the
  design note).

## Main statements

* `IsAngularUpperBoundNearZero.exists_hasAngularTailBound` (`s > 0`);
* `IsNonCutoff.isAngularUpperBoundNearZero`, `IsNonCutoff.exists_hasAngularTailBound`,
  `IsNonCutoff.isForwardSupported`: the Gressman–Strain class (two-sided bound on `(0, π/2]`) is
  contained in both;
* `IsForwardSupported.ang_eq_zero`: forward support in the cosine variable, `b = 0` on `[−1, 0)`;
* `HasAngularTailBound.of_ang_le`, `HasAngularTailBound.angularTruncation`: the classes are closed
  under decreasing the angular part, in particular under the angular truncations `b 1_{θ > ε}`,
  **with the same constant** (the uniformity used to pass from truncated kernels to the limit).

## Hypotheses compared with the sources

He 2018 (A2) assumes the two-sided bound `IsNonCutoff` on all of `(0, π/2]`; the proof of his
Theorem 1.1 uses only the tail bound and forward support (design note §4a). No range of `s` is
built into the classes; the lemmas state the range they need.
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

variable {d : ℕ}

/-! ### Definitions -/

/-- **Forward support**: `b(cos θ) = 0` for `θ ∈ (π/2, π]`, i.e. `b = 0` on `[−1, 0)` (the
convention of `IsNonCutoff.vanish`; the usual symmetrization of the kernel). -/
def IsForwardSupported (K : CollisionKernel d) : Prop :=
  ∀ θ ∈ Ioc (π / 2) π, K.ang (cos θ) = 0

/-- **Angular tail bound** of order `2s` with constant `C`: `b` is measurable and
`∫_x^π sin^{d−2}θ b(cos θ) dθ ≤ C x^{−2s}` for `0 < x ≤ π`. Every angular estimate of He 2018 §2
((2.9), (2.11), (2.13)) follows from it by layer-cake (`NonCutoff/AngularMoments`). -/
structure HasAngularTailBound (K : CollisionKernel d) (s : ℝ) (C : ℝ≥0) : Prop where
  /-- `K.ang` is measurable. -/
  measurable_ang : Measurable K.ang
  /-- For every `x ∈ Ioc (0 : ℝ) π`, `∫⁻ θ in Ioc x π, ENNReal.ofReal (sin θ ^ (d - 2) * K.ang
  (cos θ))` is bounded above by `C * ENNReal.ofReal (x ^ (-2 * s))`. -/
  lintegral_Ioc_le : ∀ x ∈ Ioc (0 : ℝ) π,
    ∫⁻ θ in Ioc x π, ENNReal.ofReal (sin θ ^ (d - 2) * K.ang (cos θ)) ≤
      C * ENNReal.ofReal (x ^ (-2 * s))

/-- **Upper bound near `θ = 0`** of order `s`: `b` is measurable,
`sin^{d−2}θ b(cos θ) ≤ C θ^{−1−2s}` on some `(0, θ₀]`, and `sin^{d−2}θ b(cos θ)` is integrable
on `(θ₀, π]` (design note, decision 5). -/
structure IsAngularUpperBoundNearZero (K : CollisionKernel d) (s : ℝ) : Prop where
  /-- `K.ang` is measurable. -/
  measurable_ang : Measurable K.ang
  /-- There exists `θ₀ ∈ Ioc (0 : ℝ) π` such that there exists `C : ℝ` such that `(∀ θ ∈ Ioc (0 :
  ℝ) θ₀, sin θ ^ (d - 2) * K.ang (cos θ) ≤ C * θ ^ (-1 - 2 * s))` and `∫⁻ θ in Ioc θ₀ π,
  ENNReal.ofReal (sin θ ^ (d - 2) * K.ang (cos θ))` is finite. -/
  exists_bound : ∃ θ₀ ∈ Ioc (0 : ℝ) π, ∃ C : ℝ,
    (∀ θ ∈ Ioc (0 : ℝ) θ₀, sin θ ^ (d - 2) * K.ang (cos θ) ≤ C * θ ^ (-1 - 2 * s)) ∧
      ∫⁻ θ in Ioc θ₀ π, ENNReal.ofReal (sin θ ^ (d - 2) * K.ang (cos θ)) ≠ ∞

/-! ### Implications -/

/-- `∫_x^∞ c θ^{−1−2s} dθ = c x^{−2s}/(2s)`. -/
private theorem lintegral_Ioi_rpow_neg_one_sub (c : ℝ) {s x : ℝ} (hs : 0 < s) (hx : 0 < x) :
    ∫⁻ θ in Ioi x, ENNReal.ofReal (c * θ ^ (-1 - 2 * s)) =
      ENNReal.ofReal (c * (x ^ (-2 * s) / (2 * s))) := by
  have ha : -1 - 2 * s < -1 := by linarith
  by_cases hc : c ≤ 0
  · have h0 : ∀ θ ∈ Ioi x, ENNReal.ofReal (c * θ ^ (-1 - 2 * s)) = 0 := fun θ hθ =>
      ENNReal.ofReal_eq_zero.2 (mul_nonpos_of_nonpos_of_nonneg hc
        (rpow_nonneg (hx.trans hθ).le _))
    rw [setLIntegral_congr_fun measurableSet_Ioi h0, lintegral_zero, eq_comm,
      ENNReal.ofReal_eq_zero]
    exact mul_nonpos_of_nonpos_of_nonneg hc (by positivity)
  push Not at hc
  rw [← ofReal_integral_eq_lintegral_ofReal ((integrableOn_Ioi_rpow_of_lt ha hx).const_mul c)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with θ hθ
        exact mul_nonneg hc.le (rpow_nonneg (hx.trans hθ).le _)),
    integral_const_mul, integral_Ioi_rpow_of_lt ha hx]
  congr 2
  rw [show -1 - 2 * s + 1 = -2 * s by ring]
  field_simp

/-- The near-zero upper bound implies the tail bound (`s > 0`): splitting at `θ₀`,
`∫_x^π ≤ C x^{−2s}/(2s) + π^{2s} x^{−2s} ∫_{θ₀}^π`. -/
theorem IsAngularUpperBoundNearZero.exists_hasAngularTailBound {K : CollisionKernel d} {s : ℝ}
    (h : IsAngularUpperBoundNearZero K s) (hs : 0 < s) : ∃ C, HasAngularTailBound K s C := by
  obtain ⟨θ₀, hθ₀, C₀, hC₀, hI⟩ := h.exists_bound
  set g : ℝ → ℝ≥0∞ := fun θ => ENNReal.ofReal (sin θ ^ (d - 2) * K.ang (cos θ))
  set c := max C₀ 0
  set I := (∫⁻ θ in Ioc θ₀ π, g θ).toReal
  have hc : 0 ≤ c := le_max_right _ _
  have hI0 : 0 ≤ I := ENNReal.toReal_nonneg
  refine ⟨(c / (2 * s) + I * π ^ (2 * s)).toNNReal, h.measurable_ang, fun x hx => ?_⟩
  have hxpos : 0 < x ^ (-2 * s) := rpow_pos_of_pos hx.1 _
  -- the part `(x, θ₀]`
  have h1 : ∫⁻ θ in Ioc x θ₀, g θ ≤ ENNReal.ofReal (c * (x ^ (-2 * s) / (2 * s))) := by
    rw [← lintegral_Ioi_rpow_neg_one_sub c hs hx.1]
    refine (setLIntegral_mono' measurableSet_Ioc fun θ hθ => ?_).trans
      (lintegral_mono_set Ioc_subset_Ioi_self)
    have hθ0 : 0 < θ := hx.1.trans hθ.1
    exact ENNReal.ofReal_le_ofReal ((hC₀ θ ⟨hθ0, hθ.2⟩).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg hθ0.le _)))
  -- the part `(θ₀, π]`
  have h2 : ∫⁻ θ in Ioc θ₀ π, g θ ≤ ENNReal.ofReal (I * π ^ (2 * s) * x ^ (-2 * s)) := by
    have hπx : 1 ≤ π ^ (2 * s) * x ^ (-2 * s) := by
      rw [show -2 * s = -(2 * s) by ring, rpow_neg hx.1.le, ← div_eq_mul_inv,
        one_le_div (rpow_pos_of_pos hx.1 _)]
      exact rpow_le_rpow hx.1.le hx.2 (by linarith)
    rw [← ENNReal.ofReal_toReal hI]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_assoc]
    exact le_mul_of_one_le_right hI0 hπx
  calc ∫⁻ θ in Ioc x π, g θ ≤ ∫⁻ θ in Ioc x θ₀ ∪ Ioc θ₀ π, g θ := by
        refine lintegral_mono_set fun θ hθ => ?_
        rcases le_or_gt θ θ₀ with h' | h'
        exacts [Or.inl ⟨hθ.1, h'⟩, Or.inr ⟨h', hθ.2⟩]
    _ ≤ (∫⁻ θ in Ioc x θ₀, g θ) + ∫⁻ θ in Ioc θ₀ π, g θ := lintegral_union_le _ _ _
    _ ≤ ENNReal.ofReal (c * (x ^ (-2 * s) / (2 * s))) +
          ENNReal.ofReal (I * π ^ (2 * s) * x ^ (-2 * s)) := add_le_add h1 h2
    _ = ENNReal.ofReal (c / (2 * s) + I * π ^ (2 * s)) * ENNReal.ofReal (x ^ (-2 * s)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul
          (by positivity)]
        congr 1
        ring

namespace IsNonCutoff

variable {K : CollisionKernel d} {s : ℝ}

/-- If `IsNonCutoff K s`, then `K` is forward supported. -/
theorem isForwardSupported (h : IsNonCutoff K s) : IsForwardSupported K := h.vanish

/-- The Gressman–Strain class (`IsNonCutoff`) has the near-zero upper bound, with `θ₀ = π/2`. -/
theorem isAngularUpperBoundNearZero (h : IsNonCutoff K s) (hb : Measurable K.ang) :
    IsAngularUpperBoundNearZero K s := by
  obtain ⟨c, C, -, -, hcC⟩ := h.bounds
  refine ⟨hb, π / 2, ⟨by positivity, by linarith [pi_pos]⟩, C, fun θ hθ => (hcC θ hθ).2, ?_⟩
  rw [setLIntegral_congr_fun measurableSet_Ioc (g := fun _ => 0) fun θ hθ => by
    simp [h.vanish θ hθ]]
  simp

/-- If `IsNonCutoff K s` and `K.ang` is measurable, then there exists `C` such that
`HasAngularTailBound K s C`. -/
theorem exists_hasAngularTailBound (h : IsNonCutoff K s) (hb : Measurable K.ang) :
    ∃ C, HasAngularTailBound K s C :=
  (h.isAngularUpperBoundNearZero hb).exists_hasAngularTailBound h.s_pos

end IsNonCutoff

/-! ### Closure under decreasing the angular part -/

variable {K K' : CollisionKernel d} {s : ℝ} {C : ℝ≥0}

/-- A measurable angular part below one with a tail bound has the same tail bound. -/
theorem HasAngularTailBound.of_ang_le (h : HasAngularTailBound K s C) (hK' : Measurable K'.ang)
    (hle : ∀ t, K'.ang t ≤ K.ang t) : HasAngularTailBound K' s C where
  measurable_ang := hK'
  lintegral_Ioc_le x hx := (setLIntegral_mono' measurableSet_Ioc fun _ hθ =>
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hle _)
      (pow_nonneg (sin_nonneg_of_nonneg_of_le_pi (hx.1.trans hθ.1).le hθ.2) _))).trans
    (h.lintegral_Ioc_le x hx)

/-- An angular tail bound persists on increasing its constant. -/
theorem HasAngularTailBound.mono (h : HasAngularTailBound K s C) {C' : ℝ≥0} (hC : C ≤ C') :
    HasAngularTailBound K s C' where
  measurable_ang := h.measurable_ang
  lintegral_Ioc_le x hx := (h.lintegral_Ioc_le x hx).trans
    (mul_le_mul_left (by exact_mod_cast hC) _)

/-- An angular tail bound of lower order implies the bound of any higher order,
with the constant enlarged by the maximum angular scale. -/
theorem HasAngularTailBound.of_order_le (h : HasAngularTailBound K s C) {t : ℝ} (hst : s ≤ t) :
    HasAngularTailBound K t (C * Real.toNNReal (π ^ (2 * (t - s)))) := by
  refine ⟨h.measurable_ang, fun x hx => (h.lintegral_Ioc_le x hx).trans ?_⟩
  have hx' : x ^ (-2 * s) ≤ π ^ (2 * (t - s)) * x ^ (-2 * t) := by
    calc
      _ = x ^ (2 * (t - s)) * x ^ (-2 * t) := by
        rw [← Real.rpow_add hx.1]
        ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hx.1.le hx.2 (by linarith)) (Real.rpow_nonneg hx.1.le _)
  apply (mul_le_mul_right (ENNReal.ofReal_le_ofReal hx') (C : ℝ≥0∞)).trans_eq
  simp only [ENNReal.coe_mul]
  rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
  rfl

/-- Forward support in the cosine variable: `b(t) = 0` for `t ∈ [−1, 0)`. -/
theorem IsForwardSupported.ang_eq_zero (h : IsForwardSupported K) {t : ℝ}
    (ht : t ∈ Ico (-1 : ℝ) 0) : K.ang t = 0 := by
  have h' := h (arccos t)
    ⟨lt_of_not_ge fun h'' => not_le.2 ht.2 (arccos_le_pi_div_two.1 h''), arccos_le_pi t⟩
  rwa [cos_arccos ht.1 (ht.2.le.trans zero_le_one)] at h'

/-- The angular factor vanishes for a backward unit direction. -/
theorem IsForwardSupported.ang_div_norm_eq_zero_of_inner_neg (h : IsForwardSupported K)
    {u σ : Vel d} (hσ : ‖σ‖ = 1) (hneg : ⟪u, σ⟫ < 0) :
    K.ang (⟪u, σ⟫ / ‖u‖) = 0 := by
  have hu : 0 < ‖u‖ := norm_pos_iff.mpr fun he => by simp [he] at hneg
  exact h.ang_eq_zero ⟨(abs_le.mp (PDEResLib.abs_inner_div_norm_le_one u hσ)).1,
    div_neg_of_neg_of_pos hneg hu⟩

/-- If `K` is forward supported and `∀ t, K'.ang t ≤ K.ang t`, then `K'` is forward supported. -/
theorem IsForwardSupported.of_ang_le (h : IsForwardSupported K)
    (hle : ∀ t, K'.ang t ≤ K.ang t) : IsForwardSupported K' := fun θ hθ =>
  le_antisymm ((hle _).trans_eq (h θ hθ)) (K'.ang_nonneg _)

/-- The angular truncations `b 1_{θ > ε}` have the tail bound **with the same constant**. -/
theorem HasAngularTailBound.angularTruncation (h : HasAngularTailBound K s C) (ε : ℝ) :
    HasAngularTailBound (K.angularTruncation ε) s C :=
  h.of_ang_le (K.measurable_angularTruncation_ang h.measurable_ang ε)
    (K.angularTruncation_ang_le ε)

/-- If `K` is forward supported, then `K.angularTruncation ε` is forward supported. -/
theorem IsForwardSupported.angularTruncation (h : IsForwardSupported K) (ε : ℝ) :
    IsForwardSupported (K.angularTruncation ε) :=
  h.of_ang_le (K.angularTruncation_ang_le ε)

end KineticTheory.Boltzmann.NonCutoff

import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.Moser.Iteration
import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.Moser.ReverseHolder
import PDEResLib.EllipticRegularity.Elliptic.Euclidean.LocalMaximum

/-!
# Local boundedness by Moser's iteration

Moser's proof that weak subsolutions of `−∇·(A ∇u) + b·∇u ≤ 0` are bounded from above in the
interior, by averages of an arbitrary positive power of the positive part.

## Main results

* `Moser.exists_ae_rpow_two_le_of_pos`: the square of a positive subsolution is bounded by its
  average.
* `Moser.exists_ae_rpow_two_le`: the same estimate for the positive part of a subsolution.
* `Moser.exists_ae_le_rpow_of_isWeakSubsolution`: the **local maximum principle**
  `u ≤ C (⨍_{B_R} u₊^ε)^{1/ε}` on `B_{R/2}`, for `0 < ε < 2`.

## Implementation notes

The first estimate is applied to negative powers of supersolutions in the proof of the weak Harnack
inequality, so it is important that its constant does not depend on the lower bound of the function.
For the positive part the function `(t + √(t² + δ²)) / 2` is used, which is smooth and convex.

## References

* J. Moser, *A new proof of De Giorgi's theorem concerning the regularity problem for elliptic
  differential equations*, Comm. Pure Appl. Math., 1960.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer,
  2001, Section 8.5.
-/

open MeasureTheory Metric Set TopologicalSpace Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace EllipticRegularity

open PDEResLib

/-- An exponent `P > 2` for which Sobolev's inequality holds in dimension `d`, above a given number
`2 t` with `(d − 2) t < d`. -/
theorem exists_sobolev_exponent (d : ℕ+) {t : ℝ} (ht : ((d : ℝ) - 2) * t < d) :
    ∃ P : ℝ≥0, 2 < P ∧ 2 * t < P ∧ 1 / 2 - 1 / (d : ℝ) < 1 / (P : ℝ) := by
  have hd : (0 : ℝ) < d := by exact_mod_cast d.pos
  -- `m = max t 1` has the same property, and there is room above it
  set m := max t 1 with hm
  have hm1 : 1 ≤ m := le_max_right _ _
  have hmd : ((d : ℝ) - 2) * m < d := by
    rcases max_choice t 1 with h | h
    · rwa [hm, h]
    · rw [hm, h]
      linarith
  have hcont : Tendsto (fun z : ℝ ↦ ((d : ℝ) - 2) * z) (𝓝[>] m) (𝓝 (((d : ℝ) - 2) * m)) :=
    ((continuous_const.mul continuous_id).tendsto m).mono_left nhdsWithin_le_nhds
  obtain ⟨z, hz, hzm⟩ := ((hcont.eventually_lt_const hmd).and self_mem_nhdsWithin).exists
  have hzm' : m < z := hzm
  have hz0 : 0 < z := by linarith
  refine ⟨⟨2 * z, by linarith⟩, ?_, ?_, ?_⟩
  · refine NNReal.coe_lt_coe.1 ?_
    change (2 : ℝ) < 2 * z
    linarith
  · change 2 * t < 2 * z
    linarith [le_max_left t 1]
  · change 1 / 2 - 1 / (d : ℝ) < 1 / (2 * z)
    rw [sub_lt_iff_lt_add, div_add_div _ _ (by positivity) hd.ne', div_lt_div_iff₀ two_pos
      (by positivity)]
    linarith

namespace Moser

/-- **Moser's iteration for positive subsolutions**: if `u ≥ a > 0` is a subsolution in `B_R(x)`,
then `u² ≤ C ⨍_{B_R} u²` almost everywhere on `B_{R/2}(x)`, with a constant that does not depend
on `a`. -/
theorem exists_ae_rpow_two_le_of_pos (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam κ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A : EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
      {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {u : EuclideanSpace ℝ (Fin d) → ℝ}
      {B R a : ℝ} {x : EuclideanSpace ℝ (Fin d)},
      IsWeakSubsolution ⟨ball x R, isOpen_ball⟩ A b 0 0 u →
      IsEllipticWithDrift ⟨ball x R, isOpen_ball⟩ lam Lam B A b → B * R ≤ κ → 0 < a →
      (∀ᵐ y ∂volume.restrict (ball x R), a ≤ u y) → 0 < R →
      ∀ᵐ y ∂volume.restrict (ball x (R / 2)), ENNReal.ofReal (u y) ^ (2 : ℝ) ≤
        ENNReal.ofReal C * ⨍⁻ y in ball x R, ENNReal.ofReal (u y) ^ (2 : ℝ) ∂volume := by
  obtain ⟨P, hP2, -, hPd⟩ := exists_sobolev_exponent d (t := 0) (by
    rw [mul_zero]
    exact_mod_cast d.pos)
  have hP2' : (2 : ℝ) < P := by exact_mod_cast hP2
  obtain ⟨C₁, hC₁, hRH⟩ := exists_reverse_holder_rpow_of_isWeakSubsolution d
    (one_le_two.trans hP2.le) hPd hlam Lam κ
  have hχ : 1 < (P : ℝ) / 2 := by linarith
  obtain ⟨C, hC, hit⟩ := exists_ae_le_of_reverse_holder_radii hχ hC₁.le
  refine ⟨C, hC, fun {A b u B R a x} hu hA hκ ha hua hR ↦ ?_⟩
  refine hit (μ := volume) (B := ball x) (f := fun y ↦ ENNReal.ofReal (u y) ^ (2 : ℝ)) hR
    (fun _ _ _ h ↦ ball_subset_ball h) measure_ball_lt_top.ne
    ((hu.1.aestronglyMeasurable.aemeasurable.mono_measure (Measure.restrict_mono
      (ball_subset_ball (by linarith)) le_rfl)).ennreal_ofReal.pow_const _)
    fun n ρ r hρ hρr hrR ↦ ?_
  have hle : (⟨ball x r, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin d))) ≤
    ⟨ball x R, isOpen_ball⟩ := ball_subset_ball hrR
  have h2 := hRH (hu.mono hle) (hA.mono hle)
    ((mul_le_mul_of_nonneg_left hrR hA.bound_nonneg).trans hκ) ha
    (ae_restrict_of_ae_restrict_of_subset hle hua) (s := 2 * ((P : ℝ) / 2) ^ n)
    (by linarith [one_le_pow₀ hχ.le (n := n)]) (by linarith) (ρ := ρ) (by linarith) hρr
  have h3 := ENNReal.rpow_le_rpow h2 (by linarith : 0 ≤ (P : ℝ) / 2)
  rw [← ENNReal.rpow_mul, show 2 / (P : ℝ) * (P / 2) = 1 by field_simp, ENNReal.rpow_one] at h3
  simp only [← ENNReal.rpow_mul]
  rwa [pow_succ, ← mul_assoc]

/-- The function `(t + √(t² + δ²)) / 2 + δ` is convex and nondecreasing, and is close to the
positive part. -/
private theorem smooth_posPart {δ : ℝ} (hδ : 0 < δ) :
    ∃ G g g' : ℝ → ℝ, (∀ t, HasDerivAt G (g t) t) ∧ (∀ t, HasDerivAt g (g' t) t) ∧
      Continuous g' ∧ (∀ t, 0 ≤ g t) ∧ (∀ t, g t ≤ 1 + 1 / δ) ∧ (∀ t, 0 ≤ g' t) ∧
      (∀ t, g' t ≤ 1 + 1 / δ) ∧ ∀ t, δ ≤ G t ∧ max t 0 ≤ G t ∧ G t ≤ max t 0 + 2 * δ := by
  have h1 (t : ℝ) : |t / √(t ^ 2 + δ ^ 2)| ≤ 1 := by
    have := abs_deriv_absApprox_le hδ.ne' t
    rwa [(hasDerivAt_absApprox hδ.ne' t).deriv, absApprox] at this
  have hc : Continuous fun t : ℝ ↦ √(t ^ 2 + δ ^ 2) ^ 3 := by fun_prop
  obtain ⟨hψ, h2⟩ := hasDerivAt_div_sqrt hδ
  have h3 : 0 < 1 / δ := by positivity
  have h4 (t : ℝ) : δ ^ 2 / √(t ^ 2 + δ ^ 2) ^ 3 ≤ 1 / δ := by
    simpa only [one_div] using (le_abs_self _).trans (h2 t).2.2
  refine ⟨fun t ↦ (t + √(t ^ 2 + δ ^ 2)) / 2 + δ, fun t ↦ (1 + t / √(t ^ 2 + δ ^ 2)) / 2,
    fun t ↦ δ ^ 2 / √(t ^ 2 + δ ^ 2) ^ 3 / 2,
    fun t ↦ (((hasDerivAt_id t).add (hasDerivAt_absApprox hδ.ne' t)).div_const 2).add_const δ,
    fun t ↦ ((h2 t).1.const_add 1).div_const 2,
    (continuous_const.div hc fun t ↦ by positivity).div_const 2,
    fun t ↦ by linarith [abs_le.1 (h1 t)], fun t ↦ by linarith [abs_le.1 (h1 t)],
    fun t ↦ by positivity, fun t ↦ by linarith [h4 t], fun t ↦ ?_⟩
  have h5 : |t| ≤ √(t ^ 2 + δ ^ 2) := abs_le_absApprox δ t
  have h6 : √(t ^ 2 + δ ^ 2) ≤ |t| + |δ| := absApprox_le δ t
  rw [abs_of_pos hδ] at h6
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h] at h5 h6
    rw [max_eq_left h]
    exact ⟨by linarith, by linarith, by linarith⟩
  · rw [abs_of_nonpos h] at h5 h6
    rw [max_eq_right h]
    exact ⟨by linarith, by linarith, by linarith⟩

/-- **Moser's iteration for the positive part**: if `u` is a subsolution in `B_R(x)`, then
`u₊² ≤ C ⨍_{B_R} u₊²` almost everywhere on `B_{R/2}(x)`. -/
theorem exists_ae_rpow_two_le (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam κ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A : EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
      {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {u : EuclideanSpace ℝ (Fin d) → ℝ}
      {B R : ℝ} {x : EuclideanSpace ℝ (Fin d)},
      IsWeakSubsolution ⟨ball x R, isOpen_ball⟩ A b 0 0 u →
      IsEllipticWithDrift ⟨ball x R, isOpen_ball⟩ lam Lam B A b → B * R ≤ κ → 0 < R →
      ∀ᵐ y ∂volume.restrict (ball x (R / 2)), ENNReal.ofReal (u y) ^ (2 : ℝ) ≤
        ENNReal.ofReal C * ⨍⁻ y in ball x R, ENNReal.ofReal (u y) ^ (2 : ℝ) ∂volume := by
  obtain ⟨C, hC, h⟩ := exists_ae_rpow_two_le_of_pos d hlam Lam κ
  refine ⟨C * 2, by positivity, fun {A b u B R x} hu hA hκ hR ↦ ?_⟩
  set I := ⨍⁻ y in ball x R, ENNReal.ofReal (u y) ^ (2 : ℝ) ∂volume with hI
  have hV0 : volume (ball x R) ≠ 0 := (measure_ball_pos _ _ hR).ne'
  have hVt : volume (ball x R) ≠ ⊤ := measure_ball_lt_top.ne
  have hum := hu.1.aestronglyMeasurable.aemeasurable
  have key (n : ℕ) : ∀ᵐ y ∂volume.restrict (ball x (R / 2)), ENNReal.ofReal (u y) ^ (2 : ℝ) ≤
      ENNReal.ofReal C * (2 * (I + ENNReal.ofReal (2 * (1 / (n + 1 : ℝ))) ^ (2 : ℝ))) := by
    set δ : ℝ := 1 / (n + 1 : ℝ) with hδ
    have hδ0 : 0 < δ := by positivity
    obtain ⟨G, g, g', hG, hg, hg', hg0, hgC, hg'0, hg'C, hGb⟩ := smooth_posPart hδ0
    have h1 := h (hu.comp_contDiff measure_ball_lt_top.ne hA.elliptic
      hA.aestronglyMeasurable_drift hA.drift_le hG hg hg' hg0 hgC hg'0 hg'C) hA hκ hδ0
      (ae_of_all _ fun y ↦ (hGb (u y)).1) hR
    filter_upwards [h1] with y hy
    have hle (z : EuclideanSpace ℝ (Fin d)) : ENNReal.ofReal (u z) ≤ ENNReal.ofReal (G (u z)) :=
      ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans (hGb (u z)).2.1)
    refine ((ENNReal.rpow_le_rpow (hle y) zero_le_two).trans hy).trans (mul_le_mul' le_rfl ?_)
    calc ⨍⁻ y in ball x R, ENNReal.ofReal (G (u y)) ^ (2 : ℝ) ∂volume
        ≤ ⨍⁻ y in ball x R, 2 * (ENNReal.ofReal (u y) ^ (2 : ℝ) +
            ENNReal.ofReal (2 * δ) ^ (2 : ℝ)) ∂volume := by
          refine laverage_mono_ae (.of_forall fun z ↦ ?_)
          have h2 : ENNReal.ofReal (G (u z)) ≤ ENNReal.ofReal (u z) + ENNReal.ofReal (2 * δ) := by
            refine (ENNReal.ofReal_le_ofReal (hGb (u z)).2.2).trans ?_
            rw [ENNReal.ofReal_add (le_max_right _ _) (by positivity), ENNReal.ofReal_max,
              ENNReal.ofReal_zero, max_eq_left (by simp)]
          refine (ENNReal.rpow_le_rpow h2 zero_le_two).trans
            ((ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ one_le_two).trans_eq ?_)
          norm_num [show (2 : ℝ) - 1 = 1 by norm_num]
      _ = _ := by
          rw [setLAverage_eq, lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
            lintegral_add_right _ measurable_const, setLIntegral_const, hI, setLAverage_eq,
            mul_div_assoc, ENNReal.add_div, ENNReal.mul_div_cancel_right hV0 hVt]
  filter_upwards [ae_all_iff.2 key] with y hy
  have hlim : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal C * (2 * (I + ENNReal.ofReal (2 * δ) ^ (2 : ℝ))))
      (𝓝 0) (𝓝 (ENNReal.ofReal (C * 2) * I)) :=
    ((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp
      ((ENNReal.continuous_const_mul ENNReal.ofNat_ne_top).comp (continuous_const.add
        (ENNReal.continuous_rpow_const.comp (ENNReal.continuous_ofReal.comp
          (continuous_const_mul 2)))))).tendsto' _ _
            (by simp [ENNReal.ofReal_mul hC.le, mul_assoc, I])
  exact ge_of_tendsto' (hlim.comp tendsto_one_div_add_atTop_nhds_zero_nat) hy

/-- **The local maximum principle, by Moser's iteration**: if `u` is a subsolution in `B_R(x)` and
`0 < ε < 2`, then `u ≤ C (⨍_{B_R} u₊^ε)^{1/ε}` almost everywhere on `B_{R/2}(x)`. -/
theorem exists_ae_le_rpow_of_isWeakSubsolution (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam κ : ℝ)
    {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A : EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
      {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {u : EuclideanSpace ℝ (Fin d) → ℝ}
      {B R : ℝ} {x : EuclideanSpace ℝ (Fin d)},
      IsWeakSubsolution ⟨ball x R, isOpen_ball⟩ A b 0 0 u →
      IsEllipticWithDrift ⟨ball x R, isOpen_ball⟩ lam Lam B A b → B * R ≤ κ → 0 < R →
      ∀ᵐ y ∂volume.restrict (ball x (R / 2)),
        u y ≤ C * ((⨍⁻ y' in ball x R, ENNReal.ofReal (max (u y') 0 ^ ε) ∂volume) ^
          (1 / ε)).toReal := by
  obtain ⟨C₁, hC₁, h⟩ := exists_ae_rpow_two_le d hlam Lam κ
  obtain ⟨C, hC, hsmall⟩ := exists_ae_le_rpow_of_forall_lintegral_le d (p := 2) (C₀ := √C₁) hε hε2
    (Real.sqrt_pos.2 hC₁)
  refine ⟨C, hC, fun {A b u B R x} hu hA hκ hR ↦ ?_⟩
  have hfin : ∫⁻ y in ball x R, ENNReal.ofReal (max (u y) 0 ^ (2 : ℝ)) ≠ ⊤ := by
    simp only [Real.rpow_two]
    exact hu.1.memLp.pos_part.integrable_sq.lintegral_lt_top.ne
  have h2 := hsmall 0 le_rfl x R hR u hfin fun s t a hst htR ha hI ↦ ?_
  · simpa only [add_zero] using h2
  have hδ : 0 < t - s := sub_pos.2 hst
  have hV := volume_real_ball_pos d
  refine ae_restrict_of_forall_ball measurableSet_ball fun z hz ↦
    ⟨(t - s) / 2, by positivity, ?_⟩
  have hsub : ball z (t - s) ⊆ ball x t := ball_subset_ball' (by linarith [mem_ball.1 hz])
  have hle : (⟨ball z (t - s), isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin d))) ≤
    ⟨ball x R, isOpen_ball⟩ := hsub.trans (ball_subset_ball htR)
  refine (h (hu.mono hle) (hA.mono hle) ((mul_le_mul_of_nonneg_left
    (radius_le_of_ball_subset hR hle) hA.bound_nonneg).trans hκ) hδ).mono fun y hy ↦ ?_
  have h4 : ⨍⁻ y in ball z (t - s), ENNReal.ofReal (u y) ^ (2 : ℝ) ≤ ENNReal.ofReal
      (a / ((t - s) ^ (d : ℕ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))) := by
    rw [setLAverage_eq, volume_ball_eq z hδ, ENNReal.ofReal_div_of_pos (by positivity)]
    refine ENNReal.div_le_div_right ((lintegral_mono_set hsub).trans ?_) _
    simpa only [← ENNReal.ofReal_rpow_of_nonneg (le_max_right _ _) zero_le_two, ENNReal.ofReal_max,
      ENNReal.ofReal_zero, max_eq_left zero_le] using hI
  have h5 := le_sqrt_mul_toReal_of_ofReal_rpow_two_le hC₁.le ENNReal.ofReal_ne_top
    (hy.trans (mul_le_mul' le_rfl h4))
  rwa [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (by positivity), ← add_zero (_ ^ _)] at h5

end Moser

end EllipticRegularity

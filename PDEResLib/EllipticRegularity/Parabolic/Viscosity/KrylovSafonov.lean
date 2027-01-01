import PDEResLib.EllipticRegularity.Foundations.Mechanisms.Iteration
import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.Regularity.Holder
import PDEResLib.EllipticRegularity.Parabolic.Viscosity.LocalMax

/-!
# The Krylov–Safonov estimates for parabolic viscosity solutions

Let `u` satisfy `𝓜⁻(D²u) − ∂ₜu ≤ f` and `𝓜⁺(D²u) − ∂ₜu ≥ f` in the viscosity sense.

## Main results

* `exists_le_mul_add_of_isParabolicPucci`: the **Harnack inequality** for `u ≥ 0`. The values in an
  earlier cylinder are bounded by the values in a later cylinder.
* `exists_oscillation_le_of_isParabolicPucci`: the oscillation decays by a fixed factor in a smaller
  cylinder with the same top.
* `exists_holder_of_isParabolicPucci`: the **interior Hölder estimate** for the parabolic distance.

## References

* N. V. Krylov, M. V. Safonov, *A property of the solutions of parabolic equations with measurable
  coefficients*, Mathematics of the USSR-Izvestiya 16 (1981), 151–164.
* L. Wang, *On the regularity theory of fully nonlinear parabolic equations: I*, Comm. Pure Appl.
  Math. 45 (1992), 27–76.
-/

open MeasureTheory Metric Filter Topology Set
open scoped ENNReal

noncomputable section

namespace EllipticRegularity.Parabolic

variable {d : ℕ}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

variable {lam Lam : ℝ}

/-- **The Harnack inequality** for nonnegative solutions of the Pucci inequalities. -/
theorem exists_le_mul_add_of_isParabolicPucci (hd : 0 < d) (hl : 0 < lam) (hlL : lam ≤ Lam) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ κ ≤ 1 / 4 ∧ ∀ (u f : ℝ × (𝔼 d) → ℝ) (e : ℝ) (z₀ : ℝ × 𝔼 d) (r : ℝ),
      0 < r → 0 ≤ e → IsNonnegSuper lam Lam (cylinder z₀ r) u f e →
      IsParabolicPucciSub lam Lam f (cylinder z₀ r) u →
      ∀ z ∈ Icc (z₀.1 - 37 / 4 * (κ * r) ^ 2) (z₀.1 - 9 * (κ * r) ^ 2) ×ˢ
        closedBall z₀.2 (κ * r / 2),
      ∀ w ∈ Icc (z₀.1 - (κ * r) ^ 2) z₀.1 ×ˢ closedBall z₀.2 (κ * r),
        u z ≤ C * (u w + r ^ (d / (d + 1) : ℝ) * e) := by
  obtain ⟨p, C₁, κ, hp, hC₁, hκ, hκ4, hweak⟩ := exists_setLAverage_rpow_le (d := d) hd hl hlL
  obtain ⟨C₂, hC₂, hmax⟩ := exists_le_of_isParabolicPucciSub (d := d) hd hl hlL hp
  refine ⟨C₂ * (4 ^ (1 / p) * C₁ + 1), κ, by positivity, hκ, hκ4,
    fun u f e z₀ r hr he hu hsub z hz w hw ↦ ?_⟩
  have hκr : 0 < κ * r := by positivity
  have hκr4 : κ * r ≤ 1 / 4 * r := by gcongr
  have hκr2 : 0 < (κ * r) ^ 2 := by positivity
  have hκr3 : (κ * r) ^ 2 ≤ r ^ 2 / 16 := by nlinarith
  set A : Set (ℝ × 𝔼 d) :=
    Ioc (z₀.1 - 13 * (κ * r) ^ 2) (z₀.1 - 9 * (κ * r) ^ 2) ×ˢ ball z₀.2 (κ * r) with hA
  set z₁ : ℝ × 𝔼 d := (z₀.1 - 9 * (κ * r) ^ 2, z₀.2) with hz₁
  set P : Set (ℝ × 𝔼 d) := Ioc (z₁.1 - (κ * r) ^ 2) z₁.1 ×ˢ ball z₁.2 (κ * r) with hP
  have hPA : P ⊆ A :=
    Set.prod_mono (Ioc_subset_Ioc (by simp only [hz₁]; linarith) le_rfl) subset_rfl
  have hAc : A ⊆ cylinder z₀ r :=
    Set.prod_mono (Ioc_subset_Ioc (by linarith) (by linarith)) (ball_subset_ball (by linarith))
  have hPc := hPA.trans hAc
  have huw : 0 ≤ u w := hu.nonneg w
    ⟨⟨by nlinarith [hw.1.1], hw.1.2⟩, closedBall_subset_ball (by linarith) hw.2⟩
  set X : ℝ := C₁ * (u w + r ^ (d / (d + 1) : ℝ) * e) with hX
  have hX0 : 0 ≤ X := by positivity
  have h1 := hweak u f e z₀ r hr he hu w hw
  have hvol : volume A = 4 * volume P := by
    rw [hA, hP, Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod, Real.volume_Ioc,
      Real.volume_Ioc, ← mul_assoc, ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
    congr 2
    simp only [hz₁]
    ring
  have hP0 : volume P ≠ 0 := by
    rw [hP, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]
    exact mul_ne_zero (ENNReal.ofReal_pos.2 (by linarith)).ne' (measure_ball_pos _ _ hκr).ne'
  have hPt : volume P ≠ ∞ := by
    rw [hP, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
  -- the average over the smaller earlier cylinder
  have h2 : ⨍⁻ q in P, ENNReal.ofReal (max (u q) 0 ^ p) ∂volume ≤
      ENNReal.ofReal ((4 ^ (1 / p) * X) ^ p) := by
    rw [Real.mul_rpow (by positivity) hX0, ← Real.rpow_mul (by norm_num),
      one_div_mul_cancel hp.ne', Real.rpow_one, ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_ofNat]
    rw [setLAverage_eq, hvol, ENNReal.div_le_iff (mul_ne_zero (by norm_num) hP0)
      (ENNReal.mul_ne_top (by norm_num) hPt)] at h1
    rw [setLAverage_eq, ENNReal.div_le_iff hP0 hPt]
    calc ∫⁻ q in P, ENNReal.ofReal (max (u q) 0 ^ p)
        = ∫⁻ q in P, ENNReal.ofReal (u q ^ p) :=
          setLIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_ball) fun q hq ↦ by
            simp only [max_eq_left (hu.nonneg q (hPc hq))]
      _ ≤ _ := (lintegral_mono_set hPA).trans h1
      _ = _ := by ring
  have h3 := hmax u f e (4 ^ (1 / p) * X) z₁ (κ * r) hκr he (by positivity) (hsub.mono hPc)
    (hu.continuousOn_rhs.mono hPc)
    ((eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hPc)).trans hu.norm_le) h2 z
    ⟨⟨by simp only [hz₁]; linarith [hz.1.1], hz.1.2⟩, hz.2⟩
  have h4 : (κ * r) ^ (d / (d + 1) : ℝ) ≤ r ^ (d / (d + 1) : ℝ) :=
    Real.rpow_le_rpow hκr.le (by linarith) (by positivity)
  refine h3.trans ?_
  rw [mul_assoc C₂]
  gcongr
  calc 4 ^ (1 / p) * X + (κ * r) ^ (d / (d + 1) : ℝ) * e
      ≤ 4 ^ (1 / p) * X + (u w + r ^ (d / (d + 1) : ℝ) * e) := by
        gcongr
        exact (mul_le_mul_of_nonneg_right h4 he).trans (le_add_of_nonneg_left huw)
    _ = _ := by rw [hX]; ring

/-- **The oscillation decays** by a fixed factor in the smaller cylinder with the same top. -/
theorem exists_oscillation_le_of_isParabolicPucci (hd : 0 < d) (hl : 0 < lam) (hlL : lam ≤ Lam) :
    ∃ η κ : ℝ, 0 < η ∧ η < 1 ∧ 0 < κ ∧ κ ≤ 1 / 4 ∧ ∀ (u f : ℝ × (𝔼 d) → ℝ) (e : ℝ) (z₀ : ℝ × 𝔼 d)
      (r a b : ℝ), 0 < r → 0 ≤ e → IsParabolicPucciSub lam Lam f (cylinder z₀ r) u →
      IsParabolicPucciSuper lam Lam f (cylinder z₀ r) u → ContinuousOn f (cylinder z₀ r) →
      eLpNorm f (d + 1 : ℕ) (volume.restrict (cylinder z₀ r)) ≤ ENNReal.ofReal e →
      (∀ z ∈ cylinder z₀ r, a ≤ u z ∧ u z ≤ b) →
      ∀ z ∈ cylinder z₀ (κ * r), ∀ w ∈ cylinder z₀ (κ * r),
        u z - u w ≤ η * (b - a) + r ^ (d / (d + 1) : ℝ) * e := by
  obtain ⟨p, C, κ, hp, hC, hκ, hκ4, hweak⟩ := exists_setLAverage_rpow_le (d := d) hd hl hlL
  set c : ℝ := min (1 / 2) ((1 / 2) ^ (1 / p) / (2 * C)) with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 / 2 := min_le_left _ _
  refine ⟨1 - c, κ, by linarith, by linarith, hκ, hκ4,
    fun u f e z₀ r a b hr he hsub hsup hf hfe hab z hz w hw ↦ ?_⟩
  have hκr : 0 < κ * r := by positivity
  have hκr4 : κ * r ≤ 1 / 4 * r := by gcongr
  have hκr2 : 0 < (κ * r) ^ 2 := by positivity
  have hκr3 : (κ * r) ^ 2 ≤ r ^ 2 / 16 := by nlinarith
  have hcyl : cylinder z₀ (κ * r) ⊆ cylinder z₀ r :=
    Set.prod_mono (Ioc_subset_Ioc (by nlinarith) le_rfl) (ball_subset_ball (by linarith))
  have hcyl' : cylinder z₀ (κ * r) ⊆ Icc (z₀.1 - (κ * r) ^ 2) z₀.1 ×ˢ closedBall z₀.2 (κ * r) :=
    Set.prod_mono Ioc_subset_Icc_self ball_subset_closedBall
  have hz' := hab z (hcyl hz)
  have hw' := hab w (hcyl hw)
  set o : ℝ := b - a with ho
  have ho0 : 0 ≤ o := by linarith
  set K : ℝ := r ^ (d / (d + 1) : ℝ) * e with hK
  have hK0 : 0 ≤ K := by positivity
  have hw1 := IsParabolicPucciSub.isNonnegSuper (lam := lam) (Lam := Lam) (f := f) hsub hf hfe
    fun q hq ↦ (hab q hq).2
  have hw2 := IsParabolicPucciSuper.isNonnegSuper (lam := lam) (Lam := Lam) (f := f) hsup hf hfe
    fun q hq ↦ (hab q hq).1
  have h1 := hweak _ _ e z₀ r hr he hw1 z (hcyl' hz)
  have h2 := hweak _ _ e z₀ r hr he hw2 w (hcyl' hw)
  set A : Set (ℝ × 𝔼 d) :=
    Ioc (z₀.1 - 13 * (κ * r) ^ 2) (z₀.1 - 9 * (κ * r) ^ 2) ×ˢ ball z₀.2 (κ * r) with hA
  have hAc : A ⊆ cylinder z₀ r :=
    Set.prod_mono (Ioc_subset_Ioc (by linarith) (by linarith)) (ball_subset_ball (by linarith))
  have hAm : MeasurableSet A := measurableSet_Ioc.prod measurableSet_ball
  have hA0 : volume A ≠ 0 := by
    rw [hA, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]
    exact mul_ne_zero (ENNReal.ofReal_pos.2 (by linarith)).ne' (measure_ball_pos _ _ hκr).ne'
  have hAt : volume A ≠ ∞ := by
    rw [hA, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
  -- one of `b − u`, `u − a` is at least half of the oscillation at every point
  have h3 : ENNReal.ofReal ((o / 2) ^ p) ≤
      ENNReal.ofReal ((C * (b - u z + K)) ^ p) + ENNReal.ofReal ((C * (u w - a + K)) ^ p) := by
    refine le_trans ?_ (add_le_add h1 h2)
    have hm : AEMeasurable (fun q ↦ ENNReal.ofReal ((b - u q) ^ p)) (volume.restrict A) := by
      refine ContinuousOn.aemeasurable ?_ hAm
      exact ENNReal.continuous_ofReal.comp_continuousOn
        ((continuousOn_const.sub (hsub.1.mono hAc)).rpow_const fun _ _ ↦ Or.inr hp.le)
    rw [setLAverage_eq, setLAverage_eq, ← ENNReal.add_div, ← lintegral_add_left' hm,
      ENNReal.le_div_iff_mul_le (Or.inl hA0) (Or.inl hAt), ← setLIntegral_const]
    refine setLIntegral_mono' hAm fun q hq ↦ ?_
    have h4 := hab q (hAc hq)
    rcases le_or_gt (o / 2) (b - u q) with h | h
    · refine le_trans ?_ le_self_add
      gcongr
    · refine le_trans ?_ le_add_self
      have : o / 2 ≤ u q - a := by linarith
      gcongr
  have hbz : 0 ≤ C * (b - u z + K) := mul_nonneg hC.le (by linarith [hz'.2])
  have haw : 0 ≤ C * (u w - a + K) := mul_nonneg hC.le (by linarith [hw'.1])
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  have h4 : ∀ X : ℝ, 0 ≤ C * X → (o / 2) ^ p / 2 ≤ (C * X) ^ p → c * o ≤ X := fun X hX h ↦ by
    have h5 := Real.rpow_le_rpow (by positivity) h (by positivity : 0 ≤ 1 / p)
    rw [← Real.rpow_mul hX, mul_one_div_cancel hp.ne', Real.rpow_one, div_eq_mul_one_div,
      Real.mul_rpow (by positivity) (by norm_num), ← Real.rpow_mul (by positivity),
      mul_one_div_cancel hp.ne', Real.rpow_one] at h5
    calc c * o ≤ (1 / 2) ^ (1 / p) / (2 * C) * o := by
          gcongr
          exact min_le_right _ _
      _ = o / 2 * (1 / 2) ^ (1 / p) / C := by field_simp
      _ ≤ X := (div_le_iff₀' hC).2 h5
  rcases le_or_gt ((o / 2) ^ p / 2) ((C * (b - u z + K)) ^ p) with h | h
  · linarith [h4 _ hbz h, hw'.1]
  · linarith [h4 (u w - a + K) haw (by linarith), hz'.2]

/-- **The interior Hölder estimate** for solutions of the Pucci inequalities. -/
theorem exists_holder_of_isParabolicPucci (hd : 0 < d) (hl : 0 < lam) (hlL : lam ≤ Lam) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ (u f : ℝ × (𝔼 d) → ℝ) (e M : ℝ) (z₀ : ℝ × 𝔼 d) (R : ℝ), 0 < R →
      0 ≤ e → IsParabolicPucciSub lam Lam f (cylinder z₀ R) u →
      IsParabolicPucciSuper lam Lam f (cylinder z₀ R) u → ContinuousOn f (cylinder z₀ R) →
      eLpNorm f (d + 1 : ℕ) (volume.restrict (cylinder z₀ R)) ≤ ENNReal.ofReal e →
      (∀ z ∈ cylinder z₀ R, |u z| ≤ M) →
      ∀ z ∈ cylinder z₀ (R / 2), ∀ w ∈ cylinder z₀ (R / 2),
        |u z - u w| ≤ C * (parabolicDist z w / R) ^ α * (M + R ^ (d / (d + 1) : ℝ) * e) := by
  obtain ⟨η, κ, hη0, hη1, hκ, hκ4, hosc⟩ :=
    exists_oscillation_le_of_isParabolicPucci (d := d) hd hl hlL
  set γ : ℝ := d / (d + 1) with hγ
  have hγ0 : 0 < γ := by positivity
  obtain ⟨α, C, hα, hC, hiter⟩ := exists_sub_le_rpow_of_oscillation_decay hκ
    (by linarith : κ < 1) hη0.le hη1 hγ0
  refine ⟨α, 2 * (C + 1) * 4 ^ α, hα, by positivity,
    fun u f e M z₀ R hR he hsub hsup hf hfe hM ↦ ?_⟩
  have hM0 : 0 ≤ M :=
    (abs_nonneg _).trans (hM z₀ ⟨⟨by linarith [sq_pos_of_pos hR], le_rfl⟩, mem_ball_self hR⟩)
  have hN0 : 0 ≤ M + R ^ γ * e := by positivity
  -- it suffices to consider points in the order of time
  have key : ∀ z ∈ cylinder z₀ (R / 2), ∀ w ∈ cylinder z₀ (R / 2), w.1 ≤ z.1 →
      |u z - u w| ≤ 2 * (C + 1) * 4 ^ α * (parabolicDist z w / R) ^ α * (M + R ^ γ * e) := by
    intro z hz w hw hwz
    set δ := parabolicDist z w with hδ
    have hδ0 : 0 ≤ δ := parabolicDist_nonneg z w
    have hsmall : cylinder z₀ (R / 2) ⊆ cylinder z₀ R :=
      Set.prod_mono (Ioc_subset_Ioc (by nlinarith) le_rfl) (ball_subset_ball (by linarith))
    have hpow : 4 ^ α * (δ / R) ^ α = (4 * δ / R) ^ α := by
      rw [← Real.mul_rpow (by norm_num) (by positivity), mul_div_assoc]
    rw [mul_assoc (2 * (C + 1)), hpow]
    rcases hδ0.eq_or_lt with h0 | h0
    · rw [eq_of_parabolicDist_eq_zero h0.symm, sub_self, abs_zero]
      positivity
    rcases le_or_gt (R / 2) (2 * δ) with h | h
    · have h1 : 1 ≤ (4 * δ / R) ^ α := by
        refine Real.one_le_rpow ?_ hα.le
        rw [le_div_iff₀ hR]
        linarith
      have h2 := abs_le.1 (hM z (hsmall hz))
      have h3 := abs_le.1 (hM w (hsmall hw))
      calc |u z - u w| ≤ 2 * M := abs_le.2 ⟨by linarith, by linarith⟩
        _ ≤ 2 * (C + 1) * 1 * (M + R ^ γ * e) := by
            have : 0 ≤ R ^ γ * e := by positivity
            nlinarith
        _ ≤ _ := by gcongr
    · have hzR : cylinder z (R / 2) ⊆ cylinder z₀ R := by
        refine Set.prod_mono (Ioc_subset_Ioc ?_ hz.1.2) (ball_subset_ball' ?_)
        · nlinarith [hz.1.1]
        · linarith [mem_ball.1 hz.2]
      have hmono : ∀ s ∈ Ioc 0 (R / 2), cylinder z s ⊆ cylinder z₀ R := fun s hs ↦
        (Set.prod_mono (Ioc_subset_Ioc (by nlinarith [hs.1, hs.2]) le_rfl)
          (ball_subset_ball hs.2)).trans hzR
      have h1 := hiter u (cylinder z) (R / 2) e (2 * M) (by positivity) he
        (fun s hs t _ hst ↦ Set.prod_mono (Ioc_subset_Ioc (by nlinarith [hs.1]) le_rfl)
          (ball_subset_ball hst))
        (fun s hs ↦ ⟨z, mem_cylinder_self z hs.1⟩)
        (fun x hx y hy ↦ by
          linarith [(abs_le.1 (hM x (hzR hx))).2, (abs_le.1 (hM y (hzR hy))).1])
        (fun s hs a b hab x hx y hy ↦ by
          have := hosc u f e z s a b hs.1 he (hsub.mono (hmono s hs)) (hsup.mono (hmono s hs))
            (hf.mono (hmono s hs)) ((eLpNorm_mono_measure _ (Measure.restrict_mono_set _
              (hmono s hs))).trans hfe) hab x hx y hy
          rwa [mul_comm e])
        (2 * δ) ⟨by positivity, h.le⟩
      have hzδ : z ∈ cylinder z (2 * δ) := mem_cylinder_self z (by positivity)
      have hwδ : w ∈ cylinder z (2 * δ) := by
        have h2 := (abs_le.1 (abs_sub_le_sq_parabolicDist z w)).2
        have h3 : dist z.2 w.2 ≤ δ := le_max_right _ _
        refine ⟨⟨by nlinarith, hwz⟩, ?_⟩
        rw [mem_ball, dist_comm]
        linarith
      have h2 : |u z - u w| ≤ C * (2 * δ / (R / 2)) ^ α * (2 * M + e * (R / 2) ^ γ) :=
        abs_sub_le_iff.2 ⟨h1 z hzδ w hwδ, h1 w hwδ z hzδ⟩
      have h3 : (R / 2) ^ γ ≤ R ^ γ := Real.rpow_le_rpow (by positivity) (by linarith) hγ0.le
      rw [show 2 * δ / (R / 2) = 4 * δ / R by field_simp; norm_num] at h2
      refine h2.trans ?_
      have h4 : 0 ≤ (4 * δ / R) ^ α := by positivity
      have h5 : 2 * M + e * (R / 2) ^ γ ≤ 2 * (M + R ^ γ * e) := by
        have : e * (R / 2) ^ γ ≤ e * R ^ γ := by gcongr
        have : 0 ≤ R ^ γ * e := by positivity
        linarith
      calc C * (4 * δ / R) ^ α * (2 * M + e * (R / 2) ^ γ)
          ≤ (C + 1) * (4 * δ / R) ^ α * (2 * (M + R ^ γ * e)) := by
            gcongr
            linarith
        _ = _ := by ring
  intro z hz w hw
  rcases le_total w.1 z.1 with h | h
  · exact key z hz w hw h
  · rw [abs_sub_comm, parabolicDist_comm]
    exact key w hw z hz h

end EllipticRegularity.Parabolic

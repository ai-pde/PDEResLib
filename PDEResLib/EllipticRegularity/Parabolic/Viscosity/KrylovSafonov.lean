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
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = κ * r := ⟨_, rfl⟩
  have h1 := hweak u f e z₀ r hr he hu w hw
  rw [← hσ] at hz hw h1
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  have hσr : σ ≤ 1 / 4 * r := by rw [hσ]; gcongr
  have hσ2 : 0 < σ ^ 2 := by positivity
  have hσ3 : 16 * σ ^ 2 ≤ r ^ 2 := by nlinarith
  set A : Set (ℝ × 𝔼 d) := Ioc (z₀.1 - 13 * σ ^ 2) (z₀.1 - 9 * σ ^ 2) ×ˢ ball z₀.2 σ with hA
  set P : Set (ℝ × 𝔼 d) := Ioc (z₀.1 - 9 * σ ^ 2 - σ ^ 2) (z₀.1 - 9 * σ ^ 2) ×ˢ ball z₀.2 σ with hP
  have hPA : P ⊆ A := Set.prod_mono (Ioc_subset_Ioc_left (by linarith)) subset_rfl
  have hPc : P ⊆ cylinder z₀ r := hPA.trans
    (Set.prod_mono (Ioc_subset_Ioc (by linarith) (by linarith)) (ball_subset_ball (by linarith)))
  have huw : 0 ≤ u w := hu.nonneg w
    ⟨⟨by linarith [hw.1.1], hw.1.2⟩, closedBall_subset_ball (by linarith) hw.2⟩
  have hvol : volume A = 4 * volume P := by
    rw [hA, hP, Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod, Real.volume_Ioc,
      Real.volume_Ioc, ← mul_assoc, ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
    ring_nf
  have hP0 : volume P ≠ 0 := volume_Ioc_prod_ball_ne_zero (by linarith) hσ0 _
  have hPt : volume P ≠ ∞ := volume_Ioc_prod_ball_ne_top _ _ _ _
  -- the average over the smaller earlier cylinder
  have h2 : ⨍⁻ q in P, ENNReal.ofReal (max (u q) 0 ^ p) ∂volume ≤
      ENNReal.ofReal ((4 ^ (1 / p) * (C₁ * (u w + r ^ (d / (d + 1) : ℝ) * e))) ^ p) := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num),
      one_div_mul_cancel hp.ne', Real.rpow_one, ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_ofNat, setLAverage_eq, ENNReal.div_le_iff hP0 hPt,
      setLIntegral_congr_fun (g := fun q ↦ ENNReal.ofReal (u q ^ p))
        (measurableSet_Ioc.prod measurableSet_ball) fun q hq ↦ by
          simp only [max_eq_left (hu.nonneg q (hPc hq))]]
    rw [setLAverage_eq, hvol, ENNReal.div_le_iff (mul_ne_zero (by norm_num) hP0)
      (ENNReal.mul_ne_top (by norm_num) hPt)] at h1
    exact ((lintegral_mono_set hPA).trans h1).trans_eq (by ring)
  have h3 := hmax u f e _ (z₀.1 - 9 * σ ^ 2, z₀.2) σ hσ0 he (by positivity) (hsub.mono hPc)
    (hu.continuousOn_rhs.mono hPc)
    ((eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hPc)).trans hu.norm_le) h2 z
    ⟨⟨by linarith [hz.1.1], hz.1.2⟩, hz.2⟩
  have h4 : σ ^ (d / (d + 1) : ℝ) * e ≤ r ^ (d / (d + 1) : ℝ) * e := by
    gcongr
    linarith
  refine h3.trans ?_
  rw [mul_assoc C₂]
  gcongr
  linarith

/-- **One of two averages is large.** At every point one of `b − u`, `u − a` is at least
`(b − a)/2`, so the averages of their `p`-th powers add up to at least `((b − a)/2)^p`. -/
theorem rpow_half_le_setLAverage_add {X : Type*} [MeasurableSpace X] {μ : Measure X} {A : Set X}
    (hA : MeasurableSet A) (hA0 : μ A ≠ 0) (hAt : μ A ≠ ∞) {u : X → ℝ}
    (hu : AEMeasurable u (μ.restrict A)) {a b p : ℝ} (hab : a ≤ b) (hp : 0 ≤ p) :
    ENNReal.ofReal (((b - a) / 2) ^ p) ≤
      ⨍⁻ q in A, ENNReal.ofReal ((b - u q) ^ p) ∂μ +
        ⨍⁻ q in A, ENNReal.ofReal ((u q - a) ^ p) ∂μ := by
  have hm : AEMeasurable (fun q ↦ ENNReal.ofReal ((b - u q) ^ p)) (μ.restrict A) := by fun_prop
  rw [setLAverage_eq, setLAverage_eq, ← ENNReal.add_div, ← lintegral_add_left' hm,
    ENNReal.le_div_iff_mul_le (Or.inl hA0) (Or.inl hAt), ← setLIntegral_const]
  refine setLIntegral_mono' hA fun q hq ↦ ?_
  have h0 : 0 ≤ (b - a) / 2 := by linarith
  rcases le_or_gt ((b - a) / 2) (b - u q) with h | h
  · refine le_trans ?_ le_self_add
    gcongr
  · refine le_trans ?_ le_add_self
    gcongr
    linarith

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
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = min (1 / 2) ((1 / 2) ^ (1 / p) / (2 * C)) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hc1 : c ≤ 1 / 2 := hc.trans_le (min_le_left _ _)
  have hc2 : C * c ≤ (1 / 2) ^ (1 / p) / 2 := by
    refine (mul_le_mul_of_nonneg_left (hc.trans_le (min_le_right _ _)) hC.le).trans_eq ?_
    field_simp
  refine ⟨1 - c, κ, by linarith, by linarith, hκ, hκ4,
    fun u f e z₀ r a b hr he hsub hsup hf hfe hab z hz w hw ↦ ?_⟩
  have hw1 := IsParabolicPucciSub.isNonnegSuper hsub hf hfe fun q hq ↦ (hab q hq).2
  have hw2 := IsParabolicPucciSuper.isNonnegSuper hsup hf hfe fun q hq ↦ (hab q hq).1
  have hcyl : cylinder z₀ (κ * r) ⊆ Icc (z₀.1 - (κ * r) ^ 2) z₀.1 ×ˢ closedBall z₀.2 (κ * r) :=
    Set.prod_mono Ioc_subset_Icc_self ball_subset_closedBall
  have h1 := hweak _ _ e z₀ r hr he hw1 z (hcyl hz)
  have h2 := hweak _ _ e z₀ r hr he hw2 w (hcyl hw)
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = κ * r := ⟨_, rfl⟩
  rw [← hσ] at hz hw h1 h2
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  have hσr : σ ≤ 1 / 4 * r := by rw [hσ]; gcongr
  have hσ2 : 0 < σ ^ 2 := by positivity
  have hσ3 : 16 * σ ^ 2 ≤ r ^ 2 := by nlinarith
  have hz' := hab z (cylinder_subset_cylinder z₀ hσ0.le (by linarith) hz)
  have hw' := hab w (cylinder_subset_cylinder z₀ hσ0.le (by linarith) hw)
  have hK0 : 0 ≤ r ^ (d / (d + 1) : ℝ) * e := by positivity
  set A : Set (ℝ × 𝔼 d) := Ioc (z₀.1 - 13 * σ ^ 2) (z₀.1 - 9 * σ ^ 2) ×ˢ ball z₀.2 σ
  have hAc : A ⊆ cylinder z₀ r :=
    Set.prod_mono (Ioc_subset_Ioc (by linarith) (by linarith)) (ball_subset_ball (by linarith))
  have hAm : MeasurableSet A := measurableSet_Ioc.prod measurableSet_ball
  have hA0 : volume A ≠ 0 := volume_Ioc_prod_ball_ne_zero (by linarith) hσ0 _
  have hAt : volume A ≠ ∞ := volume_Ioc_prod_ball_ne_top _ _ _ _
  have ho0 : 0 ≤ b - a := by linarith
  have h3 := rpow_half_le_setLAverage_add hAm hA0 hAt ((hsub.1.mono hAc).aemeasurable hAm)
    (sub_nonneg.1 ho0) hp.le
  by_contra! hcon
  -- otherwise both averages are less than half of the `p`-th power of `(b - a) / 2`
  have h4 : ∀ X : ℝ, 0 ≤ X → X < c * (b - a) → (C * X) ^ p < ((b - a) / 2) ^ p / 2 :=
    fun X hX h ↦ by
      calc (C * X) ^ p < ((1 / 2) ^ (1 / p) * ((b - a) / 2)) ^ p := by
            refine Real.rpow_lt_rpow (by positivity) ?_ hp
            linarith [mul_lt_mul_of_pos_left h hC, mul_le_mul_of_nonneg_right hc2 ho0]
        _ = _ := by
            rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num),
              one_div_mul_cancel hp.ne', Real.rpow_one]
            ring
  have h5 := h4 (b - u z + r ^ (d / (d + 1) : ℝ) * e) (by linarith) (by linarith)
  have h6 := h4 (u w - a + r ^ (d / (d + 1) : ℝ) * e) (by linarith) (by linarith)
  have h7 := h3.trans (add_le_add h1 h2)
  rw [← ENNReal.ofReal_add (Real.rpow_nonneg (mul_nonneg hC.le (by linarith)) _)
      (Real.rpow_nonneg (mul_nonneg hC.le (by linarith)) _),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg
      (Real.rpow_nonneg (mul_nonneg hC.le (by linarith)) _)
      (Real.rpow_nonneg (mul_nonneg hC.le (by linarith)) _))] at h7
  linarith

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
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 hd
  obtain ⟨α, C, hα, hC, hiter⟩ := exists_abs_sub_le_rpow_of_oscillation_decay hκ
    (by linarith : κ < 1) hη0.le hη1 (by positivity : (0 : ℝ) < d / (d + 1))
  refine ⟨α, C * 2 ^ α, hα, by positivity, fun u f e M z₀ R hR he hsub hsup hf hfe hM ↦ ?_⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM z₀ (mem_cylinder_self z₀ hR))
  have hsmall := cylinder_subset_cylinder z₀ (by positivity : 0 ≤ R / 2) (by linarith : R / 2 ≤ R)
  -- it suffices to consider points in the order of time
  have key : ∀ z ∈ cylinder z₀ (R / 2), ∀ w ∈ cylinder z₀ (R / 2), w.1 ≤ z.1 →
      |u z - u w| ≤
        C * 2 ^ α * (parabolicDist z w / R) ^ α * (M + R ^ (d / (d + 1) : ℝ) * e) := by
    intro z hz w hw hwz
    have hδ0 := parabolicDist_nonneg z w
    have hzR : ∀ s ∈ Ioc 0 (R / 2), cylinder z s ⊆ cylinder z₀ R := fun s hs ↦
      (cylinder_subset_cylinder z hs.1.le hs.2).trans (Set.prod_mono
        (Ioc_subset_Ioc (by nlinarith [hz.1.1]) hz.1.2)
        (ball_subset_ball' (by linarith [mem_ball.1 hz.2])))
    have h1 := hiter u (cylinder z) (R / 2) e M (parabolicDist z w) z w (by positivity) he hδ0
      (fun s hs t _ hst ↦ cylinder_subset_cylinder z hs.1.le hst)
      (fun q hq ↦ hM q (hzR _ ⟨by positivity, le_rfl⟩ hq)) (hM w (hsmall hw))
      (fun s hs ↦ mem_cylinder_self z hs.1)
      (fun s hs h ↦ ⟨⟨by nlinarith [(abs_le.1 (abs_sub_le_sq_parabolicDist z w)).2], hwz⟩, by
        rw [mem_ball, dist_comm]
        exact (le_max_right _ _).trans_lt h⟩)
      fun s hs a b hab x hx y hy ↦ by
        rw [mul_comm e]
        exact hosc u f e z s a b hs.1 he (hsub.mono (hzR s hs)) (hsup.mono (hzR s hs))
          (hf.mono (hzR s hs)) ((eLpNorm_mono_measure _ (Measure.restrict_mono_set _
            (hzR s hs))).trans hfe) hab x hx y hy
    rw [div_div_eq_mul_div, mul_comm _ (2 : ℝ), mul_div_assoc,
      Real.mul_rpow two_pos.le (by positivity), ← mul_assoc] at h1
    refine h1.trans ?_
    rw [mul_comm e]
    gcongr
    linarith
  intro z hz w hw
  rcases le_total w.1 z.1 with h | h
  · exact key z hz w hw h
  · rw [abs_sub_comm, parabolicDist_comm]
    exact key w hw z hz h

end EllipticRegularity.Parabolic

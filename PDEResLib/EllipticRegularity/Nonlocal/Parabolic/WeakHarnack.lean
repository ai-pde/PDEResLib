import PDEResLib.EllipticRegularity.Nonlocal.Parabolic.ExpansionOfPositivity

/-!
# The weak Harnack inequality for the parabolic nonlocal equation

Let `u ≥ 0` in `I × B_R(x₀)` be a weak supersolution of `∂ₜu + L_{K(t)} u ≥ −N`. The *total mass*

  `M(v) = ∫ v₊(y) max(R, |y − x₀|)^{−d−2s} dy`
 contains the integral over the ball and the far mass. The weak Harnack inequality bounds the
integral of `M(u(τ))` over an initial interval of time by the values of `u` on `B_{R/2}(x₀)` at
later times, up to the far mass of `−u` and the right-hand side (`exists_weakHarnack`). It contains
the weak Harnack inequality with the exponent `1` and the bound of the tails of `u`.
 In the proof, expansion of positivity with the long-range gain is used at two points whose small
balls are disjoint. Each of the two sees the mass of `u` in the ball of the other one.

## References

* M. Felsinger, M. Kassmann, *Local regularity for parabolic nonlocal operators*, Comm. Partial
  Differential Equations 38 (2013).
-/

open MeasureTheory Metric Set Filter Topology PDEResLib
open scoped ENNReal NNReal Interval

noncomputable section

namespace EllipticRegularity

variable {d : ℕ} {s : ℝ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **The total mass** `∫ u₊(y) max(R, |y − x₀|)^{−d−2s} dy`. -/
def totalMass (s : ℝ) (x₀ : E) (R : ℝ) (u : E → ℝ) : ℝ :=
  ∫ y, max (u y) 0 * max R ‖y - x₀‖ ^ (-((d : ℝ) + 2 * s))

/-- The total mass is nonnegative. -/
theorem totalMass_nonneg {R : ℝ} (hR : 0 ≤ R) (s : ℝ) (x₀ : E) (u : E → ℝ) :
    0 ≤ totalMass s x₀ R u :=
  integral_nonneg fun _ ↦ mul_nonneg (le_max_right _ _)
    (Real.rpow_nonneg (hR.trans (le_max_left _ _)) _)

/-- The weight of the total mass is comparable to `(1 + |y|)^{−d−2s}`. -/
theorem exists_max_rpow_le (hs : 0 < s) (x₀ : E) {R : ℝ} (hR : 0 < R) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : E, max R ‖y - x₀‖ ^ (-((d : ℝ) + 2 * s)) ≤
      M * (1 + ‖y‖) ^ (-((d : ℝ) + 2 * s)) := by
  have hq : 0 < (d : ℝ) + 2 * s := by positivity
  refine ⟨(1 + (1 + ‖x₀‖) / R) ^ ((d : ℝ) + 2 * s), by positivity, fun y ↦ ?_⟩
  have hm : 0 < max R ‖y - x₀‖ := lt_max_of_lt_left hR
  have h1 : 1 + ‖y‖ ≤ (1 + (1 + ‖x₀‖) / R) * max R ‖y - x₀‖ := by
    have h2 : (1 + ‖x₀‖) / R * R ≤ (1 + ‖x₀‖) / R * max R ‖y - x₀‖ := by
      gcongr
      exact le_max_left _ _
    rw [div_mul_cancel₀ _ hR.ne'] at h2
    have h3 : ‖y‖ ≤ ‖x₀‖ + ‖y - x₀‖ := by
      simpa using norm_add_le x₀ (y - x₀)
    linarith [le_max_right R ‖y - x₀‖]
  rw [Real.rpow_neg hm.le, Real.rpow_neg (by positivity), ← div_eq_mul_inv, ← one_div,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← Real.mul_rpow (by positivity) hm.le]
  exact Real.rpow_le_rpow (by positivity) h1 hq.le

/-- The integrand of the total mass is integrable. -/
theorem IntegrableWeighted.integrable_totalMass (hs : 0 < s) {u : E → ℝ}
    (hu : IntegrableWeighted (2 * s) u) (x₀ : E) {R : ℝ} (hR : 0 < R) :
    Integrable fun y ↦ max (u y) 0 * max R ‖y - x₀‖ ^ (-((d : ℝ) + 2 * s)) := by
  obtain ⟨M, hM0, hM⟩ := exists_max_rpow_le (d := d) hs x₀ hR
  refine Integrable.mono' (hu.integrable.abs.const_mul M)
    ((hu.aestronglyMeasurable.sup aestronglyMeasurable_const).mul
      (by fun_prop : Measurable fun y : E ↦
        max R ‖y - x₀‖ ^ (-((d : ℝ) + 2 * s))).aestronglyMeasurable) (.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), abs_mul, abs_of_nonneg (by positivity :
    0 ≤ (1 + ‖y‖) ^ (-((d : ℝ) + 2 * s)))]
  calc max (u y) 0 * max R ‖y - x₀‖ ^ (-((d : ℝ) + 2 * s))
      ≤ |u y| * (M * (1 + ‖y‖) ^ (-((d : ℝ) + 2 * s))) := by
        gcongr
        exacts [max_le (le_abs_self _) (abs_nonneg _), hM y]
    _ = _ := by ring

/-- The total mass is integrable in time. -/
theorem HasParabolicEnergy.integrableOn_totalMass {I : Set ℝ} {Ω : Set E} {u : ℝ → E → ℝ}
    (hs : 0 < s) (h : HasParabolicEnergy s I Ω u) {a b : ℝ} (hab : Icc a b ⊆ I) (x₀ : E) {R : ℝ}
    (hR : 0 < R) : IntegrableOn (fun t ↦ totalMass s x₀ R (u t)) (Icc a b) := by
  obtain ⟨M, hM0, hM⟩ := exists_max_rpow_le (d := d) hs x₀ hR
  have hm : Measurable fun p : ℝ × E ↦
      max (u p.1 p.2) 0 * max R ‖p.2 - x₀‖ ^ (-((d : ℝ) + 2 * s)) :=
    (h.measurable.max measurable_const).mul (by fun_prop)
  refine (Integrable.mono' ((h.weighted a b hab).abs.const_mul M) hm.aestronglyMeasurable
    (.of_forall fun p ↦ ?_)).integral_prod_left
  rw [Real.norm_of_nonneg (by positivity), abs_mul, abs_of_nonneg (by positivity :
    0 ≤ (1 + ‖p.2‖) ^ (-((d : ℝ) + 2 * s)))]
  calc max (u p.1 p.2) 0 * max R ‖p.2 - x₀‖ ^ (-((d : ℝ) + 2 * s))
      ≤ |u p.1 p.2| * (M * (1 + ‖p.2‖) ^ (-((d : ℝ) + 2 * s))) := by
        gcongr
        exacts [max_le (le_abs_self _) (abs_nonneg _), hM p.2]
    _ = _ := by ring

/-- **Two disjoint balls see the total mass**: the total mass is bounded by the far masses with
respect to two disjoint balls with centres in `B_R(x₀)`. -/
theorem totalMass_le_add (hs : 0 < s) {u : E → ℝ} (hu : IntegrableWeighted (2 * s) u) {x₀ z z' : E}
    {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hz : dist z x₀ ≤ R) (hz' : dist z' x₀ ≤ R)
    (hzz : 2 * ρ ≤ dist z z') : totalMass s x₀ R u ≤
      2 ^ ((d : ℝ) + 2 * s) * (farMass s z ρ u + farMass s z' ρ u) := by
  have hq : 0 < (d : ℝ) + 2 * s := by positivity
  have key : ∀ c : E, dist c x₀ ≤ R → ∀ y ∉ ball c ρ, max R ‖y - x₀‖ ^ (-((d : ℝ) + 2 * s)) ≤
      2 ^ ((d : ℝ) + 2 * s) * ‖y - c‖ ^ (-((d : ℝ) + 2 * s)) := fun c hc y hy ↦ by
    have hm : 0 < max R ‖y - x₀‖ := lt_max_of_lt_left hR
    have hyc : 0 < ‖y - c‖ := by
      rw [← dist_eq_norm]
      exact hρ.trans_le (not_lt.1 hy)
    have h1 : 1 / 2 * ‖y - c‖ ≤ max R ‖y - x₀‖ := by
      have h2 := dist_triangle_right y c x₀
      rw [dist_eq_norm, dist_eq_norm y x₀] at h2
      linarith [le_max_left R ‖y - x₀‖, le_max_right R ‖y - x₀‖]
    have e : (2 : ℝ) ^ ((d : ℝ) + 2 * s) = (1 / 2) ^ (-((d : ℝ) + 2 * s)) := by
      rw [one_div, Real.inv_rpow two_pos.le, Real.rpow_neg two_pos.le, inv_inv]
    rw [e, ← Real.mul_rpow (by norm_num) hyc.le]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
  have hi := hu.integrable_totalMass hs x₀ hR
  have hi1 := hu.integrableOn_farMass hs z hρ
  have hi2 := hu.integrableOn_farMass hs z' hρ
  have hcov : (ball z ρ)ᶜ ∪ (ball z' ρ)ᶜ = univ := by
    rw [← compl_inter, (ball_disjoint_ball (by linarith)).inter_eq, compl_empty]
  have hpart : ∀ c : E, dist c x₀ ≤ R →
      IntegrableOn (fun y ↦ max (u y) 0 * ‖y - c‖ ^ (-((d : ℝ) + 2 * s))) (ball c ρ)ᶜ →
      ∫ y in (ball c ρ)ᶜ, max (u y) 0 * max R ‖y - x₀‖ ^ (-((d : ℝ) + 2 * s)) ≤
        2 ^ ((d : ℝ) + 2 * s) * farMass s c ρ u := fun c hc hic ↦ by
    rw [farMass, ← integral_const_mul]
    refine setIntegral_mono_on hi.integrableOn (hic.const_mul _) measurableSet_ball.compl
      fun y hy ↦ ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (key c hc y hy) (le_max_right _ _)
  calc totalMass s x₀ R u
      = ∫ y in (ball z ρ)ᶜ ∪ (ball z' ρ)ᶜ,
          max (u y) 0 * max R ‖y - x₀‖ ^ (-((d : ℝ) + 2 * s)) := by
        rw [hcov, setIntegral_univ, totalMass]
    _ ≤ (∫ y in (ball z ρ)ᶜ, max (u y) 0 * max R ‖y - x₀‖ ^ (-((d : ℝ) + 2 * s))) +
          ∫ y in (ball z' ρ)ᶜ, max (u y) 0 * max R ‖y - x₀‖ ^ (-((d : ℝ) + 2 * s)) := by
        rw [← integral_add_measure hi.integrableOn hi.integrableOn]
        exact integral_mono_measure (Measure.restrict_union_le _ _)
          (.of_forall fun y ↦ by positivity)
          (Integrable.add_measure hi.integrableOn hi.integrableOn)
    _ ≤ _ := by
        rw [mul_add]
        exact add_le_add (hpart z hz hi1) (hpart z' hz' hi2)

/-- **The far mass at another centre**: if `u ≤ 0` on `B_R(x₀)` and `|z − x₀| ≤ 3R/4`, the far mass
of `u` with respect to any ball with the centre `z` is at most `4^{d+2s}` times the far mass with
respect to `B_R(x₀)`. -/
theorem farMass_le_of_dist_le (hs : 0 < s) {u : E → ℝ} (hu : IntegrableWeighted (2 * s) u)
    {x₀ z : E} {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hz : dist z x₀ ≤ 3 / 4 * R)
    (h0 : ∀ᵐ y ∂volume.restrict (ball x₀ R), u y ≤ 0) :
    farMass s z ρ u ≤ 4 ^ ((d : ℝ) + 2 * s) * farMass s x₀ R u := by
  have hq : 0 < (d : ℝ) + 2 * s := by positivity
  have hi1 := (hu.integrableOn_farMass hs z hρ).integrable_indicator measurableSet_ball.compl
  have hi2 := ((hu.integrableOn_farMass hs x₀ hR).integrable_indicator
    measurableSet_ball.compl).const_mul (4 ^ ((d : ℝ) + 2 * s))
  rw [farMass, farMass, ← integral_indicator measurableSet_ball.compl,
    ← integral_indicator measurableSet_ball.compl, ← integral_const_mul]
  refine integral_mono_ae hi1 hi2 ?_
  filter_upwards [(ae_restrict_iff' measurableSet_ball).1 h0] with y hy
  have hn : 0 ≤ (ball x₀ R)ᶜ.indicator
      (fun y ↦ max (u y) 0 * ‖y - x₀‖ ^ (-((d : ℝ) + 2 * s))) y :=
    indicator_nonneg (fun y _ ↦ by positivity) y
  by_cases h1 : y ∈ ball z ρ
  · rw [indicator_of_notMem (not_not.2 h1)]
    positivity
  rw [indicator_of_mem (mem_compl h1)]
  by_cases h2 : y ∈ ball x₀ R
  · rw [max_eq_right (hy h2), zero_mul]
    positivity
  rw [indicator_of_mem (mem_compl h2), mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)
  have h3 : R ≤ ‖y - x₀‖ := by rw [← dist_eq_norm]; exact not_lt.1 h2
  have h4 : 1 / 4 * ‖y - x₀‖ ≤ ‖y - z‖ := by
    have h5 := dist_triangle y z x₀
    rw [dist_eq_norm, dist_eq_norm y z] at h5
    linarith
  have e : (4 : ℝ) ^ ((d : ℝ) + 2 * s) = (1 / 4) ^ (-((d : ℝ) + 2 * s)) := by
    rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
  have h5 : 0 < ‖y - x₀‖ := hR.trans_le h3
  rw [e, ← Real.mul_rpow (by norm_num) h5.le]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) h4 (by linarith)

/-- The gain at the centre `z`, with the errors in terms of the ball `B_R(x₀)`. -/
private theorem exists_farMass_le (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1) {lam Lam A : ℝ}
    (hlam : 0 < lam) (hA : 0 ≤ A) (hLam : 0 ≤ Lam) (R₀ : ℝ) {τ₀ S : ℝ} (hτ₀ : 0 < τ₀)
    (hS : τ₀ ≤ S) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ (K : ℝ → E → E → ℝ) (x₀ z : E) (t₀ R N : ℝ) (Ω : Set E) (u : ℝ → E → ℝ),
      IsParabolicNonlocalKernel s lam Lam A K → 0 < R → R ≤ R₀ → ball x₀ R ⊆ Ω → 0 ≤ N →
      dist z x₀ ≤ 3 / 4 * R →
      IsParabolicNonlocalSuper s (Icc t₀ (t₀ + R ^ (2 * s) * S)) Ω K (fun _ _ ↦ -N) u →
      (∀ t ∈ Icc t₀ (t₀ + R ^ (2 * s) * S), ∀ᵐ x ∂volume.restrict (ball x₀ R), 0 ≤ u t x) →
      ∀ t ∈ Icc (t₀ + R ^ (2 * s) * τ₀) (t₀ + R ^ (2 * s) * S),
        ∀ᵐ x ∂volume.restrict (ball z (R / 32)),
          θ * (∫ τ in t₀..t, farMass s z (R / 8) (u τ)) ≤ u t x +
            (Lam * 2 ^ ((d : ℝ) + 2 * s) * (4 ^ ((d : ℝ) + 2 * s) *
              ∫ τ in t₀..t, farMass s x₀ R fun y ↦ -u τ y) + N * (t - t₀)) := by
  have h8 : (0 : ℝ) < 8 ^ (2 * s) := by positivity
  obtain ⟨θ, hθ, -, h⟩ := exists_expansion_add_farMass (d := d) hd hs hs1 hlam hA hLam R₀
    (μ₀ := 1) one_pos le_rfl (mul_pos h8 hτ₀) (mul_le_mul_of_nonneg_left hS h8.le)
  refine ⟨θ * (lam * (3 / 2) ^ (-((d : ℝ) + 2 * s))), by positivity,
    fun K x₀ z t₀ R N Ω u hK hR hRR hΩ hN hz hu hu0 t ht ↦ ?_⟩
  have hscale : ∀ σ : ℝ, (R / 8) ^ (2 * s) * (8 ^ (2 * s) * σ) = R ^ (2 * s) * σ := fun σ ↦ by
    rw [Real.div_rpow hR.le (by norm_num)]
    field_simp
  have hzR : ball z (R / 8) ⊆ ball x₀ R := ball_subset_ball' (by linarith)
  have ht0 : t₀ ≤ t := (le_add_of_nonneg_right (by positivity)).trans ht.1
  have hI : Icc t₀ t ⊆ Icc t₀ (t₀ + R ^ (2 * s) * S) := Icc_subset_Icc_right ht.2
  have hmain := h K z t₀ (R / 8) 0 N Ω u hK (by positivity) (by linarith) (hzR.trans hΩ) hN
    (by rw [hscale]; exact hu)
    (by
      rw [hscale]
      exact fun τ hτ ↦ ae_restrict_of_ae_restrict_of_subset hzR (hu0 τ hτ)) le_rfl
    (by
      rw [ENNReal.ofReal_one, one_mul]
      refine measure_mono_ae ?_
      have h1 := (ae_restrict_iff' measurableSet_ball).1 (hu0 t₀ (hI (left_mem_Icc.2 ht0)))
      filter_upwards [h1] with y hy hyb
      exact ⟨hyb, hy (hzR (ball_subset_ball (by linarith) hyb))⟩) t
    (by rw [hscale, hscale]; exact ht)
  have hneg : ∫ τ in t₀..t, farMass s z (R / 8) (fun y ↦ -u τ y) ≤
      4 ^ ((d : ℝ) + 2 * s) * ∫ τ in t₀..t, farMass s x₀ R fun y ↦ -u τ y := by
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le ht0,
      intervalIntegral.integral_of_le ht0, ← integral_Icc_eq_integral_Ioc,
      ← integral_Icc_eq_integral_Ioc]
    refine integral_mono_ae (hu.1.neg.integrableOn_farMass hs hI z (by positivity))
      ((hu.1.neg.integrableOn_farMass hs hI x₀ hR).const_mul _) ?_
    filter_upwards [hu.1.neg.ae_integrableWeighted hI, ae_restrict_mem measurableSet_Icc]
      with τ h1 h2
    exact farMass_le_of_dist_le hs h1 hR (by positivity) hz
      ((hu0 τ (hI h2)).mono fun y hy ↦ neg_nonpos.2 hy)
  rw [show R / 8 / 4 = R / 32 by ring] at hmain
  filter_upwards [hmain] with x hx
  have h3 : Lam * 2 ^ ((d : ℝ) + 2 * s) * (∫ τ in t₀..t, farMass s z (R / 8) fun y ↦ -u τ y) ≤
      Lam * 2 ^ ((d : ℝ) + 2 * s) * (4 ^ ((d : ℝ) + 2 * s) *
        ∫ τ in t₀..t, farMass s x₀ R fun y ↦ -u τ y) := by gcongr
  rw [zero_add, ← mul_assoc] at hx
  linarith

/-- A lower bound on a small ball gives a lower bound of the far mass with respect to a disjoint
ball. -/
private theorem mul_le_farMass (hs : 0 < s) {v : E → ℝ} (hv : IntegrableWeighted (2 * s) v)
    {z z' : E} {R m : ℝ} (hR : 0 < R) (hzz : dist z' z = R / 4)
    (hm : ∀ᵐ y ∂volume.restrict (ball z' (R / 32)), m ≤ v y) :
    (volume (ball (0 : E) 1)).toReal * (1 / 32) ^ d * R ^ (-(2 * s)) * m ≤ farMass s z (R / 8) v :=
      by
  have hq : 0 < (d : ℝ) + 2 * s := by positivity
  rcases le_total m 0 with hm0 | hm0
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hm0).trans (farMass_nonneg _ _ _ _)
  have hsub : ball z' (R / 32) ⊆ (ball z (R / 8))ᶜ := fun y hy h1 ↦ by
    have := dist_triangle_left z' z y
    rw [mem_ball] at hy h1
    linarith
  have hi := hv.integrableOn_farMass hs z (by positivity : 0 < R / 8)
  have hvol : (volume (ball z' (R / 32))).toReal =
      (R / 32) ^ d * (volume (ball (0 : E) 1)).toReal := by
    rw [Measure.addHaar_ball_of_pos _ _ (by positivity), finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  calc (volume (ball (0 : E) 1)).toReal * (1 / 32) ^ d * R ^ (-(2 * s)) * m
      = ∫ _ in ball z' (R / 32), m * R ^ (-((d : ℝ) + 2 * s)) := by
        have e : R ^ (-((d : ℝ) + 2 * s)) * R ^ d = R ^ (-(2 * s)) := by
          rw [← Real.rpow_natCast R d, ← Real.rpow_add hR]
          ring_nf
        rw [setIntegral_const, smul_eq_mul, Measure.real, hvol, ← e, div_pow, div_pow, one_pow]
        ring
    _ ≤ ∫ y in ball z' (R / 32), max (v y) 0 * ‖y - z‖ ^ (-((d : ℝ) + 2 * s)) := by
        refine integral_mono_ae (integrableOn_const measure_ball_lt_top.ne)
          (hi.mono_set hsub) ?_
        filter_upwards [hm, ae_restrict_mem measurableSet_ball] with y h1 h2
        have h3 : 0 < ‖y - z‖ := by
          rw [← dist_eq_norm]
          exact (by positivity : 0 < R / 8).trans_le (not_lt.1 (hsub h2))
        have h4 : ‖y - z‖ ≤ R := by
          rw [← dist_eq_norm]
          have := dist_triangle y z' z
          rw [mem_ball] at h2
          linarith
        have h5 : R ^ (-((d : ℝ) + 2 * s)) ≤ ‖y - z‖ ^ (-((d : ℝ) + 2 * s)) :=
          Real.rpow_le_rpow_of_nonpos h3 h4 (by linarith)
        have h6 := h1.trans (le_max_left _ 0)
        gcongr
    _ ≤ farMass s z (R / 8) v :=
        setIntegral_mono_set hi (.of_forall fun y ↦ by positivity) (ae_of_all _ hsub)

/-- The combination of the estimates at the two centres. -/
private theorem weakHarnack_arithmetic {θ₁ θ₂ κ Q c M A A' J v e : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (hκ : 0 < κ) (hQ : 0 ≤ Q) (hc : 1 ≤ c) (hv : 0 ≤ v) (he : 0 ≤ e) (hM : M ≤ Q * (A + A'))
    (h1 : θ₁ * A - c * e ≤ v) (h2 : κ * (θ₁ * A' - c * e) ≤ J) (h3 : θ₂ * J ≤ v + c * e) :
    M ≤ Q / θ₁ * (2 + 1 / (θ₂ * κ)) * c * (v + e) := by
  have h4 : θ₁ * A' - c * e ≤ 1 / (θ₂ * κ) * (v + c * e) := by
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h2 hθ₂.le]
  have hve : v + c * e ≤ c * (v + e) := by nlinarith
  have h5 : 1 / (θ₂ * κ) * (v + c * e) ≤ 1 / (θ₂ * κ) * (c * (v + e)) := by gcongr
  have h6 : θ₁ * (A + A') ≤ (2 + 1 / (θ₂ * κ)) * (c * (v + e)) := by
    have : 0 ≤ c * e := by positivity
    nlinarith
  calc M ≤ Q * (A + A') := hM
    _ = Q / θ₁ * (θ₁ * (A + A')) := by field_simp
    _ ≤ Q / θ₁ * ((2 + 1 / (θ₂ * κ)) * (c * (v + e))) := by gcongr
    _ = _ := by ring

/-- **The weak Harnack inequality.** Let `u ≥ 0` in `[t₀, t₀ + S R^{2s}] × B_R(x₀)` be a
supersolution for `−N`. The integral of the total mass of `u` over `[t₀, t₀ + τ₁ R^{2s}]` is bounded
by a multiple of the values of `u` on `B_{R/2}(x₀)` after the time `t₀ + τ₂ R^{2s}`, up to the far
mass of `−u` and the right-hand side. -/
theorem exists_weakHarnack (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1) {lam Lam A : ℝ}
    (hlam : 0 < lam) (hA : 0 ≤ A) (hLam : 0 ≤ Lam) (R₀ : ℝ) {τ₁ τ₂ S : ℝ} (hτ₁ : 0 < τ₁)
    (hτ₂ : τ₁ < τ₂) (hS : τ₂ ≤ S) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : ℝ → E → E → ℝ) (x₀ : E) (t₀ R N : ℝ) (Ω : Set E) (u : ℝ → E → ℝ),
      IsParabolicNonlocalKernel s lam Lam A K → 0 < R → R ≤ R₀ → ball x₀ R ⊆ Ω → 0 ≤ N →
      IsParabolicNonlocalSuper s (Icc t₀ (t₀ + R ^ (2 * s) * S)) Ω K (fun _ _ ↦ -N) u →
      (∀ t ∈ Icc t₀ (t₀ + R ^ (2 * s) * S), ∀ᵐ x ∂volume.restrict (ball x₀ R), 0 ≤ u t x) →
      ∀ t ∈ Icc (t₀ + R ^ (2 * s) * τ₂) (t₀ + R ^ (2 * s) * S),
        ∀ᵐ x ∂volume.restrict (ball x₀ (R / 2)),
          ∫ τ in t₀..t₀ + R ^ (2 * s) * τ₁, totalMass s x₀ R (u τ) ≤
            C * (u t x + (∫ τ in t₀..t, farMass s x₀ R fun y ↦ -u τ y) + N * (t - t₀)) := by
  obtain ⟨θ₁, hθ₁, h1⟩ := exists_farMass_le (d := d) hd hs hs1 hlam hA hLam R₀ hτ₁
    (hτ₂.le.trans hS)
  obtain ⟨θ₂, hθ₂, h2⟩ := exists_farMass_le (d := d) hd hs hs1 hlam hA hLam R₀
    (τ₀ := τ₂ - τ₁) (S := S - τ₁) (by linarith) (by linarith)
  obtain ⟨C₂, hC₂⟩ : ∃ c, c = Lam * 2 ^ ((d : ℝ) + 2 * s) * 4 ^ ((d : ℝ) + 2 * s) := ⟨_, rfl⟩
  have hC₂0 : 0 ≤ C₂ := by rw [hC₂]; positivity
  obtain ⟨κ, hκ⟩ : ∃ c, c = (volume (ball (0 : E) 1)).toReal * (1 / 32) ^ d := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by
    have := ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
    rw [hκ]
    positivity
  obtain ⟨Q, hQ⟩ : ∃ c, c = (2 : ℝ) ^ ((d : ℝ) + 2 * s) := ⟨_, rfl⟩
  have hQ0 : 0 < Q := by rw [hQ]; positivity
  obtain ⟨κ', hκ'⟩ : ∃ c, c = (τ₂ - τ₁) * κ := ⟨_, rfl⟩
  have hκ'0 : 0 < κ' := by rw [hκ']; exact mul_pos (by linarith) hκ0
  refine ⟨Q / θ₁ * (2 + 1 / (θ₂ * κ')) * (C₂ + 1), by positivity,
    fun K x₀ t₀ R N Ω u hK hR hRR hΩ hN hu hu0 t ht ↦ ?_⟩
  have hl : 0 < R ^ (2 * s) := by positivity
  obtain ⟨tm, htm⟩ : ∃ c, c = t₀ + R ^ (2 * s) * τ₁ := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ c, c = t₀ + R ^ (2 * s) * S := ⟨_, rfl⟩
  have eT : tm + R ^ (2 * s) * (S - τ₁) = T := by rw [htm, hT]; ring
  have h0m : t₀ ≤ tm := by rw [htm]; exact le_add_of_nonneg_right (by positivity)
  have hmt : tm + R ^ (2 * s) * (τ₂ - τ₁) ≤ t := by rw [htm]; linarith [ht.1]
  have hmt' : tm ≤ t := (le_add_of_nonneg_right (mul_nonneg hl.le (by linarith))).trans hmt
  have htT : t ≤ T := by rw [hT]; exact ht.2
  rw [← hT] at hu hu0
  rw [← htm]
  -- integrability in time
  have hint : ∀ z ρ, 0 < ρ → ∀ a b, t₀ ≤ a → a ≤ b → b ≤ T →
      IntervalIntegrable (fun τ ↦ farMass s z ρ (u τ)) volume a b := fun z ρ hρ a b h3 h4 h5 ↦
    (intervalIntegrable_iff_integrableOn_Icc_of_le h4).2
      (hu.1.integrableOn_farMass hs (Icc_subset_Icc h3 h5) z hρ)
  have hint' : ∀ a b, t₀ ≤ a → a ≤ b → b ≤ T →
      IntervalIntegrable (fun τ ↦ farMass s x₀ R fun y ↦ -u τ y) volume a b := fun a b h3 h4 h5 ↦
    (intervalIntegrable_iff_integrableOn_Icc_of_le h4).2
      (hu.1.neg.integrableOn_farMass hs (Icc_subset_Icc h3 h5) x₀ hR)
  -- the errors
  obtain ⟨e, he⟩ : ∃ c, c = (∫ τ in t₀..t, farMass s x₀ R fun y ↦ -u τ y) + N * (t - t₀) :=
    ⟨_, rfl⟩
  have herr : ∀ a b, t₀ ≤ a → a ≤ b → b ≤ t → Lam * 2 ^ ((d : ℝ) + 2 * s) * (4 ^ ((d : ℝ) + 2 * s) *
      ∫ τ in a..b, farMass s x₀ R fun y ↦ -u τ y) + N * (b - a) ≤ (C₂ + 1) * e := by
    intro a b h3 h4 h5
    have h6 : ∫ τ in a..b, farMass s x₀ R (fun y ↦ -u τ y) ≤
        ∫ τ in t₀..t, farMass s x₀ R fun y ↦ -u τ y :=
      intervalIntegral.integral_mono_interval h3 h4 h5
        (.of_forall fun τ ↦ farMass_nonneg _ _ _ _) (hint' t₀ t le_rfl (h3.trans (h4.trans h5)) htT)
    have h7 : 0 ≤ ∫ τ in a..b, farMass s x₀ R fun y ↦ -u τ y :=
      intervalIntegral.integral_nonneg h4 fun τ _ ↦ farMass_nonneg _ _ _ _
    have h8 : N * (b - a) ≤ N * (t - t₀) := by gcongr
    have h9 : 0 ≤ N * (b - a) := mul_nonneg hN (by linarith)
    rw [← mul_assoc, ← hC₂, he]
    nlinarith [mul_le_mul_of_nonneg_left h6 hC₂0, mul_nonneg hC₂0 (h9.trans h8)]
  have he0 : 0 ≤ e := by
    rw [he]
    exact add_nonneg (intervalIntegral.integral_nonneg (h0m.trans hmt') fun τ _ ↦
      farMass_nonneg _ _ _ _) (mul_nonneg hN (by linarith))
  -- the first step at a point `z`
  have step1 : ∀ z, dist z x₀ ≤ 3 / 4 * R → ∀ τ ∈ Icc tm t,
      ∀ᵐ x ∂volume.restrict (ball z (R / 32)),
        θ₁ * (∫ σ in t₀..tm, farMass s z (R / 8) (u σ)) - (C₂ + 1) * e ≤ u τ x := by
    intro z hz τ hτ
    filter_upwards [h1 K x₀ z t₀ R N Ω u hK hR hRR hΩ hN hz (by rw [← hT]; exact hu)
      (by rw [← hT]; exact hu0) τ ⟨by rw [← htm]; exact hτ.1, by rw [← hT]; exact hτ.2.trans htT⟩]
      with x hx
    have h3 : ∫ σ in t₀..tm, farMass s z (R / 8) (u σ) ≤ ∫ σ in t₀..τ, farMass s z (R / 8) (u σ) :=
      intervalIntegral.integral_mono_interval le_rfl h0m hτ.1
        (.of_forall fun τ ↦ farMass_nonneg _ _ _ _)
        (hint z _ (by positivity) t₀ τ le_rfl (h0m.trans hτ.1) (hτ.2.trans htT))
    linarith [mul_le_mul_of_nonneg_left h3 hθ₁.le, herr t₀ τ le_rfl (h0m.trans hτ.1) hτ.2]
  -- the estimate in a small ball
  have hcov := ae_restrict_of_forall_ball (μ := volume) (S := ball x₀ (R / 2)) measurableSet_ball
    (P := fun x ↦ ∫ τ in t₀..tm, totalMass s x₀ R (u τ) ≤
      Q / θ₁ * (2 + 1 / (θ₂ * κ')) * (C₂ + 1) * (u t x + e)) fun z hz ↦
        ⟨R / 32, by positivity, ?_⟩
  · filter_upwards [hcov] with x hx
    rwa [he, ← add_assoc] at hx
  -- a second centre
  set z' : E := z + EuclideanSpace.single ⟨0, hd⟩ (R / 4) with hz'
  have hzz : dist z' z = R / 4 := by
    rw [hz', dist_eq_norm, add_sub_cancel_left, PiLp.norm_single,
      Real.norm_of_nonneg (by positivity)]
  have hzx : dist z x₀ < R / 2 := hz
  have hzx' : dist z' x₀ ≤ 3 / 4 * R := by linarith [dist_triangle z' z x₀]
  -- the mass is transported from `z'` to `z`
  have step2 : κ' * (θ₁ * (∫ σ in t₀..tm, farMass s z' (R / 8) (u σ)) - (C₂ + 1) * e) ≤
      ∫ τ in tm..t, farMass s z (R / 8) (u τ) := by
    set m := θ₁ * (∫ σ in t₀..tm, farMass s z' (R / 8) (u σ)) - (C₂ + 1) * e with hm
    rcases le_total m 0 with hm0 | hm0
    · exact (mul_nonpos_of_nonneg_of_nonpos hκ'0.le hm0).trans
        (intervalIntegral.integral_nonneg hmt' fun τ _ ↦ farMass_nonneg _ _ _ _)
    calc κ' * m = (R ^ (2 * s) * (τ₂ - τ₁)) * (κ * R ^ (-(2 * s)) * m) := by
          rw [hκ', Real.rpow_neg hR.le]
          field_simp
      _ ≤ (t - tm) * (κ * R ^ (-(2 * s)) * m) := by
          gcongr
          linarith
      _ = ∫ _ in tm..t, κ * R ^ (-(2 * s)) * m := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ ∫ τ in tm..t, farMass s z (R / 8) (u τ) := by
          rw [intervalIntegral.integral_of_le hmt', intervalIntegral.integral_of_le hmt',
            ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
          refine integral_mono_ae (integrable_const _)
            (hu.1.integrableOn_farMass hs (Icc_subset_Icc h0m htT) z (by positivity)) ?_
          filter_upwards [hu.1.ae_integrableWeighted (Icc_subset_Icc h0m htT),
            ae_restrict_mem measurableSet_Icc] with τ h3 h4
          rw [hκ]
          exact mul_le_farMass hs h3 hR hzz (step1 z' hzx' τ h4)
  have hu2 := hu.mono (Icc_subset_Icc_left h0m) (Subset.rfl (s := Ω))
  have hsub : ball z (R / 32) ⊆ ball x₀ R := ball_subset_ball' (by linarith)
  have hmass : ∫ τ in t₀..tm, totalMass s x₀ R (u τ) ≤
      Q * ((∫ τ in t₀..tm, farMass s z (R / 8) (u τ)) +
        ∫ τ in t₀..tm, farMass s z' (R / 8) (u τ)) := by
    have h0T : Icc t₀ tm ⊆ Icc t₀ T := Icc_subset_Icc_right (hmt'.trans htT)
    rw [← intervalIntegral.integral_add (hint z _ (by positivity) _ _ le_rfl h0m (hmt'.trans htT))
      (hint z' _ (by positivity) _ _ le_rfl h0m (hmt'.trans htT)),
      ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le h0m,
      intervalIntegral.integral_of_le h0m, ← integral_Icc_eq_integral_Ioc,
      ← integral_Icc_eq_integral_Ioc]
    refine integral_mono_ae (hu.1.integrableOn_totalMass hs h0T x₀ hR)
      (((hu.1.integrableOn_farMass hs h0T z (by positivity)).add
        (hu.1.integrableOn_farMass hs h0T z' (by positivity))).const_mul _) ?_
    filter_upwards [hu.1.ae_integrableWeighted h0T] with τ h3
    rw [hQ]
    exact totalMass_le_add hs h3 hR (by positivity) (by linarith) (by linarith)
      (by rw [dist_comm, hzz]; linarith)
  filter_upwards [step1 z (by linarith) t (right_mem_Icc.2 hmt'),
    h2 K x₀ z tm R N Ω u hK hR hRR hΩ hN (by linarith) (by rw [eT]; exact hu2)
      (by rw [eT]; exact fun τ hτ ↦ hu0 τ (Icc_subset_Icc_left h0m hτ)) t
      ⟨hmt, by rw [eT]; exact htT⟩,
    ae_restrict_of_ae_restrict_of_subset hsub (hu0 t ⟨h0m.trans hmt', htT⟩)] with x h3 h4 h5
  have h6 := h4.trans (add_le_add_right (herr tm t h0m hmt' le_rfl) (u t x))
  exact weakHarnack_arithmetic hθ₁ hθ₂ hκ'0 hQ0.le (by linarith) h5 he0 hmass h3 step2 h6

end EllipticRegularity

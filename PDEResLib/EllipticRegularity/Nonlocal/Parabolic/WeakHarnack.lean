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
  refine ⟨(1 + (1 + ‖x₀‖) / R) ^ ((d : ℝ) + 2 * s), by positivity, fun y ↦ ?_⟩
  refine rpow_neg_le_of_le_mul (by positivity) (lt_max_of_lt_left hR) (by positivity)
    (by positivity) ?_
  have h2 : (1 + ‖x₀‖) / R * R ≤ (1 + ‖x₀‖) / R * max R ‖y - x₀‖ := by
    gcongr
    exact le_max_left _ _
  rw [div_mul_cancel₀ _ hR.ne'] at h2
  have h3 : ‖y‖ ≤ ‖x₀‖ + ‖y - x₀‖ := by simpa using norm_add_le x₀ (y - x₀)
  linarith [le_max_right R ‖y - x₀‖]

/-- The integrand of the total mass is integrable. -/
theorem IntegrableWeighted.integrable_totalMass (hs : 0 < s) {u : E → ℝ}
    (hu : IntegrableWeighted (2 * s) u) (x₀ : E) {R : ℝ} (hR : 0 < R) :
    Integrable fun y ↦ max (u y) 0 * max R ‖y - x₀‖ ^ (-((d : ℝ) + 2 * s)) := by
  obtain ⟨M, hM0, hM⟩ := exists_max_rpow_le (d := d) hs x₀ hR
  refine Integrable.mono' (hu.integrable.abs.const_mul M)
    ((hu.aestronglyMeasurable.sup aestronglyMeasurable_const).mul
      (by fun_prop : Measurable fun y : E ↦
        max R ‖y - x₀‖ ^ (-((d : ℝ) + 2 * s))).aestronglyMeasurable) (.of_forall fun y ↦ ?_)
  exact norm_posPart_mul_le (by positivity) (by positivity) (hM y)

/-- The total mass is integrable in time. -/
theorem HasParabolicEnergy.integrableOn_totalMass {I : Set ℝ} {Ω : Set E} {u : ℝ → E → ℝ}
    (hs : 0 < s) (h : HasParabolicEnergy s I Ω u) {a b : ℝ} (hab : Icc a b ⊆ I) (x₀ : E) {R : ℝ}
    (hR : 0 < R) : IntegrableOn (fun t ↦ totalMass s x₀ R (u t)) (Icc a b) := by
  obtain ⟨M, hM0, hM⟩ := exists_max_rpow_le (d := d) hs x₀ hR
  have hm : Measurable fun p : ℝ × E ↦
      max (u p.1 p.2) 0 * max R ‖p.2 - x₀‖ ^ (-((d : ℝ) + 2 * s)) :=
    (h.measurable.max measurable_const).mul (by fun_prop)
  refine (Integrable.mono' ((h.weighted a b hab).abs.const_mul M) hm.aestronglyMeasurable
    (.of_forall fun p ↦ norm_posPart_mul_le (by positivity) (by positivity) (hM p.2)))
    |>.integral_prod_left

/-- The total mass is interval integrable in time. -/
theorem HasParabolicEnergy.intervalIntegrable_totalMass {I : Set ℝ} {Ω : Set E} {u : ℝ → E → ℝ}
    (hs : 0 < s) (h : HasParabolicEnergy s I Ω u) {a b : ℝ} (hab : a ≤ b) (hI : Icc a b ⊆ I)
    (x₀ : E) {R : ℝ} (hR : 0 < R) :
    IntervalIntegrable (fun t ↦ totalMass s x₀ R (u t)) volume a b :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 (h.integrableOn_totalMass hs hI x₀ hR)

/-- **Two disjoint balls see the total mass**: the total mass is bounded by the far masses with
respect to two disjoint balls with centres in `B_R(x₀)`. -/
theorem totalMass_le_add (hs : 0 < s) {u : E → ℝ} (hu : IntegrableWeighted (2 * s) u) {x₀ z z' : E}
    {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hz : dist z x₀ ≤ R) (hz' : dist z' x₀ ≤ R)
    (hzz : 2 * ρ ≤ dist z z') : totalMass s x₀ R u ≤
      2 ^ ((d : ℝ) + 2 * s) * (farMass s z ρ u + farMass s z' ρ u) := by
  have hi := hu.integrable_totalMass hs x₀ hR
  have key (c : E) (hc : dist c x₀ ≤ R) :
      ∫ y in (ball c ρ)ᶜ, max (u y) 0 * max R ‖y - x₀‖ ^ (-((d : ℝ) + 2 * s)) ≤
        2 ^ ((d : ℝ) + 2 * s) * farMass s c ρ u := by
    rw [farMass, ← integral_const_mul]
    refine setIntegral_mono_on hi.integrableOn ((hu.integrableOn_farMass hs c hρ).const_mul _)
      measurableSet_ball.compl fun y hy ↦ ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)
    rw [mem_compl_iff, mem_ball, not_lt, dist_eq_norm] at hy
    refine rpow_neg_le_of_le_mul (hρ.trans_le hy) (lt_max_of_lt_left hR) two_pos
      (by positivity) ?_
    have h2 := dist_triangle_right y c x₀
    rw [dist_eq_norm, dist_eq_norm y x₀] at h2
    linarith [le_max_left R ‖y - x₀‖, le_max_right R ‖y - x₀‖]
  have hsub : ball z ρ ⊆ (ball z' ρ)ᶜ := (ball_disjoint_ball (by linarith)).subset_compl_right
  rw [totalMass, ← integral_add_compl (s := ball z ρ) measurableSet_ball hi]
  linarith [key z hz, key z' hz', setIntegral_mono_set (hi.integrableOn (s := (ball z' ρ)ᶜ))
    (.of_forall fun y ↦ by positivity) (ae_of_all _ hsub)]

/-- **The far mass at another centre**: if `u ≤ 0` on `B_R(x₀)` and `|z − x₀| ≤ 3R/4`, the far mass
of `u` with respect to any ball with the centre `z` is at most `4^{d+2s}` times the far mass with
respect to `B_R(x₀)`. -/
theorem farMass_le_of_dist_le (hs : 0 < s) {u : E → ℝ} (hu : IntegrableWeighted (2 * s) u)
    {x₀ z : E} {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hz : dist z x₀ ≤ 3 / 4 * R)
    (h0 : ∀ᵐ y ∂volume.restrict (ball x₀ R), u y ≤ 0) :
    farMass s z ρ u ≤ 4 ^ ((d : ℝ) + 2 * s) * farMass s x₀ R u := by
  have hq : 0 < (d : ℝ) + 2 * s := by positivity
  have hi := (hu.integrableOn_farMass hs x₀ hR).const_mul (4 ^ ((d : ℝ) + 2 * s))
  rw [farMass, farMass, ← integral_const_mul, setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
    measurableSet_ball.compl.nullMeasurableSet (inter_subset_left (t := (ball x₀ R)ᶜ))
    (((ae_restrict_iff' measurableSet_ball).1 h0).mono fun y hy h1 ↦ by
      rw [max_eq_right (hy (by simpa [h1.1] using h1.2)), zero_mul])]
  refine (setIntegral_mono_on ((hu.integrableOn_farMass hs z hρ).mono_set inter_subset_left)
    (IntegrableOn.mono_set hi inter_subset_right)
    (measurableSet_ball.compl.inter measurableSet_ball.compl) fun y hy ↦ ?_).trans
      (setIntegral_mono_set hi (.of_forall fun y ↦ by positivity) (ae_of_all _ inter_subset_right))
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)
  have h3 : R ≤ ‖y - x₀‖ := by rw [← dist_eq_norm]; exact not_lt.1 hy.2
  have h4 : 0 < ‖y - z‖ := hρ.trans_le (by rw [← dist_eq_norm]; exact not_lt.1 hy.1)
  refine rpow_neg_le_of_le_mul (hR.trans_le h3) h4 four_pos hq.le ?_
  have h5 := dist_triangle y z x₀
  rw [dist_eq_norm, dist_eq_norm y z] at h5
  linarith

/-- The integral in time of the total mass in terms of the far masses for two disjoint balls. -/
private theorem HasParabolicEnergy.integral_totalMass_le_add (hs : 0 < s) {I : Set ℝ} {Ω : Set E}
    {u : ℝ → E → ℝ} (hu : HasParabolicEnergy s I Ω u) {a b : ℝ} (hab : a ≤ b) (hI : Icc a b ⊆ I)
    {x₀ z z' : E} {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hz : dist z x₀ ≤ R) (hz' : dist z' x₀ ≤ R)
    (hzz : 2 * ρ ≤ dist z z') : ∫ τ in a..b, totalMass s x₀ R (u τ) ≤
      2 ^ ((d : ℝ) + 2 * s) * ((∫ τ in a..b, farMass s z ρ (u τ)) +
        ∫ τ in a..b, farMass s z' ρ (u τ)) := by
  have i1 := hu.intervalIntegrable_farMass hs hab hI z hρ
  have i2 := hu.intervalIntegrable_farMass hs hab hI z' hρ
  rw [← intervalIntegral.integral_add i1 i2, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_ae_restrict hab
    (hu.intervalIntegrable_totalMass hs hab hI x₀ hR) ((i1.add i2).const_mul _) ?_
  filter_upwards [hu.ae_integrableWeighted hI] with τ hτ
  exact totalMass_le_add hs hτ hR hρ hz hz' hzz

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
            (Lam * 2 ^ ((d : ℝ) + 2 * s) * 4 ^ ((d : ℝ) + 2 * s) *
              (∫ τ in t₀..t, farMass s x₀ R fun y ↦ -u τ y) + N * (t - t₀)) := by
  have h8 : (0 : ℝ) < 8 ^ (2 * s) := by positivity
  obtain ⟨θ, hθ, -, h⟩ := exists_expansion_add_farMass (d := d) hd hs hs1 hlam hA hLam R₀
    (μ₀ := 1) one_pos le_rfl (mul_pos h8 hτ₀) (mul_le_mul_of_nonneg_left hS h8.le)
  refine ⟨θ * (lam * (3 / 2) ^ (-((d : ℝ) + 2 * s))), by positivity,
    fun K x₀ z t₀ R N Ω u hK hR hRR hΩ hN hz hu hu0 t ht ↦ ?_⟩
  have hscale (σ : ℝ) : (R / 8) ^ (2 * s) * (8 ^ (2 * s) * σ) = R ^ (2 * s) * σ := by
    rw [← mul_assoc, ← Real.mul_rpow (by positivity) (by norm_num), div_mul_cancel₀ _ (by norm_num)]
  have hzR : ball z (R / 8) ⊆ ball x₀ R := ball_subset_ball' (by linarith)
  have ht0 : t₀ ≤ t := (le_add_of_nonneg_right (by positivity)).trans ht.1
  have hI : Icc t₀ t ⊆ Icc t₀ (t₀ + R ^ (2 * s) * S) := Icc_subset_Icc_right ht.2
  have hmain := h K z t₀ (R / 8) 0 N Ω u hK (by positivity) (by linarith) (hzR.trans hΩ) hN
  simp only [hscale, show R / 8 / 4 = R / 32 by ring, ENNReal.ofReal_one, one_mul, zero_add]
    at hmain
  have hvol : volume (ball z (R / 8 / 2)) ≤ volume {y | y ∈ ball z (R / 8 / 2) ∧ 0 ≤ u t₀ y} := by
    refine measure_mono_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_ball).1 (hu0 t₀ (hI (left_mem_Icc.2 ht0)))]
      with y hy hyb
    exact ⟨hyb, hy (hzR (ball_subset_ball (by linarith) hyb))⟩
  have hneg : ∫ τ in t₀..t, farMass s z (R / 8) (fun y ↦ -u τ y) ≤
      4 ^ ((d : ℝ) + 2 * s) * ∫ τ in t₀..t, farMass s x₀ R fun y ↦ -u τ y := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_ae_restrict ht0
      (hu.1.neg.intervalIntegrable_farMass hs ht0 hI z (by positivity))
      ((hu.1.neg.intervalIntegrable_farMass hs ht0 hI x₀ hR).const_mul _) ?_
    filter_upwards [hu.1.neg.ae_integrableWeighted hI, ae_restrict_mem measurableSet_Icc]
      with τ h1 h2
    exact farMass_le_of_dist_le hs h1 hR (by positivity) hz
      ((hu0 τ (hI h2)).mono fun y hy ↦ neg_nonpos.2 hy)
  filter_upwards [hmain hu (fun τ hτ ↦ ae_restrict_of_ae_restrict_of_subset hzR (hu0 τ hτ)) le_rfl
    hvol t ht] with x hx
  linarith [mul_le_mul_of_nonneg_left hneg (by positivity : 0 ≤ Lam * 2 ^ ((d : ℝ) + 2 * s))]

/-- A lower bound on a small ball gives a lower bound of the far mass with respect to a disjoint
ball. -/
private theorem mul_le_farMass (hs : 0 < s) {v : E → ℝ} (hv : IntegrableWeighted (2 * s) v)
    {z z' : E} {R m : ℝ} (hR : 0 < R) (hzz : dist z' z = R / 4)
    (hm : ∀ᵐ y ∂volume.restrict (ball z' (R / 32)), m ≤ v y) :
    (volume (ball (0 : E) 1)).toReal * (1 / 32) ^ d * R ^ (-(2 * s)) * m ≤ farMass s z (R / 8) v :=
      by
  rcases le_total m 0 with hm0 | hm0
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hm0).trans (farMass_nonneg _ _ _ _)
  have hsub : ball z' (R / 32) ⊆ (ball z (R / 8))ᶜ := fun y hy h1 ↦ by
    have := dist_triangle_left z' z y
    rw [mem_ball] at hy h1
    linarith
  have hi := hv.integrableOn_farMass hs z (by positivity : 0 < R / 8)
  calc (volume (ball (0 : E) 1)).toReal * (1 / 32) ^ d * R ^ (-(2 * s)) * m
      = ∫ _ in ball z' (R / 32), m * R ^ (-((d : ℝ) + 2 * s)) := by
        rw [setIntegral_const, smul_eq_mul, measureReal_def, volume_ball_eq z' (by positivity),
          measureReal_def, ENNReal.toReal_ofReal (by positivity), neg_add, Real.rpow_add hR,
          Real.rpow_neg hR.le d, Real.rpow_natCast, div_pow, div_pow, one_pow]
        field_simp
    _ ≤ ∫ y in ball z' (R / 32), max (v y) 0 * ‖y - z‖ ^ (-((d : ℝ) + 2 * s)) := by
        refine integral_mono_ae (integrableOn_const measure_ball_lt_top.ne)
          (hi.mono_set hsub) ?_
        filter_upwards [hm, ae_restrict_mem measurableSet_ball] with y h1 h2
        have h3 : R / 8 ≤ dist y z := not_lt.1 (hsub h2)
        have h4 : dist y z ≤ R := by linarith [dist_triangle y z' z, mem_ball.1 h2]
        rw [← dist_eq_norm]
        exact mul_le_mul (h1.trans (le_max_left _ 0)) (Real.rpow_le_rpow_of_nonpos (by linarith) h4
          (neg_nonpos.2 (by positivity))) (by positivity) (le_max_right _ _)
    _ ≤ farMass s z (R / 8) v :=
        setIntegral_mono_set hi (.of_forall fun y ↦ by positivity) (ae_of_all _ hsub)

/-- A lower bound on a small ball during a time interval gives a lower bound of the integral in
time of the far mass with respect to a disjoint ball. -/
private theorem HasParabolicEnergy.mul_le_integral_farMass (hs : 0 < s) {I : Set ℝ} {Ω : Set E}
    {u : ℝ → E → ℝ} (hu : HasParabolicEnergy s I Ω u) {a b : ℝ} (hab : a ≤ b) (hI : Icc a b ⊆ I)
    {z z' : E} {R m : ℝ} (hR : 0 < R) (hzz : dist z' z = R / 4)
    (hm : ∀ τ ∈ Icc a b, ∀ᵐ y ∂volume.restrict (ball z' (R / 32)), m ≤ u τ y) :
    (b - a) * ((volume (ball (0 : E) 1)).toReal * (1 / 32) ^ d * R ^ (-(2 * s)) * m) ≤
      ∫ τ in a..b, farMass s z (R / 8) (u τ) := by
  rw [← smul_eq_mul, ← intervalIntegral.integral_const]
  refine intervalIntegral.integral_mono_ae_restrict hab intervalIntegrable_const
    (hu.intervalIntegrable_farMass hs hab hI z (by positivity)) ?_
  filter_upwards [hu.ae_integrableWeighted hI, ae_restrict_mem measurableSet_Icc] with τ h1 h2
  exact mul_le_farMass hs h1 hR hzz (hm τ h2)

/-- The errors on a part of a time interval are bounded by the errors on the whole interval. -/
private theorem mul_integral_add_mul_le {F : ℝ → ℝ} {C N a b t₀ t : ℝ} (hF : ∀ τ, 0 ≤ F τ)
    (hi : IntervalIntegrable F volume t₀ t) (hC : 0 ≤ C) (hN : 0 ≤ N) (ha : t₀ ≤ a) (hab : a ≤ b)
    (hb : b ≤ t) :
    C * (∫ τ in a..b, F τ) + N * (b - a) ≤ (C + 1) * ((∫ τ in t₀..t, F τ) + N * (t - t₀)) := by
  have h1 : ∫ τ in a..b, F τ ≤ ∫ τ in t₀..t, F τ :=
    intervalIntegral.integral_mono_interval ha hab hb (.of_forall hF) hi
  have h2 : 0 ≤ ∫ τ in t₀..t, F τ :=
    intervalIntegral.integral_nonneg (ha.trans (hab.trans hb)) fun τ _ ↦ hF τ
  have h3 : N * (b - a) ≤ N * (t - t₀) := by gcongr
  have h4 : 0 ≤ C * (N * (t - t₀)) := mul_nonneg hC (mul_nonneg hN (by linarith))
  linarith [mul_le_mul_of_nonneg_left h1 hC]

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
  set C₂ := Lam * 2 ^ ((d : ℝ) + 2 * s) * 4 ^ ((d : ℝ) + 2 * s)
  have hC₂0 : 0 ≤ C₂ := by positivity
  set κ := (volume (ball (0 : E) 1)).toReal * (1 / 32) ^ d
  have hκ0 : 0 < κ := mul_pos (ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne'
    measure_ball_lt_top.ne) (by positivity)
  set Q := (2 : ℝ) ^ ((d : ℝ) + 2 * s)
  have hQ0 : 0 < Q := by positivity
  have hκ'0 : 0 < (τ₂ - τ₁) * κ := mul_pos (by linarith) hκ0
  refine ⟨Q / θ₁ * (2 + 1 / (θ₂ * ((τ₂ - τ₁) * κ))) * (C₂ + 1), by positivity,
    fun K x₀ t₀ R N Ω u hK hR hRR hΩ hN hu hu0 t ht ↦ ?_⟩
  have hl : 0 < R ^ (2 * s) := by positivity
  set tm := t₀ + R ^ (2 * s) * τ₁ with htm
  set T := t₀ + R ^ (2 * s) * S with hT
  have eT : tm + R ^ (2 * s) * (S - τ₁) = T := by ring
  have h0m : t₀ ≤ tm := le_add_of_nonneg_right (by positivity)
  have hmt : tm + R ^ (2 * s) * (τ₂ - τ₁) ≤ t := by linarith [ht.1]
  have hmt' : tm ≤ t := (le_add_of_nonneg_right (mul_nonneg hl.le (by linarith))).trans hmt
  have htT : t ≤ T := ht.2
  simp only [add_assoc (u t _)]
  -- the errors
  set e := (∫ τ in t₀..t, farMass s x₀ R fun y ↦ -u τ y) + N * (t - t₀)
  have herr (a b : ℝ) (h3 : t₀ ≤ a) (h4 : a ≤ b) (h5 : b ≤ t) :
      C₂ * (∫ τ in a..b, farMass s x₀ R fun y ↦ -u τ y) + N * (b - a) ≤ (C₂ + 1) * e :=
    mul_integral_add_mul_le (fun τ ↦ farMass_nonneg _ _ _ _)
      (hu.1.neg.intervalIntegrable_farMass hs (h0m.trans hmt') (Icc_subset_Icc_right htT) x₀ hR)
      hC₂0 hN h3 h4 h5
  have he0 : 0 ≤ e := add_nonneg (intervalIntegral.integral_nonneg (h0m.trans hmt') fun τ _ ↦
    farMass_nonneg _ _ _ _) (mul_nonneg hN (by linarith))
  -- the first step at a point `z`
  have step1 : ∀ z, dist z x₀ ≤ 3 / 4 * R → ∀ τ ∈ Icc tm t,
      ∀ᵐ x ∂volume.restrict (ball z (R / 32)),
        θ₁ * (∫ σ in t₀..tm, farMass s z (R / 8) (u σ)) - (C₂ + 1) * e ≤ u τ x := by
    intro z hz τ hτ
    filter_upwards [h1 K x₀ z t₀ R N Ω u hK hR hRR hΩ hN hz hu hu0 τ ⟨hτ.1, hτ.2.trans htT⟩]
      with x hx
    have h3 : ∫ σ in t₀..tm, farMass s z (R / 8) (u σ) ≤ ∫ σ in t₀..τ, farMass s z (R / 8) (u σ) :=
      intervalIntegral.integral_mono_interval le_rfl h0m hτ.1
        (.of_forall fun τ ↦ farMass_nonneg _ _ _ _)
        (hu.1.intervalIntegrable_farMass hs (h0m.trans hτ.1)
          (Icc_subset_Icc_right (hτ.2.trans htT)) z (by positivity))
    linarith [mul_le_mul_of_nonneg_left h3 hθ₁.le, herr t₀ τ le_rfl (h0m.trans hτ.1) hτ.2]
  -- the estimate in a small ball
  refine ae_restrict_of_forall_ball measurableSet_ball fun z hz ↦ ⟨R / 32, by positivity, ?_⟩
  -- a second centre
  set z' : E := z + EuclideanSpace.single ⟨0, hd⟩ (R / 4) with hz'
  have hzz : dist z' z = R / 4 := by
    rw [hz', dist_eq_norm, add_sub_cancel_left, PiLp.norm_single,
      Real.norm_of_nonneg (by positivity)]
  have hzx : dist z x₀ < R / 2 := hz
  have hzx' : dist z' x₀ ≤ 3 / 4 * R := by linarith [dist_triangle z' z x₀]
  -- the mass is transported from `z'` to `z`
  have step2 : (τ₂ - τ₁) * κ *
      (θ₁ * (∫ σ in t₀..tm, farMass s z' (R / 8) (u σ)) - (C₂ + 1) * e) ≤
        ∫ τ in tm..t, farMass s z (R / 8) (u τ) := by
    set m := θ₁ * (∫ σ in t₀..tm, farMass s z' (R / 8) (u σ)) - (C₂ + 1) * e with hm
    rcases le_total m 0 with hm0 | hm0
    · exact (mul_nonpos_of_nonneg_of_nonpos hκ'0.le hm0).trans
        (intervalIntegral.integral_nonneg hmt' fun τ _ ↦ farMass_nonneg _ _ _ _)
    calc (τ₂ - τ₁) * κ * m = (R ^ (2 * s) * (τ₂ - τ₁)) * (κ * R ^ (-(2 * s)) * m) := by
          rw [Real.rpow_neg hR.le]
          field_simp
      _ ≤ (t - tm) * (κ * R ^ (-(2 * s)) * m) := by
          gcongr
          linarith
      _ ≤ ∫ τ in tm..t, farMass s z (R / 8) (u τ) :=
          hu.1.mul_le_integral_farMass hs hmt' (Icc_subset_Icc h0m htT) hR hzz (step1 z' hzx')
  have hu2 := hu.mono (Icc_subset_Icc_left h0m) (Subset.rfl (s := Ω))
  have hsub : ball z (R / 32) ⊆ ball x₀ R := ball_subset_ball' (by linarith)
  have hmass : ∫ τ in t₀..tm, totalMass s x₀ R (u τ) ≤
      Q * ((∫ τ in t₀..tm, farMass s z (R / 8) (u τ)) +
        ∫ τ in t₀..tm, farMass s z' (R / 8) (u τ)) :=
    hu.1.integral_totalMass_le_add hs h0m (Icc_subset_Icc_right (hmt'.trans htT)) hR
      (by positivity) (by linarith) (by linarith) (by rw [dist_comm, hzz]; linarith)
  filter_upwards [step1 z (by linarith) t (right_mem_Icc.2 hmt'),
    h2 K x₀ z tm R N Ω u hK hR hRR hΩ hN (by linarith) (by rw [eT]; exact hu2)
      (by rw [eT]; exact fun τ hτ ↦ hu0 τ (Icc_subset_Icc_left h0m hτ)) t
      ⟨hmt, by rw [eT]; exact htT⟩,
    ae_restrict_of_ae_restrict_of_subset hsub (hu0 t ⟨h0m.trans hmt', htT⟩)] with x h3 h4 h5
  exact weakHarnack_arithmetic hθ₁ hθ₂ hκ'0 hQ0.le (by linarith) h5 he0 hmass h3 step2
    (h4.trans (add_le_add_right (herr tm t h0m hmt' le_rfl) (u t x)))

end EllipticRegularity

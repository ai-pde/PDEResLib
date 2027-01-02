import PDEResLib.EllipticRegularity.Elliptic.Energy.Boundedness
import PDEResLib.EllipticRegularity.Kinetic.Equation.Scaling
import PDEResLib.EllipticRegularity.Kinetic.Equation.Truncation
import PDEResLib.EllipticRegularity.Kinetic.Regularity.Gain

/-!
# Local boundedness of kinetic subsolutions

The gain of integrability for the truncations `(f - k)₊`, Hölder's inequality and Chebyshev's
inequality give the recurrence of De Giorgi's iteration over the levels and the radii.

## Main results

* `exists_ae_le_of_isEllipticSub`: a subsolution is bounded above on the ball of half the radius,
  by the `L²` norm of its positive part and the bound of the source.

## References

* E. De Giorgi, *Sulla differenziabilità e l'analiticità delle estremali degli integrali multipli
  regolari*, Mem. Accad. Sci. Torino, 1957.
* F. Golse, C. Imbert, C. Mouhot, A. Vasseur, *Harnack inequality for kinetic Fokker–Planck
  equations with rough coefficients and application to the Landau equation*, Ann. Sc. Norm. Super.
  Pisa, 2019.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal ContDiff

noncomputable section

namespace EllipticRegularity.Kinetic

variable {d : ℕ}

/-- The `L²` norm of a truncation as the square root of an integral. -/
private theorem eLpNorm_two_max_sub {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hf : AEStronglyMeasurable f μ) (k : ℝ) : eLpNorm (fun x ↦ max (f x - k) 0) 2 μ =
      (∫⁻ x, ENNReal.ofReal (max (f x - k) 0 ^ (2 : ℝ)) ∂μ) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero (by simp) (by fun_prop)]
  simp [Real.eNorm_of_nonneg, ENNReal.ofReal_pow]

/-- **Hölder's inequality on a level set**: `‖(f - h)₊‖₂ ≤ ‖(f - h)₊‖_p |{f > h}|^{1/2 - 1/p}`. -/
private theorem eLpNorm_two_max_sub_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hf : AEStronglyMeasurable f μ) {p : ℝ} (hp : 2 < p) (h : ℝ) :
    eLpNorm (fun x ↦ max (f x - h) 0) 2 μ ≤
      eLpNorm (fun x ↦ max (f x - h) 0) (ENNReal.ofReal p) μ *
        μ {x | h < f x} ^ (1 / 2 - 1 / p) := by
  have hE : NullMeasurableSet {x | h < f x} μ :=
    nullMeasurableSet_lt aemeasurable_const hf.aemeasurable
  have hm : AEStronglyMeasurable (fun x ↦ max (f x - h) 0) μ := by fun_prop
  have e : {x | h < f x}.indicator (fun x ↦ max (f x - h) 0) = fun x ↦ max (f x - h) 0 :=
    indicator_eq_self.2 fun x hx ↦ by
      by_contra h0
      exact hx (max_eq_right (sub_nonpos.2 (not_lt.1 h0)))
  rw [← e, eLpNorm_indicator_eq_eLpNorm_restrict hE, e]
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (ENNReal.le_ofReal_iff_toReal_le (by simp)
    (by linarith) |>.2 (by simpa using hp.le)) hm.restrict).trans ?_
  rw [Measure.restrict_apply_univ, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofNat]
  gcongr
  exact Measure.restrict_le_self

/-- **Chebyshev's inequality on a level set**: `|{f > h}|^{1/2} ≤ (h - k)⁻¹ ‖(f - k)₊‖₂`. -/
private theorem measure_lt_rpow_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hf : AEStronglyMeasurable f μ) {k h : ℝ} (hkh : k < h) : μ {x | h < f x} ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (h - k)⁻¹ * eLpNorm (fun x ↦ max (f x - k) 0) 2 μ := by
  have h1 := measure_inter_lt_le (S := univ) (T := univ) (μ := μ) (by simpa using hf.aemeasurable)
    zero_le_two hkh Subset.rfl
  rw [univ_inter, Measure.restrict_univ] at h1
  refine (ENNReal.rpow_le_rpow h1 (by norm_num)).trans_eq ?_
  rw [Real.rpow_neg (sub_pos.2 hkh).le, ← Real.inv_rpow (sub_pos.2 hkh).le,
    ofReal_rpow_mul_rpow_one_div (inv_nonneg.2 (sub_pos.2 hkh).le) two_pos,
    eLpNorm_two_max_sub hf]

/-- The constants in the recurrence. -/
private theorem ofReal_gain_mul_eq {C R γ θ δ s s' : ℝ} (hC : 0 < C) (hR : 0 < R) (hs : s < s')
    (hδ : 0 < δ) (hθ : 0 ≤ θ) (a : ℝ≥0∞) : ENNReal.ofReal (C * (s' * R - s * R) ^ (-γ)) *
      (ENNReal.ofReal δ⁻¹ * a + ENNReal.ofReal δ⁻¹ * a) * (ENNReal.ofReal δ⁻¹ * a) ^ θ =
        ENNReal.ofReal (C * R ^ (-γ) * 2 * (s' - s) ^ (-γ) * δ ^ (-(1 + θ))) * a ^ (1 + θ) := by
  have hs' := sub_pos.2 hs
  have h (b : ℝ≥0∞) : b * b ^ θ = b ^ (1 + θ) := by
    rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one hθ, ENNReal.rpow_one]
  have h1 : C * R ^ (-γ) * 2 * (s' - s) ^ (-γ) * δ ^ (-(1 + θ)) =
      C * (s' * R - s * R) ^ (-γ) * 2 * δ⁻¹ ^ (1 + θ) := by
    rw [← sub_mul, Real.mul_rpow hs'.le hR.le, Real.inv_rpow hδ.le, Real.rpow_neg hδ.le]
    ring
  have h2 : 0 ≤ s' * R - s * R := by nlinarith
  rw [h1, ENNReal.ofReal_mul (p := _ * 2) (by positivity), ENNReal.ofReal_mul' zero_le_two,
    ENNReal.ofReal_ofNat,
    ← two_mul, ← mul_assoc, mul_assoc, h, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← mul_assoc]

/-- **The recurrence** between two levels and two radii. -/
private theorem exists_eLpNorm_max_sub_le (d : ℕ) {lam : ℝ} (hlam : 0 < lam) {Lam : ℝ}
    (hLam : 0 ≤ Lam) {R : ℝ} (hR : 0 < R) : ∃ C γ θ : ℝ, 0 < C ∧ 0 ≤ γ ∧ 0 < θ ∧
      ∀ (f : Phase d → ℝ) (H S : Phase d → EuclideanSpace ℝ (Fin d)) (A : ℝ), 0 ≤ A → A ≤ 1 →
      IsEllipticSub (ball 0 R) lam Lam f H S (fun _ ↦ A) → ∀ k h s s' : ℝ, k < h → h ≤ k + 1 →
      0 < s → s < s' → s' ≤ 1 →
      eLpNorm (fun z ↦ max (f z - h) 0) 2 (volume.restrict (ball 0 (s * R))) ≤
        ENNReal.ofReal (C * (s' - s) ^ (-γ) * (h - k) ^ (-(1 + θ))) *
          eLpNorm (fun z ↦ max (f z - k) 0) 2 (volume.restrict (ball 0 (s' * R))) ^ (1 + θ) := by
  obtain ⟨p, C, γ, hp, hC, hγ, hgain⟩ := exists_eLpNorm_le_of_isEllipticSub d hlam hLam R
  have hθ : 0 < 1 - 2 / p := sub_pos.2 ((div_lt_one (by linarith)).2 hp)
  refine ⟨C * R ^ (-γ) * 2, γ, 1 - 2 / p, by positivity, hγ, hθ,
    fun f H S A hA0 hA1 hs k h s s' hkh hk1 h0 hss hs1 ↦ ?_⟩
  have hsub : ball (0 : Phase d) (s' * R) ⊆ ball 0 R := ball_subset_ball (by nlinarith)
  have hρ : s * R < s' * R := by gcongr
  have hδ := sub_pos.2 hkh
  set μ := volume.restrict (ball (0 : Phase d) (s' * R))
  have mf : AEStronglyMeasurable f μ :=
    (hs.sub.aestronglyMeasurable isOpen_ball).mono_measure (Measure.restrict_mono hsub le_rfl)
  have hw := (hs.mono hsub).posPart_sub_const isOpen_ball hlam.le h
  have hE : NullMeasurableSet {z | h < f z} μ :=
    nullMeasurableSet_lt aemeasurable_const mf.aemeasurable
  set a := eLpNorm (fun z ↦ max (f z - k) 0) 2 μ
  set b := ENNReal.ofReal (h - k)⁻¹ * a
  have hm : μ {z | h < f z} ^ (1 / 2 : ℝ) ≤ b := measure_lt_rpow_le mf hkh
  have hb : a ≤ b := by
    refine le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 ?_)
    exact (one_le_inv₀ hδ).2 (by linarith)
  have hwb : eLpNorm (fun z ↦ max (f z - h) 0) 2 μ ≤ b := by
    refine (eLpNorm_mono_real (by fun_prop) fun z ↦ ?_).trans hb
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    gcongr
  have hGb : eLpNorm ({z | h < f z}.indicator fun _ ↦ A) 2 μ ≤ b := by
    refine (eLpNorm_indicator_const_le A 2 hE).trans (le_trans ?_ hm)
    rw [Real.eNorm_of_nonneg hA0]
    simpa using mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 hA1)
  have h1 := hgain (s * R) (s' * R) _ _ _ _ (by positivity) hρ (by nlinarith) hw
    (.of_forall fun z ↦ le_max_right _ _) fun z ↦ indicator_nonneg (fun _ _ ↦ hA0) z
  have h2 : volume.restrict (ball (0 : Phase d) (s * R)) {z | h < f z} ^ (1 / 2 - 1 / p) ≤
      b ^ (1 - 2 / p) := by
    refine le_trans ?_ (ENNReal.rpow_le_rpow hm hθ.le)
    rw [← ENNReal.rpow_mul, show 1 / 2 * (1 - 2 / p) = 1 / 2 - 1 / p by ring]
    exact ENNReal.rpow_le_rpow (Measure.restrict_mono (ball_subset_ball hρ.le) le_rfl _)
      (by rw [show 1 / 2 - 1 / p = 1 / 2 * (1 - 2 / p) by ring]; positivity)
  refine ((eLpNorm_two_max_sub_le (mf.mono_measure (Measure.restrict_mono
    (ball_subset_ball hρ.le) le_rfl)) hp h).trans (mul_le_mul' (h1.trans
      (mul_le_mul_right (add_le_add hwb hGb) _)) h2)).trans_eq
        (ofReal_gain_mul_eq hC hR hss hδ hθ.le a)

/-- **Smallness implies boundedness**: subsolutions with small data are at most one. -/
private theorem exists_ae_le_one_of_isEllipticSub (d : ℕ) {lam : ℝ} (hlam : 0 < lam) {Lam : ℝ}
    (hLam : 0 ≤ Lam) {R : ℝ} (hR : 0 < R) : ∃ δ : ℝ, 0 < δ ∧
      ∀ (f : Phase d → ℝ) (H S : Phase d → EuclideanSpace ℝ (Fin d)) (A : ℝ), 0 ≤ A → A ≤ 1 →
      IsEllipticSub (ball 0 R) lam Lam f H S (fun _ ↦ A) →
      eLpNorm (fun z ↦ max (f z) 0) 2 (volume.restrict (ball 0 R)) ≤ ENNReal.ofReal δ →
      ∀ᵐ z ∂volume.restrict (ball 0 (R / 2)), f z ≤ 1 := by
  obtain ⟨C, γ, θ, hC, hγ, hθ, hrec⟩ := exists_eLpNorm_max_sub_le d hlam hLam hR
  obtain ⟨C', hC', hlev⟩ := exists_ae_le_of_level_radius.{0} (p := 2) (q := 1 / 2) hC hγ
    (add_pos one_pos hθ) hθ two_pos one_half_pos
  have he : 0 < θ / (1 + θ) := by positivity
  refine ⟨C'⁻¹ ^ (θ / (1 + θ))⁻¹, by positivity, fun f H S A hA hA1 h hf ↦ ?_⟩
  have mf := h.sub.aestronglyMeasurable isOpen_ball
  have hnorm (k s : ℝ) (hs : s ≤ 1) := eLpNorm_two_max_sub (mf.mono_measure
    (Measure.restrict_mono (ball_subset_ball (x := 0) (mul_le_of_le_one_left hR.le hs)) le_rfl)) k
  have h0 := hnorm 0 1 le_rfl
  simp only [one_mul, sub_zero] at h0
  have h1 := hlev (Q := fun s ↦ ball (0 : Phase d) (s * R)) (k₀ := 0) (d := 1) (μ := volume)
    (u := f) (fun s _ s' _ hs ↦ ball_subset_ball (by gcongr))
    (mf.aemeasurable.mono_measure (Measure.restrict_mono (ball_subset_ball (by linarith)) le_rfl))
    one_pos ?_ (fun k h' s s' _ hkh hh hs hss hs1 ↦ ?_) ?_
  · rwa [zero_add, one_div_mul_eq_div] at h1
  · simp only [one_mul, sub_zero]
    exact fun h2 ↦ (hf.trans_lt ENNReal.ofReal_lt_top).ne (by
      rw [h0, h2, ENNReal.top_rpow_of_pos one_half_pos])
  · rw [← hnorm k s' hs1, ← hnorm h' s (by linarith)]
    exact hrec _ _ _ _ hA hA1 h k h' s s' hkh (by linarith) (by linarith) hss hs1
  · simp only [one_mul, sub_zero]
    rw [← h0, ← le_div_iff₀' hC', one_div]
    refine (Real.rpow_le_rpow ENNReal.toReal_nonneg (ENNReal.toReal_le_of_le_ofReal (by positivity)
      hf) he.le).trans_eq (Real.rpow_inv_rpow (by positivity) he.ne')

/-- **Local boundedness** of subsolutions, by the iteration over levels and radii. -/
theorem exists_ae_le_of_isEllipticSub (d : ℕ) {lam : ℝ} (hlam : 0 < lam) {Lam : ℝ} (hLam : 0 ≤ Lam)
    {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Phase d → ℝ) (H S : Phase d → EuclideanSpace ℝ (Fin d)) (A : ℝ),
      0 ≤ A → IsEllipticSub (ball 0 R) lam Lam f H S (fun _ ↦ A) →
      MemLp (fun z ↦ max (f z) 0) 2 (volume.restrict (ball 0 R)) →
      ∀ᵐ z ∂volume.restrict (ball 0 (R / 2)),
        f z ≤ C * ((eLpNorm (fun z ↦ max (f z) 0) 2 (volume.restrict (ball 0 R))).toReal + A) := by
  obtain ⟨δ, hδ, hone⟩ := exists_ae_le_one_of_isEllipticSub d hlam hLam hR
  refine ⟨1 + δ⁻¹, by positivity, fun f H S A hA h hf ↦ ?_⟩
  set n := (eLpNorm (fun z ↦ max (f z) 0) 2 (volume.restrict (ball 0 R))).toReal
  have hn : 0 ≤ n := ENNReal.toReal_nonneg
  rcases (add_nonneg hn hA).eq_or_lt with h0 | h0
  · have h1 := ((ENNReal.toReal_eq_zero_iff _).1 (by linarith : n = 0)).resolve_right
      hf.eLpNorm_ne_top
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (half_le_self hR.le))
      ((eLpNorm_eq_zero_iff two_ne_zero).1 h1)] with z hz
    rw [← h0, mul_zero]
    exact max_eq_right_iff.1 hz
  have hN : 0 < (1 + δ⁻¹) * (n + A) := by positivity
  set N := (1 + δ⁻¹) * (n + A)
  have hnN : δ⁻¹ * n ≤ N := by nlinarith [inv_pos.2 hδ, mul_nonneg (inv_pos.2 hδ).le hA]
  have hAN : A ≤ N := by nlinarith [inv_pos.2 hδ, mul_nonneg (inv_pos.2 hδ).le h0.le]
  have hg := h.const_mul_add (inv_nonneg.2 hN.le) 0
  simp only [add_zero] at hg
  have e : (fun z ↦ max (N⁻¹ * f z) 0) = N⁻¹ • fun z ↦ max (f z) 0 := by
    ext z
    simp [mul_max_of_nonneg _ _ (inv_nonneg.2 hN.le)]
  refine (hone _ _ _ _ (by positivity) ((inv_mul_le_one₀ hN).2 hAN) hg ?_).mono
    fun z ↦ (inv_mul_le_one₀ hN).1
  rw [e, eLpNorm_const_smul, Real.eNorm_of_nonneg (inv_nonneg.2 hN.le),
    ← ENNReal.ofReal_toReal hf.eLpNorm_ne_top, ← ENNReal.ofReal_mul (inv_nonneg.2 hN.le)]
  exact ENNReal.ofReal_le_ofReal ((inv_mul_le_iff₀ hN).2 (by rwa [inv_mul_le_iff₀' hδ] at hnN))

end EllipticRegularity.Kinetic

import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.AngularKernel.AngularMoments
import PDEResearchLib.Toolkit.MeasureTheory.Integrals.RadialIntegrals

/-! # The angular order of the modified kernel in AMSY (3.11) -/

open MeasureTheory Set PDEResLib
open scoped ENNReal NNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

variable {d : ℕ}

/-- If `0 < q` and `0 < x`, then `(∫⁻ t in Ioc 0 x, ENNReal.ofReal (t ^ (q - 1)))` equals the
nonnegative extended-real value of `x ^ q / q`. -/
private theorem lintegral_Ioc_rpow_of_pos {q x : ℝ} (hq : 0 < q) (hx : 0 < x) :
    (∫⁻ t in Ioc 0 x, ENNReal.ofReal (t ^ (q - 1))) =
      ENNReal.ofReal (x ^ q / q) := by
  have hint := intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < q - 1)
    (a := 0) (b := x)
  rw [← ofReal_integral_eq_lintegral_ofReal hint.1
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        using Real.rpow_nonneg ht.1.le _),
    ← intervalIntegral.integral_of_le hx.le, integral_rpow (Or.inl (by linarith)),
    show q - 1 + 1 = q by ring, Real.zero_rpow hq.ne', sub_zero]

/-- Multiplying the angular density by a power strictly below its tail
exponent lowers the tail exponent by that power. The proof uses only the
integrated upper bound on the original angular kernel. -/
private theorem lintegral_weighted_tail_le {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    {q a x y : ℝ} (hq : 0 < q) (ha : q < a) (hx : 0 < x) (hxy : x ≤ y)
    {C : ℝ≥0} (ht : ∀ t ∈ Ioc 0 y, ∫⁻ θ in Ioc t y, g θ ≤ C * ENNReal.ofReal (t ^ (-a))) :
    (∫⁻ θ in Ioc x y, ENNReal.ofReal (θ ^ q) * g θ) ≤
      C * ENNReal.ofReal (1 + q / (a - q)) * ENNReal.ofReal (x ^ (q - a)) := by
  let ν := (volume.restrict (Ioc x y)).withDensity g
  have hform : (∫⁻ θ in Ioc x y, ENNReal.ofReal (θ ^ q) * g θ) =
      ∫⁻ θ, ENNReal.ofReal (id θ ^ q) ∂ν := by
    rw [lintegral_withDensity_eq_lintegral_mul _ hg (by fun_prop)]
    simp only [Pi.mul_apply, id, mul_comm]
  have hν₀ : 0 ≤ᵐ[ν] id := (withDensity_absolutelyContinuous _ _).ae_le
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ using (hx.trans hθ.1).le)
  let L (t : ℝ) := ENNReal.ofReal (x ^ (-a)) * ENNReal.ofReal (t ^ (q - 1))
  let R (t : ℝ) := ENNReal.ofReal (t ^ (q - a - 1))
  have hR : Measurable R := by unfold R; fun_prop
  have hL : Measurable L := by unfold L; fun_prop
  have hpoint (t : ℝ) (ht₀ : t ∈ Ioi (0 : ℝ)) :
      ν {θ | t < id θ} * ENNReal.ofReal (t ^ (q - 1)) ≤
        C * ((Ioc (0 : ℝ) x).indicator L t + (Ioi x).indicator R t) := by
    change 0 < t at ht₀
    change ν (Ioi t) * _ ≤ _
    change (volume.restrict (Ioc x y)).withDensity g (Ioi t) * _ ≤ _
    rw [withDensity_apply _ measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
    by_cases htx : t ≤ x
    · have he : Ioi t ∩ Ioc x y = Ioc x y := inter_eq_right.mpr
        (fun θ hθ => htx.trans_lt hθ.1)
      rw [he, indicator_of_mem (show t ∈ Ioc (0 : ℝ) x from ⟨ht₀, htx⟩),
        indicator_of_notMem (show t ∉ Ioi x from not_lt.mpr htx), add_zero]
      exact (mul_le_mul_left (ht x ⟨hx, hxy⟩) _).trans_eq (by simp [L, mul_assoc])
    · have hxt := lt_of_not_ge htx
      have he : Ioi t ∩ Ioc x y = Ioc t y := by
        ext θ
        simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
        exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hxt.trans h.1, h.2⟩⟩
      rw [he, indicator_of_notMem (fun hz => htx hz.2),
        indicator_of_mem (show t ∈ Ioi x from hxt), zero_add]
      by_cases hty : t ≤ y
      · refine (mul_le_mul_left (ht t ⟨ht₀, hty⟩) _).trans_eq ?_
        rw [mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht₀.le _),
          ← Real.rpow_add ht₀, show -a + (q - 1) = q - a - 1 by ring]
      · have he' : Ioc t y = ∅ := Ioc_eq_empty (fun h => hty h.le)
        simp [he']
  rw [hform, lintegral_rpow_eq_lintegral_meas_lt_mul ν hν₀ measurable_id.aemeasurable hq]
  refine (mul_le_mul_right (setLIntegral_mono' measurableSet_Ioi hpoint) _).trans ?_
  have hsplit :
      (∫⁻ t in Ioi (0 : ℝ), (Ioc (0 : ℝ) x).indicator L t + (Ioi x).indicator R t) =
        (∫⁻ t in Ioc (0 : ℝ) x, L t) + ∫⁻ t in Ioi x, R t := by
    rw [lintegral_add_left (hL.indicator measurableSet_Ioc),
      lintegral_indicator measurableSet_Ioc, lintegral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr Ioc_subset_Ioi_self, inter_eq_left.mpr (Ioi_subset_Ioi hx.le)]
  have hneg : q - a - 1 < -1 := by linarith
  have hRa : (∫⁻ t in Ioi x, R t) = ENNReal.ofReal (x ^ (q - a) / (a - q)) := by
    unfold R
    rw [lintegral_Ioi_rpow hneg hx]
    congr 1
    rw [show q - a - 1 + 1 = q - a by ring, show a - q = -(q - a) by ring, div_neg]
  have hLa : (∫⁻ t in Ioc (0 : ℝ) x, L t) = ENNReal.ofReal (x ^ (q - a) / q) := by
    unfold L
    rw [lintegral_const_mul _ (by fun_prop), lintegral_Ioc_rpow_of_pos hq hx,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hx.le _)]
    congr 1
    rw [← mul_div_assoc, ← Real.rpow_add hx]
    congr 2
    ring
  have hIR : Measurable (fun t => (Ioc (0 : ℝ) x).indicator L t + (Ioi x).indicator R t) :=
    (hL.indicator measurableSet_Ioc).add (hR.indicator measurableSet_Ioi)
  rw [lintegral_const_mul _ hIR, hsplit, hLa, hRa,
    ← ENNReal.ofReal_add (by positivity) (by positivity), mul_left_comm,
    ← ENNReal.ofReal_mul hq.le]
  rw [mul_assoc (C : ℝ≥0∞), ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 + q / (a - q))]
  apply le_of_eq
  congr 2
  field_simp [hq.ne']

/-- The kernel used in (3.10)–(3.12), with the amount of angular damping
kept as a parameter. -/
def commutatorKernel (K : CollisionKernel d) (γ q : ℝ) : CollisionKernel d where
  kin r := |r| ^ (2 + γ)
  ang t := Real.arccos t ^ q * K.ang t
  kin_nonneg _ := Real.rpow_nonneg (abs_nonneg _) _
  ang_nonneg t := mul_nonneg (Real.rpow_nonneg (Real.arccos_nonneg _) _) (K.ang_nonneg t)

/-- The angular order of the modified kernel is (s-q/2). -/
theorem exists_commutatorKernel_angularTailBound {K : CollisionKernel d} {s γ q : ℝ}
    {C : ℝ≥0} (h : HasAngularTailBound K s C) (hq : 0 < q) (hqs : q < 2 * s) :
    ∃ C' : ℝ≥0, HasAngularTailBound (commutatorKernel K γ q) (s - q / 2) C' := by
  let D : ℝ≥0 := ⟨1 + q / (2 * s - q), by positivity⟩
  refine ⟨C * D, ?_, ?_⟩
  · exact (Real.continuous_arccos.measurable.pow_const q).mul h.measurable_ang
  · intro x hx
    let g (θ : ℝ) := ENNReal.ofReal (Real.sin θ ^ (d - 2) * K.ang (Real.cos θ))
    have hg : Measurable g := ((Real.continuous_sin.measurable.pow_const _).mul
      (h.measurable_ang.comp Real.continuous_cos.measurable)).ennreal_ofReal
    calc
      _ = ∫⁻ θ in Ioc x Real.pi, ENNReal.ofReal (θ ^ q) * g θ := by
        refine setLIntegral_congr_fun measurableSet_Ioc fun θ hθ => ?_
        have hθ₀ := (hx.1.trans hθ.1).le
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hθ₀ _)]
        simp only [commutatorKernel, Real.arccos_cos hθ₀ hθ.2]
        congr 1
        ring
      _ ≤ C * ENNReal.ofReal (1 + q / (2 * s - q)) * ENNReal.ofReal (x ^ (q - 2 * s)) :=
        lintegral_weighted_tail_le hg hq hqs hx.1 hx.2 fun t ht => by
          simpa only [g, neg_mul] using h.lintegral_Ioc_le t ht
      _ = _ := by
        rw [show q - 2 * s = -2 * (s - q / 2) by ring]
        have hcast : (D : ℝ≥0∞) = ENNReal.ofReal (1 + q / (2 * s - q)) :=
          ENNReal.ofReal_coe_nnreal.symm
        rw [ENNReal.coe_mul, hcast]

/-- One admissible choice of the paper's angular splitting parameter is
(arepsilon=1-s). The modified kinetic power is (2+gamma) and its
angular order is strictly between zero and the original order when
(1/2 le s < 1). -/
theorem exists_commutatorKernel_parameters {K : CollisionKernel d} {s γ : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hfwd : IsForwardSupported K) (hs₀ : 1 / 2 ≤ s)
    (hs : s < 1) :
    let J := commutatorKernel K γ (1 - s)
    let t := (3 * s - 1) / 2
    ∃ B : ℝ≥0, HasAngularTailBound J t B ∧ IsForwardSupported J ∧ 0 < t ∧ t < s ∧
      (∀ r ≥ 0, J.kin r = r ^ (2 + γ)) := by
  intro J t
  obtain ⟨B, hB⟩ := exists_commutatorKernel_angularTailBound (γ := γ) h
    (q := 1 - s) (by linarith) (by linarith)
  have he : s - (1 - s) / 2 = t := by dsimp [t]; ring
  refine ⟨B, he ▸ hB, ?_, by dsimp [t]; linarith, by dsimp [t]; linarith, ?_⟩
  · intro θ hθ
    simp [J, commutatorKernel, hfwd θ hθ]
  · intro r hr
    simp [J, commutatorKernel, abs_of_nonneg hr]

end KineticTheory.Boltzmann.AMSY

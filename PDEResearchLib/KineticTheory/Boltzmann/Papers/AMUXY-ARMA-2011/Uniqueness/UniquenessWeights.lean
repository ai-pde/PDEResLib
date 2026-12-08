import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.WeightedSlices
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Velocity-weight allocation for Proposition 4.10 -/

open Filter MeasureTheory PDEResLib Set
open scoped ENNReal Topology

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA

local notation "V" => Vel 3

/-- The weighted velocity moments are monotone in their order. -/
theorem velocityEnergy_mono {a b : ℝ} (hab : a ≤ b) (f : V → ℝ) :
    weightedVelocityEnergy a f ≤ weightedVelocityEnergy b f :=
  lintegral_mono fun _ => ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (bracket_rpow_mono hab) (sq_nonneg _))

/-- The background derivative cost of the diagonal can stay below order m. -/
theorem exists_diagonal_order_of_background_order {s γ m : ℝ} (hs : 0 < s)
    (hγ : -3 < γ) (hβ : -(3 / 2 : ℝ) < γ + 2 * s)
    (hsm : s ≤ m) (hm : -(3 / 2 : ℝ) < γ + m) :
    ∃ d : ℝ, 0 < d ∧ d < s ∧ d < 3 / 4 ∧ 2 * d ≤ m ∧ -(3 / 2 : ℝ) < γ + 2 * d := by
  let a := (-(3 / 2 : ℝ) - γ) / 2
  obtain ⟨d, hd, hd'⟩ := exists_between
    (show max 0 a < min s (min (3 / 4) (m / 2)) from lt_min
      (max_lt hs (by dsimp [a]; linarith))
      (lt_min (max_lt (by norm_num) (by dsimp [a]; linarith))
        (max_lt (by linarith) (by dsimp [a]; linarith))))
  have hdm := (hd'.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  have hβd := (le_max_right 0 a).trans_lt hd
  dsimp [a] at hβd
  exact ⟨d, (le_max_left 0 a).trans_lt hd, hd'.trans_le (min_le_left _ _),
    (hd'.trans_le (min_le_right _ _)).trans_le (min_le_left _ _), by linarith, by linarith⟩

/-- The diagonal and the commutator can use independent auxiliary orders. -/
theorem exists_diagonal_commutator_orders {s γ : ℝ} (hs : 0 < s) (hs₁ : s < 1)
    (hγ : -3 < γ) (hβ : -(3 / 2 : ℝ) < γ + 2 * s) :
    (∃ d : ℝ, 0 < d ∧ d < s ∧ d < 3 / 4 ∧ -(3 / 2 : ℝ) < γ + 2 * d) ∧
    (∃ c : ℝ, max (2 * s - 1) 0 < c ∧ c < s ∧ -(3 / 2 : ℝ) < γ + 2 * c) := by
  let a := (-(3 / 2 : ℝ) - γ) / 2
  obtain ⟨d, hda, hds⟩ := exists_between (show max 0 a < min s (3 / 4) from
    lt_min (max_lt hs (by dsimp [a]; linarith))
      (max_lt (by norm_num) (by dsimp [a]; linarith)))
  obtain ⟨c, hca, hcs⟩ := exists_between (show max (max (2 * s - 1) 0) a < s from
    max_lt (max_lt (by linarith) hs) (by dsimp [a]; linarith))
  have hd := (le_max_right 0 a).trans_lt hda
  have hc := (le_max_right (max (2 * s - 1) 0) a).trans_lt hca
  dsimp [a] at hd hc
  exact ⟨⟨d, (le_max_left 0 a).trans_lt hda, hds.trans_le (min_le_left _ _),
    hds.trans_le (min_le_right _ _), by linarith⟩,
    ⟨c, (le_max_left _ a).trans_lt hca, hcs, by linarith⟩⟩

/-- The printed velocity moment permits the transport weight, the shift in B3 and
the full damping term. The shift is strictly smaller than one velocity order. -/
theorem exists_uniqueness_weights {s γ ℓ₀ : ℝ} (hs : 0 < s) (hs₁ : s < 1)
    (hγ : -3 < γ) (hδ : γ + 2 * s < 2)
    (hℓ₀ : 3 / 2 + max 1 (max (γ + 2 * s) 0) < ℓ₀) :
    ∃ ℓ α : ℝ, 1 / 2 < ℓ ∧ ℓ < 3 / 2 ∧ 3 / 2 < α ∧ 0 < α - ℓ ∧ α - ℓ < 1 ∧
      ℓ + 2 < ℓ₀ ∧ ℓ + max (γ + 2 * s) 0 < ℓ₀ ∧
      ℓ - γ / 2 + max (γ + 2 * s) 0 < ℓ₀ := by
  have hL : 5 / 2 < ℓ₀ := by
    have := le_max_left (1 : ℝ) (max (γ + 2 * s) 0)
    linarith
  have hI : (1 / 2 : ℝ) < min (3 / 2) (ℓ₀ - 2) := lt_min (by norm_num) (by linarith)
  obtain ⟨ℓ, hℓ, hℓ'⟩ := exists_between hI
  have hℓ₁ := hℓ'.trans_le (min_le_left _ _)
  have hℓ₂ := hℓ'.trans_le (min_le_right _ _)
  obtain ⟨α, hα, hα'⟩ := exists_between (show (3 / 2 : ℝ) < ℓ + 1 by linarith)
  have hq : max (γ + 2 * s) 0 - γ / 2 < 2 := by
    rcases le_or_gt (γ + 2 * s) 0 with hd | hd
    · rw [max_eq_right hd]
      linarith
    · rw [max_eq_left hd.le]
      linarith
  have hd : max (γ + 2 * s) 0 < 2 := max_lt hδ (by norm_num)
  exact ⟨ℓ, α, hℓ, hℓ₁, hα, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Transferring spatial decay to the first collision input costs the velocity
weight α minus ℓ on the weighted difference. -/
theorem spatialDecay_mul_norm_le_weightedDifference (α ℓ : ℝ) (hα : 0 ≤ α)
    (x v : V) (g : ℝ) :
    bracket x ^ (-α) * ‖g‖ ≤
      bracket v ^ (α - ℓ) * ‖phaseVelocityWeight α ℓ (x, v) * g‖ := by
  let z := WithLp.toLp 2 (x, v)
  have hz : bracket z ≤ bracket x * bracket v := by
    apply le_of_sq_le_sq _ (mul_nonneg (bracket_pos _).le (bracket_pos _).le)
    rw [mul_pow, bracket_sq, bracket_sq, bracket_sq]
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change 1 + (‖x‖ ^ 2 + ‖v‖ ^ 2) ≤ (1 + ‖x‖ ^ 2) * (1 + ‖v‖ ^ 2)
    nlinarith only [mul_nonneg (sq_nonneg ‖x‖) (sq_nonneg ‖v‖)]
  have ha := Real.rpow_le_rpow (bracket_pos z).le hz hα
  rw [Real.mul_rpow (bracket_pos x).le (bracket_pos v).le] at ha
  have h : bracket x ^ (-α) ≤ bracket v ^ α * bracket z ^ (-α) := by
    rw [Real.rpow_neg (bracket_pos x).le, Real.rpow_neg (bracket_pos z).le,
      ← div_eq_mul_inv, ← one_div,
      div_le_div_iff₀ (bracket_rpow_pos x α) (bracket_rpow_pos z α), one_mul, mul_comm]
    exact ha
  refine (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans_eq ?_
  rw [norm_mul, Real.norm_of_nonneg (phaseVelocityWeight_pos α ℓ _).le]
  change bracket v ^ α * bracket z ^ (-α) * ‖g‖ =
    bracket v ^ (α - ℓ) * (bracket v ^ ℓ * bracket z ^ (-α) * ‖g‖)
  rw [← mul_assoc, ← mul_assoc, ← Real.rpow_add (bracket_pos v), sub_add_cancel]

/-- The first input's transferred spatial factor in the velocity L² norm of B3. -/
theorem spatialDecay_mul_eLpNorm_le_weightedDifference (α ℓ : ℝ) (hα : 0 ≤ α)
    (x : V) (g : V → ℝ) :
    ENNReal.ofReal (bracket x ^ (-α)) * eLpNorm g 2 volume ≤
      eLpNorm (fun v => bracket v ^ (α - ℓ) * (phaseVelocityWeight α ℓ (x, v) * g v)) 2 volume := by
  rw [← Real.enorm_of_nonneg (bracket_rpow_nonneg _ _), ← eLpNorm_const_smul]
  apply eLpNorm_mono
  intro v
  simpa only [Pi.smul_apply, smul_eq_mul, norm_mul,
    Real.norm_of_nonneg (bracket_rpow_nonneg _ _)] using
      spatialDecay_mul_norm_le_weightedDifference α ℓ hα x v (g v)

/-- Any velocity moment of order less than one can be absorbed by the
quadratic damping with an arbitrarily small damping coefficient. -/
theorem exists_rpow_le_damping {p ε : ℝ} (hp : p < 1) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r → r ^ (2 * p) ≤ ε * r ^ 2 + C := by
  let q := max (2 * p) 0
  have hq₀ : 0 ≤ q := le_max_right _ _
  have hq₂ : q < 2 := max_lt (by linarith) (by norm_num)
  have hlim := tendsto_rpow_neg_atTop (show 0 < 2 - q by linarith)
  obtain ⟨R, hR⟩ := eventually_atTop.1 (hlim.eventually_lt_const hε)
  let R' := max 1 R
  refine ⟨R' ^ q, Real.rpow_nonneg ((zero_le_one : (0 : ℝ) ≤ 1).trans (le_max_left _ _)) _, ?_⟩
  intro r hr
  have hq : 2 * p ≤ q := le_max_left _ _
  refine (Real.rpow_le_rpow_of_exponent_le hr hq).trans ?_
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  by_cases hlarge : R' ≤ r
  · have he := (hR r ((le_max_right _ _).trans hlarge)).le
    have hsq := mul_le_mul_of_nonneg_right he (sq_nonneg r)
    rw [← Real.rpow_natCast, ← Real.rpow_add hr₀] at hsq
    norm_num only [Nat.cast_ofNat] at hsq
    rw [show -(2 - q) + 2 = q by ring, Real.rpow_two] at hsq
    exact hsq.trans (le_add_of_nonneg_right (Real.rpow_nonneg (zero_le_one.trans
      (le_max_left _ _)) _))
  · have hsmall := Real.rpow_le_rpow hr₀.le (le_of_not_ge hlarge) hq₀
    exact hsmall.trans (le_add_of_nonneg_left (mul_nonneg hε.le (sq_nonneg _)))

/-- The same absorption applies to the integrated velocity moments. -/
theorem exists_weightedVelocityEnergy_le_damping {p ε : ℝ} (hp : p < 1) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {g : V → ℝ}, Measurable g →
      weightedVelocityEnergy (2 * p) g ≤ ENNReal.ofReal ε * weightedVelocityEnergy 2 g +
        ENNReal.ofReal C * weightedVelocityEnergy 0 g := by
  obtain ⟨C, hC, h⟩ := exists_rpow_le_damping hp hε
  refine ⟨C, hC, ?_⟩
  intro g hg
  let e (w : ℝ) (v : V) := ENNReal.ofReal (bracket v ^ w * g v ^ 2)
  have hm (w : ℝ) : Measurable (e w) :=
    ((continuous_bracket_rpow w).measurable.mul (hg.pow_const 2)).ennreal_ofReal
  calc
    _ ≤ ∫⁻ v, ENNReal.ofReal ε * e 2 v + ENNReal.ofReal C * e 0 v := by
      refine lintegral_mono fun v => ?_
      simp only [e, ← ENNReal.ofReal_mul hε.le, ← ENNReal.ofReal_mul hC, Real.rpow_zero, one_mul]
      rw [← ENNReal.ofReal_add
        (mul_nonneg hε.le (mul_nonneg (bracket_rpow_nonneg v 2) (sq_nonneg _)))
        (mul_nonneg hC (sq_nonneg _))]
      apply ENNReal.ofReal_le_ofReal
      have hv := mul_le_mul_of_nonneg_right (h (bracket v) (one_le_bracket v)) (sq_nonneg (g v))
      rw [add_mul, mul_assoc, ← Real.rpow_two (bracket v)] at hv
      exact hv
    _ = _ := by
      have h2 : Measurable (fun v => ENNReal.ofReal ε * e 2 v) := measurable_const.mul (hm 2)
      rw [lintegral_add_left h2, lintegral_const_mul _ (hm 2), lintegral_const_mul _ (hm 0)]
      rfl

/-- Young's inequality followed by damping absorbs the shifted norm in B3.
The small coefficient of the test norm can be chosen independently. -/
theorem exists_crossMoment_le_damping {p εd εv : ℝ} (hp : p < 1)
    (hεd : 0 < εd) (hεv : 0 < εv) (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {g : V → ℝ}, Measurable g →
      weightedVelocityEnergy 2 g ≠ ⊤ → weightedVelocityEnergy 0 g ≠ ⊤ → ∀ y : ℝ,
      M * √(weightedVelocityEnergy (2 * p) g).toReal * y ≤
        εv * y ^ 2 + εd * (weightedVelocityEnergy 2 g).toReal +
          C * (weightedVelocityEnergy 0 g).toReal := by
  let L := M ^ 2 / (4 * εv)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  let η := εd / (L + 1)
  have hη : 0 < η := div_pos hεd (by linarith)
  obtain ⟨C, hC, h⟩ := exists_weightedVelocityEnergy_le_damping hp hη
  refine ⟨L * C, mul_nonneg hL hC, ?_⟩
  intro g hg h₂ h₀ y
  let d := (weightedVelocityEnergy 2 g).toReal
  let a := (weightedVelocityEnergy 0 g).toReal
  let b := √(weightedVelocityEnergy (2 * p) g).toReal
  have h₁ : ENNReal.ofReal η * weightedVelocityEnergy 2 g ≠ ⊤ := by finiteness
  have h₃ : ENNReal.ofReal C * weightedVelocityEnergy 0 g ≠ ⊤ := by finiteness
  have hB := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h₁, h₃⟩) (h hg)
  rw [ENNReal.toReal_add h₁ h₃, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hη.le, ENNReal.toReal_ofReal hC] at hB
  have hb : b ^ 2 ≤ η * d + C * a := by
    rw [show b ^ 2 = (weightedVelocityEnergy (2 * p) g).toReal from
      Real.sq_sqrt ENNReal.toReal_nonneg]
    exact hB
  have hYoung : M * b * y ≤ εv * y ^ 2 + L * b ^ 2 := by
    have hε : 0 < 4 * εv := by positivity
    apply le_of_mul_le_mul_left _ hε
    have hM : (4 * εv) * (L * b ^ 2) = M ^ 2 * b ^ 2 := by
      dsimp only [L]
      field_simp
    rw [mul_add, hM]
    nlinarith only [sq_nonneg (2 * εv * y - M * b)]
  have hηL : L * η ≤ εd := by
    dsimp only [η]
    rw [← mul_div_assoc]
    exact (div_le_iff₀ (by linarith : 0 < L + 1)).mpr (by nlinarith [hεd.le])
  change M * b * y ≤ εv * y ^ 2 + εd * d + L * C * a
  calc
    _ ≤ εv * y ^ 2 + L * b ^ 2 := hYoung
    _ ≤ εv * y ^ 2 + L * (η * d + C * a) := by gcongr
    _ = εv * y ^ 2 + (L * η) * d + L * C * a := by ring
    _ ≤ _ := by gcongr

/-- The leading commutator term spends the nonnegative diagonal difference form. -/
theorem le_of_diagonal_commutator {q q₀ D E A B C : ℝ}
    (hD : 0 ≤ D) (hE : 0 ≤ E)
    (h₁ : q₀ ≤ -(1 / 4 : ℝ) * D + A * E)
    (h₂ : q - q₀ ≤ B * √D * √E + C * E) :
    q ≤ (A + B ^ 2 + C) * E := by
  have h := sq_nonneg (√D / 2 - B * √E)
  have hD' := Real.sq_sqrt hD
  have hE' := Real.sq_sqrt hE
  nlinarith only [h, hD', hE', h₁, h₂]

/-- Express the velocity-weight commutator bound in real quadratic moments. -/
theorem sub_le_sqrt_of_commutator_moments
    {q q₀ : ℝ} {C D F U E E₁ E₂ : ℝ≥0∞}
    (hC : C ≠ ⊤) (hD : D ≠ ⊤) (hF : F ≠ ⊤) (hU : U ≠ ⊤) (hE : E ≠ ⊤)
    (h₁ : E₁ ≤ E) (h₂ : E₂ ≤ E)
    (hB₂ : ‖q - q₀‖ₑ ≤
      C * D ^ (1 / 2 : ℝ) * F ^ (1 / 2 : ℝ) * E₁ ^ (1 / 2 : ℝ) +
      C * U * E₂ ^ (1 / 2 : ℝ) * E ^ (1 / 2 : ℝ)) :
    q - q₀ ≤ (C.toReal * √F.toReal) * √D.toReal * √E.toReal + C.toReal * U.toReal * E.toReal := by
  have hE₁ := ne_top_of_le_ne_top hE h₁
  have hE₂ := ne_top_of_le_ne_top hE h₂
  have hfin :
      C * D ^ (1 / 2 : ℝ) * F ^ (1 / 2 : ℝ) * E₁ ^ (1 / 2 : ℝ) +
        C * U * E₂ ^ (1 / 2 : ℝ) * E ^ (1 / 2 : ℝ) ≠ ⊤ := by
    refine ENNReal.add_ne_top.mpr ⟨?_, ?_⟩
    all_goals finiteness
  have h := ENNReal.toReal_mono hfin hB₂
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at h
  simp only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow, toReal_enorm] at h
  let B := C.toReal * √F.toReal
  let M := C.toReal * U.toReal
  refine (le_abs_self _).trans (h.trans ?_)
  rw [show C.toReal * √D.toReal * √F.toReal = B * √D.toReal by dsimp [B]; ring]
  change B * √D.toReal * √E₁.toReal + M * √E₂.toReal * √E.toReal ≤ _
  calc
    _ ≤ B * √D.toReal * √E.toReal + M * √E.toReal * √E.toReal := by
      gcongr <;> exact ENNReal.toReal_mono hE ‹_›
    _ = _ := by rw [mul_assoc M, ← pow_two, Real.sq_sqrt ENNReal.toReal_nonneg]

/-- Lower moments in the commutator are bounded by its leading moment.
The remainder may include a coercive contribution. -/
theorem le_of_diagonal_commutator_moments
    {q q₀ A R : ℝ} {C D F U E E₁ E₂ : ℝ≥0∞}
    (hC : C ≠ ⊤) (hD : D ≠ ⊤) (hF : F ≠ ⊤) (hU : U ≠ ⊤) (hE : E ≠ ⊤)
    (h₁ : E₁ ≤ E) (h₂ : E₂ ≤ E)
    (hB₁ : q₀ ≤ -(1 / 4 : ℝ) * D.toReal + A * E.toReal + R)
    (hB₂ : ‖q - q₀‖ₑ ≤
      C * D ^ (1 / 2 : ℝ) * F ^ (1 / 2 : ℝ) * E₁ ^ (1 / 2 : ℝ) +
      C * U * E₂ ^ (1 / 2 : ℝ) * E ^ (1 / 2 : ℝ)) :
    q ≤ (A + C.toReal ^ 2 * F.toReal + C.toReal * U.toReal) * E.toReal + R := by
  let B := C.toReal * √F.toReal
  have hB₂' : (q - R) - (q₀ - R) ≤ B * √D.toReal * √E.toReal + C.toReal * U.toReal * E.toReal := by
    rw [show (q - R) - (q₀ - R) = q - q₀ by ring]
    exact sub_le_sqrt_of_commutator_moments hC hD hF hU hE h₁ h₂ hB₂
  have hB₁' : q₀ - R ≤ -(1 / 4 : ℝ) * D.toReal + A * E.toReal := by linarith
  have hc := le_of_diagonal_commutator ENNReal.toReal_nonneg ENNReal.toReal_nonneg hB₁' hB₂'
  rw [show B ^ 2 = C.toReal ^ 2 * F.toReal by
    dsimp only [B]; rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]] at hc
  linarith

end KineticTheory.Boltzmann.AMUXY.ARMA

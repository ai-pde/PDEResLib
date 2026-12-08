import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».WeakSolution

/-! # The time-dependent Gaussian in the change of unknown (4.3)–(4.4) -/

open MeasureTheory PDEResLib
open scoped ContDiff RealInnerProductSpace SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.ARMA

local notation "V" => Vel 3
local notation "Phase" => PhaseSpace 3 3

/-- The Gaussian multiplier `μκ(t,v)` used to recover the physical solution. -/
def muKappa (ρ κ t : ℝ) (v : V) : ℝ :=
  Real.exp (-((ρ - κ * t) * (1 + ‖v‖ ^ 2)))

/-- Express the time-dependent weight as a scalar times a Maxwellian power. -/
theorem muKappa_eq_maxwellianPower (ρ κ t : ℝ) (v : V) :
    muKappa ρ κ t v =
      (Real.exp (-(ρ - κ * t)) / ((2 * Real.pi) ^ (-(3 : ℝ) / 2)) ^ (2 * (ρ - κ * t))) *
        stdMaxwellian 3 v ^ (2 * (ρ - κ * t)) := by
  let a := ρ - κ * t
  let c := (2 * Real.pi) ^ (-(3 / 2 : ℝ))
  have hc : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  rw [muKappa, stdMaxwellian_def]
  simp only [Nat.cast_ofNat, neg_div]
  change Real.exp (-(a * (1 + ‖v‖ ^ 2))) =
    (Real.exp (-a) / c ^ (2 * a)) * (c * Real.exp (-(‖v‖ ^ 2 / 2))) ^ (2 * a)
  rw [Real.mul_rpow hc.le (Real.exp_nonneg _), ← mul_assoc,
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos hc _).ne', ← Real.exp_mul, ← Real.exp_add]
  congr 1
  ring

/-- Multiplication by a positive-width Gaussian preserves real Schwartz functions. -/
theorem exists_schwartz_mul_muKappa {ρ κ t : ℝ} (h : 0 < ρ - κ * t) (f : 𝓢(V, ℝ)) :
    ∃ F : 𝓢(V, ℝ), ∀ v, F v = muKappa ρ κ t v * f v := by
  let a := ρ - κ * t
  let c := Real.exp (-a) / ((2 * Real.pi) ^ (-(3 : ℝ) / 2)) ^ (2 * a)
  let q := stdMaxwellianPowerRealSchwartz 3 (2 * a) (by positivity)
  refine ⟨c • SchwartzMap.smulLeftCLM ℝ (q : V → ℝ) f, fun v => ?_⟩
  rw [SchwartzMap.smul_apply, SchwartzMap.smulLeftCLM_apply_apply q.hasTemperateGrowth,
    smul_eq_mul, smul_eq_mul, stdMaxwellianPowerRealSchwartz_apply, muKappa_eq_maxwellianPower]
  exact (mul_assoc _ _ _).symm

/-- The inverse multiplier used on the physical solution and its tests. -/
def gaussianGauge (ρ κ : ℝ) (y : ℝ × Phase) : ℝ :=
  Real.exp ((ρ - κ * y.1) * (1 + ‖y.2.2‖ ^ 2))

theorem muKappa_pos (ρ κ t : ℝ) (v : V) : 0 < muKappa ρ κ t v :=
  Real.exp_pos _

private theorem abs_exp_neg_sub_le (x y : ℝ) :
    |Real.exp (-x) - Real.exp (-y)| ≤
      |x - y| * (Real.exp (-x) + Real.exp (-y)) := by
  wlog hxy : x ≤ y generalizing x y
  · simpa only [abs_sub_comm y x, abs_sub_comm (Real.exp (-y)) (Real.exp (-x)),
      add_comm (Real.exp (-y)) (Real.exp (-x))] using this y x (le_of_not_ge hxy)
  have hs : 0 ≤ Real.exp (-x) - Real.exp (-y) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hxy))
  have hE : Real.exp (-y) = Real.exp (-x) * Real.exp (x - y) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x - y)) (Real.exp_nonneg (-x))
  rw [abs_of_nonneg hs, abs_of_nonpos (sub_nonpos.mpr hxy)]
  calc
    _ ≤ Real.exp (-x) * -(x - y) := by rw [← hE] at h; linarith only [h]
    _ ≤ (Real.exp (-x) + Real.exp (-y)) * -(x - y) := mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (Real.exp_nonneg (-y)))
      (neg_nonneg.mpr (sub_nonpos.mpr hxy))
    _ = _ := mul_comm _ _

/-- The Gaussian increment gains a clipped square of the displacement.
The Gaussian factors in the bound use the smallest exponent of the time interval. -/
theorem exists_muKappa_sub_sq_le_clipped {ρ κ T : ℝ}
    (hκ : 0 ≤ κ) (hT₀ : 0 ≤ T) (hT : 0 < ρ - κ * T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc 0 T, ∀ v w : V,
      (muKappa ρ κ t w - muKappa ρ κ t v) ^ 2 ≤
        C * min (‖w - v‖ ^ 2) 1 * (muKappa ρ κ T w + muKappa ρ κ T v) := by
  let a := ρ - κ * T
  have ha : 0 < a := hT
  have hρ : 0 ≤ ρ := by linarith [mul_nonneg hκ hT₀]
  refine ⟨max 1 (16 * ρ ^ 2 / a), le_trans zero_le_one (le_max_left _ _), ?_⟩
  intro t ht v w
  let b := ρ - κ * t
  let m := muKappa ρ κ t
  let n := muKappa ρ κ T
  have hab : a ≤ b := sub_le_sub_left (mul_le_mul_of_nonneg_left ht.2 hκ) ρ
  have hbρ : b ≤ ρ := sub_le_self _ (mul_nonneg hκ ht.1)
  have hm (z : V) : 0 ≤ m z := (muKappa_pos _ _ _ _).le
  have hn (z : V) : 0 ≤ n z := (muKappa_pos _ _ _ _).le
  have hmn (z : V) : m z ≤ n z := Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_right hab (by positivity)))
  have hm₁ (z : V) : m z ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (ha.le.trans hab) (by positivity)))
  have hC := le_max_right (1 : ℝ) (16 * ρ ^ 2 / a)
  by_cases hd : ‖w - v‖ ≤ 1
  · have hd₂ : ‖w - v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (w - v)]
    rw [min_eq_left hd₂]
    have hdiff := abs_exp_neg_sub_le (b * (1 + ‖w‖ ^ 2)) (b * (1 + ‖v‖ ^ 2))
    change |m w - m v| ≤ |b * (1 + ‖w‖ ^ 2) - b * (1 + ‖v‖ ^ 2)| * (m w + m v) at hdiff
    have hlin : |‖w‖ - ‖v‖| ≤ ‖w - v‖ := abs_norm_sub_norm_le _ _
    have hp : |m w - m v| ≤ ρ * ‖w - v‖ * ((‖v‖ + ‖w‖) * (m w + m v)) := by
      refine hdiff.trans ?_
      rw [show b * (1 + ‖w‖ ^ 2) - b * (1 + ‖v‖ ^ 2) =
        b * (‖w‖ - ‖v‖) * (‖v‖ + ‖w‖) by ring, abs_mul, abs_mul,
        abs_of_nonneg (ha.le.trans hab), abs_of_nonneg (by positivity : 0 ≤ ‖v‖ + ‖w‖)]
      calc
        _ ≤ (ρ * ‖w - v‖ * (‖v‖ + ‖w‖)) * (m w + m v) := by
          gcongr
          exact add_nonneg (hm _) (hm _)
        _ = _ := by ring
    have hin (z : V) : (1 + ‖z‖ ^ 2) * m z ^ 2 ≤ n z / a := by
      have he : m z ^ 2 ≤ n z ^ 2 := pow_le_pow_left₀ (hm z) (hmn z) 2
      refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
      have hE : a * (1 + ‖z‖ ^ 2) ≤ Real.exp (a * (1 + ‖z‖ ^ 2)) :=
        (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
      have hq := mul_le_mul_of_nonneg_right hE (sq_nonneg (n z))
      have heq : Real.exp (a * (1 + ‖z‖ ^ 2)) * n z ^ 2 = n z := by
        change Real.exp (a * (1 + ‖z‖ ^ 2)) *
          Real.exp (-(a * (1 + ‖z‖ ^ 2))) ^ 2 = Real.exp (-(a * (1 + ‖z‖ ^ 2)))
        rw [pow_two (Real.exp _), ← mul_assoc, ← Real.exp_add, add_neg_cancel,
          Real.exp_zero, one_mul]
      rw [heq] at hq
      exact (le_div_iff₀ ha).2 (by linarith only [hq])
    have hW : (‖v‖ + ‖w‖) ^ 2 ≤ 8 * (1 + ‖w‖ ^ 2) := by
      have hvw : ‖v‖ ≤ ‖w‖ + 1 := by
        linarith [(abs_le.mp (hlin.trans hd)).1]
      have h := pow_le_pow_left₀ (by positivity : 0 ≤ ‖v‖ + ‖w‖)
        (show ‖v‖ + ‖w‖ ≤ 2 * ‖w‖ + 1 by linarith) 2
      nlinarith only [h, sq_nonneg (2 * ‖w‖ - 1)]
    have hV : (‖v‖ + ‖w‖) ^ 2 ≤ 8 * (1 + ‖v‖ ^ 2) := by
      have hvw : ‖w‖ ≤ ‖v‖ + 1 := by
        linarith [(abs_le.mp (hlin.trans hd)).2]
      have h := pow_le_pow_left₀ (by positivity : 0 ≤ ‖v‖ + ‖w‖)
        (show ‖v‖ + ‖w‖ ≤ 2 * ‖v‖ + 1 by linarith) 2
      nlinarith only [h, sq_nonneg (2 * ‖v‖ - 1)]
    have hc : ((‖v‖ + ‖w‖) * (m w + m v)) ^ 2 ≤
        (16 / a) * (n w + n v) := calc
      _ ≤ (‖v‖ + ‖w‖) ^ 2 * (2 * (m w ^ 2 + m v ^ 2)) := by
        rw [mul_pow]
        gcongr
        nlinarith only [sq_nonneg (m w - m v)]
      _ = 2 * ((‖v‖ + ‖w‖) ^ 2 * m w ^ 2 + (‖v‖ + ‖w‖) ^ 2 * m v ^ 2) := by ring
      _ ≤ 2 * ((8 * (1 + ‖w‖ ^ 2)) * m w ^ 2 + (8 * (1 + ‖v‖ ^ 2)) * m v ^ 2) := by
        gcongr
      _ = 16 * ((1 + ‖w‖ ^ 2) * m w ^ 2 + (1 + ‖v‖ ^ 2) * m v ^ 2) := by ring
      _ ≤ 16 * (n w / a + n v / a) := by gcongr <;> apply hin
      _ = _ := by ring
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hp 2
    rw [sq_abs, mul_pow, mul_pow] at hsq
    calc
      _ ≤ (ρ ^ 2 * ‖w - v‖ ^ 2) * ((16 / a) * (n w + n v)) :=
        hsq.trans (mul_le_mul_of_nonneg_left hc (by positivity))
      _ = (16 * ρ ^ 2 / a) * ‖w - v‖ ^ 2 * (n w + n v) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC (sq_nonneg _)) (add_nonneg (hn _) (hn _))
  · have hd₂ : 1 ≤ ‖w - v‖ ^ 2 := by nlinarith [lt_of_not_ge hd, norm_nonneg (w - v)]
    rw [min_eq_right hd₂, mul_one]
    have hs (z : V) : m z ^ 2 ≤ n z :=
      calc
        _ ≤ m z := by simpa only [pow_two, mul_one] using
          mul_le_mul_of_nonneg_left (hm₁ z) (hm z)
        _ ≤ _ := hmn z
    calc
      _ ≤ m w ^ 2 + m v ^ 2 := by nlinarith [mul_nonneg (hm w) (hm v)]
      _ ≤ n w + n v := add_le_add (hs w) (hs v)
      _ ≤ _ := le_mul_of_one_le_left (add_nonneg (hn w) (hn v)) (le_max_left _ _)

theorem muKappa_mul_gaussianGauge (ρ κ t : ℝ) (z : Phase) :
    muKappa ρ κ t z.2 * gaussianGauge ρ κ (t, z) = 1 := by
  rw [muKappa, gaussianGauge, ← Real.exp_add]
  simp

theorem contDiff_gaussianGauge (ρ κ : ℝ) : ContDiff ℝ ∞ (gaussianGauge ρ κ) := by
  unfold gaussianGauge
  exact ((contDiff_const.sub (contDiff_const.mul contDiff_fst)).mul
    (contDiff_const.add ((contDiff_norm_sq ℝ).comp
      (contDiff_snd.comp contDiff_snd)))).exp

/-- Conservation of the product of the two frozen Gaussian factors. -/
theorem muKappa_postVel_mul (ρ κ t : ℝ) (v u σ : V) (hσ : ‖σ‖ = 1) :
    muKappa ρ κ t (postVel v u σ) * muKappa ρ κ t (postVelStar v u σ) =
      muKappa ρ κ t v * muKappa ρ κ t u := by
  simp only [muKappa, ← Real.exp_add]
  congr 1
  have h := norm_sq_postVel_add (v := v) (vs := u) hσ
  linear_combination -(ρ - κ * t) * h

private theorem fderiv_gaussianGauge_time (ρ κ t : ℝ) (z : Phase) :
    fderiv ℝ (gaussianGauge ρ κ) (t, z) (1, 0) =
       -κ * (1 + ‖z.2‖ ^ 2) * gaussianGauge ρ κ (t, z) := by
  rw [← ((contDiff_gaussianGauge ρ κ).differentiable (by simp) (t, z)).lineDeriv_eq_fderiv,
    lineDeriv]
  have he : (fun τ : ℝ => gaussianGauge ρ κ ((t, z) + τ • (1, 0))) =
      fun τ => Real.exp ((ρ - κ * (t + τ)) * (1 + ‖z.2‖ ^ 2)) := by
    funext τ
    simp [gaussianGauge, Prod.smul_mk, Prod.mk_add_mk]
  rw [he]
  have hL := ((((hasDerivAt_id (0 : ℝ)).const_add t).const_mul κ).const_sub ρ).mul_const
    (1 + ‖z.2‖ ^ 2)
  have hE := hL.exp
  simpa only [id_eq, add_zero, mul_one, gaussianGauge, Prod.fst, Prod.snd, mul_comm,
    neg_mul, mul_assoc, mul_left_comm] using hE.deriv

private theorem fderiv_gaussianGauge_space (ρ κ t : ℝ) (z : Phase) (j : Fin 3) :
    fderiv ℝ (gaussianGauge ρ κ) (t, z) (0, phaseDirection (.inl j)) = 0 := by
  rw [← ((contDiff_gaussianGauge ρ κ).differentiable (by simp) (t, z)).lineDeriv_eq_fderiv,
    lineDeriv]
  have he : (fun τ : ℝ => gaussianGauge ρ κ ((t, z) + τ • (0, phaseDirection (.inl j)))) =
      fun _ : ℝ => gaussianGauge ρ κ (t, z) := by
    funext τ
    have hj : (phaseDirection (.inl j : Fin 3 ⊕ Fin 3) : Phase).2 = 0 := rfl
    have hshift : (τ • (phaseDirection (.inl j) : Phase)).2 = 0 := by
      change τ • (phaseDirection (.inl j) : Phase).2 = 0
      rw [hj, smul_zero]
    simp only [gaussianGauge, Prod.smul_mk, Prod.mk_add_mk, Prod.snd_add, hshift,
      smul_zero, add_zero]
  rw [he, deriv_const]

/-- Test the physical equation with the inverse Gaussian times a physical test. -/
def PhysicalTest.mulGaussianGauge {T : ℝ}
    (φ : PhysicalTest T) (ρ κ : ℝ) : PhysicalTest T where
  toFun y := gaussianGauge ρ κ y * φ.toFun y
  smooth := ((contDiff_gaussianGauge ρ κ).of_le (by simp)).mul φ.smooth
  compact := φ.compact.mul_left
  vanishesBeforeEnd := by
    obtain ⟨τ, hτ, hφ⟩ := φ.vanishesBeforeEnd
    exact ⟨τ, hτ, fun t ht z => by rw [hφ t ht z, mul_zero]⟩

/-- The free differential on the transformed test gives the damping in (4.3). -/
theorem freeDerivative_mulGaussianGauge {T : ℝ} (φ : PhysicalTest T)
    (ρ κ t : ℝ) (z : Phase) :
    (φ.mulGaussianGauge ρ κ).freeDerivative t z = gaussianGauge ρ κ (t, z) *
      (φ.freeDerivative t z - κ * (1 + ‖z.2‖ ^ 2) * φ.toFun (t, z)) := by
  have hφ := φ.smooth.differentiable (by simp)
  have hg := (contDiff_gaussianGauge ρ κ).differentiable (by simp)
  have hp (d : ℝ × Phase) :
      fderiv ℝ (φ.mulGaussianGauge ρ κ).toFun (t, z) d =
        gaussianGauge ρ κ (t, z) * fderiv ℝ φ.toFun (t, z) d +
          φ.toFun (t, z) * fderiv ℝ (gaussianGauge ρ κ) (t, z) d := by
    change fderiv ℝ (gaussianGauge ρ κ * φ.toFun) (t, z) d = _
    rw [fderiv_mul hg.differentiableAt hφ.differentiableAt]
    simp only [add_apply, smul_apply, smul_eq_mul]
  simp only [PhysicalTest.freeDerivative, hp, fderiv_gaussianGauge_time,
    fderiv_gaussianGauge_space, mul_zero, add_zero, mul_sub, mul_add, Finset.mul_sum]
  have hsum :
      ∑ j : Fin 3, z.2 j * (gaussianGauge ρ κ (t, z) *
          fderiv ℝ φ.toFun (t, z) (0, phaseDirection (.inl j))) =
        ∑ j : Fin 3, gaussianGauge ρ κ (t, z) *
          (z.2 j * fderiv ℝ φ.toFun (t, z) (0, phaseDirection (.inl j))) :=
    Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]
  ring

end KineticTheory.Boltzmann.AMUXY.ARMA

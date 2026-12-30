import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.Moser.ReverseHolder

/-!
# Energy estimates for small powers of supersolutions

For a positive weak supersolution `u` of `−∇·(A ∇u) + b·∇u ≥ 0` and `0 ≤ s < 1`, the test function
`η² u^{s−1}` gives an estimate of `∫ η² u^{s−2} |∇u|²`. For `s = 0` this is the estimate of the
gradient of `log u`, and for `0 < s < 1` it gives a reverse Hölder inequality for `u^s`.

## Main results

* `Moser.exists_lintegral_rpow_mul_le_of_isWeakSupersolution`: the energy estimate for
  `0 ≤ s < 1`.
* `Moser.exists_lintegral_weakFDeriv_log_le`: the **logarithmic estimate**
  `∫_{B_ρ} |∇ log u|² ≤ C (R − ρ)⁻² |B_R|`.
* `Moser.exists_reverse_holder_of_isWeakSupersolution`: the reverse Hölder inequality for `u^s`,
  `0 < s < 1`.

## References

* J. Moser, *On Harnack's theorem for elliptic differential equations*, Comm. Pure Appl. Math.,
  1961.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer,
  2001, Section 8.6.
-/

open MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal ContDiff

noncomputable section

namespace EllipticRegularity

open PDEResLib

namespace Moser

/-- The pointwise inequality behind the energy estimate: with `X = η u^{(s−2)/2} |∇u|` and
`Y = u^{s/2}`, the negative term `−(1−s) lam X²` absorbs the products `X Y`. -/
private theorem energy_pointwise {e lam Lam B η m w p DD DE Db g : ℝ} (hη0 : 0 ≤ η) (he : 0 < e)
    (hlam : 0 < lam) (hw : 0 < w) (hD : lam * p ^ 2 ≤ DD) (hE : DE ≤ 2 * η * g * (Lam * p))
    (hb : Db ≤ p * B) (hm : 2 * g * Lam + η * B ≤ m) (hp : 0 ≤ p) :
    η ^ 2 * (-e * w ^ (-e - 1) * DD) + w ^ (-e) * DE + η ^ 2 * (w ^ (-e) * Db) ≤
      -(e * lam / 2) * (η ^ 2 * (w ^ (-e - 1) * p ^ 2)) +
        m ^ 2 / (2 * (e * lam)) * w ^ (1 - e) := by
  have hwe : 0 < w ^ (-e) := by positivity
  have hw1 : 0 < w ^ (-e - 1) := by positivity
  have hw2 : 0 < w ^ (1 - e) := by positivity
  have hprod : w ^ (-e - 1) * w ^ (1 - e) = w ^ (-e) * w ^ (-e) := by
    rw [← Real.rpow_add hw, ← Real.rpow_add hw]
    congr 1
    ring
  have h1 : η ^ 2 * (-e * w ^ (-e - 1) * DD) ≤ -(e * lam) * (η ^ 2 * (w ^ (-e - 1) * p ^ 2)) := by
    have := mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ η ^ 2 * (e * w ^ (-e - 1)))
    linarith
  have h2 : w ^ (-e) * DE + η ^ 2 * (w ^ (-e) * Db) ≤ m * (η * w ^ (-e) * p) := by
    have h3 := mul_le_mul_of_nonneg_left hE hwe.le
    have h4 := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ η ^ 2 * w ^ (-e))
    have h5 := mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ η * w ^ (-e) * p)
    linarith
  have hc : 0 < e * lam := by positivity
  -- Young's inequality
  have h3 : m * (η * w ^ (-e) * p) ≤ e * lam / 2 * (η ^ 2 * (w ^ (-e - 1) * p ^ 2)) +
      m ^ 2 / (2 * (e * lam)) * w ^ (1 - e) := by
    set X := √(w ^ (-e - 1))
    set Y := √(w ^ (1 - e))
    have hX : X ^ 2 = w ^ (-e - 1) := Real.sq_sqrt hw1.le
    have hY : Y ^ 2 = w ^ (1 - e) := Real.sq_sqrt hw2.le
    have hXY : X * Y = w ^ (-e) := by
      rw [← Real.sqrt_mul hw1.le, hprod, Real.sqrt_mul_self hwe.le]
    rw [← hX, ← hY, ← hXY]
    have h6 : 0 ≤ (e * lam * (η * X * p) - m * Y) ^ 2 / (2 * (e * lam)) := by positivity
    have h7 : (e * lam * (η * X * p) - m * Y) ^ 2 / (2 * (e * lam)) =
        e * lam / 2 * (η ^ 2 * (X ^ 2 * p ^ 2)) + m ^ 2 / (2 * (e * lam)) * Y ^ 2 -
          m * (η * (X * Y) * p) := by
      field_simp
      ring
    linarith
  linarith

variable {d : ℕ+}

/-- **The energy estimate for small powers of supersolutions**: if `u ≥ a > 0` is a supersolution in
`B_R(x)` and `0 ≤ s < 1`, then
`∫_{B_ρ} u^{s−2} |∇u|² ≤ C (1 − s)⁻² (R − ρ)⁻² ∫_{B_R} u^s` for `0 < ρ < R`. -/
theorem exists_lintegral_rpow_mul_le_of_isWeakSupersolution (d : ℕ+) {lam : ℝ} (hlam : 0 < lam)
    (Lam κ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {A : EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
      {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {u : EuclideanSpace ℝ (Fin d) → ℝ}
      {B ρ R a s : ℝ} {x : EuclideanSpace ℝ (Fin d)},
      IsWeakSupersolution ⟨ball x R, isOpen_ball⟩ A b 0 0 u →
      IsEllipticWithDrift ⟨ball x R, isOpen_ball⟩ lam Lam B A b → B * R ≤ κ → 0 < a →
      (∀ᵐ y ∂volume.restrict (ball x R), a ≤ u y) → 0 ≤ s → s < 1 → 0 < ρ → ρ < R →
      ∫⁻ y in ball x ρ, ENNReal.ofReal (u y ^ (s - 2) *
          ‖weakFDeriv volume ⟨ball x R, isOpen_ball⟩ u y‖ ^ 2) ≤
        ENNReal.ofReal (C / (1 - s) ^ 2 * (R - ρ) ^ (-2 : ℝ)) *
          ∫⁻ y in ball x R, ENNReal.ofReal (u y ^ s) := by
  obtain ⟨C₀, hC₀, hcut⟩ := exists_cutoff_ball (E := EuclideanSpace ℝ (Fin d))
  refine ⟨((2 * C₀ * |Lam| + |κ|) / lam) ^ 2, by positivity,
    fun {A b u B ρ R a s x} hu hA hκ ha hua hs0 hs1 hρ hρR ↦ ?_⟩
  obtain ⟨η, hη, hηc, hηR, hη1, hηI, hDη⟩ := hcut x hρ.le hρR
  have hR : 0 < R := hρ.trans hρR
  have hδ : 0 < R - ρ := sub_pos.2 hρR
  set U : Opens (EuclideanSpace ℝ (Fin d)) := ⟨ball x R, isOpen_ball⟩ with hU
  set ν := volume.restrict (ball x R) with hν
  have hUt : volume (U : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤ := measure_ball_lt_top.ne
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 hUt
  set e := 1 - s with he
  have he0 : 0 < e := by linarith
  have hum : AEMeasurable u ν := hu.1.aestronglyMeasurable.aemeasurable
  have hupow (r : ℝ) : AEStronglyMeasurable (fun y ↦ u y ^ r) ν :=
    (hum.pow_const r).aestronglyMeasurable
  have hbdd {r : ℝ} (hr : r ≤ 0) : ∀ᵐ y ∂ν, ‖u y ^ r‖ ≤ a ^ r := hua.mono fun y hy ↦ by
    have h0 : 0 < u y := ha.trans_le hy
    rw [Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_le_rpow_of_nonpos ha hy hr
  have hηb : ∀ᵐ y ∂ν, ‖η y ^ 2‖ ≤ 1 := ae_of_all _ fun y ↦ by
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_one₀ (hηI y).1 (hηI y).2
  have hηm : AEStronglyMeasurable (fun y ↦ η y ^ 2) ν :=
    (hη.continuous.pow 2).aestronglyMeasurable
  -- the weak inequality with the test function `η² u^{s−1}`
  have htest := hu.integral_comp_nonneg hUt hA.elliptic hA.aestronglyMeasurable_drift hA.drift_le
    hua (k := fun t ↦ t ^ (-e)) (k' := fun t ↦ -e * t ^ (-e - 1)) (C := e * a ^ (-e - 1))
    (fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (ha.trans_le ht).ne'))
    (continuousOn_const.mul (continuousOn_id.rpow_const fun t ht ↦ Or.inl (ha.trans_le ht).ne'))
    (fun t ht ↦ by
      have h0 : 0 < t := ha.trans_le ht
      rw [abs_mul, abs_neg, abs_of_pos he0, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha ht (by linarith)) he0.le)
    (fun t ht ↦ Real.rpow_nonneg (ha.le.trans ht) _) (φ := fun y ↦ η y ^ 2) (hη.pow 2)
    (hηc.comp_left (g := fun t : ℝ ↦ t ^ 2) (by simp))
    ((tsupport_comp_subset (g := fun t : ℝ ↦ t ^ 2) (by simp) η).trans hηR)
    (fun y ↦ sq_nonneg _)
  have hDφ (y : EuclideanSpace ℝ (Fin d)) :
      fderiv ℝ (fun y ↦ η y ^ 2) y = (2 * η y) • fderiv ℝ η y := by
    have := ((hη.differentiable (by simp)) y).hasFDerivAt.pow 2
    simpa using this.fderiv
  set Du := weakFDeriv volume U u with hDu
  have hDuL : MemLp Du 2 ν := hu.1.memLp_weakFDeriv le_rfl
  set m := (2 * C₀ * |Lam| + |κ|) / (R - ρ) with hm
  have hm0 : 0 ≤ m := by positivity
  -- integrability
  have hI1 : Integrable (fun y ↦ Du y (A y (weakGrad U u y))) ν :=
    hA.elliptic.integrable_flux hu.1 hDuL
  have hφc := hηc.comp_left (g := fun t : ℝ ↦ t ^ 2) (by simp)
  have hDφL : MemLp (fderiv ℝ fun y ↦ η y ^ 2) 2 ν :=
    (((hη.pow 2).continuous_fderiv (by simp)).memLp_of_hasCompactSupport
      (hφc.fderiv ℝ)).restrict _
  have hI2 := hA.elliptic.integrable_flux hu.1 hDφL
  have hI3 : Integrable (fun y ↦ Du y (b y)) ν :=
    (memLp_drift hA.aestronglyMeasurable_drift hA.drift_le hu.1).integrable one_le_two
  have hI : Integrable (fun y ↦ η y ^ 2 * (-e * u y ^ (-e - 1) * Du y (A y (weakGrad U u y))) +
      u y ^ (-e) * fderiv ℝ (fun y ↦ η y ^ 2) y (A y (weakGrad U u y)) +
      η y ^ 2 * (u y ^ (-e) * Du y (b y))) ν := by
    refine ((Integrable.bdd_mul ?_ hηm hηb).add (hI2.bdd_mul (hupow _) (hbdd (by linarith)))).add
      ((hI3.bdd_mul (hupow _) (hbdd (by linarith))).bdd_mul hηm hηb)
    have := (hI1.bdd_mul (hupow (-e - 1)) (hbdd (by linarith))).const_mul (-e)
    simpa only [mul_assoc] using this
  have hJ1 : Integrable (fun y ↦ η y ^ 2 * (u y ^ (-e - 1) * ‖Du y‖ ^ 2)) ν :=
    (((hDuL.integrable_norm_pow two_ne_zero)).bdd_mul (hupow _)
      (hbdd (by linarith))).bdd_mul hηm hηb
  have hJ2 : Integrable (fun y ↦ u y ^ (1 - e)) ν := by
    refine ((integrable_const (1 : ℝ)).add (hu.1.memLp.integrable one_le_two)).mono'
      (hupow _) (hua.mono fun y hy ↦ ?_)
    have h0 : 0 < u y := ha.trans_le hy
    rw [Real.norm_of_nonneg (by positivity)]
    change _ ≤ 1 + u y
    rcases le_total (u y) 1 with h1 | h1
    · linarith [Real.rpow_le_one h0.le h1 (by linarith : 0 ≤ 1 - e)]
    · have := Real.rpow_le_rpow_of_exponent_le h1 (by linarith : 1 - e ≤ 1)
      rw [Real.rpow_one] at this
      linarith
  -- the pointwise inequality
  have hpt : ∀ᵐ y ∂ν, η y ^ 2 * (-e * u y ^ (-e - 1) * Du y (A y (weakGrad U u y))) +
      u y ^ (-e) * fderiv ℝ (fun y ↦ η y ^ 2) y (A y (weakGrad U u y)) +
      η y ^ 2 * (u y ^ (-e) * Du y (b y)) ≤
        -(e * lam / 2) * (η y ^ 2 * (u y ^ (-e - 1) * ‖Du y‖ ^ 2)) +
          m ^ 2 / (2 * (e * lam)) * u y ^ (1 - e) := by
    filter_upwards [hua, hA.elliptic.lower, hA.elliptic.upper, hA.drift_le] with y h1 h2 h3 h4
    have hflux : ‖A y (weakGrad U u y)‖ ≤ |Lam| * ‖Du y‖ := by
      refine ((A y).le_opNorm _).trans ?_
      rw [norm_weakGrad]
      exact mul_le_mul_of_nonneg_right (h3.trans (le_abs_self _)) (norm_nonneg _)
    refine energy_pointwise (Lam := |Lam|) (B := B) (g := ‖fderiv ℝ η y‖) (hηI y).1 he0 hlam
      (ha.trans_le h1) ?_ ?_ ?_ ?_ (norm_nonneg _)
    · have := h2 (weakGrad U u y)
      rwa [real_inner_comm, inner_weakGrad, norm_weakGrad] at this
    · rw [hDφ, smul_apply, smul_eq_mul, mul_assoc]
      have h5 := (le_abs_self _).trans ((fderiv ℝ η y).le_opNorm (A y (weakGrad U u y)))
      have h6 := h5.trans (mul_le_mul_of_nonneg_left hflux (norm_nonneg _))
      have h7 := mul_le_mul_of_nonneg_left h6 (by linarith [(hηI y).1] : 0 ≤ 2 * η y)
      linarith
    · exact (le_abs_self _).trans (((Du y).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left h4 (norm_nonneg _)))
    · have h5 : 2 * ‖fderiv ℝ η y‖ * |Lam| ≤ 2 * (C₀ / (R - ρ)) * |Lam| := by
        gcongr
        exact hDη y
      have h6 : η y * B ≤ |κ| / (R - ρ) := by
        refine (mul_le_of_le_one_left hA.bound_nonneg (hηI y).2).trans ?_
        rw [le_div_iff₀ hδ]
        exact ((mul_le_mul_of_nonneg_left (by linarith) hA.bound_nonneg).trans hκ).trans
          (le_abs_self _)
      refine (add_le_add h5 h6).trans_eq ?_
      rw [hm]
      ring
  -- the integral inequality
  have hc : 0 < e * lam := by positivity
  have hmain : ∫ y, η y ^ 2 * (u y ^ (-e - 1) * ‖Du y‖ ^ 2) ∂ν ≤
      (m / (e * lam)) ^ 2 * ∫ y, u y ^ (1 - e) ∂ν := by
    have h1 : 0 ≤ ∫ y, (-(e * lam / 2) * (η y ^ 2 * (u y ^ (-e - 1) * ‖Du y‖ ^ 2)) +
        m ^ 2 / (2 * (e * lam)) * u y ^ (1 - e)) ∂ν :=
      htest.trans (integral_mono_ae hI ((hJ1.const_mul _).add (hJ2.const_mul _)) hpt)
    rw [integral_add (hJ1.const_mul _) (hJ2.const_mul _), integral_const_mul,
      integral_const_mul] at h1
    have h2 : e * lam / 2 * ∫ y, η y ^ 2 * (u y ^ (-e - 1) * ‖Du y‖ ^ 2) ∂ν ≤
        e * lam / 2 * ((m / (e * lam)) ^ 2 * ∫ y, u y ^ (1 - e) ∂ν) := by
      have h3 : e * lam / 2 * ((m / (e * lam)) ^ 2 * ∫ y, u y ^ (1 - e) ∂ν) =
          m ^ 2 / (2 * (e * lam)) * ∫ y, u y ^ (1 - e) ∂ν := by
        field_simp
      rw [h3]
      linarith
    exact le_of_mul_le_mul_left h2 (by positivity)
  -- integrals in `[0, ∞]`
  have hJ1n : 0 ≤ᵐ[ν] fun y ↦ η y ^ 2 * (u y ^ (-e - 1) * ‖Du y‖ ^ 2) := hua.mono fun y hy ↦ by
    have h0 : 0 < u y := ha.trans_le hy
    change 0 ≤ _
    positivity
  have hJ2n : 0 ≤ᵐ[ν] fun y ↦ u y ^ (1 - e) := hua.mono fun y hy ↦
    Real.rpow_nonneg (ha.le.trans hy) _
  have hs1e : 1 - e = s := by rw [he]; ring
  calc ∫⁻ y in ball x ρ, ENNReal.ofReal (u y ^ (s - 2) * ‖Du y‖ ^ 2)
      ≤ ∫⁻ y in ball x ρ, ENNReal.ofReal (η y ^ 2 * (u y ^ (-e - 1) * ‖Du y‖ ^ 2)) := by
        refine le_of_eq (setLIntegral_congr_fun measurableSet_ball fun y hy ↦ ?_)
        rw [hη1 y hy, one_pow, one_mul, show s - 2 = -e - 1 by rw [he]; ring]
    _ ≤ ∫⁻ y, ENNReal.ofReal (η y ^ 2 * (u y ^ (-e - 1) * ‖Du y‖ ^ 2)) ∂ν :=
        lintegral_mono_set (ball_subset_ball hρR.le)
    _ = ENNReal.ofReal (∫ y, η y ^ 2 * (u y ^ (-e - 1) * ‖Du y‖ ^ 2) ∂ν) :=
        (ofReal_integral_eq_lintegral_ofReal hJ1 hJ1n).symm
    _ ≤ ENNReal.ofReal ((m / (e * lam)) ^ 2 * ∫ y, u y ^ (1 - e) ∂ν) :=
        ENNReal.ofReal_le_ofReal hmain
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity), ofReal_integral_eq_lintegral_ofReal hJ2 hJ2n, hs1e]
        congr 2
        rw [hm, Real.rpow_neg hδ.le, Real.rpow_two]
        field_simp

/-- **The logarithmic estimate**: if `u ≥ a > 0` is a supersolution in `B_R(x)`, then
`∫_{B_ρ} |∇ log u|² ≤ C (R − ρ)⁻² |B_R|` for `0 < ρ < R`. -/
theorem exists_lintegral_weakFDeriv_log_le (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam κ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {A : EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
      {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {u : EuclideanSpace ℝ (Fin d) → ℝ}
      {B ρ R a : ℝ} {x : EuclideanSpace ℝ (Fin d)},
      IsWeakSupersolution ⟨ball x R, isOpen_ball⟩ A b 0 0 u →
      IsEllipticWithDrift ⟨ball x R, isOpen_ball⟩ lam Lam B A b → B * R ≤ κ → 0 < a →
      (∀ᵐ y ∂volume.restrict (ball x R), a ≤ u y) → 0 < ρ → ρ < R →
      MemWkp volume ⟨ball x R, isOpen_ball⟩ 2 1 (fun y ↦ Real.log (u y)) ∧
      ∫⁻ y in ball x ρ,
        ‖weakFDeriv volume ⟨ball x R, isOpen_ball⟩ (fun y ↦ Real.log (u y)) y‖ₑ ^ (2 : ℝ) ≤
          ENNReal.ofReal (C * (R - ρ) ^ (-2 : ℝ)) * volume (ball x R) := by
  obtain ⟨C, hC, h⟩ := exists_lintegral_rpow_mul_le_of_isWeakSupersolution d hlam Lam κ
  refine ⟨C, hC, fun {A b u B ρ R a x} hu hA hκ ha hua hρ hρR ↦ ?_⟩
  obtain ⟨h1, h2⟩ := memWkp_comp_of_ae_ge measure_ball_lt_top.ne hu.1 hua (h := Real.log)
    (h' := fun t ↦ t⁻¹) (C := a⁻¹) (fun t ht ↦ Real.hasDerivAt_log (ha.trans_le ht).ne')
    (continuousOn_id.inv₀ fun t ht ↦ (ha.trans_le ht).ne') fun t ht ↦ by
      rw [abs_of_pos (inv_pos.2 (ha.trans_le ht))]
      exact inv_anti₀ ha ht
  refine ⟨h1, ?_⟩
  have h3 := h hu hA hκ ha hua le_rfl one_pos hρ hρR
  have hsub : ball x ρ ⊆ ball x R := ball_subset_ball hρR.le
  simp only [Real.rpow_zero, ENNReal.ofReal_one, setLIntegral_one, sub_zero, one_pow, div_one] at h3
  refine (lintegral_mono_ae ?_).trans h3
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub h2,
    ae_restrict_of_ae_restrict_of_subset hsub hua] with y h4 h5
  have h0 : 0 < u y := ha.trans_le h5
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, h4, norm_smul,
    Real.norm_of_nonneg (by positivity), Real.rpow_two, mul_pow]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [zero_sub, Real.rpow_neg h0.le, Real.rpow_two, inv_pow]

/-- **The reverse Hölder inequality for small powers of supersolutions**: if `u ≥ a > 0` is a
supersolution in `B_R(x)` and `0 < s < 1`, then
`(⨍_{B_ρ} u^{sP/2})^{2/P} ≤ C (1 − s)⁻² (R / (R − ρ))² ⨍_{B_R} u^s` for `R/2 ≤ ρ < R`. -/
theorem exists_reverse_holder_of_isWeakSupersolution (d : ℕ+) {P : ℝ≥0} (hP : 1 ≤ P)
    (hPd : 1 / 2 - 1 / (d : ℝ) < 1 / (P : ℝ)) {lam : ℝ} (hlam : 0 < lam) (Lam κ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A : EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
      {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {u : EuclideanSpace ℝ (Fin d) → ℝ}
      {B ρ R a s : ℝ} {x : EuclideanSpace ℝ (Fin d)},
      IsWeakSupersolution ⟨ball x R, isOpen_ball⟩ A b 0 0 u →
      IsEllipticWithDrift ⟨ball x R, isOpen_ball⟩ lam Lam B A b → B * R ≤ κ → 0 < a →
      (∀ᵐ y ∂volume.restrict (ball x R), a ≤ u y) → 0 < s → s < 1 →
      0 < R → R / 2 ≤ ρ → ρ < R →
      (⨍⁻ y in ball x ρ, ENNReal.ofReal (u y) ^ (s * (P / 2)) ∂volume) ^ (2 / (P : ℝ)) ≤
        ENNReal.ofReal (C / (1 - s) ^ 2 * (R / (R - ρ)) ^ 2) *
          ⨍⁻ y in ball x R, ENNReal.ofReal (u y) ^ s ∂volume := by
  obtain ⟨C₁, hC₁, hen⟩ := exists_lintegral_rpow_mul_le_of_isWeakSupersolution d hlam Lam κ
  obtain ⟨C₂, hC₂, hRH⟩ := exists_reverse_holder_of_energy d hP hPd
  refine ⟨C₂ * (C₁ + 1), by positivity,
    fun {A b u B ρ R a s x} hu hA hκ ha hua hs0 hs1 hR hρ hρR ↦ ?_⟩
  have he : 0 < 1 - s := by linarith
  obtain ⟨h1, h2⟩ := memWkp_comp_of_ae_ge measure_ball_lt_top.ne hu.1 hua
    (h := fun t ↦ t ^ (s / 2)) (h' := fun t ↦ s / 2 * t ^ (s / 2 - 1))
    (C := s / 2 * a ^ (s / 2 - 1))
    (fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (ha.trans_le ht).ne'))
    (continuousOn_const.mul (continuousOn_id.rpow_const fun t ht ↦ Or.inl (ha.trans_le ht).ne'))
    fun t ht ↦ by
      have h0 : 0 < t := ha.trans_le ht
      rw [abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha ht (by linarith))
        (by positivity)
  have hsub : ball x ((ρ + R) / 2) ⊆ ball x R := ball_subset_ball (by linarith)
  have hpow (r : ℝ) : ∀ᵐ y ∂volume.restrict (ball x R),
      ‖u y ^ (s / 2)‖ₑ ^ r = ENNReal.ofReal (u y) ^ (s / 2 * r) := hua.mono fun y hy ↦ by
    have h0 : 0 < u y := ha.trans_le hy
    rw [Real.eNorm_eq_ofReal (by positivity), ← ENNReal.ofReal_rpow_of_pos h0, ← ENNReal.rpow_mul]
  have h3 := hen hu hA hκ ha hua hs0.le hs1 (ρ := (ρ + R) / 2) (by linarith) (by linarith)
  have h4 := hRH (γ := C₁ / (1 - s) ^ 2) (by positivity) h1 hR hρ hρR (by
    refine (lintegral_mono_ae ?_).trans (h3.trans_eq ?_)
    · filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub h2,
        ae_restrict_of_ae_restrict_of_subset hsub hua] with y h4 h5
      have h0 : 0 < u y := ha.trans_le h5
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, h4, norm_smul,
        Real.norm_of_nonneg (by positivity), Real.rpow_two]
      refine ENNReal.ofReal_le_ofReal ?_
      have h6 : (u y ^ (s / 2 - 1)) ^ 2 = u y ^ (s - 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]
        congr 1
        push_cast
        ring
      rw [mul_pow, mul_pow, h6, mul_assoc]
      refine mul_le_of_le_one_left (by positivity) ?_
      exact pow_le_one₀ (by positivity) (by linarith)
    · congr 1
      refine lintegral_congr_ae ?_
      filter_upwards [hpow 2, hua] with y h4 h5
      rw [h4, div_mul_cancel₀ s two_ne_zero, ENNReal.ofReal_rpow_of_pos (ha.trans_le h5)])
  have hsubρ : ball x ρ ⊆ ball x R := ball_subset_ball hρR.le
  rw [setLAverage_eq, setLAverage_eq, lintegral_congr_ae (hpow 2),
    lintegral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsubρ (hpow P)),
    div_mul_cancel₀ s two_ne_zero, show s / 2 * (P : ℝ) = s * (P / 2) by ring] at h4
  rw [setLAverage_eq, setLAverage_eq]
  refine h4.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC₂.le
  rw [add_div]
  refine add_le_add le_rfl ((one_le_div (by positivity)).2 (pow_le_one₀ he.le (by linarith)))

end Moser

end EllipticRegularity

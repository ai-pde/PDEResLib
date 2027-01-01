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
theorem energy_pointwise {e lam Lam B η m w p DD DE Db g : ℝ} (hη0 : 0 ≤ η) (he : 0 < e)
    (hlam : 0 < lam) (hw : 0 < w) (hD : lam * p ^ 2 ≤ DD) (hE : DE ≤ 2 * η * g * (Lam * p))
    (hb : Db ≤ p * B) (hm : 2 * g * Lam + η * B ≤ m) (hp : 0 ≤ p) :
    η ^ 2 * (-e * w ^ (-e - 1) * DD) + w ^ (-e) * DE + η ^ 2 * (w ^ (-e) * Db) ≤
      -(e * lam / 2) * (η ^ 2 * (w ^ (-e - 1) * p ^ 2)) +
        m ^ 2 / (2 * (e * lam)) * w ^ (1 - e) := by
  have hc : 0 < e * lam := by positivity
  set v := w ^ (1 - e)
  have hv : 0 < v := by positivity
  rw [show -e = 1 - e - 1 by ring, Real.rpow_sub_one hw.ne', Real.rpow_sub_one hw.ne',
    show w ^ (1 - e) = v from rfl]
  have h1 := mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ η ^ 2 * (e * (v / w / w)))
  have h2 := mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ v / w)
  have h3 := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ η ^ 2 * (v / w))
  have h4 := mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ η * (v / w) * p)
  -- Young's inequality
  have h5 : 0 ≤ v * (e * lam * (η * p / w) - m) ^ 2 / (2 * (e * lam)) := by positivity
  have h6 : v * (e * lam * (η * p / w) - m) ^ 2 / (2 * (e * lam)) =
      e * lam / 2 * (η ^ 2 * (v / w / w * p ^ 2)) + m ^ 2 / (2 * (e * lam)) * v -
        m * (η * (v / w) * p) := by
    field_simp
    ring
  linarith

variable {d : ℕ+}

/-- Nonpositive powers of a function `u ≥ a > 0` are bounded: `|u^r| ≤ a^r` a.e. for `r ≤ 0`. -/
theorem ae_norm_rpow_le_of_ae_ge {α : Type*} [MeasurableSpace α] {ν : Measure α} {u : α → ℝ}
    {a r : ℝ} (ha : 0 < a) (hua : ∀ᵐ y ∂ν, a ≤ u y) (hr : r ≤ 0) :
    ∀ᵐ y ∂ν, ‖u y ^ r‖ ≤ a ^ r := hua.mono fun y hy ↦ by
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (ha.le.trans hy) _)]
  exact Real.rpow_le_rpow_of_nonpos ha hy hr

/-- Powers `u^r`, `r ≤ 1`, of an integrable function `u ≥ a > 0` are integrable. -/
theorem integrable_rpow_of_ae_ge {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {u : α → ℝ} (hu : Integrable u ν) {a r : ℝ} (ha : 0 < a)
    (hua : ∀ᵐ y ∂ν, a ≤ u y) (hr : r ≤ 1) : Integrable (fun y ↦ u y ^ r) ν :=
  (hu.bdd_mul (hu.1.aemeasurable.pow_const (r - 1)).aestronglyMeasurable
    (ae_norm_rpow_le_of_ae_ge ha hua (sub_nonpos.2 hr))).congr (hua.mono fun y hy ↦ by
      have h0 : u y ≠ 0 := (ha.trans_le hy).ne'
      simp only [Real.rpow_sub_one h0, div_mul_cancel₀ _ h0])

/-- **The energy inequality for small powers of supersolutions, with a cutoff**: if `u ≥ a > 0` is a
supersolution in `Ω` and `0 < e ≤ 1`, then
`∫ η² u^{−e−1} |∇u|² ≤ (m / (e lam))² ∫ u^{1−e}` for every cutoff `0 ≤ η ≤ 1` in `Ω` with
`2 |∇η| |Lam| + B ≤ m`. Both integrals are finite. -/
theorem integral_sq_mul_rpow_mul_le_of_isWeakSupersolution
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤)
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {u η : EuclideanSpace ℝ (Fin d) → ℝ}
    {lam Lam B a e m : ℝ} (hlam : 0 < lam) (hu : IsWeakSupersolution Ω A b 0 0 u)
    (hA : IsEllipticWithDrift Ω lam Lam B A b) (ha : 0 < a)
    (hua : ∀ᵐ y ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), a ≤ u y) (he : 0 < e)
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hηΩ : tsupport η ⊆ Ω)
    (hηI : ∀ y, η y ∈ Icc (0 : ℝ) 1) (hm : ∀ y, 2 * ‖fderiv ℝ η y‖ * |Lam| + B ≤ m) :
    Integrable (fun y ↦ η y ^ 2 * (u y ^ (-e - 1) * ‖weakFDeriv volume Ω u y‖ ^ 2))
        (volume.restrict Ω) ∧
      ∫ y in Ω, η y ^ 2 * (u y ^ (-e - 1) * ‖weakFDeriv volume Ω u y‖ ^ 2) ≤
        (m / (e * lam)) ^ 2 * ∫ y in Ω, u y ^ (1 - e) := by
  set ν := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 hΩ
  have hupow (r : ℝ) : AEStronglyMeasurable (fun y ↦ u y ^ r) ν :=
    (hu.1.aestronglyMeasurable.aemeasurable.pow_const r).aestronglyMeasurable
  have hbdd {r : ℝ} (hr : r ≤ 0) := ae_norm_rpow_le_of_ae_ge ha hua hr
  have hηb : ∀ᵐ y ∂ν, ‖η y ^ 2‖ ≤ 1 := ae_of_all _ fun y ↦ by
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_one₀ (hηI y).1 (hηI y).2
  have hηm : AEStronglyMeasurable (fun y ↦ η y ^ 2) ν :=
    (hη.continuous.pow 2).aestronglyMeasurable
  have hφc := hηc.comp_left (g := fun t : ℝ ↦ t ^ 2) (by simp)
  -- the weak inequality with the test function `η² u^{−e}`
  have htest := hu.integral_comp_nonneg hΩ hA.elliptic hA.aestronglyMeasurable_drift hA.drift_le
    hua (k := fun t ↦ t ^ (-e)) (k' := fun t ↦ -e * t ^ (-e - 1)) (C := e * a ^ (-e - 1))
    (fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (ha.trans_le ht).ne'))
    (continuousOn_const.mul (continuousOn_id.rpow_const fun t ht ↦ Or.inl (ha.trans_le ht).ne'))
    (fun t ht ↦ by
      rw [abs_mul, abs_neg, abs_of_pos he, abs_of_nonneg (Real.rpow_nonneg (ha.le.trans ht) _)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha ht (by linarith)) he.le)
    (fun t ht ↦ Real.rpow_nonneg (ha.le.trans ht) _) (φ := fun y ↦ η y ^ 2) (hη.pow 2) hφc
    ((tsupport_comp_subset (g := fun t : ℝ ↦ t ^ 2) (by simp) η).trans hηΩ)
    (fun y ↦ sq_nonneg _)
  set Du := weakFDeriv volume Ω u
  have hDuL : MemLp Du 2 ν := hu.1.memLp_weakFDeriv le_rfl
  -- integrability
  have hI1 := (((hA.elliptic.integrable_flux hu.1 hDuL).bdd_mul (hupow (-e - 1))
    (hbdd (by linarith))).const_mul (-e)).bdd_mul hηm hηb
  have hI2 := (hA.elliptic.integrable_flux hu.1 ((((hη.pow 2).continuous_fderiv
    (by simp)).memLp_of_hasCompactSupport (hφc.fderiv ℝ)).restrict _)).bdd_mul (hupow (-e))
      (hbdd (by linarith))
  have hI3 := (((memLp_drift hA.aestronglyMeasurable_drift hA.drift_le hu.1).integrable
    one_le_two).bdd_mul (hupow (-e)) (hbdd (by linarith))).bdd_mul hηm hηb
  simp only [← mul_assoc (-e)] at hI1
  have hJ1 : Integrable (fun y ↦ η y ^ 2 * (u y ^ (-e - 1) * ‖Du y‖ ^ 2)) ν :=
    (((hDuL.integrable_norm_pow two_ne_zero)).bdd_mul (hupow _)
      (hbdd (by linarith))).bdd_mul hηm hηb
  have hJ2 : Integrable (fun y ↦ u y ^ (1 - e)) ν :=
    integrable_rpow_of_ae_ge (hu.1.memLp.integrable one_le_two) ha hua (by linarith)
  refine ⟨hJ1, ?_⟩
  -- the pointwise inequality, integrated
  have h1 := htest.trans (integral_mono_ae ((hI1.add hI2).add hI3)
    ((hJ1.const_mul (-(e * lam / 2))).add (hJ2.const_mul (m ^ 2 / (2 * (e * lam))))) ?_)
  · rw [Pi.add_def, integral_add (hJ1.const_mul _) (hJ2.const_mul _), integral_const_mul,
      integral_const_mul] at h1
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < e * lam / 2)
    rw [show e * lam / 2 * ((m / (e * lam)) ^ 2 * ∫ y, u y ^ (1 - e) ∂ν) =
      m ^ 2 / (2 * (e * lam)) * ∫ y, u y ^ (1 - e) ∂ν by field_simp]
    linarith
  filter_upwards [hua, hA.elliptic.ae_mul_sq_le_weakFDeriv_apply u, hA.elliptic.upper, hA.drift_le]
    with y h1 h2 h3 h4
  have hflux := (A y).le_of_opNorm_le (h3.trans (le_abs_self _)) (weakGrad Ω u y)
  rw [norm_weakGrad] at hflux
  have hη0 := (hηI y).1
  refine energy_pointwise (Lam := |Lam|) (B := B) (g := ‖fderiv ℝ η y‖) hη0 he hlam
    (ha.trans_le h1) h2 ?_ ((le_abs_self _).trans ((Du y).le_opNorm_of_le h4))
    ((add_le_add le_rfl (mul_le_of_le_one_left hA.bound_nonneg (hηI y).2)).trans (hm y))
    (norm_nonneg _)
  · have hDφ : fderiv ℝ (fun y ↦ η y ^ 2) y = (2 * η y) • fderiv ℝ η y := by
      simpa using ((hη.differentiable (by simp)) y).hasFDerivAt.pow 2 |>.fderiv
    rw [hDφ, smul_apply, smul_eq_mul, mul_assoc (2 * η y)]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((fderiv ℝ η y).le_opNorm_of_le hflux))
      (by positivity)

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
  have hδ : 0 < R - ρ := sub_pos.2 hρR
  have he0 : 0 < 1 - s := by linarith
  have hm (y : EuclideanSpace ℝ (Fin d)) :
      2 * ‖fderiv ℝ η y‖ * |Lam| + B ≤ (2 * C₀ * |Lam| + |κ|) / (R - ρ) := by
    rw [le_div_iff₀ hδ, add_mul, mul_right_comm]
    refine add_le_add ?_ (((mul_le_mul_of_nonneg_left (by linarith) hA.bound_nonneg).trans
      hκ).trans (le_abs_self _))
    have := (le_div_iff₀ hδ).1 (hDη y)
    rw [mul_assoc 2]
    gcongr
  have : IsFiniteMeasure (volume.restrict (ball x R)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  obtain ⟨hJ1, hmain⟩ := integral_sq_mul_rpow_mul_le_of_isWeakSupersolution measure_ball_lt_top.ne
    hlam hu hA ha hua he0 hη hηc hηR hηI hm
  have hJ2 := integrable_rpow_of_ae_ge (hu.1.memLp.integrable one_le_two) ha hua hs1.le
  rw [show -(1 - s) - 1 = s - 2 by ring] at hJ1 hmain
  rw [sub_sub_cancel] at hmain
  set Du := weakFDeriv volume ⟨ball x R, isOpen_ball⟩ u
  have hu0 := hua.mono fun y hy ↦ ha.trans_le hy
  calc ∫⁻ y in ball x ρ, ENNReal.ofReal (u y ^ (s - 2) * ‖Du y‖ ^ 2)
      = ∫⁻ y in ball x ρ, ENNReal.ofReal (η y ^ 2 * (u y ^ (s - 2) * ‖Du y‖ ^ 2)) :=
        setLIntegral_congr_fun measurableSet_ball fun y hy ↦ by
          rw [hη1 y hy, one_pow, one_mul]
    _ ≤ ∫⁻ y in ball x R, ENNReal.ofReal (η y ^ 2 * (u y ^ (s - 2) * ‖Du y‖ ^ 2)) :=
        lintegral_mono_set (ball_subset_ball hρR.le)
    _ = ENNReal.ofReal (∫ y in ball x R, η y ^ 2 * (u y ^ (s - 2) * ‖Du y‖ ^ 2)) :=
        (ofReal_integral_eq_lintegral_ofReal hJ1 (hu0.mono fun y hy ↦ by
          dsimp only [Pi.zero_apply]; positivity)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hmain
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity), ofReal_integral_eq_lintegral_ofReal hJ2
          (hu0.mono fun y hy ↦ Real.rpow_nonneg hy.le _), Real.rpow_neg hδ.le, Real.rpow_two]
        congr 2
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

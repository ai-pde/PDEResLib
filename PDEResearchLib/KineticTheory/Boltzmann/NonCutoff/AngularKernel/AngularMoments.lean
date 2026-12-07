import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.AngularKernel.KernelClasses
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.WeakForm.SignedForm
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Angular moments under the tail bound

For a kernel with the angular tail bound `∫_x^π sin^{d−2}θ b(cos θ) dθ ≤ C x^{−2s}`
(`HasAngularTailBound K s C`, `s < 1`) we prove, by the layer-cake formula, the angular estimates
used in He 2018 §2, with constants depending only on `d`, `s` and `C`:

* `∫_0^y θ^a b(cos θ) sin^{d−2}θ dθ ≤ C (a/(a − 2s)) y^{a−2s}` for `a > 2s`
  (`HasAngularTailBound.lintegral_Ioc_rpow_mul_le`);
* `∫ b(cos θ) min(|v′ − v|², r²) dσ ≤ c C r^{2−2s} |v − v⋆|^{2s}`
  (`HasAngularTailBound.lintegral_sphere_min_le`), which contains He (2.9) and (2.13)
  (`lintegral_sphere_le_mul_sq_le`, the small deviations `|v′ − v| ≤ r`) and He (2.11)
  (`lintegral_sphere_gt_le`, the large deviations `|v′ − v| > r`); here
  `|v′ − v| = |v − v⋆| sin(θ/2)` and `c = angularMomentConst d s`;
* the total cross-section of the truncation `b 1_{θ > ε}` is `≤ |S^{d−2}| C ε^{−2s}`
  (`lintegral_sphere_angularTruncation_le`), and `∫ b θ^a dσ < ∞` for `a > 2s`;
* finite momentum transfer (`HasAngularTailBound.hasFiniteMomentumTransfer`) and the bound
  `w(z) ≤ c C Φ(|z|) min(|z|², |z|^{2s})` on the remainder weight of `Boltzmann/WeakForm`
  (`HasAngularTailBound.remainderWeight_le`);
* the truncation theorems and the assembly lemmas of `Boltzmann/WeakForm` and
  `NonCutoff/SignedForm` with the moment `f(v⋆) g(v) |Φ(|z|)| (|z| + |z|^{2s})`, and the assembly
  over the whole class: a bound proved for every cutoff, forward-supported kernel with tail
  constant `C` holds for `K` (`HasAngularTailBound.norm_signedWeakCollision_le_of_forall`).

## Hypotheses

Only the tail bound with `s < 1` (and `d ≥ 2` for the sphere forms); no forward support, no lower
bound and no `s > 0` (He 2018 assumes the two-sided bound (A2), `0 < s < 1`, `d = 3`).
-/

open MeasureTheory Real Set Filter Topology Metric
open scoped RealInnerProductSpace ENNReal NNReal

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

variable {d : ℕ}

/-! ### Layer cake -/

/-- `∫_0^y t^r dt = y^{r+1}/(r+1)`, `r > −1`, as a lower integral. -/
private theorem lintegral_Ioc_rpow {r y : ℝ} (hr : -1 < r) (hy : 0 ≤ y) :
    ∫⁻ t in Ioc 0 y, ENNReal.ofReal (t ^ r) = ENNReal.ofReal (y ^ (r + 1) / (r + 1)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (intervalIntegral.intervalIntegrable_rpow' hr).1
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using rpow_nonneg ht.1.le _),
    ← intervalIntegral.integral_of_le hy, integral_rpow (Or.inl hr),
    zero_rpow (by linarith : r + 1 ≠ 0), sub_zero]

/-- **Layer cake under a tail bound**: if `∫_x^y g ≤ C x^{−p}` for `0 < x < y`, then for
`a > max(p, 0)`, `∫_0^y θ^a g(θ) dθ ≤ C (a/(a − p)) y^{a−p}`. -/
theorem lintegral_Ioc_rpow_mul_le_of_tail {g : ℝ → ℝ≥0∞} (hg : Measurable g) {a p y : ℝ}
    (ha : 0 < a) (hap : p < a) (hy : 0 < y) {C : ℝ≥0}
    (htail : ∀ x ∈ Ioo 0 y, ∫⁻ θ in Ioc x y, g θ ≤ C * ENNReal.ofReal (x ^ (-p))) :
    ∫⁻ θ in Ioc 0 y, ENNReal.ofReal (θ ^ a) * g θ ≤
      C * ENNReal.ofReal (a / (a - p) * y ^ (a - p)) := by
  set ν := (volume.restrict (Ioc 0 y)).withDensity g
  have h1 : ∫⁻ θ in Ioc 0 y, ENNReal.ofReal (θ ^ a) * g θ =
      ∫⁻ θ, ENNReal.ofReal (id θ ^ a) ∂ν := by
    rw [lintegral_withDensity_eq_lintegral_mul _ hg (by fun_prop)]
    simp only [Pi.mul_apply, id, mul_comm]
  have hnn : 0 ≤ᵐ[ν] id := (withDensity_absolutelyContinuous _ _).ae_le
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ using hθ.1.le)
  have hbound : ∀ t ∈ Ioi (0 : ℝ), ν {θ | t < id θ} * ENNReal.ofReal (t ^ (a - 1)) ≤
      (Ioc 0 y).indicator (fun t => C * ENNReal.ofReal (t ^ (a - p - 1))) t := by
    intro t ht
    have hset : {θ : ℝ | t < id θ} = Ioi t := rfl
    rw [hset, withDensity_apply _ measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
    rcases lt_or_ge t y with hty | hty
    · have hI : Ioi t ∩ Ioc 0 y = Ioc t y := by
        ext θ
        simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
        constructor
        · rintro ⟨h1, -, h3⟩
          exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩
          exact ⟨h1, (mem_Ioi.1 ht).trans h1, h3⟩
      rw [indicator_of_mem (show t ∈ Ioc 0 y from ⟨ht, hty.le⟩), hI]
      calc (∫⁻ θ in Ioc t y, g θ) * ENNReal.ofReal (t ^ (a - 1))
          ≤ C * ENNReal.ofReal (t ^ (-p)) * ENNReal.ofReal (t ^ (a - 1)) :=
            mul_le_mul_left (htail t ⟨ht, hty⟩) _
        _ = C * ENNReal.ofReal (t ^ (a - p - 1)) := by
            rw [mul_assoc, ← ENNReal.ofReal_mul (rpow_nonneg (le_of_lt ht) _),
              ← rpow_add ht, show -p + (a - 1) = a - p - 1 by ring]
    · have hI : Ioi t ∩ Ioc 0 y = ∅ := by
        ext θ
        simp only [mem_inter_iff, mem_Ioi, mem_Ioc, mem_empty_iff_false, iff_false]
        rintro ⟨h1, -, h3⟩
        linarith
      rw [hI, Measure.restrict_empty, lintegral_zero_measure, zero_mul]
      exact bot_le
  rw [h1, lintegral_rpow_eq_lintegral_meas_lt_mul ν hnn measurable_id.aemeasurable ha]
  calc ENNReal.ofReal a * ∫⁻ t in Ioi 0, ν {θ | t < id θ} * ENNReal.ofReal (t ^ (a - 1))
      ≤ ENNReal.ofReal a * ∫⁻ t in Ioi 0,
          (Ioc 0 y).indicator (fun t => C * ENNReal.ofReal (t ^ (a - p - 1))) t :=
        mul_le_mul_right (setLIntegral_mono' measurableSet_Ioi hbound) _
    _ = ENNReal.ofReal a * (C * ENNReal.ofReal (y ^ (a - p) / (a - p))) := by
        rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
          inter_eq_left.2 Ioc_subset_Ioi_self, lintegral_const_mul _ (by fun_prop),
          lintegral_Ioc_rpow (by linarith) hy.le, show a - p - 1 + 1 = a - p by ring]
    _ = C * ENNReal.ofReal (a / (a - p) * y ^ (a - p)) := by
        rw [mul_left_comm, ← ENNReal.ofReal_mul ha.le]
        congr 2
        ring

/-! ### Angular moments in `θ` -/

/-- `(1 − cos θ)/2 = sin²(θ/2) ≥ θ²/π²` on `[0, π]` (Jordan's inequality). -/
private theorem sq_div_pi_sq_le_one_sub_cos_div_two {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) :
    θ ^ 2 / π ^ 2 ≤ (1 - cos θ) / 2 := by
  have hs := mul_le_sin (x := θ / 2) (by linarith) (by linarith)
  have hcos : cos θ = 1 - 2 * sin (θ / 2) ^ 2 := by
    have := cos_sq (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at this
    nlinarith [sin_sq_add_cos_sq (θ / 2)]
  have hθπ : θ / π = 2 / π * (θ / 2) := by field_simp
  rw [hcos, show θ ^ 2 / π ^ 2 = (θ / π) ^ 2 by ring, hθπ]
  nlinarith [pow_le_pow_left₀ (by positivity) hs 2]

/-- `(1 − cos θ)/2 ≤ θ²/4`. -/
private theorem one_sub_cos_div_two_le (θ : ℝ) : (1 - cos θ) / 2 ≤ θ ^ 2 / 4 := by
  linarith [one_sub_sq_div_two_le_cos (x := θ)]

/-- If `K.ang` is measurable, then the map `fun θ => ENNReal.ofReal (sin θ ^ (d - 2) * K.ang (cos
θ))` is measurable. -/
private theorem measurable_angDensity {K : CollisionKernel d} (hb : Measurable K.ang) :
    Measurable fun θ => ENNReal.ofReal (sin θ ^ (d - 2) * K.ang (cos θ)) :=
  ((continuous_sin.measurable.pow_const _).mul (hb.comp continuous_cos.measurable)).ennreal_ofReal

/-- The constant of the minimum moment in `θ`. -/
private def thetaMomentConst (s : ℝ) : ℝ := π ^ (2 - 2 * s) / (4 * (1 - s)) + 2 ^ (-2 * s)

/-- The constant `|S^{d−2}| (π^{2−2s}/(4(1 − s)) + 2^{−2s})` of the angular moment bounds
(`HasAngularTailBound.lintegral_sphere_min_le`); it depends only on `d` and `s`. -/
def angularMomentConst (d : ℕ) (s : ℝ) : ℝ :=
  UnitSphereArea.unitSphereArea (d - 1) * thetaMomentConst s

/-- If `s < 1`, then `angularMomentConst d s` is nonnegative. -/
theorem angularMomentConst_nonneg {s : ℝ} (hs : s < 1) : 0 ≤ angularMomentConst d s :=
  mul_nonneg (UnitSphereArea.unitSphereArea_nonneg _)
    (add_nonneg (div_nonneg (by positivity) (by linarith)) (by positivity))

namespace HasAngularTailBound

variable {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0}

/-- **Moments near `θ = 0`**: `∫_0^y θ^a sin^{d−2}θ b(cos θ) dθ ≤ C (a/(a − 2s)) y^{a−2s}` for
`a > 2s` (He 2018, the `θ²`-moment of (2.9), (2.13) and of Lemma 2.1, Step 2). -/
theorem lintegral_Ioc_rpow_mul_le (h : HasAngularTailBound K s C) {a y : ℝ} (ha : 0 < a)
    (has : 2 * s < a) (hy : y ∈ Ioc 0 π) :
    ∫⁻ θ in Ioc 0 y, ENNReal.ofReal (θ ^ a) * ENNReal.ofReal (sin θ ^ (d - 2) * K.ang (cos θ)) ≤
      C * ENNReal.ofReal (a / (a - 2 * s) * y ^ (a - 2 * s)) :=
  lintegral_Ioc_rpow_mul_le_of_tail (measurable_angDensity h.measurable_ang) ha has hy.1
    fun x hx => (lintegral_mono_set (Ioc_subset_Ioc_right hy.2)).trans (by
      simpa only [neg_mul] using h.lintegral_Ioc_le x ⟨hx.1, hx.2.le.trans hy.2⟩)

/-- The minimum moment in `θ`:
`∫_0^π min((1 − cos θ)/2, ρ²) sin^{d−2}θ b(cos θ) dθ ≤ C c_s ρ^{2−2s}`. -/
private theorem lintegral_Ioo_min_mul_le (h : HasAngularTailBound K s C) (hs : s < 1) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ∫⁻ θ in Ioo 0 π, ENNReal.ofReal (min ((1 - cos θ) / 2) (ρ ^ 2)) *
        ENNReal.ofReal (sin θ ^ (d - 2) * K.ang (cos θ)) ≤
      C * ENNReal.ofReal (thetaMomentConst s * ρ ^ (2 - 2 * s)) := by
  set G : ℝ → ℝ≥0∞ := fun θ => ENNReal.ofReal (sin θ ^ (d - 2) * K.ang (cos θ))
  have hG : Measurable G := measurable_angDensity h.measurable_ang
  set y := min (π * ρ) π
  have hy : y ∈ Ioc 0 π := ⟨lt_min (by positivity) pi_pos, min_le_right _ _⟩
  set A : ℝ → ℝ≥0∞ := (Ioc 0 y).indicator fun θ => ENNReal.ofReal (1 / 4) *
    (ENNReal.ofReal (θ ^ (2 : ℝ)) * G θ)
  set B : ℝ → ℝ≥0∞ := (Ioc (2 * ρ) π).indicator fun θ => ENNReal.ofReal (ρ ^ 2) * G θ
  have hA : Measurable A := (measurable_const.mul
    ((by fun_prop : Measurable fun θ : ℝ => ENNReal.ofReal (θ ^ (2 : ℝ))).mul hG)).indicator
    measurableSet_Ioc
  -- pointwise splitting of the minimum
  have hpt : ∀ θ ∈ Ioo 0 π, ENNReal.ofReal (min ((1 - cos θ) / 2) (ρ ^ 2)) * G θ ≤
      A θ + B θ := by
    intro θ hθ
    have hlo := sq_div_pi_sq_le_one_sub_cos_div_two hθ.1.le hθ.2.le
    have hhi := one_sub_cos_div_two_le θ
    rcases le_or_gt ((1 - cos θ) / 2) (ρ ^ 2) with hq | hq
    · have hθy : θ ∈ Ioc 0 y := by
        refine ⟨hθ.1, le_min ?_ hθ.2.le⟩
        have h1 : θ ^ 2 ≤ (π * ρ) ^ 2 := by
          have := hlo.trans hq
          rw [div_le_iff₀ (by positivity)] at this
          nlinarith
        exact (pow_le_pow_iff_left₀ hθ.1.le (by positivity) two_ne_zero).1 h1
      have hAθ : A θ = ENNReal.ofReal (1 / 4 * θ ^ 2) * G θ := by
        simp only [A]
        rw [indicator_of_mem hθy, rpow_two, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
      refine le_add_right ?_
      rw [hAθ]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans
        (by linarith))) _
    · have hθB : θ ∈ Ioc (2 * ρ) π := by
        refine ⟨?_, hθ.2.le⟩
        have h1 : (2 * ρ) ^ 2 < θ ^ 2 := by nlinarith
        exact lt_of_pow_lt_pow_left₀ 2 hθ.1.le h1
      have hBθ : B θ = ENNReal.ofReal (ρ ^ 2) * G θ := by
        simp only [B]
        rw [indicator_of_mem hθB]
      refine le_add_left ?_
      rw [hBθ]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (min_le_right _ _)) _
  -- the two pieces
  have h1 : ∫⁻ θ, A θ ≤ C * ENNReal.ofReal (1 / 4 * (2 / (2 - 2 * s) * y ^ (2 - 2 * s))) := by
    rw [lintegral_indicator measurableSet_Ioc, lintegral_const_mul _ (by
      exact (by fun_prop : Measurable fun θ : ℝ => ENNReal.ofReal (θ ^ (2 : ℝ))).mul hG)]
    calc ENNReal.ofReal (1 / 4) * ∫⁻ θ in Ioc 0 y, ENNReal.ofReal (θ ^ (2 : ℝ)) * G θ
        ≤ ENNReal.ofReal (1 / 4) * (C * ENNReal.ofReal (2 / (2 - 2 * s) * y ^ (2 - 2 * s))) :=
          mul_le_mul_right (h.lintegral_Ioc_rpow_mul_le two_pos (by linarith) hy) _
      _ = _ := by rw [mul_left_comm, ← ENNReal.ofReal_mul (by norm_num)]
  have h2 : ∫⁻ θ, B θ ≤ C * ENNReal.ofReal (ρ ^ 2 * (2 * ρ) ^ (-2 * s)) := by
    rw [lintegral_indicator measurableSet_Ioc, lintegral_const_mul _ hG]
    rcases le_or_gt (2 * ρ) π with h2ρ | h2ρ
    · calc ENNReal.ofReal (ρ ^ 2) * ∫⁻ θ in Ioc (2 * ρ) π, G θ
          ≤ ENNReal.ofReal (ρ ^ 2) * (C * ENNReal.ofReal ((2 * ρ) ^ (-2 * s))) :=
            mul_le_mul_right (h.lintegral_Ioc_le _ ⟨by positivity, h2ρ⟩) _
        _ = _ := by rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity)]
    · rw [Ioc_eq_empty (not_lt.2 h2ρ.le), Measure.restrict_empty, lintegral_zero_measure,
        mul_zero]
      exact bot_le
  -- the constants
  have hreal : 1 / 4 * (2 / (2 - 2 * s) * y ^ (2 - 2 * s)) + ρ ^ 2 * (2 * ρ) ^ (-2 * s) ≤
      thetaMomentConst s * ρ ^ (2 - 2 * s) := by
    have hy' : y ^ (2 - 2 * s) ≤ π ^ (2 - 2 * s) * ρ ^ (2 - 2 * s) := by
      rw [← mul_rpow pi_pos.le hρ.le]
      exact rpow_le_rpow hy.1.le (min_le_left _ _) (by linarith)
    have hρ' : ρ ^ 2 * (2 * ρ) ^ (-2 * s) = 2 ^ (-2 * s) * ρ ^ (2 - 2 * s) := by
      rw [mul_rpow (by norm_num) hρ.le, ← rpow_natCast, show (2 - 2 * s) = (2 : ℕ) + -2 * s by
        push_cast; ring, rpow_add hρ]
      ring
    have hs1 : 0 < 1 - s := by linarith
    rw [hρ', thetaMomentConst, add_mul]
    refine add_le_add_left ?_ _
    calc 1 / 4 * (2 / (2 - 2 * s) * y ^ (2 - 2 * s)) = y ^ (2 - 2 * s) / (4 * (1 - s)) := by
          field_simp
      _ ≤ π ^ (2 - 2 * s) * ρ ^ (2 - 2 * s) / (4 * (1 - s)) :=
          div_le_div_of_nonneg_right hy' (by positivity)
      _ = π ^ (2 - 2 * s) / (4 * (1 - s)) * ρ ^ (2 - 2 * s) := by ring
  calc ∫⁻ θ in Ioo 0 π, ENNReal.ofReal (min ((1 - cos θ) / 2) (ρ ^ 2)) * G θ
      ≤ ∫⁻ θ in Ioo 0 π, A θ + B θ := setLIntegral_mono' measurableSet_Ioo hpt
    _ ≤ ∫⁻ θ, A θ + B θ := setLIntegral_le_lintegral _ _
    _ = (∫⁻ θ, A θ) + ∫⁻ θ, B θ := lintegral_add_left hA _
    _ ≤ C * ENNReal.ofReal (1 / 4 * (2 / (2 - 2 * s) * y ^ (2 - 2 * s))) +
          C * ENNReal.ofReal (ρ ^ 2 * (2 * ρ) ^ (-2 * s)) := add_le_add h1 h2
    _ ≤ C * ENNReal.ofReal (thetaMomentConst s * ρ ^ (2 - 2 * s)) := by
        rw [← mul_add, ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (mul_nonneg
          (div_nonneg (by norm_num) (by linarith)) (rpow_nonneg hy.1.le _))) (by positivity)]
        exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hreal) _

/-! ### Angular moments on the sphere -/

/-- Zonal formula on `Vel d` for lower integrals. -/
private theorem lintegral_sphere_comp_inner (hd : 2 ≤ d) {e : Vel d} (he : ‖e‖ = 1)
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ σ, F ⟪e, (σ : Vel d)⟫ ∂sphereMeasure d =
      ENNReal.ofReal (UnitSphereArea.unitSphereArea (d - 1)) *
        ∫⁻ θ in Ioo 0 π, ENNReal.ofReal (sin θ ^ (d - 2)) * F (cos θ) := by
  have h := PDEResLib.lintegral_toSphere_comp_inner (E := Vel d) (by simpa using hd) he hF
  rw [finrank_euclideanSpace_fin] at h
  exact h

/-- `fun σ : sphere (0 : Vel d) 1 => ⟪e, (σ : Vel d)⟫` is measurable. -/
private theorem measurable_inner_sphere (e : Vel d) :
    Measurable fun σ : sphere (0 : Vel d) 1 => ⟪e, (σ : Vel d)⟫ :=
  (continuous_const.inner continuous_subtype_val).measurable

/-- If `θ ∈ Ioo 0 π`, then `sin θ ^ (d - 2)` is nonnegative. -/
private theorem sin_pow_nonneg_of_mem {θ : ℝ} (hθ : θ ∈ Ioo 0 π) : 0 ≤ sin θ ^ (d - 2) :=
  pow_nonneg (sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2.le) _

/-- **Minimum moment** (unit direction `e`):
`∫ b(⟪e, σ⟫) min((1 − ⟪e, σ⟫)/2, ρ²) dσ ≤ c C ρ^{2−2s}`, `c = angularMomentConst d s`. -/
theorem lintegral_sphere_min_le (h : HasAngularTailBound K s C) (hd : 2 ≤ d) (hs : s < 1)
    {e : Vel d} (he : ‖e‖ = 1) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫⁻ σ, ENNReal.ofReal (K.ang ⟪e, (σ : Vel d)⟫ * min ((1 - ⟪e, (σ : Vel d)⟫) / 2) (ρ ^ 2))
        ∂sphereMeasure d ≤ C * ENNReal.ofReal (angularMomentConst d s * ρ ^ (2 - 2 * s)) := by
  rw [lintegral_sphere_comp_inner hd he (F := fun t => ENNReal.ofReal (K.ang t *
    min ((1 - t) / 2) (ρ ^ 2))) ((h.measurable_ang.mul (by fun_prop)).ennreal_ofReal)]
  rw [setLIntegral_congr_fun measurableSet_Ioo (g := fun θ => ENNReal.ofReal
    (min ((1 - cos θ) / 2) (ρ ^ 2)) * ENNReal.ofReal (sin θ ^ (d - 2) * K.ang (cos θ)))
    fun θ hθ => by
      simp only
      rw [← ENNReal.ofReal_mul (sin_pow_nonneg_of_mem hθ), ← ENNReal.ofReal_mul
        (le_min (by linarith [cos_le_one θ]) (sq_nonneg ρ))]
      congr 1
      ring]
  calc ENNReal.ofReal (UnitSphereArea.unitSphereArea (d - 1)) * ∫⁻ θ in Ioo 0 π,
        ENNReal.ofReal (min ((1 - cos θ) / 2) (ρ ^ 2)) *
          ENNReal.ofReal (sin θ ^ (d - 2) * K.ang (cos θ))
      ≤ ENNReal.ofReal (UnitSphereArea.unitSphereArea (d - 1)) *
          (C * ENNReal.ofReal (thetaMomentConst s * ρ ^ (2 - 2 * s))) :=
        mul_le_mul_right (h.lintegral_Ioo_min_mul_le hs hρ) _
    _ = _ := by
        rw [mul_left_comm, ← ENNReal.ofReal_mul (UnitSphereArea.unitSphereArea_nonneg _),
          angularMomentConst, mul_assoc]

/-- **Minimum moment** in the collision variables: with `|z⁻| = |v′ − v| = |z| sin(θ/2)`,
`∫ b(⟪ẑ, σ⟫) min(|v′ − v|², r²) dσ ≤ c C r^{2−2s} |z|^{2s}` (He 2018, (2.9) and (2.11)
together). -/
theorem lintegral_sphere_min_postVelStar_le (h : HasAngularTailBound K s C) (hd : 2 ≤ d)
    (hs : s < 1) (z : Vel d) {r : ℝ} (hr : 0 < r) :
    ∫⁻ σ, ENNReal.ofReal (K.ang (⟪z, (σ : Vel d)⟫ / ‖z‖) *
        min (‖postVelStar z 0 σ‖ ^ 2) (r ^ 2)) ∂sphereMeasure d ≤
      C * ENNReal.ofReal (angularMomentConst d s * r ^ (2 - 2 * s) * ‖z‖ ^ (2 * s)) := by
  rcases eq_or_ne z 0 with rfl | hz
  · have h0 : ∀ σ : sphere (0 : Vel d) 1, ENNReal.ofReal (K.ang (⟪(0 : Vel d), (σ : Vel d)⟫ /
        ‖(0 : Vel d)‖) * min (‖postVelStar 0 0 (σ : Vel d)‖ ^ 2) (r ^ 2)) = 0 := fun σ => by
      have : postVelStar (0 : Vel d) 0 σ = 0 := by simp [postVelStar]
      rw [this, norm_zero, min_eq_left (by simpa using sq_nonneg r)]
      simp
    simp only [h0, lintegral_zero]
    exact bot_le
  have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
  set e := ‖z‖⁻¹ • z
  have he : ‖e‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hz
  have hpt : ∀ σ : sphere (0 : Vel d) 1, ENNReal.ofReal (K.ang (⟪z, (σ : Vel d)⟫ / ‖z‖) *
      min (‖postVelStar z 0 σ‖ ^ 2) (r ^ 2)) = ENNReal.ofReal (‖z‖ ^ 2) *
        ENNReal.ofReal (K.ang ⟪e, (σ : Vel d)⟫ *
          min ((1 - ⟪e, (σ : Vel d)⟫) / 2) ((r / ‖z‖) ^ 2)) := fun σ => by
    rw [← ENNReal.ofReal_mul (sq_nonneg _), norm_postVelStar_zero_sq_eq z
      (norm_eq_of_mem_sphere σ), inner_div_norm_eq_inner_inv_smul]
    congr 1
    have hr2 : r ^ 2 = ‖z‖ ^ 2 * (r / ‖z‖) ^ 2 := by field_simp
    rw [hr2, show ‖z‖ ^ 2 * (1 - ⟪e, (σ : Vel d)⟫) / 2 = ‖z‖ ^ 2 * ((1 - ⟪e, (σ : Vel d)⟫) / 2)
      by ring, ← mul_min_of_nonneg _ _ (sq_nonneg _)]
    ring
  simp only [hpt]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc ENNReal.ofReal (‖z‖ ^ 2) * ∫⁻ σ, ENNReal.ofReal (K.ang ⟪e, (σ : Vel d)⟫ *
        min ((1 - ⟪e, (σ : Vel d)⟫) / 2) ((r / ‖z‖) ^ 2)) ∂sphereMeasure d
      ≤ ENNReal.ofReal (‖z‖ ^ 2) *
          (C * ENNReal.ofReal (angularMomentConst d s * (r / ‖z‖) ^ (2 - 2 * s))) :=
        mul_le_mul_right (h.lintegral_sphere_min_le hd hs he (div_pos hr hz')) _
    _ = _ := by
        have key : ‖z‖ ^ 2 * (r / ‖z‖) ^ (2 - 2 * s) = r ^ (2 - 2 * s) * ‖z‖ ^ (2 * s) := by
          rw [div_rpow hr.le hz'.le, rpow_sub hz' (2 : ℝ) (2 * s), rpow_two]
          field_simp
        rw [mul_left_comm, ← ENNReal.ofReal_mul (sq_nonneg _)]
        congr 2
        linear_combination (angularMomentConst d s) * key

/-- The full second angular moment of the collision displacement. -/
theorem lintegral_sphere_postVelStar_sq_le
    {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hd : 2 ≤ d) (hs : s < 1) (z : Vel d) :
    (∫⁻ σ : sphere (0 : Vel d) 1,
      ENNReal.ofReal (K.ang (⟪z, (σ : Vel d)⟫ / ‖z‖) * ‖postVelStar z 0 σ‖ ^ 2)
        ∂sphereMeasure d) ≤
      C * ENNReal.ofReal (angularMomentConst d s * ‖z‖ ^ 2) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [postVelStar]
  have hz₀ : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have he := h.lintegral_sphere_min_postVelStar_le hd hs z hz₀
  simp_rw [min_eq_left (pow_le_pow_left₀ (norm_nonneg _)
    (norm_postVelStar_zero_le z (norm_eq_of_mem_sphere _)) 2)] at he
  have hpow : ‖z‖ ^ (2 - 2 * s) * ‖z‖ ^ (2 * s) = ‖z‖ ^ 2 := by
    rw [← rpow_add hz₀, sub_add_cancel, rpow_two]
  simpa only [mul_assoc, hpow] using he

/-- A local lower bound on the angular kernel controls the fractional
weight at large relative frequencies. The angular cutoff may be anywhere
below the band used in the estimate. -/
theorem exists_lintegral_sphere_min_postVelStar_ge_of_local_lower
    (K : CollisionKernel d) (hb : Measurable K.ang) (hd : 2 ≤ d) {s a c : ℝ}
    (hs : 0 ≤ s) (ha : 0 < a) (haπ : a < π) (hc : 0 < c)
    (hlow : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ sin θ ^ (d - 2) * K.ang (cos θ)) :
    ∃ D : ℝ, 0 < D ∧ ∀ (ξ : Vel d), a⁻¹ ≤ ‖ξ‖ → ∀ η < (2 * ‖ξ‖)⁻¹,
      ENNReal.ofReal (D * ‖ξ‖ ^ (2 * s)) ≤
        ∫⁻ σ : sphere (0 : Vel d) 1,
          ENNReal.ofReal ((K.angularTruncation η).ang (⟪ξ, (σ : Vel d)⟫ / ‖ξ‖) *
            min (‖postVelStar ξ 0 σ‖ ^ 2) 1) ∂sphereMeasure d := by
  let M : ℝ := min ((4 * π ^ 2)⁻¹) 1
  have hM : 0 < M := lt_min (by positivity) one_pos
  let P := UnitSphereArea.unitSphereArea (d - 1)
  have hP : 0 < P := by
    dsimp only [P]
    rw [UnitSphereArea.unitSphereArea_eq _ (by omega)]
    exact div_pos (mul_pos two_pos (rpow_pos_of_pos pi_pos _)) (Gamma_pos_of_pos
      (div_pos (Nat.cast_pos.2 (by omega)) two_pos))
  refine ⟨P * (c * M / 2), by positivity, fun ξ hξ η hη => ?_⟩
  have hr : 0 < ‖ξ‖ := (inv_pos.mpr ha).trans_le hξ
  let R := K.angularTruncation η
  let t : ℝ := ‖ξ‖⁻¹
  have ht : 0 < t := inv_pos.mpr hr
  have hta : t ≤ a := by rwa [show t = ‖ξ‖⁻¹ from rfl, inv_le_comm₀ hr ha]
  let e := ‖ξ‖⁻¹ • ξ
  have he : ‖e‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) (norm_pos_iff.mp hr)
  let F (x : ℝ) := ENNReal.ofReal (R.ang x * min (‖ξ‖ ^ 2 * ((1 - x) / 2)) 1)
  have hF : Measurable F := ((K.measurable_angularTruncation_ang hb η).mul
    (by fun_prop)).ennreal_ofReal
  have heq (σ : sphere (0 : Vel d) 1) : F ⟪e, (σ : Vel d)⟫ =
      ENNReal.ofReal (R.ang (⟪ξ, (σ : Vel d)⟫ / ‖ξ‖) *
        min (‖postVelStar ξ 0 σ‖ ^ 2) 1) := by
    rw [norm_postVelStar_zero_sq_eq ξ (norm_eq_of_mem_sphere σ),
      inner_div_norm_eq_inner_inv_smul]
    simp only [F, e, mul_div_assoc]
  change _ ≤ ∫⁻ σ : sphere (0 : Vel d) 1,
    ENNReal.ofReal (R.ang (⟪ξ, (σ : Vel d)⟫ / ‖ξ‖) *
      min (‖postVelStar ξ 0 σ‖ ^ 2) 1) ∂sphereMeasure d
  rw [← lintegral_congr heq]
  rw [lintegral_sphere_comp_inner hd he hF]
  have htp : t < π := hta.trans_lt haπ
  have hηt : η < t / 2 := by
    dsimp [t]
    rwa [mul_inv_rev, show ‖ξ‖⁻¹ * (2 : ℝ)⁻¹ = ‖ξ‖⁻¹ / 2 by ring] at hη
  have hpow : t ^ (-1 - 2 * s) * (t / 2) = ‖ξ‖ ^ (2 * s) / 2 := by
    rw [show t = ‖ξ‖⁻¹ from rfl, inv_rpow hr.le, ← rpow_neg hr.le]
    rw [show -(-1 - 2 * s) = 2 * s + 1 by ring, rpow_add hr, rpow_one]
    field_simp
  have hconst : 0 ≤ c * M * t ^ (-1 - 2 * s) := by positivity
  have hbound (θ : ℝ) (hθ : θ ∈ Ioc (t / 2) t) :
      ENNReal.ofReal (c * M * t ^ (-1 - 2 * s)) ≤
        ENNReal.ofReal (sin θ ^ (d - 2)) * F (cos θ) := by
    have hθ₀ : 0 < θ := (by positivity : 0 < t / 2).trans hθ.1
    have hθπ : θ < π := hθ.2.trans_lt htp
    have hR : R.ang (cos θ) = K.ang (cos θ) := by
      change (if η < arccos (cos θ) then K.ang (cos θ) else 0) = K.ang (cos θ)
      rw [arccos_cos hθ₀.le hθπ.le, if_pos (hηt.trans hθ.1)]
    have hsq : (4 * π ^ 2)⁻¹ ≤ ‖ξ‖ ^ 2 * ((1 - cos θ) / 2) := by
      have he₀ : ‖ξ‖ ^ 2 * ((t / 2) ^ 2 / π ^ 2) = (4 * π ^ 2)⁻¹ := by
        dsimp only [t]
        field_simp
        norm_num
      rw [← he₀]
      exact mul_le_mul_of_nonneg_left
        ((div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hθ.1.le 2)
          (sq_nonneg _)).trans (sq_div_pi_sq_le_one_sub_cos_div_two hθ₀.le hθπ.le))
        (sq_nonneg _)
    have hm : M ≤ min (‖ξ‖ ^ 2 * ((1 - cos θ) / 2)) 1 :=
      min_le_min hsq le_rfl
    have hdec : t ^ (-1 - 2 * s) ≤ θ ^ (-1 - 2 * s) :=
      rpow_le_rpow_of_nonpos hθ₀ hθ.2 (by linarith)
    dsimp only [F]
    rw [hR, ← ENNReal.ofReal_mul (sin_pow_nonneg_of_mem ⟨hθ₀, hθπ⟩), ← mul_assoc]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = (c * t ^ (-1 - 2 * s)) * M := by ring
      _ ≤ _ := mul_le_mul ((mul_le_mul_of_nonneg_left hdec hc.le).trans
        (hlow θ ⟨hθ₀, hθ.2.trans hta⟩)) hm hM.le
        (mul_nonneg (sin_pow_nonneg_of_mem ⟨hθ₀, hθπ⟩) (K.ang_nonneg _))
  have hsub : Ioc (t / 2) t ⊆ Ioo 0 π := fun θ hθ =>
    ⟨(by positivity : 0 < t / 2).trans hθ.1, hθ.2.trans_lt htp⟩
  have hvol : ENNReal.ofReal (t / 2) = volume (Ioc (t / 2) t) := by
    rw [Real.volume_Ioc, show t - t / 2 = t / 2 by ring]
  calc
    _ = ENNReal.ofReal P *
        (ENNReal.ofReal (c * M * t ^ (-1 - 2 * s)) * volume (Ioc (t / 2) t)) := by
      rw [← hvol, ← ENNReal.ofReal_mul hconst, ← ENNReal.ofReal_mul hP.le]
      congr 1
      linear_combination P * (c * M) * hpow.symm
    _ ≤ _ := by
      apply mul_le_mul_right
      rw [← setLIntegral_const]
      exact (setLIntegral_mono' measurableSet_Ioc hbound).trans (lintegral_mono_set hsub)

/-- **Large deviations** (He 2018, (2.11)): `∫_{|v′−v| > r} b(⟪ẑ, σ⟫) dσ ≤ c C r^{−2s} |z|^{2s}`. -/
theorem lintegral_sphere_gt_le (h : HasAngularTailBound K s C) (hd : 2 ≤ d) (hs : s < 1)
    (z : Vel d) {r : ℝ} (hr : 0 < r) :
    ∫⁻ σ, (if r < ‖postVelStar z 0 σ‖ then ENNReal.ofReal (K.ang (⟪z, (σ : Vel d)⟫ / ‖z‖))
        else 0) ∂sphereMeasure d ≤
      C * ENNReal.ofReal (angularMomentConst d s * r ^ (-2 * s) * ‖z‖ ^ (2 * s)) := by
  have hpt : ∀ σ : sphere (0 : Vel d) 1,
      (if r < ‖postVelStar z 0 σ‖ then ENNReal.ofReal (K.ang (⟪z, (σ : Vel d)⟫ / ‖z‖)) else 0) ≤
        ENNReal.ofReal ((r ^ 2)⁻¹) * ENNReal.ofReal (K.ang (⟪z, (σ : Vel d)⟫ / ‖z‖) *
          min (‖postVelStar z 0 σ‖ ^ 2) (r ^ 2)) := fun σ => by
    split_ifs with hlt
    · rw [min_eq_right (pow_le_pow_left₀ hr.le hlt.le 2), ← ENNReal.ofReal_mul (by positivity)]
      refine le_of_eq (congrArg ENNReal.ofReal ?_)
      field_simp
    · exact bot_le
  calc _ ≤ ∫⁻ σ, ENNReal.ofReal ((r ^ 2)⁻¹) * ENNReal.ofReal (K.ang (⟪z, (σ : Vel d)⟫ / ‖z‖) *
          min (‖postVelStar z 0 σ‖ ^ 2) (r ^ 2)) ∂sphereMeasure d := lintegral_mono hpt
    _ ≤ ENNReal.ofReal ((r ^ 2)⁻¹) *
          (C * ENNReal.ofReal (angularMomentConst d s * r ^ (2 - 2 * s) * ‖z‖ ^ (2 * s))) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_right (h.lintegral_sphere_min_postVelStar_le hd hs z hr) _
    _ = _ := by
        rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        rw [show 2 - 2 * s = ((2 : ℕ) : ℝ) + -2 * s by push_cast; ring, rpow_add hr,
          rpow_natCast]
        field_simp

/-- **Small deviations** (He 2018, (2.9), (2.13)):
`∫_{|v′−v| ≤ r} b(⟪ẑ, σ⟫) |v′ − v|² dσ ≤ c C r^{2−2s} |z|^{2s}`. -/
theorem lintegral_sphere_le_mul_sq_le (h : HasAngularTailBound K s C) (hd : 2 ≤ d) (hs : s < 1)
    (z : Vel d) {r : ℝ} (hr : 0 < r) :
    ∫⁻ σ, (if ‖postVelStar z 0 σ‖ ≤ r then ENNReal.ofReal (K.ang (⟪z, (σ : Vel d)⟫ / ‖z‖) *
        ‖postVelStar z 0 σ‖ ^ 2) else 0) ∂sphereMeasure d ≤
      C * ENNReal.ofReal (angularMomentConst d s * r ^ (2 - 2 * s) * ‖z‖ ^ (2 * s)) := by
  refine (lintegral_mono fun σ => ?_).trans (h.lintegral_sphere_min_postVelStar_le hd hs z hr)
  split_ifs with hle
  · rw [min_eq_left (pow_le_pow_left₀ (norm_nonneg _) hle 2)]
  · exact bot_le

/-- **Total cross-section of the truncation** (He 2018, (2.11) in `θ`):
`∫ b(⟪e, σ⟫) 1_{θ > ε} dσ ≤ |S^{d−2}| C ε^{−2s}`. -/
theorem lintegral_sphere_angularTruncation_le (h : HasAngularTailBound K s C) (hd : 2 ≤ d)
    {e : Vel d} (he : ‖e‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ σ, ENNReal.ofReal ((K.angularTruncation ε).ang ⟪e, (σ : Vel d)⟫) ∂sphereMeasure d ≤
      C * ENNReal.ofReal (UnitSphereArea.unitSphereArea (d - 1) * ε ^ (-2 * s)) := by
  set G : ℝ → ℝ≥0∞ := fun θ => ENNReal.ofReal (sin θ ^ (d - 2) * K.ang (cos θ))
  rw [lintegral_sphere_comp_inner hd he
    (K.measurable_angularTruncation_ang h.measurable_ang ε).ennreal_ofReal]
  have hpt : ∀ θ ∈ Ioo 0 π, ENNReal.ofReal (sin θ ^ (d - 2)) *
      ENNReal.ofReal ((K.angularTruncation ε).ang (cos θ)) ≤ (Ioc ε π).indicator G θ := by
    intro θ hθ
    simp only [CollisionKernel.angularTruncation, Boltzmann.angularTruncation,
      arccos_cos hθ.1.le hθ.2.le]
    split_ifs with hlt
    · rw [indicator_of_mem (show θ ∈ Ioc ε π from ⟨hlt, hθ.2.le⟩), ← ENNReal.ofReal_mul
        (sin_pow_nonneg_of_mem hθ)]
    · simp
  have hI : ∫⁻ θ in Ioc ε π, G θ ≤ C * ENNReal.ofReal (ε ^ (-2 * s)) := by
    rcases le_or_gt ε π with hεπ | hεπ
    · exact h.lintegral_Ioc_le ε ⟨hε, hεπ⟩
    · rw [Ioc_eq_empty (not_lt.2 hεπ.le), Measure.restrict_empty, lintegral_zero_measure]
      exact bot_le
  calc ENNReal.ofReal (UnitSphereArea.unitSphereArea (d - 1)) * ∫⁻ θ in Ioo 0 π,
        ENNReal.ofReal (sin θ ^ (d - 2)) * ENNReal.ofReal ((K.angularTruncation ε).ang (cos θ))
      ≤ ENNReal.ofReal (UnitSphereArea.unitSphereArea (d - 1)) *
          (C * ENNReal.ofReal (ε ^ (-2 * s))) := by
        refine mul_le_mul_right (((setLIntegral_mono' measurableSet_Ioo hpt).trans
          (setLIntegral_le_lintegral _ _)).trans ?_) _
        rwa [lintegral_indicator measurableSet_Ioc]
    _ = _ := by
        rw [mul_left_comm, ← ENNReal.ofReal_mul (UnitSphereArea.unitSphereArea_nonneg _)]

/-- **Angular moments of order `a > 2s`**: `∫ b(⟪e, σ⟫) θ^a dσ ≤ |S^{d−2}| C (a/(a − 2s)) π^{a−2s}`,
`θ = arccos ⟪e, σ⟫`. -/
theorem lintegral_sphere_arccos_rpow_le (h : HasAngularTailBound K s C) (hd : 2 ≤ d)
    {e : Vel d} (he : ‖e‖ = 1) {a : ℝ} (ha : 0 < a) (has : 2 * s < a) :
    ∫⁻ σ, ENNReal.ofReal (K.ang ⟪e, (σ : Vel d)⟫ * arccos ⟪e, (σ : Vel d)⟫ ^ a)
        ∂sphereMeasure d ≤
      C * ENNReal.ofReal (UnitSphereArea.unitSphereArea (d - 1) *
        (a / (a - 2 * s) * π ^ (a - 2 * s))) := by
  rw [lintegral_sphere_comp_inner hd he (F := fun t => ENNReal.ofReal (K.ang t * arccos t ^ a))
    ((h.measurable_ang.mul (continuous_arccos.measurable.pow_const a)).ennreal_ofReal)]
  rw [setLIntegral_congr_fun measurableSet_Ioo (g := fun θ => ENNReal.ofReal (θ ^ a) *
    ENNReal.ofReal (sin θ ^ (d - 2) * K.ang (cos θ))) fun θ hθ => by
      simp only
      rw [arccos_cos hθ.1.le hθ.2.le, ← ENNReal.ofReal_mul (sin_pow_nonneg_of_mem hθ),
        ← ENNReal.ofReal_mul (rpow_nonneg hθ.1.le _)]
      congr 1
      ring]
  calc ENNReal.ofReal (UnitSphereArea.unitSphereArea (d - 1)) * ∫⁻ θ in Ioo 0 π,
        ENNReal.ofReal (θ ^ a) * ENNReal.ofReal (sin θ ^ (d - 2) * K.ang (cos θ))
      ≤ ENNReal.ofReal (UnitSphereArea.unitSphereArea (d - 1)) *
          (C * ENNReal.ofReal (a / (a - 2 * s) * π ^ (a - 2 * s))) :=
        mul_le_mul_right ((lintegral_mono_set Ioo_subset_Ioc_self).trans
          (h.lintegral_Ioc_rpow_mul_le ha has ⟨pi_pos, le_rfl⟩)) _
    _ = _ := by
        rw [mul_left_comm, ← ENNReal.ofReal_mul (UnitSphereArea.unitSphereArea_nonneg _)]

/-! ### Finite momentum transfer and the remainder weight -/

/-- The tail bound with `s < 1` implies **finite momentum transfer** (ADVW (10)). -/
theorem hasFiniteMomentumTransfer (h : HasAngularTailBound K s C) (hd : 2 ≤ d) (hs : s < 1) :
    HasFiniteMomentumTransfer K where
  measurable_ang := h.measurable_ang
  integrable e he := by
    have hle : ∀ σ : sphere (0 : Vel d) 1, |⟪e, (σ : Vel d)⟫| ≤ 1 := fun σ =>
      (abs_real_inner_le_norm _ _).trans (by rw [he, norm_eq_of_mem_sphere σ, one_mul])
    have hpt : ∀ σ : sphere (0 : Vel d) 1,
        ENNReal.ofReal (K.ang ⟪e, (σ : Vel d)⟫ * (1 - ⟪e, (σ : Vel d)⟫)) = ENNReal.ofReal 2 *
          ENNReal.ofReal (K.ang ⟪e, (σ : Vel d)⟫ * min ((1 - ⟪e, (σ : Vel d)⟫) / 2) (1 ^ 2)) :=
      fun σ => by
        rw [min_eq_left (by linarith [(abs_le.1 (hle σ)).1]), ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        ring
    refine ⟨((h.measurable_ang.comp (measurable_inner_sphere e)).mul
      (measurable_const.sub (measurable_inner_sphere e))).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun σ => mul_nonneg (K.ang_nonneg _)
      (by linarith [(abs_le.1 (hle σ)).2]))]
    simp only [hpt]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((h.lintegral_sphere_min_le hd hs he
      one_pos).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top))

/-- **Remainder weight** (the bound flagged in `Boltzmann/WeakForm`):
`w(z) = ∫ B min(|v′ − v|², 1) dσ ≤ c C Φ(|z|) min(|z|², |z|^{2s})`, `c = angularMomentConst d s`.
For `Φ = |z|^γ` this is the order `|z|^γ min(|z|², |z|^{2s})` of AMUXY 2010. -/
theorem remainderWeight_le (h : HasAngularTailBound K s C) (hd : 2 ≤ d) (hs : s < 1)
    (z : Vel d) : remainderWeight K z ≤
      C * angularMomentConst d s * (K.kin ‖z‖ * min (‖z‖ ^ 2) (‖z‖ ^ (2 * s))) := by
  have hc := angularMomentConst_nonneg (d := d) hs
  have hm : Measurable fun σ : sphere (0 : Vel d) 1 =>
      K.ang (⟪z, (σ : Vel d)⟫ / ‖z‖) * min (‖postVelStar z 0 σ‖ ^ 2) 1 :=
    (h.measurable_ang.comp ((measurable_inner_sphere z).div_const _)).mul (by fun_prop)
  have hnn : ∀ σ : sphere (0 : Vel d) 1,
      0 ≤ K.ang (⟪z, (σ : Vel d)⟫ / ‖z‖) * min (‖postVelStar z 0 σ‖ ^ 2) 1 := fun σ =>
    mul_nonneg (K.ang_nonneg _) (le_min (sq_nonneg _) zero_le_one)
  -- `w = Φ(|z|) (∫⁻ b min(|z⁻|², 1)).toReal`
  have hw : remainderWeight K z = K.kin ‖z‖ * (∫⁻ σ, ENNReal.ofReal
      (K.ang (⟪z, (σ : Vel d)⟫ / ‖z‖) * min (‖postVelStar z 0 σ‖ ^ 2) 1)
        ∂sphereMeasure d).toReal := by
    rw [remainderWeight_eq_kin_mul, remainderWeight]
    simp only [CollisionKernel.angularKernel_B]
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hm.aestronglyMeasurable]
  -- the two bounds on the angular integral
  have h1 : ∫⁻ σ, ENNReal.ofReal (K.ang (⟪z, (σ : Vel d)⟫ / ‖z‖) *
      min (‖postVelStar z 0 σ‖ ^ 2) 1) ∂sphereMeasure d ≤
        ENNReal.ofReal (C * angularMomentConst d s * ‖z‖ ^ (2 * s)) := by
    have := h.lintegral_sphere_min_postVelStar_le hd hs z one_pos
    simp only [one_pow, one_rpow, mul_one] at this
    refine this.trans_eq ?_
    rw [mul_assoc (C : ℝ), ENNReal.ofReal_mul (p := (C : ℝ)) C.2, ENNReal.ofReal_coe_nnreal]
  have h2 : ∫⁻ σ, ENNReal.ofReal (K.ang (⟪z, (σ : Vel d)⟫ / ‖z‖) *
      min (‖postVelStar z 0 σ‖ ^ 2) 1) ∂sphereMeasure d ≤
        ENNReal.ofReal (C * angularMomentConst d s * ‖z‖ ^ 2) := by
    rcases eq_or_ne z 0 with rfl | hz
    · have h0 : ∀ σ : sphere (0 : Vel d) 1, ENNReal.ofReal (K.ang (⟪(0 : Vel d), (σ : Vel d)⟫ /
          ‖(0 : Vel d)‖) * min (‖postVelStar 0 0 (σ : Vel d)‖ ^ 2) 1) = 0 := fun σ => by
        have : postVelStar (0 : Vel d) 0 σ = 0 := by simp [postVelStar]
        simp [this]
      simp only [h0, lintegral_zero]
      exact bot_le
    set e := ‖z‖⁻¹ • z
    have he : ‖e‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hz
    have hpt : ∀ σ : sphere (0 : Vel d) 1, ENNReal.ofReal (K.ang (⟪z, (σ : Vel d)⟫ / ‖z‖) *
        min (‖postVelStar z 0 σ‖ ^ 2) 1) ≤ ENNReal.ofReal (‖z‖ ^ 2) *
          ENNReal.ofReal (K.ang ⟪e, (σ : Vel d)⟫ *
            min ((1 - ⟪e, (σ : Vel d)⟫) / 2) (1 ^ 2)) := fun σ => by
      have hσ := norm_eq_of_mem_sphere σ
      have h1e : |⟪e, (σ : Vel d)⟫| ≤ 1 :=
        (abs_real_inner_le_norm _ _).trans (by rw [he, hσ, one_mul])
      rw [← ENNReal.ofReal_mul (sq_nonneg _), one_pow,
        min_eq_left (by linarith [(abs_le.1 h1e).1] : (1 - ⟪e, (σ : Vel d)⟫) / 2 ≤ 1)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [inner_div_norm_eq_inner_inv_smul]
      calc K.ang ⟪e, (σ : Vel d)⟫ * min (‖postVelStar z 0 σ‖ ^ 2) 1
          ≤ K.ang ⟪e, (σ : Vel d)⟫ * ‖postVelStar z 0 σ‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (K.ang_nonneg _)
        _ = _ := by
            rw [norm_postVelStar_zero_sq_eq z hσ, inner_div_norm_eq_inner_inv_smul]
            ring
    calc _ ≤ ∫⁻ σ, ENNReal.ofReal (‖z‖ ^ 2) * ENNReal.ofReal (K.ang ⟪e, (σ : Vel d)⟫ *
          min ((1 - ⟪e, (σ : Vel d)⟫) / 2) (1 ^ 2)) ∂sphereMeasure d := lintegral_mono hpt
      _ ≤ ENNReal.ofReal (‖z‖ ^ 2) *
            (C * ENNReal.ofReal (angularMomentConst d s * 1 ^ (2 - 2 * s))) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact mul_le_mul_right (h.lintegral_sphere_min_le hd hs he one_pos) _
      _ = _ := by
          rw [one_rpow, mul_one, mul_assoc (C : ℝ), ENNReal.ofReal_mul (p := (C : ℝ)) C.2,
            ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_mul hc]
          ring
  have hk := K.kin_nonneg ‖z‖
  rw [hw, mul_min_of_nonneg _ _ hk, mul_min_of_nonneg _ _ (by positivity)]
  refine le_min ?_ ?_
  · calc K.kin ‖z‖ * _ ≤ K.kin ‖z‖ * (C * angularMomentConst d s * ‖z‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal (by positivity) h2) hk
      _ = _ := by ring
  · calc K.kin ‖z‖ * _ ≤ K.kin ‖z‖ * (C * angularMomentConst d s * ‖z‖ ^ (2 * s)) :=
          mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal (by positivity) h1) hk
      _ = _ := by ring

/-! ### Truncation limits and assembly under the tail bound -/

/-- The angular part of the collision kernel inherits the angular tail estimate. -/
theorem angularKernel (h : HasAngularTailBound K s C) :
    HasAngularTailBound K.angularKernel s C :=
  ⟨h.measurable_ang, h.lintegral_Ioc_le⟩

/-- `(1 + r⁻¹) min(r², r^{2s}) ≤ r + r^{2s}` for `s ≤ 1`. -/
private theorem one_add_inv_mul_min_le {r : ℝ} (hr : 0 ≤ r) (hs : s ≤ 1) :
    (1 + r⁻¹) * min (r ^ 2) (r ^ (2 * s)) ≤ r + r ^ (2 * s) := by
  rcases hr.eq_or_lt with rfl | hr
  · rw [inv_zero, add_zero, one_mul, zero_add]
    exact (min_le_left _ _).trans (by rw [zero_pow two_ne_zero]; exact rpow_nonneg le_rfl _)
  rcases le_or_gt r 1 with h1 | h1
  · have h2 : r ^ 2 ≤ r ^ (2 * s) := by
      rw [← rpow_two]
      exact rpow_le_rpow_of_exponent_ge hr h1 (by linarith)
    calc (1 + r⁻¹) * min (r ^ 2) (r ^ (2 * s)) ≤ (1 + r⁻¹) * r ^ 2 :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ = r ^ 2 + r := by field_simp
      _ ≤ _ := by linarith
  · have h2 : r ^ (2 * s - 1) ≤ r :=
      (rpow_le_rpow_of_exponent_le h1.le (by linarith : 2 * s - 1 ≤ 1)).trans_eq (rpow_one r)
    calc (1 + r⁻¹) * min (r ^ 2) (r ^ (2 * s)) ≤ (1 + r⁻¹) * r ^ (2 * s) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = r ^ (2 * s) + r ^ (2 * s - 1) := by rw [rpow_sub_one hr.ne']; field_simp
      _ ≤ _ := by linarith

/-- `(1 + |z|⁻¹) w(z) ≤ c C Φ(|z|)(|z| + |z|^{2s})`. -/
private theorem one_add_inv_mul_remainderWeight_le (h : HasAngularTailBound K s C)
    (hd : 2 ≤ d) (hs : s < 1) (z : Vel d) :
    (1 + ‖z‖⁻¹) * remainderWeight K z ≤
      C * angularMomentConst d s * (K.kin ‖z‖ * (‖z‖ + ‖z‖ ^ (2 * s))) := by
  have hc := angularMomentConst_nonneg (d := d) hs
  calc (1 + ‖z‖⁻¹) * remainderWeight K z ≤ (1 + ‖z‖⁻¹) *
        (C * angularMomentConst d s * (K.kin ‖z‖ * min (‖z‖ ^ 2) (‖z‖ ^ (2 * s)))) :=
        mul_le_mul_of_nonneg_left (h.remainderWeight_le hd hs z) (by positivity)
    _ = C * angularMomentConst d s * K.kin ‖z‖ *
          ((1 + ‖z‖⁻¹) * min (‖z‖ ^ 2) (‖z‖ ^ (2 * s))) := by ring
    _ ≤ C * angularMomentConst d s * K.kin ‖z‖ * (‖z‖ + ‖z‖ ^ (2 * s)) :=
        mul_le_mul_of_nonneg_left (one_add_inv_mul_min_le (norm_nonneg _) hs.le)
          (mul_nonneg (by positivity) (K.kin_nonneg _))
    _ = _ := by ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f g : Vel d → ℝ} {φ : Vel d → E} {C₀ C₁ : ℝ} {L : ℝ≥0} {Φ : ℝ → ℝ}

/-- **Truncation theorem under the tail bound**: the hypothesis of
`Boltzmann.tendsto_weakCollision_angularTruncation` follows from
`f(v⋆) g(v) Φ(|z|)(|z| + |z|^{2s}) ∈ L¹` (the moment order of AMUXY 2010 Thm 2.1). -/
theorem tendsto_weakCollision_angularTruncation (h : HasAngularTailBound K s C) (hd : 2 ≤ d)
    (hs : s < 1) (hk : Measurable K.kin) (hf : AEMeasurable f) (hg : AEMeasurable g)
    (hφ : Differentiable ℝ φ) (hφ₀ : ∀ v, ‖φ v‖ ≤ C₀) (hφ₁ : ∀ v, ‖fderiv ℝ φ v‖ ≤ C₁)
    (hφ₂ : LipschitzWith L (fderiv ℝ φ))
    (hfg : Integrable (fun p : Vel d × Vel d => f p.2 * g p.1 *
      (K.kin ‖p.1 - p.2‖ * (‖p.1 - p.2‖ + ‖p.1 - p.2‖ ^ (2 * s))))) :
    Tendsto (fun ε => Cutoff.weakCollision (K.angularTruncation ε) f g φ) (𝓝[>] 0)
      (𝓝 (weakCollision K f g φ)) := by
  refine Boltzmann.tendsto_weakCollision_angularTruncation (h.hasFiniteMomentumTransfer hd hs)
    hk hf hg hφ hφ₀ hφ₁ hφ₂ ?_
  have hm : Measurable fun p : Vel d × Vel d => p.1 - p.2 := measurable_fst.sub measurable_snd
  refine (hfg.norm.const_mul (C * angularMomentConst d s)).mono'
    (((hf.comp_snd.mul hg.comp_fst).mul ((measurable_const.add hm.norm.inv).mul
      ((measurable_remainderWeight K hk h.measurable_ang).comp hm)).aemeasurable)
      ).aestronglyMeasurable (ae_of_all _ fun p => ?_)
  have hw := remainderWeight_nonneg K (p.1 - p.2)
  rw [norm_mul (f p.2 * g p.1), norm_mul (f p.2 * g p.1),
    Real.norm_of_nonneg (mul_nonneg (by positivity) hw),
    Real.norm_of_nonneg (mul_nonneg (K.kin_nonneg _) (by positivity))]
  calc ‖f p.2 * g p.1‖ * ((1 + ‖p.1 - p.2‖⁻¹) * remainderWeight K (p.1 - p.2))
      ≤ ‖f p.2 * g p.1‖ * (C * angularMomentConst d s *
          (K.kin ‖p.1 - p.2‖ * (‖p.1 - p.2‖ + ‖p.1 - p.2‖ ^ (2 * s)))) :=
        mul_le_mul_of_nonneg_left (one_add_inv_mul_remainderWeight_le h hd hs _) (norm_nonneg _)
    _ = _ := by ring

/-- An integrable power moment controls the signed remainder weight. -/
theorem integrable_signed_remainderWeight_of_moment (h : HasAngularTailBound K s C)
    (hd : 2 ≤ d) (hs : s < 1) (hΦ : Measurable Φ) (hf : AEMeasurable f) (hg : AEMeasurable g)
    (hfg : Integrable (fun p : Vel d × Vel d => f p.2 * g p.1 *
      (Φ ‖p.1 - p.2‖ * (‖p.1 - p.2‖ + ‖p.1 - p.2‖ ^ (2 * s))))) :
    Integrable (fun p : Vel d × Vel d => f p.2 * g p.1 *
      (Φ ‖p.1 - p.2‖ * ((1 + ‖p.1 - p.2‖⁻¹) *
        remainderWeight K.angularKernel (p.1 - p.2)))) (volume.prod volume) := by
  have hm : Measurable fun p : Vel d × Vel d => p.1 - p.2 := measurable_fst.sub measurable_snd
  refine (hfg.norm.const_mul (C * angularMomentConst d s)).mono'
    (((hf.comp_snd.mul hg.comp_fst).mul ((hΦ.comp hm.norm).mul
      ((measurable_const.add hm.norm.inv).mul ((measurable_remainderWeight K.angularKernel
        measurable_const h.measurable_ang).comp hm))).aemeasurable)
      ).aestronglyMeasurable (ae_of_all _ fun p => ?_)
  have hw := remainderWeight_nonneg K.angularKernel (p.1 - p.2)
  have key := one_add_inv_mul_remainderWeight_le h.angularKernel hd hs (p.1 - p.2)
  simp only [CollisionKernel.angularKernel_kin, one_mul] at key
  rw [norm_mul (f p.2 * g p.1), norm_mul (f p.2 * g p.1), norm_mul (Φ _), norm_mul (Φ _),
    Real.norm_of_nonneg (mul_nonneg (by positivity) hw),
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ‖p.1 - p.2‖ + ‖p.1 - p.2‖ ^ (2 * s))]
  calc ‖f p.2 * g p.1‖ * (‖Φ ‖p.1 - p.2‖‖ *
        ((1 + ‖p.1 - p.2‖⁻¹) * remainderWeight K.angularKernel (p.1 - p.2)))
      ≤ ‖f p.2 * g p.1‖ * (‖Φ ‖p.1 - p.2‖‖ * (C * angularMomentConst d s *
          (‖p.1 - p.2‖ + ‖p.1 - p.2‖ ^ (2 * s)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left key (norm_nonneg _))
          (norm_nonneg _)
    _ = _ := by ring

/-- **Truncation theorem for signed kinetic factors under the tail bound**, with the moment
`f(v⋆) g(v) Φ(|z|)(|z| + |z|^{2s}) ∈ L¹`. -/
theorem tendsto_signedWeakCollision_angularTruncation (h : HasAngularTailBound K s C)
    (hd : 2 ≤ d) (hs : s < 1) (hΦ : Measurable Φ) (hf : AEMeasurable f) (hg : AEMeasurable g)
    (hφ : Differentiable ℝ φ) (hφ₀ : ∀ v, ‖φ v‖ ≤ C₀) (hφ₁ : ∀ v, ‖fderiv ℝ φ v‖ ≤ C₁)
    (hφ₂ : LipschitzWith L (fderiv ℝ φ))
    (hfg : Integrable (fun p : Vel d × Vel d => f p.2 * g p.1 *
      (Φ ‖p.1 - p.2‖ * (‖p.1 - p.2‖ + ‖p.1 - p.2‖ ^ (2 * s))))) :
    Tendsto (fun ε => Cutoff.signedWeakCollision (K.angularTruncation ε) Φ f g φ) (𝓝[>] 0)
      (𝓝 (signedWeakCollision K Φ f g φ)) := by
  exact Boltzmann.tendsto_signedWeakCollision_angularTruncation
    (h.hasFiniteMomentumTransfer hd hs) hΦ hf hg hφ hφ₀ hφ₁ hφ₂
    (h.integrable_signed_remainderWeight_of_moment hd hs hΦ hf hg hfg)

/-- **Assembly over the class** (decision H-5): a bound proved for the naive weak forms of all
cutoff, forward-supported kernels with tail constant `C` and kinetic factor `Φ = K.kin` holds for
`weakCollision K`. Here the truncations `b 1_{θ > ε}` are such kernels
(`HasAngularTailBound.angularTruncation`, `IsForwardSupported.angularTruncation`). -/
theorem norm_weakCollision_le_of_forall (h : HasAngularTailBound K s C)
    (hfwd : IsForwardSupported K) (hd : 2 ≤ d) (hs : s < 1) (hk : Measurable K.kin)
    (hf : AEMeasurable f) (hg : AEMeasurable g) (hφ : Differentiable ℝ φ)
    (hφ₀ : ∀ v, ‖φ v‖ ≤ C₀) (hφ₁ : ∀ v, ‖fderiv ℝ φ v‖ ≤ C₁) (hφ₂ : LipschitzWith L (fderiv ℝ φ))
    (hfg : Integrable (fun p : Vel d × Vel d => f p.2 * g p.1 *
      (K.kin ‖p.1 - p.2‖ * (‖p.1 - p.2‖ + ‖p.1 - p.2‖ ^ (2 * s))))) {M : ℝ}
    (hM : ∀ K' : CollisionKernel d, K'.kin = K.kin → HasAngularTailBound K' s C →
      IsForwardSupported K' → Cutoff.IsGradCutoff K' → ‖Cutoff.weakCollision K' f g φ‖ ≤ M) :
    ‖weakCollision K f g φ‖ ≤ M :=
  le_of_tendsto (h.tendsto_weakCollision_angularTruncation hd hs hk hf hg hφ hφ₀ hφ₁ hφ₂
    hfg).norm (eventually_nhdsWithin_of_forall fun ε hε => hM _ rfl (h.angularTruncation ε)
      (hfwd.angularTruncation ε)
      (K.isGradCutoff_angularTruncation (h.hasFiniteMomentumTransfer hd hs) hε))

/-- **Assembly over the class, signed form** (decision H-5): a bound proved for the naive signed
weak forms of all cutoff, forward-supported angular parts with tail constant `C` holds for the
signed weak form. -/
theorem norm_signedWeakCollision_le_of_forall (h : HasAngularTailBound K s C)
    (hfwd : IsForwardSupported K) (hd : 2 ≤ d) (hs : s < 1) (hΦ : Measurable Φ)
    (hf : AEMeasurable f) (hg : AEMeasurable g) (hφ : Differentiable ℝ φ)
    (hφ₀ : ∀ v, ‖φ v‖ ≤ C₀) (hφ₁ : ∀ v, ‖fderiv ℝ φ v‖ ≤ C₁) (hφ₂ : LipschitzWith L (fderiv ℝ φ))
    (hfg : Integrable (fun p : Vel d × Vel d => f p.2 * g p.1 *
      (Φ ‖p.1 - p.2‖ * (‖p.1 - p.2‖ + ‖p.1 - p.2‖ ^ (2 * s))))) {M : ℝ}
    (hM : ∀ K' : CollisionKernel d, HasAngularTailBound K' s C → IsForwardSupported K' →
      Cutoff.IsGradCutoff K' → ‖Cutoff.signedWeakCollision K' Φ f g φ‖ ≤ M) :
    ‖signedWeakCollision K Φ f g φ‖ ≤ M :=
  le_of_tendsto (h.tendsto_signedWeakCollision_angularTruncation hd hs hΦ hf hg hφ hφ₀ hφ₁ hφ₂
    hfg).norm (eventually_nhdsWithin_of_forall fun ε hε => hM _ (h.angularTruncation ε)
      (hfwd.angularTruncation ε)
      (K.isGradCutoff_angularTruncation (h.hasFiniteMomentumTransfer hd hs) hε))

end HasAngularTailBound

end KineticTheory.Boltzmann.NonCutoff

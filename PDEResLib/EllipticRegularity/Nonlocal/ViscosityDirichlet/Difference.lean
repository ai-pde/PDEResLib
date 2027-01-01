import PDEResLib.EllipticRegularity.Nonlocal.ViscosityDirichlet.Continuity

/-!
# The equation for the difference of a subsolution and a supersolution

Let `I` be a translation invariant elliptic nonlocal operator. If `I u ≥ f` and `I v ≤ g` in `Ω` in
the viscosity sense, with `u` upper and `v` lower semicontinuous, then `𝓜⁺_σ (u − v) ≥ f − g` in the
viscosity sense. The comparison principle is the case of a positive maximum of `u − v`; difference
quotients of solutions are another use.

The proof doubles the variables: at a maximum point `(x̂, ŷ)` of
`u(x) − v(y) − φ(x) − a |x − y|²` the increments of `u` at `x̂` and of `v` at `ŷ` are compared for
every displacement. For displacements which leave the region of the test function, the error is
`v(x̂ + z) − v(ŷ + z)`, which tends to zero in `L¹`. No regularization of `u` and `v` is needed.

## Main results

* `IsNonlocalElliptic.le_of_forall_strict`: it suffices to test with strict maxima on small balls.
* `exists_doubling_limit`: maximum points of the doubled function converge to the diagonal.
* `IsNonlocalUpperSub.sub_isNonlocalLowerSuper`: the equation for `u − v`.
* `IsNonlocalUpperSub.sub_isNonlocalLowerSuper_of_modulus`: the same for operators which almost
  commute with translations.

## References

* L. Caffarelli, L. Silvestre, *Regularity theory for fully nonlinear integro-differential
  equations*, Comm. Pure Appl. Math. 62 (2009).
* G. Barles, C. Imbert, *Second-order elliptic integro-differential equations: viscosity solutions'
  theory revisited*, Ann. Inst. H. Poincaré Anal. Non Linéaire 25 (2008).
-/

open MeasureTheory Metric Set Filter Topology

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {σ lam Lam : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
  {I : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
  {f g u v : EuclideanSpace ℝ (Fin d) → ℝ}

/-! ### Strict maxima suffice -/

/-- `∫_{B_r} |y|² |y|^{−d−σ} dy → 0` as `r → 0`. -/
theorem tendsto_integral_ball_kernel_sq (hd : 0 < d) (hσ : σ < 2) :
    Tendsto (fun r ↦ ∫ y in ball (0 : E) r, ‖y‖ ^ 2 * nlKernel d σ y) (𝓝[>] 0) (𝓝 0) := by
  have h2 : 0 < 2 - σ := by linarith
  have h1 : Tendsto (fun r : ℝ ↦ (2 - σ)⁻¹ * (d * volume.real (ball (0 : E) 1) * r ^ (2 - σ)))
      (𝓝[>] 0) (𝓝 0) := by
    have : ContinuousAt (fun r : ℝ ↦ (2 - σ)⁻¹ * (d * volume.real (ball (0 : E) 1) * r ^ (2 - σ)))
        0 := ((Real.continuousAt_rpow_const 0 (2 - σ) (.inr h2.le)).const_mul _).const_mul _
    have h := this.tendsto
    simp only [Real.zero_rpow h2.ne', mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine h1.congr' (eventually_of_mem self_mem_nhdsWithin fun r hr ↦ ?_)
  rw [← integral_ball_kernel_sq hd hσ hr, ← mul_assoc, inv_mul_cancel₀ h2.ne', one_mul]

/-- The function `y ↦ |y − x|²` is `C²`. -/
theorem contDiff_norm_sub_sq (x : E) : ContDiff ℝ 2 fun y : E ↦ ‖y - x‖ ^ 2 :=
  (contDiff_id.sub contDiff_const).norm_sq ℝ

open Classical in
/-- **Strict maxima on small balls suffice**: an inequality `a ≤ I(·)(x)` for the test functions
`φ + |· − x|²` on all small balls gives the inequality for the test function `φ` on `N`. -/
theorem IsNonlocalElliptic.le_of_forall_strict (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2)
    (hl : 0 ≤ lam) (hlL : lam ≤ Lam) (h : IsNonlocalElliptic σ lam Lam Ω I) {x : E} (hx : x ∈ Ω)
    {w φ : E → ℝ} (hw : IntegrableWeighted σ w) {N : Set E} (hN : IsOpen N) (hxN : x ∈ N)
    (hφ : ContDiffOn ℝ 2 φ N) (hM : ∃ M, ∀ y ∈ N, |φ y| ≤ M) (hwφ : ∀ y ∈ N, w y ≤ φ y) {a : ℝ}
    (ha : ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      a ≤ I ((ball x ρ).piecewise (fun y ↦ φ y + ‖y - x‖ ^ 2) w) x) :
    a ≤ I (N.piecewise φ w) x := by
  have hadm := isNonlocalAdmissible_piecewise hσ0 hw hN hxN hφ hM
  have hlim := ((tendsto_integral_ball_kernel_sq hd hσ).const_mul 2).const_mul ((2 - σ) * Lam)
  simp only [mul_zero] at hlim
  have hlim' := hlim.const_add (I (N.piecewise φ w) x)
  rw [add_zero] at hlim'
  obtain ⟨R, hR, hRN⟩ := Metric.isOpen_iff.1 hN x hxN
  obtain ⟨M, hM⟩ := hM
  refine ge_of_tendsto hlim' ?_
  filter_upwards [ha, Ioo_mem_nhdsGT hR] with ρ hρa hρ
  have hsub : ball x ρ ⊆ N := (ball_subset_ball hρ.2.le).trans hRN
  have hadm' : IsNonlocalAdmissible σ
      ((ball x ρ).piecewise (fun y ↦ φ y + ‖y - x‖ ^ 2) w) x := by
    refine isNonlocalAdmissible_piecewise hσ0 hw isOpen_ball (mem_ball_self hρ.1)
      ((hφ.mono hsub).add (contDiff_norm_sub_sq x).contDiffOn) ⟨M + ρ ^ 2, fun y hy ↦ ?_⟩
    refine (abs_add_le _ _).trans (add_le_add (hM y (hsub hy)) ?_)
    rw [abs_of_nonneg (by positivity)]
    rw [mem_ball, dist_eq_norm] at hy
    gcongr
  have hbd : ∀ y z : E, y = x + z ∨ y = x - z →
      (ball x ρ).piecewise (fun y ↦ φ y + ‖y - x‖ ^ 2) w y - N.piecewise φ w y ≤
        (ball (0 : E) ρ).indicator (fun y ↦ ‖y‖ ^ 2) z := fun y z hyz ↦ by
    have e : ‖y - x‖ = ‖z‖ := by
      rcases hyz with rfl | rfl
      · rw [add_sub_cancel_left]
      · rw [sub_sub_cancel_left, norm_neg]
    by_cases hy : y ∈ ball x ρ
    · have hz : z ∈ ball (0 : E) ρ := by
        rw [mem_ball, dist_eq_norm, e] at hy
        simpa using hy
      rw [piecewise_eq_of_mem _ _ _ hy, piecewise_eq_of_mem _ _ _ (hsub hy), indicator_of_mem hz, e]
      linarith
    · rw [piecewise_eq_of_notMem _ _ _ hy]
      have h0 : 0 ≤ (ball (0 : E) ρ).indicator (fun y ↦ ‖y‖ ^ 2) z :=
        indicator_nonneg (fun _ _ ↦ by positivity) z
      by_cases hyN : y ∈ N
      · rw [piecewise_eq_of_mem _ _ _ hyN]
        linarith [hwφ y hyN]
      · rw [piecewise_eq_of_notMem _ _ _ hyN]
        linarith
  have hint := (integrable_indicator_ball_kernel_sq hd hσ hρ.1).const_mul 2
  have h1 := h.sub_le_integral hd hσ0 hσ hl hlL hx hadm' hadm
    (g := fun z ↦ 2 * (ball (0 : E) ρ).indicator (fun y ↦ ‖y‖ ^ 2) z)
    (by simpa only [mul_assoc] using hint)
    (fun z ↦ mul_nonneg zero_le_two (indicator_nonneg (fun _ _ ↦ by positivity) z)) fun z ↦ by
      have b1 := hbd (x + z) z (.inl rfl)
      have b2 := hbd (x - z) z (.inr rfl)
      have b3 : (ball x ρ).piecewise (fun y ↦ φ y + ‖y - x‖ ^ 2) w x = N.piecewise φ w x := by
        rw [piecewise_eq_of_mem _ _ _ (mem_ball_self hρ.1), piecewise_eq_of_mem _ _ _ hxN]
        simp
      simp only [secondDiff]
      rw [b3]
      linarith
  simp only [mul_assoc, integral_const_mul] at h1
  rw [integral_indicator_ball_kernel_sq] at h1
  linarith

/-! ### Doubling of the variables -/

/-- The error of the doubling of variables for the displacement `z`: a quadratic term near the
origin, and the increment of `v` between two translations away from it. -/
def doublingError (v : E → ℝ) (x y : E) (a r ρ : ℝ) (z : E) : ℝ :=
  2 * a * (ball (0 : E) r).indicator (fun z ↦ ‖z‖ ^ 2) z +
    (ball (0 : E) ρ)ᶜ.indicator (fun z ↦ |v (x + z) - v (y + z)|) z

/-- The doubling error is nonnegative. -/
theorem doublingError_nonneg (v : E → ℝ) (x y : E) {a : ℝ} (ha : 0 ≤ a) (r ρ : ℝ) (z : E) :
    0 ≤ doublingError v x y a r ρ z :=
  add_nonneg (mul_nonneg (by positivity) (indicator_nonneg (fun _ _ ↦ by positivity) z))
    (indicator_nonneg (fun _ _ ↦ abs_nonneg _) z)

/-- The doubling error is integrable against the kernel, and its integral. -/
theorem integrable_doublingError (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2)
    (hv : IntegrableWeighted σ v) (x y : E) (a : ℝ) {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) :
    Integrable (fun z ↦ doublingError v x y a r ρ z * nlKernel d σ z) ∧
      ∫ z, doublingError v x y a r ρ z * nlKernel d σ z =
        2 * a * (∫ z in ball (0 : E) r, ‖z‖ ^ 2 * nlKernel d σ z) +
          ∫ z in (ball (0 : E) ρ)ᶜ, |v (x + z) - v (y + z)| * nlKernel d σ z := by
  have i1 := (integrable_indicator_ball_kernel_sq (d := d) hd hσ hr).const_mul (2 * a)
  have i2 : IntegrableOn (fun z ↦ |v (x + z) - v (y + z)| * nlKernel d σ z) (ball 0 ρ)ᶜ := by
    simpa using hv.integrableOn_abs_sub hσ0.le x y hρ (s := 1) (by simp)
  have i2' := (integrable_indicator_iff measurableSet_ball.compl).2 i2
  have e : (fun z ↦ doublingError v x y a r ρ z * nlKernel d σ z) = fun z ↦
      2 * a * ((ball (0 : E) r).indicator (fun z ↦ ‖z‖ ^ 2) z * nlKernel d σ z) +
        (ball (0 : E) ρ)ᶜ.indicator (fun z ↦ |v (x + z) - v (y + z)| * nlKernel d σ z) z := by
    funext z
    rw [doublingError, add_mul, mul_assoc (2 * a)]
    congr 1
    by_cases hz : z ∈ (ball (0 : E) ρ)ᶜ
    · simp only [indicator_of_mem hz]
    · simp only [indicator_of_notMem hz, zero_mul]
  rw [e]
  refine ⟨i1.add i2', ?_⟩
  rw [integral_add i1 i2', integral_const_mul, integral_indicator_ball_kernel_sq,
    integral_indicator measurableSet_ball.compl]

open Classical in
/-- **The increments at a maximum point of the doubled function.** Here `D` is the difference of the
two test configurations at `x` and `y`, and `W` is the test configuration of `u − v`. -/
theorem doubling_increment_le {φ : E → ℝ} {x₀ x y : E} {R r a : ℝ} (hrR : r ≤ R / 2)
    (hx : x ∈ ball x₀ (R / 2)) (hy : y ∈ ball x₀ (R / 2))
    (hwφ : ∀ z ∈ ball x₀ R, u z - v z ≤ φ z) (hc : φ x ≤ u x - v y)
    (hmax : ∀ x' ∈ ball x₀ R, ∀ y' ∈ ball x₀ R,
      u x' - v y' - φ x' - a * ‖x' - y'‖ ^ 2 ≤ u x - v y - φ x - a * ‖x - y‖ ^ 2) (z : E) :
    ((ball x r).piecewise (fun t ↦ u x + φ t - φ x + a * (‖t - y‖ ^ 2 - ‖x - y‖ ^ 2)) u (x + z) -
      (ball y r).piecewise (fun t ↦ v y - a * (‖x - t‖ ^ 2 - ‖x - y‖ ^ 2)) v (y + z)) -
        (ball x₀ R).piecewise φ (fun t ↦ u t - v t) (x + z) ≤
      u x - v y - φ x + doublingError v x y a r (R / 2) z := by
  have hxm : ∀ t : E, x + t ∈ ball x r ↔ ‖t‖ < r := fun t ↦ by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
  have hym : ∀ t : E, y + t ∈ ball y r ↔ ‖t‖ < r := fun t ↦ by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
  have hin : ∀ t : E, ‖t‖ < R / 2 → x + t ∈ ball x₀ R ∧ y + t ∈ ball x₀ R := fun t ht ↦ by
    rw [mem_ball] at hx hy ⊢
    rw [mem_ball]
    have h1 := dist_triangle (x + t) x x₀
    have h2 := dist_triangle (y + t) y x₀
    rw [dist_eq_norm (x + t) x, add_sub_cancel_left] at h1
    rw [dist_eq_norm (y + t) y, add_sub_cancel_left] at h2
    exact ⟨by linarith, by linarith⟩
  by_cases hz : ‖z‖ < r
  · have hz2 : z ∉ (ball (0 : E) (R / 2))ᶜ := by simpa using hz.trans_le hrR
    have hz1 : z ∈ ball (0 : E) r := by simpa using hz
    rw [piecewise_eq_of_mem _ _ _ ((hxm z).2 hz), piecewise_eq_of_mem _ _ _ ((hym z).2 hz),
      piecewise_eq_of_mem _ _ _ (hin z (hz.trans_le hrR)).1, doublingError, indicator_of_mem hz1,
      indicator_of_notMem hz2]
    have e := parallelogram_law_with_norm ℝ (x - y) z
    rw [show x + z - y = x - y + z by abel, show x - (y + z) = x - y - z by abel]
    linear_combination a * e
  · have hz1 : z ∉ ball (0 : E) r := by simpa using hz
    rw [piecewise_eq_of_notMem _ _ _ (mt (hxm z).1 hz), piecewise_eq_of_notMem _ _ _
      (mt (hym z).1 hz), doublingError, indicator_of_notMem hz1]
    by_cases hz2 : ‖z‖ < R / 2
    · have hz3 : z ∉ (ball (0 : E) (R / 2))ᶜ := by simpa using hz2
      rw [indicator_of_notMem hz3, piecewise_eq_of_mem _ _ _ (hin z hz2).1]
      have h1 := hmax _ (hin z hz2).1 _ (hin z hz2).2
      rw [add_sub_add_right_eq_sub] at h1
      linarith
    · have hz3 : z ∈ (ball (0 : E) (R / 2))ᶜ := by simpa using hz2
      rw [indicator_of_mem hz3]
      have h1 : u (x + z) - v (x + z) ≤
          (ball x₀ R).piecewise φ (fun t ↦ u t - v t) (x + z) := by
        by_cases h : x + z ∈ ball x₀ R
        · rw [piecewise_eq_of_mem _ _ _ h]
          exact hwφ _ h
        · rw [piecewise_eq_of_notMem _ _ _ h]
      have h2 := le_abs_self (v (x + z) - v (y + z))
      linarith

open Classical in
/-- **The inequality at a maximum point of the doubled function**, for operators which almost
commute with translations. -/
theorem doubling_inequality_of_modulus (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2) (hl : 0 ≤ lam)
    (hlL : lam ≤ Lam) (hI : IsNonlocalElliptic σ lam Lam Ω I) {ω : ℝ → ℝ}
    (hT : HasTranslationModulus σ I Ω ω) (hu : IsNonlocalUpperSub σ I f Ω u)
    (hv : IsNonlocalLowerSuper σ I g Ω v) {φ : E → ℝ}
    {x₀ x y : E} {R a : ℝ} (ha : 0 ≤ a) (hR : ball x₀ R ⊆ Ω) (hφ : ContDiffOn ℝ 2 φ (ball x₀ R))
    (hM : ∃ M, ∀ y ∈ ball x₀ R, |φ y| ≤ M) (hx : x ∈ ball x₀ (R / 2)) (hy : y ∈ ball x₀ (R / 2))
    (hwφ : ∀ z ∈ ball x₀ R, u z - v z ≤ φ z) (hc : φ x ≤ u x - v y)
    (hmax : ∀ x' ∈ ball x₀ R, ∀ y' ∈ ball x₀ R,
      u x' - v y' - φ x' - a * ‖x' - y'‖ ^ 2 ≤ u x - v y - φ x - a * ‖x - y‖ ^ 2) :
    f x - g y ≤ nonlocalPucciPlus σ lam Lam ((ball x₀ R).piecewise φ fun t ↦ u t - v t) x +
      (2 - σ) * Lam *
        (2 * ∫ z in (ball (0 : E) (R / 2))ᶜ, |v (x + z) - v (y + z)| * nlKernel d σ z) +
      ω ‖y - x‖ := by
  have hR0 : 0 < R / 2 := pos_of_mem_ball hx
  have hhalf : ball x₀ (R / 2) ⊆ ball x₀ R := ball_subset_ball (by linarith)
  have hxΩ : x ∈ Ω := hR (hhalf hx)
  have hyΩ : y ∈ Ω := hR (hhalf hy)
  obtain ⟨M, hM⟩ := hM
  set W := (ball x₀ R).piecewise φ fun t ↦ u t - v t with hW
  have hw : IntegrableWeighted σ fun t ↦ u t - v t := by
    simpa only [sub_eq_add_neg] using hu.1.add hv.1.neg
  have hWadm : IsNonlocalAdmissible σ W x :=
    isNonlocalAdmissible_piecewise hσ0 hw isOpen_ball (hhalf hx) hφ ⟨M, hM⟩
  have hlim : Tendsto (fun r ↦ (2 - σ) * Lam * (2 * (2 * a * (∫ z in ball (0 : E) r,
      ‖z‖ ^ 2 * nlKernel d σ z) + ∫ z in (ball (0 : E) (R / 2))ᶜ,
        |v (x + z) - v (y + z)| * nlKernel d σ z))) (𝓝[>] 0) (𝓝 ((2 - σ) * Lam *
          (2 * ∫ z in (ball (0 : E) (R / 2))ᶜ, |v (x + z) - v (y + z)| * nlKernel d σ z))) := by
    simpa using ((((tendsto_integral_ball_kernel_sq (d := d) hd hσ).const_mul (2 * a)).add_const
      _).const_mul 2).const_mul ((2 - σ) * Lam)
  refine ge_of_tendsto ((hlim.const_add (nonlocalPucciPlus σ lam Lam W x)).add_const _) ?_
  have hxr : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < R / 2 :=
    eventually_of_mem (Ioo_mem_nhdsGT hR0) fun r hr ↦ hr.2
  filter_upwards [self_mem_nhdsWithin, hxr] with r hr hrR
  have hr : 0 < r := hr
  have hball : ∀ p ∈ ball x₀ (R / 2), ball p r ⊆ ball x₀ R := fun p hp q hq ↦ by
    rw [mem_ball] at hp hq ⊢
    linarith [dist_triangle q p x₀]
  have hbdd : ∀ p q : E, ∃ B, ∀ t ∈ ball p r, |‖t - q‖ ^ 2| ≤ B := fun p q ↦
    (contDiff_norm_sub_sq q).continuous.exists_abs_le_ball p r
  -- the two test functions
  set φu : E → ℝ := fun t ↦ u x + φ t - φ x + a * (‖t - y‖ ^ 2 - ‖x - y‖ ^ 2) with hφu
  set φv : E → ℝ := fun t ↦ v y - a * (‖x - t‖ ^ 2 - ‖x - y‖ ^ 2) with hφv
  have hφu2 : ContDiffOn ℝ 2 φu (ball x r) :=
    ((contDiffOn_const.add (hφ.mono (hball x hx))).sub contDiffOn_const).add
      (contDiffOn_const.mul ((contDiff_norm_sub_sq y).contDiffOn.sub contDiffOn_const))
  have hφv2 : ContDiff ℝ 2 φv := by
    have h1 : ContDiff ℝ 2 fun t : E ↦ ‖x - t‖ ^ 2 := by
      simpa only [norm_sub_rev] using contDiff_norm_sub_sq x
    exact contDiff_const.sub (contDiff_const.mul (h1.sub contDiff_const))
  have hφuM : ∃ B, ∀ t ∈ ball x r, |φu t| ≤ B := by
    obtain ⟨B, hB⟩ := hbdd x y
    refine ⟨|u x| + M + |φ x| + a * (B + |‖x - y‖ ^ 2|), fun t ht ↦ ?_⟩
    refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add le_rfl (hM t (hball x hx ht)))) le_rfl)) ?_)
    rw [abs_mul, abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hB t ht) le_rfl)) ha
  have hφvM := hφv2.continuous.exists_abs_le_ball y r
  have hux : φu x = u x := by simp [hφu]
  have hvy : φv y = v y := by simp [hφv]
  have hyR := hhalf hy
  have hxR := hhalf hx
  have hule : ∀ t ∈ ball x r, u t ≤ φu t := fun t ht ↦ by
    have := hmax t (hball x hx ht) y hyR
    simp only [hφu]
    linarith
  have hvle : ∀ t ∈ ball y r, φv t ≤ v t := fun t ht ↦ by
    have := hmax x hxR t (hball y hy ht)
    simp only [hφv]
    linarith
  have t1 := hu.2.2 x hxΩ _ isOpen_ball (mem_ball_self hr) ((hball x hx).trans hR) φu hφu2 hφuM hux
    hule
  have t2 := hv.2.2 y hyΩ _ isOpen_ball (mem_ball_self hr) ((hball y hy).trans hR) φv
    hφv2.contDiffOn hφvM hvy hvle
  set Pu := (ball x r).piecewise φu u with hPu
  set Pv := (ball y r).piecewise φv v with hPv
  have aPu : IsNonlocalAdmissible σ Pu x :=
    isNonlocalAdmissible_piecewise hσ0 hu.1 isOpen_ball (mem_ball_self hr) hφu2 hφuM
  have aPv : IsNonlocalAdmissible σ Pv y :=
    isNonlocalAdmissible_piecewise hσ0 hv.1 isOpen_ball (mem_ball_self hr) hφv2.contDiffOn hφvM
  have exy : x + (y - x) = y := add_sub_cancel _ _
  have aPv' : IsNonlocalAdmissible σ (fun t ↦ Pv (t + (y - x))) x :=
    IsNonlocalAdmissible.comp_add hσ0.le (by rwa [exy])
  have t3 := hI x hxΩ Pu _ aPu aPv'
  have t5 := hT.2 x hxΩ (y - x) (by rwa [exy]) Pv (by rwa [exy])
  rw [exy] at t5
  replace t5 := abs_le.1 t5
  -- comparison with the test configuration of `u - v`
  obtain ⟨i1, i2⟩ := integrable_doublingError hd hσ0 hσ hv.1 x y a hr hR0
  have i1' : Integrable fun z ↦ doublingError v x y a r (R / 2) (-z) * nlKernel d σ z := by
    simpa only [nlKernel_neg] using i1.comp_neg
  have i2' : ∫ z, doublingError v x y a r (R / 2) (-z) * nlKernel d σ z =
      ∫ z, doublingError v x y a r (R / 2) z * nlKernel d σ z := by
    rw [← integral_neg_eq_self fun z ↦ doublingError v x y a r (R / 2) z * nlKernel d σ z]
    simp only [nlKernel_neg]
  have hinc := doubling_increment_le (u := u) (v := v) hrR.le hx hy hwφ hc hmax
  have t4 := (isNonlocalElliptic_nonlocalPucciPlus hd hσ0 hσ hl hlL Ω).sub_le_integral hd hσ0 hσ hl
    hlL hxΩ (aPu.sub aPv') hWadm (g := fun z ↦ doublingError v x y a r (R / 2) z +
      doublingError v x y a r (R / 2) (-z))
      ((i1.add i1').congr (.of_forall fun z ↦ (add_mul _ _ _).symm))
      (fun z ↦ add_nonneg (doublingError_nonneg _ _ _ ha _ _ _)
        (doublingError_nonneg _ _ _ ha _ _ _)) fun z ↦ by
    have b1 := hinc z
    have b2 := hinc (-z)
    have b3 : Pu x = u x := by rw [hPu, piecewise_eq_of_mem _ _ _ (mem_ball_self hr), hux]
    have b4 : Pv y = v y := by rw [hPv, piecewise_eq_of_mem _ _ _ (mem_ball_self hr), hvy]
    have b5 : W x = φ x := by rw [hW, piecewise_eq_of_mem _ _ _ hxR]
    simp only [secondDiff]
    rw [exy, b3, b4, b5, show x + z + (y - x) = y + z by abel,
      show x - z + (y - x) = y + -z by abel, sub_eq_add_neg x z]
    linarith
  simp only [add_mul] at t4
  rw [integral_add i1 i1', i2', i2] at t4
  linarith

open Classical in
/-- **The inequality at a maximum point of the doubled function**. -/
theorem doubling_inequality (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2) (hl : 0 ≤ lam) (hlL : lam ≤ Lam)
    (hI : IsNonlocalElliptic σ lam Lam Ω I) (hT : IsTranslationInvariant I)
    (hu : IsNonlocalUpperSub σ I f Ω u) (hv : IsNonlocalLowerSuper σ I g Ω v) {φ : E → ℝ}
    {x₀ x y : E} {R a : ℝ} (ha : 0 ≤ a) (hR : ball x₀ R ⊆ Ω) (hφ : ContDiffOn ℝ 2 φ (ball x₀ R))
    (hM : ∃ M, ∀ y ∈ ball x₀ R, |φ y| ≤ M) (hx : x ∈ ball x₀ (R / 2)) (hy : y ∈ ball x₀ (R / 2))
    (hwφ : ∀ z ∈ ball x₀ R, u z - v z ≤ φ z) (hc : φ x ≤ u x - v y)
    (hmax : ∀ x' ∈ ball x₀ R, ∀ y' ∈ ball x₀ R,
      u x' - v y' - φ x' - a * ‖x' - y'‖ ^ 2 ≤ u x - v y - φ x - a * ‖x - y‖ ^ 2) :
    f x - g y ≤ nonlocalPucciPlus σ lam Lam ((ball x₀ R).piecewise φ fun t ↦ u t - v t) x +
      (2 - σ) * Lam *
        (2 * ∫ z in (ball (0 : E) (R / 2))ᶜ, |v (x + z) - v (y + z)| * nlKernel d σ z) := by
  simpa using doubling_inequality_of_modulus hd hσ0 hσ hl hlL hI (hT.hasTranslationModulus σ Ω) hu
    hv ha hR hφ hM hx hy hwφ hc hmax

/-- **Maximum points of the doubled function converge to the diagonal**: for a continuous penalty
`P ≥ 0` which vanishes exactly on the diagonal of a compact set `K`, there are maximum points
`(pₙ, qₙ)` of `u(p) − v(q) − aₙ P(p, q)` on `K × K` with a common limit. -/
theorem exists_doubling_limit {X : Type*} [PseudoMetricSpace X] {K : Set X} (hK : IsCompact K)
    (hne : K.Nonempty) {u v : X → ℝ} (hu : UpperSemicontinuousOn u K)
    (hv : LowerSemicontinuousOn v K) {P : X × X → ℝ} (hP : Continuous P) (hP0 : ∀ p, 0 ≤ P p)
    (hPd : ∀ p, P (p, p) = 0) (hPe : ∀ p q, P (p, q) = 0 → p = q) :
    ∃ (a : ℕ → ℝ) (p q : ℕ → X) (p₀ : X), (∀ n, 0 ≤ a n) ∧ (∀ n, p n ∈ K) ∧ (∀ n, q n ∈ K) ∧
      p₀ ∈ K ∧ Tendsto p atTop (𝓝 p₀) ∧ Tendsto q atTop (𝓝 p₀) ∧
      (∀ n, ∀ p' ∈ K, ∀ q' ∈ K,
        u p' - v q' - a n * P (p', q') ≤ u (p n) - v (q n) - a n * P (p n, q n)) ∧
      (∀ n, ∀ p' ∈ K, u p' - v p' ≤ u (p n) - v (q n)) ∧
      ∀ p' ∈ K, u p' - v p' ≤ u p₀ - v p₀ := by
  have hKK := hK.prod hK
  set Ψ : X × X → ℝ := fun p ↦ u p.1 + -v p.2 with hΨ
  have hfst : ∀ p ∈ K ×ˢ K, Tendsto Prod.fst (𝓝[K ×ˢ K] p) (𝓝[K] p.1) := fun p _ ↦
    continuousWithinAt_fst.tendsto_nhdsWithin fun q (hq : q ∈ K ×ˢ K) ↦ hq.1
  have hsnd : ∀ p ∈ K ×ˢ K, Tendsto Prod.snd (𝓝[K ×ˢ K] p) (𝓝[K] p.2) := fun p _ ↦
    continuousWithinAt_snd.tendsto_nhdsWithin fun q (hq : q ∈ K ×ˢ K) ↦ hq.2
  have hΨu : UpperSemicontinuousOn Ψ (K ×ˢ K) := by
    refine UpperSemicontinuousOn.add ?_ ?_
    · exact fun p hp c hc ↦ (hfst p hp).eventually (hu p.1 hp.1 c hc)
    · exact fun p hp c hc ↦ ((hsnd p hp).eventually (hv p.2 hp.2 (-c) (neg_lt_of_neg_lt hc))).mono
        fun q hq ↦ neg_lt_of_neg_lt hq
  have hpen : ∀ n : ℕ, ContinuousOn (fun p : X × X ↦ -(n * P p)) (K ×ˢ K) := fun n ↦
    (continuous_const.mul hP).neg.continuousOn
  have hmax : ∀ n : ℕ, ∃ p ∈ K ×ˢ K, IsMaxOn (fun p ↦ Ψ p + -(n * P p)) (K ×ˢ K) p :=
    fun n ↦ (hΨu.add (hpen n).upperSemicontinuousOn).exists_isMaxOn
      (hne.prod hne) hKK
  choose p hpK hp using hmax
  have hdiag : ∀ n : ℕ, ∀ x ∈ K, Ψ (x, x) + n * P (p n) ≤ Ψ (p n) := fun n x hx ↦ by
    have := isMaxOn_iff.1 (hp n) (x, x) ⟨hx, hx⟩
    simp only [hPd, mul_zero, neg_zero, add_zero] at this
    linarith
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨B, hB⟩ := hΨu.bddAbove_of_isCompact hKK
  have hΨB : ∀ n, Ψ (p n) ≤ B := fun n ↦ hB (mem_image_of_mem _ (hpK n))
  obtain ⟨q, hqK, ψ, hψ, hlim⟩ := hKK.tendsto_subseq hpK
  have l1 : Tendsto (fun n ↦ (p (ψ n)).1) atTop (𝓝 q.1) := (continuous_fst.tendsto q).comp hlim
  have l2 : Tendsto (fun n ↦ (p (ψ n)).2) atTop (𝓝 q.2) := (continuous_snd.tendsto q).comp hlim
  have hq : q.1 = q.2 := by
    refine hPe _ _ (le_antisymm ?_ (hP0 _))
    have l3 : Tendsto (fun n ↦ P (p (ψ n))) atTop (𝓝 (P q)) := (hP.tendsto q).comp hlim
    have l4 : Tendsto (fun n ↦ (B - Ψ (x₀, x₀)) / (ψ n : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).comp hψ.tendsto_atTop
    refine le_of_tendsto_of_tendsto l3 l4 ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
    have hψn : (0 : ℝ) < ψ n := by exact_mod_cast hn.trans_le (hψ.id_le n)
    rw [le_div_iff₀ hψn, mul_comm]
    linarith [hdiag (ψ n) x₀ hx₀, hΨB (ψ n)]
  have hlim' : Tendsto (fun n ↦ p (ψ n)) atTop (𝓝[K ×ˢ K] q) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, .of_forall fun n ↦ hpK _⟩
  have hge : ∀ n, ∀ x ∈ K, Ψ (x, x) ≤ Ψ (p (ψ n)) := fun n x hx ↦ by
    linarith [hdiag (ψ n) x hx, mul_nonneg (Nat.cast_nonneg (α := ℝ) (ψ n)) (hP0 (p (ψ n)))]
  refine ⟨fun n ↦ ψ n, fun n ↦ (p (ψ n)).1, fun n ↦ (p (ψ n)).2, q.1, fun n ↦ Nat.cast_nonneg _,
    fun n ↦ (hpK _).1, fun n ↦ (hpK _).2, hqK.1, l1, hq ▸ l2, fun n p' hp' q' hq' ↦ ?_,
    fun n x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have h1 := isMaxOn_iff.1 (hp (ψ n)) (p', q') ⟨hp', hq'⟩
    simp only [hΨ] at h1
    linarith
  · have h1 := hge n x hx
    simp only [hΨ] at h1
    linarith
  · by_contra! hneg
    have h1 : Ψ q < Ψ (x, x) := by
      simp only [hΨ, ← hq]
      linarith
    obtain ⟨n, hn⟩ := (hlim'.eventually (hΨu q hqK _ h1)).exists
    exact absurd (hge n x hx) (not_le.2 hn)

/-- **Maximum points of the doubled function converge**: for a strict maximum point `x₀` of
`u − v − φ` on the compact set `K`, there are maximum points of `u(x) − v(y) − φ(x) − a |x − y|²` on
`K × K`, for suitable `a ≥ 0`, converging to `(x₀, x₀)`. -/
theorem exists_doubling_seq {K : Set E} (hK : IsCompact K) (hu : UpperSemicontinuousOn u K)
    (hv : LowerSemicontinuousOn v K) {φ : E → ℝ} (hφ : ContinuousOn φ K) {x₀ : E} (hx₀ : x₀ ∈ K)
    (h0 : φ x₀ = u x₀ - v x₀) (hstrict : ∀ z ∈ K, u z - v z + ‖z - x₀‖ ^ 2 ≤ φ z) :
    ∃ (a : ℕ → ℝ) (x y : ℕ → E), (∀ n, 0 ≤ a n) ∧ Tendsto x atTop (𝓝 x₀) ∧
      Tendsto y atTop (𝓝 x₀) ∧ ∀ n, φ (x n) ≤ u (x n) - v (y n) ∧ ∀ x' ∈ K, ∀ y' ∈ K,
        u x' - v y' - φ x' - a n * ‖x' - y'‖ ^ 2 ≤
          u (x n) - v (y n) - φ (x n) - a n * ‖x n - y n‖ ^ 2 := by
  obtain ⟨a, x, y, p, ha, -, -, hp, hx, hy, hmax, hdiag, hlim⟩ :=
    exists_doubling_limit (u := fun z ↦ u z + -φ z) hK ⟨x₀, hx₀⟩
      (hu.add hφ.neg.upperSemicontinuousOn) hv (P := fun p ↦ ‖p.1 - p.2‖ ^ 2) (by fun_prop)
      (fun p ↦ by positivity) (by simp) (fun p q h ↦ by simpa [sub_eq_zero] using h)
  obtain rfl : p = x₀ := by
    have h1 := hlim x₀ hx₀
    have h2 := hstrict p hp
    have h3 : ‖p - x₀‖ = 0 := by nlinarith [norm_nonneg (p - x₀)]
    exact sub_eq_zero.1 (norm_eq_zero.1 h3)
  refine ⟨a, x, y, ha, hx, hy, fun n ↦ ⟨by linarith [hdiag n p hx₀], fun x' hx' y' hy' ↦ ?_⟩⟩
  linarith [hmax n x' hx' y' hy']

open Classical in
/-- **The equation for the difference**, for operators which almost commute with translations: if
`I u ≥ f` and `I v ≤ g` in the open set `Ω` in the viscosity sense and `f`, `g` are continuous in
`Ω`, then `𝓜⁺_σ (u − v) ≥ f − g` in `Ω` in the viscosity sense. -/
theorem IsNonlocalUpperSub.sub_isNonlocalLowerSuper_of_modulus (hd : 0 < d) (hσ0 : 0 < σ)
    (hσ : σ < 2) (hl : 0 ≤ lam) (hlL : lam ≤ Lam) (hI : IsNonlocalElliptic σ lam Lam Ω I)
    {ω : ℝ → ℝ} (hT : HasTranslationModulus σ I Ω ω) (hΩ : IsOpen Ω) (hf : ContinuousOn f Ω)
    (hg : ContinuousOn g Ω) (hu : IsNonlocalUpperSub σ I f Ω u)
    (hv : IsNonlocalLowerSuper σ I g Ω v) :
    IsNonlocalUpperSub σ (nonlocalPucciPlus σ lam Lam) (fun x ↦ f x - g x) Ω
      (fun x ↦ u x - v x) := by
  have hw : IntegrableWeighted σ fun t ↦ u t - v t := by
    simpa only [sub_eq_add_neg] using hu.1.add hv.1.neg
  have hell := isNonlocalElliptic_nonlocalPucciPlus (d := d) hd hσ0 hσ hl hlL Ω
  refine ⟨hw, ?_, fun x₀ hx₀ N hN hxN hNΩ φ₀ hφ₀ hM₀ hφx hle ↦ ?_⟩
  · have h1 : UpperSemicontinuousOn (fun x ↦ -v x) Ω := fun x hx c hc ↦
      (hv.2.1 x hx (-c) (neg_lt_of_neg_lt hc)).mono fun y hy ↦ neg_lt_of_neg_lt hy
    simpa only [sub_eq_add_neg] using hu.2.1.add h1
  refine hell.le_of_forall_strict hd hσ0 hσ hl hlL hx₀ hw hN hxN hφ₀ hM₀ hle ?_
  obtain ⟨R₀, hR₀, hRN⟩ := Metric.isOpen_iff.1 hN x₀ hxN
  filter_upwards [Ioo_mem_nhdsGT hR₀] with R hR
  have hcl : closedBall x₀ R ⊆ N := (closedBall_subset_ball hR.2).trans hRN
  have hbN : ball x₀ R ⊆ N := ball_subset_closedBall.trans hcl
  obtain ⟨M, hM⟩ := hM₀
  set φ : E → ℝ := fun y ↦ φ₀ y + ‖y - x₀‖ ^ 2 with hφdef
  have hφN : ContDiffOn ℝ 2 φ N := hφ₀.add (contDiff_norm_sub_sq x₀).contDiffOn
  have hφM : ∃ M, ∀ y ∈ ball x₀ R, |φ y| ≤ M := by
    obtain ⟨B, hB⟩ := (contDiff_norm_sub_sq x₀).continuous.exists_abs_le_ball x₀ R
    exact ⟨M + B, fun y hy ↦ (abs_add_le _ _).trans (add_le_add (hM y (hbN hy)) (hB y hy))⟩
  have hφx₀ : φ x₀ = u x₀ - v x₀ := by simp [hφdef, hφx]
  obtain ⟨a, x, y, ha, hxl, hyl, hxy⟩ := exists_doubling_seq (isCompact_closedBall x₀ R)
    (hu.2.1.mono (hcl.trans hNΩ)) (hv.2.1.mono (hcl.trans hNΩ)) (hφN.continuousOn.mono hcl)
    (mem_closedBall_self hR.1.le) hφx₀ fun z hz ↦ by
      simp only [hφdef]
      linarith [hle z (hcl hz)]
  have hR2 : 0 < R / 2 := half_pos hR.1
  -- the inequality along the sequence
  have hseq : ∀ᶠ n in atTop, f (x n) - g (y n) ≤
      nonlocalPucciPlus σ lam Lam ((ball x₀ R).piecewise φ fun t ↦ u t - v t) (x n) +
        (2 - σ) * Lam * (2 * ((∫ z in (ball (0 : E) (R / 2))ᶜ,
          |v (x n + z) - v (x₀ + z)| * nlKernel d σ z) + ∫ z in (ball (0 : E) (R / 2))ᶜ,
            |v (y n + z) - v (x₀ + z)| * nlKernel d σ z)) + ω ‖y n - x n‖ := by
    filter_upwards [hxl.eventually (ball_mem_nhds x₀ hR2), hyl.eventually (ball_mem_nhds x₀ hR2)]
      with n hxn hyn
    refine (doubling_inequality_of_modulus hd hσ0 hσ hl hlL hI hT hu hv (ha n)
      (hbN.trans hNΩ) (hφN.mono hbN) hφM hxn hyn (fun z hz ↦ ?_) (hxy n).1
      fun x' hx' y' hy' ↦ (hxy n).2 x' (ball_subset_closedBall hx') y'
        (ball_subset_closedBall hy')).trans ?_
    · simp only [hφdef]
      linarith [hle z (hbN hz), sq_nonneg ‖z - x₀‖]
    have j : ∀ p q : E, IntegrableOn (fun z ↦ |v (p + z) - v (q + z)| * nlKernel d σ z)
        (ball 0 (R / 2))ᶜ := fun p q ↦ by
      simpa using hv.1.integrableOn_abs_sub hσ0.le p q hR2 (s := 1) (by simp)
    have hL : 0 ≤ (2 - σ) * Lam := mul_nonneg (by linarith) (hl.trans hlL)
    refine add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ?_ zero_le_two) hL) _) _
    rw [← integral_add (j _ _) (j _ _)]
    refine integral_mono (j _ _) ((j _ _).add (j _ _)) fun z ↦ ?_
    simp only [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (nlKernel_nonneg σ z)
    rw [abs_sub_comm (v (y n + z))]
    exact abs_sub_le _ _ _
  -- passage to the limit
  have hadm : IsNonlocalAdmissible σ ((ball x₀ R).piecewise φ fun t ↦ u t - v t) x₀ :=
    isNonlocalAdmissible_piecewise hσ0 hw isOpen_ball (mem_ball_self hR.1) (hφN.mono hbN) hφM
  have hc := hell.preservesContinuity hd hσ0 hσ hl hlL
    (isTranslationInvariant_nonlocalPucciPlus σ lam Lam) x₀ hx₀ _ hadm
  have hE := hv.1.tendsto_setIntegral_compl_ball hσ0.le x₀ hR2
  have hω : Tendsto (fun n ↦ ω ‖y n - x n‖) atTop (𝓝 0) := by
    refine hT.1.comp ?_
    simpa using (hyl.sub hxl).norm
  have hr := ((hc.tendsto.comp hxl).add ((((hE.comp hxl).add (hE.comp hyl)).const_mul 2).const_mul
    ((2 - σ) * Lam))).add hω
  simp only [add_zero, mul_zero] at hr
  exact le_of_tendsto_of_tendsto (((hf.continuousAt (hΩ.mem_nhds hx₀)).tendsto.comp hxl).sub
    ((hg.continuousAt (hΩ.mem_nhds hx₀)).tendsto.comp hyl)) hr hseq

/-- **The equation for the difference**: if `I u ≥ f` and `I v ≤ g` in the open set `Ω` in the
viscosity sense, `I` is elliptic and translation invariant, and `f`, `g` are continuous in `Ω`, then
`𝓜⁺_σ (u − v) ≥ f − g` in `Ω` in the viscosity sense. -/
theorem IsNonlocalUpperSub.sub_isNonlocalLowerSuper (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2)
    (hl : 0 ≤ lam) (hlL : lam ≤ Lam) (hI : IsNonlocalElliptic σ lam Lam Ω I)
    (hT : IsTranslationInvariant I) (hΩ : IsOpen Ω) (hf : ContinuousOn f Ω) (hg : ContinuousOn g Ω)
    (hu : IsNonlocalUpperSub σ I f Ω u) (hv : IsNonlocalLowerSuper σ I g Ω v) :
    IsNonlocalUpperSub σ (nonlocalPucciPlus σ lam Lam) (fun x ↦ f x - g x) Ω
      (fun x ↦ u x - v x) :=
  hu.sub_isNonlocalLowerSuper_of_modulus hd hσ0 hσ hl hlL hI (hT.hasTranslationModulus σ Ω) hΩ hf hg
    hv

end EllipticRegularity

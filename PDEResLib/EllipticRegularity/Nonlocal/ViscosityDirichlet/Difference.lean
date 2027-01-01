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

* `IsNonlocalElliptic.le_of_forall_strict` and
  `IsNonlocalElliptic.isNonlocalUpperSub_of_forall_strict`: it suffices to test with strict
  maxima on small balls.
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
  have h := (((Real.continuousAt_rpow_const 0 (2 - σ) (.inr h2.le)).tendsto.const_mul
    (d * volume.real (ball (0 : E) 1))).const_mul (2 - σ)⁻¹).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  rw [Real.zero_rpow h2.ne', mul_zero, mul_zero] at h
  refine h.congr' (eventually_of_mem self_mem_nhdsWithin fun r hr ↦ ?_)
  rw [← integral_ball_kernel_sq hd hσ hr, ← mul_assoc, inv_mul_cancel₀ h2.ne', one_mul]

/-- The function `y ↦ |y − x|²` is `C²`. -/
theorem contDiff_norm_sub_sq (x : E) : ContDiff ℝ 2 fun y : E ↦ ‖y - x‖ ^ 2 :=
  (contDiff_id.sub contDiff_const).norm_sq ℝ

/-- Sums of functions bounded on a set are bounded there. -/
theorem exists_abs_add_le {α : Type*} {S : Set α} {φ ψ : α → ℝ} (hφ : ∃ M, ∀ y ∈ S, |φ y| ≤ M)
    (hψ : ∃ M, ∀ y ∈ S, |ψ y| ≤ M) : ∃ M, ∀ y ∈ S, |φ y + ψ y| ≤ M :=
  let ⟨M, hM⟩ := hφ
  let ⟨B, hB⟩ := hψ
  ⟨M + B, fun y hy ↦ (abs_add_le _ _).trans (add_le_add (hM y hy) (hB y hy))⟩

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
  have hlim := (((tendsto_integral_ball_kernel_sq hd hσ).const_mul 2).const_mul
    ((2 - σ) * Lam)).const_add (I (N.piecewise φ w) x)
  simp only [mul_zero, add_zero] at hlim
  obtain ⟨R, hR, hRN⟩ := Metric.isOpen_iff.1 hN x hxN
  obtain ⟨M, hM⟩ := hM
  refine ge_of_tendsto hlim ?_
  filter_upwards [ha, Ioo_mem_nhdsGT hR] with ρ hρa hρ
  have hsub : ball x ρ ⊆ N := (ball_subset_ball hρ.2.le).trans hRN
  have hadm' : IsNonlocalAdmissible σ ((ball x ρ).piecewise (fun y ↦ φ y + ‖y - x‖ ^ 2) w) x :=
    isNonlocalAdmissible_piecewise hσ0 hw isOpen_ball (mem_ball_self hρ.1)
      ((hφ.mono hsub).add (contDiff_norm_sub_sq x).contDiffOn)
      (exists_abs_add_le ⟨M, fun y hy ↦ hM y (hsub hy)⟩
        ((contDiff_norm_sub_sq x).continuous.exists_abs_le_ball x ρ))
  have hbd {y z : E} (hyz : ‖y - x‖ = ‖z‖) :
      (ball x ρ).piecewise (fun y ↦ φ y + ‖y - x‖ ^ 2) w y - N.piecewise φ w y ≤
        (ball (0 : E) ρ).indicator (fun y ↦ ‖y‖ ^ 2) z := by
    by_cases hy : y ∈ ball x ρ
    · have hz : z ∈ ball (0 : E) ρ := by rwa [mem_ball_zero_iff, ← hyz, ← mem_ball_iff_norm]
      rw [piecewise_eq_of_mem _ _ _ hy, piecewise_eq_of_mem _ _ _ (hsub hy), indicator_of_mem hz,
        hyz, add_sub_cancel_left]
    · rw [piecewise_eq_of_notMem _ _ _ hy]
      exact (sub_nonpos.2 (le_piecewise hwφ (fun _ _ ↦ le_rfl) y)).trans
        (indicator_nonneg (fun _ _ ↦ by positivity) z)
  have h1 := h.sub_le_integral hd hσ0 hσ hl hlL hx hadm' hadm
    (g := fun z ↦ 2 * (ball (0 : E) ρ).indicator (fun y ↦ ‖y‖ ^ 2) z)
    (by simpa only [mul_assoc] using (integrable_indicator_ball_kernel_sq hd hσ hρ.1).const_mul 2)
    (fun z ↦ mul_nonneg zero_le_two (indicator_nonneg (fun _ _ ↦ by positivity) z)) fun z ↦ by
      have b3 : (ball x ρ).piecewise (fun y ↦ φ y + ‖y - x‖ ^ 2) w x = N.piecewise φ w x := by
        simp [hρ.1, hxN]
      rw [secondDiff, secondDiff, b3]
      linarith [hbd (y := x + z) (z := z) (by rw [add_sub_cancel_left]),
        hbd (y := x - z) (z := z) (by rw [sub_sub_cancel_left, norm_neg])]
  simp only [mul_assoc, integral_const_mul] at h1
  rw [integral_indicator_ball_kernel_sq] at h1
  linarith

open Classical in
/-- **Strict test functions suffice**: an upper semicontinuous function `w` is a subsolution of
`I w ≥ f` if the inequality at `x` holds for the test functions `φ ≥ w + |· − x|²` on the balls
`B_R(x)` whose closure is in `Ω`. -/
theorem IsNonlocalElliptic.isNonlocalUpperSub_of_forall_strict (hd : 0 < d) (hσ0 : 0 < σ)
    (hσ : σ < 2) (hl : 0 ≤ lam) (hlL : lam ≤ Lam) (h : IsNonlocalElliptic σ lam Lam Ω I)
    {w : E → ℝ} (hw : IntegrableWeighted σ w) (hwc : UpperSemicontinuousOn w Ω)
    (ha : ∀ x ∈ Ω, ∀ R > 0, closedBall x R ⊆ Ω → ∀ φ : E → ℝ, ContDiffOn ℝ 2 φ (ball x R) →
      ContinuousOn φ (closedBall x R) → (∃ M, ∀ y ∈ ball x R, |φ y| ≤ M) → φ x = w x →
      (∀ y ∈ closedBall x R, w y + ‖y - x‖ ^ 2 ≤ φ y) → f x ≤ I ((ball x R).piecewise φ w) x) :
    IsNonlocalUpperSub σ I f Ω w := by
  refine ⟨hw, hwc, fun x hx N hN hxN hNΩ φ hφ ⟨M, hM⟩ hφx hle ↦
    h.le_of_forall_strict hd hσ0 hσ hl hlL hx hw hN hxN hφ ⟨M, hM⟩ hle ?_⟩
  obtain ⟨R₀, hR₀, hRN⟩ := Metric.isOpen_iff.1 hN x hxN
  filter_upwards [Ioo_mem_nhdsGT hR₀] with R hR
  have hcl : closedBall x R ⊆ N := (closedBall_subset_ball hR.2).trans hRN
  have hbN : ball x R ⊆ N := ball_subset_closedBall.trans hcl
  have hψ := hφ.add (contDiff_norm_sub_sq x).contDiffOn
  exact ha x hx R hR.1 (hcl.trans hNΩ) _ (hψ.mono hbN) (hψ.continuousOn.mono hcl)
    (exists_abs_add_le ⟨M, fun y hy ↦ hM y (hbN hy)⟩
      ((contDiff_norm_sub_sq x).continuous.exists_abs_le_ball x R)) (by simp [hφx])
    fun y hy ↦ add_le_add_left (hle y (hcl hy)) _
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
  simp only [doublingError, add_mul, mul_assoc (2 * a), ← indicator_mul_left _ _ (nlKernel d σ)]
  simp only [← indicator_mul_left] at i1
  refine ⟨i1.add i2', ?_⟩
  rw [integral_add i1 i2', integral_const_mul, integral_indicator measurableSet_ball,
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
  have hm (p : E) : p + z ∈ ball p r ↔ ‖z‖ < r := by rw [mem_ball_iff_norm, add_sub_cancel_left]
  have hin {p : E} (hp : p ∈ ball x₀ (R / 2)) (hz : ‖z‖ < R / 2) : p + z ∈ ball x₀ R := by
    rw [mem_ball_iff_norm, add_sub_right_comm]
    linarith [norm_add_le (p - x₀) z, mem_ball_iff_norm.1 hp]
  by_cases hz : ‖z‖ < r
  · have hz2 : z ∉ (ball (0 : E) (R / 2))ᶜ := by simpa using hz.trans_le hrR
    rw [piecewise_eq_of_mem _ _ _ ((hm x).2 hz), piecewise_eq_of_mem _ _ _ ((hm y).2 hz),
      piecewise_eq_of_mem _ _ _ (hin hx (hz.trans_le hrR)), doublingError,
      indicator_of_mem (mem_ball_zero_iff.2 hz), indicator_of_notMem hz2]
    have e := parallelogram_law_with_norm ℝ (x - y) z
    rw [show x + z - y = x - y + z by abel, show x - (y + z) = x - y - z by abel]
    linear_combination a * e
  · rw [piecewise_eq_of_notMem _ _ _ (mt (hm x).1 hz), piecewise_eq_of_notMem _ _ _
      (mt (hm y).1 hz), doublingError, indicator_of_notMem (mt mem_ball_zero_iff.1 hz)]
    by_cases hz2 : ‖z‖ < R / 2
    · have h1 := hmax _ (hin hx hz2) _ (hin hy hz2)
      rw [add_sub_add_right_eq_sub] at h1
      rw [indicator_of_notMem (by simpa using hz2), piecewise_eq_of_mem _ _ _ (hin hx hz2)]
      linarith
    · have h1 : u (x + z) - v (x + z) ≤ (ball x₀ R).piecewise φ (fun t ↦ u t - v t) (x + z) :=
        le_piecewise (g := fun t ↦ u t - v t) hwφ (fun _ _ ↦ le_rfl) (x + z)
      rw [indicator_of_mem (by simpa using hz2)]
      linarith [le_abs_self (v (x + z) - v (y + z))]

open Classical in
/-- **Two test functions**: if `φu` touches the subsolution `u` from above at `x` and `φv` touches
the supersolution `v` from below at `y`, then the inequalities for the two test configurations,
translated to the point `x`, can be subtracted. -/
theorem IsNonlocalUpperSub.sub_le_nonlocalPucciPlus (hσ0 : 0 < σ)
    (hI : IsNonlocalElliptic σ lam Lam Ω I) {ω : ℝ → ℝ} (hT : HasTranslationModulus σ I Ω ω)
    (hu : IsNonlocalUpperSub σ I f Ω u) (hv : IsNonlocalLowerSuper σ I g Ω v) {x y : E} {r : ℝ}
    (hr : 0 < r) (hxr : ball x r ⊆ Ω) (hyr : ball y r ⊆ Ω) {φu φv : E → ℝ}
    (hφu : ContDiffOn ℝ 2 φu (ball x r)) (hφuM : ∃ M, ∀ t ∈ ball x r, |φu t| ≤ M)
    (hux : φu x = u x) (hule : ∀ t ∈ ball x r, u t ≤ φu t)
    (hφv : ContDiffOn ℝ 2 φv (ball y r)) (hφvM : ∃ M, ∀ t ∈ ball y r, |φv t| ≤ M)
    (hvy : φv y = v y) (hvle : ∀ t ∈ ball y r, φv t ≤ v t) :
    IsNonlocalAdmissible σ (fun t ↦ (ball x r).piecewise φu u t -
        (ball y r).piecewise φv v (t + (y - x))) x ∧
      f x - g y ≤ nonlocalPucciPlus σ lam Lam (fun t ↦ (ball x r).piecewise φu u t -
        (ball y r).piecewise φv v (t + (y - x))) x + ω ‖y - x‖ := by
  have hxΩ := hxr (mem_ball_self hr)
  have hyΩ := hyr (mem_ball_self hr)
  have t1 := hu.2.2 x hxΩ _ isOpen_ball (mem_ball_self hr) hxr φu hφu hφuM hux hule
  have t2 := hv.2.2 y hyΩ _ isOpen_ball (mem_ball_self hr) hyr φv hφv hφvM hvy hvle
  have aPu := isNonlocalAdmissible_piecewise hσ0 hu.1 isOpen_ball (mem_ball_self hr) hφu hφuM
  have aPv := isNonlocalAdmissible_piecewise hσ0 hv.1 isOpen_ball (mem_ball_self hr) hφv hφvM
  have exy : x + (y - x) = y := add_sub_cancel _ _
  have aPv' := IsNonlocalAdmissible.comp_add hσ0.le (x := x) (a := y - x) (by rwa [exy])
  have t5 := hT.2 x hxΩ (y - x) (by rwa [exy]) _ (by rwa [exy])
  rw [exy] at t5
  exact ⟨aPu.sub aPv', by linarith [hI x hxΩ _ _ aPu aPv', (abs_le.1 t5).2]⟩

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
  have hxR := hhalf hx
  have hyR := hhalf hy
  obtain ⟨M, hM⟩ := hM
  set W := (ball x₀ R).piecewise φ fun t ↦ u t - v t with hW
  have hlim := ((((tendsto_integral_ball_kernel_sq (d := d) hd hσ).const_mul (2 * a)).add_const
    (∫ z in (ball (0 : E) (R / 2))ᶜ, |v (x + z) - v (y + z)| *
      nlKernel d σ z)).const_mul 2).const_mul ((2 - σ) * Lam)
  rw [mul_zero, zero_add] at hlim
  refine ge_of_tendsto ((hlim.const_add (nonlocalPucciPlus σ lam Lam W x)).add_const _) ?_
  filter_upwards [Ioo_mem_nhdsGT hR0] with r ⟨hr, hrR⟩
  have hball {p : E} (hp : p ∈ ball x₀ (R / 2)) : ball p r ⊆ ball x₀ R :=
    ball_subset_ball' (by linarith [mem_ball.1 hp])
  -- the two test functions
  set φu : E → ℝ := fun t ↦ u x + φ t - φ x + a * (‖t - y‖ ^ 2 - ‖x - y‖ ^ 2) with hφu
  set φv : E → ℝ := fun t ↦ v y - a * (‖x - t‖ ^ 2 - ‖x - y‖ ^ 2) with hφv
  have hφv2 : ContDiff ℝ 2 φv := contDiff_const.sub (contDiff_const.mul
    (((contDiff_const.sub contDiff_id).norm_sq ℝ).sub contDiff_const))
  have hφuM : ∃ B, ∀ t ∈ ball x r, |φu t| ≤ B :=
    (exists_abs_add_le ⟨M, fun t ht ↦ hM t (hball hx ht)⟩
      (Continuous.exists_abs_le_ball (φ := fun t ↦ u x - φ x + a * (‖t - y‖ ^ 2 - ‖x - y‖ ^ 2))
        (by fun_prop) x r)).imp fun B hB t ht ↦ (congrArg abs (by simp only [hφu]; ring)).trans_le
          (hB t ht)
  have hux : φu x = u x := by simp [hφu]
  have hvy : φv y = v y := by simp [hφv]
  obtain ⟨hadm, t3⟩ := hu.sub_le_nonlocalPucciPlus hσ0 hI hT hv hr ((hball hx).trans hR)
    ((hball hy).trans hR) (φu := φu) (φv := φv)
    (((contDiffOn_const.add (hφ.mono (hball hx))).sub contDiffOn_const).add
      (contDiffOn_const.mul ((contDiff_norm_sub_sq y).contDiffOn.sub contDiffOn_const))) hφuM hux
    (fun t ht ↦ by simp only [hφu]; linarith [hmax t (hball hx ht) y hyR]) hφv2.contDiffOn
    (hφv2.continuous.exists_abs_le_ball y r) hvy
    fun t ht ↦ by simp only [hφv]; linarith [hmax x hxR t (hball hy ht)]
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
    hlL (hR hxR) hadm (isNonlocalAdmissible_piecewise hσ0 (hu.1.sub hv.1) isOpen_ball hxR hφ
      ⟨M, hM⟩) (g := fun z ↦ doublingError v x y a r (R / 2) z +
      doublingError v x y a r (R / 2) (-z)) (by simp only [add_mul]; exact i1.add i1')
      (fun z ↦ add_nonneg (doublingError_nonneg _ _ _ ha _ _ _)
        (doublingError_nonneg _ _ _ ha _ _ _)) fun z ↦ by
    have b2 := hinc (-z)
    simp only [secondDiff]
    rw [add_sub_cancel, piecewise_eq_of_mem _ _ _ (mem_ball_self hr),
      piecewise_eq_of_mem _ _ _ (mem_ball_self hr), piecewise_eq_of_mem _ _ _ hxR, hvy,
      show x + z + (y - x) = y + z by abel, show x - z + (y - x) = y + -z by abel,
      sub_eq_add_neg x z]
    linarith [hinc z]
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
  have hΨu : UpperSemicontinuousOn Ψ (K ×ˢ K) :=
    (hu.comp continuousOn_fst fun p (hp : p ∈ K ×ˢ K) ↦ hp.1).add
      (hv.comp continuousOn_snd fun p (hp : p ∈ K ×ˢ K) ↦ hp.2).neg
  have hmax (n : ℕ) : ∃ p ∈ K ×ˢ K, IsMaxOn (fun p ↦ Ψ p + -(n * P p)) (K ×ˢ K) p :=
    (hΨu.add (continuous_const.mul hP).neg.continuousOn.upperSemicontinuousOn).exists_isMaxOn
      (hne.prod hne) hKK
  choose p hpK hp using hmax
  have hdiag (n : ℕ) (x : X) (hx : x ∈ K) : Ψ (x, x) + n * P (p n) ≤ Ψ (p n) := by
    have := isMaxOn_iff.1 (hp n) (x, x) ⟨hx, hx⟩
    simp only [hPd, mul_zero, neg_zero, add_zero] at this
    linarith
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨B, hB⟩ := hΨu.bddAbove_of_isCompact hKK
  obtain ⟨q, hqK, ψ, hψ, hlim⟩ := hKK.tendsto_subseq hpK
  have hq : q.1 = q.2 := by
    refine hPe _ _ (le_antisymm ?_ (hP0 _))
    have l4 : Tendsto (fun n ↦ (B - Ψ (x₀, x₀)) / (ψ n : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).comp hψ.tendsto_atTop
    refine le_of_tendsto_of_tendsto ((hP.tendsto q).comp hlim) l4
      ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
    have hψn : (0 : ℝ) < ψ n := by exact_mod_cast hn.trans_le (hψ.id_le n)
    change P (p (ψ n)) ≤ _
    rw [le_div_iff₀ hψn, mul_comm]
    linarith [hdiag (ψ n) x₀ hx₀, hB (mem_image_of_mem _ (hpK (ψ n)))]
  have hge (n : ℕ) (x : X) (hx : x ∈ K) : Ψ (x, x) ≤ Ψ (p (ψ n)) :=
    (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (hP0 _))).trans (hdiag (ψ n) x hx)
  refine ⟨fun n ↦ ψ n, fun n ↦ (p (ψ n)).1, fun n ↦ (p (ψ n)).2, q.1, fun n ↦ Nat.cast_nonneg _,
    fun n ↦ (hpK _).1, fun n ↦ (hpK _).2, hqK.1, (continuous_fst.tendsto q).comp hlim,
    hq ▸ (continuous_snd.tendsto q).comp hlim, fun n p' hp' q' hq' ↦ ?_,
    fun n x hx ↦ by simpa only [hΨ, ← sub_eq_add_neg] using hge n x hx, fun x hx ↦ ?_⟩
  · simpa only [hΨ, ← sub_eq_add_neg] using isMaxOn_iff.1 (hp (ψ n)) (p', q') ⟨hp', hq'⟩
  · by_contra! hneg
    have h1 : Ψ q < Ψ (x, x) := by simpa only [hΨ, ← hq, ← sub_eq_add_neg] using hneg
    obtain ⟨n, hn⟩ := ((tendsto_nhdsWithin_iff.2 ⟨hlim, .of_forall fun n ↦ hpK _⟩).eventually
      (hΨu q hqK _ h1)).exists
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

/-- The triangle inequality for the increments of `v` under translations, integrated against the
kernel away from the origin. -/
theorem IntegrableWeighted.setIntegral_abs_sub_le (hσ : 0 ≤ σ) (hv : IntegrableWeighted σ v)
    (x y z : E) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ t in (ball (0 : E) ρ)ᶜ, |v (x + t) - v (y + t)| * nlKernel d σ t ≤
      (∫ t in (ball (0 : E) ρ)ᶜ, |v (x + t) - v (z + t)| * nlKernel d σ t) +
        ∫ t in (ball (0 : E) ρ)ᶜ, |v (y + t) - v (z + t)| * nlKernel d σ t := by
  have j (p q : E) : IntegrableOn (fun t ↦ |v (p + t) - v (q + t)| * nlKernel d σ t)
      (ball 0 ρ)ᶜ := by simpa using hv.integrableOn_abs_sub hσ p q hρ (s := 1) (by simp)
  rw [← integral_add (j _ _) (j _ _)]
  refine integral_mono (j _ _) ((j _ _).add (j _ _)) fun t ↦ ?_
  simp only [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (nlKernel_nonneg σ t)
  rw [abs_sub_comm (v (y + t))]
  exact abs_sub_le _ _ _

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
  have hw : IntegrableWeighted σ fun t ↦ u t - v t := hu.1.sub hv.1
  have hell := isNonlocalElliptic_nonlocalPucciPlus (d := d) hd hσ0 hσ hl hlL Ω
  refine hell.isNonlocalUpperSub_of_forall_strict hd hσ0 hσ hl hlL hw
    (by simpa only [sub_eq_add_neg] using hu.2.1.add hv.neg.2.1)
    fun x₀ hx₀ R hR hcl φ hφ hφc hφM hφx hle ↦ ?_
  have hbΩ : ball x₀ R ⊆ Ω := ball_subset_closedBall.trans hcl
  obtain ⟨a, x, y, ha, hxl, hyl, hxy⟩ := exists_doubling_seq (isCompact_closedBall x₀ R)
    (hu.2.1.mono hcl) (hv.2.1.mono hcl) hφc (mem_closedBall_self hR.le) hφx hle
  have hR2 : 0 < R / 2 := half_pos hR
  -- the inequality along the sequence
  have hseq : ∀ᶠ n in atTop, f (x n) - g (y n) ≤
      nonlocalPucciPlus σ lam Lam ((ball x₀ R).piecewise φ fun t ↦ u t - v t) (x n) +
        (2 - σ) * Lam * (2 * ((∫ z in (ball (0 : E) (R / 2))ᶜ,
          |v (x n + z) - v (x₀ + z)| * nlKernel d σ z) + ∫ z in (ball (0 : E) (R / 2))ᶜ,
            |v (y n + z) - v (x₀ + z)| * nlKernel d σ z)) + ω ‖y n - x n‖ := by
    filter_upwards [hxl.eventually (ball_mem_nhds x₀ hR2), hyl.eventually (ball_mem_nhds x₀ hR2)]
      with n hxn hyn
    refine (doubling_inequality_of_modulus hd hσ0 hσ hl hlL hI hT hu hv (ha n) hbΩ hφ hφM hxn hyn
      (fun z hz ↦ (le_add_of_nonneg_right (by positivity)).trans (hle z
        (ball_subset_closedBall hz))) (hxy n).1 fun x' hx' y' hy' ↦ (hxy n).2 x'
          (ball_subset_closedBall hx') y' (ball_subset_closedBall hy')).trans ?_
    have hL : 0 ≤ (2 - σ) * Lam := mul_nonneg (by linarith) (hl.trans hlL)
    gcongr
    exact hv.1.setIntegral_abs_sub_le hσ0.le _ _ _ hR2
  -- passage to the limit
  have hc := hell.preservesContinuity hd hσ0 hσ hl hlL
    (isTranslationInvariant_nonlocalPucciPlus σ lam Lam) x₀ hx₀ _
      (isNonlocalAdmissible_piecewise hσ0 hw isOpen_ball (mem_ball_self hR) hφ hφM)
  have hE := hv.1.tendsto_setIntegral_compl_ball hσ0.le x₀ hR2
  have hω : Tendsto (fun n ↦ ω ‖y n - x n‖) atTop (𝓝 0) :=
    hT.1.comp (by simpa using (hyl.sub hxl).norm)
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

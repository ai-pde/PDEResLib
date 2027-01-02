import PDEResLib.EllipticRegularity.Nonlocal.ViscosityDirichlet.Perron

/-!
# Viscosity solutions of parabolic nonlocal equations

Viscosity subsolutions and supersolutions of `∂ₜu − I u = f` in `(0, T] × Ω`, for an operator `I`
acting in the space variable.

## Main definitions

* `IsParabolicNonlocalUpperSub I f T Ω u`: bounded upper semicontinuous subsolutions,
  `∂ₜu − I u ≤ f`.
* `IsParabolicNonlocalLowerSuper I f T Ω u`: bounded lower semicontinuous supersolutions,
  `∂ₜu − I u ≥ f`.
* `IsParabolicNonlocalViscSol I f T Ω u`: continuous solutions.

## Main results

* `IsNonlocalElliptic.le_of_doubling`: the inequality at a maximum point of the doubled function,
  for two functions which may be the values of a subsolution and a supersolution at different times.

## Implementation notes

The test function touches `u` at `(t, x)` on `(t − r, t] × N`, so only the past matters. As in the
elliptic theory the operator is evaluated at the function which is equal to the test function on `N`
and to `u(t)` outside `N`.

## References

* H. Chang-Lara, G. Dávila, *Regularity for solutions of non local parabolic equations*, Calc. Var.
  Partial Differential Equations 49 (2014).
-/

open MeasureTheory Metric Set Filter Topology

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {σ lam Lam : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
  {I : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}

open Classical in
/-- **Viscosity subsolutions** `∂ₜu − I u ≤ f` in `(0, T] × Ω`: bounded and upper semicontinuous on
`[0, T] × ℝᵈ`, with the inequality for the functions touching `u` from above in the past. -/
def IsParabolicNonlocalUpperSub (I : (E → ℝ) → E → ℝ) (f : ℝ → E → ℝ) (T : ℝ) (Ω : Set E)
    (u : ℝ → E → ℝ) : Prop :=
  (∃ M, ∀ t ∈ Icc 0 T, ∀ x, |u t x| ≤ M) ∧
    UpperSemicontinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ) ∧
    ∀ t ∈ Ioc 0 T, ∀ x ∈ Ω, ∀ N : Set E, IsOpen N → x ∈ N → N ⊆ Ω → ∀ r : ℝ, 0 < r →
      ∀ φ : ℝ × E → ℝ, ContDiffOn ℝ 2 φ (Ioo (t - r) (t + r) ×ˢ N) →
      (∃ M, ∀ y ∈ N, |φ (t, y)| ≤ M) → φ (t, x) = u t x →
      (∀ τ ∈ Icc 0 T, t - r < τ → τ ≤ t → ∀ y ∈ N, u τ y ≤ φ (τ, y)) →
      deriv (fun τ ↦ φ (τ, x)) t ≤ I (N.piecewise (fun y ↦ φ (t, y)) (u t)) x + f t x

open Classical in
/-- **Viscosity supersolutions** `∂ₜu − I u ≥ f` in `(0, T] × Ω`: bounded and lower semicontinuous
on `[0, T] × ℝᵈ`, with the inequality for the functions touching `u` from below in the past. -/
def IsParabolicNonlocalLowerSuper (I : (E → ℝ) → E → ℝ) (f : ℝ → E → ℝ) (T : ℝ) (Ω : Set E)
    (u : ℝ → E → ℝ) : Prop :=
  (∃ M, ∀ t ∈ Icc 0 T, ∀ x, |u t x| ≤ M) ∧
    LowerSemicontinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ) ∧
    ∀ t ∈ Ioc 0 T, ∀ x ∈ Ω, ∀ N : Set E, IsOpen N → x ∈ N → N ⊆ Ω → ∀ r : ℝ, 0 < r →
      ∀ φ : ℝ × E → ℝ, ContDiffOn ℝ 2 φ (Ioo (t - r) (t + r) ×ˢ N) →
      (∃ M, ∀ y ∈ N, |φ (t, y)| ≤ M) → φ (t, x) = u t x →
      (∀ τ ∈ Icc 0 T, t - r < τ → τ ≤ t → ∀ y ∈ N, φ (τ, y) ≤ u τ y) →
      I (N.piecewise (fun y ↦ φ (t, y)) (u t)) x + f t x ≤ deriv (fun τ ↦ φ (τ, x)) t

/-- **Viscosity solutions** of `∂ₜu − I u = f` in `(0, T] × Ω`. -/
def IsParabolicNonlocalViscSol (I : (E → ℝ) → E → ℝ) (f : ℝ → E → ℝ) (T : ℝ) (Ω : Set E)
    (u : ℝ → E → ℝ) : Prop :=
  IsParabolicNonlocalUpperSub I f T Ω u ∧ IsParabolicNonlocalLowerSuper I f T Ω u

/-- **Upper bound of `I v − I w`** from a nonnegative upper bound `H` of the increments of `v − w`
at `x`. -/
theorem IsNonlocalElliptic.sub_le_integral_of_increment_le (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2)
    (hl : 0 ≤ lam) (hlL : lam ≤ Lam) (h : IsNonlocalElliptic σ lam Lam Ω I) {x : E} (hx : x ∈ Ω)
    {v w : E → ℝ} (hv : IsNonlocalAdmissible σ v x) (hw : IsNonlocalAdmissible σ w x) {H : E → ℝ}
    (hH : Integrable fun z ↦ H z * nlKernel d σ z) (hH0 : ∀ z, 0 ≤ H z)
    (hle : ∀ z, v (x + z) - w (x + z) - (v x - w x) ≤ H z) :
    I v x - I w x ≤ (2 - σ) * Lam * (2 * ∫ z, H z * nlKernel d σ z) := by
  have hH' : Integrable fun z ↦ H (-z) * nlKernel d σ z := by
    simpa only [nlKernel_neg] using hH.comp_neg
  have e : ∫ z, H (-z) * nlKernel d σ z = ∫ z, H z * nlKernel d σ z := by
    simpa only [nlKernel_neg] using integral_neg_eq_self (fun z ↦ H z * nlKernel d σ z) volume
  have h1 := h.sub_le_integral hd hσ0 hσ hl hlL hx hv hw (g := fun z ↦ H z + H (-z))
    (by simp only [add_mul]; exact hH.add hH') (fun z ↦ add_nonneg (hH0 _) (hH0 _)) fun z ↦ by
      have := hle (-z)
      rw [← sub_eq_add_neg] at this
      simp only [secondDiff]
      linarith [hle z]
  simp only [add_mul] at h1
  rwa [integral_add hH hH', e, ← two_mul] at h1

open Classical in
/-- **The inequality at a maximum point of the doubled function**: let `(x, y)` be a maximum point
of `U(p) − V(q) − a |p − q|²` on `Ω × Ω`, and suppose that `I ≥ A` at `x` for the paraboloid
touching `U` from above, and `I ≤ B` at `y` for the paraboloid touching `V` from below. Then `A − B`
is bounded by the values of `U(x + z) − V(y + z) − (U(x) − V(y))` away from the origin. -/
theorem IsNonlocalElliptic.le_of_doubling (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2) (hl : 0 ≤ lam)
    (hlL : lam ≤ Lam) (hI : IsNonlocalElliptic σ lam Lam Ω I) (hT : IsTranslationInvariant I)
    {U V : E → ℝ} (hU : Measurable U) (hV : Measurable V) {M : ℝ} (hUM : ∀ z, |U z| ≤ M)
    (hVM : ∀ z, |V z| ≤ M) {x y : E} {a R A B : ℝ} (ha : 0 ≤ a) (hR : 0 < R)
    (hxR : ball x R ⊆ Ω) (hyR : ball y R ⊆ Ω)
    (hmax : ∀ p ∈ Ω, ∀ q ∈ Ω, U p - V q - a * ‖p - q‖ ^ 2 ≤ U x - V y - a * ‖x - y‖ ^ 2)
    (hA : ∀ r, 0 < r → r < R → A ≤ I ((ball x r).piecewise
      (fun p ↦ U x + a * (‖p - y‖ ^ 2 - ‖x - y‖ ^ 2)) U) x)
    (hB : ∀ r, 0 < r → r < R → I ((ball y r).piecewise
      (fun q ↦ V y - a * (‖x - q‖ ^ 2 - ‖x - y‖ ^ 2)) V) y ≤ B) :
    A - B ≤ (2 - σ) * Lam * (2 * ∫ z in (ball (0 : E) R)ᶜ,
      max (U (x + z) - V (y + z) - (U x - V y)) 0 * nlKernel d σ z) := by
  set G : E → ℝ := fun z ↦ max (U (x + z) - V (y + z) - (U x - V y)) 0
  have hG0 (z : E) : 0 ≤ G z := le_max_right _ _
  have hGz : ∀ z ∉ (ball (0 : E) R)ᶜ, G z * nlKernel d σ z = 0 := fun z hz ↦ by
    have hz' : ‖z‖ < R := by simpa using hz
    have h1 := hmax (x + z) (hxR (by simpa)) (y + z) (hyR (by simpa))
    rw [add_sub_add_right_eq_sub] at h1
    rw [show G z = 0 from max_eq_right (by linarith), zero_mul]
  have hGm : Measurable G := by fun_prop
  have iG : Integrable fun z ↦ G z * nlKernel d σ z := by
    refine (integrableOn_iff_integrable_of_support_subset fun z hz ↦ not_not.1 (mt (hGz z) hz)).1
      (Integrable.bdd_mul (c := 4 * M) (integrableOn_compl_ball_kernel hd hσ0 hR)
        hGm.aestronglyMeasurable (.of_forall fun z ↦ ?_))
    rw [Real.norm_of_nonneg (hG0 z)]
    exact max_le (by linarith [(abs_le.1 (hUM (x + z))).2, (abs_le.1 (hVM (y + z))).1,
      (abs_le.1 (hUM x)).1, (abs_le.1 (hVM y)).2]) (by linarith [(abs_nonneg _).trans (hUM x)])
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hGz]
  have hlim := ((((tendsto_integral_ball_kernel_sq (d := d) hd hσ).const_mul (2 * a)).add_const
    (∫ z, G z * nlKernel d σ z)).const_mul 2).const_mul ((2 - σ) * Lam)
  rw [mul_zero, zero_add] at hlim
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT hR] with r ⟨hr, hrR⟩
  have hx2 : ContDiff ℝ 2 fun t : E ↦ ‖x - t‖ ^ 2 := by
    simpa only [norm_sub_rev] using contDiff_norm_sub_sq x
  have hy2 := contDiff_norm_sub_sq y
  have hadm {W φ : E → ℝ} (hW : Measurable W) (hWM : ∀ z, |W z| ≤ M) (hφ : ContDiff ℝ 2 φ)
      (p : E) : IsNonlocalAdmissible σ ((ball p r).piecewise φ W) p :=
    isNonlocalAdmissible_piecewise hσ0
      (integrableWeighted_of_abs_le hσ0 hW.aestronglyMeasurable hWM) isOpen_ball (mem_ball_self hr)
      hφ.contDiffOn (hφ.continuous.exists_abs_le_ball p r)
  have aU := hadm (φ := fun p ↦ U x + a * (‖p - y‖ ^ 2 - ‖x - y‖ ^ 2)) hU hUM (by fun_prop) x
  have aV := hadm (φ := fun q ↦ V y - a * (‖x - q‖ ^ 2 - ‖x - y‖ ^ 2)) hV hVM (by fun_prop) y
  have exy : x + (y - x) = y := add_sub_cancel _ _
  have i1 := (integrable_indicator_ball_kernel_sq (d := d) hd hσ hr).const_mul (2 * a)
  have key := hI.sub_le_integral_of_increment_le hd hσ0 hσ hl hlL (hxR (mem_ball_self hR)) aU
    (IsNonlocalAdmissible.comp_add hσ0.le (a := y - x) (by rwa [exy]))
    (H := fun z ↦ 2 * a * (ball (0 : E) r).indicator (fun z ↦ ‖z‖ ^ 2) z + G z)
    (by simp only [add_mul, mul_assoc (2 * a)]; exact i1.add iG)
    (fun z ↦ add_nonneg (mul_nonneg (by positivity)
      (indicator_nonneg (fun _ _ ↦ by positivity) _)) (hG0 z)) fun z ↦ by
    rw [exy, show x + z + (y - x) = y + z by abel]
    by_cases hz : ‖z‖ < r
    · have e := parallelogram_law_with_norm ℝ (x - y) z
      rw [show x - y + z = x + z - y by abel, show x - y - z = x - (y + z) by abel] at e
      simp only [piecewise, mem_ball_iff_norm, add_sub_cancel_left, hz, sub_self, hr, ite_true,
        norm_zero, indicator, sub_zero]
      linear_combination a * e + hG0 z
    · simp [piecewise, hz, hr, G, -tsub_le_iff_right]
  rw [hT, exy] at key
  simp only [add_mul, mul_assoc (2 * a)] at key
  rw [integral_add i1 iG, integral_const_mul, integral_indicator_ball_kernel_sq] at key
  linarith [hA r hr hrR, hB r hr hrR]

end EllipticRegularity

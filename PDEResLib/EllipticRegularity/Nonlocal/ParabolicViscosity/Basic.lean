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
  set G : E → ℝ := fun z ↦ max (U (x + z) - V (y + z) - (U x - V y)) 0 with hG
  have hG0 : ∀ z, 0 ≤ G z := fun z ↦ le_max_right _ _
  have hGM : ∀ z, G z ≤ 4 * M := fun z ↦ by
    have h1 := abs_le.1 (hUM (x + z))
    have h2 := abs_le.1 (hVM (y + z))
    have h3 := abs_le.1 (hUM x)
    have h4 := abs_le.1 (hVM y)
    exact max_le (by linarith) (by linarith)
  have hGm : Measurable G := (((hU.comp (measurable_const_add x)).sub
    (hV.comp (measurable_const_add y))).sub_const _).max measurable_const
  have iG : IntegrableOn (fun z ↦ G z * nlKernel d σ z) (ball 0 R)ᶜ := by
    refine Integrable.bdd_mul (c := 4 * M) (integrableOn_compl_ball_kernel hd hσ0 hR)
      hGm.aestronglyMeasurable (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (hG0 z)]
    exact hGM z
  have iG' := (integrable_indicator_iff measurableSet_ball.compl).2 iG
  have hlim : Tendsto (fun r ↦ (2 - σ) * Lam * (2 * (2 * a * (∫ z in ball (0 : E) r,
      ‖z‖ ^ 2 * nlKernel d σ z) + ∫ z in (ball (0 : E) R)ᶜ, G z * nlKernel d σ z))) (𝓝[>] 0)
        (𝓝 ((2 - σ) * Lam * (2 * ∫ z in (ball (0 : E) R)ᶜ, G z * nlKernel d σ z))) := by
    simpa using ((((tendsto_integral_ball_kernel_sq (d := d) hd hσ).const_mul (2 * a)).add_const
      _).const_mul 2).const_mul ((2 - σ) * Lam)
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  have hxΩ : x ∈ Ω := hxR (mem_ball_self hR)
  set φu : E → ℝ := fun p ↦ U x + a * (‖p - y‖ ^ 2 - ‖x - y‖ ^ 2) with hφu
  set φv : E → ℝ := fun q ↦ V y - a * (‖x - q‖ ^ 2 - ‖x - y‖ ^ 2) with hφv
  have hφu2 : ContDiff ℝ 2 φu :=
    contDiff_const.add (contDiff_const.mul ((contDiff_norm_sub_sq y).sub contDiff_const))
  have hφv2 : ContDiff ℝ 2 φv := by
    have h1 : ContDiff ℝ 2 fun t : E ↦ ‖x - t‖ ^ 2 := by
      simpa only [norm_sub_rev] using contDiff_norm_sub_sq x
    exact contDiff_const.sub (contDiff_const.mul (h1.sub contDiff_const))
  set Pu := (ball x r).piecewise φu U with hPu
  set Pv := (ball y r).piecewise φv V with hPv
  have aPu : IsNonlocalAdmissible σ Pu x := isNonlocalAdmissible_piecewise hσ0
    (integrableWeighted_of_abs_le hσ0 hU.aestronglyMeasurable hUM) isOpen_ball
    (mem_ball_self hr.1) hφu2.contDiffOn (hφu2.continuous.exists_abs_le_ball x r)
  have aPv : IsNonlocalAdmissible σ Pv y := isNonlocalAdmissible_piecewise hσ0
    (integrableWeighted_of_abs_le hσ0 hV.aestronglyMeasurable hVM) isOpen_ball
    (mem_ball_self hr.1) hφv2.contDiffOn (hφv2.continuous.exists_abs_le_ball y r)
  have exy : x + (y - x) = y := add_sub_cancel _ _
  have aPv' : IsNonlocalAdmissible σ (fun t ↦ Pv (t + (y - x))) x :=
    IsNonlocalAdmissible.comp_add hσ0.le (by rwa [exy])
  -- the majorant of the increments
  set H : E → ℝ := fun z ↦ 2 * a * (ball (0 : E) r).indicator (fun z ↦ ‖z‖ ^ 2) z +
    (ball (0 : E) R)ᶜ.indicator G z with hH
  have hH0 : ∀ z, 0 ≤ H z := fun z ↦ add_nonneg
    (mul_nonneg (by positivity) (indicator_nonneg (fun _ _ ↦ by positivity) _))
    (indicator_nonneg (fun z _ ↦ hG0 z) _)
  have i1 := (integrable_indicator_ball_kernel_sq (d := d) hd hσ hr.1).const_mul (2 * a)
  have e : (fun z ↦ H z * nlKernel d σ z) = fun z ↦
      2 * a * ((ball (0 : E) r).indicator (fun z ↦ ‖z‖ ^ 2) z * nlKernel d σ z) +
        (ball (0 : E) R)ᶜ.indicator (fun z ↦ G z * nlKernel d σ z) z := by
    funext z
    rw [hH, add_mul, mul_assoc (2 * a)]
    congr 1
    by_cases hz : z ∈ (ball (0 : E) R)ᶜ
    · simp only [indicator_of_mem hz]
    · simp only [indicator_of_notMem hz, zero_mul]
  have iH : Integrable fun z ↦ H z * nlKernel d σ z := by
    rw [e]
    exact i1.add iG'
  have eH : ∫ z, H z * nlKernel d σ z = 2 * a * (∫ z in ball (0 : E) r, ‖z‖ ^ 2 * nlKernel d σ z) +
      ∫ z in (ball (0 : E) R)ᶜ, G z * nlKernel d σ z := by
    rw [e, integral_add i1 iG', integral_const_mul, integral_indicator_ball_kernel_sq,
      integral_indicator measurableSet_ball.compl]
  have iH' : Integrable fun z ↦ H (-z) * nlKernel d σ z := by
    simpa only [nlKernel_neg] using iH.comp_neg
  have eH' : ∫ z, H (-z) * nlKernel d σ z = ∫ z, H z * nlKernel d σ z := by
    rw [← integral_neg_eq_self fun z ↦ H z * nlKernel d σ z]
    simp only [nlKernel_neg]
  have mb {p z : E} {ρ : ℝ} : p + z ∈ ball p ρ ↔ ‖z‖ < ρ := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
  have hinc : ∀ z, Pu (x + z) - Pv (y + z) - (U x - V y) ≤ H z := by
    intro z
    by_cases hz : ‖z‖ < r
    · have hzR : z ∉ (ball (0 : E) R)ᶜ := by
        rw [notMem_compl_iff, mem_ball_zero_iff]
        exact hz.trans hr.2
      have hzr : z ∈ ball (0 : E) r := mem_ball_zero_iff.2 hz
      rw [hPu, hPv, piecewise_eq_of_mem _ _ _ (mb.2 hz), piecewise_eq_of_mem _ _ _ (mb.2 hz), hH]
      simp only [indicator_of_mem hzr, indicator_of_notMem hzR, hφu, hφv]
      have h1 : ‖x + z - y‖ ^ 2 + ‖x - (y + z)‖ ^ 2 = 2 * ‖x - y‖ ^ 2 + 2 * ‖z‖ ^ 2 := by
        have h2 := parallelogram_law_with_norm ℝ (x - y) z
        rw [show x + z - y = x - y + z by abel, show x - (y + z) = x - y - z by abel]
        linarith
      have h3 : a * (‖x + z - y‖ ^ 2 + ‖x - (y + z)‖ ^ 2) =
          a * (2 * ‖x - y‖ ^ 2 + 2 * ‖z‖ ^ 2) := by rw [h1]
      linarith
    · rw [hPu, hPv, piecewise_eq_of_notMem _ _ _ (mt mb.1 hz),
        piecewise_eq_of_notMem _ _ _ (mt mb.1 hz)]
      have h0 : 0 ≤ 2 * a * (ball (0 : E) r).indicator (fun z ↦ ‖z‖ ^ 2) z :=
        mul_nonneg (by positivity) (indicator_nonneg (fun _ _ ↦ by positivity) _)
      by_cases hzR : ‖z‖ < R
      · refine le_trans ?_ (hH0 z)
        have h1 := hmax _ (hxR (mb.2 hzR)) _ (hyR (mb.2 hzR))
        rw [add_sub_add_right_eq_sub] at h1
        linarith
      · have hzR' : z ∈ (ball (0 : E) R)ᶜ := by
          rw [mem_compl_iff, mem_ball_zero_iff]
          exact hzR
        simp only [hH, indicator_of_mem hzR']
        exact (le_max_left _ (0 : ℝ)).trans (le_add_of_nonneg_left h0)
  have b3 : Pu x = U x := by
    rw [hPu, piecewise_eq_of_mem _ _ _ (mem_ball_self hr.1)]
    simp [hφu]
  have b4 : Pv y = V y := by
    rw [hPv, piecewise_eq_of_mem _ _ _ (mem_ball_self hr.1)]
    simp [hφv]
  have t4 := hI.sub_le_integral hd hσ0 hσ hl hlL hxΩ aPu aPv' (g := fun z ↦ H z + H (-z))
    ((iH.add iH').congr (.of_forall fun z ↦ (add_mul _ _ _).symm))
    (fun z ↦ add_nonneg (hH0 _) (hH0 _)) fun z ↦ by
    have b1 := hinc z
    have b2 := hinc (-z)
    simp only [secondDiff]
    rw [exy, b3, b4, show x + z + (y - x) = y + z by abel,
      show x - z + (y - x) = y + -z by abel, sub_eq_add_neg x z]
    linarith
  rw [hT, exy] at t4
  simp only [add_mul] at t4
  rw [integral_add iH iH', eH', eH] at t4
  have t1 := hA r hr.1 hr.2
  have t2 := hB r hr.1 hr.2
  linarith

end EllipticRegularity

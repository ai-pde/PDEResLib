import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.Equation.Restriction
import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.Equation.WeakInequality
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.ChainRule
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Truncation

/-!
# Convex functions of subsolutions

A convex nondecreasing function of a weak subsolution of `−∇·(A ∇u) + b·∇u ≤ 0` is a weak
subsolution, and a convex nonincreasing function of a weak supersolution is a weak subsolution.
This is the first step of Moser's method: the powers of a solution satisfy the same energy estimate
as the solution, with a constant that does not depend on the power.

## Main results

* `IsWeakSubsolution.comp_contDiff`: a smooth convex nondecreasing function of a subsolution.
* `IsWeakSubsolution.exists_truncated_comp`: convex functions without a bound of the derivative, by
  truncation.
* `IsWeakSupersolution.integral_comp_nonneg`: the weak inequality tested with `φ h(u)`, for a
  supersolution `u ≥ a`.
* `IsWeakSupersolution.comp_antitone`: a convex nonincreasing function of a supersolution `u ≥ a`.

## Implementation notes

For a supersolution, `h` is only given on the interval `[a, ∞)` that contains the values of `u`; for
example `h(t) = t^{−p}` with `a > 0`. It is extended to `ℝ` with a constant derivative.

## References

* J. Moser, *On Harnack's theorem for elliptic differential equations*, Comm. Pure Appl. Math.,
  1961.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer,
  2001, Section 8.5.
-/

open MeasureTheory TopologicalSpace Set
open scoped Distributions ENNReal NNReal ContDiff

noncomputable section

namespace EllipticRegularity

open PDEResLib

/-! ### Extension of functions given on an interval -/

/-- The function `s / √(s² + δ²)` is continuously differentiable, with the derivative
`δ² / (s² + δ²)^{3/2}` in `[0, δ⁻¹]`. -/
theorem hasDerivAt_div_sqrt {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ 1 (fun s : ℝ ↦ s / √(s ^ 2 + δ ^ 2)) ∧
    ∀ s : ℝ, HasDerivAt (fun s : ℝ ↦ s / √(s ^ 2 + δ ^ 2)) (δ ^ 2 / √(s ^ 2 + δ ^ 2) ^ 3) s ∧
      0 ≤ δ ^ 2 / √(s ^ 2 + δ ^ 2) ^ 3 ∧ |δ ^ 2 / √(s ^ 2 + δ ^ 2) ^ 3| ≤ δ⁻¹ := by
  have hs (s : ℝ) : 0 < √(s ^ 2 + δ ^ 2) := absApprox_pos hδ.ne' s
  refine ⟨contDiff_id.div (contDiff_absApprox hδ.ne') fun s ↦ (hs s).ne',
    fun s ↦ ⟨?_, by positivity, ?_⟩⟩
  · refine ((hasDerivAt_id s).div (hasDerivAt_absApprox hδ.ne' s) (hs s).ne').congr_deriv ?_
    have := (hs s).ne'
    simp only [id, absApprox]
    field_simp
    rw [Real.sq_sqrt (by positivity)]
    ring
  · rw [abs_of_nonneg (by positivity)]
    calc δ ^ 2 / √(s ^ 2 + δ ^ 2) ^ 3 ≤ δ ^ 2 / δ ^ 3 := by
          gcongr
          exact (le_abs_self δ).trans (abs_le_absApprox_left δ s)
      _ = δ⁻¹ := by field_simp

/-- A `C¹` function on an interval `I`, with bounded derivative, has a `C¹` extension to `ℝ` with
bounded derivative. The map `κ` is a continuous retraction to `I`. -/
theorem exists_contDiff_extension {I : Set ℝ} (hI : I.OrdConnected) {κ : ℝ → ℝ}
    (hκ : Continuous κ) (hκI : ∀ t, κ t ∈ I) (hκid : ∀ t ∈ I, κ t = t) {h h' : ℝ → ℝ}
    (hh : ∀ t ∈ I, HasDerivAt h (h' t) t) (hc : ContinuousOn h' I) :
    ∃ H : ℝ → ℝ, ContDiff ℝ 1 H ∧ (∀ t, HasDerivAt H (h' (κ t)) t) ∧ ∀ t ∈ I, H t = h t := by
  have hcont : Continuous fun t ↦ h' (κ t) := hc.comp_continuous hκ hκI
  set a := κ 0
  have hD (t : ℝ) : HasDerivAt (fun t ↦ h a + ∫ s in a..t, h' (κ s)) (h' (κ t)) t :=
    (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt).const_add _
  refine ⟨fun t ↦ h a + ∫ s in a..t, h' (κ s), ?_, hD, fun t ht ↦ ?_⟩
  · refine contDiff_one_iff_deriv.2 ⟨fun t ↦ (hD t).differentiableAt, ?_⟩
    rwa [funext fun t ↦ (hD t).deriv]
  · have hsub : uIcc a t ⊆ I := hI.uIcc_subset (hκI 0) ht
    have h1 : ∫ s in a..t, h' (κ s) = h t - h a := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ ?_)
        (hcont.intervalIntegrable _ _)
      rw [hκid s (hsub hs)]
      exact hh s (hsub hs)
    change h a + ∫ s in a..t, h' (κ s) = h t
    rw [h1]
    ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} {A : E → E →L[ℝ] E} {b : E → E}
  {u : E → ℝ} {lam Lam B : ℝ}

/-- **Chain rule on an interval**: if the values of `u ∈ H¹(Ω)` are in an interval `I`, then
`h ∘ u ∈ H¹(Ω)` for every `C¹` function `h` on `I` with bounded derivative. -/
private theorem memWkp_comp_of_mem_interval (hΩ : volume (Ω : Set E) ≠ ⊤)
    (hu : MemWkp volume Ω 2 1 u) {I : Set ℝ} (hI : I.OrdConnected) {κ : ℝ → ℝ} (hκ : Continuous κ)
    (hκI : ∀ t, κ t ∈ I) (hκid : ∀ t ∈ I, κ t = t) {h h' : ℝ → ℝ} {C : ℝ}
    (hh : ∀ t ∈ I, HasDerivAt h (h' t) t) (hc : ContinuousOn h' I) (hC : ∀ t ∈ I, |h' t| ≤ C)
    (huI : ∀ᵐ x ∂volume.restrict (Ω : Set E), u x ∈ I) :
    MemWkp volume Ω 2 1 (fun x ↦ h (u x)) ∧
      weakFDeriv volume Ω (fun x ↦ h (u x)) =ᵐ[volume.restrict (Ω : Set E)]
        fun x ↦ h' (u x) • weakFDeriv volume Ω u x := by
  obtain ⟨H, hH, hHD, hHh⟩ := exists_contDiff_extension hI hκ hκI hκid hh hc
  have hHC (t : ℝ) : |deriv H t| ≤ C := by
    rw [(hHD t).deriv]
    exact hC _ (hκI t)
  have hae : (fun x ↦ H (u x)) =ᵐ[volume.restrict (Ω : Set E)] fun x ↦ h (u x) :=
    huI.mono fun x hx ↦ hHh _ hx
  refine ⟨(hu.comp_contDiff_of_measure_ne_top hΩ hH (C := C) fun t ↦ ?_).congr_ae hae, ?_⟩
  · rw [← norm_deriv_eq_norm_fderiv]
    exact hHC t
  · refine (weakFDeriv_congr_ae hae).symm.trans ?_
    filter_upwards [((hu.hasWeakFDeriv_weakFDeriv le_rfl).comp_contDiff_real hH
      hHC).weakFDeriv_ae_eq, huI] with x h1 h2
    rw [h1, (hHD _).deriv, hκid _ h2]

/-! ### Subsolutions -/

/-- The product of a square integrable family of linear forms with the flux `A ∇w` is
integrable. -/
theorem IsEllipticCoeff.integrable_flux (hA : IsEllipticCoeff Ω lam Lam A)
    (hu : MemWkp volume Ω 2 1 u) {T : E → E →L[ℝ] ℝ} (hT : MemLp T 2 (volume.restrict Ω)) :
    Integrable (fun x ↦ T x (A x (weakGrad Ω u x))) (volume.restrict Ω) :=
  memLp_one_iff_integrable.1 ((ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).memLp_of_bilin 1 hT
    (hA.memLp_flux hu))

/-- The energy density with a smooth weight `φ` is integrable. -/
private theorem integrable_smul_flux (hA : IsEllipticCoeff Ω lam Lam A) {g φ : E → ℝ}
    (hg : MemWkp volume Ω 2 1 g) (hu : MemWkp volume Ω 2 1 u) (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) :
    Integrable (fun x ↦ (φ x • weakFDeriv volume Ω g x) (A x (weakGrad Ω u x)))
      (volume.restrict Ω) := by
  have hφT : MemLp φ ∞ (volume.restrict (Ω : Set E)) :=
    (hφ.continuous.memLp_of_hasCompactSupport hφc).restrict _
  have hT : MemLp (fun x ↦ φ x • weakFDeriv volume Ω g x) 2 (volume.restrict (Ω : Set E)) :=
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ).memLp_of_bilin 2 hφT
      (hg.memLp_weakFDeriv le_rfl)
  exact hA.integrable_flux hu hT

/-- The integrand of the weak form is integrable. -/
private theorem integrable_weakForm (hA : IsEllipticCoeff Ω lam Lam A)
    (hb : AEStronglyMeasurable b (volume.restrict Ω))
    (hB : ∀ᵐ x ∂volume.restrict (Ω : Set E), ‖b x‖ ≤ B) {φ : E → ℝ}
    (hu : MemWkp volume Ω 2 1 u) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    Integrable (fun x ↦ fderiv ℝ φ x (A x (weakGrad Ω u x)) + weakFDeriv volume Ω u x (b x) * φ x)
      (volume.restrict Ω) := by
  have hφL : MemLp φ 2 (volume.restrict (Ω : Set E)) :=
    (hφ.continuous.memLp_of_hasCompactSupport hφc).restrict _
  have hDφ : MemLp (fderiv ℝ φ) 2 (volume.restrict (Ω : Set E)) :=
    ((hφ.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hφc.fderiv ℝ)).restrict _
  exact (hA.integrable_flux hu hDφ).add ((memLp_drift hb hB hu).integrable_mul hφL)

/-- The weak inequality tested with `φ g`, where `D g = c Du` with `c ≥ 0`, shows that a function
`v` with `Dv = g Du` is a subsolution. -/
private theorem IsWeakSubsolution.of_weakFDeriv_eq (h : IsWeakSubsolution Ω A b 0 0 u)
    (hA : IsEllipticCoeff Ω lam Lam A) (hb : AEStronglyMeasurable b (volume.restrict Ω))
    (hB : ∀ᵐ x ∂volume.restrict (Ω : Set E), ‖b x‖ ≤ B) {g c v : E → ℝ}
    (hg : MemWkp volume Ω 2 1 g) (hg0 : ∀ x, 0 ≤ g x)
    (hc : ∀ᵐ x ∂volume.restrict (Ω : Set E), 0 ≤ c x)
    (hDg : weakFDeriv volume Ω g =ᵐ[volume.restrict (Ω : Set E)]
      fun x ↦ c x • weakFDeriv volume Ω u x)
    (hv : MemWkp volume Ω 2 1 v)
    (hDv : weakFDeriv volume Ω v =ᵐ[volume.restrict (Ω : Set E)]
      fun x ↦ g x • weakFDeriv volume Ω u x) : IsWeakSubsolution Ω A b 0 0 v := by
  refine ⟨hv, fun φ hφ ↦ ?_⟩
  have h1 := h.integral_le_smul hA hb hB MemLp.zero MemLp.zero hg hg0 φ.contDiff φ.hasCompactSupport
    φ.tsupport_subset hφ
  simp only [Pi.zero_apply, map_zero, zero_mul, add_zero, integral_zero] at h1
  have h2 : dataForm Ω 0 0 φ = 0 := by simp [dataForm]
  rw [h2]
  have hI1 := integrable_smul_flux hA hg h.1 φ.contDiff φ.hasCompactSupport
  have hI2 := integrable_weakForm hA hb hB hv φ.contDiff φ.hasCompactSupport
  have h3 : 0 ≤ ∫ x in Ω, (φ x • weakFDeriv volume Ω g x) (A x (weakGrad Ω u x)) := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hDg, hA.ae_mul_sq_le_weakFDeriv_apply u, hc] with x hx h4 h5
    simp only [hx, smul_apply, smul_eq_mul]
    exact mul_nonneg (hφ x)
      (mul_nonneg h5 ((mul_nonneg hA.lam_pos.le (sq_nonneg _)).trans h4))
  have h4 : (∫ x in Ω, (φ x • weakFDeriv volume Ω g x) (A x (weakGrad Ω u x))) +
      weakForm Ω A b v φ ≤ 0 := by
    rw [weakForm, ← integral_add hI1 hI2]
    refine (integral_congr_ae ?_).trans_le h1
    filter_upwards [hDv] with x hx
    simp only [weakGrad, hx, map_smul, add_apply, smul_apply, smul_eq_mul]
    ring
  linarith

/-- **Convex functions of subsolutions**: if `G` is `C²` with `0 ≤ G' ≤ C` and `0 ≤ G'' ≤ C`, then
`G ∘ u` is a subsolution for every subsolution `u`. Here `g = G'` and `g' = G''`. -/
theorem IsWeakSubsolution.comp_contDiff (h : IsWeakSubsolution Ω A b 0 0 u)
    (hΩ : volume (Ω : Set E) ≠ ⊤) (hA : IsEllipticCoeff Ω lam Lam A)
    (hb : AEStronglyMeasurable b (volume.restrict Ω))
    (hB : ∀ᵐ x ∂volume.restrict (Ω : Set E), ‖b x‖ ≤ B) {G g g' : ℝ → ℝ} {C : ℝ}
    (hG : ∀ t, HasDerivAt G (g t) t) (hg : ∀ t, HasDerivAt g (g' t) t) (hg' : Continuous g')
    (hg0 : ∀ t, 0 ≤ g t) (hgC : ∀ t, g t ≤ C) (hg'0 : ∀ t, 0 ≤ g' t) (hg'C : ∀ t, g' t ≤ C) :
    IsWeakSubsolution Ω A b 0 0 fun x ↦ G (u x) := by
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun t ↦ (hg t).continuousAt
  obtain ⟨h1, h2⟩ := memWkp_comp_of_mem_interval hΩ h.1 ordConnected_univ continuous_id
    (fun _ ↦ mem_univ _) (fun _ _ ↦ rfl) (fun t _ ↦ hg t) hg'.continuousOn
    (fun t _ ↦ (abs_of_nonneg (hg'0 t)).trans_le (hg'C t)) (ae_of_all _ fun _ ↦ mem_univ _)
  obtain ⟨h3, h4⟩ := memWkp_comp_of_mem_interval hΩ h.1 ordConnected_univ continuous_id
    (fun _ ↦ mem_univ _) (fun _ _ ↦ rfl) (fun t _ ↦ hG t) hgc.continuousOn
    (fun t _ ↦ (abs_of_nonneg (hg0 t)).trans_le (hgC t)) (ae_of_all _ fun _ ↦ mem_univ _)
  exact h.of_weakFDeriv_eq hA hb hB h1 (fun x ↦ hg0 _) (ae_of_all _ fun x ↦ hg'0 _) h2 h3 h4

/-- **Convex functions of subsolutions, by truncation**: let `G` be a convex nondecreasing `C²`
function on `[a, ∞)`, with `g = G'` and `g' = G''`, and let `u ≥ a` be a subsolution. For every
`N > a` there is a subsolution `v` with `G(a) ≤ v ≤ G(u)` and `v = G(u)` where `u ≤ N`. -/
theorem IsWeakSubsolution.exists_truncated_comp (h : IsWeakSubsolution Ω A b 0 0 u)
    (hΩ : volume (Ω : Set E) ≠ ⊤) (hA : IsEllipticCoeff Ω lam Lam A)
    (hb : AEStronglyMeasurable b (volume.restrict Ω))
    (hB : ∀ᵐ x ∂volume.restrict (Ω : Set E), ‖b x‖ ≤ B) {G g g' : ℝ → ℝ} {a N : ℝ} (haN : a < N)
    (hG : ∀ t, a ≤ t → HasDerivAt G (g t) t) (hg : ∀ t, a ≤ t → HasDerivAt g (g' t) t)
    (hg' : ContinuousOn g' (Ici a)) (hg0 : ∀ t, a ≤ t → 0 ≤ g t) (hg'0 : ∀ t, a ≤ t → 0 ≤ g' t)
    (hu : ∀ᵐ x ∂volume.restrict (Ω : Set E), a ≤ u x) :
    ∃ v : E → ℝ, IsWeakSubsolution Ω A b 0 0 v ∧
      ∀ᵐ x ∂volume.restrict (Ω : Set E), G a ≤ v x ∧ v x ≤ G (u x) ∧
        (u x ≤ N → v x = G (u x)) := by
  -- the retraction to `[a, N]`
  set κ : ℝ → ℝ := fun t ↦ min (max t a) N with hκ
  have hκc : Continuous κ := (continuous_id.max continuous_const).min continuous_const
  have hκI (t : ℝ) : κ t ∈ Icc a N := ⟨le_min (le_max_right _ _) haN.le, min_le_right _ _⟩
  have hκid (t : ℝ) (ht : t ∈ Icc a N) : κ t = t := by
    simp only [hκ, max_eq_left ht.1, min_eq_left ht.2]
  have hgc : ContinuousOn g (Ici a) := fun t ht ↦ (hg t ht).continuousAt.continuousWithinAt
  have hgmono : MonotoneOn g (Ici a) := by
    exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici a) hgc
      (fun t ht ↦ (hg t (interior_subset ht)).hasDerivWithinAt)
      fun t ht ↦ hg'0 t (interior_subset ht)
  have hgκ : Continuous fun t ↦ g (κ t) := hgc.comp_continuous hκc fun t ↦ (hκI t).1
  have hgκ0 (t : ℝ) : 0 ≤ g (κ t) := hg0 _ (hκI t).1
  -- the truncated function
  obtain ⟨Γ, -, hΓD, hΓ⟩ := exists_contDiff_extension ordConnected_Icc hκc hκI hκid
    (fun t ht ↦ hG t ht.1) (hgc.mono fun t ht ↦ ht.1)
  have hΓa : Γ a = G a := hΓ a (left_mem_Icc.2 haN.le)
  have hΓG : MonotoneOn (fun t ↦ G t - Γ t) (Ici a) := by
    have hD (t) (ht : a ≤ t) := (hG t ht).sub (hΓD t)
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici a)
      (fun t ht ↦ (hD t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hD t (interior_subset ht)).hasDerivWithinAt) fun t ht ↦ ?_
    have hat : a ≤ t := interior_subset ht
    exact sub_nonneg.2 (hgmono (hκI t).1 hat ((min_le_left _ _).trans_eq (max_eq_left hat)))
  -- the test function
  have hw : MemWkp volume Ω 2 1 fun x ↦ min (max (u x) a) N :=
    (h.1.max_const_of_measure_ne_top hΩ a).min_const_of_measure_ne_top hΩ N
  obtain ⟨C', hC'⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg'.mono fun t (ht : t ∈ Icc a N) ↦ ht.1)
  obtain ⟨h1, h2⟩ := memWkp_comp_of_mem_interval hΩ hw ordConnected_Icc hκc hκI hκid
    (fun t ht ↦ hg t ht.1) (hg'.mono fun t ht ↦ ht.1) hC' (ae_of_all _ fun x ↦ hκI (u x))
  have hDw : weakFDeriv volume Ω (fun x ↦ min (max (u x) a) N) =ᵐ[volume.restrict (Ω : Set E)]
      fun x ↦ ({x | max (u x) a < N} ∩ {x | a < u x}).indicator (fun _ ↦ (1 : ℝ)) x •
        weakFDeriv volume Ω u x := by
    filter_upwards [(h.1.max_const_of_measure_ne_top hΩ a).weakFDeriv_min_const N,
      h.1.weakFDeriv_max_const a] with x h3 h4
    rw [h3]
    by_cases h5 : x ∈ {x | max (u x) a < N} <;> by_cases h6 : x ∈ {x | a < u x} <;>
      simp [indicator, h6, h4]
  obtain ⟨h3, h4⟩ := memWkp_comp_of_mem_interval hΩ h.1 ordConnected_univ continuous_id
    (fun _ ↦ mem_univ _) (fun _ _ ↦ rfl) (fun t _ ↦ hΓD t) hgκ.continuousOn (C := g N)
    (fun t _ ↦ (abs_of_nonneg (hgκ0 t)).trans_le
      (hgmono (hκI t).1 haN.le (hκI t).2)) (ae_of_all _ fun _ ↦ mem_univ _)
  refine ⟨fun x ↦ Γ (u x), h.of_weakFDeriv_eq hA hb hB h1 (fun x ↦ hgκ0 (u x))
    (c := fun x ↦ g' (κ (u x)) *
      ({x | max (u x) a < N} ∩ {x | a < u x}).indicator (fun _ ↦ (1 : ℝ)) x)
    (ae_of_all _ fun x ↦ mul_nonneg (hg'0 _ (hκI (u x)).1)
      (indicator_nonneg (fun _ _ ↦ zero_le_one) x)) ?_ h3 h4, ?_⟩
  · filter_upwards [h2, hDw] with x h5 h6
    rw [h5, h6, smul_smul]
  · filter_upwards [hu] with x hx
    refine ⟨hΓa.symm.trans_le (monotone_of_hasDerivAt_nonneg hΓD hgκ0 hx), ?_,
      fun hxN ↦ hΓ _ ⟨hx, hxN⟩⟩
    have := hΓG self_mem_Ici hx hx
    simp only [hΓa, sub_self] at this
    exact sub_nonneg.1 this

/-! ### Supersolutions -/

/-- **Functions of a supersolution**: for `u ≥ a` in `H¹(Ω)` and a `C¹` function `h` on `[a, ∞)`
with bounded derivative, `h ∘ u ∈ H¹(Ω)` with the differential `h'(u) Du`. -/
theorem memWkp_comp_of_ae_ge (hΩ : volume (Ω : Set E) ≠ ⊤) (hu : MemWkp volume Ω 2 1 u) {a C : ℝ}
    (hua : ∀ᵐ x ∂volume.restrict (Ω : Set E), a ≤ u x) {h h' : ℝ → ℝ}
    (hh : ∀ t, a ≤ t → HasDerivAt h (h' t) t) (hc : ContinuousOn h' (Ici a))
    (hC : ∀ t, a ≤ t → |h' t| ≤ C) :
    MemWkp volume Ω 2 1 (fun x ↦ h (u x)) ∧
      weakFDeriv volume Ω (fun x ↦ h (u x)) =ᵐ[volume.restrict (Ω : Set E)]
        fun x ↦ h' (u x) • weakFDeriv volume Ω u x :=
  memWkp_comp_of_mem_interval hΩ hu ordConnected_Ici (κ := fun t ↦ max t a)
    (continuous_id.max continuous_const)
    (fun t ↦ mem_Ici.2 (le_max_right t a)) (fun _ ht ↦ max_eq_left ht)
    hh hc hC hua

/-- **Testing a supersolution with `φ h(u)`**: for a supersolution `u ≥ a` and a nonnegative `C¹`
function `h` on `[a, ∞)` with bounded derivative,
`0 ≤ ∫ φ h'(u) ⟪A ∇u, ∇u⟫ + h(u) ⟪A ∇u, ∇φ⟫ + φ h(u) b·∇u`. -/
theorem IsWeakSupersolution.integral_comp_nonneg (h : IsWeakSupersolution Ω A b 0 0 u)
    (hΩ : volume (Ω : Set E) ≠ ⊤) (hA : IsEllipticCoeff Ω lam Lam A)
    (hb : AEStronglyMeasurable b (volume.restrict Ω))
    (hB : ∀ᵐ x ∂volume.restrict (Ω : Set E), ‖b x‖ ≤ B) {a C : ℝ}
    (hua : ∀ᵐ x ∂volume.restrict (Ω : Set E), a ≤ u x) {k k' : ℝ → ℝ}
    (hk : ∀ t, a ≤ t → HasDerivAt k (k' t) t) (hc : ContinuousOn k' (Ici a))
    (hC : ∀ t, a ≤ t → |k' t| ≤ C) (hk0 : ∀ t, a ≤ t → 0 ≤ k t) {φ : E → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ Ω) (hφ0 : ∀ x, 0 ≤ φ x) :
    0 ≤ ∫ x in Ω, (φ x * (k' (u x) * weakFDeriv volume Ω u x (A x (weakGrad Ω u x))) +
      k (u x) * fderiv ℝ φ x (A x (weakGrad Ω u x)) +
      φ x * (k (u x) * weakFDeriv volume Ω u x (b x))) := by
  obtain ⟨h1, h2⟩ := memWkp_comp_of_ae_ge hΩ h.1 hua hk hc hC
  have h3 : MemWkp volume Ω 2 1 fun x ↦ max (k (u x)) 0 := h1.posPart
  have hae : (fun x ↦ max (k (u x)) 0) =ᵐ[volume.restrict (Ω : Set E)] fun x ↦ k (u x) :=
    hua.mono fun x hx ↦ max_eq_left (hk0 _ hx)
  have hneg : IsWeakSubsolution Ω A b 0 0 (-u) := by simpa using h.neg
  have h4 := hneg.integral_le_smul hA hb hB MemLp.zero MemLp.zero h3 (fun x ↦ le_max_right _ _)
    hφ hφc hφΩ hφ0
  simp only [Pi.zero_apply, map_zero, zero_mul, add_zero, integral_zero] at h4
  rw [← neg_nonpos, ← integral_neg]
  refine (integral_congr_ae ?_).trans_le h4
  filter_upwards [hae, weakFDeriv_congr_ae hae, h2,
    (h.1.hasWeakFDeriv_weakFDeriv le_rfl).neg.weakFDeriv_ae_eq] with x h5 h6 h7 h8
  have h9 : weakFDeriv volume Ω (-u) x = -weakFDeriv volume Ω u x := h8
  rw [h6, h7]
  simp only [weakGrad, h9, h5, map_neg, neg_apply, add_apply, smul_apply, smul_eq_mul]
  ring

/-- **Convex nonincreasing functions of supersolutions**: let `u ≥ a` be a supersolution and let
`G` be a convex nonincreasing `C²` function on `[a, ∞)`, with `G' = −g` and `G'' = −g'` bounded.
Then `G ∘ u` is a subsolution. -/
theorem IsWeakSupersolution.comp_antitone (h : IsWeakSupersolution Ω A b 0 0 u)
    (hΩ : volume (Ω : Set E) ≠ ⊤) (hA : IsEllipticCoeff Ω lam Lam A)
    (hb : AEStronglyMeasurable b (volume.restrict Ω))
    (hB : ∀ᵐ x ∂volume.restrict (Ω : Set E), ‖b x‖ ≤ B) {a C : ℝ}
    (hua : ∀ᵐ x ∂volume.restrict (Ω : Set E), a ≤ u x) {G g g' : ℝ → ℝ}
    (hG : ∀ t, a ≤ t → HasDerivAt G (-g t) t) (hg : ∀ t, a ≤ t → HasDerivAt g (g' t) t)
    (hg' : ContinuousOn g' (Ici a)) (hg0 : ∀ t, a ≤ t → 0 ≤ g t) (hgC : ∀ t, a ≤ t → g t ≤ C)
    (hg'0 : ∀ t, a ≤ t → g' t ≤ 0) (hg'C : ∀ t, a ≤ t → |g' t| ≤ C) :
    IsWeakSubsolution Ω A b 0 0 fun x ↦ G (u x) := by
  have hneg : IsWeakSubsolution Ω A b 0 0 (-u) := by simpa using h.neg
  have hgc : ContinuousOn g (Ici a) := fun t ht ↦ (hg t ht).continuousAt.continuousWithinAt
  have hDu : weakFDeriv volume Ω (-u) =ᵐ[volume.restrict (Ω : Set E)]
      fun x ↦ -weakFDeriv volume Ω u x := (h.1.hasWeakFDeriv_weakFDeriv le_rfl).neg.weakFDeriv_ae_eq
  obtain ⟨h1, h2⟩ := memWkp_comp_of_ae_ge hΩ h.1 hua hg hg' hg'C
  obtain ⟨h3, h4⟩ := memWkp_comp_of_ae_ge hΩ h.1 hua hG hgc.neg fun t ht ↦ by
    rw [abs_neg, abs_of_nonneg (hg0 t ht)]
    exact hgC t ht
  have hae : (fun x ↦ max (g (u x)) 0) =ᵐ[volume.restrict (Ω : Set E)] fun x ↦ g (u x) :=
    hua.mono fun x hx ↦ max_eq_left (hg0 _ hx)
  refine hneg.of_weakFDeriv_eq hA hb hB h1.posPart (fun x ↦ le_max_right _ _)
    (c := fun x ↦ -g' (u x)) (hua.mono fun x hx ↦ neg_nonneg.2 (hg'0 _ hx)) ?_ h3 ?_
  · filter_upwards [weakFDeriv_congr_ae hae, h2, hDu] with x h5 h6 h7
    rw [h5, h6, h7, neg_smul_neg]
  · filter_upwards [hae, h4, hDu] with x h5 h6 h7
    rw [h5, h6, h7, neg_smul, smul_neg]

end EllipticRegularity

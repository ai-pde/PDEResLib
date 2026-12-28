import PDEResLib.Toolkit.FunctionalAnalysis.SpectralTheory.RieszProjection
import PDEResLib.Toolkit.FunctionalAnalysis.SpectralTheory.AnalyticFredholm
import PDEResLib.Toolkit.FunctionalAnalysis.SpectralTheory.CompactProjection
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Quasi-compact operators

Let `U = V + C` be a bounded operator on a complex Banach space with `‖V‖ < r` and `C` compact.
Outside the disc of radius `r` the spectrum of `U` behaves like that of a compact operator:

* it is finite outside every larger disc, and consists of eigenvalues;
* the Riesz projection onto the part outside a circle `|z| = ρ` (`r < ρ`, the circle avoiding the
  spectrum) has finite rank.

Finiteness and the eigenvalue property come from the analytic Fredholm theorem applied to
`F(z) = (z − V)⁻¹ C` on `{|z| > r}`, where `z − U = (z − V)(1 − F(z))`. Finite rank of the outer
Riesz projection: `1 − P = (2πi)⁻¹ (∮_{|z|=R} − ∮_{|z|=ρ}) ((z − U)⁻¹ − (z − V)⁻¹)` (the `(z − V)⁻¹`
terms cancel by annulus invariance), the integrand `(z − U)⁻¹ C (z − V)⁻¹` is compact, so `1 − P` is
a compact idempotent and has finite rank.

## Main statements

* `finite_spectrum_add_compact`, `hasEigenvalue_add_compact`;
* `finiteDimensional_range_one_sub_rieszProj`.
-/

open Metric

noncomputable section

namespace Spectral

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {V C : X →L[ℂ] X} {r : ℝ}

/-! ### Auxiliary lemmas -/

section Aux

open MeasureTheory

/-- `‖a‖ < ‖z‖` puts `z` in the resolvent set (no `NormOneClass` needed). -/
private theorem qc_mem_resolventSet {a : X →L[ℂ] X} {z : ℂ} (hz : ‖a‖ < ‖z‖) :
    z ∈ resolventSet ℂ a := by
  by_contra h
  have h1 := spectrum.subset_closedBall_norm_mul a (show z ∈ spectrum ℂ a from h)
  rw [mem_closedBall, dist_zero_right] at h1
  have h2 : ‖a‖ * ‖(1 : X →L[ℂ] X)‖ ≤ ‖a‖ :=
    mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le
  linarith

omit [CompleteSpace X] in
/-- `z − (V + C) = (z − V)(1 − R_V(z) C)`. -/
private theorem qc_factor {z : ℂ} (hz : z ∈ resolventSet ℂ V) :
    algebraMap ℂ (X →L[ℂ] X) z - (V + C) =
      (algebraMap ℂ (X →L[ℂ] X) z - V) * (1 - resolvent V z * C) := by
  have h : (algebraMap ℂ (X →L[ℂ] X) z - V) * resolvent V z = 1 :=
    Ring.mul_inverse_cancel _ hz
  rw [mul_sub, mul_one, ← mul_assoc, h, one_mul]
  abel

omit [CompleteSpace X] in
/-- If `z ∈ resolventSet ℂ V`, then `algebraMap ℂ (X →L[ℂ] X) z - (V + C)` is a unit if and only
if `1 - resolvent V z * C` is a unit. -/
private theorem qc_isUnit_iff {z : ℂ} (hz : z ∈ resolventSet ℂ V) :
    IsUnit (algebraMap ℂ (X →L[ℂ] X) z - (V + C)) ↔ IsUnit (1 - resolvent V z * C) := by
  rw [qc_factor hz, ← hz.unit_spec]
  exact Units.isUnit_units_mul _ _

omit [CompleteSpace X] in
/-- If `C` is a compact operator, then `resolvent V z * C` is a compact operator. -/
private theorem qc_compact (hC : IsCompactOperator C) (z : ℂ) :
    IsCompactOperator (resolvent V z * C) :=
  hC.clm_comp (resolvent V z)

/-- If `0 ≤ r`, then `{z : ℂ | r < ‖z‖}` is preconnected. -/
private theorem qc_isPreconnected {r : ℝ} (hr : 0 ≤ r) : IsPreconnected {z : ℂ | r < ‖z‖} := by
  have himg : (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) ''
      (Set.Ioi r ×ˢ Set.univ) = {z : ℂ | r < ‖z‖} := by
    ext z
    constructor
    · rintro ⟨⟨t, θ⟩, ⟨ht, -⟩, rfl⟩
      have ht' : r < t := ht
      simp only [Set.mem_setOf_eq, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (lt_of_le_of_lt hr ht')]
      exact ht'
    · intro hz
      exact ⟨(‖z‖, Complex.arg z), ⟨hz, Set.mem_univ _⟩, Complex.norm_mul_exp_arg_mul_I z⟩
  rw [← himg]
  exact (isPreconnected_Ioi.prod isPreconnected_univ).image _ (by fun_prop)

/-- If `‖V‖ < r`, then `fun z ↦ resolvent V z * C` is analytic on a neighborhood of `{z : ℂ | r <
‖z‖}`. -/
private theorem qc_analytic (hV : ‖V‖ < r) :
    AnalyticOnNhd ℂ (fun z ↦ resolvent V z * C) {z : ℂ | r < ‖z‖} := by
  refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_)
    (isOpen_lt continuous_const continuous_norm)
  have hzρ : z ∈ resolventSet ℂ V := qc_mem_resolventSet (lt_trans hV hz)
  exact ((spectrum.hasDerivAt_resolvent_const_left hzρ).differentiableAt.mul_const
    C).differentiableWithinAt

/-- The analytic Fredholm theorem for `1 − R_V(z) C` on `{|z| > r}`: the non-invertible points are
finite in every compact subset. -/
private theorem qc_finite_not_isUnit (hC : IsCompactOperator C) (hV : ‖V‖ < r) :
    ∀ K : Set ℂ, IsCompact K → K ⊆ {z : ℂ | r < ‖z‖} →
      {z ∈ K | ¬ IsUnit (1 - resolvent V z * C)}.Finite := by
  have hr0 : 0 ≤ r := (norm_nonneg V).trans hV.le
  rcases forall_not_isUnit_one_sub_or_meromorphicOn_inverse
      (isOpen_lt continuous_const continuous_norm) (qc_isPreconnected hr0)
    (qc_analytic hV) (fun z _ ↦ qc_compact hC z) with h | h
  · exfalso
    set z₀ : ℂ := ((‖V + C‖ + r + 1 : ℝ) : ℂ) with hz₀
    have hn : ‖z₀‖ = ‖V + C‖ + r + 1 := by
      rw [hz₀, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hz₀Ω : z₀ ∈ {z : ℂ | r < ‖z‖} := by
      show r < ‖z₀‖
      rw [hn]; linarith [norm_nonneg (V + C)]
    have hzV : z₀ ∈ resolventSet ℂ V := qc_mem_resolventSet (lt_trans hV hz₀Ω)
    have hzU : z₀ ∈ resolventSet ℂ (V + C) := qc_mem_resolventSet (by rw [hn]; linarith)
    exact h z₀ hz₀Ω ((qc_isUnit_iff hzV).mp hzU)
  · exact h.1

omit [CompleteSpace X] in
/-- The second resolvent identity `R_U − R_V = R_U C R_V` for `U = V + C`. -/
private theorem qc_res_sub {z : ℂ} (hzU : z ∈ resolventSet ℂ (V + C))
    (hzV : z ∈ resolventSet ℂ V) :
    resolvent (V + C) z - resolvent V z = resolvent (V + C) z * C * resolvent V z := by
  have h1 : resolvent (V + C) z * (algebraMap ℂ (X →L[ℂ] X) z - (V + C)) = 1 :=
    Ring.inverse_mul_cancel _ hzU
  have h2 : (algebraMap ℂ (X →L[ℂ] X) z - V) * resolvent V z = 1 :=
    Ring.mul_inverse_cancel _ hzV
  have hC' : C = (algebraMap ℂ (X →L[ℂ] X) z - V) - (algebraMap ℂ (X →L[ℂ] X) z - (V + C)) := by
    abel
  calc resolvent (V + C) z - resolvent V z
      = resolvent (V + C) z * ((algebraMap ℂ (X →L[ℂ] X) z - V) * resolvent V z) -
          (resolvent (V + C) z * (algebraMap ℂ (X →L[ℂ] X) z - (V + C))) * resolvent V z := by
        rw [h1, h2, mul_one, one_mul]
    _ = resolvent (V + C) z * C * resolvent V z := by
        rw [hC']; noncomm_ring


end Aux

/-- If `‖V‖ < r < r'` and `C` is compact, the spectrum of `V + C` has only finitely many points of
modulus at least `r'`. -/
theorem finite_spectrum_add_compact (hC : IsCompactOperator C) (hV : ‖V‖ < r) {r' : ℝ}
    (hrr' : r < r') : (_root_.spectrum ℂ (V + C) ∩ {z : ℂ | r' ≤ ‖z‖}).Finite := by
  set K := _root_.spectrum ℂ (V + C) ∩ {z : ℂ | r' ≤ ‖z‖} with hK
  have hKc : IsCompact K :=
    (spectrum.isCompact (𝕜 := ℂ) (V + C)).inter_right
      (isClosed_le continuous_const continuous_norm)
  have hKΩ : K ⊆ {z : ℂ | r < ‖z‖} := fun z hz ↦ lt_of_lt_of_le hrr' hz.2
  refine (qc_finite_not_isUnit hC hV K hKc hKΩ).subset fun z hz ↦ ⟨hz, ?_⟩
  have hzV : z ∈ resolventSet ℂ V := qc_mem_resolventSet (lt_trans hV (hKΩ hz))
  rw [← qc_isUnit_iff hzV]
  exact spectrum.mem_iff.mp hz.1

theorem hasEigenvalue_add_compact (hC : IsCompactOperator C) (hV : ‖V‖ < r) {z : ℂ}
    (hz : z ∈ _root_.spectrum ℂ (V + C)) (hrz : r < ‖z‖) :
    Module.End.HasEigenvalue ((V + C : X →L[ℂ] X) : X →ₗ[ℂ] X) z := by
  have hzV : z ∈ resolventSet ℂ V := qc_mem_resolventSet (lt_trans hV hrz)
  have hnu : ¬ IsUnit (1 - resolvent V z * C) := by
    rw [← qc_isUnit_iff hzV]; exact spectrum.mem_iff.mp hz
  rcases (qc_compact (V := V) hC z).hasEigenvalue_or_mem_resolventSet
    (one_ne_zero (α := ℂ)) with h | h
  · obtain ⟨x, hx⟩ := h.exists_hasEigenvector
    have hFx : (resolvent V z * C) x = x := by
      have := hx.apply_eq_smul
      simpa using this
    have hx0 : (1 - resolvent V z * C) x = 0 := by
      change x - (resolvent V z * C) x = 0
      rw [hFx, sub_self]
    have h0 : (algebraMap ℂ (X →L[ℂ] X) z - (V + C)) x = 0 := by
      rw [qc_factor hzV]
      change (algebraMap ℂ (X →L[ℂ] X) z - V) ((1 - resolvent V z * C) x) = 0
      rw [hx0, map_zero]
    have hUx : (V + C) x = z • x := by
      have h1 : (algebraMap ℂ (X →L[ℂ] X) z - (V + C)) x = z • x - (V + C) x := by
        rw [Algebra.algebraMap_eq_smul_one]; rfl
      rw [h1, sub_eq_zero] at h0
      exact h0.symm
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr hUx, hx.2⟩
  · exfalso
    apply hnu
    have h' : IsUnit (algebraMap ℂ (X →L[ℂ] X) 1 - resolvent V z * C) := h
    rwa [map_one] at h'

/-- The Riesz projection onto the spectrum outside `|z| = ρ` has finite rank. -/
theorem finiteDimensional_range_one_sub_rieszProj (hC : IsCompactOperator C) (hV : ‖V‖ < r)
    {ρ : ℝ} (hrρ : r < ρ) (hS : Disjoint (sphere 0 ρ) (_root_.spectrum ℂ (V + C))) :
    FiniteDimensional ℂ
      (LinearMap.range ((1 - rieszProj (V + C) 0 ρ : X →L[ℂ] X) : X →ₗ[ℂ] X)) := by
  set U := V + C with hU
  have hr0 : 0 ≤ r := (norm_nonneg V).trans hV.le
  have hρ0 : 0 < ρ := lt_of_le_of_lt hr0 hrρ
  set R : ℝ := ‖U‖ + ρ + 1 with hRdef
  have hρR : ρ ≤ R := by linarith [norm_nonneg U]
  have hR0 : 0 < R := by linarith
  have hσR : _root_.spectrum ℂ U ⊆ ball 0 R := fun z hz ↦ by
    rw [mem_ball, dist_zero_right]
    by_contra h
    exact hz (qc_mem_resolventSet (by linarith [norm_nonneg U]))
  have hP1 : rieszProj U 0 R = 1 := rieszProj_eq_one hR0 hσR
  have hVz : ∀ z : ℂ, ρ ≤ ‖z‖ → z ∈ resolventSet ℂ V := fun z hz ↦
    qc_mem_resolventSet (by linarith)
  have hUsρ : ∀ z ∈ sphere (0 : ℂ) ρ, z ∈ resolventSet ℂ U := fun z hz ↦ by
    by_contra h
    exact Set.disjoint_left.mp hS hz h
  have hUsR : ∀ z ∈ sphere (0 : ℂ) R, z ∈ resolventSet ℂ U := fun z hz ↦
    qc_mem_resolventSet (by rw [mem_sphere_zero_iff_norm.mp hz]; linarith)
  have hVsρ : ∀ z ∈ sphere (0 : ℂ) ρ, z ∈ resolventSet ℂ V := fun z hz ↦
    hVz z (mem_sphere_zero_iff_norm.mp hz).ge
  have hVsR : ∀ z ∈ sphere (0 : ℂ) R, z ∈ resolventSet ℂ V := fun z hz ↦
    hVz z (by rw [mem_sphere_zero_iff_norm.mp hz]; exact hρR)
  have hcont : ∀ (a : X →L[ℂ] X) (s : Set ℂ), (∀ z ∈ s, z ∈ resolventSet ℂ a) →
      ContinuousOn (resolvent a) s := fun a s hs z hz ↦
    (spectrum.hasDerivAt_resolvent_const_left (hs z hz)).continuousAt.continuousWithinAt
  have hann : (∮ z in C(0, R), resolvent V z) = ∮ z in C(0, ρ), resolvent V z := by
    refine Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable hρ0 hρR
      Set.countable_empty (hcont V _ fun z hz ↦ hVz z ?_) fun z hz ↦
        (spectrum.hasDerivAt_resolvent_const_left (hVz z ?_)).differentiableAt
    · have h2 := hz.2
      rw [mem_ball, dist_zero_right, not_lt] at h2
      exact h2
    · have h2 := hz.1.2
      rw [mem_closedBall, dist_zero_right, not_le] at h2
      exact h2.le
  have iUR := (hcont U _ hUsR).circleIntegrable hR0.le
  have iVR := (hcont V _ hVsR).circleIntegrable hR0.le
  have iUρ := (hcont U _ hUsρ).circleIntegrable hρ0.le
  have iVρ := (hcont V _ hVsρ).circleIntegrable hρ0.le
  have hkey : (1 - rieszProj U 0 ρ : X →L[ℂ] X) =
      (2 * Real.pi * Complex.I)⁻¹ • ((∮ z in C(0, R), (resolvent U z - resolvent V z)) -
        ∮ z in C(0, ρ), (resolvent U z - resolvent V z)) := by
    rw [← hP1]
    simp only [rieszProj]
    rw [circleIntegral.integral_sub iUR iVR, circleIntegral.integral_sub iUρ iVρ, hann,
      ← smul_sub]
    congr 1
    abel
  have hKf : ∀ z, z ∈ resolventSet ℂ U → z ∈ resolventSet ℂ V →
      IsCompactOperator (resolvent U z - resolvent V z) := fun z hzU hzV ↦ by
    rw [qc_res_sub hzU hzV]
    exact (hC.clm_comp (resolvent U z)).comp_clm (resolvent V z)
  have hcR := isCompactOperator_circleIntegral hR0.le ((hcont U _ hUsR).sub (hcont V _ hVsR))
    fun z hz ↦ hKf z (hUsR z hz) (hVsR z hz)
  have hcρ := isCompactOperator_circleIntegral hρ0.le
    ((hcont U _ hUsρ).sub (hcont V _ hVsρ)) fun z hz ↦ hKf z (hUsρ z hz) (hVsρ z hz)
  set S := compactOperator (RingHom.id ℂ) X X
  have hQc : IsCompactOperator (1 - rieszProj U 0 ρ : X →L[ℂ] X) := by
    rw [hkey]
    exact S.smul_mem _ (S.sub_mem hcR hcρ)
  have hPP := rieszProj_mul_self hρ0 hS
  refine finiteDimensional_range_of_compact_idempotent hQc ?_
  rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, hPP]
  abel


end Spectral

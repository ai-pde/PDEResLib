import PDEResLib.Toolkit.FunctionalAnalysis.SpectralTheory.RieszProjection
import PDEResLib.Toolkit.FunctionalAnalysis.SpectralTheory.AnalyticFredholm
import PDEResLib.Toolkit.FunctionalAnalysis.SpectralTheory.CompactProjection

/-!
# Quasi-compact operators

Let `U = V + C` be a bounded operator on a complex Banach space with `‖V‖ < r` and `C` compact.
Outside the disc of radius `r` the spectrum of `U` behaves like that of a compact operator:

* it is finite outside every larger disc, and consists of eigenvalues;
* the Riesz projection onto the part outside a circle `|z| = ρ` (`r < ρ`, the circle avoiding the
  spectrum) has finite rank.

Finiteness and the eigenvalue property come from the analytic Fredholm theorem applied to
`F(z) = (z − V)⁻¹ C` on `{|z| > r}`, where `z − U = (z − V)(1 − F(z))`. Finite rank of the outer
Riesz projection: the Riesz projection of `V` for the same circle is `1`, so
`1 − P = −(2πi)⁻¹ ∮_{|z|=ρ} ((z − U)⁻¹ − (z − V)⁻¹)`; the integrand `(z − U)⁻¹ C (z − V)⁻¹` is
compact, so `1 − P` is a compact idempotent and has finite rank.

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
    z ∈ _root_.resolventSet ℂ a := by
  by_contra h
  have h1 := spectrum.subset_closedBall_norm a (show z ∈ _root_.spectrum ℂ a from h)
  rw [mem_closedBall, dist_zero_right] at h1
  linarith

omit [CompleteSpace X] in
/-- `z − (V + C) = (z − V)(1 − R_V(z) C)`. -/
private theorem qc_factor {z : ℂ} (hz : z ∈ _root_.resolventSet ℂ V) :
    algebraMap ℂ (X →L[ℂ] X) z - (V + C) =
      (algebraMap ℂ (X →L[ℂ] X) z - V) * (1 - _root_.resolvent V z * C) := by
  have h : (algebraMap ℂ (X →L[ℂ] X) z - V) * _root_.resolvent V z = 1 :=
    Ring.mul_inverse_cancel _ hz
  rw [mul_sub, mul_one, ← mul_assoc, h, one_mul]
  abel

omit [CompleteSpace X] in
/-- If `z ∈ resolventSet ℂ V`, then `algebraMap ℂ (X →L[ℂ] X) z - (V + C)` is a unit if and only if
`1 - resolvent V z * C` is a unit. -/
private theorem qc_isUnit_iff {z : ℂ} (hz : z ∈ _root_.resolventSet ℂ V) :
    IsUnit (algebraMap ℂ (X →L[ℂ] X) z - (V + C)) ↔ IsUnit (1 - _root_.resolvent V z * C) := by
  rw [qc_factor hz, ← hz.unit_spec]
  exact Units.isUnit_units_mul _ _

omit [CompleteSpace X] in
/-- If `C` is a compact operator, then `_root_.resolvent V z * C` is a compact operator. -/
private theorem qc_compact (hC : IsCompactOperator C) (z : ℂ) :
    IsCompactOperator (_root_.resolvent V z * C) :=
  hC.clm_comp (_root_.resolvent V z)

/-- If `0 ≤ r`, then `{z : ℂ | r < ‖z‖}` is preconnected. -/
private theorem qc_isPreconnected {r : ℝ} (hr : 0 ≤ r) : IsPreconnected {z : ℂ | r < ‖z‖} := by
  have himg : (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) ''
      (Set.Ioi r ×ˢ Set.univ) = {z : ℂ | r < ‖z‖} := by
    ext z
    constructor
    · rintro ⟨⟨t, θ⟩, ⟨ht, -⟩, rfl⟩
      have ht' : r < t := ht
      simp only [Set.mem_ofPred_eq, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (lt_of_le_of_lt hr ht')]
      exact ht'
    · intro hz
      exact ⟨(‖z‖, Complex.arg z), ⟨hz, Set.mem_univ _⟩, Complex.norm_mul_exp_arg_mul_I z⟩
  rw [← himg]
  exact (isPreconnected_Ioi.prod isPreconnected_univ).image _ (by fun_prop)

/-- If `‖V‖ < r`, then `fun z ↦ resolvent V z * C` is analytic on a neighborhood of
`{z : ℂ | r < ‖z‖}`. -/
private theorem qc_analytic (hV : ‖V‖ < r) :
    AnalyticOnNhd ℂ (fun z ↦ _root_.resolvent V z * C) {z : ℂ | r < ‖z‖} := by
  refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_)
    (isOpen_lt continuous_const continuous_norm)
  have hzρ : z ∈ _root_.resolventSet ℂ V := qc_mem_resolventSet (lt_trans hV hz)
  exact ((spectrum.hasDerivAt_resolvent_const_left hzρ).differentiableAt.mul_const
    C).differentiableWithinAt

/-- The analytic Fredholm theorem for `1 − R_V(z) C` on `{|z| > r}`: the non-invertible points are
finite in every compact subset. -/
private theorem qc_finite_not_isUnit (hC : IsCompactOperator C) (hV : ‖V‖ < r) :
    ∀ K : Set ℂ, IsCompact K → K ⊆ {z : ℂ | r < ‖z‖} →
      {z ∈ K | ¬ IsUnit (1 - _root_.resolvent V z * C)}.Finite := by
  have hr0 : 0 ≤ r := (norm_nonneg V).trans hV.le
  rcases forall_not_isUnit_one_sub_or_meromorphicOn_inverse
      (isOpen_lt continuous_const continuous_norm) (qc_isPreconnected hr0)
    (qc_analytic hV) (fun z _ ↦ qc_compact hC z) with h | h
  · exfalso
    set z₀ : ℂ := ((‖V + C‖ + r + 1 : ℝ) : ℂ) with hz₀
    have hn : ‖z₀‖ = ‖V + C‖ + r + 1 := by
      rw [hz₀, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hz₀Ω : z₀ ∈ {z : ℂ | r < ‖z‖} := by
      change r < ‖z₀‖
      rw [hn]; linarith [norm_nonneg (V + C)]
    have hzV : z₀ ∈ _root_.resolventSet ℂ V := qc_mem_resolventSet (lt_trans hV hz₀Ω)
    have hzU : z₀ ∈ _root_.resolventSet ℂ (V + C) := qc_mem_resolventSet (by rw [hn]; linarith)
    exact h z₀ hz₀Ω ((qc_isUnit_iff hzV).mp hzU)
  · exact h.1

omit [CompleteSpace X] in
/-- The second resolvent identity `R_U − R_V = R_U C R_V` for `U = V + C`. -/
private theorem qc_res_sub {z : ℂ} (hzU : z ∈ _root_.resolventSet ℂ (V + C))
    (hzV : z ∈ _root_.resolventSet ℂ V) :
    _root_.resolvent (V + C) z - _root_.resolvent V z =
      _root_.resolvent (V + C) z * C * _root_.resolvent V z := by
  have h1 : _root_.resolvent (V + C) z * (algebraMap ℂ (X →L[ℂ] X) z - (V + C)) = 1 :=
    Ring.inverse_mul_cancel _ hzU
  have h2 : (algebraMap ℂ (X →L[ℂ] X) z - V) * _root_.resolvent V z = 1 :=
    Ring.mul_inverse_cancel _ hzV
  have hC' : C = (algebraMap ℂ (X →L[ℂ] X) z - V) - (algebraMap ℂ (X →L[ℂ] X) z - (V + C)) := by
    abel
  calc _root_.resolvent (V + C) z - _root_.resolvent V z
      = _root_.resolvent (V + C) z * ((algebraMap ℂ (X →L[ℂ] X) z - V) * _root_.resolvent V z) -
          (_root_.resolvent (V + C) z * (algebraMap ℂ (X →L[ℂ] X) z - (V + C))) *
            _root_.resolvent V z := by
        rw [h1, h2, mul_one, one_mul]
    _ = _root_.resolvent (V + C) z * C * _root_.resolvent V z := by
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
  have hzV : z ∈ _root_.resolventSet ℂ V := qc_mem_resolventSet (lt_trans hV (hKΩ hz))
  rw [← qc_isUnit_iff hzV]
  exact spectrum.mem_iff.mp hz.1

/-- If `C` is compact and `‖V‖ < r`, every spectral value of `V + C` of modulus larger than `r` is
an eigenvalue. -/
theorem hasEigenvalue_add_compact (hC : IsCompactOperator C) (hV : ‖V‖ < r) {z : ℂ}
    (hz : z ∈ _root_.spectrum ℂ (V + C)) (hrz : r < ‖z‖) :
    Module.End.HasEigenvalue ((V + C : X →L[ℂ] X) : X →ₗ[ℂ] X) z := by
  have hzV : z ∈ _root_.resolventSet ℂ V := qc_mem_resolventSet (lt_trans hV hrz)
  have hnu : ¬ IsUnit (1 - _root_.resolvent V z * C) := by
    rw [← qc_isUnit_iff hzV]; exact spectrum.mem_iff.mp hz
  rcases (qc_compact (V := V) hC z).hasEigenvalue_or_mem_resolventSet
    (one_ne_zero (α := ℂ)) with h | h
  · obtain ⟨x, hx⟩ := h.exists_hasEigenvector
    have hFx : (_root_.resolvent V z * C) x = x := by
      have := hx.apply_eq_smul
      simpa using this
    have hx0 : (1 - _root_.resolvent V z * C) x = 0 := by
      change x - (_root_.resolvent V z * C) x = 0
      rw [hFx, sub_self]
    have h0 : (algebraMap ℂ (X →L[ℂ] X) z - (V + C)) x = 0 := by
      rw [qc_factor hzV]
      change (algebraMap ℂ (X →L[ℂ] X) z - V) ((1 - _root_.resolvent V z * C) x) = 0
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
    have h' : IsUnit (algebraMap ℂ (X →L[ℂ] X) 1 - _root_.resolvent V z * C) := h
    rwa [map_one] at h'

/-- The Riesz projection onto the spectrum outside `|z| = ρ` has finite rank. -/
theorem finiteDimensional_range_one_sub_rieszProj (hC : IsCompactOperator C) (hV : ‖V‖ < r)
    {ρ : ℝ} (hrρ : r < ρ) (hS : Disjoint (sphere 0 ρ) (_root_.spectrum ℂ (V + C))) :
    FiniteDimensional ℂ
      (LinearMap.range ((1 - rieszProj (V + C) 0 ρ : X →L[ℂ] X) : X →ₗ[ℂ] X)) := by
  have hr0 : 0 < ρ := ((norm_nonneg V).trans_lt hV).trans hrρ
  have hVz {z : ℂ} (hz : ρ ≤ ‖z‖) : z ∈ _root_.resolventSet ℂ V :=
    qc_mem_resolventSet (by linarith)
  have hσV : _root_.spectrum ℂ V ⊆ ball 0 ρ := fun z hz ↦ by
    rw [mem_ball_zero_iff]
    exact not_le.1 fun h ↦ hz (hVz h)
  have hU {z : ℂ} (hz : z ∈ sphere (0 : ℂ) ρ) : z ∈ _root_.resolventSet ℂ (V + C) :=
    by_contra fun h ↦ Set.disjoint_left.1 hS hz h
  have hVs {z : ℂ} (hz : z ∈ sphere (0 : ℂ) ρ) : z ∈ _root_.resolventSet ℂ V :=
    hVz (mem_sphere_zero_iff_norm.1 hz).ge
  have hcU : ContinuousOn (_root_.resolvent (V + C)) (sphere (0 : ℂ) ρ) := fun z hz ↦
    (spectrum.hasDerivAt_resolvent_const_left (hU hz)).continuousAt.continuousWithinAt
  have hcV : ContinuousOn (_root_.resolvent V) (sphere (0 : ℂ) ρ) := fun z hz ↦
    (spectrum.hasDerivAt_resolvent_const_left (hVs hz)).continuousAt.continuousWithinAt
  -- `1` is the Riesz projection of `V`, and the two resolvents differ by compact operators
  have hkey : (1 - rieszProj (V + C) 0 ρ : X →L[ℂ] X) = -((2 * Real.pi * Complex.I)⁻¹ •
      ∮ z in C(0, ρ), (_root_.resolvent (V + C) z - _root_.resolvent V z)) := by
    rw [circleIntegral.integral_sub (hcU.circleIntegrable hr0.le) (hcV.circleIntegrable hr0.le),
      smul_sub, neg_sub, ← rieszProj_eq_one hr0 hσV, rieszProj, rieszProj]
  have hc := isCompactOperator_circleIntegral hr0.le (hcU.sub hcV) fun z hz ↦ by
    change IsCompactOperator (_root_.resolvent (V + C) z - _root_.resolvent V z : X →L[ℂ] X)
    rw [qc_res_sub (hU hz) (hVs hz)]
    exact (hC.clm_comp (_root_.resolvent (V + C) z)).comp_clm (_root_.resolvent V z)
  have hQ : IsCompactOperator (1 - rieszProj (V + C) 0 ρ : X →L[ℂ] X) := by
    rw [hkey]
    exact (hc.smul ((2 * Real.pi * Complex.I)⁻¹ : ℂ)).neg
  have hP : IsIdempotentElem (rieszProj (V + C) 0 ρ) := rieszProj_mul_self hr0 hS
  exact finiteDimensional_range_of_compact_idempotent hQ hP.one_sub

end Spectral

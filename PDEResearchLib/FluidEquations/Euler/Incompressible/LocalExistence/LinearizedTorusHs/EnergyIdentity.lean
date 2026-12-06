import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Torus.VectorField
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The `L²` energy identity for `Hˢ`-valued primitives

Copied from `Galerkin/Tests/Problem104/Energy.lean`; declarations renamed.

If `w : [0,T] → Hˢ` (`s ≥ 1`) satisfies `w(t) = w₀ − ∫₀ᵗ g` in `H^{s−1}` for a.e. `t`, with
`g ∈ L¹(0,T; H^{s−1})`, then for a.e. `t`

  `‖w(t)‖²_{L²} = ‖w₀‖²_{L²} − 2 ∫₀ᵗ Re ⟨g, w⟩_{L²}`

(`ae_norm_sq_eq_of_primitive`). The proof is mode by mode: each Fourier coefficient is an
absolutely continuous scalar function, and the modes are summed with Fubini, dominated by
`‖g‖_{L²} sup ‖w‖_{L²}` (the primitive representation bounds `w` in `H^{s−1} ⊂ L²`).
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace PDEResLib.TorusSobolev

namespace FluidEquations.IncompressibleTorus

open PDEResLib PDEResLib.TorusSobolev.VectorField
open PDEResLib.TorusSobolev (VectorField)

variable {d : Type*} [Fintype d] {s : ℝ}

/-- `|‖a‖² − ‖b‖²| ≤ 2C ‖a − b‖` for `‖a‖, ‖b‖ ≤ C`. -/
private lemma abs_norm_sq_sub_le {E : Type*} [NormedAddCommGroup E] {a b : E} {C : ℝ}
    (ha : ‖a‖ ≤ C) (hb : ‖b‖ ≤ C) : |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ 2 * C * ‖a - b‖ := by
  have h1 : ‖a‖ ^ 2 - ‖b‖ ^ 2 = (‖a‖ - ‖b‖) * (‖a‖ + ‖b‖) := by ring
  rw [h1, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖a‖ + ‖b‖)]
  have h2 := abs_norm_sub_norm_le a b
  calc |‖a‖ - ‖b‖| * (‖a‖ + ‖b‖) ≤ ‖a - b‖ * (2 * C) := by
        apply mul_le_mul h2 (by linarith) (by positivity) (norm_nonneg _)
    _ = 2 * C * ‖a - b‖ := by ring

/-- The `L²` energy identity for the continuous primitive `W(t) = W₀ − ∫₀ᵗ G` in `L²`. -/
private lemma norm_sq_primitive {T : ℝ} (hT : 0 < T) (W₀ : VectorField d 0)
    {G : ℝ → VectorField d 0}
    (hG : IntervalIntegrable G volume 0 T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖W₀ - ∫ τ in (0 : ℝ)..t, G τ‖ ^ 2
      = ‖W₀‖ ^ 2 - 2 * ∫ τ in (0 : ℝ)..t, (⟪G τ, W₀ - ∫ σ in (0 : ℝ)..τ, G σ⟫_ℂ).re := by
  set W : ℝ → VectorField d 0 := fun t => W₀ - ∫ τ in (0 : ℝ)..t, G τ with hW
  set f : ℝ → ℝ := fun t => ‖W t‖ ^ 2 with hf
  have hsub : ∀ x ∈ uIcc 0 T, IntervalIntegrable G volume 0 x := fun x hx =>
    hG.mono_set (uIcc_subset_uIcc left_mem_uIcc hx)
  have hsubn : ∀ x ∈ uIcc 0 T, IntervalIntegrable (fun τ => ‖G τ‖) volume 0 x := fun x hx =>
    (hsub x hx).norm
  -- `W` is bounded on `[0,T]`
  have hWc : ContinuousOn W (uIcc 0 T) :=
    continuousOn_const.sub (intervalIntegral.continuousOn_primitive_interval' hG left_mem_uIcc)
  obtain ⟨C, hC⟩ := (isCompact_uIcc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn hWc
  -- `f = ‖W‖²` is absolutely continuous
  have hφ : AbsolutelyContinuousOnInterval (fun x => ∫ τ in (0 : ℝ)..x, ‖G τ‖) 0 T :=
    hG.norm.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hpt : ∀ x ∈ uIcc 0 T, ∀ y ∈ uIcc 0 T, dist (f x) (f y)
      ≤ 2 * C * dist (∫ τ in (0 : ℝ)..x, ‖G τ‖) (∫ τ in (0 : ℝ)..y, ‖G τ‖) := by
    intro x hx y hy
    rw [Real.dist_eq, Real.dist_eq]
    refine (abs_norm_sq_sub_le (hC x hx) (hC y hy)).trans ?_
    have hxy : W x - W y = ∫ τ in x..y, G τ := by
      simp only [hW]
      rw [sub_sub_sub_cancel_left,
          intervalIntegral.integral_interval_sub_left (hsub y hy) (hsub x hx)]
    have hxyn : (∫ τ in (0 : ℝ)..x, ‖G τ‖) - ∫ τ in (0 : ℝ)..y, ‖G τ‖ = -∫ τ in x..y, ‖G τ‖ := by
      rw [intervalIntegral.integral_interval_sub_left (hsubn x hx) (hsubn y hy),
        intervalIntegral.integral_symm]
    rw [hxy, hxyn, abs_neg]
    have h0C : 0 ≤ C := (norm_nonneg _).trans (hC x hx)
    gcongr
    exact intervalIntegral.norm_integral_le_abs_integral_norm
  have hfac : AbsolutelyContinuousOnInterval f 0 T := by
    unfold AbsolutelyContinuousOnInterval at hφ ⊢
    apply squeeze_zero' ?_ ?_ (by simpa using hφ.const_mul (2 * C))
    · exact Filter.Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => dist_nonneg
    rw [eventually_inf_principal]
    filter_upwards with ⟨n, I⟩ hnI
    simp only [AbsolutelyContinuousOnInterval.disjWithin, mem_setOf_eq] at hnI
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => hpt _ (hnI.1 i hi).1 _ (hnI.1 i hi).2
  -- FTC on `[0,t]`
  have hsub' : uIcc 0 t ⊆ uIcc 0 T := uIcc_subset_uIcc left_mem_uIcc
    (by rw [uIcc_of_le hT.le]; exact ht)
  have hftc := (hfac.mono hsub').integral_deriv_eq_sub
  have hderiv : ∀ᵐ τ, τ ∈ uIoc 0 t →
      deriv f τ = -2 * (⟪G τ, W τ⟫_ℂ).re := by
    filter_upwards [hG.ae_hasDerivAt_integral] with τ hτ hτt
    have hτT : τ ∈ uIcc 0 T := hsub' (uIoc_subset_uIcc hτt)
    have h1 : HasDerivAt W (-G τ) τ := by
      simpa using (hτ hτT 0 left_mem_uIcc).const_sub W₀
    rw [h1.norm_sq.deriv, real_inner_eq, inner_neg_right, Complex.neg_re,
      ← inner_conj_symm, Complex.conj_re]
    ring
  rw [intervalIntegral.integral_congr_ae hderiv, intervalIntegral.integral_const_mul] at hftc
  simp only [hf, hW, intervalIntegral.integral_same, sub_zero] at hftc
  linarith

/-- **`L²` energy identity** for a primitive `w = w₀ − ∫₀ᵗ g` with `g ∈ L¹(0,T; H^{s−1})`. -/
theorem ae_norm_sq_eq_of_primitive (hs : 1 ≤ s) {T : ℝ} (hT : 0 < T) {w : ℝ → VectorField d s}
    (hwm : AEStronglyMeasurable w (volume.restrict (Ioc 0 T))) (w₀ : VectorField d s)
    {g : ℝ → VectorField d (s - 1)} (hg : IntegrableOn g (Ioc 0 T))
    (hw : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
      VectorField.inclusion (t := s - 1) (by linarith) (w t) = VectorField.inclusion (by linarith)
          w₀ - ∫ τ in (0 : ℝ)..t, g τ) :
    ∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
      ‖(VectorField.inclusion (t := 0) (by linarith) (w t) : VectorField d 0)‖ ^ 2
        = ‖(VectorField.inclusion (t := 0) (by linarith) w₀ : VectorField d 0)‖ ^ 2
          - 2 * ∫ τ in (0 : ℝ)..t,
              (⟪(VectorField.inclusion (t := 0)
                  (by linarith) (g τ) : VectorField d 0), VectorField.inclusion (t := 0)
                      (by linarith) (w τ)⟫_ℂ).re := by
  -- measurability of `w` is not needed: `w` agrees a.e. with the continuous primitive
  have _ := hwm
  have h0 : (0 : ℝ) ≤ s - 1 := by linarith
  set G : ℝ → VectorField d 0 := fun τ => VectorField.inclusion (t := 0) h0 (g τ) with hG
  have hGi : IntervalIntegrable G volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2
      (((VectorField.inclusion (d := d) h0).integrable_comp hg))
  have hgi : IntervalIntegrable g volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2 hg
  set W : ℝ → VectorField d 0 := fun t => VectorField.inclusion (t := 0) (by linarith) w₀ - ∫ τ in
      (0 : ℝ)..t, G τ
    with hW
  have hWw : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), VectorField.inclusion (t := 0) (by linarith) (w t) =
      W t := by
    filter_upwards [hw, ae_restrict_mem measurableSet_Ioc] with t ht htI
    have h := congrArg (VectorField.inclusion (t := 0) h0) ht
    have hgt : IntervalIntegrable g volume 0 t := hgi.mono_set
      (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le hT.le]; exact Ioc_subset_Icc_self htI))
    rw [VectorField.inclusion_inclusion, map_sub, VectorField.inclusion_inclusion,
        ← ContinuousLinearMap.intervalIntegral_comp_comm _ hgt] at h
    exact h
  have hWw' := (ae_restrict_iff' measurableSet_Ioc).1 hWw
  filter_upwards [hWw, ae_restrict_mem measurableSet_Ioc] with t ht htI
  rw [ht]
  have hint : ∫ τ in (0 : ℝ)..t,
      (⟪(VectorField.inclusion (t := 0) (by linarith) (g τ) : VectorField d 0),
          VectorField.inclusion (t := 0) (by linarith) (w τ)⟫_ℂ).re
      = ∫ τ in (0 : ℝ)..t, (⟪G τ, W τ⟫_ℂ).re := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hWw'] with τ hτ hτt
    rw [uIoc_of_le htI.1.le] at hτt
    rw [hτ ⟨hτt.1, hτt.2.trans htI.2⟩]
  rw [hint]
  exact norm_sq_primitive hT _ hGi (Ioc_subset_Icc_self htI)

end FluidEquations.IncompressibleTorus

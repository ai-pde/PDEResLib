import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Space-time test functions `φ : ℝ × ℝⁿ → ℝ`: time slices and their derivatives

Distributional formulations of evolution equations on `(0,T) × ℝⁿ` test against
`φ ∈ C_c^∞((0,T) × ℝⁿ)`. This module records the elementary facts about such functions needed to
pass between the space-time formulation and the semigroup (`L²`-valued) formulation:

* the time slices `φ(t,·)` are compactly supported (uniformly, in `xSupport φ = π₂(supp φ)`),
  continuous and in every `L^p` (`SpaceTimeTest.hasCompactSupport_slice`,
  `SpaceTimeTest.memLp_slice`), with `L¹` norms bounded uniformly in `t`
  (`SpaceTimeTest.integral_norm_slice_le`);
* **continuity of the slices in `L²`**: `t ↦ φ(t,·) ∈ L²(ℝⁿ)` is continuous for continuous
  compactly supported `φ` (`SpaceTimeTest.continuous_toLp_slice`, by uniform continuity);
* for `φ ∈ C^∞`: the time derivative of the slices is `∂ₜφ(t,x) = Dφ(t,x)(1,0)`
  (`SpaceTimeTest.deriv_slice_t`, jointly continuous), and the spatial Laplacian of the slices
  `Δ(φ(t,·))(x) = Σᵢ D²φ(t,x)[(0,eᵢ),(0,eᵢ)]` is jointly continuous in `(t,x)`
  (`SpaceTimeTest.laplacian_slice_eq`, `SpaceTimeTest.continuous_laplacian_slice`), and both vanish
  outside `tsupport φ`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Laplacian InnerProductSpace

noncomputable section

namespace SpaceTimeTest

variable {n : ℕ}

/-! ### Slices of continuous compactly supported functions -/

section slices

variable {φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}

/-- The spatial projection of the support, `π₂(tsupport φ)`: all slices are supported in it. -/
def xSupport (φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  Prod.snd '' tsupport φ

/-- The spatial support of a compactly supported space-time function is compact. -/
theorem isCompact_xSupport (hφc : HasCompactSupport φ) : IsCompact (xSupport φ) :=
  hφc.image continuous_snd

/-- A space-time function vanishes at every point outside its spatial support, at all times. -/
theorem eq_zero_of_notMem_xSupport (t : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ xSupport φ) :
    φ (t, x) = 0 := by
  by_contra h
  exact hx ⟨(t, x), subset_tsupport _ h, rfl⟩

/-- The time slices of a compactly supported function have compact support. -/
theorem hasCompactSupport_slice (hφc : HasCompactSupport φ) (t : ℝ) :
    HasCompactSupport fun x ↦ φ (t, x) :=
  HasCompactSupport.intro (isCompact_xSupport hφc) fun _ hx ↦ eq_zero_of_notMem_xSupport t hx

/-- The time slices of a continuous function are continuous. -/
theorem continuous_slice (hφ : Continuous φ) (t : ℝ) : Continuous fun x ↦ φ (t, x) :=
  hφ.comp (continuous_const.prodMk continuous_id)

/-- The time slices of a continuous, compactly supported function are in every `L^p`. -/
theorem memLp_slice (hφ : Continuous φ) (hφc : HasCompactSupport φ) (t : ℝ) (p : ℝ≥0∞) :
    MemLp (fun x ↦ φ (t, x)) p volume :=
  (continuous_slice hφ t).memLp_of_hasCompactSupport (hasCompactSupport_slice hφc t)

/-- The time slices of a continuous, compactly supported function are integrable. -/
theorem integrable_slice (hφ : Continuous φ) (hφc : HasCompactSupport φ) (t : ℝ) :
    Integrable fun x ↦ φ (t, x) :=
  (continuous_slice hφ t).integrable_of_hasCompactSupport (hasCompactSupport_slice hφc t)

/-- A continuous compactly supported function is bounded. -/
theorem exists_bound (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p, |φ p| ≤ C := by
  obtain ⟨C, hC⟩ := hφc.exists_bound_of_continuousOn hφ.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun p ↦ ?_⟩
  by_cases hp : p ∈ tsupport φ
  · exact (hC p hp).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hp, abs_zero]
    exact le_max_right _ _

/-- Uniform `L¹` bound of the slices: `∫ |φ(t,x)| dx ≤ C · |π₂(supp φ)|`. -/
theorem integral_norm_slice_le (hφ : Continuous φ) (hφc : HasCompactSupport φ) {C : ℝ}
    (hC : ∀ p, |φ p| ≤ C) (t : ℝ) :
    ∫ x, ‖φ (t, x)‖ ≤ C * (volume (xSupport φ)).toReal := by
  have hK : volume (xSupport φ) < ⊤ := (isCompact_xSupport hφc).measure_lt_top
  have hsupp : (Function.support fun x ↦ φ (t, x)) ⊆ xSupport φ := fun x hx ↦ by
    by_contra h
    exact hx (eq_zero_of_notMem_xSupport t h)
  have hzero : ∀ x, x ∉ xSupport φ → ‖φ (t, x)‖ = 0 := fun x hx ↦ by
    rw [norm_eq_zero]; exact eq_zero_of_notMem_xSupport t hx
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  calc ∫ x in xSupport φ, ‖φ (t, x)‖ ≤ ∫ _x in xSupport φ, C := by
        refine setIntegral_mono_on ?_ ?_ (isCompact_xSupport hφc).measurableSet fun x _ ↦ ?_
        · exact (integrable_slice hφ hφc t).norm.integrableOn
        · exact integrableOn_const hK.ne
        · rw [Real.norm_eq_abs]; exact hC (t, x)
    _ = C * (volume (xSupport φ)).toReal := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
        rfl

/-- **The slices are continuous in `L²`**: for continuous compactly supported `φ`, the map
`t ↦ φ(t,·) ∈ L²(ℝⁿ)` is continuous. -/
theorem continuous_toLp_slice (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    Continuous fun t ↦ (memLp_slice hφ hφc t 2).toLp _ := by
  refine Metric.continuous_iff.2 fun t ε hε ↦ ?_
  set K := xSupport φ with hK
  have hKfin : volume K ≠ ⊤ := (isCompact_xSupport hφc).measure_lt_top.ne
  set M : ℝ := (volume K).toReal ^ (1 / 2 : ℝ) + 1 with hM
  have hMpos : 0 < M := by positivity
  have hεM : 0 < ε / M := div_pos hε hMpos
  obtain ⟨δ, hδ, hδφ⟩ :=
    Metric.uniformContinuous_iff.1 (hφc.uniformContinuous_of_continuous hφ) (ε / M) hεM
  refine ⟨δ, hδ, fun t' ht' ↦ ?_⟩
  rw [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp]
  have hsupp : (Function.support fun x ↦ φ (t', x) - φ (t, x)) ⊆ K := fun x hx ↦ by
    by_contra h
    apply hx
    change φ (t', x) - φ (t, x) = 0
    rw [eq_zero_of_notMem_xSupport t' h, eq_zero_of_notMem_xSupport t h, sub_zero]
  have hb : ∀ᵐ x ∂(volume.restrict K), ‖φ (t', x) - φ (t, x)‖ ≤ ε / M := by
    refine ae_of_all _ fun x ↦ ?_
    have hd : dist ((t', x) : ℝ × EuclideanSpace ℝ (Fin n)) (t, x) < δ := by
      rw [Prod.dist_eq, dist_self]
      exact max_lt ht' hδ
    have := hδφ hd
    rw [dist_eq_norm] at this
    exact this.le
  have h1 : eLpNorm (fun x ↦ φ (t', x) - φ (t, x)) 2 volume ≤
      (volume K) ^ (1 / 2 : ℝ) * ENNReal.ofReal (ε / M) := by
    rw [← eLpNorm_restrict_eq_of_support_subset (by fun_prop) hsupp]
    refine (eLpNorm_le_of_ae_bound (by fun_prop) hb).trans (le_of_eq ?_)
    rw [Measure.restrict_apply_univ]
    norm_num
  calc (eLpNorm (fun x ↦ φ (t', x) - φ (t, x)) 2 volume).toReal
      ≤ ((volume K) ^ (1 / 2 : ℝ) * ENNReal.ofReal (ε / M)).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hKfin)
          ENNReal.ofReal_ne_top) h1
    _ = (volume K).toReal ^ (1 / 2 : ℝ) * (ε / M) := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_rpow, ENNReal.toReal_ofReal hεM.le]
    _ < ε := by
        have hlt : (volume K).toReal ^ (1 / 2 : ℝ) < M := by rw [hM]; linarith
        calc (volume K).toReal ^ (1 / 2 : ℝ) * (ε / M) < M * (ε / M) :=
              mul_lt_mul_of_pos_right hlt hεM
          _ = ε := mul_div_cancel₀ ε hMpos.ne'

end slices

/-! ### Derivatives of the slices of a smooth function -/

section smooth

variable {φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ ∞ φ)
include hφ

/-- `∂ₜ φ(t,x) = Dφ(t,x)(1,0)`. -/
theorem hasDerivAt_slice_t (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun τ ↦ φ (τ, x)) (fderiv ℝ φ (t, x) (1, 0)) t :=
  (hφ.differentiable (by simp) (t, x)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))

/-- The time derivative of a slice is the space-time derivative in the direction `(1, 0)`. -/
theorem deriv_slice_t (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    deriv (fun τ ↦ φ (τ, x)) t = fderiv ℝ φ (t, x) (1, 0) :=
  (hasDerivAt_slice_t hφ t x).deriv

/-- The time derivative of the slices is jointly continuous. -/
theorem continuous_deriv_slice_t :
    Continuous fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ deriv (fun τ ↦ φ (τ, p.2)) p.1 := by
  have : (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ deriv (fun τ ↦ φ (τ, p.2)) p.1) =
      fun p ↦ fderiv ℝ φ p (1, 0) := funext fun p ↦ deriv_slice_t hφ p.1 p.2
  rw [this]
  exact (hφ.continuous_fderiv (by simp)).clm_apply continuous_const

/-- The time derivative of the slices vanishes outside `tsupport φ`. -/
theorem deriv_slice_t_eq_zero {p : ℝ × EuclideanSpace ℝ (Fin n)} (hp : p ∉ tsupport φ) :
    deriv (fun τ ↦ φ (τ, p.2)) p.1 = 0 := by
  rw [deriv_slice_t hφ]
  have : fderiv ℝ φ p = 0 := by
    by_contra h
    exact hp (support_fderiv_subset ℝ h)
  rw [this, zero_apply]

/-- `D(φ(t,·))(x) = Dφ(t,x) ∘ inr`. -/
theorem fderiv_slice_x (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y ↦ φ (t, y)) x =
      (fderiv ℝ φ (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n))) :=
  ((hφ.differentiable (by simp) (t, x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)).fderiv

omit hφ in
/-- The spatial differential `p ↦ Dφ(p) ∘ inr`. -/
def spatialFDeriv (φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (fderiv ℝ φ p).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))

/-- The spatial derivative of a smooth space-time function is smooth in space and time. -/
theorem contDiff_spatialFDeriv : ContDiff ℝ ∞ (spatialFDeriv φ) :=
  (hφ.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const

/-- `D²(φ(t,·))(x) = D(spatialFDeriv φ)(t,x) ∘ inr`. -/
theorem fderiv_fderiv_slice_x (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ (fun y ↦ φ (t, y))) x =
      (fderiv ℝ (spatialFDeriv φ) (t, x)).comp
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n))) := by
  have : fderiv ℝ (fun y ↦ φ (t, y)) = fun y ↦ spatialFDeriv φ (t, y) :=
    funext fun y ↦ fderiv_slice_x hφ t y
  rw [this]
  exact (((contDiff_spatialFDeriv hφ).differentiable (by simp) (t, x)).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_right t x)).fderiv

/-- **Laplacian of the slices**: `Δ(φ(t,·))(x) = Σᵢ D(spatialFDeriv φ)(t,x)(0,eᵢ)(eᵢ)`. -/
theorem laplacian_slice_eq (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Δ (fun y ↦ φ (t, y)) x = ∑ i, fderiv ℝ (spatialFDeriv φ) (t, x)
      ((ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n))) (EuclideanSpace.single i 1))
      (EuclideanSpace.single i 1) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin n) ℝ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iteratedFDeriv_two_apply, fderiv_fderiv_slice_x hφ]
  simp [EuclideanSpace.basisFun_apply]

/-- The Laplacian of the slices is jointly continuous in `(t,x)`. -/
theorem continuous_laplacian_slice :
    Continuous fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ Δ (fun y ↦ φ (p.1, y)) p.2 := by
  have : (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ Δ (fun y ↦ φ (p.1, y)) p.2) =
      fun p ↦ ∑ i, fderiv ℝ (spatialFDeriv φ) p
        ((ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n))) (EuclideanSpace.single i 1))
        (EuclideanSpace.single i 1) :=
    funext fun p ↦ laplacian_slice_eq hφ p.1 p.2
  rw [this]
  refine continuous_finsetSum _ fun i _ ↦ ?_
  exact (((contDiff_spatialFDeriv hφ).continuous_fderiv (by simp)).clm_apply
    continuous_const).clm_apply continuous_const

/-- The Laplacian of the slices vanishes outside `tsupport φ`. -/
theorem laplacian_slice_eq_zero {p : ℝ × EuclideanSpace ℝ (Fin n)} (hp : p ∉ tsupport φ) :
    Δ (fun y ↦ φ (p.1, y)) p.2 = 0 := by
  rw [laplacian_slice_eq hφ]
  have hG : tsupport (spatialFDeriv φ) ⊆ tsupport φ := by
    refine closure_minimal ?_ (isClosed_tsupport φ)
    intro q hq
    by_contra h
    have : fderiv ℝ φ q = 0 := by
      by_contra h'
      exact h (support_fderiv_subset ℝ h')
    exact hq (by simp [spatialFDeriv, this])
  have : fderiv ℝ (spatialFDeriv φ) p = 0 := by
    by_contra h
    exact hp (hG (support_fderiv_subset ℝ h))
  simp [this]

end smooth

end SpaceTimeTest

end

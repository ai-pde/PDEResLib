import PDEResLib.Toolkit.Calculus.Cutoffs.SmoothCutoffGlobalExtension
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Mollification.Basic

/-!
# The product rule for weak derivatives and `C¹` multipliers

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `Ω ⊆ E` open
and `F` a real Banach space. `Sobolev/Basic/WeakDeriv.lean` proves the product rule
`∂_v (ψ • f) = ψ • ∂_v f + (∂_v ψ) • f` for a multiplier `ψ` smooth on `Ω`, where `φ ψ` is again a
test function. This file only asks `ψ ∈ C¹(Ω)`, and allows vector-valued multipliers through a
continuous bilinear map. It is the first-order step of the Leibniz rule
(`Sobolev/Calculus/Leibniz/Leibniz.lean`) for multipliers of finite smoothness.

## Main results

* `PDEResLib.HasWeakLineDeriv.smul_of_contDiffOn`, `PDEResLib.HasWeakFDeriv.smul_of_contDiffOn`:
  for `ψ ∈ C¹(Ω)` and a weak derivative `g` of `f` along `v`, `ψ • g + (∂_v ψ) • f` is a weak
  derivative of `ψ • f` along `v`; the same for weak differentials.
* `PDEResLib.HasWeakLineDeriv.bilin_of_contDiffOn`, `PDEResLib.HasWeakFDeriv.bilin_of_contDiffOn`:
  for a continuous bilinear map `Φ : G →L[ℝ] F →L[ℝ] H`, `G` finite-dimensional, and
  `c ∈ C¹(Ω; G)`, `∂_v Φ(c, f) = Φ(c, ∂_v f) + Φ(∂_v c, f)` weakly.

## Implementation notes

* For `ψ ∈ C¹(Ω)` the product `φ ψ` of a test function with `ψ` is only a `C¹` function with compact
  support in `Ω`. Such functions are limits in `C¹` of test functions supported in a common compact
  set (`PDEResLib.exists_seq_testFunction_tendstoUniformly`), so weak derivatives can be tested with
  them (`PDEResLib.HasWeakLineDeriv.integral_fderiv_smul_eq_neg_of_contDiff_one`).
* The bilinear version is reduced to the scalar one by expanding `c` in a basis of `G`; the
  statement is basis-free.
-/

open MeasureTheory TopologicalSpace Distributions Filter Set
open scoped ContDiff Topology Convolution ENNReal NNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {Ω : Opens E} {f g : E → F} {v : E} {ψ : E → ℝ}

/-! ### Testing weak derivatives with `C¹` functions -/

omit [CompleteSpace F] in
/-- **Weak derivatives can be tested with `C¹` functions**: if `g` is a weak derivative of `f` along
`v` on `Ω`, then `∫ ∂_v φ • f = -∫ φ • g` for every `φ ∈ C¹` with compact support in `Ω`. -/
theorem HasWeakLineDeriv.integral_fderiv_smul_eq_neg_of_contDiff_one
    (h : HasWeakLineDeriv μ Ω f v g) {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hφΩ : tsupport φ ⊆ Ω) : ∫ x, fderiv ℝ φ x v • f x ∂μ = -∫ x, φ x • g x ∂μ := by
  obtain ⟨K, χ, hK, hKΩ, hχK, hχ, hDχ⟩ := exists_seq_testFunction_tendstoUniformly hφ hφc hφΩ
  have key {a : ℕ → E → ℝ} {a₀ : E → ℝ} {u : E → F} (ha : TendstoUniformly a a₀ atTop)
      (hac : ∀ n, Continuous (a n)) (haK : ∀ n, ∀ x ∉ K, a n x = 0) (ha₀ : ∃ C, ∀ x, ‖a₀ x‖ ≤ C)
      (hu : LocallyIntegrableOn u Ω μ) :
      Tendsto (fun n ↦ ∫ x, a n x • u x ∂μ) atTop (𝓝 (∫ x, a₀ x • u x ∂μ)) := by
    have huK : IntegrableOn u K μ := hu.integrableOn_compact_subset hKΩ hK
    have e (n : ℕ) : ∫ x, a n x • u x ∂μ = ∫ x in K, a n x • u x ∂μ :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [haK n x hx, zero_smul]).symm
    have e₀ : ∫ x, a₀ x • u x ∂μ = ∫ x in K, a₀ x • u x ∂μ :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [tendsto_nhds_unique (ha.tendsto_at x) 
          (tendsto_const_nhds.congr fun n ↦ (haK n x hx).symm), zero_smul]).symm
    obtain ⟨C, hC⟩ := ha₀
    simp only [e, e₀]
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ (C + 1) * ‖u x‖)
      (.of_forall fun n ↦ (hac n).aestronglyMeasurable.smul huK.1) ?_ (huK.norm.const_mul _)
      (.of_forall fun x ↦ (ha.tendsto_at x).smul_const _)
    filter_upwards [Metric.tendstoUniformly_iff.1 ha 1 one_pos] with n hn
    refine .of_forall fun x ↦ ?_
    rw [norm_smul]
    gcongr
    have := hn x
    rw [dist_comm, dist_eq_norm] at this
    linarith [hC x, norm_le_norm_add_norm_sub' (a n x) (a₀ x)]
  have h1 := key (a := fun n x ↦ fderiv ℝ (χ n) x v)
    ((ContinuousLinearMap.apply ℝ ℝ v).uniformContinuous.comp_tendstoUniformly hDχ)
    (fun n ↦ ((χ n).contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)
    (fun n x hx ↦ by rw [fderiv_of_notMem_tsupport ℝ fun h' ↦ hx (hχK n h'), zero_apply])
    (((hφ.continuous_fderiv one_ne_zero).clm_apply
      continuous_const).bounded_above_of_compact_support (hφc.fderiv_apply (𝕜 := ℝ) v)) h.1
  have h2 := key hχ (fun n ↦ (χ n).contDiff.continuous)
    (fun n x hx ↦ image_eq_zero_of_notMem_tsupport fun h' ↦ hx (hχK n h'))
    (hφ.continuous.bounded_above_of_compact_support hφc) h.2.1
  exact tendsto_nhds_unique h1 (h2.neg.congr fun n ↦
    ((hasWeakLineDeriv_iff_integral.1 h).2.2 (χ n)).symm)

/-! ### The scalar product rule -/

omit [CompleteSpace F] in
/-- The integration-by-parts identity of the product rule with a `C¹` multiplier, tested against
one test function. -/
private theorem integral_fderiv_smul_smul_eq (hψ : ContDiffOn ℝ 1 ψ Ω)
    (h : HasWeakLineDeriv μ Ω f v g) (φ : 𝓓(Ω, ℝ)) :
    ∫ x, fderiv ℝ φ x v • ψ x • f x ∂μ =
      -(∫ x, φ x • ψ x • g x ∂μ + ∫ x, φ x • fderiv ℝ ψ x v • f x ∂μ) := by
  have hK : ∀ x ∉ tsupport φ, φ x = 0 ∧ fderiv ℝ φ x = 0 := fun x hx ↦
    ⟨image_eq_zero_of_notMem_tsupport hx, fderiv_of_notMem_tsupport ℝ hx⟩
  have h0 := contDiff_smul_of_tsupport_subset (φ.contDiff.of_le (by simp)) Ω.isOpen
    φ.tsupport_subset hψ
  have h1 := h.integral_fderiv_smul_eq_neg_of_contDiff_one h0 φ.hasCompactSupport.smul_right
    ((closure_mono (Function.support_smul_subset_left _ _)).trans φ.tsupport_subset)
  have hs := Ω.isOpen.isLocallyClosed
  have e (x : E) : fderiv ℝ (fun x ↦ φ x • ψ x) x v • f x =
      fderiv ℝ φ x v • ψ x • f x + φ x • fderiv ℝ ψ x v • f x := by
    by_cases hx : x ∈ tsupport φ
    · rw [fderiv_fun_smul (φ.contDiff.differentiable (by simp) x)
        ((hψ.differentiableOn one_ne_zero).differentiableAt
          (Ω.isOpen.mem_nhds (φ.tsupport_subset hx)))]
      simp [add_smul, mul_smul, add_comm]
    · have : fderiv ℝ (fun x ↦ φ x • ψ x) x = 0 := fderiv_of_notMem_tsupport ℝ fun h' ↦ hx
        (closure_mono (Function.support_smul_subset_left _ _) h')
      rw [this]
      simp [hK x hx]
  simp only [e, smul_assoc] at h1
  rw [integral_add (integrable_fderiv_testFunction_smul φ v
      (h.1.continuousOn_smul hs hψ.continuousOn))
    (TestFunction.integrable_smul φ (h.1.continuousOn_smul hs
      ((hψ.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).clm_apply continuousOn_const)))] at h1
  rw [neg_add, ← h1, add_neg_cancel_right]

omit [CompleteSpace F] in
/-- **Product rule with a `C¹` multiplier**: if `g` is a weak derivative of `f` along `v` on `Ω`
and `ψ ∈ C¹(Ω)`, then `ψ • g + (∂_v ψ) • f` is a weak derivative of `ψ • f` along `v`. -/
theorem HasWeakLineDeriv.smul_of_contDiffOn (hψ : ContDiffOn ℝ 1 ψ Ω)
    (h : HasWeakLineDeriv μ Ω f v g) :
    HasWeakLineDeriv μ Ω (fun x ↦ ψ x • f x) v (fun x ↦ ψ x • g x + fderiv ℝ ψ x v • f x) := by
  have hs : IsLocallyClosed (Ω : Set E) := Ω.isOpen.isLocallyClosed
  have hψc : ContinuousOn ψ Ω := hψ.continuousOn
  have hdψ : ContinuousOn (fun x ↦ fderiv ℝ ψ x v) Ω :=
    (hψ.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).clm_apply continuousOn_const
  refine ⟨h.1.continuousOn_smul hs hψc,
    (h.2.1.continuousOn_smul hs hψc).add (h.1.continuousOn_smul hs hdψ), fun φ ↦ ?_⟩
  rw [setIntegral_fderiv_testFunction_smul_eq_integral, setIntegral_testFunction_smul_eq_integral]
  simp only [smul_add]
  rw [integral_add (TestFunction.integrable_smul φ (h.2.1.continuousOn_smul hs hψc))
    (TestFunction.integrable_smul φ (h.1.continuousOn_smul hs hdψ))]
  exact integral_fderiv_smul_smul_eq hψ h φ

/-- **Product rule with a `C¹` multiplier** for weak differentials:
`D (ψ • f) = ψ • Df + Dψ ⊗ f` weakly on `Ω` for `ψ ∈ C¹(Ω)`. -/
theorem HasWeakFDeriv.smul_of_contDiffOn {Df : E → E →L[ℝ] F} (hψ : ContDiffOn ℝ 1 ψ Ω)
    (h : HasWeakFDeriv μ Ω f Df) :
    HasWeakFDeriv μ Ω (fun x ↦ ψ x • f x)
      (fun x ↦ ψ x • Df x + (fderiv ℝ ψ x).smulRight (f x)) := by
  have hs : IsLocallyClosed (Ω : Set E) := Ω.isOpen.isLocallyClosed
  refine ⟨LocallyIntegrableOn.add (ε'' := E →L[ℝ] F) (h.1.continuousOn_smul hs hψ.continuousOn)
    (locallyIntegrableOn_bilin_of_continuousOn (StrongDual.smulRightL ℝ E F) Ω.isOpen
      (hψ.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl) h.locallyIntegrableOn),
    fun v ↦ ?_⟩
  simpa using (h.2 v).smul_of_contDiffOn hψ

/-! ### Vector-valued multipliers -/

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

/-- **Product rule for a bilinear map**: if `g` is a weak derivative of `f` along `v` on `Ω`,
`c ∈ C¹(Ω; G)` with `G` finite-dimensional and `Φ` is continuous bilinear, then
`Φ(c, g) + Φ(∂_v c, f)` is a weak derivative of `Φ(c, f)` along `v`. -/
theorem HasWeakLineDeriv.bilin_of_contDiffOn (Φ : G →L[ℝ] F →L[ℝ] H) {c : E → G}
    (hc : ContDiffOn ℝ 1 c Ω) (h : HasWeakLineDeriv μ Ω f v g) :
    HasWeakLineDeriv μ Ω (fun x ↦ Φ (c x) (f x)) v
      (fun x ↦ Φ (c x) (g x) + Φ (fderiv ℝ c x v) (f x)) := by
  classical
  set b := Module.finBasis ℝ G
  set L : G ≃L[ℝ] (Fin (Module.finrank ℝ G) → ℝ) := b.equivFunL
  set ℓ : Fin (Module.finrank ℝ G) → G →L[ℝ] ℝ := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (Module.finrank ℝ G) ↦ ℝ) i).comp
      (L : G →L[ℝ] (Fin (Module.finrank ℝ G) → ℝ))
  set a : Fin (Module.finrank ℝ G) → E → ℝ := fun i x ↦ ℓ i (c x)
  have hℓ : ∀ i y, ℓ i y = L y i := fun i y ↦ rfl
  have ha : ∀ i, ContDiffOn ℝ 1 (a i) Ω := fun i ↦ (ℓ i).contDiff.comp_contDiffOn hc
  have hi : ∀ i ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ G))),
      HasWeakLineDeriv μ Ω (fun x ↦ a i x • Φ (b i) (f x)) v
        (fun x ↦ a i x • Φ (b i) (g x) + fderiv ℝ (a i) x v • Φ (b i) (f x)) := fun i _ ↦
    (h.continuousLinearMap_comp (Φ (b i))).smul_of_contDiffOn (ha i)
  have hsum := hasWeakLineDeriv_finset_sum Finset.univ hi
  have hrepr : ∀ y : G, ∑ i, L y i • b i = y := fun y ↦ b.sum_equivFun y
  refine hsum.congr_ae (ae_of_all _ fun x ↦ ?_)
    (ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun x hx ↦ ?_)
  · simp only [a, hℓ]
    conv_rhs => rw [← hrepr (c x)]
    simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply]
  · have hcd : DifferentiableAt ℝ c x :=
      (hc.differentiableOn one_ne_zero).differentiableAt (Ω.isOpen.mem_nhds hx)
    have hda : ∀ i, fderiv ℝ (a i) x v = L (fderiv ℝ c x v) i := fun i ↦ by
      have : a i = ℓ i ∘ c := rfl
      rw [this, fderiv_comp x (ContinuousLinearMap.differentiableAt _) hcd,
        ContinuousLinearMap.fderiv]
      rfl
    simp only [hda]
    simp only [Finset.sum_add_distrib, a, hℓ]
    conv_rhs => rw [← hrepr (c x), ← hrepr (fderiv ℝ c x v)]
    simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply]

/-- **Product rule for a bilinear map** for weak differentials:
`D Φ(c, f) = Φ(c, Df) + Φ(Dc, f)` weakly on `Ω`, for `c ∈ C¹(Ω; G)` with `G` finite-dimensional. -/
theorem HasWeakFDeriv.bilin_of_contDiffOn (Φ : G →L[ℝ] F →L[ℝ] H) {c : E → G}
    {Df : E → E →L[ℝ] F} (hc : ContDiffOn ℝ 1 c Ω) (h : HasWeakFDeriv μ Ω f Df) :
    HasWeakFDeriv μ Ω (fun x ↦ Φ (c x) (f x))
      (fun x ↦ (Φ (c x)).comp (Df x) + (Φ.flip (f x)).comp (fderiv ℝ c x)) := by
  refine ⟨LocallyIntegrableOn.add (ε'' := E →L[ℝ] H)
    (locallyIntegrableOn_bilin_of_continuousOn ((ContinuousLinearMap.compL ℝ E F H).comp Φ)
      Ω.isOpen hc.continuousOn h.locallyIntegrableOn_deriv)
    (locallyIntegrableOn_bilin_of_continuousOn
      ((ContinuousLinearMap.compL ℝ E G H).comp Φ.flip).flip Ω.isOpen
      (hc.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl) h.locallyIntegrableOn), fun v ↦ ?_⟩
  simpa using (h.2 v).bilin_of_contDiffOn Φ hc

end PDEResLib

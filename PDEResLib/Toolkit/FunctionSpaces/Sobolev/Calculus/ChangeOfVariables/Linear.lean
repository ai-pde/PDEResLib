import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.MemWkp

/-!
# Weak derivatives and Sobolev spaces under linear changes of variables

Let `E`, `E'` be finite-dimensional real normed spaces with their Borel σ-algebras and additive
Haar measures `μ`, `μ'`, let `Ω' ⊆ E'` be open and `L : E ≃L[ℝ] E'`. This file shows that weak
derivatives, weak differentials and the Sobolev classes `W^{k,p}` (`Sobolev/Basic/Defs.lean`) are
invariant under the change of variables `f ↦ f ∘ L` from `Ω'` to `L⁻¹(Ω')`
(`Opens.comap ⟨L, L.continuous⟩ Ω'`), and deduces the cases of translations, dilations and linear
isometries.

## Main results

* `PDEResLib.testFunctionComp`: the pullback `φ ∘ T` of a test function by a smooth
  homeomorphism, with the chain rule `PDEResLib.fderiv_testFunctionComp_continuousLinearEquiv`:
  `∂_w (φ ∘ L) = (∂_{L w} φ) ∘ L`. Pulling back by `T.symm` inverts it
  (`PDEResLib.testFunctionComp_symm_comp`).
* `PDEResLib.exists_map_continuousLinearEquiv_eq_smul`: `L` pushes `μ` forward to `c • μ'` for
  some `c > 0` (uniqueness of Haar measure), hence `∫_{L⁻¹ s} h ∘ L dμ = c ∫_s h dμ'`
  (`PDEResLib.setIntegral_comp_continuousLinearEquiv_of_map_eq`,
  `PDEResLib.exists_setIntegral_comp_continuousLinearEquiv`). Local integrability and `Lᵖ`
  membership are invariant (`PDEResLib.locallyIntegrableOn_comp_continuousLinearEquiv_iff`,
  `PDEResLib.memLp_comp_continuousLinearEquiv_iff`).
* `PDEResLib.HasWeakLineDeriv.comp_continuousLinearEquiv`: if `g` is a weak derivative of `f`
  along `L w` on `Ω'`, then `g ∘ L` is a weak derivative of `f ∘ L` along `w` on `L⁻¹(Ω')`;
  `PDEResLib.HasWeakFDeriv.comp_continuousLinearEquiv`: `D (f ∘ L) x = (Df (L x)).comp L`; and the
  equivalences `PDEResLib.hasWeakLineDeriv_comp_continuousLinearEquiv_iff`,
  `PDEResLib.hasWeakFDeriv_comp_continuousLinearEquiv_iff`.
* `PDEResLib.MemWkp.comp_continuousLinearEquiv`, `PDEResLib.memWkp_comp_continuousLinearEquiv_iff`:
  `f ∘ L ∈ W^{k,p}(L⁻¹(Ω'))` iff `f ∈ W^{k,p}(Ω')`; the `j`-th derivative of `f ∘ L` is
  `x ↦ (D^j f (L x)).compContinuousLinearMap (fun _ ↦ L)`.
* Special cases: translations `x ↦ x + a` for any right-invariant measure
  (`PDEResLib.HasWeakLineDeriv.comp_add_right`, `PDEResLib.HasWeakFDeriv.comp_add_right`,
  `PDEResLib.memWkp_comp_add_right_iff`, `PDEResLib.eLpNorm_comp_add_right`); dilations
  `x ↦ t • x`, `t ≠ 0` (`PDEResLib.HasWeakLineDeriv.comp_smul`, `PDEResLib.HasWeakFDeriv.comp_smul`,
  `PDEResLib.memWkp_comp_smul_iff`); homotheties `x ↦ c + a • (x - c)` and affine maps
  `x ↦ b + a • x` for an additive Haar measure (`PDEResLib.lintegral_comp_add_smul`,
  `PDEResLib.lintegral_comp_homothety`: `∫ G ∘ T = |aⁿ|⁻¹ ∫ G`, `n = dim E`, and its consequences
  `PDEResLib.measure_preimage_homothety`, `PDEResLib.eLpNorm_comp_homothety_le`,
  `PDEResLib.eLpNorm_comp_add_smul_le`, `PDEResLib.AEStronglyMeasurable.comp_homothety`);
  linear isometries of an inner product space, which preserve
  every additive Haar measure (`PDEResLib.map_linearIsometryEquiv_eq_self`,
  `PDEResLib.eLpNorm_comp_linearIsometryEquiv`, `PDEResLib.memWkp_comp_linearIsometryEquiv_iff`).

## Implementation notes

All results are deduced from one statement for a homeomorphism `T : E ≃ₜ E'` with constant
derivative `A` (an affine homeomorphism) and smooth inverse, which pushes `μ` forward to `c • μ'`
(`PDEResLib.HasWeakLineDeriv.comp_homeomorph_of_map_eq` and its `HasWeakFDeriv`,
`HasWeakFTaylorSeriesUpTo`, `MemWkp` analogues). This covers continuous linear equivalences
and translations at once. The converse directions are obtained by applying the direct ones to the
inverse map.
-/

open MeasureTheory TopologicalSpace Distributions Set
open scoped ENNReal NNReal ContDiff

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {F : Type*} [NormedAddCommGroup F]

/-! ### Pullback of test functions -/

section TestFunction

variable [NormedSpace ℝ F] {n : ℕ∞} {Ω : Opens E} {Ω' : Opens E'}

/-- The pullback `φ ∘ T` of a test function `φ` on `Ω'` by a homeomorphism `T` of class `Cⁿ`, as a
test function on any open set `Ω ⊇ T⁻¹(Ω')`. -/
def testFunctionComp (φ : 𝓓^{n}(Ω', F)) (T : E ≃ₜ E') (hT : ContDiff ℝ n T)
    (hΩ : T ⁻¹' Ω' ⊆ Ω) : 𝓓^{n}(Ω, F) :=
  ⟨φ ∘ T, φ.contDiff.comp hT, φ.hasCompactSupport.comp_homeomorph T, by
    rw [tsupport_comp_eq_preimage]
    exact (preimage_mono φ.tsupport_subset).trans hΩ⟩

/-- If `T` is of differentiability order `n` and `T ⁻¹' Ω' ⊆ Ω`, then `testFunctionComp φ T hT hΩ
x` equals `φ (T x)`. -/
@[simp]
theorem testFunctionComp_apply (φ : 𝓓^{n}(Ω', F)) (T : E ≃ₜ E') (hT : ContDiff ℝ n T)
    (hΩ : T ⁻¹' Ω' ⊆ Ω) (x : E) : testFunctionComp φ T hT hΩ x = φ (T x) :=
  rfl

/-- Pulling back by `T` and then by `T.symm` gives back the original test function. -/
@[simp]
theorem testFunctionComp_symm_comp (φ : 𝓓^{n}(Ω', F)) (T : E ≃ₜ E') (hT : ContDiff ℝ n T)
    (hΩ : T ⁻¹' Ω' ⊆ Ω) (hT' : ContDiff ℝ n T.symm) (hΩ' : T.symm ⁻¹' Ω ⊆ Ω') :
    testFunctionComp (testFunctionComp φ T hT hΩ) T.symm hT' hΩ' = φ :=
  TestFunction.ext fun y ↦ by simp

/-- **Chain rule** for the pullback of a test function by a homeomorphism with derivative `A`. -/
theorem fderiv_testFunctionComp_apply (φ : 𝓓^{n}(Ω', F)) (hn : n ≠ 0) (T : E ≃ₜ E')
    (hT : ContDiff ℝ n T) (hΩ : T ⁻¹' Ω' ⊆ Ω) {A : E →L[ℝ] E'} {x : E}
    (hA : HasFDerivAt T A x) (w : E) :
    fderiv ℝ (testFunctionComp φ T hT hΩ) x w = fderiv ℝ φ (T x) (A w) := by
  have hφ : DifferentiableAt ℝ φ (T x) :=
    (φ.contDiff.differentiable (by exact_mod_cast hn)).differentiableAt
  change fderiv ℝ (φ ∘ T) x w = _
  rw [fderiv_comp x hφ hA.differentiableAt, hA.fderiv]
  rfl

/-- **Chain rule** for the pullback of a test function by a continuous linear equivalence `L`:
`∂_w (φ ∘ L) = (∂_{L w} φ) ∘ L`. -/
theorem fderiv_testFunctionComp_continuousLinearEquiv (φ : 𝓓^{n}(Ω', F)) (hn : n ≠ 0)
    (L : E ≃L[ℝ] E') (hΩ : L ⁻¹' Ω' ⊆ Ω) (x w : E) :
    fderiv ℝ (testFunctionComp φ L.toHomeomorph L.contDiff hΩ) x w = fderiv ℝ φ (L x) (L w) :=
  fderiv_testFunctionComp_apply φ hn L.toHomeomorph L.contDiff hΩ (A := (L : E →L[ℝ] E'))
    L.hasFDerivAt w

end TestFunction

/-! ### Auxiliary maps and preimages -/

section Aux

/-- Pulling an open set back by `L` and then by `L⁻¹` gives it back. -/
private theorem comap_symm_comap (L : E ≃L[ℝ] E') (Ω' : Opens E') :
    Opens.comap ⟨L.symm, L.symm.continuous⟩ (Opens.comap ⟨L, L.continuous⟩ Ω') = Ω' := by
  ext y
  simp

/-- The Fréchet derivative of `Homeomorph.addRight a` at `x` is `ContinuousLinearMap.id ℝ E`. -/
private theorem hasFDerivAt_addRight (a x : E) :
    HasFDerivAt (Homeomorph.addRight a) (ContinuousLinearMap.id ℝ E) x :=
  (hasFDerivAt_id x).add_const a

/-- `(Homeomorph.addRight a).symm` is smooth. -/
private theorem contDiff_addRight_symm (a : E) : ContDiff ℝ ∞ (Homeomorph.addRight a).symm :=
  contDiff_id.add contDiff_const

omit [NormedSpace ℝ E] in
/-- Pulling an open set back by a translation and then by the opposite one gives it back. -/
private theorem comap_addRight_neg_comap (a : E) (Ω : Opens E) :
    Opens.comap ⟨(· + -a), continuous_add_const (-a)⟩
      (Opens.comap ⟨(· + a), continuous_add_const a⟩ Ω) = Ω := by
  ext x
  simp

/-- The dilation `x ↦ t • x` by `t ≠ 0`, as a continuous linear equivalence. -/
private def dilation {t : ℝ} (ht : t ≠ 0) : E ≃L[ℝ] E :=
  { LinearEquiv.smulOfNeZero ℝ E t ht with
    continuous_toFun := continuous_const_smul t
    continuous_invFun := continuous_const_smul t⁻¹ }

/-- Pulling an open set back by a dilation and then by the inverse one gives it back. -/
private theorem comap_smul_inv_comap {t : ℝ} (ht : t ≠ 0) (Ω : Opens E) :
    Opens.comap ⟨(t⁻¹ • ·), continuous_const_smul t⁻¹⟩
      (Opens.comap ⟨(t • ·), continuous_const_smul t⟩ Ω) = Ω := by
  ext x
  simp [smul_inv_smul₀ ht]

end Aux

/-! ### Integrals and integrability under a measure-scaling homeomorphism -/

section Pushforward

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] {μ : Measure X} {ν : Measure Y}
  (T : X ≃ₜ Y)

/-- **Change of variables** for a homeomorphism `T` pushing `μ` forward to `c • ν`:
`∫ h ∘ T dμ = c ∫ h dν`. -/
theorem integral_comp_homeomorph_of_map_eq [NormedSpace ℝ F] {c : ℝ≥0}
    (hμ : μ.map T = c • ν) (h : Y → F) : ∫ x, h (T x) ∂μ = c • ∫ y, h y ∂ν := by
  have := integral_map_equiv (μ := μ) T.toMeasurableEquiv h
  simp only [Homeomorph.toMeasurableEquiv_coe] at this
  rw [← this, hμ, integral_smul_nnreal_measure]

/-- `Lᵖ` membership is preserved by `h ↦ h ∘ T` for a homeomorphism `T` pushing `μ` forward to a
multiple of `ν`. -/
theorem memLp_comp_homeomorph_of_map_eq {c : ℝ≥0} (hμ : μ.map T = c • ν) {h : Y → F}
    {p : ℝ≥0∞} {s : Set Y} (hh : MemLp h p (ν.restrict s)) :
    MemLp (h ∘ T) p (μ.restrict (T ⁻¹' s)) := by
  have := (T.toMeasurableEquiv.memLp_map_measure_iff (g := h) (p := p)
    (μ := μ.restrict (T ⁻¹' s))).1
  simp only [Homeomorph.toMeasurableEquiv_coe] at this
  refine this ?_
  have e := T.toMeasurableEquiv.restrict_map μ s
  simp only [Homeomorph.toMeasurableEquiv_coe] at e
  rw [← e, hμ, Measure.restrict_smul]
  exact hh.smul_measure ENNReal.coe_ne_top

/-- `Lᵖ` seminorms are preserved by `h ↦ h ∘ T` for a homeomorphism `T` pushing `μ` forward to
`ν`. -/
theorem eLpNorm_comp_homeomorph_of_map_eq (hμ : μ.map T = ν) (h : Y → F) (p : ℝ≥0∞)
    (s : Set Y) : eLpNorm (h ∘ T) p (μ.restrict (T ⁻¹' s)) = eLpNorm h p (ν.restrict s) := by
  have e := T.toMeasurableEquiv.restrict_map μ s
  have e' := T.toMeasurableEquiv.measurableEmbedding.eLpNorm_map_measure (g := h) (p := p)
    (μ := μ.restrict (T ⁻¹' s))
  simp only [Homeomorph.toMeasurableEquiv_coe] at e e'
  rw [← e', ← e, hμ]

/-- Local integrability on an open set is preserved by `h ↦ h ∘ T` for a homeomorphism `T`
pushing `μ` forward to a multiple of `ν`. -/
theorem locallyIntegrableOn_comp_homeomorph_of_map_eq [LocallyCompactSpace X]
    [LocallyCompactSpace Y] {c : ℝ≥0} (hμ : μ.map T = c • ν) {h : Y → F} {s : Set Y}
    (hs : IsOpen s) (hh : LocallyIntegrableOn h s ν) :
    LocallyIntegrableOn (h ∘ T) (T ⁻¹' s) μ := by
  rw [locallyIntegrableOn_iff hs.isLocallyClosed] at hh
  rw [locallyIntegrableOn_iff (hs.preimage T.continuous).isLocallyClosed]
  intro k hk hkc
  have hK := hh (T '' k) (image_subset_iff.2 hk) (hkc.image T.continuous)
  have hK' : IntegrableOn h (T '' k) (μ.map T) := by
    rw [hμ, IntegrableOn, Measure.restrict_smul]
    exact hK.smul_measure_nnreal
  have := T.toMeasurableEquiv.measurableEmbedding.integrableOn_map_iff.1 hK'
  simpa [Homeomorph.toMeasurableEquiv_coe, T.preimage_image] using this

end Pushforward

variable [NormedSpace ℝ F] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [MeasurableSpace E'] [BorelSpace E'] [FiniteDimensional ℝ E'] {μ : Measure E} {μ' : Measure E'}

/-! ### Weak derivatives under affine homeomorphisms -/

section Affine

variable (T : E ≃ₜ E') {c : ℝ≥0} (hμ : μ.map T = c • μ') {A : E →L[ℝ] E'}
  (hA : ∀ x, HasFDerivAt T A x) (hT : ContDiff ℝ ∞ T.symm)
include hμ hA hT

variable [CompleteSpace F] {Ω' : Opens E'} {f g : E' → F} {w : E}

omit [CompleteSpace F] in
/-- **Weak derivatives under an affine change of variables**: let `T` be a homeomorphism with
constant derivative `A` and smooth inverse, pushing `μ` forward to `c • μ'`. If `g` is a weak
derivative of `f` along `A w` on `Ω'`, then `g ∘ T` is a weak derivative of `f ∘ T` along `w` on
`T⁻¹(Ω')`. -/
theorem HasWeakLineDeriv.comp_homeomorph_of_map_eq (h : HasWeakLineDeriv μ' Ω' f (A w) g) :
    HasWeakLineDeriv μ (Opens.comap ⟨T, T.continuous⟩ Ω') (f ∘ T) w (g ∘ T) := by
  rw [hasWeakLineDeriv_iff_integral] at h ⊢
  refine ⟨locallyIntegrableOn_comp_homeomorph_of_map_eq T hμ Ω'.isOpen h.1,
    locallyIntegrableOn_comp_homeomorph_of_map_eq T hμ Ω'.isOpen h.2.1, fun ψ ↦ ?_⟩
  let φ : 𝓓(Ω', ℝ) := testFunctionComp ψ T.symm hT fun y hy ↦ by simpa using hy
  have hψ : ∀ x, ψ x = φ (T x) := fun x ↦ (congrArg ψ (T.symm_apply_apply x)).symm
  have hd : ∀ x, fderiv ℝ ψ x w = fderiv ℝ φ (T x) (A w) := fun x ↦ by
    have hφ : DifferentiableAt ℝ φ (T x) :=
      (φ.contDiff.differentiable (by simp)).differentiableAt
    rw [show (ψ : E → ℝ) = φ ∘ T from funext hψ, fderiv_comp x hφ (hA x).differentiableAt,
      (hA x).fderiv]
    rfl
  simp only [Function.comp_apply, hd, hψ]
  rw [integral_comp_homeomorph_of_map_eq T hμ (fun y ↦ fderiv ℝ φ y (A w) • f y), h.2.2 φ,
    integral_comp_homeomorph_of_map_eq T hμ (fun y ↦ φ y • g y), smul_neg]

/-- **Weak differentials under an affine change of variables** `T` with linear part `A`:
`D (f ∘ T) x = (Df (T x)).comp A`. -/
theorem HasWeakFDeriv.comp_homeomorph_of_map_eq {Df : E' → E' →L[ℝ] F}
    (h : HasWeakFDeriv μ' Ω' f Df) :
    HasWeakFDeriv μ (Opens.comap ⟨T, T.continuous⟩ Ω') (f ∘ T) (fun x ↦ (Df (T x)).comp A) :=
  ⟨((ContinuousLinearMap.compL ℝ E E' F).flip A).locallyIntegrableOn_comp
      (locallyIntegrableOn_comp_homeomorph_of_map_eq T hμ Ω'.isOpen h.1),
    fun v ↦ (h.2 (A v)).comp_homeomorph_of_map_eq T hμ hA hT⟩

/-- **Weak differentials under an affine change of variables**: let `T` be a homeomorphism with
constant derivative `A` and smooth inverse, pushing `μ` forward to `c • μ'`. If `D` is a family of
weak differentials of `f` up to order `k` on `Ω'`, then `x ↦ (D j (T x)).compContinuousLinearMap
(fun _ ↦ A)` is a family of weak differentials of `f ∘ T` on `T⁻¹(Ω')`. -/
theorem HasWeakFTaylorSeriesUpTo.comp_homeomorph_of_map_eq {k : ℕ}
    {D : (j : ℕ) → E' → E' [×j]→L[ℝ] F} (h : HasWeakFTaylorSeriesUpTo μ' Ω' k f D) :
    HasWeakFTaylorSeriesUpTo μ (Opens.comap ⟨T, T.continuous⟩ Ω') k (f ∘ T)
      (fun j x ↦ (D j (T x)).compContinuousLinearMap fun _ ↦ A) := by
  obtain ⟨h0, hd⟩ := h
  refine ⟨fun x ↦ ?_, fun j hj ↦ ?_⟩
  · ext m
    simp [h0]
  · have := ((hd j hj).comp_homeomorph_of_map_eq T hμ hA hT).continuousLinearMap_comp
      (ContinuousMultilinearMap.compContinuousLinearMapL fun _ ↦ A)
    convert this using 1
    · ext x m
      rfl
    · ext x v m
      simp only [continuousMultilinearCurryLeftEquiv_apply,
        ContinuousMultilinearMap.compContinuousLinearMap_apply, ContinuousLinearMap.comp_apply,
        ContinuousMultilinearMap.compContinuousLinearMapL_apply]
      congr 1
      ext i
      refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp

/-- **Sobolev functions under an affine change of variables** `T` with linear part `A`: if
`f ∈ W^{k,p}(Ω')`, then `f ∘ T ∈ W^{k,p}(T⁻¹(Ω'))`, with `j`-th derivative
`x ↦ (D^j f (T x)).compContinuousLinearMap (fun _ ↦ A)`. -/
theorem MemWkp.comp_homeomorph_of_map_eq {p : ℝ≥0∞} {k : ℕ} (h : MemWkp μ' Ω' p k f) :
    MemWkp μ (Opens.comap ⟨T, T.continuous⟩ Ω') p k (f ∘ T) := by
  obtain ⟨D, hD, hp⟩ := memWkp_iff.1 h
  refine memWkp_iff.2 ⟨fun j x ↦ (D j (T x)).compContinuousLinearMap fun _ ↦ A,
    hD.comp_homeomorph_of_map_eq T hμ hA hT, fun j hj ↦ ?_⟩
  exact (ContinuousMultilinearMap.compContinuousLinearMapL fun _ ↦ A).comp_memLp'
    (memLp_comp_homeomorph_of_map_eq T hμ (hp j hj))

end Affine

/-! ### Additive Haar measures under continuous linear equivalences -/

omit [FiniteDimensional ℝ E] in
/-- **Uniqueness of Haar measure**: a continuous linear equivalence pushes an additive Haar measure
forward to a positive multiple of any other additive Haar measure. -/
theorem exists_map_continuousLinearEquiv_eq_smul (μ : Measure E) (μ' : Measure E')
    [μ.IsAddHaarMeasure] [μ'.IsAddHaarMeasure] (L : E ≃L[ℝ] E') :
    ∃ c : ℝ≥0, 0 < c ∧ μ.map L = c • μ' :=
  ⟨_, Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure (μ.map L) μ',
    Measure.isAddLeftInvariant_eq_smul (μ.map L) μ'⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- **Linear change of variables** in a set integral: if `L` pushes `μ` forward to `c • μ'`, then
`∫_{L⁻¹ s} h ∘ L dμ = c ∫_s h dμ'`. -/
theorem setIntegral_comp_continuousLinearEquiv_of_map_eq (L : E ≃L[ℝ] E') {c : ℝ≥0}
    (hμ : μ.map L = c • μ') (h : E' → F) (s : Set E') :
    ∫ x in L ⁻¹' s, h (L x) ∂μ = c • ∫ y in s, h y ∂μ' := by
  have := setIntegral_map_equiv (μ := μ) (e := L.toHomeomorph.toMeasurableEquiv) (f := h)
    (s := s)
  simp only [Homeomorph.toMeasurableEquiv_coe, ContinuousLinearEquiv.coe_toHomeomorph] at this
  rw [← this, hμ, Measure.restrict_smul, integral_smul_nnreal_measure]

omit [FiniteDimensional ℝ E] in
/-- **Linear change of variables** for additive Haar measures: there is `c > 0` with
`∫_{L⁻¹ s} h ∘ L dμ = c ∫_s h dμ'` for all `h` and `s`. -/
theorem exists_setIntegral_comp_continuousLinearEquiv (μ : Measure E) (μ' : Measure E')
    [μ.IsAddHaarMeasure] [μ'.IsAddHaarMeasure] (L : E ≃L[ℝ] E') :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ (h : E' → F) (s : Set E'),
      ∫ x in L ⁻¹' s, h (L x) ∂μ = c • ∫ y in s, h y ∂μ' := by
  obtain ⟨c, hc, hμ⟩ := exists_map_continuousLinearEquiv_eq_smul μ μ' L
  exact ⟨c, hc, setIntegral_comp_continuousLinearEquiv_of_map_eq L hμ⟩

/-! ### Weak derivatives under continuous linear equivalences -/

section ContinuousLinearEquiv

variable [μ.IsAddHaarMeasure] [μ'.IsAddHaarMeasure] (L : E ≃L[ℝ] E')

omit [FiniteDimensional ℝ E] in
/-- There exists `c : ℝ≥0` such that `μ.map L.toHomeomorph` equals `c • μ'`. -/
private theorem exists_map_toHomeomorph_eq_smul :
    ∃ c : ℝ≥0, μ.map L.toHomeomorph = c • μ' := by
  obtain ⟨c, -, hc⟩ := exists_map_continuousLinearEquiv_eq_smul μ μ' L
  exact ⟨c, hc⟩

omit [NormedSpace ℝ F] in
/-- Local integrability is preserved by linear changes of variables. -/
theorem locallyIntegrableOn_comp_continuousLinearEquiv {h : E' → F} {s : Set E'}
    (hs : IsOpen s) (hh : LocallyIntegrableOn h s μ') :
    LocallyIntegrableOn (h ∘ L) (L ⁻¹' s) μ := by
  obtain ⟨c, hc⟩ := exists_map_toHomeomorph_eq_smul (μ := μ) (μ' := μ') L
  exact locallyIntegrableOn_comp_homeomorph_of_map_eq L.toHomeomorph hc hs hh

omit [NormedSpace ℝ F] in
/-- Local integrability is invariant under linear changes of variables. -/
theorem locallyIntegrableOn_comp_continuousLinearEquiv_iff {h : E' → F} {s : Set E'}
    (hs : IsOpen s) : LocallyIntegrableOn (h ∘ L) (L ⁻¹' s) μ ↔ LocallyIntegrableOn h s μ' := by
  refine ⟨fun hh ↦ ?_, fun hh ↦ locallyIntegrableOn_comp_continuousLinearEquiv L hs hh⟩
  have := locallyIntegrableOn_comp_continuousLinearEquiv (μ := μ') (μ' := μ) L.symm
    (hs.preimage L.continuous) hh
  rwa [Function.comp_assoc, L.self_comp_symm, Function.comp_id, ← preimage_comp,
    L.self_comp_symm, preimage_id] at this

omit [NormedSpace ℝ F] in
/-- `Lᵖ` membership is invariant under linear changes of variables. -/
theorem memLp_comp_continuousLinearEquiv_iff {h : E' → F} {p : ℝ≥0∞} {s : Set E'} :
    MemLp (h ∘ L) p (μ.restrict (L ⁻¹' s)) ↔ MemLp h p (μ'.restrict s) := by
  refine ⟨fun hh ↦ ?_, fun hh ↦ ?_⟩
  · obtain ⟨c, hc⟩ := exists_map_toHomeomorph_eq_smul (μ := μ') (μ' := μ) L.symm
    have := memLp_comp_homeomorph_of_map_eq L.symm.toHomeomorph hc hh
    rwa [ContinuousLinearEquiv.coe_toHomeomorph, Function.comp_assoc, L.self_comp_symm,
      Function.comp_id, ← preimage_comp, L.self_comp_symm, preimage_id] at this
  · obtain ⟨c, hc⟩ := exists_map_toHomeomorph_eq_smul (μ := μ) (μ' := μ') L
    exact memLp_comp_homeomorph_of_map_eq L.toHomeomorph hc hh

variable [CompleteSpace F] {Ω' : Opens E'} {f g : E' → F} {w : E}

omit [CompleteSpace F] in
/-- **Weak derivatives under a linear change of variables**: if `g` is a weak derivative of `f`
along `L w` on `Ω'`, then `g ∘ L` is a weak derivative of `f ∘ L` along `w` on `L⁻¹(Ω')`. -/
theorem HasWeakLineDeriv.comp_continuousLinearEquiv (h : HasWeakLineDeriv μ' Ω' f (L w) g) :
    HasWeakLineDeriv μ (Opens.comap ⟨L, L.continuous⟩ Ω') (f ∘ L) w (g ∘ L) := by
  obtain ⟨c, hc⟩ := exists_map_toHomeomorph_eq_smul (μ := μ) (μ' := μ') L
  exact h.comp_homeomorph_of_map_eq L.toHomeomorph hc (fun _ ↦ L.hasFDerivAt) L.symm.contDiff

omit [CompleteSpace F] in
/-- Weak derivatives under a linear change of variables, as an equivalence. -/
theorem hasWeakLineDeriv_comp_continuousLinearEquiv_iff :
    HasWeakLineDeriv μ (Opens.comap ⟨L, L.continuous⟩ Ω') (f ∘ L) w (g ∘ L) ↔
      HasWeakLineDeriv μ' Ω' f (L w) g := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_continuousLinearEquiv L⟩
  rw [← L.symm_apply_apply w] at h
  have := h.comp_continuousLinearEquiv (μ := μ') (μ' := μ) L.symm
  rwa [comap_symm_comap, Function.comp_assoc, L.self_comp_symm, Function.comp_id,
    Function.comp_assoc, L.self_comp_symm, Function.comp_id] at this

/-- **Weak differentials under a linear change of variables**: `D (f ∘ L) x = (Df (L x)).comp L`.
-/
theorem HasWeakFDeriv.comp_continuousLinearEquiv {Df : E' → E' →L[ℝ] F}
    (h : HasWeakFDeriv μ' Ω' f Df) :
    HasWeakFDeriv μ (Opens.comap ⟨L, L.continuous⟩ Ω') (f ∘ L)
      (fun x ↦ (Df (L x)).comp (L : E →L[ℝ] E')) := by
  obtain ⟨c, hc⟩ := exists_map_toHomeomorph_eq_smul (μ := μ) (μ' := μ') L
  exact h.comp_homeomorph_of_map_eq L.toHomeomorph hc (fun _ ↦ L.hasFDerivAt) L.symm.contDiff

/-- Weak differentials under a linear change of variables, as an equivalence. -/
theorem hasWeakFDeriv_comp_continuousLinearEquiv_iff {Df : E' → E' →L[ℝ] F} :
    HasWeakFDeriv μ (Opens.comap ⟨L, L.continuous⟩ Ω') (f ∘ L)
        (fun x ↦ (Df (L x)).comp (L : E →L[ℝ] E')) ↔ HasWeakFDeriv μ' Ω' f Df := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_continuousLinearEquiv L⟩
  have := h.comp_continuousLinearEquiv (μ := μ') (μ' := μ) L.symm
  rw [comap_symm_comap, Function.comp_assoc, L.self_comp_symm, Function.comp_id] at this
  convert this using 2 with y
  ext v
  simp

/-- **Sobolev functions under a linear change of variables**: if `f ∈ W^{k,p}(Ω')`, then
`f ∘ L ∈ W^{k,p}(L⁻¹(Ω'))`, with `j`-th derivative
`x ↦ (D^j f (L x)).compContinuousLinearMap (fun _ ↦ L)`. -/
theorem MemWkp.comp_continuousLinearEquiv {p : ℝ≥0∞} {k : ℕ} (h : MemWkp μ' Ω' p k f) :
    MemWkp μ (Opens.comap ⟨L, L.continuous⟩ Ω') p k (f ∘ L) := by
  obtain ⟨c, hc⟩ := exists_map_toHomeomorph_eq_smul (μ := μ) (μ' := μ') L
  exact h.comp_homeomorph_of_map_eq L.toHomeomorph hc (fun _ ↦ L.hasFDerivAt) L.symm.contDiff

/-- Sobolev functions under a linear change of variables, as an equivalence. -/
theorem memWkp_comp_continuousLinearEquiv_iff {p : ℝ≥0∞} {k : ℕ} :
    MemWkp μ (Opens.comap ⟨L, L.continuous⟩ Ω') p k (f ∘ L) ↔ MemWkp μ' Ω' p k f := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_continuousLinearEquiv L⟩
  have := h.comp_continuousLinearEquiv (μ := μ') (μ' := μ) L.symm
  rwa [comap_symm_comap, Function.comp_assoc, L.self_comp_symm, Function.comp_id] at this

end ContinuousLinearEquiv

/-! ### Translations -/

section Translation

variable [μ.IsAddRightInvariant] (a : E)

omit [NormedSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- `μ.map (Homeomorph.addRight a)` equals `(1 : ℝ≥0) • μ`. -/
private theorem map_addRight_eq : μ.map (Homeomorph.addRight a) = (1 : ℝ≥0) • μ := by
  rw [one_smul]
  exact map_add_right_eq_self μ a

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ E] in
/-- Translations preserve `Lᵖ` seminorms on corresponding sets. -/
theorem eLpNorm_comp_add_right (h : E → F) (p : ℝ≥0∞) (s : Set E) :
    eLpNorm (fun x ↦ h (x + a)) p (μ.restrict ((· + a) ⁻¹' s)) = eLpNorm h p (μ.restrict s) :=
  eLpNorm_comp_homeomorph_of_map_eq (Homeomorph.addRight a) (map_add_right_eq_self μ a) h p s

variable [CompleteSpace F] {Ω : Opens E} {f g : E → F} {v : E}

omit [CompleteSpace F] in
/-- **Weak derivatives under translations**: if `g` is a weak derivative of `f` along `v` on `Ω`,
then `g (· + a)` is a weak derivative of `f (· + a)` along `v` on `Ω - a`. -/
theorem HasWeakLineDeriv.comp_add_right (h : HasWeakLineDeriv μ Ω f v g) :
    HasWeakLineDeriv μ (Opens.comap ⟨(· + a), continuous_add_const a⟩ Ω) (fun x ↦ f (x + a))
      v (fun x ↦ g (x + a)) :=
  h.comp_homeomorph_of_map_eq (Homeomorph.addRight a) (map_addRight_eq a)
    (hasFDerivAt_addRight a) (contDiff_addRight_symm a)

omit [CompleteSpace F] in
/-- Weak derivatives under translations, as an equivalence. -/
theorem hasWeakLineDeriv_comp_add_right_iff :
    HasWeakLineDeriv μ (Opens.comap ⟨(· + a), continuous_add_const a⟩ Ω) (fun x ↦ f (x + a))
      v (fun x ↦ g (x + a)) ↔ HasWeakLineDeriv μ Ω f v g := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_add_right a⟩
  simpa [comap_addRight_neg_comap] using h.comp_add_right (-a)

/-- **Weak differentials under translations**: `D (f (· + a)) = (Df) (· + a)`. -/
theorem HasWeakFDeriv.comp_add_right {Df : E → E →L[ℝ] F} (h : HasWeakFDeriv μ Ω f Df) :
    HasWeakFDeriv μ (Opens.comap ⟨(· + a), continuous_add_const a⟩ Ω) (fun x ↦ f (x + a))
      (fun x ↦ Df (x + a)) := by
  simpa [Function.comp_def] using h.comp_homeomorph_of_map_eq (Homeomorph.addRight a)
    (map_addRight_eq a) (hasFDerivAt_addRight a) (contDiff_addRight_symm a)

/-- Weak differentials under translations, as an equivalence. -/
theorem hasWeakFDeriv_comp_add_right_iff {Df : E → E →L[ℝ] F} :
    HasWeakFDeriv μ (Opens.comap ⟨(· + a), continuous_add_const a⟩ Ω) (fun x ↦ f (x + a))
      (fun x ↦ Df (x + a)) ↔ HasWeakFDeriv μ Ω f Df := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_add_right a⟩
  simpa [comap_addRight_neg_comap] using h.comp_add_right (-a)

/-- **Sobolev functions under translations**: if `f ∈ W^{k,p}(Ω)`, then
`f (· + a) ∈ W^{k,p}(Ω - a)`. -/
theorem MemWkp.comp_add_right {p : ℝ≥0∞} {k : ℕ} (h : MemWkp μ Ω p k f) :
    MemWkp μ (Opens.comap ⟨(· + a), continuous_add_const a⟩ Ω) p k (fun x ↦ f (x + a)) :=
  h.comp_homeomorph_of_map_eq (Homeomorph.addRight a) (map_addRight_eq a)
    (hasFDerivAt_addRight a) (contDiff_addRight_symm a)

/-- Sobolev functions under translations, as an equivalence. -/
theorem memWkp_comp_add_right_iff {p : ℝ≥0∞} {k : ℕ} :
    MemWkp μ (Opens.comap ⟨(· + a), continuous_add_const a⟩ Ω) p k (fun x ↦ f (x + a)) ↔
      MemWkp μ Ω p k f := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_add_right a⟩
  simpa [comap_addRight_neg_comap] using h.comp_add_right (-a)

end Translation

/-! ### Dilations -/

section Dilation

variable [μ.IsAddHaarMeasure] {t : ℝ} (ht : t ≠ 0)
include ht

variable [CompleteSpace F] {Ω : Opens E} {f g : E → F} {v : E}

omit [CompleteSpace F] in
/-- **Weak derivatives under dilations**: if `g` is a weak derivative of `f` along `v` on `Ω`, then
`t • g (t • ·)` is a weak derivative of `f (t • ·)` along `v` on `t⁻¹ • Ω`. -/
theorem HasWeakLineDeriv.comp_smul (h : HasWeakLineDeriv μ Ω f v g) :
    HasWeakLineDeriv μ (Opens.comap ⟨(t • ·), continuous_const_smul t⟩ Ω) (fun x ↦ f (t • x)) v
      (fun x ↦ t • g (t • x)) :=
  (h.smul_direction t).comp_continuousLinearEquiv (μ := μ) (μ' := μ) (dilation ht)

/-- **Weak differentials under dilations**: `D (f (t • ·)) = t • (Df) (t • ·)`. -/
theorem HasWeakFDeriv.comp_smul {Df : E → E →L[ℝ] F} (h : HasWeakFDeriv μ Ω f Df) :
    HasWeakFDeriv μ (Opens.comap ⟨(t • ·), continuous_const_smul t⟩ Ω) (fun x ↦ f (t • x))
      (fun x ↦ t • Df (t • x)) := by
  have e : (fun x ↦ t • Df (t • x)) =
      fun x ↦ (Df (dilation ht x)).comp ((dilation (E := E) ht : E ≃L[ℝ] E) : E →L[ℝ] E) := by
    ext x v
    change t • Df (t • x) v = Df (t • x) (t • v)
    simp
  rw [e]
  exact h.comp_continuousLinearEquiv (μ := μ) (μ' := μ) (dilation ht)

/-- **Sobolev functions under dilations**: if `f ∈ W^{k,p}(Ω)`, then
`f (t • ·) ∈ W^{k,p}(t⁻¹ • Ω)`. -/
theorem MemWkp.comp_smul {p : ℝ≥0∞} {k : ℕ} (h : MemWkp μ Ω p k f) :
    MemWkp μ (Opens.comap ⟨(t • ·), continuous_const_smul t⟩ Ω) p k (fun x ↦ f (t • x)) :=
  h.comp_continuousLinearEquiv (μ := μ) (μ' := μ) (dilation ht)

/-- Sobolev functions under dilations, as an equivalence. -/
theorem memWkp_comp_smul_iff {p : ℝ≥0∞} {k : ℕ} :
    MemWkp μ (Opens.comap ⟨(t • ·), continuous_const_smul t⟩ Ω) p k (fun x ↦ f (t • x)) ↔
      MemWkp μ Ω p k f := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_smul ht⟩
  simpa [comap_smul_inv_comap ht, smul_inv_smul₀ ht] using h.comp_smul (inv_ne_zero ht)

end Dilation

/-! ### Change of variables under homotheties -/

section Homothety

open Module

variable [μ.IsAddHaarMeasure]

/-- **Change of variables under an affine map**: `∫ G (b + a • x) dμ = |aⁿ|⁻¹ ∫ G dμ` for `a ≠ 0`,
`n = dim E`, and any `G : E → ℝ≥0∞`. -/
theorem lintegral_comp_add_smul (b : E) {a : ℝ} (ha : a ≠ 0) (G : E → ℝ≥0∞) :
    ∫⁻ x, G (b + a • x) ∂μ = ENNReal.ofReal |a ^ finrank ℝ E|⁻¹ * ∫⁻ y, G y ∂μ := by
  rw [← lintegral_add_left_eq_self (μ := μ) (fun y ↦ G y) b, ← smul_eq_mul,
    ← lintegral_smul_measure, ← abs_inv, ← Measure.map_addHaar_smul μ ha]
  exact (lintegral_map_equiv (fun y ↦ G (b + y))
    (Homeomorph.smulOfNeZero a ha).toMeasurableEquiv).symm

/-- **Change of variables under a homothety**: `∫ G (c + a • (x - c)) dμ = |aⁿ|⁻¹ ∫ G dμ` for
`a ≠ 0`, `n = dim E`, and any `G : E → ℝ≥0∞`. -/
theorem lintegral_comp_homothety (c : E) {a : ℝ} (ha : a ≠ 0) (G : E → ℝ≥0∞) :
    ∫⁻ x, G (c + a • (x - c)) ∂μ = ENNReal.ofReal |a ^ finrank ℝ E|⁻¹ * ∫⁻ y, G y ∂μ := by
  rw [← lintegral_comp_add_smul (μ := μ) c ha G]
  exact lintegral_sub_right_eq_self (fun x ↦ G (c + a • x)) c

/-- The measure of the preimage of a measurable set under a homothety of ratio `a ≠ 0`. -/
theorem measure_preimage_homothety (c : E) {a : ℝ} (ha : a ≠ 0) {S : Set E}
    (hS : MeasurableSet S) :
    μ ((fun x ↦ c + a • (x - c)) ⁻¹' S) = ENNReal.ofReal |a ^ finrank ℝ E|⁻¹ * μ S := by
  have hT : Measurable fun x : E ↦ c + a • (x - c) :=
    (continuous_const.add (continuous_const.smul (continuous_id.sub continuous_const))).measurable
  have := lintegral_comp_homothety (μ := μ) c ha (S.indicator 1)
  rw [lintegral_indicator_one hS] at this
  rw [← this, ← lintegral_indicator_one (hT hS)]
  rfl

/-- Composition with a homothety mapping `A` into `B` preserves a.e. strong measurability from
`μ.restrict B` to `μ.restrict A`. -/
theorem AEStronglyMeasurable.comp_homothety {F : Type*} [TopologicalSpace F] {g : E → F}
    {A B : Set E} (hB : MeasurableSet B) (hg : AEStronglyMeasurable g (μ.restrict B)) (c : E)
    {a : ℝ} (ha : a ≠ 0) (hAB : ∀ x ∈ A, c + a • (x - c) ∈ B) :
    AEStronglyMeasurable (fun x ↦ g (c + a • (x - c))) (μ.restrict A) := by
  have hT : Measurable fun x : E ↦ c + a • (x - c) :=
    (continuous_const.add (continuous_const.smul (continuous_id.sub continuous_const))).measurable
  refine hg.comp_quasiMeasurePreserving
    ⟨hT.aemeasurable, Measure.AbsolutelyContinuous.mk fun N hN hN0 ↦ ?_⟩
  rw [Measure.restrict_apply hN] at hN0
  rw [Measure.map_apply hT hN, Measure.restrict_apply (hT hN)]
  refine le_antisymm ?_ bot_le
  calc μ ((fun x ↦ c + a • (x - c)) ⁻¹' N ∩ A)
      ≤ μ ((fun x ↦ c + a • (x - c)) ⁻¹' (N ∩ B)) :=
        measure_mono fun x hx ↦ ⟨hx.1, hAB x hx.2⟩
    _ = ENNReal.ofReal |a ^ finrank ℝ E|⁻¹ * μ (N ∩ B) :=
        measure_preimage_homothety c ha (hN.inter hB)
    _ = 0 := by rw [hN0, mul_zero]

/-- An affine dilation carries a.e. strong measurability back along its restricted domain. -/
theorem AEStronglyMeasurable.comp_add_smul {F : Type*} [TopologicalSpace F] {g : E → F}
    {A B : Set E} (hg : AEStronglyMeasurable g (μ.restrict B)) (b : E) {a : ℝ} (ha : a ≠ 0)
    (hAB : MapsTo (fun x ↦ b + a • x) A B) :
    AEStronglyMeasurable (fun x ↦ g (b + a • x)) (μ.restrict A) := by
  have h : QuasiMeasurePreserving (fun x ↦ b + a • x) μ μ :=
    (measurePreserving_add_left μ b).quasiMeasurePreserving.comp
      (Measure.quasiMeasurePreserving_smul μ ha)
  exact hg.comp_quasiMeasurePreserving (h.restrict hAB)

/-- **`Lᵖ` norms under a homothety**: if the homothety `T x = c + a • (x - c)`, `a ≠ 0`, maps the
measurable set `A` into the measurable set `B`, then
`‖g ∘ T‖_{Lᵖ(A)} ≤ |aⁿ|^{-1/p} ‖g‖_{Lᵖ(B)}` for `0 < p < ∞`. -/
theorem eLpNorm_comp_homothety_le {F : Type*} [NormedAddCommGroup F] (c : E) {a : ℝ}
    (ha : a ≠ 0) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ⊤) {A B : Set E} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAB : ∀ x ∈ A, c + a • (x - c) ∈ B) {g : E → F}
    (hg : AEStronglyMeasurable g (μ.restrict B)) :
    eLpNorm (fun x ↦ g (c + a • (x - c))) p (μ.restrict A) ≤
      ENNReal.ofReal |a ^ finrank ℝ E|⁻¹ ^ (1 / p.toReal) * eLpNorm g p (μ.restrict B) := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp
    (AEStronglyMeasurable.comp_homothety hB hg c ha hAB),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hg,
    ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  rw [← lintegral_indicator hA, ← lintegral_indicator hB,
    ← lintegral_comp_homothety (μ := μ) c ha]
  refine lintegral_mono fun x ↦ ?_
  by_cases hx : x ∈ A
  · simp [indicator_of_mem hx, indicator_of_mem (hAB x hx)]
  · simp [indicator_of_notMem hx]

/-- **`Lᵖ` norms under an affine map**: if `T x = b + a • x`, `a ≠ 0`, maps the measurable set `A`
into the measurable set `B`, then `‖g ∘ T‖_{Lᵖ(A)} ≤ |aⁿ|^{-1/p} ‖g‖_{Lᵖ(B)}` for `0 < p < ∞`. -/
theorem eLpNorm_comp_add_smul_le {F : Type*} [NormedAddCommGroup F] (b : E) {a : ℝ}
    (ha : a ≠ 0) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ⊤) {A B : Set E} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAB : ∀ x ∈ A, b + a • x ∈ B) {g : E → F}
    (hg : AEStronglyMeasurable g (μ.restrict B)) :
    eLpNorm (fun x ↦ g (b + a • x)) p (μ.restrict A) ≤
      ENNReal.ofReal |a ^ finrank ℝ E|⁻¹ ^ (1 / p.toReal) * eLpNorm g p (μ.restrict B) := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp
    (AEStronglyMeasurable.comp_add_smul hg b ha hAB),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hg,
    ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  rw [← lintegral_indicator hA, ← lintegral_indicator hB,
    ← lintegral_comp_add_smul (μ := μ) b ha]
  refine lintegral_mono fun x ↦ ?_
  by_cases hx : x ∈ A
  · simp [indicator_of_mem hx, indicator_of_mem (hAB x hx)]
  · simp [indicator_of_notMem hx]

end Homothety

/-! ### Linear isometries -/

section LinearIsometryEquiv

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] (ν : Measure H) [ν.IsAddHaarMeasure] (L : H ≃ₗᵢ[ℝ] H)

omit [ν.IsAddHaarMeasure] in
/-- A linear isometry of a finite-dimensional inner product space preserves every additive Haar
measure. -/
theorem map_linearIsometryEquiv_eq_self [IsFiniteMeasureOnCompacts ν] [ν.IsAddLeftInvariant] :
    ν.map L = ν := by
  conv_lhs => rw [Measure.isAddLeftInvariant_eq_smul ν volume]
  rw [Measure.map_smul _ L.continuous.aemeasurable, L.measurePreserving.map_eq,
    ← Measure.isAddLeftInvariant_eq_smul]

omit [NormedSpace ℝ F] [ν.IsAddHaarMeasure] in
/-- Linear isometries preserve `Lᵖ` seminorms on corresponding sets. -/
theorem eLpNorm_comp_linearIsometryEquiv [IsFiniteMeasureOnCompacts ν] [ν.IsAddLeftInvariant]
    (h : H → F) (p : ℝ≥0∞) (s : Set H) :
    eLpNorm (h ∘ L) p (ν.restrict (L ⁻¹' s)) = eLpNorm h p (ν.restrict s) :=
  eLpNorm_comp_homeomorph_of_map_eq L.toHomeomorph (map_linearIsometryEquiv_eq_self ν L) h p s

variable {ν} [CompleteSpace F] {Ω : Opens H} {f g : H → F} {w : H}

omit [CompleteSpace F] in
/-- **Weak derivatives under linear isometries**: if `g` is a weak derivative of `f` along `L w`
on `Ω`, then `g ∘ L` is a weak derivative of `f ∘ L` along `w` on `L⁻¹(Ω)`. -/
theorem HasWeakLineDeriv.comp_linearIsometryEquiv (h : HasWeakLineDeriv ν Ω f (L w) g) :
    HasWeakLineDeriv ν (Opens.comap ⟨L, L.continuous⟩ Ω) (f ∘ L) w (g ∘ L) :=
  h.comp_continuousLinearEquiv (μ := ν) (μ' := ν) L.toContinuousLinearEquiv

/-- **Weak differentials under linear isometries**: `D (f ∘ L) x = (Df (L x)).comp L`. -/
theorem HasWeakFDeriv.comp_linearIsometryEquiv {Df : H → H →L[ℝ] F}
    (h : HasWeakFDeriv ν Ω f Df) :
    HasWeakFDeriv ν (Opens.comap ⟨L, L.continuous⟩ Ω) (f ∘ L)
      (fun x ↦ (Df (L x)).comp (L.toContinuousLinearEquiv : H →L[ℝ] H)) :=
  h.comp_continuousLinearEquiv (μ := ν) (μ' := ν) L.toContinuousLinearEquiv

/-- **Sobolev functions under linear isometries**: `f ∘ L ∈ W^{k,p}(L⁻¹(Ω))` iff
`f ∈ W^{k,p}(Ω)`. -/
theorem memWkp_comp_linearIsometryEquiv_iff {p : ℝ≥0∞} {k : ℕ} :
    MemWkp ν (Opens.comap ⟨L, L.continuous⟩ Ω) p k (f ∘ L) ↔ MemWkp ν Ω p k f :=
  memWkp_comp_continuousLinearEquiv_iff (μ := ν) (μ' := ν) L.toContinuousLinearEquiv

end LinearIsometryEquiv

end PDEResLib

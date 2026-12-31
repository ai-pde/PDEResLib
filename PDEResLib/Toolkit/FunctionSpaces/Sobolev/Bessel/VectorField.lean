import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Products.Basic
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Vector fields in `H^s` and pointwise linear maps

Vector fields `u : E → ℂ^ι` (`ι` a finite type, e.g. `Fin m` for an `m`-component system; not tied
to the dimension of `E`) in the Bessel potential space are the elements of
`H^s(E; ℂ^ι) = BesselPotentialSpace E (EuclideanSpace ℂ ι) s 2` (built on Mathlib's `MemSobolev`):
no separate space of vector fields is introduced. The Fourier multipliers of
`Sobolev/Bessel/Multipliers/Basic.lean` (`inclusion`, `bessel`, `lineDerivCLM`, `proj`,
`projSmooth`) and the products of `Sobolev/Bessel/Products/Basic.lean` already act on any complex
Hilbert space of values; this file adds what is specific to several components. It is the
continuous counterpart of `Sobolev/Torus/VectorField.lean`.

## Main definitions

* `BesselPotentialSpace.postcomp L : H^s(E; F) →L[ℂ] H^s(E; G)` for `L : F →L[ℂ] G`: the pointwise
  application `u ↦ L ∘ u` (on distributions, Mathlib's `PointwiseConvergenceCLM.postcomp`).
* `BesselPotentialSpace.component i : H^s(E; ℂ^ι) →L[ℂ] H^s(E; ℂ)`, `ofComponents`, and the linear
  isometric equivalence `componentsₗᵢ : H^s(E; ℂ^ι) ≃ₗᵢ[ℂ] PiLp 2 (fun _ : ι ↦ H^s(E; ℂ))`.
* `BesselPotentialSpace.map A`: a scalar operator `A : H^s(E; ℂ) →L[ℂ] H^t(E; ℂ)` applied to each
  component.
* The real Hilbert structure `⟪u, v⟫_ℝ = Re ⟪u, v⟫_ℂ` on `H^s(E; F)`
  (`BesselPotentialSpace.instInnerProductSpaceReal`).
* `BesselPotentialSpace.pair f w = ⟨J^{-1} f, J w⟩_{H^s}` for `f ∈ H^{s−1}`, `w ∈ H^{s+1}`, and its
  real part `rpair` as a continuous real bilinear form.

## Main results

* `fourierRep_postcomp`, `toDistribution_postcomp`, `toZeroAtInfty_postcomp`, `norm_postcomp_le`;
  `postcomp` commutes with every Fourier multiplier (`postcomp_mult`, `postcomp_bessel`, …) and with
  the inclusions, and `postcomp_bilinMul` (products).
* `norm_sq_eq_sum` (`‖u‖² = Σᵢ ‖uᵢ‖²`), `inner_eq_sum`, `ext_component`, `component_ofComponents`,
  and the componentwise form of the operators (`component_bessel`, `component_lineDerivCLM`, …).
* Separability of `H^s(E; F)` for separable `F` (`instSeparableSpace`).
* `tendsto_projSmooth_inclusion`: smoothing truncations `H^t → H^s` recover elements of `H^s`;
  `isClosed_inclusion_image_closedBall`: closed `H^s`-balls are closed in `H^t`, `t ≤ s`.
* `norm_pair_le`, `pair_inclusion_left` (`pair` is the `H^s` inner product on `H^s × H^{s+1}`),
  and `eq_zero_of_re_pair`.

Real-valued fields (`BesselPotentialSpace.IsReal`, `IsRealVector`) and the real Hilbert space of
real fields are in `Sobolev/Bessel/Real.lean`.
-/

open MeasureTheory TemperedDistribution FourierTransform Filter Topology
open scoped ENNReal SchwartzMap InnerProductSpace RealInnerProductSpace

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The inverse Fourier transform commutes with continuous linear maps:
`𝓕⁻(L ∘ G) = L (𝓕⁻G)` for integrable `G`. -/
theorem fourierInv_comp_clm {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    (L : F →L[ℂ] G) {H : E → F} (hH : Integrable H) (x : E) :
    𝓕⁻ (fun ξ ↦ L (H ξ)) x = L (𝓕⁻ H x) := by
  rw [Real.fourierInv_eq', Real.fourierInv_eq', ← L.integral_comp_comm]
  · simp only [map_smul]
  · refine hH.norm.mono' ((by fun_prop : Continuous fun v : E ↦
      Complex.exp (↑(2 * Real.pi * ⟪v, x⟫) * Complex.I)).aestronglyMeasurable.smul hH.1)
      (ae_of_all _ fun v ↦ ?_)
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]

namespace BesselPotentialSpace

variable {F G H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {s t r : ℝ}

/-! ### Pointwise application of a continuous linear map -/

section Postcomp

variable (L : F →L[ℂ] G)

/-- The pointwise application `u ↦ L ∘ u` of `L : F →L[ℂ] G`, `H^s(E; F) →L[ℂ] H^s(E; G)`:
`𝓕(L ∘ u) = L ∘ 𝓕u` (`fourierRep_postcomp`); on distributions it is Mathlib's
`PointwiseConvergenceCLM.postcomp` (`toDistribution_postcomp`). -/
def postcomp : BesselPotentialSpace E F s 2 →L[ℂ] BesselPotentialSpace E G s 2 :=
  ((fourierRepₗᵢ E G s).symm.toContinuousLinearEquiv : Lp G 2 (hsMeasure E s) →L[ℂ] _) ∘L
    L.compLpL 2 (hsMeasure E s) ∘L
      ((fourierRepₗᵢ E F s).toContinuousLinearEquiv : _ →L[ℂ] Lp F 2 (hsMeasure E s))

/-- `postcomp L u` equals `(fourierRepₗᵢ E G s).symm (L.compLpL 2 (hsMeasure E s) (fourierRep
u))`. -/
theorem postcomp_apply (u : BesselPotentialSpace E F s 2) :
    postcomp L u = (fourierRepₗᵢ E G s).symm (L.compLpL 2 (hsMeasure E s) (fourierRep u)) :=
  rfl

/-- `𝓕(L ∘ u) = L ∘ 𝓕u` almost everywhere. -/
theorem fourierRep_postcomp (u : BesselPotentialSpace E F s 2) :
    (fourierRep (postcomp L u) : E → G) =ᵐ[volume] fun ξ ↦ L (fourierRep u ξ) := by
  rw [postcomp_apply, fourierRep_fourierRepₗᵢ_symm]
  exact (absolutelyContinuous_hsMeasure s).ae_le (L.coeFn_compLpL _)

/-- `L ∘ u` is determined by its Fourier transform `L ∘ 𝓕u`. -/
theorem postcomp_eq_iff {u : BesselPotentialSpace E F s 2} {v : BesselPotentialSpace E G s 2} :
    postcomp L u = v ↔ (fourierRep v : E → G) =ᵐ[volume] fun ξ ↦ L (fourierRep u ξ) :=
  ⟨fun h ↦ h ▸ fourierRep_postcomp L u,
    fun h ↦ eq_of_fourierRep_ae_eq ((fourierRep_postcomp L u).trans h.symm)⟩

/-- `‖L ∘ u‖_{H^s} ≤ ‖L‖ ‖u‖_{H^s}`. -/
theorem norm_postcomp_le (u : BesselPotentialSpace E F s 2) : ‖postcomp L u‖ ≤ ‖L‖ * ‖u‖ := by
  rw [postcomp_apply, LinearIsometryEquiv.norm_map, ← norm_fourierRep u]
  exact L.norm_compLp_le _

/-- Composing with `L` in the target has norm at most `‖L‖`. -/
theorem opNorm_postcomp_le : ‖postcomp (E := E) (s := s) L‖ ≤ ‖L‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (norm_postcomp_le L)

/-- On distributions, `L ∘ u` is `φ ↦ L (u φ)`. -/
theorem toDistribution_postcomp_apply (u : BesselPotentialSpace E F s 2) (φ : 𝓢(E, ℂ)) :
    (postcomp L u).toDistribution φ = L (u.toDistribution φ) := by
  set T : 𝓢'(E, G) := PointwiseConvergenceCLM.postcomp 𝓢(E, ℂ) L u.toDistribution
  have hT : (postcomp L u).toDistribution = T := by
    rw [postcomp_apply]
    refine toDistribution_fourierRepₗᵢ_symm fun ψ ↦ ?_
    rw [TemperedDistribution.fourier_apply]
    change L (u.toDistribution (𝓕 ψ)) = _
    rw [← TemperedDistribution.fourier_apply, fourier_apply_eq_integral,
      ← L.integral_comp_comm (integrable_smul_fourierRep u ψ)]
    refine integral_congr_ae ?_
    filter_upwards [(absolutelyContinuous_hsMeasure s).ae_le (L.coeFn_compLpL (fourierRep u))]
      with ξ hξ
    rw [hξ, map_smul]
  rw [hT]
  rfl

/-- On distributions, `postcomp L` is Mathlib's `PointwiseConvergenceCLM.postcomp`. -/
theorem toDistribution_postcomp (u : BesselPotentialSpace E F s 2) :
    (postcomp L u).toDistribution =
      PointwiseConvergenceCLM.postcomp 𝓢(E, ℂ) L u.toDistribution := by
  ext φ
  exact toDistribution_postcomp_apply L u φ

/-- For `s > d/2`, the continuous representative of `L ∘ u` is `L` applied to that of `u`. -/
theorem toZeroAtInfty_postcomp (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    (u : BesselPotentialSpace E F s 2) (x : E) :
    toZeroAtInfty G hs (postcomp L u) x = L (toZeroAtInfty F hs u x) := by
  rw [toZeroAtInfty_apply, toZeroAtInfty_apply, Real.fourierInv_congr_ae (fourierRep_postcomp L u),
    fourierInv_comp_clm L (integrable_fourierRep hs u)]

/-- `postcomp (ContinuousLinearMap.id ℂ F) u` equals `u`. -/
@[simp]
theorem postcomp_id (u : BesselPotentialSpace E F s 2) :
    postcomp (ContinuousLinearMap.id ℂ F) u = u :=
  (postcomp_eq_iff _).2 (ae_of_all _ fun _ ↦ rfl)

/-- `postcomp L' (postcomp L u)` equals `postcomp (L' ∘L L) u`. -/
theorem postcomp_postcomp (L' : G →L[ℂ] H) (u : BesselPotentialSpace E F s 2) :
    postcomp L' (postcomp L u) = postcomp (L' ∘L L) u := by
  refine ((postcomp_eq_iff _).2 ?_).symm
  filter_upwards [fourierRep_postcomp L' (postcomp L u), fourierRep_postcomp L u] with ξ h₁ h₂
  rw [h₁, h₂, ContinuousLinearMap.comp_apply]

/-- `postcomp (0 : F →L[ℂ] G) u` vanishes. -/
theorem postcomp_zero (u : BesselPotentialSpace E F s 2) :
    postcomp (0 : F →L[ℂ] G) u = 0 := by
  refine (postcomp_eq_iff _).2 ?_
  rw [← fourierRepₗᵢ_apply, map_zero]
  filter_upwards [(absolutelyContinuous_hsMeasure s).ae_le (Lp.coeFn_zero G 2 (hsMeasure E s))]
    with ξ h
  rw [h]
  rfl

/-- `postcomp (L + L') u` equals `postcomp L u + postcomp L' u`. -/
theorem postcomp_add (L' : F →L[ℂ] G) (u : BesselPotentialSpace E F s 2) :
    postcomp (L + L') u = postcomp L u + postcomp L' u := by
  refine (postcomp_eq_iff _).2 ?_
  filter_upwards [fourierRep_add (postcomp L u) (postcomp L' u), fourierRep_postcomp L u,
    fourierRep_postcomp L' u] with ξ h₁ h₂ h₃
  rw [h₁, h₂, h₃, add_apply]

/-- `postcomp (∑ i ∈ S, L i) u` expands as the sum `∑ i ∈ S, postcomp (L i) u`. -/
theorem postcomp_sum {ι : Type*} (S : Finset ι) (L : ι → F →L[ℂ] G)
    (u : BesselPotentialSpace E F s 2) :
    postcomp (∑ i ∈ S, L i) u = ∑ i ∈ S, postcomp (L i) u := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, postcomp_zero]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, postcomp_add, ih]

/-- `L ∘ ·` commutes with the inclusions `H^s ⊂ H^t`. -/
theorem postcomp_inclusion (h : t ≤ s) (u : BesselPotentialSpace E F s 2) :
    postcomp L (inclusion F h u) = inclusion G h (postcomp L u) := by
  refine (postcomp_eq_iff _).2 ?_
  filter_upwards [fourierRep_inclusion h (postcomp L u), fourierRep_postcomp L u,
    fourierRep_inclusion h u] with ξ h₁ h₂ h₃
  rw [h₁, h₂, h₃]

/-- `L ∘ ·` commutes with every Fourier multiplier. -/
theorem postcomp_mult {m : E → ℂ} {C : ℝ} (hm : IsMultiplier m s t C)
    (u : BesselPotentialSpace E F s 2) :
    postcomp L (mult F m hm u) = mult G m hm (postcomp L u) := by
  refine ((mult_eq_iff m hm).2 ?_).symm
  filter_upwards [fourierRep_postcomp L (mult F m hm u), fourierRep_mult m hm u,
    fourierRep_postcomp L u] with ξ h₁ h₂ h₃
  rw [h₁, h₂, h₃, map_smul]

/-- `postcomp L (bessel F r u)` equals `bessel G r (postcomp L u)`. -/
theorem postcomp_bessel (u : BesselPotentialSpace E F s 2) :
    postcomp L (bessel F r u) = bessel G r (postcomp L u) :=
  postcomp_mult L _ u

/-- `postcomp L (lineDerivCLM F v u)` equals `lineDerivCLM G v (postcomp L u)`. -/
theorem postcomp_lineDerivCLM (v : E) (u : BesselPotentialSpace E F s 2) :
    postcomp L (lineDerivCLM F v u) = lineDerivCLM G v (postcomp L u) :=
  postcomp_mult L _ u

/-- Composing with a linear map in the target commutes with the frequency projection. -/
theorem postcomp_proj (R : ℝ) (u : BesselPotentialSpace E F s 2) :
    postcomp L (proj F R u) = proj G R (postcomp L u) :=
  postcomp_mult L _ u

/-- If `s ≤ t`, then `postcomp L (projSmooth F R h u)` equals `projSmooth G R h (postcomp L u)`.
-/
theorem postcomp_projSmooth (R : ℝ) (h : s ≤ t) (u : BesselPotentialSpace E F s 2) :
    postcomp L (projSmooth F R h u) = projSmooth G R h (postcomp L u) :=
  postcomp_mult L _ u

/-- `L ∘ B(u, v) = (L ∘ B)(u, v)` for products with integrable Fourier transforms. -/
theorem postcomp_bilinMul {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [InnerProductSpace ℂ F₁]
    [CompleteSpace F₁] [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂] [CompleteSpace F₂]
    (B : F₁ →L[ℂ] F₂ →L[ℂ] F) (hs : 0 ≤ s) {u : BesselPotentialSpace E F₁ s 2}
    {v : BesselPotentialSpace E F₂ s 2} (hu : Integrable (fourierRep u : E → F₁))
    (hv : Integrable (fourierRep v : E → F₂)) :
    postcomp L (bilinMul B hs u v hu hv) =
      bilinMul ((ContinuousLinearMap.compL ℂ F₂ F G L) ∘L B) hs u v hu hv := by
  refine ((bilinMul_eq_iff _ hs hu hv).2 ?_).symm
  filter_upwards [fourierRep_postcomp L (bilinMul B hs u v hu hv), fourierRep_bilinMul B hs hu hv,
    hu.ae_convolution_exists B hv] with ξ h₁ h₂ h₃
  rw [h₁, h₂, convolution_def, convolution_def, ← L.integral_comp_comm h₃.integrable]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply]

end Postcomp

/-! ### Components of vector fields -/

section Components

variable {ι : Type*} [Fintype ι]

/-- The `i`-th component `uᵢ ∈ H^s(E; ℂ)` of `u ∈ H^s(E; ℂ^ι)`. -/
def component (i : ι) :
    BesselPotentialSpace E (EuclideanSpace ℂ ι) s 2 →L[ℂ] BesselPotentialSpace E ℂ s 2 :=
  postcomp (EuclideanSpace.proj i)

/-- `𝓕uᵢ = (𝓕u)ᵢ` almost everywhere. -/
theorem fourierRep_component (i : ι) (u : BesselPotentialSpace E (EuclideanSpace ℂ ι) s 2) :
    (fourierRep (component i u) : E → ℂ) =ᵐ[volume] fun ξ ↦ fourierRep u ξ i :=
  fourierRep_postcomp _ u

/-- On distributions, `uᵢ(φ) = (u φ)ᵢ`. -/
theorem toDistribution_component_apply (i : ι)
    (u : BesselPotentialSpace E (EuclideanSpace ℂ ι) s 2) (φ : 𝓢(E, ℂ)) :
    (component i u).toDistribution φ = u.toDistribution φ i :=
  toDistribution_postcomp_apply _ u φ

/-- For `s > d/2`, `(uᵢ)(x) = u(x)ᵢ` for the continuous representatives. -/
theorem toZeroAtInfty_component (hs : (Module.finrank ℝ E : ℝ) < 2 * s) (i : ι)
    (u : BesselPotentialSpace E (EuclideanSpace ℂ ι) s 2) (x : E) :
    toZeroAtInfty ℂ hs (component i u) x = toZeroAtInfty (EuclideanSpace ℂ ι) hs u x i :=
  toZeroAtInfty_postcomp _ hs u x

/-- A vector field is determined by its components. -/
theorem ext_component {u v : BesselPotentialSpace E (EuclideanSpace ℂ ι) s 2}
    (h : ∀ i, component i u = component i v) : u = v := by
  refine eq_of_fourierRep_ae_eq ?_
  have h' : ∀ i, ∀ᵐ ξ ∂volume, fourierRep u ξ i = fourierRep v ξ i := fun i ↦ by
    filter_upwards [fourierRep_component i u, fourierRep_component i v] with ξ h₁ h₂
    rw [← h₁, ← h₂, h i]
  filter_upwards [ae_all_iff.2 h'] with ξ hξ
  exact PiLp.ext hξ

/-- `‖x‖ₑ ^ 2` expands as the sum `∑ i, ‖x i‖ₑ ^ 2`. -/
private theorem enorm_sq_eq_sum_enorm_sq (x : EuclideanSpace ℂ ι) :
    ‖x‖ₑ ^ 2 = ∑ i, ‖x i‖ₑ ^ 2 := by
  simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [EuclideanSpace.norm_sq_eq, ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by positivity]

/-- `‖u‖²_{H^s} = Σᵢ ‖uᵢ‖²_{H^s}`, in `ℝ≥0∞`. -/
theorem enorm_sq_eq_sum (u : BesselPotentialSpace E (EuclideanSpace ℂ ι) s 2) :
    ‖u‖ₑ ^ 2 = ∑ i, ‖component i u‖ₑ ^ 2 := by
  have hm : ∀ i, Measurable fun ξ : E ↦
      ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * ‖(fourierRep u : E → EuclideanSpace ℂ ι) ξ i‖ₑ ^ 2 :=
    fun i ↦ (by fun_prop : Measurable fun ξ : E ↦ ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s)).mul
      (((PiLp.continuous_apply 2 _ i).comp_stronglyMeasurable
        (Lp.stronglyMeasurable (fourierRep u))).eNorm.pow_const 2)
  rw [enorm_sq_eq_lintegral]
  simp_rw [enorm_sq_eq_sum_enorm_sq, Finset.mul_sum]
  rw [lintegral_finsetSum _ fun i _ ↦ hm i]
  exact Finset.sum_congr rfl fun i _ ↦
    (enorm_sq_eq_lintegral_of_ae_eq _ (fourierRep_component i u)).symm

/-- `‖u‖²_{H^s} = Σᵢ ‖uᵢ‖²_{H^s}`. -/
theorem norm_sq_eq_sum (u : BesselPotentialSpace E (EuclideanSpace ℂ ι) s 2) :
    ‖u‖ ^ 2 = ∑ i, ‖component i u‖ ^ 2 := by
  have h := congrArg ENNReal.toReal (enorm_sq_eq_sum u)
  rw [ENNReal.toReal_sum fun i _ ↦ ENNReal.pow_ne_top eNorm_ne_top] at h
  simpa only [ENNReal.toReal_pow, toReal_eNorm] using h

/-- The norm of `component i u` is bounded above by the norm of `u`. -/
theorem norm_component_le (u : BesselPotentialSpace E (EuclideanSpace ℂ ι) s 2) (i : ι) :
    ‖component i u‖ ≤ ‖u‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_sq_eq_sum u]
  exact Finset.single_le_sum (f := fun i ↦ ‖component i u‖ ^ 2) (fun i _ ↦ by positivity)
    (Finset.mem_univ i)

variable [DecidableEq ι]

/-- `c ↦ c eᵢ`, `ℂ →L[ℂ] ℂ^ι`. -/
private def singleCLM (i : ι) : ℂ →L[ℂ] EuclideanSpace ℂ ι :=
  (ContinuousLinearMap.id ℂ ℂ).smulRight (EuclideanSpace.single i 1)

/-- `EuclideanSpace.proj j ∘L singleCLM i` equals `if i = j then ContinuousLinearMap.id ℂ ℂ else
0`. -/
private theorem proj_comp_singleCLM (i j : ι) :
    EuclideanSpace.proj j ∘L singleCLM i = if i = j then ContinuousLinearMap.id ℂ ℂ else 0 := by
  ext
  by_cases h : i = j
  · subst h; simp [singleCLM]
  · simp [singleCLM, h, Ne.symm h]

/-- `∑ i, singleCLM i ∘L EuclideanSpace.proj i` equals `ContinuousLinearMap.id ℂ (EuclideanSpace ℂ
ι)`. -/
private theorem sum_singleCLM_comp_proj :
    ∑ i, singleCLM i ∘L EuclideanSpace.proj i = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ ι) := by
  ext x j
  simp [singleCLM, Pi.single_apply]

/-- The vector field with components `f i`. -/
def ofComponents (f : ι → BesselPotentialSpace E ℂ s 2) :
    BesselPotentialSpace E (EuclideanSpace ℂ ι) s 2 :=
  ∑ i, postcomp (singleCLM i) (f i)

/-- `component j (ofComponents f)` equals `f j`. -/
@[simp]
theorem component_ofComponents (f : ι → BesselPotentialSpace E ℂ s 2) (j : ι) :
    component j (ofComponents f) = f j := by
  simp only [ofComponents, component, map_sum, postcomp_postcomp, proj_comp_singleCLM]
  rw [Finset.sum_eq_single j (fun i _ hi ↦ by rw [ite_eq_right hi, postcomp_zero])
    (fun h ↦ absurd (Finset.mem_univ j) h), ite_eq_left rfl, postcomp_id]

/-- `ofComponents (fun i ↦ component i u)` equals `u`. -/
@[simp]
theorem ofComponents_component (u : BesselPotentialSpace E (EuclideanSpace ℂ ι) s 2) :
    ofComponents (fun i ↦ component i u) = u := by
  simp only [ofComponents, component, postcomp_postcomp]
  rw [← postcomp_sum, sum_singleCLM_comp_proj, postcomp_id]

variable (E ι s) in
/-- **`H^s(E; ℂ^ι) = H^s(E; ℂ)^ι`**: the components form a linear isometric equivalence onto the
`L²`-product. -/
def componentsₗᵢ :
    BesselPotentialSpace E (EuclideanSpace ℂ ι) s 2 ≃ₗᵢ[ℂ]
      PiLp 2 (fun _ : ι ↦ BesselPotentialSpace E ℂ s 2) where
  toFun u := WithLp.toLp 2 fun i ↦ component i u
  map_add' u v := by ext i; simp
  map_smul' c u := by ext i; simp
  invFun f := ofComponents fun i ↦ f i
  left_inv u := ofComponents_component u
  right_inv f := by ext i; simp
  norm_map' u := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [PiLp.norm_sq_eq_of_L2, norm_sq_eq_sum]
    rfl

/-- `componentsₗᵢ E s ι u i` equals `component i u`. -/
@[simp]
theorem componentsₗᵢ_apply (u : BesselPotentialSpace E (EuclideanSpace ℂ ι) s 2) (i : ι) :
    componentsₗᵢ E s ι u i = component i u :=
  rfl

/-- `(componentsₗᵢ E s ι).symm f` equals `ofComponents fun i ↦ f i`. -/
@[simp]
theorem componentsₗᵢ_symm_apply (f : PiLp 2 (fun _ : ι ↦ BesselPotentialSpace E ℂ s 2)) :
    (componentsₗᵢ E s ι).symm f = ofComponents fun i ↦ f i :=
  rfl

omit [DecidableEq ι] in
/-- `⟪u, v⟫_{H^s} = Σᵢ ⟪uᵢ, vᵢ⟫_{H^s}`. -/
theorem inner_eq_sum (u v : BesselPotentialSpace E (EuclideanSpace ℂ ι) s 2) :
    ⟪u, v⟫_ℂ = ∑ i, ⟪component i u, component i v⟫_ℂ := by
  classical
  rw [← (componentsₗᵢ E s ι).inner_map_map u v, PiLp.inner_apply]
  rfl

/-- A scalar operator `A : H^s(E; ℂ) →L[ℂ] H^t(E; ℂ)` applied to each component. -/
def map (A : BesselPotentialSpace E ℂ s 2 →L[ℂ] BesselPotentialSpace E ℂ t 2) :
    BesselPotentialSpace E (EuclideanSpace ℂ ι) s 2 →L[ℂ]
      BesselPotentialSpace E (EuclideanSpace ℂ ι) t 2 :=
  (componentsₗᵢ E t ι).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    (PiLp.continuousLinearEquiv 2 ℂ fun _ : ι ↦
      BesselPotentialSpace E ℂ t 2).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.pi fun i ↦ A ∘L component i

/-- `component i (map A u)` equals `A (component i u)`. -/
@[simp]
theorem component_map (A : BesselPotentialSpace E ℂ s 2 →L[ℂ] BesselPotentialSpace E ℂ t 2)
    (u : BesselPotentialSpace E (EuclideanSpace ℂ ι) s 2) (i : ι) :
    component i (map A u) = A (component i u) := by
  simp [map]

/-- `‖map A u‖ ≤ C ‖u‖` if `‖A x‖ ≤ C ‖x‖` for all `x`. -/
theorem norm_map_le_of (A : BesselPotentialSpace E ℂ s 2 →L[ℂ] BesselPotentialSpace E ℂ t 2)
    {C : ℝ} (hC : 0 ≤ C) (hA : ∀ x, ‖A x‖ ≤ C * ‖x‖)
    (u : BesselPotentialSpace E (EuclideanSpace ℂ ι) s 2) : ‖map A u‖ ≤ C * ‖u‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [mul_pow, norm_sq_eq_sum, norm_sq_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [component_map, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hA _) 2

/-- Applying `A` to each component of a vector field has norm at most `‖A‖`. -/
theorem norm_map_le (A : BesselPotentialSpace E ℂ s 2 →L[ℂ] BesselPotentialSpace E ℂ t 2)
    (u : BesselPotentialSpace E (EuclideanSpace ℂ ι) s 2) : ‖map A u‖ ≤ ‖A‖ * ‖u‖ :=
  norm_map_le_of A (norm_nonneg _) A.le_opNorm u

end Components

section ComponentOps

variable {ι : Type*} [Fintype ι] (i : ι)

/-- If `t ≤ s`, then `component i (inclusion _ h u)` equals `inclusion ℂ h (component i u)`. -/
theorem component_inclusion (h : t ≤ s) (u : BesselPotentialSpace E (EuclideanSpace ℂ ι) s 2) :
    component i (inclusion _ h u) = inclusion ℂ h (component i u) :=
  postcomp_inclusion _ h u

/-- A scalar Fourier multiplier acts on each component of a vector field. -/
theorem component_mult {m : E → ℂ} {C : ℝ} (hm : IsMultiplier m s t C)
    (u : BesselPotentialSpace E (EuclideanSpace ℂ ι) s 2) :
    component i (mult _ m hm u) = mult ℂ m hm (component i u) :=
  postcomp_mult _ hm u

/-- `component i (bessel _ r u)` equals `bessel ℂ r (component i u)`. -/
theorem component_bessel (u : BesselPotentialSpace E (EuclideanSpace ℂ ι) s 2) :
    component i (bessel _ r u) = bessel ℂ r (component i u) :=
  postcomp_bessel _ u

/-- `component i (lineDerivCLM _ v u)` equals `lineDerivCLM ℂ v (component i u)`. -/
theorem component_lineDerivCLM (v : E) (u : BesselPotentialSpace E (EuclideanSpace ℂ ι) s 2) :
    component i (lineDerivCLM _ v u) = lineDerivCLM ℂ v (component i u) :=
  postcomp_lineDerivCLM _ v u

/-- The frequency projection acts on each component of a vector field. -/
theorem component_proj (R : ℝ) (u : BesselPotentialSpace E (EuclideanSpace ℂ ι) s 2) :
    component i (proj _ R u) = proj ℂ R (component i u) :=
  postcomp_proj _ R u

/-- If `s ≤ t`, then `component i (projSmooth _ R h u)` equals `projSmooth ℂ R h (component i u)`.
-/
theorem component_projSmooth (R : ℝ) (h : s ≤ t)
    (u : BesselPotentialSpace E (EuclideanSpace ℂ ι) s 2) :
    component i (projSmooth _ R h u) = projSmooth ℂ R h (component i u) :=
  postcomp_projSmooth _ R h u

end ComponentOps

/-! ### Hilbert space structure -/

section Hilbert

/-- The real Hilbert structure `⟪u, v⟫_ℝ = Re ⟪u, v⟫_ℂ` on `H^s(E; F)`. -/
instance instInnerProductSpaceReal : InnerProductSpace ℝ (BesselPotentialSpace E F s 2) :=
  InnerProductSpace.complexToReal

/-- `⟪u, v⟫_ℝ` equals `(⟪u, v⟫_ℂ).re`. -/
theorem real_inner_eq_re_inner (u v : BesselPotentialSpace E F s 2) :
    ⟪u, v⟫_ℝ = (⟪u, v⟫_ℂ).re :=
  rfl

/-- `H^s(E; F)` is separable for separable `F`. -/
instance instSeparableSpace [TopologicalSpace.SeparableSpace F] :
    TopologicalSpace.SeparableSpace (BesselPotentialSpace E F s 2) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  exact (fourierRepₗᵢ E F s).symm.surjective.denseRange.separableSpace
    (fourierRepₗᵢ E F s).symm.continuous

end Hilbert

/-! ### Truncations and closed balls -/

section Truncation

/-- The smoothing truncation of the inclusion is the truncation. -/
theorem projSmooth_inclusion (R : ℝ) (h : t ≤ s) (u : BesselPotentialSpace E F s 2) :
    projSmooth F R h (inclusion F h u) = proj F R u := by
  refine eq_of_fourierRep_ae_eq ?_
  filter_upwards [fourierRep_projSmooth R h (inclusion F h u), fourierRep_inclusion h u,
    fourierRep_proj R u] with ξ h₁ h₂ h₃
  rw [h₁, h₃]
  by_cases hξ : ξ ∈ Metric.closedBall (0 : E) R <;> simp [hξ, h₂]

/-- For `y ∈ H^s`, the smoothing truncations `P_R : H^t → H^s` of `y ∈ H^t` (`t ≤ s`) converge
to `y` in `H^s` as `R → ∞`. -/
theorem tendsto_projSmooth_inclusion (h : t ≤ s) (y : BesselPotentialSpace E F s 2) :
    Tendsto (fun R : ℝ ↦ projSmooth F R h (inclusion F h y)) atTop (𝓝 y) := by
  simp_rw [projSmooth_inclusion]
  exact tendsto_proj y

/-- **Closed `H^s`-balls are closed in `H^t`**, `t ≤ s` (Fatou on the Fourier side). -/
theorem isClosed_inclusion_image_closedBall (h : t ≤ s) (R : ℝ) :
    IsClosed (inclusion F h '' Metric.closedBall (0 : BesselPotentialSpace E F s 2) R) := by
  refine IsSeqClosed.isClosed fun x p hx hp ↦ ?_
  choose y hy hyx using hx
  have hyR : ∀ n, ‖y n‖ ≤ R := fun n ↦ by simpa using hy n
  -- the Fourier transforms converge in `L²((1 + ‖ξ‖²)^t)`, hence a.e. along a subsequence
  have hL : Tendsto (fun n ↦ fourierRep (inclusion F h (y n))) atTop (𝓝 (fourierRep p)) := by
    simp_rw [← fourierRepₗᵢ_apply, hyx]
    exact ((fourierRepₗᵢ E F t).continuous.tendsto p).comp hp
  obtain ⟨ns, -, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hL).exists_seq_tendsto_ae
  have hae : ∀ᵐ ξ ∂hsMeasure E s,
      Tendsto (fun k ↦ (fourierRep (y (ns k)) : E → F) ξ) atTop (𝓝 (fourierRep p ξ)) := by
    refine (ae_hsMeasure_iff s).2 ?_
    filter_upwards [(ae_hsMeasure_iff t).1 hns,
      ae_all_iff.2 fun k ↦ fourierRep_inclusion h (y (ns k))] with ξ h₁ h₂
    simpa only [h₂] using h₁
  have hm : AEStronglyMeasurable (fourierRep p : E → F) (hsMeasure E s) :=
    (aestronglyMeasurable_fourierRep p).mono_ac (hsMeasure_absolutelyContinuous s)
  -- Fatou: `𝓕p ∈ L²((1 + ‖ξ‖²)^s)` with norm at most `R`
  have hR : eLpNorm (fourierRep p : E → F) 2 (hsMeasure E s) ≤ ENNReal.ofReal R :=
    Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall fun k ↦ by
      rw [← Lp.eNorm_def, ← ofReal_norm, norm_fourierRep]
      exact ENNReal.ofReal_le_ofReal (hyR _))
      (fun k ↦ Lp.aestronglyMeasurable _) hm hae
  have hmem : MemLp (fourierRep p : E → F) 2 (hsMeasure E s) :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 <| hR.trans_lt ENNReal.ofReal_lt_top
  set z : BesselPotentialSpace E F s 2 := (fourierRepₗᵢ E F s).symm (hmem.toLp _)
  have hz : (fourierRep z : E → F) =ᵐ[volume] fourierRep p :=
    coeFn_fourierRep_fourierRepₗᵢ_symm_toLp hmem
  refine ⟨z, ?_, eq_of_fourierRep_ae_eq ((fourierRep_inclusion h z).trans hz)⟩
  rw [Metric.mem_closedBall, dist_zero_right, ← norm_fourierRep]
  change ‖fourierRep ((fourierRepₗᵢ E F s).symm (hmem.toLp _))‖ ≤ R
  rw [fourierRep_fourierRepₗᵢ_symm, Lp.norm_toLp]
  exact ENNReal.toReal_le_of_le_ofReal
    (le_trans (norm_nonneg _) (hyR 0)) hR

end Truncation

/-! ### The duality `H^{s−1} × H^{s+1} → ℂ` -/

section Pairing

/-- `⟨f, w⟩ = ⟪J^{-1} f, J w⟫_{H^s}` for `f ∈ H^{s−1}`, `w ∈ H^{s+1}`; it is the `H^s` inner product
when `f ∈ H^s` (`pair_inclusion_left`). -/
def pair (f : BesselPotentialSpace E F (s - 1) 2) (w : BesselPotentialSpace E F (s + 1) 2) : ℂ :=
  ⟪(inclusion F (by linarith) (bessel F (-1) f) : BesselPotentialSpace E F s 2),
    (inclusion F (by linarith) (bessel F 1 w) : BesselPotentialSpace E F s 2)⟫_ℂ

/-- The norm of `pair f w` is bounded above by `‖f‖ * ‖w‖`. -/
theorem norm_pair_le (f : BesselPotentialSpace E F (s - 1) 2)
    (w : BesselPotentialSpace E F (s + 1) 2) : ‖pair f w‖ ≤ ‖f‖ * ‖w‖ := by
  rw [pair]
  refine (norm_inner_le_norm (𝕜 := ℂ) _ _).trans ?_
  exact mul_le_mul ((norm_inclusion_apply_le _ _).trans_eq (norm_bessel _ _))
    ((norm_inclusion_apply_le _ _).trans_eq (norm_bessel _ _)) (norm_nonneg _) (norm_nonneg _)

/-- `⟪A, B⟫ = ⟪A', B'⟫` if `𝓕A = a 𝓕A'`, `𝓕B = b 𝓕B'` a.e. with `conj a · b = 1`. -/
private theorem inner_eq_of_scale {A B A' B' : BesselPotentialSpace E F s 2} {a b : E → ℂ}
    (hA : (fourierRep A : E → F) =ᵐ[volume] fun ξ ↦ a ξ • fourierRep A' ξ)
    (hB : (fourierRep B : E → F) =ᵐ[volume] fun ξ ↦ b ξ • fourierRep B' ξ)
    (hab : ∀ ξ, (starRingEnd ℂ) (a ξ) * b ξ = 1) : ⟪A, B⟫_ℂ = ⟪A', B'⟫_ℂ := by
  rw [← inner_fourierRep, ← inner_fourierRep, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ((ae_hsMeasure_iff s).2 ?_)
  filter_upwards [hA, hB] with ξ h1 h2
  rw [h1, h2, inner_smul_left, inner_smul_right, ← mul_assoc, hab, one_mul]

/-- For `f ∈ H^s`, the pairing is the `H^s` inner product. -/
theorem pair_inclusion_left (f : BesselPotentialSpace E F s 2)
    (w : BesselPotentialSpace E F (s + 1) 2) :
    pair (inclusion F (by linarith) f) w = ⟪f, (inclusion F (by linarith) w :
      BesselPotentialSpace E F s 2)⟫_ℂ := by
  rw [pair]
  refine inner_eq_of_scale (a := fun ξ ↦ ((bracket ξ ^ (-1 : ℝ) : ℝ) : ℂ))
    (b := fun ξ ↦ ((bracket ξ ^ (1 : ℝ) : ℝ) : ℂ)) ?_ ?_ fun ξ ↦ ?_
  · filter_upwards [fourierRep_inclusion (by linarith : s ≤ s - 1 - -1)
      (bessel F (-1) (inclusion F (by linarith : s - 1 ≤ s) f)),
      fourierRep_bessel (-1) (inclusion F (by linarith : s - 1 ≤ s) f),
      fourierRep_inclusion (by linarith : s - 1 ≤ s) f] with ξ h1 h2 h3
    rw [h1, h2, h3]
  · filter_upwards [fourierRep_inclusion (by linarith : s ≤ s + 1 - 1) (bessel F 1 w),
      fourierRep_bessel 1 w, fourierRep_inclusion (by linarith : s ≤ s + 1) w] with ξ h1 h2 h3
    rw [h1, h2, h3]
  · rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← Real.rpow_add (bracket_pos ξ)]
    norm_num

/-- The real part of the pairing, as a continuous real bilinear form. -/
def rpair : BesselPotentialSpace E F (s - 1) 2 →L[ℝ] BesselPotentialSpace E F (s + 1) 2 →L[ℝ] ℝ :=
  (innerSL ℝ (E := BesselPotentialSpace E F s 2)).bilinearComp
    (((inclusion F (by linarith)).comp (bessel F (s := s - 1) (-1))).restrictScalars ℝ)
    (((inclusion F (by linarith)).comp (bessel F (s := s + 1) 1)).restrictScalars ℝ)

/-- `rpair f w` equals `(pair f w).re`. -/
theorem rpair_apply (f : BesselPotentialSpace E F (s - 1) 2)
    (w : BesselPotentialSpace E F (s + 1) 2) : rpair f w = (pair f w).re :=
  rfl

/-- `J^{-2} z ∈ H^{s+1}` pairs with `z ∈ H^{s−1}` to `‖J^{-1} z‖²_{H^s}`. -/
theorem pair_inclusion_bessel_neg_two (z : BesselPotentialSpace E F (s - 1) 2) :
    pair z (inclusion F (by linarith : s + 1 ≤ s - 1 - -2) (bessel F (-2) z)) =
      ⟪(inclusion F (by linarith) (bessel F (-1) z) : BesselPotentialSpace E F s 2),
        inclusion F (by linarith) (bessel F (-1) z)⟫_ℂ := by
  have hle : s + 1 ≤ s - 1 - -2 := by linarith
  have he : (inclusion F (by linarith) (bessel F 1 (inclusion F hle (bessel F (-2) z))) :
      BesselPotentialSpace E F s 2) = inclusion F (by linarith) (bessel F (-1) z) := by
    refine eq_of_fourierRep_ae_eq ?_
    filter_upwards [fourierRep_inclusion (by linarith : s ≤ s + 1 - 1)
        (bessel F 1 (inclusion F hle (bessel F (-2) z))),
      fourierRep_bessel 1 (inclusion F hle (bessel F (-2) z)),
      fourierRep_inclusion hle (bessel F (-2) z), fourierRep_bessel (-2) z,
      fourierRep_inclusion (by linarith : s ≤ s - 1 - -1) (bessel F (-1) z),
      fourierRep_bessel (-1) z] with ξ h1 h2 h3 h4 h5 h6
    rw [h1, h2, h3, h4, h5, h6, smul_smul, ← Complex.ofReal_mul,
      ← Real.rpow_add (bracket_pos ξ)]
    norm_num
  rw [pair, he]

/-- If `z ∈ H^{s−1}` satisfies `Re ⟨z, w⟩ = 0` for every `w ∈ H^{s+1}` with a property `P` that
`J^{-2} z` has (e.g. reality), then `z = 0`. -/
theorem eq_zero_of_re_pair {z : BesselPotentialSpace E F (s - 1) 2}
    {P : BesselPotentialSpace E F (s + 1) 2 → Prop}
    (hz : P (inclusion F (by linarith : s + 1 ≤ s - 1 - -2) (bessel F (-2) z)))
    (h : ∀ w, P w → (pair z w).re = 0) : z = 0 := by
  have h0 := h _ hz
  rw [pair_inclusion_bessel_neg_two] at h0
  have h1 : ⟪(inclusion F (by linarith) (bessel F (-1) z) : BesselPotentialSpace E F s 2),
      inclusion F (by linarith) (bessel F (-1) z)⟫_ℝ = 0 := h0
  have hb : bessel F (-1) z = 0 :=
    inclusion_injective (by linarith) ((inner_self_eq_zero.1 h1).trans (map_zero _).symm)
  rw [← norm_eq_zero, ← norm_bessel (-1) z, hb, norm_zero]

end Pairing

end BesselPotentialSpace

end PDEResLib

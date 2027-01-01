import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Bessel.VectorField
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Embeddings.Representative
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Distribution.TemperedReal

/-!
# Real-valued elements of `H^s` and the real Hilbert space of real vector fields

An element `u` of `H^s(E; ℂ) = BesselPotentialSpace E ℂ s 2` is **real-valued**
(`BesselPotentialSpace.IsReal u`) if the tempered distribution `u` is real
(`TemperedDistribution.IsReal`, `Sobolev/Basic/Distribution/TemperedReal.lean`: `u (conj φ) =
conj (u φ)` for Schwartz `φ`), the one notion of realness for complex distributions in
`Sobolev/Core`. Equivalently (`isReal_iff_fourierRep`), its Fourier transform is Hermitian
symmetric: `𝓕u(−ξ) = conj 𝓕u(ξ)` for a.e. `ξ` (Mathlib's convention
`𝓕f(ξ) = ∫ e^{-2πi⟪x, ξ⟫} f(x) dx`). For `s > d/2` the continuous representative of a real element
is real-valued (`IsReal.im_toZeroAtInfty_eq_zero`). A vector field `u ∈ H^s(E; ℂ^ι)` is real-valued
(`IsRealVector u`) if all its components are. The real vector fields form a closed real subspace
`realSubmodule E s ι`, a real Hilbert space for the inner product `Re ⟪u, v⟫` — the phase space of
real quasilinear systems. This is the continuous counterpart of the reality conditions of
`Sobolev/Torus/VectorField.lean`.

## Main definitions

* `BesselPotentialSpace.IsReal u` (scalar) and `BesselPotentialSpace.IsRealVector u` (vector).
* `BesselPotentialSpace.realSubmodule E s ι : Submodule ℝ H^s(E; ℂ^ι)` and the real inclusions
  `realInclusion h : realSubmodule E s ι →L[ℝ] realSubmodule E t ι`, `t ≤ s`.

## Main results

* `isReal_iff_fourierRep`: the Fourier characterisation of `IsReal`.
* `IsReal` is closed (`isClosed_setOf_isReal`), stable under real linear combinations, the
  inclusions (`isReal_inclusion_iff`), multipliers with Hermitian symmetric symbols
  (`IsReal.mult`, hence `bessel`, `lineDerivCLM`, `proj`, `projSmooth`), and products with a real
  bilinear map (`IsReal.bilinMul`, `IsReal.bilinMulCLM`, `IsReal.bilinMulL2`); the same for
  `IsRealVector`.
* `isClosed_realSubmodule`, completeness and separability of the real subspace,
  `denseRange_realInclusion`, `not_finiteDimensional_realSubmodule`.
* `isClosed_inclusion_image_realSubmodule_closedBall`: closed `H^s`-balls of real fields are closed
  in `H^t`.
* `eq_zero_of_re_pair_of_isRealVector`: a real `z ∈ H^{s−1}` with `Re⟨z, w⟩ = 0` for all real
  `w ∈ H^{s+1}` vanishes.
-/

open MeasureTheory TemperedDistribution FourierTransform Filter Topology
open scoped ENNReal SchwartzMap ComplexConjugate InnerProductSpace RealInnerProductSpace
  Convolution

noncomputable section

namespace PDEResLib

namespace BesselPotentialSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {s t r : ℝ}

/-! ### Real-valued scalar elements -/

section Scalar

/-- `u ∈ H^s(E; ℂ)` is **real-valued**: the tempered distribution `u` is real,
`u (conj φ) = conj (u φ)` for every Schwartz function `φ`. Equivalently, its Fourier transform is
Hermitian symmetric, `𝓕u(−ξ) = conj 𝓕u(ξ)` for a.e. `ξ` (`isReal_iff_fourierRep`). -/
def IsReal (u : BesselPotentialSpace E ℂ s 2) : Prop :=
  u.toDistribution.IsReal

/-- `u` is real if and only if `u.toDistribution.IsReal`. -/
theorem isReal_iff_toDistribution {u : BesselPotentialSpace E ℂ s 2} :
    IsReal u ↔ u.toDistribution.IsReal :=
  Iff.rfl

/-- **Fourier characterisation of realness**: `u ∈ H^s(E; ℂ)` is real iff its Fourier transform
is Hermitian symmetric, `𝓕u(−ξ) = conj 𝓕u(ξ)` for a.e. `ξ`. -/
theorem isReal_iff_fourierRep {u : BesselPotentialSpace E ℂ s 2} :
    IsReal u ↔
      (fun ξ ↦ (fourierRep u : E → ℂ) (-ξ)) =ᵐ[volume] fun ξ ↦ conj (fourierRep u ξ) :=
  isReal_iff_of_fourier_apply_eq_integral u.locallyIntegrable_fourierRep
    u.fourier_apply_eq_integral

/-- Composition with `ξ ↦ −ξ` preserves a.e. equality. -/
private theorem ae_comp_neg {f g : E → ℂ} (h : f =ᵐ[volume] g) :
    (fun ξ ↦ f (-ξ)) =ᵐ[volume] fun ξ ↦ g (-ξ) :=
  (Measure.measurePreserving_neg (volume : Measure E)).quasiMeasurePreserving.ae_eq_comp h

/-- `u` is real if its Fourier transform agrees a.e. with a Hermitian symmetric function. -/
theorem IsReal.of_fourierRep_ae_eq {u : BesselPotentialSpace E ℂ s 2} {f : E → ℂ}
    (hu : (fourierRep u : E → ℂ) =ᵐ[volume] f) (hf : ∀ᵐ ξ, f (-ξ) = conj (f ξ)) : IsReal u := by
  refine isReal_iff_fourierRep.2 ?_
  filter_upwards [ae_comp_neg hu, hu, hf] with ξ h1 h2 h3
  exact h1.trans (h3.trans (congrArg conj h2.symm))

/-- Reality depends only on the Fourier transform (for instance not on the Sobolev level). -/
theorem isReal_iff_of_fourierRep_ae_eq {u : BesselPotentialSpace E ℂ s 2}
    {v : BesselPotentialSpace E ℂ t 2}
    (h : (fourierRep u : E → ℂ) =ᵐ[volume] fourierRep v) : IsReal u ↔ IsReal v :=
  ⟨fun hu ↦ IsReal.of_fourierRep_ae_eq h.symm (isReal_iff_fourierRep.1 hu),
    fun hv ↦ IsReal.of_fourierRep_ae_eq h (isReal_iff_fourierRep.1 hv)⟩

/-- A multiplier with Hermitian symmetric symbol maps real elements to real elements. -/
private theorem IsReal.of_smul {u : BesselPotentialSpace E ℂ s 2} {v : BesselPotentialSpace E ℂ t 2}
    {m : E → ℂ} (hm : ∀ ξ, m (-ξ) = conj (m ξ))
    (hv : (fourierRep v : E → ℂ) =ᵐ[volume] fun ξ ↦ m ξ • fourierRep u ξ) (hu : IsReal u) :
    IsReal v := by
  refine IsReal.of_fourierRep_ae_eq hv ?_
  filter_upwards [isReal_iff_fourierRep.1 hu] with ξ h
  rw [smul_eq_mul, smul_eq_mul, h, hm, map_mul]

/-- `(0 : BesselPotentialSpace E ℂ s 2)` is real. -/
theorem isReal_zero : IsReal (0 : BesselPotentialSpace E ℂ s 2) := by
  rw [isReal_iff_toDistribution, toDistribution_zero]
  exact TemperedDistribution.isReal_zero

/-- If `u` is real and `v` is real, then `u + v` is real. -/
theorem IsReal.add {u v : BesselPotentialSpace E ℂ s 2} (hu : IsReal u) (hv : IsReal v) :
    IsReal (u + v) := by
  rw [isReal_iff_toDistribution, toDistribution_add]
  exact TemperedDistribution.IsReal.add hu hv

/-- If `u` is real, then `(c : ℂ) • u` is real. -/
theorem IsReal.real_smul (c : ℝ) {u : BesselPotentialSpace E ℂ s 2} (hu : IsReal u) :
    IsReal ((c : ℂ) • u) := by
  rw [isReal_iff_toDistribution, toDistribution_smul]
  exact TemperedDistribution.IsReal.real_smul c hu

/-- The negative of a real element of `H^s` is real. -/
theorem IsReal.neg {u : BesselPotentialSpace E ℂ s 2} (hu : IsReal u) : IsReal (-u) := by
  simpa using hu.real_smul (-1)

/-- The difference of two real elements of `H^s` is real. -/
theorem IsReal.sub {u v : BesselPotentialSpace E ℂ s 2} (hu : IsReal u) (hv : IsReal v) :
    IsReal (u - v) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

/-- If `∀ i ∈ S, IsReal (u i)`, then `(∑ i ∈ S, u i)` is real. -/
theorem isReal_sum {ι : Type*} (S : Finset ι) {u : ι → BesselPotentialSpace E ℂ s 2}
    (hu : ∀ i ∈ S, IsReal (u i)) : IsReal (∑ i ∈ S, u i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using isReal_zero
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact (hu a (Finset.mem_insert_self a S)).add
      (ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))

/-- Real elements form a closed set. -/
theorem isClosed_setOf_isReal :
    IsClosed {u : BesselPotentialSpace E ℂ s 2 | IsReal u} :=
  TemperedDistribution.isClosed_setOf_isReal.preimage continuous_toDistribution

/-- If `t ≤ s`, then `inclusion ℂ h u` is real if and only if `u` is real. -/
theorem isReal_inclusion_iff (h : t ≤ s) {u : BesselPotentialSpace E ℂ s 2} :
    IsReal (inclusion ℂ h u) ↔ IsReal u := by
  rw [isReal_iff_toDistribution, toDistribution_inclusion, isReal_iff_toDistribution]

/-- If `t ≤ s` and `u` is real, then `inclusion ℂ h u` is real. -/
theorem IsReal.inclusion (h : t ≤ s) {u : BesselPotentialSpace E ℂ s 2} (hu : IsReal u) :
    IsReal (inclusion ℂ h u) :=
  (isReal_inclusion_iff h).2 hu

/-- A Fourier multiplier with Hermitian symmetric symbol (`m(−ξ) = conj m(ξ)`: a real operator)
preserves real elements. -/
theorem IsReal.mult {m : E → ℂ} {C : ℝ} (hm : IsMultiplier m s t C)
    (hsym : ∀ ξ, m (-ξ) = conj (m ξ)) {u : BesselPotentialSpace E ℂ s 2} (hu : IsReal u) :
    IsReal (mult ℂ m hm u) :=
  IsReal.of_smul hsym (fourierRep_mult m hm u) hu

/-- If `u` is real, then `bessel ℂ r u` is real. -/
theorem IsReal.bessel {u : BesselPotentialSpace E ℂ s 2} (hu : IsReal u) :
    IsReal (bessel ℂ r u) := by
  rw [isReal_iff_toDistribution, toDistribution_bessel]
  exact TemperedDistribution.IsReal.besselPotential r hu

/-- If `u` is real, then `lineDerivCLM ℂ v u` is real. -/
theorem IsReal.lineDerivCLM (v : E) {u : BesselPotentialSpace E ℂ s 2} (hu : IsReal u) :
    IsReal (lineDerivCLM ℂ v u) := by
  rw [isReal_iff_toDistribution, toDistribution_lineDerivCLM]
  exact TemperedDistribution.IsReal.lineDerivOp v hu

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `projSymbol R (-ξ)` equals the complex conjugate of `projSymbol R ξ`. -/
private theorem projSymbol_neg (R : ℝ) (ξ : E) :
    projSymbol R (-ξ) = conj (projSymbol R ξ) := by
  by_cases hξ : ξ ∈ Metric.closedBall (0 : E) R
  · have hξ' : -ξ ∈ Metric.closedBall (0 : E) R := by simpa using hξ
    simp [projSymbol, hξ, hξ']
  · have hξ' : -ξ ∉ Metric.closedBall (0 : E) R := by simpa using hξ
    simp [projSymbol, Set.indicator_of_notMem hξ, Set.indicator_of_notMem hξ']

/-- The frequency projection preserves real elements. -/
theorem IsReal.proj (R : ℝ) {u : BesselPotentialSpace E ℂ s 2} (hu : IsReal u) :
    IsReal (proj ℂ R u) :=
  hu.mult _ (projSymbol_neg R)

/-- If `s ≤ t` and `u` is real, then `projSmooth ℂ R h u` is real. -/
theorem IsReal.projSmooth (R : ℝ) (h : s ≤ t) {u : BesselPotentialSpace E ℂ s 2}
    (hu : IsReal u) : IsReal (projSmooth ℂ R h u) :=
  hu.mult _ (projSymbol_neg R)

/-- For `s > d/2`, the continuous representative of a real element is real-valued. -/
theorem IsReal.im_toZeroAtInfty_eq_zero (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    {u : BesselPotentialSpace E ℂ s 2} (hu : IsReal u) (x : E) :
    (toZeroAtInfty ℂ hs u x).im = 0 :=
  im_toZeroAtInfty_eq_zero_of_ae_conj hs (isReal_iff_fourierRep.1 hu) x

/-! #### Products -/

variable {B : ℂ →L[ℂ] ℂ →L[ℂ] ℂ} (hB : ∀ a b, B (conj a) (conj b) = conj (B a b))

include hB in
/-- The convolution of Hermitian symmetric functions with a real bilinear map is Hermitian
symmetric. -/
private theorem convolution_neg_eq_conj {G₁ G₂ : E → ℂ} (h₁ : ∀ᵐ η, G₁ (-η) = conj (G₁ η))
    (h₂ : ∀ᵐ η, G₂ (-η) = conj (G₂ η)) (ξ : E) :
    (G₁ ⋆[B] G₂) (-ξ) = conj ((G₁ ⋆[B] G₂) ξ) := by
  rw [convolution_def, convolution_def, ← integral_conj,
    ← integral_neg_eq_self (fun η ↦ B (G₁ η) (G₂ (-ξ - η))) volume]
  refine integral_congr_ae ?_
  have hsub : QuasiMeasurePreserving (fun η : E ↦ ξ - η) volume volume :=
    quasiMeasurePreserving_sub_left_of_right_invariant volume ξ
  have h₂' : ∀ᵐ η ∂volume, G₂ (-(ξ - η)) = conj (G₂ (ξ - η)) := by
    have h := hsub.ae h₂
    simpa only [Function.comp_def] using h
  filter_upwards [h₁, h₂'] with η e₁ e₂
  rw [show -ξ - -η = -(ξ - η) by abel, e₁, e₂, hB]

include hB in
/-- Assume `0 ≤ s`, `(fourierRep u : E → ℂ)` is integrable, `(fourierRep v : E → ℂ)` is
integrable, `u` is real, and `v` is real. Then `bilinMul B hs u v hu hv` is real. -/
theorem IsReal.bilinMul (hs : 0 ≤ s) {u v : BesselPotentialSpace E ℂ s 2}
    (hu : Integrable (fourierRep u : E → ℂ)) (hv : Integrable (fourierRep v : E → ℂ))
    (hur : IsReal u) (hvr : IsReal v) : IsReal (bilinMul B hs u v hu hv) :=
  IsReal.of_fourierRep_ae_eq (fourierRep_bilinMul B hs hu hv)
    (ae_of_all _ (convolution_neg_eq_conj hB (isReal_iff_fourierRep.1 hur)
      (isReal_iff_fourierRep.1 hvr)))

include hB in
/-- The product of real elements with a real bilinear map (e.g. `B = ContinuousLinearMap.mul ℂ ℂ`,
for which `hB` is `by simp`) is real. -/
theorem IsReal.bilinMulCLM (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    {u v : BesselPotentialSpace E ℂ s 2} (hur : IsReal u) (hvr : IsReal v) :
    IsReal (bilinMulCLM B hs u v) :=
  IsReal.bilinMul hB (nonneg_of_finrank_lt hs) (integrable_fourierRep hs u)
    (integrable_fourierRep hs v) hur hvr

include hB in
/-- The product of a real element with a real `L²` element is real. -/
theorem IsReal.bilinMulL2 {u : BesselPotentialSpace E ℂ t 2}
    (hu : Integrable (fourierRep u : E → ℂ)) (hur : IsReal u)
    {v : BesselPotentialSpace E ℂ 0 2} (hvr : IsReal v) : IsReal (bilinMulL2 B hu v) :=
  IsReal.of_fourierRep_ae_eq (fourierRep_bilinMulL2 B hu v)
    (ae_of_all _ (convolution_neg_eq_conj hB (isReal_iff_fourierRep.1 hur)
      (isReal_iff_fourierRep.1 hvr)))

end Scalar

/-! ### Real-valued vector fields -/

section Vector

variable {ι : Type*} [Fintype ι]

/-- `u ∈ H^s(E; ℂ^ι)` is **real-valued**: all components are real (`IsReal`). -/
def IsRealVector (u : BesselPotentialSpace E (EuclideanSpace ℂ ι) s 2) : Prop :=
  ∀ i, IsReal (component i u)

/-- `(0 : BesselPotentialSpace E (EuclideanSpace ℂ ι) s 2)` is real. -/
theorem isRealVector_zero : IsRealVector (0 : BesselPotentialSpace E (EuclideanSpace ℂ ι) s 2) :=
  fun i ↦ by simpa using isReal_zero

/-- If `u` is real and `v` is real, then `u + v` is real. -/
theorem IsRealVector.add {u v : BesselPotentialSpace E (EuclideanSpace ℂ ι) s 2}
    (hu : IsRealVector u) (hv : IsRealVector v) : IsRealVector (u + v) :=
  fun i ↦ by simpa using (hu i).add (hv i)

/-- If `u` is real, then `(c : ℂ) • u` is real. -/
theorem IsRealVector.real_smul (c : ℝ) {u : BesselPotentialSpace E (EuclideanSpace ℂ ι) s 2}
    (hu : IsRealVector u) : IsRealVector ((c : ℂ) • u) :=
  fun i ↦ by simpa using (hu i).real_smul c

/-- The negative of a real vector field is real. -/
theorem IsRealVector.neg {u : BesselPotentialSpace E (EuclideanSpace ℂ ι) s 2}
    (hu : IsRealVector u) : IsRealVector (-u) :=
  fun i ↦ by simpa using (hu i).neg

/-- The difference of two real vector fields is real. -/
theorem IsRealVector.sub {u v : BesselPotentialSpace E (EuclideanSpace ℂ ι) s 2}
    (hu : IsRealVector u) (hv : IsRealVector v) : IsRealVector (u - v) :=
  fun i ↦ by simpa using (hu i).sub (hv i)

/-- If `t ≤ s`, then `inclusion _ h u` is real if and only if `u` is real. -/
theorem isRealVector_inclusion_iff (h : t ≤ s)
    {u : BesselPotentialSpace E (EuclideanSpace ℂ ι) s 2} :
    IsRealVector (inclusion _ h u) ↔ IsRealVector u := by
  simp only [IsRealVector, component_inclusion, isReal_inclusion_iff]

/-- If `t ≤ s` and `u` is real, then `inclusion _ h u` is real. -/
theorem IsRealVector.inclusion (h : t ≤ s) {u : BesselPotentialSpace E (EuclideanSpace ℂ ι) s 2}
    (hu : IsRealVector u) : IsRealVector (inclusion _ h u) :=
  (isRealVector_inclusion_iff h).2 hu

/-- A Fourier multiplier with `m(-ξ) = conj m(ξ)` preserves real vector fields. -/
theorem IsRealVector.mult {m : E → ℂ} {C : ℝ} (hm : IsMultiplier m s t C)
    (hsym : ∀ ξ, m (-ξ) = conj (m ξ)) {u : BesselPotentialSpace E (EuclideanSpace ℂ ι) s 2}
    (hu : IsRealVector u) : IsRealVector (mult _ m hm u) :=
  fun i ↦ by rw [component_mult]; exact (hu i).mult hm hsym

/-- If `u` is real, then `bessel _ r u` is real. -/
theorem IsRealVector.bessel {u : BesselPotentialSpace E (EuclideanSpace ℂ ι) s 2}
    (hu : IsRealVector u) : IsRealVector (bessel _ r u) :=
  fun i ↦ by rw [component_bessel]; exact (hu i).bessel

/-- A directional derivative of a real vector field is real. -/
theorem IsRealVector.lineDerivCLM (v : E) {u : BesselPotentialSpace E (EuclideanSpace ℂ ι) s 2}
    (hu : IsRealVector u) : IsRealVector (lineDerivCLM _ v u) :=
  fun i ↦ by rw [component_lineDerivCLM]; exact (hu i).lineDerivCLM v

/-- The frequency projection preserves real vector fields. -/
theorem IsRealVector.proj (R : ℝ) {u : BesselPotentialSpace E (EuclideanSpace ℂ ι) s 2}
    (hu : IsRealVector u) : IsRealVector (proj _ R u) :=
  fun i ↦ by rw [component_proj]; exact (hu i).proj R

/-- If `s ≤ t` and `u` is real, then `projSmooth _ R h u` is real. -/
theorem IsRealVector.projSmooth (R : ℝ) (h : s ≤ t)
    {u : BesselPotentialSpace E (EuclideanSpace ℂ ι) s 2} (hu : IsRealVector u) :
    IsRealVector (projSmooth _ R h u) :=
  fun i ↦ by rw [component_projSmooth]; exact (hu i).projSmooth R h

/-- An operator that preserves real functions, applied to each component, preserves real vector
fields. -/
theorem IsRealVector.map [DecidableEq ι]
    {A : BesselPotentialSpace E ℂ s 2 →L[ℂ] BesselPotentialSpace E ℂ t 2}
    (hA : ∀ f, IsReal f → IsReal (A f)) {u : BesselPotentialSpace E (EuclideanSpace ℂ ι) s 2}
    (hu : IsRealVector u) : IsRealVector (map A u) :=
  fun i ↦ by rw [component_map]; exact hA _ (hu i)

/-- A vector field is real exactly when all its components are real. -/
theorem isRealVector_ofComponents_iff [DecidableEq ι] {f : ι → BesselPotentialSpace E ℂ s 2} :
    IsRealVector (ofComponents f) ↔ ∀ i, IsReal (f i) := by
  simp only [IsRealVector, component_ofComponents]

variable (E s ι) in
/-- The closed real subspace of real vector fields in `H^s(E; ℂ^ι)`, a real Hilbert space for
`Re ⟪u, v⟫_{H^s}`. -/
def realSubmodule : Submodule ℝ (BesselPotentialSpace E (EuclideanSpace ℂ ι) s 2) where
  carrier := {u | IsRealVector u}
  add_mem' hu hv := hu.add hv
  zero_mem' := isRealVector_zero
  smul_mem' c _ hu := hu.real_smul c

/-- `u` belongs to `realSubmodule E s ι` if and only if `u` is real. -/
theorem mem_realSubmodule {u : BesselPotentialSpace E (EuclideanSpace ℂ ι) s 2} :
    u ∈ realSubmodule E s ι ↔ IsRealVector u :=
  Iff.rfl

/-- `(realSubmodule E s ι : Set (BesselPotentialSpace E (EuclideanSpace ℂ ι) s 2))` is closed. -/
theorem isClosed_realSubmodule :
    IsClosed (realSubmodule E s ι : Set (BesselPotentialSpace E (EuclideanSpace ℂ ι) s 2)) := by
  have e : (realSubmodule E s ι : Set (BesselPotentialSpace E (EuclideanSpace ℂ ι) s 2)) =
      ⋂ i, (component i) ⁻¹' {f : BesselPotentialSpace E ℂ s 2 | IsReal f} := by
    ext u
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq]
    rfl
  rw [e]
  exact isClosed_iInter fun i ↦ isClosed_setOf_isReal.preimage (component i).continuous

/-- `realSubmodule E s ι` is complete. -/
instance instCompleteSpaceRealSubmodule : CompleteSpace (realSubmodule E s ι) :=
  isClosed_realSubmodule.isComplete.completeSpace_coe

/-- `realSubmodule E s ι` is separable. -/
instance instSeparableSpaceRealSubmodule :
    TopologicalSpace.SeparableSpace (realSubmodule E s ι) :=
  inferInstance

/-- The inclusion `H^s ⊂ H^t`, `t ≤ s`, on real vector fields. -/
def realInclusion (h : t ≤ s) : realSubmodule E s ι →L[ℝ] realSubmodule E t ι :=
  (((inclusion (EuclideanSpace ℂ ι) (E := E) h).restrictScalars ℝ).comp
    (realSubmodule E s ι).subtypeL).codRestrict (realSubmodule E t ι)
    fun u ↦ IsRealVector.inclusion h u.property

/-- If `t ≤ s`, then `(realInclusion h u : BesselPotentialSpace E (EuclideanSpace ℂ ι) t 2)`
equals `inclusion _ h (u : BesselPotentialSpace E (EuclideanSpace ℂ ι) s 2)`. -/
@[simp]
theorem coe_realInclusion (h : t ≤ s) (u : realSubmodule E s ι) :
    (realInclusion h u : BesselPotentialSpace E (EuclideanSpace ℂ ι) t 2) =
      inclusion _ h (u : BesselPotentialSpace E (EuclideanSpace ℂ ι) s 2) :=
  rfl

/-- If `t ≤ s`, then `realInclusion (E := E) (ι := ι) h` is injective. -/
theorem realInclusion_injective (h : t ≤ s) :
    Function.Injective (realInclusion (E := E) (ι := ι) h) :=
  fun _ _ huv ↦ Subtype.ext (inclusion_injective h (congrArg Subtype.val huv))

/-- Real vector fields in `H^s` are dense in those of `H^t`, `t ≤ s` (Fourier truncation). -/
theorem denseRange_realInclusion (h : t ≤ s) :
    DenseRange (realInclusion (E := E) (ι := ι) h) := by
  intro u
  have hmem : ∀ R : ℝ, projSmooth _ R h (u : BesselPotentialSpace E (EuclideanSpace ℂ ι) t 2) ∈
      realSubmodule E s ι := fun R ↦ IsRealVector.projSmooth R h u.property
  have ht : Tendsto (fun R : ℝ ↦ realInclusion h ⟨_, hmem R⟩) atTop (𝓝 u) := by
    refine tendsto_subtype_rng.2 ?_
    simp only [coe_realInclusion, inclusion_projSmooth]
    exact tendsto_proj _
  exact mem_closure_of_tendsto ht (Eventually.of_forall fun R ↦ ⟨_, rfl⟩)

/-- **Closed `H^s`-balls of real fields are closed in `H^t`**, `t ≤ s`. -/
theorem isClosed_inclusion_image_realSubmodule_closedBall (h : t ≤ s) (R : ℝ) :
    IsClosed (inclusion (EuclideanSpace ℂ ι) h ''
      ((realSubmodule E s ι : Set (BesselPotentialSpace E (EuclideanSpace ℂ ι) s 2)) ∩
        Metric.closedBall 0 R)) := by
  refine IsSeqClosed.isClosed fun x p hx hp ↦ ?_
  choose y hy hyx using hx
  obtain ⟨z, hz, hzR, hzs⟩ := exists_mem_lift_of_tendsto_of_norm_le
    ((inclusion (E := E) (EuclideanSpace ℂ ι) h).restrictScalars ℝ)
    (fun n ↦ mem_closedBall_zero_iff.1 (hy n).2) isClosed_realSubmodule
    (realSubmodule E s ι).convex (fun n ↦ (hy n).1) (hp.congr fun n ↦ (hyx n).symm)
  exact ⟨z, ⟨hzs, mem_closedBall_zero_iff.2 hzR⟩, hz⟩

/-- A real `z ∈ H^{s−1}` with `Re ⟨z, w⟩ = 0` for every real `w ∈ H^{s+1}` vanishes. -/
theorem eq_zero_of_re_pair_of_isRealVector
    {z : BesselPotentialSpace E (EuclideanSpace ℂ ι) (s - 1) 2} (hz : IsRealVector z)
    (h : ∀ w : BesselPotentialSpace E (EuclideanSpace ℂ ι) (s + 1) 2, IsRealVector w →
      (pair z w).re = 0) : z = 0 :=
  eq_zero_of_re_pair (P := IsRealVector) (hz.bessel.inclusion _) h

/-- Indicators of pairwise disjoint sets of positive finite measure, times a fixed vector `e ≠ 0`,
are linearly independent in `L²(μ; G)`. -/
theorem _root_.PDEResLib.linearIndependent_indicatorConstLp {α κ G : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup G] [InnerProductSpace ℝ G] {A : κ → Set α}
    (hA : ∀ n, MeasurableSet (A n)) (hfin : ∀ n, μ (A n) ≠ ⊤) (hpos : ∀ n, μ (A n) ≠ 0)
    (hd : Pairwise (Function.onFun Disjoint A)) {e : G} (he : e ≠ 0) :
    LinearIndependent ℝ fun n ↦ indicatorConstLp 2 (hA n) (hfin n) e := by
  refine linearIndependent_of_ne_zero_of_inner_eq_zero (fun n h ↦ ?_) fun m n hmn ↦ ?_
  · have := congrArg norm h
    simp [norm_indicatorConstLp, he, measureReal_def, ENNReal.toReal_eq_zero_iff, hpos n,
      hfin n] at this
  · beta_reduce
    rw [L2.inner_indicatorConstLp_eq_setIntegral_inner]
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hA n) (hμs := hfin n) (c := e)]
      with y h hy
    rw [h, Set.indicator_of_notMem (Set.disjoint_left.1 (hd hmn) hy), inner_zero_right]

/-- The real subspace is infinite-dimensional (`E ≠ 0`, `ι ≠ ∅`). -/
theorem not_finiteDimensional_realSubmodule [Nontrivial E] [Nonempty ι] :
    ¬ FiniteDimensional ℝ (realSubmodule E s ι) := by
  classical
  -- the annuli `n < ‖ξ‖ < n + 1`
  let A : ℕ → Set E := fun n ↦ norm ⁻¹' Set.Ioo (n : ℝ) (n + 1)
  have hAo : ∀ n, IsOpen (A n) := fun n ↦ isOpen_Ioo.preimage continuous_norm
  have hfin : ∀ n, hsMeasure E s (A n) ≠ ⊤ := fun n ↦
    ((Metric.isBounded_ball (x := (0 : E)) (r := n + 1)).subset fun ξ (hξ : ξ ∈ A n) ↦
      mem_ball_zero_iff.2 hξ.2).measure_lt_top.ne
  have hpos : ∀ n, hsMeasure E s (A n) ≠ 0 := fun n ↦ by
    obtain ⟨ξ, hξ⟩ := exists_norm_eq E (by positivity : (0 : ℝ) ≤ n + 1 / 2)
    exact (hAo n).measure_ne_zero _ ⟨ξ, by rw [hξ]; linarith, by rw [hξ]; linarith⟩
  have hd : Pairwise (Function.onFun Disjoint A) := fun m n hmn ↦ Disjoint.preimage _ <| by
    simpa using Set.pairwise_disjoint_Ioo_intCast ℝ (Nat.cast_injective.ne hmn : (m : ℤ) ≠ n)
  -- real scalar elements `X n` with Fourier transform the indicators
  let Y : ℕ → Lp ℂ 2 (hsMeasure E s) := fun n ↦
    indicatorConstLp 2 (hAo n).measurableSet (hfin n) (1 : ℂ)
  let X : ℕ → BesselPotentialSpace E ℂ s 2 := fun n ↦ (fourierRepₗᵢ E ℂ s).symm (Y n)
  have hXr : ∀ n, IsReal (X n) := fun n ↦ by
    refine IsReal.of_fourierRep_ae_eq (f := (A n).indicator fun _ ↦ (1 : ℂ)) ?_
      (ae_of_all _ fun ξ ↦ by by_cases hξ : ξ ∈ A n <;> simp_all [A, Set.indicator])
    simp only [X, fourierRep_fourierRepₗᵢ_symm]
    exact (ae_hsMeasure_iff s).1 indicatorConstLp_coeFn
  -- the fields `(Xₙ, 0, …, 0)`
  obtain ⟨a⟩ := ‹Nonempty ι›
  let w : ℕ → realSubmodule E s ι := fun n ↦ ⟨ofComponents (Pi.single a (X n)), fun i ↦ by
    rw [component_ofComponents, Pi.single_apply]
    split_ifs
    exacts [hXr n, isReal_zero]⟩
  let T : realSubmodule E s ι →ₗ[ℝ] Lp ℂ 2 (hsMeasure E s) :=
    (((fourierRepₗᵢ E ℂ s).toLinearEquiv.toLinearMap ∘ₗ
      (component (E := E) (s := s) a).toLinearMap).restrictScalars ℝ) ∘ₗ
      (realSubmodule E s ι).subtype
  have hT : T ∘ w = Y := funext fun n ↦ by simp [T, w, X]
  have hli : LinearIndependent ℝ w := .of_comp T <| hT ▸
    linearIndependent_indicatorConstLp (fun n ↦ (hAo n).measurableSet) hfin hpos hd one_ne_zero
  exact fun _ ↦ not_finite_iff_infinite.2 inferInstance hli.finite

end Vector

end BesselPotentialSpace

end PDEResLib

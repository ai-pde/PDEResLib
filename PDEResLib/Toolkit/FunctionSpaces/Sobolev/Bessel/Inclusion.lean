import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Fourier

/-!
# Inclusions `H^s ⊂ H^{s'}`, `H⁰ = Lᵖ`, and the Fourier characterization of `H^s`

This file compares the Bessel potential spaces `H^{s,p}(E; F)` (`PDEResLib.BesselPotentialSpace`,
built on Mathlib's `MemSobolev`) of different orders, and identifies the elements of `H^s = H^{s,2}`
on the Fourier side. Throughout, the Fourier transform is Mathlib's,
`𝓕f(ξ) = ∫ e^{-2πi⟪x, ξ⟫} f(x) dx`.

## Main definitions

* `BesselPotentialSpace.inclusion h : H^s →L[ℂ] H^{s'}` for `s' ≤ s` (`h : s' ≤ s`), the identity
  on the underlying tempered distributions, with `‖inclusion h‖ ≤ 1` (`norm_inclusion_le`).
* `BesselPotentialSpace.toL2 hs : H^s →L[ℂ] L²(E; F)` for `0 ≤ s`: an element of `H^s` is an `L²`
  function (`coe_toL2`), with `‖u‖_{L²} ≤ ‖u‖_{H^s}` (`norm_toL2_le`).

## Main results

* `BesselPotentialSpace.norm_le_norm_of_le`: `‖u‖_{H^{s'}} ≤ ‖u‖_{H^s}` for `s' ≤ s`.
* `BesselPotentialSpace.norm_ofLp`: `H^{0,p} = Lᵖ` isometrically (via `besselLpₗᵢ E F 0 p`; see
  `toDistribution_eq_besselLp_of_zero` in `Sobolev/Bessel/Space.lean`).
* `BesselPotentialSpace.memSobolev_two_iff_exists_fourier`: `u ∈ H^s` iff `𝓕u` is a function in
  `L²((1 + ‖ξ‖²)^s dξ)`; `BesselPotentialSpace.coeFn_fourierRep_ofMemSobolev_of_fourier_eq`
  identifies `fourierRep` with that function.
* `PDEResLib.memSobolev_two_iff_lintegral_lt_top`: an `L²` function `f` is in `H^s` iff
  `∫ (1 + ‖ξ‖²)^s ‖𝓕f(ξ)‖² dξ < ∞`, and then `‖f‖²_{H^s}` is that integral
  (`enorm_sq_ofMemSobolev_lp`); `fourierRep_ae_eq_fourier_lp` identifies `fourierRep` with the `L²`
  Fourier transform.
* `BesselPotentialSpace.memSobolev_of_integrable`: an integrable function `g` with
  `∫ (1 + ‖ξ‖²)^s ‖𝓕g(ξ)‖² dξ < ∞` is in `H^s`, `fourierRep` is its Fourier integral, and its
  norm is that integral (`enorm_sq_ofMemSobolev_of_integrable`).

## Implementation notes

The comparison of orders uses that the Fourier transform does not depend on the order
(`BesselPotentialSpace.fourierRep_ae_eq`, `Sobolev/Bessel/Fourier.lean`); in the `L²` form,
`⟨ξ⟩^{s'} 𝓕u = ⟨ξ⟩^{s' - s} (⟨ξ⟩^s 𝓕u)` with the bounded multiplier `⟨ξ⟩^{s' - s}`
(`coeFn_weightedFourier_of_le`).
-/

open MeasureTheory TemperedDistribution FourierTransform
open scoped ENNReal SchwartzMap

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Multiplication of `Lᵖ` functions by functions of temperate growth -/

section Multiplier

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]

/-- Fubini for the Fourier integral: `∫ 𝓕φ • g = ∫ φ • 𝓕g` for a Schwartz function `φ` and an
integrable `g`. -/
theorem integral_fourier_smul_eq (φ : 𝓢(E, ℂ)) {g : E → G} (hg : Integrable g) :
    ∫ x, 𝓕 φ x • g x = ∫ ξ, φ ξ • 𝓕 g ξ := by
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (e := Real.fourierChar)
    (μ := volume) (ν := volume) (L := innerₗ E) Real.continuous_fourierChar
    (by simp only [innerₗ_apply_apply]; fun_prop) φ.integrable hg
  have hflip : (innerₗ E).flip = innerₗ E := by
    ext v w
    simp
  rw [hflip] at h
  exact h

/-- Fubini for the inverse Fourier integral: `∫ 𝓕⁻φ • g = ∫ φ • 𝓕⁻g` for a Schwartz function `φ`
and an integrable `g`. -/
theorem integral_fourierInv_smul_eq (φ : 𝓢(E, ℂ)) {g : E → G} (hg : Integrable g) :
    ∫ x, 𝓕⁻ φ x • g x = ∫ ξ, φ ξ • 𝓕⁻ g ξ := by
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (e := Real.fourierChar)
    (μ := volume) (ν := volume) (L := -(innerₗ E)) Real.continuous_fourierChar
    (by simp only [LinearMap.neg_apply, innerₗ_apply_apply]; fun_prop) φ.integrable hg
  have hflip : (-(innerₗ E)).flip = -(innerₗ E) := by
    ext v w
    simp [real_inner_comm]
  rw [hflip] at h
  rw [SchwartzMap.fourierInv_coe]
  exact h

/-- The Fourier transform of an integrable function `g`, as a tempered distribution, is the
Fourier integral `𝓕g`. -/
theorem fourier_toLp_one_apply {g : E → G} (hg : Integrable g) (φ : 𝓢(E, ℂ)) :
    𝓕 ((memLp_one_iff_integrable.2 hg).toLp g : 𝓢'(E, G)) φ = ∫ ξ, φ ξ • 𝓕 g ξ := by
  rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
    ← integral_fourier_smul_eq φ hg]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_one_iff_integrable.2 hg).coeFn_toLp] with x hx
  rw [hx]

end Multiplier

/-! ### The Japanese bracket `⟨ξ⟩^t = (1 + ‖ξ‖²)^{t/2}` -/

section Bracket

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- `(1 + ‖ξ‖ ^ 2) ^ a * (1 + ‖ξ‖ ^ 2) ^ b` equals `(1 + ‖ξ‖ ^ 2) ^ (a + b)`. -/
theorem one_add_norm_sq_rpow_mul_rpow (ξ : E) (a b : ℝ) :
    (1 + ‖ξ‖ ^ 2) ^ a * (1 + ‖ξ‖ ^ 2) ^ b = (1 + ‖ξ‖ ^ 2) ^ (a + b) :=
  (Real.rpow_add (by positivity) a b).symm

/-- A nonpositive power of `1 + ‖ξ‖²` is bounded by `1`. -/
theorem norm_one_add_norm_sq_rpow_le_one (ξ : E) {t : ℝ} (ht : t ≤ 0) :
    ‖(((1 + ‖ξ‖ ^ 2) ^ t : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg ‖ξ‖]) ht

/-- If `s' ≤ s`, then `(1 + ‖ξ‖ ^ 2) ^ s'` is bounded above by `(1 + ‖ξ‖ ^ 2) ^ s`. -/
theorem one_add_norm_sq_rpow_le_rpow (ξ : E) {s' s : ℝ} (h : s' ≤ s) :
    (1 + ‖ξ‖ ^ 2) ^ s' ≤ (1 + ‖ξ‖ ^ 2) ^ s :=
  Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg ‖ξ‖]) h

end Bracket

namespace BesselPotentialSpace

/-! ### `H^{0,p} = Lᵖ` -/

section Zero

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- `‖J^{-s} g‖_{H^{s,p}} = ‖g‖_{Lᵖ}`. -/
@[simp]
theorem norm_ofLp (g : Lp F p (volume : Measure E)) :
    ‖(ofLp g : BesselPotentialSpace E F s p)‖ = ‖g‖ := by
  rw [norm_def, besselLp_ofLp]

end Zero

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {s s' : ℝ}

/-! ### Comparison of orders -/

section Comparison

/-- For `s' ≤ s`, the weighted Fourier transforms of the same distribution in `H^s` and `H^{s'}`
differ by the bounded factor `⟨ξ⟩^{s' - s}`: `⟨ξ⟩^{s'} 𝓕u = ⟨ξ⟩^{s' - s} (⟨ξ⟩^s 𝓕u)`. -/
theorem coeFn_weightedFourier_of_le (h : s' ≤ s) (u : BesselPotentialSpace E F s 2)
    (v : BesselPotentialSpace E F s' 2) (huv : u.toDistribution = v.toDistribution) :
    (weightedFourier v : E → F) =ᵐ[volume]
      fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ ((s' - s) / 2) : ℝ) : ℂ) • weightedFourier u ξ := by
  set m : E → ℂ := fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ ((s' - s) / 2) : ℝ) : ℂ) with hm_def
  have hm : m.HasTemperateGrowth := by fun_prop
  have hmem : MemLp (fun ξ ↦ m ξ • weightedFourier u ξ) 2 (volume : Measure E) := by
    refine (Lp.memLp (weightedFourier u)).of_le
      ((hm.1.continuous.aestronglyMeasurable).smul (Lp.aestronglyMeasurable _))
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (norm_one_add_norm_sq_rpow_le_one ξ (by linarith))
  suffices hv : weightedFourier v = hmem.toLp _ from hv ▸ hmem.coeFn_toLp
  rw [weightedFourier_eq_iff, ← huv,
    ← smulLeftCLM_toTemperedDistribution_eq_of_ae_eq hm hmem.coeFn_toLp,
    ← smulLeftCLM_fourier_toDistribution,
    smulLeftCLM_smulLeftCLM_apply (by fun_prop) hm]
  refine congrArg (fun g ↦ smulLeftCLM F g _) (funext fun ξ ↦ ?_)
  simp only [Pi.mul_apply, hm_def]
  rw [← Complex.ofReal_mul, one_add_norm_sq_rpow_mul_rpow]
  congr 2
  ring

/-- `‖u‖_{H^{s'}} ≤ ‖u‖_{H^s}` for `s' ≤ s`, in `ℝ≥0∞`. -/
theorem enorm_le_enorm_of_le (h : s' ≤ s) (u : BesselPotentialSpace E F s 2)
    (v : BesselPotentialSpace E F s' 2) (huv : u.toDistribution = v.toDistribution) :
    ‖v‖ₑ ≤ ‖u‖ₑ := by
  have h2 : ‖v‖ₑ ^ 2 ≤ ‖u‖ₑ ^ 2 := by
    rw [enorm_sq_eq_lintegral_of_ae_eq v (fourierRep_ae_eq v u huv.symm), enorm_sq_eq_lintegral]
    exact lintegral_mono fun ξ ↦ by
      gcongr ?_ * _
      exact ENNReal.ofReal_le_ofReal (one_add_norm_sq_rpow_le_rpow ξ h)
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h2

/-- **Monotonicity of the `H^s` norms**: `‖u‖_{H^{s'}} ≤ ‖u‖_{H^s}` for `s' ≤ s`, where `u ∈ H^s`
and `v ∈ H^{s'}` are the same tempered distribution. -/
theorem norm_le_norm_of_le (h : s' ≤ s) (u : BesselPotentialSpace E F s 2)
    (v : BesselPotentialSpace E F s' 2) (huv : u.toDistribution = v.toDistribution) :
    ‖v‖ ≤ ‖u‖ := by
  have := enorm_le_enorm_of_le h u v huv
  rwa [← ofReal_norm, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)] at this

end Comparison

/-! ### The inclusion `H^s ⊂ H^{s'}` -/

section Inclusion

variable (F) in
/-- The inclusion `H^s ⊂ H^{s'}`, `s' ≤ s`, as a linear map. -/
def inclusionₗ (h : s' ≤ s) : BesselPotentialSpace E F s 2 →ₗ[ℂ] BesselPotentialSpace E F s' 2 where
  toFun u := ofMemSobolev (u.memSobolev.mono h)
  map_add' u v := ext <| by simp only [toDistribution_ofMemSobolev, toDistribution_add]
  map_smul' c u := ext <| by
    simp only [toDistribution_ofMemSobolev, toDistribution_smul, RingHom.id_apply]

variable (F) in
/-- The **inclusion** `H^s(E; F) ⊂ H^{s'}(E; F)` for `s' ≤ s` (Mathlib's `MemSobolev.mono`), as a
continuous linear map of norm at most one (`norm_inclusion_le`). It is the identity on the
underlying tempered distributions (`toDistribution_inclusion`). -/
def inclusion (h : s' ≤ s) : BesselPotentialSpace E F s 2 →L[ℂ] BesselPotentialSpace E F s' 2 :=
  (inclusionₗ F h).mkContinuous 1 fun u ↦ by
    rw [one_mul]
    exact norm_le_norm_of_le h u _ (toDistribution_ofMemSobolev _).symm

/-- If `s' ≤ s`, then `(inclusion F h u).toDistribution` equals `u.toDistribution`. -/
@[simp]
theorem toDistribution_inclusion (h : s' ≤ s) (u : BesselPotentialSpace E F s 2) :
    (inclusion F h u).toDistribution = u.toDistribution := by
  rw [inclusion, LinearMap.mkContinuous_apply]
  exact toDistribution_ofMemSobolev _

/-- `‖u‖_{H^{s'}} ≤ ‖u‖_{H^s}` for `s' ≤ s`. -/
theorem norm_inclusion_apply_le (h : s' ≤ s) (u : BesselPotentialSpace E F s 2) :
    ‖inclusion F h u‖ ≤ ‖u‖ :=
  norm_le_norm_of_le h u _ (toDistribution_inclusion h u).symm

/-- The inclusion `H^s ⊂ H^{s'}` has norm at most one. -/
theorem norm_inclusion_le (h : s' ≤ s) : ‖inclusion F (E := E) h‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- If `s' ≤ s`, then `inclusion F (E := E) h` is injective. -/
theorem inclusion_injective (h : s' ≤ s) :
    Function.Injective (inclusion F (E := E) h) :=
  fun u v huv ↦ ext <| by
    rw [← toDistribution_inclusion h u, huv, toDistribution_inclusion]

/-- `inclusion F le_rfl u` equals `u`. -/
@[simp]
theorem inclusion_refl (u : BesselPotentialSpace E F s 2) : inclusion F le_rfl u = u :=
  ext (toDistribution_inclusion _ u)

/-- If `s' ≤ s` and `s'' ≤ s'`, then `inclusion F h' (inclusion F h u)` equals `inclusion F
(h'.trans h) u`. -/
@[simp]
theorem inclusion_inclusion {s'' : ℝ} (h : s' ≤ s) (h' : s'' ≤ s')
    (u : BesselPotentialSpace E F s 2) :
    inclusion F h' (inclusion F h u) = inclusion F (h'.trans h) u :=
  ext <| by simp only [toDistribution_inclusion]

/-- If `s' ≤ s`, then `inclusion F h (ofSchwartz f : BesselPotentialSpace E F s 2)` equals
`ofSchwartz f`. -/
@[simp]
theorem inclusion_ofSchwartz (h : s' ≤ s) (f : 𝓢(E, F)) :
    inclusion F h (ofSchwartz f : BesselPotentialSpace E F s 2) = ofSchwartz f :=
  ext <| by simp only [toDistribution_inclusion, toDistribution_ofSchwartz]

/-- The Fourier transform commutes with the inclusion `H^s ⊂ H^{s'}`. -/
theorem fourierRep_inclusion (h : s' ≤ s) (u : BesselPotentialSpace E F s 2) :
    (fourierRep (inclusion F h u) : E → F) =ᵐ[volume] fourierRep u :=
  fourierRep_ae_eq _ u (toDistribution_inclusion h u)

end Inclusion

/-! ### `H^s ⊂ L²` for `s ≥ 0` -/

section ToL2

variable (F) in
/-- For `0 ≤ s`, an element of `H^s(E; F)` is an `L²` function: the inclusion `H^s ⊂ H⁰ = L²`
as a continuous linear map (`coe_toL2`), with `‖u‖_{L²} ≤ ‖u‖_{H^s}` (`norm_toL2_le`). -/
def toL2 (hs : 0 ≤ s) : BesselPotentialSpace E F s 2 →L[ℂ] Lp F 2 (volume : Measure E) :=
  (besselLpₗᵢ E F 0 2).toLinearIsometry.toContinuousLinearMap ∘L inclusion F hs

/-- If `0 ≤ s`, then `toL2 F hs u` equals `besselLp (inclusion F hs u)`. -/
theorem toL2_apply (hs : 0 ≤ s) (u : BesselPotentialSpace E F s 2) :
    toL2 F hs u = besselLp (inclusion F hs u) :=
  rfl

/-- `toL2 hs u` is the `L²` function `u`. -/
@[simp]
theorem coe_toL2 (hs : 0 ≤ s) (u : BesselPotentialSpace E F s 2) :
    (toL2 F hs u : 𝓢'(E, F)) = u.toDistribution := by
  rw [toL2_apply, ← toDistribution_eq_besselLp_of_zero, toDistribution_inclusion]

/-- `toL2 hs u` is the unique `L²` function representing `u`. -/
theorem toL2_eq_iff (hs : 0 ≤ s) {u : BesselPotentialSpace E F s 2}
    {f : Lp F 2 (volume : Measure E)} : toL2 F hs u = f ↔ u.toDistribution = (f : 𝓢'(E, F)) :=
  ⟨fun h ↦ h ▸ (coe_toL2 hs u).symm,
    fun h ↦ injective_lp_toTemperedDistribution ((coe_toL2 hs u).trans h)⟩

/-- `‖u‖_{L²} ≤ ‖u‖_{H^s}` for `s ≥ 0`. -/
theorem norm_toL2_le (hs : 0 ≤ s) (u : BesselPotentialSpace E F s 2) : ‖toL2 F hs u‖ ≤ ‖u‖ :=
  norm_inclusion_apply_le hs u

/-- If `0 ≤ s`, then `toL2 F (E := E) hs` is injective. -/
theorem toL2_injective (hs : 0 ≤ s) : Function.Injective (toL2 F (E := E) hs) :=
  fun u v huv ↦ ext <| by rw [← coe_toL2 hs u, ← coe_toL2 hs v, huv]

/-- If `0 ≤ s` and `MemSobolev s 2 (f : 𝓢'(E, F))`, then `toL2 F hs (ofMemSobolev h)` equals `f`.
-/
@[simp]
theorem toL2_ofMemSobolev (hs : 0 ≤ s) {f : Lp F 2 (volume : Measure E)}
    (h : MemSobolev s 2 (f : 𝓢'(E, F))) : toL2 F hs (ofMemSobolev h) = f :=
  (toL2_eq_iff hs).2 rfl

/-- If `0 ≤ s`, then `toL2 F hs (ofSchwartz φ)` equals `φ.toLp 2`. -/
@[simp]
theorem toL2_ofSchwartz (hs : 0 ≤ s) (φ : 𝓢(E, F)) :
    toL2 F hs (ofSchwartz φ) = φ.toLp 2 :=
  (toL2_eq_iff hs).2 (Lp.toTemperedDistribution_toLp_eq φ).symm

end ToL2

/-! ### The Fourier characterization of `H^s` -/

section FourierChar

/-- `fourierRep` of an element of `H^s` which is an `L²` function `f` is the `L²` Fourier
transform `𝓕f`. -/
theorem fourierRep_ae_eq_fourier_lp (u : BesselPotentialSpace E F s 2)
    {f : Lp F 2 (volume : Measure E)} (h : u.toDistribution = (f : 𝓢'(E, F))) :
    (fourierRep u : E → F) =ᵐ[volume] (𝓕 f : Lp F 2 (volume : Measure E)) := by
  set u₀ : BesselPotentialSpace E F 0 2 := ofLp f
  have h₀ : weightedFourier u₀ = 𝓕 f := by rw [weightedFourier, besselLp_ofLp]
  filter_upwards [fourierRep_ae_eq u u₀ (h.trans (toDistribution_ofLp_zero f).symm),
    coeFn_fourierRep u₀] with ξ h₁ h₂
  rw [h₁, h₂, h₀, weightInv, neg_zero, zero_div, Real.rpow_zero, Complex.ofReal_one, one_smul]

/-- `𝓕(toL2 hs u) = fourierRep u` almost everywhere, for `s ≥ 0`. -/
theorem coeFn_fourier_toL2 (hs : 0 ≤ s) (u : BesselPotentialSpace E F s 2) :
    ((𝓕 (toL2 F hs u) : Lp F 2 (volume : Measure E)) : E → F) =ᵐ[volume] fourierRep u :=
  (fourierRep_ae_eq_fourier_lp u (coe_toL2 hs u).symm).symm

/-- A tempered distribution `u` whose Fourier transform is a function `G ∈ L²((1 + ‖ξ‖²)^s dξ)`
is the element `(fourierRepₗᵢ E F s).symm G` of `H^s`. -/
theorem exists_eq_of_fourier_eq {u : 𝓢'(E, F)} {G : E → F} (hG : MemLp G 2 (hsMeasure E s))
    (h : ∀ φ : 𝓢(E, ℂ), 𝓕 u φ = ∫ ξ, φ ξ • G ξ) :
    ∃ v : BesselPotentialSpace E F s 2,
      v.toDistribution = u ∧ (fourierRep v : E → F) =ᵐ[volume] G := by
  have hvG : (fourierRep ((fourierRepₗᵢ E F s).symm (hG.toLp G)) : E → F) =ᵐ[volume] G := by
    rw [← fourierRepₗᵢ_apply, LinearIsometryEquiv.apply_symm_apply]
    exact (absolutelyContinuous_hsMeasure s).ae_le hG.coeFn_toLp
  refine ⟨_, toDistribution_fourierRepₗᵢ_symm fun φ ↦ ?_, hvG⟩
  rw [h]
  refine integral_congr_ae ?_
  filter_upwards [(absolutelyContinuous_hsMeasure s).ae_le hG.coeFn_toLp] with ξ hξ
  rw [hξ]

/-- In the situation of `memSobolev_of_fourier_apply_eq_integral`, `fourierRep u = G` almost
everywhere. -/
theorem coeFn_fourierRep_ofMemSobolev_of_fourier_eq {u : 𝓢'(E, F)} {G : E → F}
    (hG : MemLp G 2 (hsMeasure E s)) (h : ∀ φ : 𝓢(E, ℂ), 𝓕 u φ = ∫ ξ, φ ξ • G ξ) :
    (fourierRep (ofMemSobolev (memSobolev_of_fourier_apply_eq_integral hG h)) : E → F)
      =ᵐ[volume] G := by
  obtain ⟨v, hv, hvG⟩ := exists_eq_of_fourier_eq hG h
  rwa [show ofMemSobolev (memSobolev_of_fourier_apply_eq_integral hG h) = v from ext hv.symm]

/-- **Fourier characterization of `H^s`**: `u ∈ H^s` iff its Fourier transform is a function in
`L²((1 + ‖ξ‖²)^s dξ)`. -/
theorem memSobolev_two_iff_exists_fourier {u : 𝓢'(E, F)} :
    MemSobolev s 2 u ↔
      ∃ G : E → F, MemLp G 2 (hsMeasure E s) ∧ ∀ φ : 𝓢(E, ℂ), 𝓕 u φ = ∫ ξ, φ ξ • G ξ :=
  ⟨fun h ↦ ⟨_, Lp.memLp (fourierRep (ofMemSobolev h)),
      fourier_apply_eq_integral (ofMemSobolev h)⟩,
    fun ⟨_, hG, h⟩ ↦ memSobolev_of_fourier_apply_eq_integral hG h⟩

/-- `‖f‖²_{H^s} = ∫ (1 + ‖ξ‖²)^s ‖𝓕f(ξ)‖² dξ` for an `L²` function `f ∈ H^s`. -/
theorem enorm_sq_ofMemSobolev_lp {f : Lp F 2 (volume : Measure E)}
    (h : MemSobolev s 2 (f : 𝓢'(E, F))) :
    ‖ofMemSobolev h‖ₑ ^ 2 =
      ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) *
        ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2 :=
  enorm_sq_eq_lintegral_of_ae_eq _ (fourierRep_ae_eq_fourier_lp (ofMemSobolev h) rfl)

omit [CompleteSpace F] [InnerProductSpace ℂ F] in
/-- The Fourier integral of an integrable `g` with `∫ (1 + ‖ξ‖²)^s ‖𝓕g(ξ)‖² dξ < ∞` lies in
`L²((1 + ‖ξ‖²)^s dξ)`. -/
theorem memLp_hsMeasure_fourier [NormedSpace ℂ F] {g : E → F} (hg : Integrable g)
    (h : ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * ‖𝓕 g ξ‖ₑ ^ 2 < ⊤) :
    MemLp (𝓕 g) 2 (hsMeasure E s) :=
  (memLp_hsMeasure_iff (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (by simp only [innerₗ_apply_apply]; fun_prop) hg).aestronglyMeasurable).2 h

/-- **Integrable functions in `H^s`**: an integrable function `g` with
`∫ (1 + ‖ξ‖²)^s ‖𝓕g(ξ)‖² dξ < ∞` lies in `H^s`. -/
theorem memSobolev_of_integrable {g : E → F} (hg : Integrable g)
    (h : ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * ‖𝓕 g ξ‖ₑ ^ 2 < ⊤) :
    MemSobolev s 2 ((memLp_one_iff_integrable.2 hg).toLp g : 𝓢'(E, F)) :=
  memSobolev_of_fourier_apply_eq_integral (memLp_hsMeasure_fourier hg h) (fourier_toLp_one_apply hg)

/-- In the situation of `memSobolev_of_integrable`, `fourierRep` is the Fourier integral `𝓕g`. -/
theorem coeFn_fourierRep_ofMemSobolev_of_integrable {g : E → F} (hg : Integrable g)
    (h : ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * ‖𝓕 g ξ‖ₑ ^ 2 < ⊤) :
    (fourierRep (ofMemSobolev (memSobolev_of_integrable hg h)) : E → F) =ᵐ[volume] 𝓕 g :=
  coeFn_fourierRep_ofMemSobolev_of_fourier_eq (memLp_hsMeasure_fourier hg h)
    (fourier_toLp_one_apply hg)

/-- In the situation of `memSobolev_of_integrable`,
`‖g‖²_{H^s} = ∫ (1 + ‖ξ‖²)^s ‖𝓕g(ξ)‖² dξ`. -/
theorem enorm_sq_ofMemSobolev_of_integrable {g : E → F} (hg : Integrable g)
    (h : ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * ‖𝓕 g ξ‖ₑ ^ 2 < ⊤) :
    ‖ofMemSobolev (memSobolev_of_integrable hg h)‖ₑ ^ 2 =
      ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * ‖𝓕 g ξ‖ₑ ^ 2 :=
  enorm_sq_eq_lintegral_of_ae_eq _ (coeFn_fourierRep_ofMemSobolev_of_integrable hg h)

end FourierChar

end BesselPotentialSpace

/-- **`H^s` as a space of `L²` functions**: an `L²` function `u` lies in `H^s` iff
`∫ (1 + ‖ξ‖²)^s ‖𝓕u(ξ)‖² dξ < ∞`. -/
theorem memSobolev_two_iff_lintegral_lt_top {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] {s : ℝ} (u : Lp F 2 (volume : Measure E)) :
    MemSobolev s 2 (u : 𝓢'(E, F)) ↔
      ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) *
        ‖(𝓕 u : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2 < ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← BesselPotentialSpace.enorm_sq_ofMemSobolev_lp h]
    exact ENNReal.pow_lt_top eNorm_lt_top
  · refine memSobolev_of_fourier_apply_eq_integral
      ((memLp_hsMeasure_iff (Lp.aestronglyMeasurable _)).2 h) fun φ ↦ ?_
    rw [Lp.fourier_toTemperedDistribution_eq, Lp.toTemperedDistribution_apply]

end PDEResLib

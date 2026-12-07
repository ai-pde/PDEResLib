import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.ViscousWeakForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Energy.Viscosity
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Multipliers.Basic
import PDEResearchLib.Toolkit.HarmonicAnalysis.Multipliers.FourierMultiplierAdjoint

/-! # Velocity forms for transport and viscosity in the projected problem -/

open MeasureTheory PDEResLib FourierMultiplierL2
open scoped NNReal ENNReal InnerProductSpace SchwartzMap LineDeriv Laplacian

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The weighted velocity Bessel potential space `WeightedBesselPotentialSpace V ℂ`. -/
local notation "H" => WeightedBesselPotentialSpace V ℂ
/-- The complex Bessel potential space on velocity space. -/
local notation "U" => BesselPotentialSpace V ℂ
/-- The space of square-integrable functions `Lp ℂ 2 (volume : Measure V)`. -/
local notation "L" => Lp ℂ 2 (volume : Measure V)

/-- The norm of `v i` is bounded above by the velocity bracket of `v`. -/
private theorem norm_coord_le_bracket (i : Fin 3) (v : V) : ‖v i‖ ≤ bracket v := by
  have h : ‖v i‖ ≤ ‖v‖ := PiLp.norm_apply_le v i
  exact h.trans (norm_le_bracket _)

/-- The real velocity-coordinate multiplier with the weights from the two
arguments removed. -/
def dividedVelocityCoordinate {r : ℝ} (hr : 1 ≤ r) (i : Fin 3) : BoundedSymbol V where
  m := fun v => (v i / bracket v ^ r : ℝ)
  measurable := Complex.continuous_ofReal.measurable.comp
    ((PiLp.continuous_apply 2 _ i).measurable.div
      (continuous_bracket.rpow_const (fun v => Or.inl (bracket_pos v).ne')).measurable)
  bound := 1
  norm_le := fun v => by
    rw [Complex.norm_real, norm_div, Real.norm_of_nonneg (Real.rpow_nonneg (bracket_pos v).le r)]
    apply (div_le_iff₀ (Real.rpow_pos_of_pos (bracket_pos v) _)).2
    rw [one_mul]
    exact (norm_coord_le_bracket i v).trans
      (by simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (one_le_bracket v) hr)

/-- Weighted order-zero realization of a viscous velocity coefficient. -/
def viscousVelocityL2 (p : ℝ) : H 1 p 2 →L[ℂ] L :=
  ((BesselPotentialSpace.besselLpₗᵢ V ℂ 0 2).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (BesselPotentialSpace.inclusion ℂ (show (0 : ℝ) ≤ 1 by norm_num))).comp
    ((WeightedBesselPotentialSpace.toBesselₗᵢ V ℂ 1 p 2).toContinuousLinearEquiv
      |>.toContinuousLinearMap)

/-- `viscousVelocityL2 p (WeightedBesselPotentialSpace.ofSchwartz φ)` equals
`(SchwartzMap.smulLeftCLM ℂ (bracketWeight p) φ).toLp 2`. -/
theorem viscousVelocityL2_ofSchwartz (p : ℝ) (φ : 𝓢(V, ℂ)) :
    viscousVelocityL2 p (WeightedBesselPotentialSpace.ofSchwartz φ) =
      (SchwartzMap.smulLeftCLM ℂ (bracketWeight p) φ).toLp 2 := by
  apply injective_lp_toTemperedDistribution
  change (BesselPotentialSpace.besselLp
    (BesselPotentialSpace.inclusion ℂ (show (0 : ℝ) ≤ 1 by norm_num)
      (WeightedBesselPotentialSpace.toBessel
        (WeightedBesselPotentialSpace.ofSchwartz φ : H 1 p 2))) : 𝓢'(V, ℂ)) = _
  rw [← BesselPotentialSpace.toDistribution_eq_besselLp_of_zero,
    BesselPotentialSpace.toDistribution_inclusion, WeightedBesselPotentialSpace.toBessel_ofSchwartz,
    BesselPotentialSpace.toDistribution_ofSchwartz]
  exact (Lp.toTemperedDistribution_toLp_eq _).symm

/-- Real bilinear pairing built from two complex velocity maps. -/
def realVelocityPairing {u : ℝ} (A B : H 1 u 2 →L[ℂ] L) :
    H 1 u 2 →L[ℝ] StrongDual ℝ (H 1 u 2) :=
  ((ContinuousLinearMap.compL ℝ (H 1 u 2) L ℝ).flip (B.restrictScalars ℝ)).comp
    ((innerSL ℝ).comp (A.restrictScalars ℝ))

/-- `realVelocityPairing A B f h` equals `(⟪A f, B h⟫_ℂ).re`. -/
theorem realVelocityPairing_apply {u : ℝ} (A B : H 1 u 2 →L[ℂ] L) (f h : H 1 u 2) :
    realVelocityPairing A B f h = (⟪A f, B h⟫_ℂ).re := by
  change ⟪A f, B h⟫_ℝ = (⟪A f, B h⟫_ℂ).re
  rw [L2.inner_def, L2.inner_def]
  have h := L2.integrable_inner (𝕜 := ℂ) (A f) (B h)
  exact integral_re h

/-- The form of one coordinate of transport after a spatial Fourier
projection. The two factors use the viscous velocity weight p. -/
def projectedTransportVelocity (p : ℝ) {r : ℝ} (hr : 1 ≤ 2 * r) (i : Fin 3) (n : ℤ) :
    H 1 p 2 →L[ℝ] StrongDual ℝ (H 1 p 2) :=
  let E := viscousVelocityL2 p
  realVelocityPairing E
    (((2 * Real.pi : ℂ) * Complex.I * (n : ℂ)) •
      ((mulL2CLM (dividedVelocityCoordinate hr i)).comp E))

/-- The projected transport operator contributes zero to the real energy. -/
theorem projectedTransportVelocity_diag (p : ℝ) {r : ℝ} (hr : 1 ≤ 2 * r)
    (i : Fin 3) (n : ℤ) (f : H 1 p 2) :
    projectedTransportVelocity p hr i n f f = 0 := by
  let u := viscousVelocityL2 p f
  let W := dividedVelocityCoordinate hr i
  have hW : mulL2 W.conjSymbol u = mulL2 W u := by
    apply Lp.ext
    filter_upwards [coeFn_mulL2 W.conjSymbol u, coeFn_mulL2 W u] with v hv hv'
    rw [hv, hv', BoundedSymbol.conjSymbol_m]
    simp [W, dividedVelocityCoordinate]
  have hh : ⟪mulL2 W u, u⟫_ℂ = ⟪u, mulL2 W u⟫_ℂ := by
    rw [inner_mulL2_left, hW]
  have he : (⟪u, mulL2 W u⟫_ℂ).im = 0 := by
    have h := congrArg Complex.im ((inner_conj_symm (𝕜 := ℂ) (mulL2 W u) u).trans hh)
    rw [Complex.conj_im] at h
    linarith
  unfold projectedTransportVelocity
  rw [realVelocityPairing_apply]
  change (⟪u, (((2 : ℂ) * (Real.pi : ℂ) * Complex.I * (n : ℂ)) • mulL2 W u)⟫_ℂ).re = 0
  rw [inner_smul_right]
  simp [Complex.mul_re, Complex.mul_im, he]

/-- The velocity derivative of the reweighted coefficient as an L² map. -/
def viscousVelocityDerivative (p : ℝ) (i : Fin 3) : H 1 p 2 →L[ℂ] L :=
  let D : U 1 2 →L[ℂ] U (1 - 1) 2 := BesselPotentialSpace.lineDerivCLM ℂ
    (EuclideanSpace.single i 1 : V)
  let I : U (1 - 1) 2 →L[ℂ] U 0 2 := BesselPotentialSpace.inclusion ℂ (by norm_num)
  let J := (WeightedBesselPotentialSpace.toBesselₗᵢ V ℂ 1 p 2).toContinuousLinearEquiv
  (BesselPotentialSpace.besselLpₗᵢ V ℂ 0 2).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (I.comp (D.comp J.toContinuousLinearMap))

/-- `viscousVelocityDerivative p i (WeightedBesselPotentialSpace.ofSchwartz φ)` equals
`(∂_{(EuclideanSpace.single i 1 : V)} (SchwartzMap.smulLeftCLM ℂ (bracketWeight p) φ)).toLp 2`. -/
theorem viscousVelocityDerivative_ofSchwartz (p : ℝ) (i : Fin 3) (φ : 𝓢(V, ℂ)) :
    viscousVelocityDerivative p i (WeightedBesselPotentialSpace.ofSchwartz φ) =
      (∂_{(EuclideanSpace.single i 1 : V)}
        (SchwartzMap.smulLeftCLM ℂ (bracketWeight p) φ)).toLp 2 := by
  apply injective_lp_toTemperedDistribution
  unfold viscousVelocityDerivative
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, BesselPotentialSpace.besselLpₗᵢ_apply,
    WeightedBesselPotentialSpace.toBesselₗᵢ_apply]
  rw [← BesselPotentialSpace.toDistribution_eq_besselLp_of_zero,
    BesselPotentialSpace.toDistribution_inclusion, BesselPotentialSpace.toDistribution_lineDerivCLM,
    WeightedBesselPotentialSpace.toBessel_ofSchwartz,
    BesselPotentialSpace.toDistribution_ofSchwartz]
  change ∂_{(EuclideanSpace.single i 1 : V)}
    (SchwartzMap.toTemperedDistributionCLM V ℂ volume
      (SchwartzMap.smulLeftCLM ℂ (bracketWeight p) φ)) = Lp.toTemperedDistribution _
  rw [TemperedDistribution.lineDerivOp_toTemperedDistributionCLM_eq,
    Lp.toTemperedDistribution_toLp_eq]


/-- `fderiv ℝ (fun x : V => bracket x ^ p) v (EuclideanSpace.single i 1)` equals `(p * (v i /
bracket v ^ 2)) * bracket v ^ p`. -/
private theorem derivative_bracket_weight_coordinate (p : ℝ) (i : Fin 3) (v : V) :
    fderiv ℝ (fun x : V => bracket x ^ p) v (EuclideanSpace.single i 1) =
      (p * (v i / bracket v ^ 2)) * bracket v ^ p := by
  rw [fderiv_bracket_rpow, EuclideanSpace.inner_single_right, Real.rpow_sub (bracket_pos v),
    Real.rpow_one]
  simp only [starRingEnd_apply, star_trivial]
  ring

/-- Product rule for the velocity weight on Schwartz functions. -/
theorem lineDeriv_weightedSchwartz_coordinate (p : ℝ) (i : Fin 3) (φ : 𝓢(V, ℂ)) (v : V) :
    (∂_{EuclideanSpace.single i (1 : ℝ)}
        (SchwartzMap.smulLeftCLM ℂ (bracketWeight p) φ)) v =
      (p * (v i / bracket v ^ 2) : ℝ) *
        (SchwartzMap.smulLeftCLM ℂ (bracketWeight p) φ) v +
        (bracket v ^ p : ℝ) * (∂_{EuclideanSpace.single i (1 : ℝ)} φ) v := by
  have hW : DifferentiableAt ℝ (fun x : V => bracket x ^ p) v :=
    (contDiff_bracket_rpow p).differentiable (by simp) |>.differentiableAt
  have he : ((SchwartzMap.smulLeftCLM ℂ (bracketWeight p) φ : 𝓢(V, ℂ)) : V → ℂ) =
      fun x => (bracket x ^ p : ℝ) • φ x := by
    funext x
    rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_bracketWeight p)]
    rw [bracketWeight_eq, Complex.real_smul, smul_eq_mul]
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.lineDerivOp_apply_eq_fderiv,
    he, fderiv_fun_smul hW (φ.differentiable v)]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, Complex.real_smul, derivative_bracket_weight_coordinate,
    Complex.ofReal_mul]
  ring

/-- The velocity multiplier arising from differentiation of the bracket weight in one coordinate.
-/
private def viscosityWeightDerivative (p : ℝ) (i : Fin 3) : H 1 p 2 →L[ℂ] L :=
  (p : ℂ) • (mulL2CLM
    (dividedVelocityCoordinate (show (1 : ℝ) ≤ 2 by norm_num) i)).comp (viscousVelocityL2 p)

/-- The integrated-by-parts form for one viscous velocity coefficient.
The opposite signs of the weight derivative come from the trial
factor and the weighted test factor. -/
def projectedViscosityVelocity (p lam : ℝ) : H 1 p 2 →L[ℝ] StrongDual ℝ (H 1 p 2) :=
  let E := viscousVelocityL2 p
  lam • realVelocityPairing E E + ∑ i : Fin 3,
    let D := viscousVelocityDerivative p i
    let C := viscosityWeightDerivative p i
    realVelocityPairing (D - C) (D + C)

/-- Complex Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℂ)
/-- Local notation for `(SchwartzMap.smulLeftCLM ℂ (E := V) (bracketWeight p))`. -/
local notation "W[" p "]" => (SchwartzMap.smulLeftCLM ℂ (E := V) (bracketWeight p))
/-- The unit vector in the indicated coordinate direction. -/
local notation "e" i => (EuclideanSpace.single i (1 : ℝ) : V)

/-- The underlying function of `viscousVelocityL2 p (WeightedBesselPotentialSpace.ofSchwartz φ)`
agrees with the map `fun v => (bracket v ^ p : ℝ) * φ v` almost everywhere with respect to
`volume`. -/
private theorem ae_viscousVelocityL2_core (p : ℝ) (φ : S) :
    ⇑(viscousVelocityL2 p (WeightedBesselPotentialSpace.ofSchwartz φ)) =ᵐ[volume]
      fun v => (bracket v ^ p : ℝ) * φ v := by
  rw [viscousVelocityL2_ofSchwartz]
  filter_upwards [(W[p] φ).coeFn_toLp 2 (μ := volume)] with v hv
  change ((W[p] φ).toLp 2) v = ((bracket v ^ p : ℝ) : ℂ) * φ v
  rw [hv, smulLeftCLM_bracketWeight_apply, Complex.real_smul]

/-- The underlying function of `viscosityWeightDerivative p i
(WeightedBesselPotentialSpace.ofSchwartz φ)` agrees with the map `fun v => (p * (v i / bracket v ^
2) : ℝ) * W[p] φ v` almost everywhere with respect to `volume`. -/
private theorem ae_viscosityWeightDerivative_core (p : ℝ) (i : Fin 3) (φ : S) :
    ⇑(viscosityWeightDerivative p i (WeightedBesselPotentialSpace.ofSchwartz φ)) =ᵐ[volume]
      fun v => (p * (v i / bracket v ^ 2) : ℝ) * W[p] φ v := by
  let m := dividedVelocityCoordinate (show (1 : ℝ) ≤ 2 by norm_num) i
  let u := viscousVelocityL2 p (WeightedBesselPotentialSpace.ofSchwartz φ)
  change ⇑((p : ℂ) • mulL2 m u) =ᵐ[volume] _
  have hu : u = (W[p] φ).toLp 2 := viscousVelocityL2_ofSchwartz p φ
  have hφ : ⇑u =ᵐ[volume] W[p] φ := by
    rw [hu]
    exact (W[p] φ).coeFn_toLp 2 (μ := volume)
  filter_upwards [Lp.coeFn_smul (p : ℂ) (mulL2 m u), coeFn_mulL2 m u, hφ] with v hv hm hφ
  rw [hv, Pi.smul_apply, hm, hφ, smul_eq_mul, Complex.ofReal_mul, mul_assoc]
  change (p : ℂ) * (((v i / bracket v ^ (2 : ℝ) : ℝ) : ℂ) * W[p] φ v) = _
  rw [Real.rpow_two]

/-- The underlying function of `(viscousVelocityDerivative p i - viscosityWeightDerivative p i)
(WeightedBesselPotentialSpace.ofSchwartz φ)` agrees with the map `fun v => (bracket v ^ p : ℝ) *
(∂_{e i} φ) v` almost everywhere with respect to `volume`. -/
private theorem ae_viscosityTrial_core (p : ℝ) (i : Fin 3) (φ : S) :
    ⇑((viscousVelocityDerivative p i - viscosityWeightDerivative p i)
      (WeightedBesselPotentialSpace.ofSchwartz φ)) =ᵐ[volume]
      fun v => (bracket v ^ p : ℝ) * (∂_{e i} φ) v := by
  let x : H 1 p 2 := WeightedBesselPotentialSpace.ofSchwartz φ
  let D := viscousVelocityDerivative p i
  let C := viscosityWeightDerivative p i
  change ⇑(D x - C x) =ᵐ[volume] _
  have hD : D x = (∂_{e i} (W[p] φ)).toLp 2 := viscousVelocityDerivative_ofSchwartz p i φ
  rw [hD]
  filter_upwards [Lp.coeFn_sub ((∂_{e i} (W[p] φ)).toLp 2) (C x),
    (∂_{e i} (W[p] φ)).coeFn_toLp 2, ae_viscosityWeightDerivative_core p i φ]
    with v hv hd hc
  rw [hv, Pi.sub_apply, hd, hc, lineDeriv_weightedSchwartz_coordinate]
  ring

/-- The underlying function of `(viscousVelocityDerivative p i + viscosityWeightDerivative p i)
(WeightedBesselPotentialSpace.ofSchwartz φ)` agrees with the map `fun v => (bracket v ^ (-p) : ℝ)
* (∂_{e i} (W[2 * p] φ)) v` almost everywhere with respect to `volume`. -/
private theorem ae_viscosityTest_core (p : ℝ) (i : Fin 3) (φ : S) :
    ⇑((viscousVelocityDerivative p i + viscosityWeightDerivative p i)
      (WeightedBesselPotentialSpace.ofSchwartz φ)) =ᵐ[volume]
      fun v => (bracket v ^ (-p) : ℝ) * (∂_{e i} (W[2 * p] φ)) v := by
  let x : H 1 p 2 := WeightedBesselPotentialSpace.ofSchwartz φ
  let D := viscousVelocityDerivative p i
  let C := viscosityWeightDerivative p i
  change ⇑(D x + C x) =ᵐ[volume] _
  have hD : D x = (∂_{e i} (W[p] φ)).toLp 2 := viscousVelocityDerivative_ofSchwartz p i φ
  rw [hD]
  filter_upwards [Lp.coeFn_add ((∂_{e i} (W[p] φ)).toLp 2) (C x),
    (∂_{e i} (W[p] φ)).coeFn_toLp 2, ae_viscosityWeightDerivative_core p i φ]
    with v hv hd hc
  have hweight : bracket v ^ (-p) * bracket v ^ (2 * p) = bracket v ^ p := by
    rw [← Real.rpow_add (bracket_pos v), show -p + 2 * p = p by ring]
  rw [hv, Pi.add_apply, hd, hc, lineDeriv_weightedSchwartz_coordinate,
    lineDeriv_weightedSchwartz_coordinate]
  simp only [smulLeftCLM_bracketWeight_apply, Complex.real_smul,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hW : ((bracket v ^ (-p) : ℝ) : ℂ) * ((bracket v ^ (2 * p) : ℝ) : ℂ) =
      ((bracket v ^ p : ℝ) : ℂ) := by exact_mod_cast hweight
  linear_combination -(((2 : ℂ) * (p : ℂ)) * ((v i / bracket v ^ 2 : ℝ) : ℂ) * φ v +
    (∂_{e i} φ) v) * hW

/-- If `∀ᵐ v ∂volume, (starRingEnd ℂ) (B h v) * A f v = q v`, then `realVelocityPairing A B f h`
equals `(∫ v, q v).re`. -/
private theorem realVelocityPairing_integral {p : ℝ} (A B : H 1 p 2 →L[ℂ] L)
    (f h : H 1 p 2) {q : V → ℂ}
    (hq : ∀ᵐ v ∂volume, (starRingEnd ℂ) (B h v) * A f v = q v) :
    realVelocityPairing A B f h = (∫ v, q v).re := by
  rw [realVelocityPairing_apply]
  calc
    _ = (⟪B h, A f⟫_ℂ).re := by
      have he := congrArg Complex.re (inner_conj_symm (𝕜 := ℂ) (B h) (A f))
      simpa only [Complex.star_def, Complex.conj_re] using he
    _ = (∫ v, q v).re := by
      rw [L2.inner_def]
      exact congrArg Complex.re (integral_congr_ae
        (hq.mono fun v hv => by simpa only [RCLike.inner_apply, mul_comm] using hv))

/-- The continuous viscosity form agrees with the tested differential
operator on the Schwartz core. -/
theorem projectedViscosityVelocity_schwartz (p lam : ℝ) (φ ψ : S) :
    let z := SchwartzMap.conjCLM (W[2 * p] ψ)
    projectedViscosityVelocity p lam (WeightedBesselPotentialSpace.ofSchwartz φ)
        (WeightedBesselPotentialSpace.ofSchwartz ψ) =
      (∫ v, φ v * (((lam : ℂ) • z - Δ z : S) v)).re := by
  intro z
  let x : H 1 p 2 := WeightedBesselPotentialSpace.ofSchwartz φ
  let y : H 1 p 2 := WeightedBesselPotentialSpace.ofSchwartz ψ
  let E := viscousVelocityL2 p
  let D := viscousVelocityDerivative p
  let C := viscosityWeightDerivative p
  have hz (v : V) : z v =
      ((bracket v ^ p : ℝ) : ℂ) * ((bracket v ^ p : ℝ) : ℂ) * (starRingEnd ℂ) (ψ v) := by
    have h : bracket v ^ (2 * p) = bracket v ^ p * bracket v ^ p := by
      rw [← Real.rpow_add (bracket_pos v), two_mul]
    simp only [z, SchwartzMap.conjCLM_apply, smulLeftCLM_bracketWeight_apply, Complex.real_smul,
      map_mul, Complex.conj_ofReal, h, Complex.ofReal_mul]
  have h0 : realVelocityPairing E E x y = (∫ v, φ v * z v).re := by
    apply realVelocityPairing_integral
    filter_upwards [ae_viscousVelocityL2_core p φ, ae_viscousVelocityL2_core p ψ]
      with v hv hw
    change (starRingEnd ℂ) ((viscousVelocityL2 p y) v) * (viscousVelocityL2 p x) v = _
    rw [hv, hw, map_mul, Complex.conj_ofReal, hz]
    ring
  have hD (i : Fin 3) : realVelocityPairing (D i - C i) (D i + C i) x y =
      (∫ v, (∂_{e i} φ) v * (∂_{e i} z) v).re := by
    apply realVelocityPairing_integral
    filter_upwards [ae_viscosityTrial_core p i φ, ae_viscosityTest_core p i ψ]
      with v hv hw
    simp only [D, C, x, y, hv, hw, map_mul, Complex.conj_ofReal, z,
      SchwartzMap.lineDerivOp_conjCLM, SchwartzMap.conjCLM_apply]
    have hr : bracket v ^ (-p) * bracket v ^ p = 1 := by
      rw [← Real.rpow_add (bracket_pos v), neg_add_cancel, Real.rpow_zero]
    have hr' : ((bracket v ^ (-p) : ℝ) : ℂ) * ((bracket v ^ p : ℝ) : ℂ) = 1 := by
      exact_mod_cast hr
    rw [mul_right_comm, ← mul_assoc, hr', one_mul, mul_comm]
  let prod := ContinuousLinearMap.mul ℂ ℂ
  have hi (f h : S) : Integrable (fun v => f v * h v) :=
    (SchwartzMap.pairing prod f h).integrable
  have hL : (∫ v, φ v * (Δ z : S) v) =
      ∑ i : Fin 3, ∫ v, φ v * (∂_{e i} (∂_{e i} z)) v := by
    rw [SchwartzMap.laplacian_eq_sum (EuclideanSpace.basisFun (Fin 3) ℝ)]
    simp_rw [EuclideanSpace.basisFun_apply, sum_apply, Finset.mul_sum]
    exact integral_finsetSum _ fun i _ => hi φ (∂_{e i} (∂_{e i} z))
  have hI (i : Fin 3) :
      (∫ v, (∂_{e i} φ) v * (∂_{e i} z) v) =
        -(∫ v, φ v * (∂_{e i} (∂_{e i} z)) v) := by
    rw [SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left φ (∂_{e i} z) (e i), neg_neg]
  change lam * realVelocityPairing E E x y +
    (∑ i : Fin 3, realVelocityPairing (D i - C i) (D i + C i) x y) = _
  simp only [h0, hD, hI, Complex.neg_re]
  simp only [sub_apply, smul_apply, smul_eq_mul, mul_sub]
  have hmass : Integrable (fun v => φ v * ((lam : ℂ) * z v)) := hi φ ((lam : ℂ) • z)
  rw [integral_sub hmass (hi φ (Δ z))]
  simp_rw [← mul_left_comm (a := (lam : ℂ)), integral_const_mul, hL, Complex.sub_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.re_sum, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- If `1 + p ^ 2 ≤ lam`, then the squared norm of `f` is bounded above by
`projectedViscosityVelocity p lam f f`. -/
theorem projectedViscosityVelocity_le {p lam : ℝ} (hlam : 1 + p ^ 2 ≤ lam)
    (f : H 1 p 2) : ‖f‖ ^ 2 ≤ projectedViscosityVelocity p lam f f := by
  have hclosed : IsClosed {f : H 1 p 2 |
      ‖f‖ ^ 2 ≤ projectedViscosityVelocity p lam f f} :=
    isClosed_le (continuous_norm.pow 2)
      ((projectedViscosityVelocity p lam).continuous.clm_apply continuous_id)
  refine (WeightedBesselPotentialSpace.denseRange_ofSchwartz (by norm_num)).induction_on
    f hclosed fun φ => ?_
  rw [projectedViscosityVelocity_schwartz]
  let z := SchwartzMap.conjCLM (W[2 * p] φ)
  have hz : z = W[2 * p] (SchwartzMap.conjCLM φ) := by
    ext v
    simp only [z, SchwartzMap.conjCLM_apply, smulLeftCLM_bracketWeight_apply, Complex.real_smul,
      map_mul, Complex.conj_ofReal]
  have hp : z = W[6 * (0 : ℝ)] (W[2 * p] (SchwartzMap.conjCLM φ)) := by
    rw [hz]
    ext v
    simp only [smulLeftCLM_bracketWeight_apply, mul_zero, Complex.real_smul,
      Real.rpow_zero, Complex.ofReal_one, one_mul]
  change _ ≤ (∫ v, φ v * (((lam : ℂ) • z - Δ z : S) v)).re
  rw [hp, ← viscosityTest]
  simpa only [WeightedBesselPotentialSpace.norm_def,
    WeightedBesselPotentialSpace.toBessel_ofSchwartz, mul_zero, add_zero] using
    norm_sq_weighted_bessel_one_le_viscosityTest 0 p lam φ
      (by simpa only [mul_zero, add_zero] using hlam)

/-- The viscosity form acts on one Fourier coefficient by the same
weighted test as the viscous weak equation. -/
theorem projectedViscosityVelocity_eq_test {p m w lam : ℝ} (hp : p = w + 3 * m)
    (f : H 1 p 2) (ψ : S) :
    projectedViscosityVelocity p lam f (WeightedBesselPotentialSpace.ofSchwartz ψ) =
      (f.toDistribution (viscosityTest m lam (W[2 * w] (SchwartzMap.conjCLM ψ)))).re := by
  let T := viscosityTest m lam (W[2 * w] (SchwartzMap.conjCLM ψ))
  let z := SchwartzMap.conjCLM (W[2 * p] ψ)
  have hz : z = W[6 * m] (W[2 * w] (SchwartzMap.conjCLM ψ)) := by
    ext v
    simp only [z, SchwartzMap.conjCLM_apply, smulLeftCLM_bracketWeight_apply,
      Complex.real_smul, map_mul, Complex.conj_ofReal]
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add (bracket_pos v)]
    rw [show 2 * p = 6 * m + 2 * w by linarith]
  have hT : T = (lam : ℂ) • z - Δ z := by
    rw [hz]
    rfl
  have hc : Continuous (fun f : H 1 p 2 => (f.toDistribution T).re) :=
    Complex.continuous_re.comp ((continuous_eval_const T).comp
      WeightedBesselPotentialSpace.continuous_toDistribution)
  have hc' : Continuous (fun f : H 1 p 2 =>
      projectedViscosityVelocity p lam f (WeightedBesselPotentialSpace.ofSchwartz ψ)) :=
    (projectedViscosityVelocity p lam).continuous.clm_apply continuous_const
  refine congrFun ((WeightedBesselPotentialSpace.denseRange_ofSchwartz (by norm_num)).equalizer
    hc' hc (funext fun φ => ?_)) f
  change projectedViscosityVelocity p lam (WeightedBesselPotentialSpace.ofSchwartz φ)
      (WeightedBesselPotentialSpace.ofSchwartz ψ) =
    ((WeightedBesselPotentialSpace.ofSchwartz φ : H 1 p 2).toDistribution T).re
  rw [projectedViscosityVelocity_schwartz, WeightedBesselPotentialSpace.toDistribution_ofSchwartz,
    hT]
  exact congrArg Complex.re (integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _))

/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Λ" => (Fin 3 → ℤ)

/-- The velocity part of the periodic transport at one spatial mode. -/
def projectedTransportMode (p : ℝ) {r : ℝ} (hr : 1 ≤ 2 * r) (n : Λ) :
    H 1 p 2 →L[ℝ] StrongDual ℝ (H 1 p 2) :=
  ∑ i : Fin 3, projectedTransportVelocity p hr i (n i)

/-- If `1 ≤ 2 * r`, then `projectedTransportMode p hr n u u` vanishes. -/
theorem projectedTransportMode_diag (p : ℝ) {r : ℝ} (hr : 1 ≤ 2 * r) (n : Λ) (u : H 1 p 2) :
    projectedTransportMode p hr n u u = 0 := by
  simp only [projectedTransportMode, sum_apply, projectedTransportVelocity_diag,
    Finset.sum_const_zero]

/-- The projected transport form agrees with the weak transport test
when the test coefficient is Schwartz. -/
theorem projectedTransportMode_eq_test {p r w : ℝ} (hp : p = w + r) (hr : 1 ≤ 2 * r)
    (n : Λ) (u : H 1 p 2) (ψ : S) :
    projectedTransportMode p hr n u (WeightedBesselPotentialSpace.ofSchwartz ψ) =
      (u.toDistribution (transportTest n (W[2 * w] (SchwartzMap.conjCLM ψ)))).re := by
  let v : H 1 p 2 := WeightedBesselPotentialSpace.ofSchwartz ψ
  let z := W[2 * w] (SchwartzMap.conjCLM ψ)
  let c (i : Fin 3) : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (n i : ℂ)
  let T (i : Fin 3) := (-c i) • FourierSchwartz.coordMul i 0 z
  let Tₛ := transportTest n z
  have hT : Tₛ = ∑ i : Fin 3, T i := by
    unfold Tₛ transportTest
    refine Finset.sum_congr rfl fun i _ => ?_
    have hc : -c i = -2 * (Real.pi : ℂ) * Complex.I * (n i : ℂ) := by unfold c; ring
    change (_ : ℂ) • FourierSchwartz.coordMul i 0 z = (-c i) • _
    rw [hc]
  have hc : Continuous (fun f : H 1 p 2 => (f.toDistribution Tₛ).re) :=
    Complex.continuous_re.comp ((continuous_eval_const Tₛ).comp
      WeightedBesselPotentialSpace.continuous_toDistribution)
  have hc' : Continuous (fun f : H 1 p 2 => projectedTransportMode p hr n f v) :=
    (projectedTransportMode p hr n).continuous.clm_apply continuous_const
  refine congrFun ((WeightedBesselPotentialSpace.denseRange_ofSchwartz (by norm_num)).equalizer
    hc' hc (funext fun φ => ?_)) u
  let f : H 1 p 2 := WeightedBesselPotentialSpace.ofSchwartz φ
  have ht (i : Fin 3) : projectedTransportVelocity p hr i (n i) f v =
      (∫ x, φ x * T i x).re := by
    let A := viscousVelocityL2 p
    let m := dividedVelocityCoordinate hr i
    let B := (c i) • (mulL2CLM m).comp A
    have hb : ⇑(B v) =ᵐ[volume] fun x =>
        c i * ((x i / bracket x ^ (2 * r) : ℝ) : ℂ) *
          (((bracket x ^ p : ℝ) : ℂ) * ψ x) := by
      filter_upwards [Lp.coeFn_smul (c i) (mulL2 m (A v)), coeFn_mulL2 m (A v),
        ae_viscousVelocityL2_core p ψ] with x h₁ h₂ h₃
      change (c i • mulL2 m (A v)) x = _
      rw [h₁, Pi.smul_apply, h₂, h₃, smul_eq_mul]
      simp only [c, m, dividedVelocityCoordinate, mul_assoc]
    exact realVelocityPairing_integral A B f v (by
      filter_upwards [ae_viscousVelocityL2_core p φ, hb] with x hφ hψ
      rw [hψ, hφ]
      have hW : bracket x ^ p * bracket x ^ p / bracket x ^ (2 * r) =
          bracket x ^ (2 * w) := by
        rw [← Real.rpow_add (bracket_pos x), ← Real.rpow_sub (bracket_pos x)]
        congr 1
        linarith
      have hW' : ((bracket x ^ p : ℝ) : ℂ) * ((bracket x ^ p : ℝ) : ℂ) /
          ((bracket x ^ (2 * r) : ℝ) : ℂ) = ((bracket x ^ (2 * w) : ℝ) : ℂ) := by
        exact_mod_cast hW
      have hci : (starRingEnd ℂ) (c i) = -c i := by
        simp only [c, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast]
        ring
      simp only [T, z, smul_apply, smul_eq_mul, FourierSchwartz.coordMul_apply,
        PiLp.zero_apply, sub_zero, smulLeftCLM_bracketWeight_apply, Complex.real_smul,
        SchwartzMap.conjCLM_apply, map_mul, map_div₀, Complex.conj_ofReal, hci, Complex.ofReal_div]
      rw [← hW']
      ring)
  change projectedTransportMode p hr n f v = (f.toDistribution Tₛ).re
  rw [hT, WeightedBesselPotentialSpace.toDistribution_ofSchwartz, map_sum, Complex.re_sum]
  simp only [projectedTransportMode, sum_apply, ht]
  refine Finset.sum_congr rfl fun i _ => congrArg Complex.re ?_
  exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

end KineticTheory.Boltzmann.AMSY

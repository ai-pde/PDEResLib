import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.YSpace

/-! # The real structure of the weighted phase spaces

Complex conjugation of velocity distributions is a conjugate-linear isometric involution on
the weighted velocity spaces (`weightedConjugation`), on `PhaseL2` (`phaseConjugation`) and on
`WeightedJet` (`WeightedJet.conjugation`). Its fixed points are exactly the real elements, and
it reflects the spatial Fourier coefficients:
`phaseFourierCoeff s w n (phaseConjugation s w u) =
  weightedConjugation (Vel 3) s w 2 (phaseFourierCoeff s w (-n) u)`.

Consequently:
* an operator acting mode by mode through a conjugation-symmetric family of velocity maps
  (`IsConjSymmetricFamily`: `A (-n) (conj x) = conj (A n x)`) commutes with the conjugation and
  preserves reality (`WeightedJet.conjugation_commute`, `WeightedJet.IsReal.map`); the Fourier
  projection onto a symmetric finite set of modes is an instance;
* the complex inner product of two real elements is real (`WeightedJet.inner_eq_ofReal_re`).
-/

open MeasureTheory PDEResLib
open scoped ENNReal NNReal SchwartzMap ComplexConjugate InnerProductSpace PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-! ### Conjugate-linear involutions -/

section Abstract

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- A complex-linear map sending fixed points of a conjugate-linear involution `J` to fixed
points of a conjugate-linear map `J'` intertwines the two conjugations. The proof splits
`v` into the real parts `v + J v` and `I (J v - v)`. -/
theorem intertwine_of_map_fixed (J : V →ₛₗ[starRingEnd ℂ] V) (J' : W →ₛₗ[starRingEnd ℂ] W)
    (hJ : ∀ v, J (J v) = v) (T : V →ₗ[ℂ] W) (hT : ∀ v, J v = v → J' (T v) = T v) (v : V) :
    J' (T v) = T (J v) := by
  set a := v + J v
  set b := Complex.I • (J v - v)
  have ha : J a = a := by simp only [a, map_add, hJ, add_comm]
  have hb : J b = b := by
    simp only [b, map_smulₛₗ, map_sub, hJ, Complex.conj_I, neg_smul, ← smul_neg, neg_sub]
  have hv : (2 : ℂ) • v = a + Complex.I • b := by
    simp only [a, b, smul_smul, Complex.I_mul_I, neg_one_smul, neg_sub, two_smul]
    abel
  have hJv : (2 : ℂ) • J v = a - Complex.I • b := by
    simp only [a, b, smul_smul, Complex.I_mul_I, neg_one_smul, neg_sub, two_smul]
    abel
  apply smul_right_injective W (two_ne_zero : (2 : ℂ) ≠ 0)
  have h2 : (starRingEnd ℂ) 2 = 2 := map_ofNat _ 2
  change (2 : ℂ) • J' (T v) = (2 : ℂ) • T (J v)
  calc (2 : ℂ) • J' (T v) = J' (T ((2 : ℂ) • v)) := by rw [map_smul, map_smulₛₗ, h2]
    _ = J' (T a) + J' (Complex.I • T b) := by rw [hv, map_add, map_smul, map_add]
    _ = T a - Complex.I • T b := by
      rw [map_smulₛₗ, hT a ha, hT b hb, Complex.conj_I, neg_smul, sub_eq_add_neg]
    _ = (2 : ℂ) • T (J v) := by rw [← map_smul, ← map_sub, ← hJv, map_smul]

end Abstract

/-! ### Conjugation of tempered distributions -/

section Tempered

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- Complex conjugation of tempered distributions: `(conj u) φ = conj (u (conj φ))`. -/
def temperedConjugation : 𝓢'(D, ℂ) →SL[starRingEnd ℂ] 𝓢'(D, ℂ) :=
  (PointwiseConvergenceCLM.postcomp 𝓢(D, ℂ) (starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap).comp
    (PointwiseConvergenceCLM.precomp ℂ (SchwartzMap.conjCLM : 𝓢(D, ℂ) →SL[starRingEnd ℂ] _))

/-- Evaluation of the conjugate distribution on a test. -/
theorem temperedConjugation_apply (u : 𝓢'(D, ℂ)) (φ : 𝓢(D, ℂ)) :
    temperedConjugation u φ = conj (u (SchwartzMap.conjCLM φ)) :=
  rfl

/-- The conjugation is conjugate-linear. -/
theorem temperedConjugation_smul (c : ℂ) (u : 𝓢'(D, ℂ)) :
    temperedConjugation (c • u) = conj c • temperedConjugation u :=
  map_smulₛₗ temperedConjugation c u

/-- The conjugation is an involution. -/
@[simp]
theorem temperedConjugation_temperedConjugation (u : 𝓢'(D, ℂ)) :
    temperedConjugation (temperedConjugation u) = u := by
  ext φ
  simp only [temperedConjugation_apply, SchwartzMap.conjCLM_conjCLM, RCLike.conj_conj]

/-- The fixed points of the conjugation are exactly the real distributions. -/
theorem temperedConjugation_eq_self_iff {u : 𝓢'(D, ℂ)} :
    temperedConjugation u = u ↔ u.IsReal := by
  refine ⟨fun h φ => ?_, fun h => ?_⟩
  · have hφ := congrArg (fun T : 𝓢'(D, ℂ) => conj (T φ)) h
    simpa only [temperedConjugation_apply, RCLike.conj_conj] using hφ
  · ext φ
    rw [temperedConjugation_apply, h, RCLike.conj_conj]

/-- A complex-linear operator on tempered distributions that preserves reality commutes
with conjugation. -/
theorem temperedConjugation_map_of_isReal {D' : Type*} [NormedAddCommGroup D'] [NormedSpace ℝ D']
    (T : 𝓢'(D, ℂ) →ₗ[ℂ] 𝓢'(D', ℂ)) (hT : ∀ u, u.IsReal → (T u).IsReal) (u : 𝓢'(D, ℂ)) :
    temperedConjugation (T u) = T (temperedConjugation u) :=
  intertwine_of_map_fixed temperedConjugation.toLinearMap temperedConjugation.toLinearMap
    temperedConjugation_temperedConjugation T
    (fun v hv => temperedConjugation_eq_self_iff.2 (hT v (temperedConjugation_eq_self_iff.1 hv))) u

/-- Multiplication by a real function of temperate growth commutes with conjugation. -/
theorem temperedConjugation_smulLeftCLM {g : D → ℂ} (hg : g.HasTemperateGrowth)
    (hreal : ∀ x, conj (g x) = g x) (u : 𝓢'(D, ℂ)) :
    temperedConjugation (TemperedDistribution.smulLeftCLM ℂ g u) =
      TemperedDistribution.smulLeftCLM ℂ g (temperedConjugation u) := by
  ext φ
  have h : SchwartzMap.conjCLM (SchwartzMap.smulLeftCLM ℂ g φ) =
      SchwartzMap.smulLeftCLM ℂ g (SchwartzMap.conjCLM φ) := by
    ext x
    simp only [SchwartzMap.conjCLM_apply, SchwartzMap.smulLeftCLM_apply_apply hg, smul_eq_mul,
      map_mul, hreal]
  simp only [temperedConjugation_apply, TemperedDistribution.smulLeftCLM_apply_apply, h]

end Tempered

section Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Bessel potentials commute with conjugation. -/
theorem temperedConjugation_besselPotential (r : ℝ) (u : 𝓢'(E, ℂ)) :
    temperedConjugation (TemperedDistribution.besselPotential E ℂ r u) =
      TemperedDistribution.besselPotential E ℂ r (temperedConjugation u) :=
  temperedConjugation_map_of_isReal (TemperedDistribution.besselPotential E ℂ r).toLinearMap
    (fun _ hv => hv.besselPotential r) u

/-- The conjugate of an `Lᵖ` distribution is the distribution of the pointwise conjugate. -/
theorem temperedConjugation_lp {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : Lp ℂ p (volume : Measure E)) :
    temperedConjugation (f : 𝓢'(E, ℂ)) = ((star f : Lp ℂ p (volume : Measure E)) : 𝓢'(E, ℂ)) := by
  ext φ
  rw [temperedConjugation_apply, Lp.toTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply, ← integral_conj]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_star f] with x hx
  rw [hx, Pi.star_apply, SchwartzMap.conjCLM_apply, smul_eq_mul, smul_eq_mul, map_mul,
    RCLike.conj_conj, Complex.star_def]

/-- The conjugate of a Schwartz distribution is the distribution of the conjugate function. -/
theorem temperedConjugation_schwartz (φ : 𝓢(E, ℂ)) :
    temperedConjugation (φ : 𝓢'(E, ℂ)) = (SchwartzMap.conjCLM φ : 𝓢'(E, ℂ)) := by
  ext ψ
  rw [temperedConjugation_apply, SchwartzMap.coe_apply, SchwartzMap.coe_apply, ← integral_conj]
  congr 1 with x
  rw [SchwartzMap.conjCLM_apply, SchwartzMap.conjCLM_apply, smul_eq_mul, smul_eq_mul, map_mul,
    RCLike.conj_conj]

/-- The norm of `star f` equals the norm of `f`. -/
private theorem norm_star_lp {p : ℝ≥0∞} (f : Lp ℂ p (volume : Measure E)) : ‖star f‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  apply eLpNorm_congr_norm_ae
  filter_upwards [Lp.coeFn_star f] with x hx
  rw [hx, Pi.star_apply, norm_star]

/-! ### Conjugation on weighted Bessel potential spaces -/

variable {m ℓ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `TemperedDistribution.smulLeftCLM ℂ (bracketWeight ℓ) (temperedConjugation u)` equals
`temperedConjugation (TemperedDistribution.smulLeftCLM ℂ (bracketWeight ℓ) u)`. -/
private theorem toBessel_temperedConjugation {u : 𝓢'(E, ℂ)} :
    TemperedDistribution.smulLeftCLM ℂ (bracketWeight ℓ) (temperedConjugation u) =
      temperedConjugation (TemperedDistribution.smulLeftCLM ℂ (bracketWeight ℓ) u) :=
  (temperedConjugation_smulLeftCLM (hasTemperateGrowth_bracketWeight ℓ)
    (fun v => by rw [bracketWeight_eq, Complex.conj_ofReal]) u).symm

/-- Tempered conjugation preserves weighted Sobolev membership at the same order, weight, and
exponent. -/
private theorem memWeightedSobolev_temperedConjugation {u : 𝓢'(E, ℂ)}
    (hu : MemWeightedSobolev m ℓ p u) : MemWeightedSobolev m ℓ p (temperedConjugation u) := by
  obtain ⟨g, hg⟩ := hu
  refine ⟨star g, ?_⟩
  rw [toBessel_temperedConjugation, ← temperedConjugation_besselPotential, hg,
    temperedConjugation_lp]

variable (E m ℓ p) in
/-- Complex conjugation on a weighted Bessel potential space, acting on the underlying
distribution: a conjugate-linear isometric involution. -/
def weightedConjugation :
    WeightedBesselPotentialSpace E ℂ m ℓ p ≃ₗᵢ⋆[ℂ] WeightedBesselPotentialSpace E ℂ m ℓ p where
  toFun u := WeightedBesselPotentialSpace.ofMemWeightedSobolev
    (memWeightedSobolev_temperedConjugation u.memWeightedSobolev)
  invFun u := WeightedBesselPotentialSpace.ofMemWeightedSobolev
    (memWeightedSobolev_temperedConjugation u.memWeightedSobolev)
  map_add' u v := by
    ext1
    simp only [WeightedBesselPotentialSpace.toDistribution_ofMemWeightedSobolev,
      WeightedBesselPotentialSpace.toDistribution_add, map_add]
  map_smul' c u := by
    ext1
    simp only [WeightedBesselPotentialSpace.toDistribution_ofMemWeightedSobolev,
      WeightedBesselPotentialSpace.toDistribution_smul, map_smulₛₗ]
  left_inv u := by
    ext1
    simp only [WeightedBesselPotentialSpace.toDistribution_ofMemWeightedSobolev,
      temperedConjugation_temperedConjugation]
  right_inv u := by
    ext1
    simp only [WeightedBesselPotentialSpace.toDistribution_ofMemWeightedSobolev,
      temperedConjugation_temperedConjugation]
  norm_map' u := by
    let v : WeightedBesselPotentialSpace E ℂ m ℓ p :=
      WeightedBesselPotentialSpace.ofMemWeightedSobolev
        (memWeightedSobolev_temperedConjugation u.memWeightedSobolev)
    have h : BesselPotentialSpace.besselLp v.toBessel =
        star (BesselPotentialSpace.besselLp u.toBessel) := by
      rw [BesselPotentialSpace.besselLp_eq_iff, ← temperedConjugation_lp,
        ← BesselPotentialSpace.besselPotential_toDistribution,
        WeightedBesselPotentialSpace.toDistribution_toBessel,
        WeightedBesselPotentialSpace.toDistribution_toBessel,
        temperedConjugation_besselPotential, ← toBessel_temperedConjugation]
      rfl
    change ‖v‖ = ‖u‖
    rw [WeightedBesselPotentialSpace.norm_eq_norm_besselLp,
      WeightedBesselPotentialSpace.norm_eq_norm_besselLp, h, norm_star_lp]

/-- The weighted conjugation conjugates the underlying distribution. -/
@[simp]
theorem toDistribution_weightedConjugation (u : WeightedBesselPotentialSpace E ℂ m ℓ p) :
    (weightedConjugation E m ℓ p u).toDistribution = temperedConjugation u.toDistribution :=
  rfl

/-- Pairing the conjugate with a test conjugates the pairing with the conjugate test. -/
theorem toDistribution_weightedConjugation_apply (u : WeightedBesselPotentialSpace E ℂ m ℓ p)
    (φ : 𝓢(E, ℂ)) :
    (weightedConjugation E m ℓ p u).toDistribution φ =
      conj (u.toDistribution (SchwartzMap.conjCLM φ)) :=
  rfl

/-- The weighted conjugation is an involution. -/
@[simp]
theorem weightedConjugation_weightedConjugation (u : WeightedBesselPotentialSpace E ℂ m ℓ p) :
    weightedConjugation E m ℓ p (weightedConjugation E m ℓ p u) = u :=
  (weightedConjugation E m ℓ p).left_inv u

/-- The fixed points of the weighted conjugation are the real distributions. -/
theorem weightedConjugation_eq_self_iff {u : WeightedBesselPotentialSpace E ℂ m ℓ p} :
    weightedConjugation E m ℓ p u = u ↔ u.toDistribution.IsReal := by
  rw [← temperedConjugation_eq_self_iff, ← toDistribution_weightedConjugation]
  exact WeightedBesselPotentialSpace.toDistribution_injective.eq_iff.symm

/-- The conjugate of a Schwartz element is the element of the conjugate Schwartz function. -/
theorem weightedConjugation_ofSchwartz (φ : 𝓢(E, ℂ)) :
    weightedConjugation E m ℓ p (WeightedBesselPotentialSpace.ofSchwartz φ) =
      WeightedBesselPotentialSpace.ofSchwartz (SchwartzMap.conjCLM φ) := by
  ext1
  rw [toDistribution_weightedConjugation, WeightedBesselPotentialSpace.toDistribution_ofSchwartz,
    WeightedBesselPotentialSpace.toDistribution_ofSchwartz, temperedConjugation_schwartz]

end Euclidean

/-! ### Conjugation on `PhaseL2` -/

section Phase

variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Pointwise application of a conjugate-linear isometric equivalence on `L²`. -/
private def lpConjugation (μ : Measure X) (e : H ≃ₗᵢ⋆[ℂ] H) : Lp H 2 μ ≃ₗᵢ⋆[ℂ] Lp H 2 μ where
  toFun := (e.toContinuousLinearEquiv : H →SL[starRingEnd ℂ] H).compLpL 2 μ
  invFun := (e.symm.toContinuousLinearEquiv : H →SL[starRingEnd ℂ] H).compLpL 2 μ
  map_add' := map_add _
  map_smul' := map_smulₛₗ _
  left_inv u := by
    apply Lp.ext
    filter_upwards [ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := μ)
      (e.symm.toContinuousLinearEquiv : H →SL[starRingEnd ℂ] H)
      ((e.toContinuousLinearEquiv : H →SL[starRingEnd ℂ] H).compLpL 2 μ u),
      ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := μ)
      (e.toContinuousLinearEquiv : H →SL[starRingEnd ℂ] H) u] with x h₁ h₂
    rw [h₁, h₂]
    exact e.symm_apply_apply (u x)
  right_inv u := by
    apply Lp.ext
    filter_upwards [ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := μ)
      (e.toContinuousLinearEquiv : H →SL[starRingEnd ℂ] H)
      ((e.symm.toContinuousLinearEquiv : H →SL[starRingEnd ℂ] H).compLpL 2 μ u),
      ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := μ)
      (e.symm.toContinuousLinearEquiv : H →SL[starRingEnd ℂ] H) u] with x h₁ h₂
    rw [h₁, h₂]
    exact e.apply_symm_apply (u x)
  norm_map' u := by
    change ‖(e.toContinuousLinearEquiv : H →SL[starRingEnd ℂ] H).compLpL 2 μ u‖ = ‖u‖
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    apply eLpNorm_congr_norm_ae
    filter_upwards [ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := μ)
      (e.toContinuousLinearEquiv : H →SL[starRingEnd ℂ] H) u] with x hx
    rw [hx]
    exact e.norm_map (u x)

/-- The underlying function of `lpConjugation μ e u` agrees with the map `fun x => e (u x)` almost
everywhere with respect to `μ`. -/
private theorem coeFn_lpConjugation (μ : Measure X) (e : H ≃ₗᵢ⋆[ℂ] H) (u : Lp H 2 μ) :
    ⇑(lpConjugation μ e u) =ᵐ[μ] fun x => e (u x) :=
  ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := μ)
    (e.toContinuousLinearEquiv : H →SL[starRingEnd ℂ] H) u

variable (s w : ℝ)

/-- Conjugation of the velocity distribution at almost every point of the torus. -/
def phaseConjugation : PhaseL2 s w ≃ₗᵢ⋆[ℂ] PhaseL2 s w :=
  lpConjugation volume (weightedConjugation (Vel 3) s w 2)

variable {s w}

/-- The phase conjugation acts pointwise almost everywhere on the torus. -/
theorem coeFn_phaseConjugation (u : PhaseL2 s w) :
    ⇑(phaseConjugation s w u) =ᵐ[volume] fun x => weightedConjugation (Vel 3) s w 2 (u x) :=
  coeFn_lpConjugation _ _ u

/-- The phase conjugation is an involution. -/
@[simp]
theorem phaseConjugation_phaseConjugation (u : PhaseL2 s w) :
    phaseConjugation s w (phaseConjugation s w u) = u := by
  apply Lp.ext
  filter_upwards [coeFn_phaseConjugation (phaseConjugation s w u), coeFn_phaseConjugation u]
    with x h₁ h₂
  rw [h₁, h₂, weightedConjugation_weightedConjugation]

/-- The fixed points of the phase conjugation are the fields whose velocity distributions
are real almost everywhere. -/
theorem phaseConjugation_eq_self_iff {u : PhaseL2 s w} :
    phaseConjugation s w u = u ↔ ∀ᵐ x : Position ∂volume, (u x).toDistribution.IsReal := by
  constructor
  · intro h
    have h' : ⇑(phaseConjugation s w u) =ᵐ[volume] ⇑u := by rw [h]
    filter_upwards [coeFn_phaseConjugation u, h'] with x h₁ h₂
    exact weightedConjugation_eq_self_iff.1 (h₁.symm.trans h₂)
  · intro hu
    apply Lp.ext
    filter_upwards [coeFn_phaseConjugation u, hu] with x h₁ h₂
    rw [h₁]
    exact weightedConjugation_eq_self_iff.2 h₂

/-- `(fun x : Position => UnitAddTorus.mFourier n x • u x)` is integrable. -/
private theorem integrable_mFourier_smul (u : PhaseL2 s w) (n : Fin 3 → ℤ) :
    Integrable (fun x : Position => UnitAddTorus.mFourier n x • u x) := by
  have hi := (Lp.memLp u).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  refine hi.norm.mono' ((UnitAddTorus.mFourier n).continuous.aestronglyMeasurable.smul
    hi.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  have h := ContinuousMap.norm_coe_le_norm (UnitAddTorus.mFourier n) x
  rw [UnitAddTorus.mFourier_norm] at h
  exact (norm_smul _ _).trans_le (mul_le_of_le_one_left (norm_nonneg _) h)

/-- A conjugate-linear continuous map, viewed as a real-linear one. -/
private def realLinearOfConj {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (e : H ≃ₗᵢ⋆[ℂ] H) : H →L[ℝ] H where
  toFun := e
  map_add' := map_add e
  map_smul' r x := by
    rw [RingHom.id_apply, ← Complex.coe_smul, ← Complex.coe_smul, map_smulₛₗ,
      Complex.conj_ofReal]
  cont := e.continuous

/-- The conjugation reflects the spatial Fourier coefficients. -/
theorem phaseFourierCoeff_phaseConjugation (n : Fin 3 → ℤ) (u : PhaseL2 s w) :
    phaseFourierCoeff s w n (phaseConjugation s w u) =
      weightedConjugation (Vel 3) s w 2 (phaseFourierCoeff s w (-n) u) := by
  rw [phaseFourierCoeff_eq, phaseFourierCoeff_eq]
  unfold UnitAddTorus.mFourierCoeff
  let R := realLinearOfConj (weightedConjugation (Vel 3) s w 2)
  change _ = R _
  rw [← R.integral_comp_comm (by simpa only [neg_neg] using integrable_mFourier_smul u n)]
  apply integral_congr_ae
  filter_upwards [coeFn_phaseConjugation u] with x hx
  change _ = weightedConjugation (Vel 3) s w 2 _
  rw [hx, map_smulₛₗ, neg_neg, UnitAddTorus.mFourier_neg]

end Phase

/-! ### Conjugation on `WeightedJet` -/

section Weighted

variable {s : ℝ} {m₀ : ℝ≥0} {k : ℝ}

/- Instance search through the subspace of `PiLp` of `L²` spaces is slow; the files
defining `WeightedJet` use the same bound. -/
set_option synthInstance.maxHeartbeats 150000

/-- `a.symbol (-n)` equals the complex conjugate of `a.symbol n`. -/
private theorem symbol_neg (a : SpatialDerivative) (n : Fin 3 → ℤ) :
    a.symbol (-n) = conj (a.symbol n) := by
  rcases a with _ | (i | ij) <;>
    simp only [SpatialDerivative.symbol, map_one, map_mul, map_ofNat, Complex.conj_ofReal,
      Complex.conj_I, map_intCast, Pi.neg_apply, Int.cast_neg] <;> ring

/-- The derivative relation between two phase components survives the conjugation. -/
private theorem toDistribution_phaseFourierCoeff_phaseConjugation {w z : ℝ}
    {u : PhaseL2 s w} {v : PhaseL2 s z} (a : SpatialDerivative)
    (h : ∀ n, (phaseFourierCoeff s w n u).toDistribution =
      a.symbol n • (phaseFourierCoeff s z n v).toDistribution) (n : Fin 3 → ℤ) :
    (phaseFourierCoeff s w n (phaseConjugation s w u)).toDistribution =
      a.symbol n • (phaseFourierCoeff s z n (phaseConjugation s z v)).toDistribution := by
  rw [phaseFourierCoeff_phaseConjugation, phaseFourierCoeff_phaseConjugation,
    toDistribution_weightedConjugation, toDistribution_weightedConjugation, h,
    temperedConjugation_smul, symbol_neg, RCLike.conj_conj]

/-- `(WithLp.toLp 2 (fun a => phaseConjugation s (derivativeWeight m₀ k a) (f.component a)) :
PhaseJet s m₀ k)` belongs to `weightedJetSubmodule s m₀ k`. -/
private theorem conjugation_mem (f : WeightedJet s m₀ k) :
    (WithLp.toLp 2 (fun a => phaseConjugation s (derivativeWeight m₀ k a) (f.component a)) :
      PhaseJet s m₀ k) ∈ weightedJetSubmodule s m₀ k := by
  apply (Submodule.mem_iInf _).mpr
  intro a
  apply (Submodule.mem_iInf _).mpr
  intro n
  apply sub_eq_zero.mpr
  change WeightedBesselPotentialSpace.inclusionWeight ℂ (commonWeight_le m₀ k a)
      (phaseFourierCoeff s _ n (phaseConjugation s _ (f.component a))) =
    a.symbol n • WeightedBesselPotentialSpace.inclusionWeight ℂ (commonWeight_le m₀ k none)
      (phaseFourierCoeff s _ n (phaseConjugation s _ (f.component none)))
  apply WeightedBesselPotentialSpace.toDistribution_injective
  rw [WeightedBesselPotentialSpace.toDistribution_smul,
    WeightedBesselPotentialSpace.toDistribution_inclusionWeight,
    WeightedBesselPotentialSpace.toDistribution_inclusionWeight]
  exact toDistribution_phaseFourierCoeff_phaseConjugation a
    (f.toDistribution_phaseFourierCoeff_component a) n

/-- Complex conjugation of a weighted jet in each component. -/
private def conjugationFun (f : WeightedJet s m₀ k) : WeightedJet s m₀ k :=
  ⟨_, conjugation_mem f⟩

/-- `(conjugationFun f).component a` equals `phaseConjugation s _ (f.component a)`. -/
private theorem component_conjugationFun (f : WeightedJet s m₀ k) (a : SpatialDerivative) :
    (conjugationFun f).component a = phaseConjugation s _ (f.component a) :=
  rfl

set_option maxHeartbeats 800000 in
/-- `conjugationFun` preserves addition. -/
private theorem conjugationFun_add (f g : WeightedJet s m₀ k) :
    conjugationFun (f + g) = conjugationFun f + conjugationFun g := by
  apply WeightedJet.component_none_injective
  have h₁ := (WeightedJet.component (s := s) (m₀ := m₀) (k := k) none).map_add
    (conjugationFun f) (conjugationFun g)
  have h₂ := (WeightedJet.component (s := s) (m₀ := m₀) (k := k) none).map_add f g
  rw [h₁, component_conjugationFun, component_conjugationFun, component_conjugationFun, h₂]
  exact (phaseConjugation s (derivativeWeight m₀ k none)).map_add _ _

set_option maxHeartbeats 800000 in
/-- `conjugationFun` preserves scalar multiplication. -/
private theorem conjugationFun_smul (c : ℂ) (f : WeightedJet s m₀ k) :
    conjugationFun (c • f) = conj c • conjugationFun f := by
  apply WeightedJet.component_none_injective
  have h₁ := (WeightedJet.component (s := s) (m₀ := m₀) (k := k) none).map_smul
    (conj c) (conjugationFun f)
  have h₂ := (WeightedJet.component (s := s) (m₀ := m₀) (k := k) none).map_smul c f
  rw [h₁, component_conjugationFun, component_conjugationFun, h₂]
  exact (phaseConjugation s (derivativeWeight m₀ k none)).map_smulₛₗ _ _

/-- `conjugationFun` is an involution. -/
private theorem conjugationFun_conjugationFun (f : WeightedJet s m₀ k) :
    conjugationFun (conjugationFun f) = f := by
  apply WeightedJet.component_none_injective
  rw [component_conjugationFun, component_conjugationFun, phaseConjugation_phaseConjugation]

/-- The norm of `conjugationFun f` equals the norm of `f`. -/
private theorem norm_conjugationFun (f : WeightedJet s m₀ k) : ‖conjugationFun f‖ = ‖f‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [WeightedJet.norm_sq_eq, WeightedJet.norm_sq_eq]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [component_conjugationFun, LinearIsometryEquiv.norm_map]

variable (s m₀ k) in
/-- Conjugation of a weighted field: every spatial derivative has its velocity distribution
conjugated. A conjugate-linear isometric involution. -/
def WeightedJet.conjugation : WeightedJet s m₀ k ≃ₗᵢ⋆[ℂ] WeightedJet s m₀ k where
  toFun := conjugationFun
  invFun := conjugationFun
  map_add' := conjugationFun_add
  map_smul' := conjugationFun_smul
  left_inv := conjugationFun_conjugationFun
  right_inv := conjugationFun_conjugationFun
  norm_map' := norm_conjugationFun

/-- Each spatial derivative of the conjugate is the conjugate of the derivative. -/
@[simp]
theorem WeightedJet.component_conjugation (f : WeightedJet s m₀ k) (a : SpatialDerivative) :
    (WeightedJet.conjugation s m₀ k f).component a =
      phaseConjugation s (derivativeWeight m₀ k a) (f.component a) :=
  rfl

/-- The conjugation of weighted fields is an involution. -/
@[simp]
theorem WeightedJet.conjugation_conjugation (f : WeightedJet s m₀ k) :
    WeightedJet.conjugation s m₀ k (WeightedJet.conjugation s m₀ k f) = f :=
  (WeightedJet.conjugation s m₀ k).left_inv f

/-- The fixed points of the conjugation are exactly the real fields. -/
theorem WeightedJet.conjugation_eq_self_iff {f : WeightedJet s m₀ k} :
    WeightedJet.conjugation s m₀ k f = f ↔ f.IsReal := by
  refine ⟨fun h a => ?_, fun h => ?_⟩
  · rw [← phaseConjugation_eq_self_iff, ← WeightedJet.component_conjugation, h]
  · apply WeightedJet.component_none_injective
    rw [WeightedJet.component_conjugation, phaseConjugation_eq_self_iff.2 (h none)]

/-- A field plus its conjugate is real. -/
theorem WeightedJet.isReal_add_conjugation (f : WeightedJet s m₀ k) :
    (f + WeightedJet.conjugation s m₀ k f).IsReal := by
  rw [← WeightedJet.conjugation_eq_self_iff, map_add, WeightedJet.conjugation_conjugation,
    add_comm]

/-- The Fourier coefficients of a real field are conjugate under reflection of the frequency. -/
theorem WeightedJet.phaseFourierCoeff_neg_of_isReal {f : WeightedJet s m₀ k} (hf : f.IsReal)
    (a : SpatialDerivative) (n : Fin 3 → ℤ) :
    phaseFourierCoeff s (derivativeWeight m₀ k a) (-n) (f.component a) =
      weightedConjugation (Vel 3) s (derivativeWeight m₀ k a) 2
        (phaseFourierCoeff s (derivativeWeight m₀ k a) n (f.component a)) := by
  conv_lhs => rw [← WeightedJet.conjugation_eq_self_iff.2 hf]
  rw [WeightedJet.component_conjugation, phaseFourierCoeff_phaseConjugation, neg_neg]

/-- The conjugate of a single mode is the reflected mode with conjugated coefficient. -/
theorem WeightedJet.conjugation_singleSpatialMode (n : Fin 3 → ℤ)
    (u : WeightedBesselPotentialSpace (Vel 3) ℂ s (derivativeWeight m₀ k none) 2) :
    WeightedJet.conjugation s m₀ k (WeightedJet.singleSpatialMode n u) =
      WeightedJet.singleSpatialMode (-n) (weightedConjugation (Vel 3) s _ 2 u) := by
  apply WeightedJet.component_none_injective
  apply phaseFourierCoeff_injective s (derivativeWeight m₀ k none)
  funext j
  simp only [WeightedJet.component_conjugation, phaseFourierCoeff_phaseConjugation,
    WeightedJet.phaseFourierCoeff_singleSpatialMode, neg_eq_iff_eq_neg]
  split_ifs <;> simp

end Weighted

/-! ### Conjugation-symmetric families of velocity maps -/

section Family

variable {ι X Y Z : Type*} [InvolutiveNeg ι]

/-- A frequency-indexed family of maps `A n : X → Y` is conjugation symmetric for the
conjugations `σ` on `X` and `τ` on `Y` if `A (-n) (σ x) = τ (A n x)`: reflecting the frequency
and conjugating the input conjugates the output. -/
def IsConjSymmetricFamily (σ : X → X) (τ : Y → Y) (A : ι → X → Y) : Prop :=
  ∀ n x, A (-n) (σ x) = τ (A n x)

namespace IsConjSymmetricFamily

variable {σ : X → X} {ρ : Y → Y} {τ : Z → Z}

/-- A frequency-independent map commuting with the conjugations. -/
theorem const {B : X → Y} (h : ∀ x, B (σ x) = ρ (B x)) :
    IsConjSymmetricFamily (ι := ι) σ ρ fun _ => B :=
  fun _ x => h x

/-- The identity family. -/
theorem id : IsConjSymmetricFamily (ι := ι) σ σ fun _ x => x :=
  fun _ _ => rfl

/-- Composition of conjugation-symmetric families. -/
theorem comp {A : ι → Y → Z} {B : ι → X → Y} (hA : IsConjSymmetricFamily ρ τ A)
    (hB : IsConjSymmetricFamily σ ρ B) :
    IsConjSymmetricFamily σ τ fun n x => A n (B n x) :=
  fun n x => by dsimp only; rw [hB, hA]

variable [AddCommGroup Y] [Module ℂ Y] {G : Type*} [FunLike G Y Y]
  [SemilinearMapClass G (starRingEnd ℂ) Y Y] {J : G}

/-- Sum of two conjugation-symmetric families. -/
theorem add {A B : ι → X → Y} (hA : IsConjSymmetricFamily σ J A)
    (hB : IsConjSymmetricFamily σ J B) :
    IsConjSymmetricFamily σ J fun n x => A n x + B n x :=
  fun n x => by dsimp only; rw [hA, hB, map_add]

/-- Difference of two conjugation-symmetric families. -/
theorem sub {A B : ι → X → Y} (hA : IsConjSymmetricFamily σ J A)
    (hB : IsConjSymmetricFamily σ J B) :
    IsConjSymmetricFamily σ J fun n x => A n x - B n x :=
  fun n x => by dsimp only; rw [hA, hB, map_sub]

/-- Finite sum of conjugation-symmetric families. -/
theorem sum {κ : Type*} (S : Finset κ) {A : κ → ι → X → Y}
    (hA : ∀ i ∈ S, IsConjSymmetricFamily σ J (A i)) :
    IsConjSymmetricFamily σ J fun n x => ∑ i ∈ S, A i n x :=
  fun n x => by dsimp only; rw [map_sum]; exact Finset.sum_congr rfl fun i hi => hA i hi n x

/-- Multiplication by a Hermitian symbol, `c (-n) = conj (c n)`. -/
theorem smul {c : ι → ℂ} (hc : ∀ n, c (-n) = conj (c n)) {A : ι → X → Y}
    (hA : IsConjSymmetricFamily σ J A) :
    IsConjSymmetricFamily σ J fun n x => c n • A n x :=
  fun n x => by dsimp only; rw [hA, hc, map_smulₛₗ]

end IsConjSymmetricFamily

end Family

/-! ### Mode-wise operators commute with the conjugation -/

section Commute

variable {s t k l : ℝ} {m₀ m₁ : ℝ≥0}

/- See the note in the section on `WeightedJet.conjugation`. -/
set_option synthInstance.maxHeartbeats 150000

/-- An operator between weighted spaces whose zeroth component acts on each Fourier
coefficient through a conjugation-symmetric family of velocity maps commutes with the
conjugation. -/
theorem WeightedJet.conjugation_commute {T : WeightedJet s m₀ k → WeightedJet t m₁ l}
    {A : (Fin 3 → ℤ) → WeightedBesselPotentialSpace (Vel 3) ℂ s (derivativeWeight m₀ k none) 2 →
      WeightedBesselPotentialSpace (Vel 3) ℂ t (derivativeWeight m₁ l none) 2}
    (hT : ∀ f n, phaseFourierCoeff t _ n ((T f).component none) =
      A n (phaseFourierCoeff s _ n (f.component none)))
    (hA : IsConjSymmetricFamily (weightedConjugation (Vel 3) s _ 2)
      (weightedConjugation (Vel 3) t _ 2) A) (f : WeightedJet s m₀ k) :
    T (WeightedJet.conjugation s m₀ k f) = WeightedJet.conjugation t m₁ l (T f) := by
  apply WeightedJet.component_none_injective
  apply phaseFourierCoeff_injective t (derivativeWeight m₁ l none)
  funext n
  simp only [hT, WeightedJet.component_conjugation, phaseFourierCoeff_phaseConjugation]
  simpa only [neg_neg] using hA (-n) (phaseFourierCoeff s _ (-n) (f.component none))

/-- A mode-wise operator built from a conjugation-symmetric family preserves reality. -/
theorem WeightedJet.IsReal.map {T : WeightedJet s m₀ k → WeightedJet t m₁ l}
    {A : (Fin 3 → ℤ) → WeightedBesselPotentialSpace (Vel 3) ℂ s (derivativeWeight m₀ k none) 2 →
      WeightedBesselPotentialSpace (Vel 3) ℂ t (derivativeWeight m₁ l none) 2}
    (hT : ∀ f n, phaseFourierCoeff t _ n ((T f).component none) =
      A n (phaseFourierCoeff s _ n (f.component none)))
    (hA : IsConjSymmetricFamily (weightedConjugation (Vel 3) s _ 2)
      (weightedConjugation (Vel 3) t _ 2) A) {f : WeightedJet s m₀ k} (hf : f.IsReal) :
    (T f).IsReal := by
  rw [← WeightedJet.conjugation_eq_self_iff] at hf ⊢
  rw [← WeightedJet.conjugation_commute hT hA, hf]

/-- `phaseFourierCoeff s w j (UnitAddTorus.mFourierModeLp n u)` equals `if n = j then u else 0`.
-/
private theorem phaseFourierCoeff_mFourierModeLp (s w : ℝ) (n j : Fin 3 → ℤ)
    (u : WeightedBesselPotentialSpace (Vel 3) ℂ s w 2) :
    phaseFourierCoeff s w j (UnitAddTorus.mFourierModeLp n u) = if n = j then u else 0 := by
  classical
  let L := UnitAddTorus.isHilbertSum_mFourierModeLp (d := Fin 3)
    (H := WeightedBesselPotentialSpace (Vel 3) ℂ s w 2)
  have he : UnitAddTorus.mFourierModeLp n u = L.linearIsometryEquiv.symm (lp.single 2 n u) := by
    rw [L.linearIsometryEquiv_symm_apply_single]
  rw [he]
  change L.linearIsometryEquiv (L.linearIsometryEquiv.symm (lp.single 2 n u)) j = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  by_cases h : n = j
  · subst j
    simp
  · rw [if_neg h]
    exact lp.single_apply_ne
      (E := fun _ : Fin 3 → ℤ => WeightedBesselPotentialSpace (Vel 3) ℂ s w 2) 2 n u (Ne.symm h)

/-- The Fourier coefficients of the projection onto finitely many modes. -/
theorem WeightedJet.phaseFourierCoeff_sum_spatialMode (f : WeightedJet s m₀ k)
    (S : Finset (Fin 3 → ℤ)) (a : SpatialDerivative) (j : Fin 3 → ℤ) :
    phaseFourierCoeff s (derivativeWeight m₀ k a) j ((∑ n ∈ S, f.spatialMode n).component a) =
      if j ∈ S then phaseFourierCoeff s (derivativeWeight m₀ k a) j (f.component a) else 0 := by
  have h := map_sum (M := WeightedJet s m₀ k) (N := PhaseL2 s (derivativeWeight m₀ k a))
    (WeightedJet.component (s := s) (m₀ := m₀) (k := k) a).toLinearMap.toAddMonoidHom
    (fun n => f.spatialMode n) S
  change (∑ n ∈ S, f.spatialMode n).component a = ∑ n ∈ S, (f.spatialMode n).component a at h
  rw [h, map_sum]
  change ∑ n ∈ S, phaseFourierCoeff s _ j (UnitAddTorus.mFourierModeLp n
    (phaseFourierCoeff s (derivativeWeight m₀ k a) n (f.component a))) = _
  simp only [phaseFourierCoeff_mFourierModeLp, Finset.sum_ite_eq']

/-- The Fourier projection onto a symmetric finite set of modes commutes with the
conjugation: an instance of `WeightedJet.conjugation_commute`. -/
theorem WeightedJet.conjugation_sum_spatialMode {S : Finset (Fin 3 → ℤ)}
    (hS : ∀ n ∈ S, -n ∈ S) (f : WeightedJet s m₀ k) :
    ∑ n ∈ S, (WeightedJet.conjugation s m₀ k f).spatialMode n =
      WeightedJet.conjugation s m₀ k (∑ n ∈ S, f.spatialMode n) := by
  classical
  refine WeightedJet.conjugation_commute (T := fun g => ∑ n ∈ S, g.spatialMode n)
    (A := fun n x => if n ∈ S then x else 0)
    (fun g n => WeightedJet.phaseFourierCoeff_sum_spatialMode g S none n) (fun n x => ?_) f
  by_cases hn : n ∈ S
  · simp only [hn, hS n hn, if_true]
  · have hn' : -n ∉ S := fun h => hn (by simpa only [neg_neg] using hS (-n) h)
    simp only [hn, hn', if_false, map_zero]

/-- The Fourier projection onto a symmetric finite set of modes preserves reality. -/
theorem WeightedJet.IsReal.sum_spatialMode {S : Finset (Fin 3 → ℤ)} (hS : ∀ n ∈ S, -n ∈ S)
    {f : WeightedJet s m₀ k} (hf : f.IsReal) : (∑ n ∈ S, f.spatialMode n).IsReal := by
  rw [← WeightedJet.conjugation_eq_self_iff] at hf ⊢
  rw [← WeightedJet.conjugation_sum_spatialMode hS, hf]

end Commute

/-! ### Real pairings -/

section Pairing

variable {V V' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup V']
  [InnerProductSpace ℂ V']

/- See the note in the section on `WeightedJet.conjugation`. -/

end Pairing

end KineticTheory.Boltzmann.AMSY

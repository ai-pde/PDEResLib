import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Weighted.Real

/-!
# Complex conjugation of weighted Bessel potential spaces

* `intertwine_of_map_fixed`: a complex-linear map preserving the fixed points of two
  conjugate-linear involutions intertwines them.
* `lpConjugation`, `lpConj`: the pointwise lifting to `Lᵖ(μ; H)` of a conjugate-linear isometric
  equivalence of `H`, and the pointwise conjugation of `Lᵖ(μ; ℂ)`.
* `temperedConjugation`: complex conjugation of tempered distributions, whose fixed points are
  the real distributions; it commutes with real multipliers and Bessel potentials.
* `weightedConjugation`: complex conjugation on `H^m_w(E; ℂ)` for every `p`, a conjugate-linear
  isometric involution whose fixed points are the real elements.

The real elements themselves are in `Toolkit/FunctionSpaces/Sobolev/Bessel/Weighted/Real.lean`.
-/

open Filter MeasureTheory TemperedDistribution
open scoped ComplexConjugate ENNReal SchwartzMap
noncomputable section

namespace PDEResLib

open scoped NNReal InnerProductSpace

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

/-! ### Pointwise conjugation on `Lᵖ` -/

section Lp

variable {X H H' : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup H'] [NormedSpace ℂ H'] {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure X}

variable (p μ) in
/-- Pointwise application of a conjugate-linear isometric equivalence on `Lᵖ(μ; H)`. -/
def lpConjugation (e : H ≃ₗᵢ⋆[ℂ] H) : Lp H p μ ≃ₗᵢ⋆[ℂ] Lp H p μ where
  toFun := (e.toContinuousLinearEquiv : H →SL[starRingEnd ℂ] H).compLpL p μ
  invFun := (e.symm.toContinuousLinearEquiv : H →SL[starRingEnd ℂ] H).compLpL p μ
  map_add' := map_add _
  map_smul' := map_smulₛₗ _
  left_inv u := by
    apply Lp.ext
    filter_upwards [ContinuousLinearMap.coeFn_compLpL (p := p) (μ := μ)
      (e.symm.toContinuousLinearEquiv : H →SL[starRingEnd ℂ] H)
      ((e.toContinuousLinearEquiv : H →SL[starRingEnd ℂ] H).compLpL p μ u),
      ContinuousLinearMap.coeFn_compLpL (p := p) (μ := μ)
      (e.toContinuousLinearEquiv : H →SL[starRingEnd ℂ] H) u] with x h₁ h₂
    rw [h₁, h₂]
    exact e.symm_apply_apply (u x)
  right_inv u := by
    apply Lp.ext
    filter_upwards [ContinuousLinearMap.coeFn_compLpL (p := p) (μ := μ)
      (e.toContinuousLinearEquiv : H →SL[starRingEnd ℂ] H)
      ((e.symm.toContinuousLinearEquiv : H →SL[starRingEnd ℂ] H).compLpL p μ u),
      ContinuousLinearMap.coeFn_compLpL (p := p) (μ := μ)
      (e.symm.toContinuousLinearEquiv : H →SL[starRingEnd ℂ] H) u] with x h₁ h₂
    rw [h₁, h₂]
    exact e.apply_symm_apply (u x)
  norm_map' u := by
    change ‖(e.toContinuousLinearEquiv : H →SL[starRingEnd ℂ] H).compLpL p μ u‖ = ‖u‖
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
    filter_upwards [ContinuousLinearMap.coeFn_compLpL (p := p) (μ := μ)
      (e.toContinuousLinearEquiv : H →SL[starRingEnd ℂ] H) u] with x hx
    rw [hx]
    exact e.norm_map (u x)

variable (p μ) in
/-- The `Lᵖ` conjugation acts pointwise almost everywhere. -/
theorem coeFn_lpConjugation (e : H ≃ₗᵢ⋆[ℂ] H) (u : Lp H p μ) :
    ⇑(lpConjugation p μ e u) =ᵐ[μ] fun x ↦ e (u x) :=
  ContinuousLinearMap.coeFn_compLpL (p := p) (μ := μ)
    (e.toContinuousLinearEquiv : H →SL[starRingEnd ℂ] H) u

/-- The fixed points of the `Lᵖ` conjugation are the functions fixed almost everywhere. -/
theorem lpConjugation_eq_self_iff {e : H ≃ₗᵢ⋆[ℂ] H} {u : Lp H p μ} :
    lpConjugation p μ e u = u ↔ ∀ᵐ x ∂μ, e (u x) = u x := by
  refine ⟨fun h ↦ ?_, fun h ↦ Lp.ext ?_⟩
  · have h' : ⇑(lpConjugation p μ e u) =ᵐ[μ] ⇑u := by rw [h]
    filter_upwards [coeFn_lpConjugation p μ e u, h'] with x h₁ h₂
    exact h₁.symm.trans h₂
  · filter_upwards [coeFn_lpConjugation p μ e u, h] with x h₁ h₂
    rw [h₁, h₂]

/-- The `Lᵖ` lifting of an involution is an involution. -/
theorem lpConjugation_lpConjugation {e : H ≃ₗᵢ⋆[ℂ] H} (he : ∀ x, e (e x) = x) (u : Lp H p μ) :
    lpConjugation p μ e (lpConjugation p μ e u) = u := by
  apply Lp.ext
  filter_upwards [coeFn_lpConjugation p μ e (lpConjugation p μ e u),
    coeFn_lpConjugation p μ e u] with x h₁ h₂
  rw [h₁, h₂, he]

/-- A pointwise operator intertwining two conjugations intertwines their `Lᵖ` liftings. -/
theorem compLpL_lpConjugation {e : H ≃ₗᵢ⋆[ℂ] H} {e' : H' ≃ₗᵢ⋆[ℂ] H'} (A : H →L[ℂ] H')
    (hA : ∀ x, A (e x) = e' (A x)) (u : Lp H p μ) :
    A.compLpL p μ (lpConjugation p μ e u) = lpConjugation p μ e' (A.compLpL p μ u) := by
  apply Lp.ext
  filter_upwards [A.coeFn_compLpL (p := p) (μ := μ) (lpConjugation p μ e u),
    coeFn_lpConjugation p μ e u, coeFn_lpConjugation p μ e' (A.compLpL p μ u),
    A.coeFn_compLpL (p := p) (μ := μ) u] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, hA]

variable (p μ) in
/-- Complex conjugation on `Lᵖ(μ; ℂ)`, the pointwise `conj`. -/
def lpConj : Lp ℂ p μ ≃ₗᵢ⋆[ℂ] Lp ℂ p μ :=
  lpConjugation p μ (starₗᵢ ℂ)

/-- The conjugation on `Lᵖ(μ; ℂ)` is the pointwise conjugation almost everywhere. -/
theorem coeFn_lpConj (u : Lp ℂ p μ) : ⇑(lpConj p μ u) =ᵐ[μ] fun x ↦ conj (u x) :=
  coeFn_lpConjugation p μ _ u

/-- The conjugation on `Lᵖ(μ; ℂ)` is an involution. -/
@[simp]
theorem lpConj_lpConj (u : Lp ℂ p μ) : lpConj p μ (lpConj p μ u) = u :=
  lpConjugation_lpConjugation (fun z ↦ star_star z) u

/-- The fixed points of the conjugation on `Lᵖ(μ; ℂ)` are the functions real almost
everywhere. -/
theorem lpConj_eq_self_iff {u : Lp ℂ p μ} : lpConj p μ u = u ↔ ∀ᵐ x ∂μ, (u x).im = 0 :=
  lpConjugation_eq_self_iff.trans (Filter.eventually_congr (Filter.Eventually.of_forall
    fun _ ↦ Complex.conj_eq_iff_im))

/-- The conjugation on `L²(μ; ℂ)` conjugates inner products. -/
theorem inner_lpConj (a b : Lp ℂ 2 μ) :
    ⟪lpConj 2 μ a, lpConj 2 μ b⟫_ℂ = conj ⟪a, b⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def, ← integral_conj]
  apply integral_congr_ae
  filter_upwards [coeFn_lpConj a, coeFn_lpConj b] with v ha hb
  rw [ha, hb, RCLike.inner_apply, RCLike.inner_apply, map_mul]

/-- A conjugate-linear isometric equivalence, viewed as a real-linear continuous map. -/
def conjRealCLM (e : H ≃ₗᵢ⋆[ℂ] H) : H →L[ℝ] H where
  toFun := e
  map_add' := map_add e
  map_smul' r x := by
    rw [RingHom.id_apply, ← Complex.coe_smul, ← Complex.coe_smul, map_smulₛₗ,
      Complex.conj_ofReal]
  cont := e.continuous

/-- The real-linear map of `conjRealCLM` is the conjugate-linear one. -/
@[simp]
theorem conjRealCLM_apply (e : H ≃ₗᵢ⋆[ℂ] H) (x : H) : conjRealCLM e x = e x :=
  rfl

end Lp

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

/-- The conjugation is an involution. -/
@[simp]
theorem temperedConjugation_temperedConjugation (u : 𝓢'(D, ℂ)) :
    temperedConjugation (temperedConjugation u) = u := by
  ext φ
  simp only [temperedConjugation_apply, SchwartzMap.conjCLM_conjCLM, RCLike.conj_conj]

/-- The fixed points of the conjugation are exactly the real distributions. -/
theorem temperedConjugation_eq_self_iff {u : 𝓢'(D, ℂ)} :
    temperedConjugation u = u ↔ u.IsReal := by
  refine ⟨fun h φ ↦ ?_, fun h ↦ ?_⟩
  · have hφ := congrArg (fun T : 𝓢'(D, ℂ) ↦ conj (T φ)) h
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
    (fun v hv ↦ temperedConjugation_eq_self_iff.2 (hT v (temperedConjugation_eq_self_iff.1 hv))) u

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
    (fun _ hv ↦ hv.besselPotential r) u

/-- The conjugate of an `Lᵖ` distribution is the distribution of the pointwise conjugate. -/
theorem temperedConjugation_lp {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : Lp ℂ p (volume : Measure E)) :
    temperedConjugation (f : 𝓢'(E, ℂ)) = ((lpConj p volume f : Lp ℂ p volume) : 𝓢'(E, ℂ)) := by
  ext φ
  rw [temperedConjugation_apply, Lp.toTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply, ← integral_conj]
  apply integral_congr_ae
  filter_upwards [coeFn_lpConj f] with x hx
  rw [hx, SchwartzMap.conjCLM_apply, smul_eq_mul, smul_eq_mul, map_mul, RCLike.conj_conj]

/-- The conjugate of a Schwartz distribution is the distribution of the conjugate function. -/
theorem temperedConjugation_schwartz (φ : 𝓢(E, ℂ)) :
    temperedConjugation (φ : 𝓢'(E, ℂ)) = (SchwartzMap.conjCLM φ : 𝓢'(E, ℂ)) := by
  ext ψ
  rw [temperedConjugation_apply, SchwartzMap.coe_apply, SchwartzMap.coe_apply, ← integral_conj]
  congr 1 with x
  rw [SchwartzMap.conjCLM_apply, SchwartzMap.conjCLM_apply, smul_eq_mul, smul_eq_mul, map_mul,
    RCLike.conj_conj]

/-! ### Conjugation on weighted Bessel potential spaces -/

variable {m ℓ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The bracket weight commutes with complex conjugation of tempered distributions. -/
private theorem toBessel_temperedConjugation {u : 𝓢'(E, ℂ)} :
    TemperedDistribution.smulLeftCLM ℂ (bracketWeight ℓ) (temperedConjugation u) =
      temperedConjugation (TemperedDistribution.smulLeftCLM ℂ (bracketWeight ℓ) u) :=
  (temperedConjugation_smulLeftCLM (hasTemperateGrowth_bracketWeight ℓ)
    (fun v ↦ by rw [bracketWeight_eq, Complex.conj_ofReal]) u).symm

/-- Complex conjugation preserves the weighted Sobolev spaces. -/
private theorem memWeightedSobolev_temperedConjugation {u : 𝓢'(E, ℂ)}
    (hu : MemWeightedSobolev m ℓ p u) : MemWeightedSobolev m ℓ p (temperedConjugation u) := by
  obtain ⟨g, hg⟩ := hu
  refine ⟨lpConj p volume g, ?_⟩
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
        lpConj p volume (BesselPotentialSpace.besselLp u.toBessel) := by
      rw [BesselPotentialSpace.besselLp_eq_iff, ← temperedConjugation_lp,
        ← BesselPotentialSpace.besselPotential_toDistribution,
        WeightedBesselPotentialSpace.toDistribution_toBessel,
        WeightedBesselPotentialSpace.toDistribution_toBessel,
        temperedConjugation_besselPotential, ← toBessel_temperedConjugation]
      rfl
    change ‖v‖ = ‖u‖
    rw [WeightedBesselPotentialSpace.norm_eq_norm_besselLp,
      WeightedBesselPotentialSpace.norm_eq_norm_besselLp, h, LinearIsometryEquiv.norm_map]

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

end PDEResLib

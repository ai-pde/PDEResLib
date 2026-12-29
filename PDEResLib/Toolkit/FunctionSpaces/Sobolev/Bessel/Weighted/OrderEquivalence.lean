import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Weighted.Modulation

/-!
# Equivalence of the two orders in `H^m_ℓ`

For all real `m, ℓ` and a complex Hilbert space `F`, a tempered distribution `f` lies in the
polynomially weighted Sobolev space `H^m_ℓ = {f : ⟨v⟩^ℓ f ∈ H^m}`
(`PDEResLib.WeightedBesselPotentialSpace E F m ℓ 2`, defined with the order `⟨D⟩^m (⟨v⟩^ℓ f)`) if
and only if `⟨v⟩^ℓ ⟨D⟩^m f ∈ L²`, with comparable norms:

  `c ‖⟨D⟩^m (⟨v⟩^ℓ f)‖_{L²} ≤ ‖⟨v⟩^ℓ ⟨D⟩^m f‖_{L²} ≤ C ‖⟨D⟩^m (⟨v⟩^ℓ f)‖_{L²}`,

with constants depending only on `m`, `ℓ` and `E` (not on `F`). Here `⟨D⟩^m` is Mathlib's
`TemperedDistribution.besselPotential` and `⟨v⟩^ℓ` the multiplication
`TemperedDistribution.smulLeftCLM F (bracketWeight ℓ)`.

## Main definitions

* `WeightedBesselPotentialSpace.bracketBesselLp u : L²`: the `L²` function `⟨v⟩^ℓ ⟨D⟩^m u` for
  `u ∈ H^m_ℓ` (`smulLeftCLM_besselPotential_toDistribution`).
* `WeightedBesselPotentialSpace.ofBracketBesselLp k : H^m_ℓ`: the element
  `⟨D⟩^{-m} (⟨v⟩^{-ℓ} k)` for `k ∈ L²`, the inverse of `bracketBesselLp`.

## Main results

* `WeightedBesselPotentialSpace.memWeightedSobolev_two_iff`:
  `f ∈ H^m_ℓ ↔ ⟨v⟩^ℓ ⟨D⟩^m f ∈ L²` for every `f ∈ 𝓢'`.
* `WeightedBesselPotentialSpace.exists_norm_bracketBesselLp_le` and
  `exists_norm_le_norm_bracketBesselLp`: `‖⟨v⟩^ℓ ⟨D⟩^m u‖_{L²} ≈ ‖u‖_{H^m_ℓ}`;
  `bracketBesselLpₗ`: `u ↦ ⟨v⟩^ℓ ⟨D⟩^m u` as a continuous linear equivalence `H^m_ℓ ≃L[ℂ] L²`.
* **Monotonicity in the weight**: `MemWeightedSobolev.mono_weight` (`H^m_{ℓ'} ⊂ H^m_ℓ` for
  `ℓ ≤ ℓ'`) and the bounded inclusion `WeightedBesselPotentialSpace.inclusionWeight`.

## Proof

On Schwartz functions both norms are equivalent to the phase-space norm
`‖⟨x⟩^ℓ ⟨ξ⟩^m V f‖_{L²(E × E)}` of the short-time Fourier transform with a Gaussian window
(`Sobolev/Bessel/Weighted/Modulation.lean`). The estimates extend to `H^m_ℓ` and `L²` by density
of Schwartz functions (`LinearMap.extendOfNorm`), and the extensions are identified with the
distributional operators by continuity into `𝓢'`.
-/

open MeasureTheory TemperedDistribution FourierTransform
open scoped ENNReal SchwartzMap

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-! ### Schwartz functions -/

section Schwartz

omit [InnerProductSpace ℂ F] in
/-- `⟨D⟩^m f` of a Schwartz function is the Schwartz function `𝓕⁻(⟨ξ⟩^m 𝓕f)`. -/
theorem besselPotential_coe [NormedSpace ℂ F] (m : ℝ) (f : 𝓢(E, F)) :
    besselPotential E F m (f : 𝓢'(E, F)) =
      ((SchwartzMap.fourierMultiplierCLM F (bracketWeight m) f : 𝓢(E, F)) : 𝓢'(E, F)) :=
  fourierMultiplierCLM_toTemperedDistributionCLM_eq (hasTemperateGrowth_bracketWeight m) f

/-- `‖f‖_{H^m} = ‖⟨ξ⟩^m 𝓕f‖_{L²}` for a Schwartz function. -/
theorem enorm_besselPotentialSpace_ofSchwartz (m : ℝ) (f : 𝓢(E, F)) :
    ‖(BesselPotentialSpace.ofSchwartz f : BesselPotentialSpace E F m 2)‖ₑ =
      eLpNorm (fun ξ ↦ bracket ξ ^ m • 𝓕 f ξ) 2 volume := by
  refine (ENNReal.pow_right_strictMono two_ne_zero).injective ?_
  rw [BesselPotentialSpace.enorm_sq_ofSchwartz,
    eLpNorm_bracket_smul_sq m (𝓕 f).continuous.aestronglyMeasurable]
  congr 1 with ξ
  rw [bracket_rpow_eq, show 2 * m / 2 = m by ring]

/-- `‖f‖_{H^m_ℓ} = ‖⟨ξ⟩^m 𝓕(⟨v⟩^ℓ f)‖_{L²}` for a Schwartz function. -/
theorem enorm_ofSchwartz (m ℓ : ℝ) (f : 𝓢(E, F)) :
    ‖(WeightedBesselPotentialSpace.ofSchwartz f : WeightedBesselPotentialSpace E F m ℓ 2)‖ₑ =
      eLpNorm (fun ξ ↦ bracket ξ ^ m • 𝓕 (SchwartzMap.smulLeftCLM F (bracketWeight ℓ) f) ξ) 2
        volume := by
  rw [WeightedBesselPotentialSpace.enorm_def, WeightedBesselPotentialSpace.toBessel_ofSchwartz,
    enorm_besselPotentialSpace_ofSchwartz]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℂ F]
  [CompleteSpace F] in
/-- `SchwartzMap.smulLeftCLM F (bracketWeight ℓ) g x` equals `bracket x ^ ℓ • g x`. -/
theorem smulLeftCLM_bracketWeight_apply [NormedSpace ℂ F] (ℓ : ℝ) (g : 𝓢(E, F)) (x : E) :
    SchwartzMap.smulLeftCLM F (bracketWeight ℓ) g x = bracket x ^ ℓ • g x := by
  rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_bracketWeight ℓ), bracketWeight_eq,
    Complex.coe_smul]

omit [CompleteSpace F] [InnerProductSpace ℂ F] in
/-- `‖⟨v⟩^ℓ g‖_{L²}` for a Schwartz function `g`. -/
theorem enorm_toLp_smulLeftCLM_bracketWeight [NormedSpace ℂ F] (ℓ : ℝ) (g : 𝓢(E, F)) :
    ‖(SchwartzMap.smulLeftCLM F (bracketWeight ℓ) g).toLp 2 (volume : Measure E)‖ₑ =
      eLpNorm (fun x ↦ bracket x ^ ℓ • g x) 2 volume := by
  rw [Lp.eNorm_def]
  refine eLpNorm_congr_ae ?_
  filter_upwards [SchwartzMap.coeFn_toLp (SchwartzMap.smulLeftCLM F (bracketWeight ℓ) g)
    two_ne_zero volume]
    with x hx
  rw [hx, smulLeftCLM_bracketWeight_apply]

omit [InnerProductSpace ℂ F] [CompleteSpace F] in
/-- If `C ≠ ⊤` and `‖x‖ₑ ≤ C * ‖y‖ₑ`, then the norm of `x` is bounded above by `C.toReal * ‖y‖`.
-/
theorem norm_le_toReal_mul_of_enorm_le {X Y : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Y] {x : X} {y : Y} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (h : ‖x‖ₑ ≤ C * ‖y‖ₑ) : ‖x‖ ≤ C.toReal * ‖y‖ := by
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top hC eNorm_ne_top) h
  rwa [ENNReal.toReal_mul, toReal_eNorm, toReal_eNorm] at this

end Schwartz

/-! ### The operator `u ↦ ⟨v⟩^ℓ ⟨D⟩^m u` -/

section Operator

variable (m ℓ : ℝ)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℂ F]
  [CompleteSpace F] in
/-- `SchwartzMap.smulLeftCLM F (bracketWeight ℓ) (SchwartzMap.smulLeftCLM F (bracketWeight (-ℓ))
g)` equals `g`. -/
theorem smulLeftCLM_bracketWeight_smulLeftCLM_bracketWeight_neg_schwartz [NormedSpace ℂ F]
    (ℓ : ℝ) (g : 𝓢(E, F)) :
    SchwartzMap.smulLeftCLM F (bracketWeight ℓ) (SchwartzMap.smulLeftCLM F (bracketWeight (-ℓ)) g)
      = g := by
  simpa using smulLeftCLM_bracketWeight_neg_smulLeftCLM_bracketWeight_schwartz (-ℓ) g

variable (E F) in
/-- `g ↦ ⟨v⟩^ℓ ⟨D⟩^m ⟨v⟩^{-ℓ} g` on Schwartz functions, with values in `L²`. -/
def bracketBesselSchwartz : 𝓢(E, F) →L[ℂ] Lp F 2 (volume : Measure E) :=
  SchwartzMap.toLpCLM ℂ F 2 volume ∘L SchwartzMap.smulLeftCLM F (bracketWeight ℓ) ∘L
    SchwartzMap.fourierMultiplierCLM F (bracketWeight m) ∘L
      SchwartzMap.smulLeftCLM F (bracketWeight (-ℓ))

/-- The order equivalence on Schwartz functions, operator form:
`‖⟨v⟩^ℓ ⟨D⟩^m ⟨v⟩^{-ℓ} g‖_{L²} ≤ C ‖g‖_{H^m}`. -/
theorem exists_norm_bracketBesselSchwartz_le : ∃ C, ∀ g : 𝓢(E, F),
    ‖bracketBesselSchwartz E F m ℓ g‖ ≤
      C * ‖(BesselPotentialSpace.ofSchwartz g : BesselPotentialSpace E F m 2)‖ := by
  obtain ⟨C, hC, h⟩ := exists_eLpNorm_bracket_smul_fourierMultiplierCLM_le (E := E) (F := F) m ℓ
  refine ⟨C.toReal, fun g ↦ norm_le_toReal_mul_of_enorm_le hC ?_⟩
  have hf := smulLeftCLM_bracketWeight_smulLeftCLM_bracketWeight_neg_schwartz ℓ g
  simp only [bracketBesselSchwartz, ContinuousLinearMap.comp_apply, SchwartzMap.toLpCLM_apply]
  rw [enorm_toLp_smulLeftCLM_bracketWeight, enorm_besselPotentialSpace_ofSchwartz]
  conv_rhs => rw [← hf]
  exact h _

/-- The bounded extension of `g ↦ ⟨v⟩^ℓ ⟨D⟩^m ⟨v⟩^{-ℓ} g` to `H^m → L²`. -/
def bracketBesselOfBessel : BesselPotentialSpace E F m 2 →L[ℂ] Lp F 2 (volume : Measure E) :=
  BesselPotentialSpace.extendOfSchwartz m 2 (bracketBesselSchwartz E F m ℓ).toLinearMap

/-- `bracketBesselOfBessel m ℓ (BesselPotentialSpace.ofSchwartz g)` equals `bracketBesselSchwartz
E F m ℓ g`. -/
theorem bracketBesselOfBessel_ofSchwartz (g : 𝓢(E, F)) :
    bracketBesselOfBessel m ℓ (BesselPotentialSpace.ofSchwartz g) =
      bracketBesselSchwartz E F m ℓ g := by
  obtain ⟨C, hC⟩ := exists_norm_bracketBesselSchwartz_le (E := E) (F := F) m ℓ
  exact BesselPotentialSpace.extendOfSchwartz_ofSchwartz (by simp) _ hC g

/-- The extension is the distributional operator `⟨v⟩^ℓ ⟨D⟩^m ⟨v⟩^{-ℓ}`. -/
theorem coe_bracketBesselOfBessel (g : BesselPotentialSpace E F m 2) :
    (bracketBesselOfBessel m ℓ g : 𝓢'(E, F)) = smulLeftCLM F (bracketWeight ℓ)
      (besselPotential E F m (smulLeftCLM F (bracketWeight (-ℓ)) g.toDistribution)) := by
  have h := (BesselPotentialSpace.denseRange_ofSchwartz (E := E) (F := F) (s := m)
    (p := 2) (by simp)).equalizer
    (g := fun g ↦ (bracketBesselOfBessel m ℓ g : 𝓢'(E, F)))
    (h := fun g ↦ smulLeftCLM F (bracketWeight ℓ)
      (besselPotential E F m (smulLeftCLM F (bracketWeight (-ℓ)) g.toDistribution)))
    ((Lp.toTemperedDistributionCLM F volume 2).continuous.comp
      (bracketBesselOfBessel m ℓ).continuous)
    ((smulLeftCLM F (bracketWeight ℓ)).continuous.comp ((besselPotential E F m).continuous.comp
      ((smulLeftCLM F (bracketWeight (-ℓ))).continuous.comp
        BesselPotentialSpace.continuous_toDistribution)))
    (funext fun f ↦ by
      simp only [Function.comp_apply]
      rw [bracketBesselOfBessel_ofSchwartz, BesselPotentialSpace.toDistribution_ofSchwartz,
        smulLeftCLM_coe_schwartz (hasTemperateGrowth_bracketWeight _), besselPotential_coe,
        smulLeftCLM_coe_schwartz (hasTemperateGrowth_bracketWeight _)]
      simp only [bracketBesselSchwartz, ContinuousLinearMap.comp_apply,
        SchwartzMap.toLpCLM_apply]
      exact Lp.toTemperedDistribution_toLp_eq _)
  exact congrFun h g

/-- There exists `C` such that for every `g`, the norm of `bracketBesselOfBessel (E := E) (F := F)
m ℓ g` is bounded above by `C * ‖g‖`. -/
theorem exists_norm_bracketBesselOfBessel_le :
    ∃ C, ∀ g, ‖bracketBesselOfBessel (E := E) (F := F) m ℓ g‖ ≤ C * ‖g‖ := by
  obtain ⟨C, hC⟩ := exists_norm_bracketBesselSchwartz_le (E := E) (F := F) m ℓ
  exact ⟨C, BesselPotentialSpace.norm_extendOfSchwartz_apply_le (by simp) _ hC⟩

end Operator

/-! ### The inverse operator `k ↦ ⟨D⟩^{-m} (⟨v⟩^{-ℓ} k)` -/

section Inverse

variable (m ℓ : ℝ)

omit [CompleteSpace F] [InnerProductSpace ℂ F] in
/-- `SchwartzMap.toLpCLM ℂ F 2 (volume : Measure E)` has dense range. -/
theorem denseRange_toLpCLM_two [NormedSpace ℂ F] :
    DenseRange (SchwartzMap.toLpCLM ℂ F 2 (volume : Measure E)) := by
  have h := SchwartzMap.denseRange_toLpCLM (E := E) (F := F) (p := 2) (μ := volume) (by simp)
  have e : ⇑(SchwartzMap.toLpCLM ℂ F 2 (volume : Measure E)) =
      ⇑(SchwartzMap.toLpCLM ℝ F 2 (volume : Measure E)) := by
    funext k
    simp only [SchwartzMap.toLpCLM_apply]
  rw [e]
  exact h

variable (E F) in
/-- `k ↦ ⟨D⟩^{-m} (⟨v⟩^{-ℓ} k)` on Schwartz functions, with values in `H^m_ℓ`. -/
def ofBracketBesselSchwartz : 𝓢(E, F) →ₗ[ℂ] WeightedBesselPotentialSpace E F m ℓ 2 where
  toFun k := WeightedBesselPotentialSpace.ofSchwartz
    (SchwartzMap.fourierMultiplierCLM F (bracketWeight (-m))
      (SchwartzMap.smulLeftCLM F (bracketWeight (-ℓ)) k))
  map_add' k k' := by
    ext1
    simp only [map_add, WeightedBesselPotentialSpace.toDistribution_ofSchwartz,
      WeightedBesselPotentialSpace.toDistribution_add]
  map_smul' c k := by
    ext1
    simp only [map_smul, WeightedBesselPotentialSpace.toDistribution_ofSchwartz,
      WeightedBesselPotentialSpace.toDistribution_smul, RingHom.id_apply]

omit [InnerProductSpace ℂ F] in
/-- `SchwartzMap.fourierMultiplierCLM F (bracketWeight m) (SchwartzMap.fourierMultiplierCLM F
(bracketWeight (-m)) g)` equals `g`. -/
theorem fourierMultiplierCLM_bracketWeight_fourierMultiplierCLM_bracketWeight_neg [NormedSpace ℂ F]
    (g : 𝓢(E, F)) :
    SchwartzMap.fourierMultiplierCLM F (bracketWeight m)
      (SchwartzMap.fourierMultiplierCLM F (bracketWeight (-m)) g) = g :=
  BesselPotentialSpace.fourierMultiplierCLM_bessel_neg m g

/-- The converse order equivalence on Schwartz functions, operator form:
`‖⟨D⟩^{-m} (⟨v⟩^{-ℓ} k)‖_{H^m_ℓ} ≤ C ‖k‖_{L²}`. -/
theorem exists_norm_ofBracketBesselSchwartz_le : ∃ C, ∀ k : 𝓢(E, F),
    ‖ofBracketBesselSchwartz E F m ℓ k‖ ≤ C * ‖SchwartzMap.toLpCLM ℂ F 2 volume k‖ := by
  obtain ⟨C, hC, h⟩ := exists_eLpNorm_bracket_smul_fourier_smulLeftCLM_le (E := E) (F := F) m ℓ
  refine ⟨C.toReal, fun k ↦ norm_le_toReal_mul_of_enorm_le hC ?_⟩
  set f := SchwartzMap.fourierMultiplierCLM F (bracketWeight (-m))
    (SchwartzMap.smulLeftCLM F (bracketWeight (-ℓ)) k)
  have hf : SchwartzMap.fourierMultiplierCLM F (bracketWeight m) f =
      SchwartzMap.smulLeftCLM F (bracketWeight (-ℓ)) k :=
    fourierMultiplierCLM_bracketWeight_fourierMultiplierCLM_bracketWeight_neg m _
  have hk : ‖SchwartzMap.toLpCLM ℂ F 2 volume k‖ₑ =
      eLpNorm (fun x ↦ bracket x ^ ℓ • SchwartzMap.fourierMultiplierCLM F (bracketWeight m) f x)
        2 volume := by
    rw [SchwartzMap.toLpCLM_apply, ← enorm_toLp_smulLeftCLM_bracketWeight, hf,
      smulLeftCLM_bracketWeight_smulLeftCLM_bracketWeight_neg_schwartz]
  rw [hk]
  exact (enorm_ofSchwartz m ℓ f).trans_le (h f)

/-- The bounded extension of `k ↦ ⟨D⟩^{-m} (⟨v⟩^{-ℓ} k)` to `L² → H^m_ℓ`. -/
def ofBracketBesselLp : Lp F 2 (volume : Measure E) →L[ℂ] WeightedBesselPotentialSpace E F m ℓ 2 :=
  (ofBracketBesselSchwartz E F m ℓ).extendOfNorm (SchwartzMap.toLpCLM ℂ F 2 volume).toLinearMap

/-- `ofBracketBesselLp m ℓ (k.toLp 2)` equals `ofBracketBesselSchwartz E F m ℓ k`. -/
theorem ofBracketBesselLp_toLp (k : 𝓢(E, F)) :
    ofBracketBesselLp m ℓ (k.toLp 2) = ofBracketBesselSchwartz E F m ℓ k := by
  obtain ⟨C, hC⟩ := exists_norm_ofBracketBesselSchwartz_le (E := E) (F := F) m ℓ
  have h := LinearMap.extendOfNorm_eq (f := ofBracketBesselSchwartz E F m ℓ)
    (e := (SchwartzMap.toLpCLM ℂ F 2 (volume : Measure E)).toLinearMap)
    denseRange_toLpCLM_two ⟨C, fun k ↦ by simpa using hC k⟩ k
  simpa [ofBracketBesselLp] using h

/-- There exists `C` such that for every `k`, the norm of `ofBracketBesselLp (E := E) (F := F) m ℓ
k` is bounded above by `C * ‖k‖`. -/
theorem exists_norm_ofBracketBesselLp_le :
    ∃ C, ∀ k, ‖ofBracketBesselLp (E := E) (F := F) m ℓ k‖ ≤ C * ‖k‖ := by
  obtain ⟨C, hC⟩ := exists_norm_ofBracketBesselSchwartz_le (E := E) (F := F) m ℓ
  exact ⟨C, LinearMap.norm_extendOfNorm_apply_le denseRange_toLpCLM_two C
    (fun k ↦ by simpa using hC k)⟩

/-- The extension is the distributional operator `⟨D⟩^{-m} ⟨v⟩^{-ℓ}`. -/
theorem toDistribution_ofBracketBesselLp (k : Lp F 2 (volume : Measure E)) :
    (ofBracketBesselLp m ℓ k).toDistribution =
      besselPotential E F (-m) (smulLeftCLM F (bracketWeight (-ℓ)) (k : 𝓢'(E, F))) := by
  have h := (denseRange_toLpCLM_two (E := E) (F := F)).equalizer
    (g := fun k ↦ (ofBracketBesselLp m ℓ k).toDistribution)
    (h := fun k ↦ besselPotential E F (-m) (smulLeftCLM F (bracketWeight (-ℓ)) (k : 𝓢'(E, F))))
    (WeightedBesselPotentialSpace.continuous_toDistribution.comp
      (ofBracketBesselLp m ℓ).continuous)
    ((besselPotential E F (-m)).continuous.comp
      ((smulLeftCLM F (bracketWeight (-ℓ))).continuous.comp
        (Lp.toTemperedDistributionCLM F volume 2).continuous))
    (funext fun k ↦ by
      simp only [Function.comp_apply, SchwartzMap.toLpCLM_apply]
      rw [ofBracketBesselLp_toLp, Lp.toTemperedDistribution_toLp_eq,
        smulLeftCLM_coe_schwartz (hasTemperateGrowth_bracketWeight _),
        besselPotential_coe]
      rfl)
  exact congrFun h k

end Inverse

/-! ### The equivalence of the two orders -/

namespace WeightedBesselPotentialSpace

variable {m ℓ : ℝ}

/-- The `L²` function `⟨v⟩^ℓ ⟨D⟩^m u` of `u ∈ H^m_ℓ`. -/
def bracketBesselLp (u : WeightedBesselPotentialSpace E F m ℓ 2) : Lp F 2 (volume : Measure E) :=
  bracketBesselOfBessel m ℓ (toBessel u)

/-- **`⟨v⟩^ℓ ⟨D⟩^m u ∈ L²`** for `u ∈ H^m_ℓ`: it is the `L²` function `bracketBesselLp u`. -/
theorem smulLeftCLM_besselPotential_toDistribution (u : WeightedBesselPotentialSpace E F m ℓ 2) :
    smulLeftCLM F (bracketWeight ℓ) (besselPotential E F m u.toDistribution) =
      (bracketBesselLp u : 𝓢'(E, F)) := by
  rw [bracketBesselLp, coe_bracketBesselOfBessel, toDistribution_toBessel,
    smulLeftCLM_bracketWeight_neg_smulLeftCLM_bracketWeight]

/-- `bracketBesselLp` preserves addition. -/
theorem bracketBesselLp_add (u v : WeightedBesselPotentialSpace E F m ℓ 2) :
    bracketBesselLp (u + v) = bracketBesselLp u + bracketBesselLp v := by
  simp only [bracketBesselLp, ← toBesselₗ_apply, map_add]

/-- `bracketBesselLp` preserves scalar multiplication. -/
theorem bracketBesselLp_smul (c : ℂ) (u : WeightedBesselPotentialSpace E F m ℓ 2) :
    bracketBesselLp (c • u) = c • bracketBesselLp u := by
  simp only [bracketBesselLp, ← toBesselₗ_apply, map_smul]

/-- `ofBracketBesselLp m ℓ (bracketBesselLp u)` equals `u`. -/
theorem ofBracketBesselLp_bracketBesselLp (u : WeightedBesselPotentialSpace E F m ℓ 2) :
    ofBracketBesselLp m ℓ (bracketBesselLp u) = u := by
  ext1
  rw [toDistribution_ofBracketBesselLp, ← smulLeftCLM_besselPotential_toDistribution,
    smulLeftCLM_bracketWeight_neg_smulLeftCLM_bracketWeight, besselPotential_besselPotential_apply,
    add_neg_cancel, besselPotential_zero, ContinuousLinearMap.id_apply]

/-- `bracketBesselLp (ofBracketBesselLp m ℓ k)` equals `k`. -/
theorem bracketBesselLp_ofBracketBesselLp (k : Lp F 2 (volume : Measure E)) :
    bracketBesselLp (ofBracketBesselLp m ℓ k) = k := by
  refine injective_lp_toTemperedDistribution ?_
  simp only
  rw [← smulLeftCLM_besselPotential_toDistribution, toDistribution_ofBracketBesselLp,
    besselPotential_besselPotential_apply, neg_add_cancel, besselPotential_zero,
    ContinuousLinearMap.id_apply, smulLeftCLM_bracketWeight_smulLeftCLM_bracketWeight_neg]

/-- **`‖⟨v⟩^ℓ ⟨D⟩^m u‖_{L²} ≤ C ‖⟨D⟩^m (⟨v⟩^ℓ u)‖_{L²}`** on `H^m_ℓ`, all real `m, ℓ`. -/
theorem exists_norm_bracketBesselLp_le (m ℓ : ℝ) :
    ∃ C, ∀ u : WeightedBesselPotentialSpace E F m ℓ 2, ‖bracketBesselLp u‖ ≤ C * ‖u‖ := by
  obtain ⟨C, hC⟩ := exists_norm_bracketBesselOfBessel_le (E := E) (F := F) m ℓ
  exact ⟨C, fun u ↦ hC (toBessel u)⟩

/-- **`‖⟨D⟩^m (⟨v⟩^ℓ u)‖_{L²} ≤ C ‖⟨v⟩^ℓ ⟨D⟩^m u‖_{L²}`** on `H^m_ℓ`, all real `m, ℓ`. -/
theorem exists_norm_le_norm_bracketBesselLp (m ℓ : ℝ) :
    ∃ C, ∀ u : WeightedBesselPotentialSpace E F m ℓ 2, ‖u‖ ≤ C * ‖bracketBesselLp u‖ := by
  obtain ⟨C, hC⟩ := exists_norm_ofBracketBesselLp_le (E := E) (F := F) m ℓ
  refine ⟨C, fun u ↦ ?_⟩
  have := hC (bracketBesselLp u)
  rwa [ofBracketBesselLp_bracketBesselLp] at this

variable (E F m ℓ) in
/-- **`H^m_ℓ ≃ L²`** via `u ↦ ⟨v⟩^ℓ ⟨D⟩^m u`, a continuous linear equivalence (with inverse
`k ↦ ⟨D⟩^{-m} ⟨v⟩^{-ℓ} k`): the two orders define the same space with equivalent norms. -/
def bracketBesselLpₗ : WeightedBesselPotentialSpace E F m ℓ 2 ≃L[ℂ] Lp F 2 (volume : Measure E) :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    { toFun := bracketBesselLp
      map_add' := bracketBesselLp_add
      map_smul' := bracketBesselLp_smul
      cont := (bracketBesselOfBessel m ℓ).continuous.comp (toBesselₗᵢ E F m ℓ 2).continuous }
    (ofBracketBesselLp m ℓ)
    (ContinuousLinearMap.ext fun k ↦ bracketBesselLp_ofBracketBesselLp k)
    (ContinuousLinearMap.ext fun u ↦ ofBracketBesselLp_bracketBesselLp u)

/-- `bracketBesselLpₗ E F m ℓ u` equals `bracketBesselLp u`. -/
@[simp]
theorem bracketBesselLpₗ_apply (u : WeightedBesselPotentialSpace E F m ℓ 2) :
    bracketBesselLpₗ E F m ℓ u = bracketBesselLp u :=
  rfl

/-- **Equivalence of the two orders**: for every real `m, ℓ` and every tempered distribution `f`,
`⟨D⟩^m (⟨v⟩^ℓ f) ∈ L²` (i.e. `f ∈ H^m_ℓ`) if and only if `⟨v⟩^ℓ ⟨D⟩^m f ∈ L²`. -/
theorem memWeightedSobolev_two_iff {f : 𝓢'(E, F)} :
    MemWeightedSobolev m ℓ 2 f ↔ ∃ g : Lp F 2 (volume : Measure E),
      smulLeftCLM F (bracketWeight ℓ) (besselPotential E F m f) = g := by
  refine ⟨fun hf ↦ ⟨bracketBesselLp (ofMemWeightedSobolev hf),
    smulLeftCLM_besselPotential_toDistribution (ofMemWeightedSobolev hf)⟩, fun ⟨g, hg⟩ ↦ ?_⟩
  have h : (ofBracketBesselLp m ℓ g).toDistribution = f := by
    rw [toDistribution_ofBracketBesselLp, ← hg,
      smulLeftCLM_bracketWeight_neg_smulLeftCLM_bracketWeight,
      besselPotential_besselPotential_apply, add_neg_cancel, besselPotential_zero,
      ContinuousLinearMap.id_apply]
  exact h ▸ (ofBracketBesselLp m ℓ g).memWeightedSobolev

/-- The `L²` function `⟨v⟩^ℓ ⟨D⟩^m f` is unique: if `⟨v⟩^ℓ ⟨D⟩^m u = g` in `𝓢'` then
`g = bracketBesselLp u`. -/
theorem bracketBesselLp_eq_iff {u : WeightedBesselPotentialSpace E F m ℓ 2}
    {g : Lp F 2 (volume : Measure E)} : bracketBesselLp u = g ↔
      smulLeftCLM F (bracketWeight ℓ) (besselPotential E F m u.toDistribution) = g := by
  rw [smulLeftCLM_besselPotential_toDistribution]
  exact ⟨fun h ↦ h ▸ rfl, fun h ↦ injective_lp_toTemperedDistribution h⟩

/-! ### Monotonicity in the weight -/

omit [InnerProductSpace ℂ F] in
/-- Multiplication of an `L²` function by `⟨v⟩^a`, `a ≤ 0`, is an `L²` function of smaller norm. -/
theorem exists_lp_smulLeftCLM_bracketWeight [NormedSpace ℂ F]
    {a : ℝ} (ha : a ≤ 0) (k : Lp F 2 (volume : Measure E)) :
    ∃ k' : Lp F 2 (volume : Measure E),
      smulLeftCLM F (bracketWeight a) (k : 𝓢'(E, F)) = k' ∧ ‖k'‖ ≤ ‖k‖ := by
  have hle : ∀ x, ‖bracketWeight a x • k x‖ ≤ ‖k x‖ := fun x ↦ by
    rw [norm_smul, norm_bracketWeight]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket x) ha)
  have hm : MemLp (fun x ↦ bracketWeight a x • k x) 2 volume :=
    (Lp.memLp k).of_le
      (((hasTemperateGrowth_bracketWeight a).1.continuous.aestronglyMeasurable).smul
        (Lp.aestronglyMeasurable k)) (Filter.Eventually.of_forall hle)
  refine ⟨hm.toLp _, smulLeftCLM_toTemperedDistribution_eq_of_ae_eq
    (hasTemperateGrowth_bracketWeight a) (hm.coeFn_toLp), Lp.norm_le_norm_of_ae_le ?_⟩
  filter_upwards [hm.coeFn_toLp] with x hx
  rw [hx]
  exact hle x

/-- **Monotonicity in the weight**: `H^m_{ℓ'} ⊂ H^m_ℓ` for `ℓ ≤ ℓ'`. -/
theorem _root_.PDEResLib.MemWeightedSobolev.mono_weight {ℓ' : ℝ} (h : ℓ ≤ ℓ') {f : 𝓢'(E, F)}
    (hf : MemWeightedSobolev m ℓ' 2 f) : MemWeightedSobolev m ℓ 2 f := by
  obtain ⟨k, hk⟩ := memWeightedSobolev_two_iff.1 hf
  obtain ⟨k', hk', -⟩ := exists_lp_smulLeftCLM_bracketWeight (sub_nonpos.2 h) k
  refine memWeightedSobolev_two_iff.2 ⟨k', ?_⟩
  rw [← hk', ← hk, smulLeftCLM_bracketWeight_smulLeftCLM_bracketWeight, add_sub_cancel]

/-- The norm bound for the inclusion `H^m_{ℓ'} ⊂ H^m_ℓ`, `ℓ ≤ ℓ'`. -/
theorem exists_norm_le_of_weight_le (m : ℝ) {ℓ ℓ' : ℝ} (h : ℓ ≤ ℓ') : ∃ C, 0 ≤ C ∧
    ∀ (u : WeightedBesselPotentialSpace E F m ℓ' 2) (v : WeightedBesselPotentialSpace E F m ℓ 2),
      v.toDistribution = u.toDistribution → ‖v‖ ≤ C * ‖u‖ := by
  obtain ⟨C₁, hC₁⟩ := exists_norm_le_norm_bracketBesselLp (E := E) (F := F) m ℓ
  obtain ⟨C₂, hC₂⟩ := exists_norm_bracketBesselLp_le (E := E) (F := F) m ℓ'
  refine ⟨max C₁ 0 * max C₂ 0, by positivity, fun u v huv ↦ ?_⟩
  obtain ⟨k', hk', hk'le⟩ :=
    exists_lp_smulLeftCLM_bracketWeight (sub_nonpos.2 h) (bracketBesselLp u)
  have hv : bracketBesselLp v = k' := by
    rw [bracketBesselLp_eq_iff, ← hk', ← smulLeftCLM_besselPotential_toDistribution, huv,
      smulLeftCLM_bracketWeight_smulLeftCLM_bracketWeight, add_sub_cancel]
  calc ‖v‖ ≤ C₁ * ‖bracketBesselLp v‖ := hC₁ v
    _ ≤ max C₁ 0 * ‖bracketBesselLp v‖ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    _ ≤ max C₁ 0 * (max C₂ 0 * ‖u‖) := by
        rw [hv]
        refine mul_le_mul_of_nonneg_left (hk'le.trans ((hC₂ u).trans ?_)) (le_max_right _ _)
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    _ = max C₁ 0 * max C₂ 0 * ‖u‖ := (mul_assoc _ _ _).symm

/-- The inclusion for a smaller weight exponent, as a plain function. -/
private def inclusionWeightFun {ℓ' : ℝ} (h : ℓ ≤ ℓ')
    (u : WeightedBesselPotentialSpace E F m ℓ' 2) : WeightedBesselPotentialSpace E F m ℓ 2 :=
  ofMemWeightedSobolev (u.memWeightedSobolev.mono_weight h)

/-- The inclusion for a smaller weight exponent does not change the underlying distribution. -/
private theorem toDistribution_inclusionWeightFun {ℓ' : ℝ} (h : ℓ ≤ ℓ')
    (u : WeightedBesselPotentialSpace E F m ℓ' 2) :
    (inclusionWeightFun h u).toDistribution = u.toDistribution :=
  toDistribution_ofMemWeightedSobolev _

/-- The inclusion for a smaller weight exponent, as a linear map. -/
private def inclusionWeightLinear {ℓ' : ℝ} (h : ℓ ≤ ℓ') :
    WeightedBesselPotentialSpace E F m ℓ' 2 →ₗ[ℂ] WeightedBesselPotentialSpace E F m ℓ 2 where
  toFun := inclusionWeightFun h
  map_add' u v := by
    apply toDistribution_injective
    rw [toDistribution_add, toDistribution_inclusionWeightFun, toDistribution_inclusionWeightFun,
      toDistribution_inclusionWeightFun, toDistribution_add]
  map_smul' c u := by
    apply toDistribution_injective
    rw [toDistribution_smul, toDistribution_inclusionWeightFun, toDistribution_inclusionWeightFun,
      toDistribution_smul, RingHom.id_apply]

/-- The inclusion for a smaller weight exponent is bounded. -/
private theorem norm_inclusionWeightLinear_le {ℓ' : ℝ} (h : ℓ ≤ ℓ')
    (u : WeightedBesselPotentialSpace E F m ℓ' 2) :
    ‖inclusionWeightLinear h u‖ ≤ Classical.choose (exists_norm_le_of_weight_le
      (E := E) (F := F) m h) * ‖u‖ :=
  (Classical.choose_spec (exists_norm_le_of_weight_le (E := E) (F := F) m h)).2
    u (inclusionWeightFun h u) (toDistribution_inclusionWeightFun h u)

variable (F) in
/-- The bounded inclusion `H^m_{ℓ'} ⊂ H^m_ℓ` for `ℓ ≤ ℓ'`, the identity on tempered
distributions. -/
def inclusionWeight {ℓ' : ℝ} (h : ℓ ≤ ℓ') :
    WeightedBesselPotentialSpace E F m ℓ' 2 →L[ℂ] WeightedBesselPotentialSpace E F m ℓ 2 :=
  (inclusionWeightLinear h).mkContinuous
    (Classical.choose (exists_norm_le_of_weight_le (E := E) (F := F) m h))
    (norm_inclusionWeightLinear_le h)

/-- If `ℓ ≤ ℓ'`, then `(inclusionWeight F h u).toDistribution` equals `u.toDistribution`. -/
@[simp]
theorem toDistribution_inclusionWeight {ℓ' : ℝ} (h : ℓ ≤ ℓ')
    (u : WeightedBesselPotentialSpace E F m ℓ' 2) :
    (inclusionWeight F h u).toDistribution = u.toDistribution :=
  toDistribution_inclusionWeightFun h u

end WeightedBesselPotentialSpace

end PDEResLib

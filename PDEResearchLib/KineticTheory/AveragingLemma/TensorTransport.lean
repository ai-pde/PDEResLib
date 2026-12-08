import PDEResearchLib.KineticTheory.AveragingLemma.TransportMode
import PDEResearchLib.KineticTheory.Foundations.TimeSpace
import PDEResearchLib.Toolkit.FunctionSpaces.TimeDependent.JointLp
import PDEResearchLib.Toolkit.HarmonicAnalysis.Fourier.FourierL2CompLp
import PDEResearchLib.Toolkit.MeasureTheory.Lp.LpTensorProduct
import PDEResearchLib.Toolkit.HarmonicAnalysis.Fourier.TemperedConstantCoefficientOperator

/-!
# The whole-space weak transport equation and its time-space Fourier modes

The equation is tested against products of Schwartz functions in time-space
and velocity. The velocity factors and their coordinate multiples lie in
(L^2_v). Separability of their finite product gives one null set on which
all the velocity tests can be used.
-/

open MeasureTheory PDEResLib FourierTransform TemperedDistribution
open scoped ENNReal SchwartzMap RealInnerProductSpace LineDeriv

noncomputable section

namespace KineticTheory.AveragingLemma

variable {d : ℕ}
/-- The space of square-integrable functions `Lp ℂ 2 (volume : Measure (Vel d))`. -/
local notation "L²ᵥ" => Lp ℂ 2 (volume : Measure (Vel d))
/-- The space of square-integrable functions `Lp L²ᵥ 2 (volume : Measure (TimeSpace d))`. -/
local notation "L²ₜₓ" => Lp L²ᵥ 2 (volume : Measure (TimeSpace d))
/-- The space of square-integrable functions `Lp ℂ 2 (volume : Measure (TimeSpace d))`. -/
local notation "L²ₛ" => Lp ℂ 2 (volume : Measure (TimeSpace d))

/-- The complex bilinear integral pairing of two square-integrable velocity functions. -/
private def velocityPairing : L²ᵥ →L[ℂ] L²ᵥ →L[ℂ] ℂ :=
  (ContinuousLinearMap.mul ℂ ℂ).lpPairing volume 2 2

/-- `velocityPairing (φ.toLp 2) u` equals `Lp.toTemperedDistribution u φ`. -/
private theorem velocityPairing_apply (φ : 𝓢(Vel d, ℂ)) (u : L²ᵥ) :
    velocityPairing (φ.toLp 2) u = Lp.toTemperedDistribution u φ := by
  rw [velocityPairing, ContinuousLinearMap.lpPairing_eq_integral,
    Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [φ.coeFn_toLp 2 volume] with v hv
  change (φ.toLp 2 : L²ᵥ) v * u v = φ v * u v
  rw [hv]

/-- The velocity test is `φ` for the time coordinate and the product of `φ` with the corresponding
velocity coordinate for a spatial index. -/
private def velocityTest (φ : 𝓢(Vel d, ℂ)) : Option (Fin d) → 𝓢(Vel d, ℂ)
  | none => φ
  | some i => SchwartzMap.smulLeftCLM ℂ (fun v : Vel d => (v i : ℂ)) φ

/-- The continuous functional obtained by pairing with the indexed velocity test. -/
private def velocityFunctional (φ : 𝓢(Vel d, ℂ)) (i : Option (Fin d)) : L²ᵥ →L[ℂ] ℂ :=
  velocityPairing ((velocityTest φ i).toLp 2)

/-- The time-space function obtained by applying the velocity test functional in each fiber. -/
private def timeSpaceTest (φ : 𝓢(Vel d, ℂ)) (i : Option (Fin d)) (f : L²ₜₓ) : L²ₛ :=
  (velocityFunctional φ i).compLp f

/-- The coordinate direction indexed by `i` in time-space. -/
private def timeSpaceDirection (i : Option (Fin d)) : TimeSpace d :=
  EuclideanSpace.basisFun _ ℝ i

/-- The distributional equation `∂ₜ f + v·∇ₓ f = g`, tested against
products of Schwartz functions in time-space and velocity. -/
def IsWeakWholeSpaceTransport (f g : L²ₜₓ) : Prop :=
  ∀ φ : 𝓢(Vel d, ℂ),
    Lp.toTemperedDistribution (timeSpaceTest φ none g) =
      ∑ i, ∂_{timeSpaceDirection i} (Lp.toTemperedDistribution (timeSpaceTest φ i f))

/-- The spatial component of a time-space Fourier variable. -/
def spatialWaveVector (p : TimeSpace d) : Vel d :=
  WithLp.toLp 2 (fun i => p (some i))

/-- The Fourier differentiation symbol $2π i p_i$ for the indexed coordinate. -/
private def coordinateSymbol (i : Option (Fin d)) (p : TimeSpace d) : ℂ :=
  2 * (Real.pi : ℂ) * Complex.I * (p i : ℂ)

/-- The coordinate Fourier differentiation symbol has temperate growth. -/
private theorem coordinateSymbol_temperate (i : Option (Fin d)) :
    (coordinateSymbol i (d := d)).HasTemperateGrowth := by
  exact ((ContinuousLinearMap.mul ℝ ℂ (2 * (Real.pi : ℂ) * Complex.I)).comp
    (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) i))).hasTemperateGrowth

/-- For almost every `p` with respect to `(volume : Measure (TimeSpace d))`, `(𝓕 (timeSpaceTest φ
i f) : L²ₛ) p` equals `velocityFunctional φ i ((𝓕 f : L²ₜₓ) p)`. -/
private theorem timeSpaceTest_fourier_ae (φ : 𝓢(Vel d, ℂ)) (i : Option (Fin d)) (f : L²ₜₓ) :
    ∀ᵐ p ∂(volume : Measure (TimeSpace d)), (𝓕 (timeSpaceTest φ i f) : L²ₛ) p =
      velocityFunctional φ i ((𝓕 f : L²ₜₓ) p) := by
  unfold timeSpaceTest
  exact (velocityFunctional φ i).coeFn_fourier_compLp f

/-- If `IsWeakWholeSpaceTransport f g`, then for almost every `p` with respect to `volume`,
`velocityFunctional φ none ((𝓕 g : L²ₜₓ) p)` expands as the sum `∑ i, coordinateSymbol i p *
velocityFunctional φ i ((𝓕 f : L²ₜₓ) p)`. -/
private theorem scalarModeEquation {f g : L²ₜₓ} (hfg : IsWeakWholeSpaceTransport f g)
    (φ : 𝓢(Vel d, ℂ)) :
    ∀ᵐ p ∂volume, velocityFunctional φ none ((𝓕 g : L²ₜₓ) p) =
      ∑ i, coordinateSymbol i p *
        velocityFunctional φ i ((𝓕 f : L²ₜₓ) p) := by
  let G : L²ₛ := 𝓕 (timeSpaceTest φ none g)
  let F : Option (Fin d) → L²ₛ := fun i => 𝓕 (timeSpaceTest φ i f)
  have hdist : Lp.toTemperedDistribution G = ∑ i,
      smulLeftCLM ℂ (coordinateSymbol i) (Lp.toTemperedDistribution (F i)) := by
    let T : 𝓢'(TimeSpace d, ℂ) →L[ℂ] 𝓢'(TimeSpace d, ℂ) := fourierCLM ℂ _
    change Lp.toTemperedDistribution (𝓕 (timeSpaceTest φ none g) : L²ₛ) = _
    rw [← Lp.fourier_toTemperedDistribution_eq]
    change T (Lp.toTemperedDistribution (timeSpaceTest φ none g)) = _
    rw [hfg φ, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    change 𝓕 (∂_{timeSpaceDirection i} (Lp.toTemperedDistribution (timeSpaceTest φ i f))) = _
    rw [fourier_lineDerivOp_toTemperedDistribution]
    simp only [F, timeSpaceDirection, EuclideanSpace.inner_basisFun_real]
    rfl
  let S := fun p : TimeSpace d => ∑ i, coordinateSymbol i p • F i p
  have hSco (i : Option (Fin d)) :
      LocallyIntegrable (fun p => coordinateSymbol i p • F i p) volume := by
    rw [locallyIntegrable_iff]
    intro K hK
    exact ((Lp.memLp (F i)).locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      |>.integrableOn_isCompact hK).continuousOn_smul
      (coordinateSymbol_temperate i).1.continuous.continuousOn hK
  have hS : LocallyIntegrable S volume := by
    rw [locallyIntegrable_iff]
    exact fun K hK => integrable_finsetSum _ fun i _ => (hSco i).integrableOn_isCompact hK
  have hrepr : (G : TimeSpace d → ℂ) =ᵐ[volume] S := by
    refine ae_eq_of_lp_toTemperedDistribution_eq G hS fun ψ => ?_
    rw [hdist]
    have hInt (i : Option (Fin d)) :
        Integrable (fun p => (SchwartzMap.smulLeftCLM ℂ (coordinateSymbol i) ψ) p • F i p) :=
      memLp_one_iff_integrable.mp ((Lp.memLp (F i)).smul
        ((SchwartzMap.smulLeftCLM ℂ (coordinateSymbol i) ψ).memLp 2 volume))
    have heq (i : Option (Fin d)) :
        (fun p => (SchwartzMap.smulLeftCLM ℂ (coordinateSymbol i) ψ) p • F i p) =
          fun p => ψ p • coordinateSymbol i p • F i p := by
      funext p
      rw [SchwartzMap.smulLeftCLM_apply_apply (coordinateSymbol_temperate i), smul_smul]
      congr 1
      exact mul_comm _ _
    simp only [sum_apply, smulLeftCLM_apply_apply,
      Lp.toTemperedDistribution_apply, heq]
    simp only [S, Finset.smul_sum]
    exact (integral_finsetSum _ fun i _ => heq i ▸ hInt i).symm
  filter_upwards [hrepr, timeSpaceTest_fourier_ae φ none g,
    ae_all_iff.2 (fun i => timeSpaceTest_fourier_ae φ i f)] with p hp hgp hfp
  change G p = velocityFunctional φ none ((𝓕 g : L²ₜₓ) p) at hgp
  rw [← hgp, hp]
  simp only [S, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (coordinateSymbol i p * ·) (hfp i)

/-- If `IsWeakWholeSpaceTransport f g`, then for almost every `p` with respect to `volume`, for
every `φ : 𝓢(Vel d, ℂ)`, `velocityPairing (φ.toLp 2) ((𝓕 g : L²ₜₓ) p)` expands as the sum `∑ i,
coordinateSymbol i p * velocityPairing ((velocityTest φ i).toLp 2) ((𝓕 f : L²ₜₓ) p)`. -/
private theorem scalarModeEquations {f g : L²ₜₓ} (hfg : IsWeakWholeSpaceTransport f g) :
    ∀ᵐ p ∂volume, ∀ φ : 𝓢(Vel d, ℂ),
      velocityPairing (φ.toLp 2) ((𝓕 g : L²ₜₓ) p) = ∑ i, coordinateSymbol i p *
        velocityPairing ((velocityTest φ i).toLp 2) ((𝓕 f : L²ₜₓ) p) := by
  let profile : 𝓢(Vel d, ℂ) → (Option (Fin d) → L²ᵥ) :=
    fun φ i => (velocityTest φ i).toLp 2
  letI : IsSeparable (volume : Measure (Vel d)) := isSeparable_of_sigmaFinite _
  letI : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  letI : SecondCountableTopology L²ᵥ := inferInstance
  letI : SecondCountableTopology (Option (Fin d) → L²ᵥ) := inferInstance
  let R := Set.range profile
  letI : SecondCountableTopology R := inferInstance
  haveI : Nonempty R := ⟨⟨profile 0, ⟨0, rfl⟩⟩⟩
  let u := TopologicalSpace.denseSeq R
  have hp (n : ℕ) : ∃ φ, profile φ = (u n).val := (u n).property
  choose test htest using hp
  have hae := ae_all_iff.2 (fun n => scalarModeEquation hfg (test n))
  filter_upwards [hae] with p hp
  let lhs : R → ℂ := fun q => velocityPairing (q.val none) ((𝓕 g : L²ₜₓ) p)
  let rhs : R → ℂ := fun q => ∑ i, coordinateSymbol i p *
    velocityPairing (q.val i) ((𝓕 f : L²ₜₓ) p)
  have hlhs : Continuous lhs :=
    (velocityPairing.flip ((𝓕 g : L²ₜₓ) p)).continuous.comp
      ((continuous_apply none).comp continuous_subtype_val)
  have hrhs : Continuous rhs := by
    refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
    exact (velocityPairing.flip ((𝓕 f : L²ₜₓ) p)).continuous.comp
      ((continuous_apply i).comp continuous_subtype_val)
  have heq (q : R) : lhs q = rhs q :=
    (TopologicalSpace.denseRange_denseSeq R).induction_on q (isClosed_eq hlhs hrhs) fun n => by
      have hn := hp n
      change lhs ⟨profile (test n), ⟨test n, rfl⟩⟩ =
        rhs ⟨profile (test n), ⟨test n, rfl⟩⟩ at hn
      rwa [show (⟨profile (test n), ⟨test n, rfl⟩⟩ : R) = u n from Subtype.ext (htest n)] at hn
  intro φ
  exact heq ⟨profile φ, ⟨φ, rfl⟩⟩

/-- `(∑ i : Fin d, (k i : ℂ) • velocityTest φ (some i))` equals `SchwartzMap.smulLeftCLM ℂ (fun v
: Vel d => (⟪v, k⟫ : ℂ)) φ`. -/
private theorem sum_velocityTest (k : Vel d) (φ : 𝓢(Vel d, ℂ)) :
    (∑ i : Fin d, (k i : ℂ) • velocityTest φ (some i)) =
        SchwartzMap.smulLeftCLM ℂ (fun v : Vel d => (⟪v, k⟫ : ℂ)) φ := by
  have hk : (fun v : Vel d => (⟪v, k⟫ : ℂ)).HasTemperateGrowth := by
    rw [show (fun v : Vel d => (⟪v, k⟫ : ℂ)) =
        ⇑(Complex.ofRealCLM.comp (innerSL ℝ k)) by
      funext v
      simp [innerSL_apply_apply, real_inner_comm]]
    exact (Complex.ofRealCLM.comp (innerSL ℝ k)).hasTemperateGrowth
  ext v
  simp only [sum_apply, smul_apply, velocityTest,
    SchwartzMap.smulLeftCLM_apply_apply (TemperedConstCoeff.hasTemperateGrowth_coord _),
    SchwartzMap.smulLeftCLM_apply_apply hk, smul_eq_mul]
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Complex.ofReal_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.star_apply, star_trivial, Complex.ofReal_mul]
  ring

/-- The time-space Fourier transform of a weak solution satisfies the
velocity distribution equation at almost every time-space frequency. -/
theorem IsWeakWholeSpaceTransport.ae_fourier_mode
    {f g : L²ₜₓ} (hfg : IsWeakWholeSpaceTransport f g) :
    ∀ᵐ p ∂volume, IsWeakTransportMode (p none) (spatialWaveVector p)
      ((𝓕 f : L²ₜₓ) p) ((𝓕 g : L²ₜₓ) p) := by
  filter_upwards [scalarModeEquations hfg] with p hp
  let F := (𝓕 f : L²ₜₓ) p
  let G := (𝓕 g : L²ₜₓ) p
  unfold IsWeakTransportMode
  ext φ
  change Lp.toTemperedDistribution G φ = _
  have h := hp φ
  simp only [velocityPairing_apply, Fintype.sum_option, velocityTest, coordinateSymbol] at h
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
    smulLeftCLM_apply_apply, smul_eq_mul]
  rw [h, ← sum_velocityTest]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, spatialWaveVector, velocityTest]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro i _
    ring

/-! ### An integral criterion -/

/-- `velocityTest φ i v` equals `Option.elim i 1 (fun j => (v j : ℂ)) * φ v`. -/
private theorem velocityTest_apply (φ : 𝓢(Vel d, ℂ)) (i : Option (Fin d)) (v : Vel d) :
    velocityTest φ i v = Option.elim i 1 (fun j => (v j : ℂ)) * φ v := by
  cases i with
  | none => simp [velocityTest]
  | some j =>
    simp [velocityTest,
      SchwartzMap.smulLeftCLM_apply_apply (TemperedConstCoeff.hasTemperateGrowth_coord _)]

/-- The pairing of the time-space test of `U = (lpUncurry ℂ _).symm [r]` with a Schwartz function
of time-space is the integral of `r` against the tensor product of the two test functions. -/
private theorem toTemperedDistribution_timeSpaceTest_apply {r : TimeSpace d × Vel d → ℂ}
    (hr : MemLp r 2) (φ : 𝓢(Vel d, ℂ)) (i : Option (Fin d)) (ζ : 𝓢(TimeSpace d, ℂ)) :
    Lp.toTemperedDistribution (timeSpaceTest φ i
        ((TimeDependent.lpUncurry ℂ (p := 2) ENNReal.ofNat_ne_top).symm (hr.toLp r))) ζ =
      ∫ q, ζ q.1 * velocityTest φ i q.2 * r q := by
  set U := (TimeDependent.lpUncurry ℂ (p := 2) ENNReal.ofNat_ne_top).symm (hr.toLp r)
  have hsec : ∀ᵐ z ∂(volume : Measure (TimeSpace d)), U z =ᵐ[volume] fun v => r (z, v) := by
    filter_upwards [TimeDependent.lpUncurry_symm_apply_ae ℂ ENNReal.ofNat_ne_top (hr.toLp r),
      Measure.ae_ae_of_ae_prod hr.coeFn_toLp] with z h1 h2
    exact h1.trans h2
  have hint : Integrable (fun q : TimeSpace d × Vel d => ζ q.1 * velocityTest φ i q.2 * r q) :=
    ((ζ.memLp 2).mul_prod ENNReal.ofNat_ne_top ((velocityTest φ i).memLp 2)).integrable_mul hr
  rw [Lp.toTemperedDistribution_apply, Measure.volume_eq_prod, integral_prod _ hint]
  refine integral_congr_ae ?_
  filter_upwards [(velocityFunctional φ i).coeFn_compLp U, hsec] with z hz hUz
  change ζ z • (timeSpaceTest φ i U) z = _
  rw [timeSpaceTest, hz, velocityFunctional, velocityPairing_apply,
    Lp.toTemperedDistribution_apply, smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hUz] with v hv
  rw [hv, smul_eq_mul, mul_assoc]

/-- A sufficient condition for `IsWeakWholeSpaceTransport`: the weak equation
`∂ₜ u + v·∇ₓ u = w`, written for the joint functions `u, w` on time-space × velocity and tested
against products `χ(t, x) φ(v)` of Schwartz functions. Here `∑ᵢ ∂ᵢχ · (1, v)ᵢ` is the transport
derivative `∂ₜχ + v·∇ₓχ` in the coordinates of `TimeSpace d`. -/
theorem isWeakWholeSpaceTransport_of_integral_eq {u w : TimeSpace d × Vel d → ℂ}
    (hu : MemLp u 2) (hw : MemLp w 2)
    (h : ∀ (χ : 𝓢(TimeSpace d, ℂ)) (φ : 𝓢(Vel d, ℂ)),
      ∫ q, χ q.1 * φ q.2 * w q = -∫ q, (∑ i, fderiv ℝ χ q.1 (EuclideanSpace.single i 1) *
        Option.elim i 1 (fun j => (q.2 j : ℂ))) * φ q.2 * u q) :
    IsWeakWholeSpaceTransport
      ((TimeDependent.lpUncurry ℂ (p := 2) ENNReal.ofNat_ne_top).symm (hu.toLp u))
      ((TimeDependent.lpUncurry ℂ (p := 2) ENNReal.ofNat_ne_top).symm (hw.toLp w)) := by
  intro φ
  ext χ
  have hint (i : Option (Fin d)) : Integrable (fun q : TimeSpace d × Vel d =>
      fderiv ℝ χ q.1 (EuclideanSpace.single i 1) * velocityTest φ i q.2 * u q) :=
    (((∂_{EuclideanSpace.single i (1 : ℝ)} χ).memLp 2).mul_prod ENNReal.ofNat_ne_top
      ((velocityTest φ i).memLp 2)).integrable_mul hu
  simp only [sum_apply, lineDerivOp_apply_apply, map_neg]
  simp only [toTemperedDistribution_timeSpaceTest_apply hw,
    toTemperedDistribution_timeSpaceTest_apply hu, timeSpaceDirection,
    EuclideanSpace.basisFun_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun i _ => hint i]
  change ∫ q, χ q.1 * φ q.2 * w q = _
  rw [h χ φ]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  simp only [velocityTest_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end KineticTheory.AveragingLemma

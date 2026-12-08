import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Weighted.Space
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Basic.Distribution.TemperedReal
import PDEResearchLib.Toolkit.HarmonicAnalysis.Fourier.RadialMultiplierProfile
import PDEResearchLib.Toolkit.MeasureTheory.Lp.LpComplexification

/-!
# Real elements of weighted Bessel potential spaces
-/

open Filter MeasureTheory TemperedDistribution
open scoped ComplexConjugate ENNReal SchwartzMap

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

namespace WeightedBesselPotentialSpace

/-- The real distributions in a weighted Bessel potential space. -/
def realSubmodule (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (m w : ℝ) :
    Submodule ℝ (WeightedBesselPotentialSpace E ℂ m w 2) where
  carrier := {u | u.toDistribution.IsReal}
  zero_mem' := by simp only [Set.mem_setOf_eq, toDistribution_zero]; exact isReal_zero
  add_mem' hu hv := by
    simp only [Set.mem_setOf_eq, toDistribution_add]
    exact hu.add hv
  smul_mem' r u hu := by
    change (((r : ℂ) • u).toDistribution).IsReal
    rw [toDistribution_smul]
    exact hu.real_smul r

/-- The real weighted subspace is closed in the weighted Sobolev norm. -/
theorem isClosed_realSubmodule (m w : ℝ) :
    IsClosed (realSubmodule E m w : Set (WeightedBesselPotentialSpace E ℂ m w 2)) :=
  TemperedDistribution.isClosed_setOf_isReal.preimage continuous_toDistribution

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Multiplication by the real bracket weight preserves reality of the tempered distribution. -/
private theorem isReal_smulLeftCLM_bracketWeight {u : 𝓢'(E, ℂ)} (hu : u.IsReal) (w : ℝ) :
    (TemperedDistribution.smulLeftCLM ℂ (bracketWeight w) u).IsReal := by
  intro φ
  simp only [TemperedDistribution.smulLeftCLM_apply_apply]
  rw [← hu (SchwartzMap.smulLeftCLM ℂ (bracketWeight w) φ)]
  congr 1
  ext x
  simp only [SchwartzMap.conjCLM_apply, SchwartzMap.smulLeftCLM_apply_apply
    (hasTemperateGrowth_bracketWeight w), bracketWeight, smul_eq_mul,
    map_mul, Complex.conj_ofReal]

/-- The canonical embedding of real Schwartz functions in the real weighted space. -/
def ofRealSchwartzₗ (m w : ℝ) : 𝓢(E, ℝ) →ₗ[ℝ] realSubmodule E m w where
  toFun f :=
    let F := SchwartzMap.postcompCLM Complex.ofRealCLM f
    ⟨ofSchwartz F, by
      change (ofSchwartz F).toDistribution.IsReal
      rw [toDistribution_ofSchwartz]
      exact (TemperedDistribution.isReal_toTemperedDistribution_iff F.hasTemperateGrowth).2
        fun x => by simp [F, SchwartzMap.postcompCLM_apply]⟩
  map_add' f g := by
    apply Subtype.ext
    apply WeightedBesselPotentialSpace.ext
    simp only [Submodule.coe_add, toDistribution_add, toDistribution_ofSchwartz, map_add]
  map_smul' r f := by
    apply Subtype.ext
    apply WeightedBesselPotentialSpace.ext
    change (ofSchwartz (SchwartzMap.postcompCLM Complex.ofRealCLM (r • f))).toDistribution =
      (((r : ℂ) • ofSchwartz (SchwartzMap.postcompCLM Complex.ofRealCLM f)) :
        WeightedBesselPotentialSpace E ℂ m w 2).toDistribution
    rw [toDistribution_smul, toDistribution_ofSchwartz, toDistribution_ofSchwartz, map_smul]
    change (SchwartzMap.toTemperedDistributionCLM E ℂ volume)
      ((r : ℂ) • SchwartzMap.postcompCLM Complex.ofRealCLM f) = _
    rw [map_smul]


/-- The real embedding uses the inherited weighted Sobolev norm. -/
theorem norm_ofRealSchwartzₗ (m w : ℝ) (f : 𝓢(E, ℝ)) :
    ‖ofRealSchwartzₗ m w f‖ =
      ‖(ofSchwartz (SchwartzMap.postcompCLM Complex.ofRealCLM f) :
        WeightedBesselPotentialSpace E ℂ m w 2)‖ := rfl

/-- The weighted Bessel potential space at exponent two identified isometrically with complex
$L^2$. -/
private def weightedLpIso (m w : ℝ) :
    WeightedBesselPotentialSpace E ℂ m w 2 ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure E) :=
  (toBesselₗᵢ E ℂ m w 2).trans (BesselPotentialSpace.besselLpₗᵢ E ℂ m 2)

/-- The real-subspace element represented by real $L^2$ data under the Bessel potential isometry.
-/
private def ofRealLp (m w : ℝ) (f : Lp ℝ 2 (volume : Measure E)) :
    realSubmodule E m w :=
  ⟨ofBessel (BesselPotentialSpace.ofLp (LpComplexification.ofRealLp f)), by
    change (ofBessel (BesselPotentialSpace.ofLp _)).toDistribution.IsReal
    rw [toDistribution_ofBessel, BesselPotentialSpace.toDistribution_ofLp]
    apply isReal_smulLeftCLM_bracketWeight
    apply TemperedDistribution.IsReal.besselPotential
    rw [TemperedDistribution.isReal_lp_iff]
    filter_upwards [LpComplexification.coeFn_ofRealLp f] with x hx
    simp [hx]⟩

/-- `(ofRealLp m w f : WeightedBesselPotentialSpace E ℂ m w 2)` equals `(weightedLpIso m w).symm
(LpComplexification.ofRealLp f)`. -/
private theorem coe_ofRealLp (m w : ℝ) (f : Lp ℝ 2 (volume : Measure E)) :
    (ofRealLp m w f : WeightedBesselPotentialSpace E ℂ m w 2) =
      (weightedLpIso m w).symm (LpComplexification.ofRealLp f) := rfl

/-- `ofRealLp (E := E) m w` is continuous. -/
private theorem continuous_ofRealLp (m w : ℝ) :
    Continuous (ofRealLp (E := E) m w) := by
  apply Topology.IsEmbedding.subtypeVal.continuous_iff.2
  simp only [Function.comp_def, coe_ofRealLp]
  exact (weightedLpIso m w).symm.continuous.comp LpComplexification.ofRealLp.continuous

/-- `ofRealLp (E := E) m w` is surjective. -/
private theorem surjective_ofRealLp (m w : ℝ) :
    Function.Surjective (ofRealLp (E := E) m w) := by
  intro u
  let L : Lp ℂ 2 (volume : Measure E) := weightedLpIso m w u.1
  have hu : u.1.toDistribution.IsReal := u.2
  have hr : (L : 𝓢'(E, ℂ)).IsReal := by
    change ((BesselPotentialSpace.besselLp (toBessel u.1)) : 𝓢'(E, ℂ)).IsReal
    rw [← BesselPotentialSpace.besselPotential_toDistribution, toDistribution_toBessel]
    exact (isReal_smulLeftCLM_bracketWeight hu w).besselPotential m
  have he : LpComplexification.ofRealLp (LpComplexification.reLp L) = L := by
    apply Lp.ext
    filter_upwards [LpComplexification.coeFn_ofRealLp (LpComplexification.reLp L),
      LpComplexification.coeFn_reLp L, (TemperedDistribution.isReal_lp_iff _).1 hr]
      with x hx hy hz
    rw [hx, hy]
    exact Complex.ext rfl hz.symm
  refine ⟨LpComplexification.reLp L, Subtype.ext ?_⟩
  rw [coe_ofRealLp, he]
  exact (weightedLpIso m w).symm_apply_apply u.1

set_option maxHeartbeats 700000 in
/-- There exists `f : 𝓢(E, ℝ)` such that `ofRealSchwartzₗ m w f` equals `ofRealLp m w (g.toLp 2)`.
-/
private theorem exists_ofRealSchwartz_eq_ofRealLp (m w : ℝ) (g : 𝓢(E, ℝ)) :
    ∃ f : 𝓢(E, ℝ), ofRealSchwartzₗ m w f = ofRealLp m w (g.toLp 2) := by
  let G := SchwartzMap.postcompCLM Complex.ofRealCLM g
  have hGlp : G.toLp 2 = LpComplexification.ofRealLp (g.toLp 2) := by
    apply Lp.ext
    filter_upwards [G.coeFn_toLp 2, g.coeFn_toLp 2,
      LpComplexification.coeFn_ofRealLp (g.toLp 2)] with x hx hy hz
    simp only [hx, hz, hy, G, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply]
  let P := SchwartzMap.fourierMultiplierCLM ℂ (bracketWeight (-m) : E → ℂ) G
  let F := SchwartzMap.smulLeftCLM ℂ (bracketWeight (-w) : E → ℂ) P
  have hP (x : E) : (P x).im = 0 := by
    apply im_fourierMultiplierCLM_eq_zero_of_conj (hasTemperateGrowth_bracketWeight (-m))
    · intro ξ
      simp [bracketWeight]
    · intro v
      simp [G, SchwartzMap.postcompCLM_apply]
  have hF (x : E) : (F x).im = 0 := by
    rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_bracketWeight (-w))]
    simp [bracketWeight, hP x]
  let realF : 𝓢(E, ℝ) := SchwartzMap.postcompCLM Complex.reCLM F
  have he : SchwartzMap.postcompCLM Complex.ofRealCLM realF = F :=
    SchwartzMap.ext fun x => by
      change (SchwartzMap.postcompCLM Complex.ofRealCLM realF) x = F x
      simp only [realF, SchwartzMap.postcompCLM_apply,
        Complex.ofRealCLM_apply, Complex.reCLM_apply]
      exact Complex.ext rfl (hF x).symm
  have hEq : (ofSchwartz (SchwartzMap.postcompCLM Complex.ofRealCLM realF) :
      WeightedBesselPotentialSpace E ℂ m w 2) =
      ofBessel (BesselPotentialSpace.ofLp (LpComplexification.ofRealLp (g.toLp 2))) := by
    rw [he, ← hGlp, BesselPotentialSpace.ofLp_toLp_eq_ofSchwartz, ofBessel_ofSchwartz]
    rfl
  exact ⟨realF, Subtype.ext hEq⟩

/-- Real Schwartz functions are dense in the real weighted Bessel potential space. -/
theorem denseRange_ofRealSchwartzₗ (m w : ℝ) :
    DenseRange (ofRealSchwartzₗ (E := E) m w) := by
  have hd := (surjective_ofRealLp (E := E) m w).denseRange.comp
    (SchwartzMap.denseRange_toLpCLM (E := E) (F := ℝ) (p := 2)
      (μ := volume) (by norm_num)) (continuous_ofRealLp m w)
  refine hd.mono ?_
  rintro _ ⟨g, rfl⟩
  exact exists_ofRealSchwartz_eq_ofRealLp m w g

end WeightedBesselPotentialSpace

end PDEResLib

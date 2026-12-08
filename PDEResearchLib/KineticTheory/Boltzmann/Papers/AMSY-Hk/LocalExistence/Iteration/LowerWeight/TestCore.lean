import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.NonNegativity.SignedTestPivot
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Tests.FiniteModeTimeTrace
import PDEResearchLib.Toolkit.HarmonicAnalysis.Fourier.TorusParsevalHilbert

/-! # A real Fourier–Schwartz core for the phase-space energy tests -/

open Filter MeasureTheory PDEResLib Set
open scoped NNReal ENNReal SchwartzMap Topology PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Λ" => (Fin 3 → ℤ)
/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Real Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℝ)
/-- The real subspace of the weighted Bessel potential space
`WeightedBesselPotentialSpace.realSubmodule V`. -/
local notation "Hᵣ" => WeightedBesselPotentialSpace.realSubmodule V
/-- The linear embedding of real Schwartz functions into the weighted velocity Sobolev space. -/
local notation "J" => WeightedBesselPotentialSpace.ofRealSchwartzₗ (E := V)
/-- Volume measure on the position space. -/
local notation "μ" => (volume : Measure Position)

/-- The real spatial mode from a complex frequency and scalar coefficient. -/
def realSpatialMode (n : Λ) (c : ℂ) : Lp ℝ 2 μ :=
  LpComplexification.reLp (c • UnitAddTorus.mFourierLp 2 n)

/-- `(realSpatialMode n c : Position → ℝ)` agrees with the map `fun x => (c *
UnitAddTorus.mFourier n x).re` almost everywhere with respect to `μ`. -/
theorem ae_realSpatialMode (n : Λ) (c : ℂ) :
    (realSpatialMode n c : Position → ℝ) =ᵐ[μ] fun x => (c * UnitAddTorus.mFourier n x).re := by
  filter_upwards [LpComplexification.coeFn_reLp (c • UnitAddTorus.mFourierLp 2 n),
    Lp.coeFn_smul c (UnitAddTorus.mFourierLp 2 n), UnitAddTorus.coeFn_mFourierLp 2 n]
    with x h₁ h₂ h₃
  rw [realSpatialMode, h₁, h₂, Pi.smul_apply, h₃, smul_eq_mul]

/-- A real test with one spatial mode and one Schwartz velocity factor. -/
def phaseEnergyTest (s w : ℝ) (n : Λ) (c : ℂ) (φ : S) : Lp (Hᵣ s w) 2 μ :=
  (ContinuousLinearMap.toSpanSingleton ℝ (J s w φ)).compLp (realSpatialMode n c)

/-- `(phaseEnergyTest s w n c φ : Position → Hᵣ s w)` agrees with the map `fun x => (c *
UnitAddTorus.mFourier n x).re • J s w φ` almost everywhere with respect to `μ`. -/
theorem ae_phaseEnergyTest (s w : ℝ) (n : Λ) (c : ℂ) (φ : S) :
    (phaseEnergyTest s w n c φ : Position → Hᵣ s w) =ᵐ[μ]
      fun x => (c * UnitAddTorus.mFourier n x).re • J s w φ := by
  unfold phaseEnergyTest
  filter_upwards [(ContinuousLinearMap.toSpanSingleton ℝ (J s w φ)).coeFn_compLp
    (realSpatialMode n c), ae_realSpatialMode n c] with x h₁ h₂
  rw [h₁, ContinuousLinearMap.toSpanSingleton_apply, h₂]

set_option maxHeartbeats 300000 in
/-- Finite real sums of the separated tests are dense in the velocity
dissipation space used to identify the dual derivative. -/
theorem dense_span_phaseEnergyTest (s w : ℝ) :
    Dense (Submodule.span ℝ (Set.range fun a : Λ × ℂ × S =>
      phaseEnergyTest s w a.1 a.2.1 a.2.2) : Set (Lp (Hᵣ s w) 2 μ)) := by
  let P := Submodule.span ℝ (Set.range fun a : Λ × ℂ × S =>
    phaseEnergyTest s w a.1 a.2.1 a.2.2)
  let K := P.topologicalClosure
  have hscalar (φ : S) (a : Lp ℝ 2 μ) :
      (ContinuousLinearMap.toSpanSingleton ℝ (J s w φ)).compLp a ∈ K := by
    let T := (ContinuousLinearMap.toSpanSingleton ℝ (J s w φ)).compLpL 2 μ
    let u := LpComplexification.ofRealLp a
    let R := T.comp LpComplexification.reLp
    have h := (UnitAddTorus.hasSum_mFourier_series_L2 (d := Fin 3) u).mapL R
    change T a ∈ K
    have hval : R u = T a := congrArg T (LpComplexification.reLp_ofRealLp a)
    rw [← hval]
    exact P.isClosed_topologicalClosure.mem_of_tendsto h <| Eventually.of_forall fun A =>
      K.sum_mem fun n _ => P.le_topologicalClosure <| Submodule.subset_span <|
        ⟨⟨n, UnitAddTorus.mFourierCoeff (⇑u) n, φ⟩, rfl⟩
  intro f
  rw [← Submodule.topologicalClosure_coe]
  change f ∈ K
  refine Lp.induction (p := 2) ENNReal.ofNat_ne_top (motive := fun f => f ∈ K)
    ?_ (fun _ _ _ _ _ hf hg => K.add_mem hf hg) P.isClosed_topologicalClosure f
  intro c A hA hμ
  let I (u : Hᵣ s w) : Lp (Hᵣ s w) 2 μ := indicatorConstLp 2 hA hμ.ne u
  have hI : Continuous I := by
    let C := Real.sqrt ((μ A).toReal)
    have hLip : LipschitzWith ⟨C, Real.sqrt_nonneg _⟩ I := by
      apply LipschitzWith.of_dist_le_mul
      intro a b
      simp only [dist_eq_norm, I, indicatorConstLp_sub]
      change ‖indicatorConstLp 2 hA hμ.ne (a - b)‖ ≤ C * ‖a - b‖
      rw [norm_indicatorConstLp (p := 2) two_ne_zero ENNReal.ofNat_ne_top]
      simp [C, Real.sqrt_eq_rpow, Measure.real, mul_comm]
    exact hLip.continuous
  rw [Lp.simpleFunc.coe_indicatorConst]
  change I c ∈ K
  refine (WeightedBesselPotentialSpace.denseRange_ofRealSchwartzₗ (E := V) s w).induction_on c
    (P.isClosed_topologicalClosure.preimage hI) fun φ => ?_
  let g : Lp ℝ 2 μ := indicatorConstLp 2 hA hμ.ne 1
  convert hscalar φ g using 1
  apply Lp.ext
  filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hA) (hμs := hμ.ne) (c := J s w φ),
    (ContinuousLinearMap.toSpanSingleton ℝ (J s w φ)).coeFn_compLp g,
    indicatorConstLp_coeFn (p := 2) (hs := hA) (hμs := hμ.ne) (c := (1 : ℝ))]
    with x h₁ h₂ h₃
  unfold I
  rw [h₁, h₂, ContinuousLinearMap.toSpanSingleton_apply, h₃]
  by_cases hx : x ∈ A <;> simp [hx]

/-- The time-test formulation on a spanning family gives the weak time derivative and identifies
the initial value of the continuous representative. -/
private theorem memW_and_trace_of_span_tests {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (G : GelfandTriple E H) {T : ℝ} (hT : 0 < T) (u₀ : H)
    {u : ℝ → E} {F : ℝ → StrongDual ℝ E}
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T)))
    (hF : MemLp F 2 (volume.restrict (Ioo 0 T)))
    (C : Set E) (hC : Dense (Submodule.span ℝ C : Set E))
    (h : ∀ x ∈ C, ∀ η : 𝓢(ℝ, ℝ), HasCompactSupport η → tsupport η ⊆ Iio T →
      (∫ t in Ioo 0 T, deriv η t * G.jι (u t) x) +
        (∫ t in Ioo 0 T, η t * F t x) = -η 0 * G.j u₀ x) :
    G.MemW 0 T 2 2 u F ∧ G.continuousRep 0 T u 0 = u₀ := by
  let ν := volume.restrict (Ioo (0 : ℝ) T)
  haveI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
  refine memW_and_trace_of_separated_tests G hT u₀ hu hF
    (Subtype.val : Submodule.span ℝ C → E) ?_ ?_
  · change Dense (Set.range (Subtype.val : Submodule.span ℝ C → E))
    rw [Subtype.range_coe_subtype]
    exact hC
  intro x η hη hηT
  let A (t : ℝ) := deriv η t • G.jι (u t)
  let B (t : ℝ) := η t • F t
  let R := (∫ t, A t ∂ν) + (∫ t, B t ∂ν) + η 0 • G.j u₀
  have hηb : MemLp η ⊤ ν := memLp_top_of_bound η.continuous.aestronglyMeasurable
    (SchwartzMap.seminorm ℝ 0 0 η) (ae_of_all _ (SchwartzMap.norm_le_seminorm ℝ η))
  have hη' : MemLp (deriv (η : ℝ → ℝ)) ⊤ ν :=
    (memLp_top_of_bound (SchwartzMap.derivCLM ℝ ℝ η).continuous.aestronglyMeasurable
      (SchwartzMap.seminorm ℝ 0 0 (SchwartzMap.derivCLM ℝ ℝ η)) (ae_of_all _
      (SchwartzMap.norm_le_seminorm ℝ (SchwartzMap.derivCLM ℝ ℝ η)))).ae_eq
        (ae_of_all _ (SchwartzMap.derivCLM_apply ℝ η))
  have hj : Integrable (fun t => G.jι (u t)) ν :=
    (G.jι.comp_memLp' hu).integrable (by norm_num)
  have hA : Integrable A ν := hj.smul_of_top_right hη'
  have hB : Integrable B ν := Integrable.smul_of_top_right
    (show Integrable F ν from hF.integrable (by norm_num)) hηb
  have hR (y : E) :
      R y = (∫ t, deriv η t * G.jι (u t) y ∂ν) +
        (∫ t, η t * F t y ∂ν) + η 0 * G.j u₀ y := by
    let ev := ContinuousLinearMap.apply ℝ ℝ y
    change ev ((∫ t, A t ∂ν) + (∫ t, B t ∂ν) + η 0 • G.j u₀) = _
    rw [map_add, map_add, ← ev.integral_comp_comm hA, ← ev.integral_comp_comm hB, map_smul]
    rfl
  have hk : Submodule.span ℝ C ≤ R.toLinearMap.ker :=
    Submodule.span_le.2 fun y hy => by
      change R y = 0
      rw [hR, h y hy η hη hηT]
      ring
  have hz : R x.val = 0 := hk x.property
  rw [hR] at hz
  linarith only [hz]

/-- Testing the equation on the separated core determines the full
lower-weight dual derivative and the initial trace. -/
theorem phaseEnergy_memW_and_trace {s w r T : ℝ} (hs : 0 ≤ s) (hw : w ≤ r) (hT : 0 < T)
    (u₀ : Lp (Lp ℝ 2 (volume : Measure V)) 2 μ)
    {u : ℝ → Lp (Hᵣ s r) 2 μ} {F : ℝ → StrongDual ℝ (Lp (Hᵣ s r) 2 μ)}
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T))) (hF : MemLp F 2 (volume.restrict (Ioo 0 T))) :
    let G := phaseSignGelfandBetween μ hs hw
    (∀ (n : Λ) (c : ℂ) (φ : S) (η : 𝓢(ℝ, ℝ)), HasCompactSupport η → tsupport η ⊆ Iio T →
      let x := phaseEnergyTest s r n c φ
      (∫ t in Ioo 0 T, deriv η t * G.jι (u t) x) +
        (∫ t in Ioo 0 T, η t * F t x) = -η 0 * G.j u₀ x) →
    G.MemW 0 T 2 2 u F ∧ G.continuousRep 0 T u 0 = u₀ := by
  intro G h
  refine memW_and_trace_of_span_tests G hT u₀ hu hF _ (dense_span_phaseEnergyTest s r) ?_
  rintro _ ⟨⟨n, c, φ⟩, rfl⟩
  exact h n c φ

end KineticTheory.Boltzmann.AMSY

import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Energy.Forward.LowerTransport
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Energy.Forward.LowerCollision
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.WeakTests.Physical.SpatialPhysicalTest
import PDEResearchLib.Toolkit.PDE.LinearEvolution.Uniqueness

/-!
# Uniqueness in the lower spatial triple and the continuous time trace

The linear spatial equation with the full linearized operator and a fixed source has at most one
weak solution, which identifies the iteration's solution with the viscosity-limit solution. The
proof uses the Toolkit uniqueness theorem in a weaker Gelfand triple: the pivot is `L²` with the
weight `⟨v⟩^{−1}`, the transport maps into its dual through one spatial derivative
(`LowerTransport`), and the linearized form satisfies a Gårding inequality there (`LowerCollision`).
The tests of the weaker triple are represented through the inverse spatial Sobolev symbol, as for
the physical weak equation.

## Main results

* `spatialWeakerTriple`: the weaker triple.
* `spatialFullLinearized_ae_unique`: uniqueness.
-/

open Filter MeasureTheory PDEResLib Set
open scoped ENNReal RealInnerProductSpace SchwartzMap

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "X" => smoothCollisionCore
local notation "Ix" => PhaseDerivativeIndex
local notation "V" => fun N => RegularizedTestSpace N 0 (fun _ => 0)
local notation "w" => ContinuousWeight.bracketRpow (Vel 3)
local notation "H" => fun N => PhaseSobolevSpace (derivativeOrders N 0) (w ∘ (fun _ => 0))
local notation "W" => fun K N => PhaseDissipationSpace K (derivativeOrders N 0) (w ∘ (fun _ => 0))
local notation "P" => PlainCollisionGraph
local notation "L0" => PhaseL2 3 3
local notation "M" => fun hK => plainGraphBracketMul hK (-1) (by norm_num)

/-- The `L²` coordinates of the plain collision graph are dense in `L²(ℝ⁶)`. -/
private theorem plainFieldL2_denseRange
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) :
    DenseRange (plainFieldL2 K) := by
  let A : 𝓢(Phase, ℝ) →L[ℝ] L0 := SchwartzMap.toLpCLM ℝ ℝ 2 volume
  have hA : DenseRange A := SchwartzMap.denseRange_toLpCLM (by norm_num)
  have h := hA.comp denseRange_compactCoreSchwartz A.continuous
  refine h.mono ?_
  rintro _ ⟨f, rfl⟩
  refine ⟨hK.smoothGraphLinear 0 0 0 f, ?_⟩
  apply Lp.ext
  rw [plainFieldL2_representative]
  exact ((hK.smoothGraphLinear_spec 0 0 0 f).1).trans
    ((compactCoreSchwartz f).coeFn_toLp 2 volume).symm

/-- The inclusion of the spatial graph into the weaker pivot, through `⟨v⟩^{−1}` and the order-zero
component, is injective. -/
private theorem lowerSpatialInclusion_injective {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {N : ℕ} :
    Function.Injective ((M hK).comp (spatialOrderZeroCLM N)) := by
  intro u v huv
  apply PhaseDissipationSpace.toEnergy_injective
  apply PhaseSobolevSpace.ext_ae
  have e (z : W K N) := plainGraphBracketMul_representative hK (-1) (by norm_num)
    (spatialOrderZeroCLM N z)
  have h : (M hK (spatialOrderZeroCLM N u)).toEnergy.representative =
      (M hK (spatialOrderZeroCLM N v)).toEnergy.representative :=
    congrArg (fun z : P K => z.toEnergy.representative) huv
  have ha := (e u).symm.trans ((EventuallyEq.of_eq h).trans (e v))
  simp_rw [spatialOrderZeroCLM_representative] at ha
  filter_upwards [ha] with z hz
  exact mul_left_cancel₀ (bracket_rpow_pos _ _).ne' hz

/-- The weaker triple for the two linearized terms has the inverse-bracket
weighted order-zero pivot. Spatial transport maps into the dual through
the single first spatial derivative in the solution space. -/
def spatialWeakerTriple {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hsoft : SoftPotential s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    {N : ℕ} (hN : 1 ≤ N) (T : ℝ) : WeakerTriple (W K N) (P K) L0 T := by
  let J := spatialOrderZeroCLM (K := K) N
  let B := (lowerLinearizedForm hK hγ (-1) (by norm_num)).comp J
  let C := (exists_lowerLinearized_garding hK hsoft hγ (-1) (by norm_num)).choose
  have hC := (exists_lowerLinearized_garding hK hsoft hγ (-1) (by norm_num)).choose_spec
  let μ := (volume : Measure ℝ).restrict (Ioo 0 T)
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 (by rw [Real.volume_Ioo]; finiteness)
  exact
    { incW := (M hK).comp J
      incW_injective := lowerSpatialInclusion_injective hK
      inc := plainFieldL2 K
      injective := plainFieldL2_injective K
      denseRange := plainFieldL2_denseRange hK
      skewForm := lowerTransportForm hN
      skewConst := 0
      skewConst_nonneg := le_rfl
      abs_skewForm_self_le := fun u => by
        change |lowerTransportForm hN (M hK (J u)) u| ≤ _
        rw [lowerTransportForm_self, abs_zero, zero_mul]
      gardingForm := fun _ => B
      memLp_gardingForm := memLp_const (p := ⊤) (μ := μ) B
      gardingConst := 0
      gardingConst_nonneg := le_rfl
      gardingCoeff := fun _ => C
      integrableOn_gardingCoeff := integrable_const C
      gardingCoeff_nonneg := ae_of_all _ fun _ => hC.1
      garding := ae_of_all _ fun _ u => by
        simpa only [C, B, ContinuousLinearMap.comp_apply, zero_mul, zero_sub,
          neg_mul] using hC.2 (J u) }

/-- The pivot inner product of `⟨v⟩^{−1} u` with a test represented by `ψ` is `∫ u ⟨v⟩^{−1} ψ`. -/
private theorem lower_spatialTest_inner {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {N : ℕ} (u : W K N) (v : P K) (ψ : 𝓢(Phase, ℝ))
    (hψ : v.toEnergy.representative =ᵐ[volume] ψ) :
    ⟪plainFieldL2 K (M hK (spatialOrderZeroCLM N u)), plainFieldL2 K v⟫ =
      ∫ z, u.toEnergy.representative z * bracketPhaseSchwartz (-1) ψ z := by
  rw [MeasureTheory.L2.inner_def]
  have h := plainGraphBracketMul_representative hK (-1) (by norm_num) (spatialOrderZeroCLM N u)
  rw [spatialOrderZeroCLM_representative] at h
  apply integral_congr_ae
  filter_upwards [h, hψ] with z hx hz
  change ⟪plainFieldL2 K (M hK (spatialOrderZeroCLM N u)) z, plainFieldL2 K v z⟫ = _
  rw [Real.inner_apply, plainFieldL2_representative, plainFieldL2_representative, hx, hz,
    congrFun (bracketPhaseSchwartz_apply (-1) ψ) z]
  dsimp [phaseBracketMul]
  ring

/-- The weighted linearized form on a test represented by `ψ` is the physical linearized pairing
with `⟨v⟩^{−1} ψ`. -/
private theorem lower_spatialTest_collision {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    {N : ℕ} (u : W K N) (v : P K) (ψ : 𝓢(Phase, ℝ))
    (hψ : v.toEnergy.representative =ᵐ[volume] ψ) :
    lowerLinearizedForm hK hγ (-1) (by norm_num) (spatialOrderZeroCLM N u) v =
      physicalLinearizedPairing K u.toEnergy.representative (bracketPhaseSchwartz (-1) ψ) := by
  let f := spatialOrderZeroCLM N u
  let ξ := bracketPhaseSchwartz (-1) ψ
  have hf : f.toEnergy.representative =ᵐ[volume] u.toEnergy.representative :=
    EventuallyEq.of_eq (spatialOrderZeroCLM_representative u)
  have hfM : Measurable u.toEnergy.representative :=
    spatialOrderZeroCLM_representative u ▸ measurable_plainRepresentative f
  have hξ : (M hK v).toEnergy.representative =ᵐ[volume] ξ := by
    refine (plainGraphBracketMul_representative hK (-1) (by norm_num) v).trans ?_
    filter_upwards [hψ] with z hz
    have e := congrFun (bracketPhaseSchwartz_apply (-1) ψ) z
    change _ = ξ z
    rw [e, phaseBracketMul, hz]
  rw [lowerLinearizedForm_apply,
    spatialFixedInputForm_eq_physical hK hγ .first f (M hK v) hfM ξ.continuous.measurable hf hξ,
    spatialFixedInputForm_eq_physical hK hγ .second f (M hK v) hfM ξ.continuous.measurable hf hξ]
  simp only [physicalLinearizedPairing, neg_add, ξ]

/-- Uniqueness for the pure spatial framework equation with the full
linearized collision operator and fixed forcing. The tests in the weaker
triple are represented by the same inverse spatial Sobolev symbol. -/
theorem spatialFullLinearized_ae_unique {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ} (hN : 1 ≤ N)
    (Q : LinearEvolutionData (V N) (W K N) (H N))
    (hInc : Q.incWH = PhaseDissipationSpace.toEnergy)
    (hTest : Q.ι = regularizedToEnergy N 0 (fun _ => 0))
    (hSkew : ∀ v z, -Q.skewForm v (Q.ι z) =
      ⟪regularizedTransport isTransportWeight_spatial z, Q.ι v⟫)
    (L₁ L₂ : W K N →L[ℝ] W K N →L[ℝ] ℝ)
    (hForm : ∀ t u v, Q.gardingForm t u v = L₁ u (Q.incVW v) + L₂ u (Q.incVW v))
    (h₁ : ∀ f h : X,
      let L := hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0)
      L₁ (L f) (L h) = ∑ a : Ix (derivativeOrders N 0), -FixedCollisionInput.first.pairing K [] []
        (smoothPhaseDerivatives f a.val) (smoothPhaseDerivatives h a.val))
    (h₂ : ∀ f h : X,
      let L := hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0)
      L₂ (L f) (L h) = ∑ a : Ix (derivativeOrders N 0), -FixedCollisionInput.second.pairing K [] []
        (smoothPhaseDerivatives f a.val) (smoothPhaseDerivatives h a.val))
    {u₀ : H N} {F : ℝ → StrongDual ℝ (W K N)} {u₁ u₂ : ℝ → W K N}
    (hu₁ : MemLp u₁ 2 Q.μ) (hu₂ : MemLp u₂ 2 Q.μ)
    (he₁ : Q.IsWeakSolution u₀ F u₁) (he₂ : Q.IsWeakSolution u₀ F u₂) :
    u₁ =ᵐ[Q.μ] u₂ := by
  let R := spatialWeakerTriple hK hsoft hγ hN Q.T
  let J := hK.smoothGraphLinear 0 0 0
  have hJ := hK.denseRange_smoothGraphLinear hsoft 0 (ρ := 0) (by norm_num) 0
  have hD : Dense (Submodule.span ℝ (range J) : Set (P K)) :=
    hJ.mono Submodule.subset_span
  apply Q.ae_eq_of_isWeakSolution R hD ?_ hu₁ hu₂ he₁ he₂
  rintro _ ⟨f, rfl⟩
  let ψ := compactCoreSchwartz f
  let φ := bracketPhaseSchwartz (-1) ψ
  let v := spatialBackwardTestLift N φ
  have hψ : (J f).toEnergy.representative =ᵐ[volume] ψ :=
    (hK.smoothGraphLinear_spec 0 0 0 f).1
  have hj : PhaseDissipationSpace.toEnergy ∘L Q.incVW = regularizedToEnergy N 0 (fun _ => 0) := by
    rw [← hInc, ← hTest]
    rfl
  refine ⟨v, ?_, ?_, ae_of_all _ fun t u => ?_⟩
  · intro u
    rw [hInc, hTest, inner_spatialBackwardTestLift]
    exact (lower_spatialTest_inner hK u (J f) ψ hψ).symm
  · intro u
    have hs z v' := hSkew z v'
    simp_rw [hTest] at hs
    rw [hInc]
    change Q.skewForm (spatialBackwardTestLift N φ) u.toEnergy = lowerTransportForm hN (J f) u
    exact (spatialPhysicalTestLift_transport N φ u.toEnergy Q.skewForm hs).trans
      (lowerTransportForm_eq_physical hN u (J f) ψ hψ).symm
  · rw [hForm, spatialEnergyLinearizedForms_eq_physical hK hsoft hγ Q.incVW hj L₁ L₂ h₁ h₂]
    exact (lower_spatialTest_collision hK hγ u (J f) ψ hψ).symm

end KineticTheory.Boltzmann.AMUXY.JFA

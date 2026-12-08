import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Adjoint.Regularity.CutoffShiftedFields
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.WeakTests.Adjoint.CoreAdjoint

/-! # Cutoff gain and loss as elements of the weighted energy graph

At finite angular cutoff and bounded relative speed, the gain and loss terms of the collision
operator with smooth inputs are integrals over relative coordinates `y` of shifted smooth phase
products `f(z + d₁(y)) g(z + d₂(y)) m(z + d₃(y))`. This file shows that such an integral defines an
element of any weighted energy graph `H(I, ⟨v⟩^p)` with nonnegative exponents. Its pairings are
computed by integrating the pairings of the shifted products.

## Main result

* `exists_shiftedPhaseProduct_energyIntegral`: the element `u` with
  `(u, φ)_{L²} = ∫_y k(y) (shifted product, φ)` and
  `⟨u, φ⟩_H = ∫_y k(y) (shifted product, adjoint of φ)`.

This is the step "represent the positive-cutoff output in the energy graph by integrating shifted
smooth fields in relative velocity" of the Riesz-lift identification.

## Implementation notes

The element is the Bochner integral `∫_{A₀} k(y) · (energy image of the shifted product at d(y))` in
the energy graph. The integrand is continuous in `y` and bounded on the compact set `K₀`, so it is
Bochner integrable. Its two pairings with `φ` are computed by moving the continuous functionals
inside the integral.
-/

open Filter MeasureTheory PDEResLib Set
open scoped ContDiff ENNReal RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "A" => PhaseMultiIndex 3 3
local notation "V" => Vel 3
local notation "S" => smoothCollisionCore
local notation "w" => ContinuousWeight.bracketRpow V

/-- Integrating translated products over a compact set of shifts, against a kernel `k` integrable on
that set, gives an element of the energy graph. Its physical test pairing and its Hilbert pairing
with smooth tests are represented by the same `y`-integrals. The element is the Bochner integral
`∫_{A₀} k(y) · (energy image of the shifted product at d(y))`. Its integrand is continuous in `y`
(`continuous_smoothEnergyLinear_shiftedPhaseProduct`) and bounded on the compact set `K₀`. The two
pairings commute with the Bochner integral. -/
theorem exists_shiftedPhaseProduct_energyIntegral {Y : Type*} [TopologicalSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] [SecondCountableTopology Y]
    {μ : Measure Y} {A₀ : Set Y} (hA₀ : MeasurableSet A₀) {K₀ : Set Y}
    (hK₀ : IsCompact K₀) (hAK : A₀ ⊆ K₀)
    (I : PhaseDerivativeSet 3 3) (p : A → ℝ) (hp : ∀ a ∈ I.indices, 0 ≤ p a)
    (f : S) {g m : Phase → ℝ} (hg : ContDiff ℝ ∞ g) (hm : ContDiff ℝ ∞ m)
    (d : Y → Phase × Phase × Phase) (hd : Continuous d)
    (k : Y → ℝ) (hk : IntegrableOn k A₀ μ) :
    ∃ u : PhaseSobolevSpace I (w ∘ p), ∀ φ : S,
      phasePhysicalTestDual φ u = ∫ y in A₀, k y *
        (∫ z : Phase, (φ : Phase → ℝ) z * (shiftedPhaseProduct f hg hm (d y) : Phase → ℝ) z) ∂μ ∧
      ⟪u, smoothEnergyLinear I p φ⟫ =
        ∫ y in A₀, k y *
          (∫ z : Phase, (phaseEnergyTestAdjointCore I p φ : Phase → ℝ) z *
            (shiftedPhaseProduct f hg hm (d y) : Phase → ℝ) z) ∂μ := by
  let X := PhaseSobolevSpace I (w ∘ p)
  let F (y : Y) := shiftedPhaseProduct f hg hm (d y)
  let G (y : Y) := smoothEnergyLinear I p (F y)
  have hc : Continuous G := (continuous_smoothEnergyLinear_shiftedPhaseProduct I p f hg hm).comp hd
  obtain ⟨C, hC⟩ := (hK₀.image hc.norm).bddAbove
  have hBound : ∀ᵐ y ∂μ.restrict A₀, ‖G y‖ ≤ C := by
    filter_upwards [ae_restrict_mem hA₀] with y hy
    exact hC ⟨y, hAK hy, rfl⟩
  have hInt : Integrable (fun y => k y • G y) (μ.restrict A₀) :=
    hk.smul_bdd C hc.aestronglyMeasurable hBound
  refine ⟨∫ y in A₀, k y • G y ∂μ, fun φ => ⟨?_, ?_⟩⟩
  · rw [← (phasePhysicalTestDual φ : X →L[ℝ] ℝ).integral_comp_comm hInt]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by
      dsimp only
      rw [map_smul, smul_eq_mul, phasePhysicalTestDual_apply]
      congr 1
      apply integral_congr_ae
      exact ((smoothEnergyLinear_spec I p (F y)).1).mono fun z hz => by
        change (φ : Phase → ℝ) z * (G y).representative z =
          (φ : Phase → ℝ) z * (F y : Phase → ℝ) z
        exact congrArg ((φ : Phase → ℝ) z * ·) hz
  · let L : X →L[ℝ] ℝ := innerSL ℝ (smoothEnergyLinear I p φ)
    rw [real_inner_comm]
    change L (∫ y in A₀, k y • G y ∂μ) = _
    rw [← L.integral_comp_comm hInt]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by
      dsimp only
      rw [map_smul, smul_eq_mul]
      congr 1
      have he : schwartzPhaseEnergy I p (compactCoreSchwartz φ) = smoothEnergyLinear I p φ := by
        apply PhaseSobolevSpace.ext_ae
        exact (schwartzPhaseEnergy_representative I p _).trans (smoothEnergyLinear_spec I p
          φ).1.symm
      rw [show L (G y) = ⟪smoothEnergyLinear I p φ, G y⟫ from rfl, real_inner_comm,
        ← he, inner_schwartzPhaseEnergy_eq_integral hp,
          ← compactCoreSchwartz_phaseEnergyTestAdjointCore]
      apply integral_congr_ae
      exact ((smoothEnergyLinear_spec I p (F y)).1).mono fun z hz => by
        let T := (phaseEnergyTestAdjointCore I p φ : Phase → ℝ)
        change (G y).representative z * T z = T z * (F y : Phase → ℝ) z
        exact (congrArg (· * T z) hz).trans (mul_comm _ _)

end KineticTheory.Boltzmann.AMUXY.JFA

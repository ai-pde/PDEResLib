import PDEResearchLib.KineticTheory.Boltzmann.PhaseSobolev.WeakDerivatives
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Bracket
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Inclusion
import PDEResearchLib.Toolkit.MeasureTheory.Lp.LpComplexification

/-! # Real exponentially weighted velocity classes (pp. 601 and 634) -/

open MeasureTheory PDEResLib Set TemperedDistribution
open scoped ContDiff ENNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.ARMA

local notation "Phase" => PhaseSpace 3 3

/-- The exponential weight used in the spaces of Theorems 1.2 and 4.1–4.4. -/
def gaussianWeightedSlice (ρ : ℝ) (f : Phase → ℝ) (x : Vel 3) (v : Vel 3) : ℝ :=
  Real.exp (ρ * bracket v ^ 2) * f (x, v)

/-- A real velocity slice of Sobolev order `m` and norm at most `M`.
All orders of the solution classes used in Part A are nonnegative, so the slice has a real
`L²` representative. Complexification is internal to the existing Bessel-potential norm. -/
def VelocitySobolevBound (m : ℝ) (f : Vel 3 → ℝ) (M : ℝ) : Prop :=
  ∃ u : Lp ℝ 2 (volume : Measure (Vel 3)), (u : Vel 3 → ℝ) =ᵐ[volume] f ∧
    ∃ h : MemSobolev m 2
        ((LpComplexification.ofRealLp u : Lp ℂ 2 volume) : 𝓢'(Vel 3, ℂ)),
      ‖BesselPotentialSpace.ofMemSobolev h‖ ≤ M

/-- The Sobolev bound on a real slice controls its velocity L² norm. -/
theorem VelocitySobolevBound.eLpNorm_le {m M : ℝ} {f : Vel 3 → ℝ}
    (hf : VelocitySobolevBound m f M) (hm : 0 ≤ m) :
    eLpNorm f 2 (volume : Measure (Vel 3)) ≤ ENNReal.ofReal M := by
  obtain ⟨u, hu, hs, hM⟩ := hf
  let w := LpComplexification.ofRealLp u
  have hbound : ‖w‖ ≤ ‖BesselPotentialSpace.ofMemSobolev hs‖ := by
    rw [← BesselPotentialSpace.norm_ofLp (s := 0) w]
    apply BesselPotentialSpace.norm_le_norm_of_le hm
    rw [BesselPotentialSpace.toDistribution_ofLp_zero,
      BesselPotentialSpace.toDistribution_ofMemSobolev]
  rw [← eLpNorm_congr_ae hu, ← Lp.enorm_def, ← ofReal_norm,
    ← LpComplexification.norm_ofRealLp]
  exact ENNReal.ofReal_le_ofReal (hbound.trans hM)

/-- Distributional continuity for the representative of a physical solution on `[0,T]`. -/
def DistributionContinuous (T : ℝ) (f : ℝ → Phase → ℝ) : Prop :=
  (∀ t ∈ Icc 0 T, LocallyIntegrable (f t) volume) ∧
    ∀ ψ : Phase → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ContinuousOn (fun t => ∫ z, f t z * ψ z) (Icc 0 T)

/-- The initial-data space `Ẽ₀ᵐ` in the nonnegative Sobolev orders used in Part A. -/
def Etilde0 (m : ℝ) (f₀ : Phase → ℝ) : Prop :=
  Measurable f₀ ∧ ∃ ρ > 0, ∃ M : ℝ, ∀ᵐ x : Vel 3,
    VelocitySobolevBound m (gaussianWeightedSlice ρ f₀ x) M

/-- The time-dependent space `Ẽᵐ` of Theorem 1.2. The bound is essential in both time and space. -/
def Etilde (T m : ℝ) (f : ℝ → Phase → ℝ) : Prop :=
  Measurable (fun y : ℝ × Phase => f y.1 y.2) ∧ DistributionContinuous T f ∧
    ∃ ρ > 0, ∃ M : ℝ, ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x : Vel 3,
      VelocitySobolevBound m (gaussianWeightedSlice ρ (f t) x) M

/-- The time-dependent space `B̃ᵐ` of Theorem 4.4. The function `b` is an `L²` majorant of
the essential spatial supremum of the velocity Sobolev norm. The two bounds use the same weight. -/
def Btilde (T m : ℝ) (f : ℝ → Phase → ℝ) : Prop :=
  Measurable (fun y : ℝ × Phase => f y.1 y.2) ∧ DistributionContinuous T f ∧
    ∃ ρ > 0, ∃ (M : ℝ) (b : ℝ → ℝ), MemLp b 2 (volume.restrict (Ioo 0 T)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x : Vel 3,
        VelocitySobolevBound 0 (gaussianWeightedSlice ρ (f t) x) M ∧
        VelocitySobolevBound m (gaussianWeightedSlice ρ (f t) x) (b t)

end KineticTheory.Boltzmann.AMUXY.ARMA

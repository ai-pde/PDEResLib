import PDEResearchLib.KineticTheory.Boltzmann.MacroMicro.MomentTime
import PDEResearchLib.Toolkit.PDE.WeakSolutions.ClosedOperators
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Identification.WeakDeriv

/-! # Weak spatial derivatives commute with time primitives -/

open Filter MeasureTheory PDEResLib Set TopologicalSpace
open scoped ENNReal RealInnerProductSpace LineDeriv SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

local notation "L" => Lp ℝ 2 μ

/-- A weak spatial derivative passes through a time primitive. Each
space-time field and its derivative may use almost-everywhere
representatives of the same L² classes. -/
theorem ae_eq_spatialDerivative_of_moment_primitive [μ.HasTemperateGrowth] {a b : ℝ}
    {q w qD wD : ℝ → L} {q₀ qD₀ : L} {v : E}
    (hw : IntegrableOn w (Ioo a b)) (hwD : IntegrableOn wD (Ioo a b))
    (he : ∀ᵐ t ∂volume.restrict (Ioo a b), q t = q₀ + ∫ s in a..t, w s)
    (hq : ∀ᵐ t ∂volume.restrict (Ioo a b), HasWeakLineDeriv μ ⊤ (q t : E → ℝ) v (qD t))
    (hW : ∀ᵐ t ∂volume.restrict (Ioo a b), HasWeakLineDeriv μ ⊤ (w t : E → ℝ) v (wD t))
    (h₀ : HasWeakLineDeriv μ ⊤ (q₀ : E → ℝ) v qD₀) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), qD t = qD₀ + ∫ s in a..t, wD s :=
  ae_eq_add_intervalIntegral_of_hasWeakLineDeriv hw hwD he hq hW h₀


end KineticTheory.Boltzmann

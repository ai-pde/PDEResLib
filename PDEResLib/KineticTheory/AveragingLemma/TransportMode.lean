import PDEResLib.KineticTheory.Foundations.MaxwellianMoments
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Identification.WeakDeriv

/-!
# Fourier transformation of the transport equation at a mode

At a spatial frequency `k`, the equation is multiplication by
`2πi⟪v,k⟫` in velocity. Fourier transformation in velocity gives a weak
directional derivative. The equation is tested on Schwartz functions, so
the velocity multiplier does not need to map the input into (L^2) a priori.
-/

open MeasureTheory PDEResLib FourierTransform TemperedDistribution
open scoped ENNReal NNReal SchwartzMap RealInnerProductSpace

noncomputable section

namespace KineticTheory.AveragingLemma

variable {d : ℕ}

/-- The space of square-integrable functions `Lp ℂ 2 (volume : Measure (Vel d))`. -/
local notation "L²ᵥ" => Lp ℂ 2 (volume : Measure (Vel d))

/-- The weak transport equation at time frequency `τ` and spatial frequency
`k`. The sign convention is the Fourier kernel `exp(-2πi⟪x,k⟫)`. -/
def IsWeakTransportMode (τ : ℝ) (k : Vel d) (f g : L²ᵥ) : Prop :=
  Lp.toTemperedDistribution g =
    (2 * (Real.pi : ℂ) * τ * Complex.I) • Lp.toTemperedDistribution f +
    (2 * (Real.pi : ℂ) * Complex.I) •
      smulLeftCLM ℂ (fun v : Vel d => (⟪v, k⟫ : ℂ)) (Lp.toTemperedDistribution f)

/-- The stationary case of the weak transport equation at a spatial frequency. -/
abbrev IsStationaryTransportMode (k : Vel d) (f g : L²ᵥ) : Prop :=
  IsWeakTransportMode 0 k f g

/-- The velocity Fourier transform of the weak equation is a weak
directional derivative plus the imaginary time-frequency multiplier. -/
theorem IsWeakTransportMode.hasWeakLineDeriv_fourier
    {τ : ℝ} {k : Vel d} {f g : L²ᵥ} (h : IsWeakTransportMode τ k f g) :
    HasWeakLineDeriv volume ⊤ (𝓕 f : L²ᵥ) k
      (fun η => ((2 * Real.pi * τ : ℝ) : ℂ) * Complex.I * (𝓕 f : L²ᵥ) η -
        (𝓕 g : L²ᵥ) η) := by
  let c : ℂ := ((2 * Real.pi * τ : ℝ) : ℂ) * Complex.I
  let F : L²ᵥ := 𝓕 f
  let G : L²ᵥ := 𝓕 g
  have hcalc : c • Lp.toTemperedDistribution f - Lp.toTemperedDistribution g =
      -(2 * (Real.pi : ℂ) * Complex.I) •
        smulLeftCLM ℂ (fun v : Vel d => (⟪v, k⟫ : ℂ)) (Lp.toTemperedDistribution f) := by
    rw [h]
    dsimp [c]
    push_cast
    abel_nf
    simp only [smul_assoc]
  have hweak : HasWeakLineDeriv volume ⊤ F k (c • F - G : L²ᵥ) := by
    apply hasWeakLineDeriv_coeFn_iff_lineDerivOp.mpr
    change LineDeriv.lineDerivOp k (Lp.toTemperedDistribution (𝓕 f : L²ᵥ)) =
      Lp.toTemperedDistribution (c • (𝓕 f : L²ᵥ) - (𝓕 g : L²ᵥ))
    rw [coe_lp_sub, coe_lp_smul, ← Lp.fourier_toTemperedDistribution_eq,
      ← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.lineDerivOp_fourier_eq,
      ← hcalc]
    let T : 𝓢'(Vel d, ℂ) →L[ℂ] 𝓢'(Vel d, ℂ) := fourierCLM ℂ _
    change T (c • Lp.toTemperedDistribution f - Lp.toTemperedDistribution g) =
      c • T (Lp.toTemperedDistribution f) - T (Lp.toTemperedDistribution g)
    rw [map_sub, map_smul]
  refine hweak.congr_ae Filter.EventuallyEq.rfl ?_
  simp only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]
  filter_upwards [Lp.coeFn_sub (c • F) G, Lp.coeFn_smul c F] with η hη hη'
  simp only [Pi.sub_apply] at hη
  rw [hη, hη']
  rfl

end KineticTheory.AveragingLemma

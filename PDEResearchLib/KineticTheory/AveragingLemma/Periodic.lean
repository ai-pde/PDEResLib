import PDEResearchLib.KineticTheory.AveragingLemma.Estimate
import PDEResearchLib.Toolkit.HarmonicAnalysis.Fourier.TorusParsevalHilbert

/-!
# Stationary periodic kinetic regularity

The physical phase space is represented as (L^2_x(L^2_v)), an (L^2_v)-valued (L^2)
function on the torus; its spatial Fourier modes are (L^2_v)-valued Fourier coefficients.
The weak transport equation is tested against spatial Fourier modes
and Schwartz functions in velocity.
-/

open MeasureTheory UnitAddTorus FourierTransform
open scoped ENNReal

noncomputable section

namespace KineticTheory.AveragingLemma

variable {d : ℕ}

/-- The ambient measure structure on `UnitAddCircle`. -/
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

/-- The space of square-integrable functions `Lp ℂ 2 (volume : Measure (Vel d))`. -/
local notation "L²ᵥ" => Lp ℂ 2 (volume : Measure (Vel d))
/-- The space of square-integrable functions `Lp L²ᵥ 2 (volume : Measure (UnitAddTorus (Fin d)))`.
-/
local notation "L²ₓᵥ" => Lp L²ᵥ 2 (volume : Measure (UnitAddTorus (Fin d)))

/-- The spatial Fourier coefficient of a phase-space (L^2) function as a velocity profile. -/
def torusVelocityMode (f : L²ₓᵥ) (k : Fin d → ℤ) : L²ᵥ :=
  mFourierCoeff (⇑f) k

/-- The spatial Fourier modes preserve the squared phase-space (L^2) norm. -/
theorem tsum_enorm_sq_torusVelocityMode (f : L²ₓᵥ) :
    (∑' k, ‖torusVelocityMode f k‖ₑ ^ 2) = ‖f‖ₑ ^ 2 :=
  tsum_enorm_sq_mFourierCoeff f

/-- The norm convention uses spatial frequency (k) in the multiplier (|k|^s).
The transport equation itself uses the Fourier symbol (2πi,vcdot k). -/
def torusWaveVector (k : Fin d → ℤ) : Vel d :=
  WithLp.toLp 2 (fun i => (k i : ℝ))

/-- The stationary transport equation tested against each spatial Fourier
mode and Schwartz velocity tests. -/
def IsWeakPeriodicStationaryTransport (f g : L²ₓᵥ) : Prop :=
  ∀ k, IsStationaryTransportMode (torusWaveVector k)
    (torusVelocityMode f k) (torusVelocityMode g k)

/-- The squared homogeneous spatial Sobolev seminorm on periodic phase space. -/
def periodicSpatialEnergy (s : ℝ) (f : L²ₓᵥ) : ℝ≥0∞ :=
  ∑' k, ‖torusWaveVector k‖ₑ ^ (2 * s) * ‖torusVelocityMode f k‖ₑ ^ 2

/-- The squared homogeneous velocity Sobolev seminorm on periodic phase space. -/
def periodicVelocityEnergy (s : ℝ) (f : L²ₓᵥ) : ℝ≥0∞ :=
  ∑' k, velocityFrequencyEnergy s (𝓕 (torusVelocityMode f k) : L²ᵥ)

/-- Bouchut's Proposition 1.1 in the stationary periodic setting.
A weak transport source in (L^2) and (s) homogeneous velocity derivatives
control (s/(1+s)) homogeneous spatial derivatives. The estimate is stated
in squared norms to accommodate all weak (L^2) inputs. -/
theorem periodicSpatialEnergy_le_of_weakStationaryTransport
    {s : ℝ} (hs : 0 < s) {f g : L²ₓᵥ} (hfg : IsWeakPeriodicStationaryTransport f g)
    (hf : periodicVelocityEnergy s f ≠ ⊤) :
    periodicSpatialEnergy (s / (1 + s)) f ≤
      11 * (periodicVelocityEnergy s f ^ (1 / (1 + s)) *
        (‖g‖ₑ ^ 2 : ℝ≥0∞) ^ (s / (1 + s))) := by
  have hV :
      (∫⁻ k, velocityFrequencyEnergy s (𝓕 (torusVelocityMode f k) : L²ᵥ)
        ∂Measure.count) ≠ ⊤ := by
    rwa [lintegral_count]
  have hG : (∫⁻ k, ‖torusVelocityMode g k‖ₑ ^ 2 ∂Measure.count) ≠ ⊤ := by
    rw [lintegral_count, tsum_enorm_sq_torusVelocityMode]
    exact ENNReal.pow_ne_top (by simp)
  have h := lintegral_spatialFrequencyEnergy_le_of_transport hs
    (τ := fun _ => 0) (k := torusWaveVector) (f := torusVelocityMode f) (g := torusVelocityMode g)
    (μ := Measure.count) (Filter.Eventually.of_forall hfg) Measurable.of_discrete.aemeasurable hV hG
  simpa only [lintegral_count, tsum_enorm_sq_torusVelocityMode, periodicSpatialEnergy,
    periodicVelocityEnergy] using h

end KineticTheory.AveragingLemma

import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.FrozenWeakEquation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.RealStructure
import PDEResearchLib.Toolkit.MeasureTheory.Lp.L2NormSqIntegral

/-! # The bounded limit of the projected frozen solutions -/

open MeasureTheory Filter Set PDEResLib WeakConv
open scoped NNReal ENNReal SchwartzMap Topology PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

local notation "Λ" => (Fin 3 → ℤ)
local notation "S" => 𝓢(Vel 3, ℂ)
local notation "Y[" s "," m "," k "]" => PhaseSobolev.realSubmodule s m k

/-- Inclusion between the real weighted phase spaces preserves the
velocity distributions of every derivative component. -/
def realPhaseInclusion {s t k l : ℝ} (m₀ : ℝ≥0) (hs : s ≤ t) (hk : k ≤ l) :
    Y[t, m₀, l] →L[ℝ] Y[s, m₀, k] := by
  let A := PhaseSobolev.inclusion (m₀ := m₀) hs hk
  have h (u : Y[t, m₀, l]) : (A u.val).IsReal := by
    intro a
    filter_upwards [u.val.toDistribution_derivative_inclusion hs hk a, u.property a] with x hx hr
    exact hx.symm ▸ hr
  refine
    { toFun := fun u => ⟨A u.val, h u⟩
      map_add' := fun u v => Subtype.ext (A.map_add u.val v.val)
      map_smul' := fun c u => Subtype.ext (A.map_smul (c : ℂ) u.val)
      cont := (A.continuous.comp continuous_subtype_val).subtype_mk _ }

/-- Successive inclusions give the same spatial and velocity distributions
as the inclusion that lowers both indices at once. -/
theorem PhaseSobolev.inclusion_comp_apply {r s t k l w : ℝ} {m₀ : ℝ≥0}
    (hrs : r ≤ s) (hst : s ≤ t) (hkl : k ≤ l) (hlw : l ≤ w)
    (u : PhaseSobolev t m₀ w) :
    PhaseSobolev.inclusion hrs hkl (PhaseSobolev.inclusion hst hlw u) =
      PhaseSobolev.inclusion (hrs.trans hst) (hkl.trans hlw) u := by
  apply PhaseSobolev.derivative_none_injective r m₀ k
  apply Lp.ext
  filter_upwards [(PhaseSobolev.inclusion hst hlw u).toDistribution_derivative_inclusion hrs hkl
      none, u.toDistribution_derivative_inclusion hst hlw none,
    u.toDistribution_derivative_inclusion (hrs.trans hst) (hkl.trans hlw) none] with x h₁ h₂ h₃
  exact WeightedBesselPotentialSpace.toDistribution_injective (h₁.trans (h₂.trans h₃.symm))

/-- The real-linear zeroth component used in the lower-weight convergence. -/
def realTopComponent (m₀ : ℝ≥0) (k : ℝ) :
    Y[0, m₀, k] →L[ℝ] PhaseL2 0 (derivativeWeight m₀ k none) := by
  let C := PhaseSobolev.derivative (s := 0) (m₀ := m₀) (k := k) none
  refine
    { toFun := fun u => C u.val
      map_add' := fun u v => C.map_add u.val v.val
      map_smul' := fun c u => by
        change C ((c : ℂ) • u.val) = (c : ℂ) • C u.val
        exact C.map_smul _ _
      cont := C.continuous.comp continuous_subtype_val }

/-- The pointwise representative of a time-`L²` function, as a function of time. -/
def timeL2Value {E : Type*} [NormedAddCommGroup E] {ν : Measure ℝ}
    (u : Lp E 2 ν) : ℝ → E := u

end KineticTheory.Boltzmann.AMSY

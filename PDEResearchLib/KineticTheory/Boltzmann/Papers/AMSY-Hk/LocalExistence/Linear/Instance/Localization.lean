import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Instance.EnergySpace
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».GlobalExistence.Polynomial.SpatialAbsorption
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».GlobalExistence.Polynomial.CutoffForm

/-! # Localization absorbs the constant background term in the forward Gårding inequality -/

open PDEResLib MeasureTheory
open scoped NNReal InnerProductSpace RealInnerProductSpace PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY


local notation "Y[" m "," k "]" => RealPhaseSobolev 0 m k
local notation "E[" m "," k "]" => ForwardEnergySpace 0 m k

private def forwardLocalizationInPhase {m₀ : ℝ≥0} {k : ℝ}
    (R : ℕ) (hk : 0 ≤ k - 2 * m₀) : Y[m₀, k] →L[ℝ] Y[m₀, k] :=
  RealPhaseSobolev.restrictL ((gaussianSpatialEmbedding m₀ k).comp (gaussianSpatialCutoff R hk))
    fun _ hu => gaussianEmbeddedCutoff_isReal R hk hu

/-- Multiplication by the velocity cutoff in the real energy pivot. -/
def forwardLocalization {m₀ : ℝ≥0} {k : ℝ} (R : ℕ) (hk : 0 ≤ k - 2 * m₀) :
    E[m₀, k] →L[ℝ] E[m₀, k] :=
  let I := (realForwardEnergyEquiv 0 m₀ k).toContinuousLinearMap
  let J := (realForwardEnergyEquiv 0 m₀ k).symm.toContinuousLinearMap
  I.comp ((forwardLocalizationInPhase R hk).comp J)

/-- Realize the cutoff output in the phase space before taking a physical moment. -/
theorem forwardLocalization_apply_energy {m₀ : ℝ≥0} {k : ℝ}
    (R : ℕ) (hk : 0 ≤ k - 2 * m₀) (u : Y[m₀, k]) :
    let E := realForwardEnergyEquiv 0 m₀ k
    let z := gaussianSpatialEmbedding m₀ k (gaussianSpatialCutoff R hk u.toComplex)
    forwardLocalization R hk (E u) = E (RealPhaseSobolev.ofReal z
      (gaussianEmbeddedCutoff_isReal R hk u.isReal_toComplex)) := by
  intro E z
  let C := forwardLocalizationInPhase R hk
  exact congrArg (fun x => E (C x)) (E.symm_apply_apply u)

/-- The localization is the same weighted pairing used by cutoff absorption in (E1). -/
theorem forwardLocalization_inner_eq {m₀ : ℝ≥0} {k : ℝ}
    (R : ℕ) (hk : 0 ≤ k - 2 * m₀) (u : Y[m₀, k]) :
    let E := realForwardEnergyEquiv 0 m₀ k
    let z := gaussianSpatialEmbedding m₀ k (gaussianSpatialCutoff R hk u.toComplex)
    ⟪forwardLocalization R hk (E u), E u⟫_ℝ =
      (⟪u.toComplex.derivative none, z.derivative none⟫_ℂ +
        ∑ ij : {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2},
          ⟪u.toComplex.derivative (some (.inr ij)), z.derivative (some (.inr ij))⟫_ℂ).re := by
  intro E z
  let C := forwardLocalizationInPhase R hk
  have h : forwardLocalization R hk (E u) = E (C u) :=
    congrArg (fun x => E (C x)) (E.symm_apply_apply u)
  have hp : ⟪forwardLocalization R hk (E u), E u⟫_ℝ = ⟪E u, E (C u)⟫_ℝ :=
    (congrArg (fun x : E[m₀, k] => ⟪x, E u⟫_ℝ) h).trans (real_inner_comm _ _)
  exact hp.trans (inner_realForwardEnergyEquiv u (C u))

/-- The cutoff absorbs a fixed multiple of the pivot energy from the forward
linearization, including the positive rate of the exponential time weight. -/
theorem exists_forwardLocalization_absorption {s γ k c C : ℝ} {m₀ : ℝ≥0}
    (hs : 0 ≤ s) (hγ : 0 < γ) (hc : 0 < c) (hk : 0 ≤ k - 2 * m₀) :
    let I := forwardDissipationToEnergy m₀ k hs hγ.le
    let J := PhaseSobolev.inclusion (s := 0) (t := s) (k := k + γ / 2)
      (l := k + γ / 2) hs le_rfl
    ∃ R : ℕ, ∃ M > (0 : ℝ),
      ∀ u : RealPhaseSobolev s m₀ (k + γ / 2),
        C * ‖I u‖ ^ 2 ≤ c * (J u.toComplex).energy + M * ⟪forwardLocalization R hk (I u), I u⟫_ℝ :=
            by
  intro I J
  have h := exists_weightedSpatialCutoff_absorption (γ := γ) (c := c) (C := C) hγ hc hk
  dsimp only at h
  obtain ⟨R, M, hM, hCut⟩ := h
  refine ⟨R, M, hM, fun u => ?_⟩
  let v := forwardRealInclusion hs (show k ≤ k + γ / 2 by linarith) u
  have hv : PhaseSobolev.inclusion (s := 0) (t := 0) le_rfl
      (show k ≤ k + γ / 2 by linarith) (J u.toComplex) = v.toComplex :=
    PhaseSobolev.inclusion_comp_apply le_rfl hs
      (show k ≤ k + γ / 2 by linarith) le_rfl u.toComplex
  let S (v : PhaseSobolev 0 m₀ k) : ℝ :=
    let z := gaussianSpatialEmbedding m₀ k (gaussianSpatialCutoff R hk v)
    (⟪v.derivative none, z.derivative none⟫_ℂ +
      ∑ ij : {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2},
        ⟪v.derivative (some (.inr ij)), z.derivative (some (.inr ij))⟫_ℂ).re
  let B (x : PhaseSobolev 0 m₀ k) : Prop := C * x.energy ≤ c * (J u.toComplex).energy + M * S x
  have hCutU : B v.toComplex := (congrArg B hv).mp (hCut (J u.toComplex))
  have hl : ‖I u‖ ^ 2 = v.toComplex.energy := norm_sq_realForwardEnergyEquiv v
  have hr : ⟪forwardLocalization R hk (I u), I u⟫_ℝ = S v.toComplex := forwardLocalization_inner_eq
      R hk v
  exact (congrArg (C * ·) hl).le.trans (hCutU.trans_eq
    (congrArg (fun x => c * (J u.toComplex).energy + M * x) hr.symm))

end KineticTheory.Boltzmann.AMSY

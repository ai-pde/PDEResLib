import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Coercivity.MacroProjectionEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Coercivity.LinearizedLeibniz
/-! # Weighted derivatives of the macroscopic projection, AA Lemma 3.1 -/
open MeasureTheory PDEResLib
open scoped ENNReal SchwartzMap LineDeriv
open LineDeriv
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff
local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "I" => HydroIdx 3
local notation "φ" => macroBasisSchwartz (d := 3)
local notation "W" => weightedSchwartzCLM
/-- The velocity projection with its Schwartz range profiles. -/
private def macroSchwartz (f : V → ℝ) : S :=
  ∑ i : I, (∫ v, f v * φ i v) • φ i
/-- The finite synthesis is the usual Maxwellian projection. -/
private theorem macroSchwartz_apply (f : V → ℝ) (v : V) :
    macroSchwartz f v = macroProj 0 1 f v := by
  simp only [macroSchwartz, macroProj, sum_apply, smul_apply,
    smul_eq_mul, macroBasisSchwartz_apply]
/-- Differentiating a finite sum of fixed velocity profiles acts only on its profiles. -/
private theorem velocityDerivatives_sum_smul (directions : List V) (a : I → ℝ) (g : I → S) :
    velocityDerivatives directions (∑ i, a i • g i) =
      ∑ i, a i • velocityDerivatives directions (g i) := by
  induction directions generalizing g with
  | nil => rfl
  | cons e E ih =>
    let L := lineDerivOpCLM ℝ S e
    change velocityDerivatives E (L (∑ i, a i • g i)) =
      ∑ i, a i • velocityDerivatives E (L (g i))
    simp only [map_sum, map_smul]
    exact ih (fun i => L (g i))
/-- The tested velocity derivatives move to the other Schwartz function,
in reverse order. -/
private theorem integral_velocityDerivatives_mul (E : List V) (f g : S) :
    (∫ v, velocityDerivatives E f v * g v) =
      (-1 : ℝ) ^ E.length * ∫ v, f v * velocityDerivatives E.reverse g v := by
  induction E generalizing f g with
  | nil => simp [velocityDerivatives]
  | cons e E ih =>
    change (∫ v, velocityDerivatives E (∂_{e} f : S) v * g v) = _
    rw [ih]
    let q := velocityDerivatives E.reverse g
    have h := SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left (μ := volume) q f e
    have h' : (∫ v, (∂_{e} f : S) v * q v) = -(∫ v, f v * (∂_{e} q : S) v) := by
      simpa only [mul_comm] using h
    rw [show (fun v => (∂_{e} f : S) v * velocityDerivatives E.reverse g v) =
      (fun v => (∂_{e} f : S) v * q v) from rfl, h', List.length_cons, pow_succ]
    simp only [List.reverse_cons, velocityDerivatives, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    dsimp only [q, velocityDerivatives]
    ring
/-- The first projection bound in Lemma 3.1. The derivative and the
polynomial weight act on the fixed Gaussian output profiles. -/
theorem exists_weightedDerivative_macroProjection_le {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (ℓ : ℝ) (E : List V) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : S,
      nonIsotropicEnergy K (W ℓ (velocityDerivatives E (macroSchwartz f))) ≤
        C * eLpNorm (f : V → ℝ) 2 volume ^ 2 := by
  let ψ (i : I) := W ℓ (velocityDerivatives E (φ i))
  obtain ⟨C, hC, hBound⟩ := hK.exists_velocityMomentEnergy_le φ ψ
  refine ⟨C, hC, fun f => ?_⟩
  rw [macroSchwartz, velocityDerivatives_sum_smul, map_sum]
  simp only [map_smul]
  exact hBound f.continuous.measurable
/-- The second projection bound in Lemma 3.1. Integration by parts moves
the velocity derivatives onto the polynomially weighted Gaussian moments. -/
theorem exists_macroProjection_weightedDerivative_le {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (ℓ : ℝ) (E : List V) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : S,
      nonIsotropicEnergy K (macroProj 0 1 (W ℓ (velocityDerivatives E f))) ≤
        C * eLpNorm (f : V → ℝ) 2 volume ^ 2 := by
  let ψ (i : I) := ((-1 : ℝ) ^ E.length) • velocityDerivatives E.reverse (W ℓ (φ i))
  obtain ⟨C, hC, hBound⟩ := hK.exists_velocityMomentEnergy_le ψ φ
  refine ⟨C, hC, fun f => ?_⟩
  have hMoment (i : I) :
      (∫ v, W ℓ (velocityDerivatives E f) v * φ i v) = ∫ v, f v * ψ i v := by
    calc
      _ = ∫ v, velocityDerivatives E f v * W ℓ (φ i) v := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun v => by
          simp only [weightedSchwartzCLM_apply]
          ring
      _ = _ := by
        rw [integral_velocityDerivatives_mul, ← integral_const_mul]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun v => by
          simp only [ψ, smul_apply, smul_eq_mul]
          ring
  have hf : (macroProj 0 1 (W ℓ (velocityDerivatives E f))) =
      fun v => ∑ i : I, (∫ w, f w * ψ i w) * φ i v := by
    funext v
    simp only [macroProj, ← macroBasisSchwartz_apply, hMoment]
  rw [hf]
  exact hBound f.continuous.measurable
end KineticTheory.Boltzmann.AMUXY.AA

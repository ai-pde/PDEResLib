import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».GlobalExistence.Gaussian.ForcedEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».GlobalExistence.Gaussian.Space

/-! # Summing the weighted collision dissipation over spatial modes -/

open Set MeasureTheory Filter PDEResLib
open scoped Topology NNReal ENNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- The Gaussian velocity space in dimension three. -/
local notation "V" => GaussianVelocitySpace 3
/-- The Gaussian phase space in dimension three. -/
local notation "G" => GaussianPhaseSpace 3
/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Modes" => (Fin 3 → ℤ)

/-- If `f` belongs to $L^2$ with respect to `μ`, then `∑ n` belongs to `A, (∫ t, ‖torusModeCoeff V
n (f t)‖ ^ 2 ∂μ) ≤ ∫ t, ‖f t‖ ^ 2 ∂μ`. -/
theorem sum_integral_sq_norm_mode_le {μ : Measure ℝ} {f : ℝ → G}
    (hf : MemLp f 2 μ) (A : Finset Modes) :
    ∑ n ∈ A, (∫ t, ‖torusModeCoeff V n (f t)‖ ^ 2 ∂μ) ≤ ∫ t, ‖f t‖ ^ 2 ∂μ := by
  have hF (n : Modes) : MemLp (fun t => torusModeCoeff V n (f t)) 2 μ :=
    (torusModeCoeff V n).comp_memLp' hf
  have hi (n : Modes) : Integrable (fun t => ‖torusModeCoeff V n (f t)‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (hF n).aestronglyMeasurable).1 (hF n)
  have hfi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  rw [← integral_finset_sum A (fun n _ => hi n)]
  apply integral_mono (integrable_finset_sum A (fun n _ => hi n)) hfi
  intro t
  have h := hasSum_sq_norm_torusModeCoeff (f t)
  exact (h.summable.sum_le_tsum A (fun _ _ => sq_nonneg _)).trans_eq h.tsum_eq

/-- Parseval sums the time-weighted collision dissipation of the forced
Gaussian modes with the same constants as the one-mode inequality. -/
theorem exists_weighted_gaussianSpatial_collisionDifference
    {K : CollisionKernel 3} {s γ a c T lam : ℝ} {B : ℝ≥0}
    (hK : NonCutoff.HasAngularTailBound K s B) (hs₀ : 0 < s) (hs : s < 1)
    (hγ : 0 ≤ γ + 2 * s) (ha : 0 < a) (haπ : a ≤ Real.pi) (hc : 0 < c)
    (hkin : ∀ r > 0, K.kin r = r ^ γ)
    (hang : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ))
    (S : Modes → C0Semigroup ℂ V) (hGen : ∀ n, (S n).generator = modeOperator K n)
    (hS : ∀ n, (S n).IsBound 1 0) (hT : 0 < T) (hlam : 0 ≤ lam)
    {F U : ℝ → G} (hF : IntegrableOn F (Ioo 0 T))
    (hUF : ∀ n, ∀ᵐ t ∂volume.restrict (Ioo 0 T), torusModeCoeff V n (U t) =
      (S n).mild 0 (fun r => torusModeCoeff V n (F r)) t)
    (hF₂ : MemLp (fun t => Real.exp (lam * t) • F t) 2 (volume.restrict (Ioo 0 T)))
    (hU₂ : MemLp (fun t => Real.exp (lam * t) • U t) 2 (volume.restrict (Ioo 0 T))) :
    let μ := volume.restrict (Ioo 0 T)
    ∃ d : Modes → Lp (Lp ℂ 2 K.collisionMeasure) 2 μ,
      (∀ᵐ t ∂μ, ∀ n, (torusModeCoeff V n (Real.exp (lam * t) • U t), d n t) ∈
        (coreCollisionDifferenceOp K).graph) ∧
      HasSum (fun n => ‖d n‖ ^ 2) (∑' n, ‖d n‖ ^ 2) ∧
      (∑' n, ‖d n‖ ^ 2) ≤
        (∫ t, ‖Real.exp (lam * t) • F t‖ ^ 2 ∂μ) / 2 +
        (lam + 1 / 2) * ∫ t, ‖Real.exp (lam * t) • U t‖ ^ 2 ∂μ := by
  intro μ
  let x (n : Modes) (t : ℝ) := torusModeCoeff V n (Real.exp (lam * t) • U t)
  let y (n : Modes) (t : ℝ) := torusModeCoeff V n (Real.exp (lam * t) • F t)
  let Fₙ (n : Modes) (t : ℝ) := torusModeCoeff V n (F t)
  let uₙ (n : Modes) := (S n).mild 0 (Fₙ n)
  have hi (n : Modes) : IntegrableOn (Fₙ n) (Ioo 0 T) :=
    (torusModeCoeff V n).integrable_comp hF
  have hx (n : Modes) : MemLp (x n) 2 μ := (torusModeCoeff V n).comp_memLp' hU₂
  have hy (n : Modes) : MemLp (y n) 2 μ := (torusModeCoeff V n).comp_memLp' hF₂
  have h_real (n : Modes) (r : ℝ) (z : G) :
      torusModeCoeff V n (r • z) = r • torusModeCoeff V n z :=
    ((torusModeCoeff V n).restrictScalars ℝ).map_smul r z
  have hX (n : Modes) : x n =ᵐ[μ] fun t => Real.exp (lam * t) • uₙ n t :=
    (hUF n).mono fun t ht => by
      dsimp only [x]
      rw [h_real, ht]
  have hY (n : Modes) (t : ℝ) : y n t = Real.exp (lam * t) • Fₙ n t := h_real n ..
  have hD (n : Modes) := exists_weighted_mode_collisionDifference hK hs₀ hs hγ ha haπ
    hc hkin hang n (S n) (hGen n) (hS n) hT hlam (hi n)
    ((hy n).ae_eq (ae_of_all _ (hY n))) ((hx n).ae_eq (hX n))
  choose d hd using hD
  have hGraph (n : Modes) : ∀ᵐ t ∂μ, (x n t, d n t) ∈ (coreCollisionDifferenceOp K).graph := by
    filter_upwards [(hd n).1, hX n] with t ht he
    rw [he]
    exact ht
  have hBound (n : Modes) :
      ‖d n‖ ^ 2 ≤ ∫ t, ‖y n t‖ ^ 2 / 2 + (lam + 1 / 2) * ‖x n t‖ ^ 2 ∂μ := by
    apply (hd n).2.trans_eq
    apply integral_congr_ae
    filter_upwards [hX n] with t ht
    rw [hY n t, ht]
  have hBound' (n : Modes) : ‖d n‖ ^ 2 ≤
      (∫ t, ‖y n t‖ ^ 2 ∂μ) / 2 + (lam + 1 / 2) * ∫ t, ‖x n t‖ ^ 2 ∂μ := by
    refine (hBound n).trans_eq ?_
    have hxi := (memLp_two_iff_integrable_sq_norm (hx n).aestronglyMeasurable).1 (hx n)
    have hyi := (memLp_two_iff_integrable_sq_norm (hy n).aestronglyMeasurable).1 (hy n)
    rw [integral_add (hyi.div_const 2) (hxi.const_mul _), integral_div, integral_const_mul]
  let Bnd := (∫ t, ‖Real.exp (lam * t) • F t‖ ^ 2 ∂μ) / 2 +
    (lam + 1 / 2) * ∫ t, ‖Real.exp (lam * t) • U t‖ ^ 2 ∂μ
  have hs (A : Finset Modes) : ∑ n ∈ A, ‖d n‖ ^ 2 ≤ Bnd := by
    refine (Finset.sum_le_sum fun n _ => hBound' n).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    exact add_le_add
      (div_le_div_of_nonneg_right (sum_integral_sq_norm_mode_le hF₂ A) (by norm_num))
      (mul_le_mul_of_nonneg_left (sum_integral_sq_norm_mode_le hU₂ A) (by positivity))
  have hsD := summable_of_sum_le (fun n => sq_nonneg ‖d n‖) hs
  exact ⟨d, ae_all_iff.2 hGraph, hsD.hasSum, Real.tsum_le_of_sum_le (fun n => sq_nonneg ‖d n‖) hs⟩

end KineticTheory.Boltzmann.AMSY

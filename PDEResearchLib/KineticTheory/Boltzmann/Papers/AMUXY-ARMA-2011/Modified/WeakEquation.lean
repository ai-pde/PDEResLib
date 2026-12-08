import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Modified.Gaussian

/-! # The Gaussian-conjugated weak equation with the damping term of (4.3) -/

open Filter MeasureTheory Metric PDEResLib Set
open scoped Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.ARMA

local notation "V" => Vel 3
local notation "Phase" => PhaseSpace 3 3

/-- The unknown `μκ⁻¹ F` in the Gaussian-conjugated equation. -/
def gaussianProfile (ρ κ : ℝ) (F : ℝ → Phase → ℝ) (t : ℝ) (z : Phase) : ℝ :=
  gaussianGauge ρ κ (t, z) * F t z

theorem muKappa_mul_gaussianProfile
    (ρ κ : ℝ) (F : ℝ → Phase → ℝ) (t : ℝ) (z : Phase) :
    muKappa ρ κ t z.2 * gaussianProfile ρ κ F t z = F t z := by
  rw [gaussianProfile, ← mul_assoc, muKappa_mul_gaussianGauge, one_mul]

/-- The velocity pairing of the cutoff modified collision operator at time `t`. -/
def modifiedCutoffWeakCollision (J : CollisionKernel 3) (ρ κ t : ℝ) (f g h : V → ℝ) : ℝ :=
  Cutoff.weakCollision J (fun v => muKappa ρ κ t v * f v)
    (fun v => muKappa ρ κ t v * g v) (fun v => (muKappa ρ κ t v)⁻¹ * h v)

/-- The incoming and outgoing factors in (4.5) after moving the multiplier onto the test. -/
theorem modifiedCutoffWeakCollision_eq_gain_loss (J : CollisionKernel 3) (ρ κ t : ℝ)
    (f g h : V → ℝ) :
    modifiedCutoffWeakCollision J ρ κ t f g h =
      ∫ v : V, ∫ u : V, ∫ σ : sphere (0 : V) 1,
        (J.B (v - u) σ * f u * g v) *
          (muKappa ρ κ t (postVelStar v u σ) * h (postVel v u σ) -
            muKappa ρ κ t u * h v) ∂sphereMeasure 3 := by
  unfold modifiedCutoffWeakCollision Cutoff.weakCollision
  refine integral_congr_ae (ae_of_all _ fun v => integral_congr_ae (ae_of_all _ fun u =>
    integral_congr_ae (ae_of_all _ fun σ => ?_)))
  let μ := muKappa ρ κ t
  let v' := postVel v u σ
  let u' := postVelStar v u σ
  change (J.B (v - u) σ * (μ u * f u) * (μ v * g v)) •
      ((μ v')⁻¹ * h v' - (μ v)⁻¹ * h v) =
    (J.B (v - u) σ * f u * g v) * (μ u' * h v' - μ u * h v)
  have hinv (w : V) : μ w * (μ w)⁻¹ = 1 := mul_inv_cancel₀ (muKappa_pos ρ κ t w).ne'
  have hprod : μ u * μ v = μ u' * μ v' := by
    simpa only [mul_comm] using (muKappa_postVel_mul ρ κ t v u σ (norm_eq_of_mem_sphere σ)).symm
  rw [smul_eq_mul]
  calc
    _ = (J.B (v - u) σ * f u * g v) *
        ((μ u * μ v * (μ v')⁻¹) * h v' - μ u * (μ v * (μ v)⁻¹) * h v) := by ring
    _ = _ := by rw [hprod, mul_assoc (μ u'), hinv, hinv, mul_one, mul_one]

/-- Integrate the modified collision form over the spatial variable. -/
def modifiedCutoffPhaseCollision (K : CollisionKernel 3) (ε ρ κ t : ℝ)
    (f g h : Phase → ℝ) : ℝ :=
  ∫ x : V, modifiedCutoffWeakCollision (K.angularTruncation ε) ρ κ t
    (fun v => f (x, v)) (fun v => g (x, v)) (fun v => h (x, v))

/-- The weak formulation of (4.3), with the collision term defined by angular truncation. -/
def IsWeakGaussianSolution (K : CollisionKernel 3) (T ρ κ : ℝ) (g₀ : Phase → ℝ)
    (g : ℝ → Phase → ℝ) : Prop :=
  Measurable g₀ ∧ Measurable (fun y : ℝ × Phase => g y.1 y.2) ∧
    ∀ φ : PhysicalTest T,
      let ν := volume.restrict (Ioo 0 T)
      let S (t : ℝ) := ∫ z, g t z *
        (φ.freeDerivative t z - κ * (1 + ‖z.2‖ ^ 2) * φ.toFun (t, z))
      let I (z : Phase) := g₀ z * φ.toFun (0, z)
      let Q (ε t : ℝ) := modifiedCutoffPhaseCollision K ε ρ κ t (g t) (g t)
        (fun z => φ.toFun (t, z))
      Integrable S ν ∧ Integrable I ∧ (∀ ε > 0, Integrable (Q ε) ν) ∧
        Tendsto (fun ε => ∫ t, Q ε t ∂ν) (𝓝[>] 0) (𝓝 (-(∫ t, S t ∂ν) - ∫ z, I
          z))

private theorem cutoffPhaseCollision_mulGaussianGauge {T : ℝ} (φ : PhysicalTest T)
    (K : CollisionKernel 3) (ρ κ ε t : ℝ) (F : ℝ → Phase → ℝ) :
    cutoffPhaseCollision K ε (F t) (fun z => (φ.mulGaussianGauge ρ κ).toFun (t, z)) =
      modifiedCutoffPhaseCollision K ε ρ κ t (gaussianProfile ρ κ F t)
        (gaussianProfile ρ κ F t) (fun z => φ.toFun (t, z)) := by
  unfold cutoffPhaseCollision modifiedCutoffPhaseCollision modifiedCutoffWeakCollision
  apply integral_congr_ae (ae_of_all _ fun x => ?_)
  have hF : (fun v => muKappa ρ κ t v * gaussianProfile ρ κ F t (x, v)) =
      fun v => F t (x, v) := funext fun v =>
        muKappa_mul_gaussianProfile ρ κ F t (x, v)
  rw [hF]
  have ht : (fun v => (φ.mulGaussianGauge ρ κ).toFun (t, (x, v))) =
      fun v => (muKappa ρ κ t v)⁻¹ * φ.toFun (t, (x, v)) := by
    funext v
    change gaussianGauge ρ κ (t, (x, v)) * φ.toFun (t, (x, v)) = _
    rw [muKappa, Real.exp_neg, inv_inv]
    rfl
  rw [ht]

/-- Equation (4.3) follows from (1.1) by testing the physical weak equation with the inverse
Gaussian times the test. Compact support permits the multiplication for all rates. -/
theorem IsWeakSolutionF.isWeakGaussianSolution {K : CollisionKernel 3} {T : ℝ}
    {F₀ : Phase → ℝ} {F : ℝ → Phase → ℝ} (hF : IsWeakSolutionF K T F₀ F) (ρ κ :
      ℝ) :
    IsWeakGaussianSolution K T ρ κ
      (fun z => gaussianGauge ρ κ (0, z) * F₀ z) (gaussianProfile ρ κ F) := by
  obtain ⟨h₀, hm, htest⟩ := hF
  have hg := (contDiff_gaussianGauge ρ κ).continuous.measurable
  refine ⟨(hg.comp (measurable_const.prodMk measurable_id)).mul h₀, hg.mul hm, fun φ => ?_⟩
  obtain ⟨iS, iI, iQ, h⟩ := htest (φ.mulGaussianGauge ρ κ)
  have hS (t : ℝ) (z : Phase) : F t z * (φ.mulGaussianGauge ρ κ).freeDerivative t z =
      gaussianProfile ρ κ F t z *
        (φ.freeDerivative t z - κ * (1 + ‖z.2‖ ^ 2) * φ.toFun (t, z)) := by
    rw [freeDerivative_mulGaussianGauge, gaussianProfile]
    ring
  have hI (z : Phase) : F₀ z * (φ.mulGaussianGauge ρ κ).toFun (0, z) =
      (gaussianGauge ρ κ (0, z) * F₀ z) * φ.toFun (0, z) := by
    change F₀ z * (gaussianGauge ρ κ (0, z) * φ.toFun (0, z)) = _
    ring
  exact ⟨by simpa only [hS] using iS, by simpa only [hI] using iI,
    by simpa only [cutoffPhaseCollision_mulGaussianGauge] using iQ,
    by simpa only [hS, hI, cutoffPhaseCollision_mulGaussianGauge] using h⟩

/-- Multiplying a solution of (4.3) by its Gaussian gives a physical weak solution. -/
theorem IsWeakGaussianSolution.isWeakSolutionF {K : CollisionKernel 3} {T ρ κ : ℝ}
    {g₀ : Phase → ℝ} {g : ℝ → Phase → ℝ} (hg : IsWeakGaussianSolution K T ρ κ g₀ g) :
    IsWeakSolutionF K T (fun z => muKappa ρ κ 0 z.2 * g₀ z)
      (fun t z => muKappa ρ κ t z.2 * g t z) := by
  obtain ⟨hm₀, hm, htest⟩ := hg
  have hμ (t : ℝ) (z : Phase) : gaussianGauge (-ρ) (-κ) (t, z) = muKappa ρ κ t z.2 := by
    unfold gaussianGauge muKappa
    congr 1
    ring
  have hμm : Measurable (fun y : ℝ × Phase => muKappa ρ κ y.1 y.2.2) := by
    rw [← show gaussianGauge (-ρ) (-κ) = _ from funext fun y => hμ y.1 y.2]
    exact (contDiff_gaussianGauge (-ρ) (-κ)).continuous.measurable
  refine ⟨(hμm.comp (measurable_const.prodMk measurable_id)).mul hm₀, hμm.mul hm, fun φ => ?_⟩
  obtain ⟨iS, iI, iQ, h⟩ := htest (φ.mulGaussianGauge (-ρ) (-κ))
  have hTest (t : ℝ) (z : Phase) :
      (φ.mulGaussianGauge (-ρ) (-κ)).toFun (t, z) =
        muKappa ρ κ t z.2 * φ.toFun (t, z) := by
    change gaussianGauge (-ρ) (-κ) (t, z) * φ.toFun (t, z) = _
    rw [hμ]
  have hS (t : ℝ) (z : Phase) : g t z * ((φ.mulGaussianGauge (-ρ) (-κ)).freeDerivative t z -
      κ * (1 + ‖z.2‖ ^ 2) * (φ.mulGaussianGauge (-ρ) (-κ)).toFun (t, z)) =
      (muKappa ρ κ t z.2 * g t z) * φ.freeDerivative t z := by
    rw [freeDerivative_mulGaussianGauge, hμ, hTest]
    ring
  have hI (z : Phase) : g₀ z * (φ.mulGaussianGauge (-ρ) (-κ)).toFun (0, z) =
      (muKappa ρ κ 0 z.2 * g₀ z) * φ.toFun (0, z) := by
    rw [hTest]
    ring
  have hQ (ε t : ℝ) : modifiedCutoffPhaseCollision K ε ρ κ t (g t) (g t)
      (fun z => (φ.mulGaussianGauge (-ρ) (-κ)).toFun (t, z)) =
      cutoffPhaseCollision K ε (fun z => muKappa ρ κ t z.2 * g t z) (fun z => φ.toFun (t, z)) := by
    unfold modifiedCutoffPhaseCollision cutoffPhaseCollision modifiedCutoffWeakCollision
    apply integral_congr_ae (ae_of_all _ fun x => ?_)
    congr 1
    funext v
    change (muKappa ρ κ t v)⁻¹ * (φ.mulGaussianGauge (-ρ) (-κ)).toFun (t, (x, v)) =
      φ.toFun (t, (x, v))
    rw [hTest, ← mul_assoc, inv_mul_cancel₀ (muKappa_pos ρ κ t v).ne', one_mul]
  exact ⟨by simpa only [hS] using iS, by simpa only [hI] using iI,
    by simpa only [hQ] using iQ, by simpa only [hS, hI, hQ] using h⟩

end KineticTheory.Boltzmann.AMUXY.ARMA

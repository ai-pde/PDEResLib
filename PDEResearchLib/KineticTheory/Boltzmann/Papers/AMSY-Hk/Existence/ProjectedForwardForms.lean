import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.AdjointResidualSum
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.ProjectedVelocityForms
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.ProjectedDensity
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Energy.EnergyPivot

/-! # Transport and viscosity in the finite forward equation -/

open MeasureTheory PDEResLib Set
open scoped SchwartzMap NNReal PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Λ" => (Fin 3 → ℤ)
/-- The weighted velocity Bessel potential space `WeightedBesselPotentialSpace (Vel 3) ℂ`. -/
local notation "H" => WeightedBesselPotentialSpace (Vel 3) ℂ
/-- Complex Schwartz functions on `Vel 3`. -/
local notation "S" => 𝓢(Vel 3, ℂ)
/-- Ordered pairs of coordinate indices for the distinct second derivatives. -/
local notation "Second" => Subtype (fun ij : Fin 3 × Fin 3 => Prod.fst ij ≤ Prod.snd ij)
/-- The weighted jet space `WeightedJet 1 m (k + 3 * m)`. -/
local notation "U[" m "," k "]" => WeightedJet 1 m (k + 3 * m)
/-- Local notation for `derivativeWeight m (k + 3 * m) a`. -/
local notation "p[" m "," k "," a "]" => derivativeWeight m (k + 3 * m) a

open scoped PhaseReal

/-- Pullback of a continuous bilinear form along `A` in both arguments. -/
private def pullbackForm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] F) (B : F →L[ℝ] StrongDual ℝ F) : E →L[ℝ] StrongDual ℝ E :=
  ((ContinuousLinearMap.compL ℝ E F ℝ).flip A).comp (B.comp A)

set_option maxHeartbeats 620000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The velocity Fourier coefficient of a viscous trial component at its derivative weight. -/
private def viscousComponentCoeff {m₀ : ℝ≥0} {k : ℝ} (a : SpatialDerivative) (n : Λ) :
    U[m₀, k] →L[ℝ] H 1 p[m₀, k, a] 2 :=
  let w := p[m₀, k, a]
  let F : U[m₀, k] →L[ℂ] H 1 w 2 := (phaseFourierCoeff 1 w n).comp (WeightedJet.component a)
  { toFun := F
    map_add' := F.map_add
    map_smul' := fun c f => by
      change F ((c : ℂ) • f) = (c : ℂ) • F f
      exact F.map_smul _ _
    cont := F.continuous }

/-- Sum of the zeroth and second-order velocity forms over a finite set of modes. -/
private def sumVelocityForms {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Finset Λ) (L : SpatialDerivative → Λ → E →L[ℝ] StrongDual ℝ E) :
    E →L[ℝ] StrongDual ℝ E :=
  ∑ n ∈ A, (L none n + ∑ a : Second, L (some (.inr a)) n)

/-- `sumVelocityForms A L u v` expands as the sum `∑ n ∈ A, (L none n u v + ∑ a : Second, L (some
(.inr a)) n u v)`. -/
private theorem sumVelocityForms_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Finset Λ) (L : SpatialDerivative → Λ → E →L[ℝ] StrongDual ℝ E) (u v : E) :
    sumVelocityForms A L u v =
      ∑ n ∈ A, (L none n u v + ∑ a : Second, L (some (.inr a)) n u v) := by
  simp only [sumVelocityForms, sum_apply, add_apply]

set_option maxHeartbeats 620000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The continuous transport form on the finite spatial frequencies. -/
def projectedTransport {m₀ : ℝ≥0} {k : ℝ} (A : Finset Λ) (hr : 1 ≤ 2 * (3 * (m₀ : ℝ))) :
    U[m₀, k] →L[ℝ] StrongDual ℝ U[m₀, k] :=
  sumVelocityForms A fun a n =>
    pullbackForm (viscousComponentCoeff a n) (projectedTransportMode p[m₀, k, a] hr n)

set_option maxHeartbeats 620000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The continuous viscosity form of (7.5) on the finite spatial frequencies. -/
def projectedViscosity {m₀ : ℝ≥0} {k : ℝ} (A : Finset Λ) (lam : ℝ) :
    U[m₀, k] →L[ℝ] StrongDual ℝ U[m₀, k] :=
  sumVelocityForms A fun a n =>
    pullbackForm (viscousComponentCoeff a n) (projectedViscosityVelocity p[m₀, k, a] lam)

/-- If `∀ a n, L a n u u = 0`, then `sumVelocityForms A L u u` vanishes. -/
private theorem sumVelocityForms_diag_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (A : Finset Λ)
    (L : SpatialDerivative → Λ → E →L[ℝ] StrongDual ℝ E) (u : E)
    (hL : ∀ a n, L a n u u = 0) : sumVelocityForms A L u u = 0 := by
  rw [sumVelocityForms_apply]
  simp only [hL, Finset.sum_const_zero, add_zero]

set_option maxHeartbeats 480000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- If `1 ≤ 2 * (3 * (m₀ : ℝ))`, then `projectedTransport A hr u u` vanishes. -/
theorem projectedTransport_diag {m₀ : ℝ≥0} {k : ℝ} (A : Finset Λ)
    (hr : 1 ≤ 2 * (3 * (m₀ : ℝ))) (u : U[m₀, k]) :
    projectedTransport A hr u u = 0 :=
  sumVelocityForms_diag_zero A (fun a n =>
    pullbackForm (viscousComponentCoeff a n) (projectedTransportMode p[m₀, k, a] hr n))
    u (fun a n => projectedTransportMode_diag _ hr n (viscousComponentCoeff a n u))

/-- If `∀ n ∉ A, phaseFourierCoeff s w n u = 0`, then the squared norm of `u` expands as the sum
`∑ n ∈ A, ‖phaseFourierCoeff s w n u‖ ^ 2`. -/
private theorem norm_sq_phase_eq_sum_of_supported {s w : ℝ} (A : Finset Λ) (u : PhaseL2 s w)
    (hu : ∀ n ∉ A, phaseFourierCoeff s w n u = 0) :
    ‖u‖ ^ 2 = ∑ n ∈ A, ‖phaseFourierCoeff s w n u‖ ^ 2 := by
  have h := UnitAddTorus.hasSum_sq_norm_mFourierCoeff u
  simp only [← phaseFourierCoeff_eq] at h
  rw [← h.tsum_eq]
  exact tsum_eq_sum (fun n hn => by simp [hu n hn])

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- If `∀ a : SpatialDerivative, 1 + p[m₀, k, a] ^ 2 ≤ lam`, then `u.val.val.energy` is bounded
above by `projectedViscosity A lam u.val.val u.val.val`. -/
theorem projectedViscosity_energy_le {m₀ : ℝ≥0} {k lam : ℝ} (A : Finset Λ)
    (hlam : ∀ a : SpatialDerivative, 1 + p[m₀, k, a] ^ 2 ≤ lam)
    (u : realFiniteFourierSpace 1 m₀ (k + 3 * m₀) A) :
    u.val.val.energy ≤ projectedViscosity A lam u.val.val u.val.val := by
  let f := u.val.val
  have hz (a : SpatialDerivative) (n : Λ) (hn : n ∉ A) :
      phaseFourierCoeff 1 p[m₀, k, a] n (f.component a) = 0 := by
    apply WeightedBesselPotentialSpace.toDistribution_injective
    rw [f.toDistribution_phaseFourierCoeff_component,
      (mem_realFiniteFourierSpace_iff u.val).1 u.property n hn,
      WeightedBesselPotentialSpace.toDistribution_zero, smul_zero,
      WeightedBesselPotentialSpace.toDistribution_zero]
  have hform := sumVelocityForms_apply A (fun a n =>
    pullbackForm (viscousComponentCoeff a n) (projectedViscosityVelocity p[m₀, k, a] lam))
    f f
  refine le_trans ?_ hform.ge
  have he (a : SpatialDerivative) : ‖f.component a‖ ^ 2 =
      ∑ n ∈ A, ‖viscousComponentCoeff a n f‖ ^ 2 :=
    norm_sq_phase_eq_sum_of_supported A (f.component a) (hz a)
  change f.energy ≤ _
  simp only [WeightedJet.energy, he]
  rw [Finset.sum_comm (s := Finset.univ) (t := A), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun n _ => add_le_add (projectedViscosityVelocity_le (hlam none) _)
    (Finset.sum_le_sum fun a _ => projectedViscosityVelocity_le (hlam (some (.inr a))) _)

/-- Local notation for `SchwartzMap.smulLeftCLM ℂ (bracketWeight w)`. -/
local notation "W[" w "]" => SchwartzMap.smulLeftCLM ℂ (bracketWeight w)

set_option maxHeartbeats 550000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Summing the velocity forms over derivative components and modes recovers the real moments of
the transformed adjoint tests. -/
private theorem sumVelocityForms_eq_moments {m₀ : ℝ≥0} {k : ℝ} (A : Finset Λ)
    (I : U[m₀, k] →L[ℂ] WeightedJet 0 m₀ k)
    (hI : ∀ u n, (phaseFourierCoeff 0 _ n ((I u).component none)).toDistribution =
      (phaseFourierCoeff 1 _ n (u.component none)).toDistribution)
    (Op : Λ → S →L[ℂ] S)
    (B : ∀ (a : SpatialDerivative) (_n : Λ), H 1 p[m₀, k, a] 2
      →L[ℝ] StrongDual ℝ (H 1 p[m₀, k, a] 2))
    (hB : ∀ a n u (ψ : S), B a n u (WeightedBesselPotentialSpace.ofSchwartz ψ) =
      (u.toDistribution ((Op n) (W[2 * derivativeWeight m₀ k a] (SchwartzMap.conjCLM ψ)))).re)
    (u v : U[m₀, k]) (ψ : Λ → S) (hv : HasSchwartzTopCoeffs v ψ) :
    sumVelocityForms A (fun a n => pullbackForm (viscousComponentCoeff a n) (B a n)) u v =
      ∑ n ∈ A, ((I u).moment n (Op n (weightedAdjointModeTest m₀ k n (ψ n)))).re := by
  have hc (a : SpatialDerivative) (n : Λ) :
      pullbackForm (viscousComponentCoeff a n) (B a n) u v =
        ((I u).moment n (Op n (adjointComponentTest m₀ k a n (ψ n)))).re := by
    let L := viscousComponentCoeff (m₀ := m₀) (k := k) a n
    have hp : L v = WeightedBesselPotentialSpace.ofSchwartz (a.symbol n • ψ n) :=
      phaseFourierCoeff_ofSchwartz_derivative v a n (ψ n) (by
        apply WeightedBesselPotentialSpace.toDistribution_injective
        rw [WeightedBesselPotentialSpace.toDistribution_ofSchwartz]
        exact hv n)
    have hD : (L u).toDistribution = a.symbol n •
        (phaseFourierCoeff 0 _ n ((I u).component none)).toDistribution := by
      change (phaseFourierCoeff 1 _ n (u.component a)).toDistribution = _
      rw [u.toDistribution_phaseFourierCoeff_component, ← hI u n]
    change B a n (L u) (L v) = _
    rw [hp, hB, hD]
    let M := separatedMomentOnTest (I u) n
    simp only [adjointComponentTest, (Op n).map_smul, smul_apply]
    let τ := Op n (W[2 * derivativeWeight m₀ k a] (SchwartzMap.conjCLM (a.symbol n • ψ n)))
    change ((a.symbol n) • M τ).re = (M ((a.symbol n) • τ)).re
    exact congrArg Complex.re (M.map_smul (a.symbol n) τ).symm
  have hsum (n : Λ) :
      (pullbackForm (viscousComponentCoeff none n) (B none n) u v) +
        (∑ a : Second, pullbackForm (viscousComponentCoeff (some (.inr a)) n)
          (B (some (.inr a)) n) u v) =
      ((I u).moment n (Op n (weightedAdjointModeTest m₀ k n (ψ n)))).re := by
    let M := separatedMomentOnTest (I u) n
    let L := M.comp (Op n)
    change _ = (L (weightedAdjointModeTest m₀ k n (ψ n))).re
    rw [weightedAdjointModeTest, map_add, map_sum, Complex.add_re, Complex.re_sum]
    exact congrArg₂ (· + ·) (hc none n) (Finset.sum_congr rfl fun a _ => hc (some (.inr a)) n)
  exact (sumVelocityForms_apply A _ u v).trans (Finset.sum_congr rfl fun n _ => hsum n)

set_option maxHeartbeats 550000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The projected transport pairing on a finite Fourier test is the sum of its real transport
moments. -/
theorem projectedTransport_eq_moments {m₀ : ℝ≥0} {k : ℝ} (A : Finset Λ)
    (hr : 1 ≤ 2 * (3 * (m₀ : ℝ))) :
    let I := WeightedJet.inclusion (m₀ := m₀) (s := 0) (t := 1) (k := k) (l := k + 3 * m₀)
      (by norm_num) (le_add_of_nonneg_right (by positivity))
    ∀ (u v : U[m₀, k]) (ψ : Λ → S), HasSchwartzTopCoeffs v ψ →
      projectedTransport A hr u v =
        ∑ n ∈ A, ((I u).moment n (transportTest n (weightedAdjointModeTest m₀ k n (ψ n)))).re := by
  intro I u v ψ hv
  have h := sumVelocityForms_eq_moments A I
    (fun u n => WeightedJet.toDistribution_coeff_inclusion (by norm_num)
      (le_add_of_nonneg_right (by positivity)) u none n)
    transportSchwartz (fun a n => projectedTransportMode p[m₀, k, a] hr n)
    (fun a n f φ => by
      rw [← transportTest_eq_transportSchwartz]
      exact projectedTransportMode_eq_test (w := derivativeWeight m₀ k a)
        (by unfold derivativeWeight; ring) hr n f φ)
    u v ψ hv
  simp_rw [transportTest_eq_transportSchwartz]
  exact h

set_option maxHeartbeats 550000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The projected viscous pairing on a finite Fourier test is the sum of its real viscosity
moments. -/
theorem projectedViscosity_eq_moments {m₀ : ℝ≥0} {k : ℝ} (A : Finset Λ) (lam : ℝ) :
    let I := WeightedJet.inclusion (m₀ := m₀) (s := 0) (t := 1) (k := k) (l := k + 3 * m₀)
      (by norm_num) (le_add_of_nonneg_right (by positivity))
    ∀ (u v : U[m₀, k]) (ψ : Λ → S), HasSchwartzTopCoeffs v ψ →
      projectedViscosity A lam u v =
        ∑ n ∈ A, ((I u).moment n
          (viscosityTest m₀ lam (weightedAdjointModeTest m₀ k n (ψ n)))).re := by
  intro I u v ψ hv
  have h := sumVelocityForms_eq_moments A I
    (fun u n => WeightedJet.toDistribution_coeff_inclusion (by norm_num)
      (le_add_of_nonneg_right (by positivity)) u none n)
    (fun _ => viscosityTestCLM m₀ lam) (fun a _ => projectedViscosityVelocity p[m₀, k, a] lam)
    (fun a _ f φ => by
      rw [viscosityTestCLM_apply]
      exact projectedViscosityVelocity_eq_test (w := derivativeWeight m₀ k a)
        (by unfold derivativeWeight; ring) f φ)
    u v ψ hv
  simp only [viscosityTestCLM_apply] at h
  exact h

end KineticTheory.Boltzmann.AMSY

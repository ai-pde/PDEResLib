import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Frozen.Iteration.IterationParameters

import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Frozen.Bounds.FrozenControl

/-!
# The coefficient records in the frozen nonlinear iteration

Every frozen input in the time-energy ball provides framework data for (5.1). This file bundles the
properties that the iteration uses, notably that all records share the time interval, the Gårding
constant, a common bound on the energy exponent, the inclusions and the transport pairing, so that
the solutions for different inputs can be compared.

## Main results

* `FrozenIterationData`: the bundled identities.
* `exists_frozenIterationData_of_shift`, `exists_frozenIterationData`: every input in the ball
  supplies such a record.
-/

open Filter MeasureTheory PDEResLib Set TimeDependent
open scoped ENNReal RealInnerProductSpace

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "Idx" => PhaseMultiIndex 3 3
local notation "w" => ContinuousWeight.bracketRpow (Vel 3)
local notation "H" => fun N M p => PhaseSobolevSpace (derivativeOrders N M) (w ∘ p)
local notation "W" => fun K N M p => PhaseDissipationSpace K (derivativeOrders N M) (w ∘ p)
local notation "V" => RegularizedTestSpace
local notation "Data" => fun K N M p => LinearEvolutionData (V N M p) (W K N M p) (H N M p)
local notation "D" => phaseCollisionNorm

/-- The identities satisfied by the frozen coefficient record. The
inclusions and transport pairing are shared by all frozen inputs. -/
structure FrozenIterationData {K : CollisionKernel 3} {N M : ℕ} {p : Idx → ℝ}
    (ht : IsTransportWeight p) (T c R : ℝ)
    (L₁ : W K N M p →L[ℝ] W K N M p →L[ℝ] ℝ)
    (Γ : W K N M p →L[ℝ] W K N M p →L[ℝ] W K N M p →L[ℝ] ℝ)
    (f : ℝ → W K N M p) (P : Data K N M p) : Prop where
  /-- Common time horizon. -/
  time_eq : P.T = T
  /-- Inclusion of the dissipation graph in the energy space. -/
  inc_eq : P.incWH = PhaseDissipationSpace.toEnergy
  /-- Inclusion of the regularized test domain in the energy space. -/
  test_eq : P.ι = regularizedToEnergy N M p
  /-- The fixed coercivity constant. -/
  garding_eq : P.gardingConst = c
  /-- The common bound on the energy exponent. -/
  rate_le : P.backwardRate 0 0 ≤ R
  /-- Agreement with the transport operator on the common domain. -/
  skew_eq : ∀ v u, -P.skewForm v (P.ι u) = ⟪regularizedTransport ht u, P.ι v⟫
  /-- The varying coefficient of the frozen equation. -/
  form_eq : ∀ t u v, P.gardingForm t u v = L₁ u (P.incVW v) - Γ (f t) u (P.incVW v)

/-- The time measure of a frozen record is Lebesgue measure on `(0, T)`. -/
theorem FrozenIterationData.measure_eq {K : CollisionKernel 3} {N M : ℕ}
    {p : Idx → ℝ} {ht : IsTransportWeight p} {T c R : ℝ}
    {L₁ : W K N M p →L[ℝ] W K N M p →L[ℝ] ℝ}
    {Γ : W K N M p →L[ℝ] W K N M p →L[ℝ] W K N M p →L[ℝ] ℝ}
    {f : ℝ → W K N M p} {P : Data K N M p}
    (hP : FrozenIterationData ht T c R L₁ Γ f P) :
    P.μ = volume.restrict (Ioo 0 T) := by
  change volume.restrict _ = _
  rw [hP.time_eq]

/-- A field of time-energy size at most `r` has `∫ D(f(t))² dt ≤ r²`, where `D` is the collision
(dissipation) norm. This bounds the integrable Gårding coefficient. -/
private theorem integrated_collisionNorm_le
    {K : CollisionKernel 3} {I : PhaseDerivativeSet 3 3} {wt : PhaseWeight 3 3}
    {μ : Measure ℝ} {f : ℝ → PhaseDissipationSpace K I wt}
    (hf : MemLp f 2 μ) {r : ℝ} (hr : 0 ≤ r)
    (hR : phaseTimeEnergySize μ f ≤ ENNReal.ofReal r) :
    (∫ t, D (f t) ^ 2 ∂μ) ≤ r ^ 2 := by
  have he := ((phaseTimeEnergySize_eq_le μ f _).mp hR).2
  have hI := ((memLp_two_iff_integrable_sq_norm hf.1).1 hf)
  let J := (WithLp.sndL 2 ℝ _ _).comp
    (PhaseDissipationSpace.coordinatesIsometry
      (K := K) (I := I) (weight := wt)).toContinuousLinearMap
  have hJ := J.comp_memLp' hf
  have hD : Integrable (fun t => D (f t) ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hJ.1).1 hJ
  refine (integral_mono hD hI fun t =>
    pow_le_pow_left₀ (norm_nonneg _) (WithLp.norm_snd_le _ (f t).coordinates) 2).trans ?_
  have hsq := pow_le_pow_left' he 2
  rw [eLpNorm_two_sq_eq_ofReal_integral hf, ← ENNReal.ofReal_pow hr] at hsq
  exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg r)).mp hsq

/-- The iteration data with the soft-potential gain in the velocity weight step. -/
theorem exists_frozenIterationData_of_shift {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ) {N M : ℕ} {p : Idx → ℝ}
    (hp : Antitone p) (ht : IsTransportWeight p)
    (hstep : ∀ a i, p a + (s + γ / 2) ≤ p (a + Pi.single (Sum.inr i) 1) + 1)
    {C₁ C₂ c r T R : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hc : 0 < c)
    (hr : 0 ≤ r) (hrsmall : r ≤ c / (C₂ + 1)) (hT : 0 < T)
    (hRate : (C₁ + c + frozenTransportBound N M) * T + C₂ ^ 2 / c * r ^ 2 ≤ R)
    (L₁ : W K N M p →L[ℝ] W K N M p →L[ℝ] ℝ)
    (Γ : W K N M p →L[ℝ] W K N M p →L[ℝ] W K N M p →L[ℝ] ℝ)
    (hL₁ : ∀ u, 3 * c * D u ^ 2 - C₁ * ‖u.toEnergy‖ ^ 2 ≤ L₁ u u)
    (hΓ : ∀ f u v, ‖Γ f u v‖ ≤ C₂ * (‖f.toEnergy‖ * D u + D f * ‖u.toEnergy‖) * D v)
    {f : ℝ → W K N M p} (hf : MemLp f 2 (volume.restrict (Ioo 0 T)))
    (hFR : phaseTimeEnergySize (volume.restrict (Ioo 0 T)) f ≤ ENNReal.ofReal r) :
    ∃ P : Data K N M p, FrozenIterationData ht T c R L₁ Γ f P := by
  have hsmall : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖(f t).toEnergy‖ ≤ c / (C₂ + 1) := by
    filter_upwards [((phaseTimeEnergySize_eq_le _ _ _).mp hFR).1] with t ht
    rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hr] at ht
    exact ht.trans hrsmall
  obtain ⟨P, hPT, hPWH, hPι, hPc, hPS, hPa, hPσ, hPb⟩ :=
    exists_frozenEvolutionData_of_shift hK hsoft hp ht hstep hC₁ hC₂ hc L₁ Γ hL₁ hΓ hT hf hsmall
  have hμ : P.μ = volume.restrict (Ioo 0 T) := by change volume.restrict _ = _; rw [hPT]
  have ha : P.gardingCoeff = fun t => frozenGardingCoeff C₁ C₂ P.gardingConst (f t) := by
    rwa [hPc]
  have hD := integrated_collisionNorm_le (hμ.symm ▸ hf) hr (hμ.symm ▸ hFR)
  have hR' := frozenBackwardRate_le P (hμ.symm ▸ hf) hD ha
  rw [hPT, hPc, hPS] at hR'
  exact ⟨P, ⟨hPT, hPWH, hPι, hPc, hR'.trans hRate, hPσ, hPb⟩⟩

/-- Every input in the time-energy ball supplies an admissible framework
record, with the uniform energy exponent used by the correction. -/
theorem exists_frozenIterationData {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ) {N M : ℕ} {p : Idx → ℝ}
    (hp : Antitone p) (ht : IsTransportWeight p)
    (hstep : ∀ a i, p a ≤ p (a + Pi.single (Sum.inr i) 1) + 1)
    {C₁ C₂ c r T R : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hc : 0 < c)
    (hr : 0 ≤ r) (hrsmall : r ≤ c / (C₂ + 1)) (hT : 0 < T)
    (hRate : (C₁ + c + frozenTransportBound N M) * T + C₂ ^ 2 / c * r ^ 2 ≤ R)
    (L₁ : W K N M p →L[ℝ] W K N M p →L[ℝ] ℝ)
    (Γ : W K N M p →L[ℝ] W K N M p →L[ℝ] W K N M p →L[ℝ] ℝ)
    (hL₁ : ∀ u, 3 * c * D u ^ 2 - C₁ * ‖u.toEnergy‖ ^ 2 ≤ L₁ u u)
    (hΓ : ∀ f u v, ‖Γ f u v‖ ≤ C₂ * (‖f.toEnergy‖ * D u + D f * ‖u.toEnergy‖) * D v)
    {f : ℝ → W K N M p} (hf : MemLp f 2 (volume.restrict (Ioo 0 T)))
    (hFR : phaseTimeEnergySize (volume.restrict (Ioo 0 T)) f ≤ ENNReal.ofReal r) :
    ∃ P : Data K N M p, FrozenIterationData ht T c R L₁ Γ f P :=
  exists_frozenIterationData_of_shift hK hsoft hp ht
    (fun a i => by linarith [hstep a i, show γ + 2 * s ≤ 0 from hsoft])
    hC₁ hC₂ hc hr hrsmall hT hRate L₁ Γ hL₁ hΓ hf hFR

end KineticTheory.Boltzmann.AMUXY.JFA

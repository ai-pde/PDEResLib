import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Time.DifferentiatedMomentTime

/-!
# The physical coefficients of the macroscopic polynomial

The macroscopic part is `P g = (a + b·v + c|v|²) μ^{1/2}` (p. 989), with
`a = ∫ (5/2 − |v|²/2) g μ^{1/2}`, `b = ∫ g v μ^{1/2}` and `c = ∫ (|v|²/6 − 1/2) g μ^{1/2}` (p. 974).
This file obtains `a, b, c` from the moments against the orthonormal Gaussian basis by a fixed
linear change of coordinates, defines them as bounded maps on the spatial energy space, proves their
weak derivative rule, and shows that they are time primitives of the corresponding combinations of
the conserved fluxes.

## Main results

* `spatialMacroPolynomialCLM`, `spatialMacroPolynomialCLM_apply_ae`: the coefficients.
* `hasWeakLineDeriv_spatialMacroPolynomialCLM`: their spatial derivatives.
* `spatialMacroPolynomialSource`, `ae_eq_macroPolynomial_primitive`: their time derivatives.
-/

open Filter MeasureTheory PDEResLib TopologicalSpace
open scoped ENNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "A" => Fin 3 → ℕ
local notation "Z" => Lp ℝ 2 (volume : Measure V)
local notation "Ix" => PhaseDerivativeIndex
local notation "w" => ContinuousWeight.bracketRpow V
local notation "H" => fun N => PhaseSobolevSpace (derivativeOrders N 0) (w ∘ (fun _ => 0))
local notation "W" => fun K N => PhaseDissipationSpace K (derivativeOrders N 0) (w ∘ (fun _ => 0))
local notation "I" => HydroIdx 3
local notation "e" => fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)

/-- The change of coordinates from the orthonormal basis moments to the polynomial coefficients:
with `m` the moments against the mass, momentum and energy basis functions,
`a = m_mass − (3/√6) m_energy`, `bⱼ = m_{mom j}` and `c = m_energy/√6`. -/
private def normalizePolynomial {F : Type*} [AddCommGroup F] [Module ℝ F]
    (f : I → F) : I → F
  | .mass => f .mass - (3 / Real.sqrt 6) • f .energy
  | .mom j => f (.mom j)
  | .energy => (Real.sqrt 6)⁻¹ • f .energy

/-- The coefficients a, b, c of the macroscopic polynomial for each
stored spatial derivative. -/
def spatialMacroPolynomialCLM {N : ℕ} (a : Ix (derivativeOrders N 0))
    (i : I) : H N →L[ℝ] Z :=
  normalizePolynomial (fun j => spatialEnergyMomentCLM (macroBasisSchwartz j) a) i

/-- The spatial energy moment agrees almost everywhere with the velocity moment of the component. -/
theorem spatialEnergyMomentCLM_apply_ae {N : ℕ} (a : Ix (derivativeOrders N 0))
    (ψ : 𝓢(V, ℝ)) (u : H N) :
    (spatialEnergyMomentCLM ψ a u : V → ℝ) =ᵐ[volume]
      velocityMoment volume (u.components a) ψ := by
  refine (velocityMomentCLM_apply_ae (ψ.toLp 2 (volume : Measure V)) (u.components a)).trans ?_
  exact ae_of_all _ fun x => integral_congr_ae
    ((ψ.coeFn_toLp 2 (volume : Measure V)).mono fun v hv => congrArg (u.components a (x, v) * ·) hv)

/-- The coefficients in L² and those of the velocity projection agree
almost everywhere in position. -/
theorem spatialMacroPolynomialCLM_apply_ae {N : ℕ} (a : Ix (derivativeOrders N 0))
    (u : H N) :
    ∀ᵐ x ∂(volume : Measure V),
      let q := MacroCoefficients.ofVelocity (fun v => u.components a (x, v))
      spatialMacroPolynomialCLM a .mass u x = q.density ∧
        (∀ j, spatialMacroPolynomialCLM a (.mom j) u x = q.momentum j) ∧
        spatialMacroPolynomialCLM a .energy u x = q.energy := by
  let f (i : I) := spatialEnergyMomentCLM (macroBasisSchwartz i) a u
  have hf (i : I) := spatialEnergyMomentCLM_apply_ae a (macroBasisSchwartz i) u
  let c := 3 / Real.sqrt 6
  let d := (Real.sqrt 6)⁻¹
  filter_upwards [ae_all_iff.mpr hf, Lp.coeFn_sub (f .mass) (c • f .energy),
    Lp.coeFn_smul c (f .energy), Lp.coeFn_smul d (f .energy)] with x hx h₁ h₂ h₃
  have hf' (i : I) : f i x = ∫ v, u.components a (x, v) * macroBasis 0 1 i v := by
    simpa only [f, velocityMoment, macroBasisSchwartz_apply] using hx i
  dsimp only [MacroCoefficients.ofVelocity]
  refine ⟨?_, fun j => hf' (.mom j), ?_⟩
  · change ((f .mass - c • f .energy : Z) : V → ℝ) x = _
    rw [h₁, Pi.sub_apply, h₂, Pi.smul_apply, smul_eq_mul, hf' .mass, hf' .energy]
    dsimp [c]
    ring
  · change ((d • f .energy : Z) : V → ℝ) x = _
    rw [h₃, Pi.smul_apply, smul_eq_mul, hf' .energy]
    exact (mul_comm _ _).trans (div_eq_mul_inv _ _).symm

/-- Differentiation of the polynomial coefficients follows directly
from the weak spatial graph of the initial or evolving energy. -/
theorem hasWeakLineDeriv_spatialMacroPolynomialCLM {N : ℕ} (u : H N)
    {a : A} (ha : (∑ j, a j) ≤ N) (j : Fin 3) (hb : (∑ k, (a + Pi.single j 1 : A) k) ≤ N) (i : I) :
    let k : Ix (derivativeOrders N 0) := ⟨momentSpatialIndex a, momentSpatialIndex_mem ha⟩
    let l : Ix (derivativeOrders N 0) :=
      ⟨momentSpatialIndex (a + Pi.single j 1), momentSpatialIndex_mem hb⟩
    HasWeakLineDeriv volume ⊤ (spatialMacroPolynomialCLM k i u : V → ℝ) (e j)
      (spatialMacroPolynomialCLM l i u : V → ℝ) := by
  intro k l
  have h (i' : I) := hasWeakLineDeriv_spatialEnergyMomentCLM u (macroBasisSchwartz i') ha j hb
  let q (i' : I) := spatialEnergyMomentCLM (macroBasisSchwartz i') k u
  let r (i' : I) := spatialEnergyMomentCLM (macroBasisSchwartz i') l u
  cases i with
  | mass =>
    let c := 3 / Real.sqrt 6
    have he (z : I → Z) :
        ⇑(z .mass - c • z .energy) =ᵐ[volume] (⇑(z .mass) : V → ℝ) - c • (⇑(z .energy) : V → ℝ) :=
      (Lp.coeFn_sub _ _).trans (EventuallyEq.rfl.sub (Lp.coeFn_smul _ _))
    exact ((h .mass).sub ((h .energy).const_smul c)).congr_ae
      (ae_restrict_of_ae (he q).symm) (ae_restrict_of_ae (he r).symm)
  | mom i => exact h (.mom i)
  | energy =>
    let c := (Real.sqrt 6)⁻¹
    exact ((h .energy).const_smul c).congr_ae
      (ae_restrict_of_ae (Lp.coeFn_smul c (q .energy)).symm)
      (ae_restrict_of_ae (Lp.coeFn_smul c (r .energy)).symm)

/-- The conservation equations determine the time derivatives of all
macroscopic coefficients by the flux of the conserved moments. -/
def spatialMacroPolynomialSource {K : CollisionKernel 3} {N : ℕ} {a : A}
    (ha : (∑ j, a j) < N) (i : I) : W K N →L[ℝ] Z :=
  normalizePolynomial (fun j => -(spatialFluxDivergenceCLM (macroBasisSchwartz j) ha)) i

/-- The polynomial coefficients are time primitives of the corresponding
linear combinations of the conserved fluxes. -/
theorem ae_eq_macroPolynomial_primitive
    {K : CollisionKernel 3} {N : ℕ} (hN : 0 < N) {T : ℝ}
    (u₀ : H N) (u : ℝ → W K N) (hu : MemLp u 2 (volume.restrict (Set.Ioo 0 T)))
    (h₀ : ∀ i : I,
      let ψ := macroBasisSchwartz i
      let j : Ix (derivativeOrders N 0) := ⟨0, (derivativeOrders N 0).zero_mem⟩
      let hz : (∑ j : Fin 3, (0 : A) j) < N := by simpa using hN
      ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), spatialMomentCLM ψ j (u t) =
        spatialEnergyMomentCLM ψ j u₀ + ∫ s in 0..t, -spatialFluxDivergenceCLM ψ hz (u s))
    {a : A} (ha : (∑ j, a j) < N) (i : I) :
    let j : Ix (derivativeOrders N 0) := ⟨momentSpatialIndex a, momentSpatialIndex_mem ha.le⟩
    ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      spatialMacroPolynomialCLM j i (u t).toEnergy =
        spatialMacroPolynomialCLM j i u₀ + ∫ s in 0..t, spatialMacroPolynomialSource ha i (u s)
          := by
  intro j
  let F (i' : I) := -(spatialFluxDivergenceCLM (K := K) (macroBasisSchwartz i') ha)
  let R (i' : I) := spatialEnergyMomentCLM (macroBasisSchwartz i') j
  have h (i' : I) : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      R i' (u t).toEnergy = R i' u₀ + ∫ s in 0..t, F i' (u s) := by
    let ψ := macroBasisSchwartz i'
    exact ae_eq_moment_primitive_all_spatialOrders hN ψ u₀ u
      (fun b hb s => -spatialFluxDivergenceCLM ψ hb (u s))
      (fun _ hb => ((spatialFluxDivergenceCLM ψ hb).comp_memLp' hu).neg.integrable one_le_two)
      (fun _ hb k hc => ae_of_all _ fun t => by
        have hD := (hasWeakLineDeriv_spatialFluxDivergenceCLM (u t) ψ hb k hc).neg
        exact hD.congr_ae (ae_restrict_of_ae (Lp.coeFn_neg _).symm)
          (ae_restrict_of_ae (Lp.coeFn_neg _).symm)) (h₀ i') a ha
  cases i with
  | mom i => exact h (.mom i)
  | energy =>
    let c := (Real.sqrt 6)⁻¹
    filter_upwards [h .energy] with t ht
    change c • R .energy (u t).toEnergy = c • R .energy u₀ + ∫ s in 0..t, c • F .energy (u s)
    rw [ht, smul_add, intervalIntegral.integral_smul]
  | mass =>
    let c := 3 / Real.sqrt 6
    have hI (i' : I) : IntegrableOn (fun s => F i' (u s)) (Set.Ioo 0 T) :=
      ((F i').comp_memLp' hu).integrable one_le_two
    filter_upwards [h .mass, h .energy, ae_restrict_mem (μ := (volume : Measure ℝ))
      measurableSet_Ioo] with t ht he htI
    have hIt (i' : I) : IntervalIntegrable (fun s => F i' (u s)) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le htI.1.le).mpr
        ((hI i').mono_set (Set.Ioo_subset_Ioo_right htI.2.le))
    change R .mass (u t).toEnergy - c • R .energy (u t).toEnergy =
      R .mass u₀ - c • R .energy u₀ +
        ∫ s in 0..t, F .mass (u s) - c • F .energy (u s)
    have hS : (∫ s in 0..t, (c • (fun s => F .energy (u s))) s) =
        c • (∫ s in 0..t, F .energy (u s)) :=
      intervalIntegral.integral_smul c (fun s => F .energy (u s))
    have hint : (∫ s in 0..t, F .mass (u s) - c • F .energy (u s)) =
        (∫ s in 0..t, F .mass (u s)) - c • (∫ s in 0..t, F .energy (u s)) :=
      (intervalIntegral.integral_sub (hIt .mass) ((hIt .energy).smul c)).trans
        (congrArg ((∫ s in 0..t, F .mass (u s)) - ·) hS)
    rw [ht, he, hint, smul_add]
    abel

end KineticTheory.Boltzmann.AMUXY.JFA

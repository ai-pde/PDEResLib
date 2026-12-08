import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Transport.MomentDerivatives
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Time.TestIdentity

/-!
# Moving the spatial flux derivative onto a graph moment

The transport term of the moment equation contains `∫ (∫ g vⱼ ψ dv) ∂_{xⱼ} η`. For a solution in the
spatial graph with `N ≥ 1`, the spatial derivative can be moved onto the flux moment, which then
uses one more spatial derivative of the graph. This file defines the flux divergence as a bounded
map into `L²(ℝ³_x)` for every available order and identifies it with the physical moment.

## Main results

* `spatialFluxDivergence`: the flux divergence at a fixed time.
* `weakMomentTransport_eq_fluxDivergence`: the integration by parts.
* `spatialFluxDivergenceCLM`, `spatialFluxDivergenceCLM_apply_ae`: the bounded map.
-/

open Filter MeasureTheory PDEResLib
open scoped LineDeriv SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "W" => fun K N => PhaseDissipationSpace K (derivativeOrders N 0)
  (ContinuousWeight.bracketRpow V ∘ (fun _ => 0))
local notation "e" => fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)
local notation "m" => velocityMoment (volume : Measure V)

/-- The derivative of a flux moment at a fixed time uses one more
spatial derivative from the same collision graph. -/
def spatialFluxDivergence {K : CollisionKernel 3} {N : ℕ}
    (u : W K N) (ψ : S) (a : Fin 3 → ℕ) (x : V) : ℝ :=
  ∑ i : Fin 3, spatialMomentDerivative u (velocityCoordinateTest i ψ) (a + Pi.single i 1) x

/-- Formula for the weak transport term with the flux divergence in
the physical field. The time test derivative remains on the test. -/
theorem weakMomentTransport_eq_fluxDivergence {K : CollisionKernel 3} {N : ℕ}
    (u : W K N) (hN : 1 ≤ N) (ψ : S) (η : 𝓢(ℝ × V, ℝ)) (t : ℝ) :
    weakMomentTransport u.toEnergy.representative η ψ t =
      (∫ x, fderiv ℝ η (t, x) (1, 0) * m u.toEnergy.representative ψ x) -
        ∫ x, η (t, x) * spatialFluxDivergence u ψ 0 x := by
  let a := schwartzTimeSlice η t
  let b := schwartzTimeSlice (∂_{((1, 0) : ℝ × V)} η) t
  let F (i : Fin 3) := velocityCoordinateTest i ψ
  let M (i : Fin 3) := spatialMomentDerivative u (F i) 0
  let D (i : Fin 3) := spatialMomentDerivative u (F i) (0 + Pi.single i 1)
  have h₀ : (∑ j : Fin 3, (0 : Fin 3 → ℕ) j) < N := by simp; omega
  have h₂ (i : Fin 3) : (∑ j : Fin 3, (0 + Pi.single i 1 : Fin 3 → ℕ) j) ≤ N := by
    classical
    simpa [Finset.sum_pi_single'] using hN
  have hM (i : Fin 3) : MemLp (M i) 2 volume := memLp_spatialMomentDerivative u (F i) h₀.le
  have hD (i : Fin 3) : MemLp (D i) 2 volume := memLp_spatialMomentDerivative u (F i) (h₂ i)
  have he (i : Fin 3) :
      (∫ x, (∂_{e i} a) x * M i x) = -(∫ x, a x * D i x) := by
    have hw := hasWeakLineDeriv_spatialMomentDerivative u (F i) h₀ i
    exact hw.integral_lineDerivOp_smul_eq_neg (hM i) (hD i) a
  have hM₀ (i : Fin 3) : M i = m u.toEnergy.representative (fun v => v i * ψ v) := by
    change spatialMomentDerivative u (F i) 0 = _
    rw [spatialMomentDerivative_zero]
    exact congrArg (m u.toEnergy.representative) (funext (velocityCoordinateTest_apply i ψ))
  have hPull (i : Fin 3) (x : V) : (∂_{e i} a) x = fderiv ℝ η (t, x) (0, e i) := by
    rw [lineDeriv_schwartzTimeSlice, schwartzTimeSlice_apply,
      SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hB (x : V) : b x = fderiv ℝ η (t, x) (1, 0) := by
    simp only [b, schwartzTimeSlice_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  let f₀ (x : V) := b x * m u.toEnergy.representative ψ x
  let f (i : Fin 3) (x : V) := (∂_{e i} a) x * M i x
  let g (i : Fin 3) (x : V) := a x * D i x
  have hMf₀ := memLp_spatialMomentDerivative u ψ h₀.le
  rw [spatialMomentDerivative_zero] at hMf₀
  have hf₀ : Integrable f₀ volume := (b.memLp 2 volume).integrable_mul hMf₀
  have hf (i : Fin 3) : Integrable (f i) volume := ((∂_{e i} a).memLp 2 volume).integrable_mul
    (hM i)
  have hg (i : Fin 3) : Integrable (g i) volume := (a.memLp 2 volume).integrable_mul (hD i)
  have hLeft : weakMomentTransport u.toEnergy.representative η ψ t =
      ∫ x, f₀ x + ∑ i, f i x := by
    unfold weakMomentTransport f₀ f
    simp only [hB, hPull, hM₀]
  rw [hLeft, integral_add hf₀ (integrable_finsetSum _ (fun i _ => hf i)),
    integral_finsetSum _ (fun i _ => hf i)]
  have he' (i : Fin 3) : (∫ x, f i x) = -(∫ x, g i x) := he i
  simp_rw [he']
  rw [Finset.sum_neg_distrib, ← sub_eq_add_neg]
  congr 1
  rw [← integral_finsetSum _ (fun i _ => hg i)]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    simp only [g, spatialFluxDivergence, ← Finset.mul_sum, D, F, a, schwartzTimeSlice_apply]

/-- Adding one spatial derivative to an index of order `< N` gives an index of order `≤ N`. -/
private theorem spatialFluxIndex_mem {N : ℕ} {a : Fin 3 → ℕ} (h : ∑ j, a j < N)
    (i : Fin 3) : (∑ j, (a + Pi.single i 1 : Fin 3 → ℕ) j) ≤ N := by
  classical
  simp [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single']
  omega

/-- The flux divergence of a differentiated moment is a bounded map
into spatial L² throughout the available derivative orders. -/
def spatialFluxDivergenceCLM {K : CollisionKernel 3} {N : ℕ}
    (ψ : S) {a : Fin 3 → ℕ} (h : ∑ j, a j < N) : W K N →L[ℝ] Lp ℝ 2 (volume : Measure V) :=
  ∑ i : Fin 3, spatialMomentCLM (velocityCoordinateTest i ψ)
    ⟨momentSpatialIndex (a + Pi.single i 1), momentSpatialIndex_mem (spatialFluxIndex_mem h i)⟩

/-- The bounded-map flux agrees with the physical moment of the
graph's weak spatial derivatives. -/
theorem spatialFluxDivergenceCLM_apply_ae {K : CollisionKernel 3} {N : ℕ}
    (u : W K N) (ψ : S) {a : Fin 3 → ℕ} (h : ∑ j, a j < N) :
    (spatialFluxDivergenceCLM ψ h u : V → ℝ) =ᵐ[volume] spatialFluxDivergence u ψ a := by
  let F (i : Fin 3) := spatialMomentCLM (velocityCoordinateTest i ψ)
    ⟨momentSpatialIndex (a + Pi.single i 1), momentSpatialIndex_mem (spatialFluxIndex_mem h i)⟩ u
  have hF : spatialFluxDivergenceCLM ψ h u = ∑ i, F i := by
    simp only [spatialFluxDivergenceCLM, sum_apply, F]
  rw [hF]
  have hM (i : Fin 3) := spatialMomentCLM_apply_ae u (velocityCoordinateTest i ψ)
    (spatialFluxIndex_mem h i)
  filter_upwards [Lp.coeFn_finsetSum Finset.univ F, ae_all_iff.mpr hM] with x hx hX
  rw [hx]
  simp only [spatialFluxDivergence, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => hX i

end KineticTheory.Boltzmann.AMUXY.JFA

import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Spatial.CoreBound

/-!
# The continuous spatial energy form for the nonlinear collision operator

Section 5.2 of the paper (p. 987) tests (5.1) with `(−1)^{|β|} ∂^β_x ∂^β_x g` and sums over
`|β| ≤ N`. The nonlinear term becomes `∑_{|α|≤N} (∂^α_x Γ(f, g), ∂^α_x h)`, which Proposition 4.3
bounds by `(‖f‖_{H^N_x L²_v} ‖g‖_{X^N} + ‖f‖_{X^N} ‖g‖_{H^N_x L²_v}) ‖h‖_{X^N}`. This file extends
that sum from the smooth core to a continuous trilinear form on the spatial dissipation graph
`H^N_x L²_v ∩ X^N`, using the density of the smooth core.

## Main results

* `denseRange_spatialDissipationLinear`: the smooth core is dense in the spatial graph.
* `IsPowerLawNonCutoff.exists_spatialEnergyCollisionForm`: Proposition 4.3 summed over the spatial
  Sobolev energy, as a continuous form on the graph.
-/

open MeasureTheory PDEResLib

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "S" => smoothCollisionCore
local notation "Ix" => PhaseDerivativeIndex
local notation "D" => phaseCollisionNorm
local notation "W" => fun K N => PhaseDissipationSpace K (derivativeOrders N 0)
  (ContinuousWeight.bracketRpow (Vel 3) ∘ (fun _ => 0))

/-- The smooth compactly supported core is dense in the spatial dissipation graph
`H^N_x L²_v ∩ X^N`. This is the density statement used to extend Proposition 4.3. -/
theorem denseRange_spatialDissipationLinear {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ) (N : ℕ) :
    DenseRange (hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0)) := by
  apply (hK.dense_smooth_dissipationSpace hsoft (derivativeOrders N 0) (fun _ _ _ => le_rfl)).mono
  rintro u ⟨f, hf, hfc, hu⟩
  let q : S := ⟨f, hf, hfc⟩
  refine ⟨q, PhaseDissipationSpace.toEnergy_injective (PhaseSobolevSpace.ext_ae ?_)⟩
  rw [hK.smoothDissipationLinear_toEnergy]
  exact (smoothEnergyLinear_spec _ _ q).1.trans hu.symm

/-- Proposition 4.3 summed in the spatial Sobolev energy, with continuity
on the graph used in §5.2. -/
theorem
    _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.exists_spatialEnergyCollisionForm
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ} (hN : 3 ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ F : W K N →L[ℝ] W K N →L[ℝ] W K N →L[ℝ] ℝ,
      (∀ u v z, ‖F u v z‖ ≤ C * (‖u.toEnergy‖ * D v + D u * ‖v.toEnergy‖) * D z) ∧
      ∀ f g h : S,
        let L := hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0)
        F (L f) (L g) (L h) =
          ∑ a : Ix (derivativeOrders N 0), spatialEnergyCoreTerm hK a f g h := by
  obtain ⟨C, hC, hBound⟩ := hK.exists_spatialEnergyCoreTerm_le hsoft hγ hN
  let L := hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0)
  let B : S →ₗ[ℝ] S →ₗ[ℝ] S →ₗ[ℝ] ℝ :=
    ∑ a : Ix (derivativeOrders N 0), spatialEnergyCoreTerm hK a
  let c := (Fintype.card (Ix (derivativeOrders N 0)) : ℝ) * C
  have hc : 0 ≤ c := by positivity
  have hCore (f g h : S) :
      ‖B f g h‖ ≤ c * (‖(L f).toEnergy‖ * D (L g) + D (L f) * ‖(L g).toEnergy‖) *
        D (L h) := by
    simp only [B, LinearMap.sum_apply]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun a _ => hBound a f g h).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    unfold c
    ring
  have hL := denseRange_spatialDissipationLinear hK hsoft N
  have hCoarse (f g h : S) : ‖B f g h‖ ≤ 2 * c * ‖L f‖ * ‖L g‖ * ‖L h‖ := by
    have hD (z : W K N) : D z ≤ ‖z‖ := WithLp.norm_snd_le _ z.coordinates
    refine (hCore f g h).trans ?_
    calc
      _ ≤ c * (‖L f‖ * ‖L g‖ + ‖L f‖ * ‖L g‖) * ‖L h‖ := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hc) (hD _) (norm_nonneg _)
          (by positivity)
        · exact mul_le_mul (L f).norm_toEnergy_le (hD _) (norm_nonneg _) (norm_nonneg _)
        · exact mul_le_mul (hD _) (L g).norm_toEnergy_le (norm_nonneg _) (norm_nonneg _)
      _ = _ := by ring
  obtain ⟨F, _, hF⟩ := exists_extend_trilinear_of_bound B L L L hL hL hL (by positivity) hCoarse
  refine ⟨c, hc, F, ?_, fun f g h => by simpa only [B, LinearMap.sum_apply] using hF f g h⟩
  let X := W K N
  let Q (u v z : X) := ‖F u v z‖ ≤ c * (‖u.toEnergy‖ * D v + D u * ‖v.toEnergy‖) * D z
  have hClosed : IsClosed {t : X × X × X | Q t.1 t.2.1 t.2.2} := by
    apply isClosed_le
    · exact (((F.continuous.comp continuous_fst).clm_apply
        (continuous_fst.comp continuous_snd)).clm_apply (continuous_snd.comp continuous_snd)).norm
    · exact (continuous_const.mul
        (((PhaseDissipationSpace.toEnergy.continuous.comp continuous_fst).norm.mul
          (continuous_phaseCollisionNorm.comp (continuous_fst.comp continuous_snd))).add
          ((continuous_phaseCollisionNorm.comp continuous_fst).mul
            (PhaseDissipationSpace.toEnergy.continuous.comp
              (continuous_fst.comp continuous_snd)).norm))).mul
        (continuous_phaseCollisionNorm.comp (continuous_snd.comp continuous_snd))
  intro u v z
  refine (hL.prodMap (hL.prodMap hL)).induction_on (p := fun t => Q t.1 t.2.1 t.2.2)
    (u, v, z) hClosed fun ⟨f, g, h⟩ => ?_
  change ‖F (L f) (L g) (L h)‖ ≤ _
  rw [hF f g h]
  exact hCore f g h

end KineticTheory.Boltzmann.AMUXY.JFA

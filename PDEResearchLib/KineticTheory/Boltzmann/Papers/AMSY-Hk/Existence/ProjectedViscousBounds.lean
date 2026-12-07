import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.ProjectedViscousExistence
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.ProjectedCollisionEnergy

/-! # Uniform estimates for the projected viscous solution -/

open MeasureTheory Set PDEResLib
open scoped Interval NNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff
open scoped PhaseReal ProjectedSpace

/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Λ" => (Fin 3 → ℤ)
/-- Complex Schwartz functions on `Vel 3`. -/
local notation "S" => 𝓢(Vel 3, ℂ)
/-- The weighted jet space `WeightedJet s m k`. -/
local notation "J[" s "," m "," k "]" => WeightedJet s m k
/-- The real trial space supported on the chosen finite Fourier set `realFiniteFourierSpace 1 m (k
+ 3 * m) A`. -/
local notation "U[" m "," k "," A "]" => realFiniteFourierSpace 1 m (k + 3 * m) A

set_option maxHeartbeats 3300000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The projected viscous solution satisfies the estimates of (7.14)
with the unprojected datum's energy. -/
theorem exists_projected_viscous_with_energy_bound {K : CollisionKernel 3}
    {s γ T κ lam k α β δ C D : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < k - 2 * (m₀ : ℝ))
    (hm : γ / 2 ≤ 3 * (m₀ : ℝ)) (A : Finset Λ) (hA : ∀ n ∈ A, -n ∈ A) (hA₀ : 0 ∈ A)
    (hr : 1 ≤ 2 * (3 * (m₀ : ℝ))) (Q : ProjectedVelocityCollision K m₀ k)
    (hlam : ∀ a : SpatialDerivative, 1 + (derivativeWeight m₀ k a + 3 * m₀) ^ 2 ≤ lam)
    (hT : 0 < T) (hκ : 0 < κ) (hδ : 0 ≤ δ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hC₀ : 0 ≤ C) (hD₀ : 0 ≤ D)
    (hC : CollisionEnergyDissipationBound K hs₀.le γ k δ α β C m₀)
    (g : ℝ → J[0, m₀, k]) (G : ℝ → J[s, m₀, k + γ / 2])
    (hg : MemLp g 2 (volume.restrict (Ioo 0 T))) (hG : MemLp G 2 (volume.restrict (Ioo 0 T)))
    (hgG : ∀ᵐ t ∂volume.restrict (Ioo 0 T), (g t).SameTopCoeffs (G t) ∧
      (g t).IsReal ∧ (G t).IsReal ∧ (g t).HasNonnegativeDensity ∧ ‖(g t).val‖ ≤ δ)
    (f₀ : J[0, m₀, k]) (hf₀ : f₀.IsReal) :
    let E := WeightedJet.inclusion (m₀ := m₀) (k := k + γ / 2) hs₀.le le_rfl
    (∀ (g : J[0, m₀, k]) (G U : J[s, m₀, k + γ / 2]),
      g.SameTopCoeffs G → G.IsReal → ∀ (P : Λ → S), HasSchwartzTopCoeffs U P →
        (∑ n ∈ A, collisionMoment K n (weightedAdjointModeTest m₀ k n (P n))
          g.perturbation (fun _ => stdMaxwellian 3)).re ≤
          α / 2 * (E U).energy + α / 256 * (E G).energy + D * g.energy) →
    let I := WeightedJet.inclusion (m₀ := m₀) (s := 0) (t := 1) (k := k) (l := k + 3 * m₀)
      (by norm_num) (le_add_of_nonneg_right (by positivity))
    let J := WeightedJet.inclusion (m₀ := m₀) (s := s) (t := 1) (k := k + γ / 2)
      (l := k + 3 * m₀) hs.le (add_le_add (le_refl k) hm)
    let r (t : ℝ) := 2 * C * (1 + ‖(g t).val‖ + (1 + ‖(G t).val‖) ^ 2)
    let b (t : ℝ) := α / 256 * (E (G t)).energy + D * (g t).energy
    let M := Real.exp (∫ τ in 0..T, r τ) * (f₀.energy / 2 + ∫ τ in 0..T, b τ)
    ∃ u : ℝ → U[m₀, k, A], MemLp u 2 (volume.restrict (Ioo 0 T)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), (I (u t).val.val).energy / 2 ≤ M) ∧
      (∫ t in Ioo 0 T, α / 2 * (E (J (u t).val.val)).energy + β * (J (u t).val.val).energy) ≤ M ∧
      ∀ n ∈ A, ∀ (φ : S) (η : 𝓢(ℝ, ℝ)), HasCompactSupport η → tsupport η ⊆ Iio T →
        (∫ t in Ioo 0 T, separatedAdjointResidual K κ lam (g t) (I (u t).val.val)
          n φ (η t) (deriv η t)) = η 0 * (f₀.moment n φ).re + ∫ t in Ioo 0 T, η t *
            (collisionMoment K n φ (g t).perturbation (fun _ => stdMaxwellian 3)).re := by
  intro E hD I J r b M
  have hlam' (a : SpatialDerivative) : 1 + (derivativeWeight m₀ (k + 3 * m₀) a) ^ 2 ≤ lam := by
    rw [show derivativeWeight m₀ (k + 3 * m₀) a = derivativeWeight m₀ k a + 3 * m₀ by
      unfold derivativeWeight; ring]
    exact hlam a
  have hC' : AdjointCollisionEnergyBound K s γ k δ C m₀ := by
    intro g h G U hgg hh hrG hrU hpos hd A ψ hψ hψ₀
    have h := hC g h G U hgg hh hrG hrU hpos hd A ψ hψ hψ₀
    linarith [mul_nonneg hα (adjoint_energy_nonneg
      (WeightedJet.inclusion hs₀.le le_rfl U)), mul_nonneg hβ (adjoint_energy_nonneg U)]
  obtain ⟨v, hv, hvA, heq⟩ := exists_projected_viscous_transposition_solution
    hK hfwd hk hkin hs₀ hs hγ hγ₁ hw hm hC' hC₀ hT.le hκ hlam g G hg hG
    (hgG.mono fun _ h => ⟨h.1, h.2.2⟩) f₀ hf₀ A hA
  let V₀ := WeightedJet.realSubmodule 1 m₀ (k + 3 * m₀)
  letI := WeightedJet.realSubmoduleInnerProductSpace 1 m₀ (k + 3 * m₀)
  let U₀ := realFiniteFourierSpace 1 m₀ (k + 3 * m₀) A
  letI : U₀.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace U₀
  let u (t : ℝ) := U₀.orthogonalProjectionOnto (v t)
  have hu := U₀.orthogonalProjectionOnto.comp_memLp' hv
  have huv (t : ℝ) : (u t).val = v t := U₀.starProjection_eq_self_iff.mpr (hvA t)
  have hEq : ∀ n ∈ A, ∀ (φ : S) (η : 𝓢(ℝ, ℝ)), HasCompactSupport η → tsupport η ⊆ Iio T →
      (∫ t in Ioo 0 T, separatedAdjointResidual K κ lam (g t) (I (u t).val.val)
        n φ (η t) (deriv η t)) = η 0 * (f₀.moment n φ).re + ∫ t in Ioo 0 T, η t *
          (collisionMoment K n φ (g t).perturbation (fun _ => stdMaxwellian 3)).re := by
    simp_rw [huv]
    exact heq
  have hw' : 9 / 2 < k - 2 * (m₀ : ℝ) := by
    linarith [le_max_left (4 + γ) (3 + γ + 2 * s)]
  have hMemW := projected_solution_memW hK hfwd hk hkin hs₀ hs hγ hγ₁
    hw' A hA hA₀ hr Q f₀ hT hδ hg hu (hgG.mono fun _ h => ⟨h.2.1, h.2.2.2.2⟩) hEq
  obtain ⟨hW, h₀⟩ := hMemW
  let P := projectedEnergyInjection m₀ k A
  let V := projectedEnergyGelfand P (projectedEnergyInjection_injective m₀ k A)
  let e (t : ℝ) := ‖V.continuousRep 0 T u t‖ ^ 2 / 2
  let d (t : ℝ) := α / 2 * (E (J (u t).val.val)).energy + β * (J (u t).val.val).energy
  have hEB := projected_forward_energy_bound hK hfwd hk hkin hs₀ hs hγ hγ₁ hw' hm A hA hA₀
    hr Q hlam' hT hκ.le hα hβ hC₀ hD₀ hC hg hG hgG hD hW
  have hB (t : ℝ) (ht : t ∈ Icc 0 T) : e t + ∫ τ in 0..t, d τ ≤ M :=
    (hEB t ht).trans (mul_le_mul_of_nonneg_left (add_le_add
      (div_le_div_of_nonneg_right h₀ (by norm_num)) le_rfl) (Real.exp_nonneg _))
  have hd (t : ℝ) : 0 ≤ d t := by
    unfold d
    exact add_nonneg (mul_nonneg (by positivity) (adjoint_energy_nonneg _))
      (mul_nonneg hβ (adjoint_energy_nonneg _))
  refine ⟨u, hu, ?_, ?_, hEq⟩
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo,
      hW.continuousRep_ae_eq hT] with t ht hrep
    have he : e t = (I (u t).val.val).energy / 2 := by
      have hrep' : V.continuousRep 0 T u t = V.ι (u t) := hrep
      have hp : ‖V.ι (u t)‖ ^ 2 = (I (u t).val.val).energy :=
        norm_sq_weightedEnergyToRange (I (u t).val.val)
      exact (congrArg (fun x : projectedEnergyRange P => ‖x‖ ^ (2 : ℕ) / 2) hrep').trans
        (congrArg (· / 2) hp)
    rw [← he]
    exact (le_add_of_nonneg_right (intervalIntegral.integral_nonneg ht.1.le fun t _ => hd t)).trans
      (hB t (Ioo_subset_Icc_self ht))
  · change (∫ t in Ioo 0 T, d t) ≤ M
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le]
    exact (le_add_of_nonneg_left (show 0 ≤ e T by unfold e; positivity)).trans
      (hB T (right_mem_Icc.2 hT.le))

end KineticTheory.Boltzmann.AMSY

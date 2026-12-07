import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.ProjectedDiagonalEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.ProjectedForwardCollision
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.ProjectedEnergySpace
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.ProjectedEvolution

/-! # The forward energy bound (7.14) for the projected solution -/

open MeasureTheory PDEResLib Set
open scoped NNReal SchwartzMap PDEResLib.TorusSobolev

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
/-- The weighted jet space `WeightedJet 1 m (k + 3 * m)`. -/
local notation "V[" m "," k "]" => WeightedJet 1 m (k + 3 * m)

set_option maxHeartbeats 7200000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The integrated forward energy bound is uniform in viscosity and
the number of retained spatial modes. The nonnegative viscous term
can be discarded for the weak limit. -/
theorem projected_forward_energy_bound {K : CollisionKernel 3}
    {s γ T κ lam k α β δ C D : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hw : 9 / 2 < k - 2 * (m₀ : ℝ)) (hm : γ / 2 ≤ 3 * (m₀ : ℝ))
    (A : Finset Λ) (hA : ∀ n ∈ A, -n ∈ A) (hA₀ : 0 ∈ A)
    (hr : 1 ≤ 2 * (3 * (m₀ : ℝ))) (Q : ProjectedVelocityCollision K m₀ k)
    (hlam : ∀ a : SpatialDerivative, 1 + (derivativeWeight m₀ (k + 3 * m₀) a) ^ 2 ≤ lam)
    (hT : 0 < T) (hκ : 0 ≤ κ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hC₀ : 0 ≤ C) (hD₀ : 0 ≤ D)
    (hC : CollisionEnergyDissipationBound K hs₀.le γ k δ α β C m₀)
    {g : ℝ → J[0, m₀, k]} {G : ℝ → J[s, m₀, k + γ / 2]}
    {u : ℝ → realFiniteFourierSpace 1 m₀ (k + 3 * m₀) A}
    (hg : MemLp g 2 (volume.restrict (Ioo 0 T))) (hG : MemLp G 2 (volume.restrict (Ioo 0 T)))
    (hgG : ∀ᵐ t ∂volume.restrict (Ioo 0 T), (g t).SameTopCoeffs (G t) ∧
      (g t).IsReal ∧ (G t).IsReal ∧ (g t).HasNonnegativeDensity ∧ ‖(g t).val‖ ≤ δ) :
    let E := WeightedJet.inclusion (m₀ := m₀) (k := k + γ / 2) hs₀.le le_rfl
    (∀ (g : J[0, m₀, k]) (G U : J[s, m₀, k + γ / 2]),
      g.SameTopCoeffs G → G.IsReal → ∀ (P : Λ → S), HasSchwartzTopCoeffs U P →
        (∑ n ∈ A, collisionMoment K n (weightedAdjointModeTest m₀ k n (P n))
          g.perturbation (fun _ => stdMaxwellian 3)).re ≤
          α / 2 * (E U).energy + α / 256 * (E G).energy + D * g.energy) →
    let J := WeightedJet.inclusion (m₀ := m₀) (s := s) (t := 1) (k := k + γ / 2)
      (l := k + 3 * m₀) hs.le (add_le_add (le_refl k) hm)
    let P := projectedEnergyInjection m₀ k A
    let V := projectedEnergyGelfand P (projectedEnergyInjection_injective m₀ k A)
    letI : CompleteSpace (projectedEnergyRange P) := projectedEnergyRange_complete P
    let W (t : ℝ) := projectedEvolutionRHS A hr κ lam Q (g t) (u t)
    V.MemW 0 T 2 2 u W →
    let r (t : ℝ) := 2 * C * (1 + ‖(g t).val‖ + (1 + ‖(G t).val‖) ^ 2)
    let b (t : ℝ) := α / 256 * (E (G t)).energy + D * (g t).energy
    let d (t : ℝ) := α / 2 * (E (J (u t).val.val)).energy + β * (J (u t).val.val).energy
    let e (t : ℝ) := ‖V.continuousRep 0 T u t‖ ^ 2 / 2
    ∀ t ∈ Icc 0 T, e t + (∫ τ in 0..t, d τ) ≤
      Real.exp (∫ τ in 0..T, r τ) * (e 0 + ∫ τ in 0..T, b τ) := by
  intro E hD J P V W hW r b d e
  letI : CompleteSpace (projectedEnergyRange P) := projectedEnergyRange_complete P
  let ν := volume.restrict (Ioo (0 : ℝ) T)
  haveI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
  let f (t : ℝ) := (u t).val.val
  have hf : MemLp f 2 ν := (projectedViscousVal m₀ k A).comp_memLp' hW.memLp
  have hJ : MemLp (fun t => J (f t)) 2 ν := J.comp_memLp' hf
  have hd : Integrable d ν :=
    ((WeightedJet.integrable_energy (E.comp_memLp' hJ)).const_mul (α / 2)).add
      ((WeightedJet.integrable_energy hJ).const_mul β)
  have hb : Integrable b ν :=
    ((WeightedJet.integrable_energy (E.comp_memLp' hG)).const_mul (α / 256)).add
      ((WeightedJet.integrable_energy hg).const_mul D)
  have hGi : Integrable (fun t => (1 + ‖(G t).val‖) ^ 2) ν := by
    have h : MemLp (fun t => 1 + ‖(G t).val‖) 2 ν := (memLp_const (1 : ℝ)).add hG.norm
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_ofNat, sq_abs] using
      h.integrable_norm_rpow (by norm_num) (by norm_num)
  have hri : Integrable r ν := ((integrable_const 1).add
    (hg.norm.integrable (by norm_num)) |>.add hGi).const_mul (2 * C)
  have hd₀ (t : ℝ) : 0 ≤ d t := by
    unfold d
    exact add_nonneg (mul_nonneg (by positivity) (adjoint_energy_nonneg _))
      (mul_nonneg hβ (adjoint_energy_nonneg _))
  have hb₀ (t : ℝ) : 0 ≤ b t := by
    unfold b
    exact add_nonneg (mul_nonneg (by positivity) (adjoint_energy_nonneg _))
      (mul_nonneg hD₀ (adjoint_energy_nonneg _))
  have hr₀ (t : ℝ) : 0 ≤ r t := by unfold r; positivity
  refine forward_energy_bound V hT hW
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2 hd)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2 hb)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2 hri)
    (fun t _ => hd₀ t) (fun t _ => hb₀ t) (fun t _ => hr₀ t) ?_
  filter_upwards [hgG, hW.continuousRep_ae_eq hT] with t ht hEt
  let I := WeightedJet.inclusion (m₀ := m₀) (s := 0) (t := 1) (k := k) (l := k + 3 * m₀)
    (by norm_num) (le_add_of_nonneg_right (by positivity))
  have hι : ‖V.ι (u t)‖ ^ 2 = (I (f t)).energy := by
    change ‖weightedEnergyToRange 0 m₀ k (I (f t))‖ ^ 2 = (I (f t)).energy
    exact norm_sq_weightedEnergyToRange (I (f t))
  have he : ‖V.continuousRep 0 T u t‖ ^ 2 = (I (f t)).energy :=
    (congrArg (fun x : projectedEnergyRange P => ‖x‖ ^ (2 : ℕ)) hEt).trans hι
  have hcol := projected_collision_energy_le hK hfwd hk hkin hs₀ hs hγ hγ₁ hw hm A hA hA₀ Q hC
    hD (g t) (G t) (u t) ht.1 ht.2.1 ht.2.2.1 ht.2.2.2.1 ht.2.2.2.2
  have hV := projectedViscosity_energy_le (m₀ := m₀) (k := k) A hlam (u t)
  have hV₀ : 0 ≤ projectedViscosity (m₀ := m₀) (k := k) A lam (f t) (f t) :=
    (adjoint_energy_nonneg _).trans hV
  have hVκ : 0 ≤ (2 * κ) * projectedViscosity (m₀ := m₀) (k := k) A lam (f t) (f t) :=
    mul_nonneg (by positivity) hV₀
  change projectedTransport (m₀ := m₀) (k := k) A hr (f t) (f t) +
    projectedCollisionSum A Q.form (g t + maxwellianState 0 m₀ k) (f t) (f t) +
    projectedSource A Q (g t) (f t) -
    (2 * κ) * projectedViscosity (m₀ := m₀) (k := k) A lam (f t) (f t) +
    d t ≤ r t * (‖V.continuousRep 0 T u t‖ ^ 2 / 2) + b t
  rw [projectedTransport_diag, zero_add, he]
  have hR : r t * ((I (f t)).energy / 2) =
      C * (1 + ‖(g t).val‖ + (1 + ‖(G t).val‖) ^ 2) * (I (f t)).energy := by unfold r; ring
  rw [hR]
  dsimp only [d, b, f] at *
  linarith only [hcol, hVκ]

end KineticTheory.Boltzmann.AMSY

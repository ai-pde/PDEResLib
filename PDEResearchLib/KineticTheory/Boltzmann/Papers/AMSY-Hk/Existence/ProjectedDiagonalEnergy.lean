import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.ProjectedForwardCollision
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.ProjectedEnergySpace

/-! # The forward collision energy (7.11) in the Galerkin range -/

open MeasureTheory PDEResLib Set
open scoped NNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff
open scoped PhaseReal

/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Λ" => (Fin 3 → ℤ)
/-- Complex Schwartz functions on `Vel 3`. -/
local notation "S" => 𝓢(Vel 3, ℂ)
/-- The weighted jet space `WeightedJet s m k`. -/
local notation "J[" s "," m "," k "]" => WeightedJet s m k
/-- The weighted jet space `WeightedJet 1 m (k + 3 * m)`. -/
local notation "V[" m "," k "]" => WeightedJet 1 m (k + 3 * m)

set_option synthInstance.maxHeartbeats 150000 in
/-- `(fun u : WeightedJet s m₀ k => u.energy)` is continuous. -/
theorem WeightedJet.continuous_energy (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    Continuous (fun u : WeightedJet s m₀ k => u.energy) := by
  simp only [← norm_sq_weightedEnergyEmbedding]
  exact (weightedEnergyEmbedding s m₀ k).continuous.norm.pow 2

set_option maxHeartbeats 1100000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- On the projected core the collision energy is controlled by the base energy and lower-order
background and dissipation terms. -/
private theorem projected_collision_energy_core_le {K : CollisionKernel 3} {s γ k α β δ C D : ℝ}
    {B m₀ : ℝ≥0} (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hw : 9 / 2 < k - 2 * (m₀ : ℝ)) (hm : γ / 2 ≤ 3 * (m₀ : ℝ))
    (A : Finset Λ) (hA₀ : 0 ∈ A)
    (Q : ProjectedVelocityCollision K m₀ k)
    (hC : CollisionEnergyDissipationBound K hs₀.le γ k δ α β C m₀) :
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
    ∀ (g : J[0, m₀, k]) (G : J[s, m₀, k + γ / 2])
      (f : V[m₀, k]) (P : Λ → S),
      g.SameTopCoeffs G → g.IsReal → G.IsReal → g.HasNonnegativeDensity → ‖g.val‖ ≤ δ →
      f.IsReal → HasSchwartzTopCoeffs f P → (∀ n ∉ A, P n = 0) →
      projectedCollisionSum A Q.form (g + maxwellianState 0 m₀ k) f f +
        projectedSource A Q g f + α / 2 * (E (J f)).energy +
        β * (J f).energy ≤
        C * (1 + ‖g.val‖ + (1 + ‖G.val‖) ^ 2) * (I f).energy +
          α / 256 * (E G).energy + D * g.energy := by
  intro E hD I J g G f P hg hgr hGr hpos hsmall hfr hP hP₀
  let L := projectedCollisionSum A Q.form (g + maxwellianState 0 m₀ k)
  let S₀ := projectedSource A Q g
  let R := C * (1 + ‖g.val‖ + (1 + ‖G.val‖) ^ 2)
  have hF : (I f).SameTopCoeffs (J f) := fun n =>
    (WeightedJet.toDistribution_coeff_inclusion (by norm_num)
      (le_add_of_nonneg_right (by positivity)) f none n).trans
    (WeightedJet.toDistribution_coeff_inclusion hs.le (add_le_add (le_refl k) hm) f none n).symm
  have hU : (J f).IsReal := by
    intro a
    filter_upwards [f.toDistribution_component_inclusion hs.le (add_le_add (le_refl k) hm) a,
      hfr a] with x hx hr
    exact hx.symm ▸ hr
  have hJP := hasSchwartzTopCoeffs_inclusion hs.le (add_le_add (le_refl k) hm) hP
  have hdiag := hC g (I f) G (J f) hg hF hGr hU hpos hsmall A P hJP hP₀
  change (∑ n ∈ A, (collisionMoment K n (weightedAdjointModeTest m₀ k n (P n))
    g.density (I f).perturbation).re) + α * (E (J f)).energy + β * (J f).energy ≤
      R * (I f).energy at hdiag
  have hsource := hD g G (J f) hg hGr P hJP
  have hfq := projectedFrozenCollision_eq_moments hK hfwd hk hs₀ hs hγ hγ₁ hkin A hw Q
    g f f P P hgr hfr hP hP₀ hP
  have hfs := projectedMaxwellianSource_eq_moments hK hfwd hk hs₀ hs hγ hγ₁ hkin A hA₀ hw Q
    g f P hgr hP
  rw [Complex.re_sum] at hfq
  change L f f = ∑ n ∈ A,
    (collisionMoment K n (weightedAdjointModeTest m₀ k n (P n))
      g.density (I f).perturbation).re at hfq
  change S₀ f = _ at hfs
  change L f f + S₀ f + α / 2 * (E (J f)).energy + β * (J f).energy ≤
    R * (I f).energy + α / 256 * (E G).energy + D * g.energy
  rw [hfq, hfs]
  linarith only [hdiag, hsource]

set_option maxHeartbeats 1100000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The forward estimate uses the same diagonal collision coercivity
as the adjoint proof. The source uses only part of the order-zero loss.
All terms extend by density inside the Galerkin range. -/
theorem projected_collision_energy_le {K : CollisionKernel 3} {s γ k α β δ C D : ℝ}
    {B m₀ : ℝ≥0} (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hw : 9 / 2 < k - 2 * (m₀ : ℝ)) (hm : γ / 2 ≤ 3 * (m₀ : ℝ))
    (A : Finset Λ) (hA : ∀ n ∈ A, -n ∈ A) (hA₀ : 0 ∈ A)
    (Q : ProjectedVelocityCollision K m₀ k)
    (hC : CollisionEnergyDissipationBound K hs₀.le γ k δ α β C m₀) :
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
    ∀ (g : J[0, m₀, k]) (G : J[s, m₀, k + γ / 2])
      (u : realFiniteFourierSpace 1 m₀ (k + 3 * m₀) A),
      g.SameTopCoeffs G → g.IsReal → G.IsReal → g.HasNonnegativeDensity → ‖g.val‖ ≤ δ →
      projectedCollisionSum A Q.form (g + maxwellianState 0 m₀ k) u.val.val u.val.val +
        projectedSource A Q g u.val.val + α / 2 * (E (J u.val.val)).energy +
        β * (J u.val.val).energy ≤
        C * (1 + ‖g.val‖ + (1 + ‖G.val‖) ^ 2) * (I u.val.val).energy +
          α / 256 * (E G).energy + D * g.energy := by
  intro E hD I J g G u hg hgr hGr hpos hsmall
  let L := projectedCollisionSum A Q.form (g + maxwellianState 0 m₀ k)
  let S₀ := projectedSource A Q g
  let R := C * (1 + ‖g.val‖ + (1 + ‖G.val‖) ^ 2)
  let lhs (f : V[m₀, k]) :=
    L f f + S₀ f + α / 2 * (E (J f)).energy + β * (J f).energy
  let rhs (f : V[m₀, k]) := R * (I f).energy + α / 256 * (E G).energy + D * g.energy
  have hVL : Continuous fun f : V[m₀, k] => L f f := L.continuous.clm_apply continuous_id
  have hE := WeightedJet.continuous_energy 0 m₀ (k + γ / 2)
  have hJ := WeightedJet.continuous_energy s m₀ (k + γ / 2)
  have hI := WeightedJet.continuous_energy 0 m₀ k
  have hl : Continuous lhs := ((hVL.add S₀.continuous).add
    ((hE.comp (E.continuous.comp J.continuous)).const_mul (α / 2))).add
    ((hJ.comp J.continuous).const_mul β)
  have hh : Continuous rhs := (((hI.comp I.continuous).const_mul R).add continuous_const).add
    continuous_const
  exact (closure_minimal (t := {f | lhs f ≤ rhs f}) (fun f hf => by
    rcases hf with ⟨hfr, P, hP, hP₀⟩
    exact projected_collision_energy_core_le hK hfwd hk hkin hs₀ hs hγ hγ₁ hw hm
      A hA₀ Q hC hD g G f P hg hgr hGr hpos hsmall hfr hP hP₀) (isClosed_le hl hh))
    (mem_closure_real_finiteSchwartz_fields A hA u.val u.property)

end KineticTheory.Boltzmann.AMSY

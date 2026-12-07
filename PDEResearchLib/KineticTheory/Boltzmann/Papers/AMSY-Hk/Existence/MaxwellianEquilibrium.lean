import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».UpperBounds.MaxwellianPairing
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».UpperBounds.CommutatorCutoff
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.TripleNorm.GaussianDecomposition
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.FrozenCollisionTest

/-! # The Maxwellian equilibrium term in the nonlinear limit -/

open MeasureTheory Set Filter Metric PDEResLib
open scoped NNReal SchwartzMap Topology PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (V × V) × sphere (0 : V) 1
/-- Real Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℝ)

/-- The Maxwellian-weighted test difference changes sign when the incoming and outgoing collision
pairs are exchanged. -/
private theorem maxwellian_pair_swap (h : S) (x : Z) :
    let Ψ (z : (V × V) × (V × V)) :=
      stdMaxwellian 3 z.1.2 * stdMaxwellian 3 z.1.1 * (h z.2.1 - h z.1.1)
    Ψ (collisionPair x).swap = -Ψ (collisionPair x) := by
  intro Ψ
  have he := stdMaxwellian_rpow_mul_post x.1.1 x.1.2 x.2 (norm_eq_of_mem_sphere x.2) 1
  simp only [Real.rpow_one] at he
  change stdMaxwellian 3 (postVelStar x.1.1 x.1.2 x.2) *
    stdMaxwellian 3 (postVel x.1.1 x.1.2 x.2) * (h x.1.1 - h (postVel x.1.1 x.1.2 x.2)) = _
  rw [mul_comm (stdMaxwellian 3 (postVelStar x.1.1 x.1.2 x.2)), he]
  change _ = -(stdMaxwellian 3 x.1.2 * stdMaxwellian 3 x.1.1 *
    (h (postVel x.1.1 x.1.2 x.2) - h x.1.1))
  ring

/-- The Maxwellian equilibrium vanishes on the real velocity tests in the
local weak equation. The proof uses detailed balance and collision exchange. -/
theorem weakCollision_Maxwellian_eq_zero {K : CollisionKernel 3} {s γ : ℝ} {B : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hs₀ : 0 ≤ s) (hs : s < 1) (hγ : 0 < γ)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (h : S) :
    weakCollision K (stdMaxwellian 3) (stdMaxwellian 3) h = 0 := by
  let μ := stdMaxwellianPowerRealSchwartz 3 1 one_pos
  have hμ : (μ : V → ℝ) = stdMaxwellian 3 := by
    funext v
    rw [stdMaxwellianPowerRealSchwartz_apply, Real.rpow_one]
  have hlim := tendsto_cutoff_pairing_schwartz hK hs₀ hs hγ hk hkin μ μ h
  simp only [hμ] at hlim
  apply tendsto_nhds_unique hlim
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  let J := K.angularTruncation ε
  let Ψ (z : (V × V) × (V × V)) :=
    stdMaxwellian 3 z.1.2 * stdMaxwellian 3 z.1.1 * (h z.2.1 - h z.1.1)
  have hΨ : Continuous Ψ := by
    simp only [Ψ, ← hμ]
    fun_prop
  have hI := integral_comp_collisionPair_eq J hk
    (K.measurable_angularTruncation_ang hK.measurable_ang ε) hΨ.stronglyMeasurable
  rw [show (fun x : Z => Ψ (collisionPair x).swap) =
      fun x => -Ψ (collisionPair x) from funext (maxwellian_pair_swap h), integral_neg] at hI
  obtain ⟨_, he⟩ := integral_cutoff_pairing_schwartz hK hfwd hk hkin hγ.le hε μ μ h
  simp only [hμ] at he
  change 0 = Cutoff.weakCollision J (stdMaxwellian 3) (stdMaxwellian 3) h
  rw [he]
  change 0 = ∫ x, Ψ (collisionPair x) ∂J.collisionMeasure
  linarith only [hI]

/-- Detailed balance for the complex velocity tests of the weak equation. -/
theorem weakCollision_Maxwellian_complex_eq_zero {K : CollisionKernel 3}
    {s γ : ℝ} {B : ℝ≥0} (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hs₀ : 0 ≤ s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (φ : 𝓢(V, ℂ)) :
    weakCollision K (stdMaxwellian 3) (stdMaxwellian 3) φ = 0 := by
  let μ := stdMaxwellianPowerRealSchwartz 3 1 one_pos
  have hμ : MemLp (fun v : V => bracket v ^ (3 : ℕ) * stdMaxwellian 3 v) 1 volume := by
    refine (memLp_moment_schwartz μ).ae_eq (ae_of_all _ fun v => ?_)
    rw [stdMaxwellianPowerRealSchwartz_apply, Real.rpow_one]
  let L := weakCollisionSchwartzTestₗ hK hk hs hγ.le hγ₁ hkin hμ hμ
  let R := SchwartzMap.postcompCLM (E := V) Complex.ofRealCLM
  let a := φ.postcompCLM Complex.reCLM
  let b := φ.postcompCLM Complex.imCLM
  have he : φ = R a + Complex.I • R b := by
    ext v
    simp only [R, a, b, add_apply, smul_apply, smul_eq_mul, SchwartzMap.postcompCLM_apply,
      Complex.ofRealCLM_apply, Complex.reCLM_apply, Complex.imCLM_apply]
    rw [mul_comm Complex.I, Complex.re_add_im]
  have hz (f : S) : L (R f) = 0 := by
    change weakCollision K (stdMaxwellian 3) (stdMaxwellian 3) (fun v => (f v : ℂ)) = 0
    rw [weakCollision_ofReal_schwartz_test _ _ _ _ f.differentiable,
      weakCollision_Maxwellian_eq_zero hK hfwd hk hs₀ hs hγ hkin, Complex.ofReal_zero]
  change L φ = 0
  rw [he, map_add, map_smul, hz, hz, smul_zero, add_zero]

/-- The tested self-collision of the full density is the sum of the two
collision terms in the frozen equation at a fixed point. -/
theorem density_collision_eq_frozen {K : CollisionKernel 3} {s γ k : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K) (hk : Measurable K.kin)
    (hs₀ : 0 ≤ s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hw : 9 / 2 < derivativeWeight m₀ k none)
    (g f : WeightedJet 0 m₀ k) (φ : 𝓢(V, ℂ)) :
    (fun x => weakCollision K (g.density x) (f.density x) φ) =ᵐ[volume]
      fun x => weakCollision K (g.density x) (f.perturbation x) φ +
        weakCollision K (g.perturbation x) (stdMaxwellian 3) φ := by
  obtain ⟨J, hJ⟩ := exists_weighted_velocity_moment _ hw
  obtain ⟨Q, hQ⟩ := exists_bilinear_weakCollision_fixed_test hK hk hs hγ.le hγ₁ hkin φ
  have hzero := weakCollision_Maxwellian_complex_eq_zero hK hfwd hk hs₀ hs hγ hγ₁ hkin φ
  let a := f.component none
  refine ae_of_all _ fun x => ?_
  let μ := stdMaxwellianPowerRealSchwartz 3 1 one_pos
  have hμ : MemLp (fun v : V => bracket v ^ (3 : ℕ) * stdMaxwellian 3 v) 1 volume := by
    refine (memLp_moment_schwartz μ).ae_eq (ae_of_all _ fun v => ?_)
    rw [stdMaxwellianPowerRealSchwartz_apply, Real.rpow_one]
  have hp : MemLp (fun v => bracket v ^ (3 : ℕ) * f.perturbation x v) 1 volume :=
    (Lp.memLp (J (a x))).ae_eq (hJ (a x))
  have hD' := hμ.add hp
  have hD : MemLp (fun v => bracket v ^ (3 : ℕ) * f.density x v) 1 volume :=
    hD'.ae_eq (ae_of_all _ fun v => by simp [WeightedJet.density, mul_add])
  have hpg : MemLp (fun v => bracket v ^ (3 : ℕ) * g.perturbation x v) 1 volume :=
    (Lp.memLp (J (g.component none x))).ae_eq (hJ (g.component none x))
  have hG' := hμ.add hpg
  have hG : MemLp (fun v => bracket v ^ (3 : ℕ) * g.density x v) 1 volume :=
    hG'.ae_eq (ae_of_all _ fun v => by simp [WeightedJet.density, mul_add])
  have he : hD.toLp _ = hμ.toLp _ + hp.toLp _ := by
    refine (MemLp.toLp_congr _ hD' (ae_of_all _ fun v => ?_)).trans ?_
    · simp [WeightedJet.density, mul_add]
    · exact MemLp.toLp_add _ _
  have hge : hG.toLp _ = hμ.toLp _ + hpg.toLp _ := by
    refine (MemLp.toLp_congr _ hG' (ae_of_all _ fun v => ?_)).trans ?_
    · simp [WeightedJet.density, mul_add]
    · exact MemLp.toLp_add _ _
  have hμ₀ := (hQ hμ hμ).trans hzero
  change weakCollision K (g.density x) (f.density x) φ =
    weakCollision K (g.density x) (f.perturbation x) φ +
      weakCollision K (g.perturbation x) (stdMaxwellian 3) φ
  rw [← hQ hG hD, ← hQ hG hp, ← hQ hpg hμ, he, map_add]
  have hμ' : Q (hG.toLp _) (hμ.toLp _) = Q (hpg.toLp _) (hμ.toLp _) := by
    rw [hge]
    have ha := (Q.flip (hμ.toLp _)).map_add (hμ.toLp _) (hpg.toLp _)
    change Q (hμ.toLp _ + hpg.toLp _) (hμ.toLp _) =
      Q (hμ.toLp _) (hμ.toLp _) + Q (hpg.toLp _) (hμ.toLp _) at ha
    rw [hμ₀, zero_add] at ha
    exact ha
  rw [hμ', add_comm]

/-- The full density collision form splits into the frozen collision with the perturbation and the
perturbation against the Maxwellian. -/
theorem full_density_collision_eq_frozen {K : CollisionKernel 3} {s γ k : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K) (hk : Measurable K.kin)
    (hs₀ : 0 ≤ s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hw : 9 / 2 < derivativeWeight m₀ k none)
    (f : WeightedJet 0 m₀ k) (φ : 𝓢(V, ℂ)) :
    (fun x => weakCollision K (f.density x) (f.density x) φ) =ᵐ[volume]
      fun x => weakCollision K (f.density x) (f.perturbation x) φ +
        weakCollision K (f.perturbation x) (stdMaxwellian 3) φ :=
  density_collision_eq_frozen hK hfwd hk hs₀ hs hγ hγ₁ hkin hw f f φ

end KineticTheory.Boltzmann.AMSY

import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.ProfileHypotheses

/-! # Energy estimates for the lifted AMSY profiles -/

open Filter MeasureTheory PDEResLib Set
open scoped ENNReal NNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff
open scoped PhaseReal ProjectedSpace ForwardFormInstances
  KineticTheory.Boltzmann.AMSY.ForwardProfileInstances

/-- Volume measure on the position space. -/
local notation "μ" => (volume : Measure Position)
/-- Lebesgue measure on the open time interval `Ioo 0 T`. -/
local notation "ν[" T "]" => Measure.restrict (volume : Measure ℝ) (Ioo 0 T)
/-- The real weighted jet space `WeightedJet.realSubmodule s m (k + γ / 2)`. -/
local notation "W[" s "," γ "," m "," k "]" => WeightedJet.realSubmodule s m (k + γ / 2)
/-- The forward energy subspace `forwardEnergySubmodule 0 m k`. -/
local notation "H[" m "," k "]" => forwardEnergySubmodule 0 m k
/-- The weighted jet space `WeightedJet 0 m k`. -/
local notation "J[" m "," k "]" => WeightedJet 0 m k
/-- The space of square-integrable functions `Lp (WeightedBesselPotentialSpace.realSubmodule (Vel
3) s w) 2 μ`. -/
local notation "V₋[" s "," w "]" => Lp (WeightedBesselPotentialSpace.realSubmodule (Vel 3) s w) 2 μ
/-- The space of square-integrable functions `Lp (Lp ℝ 2 (volume : Measure (Vel 3))) 2 μ`. -/
local notation "H₋" => Lp (Lp ℝ 2 (volume : Measure (Vel 3))) 2 μ

attribute [local instance 4000] WeightedJet.realSubmoduleInnerProductSpace
  WeightedJet.realSubmoduleCompleteSpace

set_option synthInstance.maxHeartbeats 150000

set_option maxHeartbeats 1700000 in
set_option synthInstance.maxHeartbeats 650000 in
/-- The zero phase profile satisfies the velocity dissipation bound for a nonnegative budget. -/
private theorem zero_profile_dissipation {s γ T R k : ℝ} {m₀ : ℝ≥0} (hR : 0 < R) :
    HasVelocityDissipation s γ T (fun _ => (0 : J[m₀, k])) R := by
  let u : ℝ → WeightedJet s m₀ (k + γ / 2) := fun _ => 0
  have hu : MemLp u 2 ν[T] := MemLp.zero
  refine ⟨u, hu, ?_, ?_⟩
  · exact ae_of_all _ fun _ a => by
      change ∀ᵐ x : Position ∂μ,
        ((WeightedJet.component a (0 : WeightedJet s m₀ (k + γ / 2))) x).toDistribution =
        ((WeightedJet.component a (0 : J[m₀, k])) x).toDistribution
      rw [map_zero, map_zero]
      filter_upwards [(Lp.coeFn_zero (E := WeightedBesselPotentialSpace (Vel 3) ℂ s
        (derivativeWeight m₀ (k + γ / 2) a) 2) 2 μ), (Lp.coeFn_zero
          (E := WeightedBesselPotentialSpace (Vel 3) ℂ 0 (derivativeWeight m₀ k a) 2) 2 μ)]
        with x hx hy
      rw [hx, hy]
      simp only [Pi.zero_apply, WeightedBesselPotentialSpace.toDistribution_zero]
  · simpa only [u, norm_zero, zero_pow (by decide : 2 ≠ 0), integral_zero] using hR

set_option maxHeartbeats 650000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- A nonpositive local radius forces the zero trajectory, so its splitting profiles vanish. -/
theorem exists_framework_zero_profiles {K : CollisionKernel 3}
    {s γ k T δ rate η A b N P Q B : ℝ} {m₀ : ℝ≥0}
    {f : ℝ → WeightedJet 0 m₀ k} {f₀ : WeightedJet 0 m₀ k}
    (hδ : δ ≤ 0) (hN : 0 ≤ N) (hB : 0 ≤ B)
    (hloc : IsLocalSolution K s γ T δ f₀ f) :
    let ν := volume.restrict (Ioo 0 T)
    ∃ (p q : ℝ → WeightedJet 0 m₀ k) (E D G : ℝ),
      f =ᵐ[ν] (fun t => p t + q t) ∧ 0 ≤ E ∧ 0 ≤ D ∧ G ≤ A * D ∧
      E ≤ N * ‖f₀‖ ^ 2 + η * (G + E) ∧ b * D ≤ N * ‖f₀‖ ^ 2 + η * (G + E) ∧
      (∀ᵐ t ∂ν, (Real.exp (rate * t) * ‖p t‖) ^ 2 ≤ E) ∧
      (∀ S ≥ 0, (∀ᵐ t ∂ν, ‖p t‖ ≤ Real.exp (-rate * t) * S) →
        ∀ᵐ t ∂ν, ‖q t‖ ≤ B * (Real.exp (-rate * t) * S)) ∧
      (∀ R > P * D, HasVelocityDissipation s γ T p R) ∧
      (∀ R > Q * G, HasVelocityDissipation s γ T q R) := by
  intro ν
  have hf := hloc.ae_zero_of_nonpositive_radius hδ
  have hE : 0 ≤ N * ‖f₀‖ ^ 2 := mul_nonneg hN (sq_nonneg _)
  refine ⟨fun _ => 0, fun _ => 0, 0, 0, 0, ?_, le_rfl, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [add_zero] using hf
  · simp
  · simpa
  · simpa
  · exact ae_of_all _ fun t => by simp
  · intro S hS _
    exact ae_of_all _ fun t => by
      simpa only [norm_zero] using mul_nonneg hB (mul_nonneg (Real.exp_nonneg (-rate * t)) hS)
  all_goals
    intro R hR
    exact zero_profile_dissipation (by simpa only [mul_zero] using hR)

/-- The square energy estimates for the polynomial profile. -/
def FrameworkProfileEnergyBounds {X W H F : Type*} [Norm X] [Norm W] [Norm H] [Norm F]
    (T : ℝ) (C : FrameworkProfileConstants) (f₀ : X) (p : ℝ → X) (u₀ : H)
    (source : ℝ → F) (u : ℝ → W) : Prop :=
  let J := forwardProfileDissipation T C.rate source
  let E := C.pivot * ((‖u₀‖ ^ 2 + J / C.coercivity) * C.growth)
  0 ≤ E ∧ WeightedProfileBound T C.rate E p ∧
    C.coercivity * forwardProfileDissipation T C.rate u ≤ E ∧
    E ≤ C.datum * ‖f₀‖ ^ 2 + C.pivot * (J / C.coercivity * C.growth)

set_option maxHeartbeats 975000 in
/-- The forward profile assumptions yield the framework energy bounds on the stated time horizon.
-/
private theorem frameworkProfileEnergy {V W H X Vm Hm : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Vm] [NormedSpace ℝ Vm] [CompleteSpace Vm]
    [NormedAddCommGroup Hm] [InnerProductSpace ℝ Hm] [CompleteSpace Hm] [Norm X]
    {T : ℝ}
    (C : FrameworkProfileConstants)
    (f₀ : X) (p : ℝ → X)
    (A : LinearEvolutionData V W H) (u₀ : H)
    (F : ℝ → StrongDual ℝ W) (u : ℝ → W)
    (B : WeakerTriple W Vm Hm A.T) {D : Set Vm}
    (hD : Dense (Submodule.span ℝ D : Set Vm))
    (hrep : ForwardWeakerTestRepresentation A B D)
    (hT : A.T = T) (hS : A.skewConst = 0) (hb : A.gardingConst = C.coercivity)
    (hInit : C.pivot * (‖u₀‖ ^ 2 * C.growth) ≤ C.datum * ‖f₀‖ ^ 2)
    (hGrowth : Real.exp (2 * ∫ t in Ioo 0 T, A.gardingCoeff t) ≤ C.growth)
    (hF : WeightedProfileMemLp A.μ C.rate F)
    (hu : WeightedProfileMemLp A.μ C.rate u)
    (hEq : ForwardWeightedEquation A C.rate u₀ F u)
    (hPhysical : ForwardPivotControl ν[T] A.incWH C.pivot u p) :
    FrameworkProfileEnergyBounds T C f₀ p u₀ F u := by
  unfold FrameworkProfileEnergyBounds
  intro J E
  have hμ : A.μ = ν[T] := congrArg (fun t : ℝ => ν[t]) hT
  have hJ : (∫ t in Ioo 0 A.T, ‖Real.exp (C.rate * t) • F t‖ ^ 2) = J := by
    simp only [hT, J, forwardProfileDissipation, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
  have hNu := forward_energyBound_le_of_integral_budgets
    A u₀ (F := fun t => Real.exp (C.rate * t) • F t)
    (N := ∫ t in Ioo 0 A.T, A.gardingCoeff t) (B := J) hS le_rfl hJ.le
  have hJ₀ : 0 ≤ J := integral_nonneg fun _ => sq_nonneg _
  let e := (‖u₀‖ ^ 2 + J / C.coercivity) * C.growth
  have he : A.energyBound u₀ (fun t => Real.exp (C.rate * t) • F t) ≤ e := by
    rw [hb] at hNu
    apply hNu.trans
    apply mul_le_mul_of_nonneg_left _ (add_nonneg (sq_nonneg _)
      (div_nonneg hJ₀ C.coercivity_pos.le))
    simpa only [hT] using hGrowth
  obtain ⟨v, hvEq, hSup, hDiss⟩ := A.exists_weak_solution u₀ hF
  have hSame := A.ae_eq_of_isWeakSolution B hD hrep (Lp.memLp v) hu hvEq hEq
  have hSup' : ∀ᵐ t ∂A.μ, ‖A.incWH (Real.exp (C.rate * t) • u t)‖ ^ 2 ≤ e := by
    filter_upwards [hSame, hSup] with t heq ht
    rw [← heq]
    exact ht.trans he
  have hDiss' : C.coercivity * forwardProfileDissipation T C.rate u ≤ e := by
    have hI := integral_congr_ae (hSame.mono fun t ht => congrArg (fun x => ‖x‖ ^ 2) ht)
    have h := hDiss.trans he
    change A.gardingConst * (∫ t, ‖v t‖ ^ 2 ∂A.μ) ≤ e at h
    rw [hI, hb, hμ] at h
    simpa only [forwardProfileDissipation, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)] using h
  have he₀ : 0 ≤ e := mul_nonneg
    (add_nonneg (sq_nonneg _) (div_nonneg hJ₀ C.coercivity_pos.le)) C.growth_pos.le
  have hCe : e ≤ E := le_mul_of_one_le_left he₀ C.pivot_ge_one
  refine ⟨he₀.trans hCe, ?_, hDiss'.trans hCe, ?_⟩
  · rw [hμ] at hSup'
    filter_upwards [hSup', hPhysical] with t ht hp
    simp only [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at ht
    rw [mul_pow] at ht ⊢
    calc
      _ ≤ (Real.exp (C.rate * t)) ^ 2 * (C.pivot * ‖A.incWH (u t)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hp (sq_nonneg _)
      _ = C.pivot * ((Real.exp (C.rate * t)) ^ 2 * ‖A.incWH (u t)‖ ^ 2) := mul_left_comm _ _ _
      _ ≤ E := mul_le_mul_of_nonneg_left ht (zero_le_one.trans C.pivot_ge_one)
  · change C.pivot * ((‖u₀‖ ^ 2 + J / C.coercivity) * C.growth) ≤ _
    rw [add_mul, mul_add]
    exact add_le_add_left hInit _

set_option maxHeartbeats 975000 in
/-- Apply the forward energy estimate to the physical polynomial lift. -/
theorem frameworkProfileEnergy_of_record {K : CollisionKernel 3} {s γ k T : ℝ}
    {m₀ : ℝ≥0} (hs : 0 ≤ s) (hγ : 0 ≤ γ) (C : FrameworkProfileConstants)
    (f p : ℝ → J[m₀, k]) (f₀ : J[m₀, k]) (R : ℕ) (M : ℝ)
    (A : ForwardEvolutionData s γ k m₀) (u₀ : H[m₀, k])
    (F : ℝ → StrongDual ℝ W[s, γ, m₀, k]) (u : ℝ → W[s, γ, m₀, k])
    {w : ℝ} (B : WeakerTriple W[s, γ, m₀, k] V₋[s, w] H₋ A.T) {D : Set V₋[s, w]}
    (hD : Dense (Submodule.span ℝ D : Set V₋[s, w]))
    (hrep : ForwardWeakerTestRepresentation A B D)
    (hA : PhysicalForwardRecord (K := K) (T := T) hs hγ C f f₀ R M A u₀)
    (hForce : WeightedProfileMemLp A.μ C.rate F)
    (hu : WeightedProfileMemLp A.μ C.rate u)
    (hEq : ForwardWeightedEquation A C.rate u₀ F u)
    (hPhysical : ForwardPhysicalLift hs hγ T u p) :
    FrameworkProfileEnergyBounds T C f₀ p u₀ F u := by
  obtain ⟨hT, hS, hb, _, _, hPivot, hInit, hGrowth, _⟩ := hA
  have hP := hPivot u p hPhysical
  let solve := @frameworkProfileEnergy (ForwardTrialSpace m₀ k) W[s, γ, m₀, k] H[m₀, k]
    J[m₀, k] V₋[s, w] H₋
    (forwardTrialNorm m₀ k) (forwardTrialInner m₀ k) inferInstance
    (ProjectedSpace.instProjectedRealNorm s m₀ (k + γ / 2))
    (WeightedJet.realSubmoduleInnerProductSpace s m₀ (k + γ / 2)) inferInstance
    (forwardEnergySubmoduleNorm 0 m₀ k) (forwardEnergySubmoduleInner 0 m₀ k) inferInstance
    (ForwardProfileInstances.profileLowerTrialNorm s w)
    (ForwardProfileInstances.profileLowerTrialScalar s w) inferInstance
    inferInstance inferInstance inferInstance inferInstance T
  let solveData := solve C f₀ p A u₀ F u B (D := D)
  let solveTests := solveData hD hrep
  let solveBounds := solveTests hT hS hb hInit hGrowth
  exact solveBounds hForce hu hEq hP

set_option maxHeartbeats 800000 in
/-- Recover the unweighted local dissipation from the lifted time-weighted norm. -/
theorem weightedProfileDissipation_of_lift {s γ k T rate R : ℝ} {m₀ : ℝ≥0}
    (hs : 0 ≤ s) (hγ : 0 ≤ γ) (hrate : 0 ≤ rate)
    (u : ℝ → W[s, γ, m₀, k]) (p : ℝ → J[m₀, k])
    (hu : MemLp u 2 ν[T]) (hw : WeightedProfileMemLp ν[T] rate u)
    (hp : ForwardPhysicalLift hs hγ T u p)
    (hR : forwardProfileDissipation T rate u < R) :
    HasVelocityDissipation s γ T p R := by
  have hVal := ((WeightedJet.realSubmodule s m₀ (k + γ / 2)).subtypeL).comp_memLp' hw
  have hu' : MemLp (fun t => (Real.exp (rate * t) : ℂ) • (u t).val) 2 ν[T] := hVal
  have hD' := forward_solution_hasVelocityDissipation hs hγ hrate u hu hu' hR
  obtain ⟨z, hz, hzEq, hzB⟩ := hD'
  refine ⟨z, hz, ?_, hzB⟩
  unfold ForwardPhysicalLift at hp
  dsimp only at hp
  filter_upwards [hzEq, hp] with t ht he a
  rw [← he]
  exact ht a

end KineticTheory.Boltzmann.AMSY

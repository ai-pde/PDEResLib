import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.FrozenCollisionTest
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.LocalStatement
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.YSpace
import PDEResearchLib.Toolkit.FunctionalAnalysis.WeakConvergence.WeakLimitClosedConvex
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Weighted.Real

/-! # The real solution space for the viscous transposition argument -/

open MeasureTheory PDEResLib Set
open scoped ENNReal NNReal PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- If `A` is closed, then `{u : Lp E 2 ν | ∀ᵐ x ∂ν, u x ∈ A}` is closed. -/
private theorem isClosed_ae_mem_Lp {X E : Type*} [MeasurableSpace X] {ν : Measure X}
    [NormedAddCommGroup E] {A : Set E} (hA : IsClosed A) :
    IsClosed {u : Lp E 2 ν | ∀ᵐ x ∂ν, u x ∈ A} := by
  rw [← isSeqClosed_iff_isClosed]
  intro u v hu hconv
  have hn := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' u v).mp hconv
  have hm := tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (fun n => Lp.aestronglyMeasurable (u n)) (Lp.aestronglyMeasurable v) hn
  obtain ⟨ns, _, h⟩ := hm.exists_seq_tendsto_ae
  have hu' : ∀ᵐ x ∂ν, ∀ j, u (ns j) x ∈ A := ae_all_iff.mpr fun j => hu (ns j)
  filter_upwards [h, hu'] with x hx hux
  exact hA.mem_of_tendsto hx (Filter.Eventually.of_forall hux)

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 600000 in
/-- The zero weighted jet is real. -/
theorem WeightedJet.isReal_zero (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    (0 : WeightedJet s m₀ k).IsReal := by
  intro a
  rw [map_zero]
  filter_upwards [Lp.coeFn_zero
    (WeightedBesselPotentialSpace (Vel 3) ℂ s (derivativeWeight m₀ k a) 2)
    (2 : ℝ≥0∞) (volume : Measure Position)] with x hx
  change (⇑(0 : PhaseL2 s (derivativeWeight m₀ k a))) x = _ at hx
  rw [hx, Pi.zero_apply, WeightedBesselPotentialSpace.toDistribution_zero]
  exact TemperedDistribution.isReal_zero

set_option synthInstance.maxHeartbeats 150000 in
/-- Real weighted jets are closed under addition. -/
theorem WeightedJet.IsReal.add {s k : ℝ} {m₀ : ℝ≥0} {f g : WeightedJet s m₀ k}
    (hf : f.IsReal) (hg : g.IsReal) : (f + g).IsReal := by
  intro a
  rw [map_add]
  filter_upwards [Lp.coeFn_add (f.component a) (g.component a), hf a, hg a] with x hx hfx hgx
  rw [hx, Pi.add_apply, WeightedBesselPotentialSpace.toDistribution_add]
  exact hfx.add hgx

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Real scalar multiplication preserves reality of a weighted jet. -/
theorem WeightedJet.IsReal.real_smul {s k : ℝ} {m₀ : ℝ≥0} {f : WeightedJet s m₀ k}
    (hf : f.IsReal) (r : ℝ) : (((r : ℂ) • f) : WeightedJet s m₀ k).IsReal := by
  intro a
  rw [map_smul]
  filter_upwards [Lp.coeFn_smul (r : ℂ) (f.component a), hf a] with x hx hfx
  rw [hx, Pi.smul_apply, WeightedBesselPotentialSpace.toDistribution_smul]
  exact hfx.real_smul r

set_option synthInstance.maxHeartbeats 150000 in
/-- The real scalar action on complex weighted jets obtained by restriction of scalars. -/
private abbrev weightedJetModuleReal (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    Module ℝ (WeightedJet s m₀ k) :=
  Module.restrictScalars ℝ ℂ (WeightedJet s m₀ k)

set_option synthInstance.maxHeartbeats 150000 in
/-- The real linear subspace used as the domain for the viscous solution. -/
def WeightedJet.realSubmodule (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    @Submodule ℝ (WeightedJet s m₀ k) _ _ (weightedJetModuleReal s m₀ k) where
  carrier := {f | f.IsReal}
  zero_mem' := WeightedJet.isReal_zero s m₀ k
  add_mem' hf hg := WeightedJet.IsReal.add hf hg
  smul_mem' r _ hf := WeightedJet.IsReal.real_smul hf r

/-- Reality of the velocity distributions is closed in the jet norm. -/
theorem WeightedJet.isClosed_isReal (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    IsClosed {f : WeightedJet s m₀ k | f.IsReal} := by
  let A (a : SpatialDerivative) :=
    WeightedBesselPotentialSpace.realSubmodule (Vel 3) s (derivativeWeight m₀ k a)
  let B (a : SpatialDerivative) : Set (WeightedJet s m₀ k) :=
    {f | ∀ᵐ x : Position ∂volume, f.component a x ∈ A a}
  have h (a : SpatialDerivative) : IsClosed (B a) := by
    exact (isClosed_ae_mem_Lp (ν := (volume : Measure Position))
      (WeightedBesselPotentialSpace.isClosed_realSubmodule (E := Vel 3) s
        (derivativeWeight m₀ k a))).preimage
        (WeightedJet.component (s := s) (m₀ := m₀) (k := k) a).continuous
  have he : {f : WeightedJet s m₀ k | f.IsReal} = ⋂ a : SpatialDerivative, B a := by
    ext f
    rw [Set.mem_iInter]
    rfl
  rw [he]
  exact isClosed_iInter h

set_option synthInstance.maxHeartbeats 150000 in
/-- The inner product space structure over `ℝ` on `WeightedJet.realSubmodule s m₀ k`. -/
instance WeightedJet.realSubmoduleInnerProductSpace (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    InnerProductSpace ℝ (WeightedJet.realSubmodule s m₀ k) := by
  letI : InnerProductSpace ℝ (WeightedJet s m₀ k) :=
    InnerProductSpace.rclikeToReal ℂ (WeightedJet s m₀ k)
  exact Submodule.innerProductSpace (WeightedJet.realSubmodule s m₀ k)

set_option synthInstance.maxHeartbeats 80000 in
/-- `WeightedJet.realSubmodule s m₀ k` is complete. -/
instance WeightedJet.realSubmoduleCompleteSpace (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    CompleteSpace (WeightedJet.realSubmodule s m₀ k) :=
  (WeightedJet.isClosed_isReal s m₀ k).isComplete.completeSpace_coe

/-- The density cone is closed under convergence of the weighted
energy jet. -/
theorem WeightedJet.isClosed_hasNonnegativeDensity (m₀ : ℝ≥0) (k : ℝ) :
    IsClosed {f : WeightedJet 0 m₀ k | f.HasNonnegativeDensity} := by
  let w := derivativeWeight m₀ k none
  let P := PhaseL2 0 w
  let M := maxwellianPhase w
  let A := {u : WeightedBesselPotentialSpace (Vel 3) ℂ 0 w 2 |
    ∀ᵐ v : Vel 3 ∂volume, 0 ≤ (velocityRepresentative u v).re}
  have hAeq (u : WeightedBesselPotentialSpace (Vel 3) ℂ 0 w 2) :
      u ∈ A ↔ ∀ᵐ v : Vel 3 ∂volume, 0 ≤ weightedVelocityReal w u v := by
    constructor
    · intro h
      filter_upwards [h, ae_weightedVelocityReal w u] with v hv he
      rw [he]
      exact mul_nonneg (bracket_rpow_nonneg _ _) hv
    · intro h
      filter_upwards [h, ae_weightedVelocityReal w u] with v hv he
      rw [he] at hv
      exact nonneg_of_mul_nonneg_right hv (Real.rpow_pos_of_pos (bracket_pos v) _)
  have hA : IsClosed A := by
    have he : A = (weightedVelocityReal w) ⁻¹' {b : Lp ℝ 2 (volume : Measure (Vel 3)) |
        ∀ᵐ v : Vel 3 ∂volume, b v ∈ Ici (0 : ℝ)} :=
      Set.ext hAeq
    rw [he]
    exact (isClosed_ae_mem_Lp isClosed_Ici).preimage (weightedVelocityReal w).continuous
  let J (f : WeightedJet 0 m₀ k) : P := f.component none + M
  have hJ : Continuous J := (WeightedJet.component (s := 0) (m₀ := m₀)
    (k := k) none).continuous.add continuous_const
  have he : {f : WeightedJet 0 m₀ k | f.HasNonnegativeDensity} =
      J ⁻¹' {f : P | ∀ᵐ x : Position ∂volume, f x ∈ A} := by
    ext f
    constructor
    · intro hf
      filter_upwards [hf, ae_velocityRepresentative_add_maxwellianPhase w (f.component none)]
        with x hx hrep
      filter_upwards [hx, hrep] with v hv he
      change 0 ≤ (velocityRepresentative ((f.component none + M) x) v).re
      rw [he]
      exact hv
    · intro hf
      filter_upwards [hf, ae_velocityRepresentative_add_maxwellianPhase w (f.component none)]
        with x hx hrep
      filter_upwards [hx, hrep] with v hv he
      change 0 ≤ stdMaxwellian 3 v + (velocityRepresentative (f.component none x) v).re
      rwa [← he]
  rw [he]
  exact (isClosed_ae_mem_Lp hA).preimage hJ

end KineticTheory.Boltzmann.AMSY

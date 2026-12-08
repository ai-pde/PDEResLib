import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.CollisionEvaluation
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.SliceEnergy
import PDEResearchLib.KineticTheory.Boltzmann.PhaseSobolev.WeightedComponents
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Closedness of the non-isotropic collision graph on one phase component -/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (V × V) × sphere (0 : V) 1

/-- The phase collision vector depends only on the almost-everywhere class. -/
theorem phaseCollisionVector_congr_ae (K : CollisionKernel 3) {f g : Phase → ℝ}
    (h : f =ᵐ[volume] g) : phaseCollisionVector f =ᵐ[phaseCollisionMeasure K]
      phaseCollisionVector g := by
  filter_upwards [ae_phaseCollision_velocities K h] with y hy
  simp only [phaseCollisionVector, hy.1, hy.2.1, hy.2.2]

/-- The two collision components in their real Hilbert space. -/
abbrev CollisionL2 (K : CollisionKernel 3) :=
  Lp (WithLp 2 (ℝ × ℝ)) 2 (phaseCollisionMeasure K)

/-- The collision graph on one phase component is closed. A convergent
sequence has a subsequence converging a.e. in both `L²` factors. -/
theorem isClosed_componentCollisionGraph (K : CollisionKernel 3) :
    IsClosed {p : PhaseL2 3 3 × CollisionL2 K |
      ⇑p.2 =ᵐ[phaseCollisionMeasure K] phaseCollisionVector p.1} := by
  refine IsSeqClosed.isClosed fun u p hu hp => ?_
  have hp₁ := continuous_fst.continuousAt.tendsto.comp hp
  obtain ⟨m, hm, hm'⟩ := (tendstoInMeasure_of_tendsto_Lp hp₁).exists_seq_tendsto_ae
  have hp₂ := (continuous_snd.continuousAt.tendsto.comp hp).comp hm.tendsto_atTop
  obtain ⟨n, hn, hn'⟩ := (tendstoInMeasure_of_tendsto_Lp hp₂).exists_seq_tendsto_ae
  have hEq : ∀ᵐ y ∂phaseCollisionMeasure K, ∀ k,
      (u (m (n k))).2 y = phaseCollisionVector (u (m (n k))).1 y :=
    ae_all_iff.2 fun k => hu (m (n k))
  filter_upwards [hEq, hn', ae_phaseCollision_velocities K hm'] with y hy h₂ h₁
  let q (v : V) := Real.sqrt (stdMaxwellian 3 v)
  let vPost := postVel y.2.1.1 y.2.1.2 y.2.2
  have hV := h₁.1.comp hn.tendsto_atTop
  have hStar := h₁.2.1.comp hn.tendsto_atTop
  have hPost := h₁.2.2.comp hn.tendsto_atTop
  have hlim : Tendsto (fun k => phaseCollisionVector (u (m (n k))).1 y) atTop
      (𝓝 (phaseCollisionVector p.1 y)) :=
    ((WithLp.prod_continuous_toLp 2 ℝ ℝ).tendsto _).comp
      (((hPost.sub hV).const_mul (q y.2.1.2)).prodMk_nhds
        (hStar.mul_const (q vPost - q y.2.1.1)))
  exact tendsto_nhds_unique h₂ (hlim.congr fun k => (hy k).symm)

end KineticTheory.Boltzmann.AMUXY.JFA

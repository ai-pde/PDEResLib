import PDEResearchLib.KineticTheory.Boltzmann.PhaseSobolev.WeightedComponents
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.SliceEnergy

/-! # Closedness of the non-isotropic collision graph on one phase component -/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

variable {d : ℕ}

local notation "V" => Vel d
local notation "Z" => (V × V) × sphere (0 : V) 1

/-- Pre- and post-collisional evaluation preserves properties that hold
for almost every velocity. Use the unit-kernel pre/post exchange before
passing to the collision measure by absolute continuity. -/
theorem ae_collision_velocities (K : CollisionKernel d) {p : V → Prop}
    (h : ∀ᵐ v ∂volume, p v) :
    ∀ᵐ y : Z ∂K.collisionMeasure,
      p y.1.1 ∧ p y.1.2 ∧ p (postVel y.1.1 y.1.2 y.2) := by
  obtain ⟨t, hpt, ht, ht0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  let ν : Measure (V × V) := volume.prod volume
  let μ : Measure Z := ν.prod (sphereMeasure d)
  let U : CollisionKernel d := ⟨fun _ => 1, fun _ => 1, fun _ => zero_le_one, fun _ => zero_le_one⟩
  have hU : U.collisionMeasure = μ := by simp [CollisionKernel.collisionMeasure, U, μ, ν,
    CollisionKernel.B]
  have hs := map_collisionPair_eq U measurable_const measurable_const
  rw [hU] at hs
  have hnt : ∀ᵐ v : V ∂volume, v ∉ t := measure_eq_zero_iff_ae_notMem.1 ht0
  have hPair : ∀ᵐ q : V × V ∂ν, q.1 ∉ t ∧ q.2 ∉ t :=
    ((Measure.quasiMeasurePreserving_fst (μ := volume) (ν := volume)).ae hnt).and
      ((Measure.quasiMeasurePreserving_snd (μ := volume) (ν := volume)).ae hnt)
  have hPre : ∀ᵐ y : Z ∂μ, y.1.1 ∉ t ∧ y.1.2 ∉ t :=
    (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := sphereMeasure d)).ae hPair
  have hp : Measurable (collisionPair (d := d)) := continuous_collisionPair.measurable
  have hS : MeasurableSet {r : (V × V) × (V × V) | r.1.1 ∉ t ∧ r.1.2 ∉ t} :=
    (measurable_fst.fst ht).compl.inter (measurable_fst.snd ht).compl
  have hFrom : ∀ᵐ r ∂μ.map collisionPair, r.1.1 ∉ t ∧ r.1.2 ∉ t :=
    (ae_map_iff hp.aemeasurable hS).2 hPre
  rw [hs] at hFrom
  have hPost := ae_of_ae_map (measurable_swap.comp hp).aemeasurable hFrom
  have hac : K.collisionMeasure ≪ μ := withDensity_absolutelyContinuous _ _
  have hp' (v : V) (hv : v ∉ t) : p v := by
    by_contra hn
    exact hv (hpt hn)
  filter_upwards [hac hPre, hac hPost] with y hy₁ hy₂
  exact ⟨hp' _ hy₁.1, hp' _ hy₁.2, hp' _ hy₂.1⟩

/-- Almost-everywhere phase properties hold at all three evaluations in the
two non-isotropic increments. -/
theorem ae_phaseCollision_velocities (K : CollisionKernel 3) {p : Phase → Prop}
    (h : ∀ᵐ z ∂volume, p z) :
    ∀ᵐ y ∂phaseCollisionMeasure K, p (y.1, y.2.1.1) ∧ p (y.1, y.2.1.2) ∧
      p (y.1, postVel y.2.1.1 y.2.1.2 y.2.2) := by
  letI : SigmaFinite K.collisionMeasure := by
    unfold CollisionKernel.collisionMeasure
    set_option synthInstance.maxSize 512 in infer_instance
  obtain ⟨t, htP, ht, ht0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have hnt : ∀ᵐ z : Phase ∂volume, z ∉ t := measure_eq_zero_iff_ae_notMem.1 ht0
  have hs := Measure.ae_ae_of_ae_prod hnt
  have hp : Measurable (fun y : PhaseCollision => (y.1, y.2.1.1)) ∧
      Measurable (fun y : PhaseCollision => (y.1, y.2.1.2)) ∧
      Measurable (fun y : PhaseCollision => (y.1, postVel y.2.1.1 y.2.1.2 y.2.2)) := by
    refine ⟨?_, ?_, ?_⟩ <;> fun_prop
  rcases hp with ⟨h₁, h₂, h₃⟩
  have hm : MeasurableSet {y : PhaseCollision | (y.1, y.2.1.1) ∉ t ∧ (y.1, y.2.1.2) ∉ t ∧
      (y.1, postVel y.2.1.1 y.2.1.2 y.2.2) ∉ t} :=
    (h₁ ht).compl.inter ((h₂ ht).compl.inter (h₃ ht).compl)
  have h := (Measure.ae_prod_iff_ae_ae hm).2 (hs.mono fun x hx => ae_collision_velocities K hx)
  filter_upwards [h] with y hy
  exact ⟨not_not.mp fun hn => hy.1 (htP hn), not_not.mp fun hn => hy.2.1 (htP hn),
    not_not.mp fun hn => hy.2.2 (htP hn)⟩

end KineticTheory.Boltzmann.AMUXY.JFA

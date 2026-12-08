import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Adjoint.Cutoff.UniformCutoff
import Mathlib.Order.Filter.Curry

/-! # The two cutoff limits on phase collision tests

The phase pairing with an angular cutoff `ε` and a relative-speed bound `R` converges to the
noncutoff phase pairing, first as `R → ∞` and then as `ε → 0`. Both limits use dominated convergence
with the absolute integrand of the noncutoff kernel as dominating function. The angular limit also
uses that the symmetric integrand vanishes on the collision diagonal.

## Main results

* `phaseBackgroundPairing_eq_integral_of_integrable`: the phase pairing as an integral on
  `ℝ³ₓ × (collision space)`.
* `tendsto_phaseBackgroundPairing_relativeSpeedRestriction`: the limit `R → ∞`.
* `tendsto_phaseBackgroundPairing_angularTruncation`: the limit `ε → 0⁺`.
* `tendsto_phaseBackgroundPairing_cutoffs`: the iterated limit along `(𝓝[>] 0).curry atTop`, used in
  `Adjoint/Riesz/CollisionRieszAgreement.lean`.

## Proof outline

Both limits go through `tendsto_phaseBackgroundPairing_of_slice`. For a.e. position the slice
integrand is integrable, and its integral against the restricted collision measures converges. For
the relative speed this is dominated convergence. For the angular cutoff it is the
`tendsto_integral_collisionPair_angularTruncation` limit of the shared library, which uses that the
symmetric integrand vanishes on the collision diagonal. The iterated limit combines the two by a
triangle inequality in the curried filter.
-/

open Filter MeasureTheory Metric PDEResLib
open scoped ENNReal Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

local notation "V" => Vel 3
local notation "Z" => (V × V) × sphere (0 : V) 1
local notation "ν" => (volume : Measure V)

/-- The phase pairing is one half of the product-space integral of its absolutely integrable
symmetric integrand. -/
theorem phaseBackgroundPairing_eq_integral_of_integrable
    {K : CollisionKernel 3} {m : V → ℝ} {f g h : Phase → ℝ}
    (hI : Integrable (phaseBackgroundIntegrand m f g h) ((ν).prod K.collisionMeasure)) :
    phaseBackgroundPairing K m f g h =
      (1 / 2 : ℝ) * ∫ z, phaseBackgroundIntegrand m f g h z ∂((ν).prod K.collisionMeasure) := by
  rw [integral_prod _ hI, ← integral_const_mul]
  rfl

/-- Abstract limit: if the restricted collision measures are dominated by the full one and the
pairing converges for a.e. position slice, then the phase pairings converge, by dominated
convergence in `x`. -/
private theorem tendsto_phaseBackgroundPairing_of_slice {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {K : CollisionKernel 3} {J : ι → CollisionKernel 3}
    (hJ : ∀ i, (J i).collisionMeasure ≤ K.collisionMeasure)
    {m : V → ℝ} {f g h : Phase → ℝ}
    (hI : Integrable (phaseBackgroundIntegrand m f g h) ((ν).prod K.collisionMeasure))
    (hSlice : ∀ᵐ x : V ∂ν,
      Integrable (fun z => phaseBackgroundIntegrand m f g h (x, z)) K.collisionMeasure →
      Tendsto (fun i => ∫ z, phaseBackgroundIntegrand m f g h (x, z) ∂(J i).collisionMeasure)
        l (𝓝 (∫ z, phaseBackgroundIntegrand m f g h (x, z) ∂K.collisionMeasure))) :
    Tendsto (fun i => phaseBackgroundPairing (J i) m f g h) l
      (𝓝 (phaseBackgroundPairing K m f g h)) := by
  let F := phaseBackgroundIntegrand m f g h
  let U (i : ι) (x : V) := ∫ z, F (x, z) ∂(J i).collisionMeasure
  let A (x : V) := ∫ z, ‖F (x, z)‖ ∂K.collisionMeasure
  have hUi (i : ι) : AEStronglyMeasurable (U i) ν := by
    exact (hI.mono_measure (Measure.prod_mono le_rfl (hJ
      i))).integral_prod_left.aestronglyMeasurable
  have hA : Integrable A ν := hI.integral_norm_prod_left
  have hB (i : ι) : ∀ᵐ x ∂ν, ‖U i x‖ ≤ A x := hI.prod_right_ae.mono fun x hx =>
    (norm_integral_le_integral_norm _).trans
      (integral_mono_measure (hJ i) (ae_of_all _ fun _ => norm_nonneg _) hx.norm)
  have hPoint : ∀ᵐ x ∂ν, Tendsto (fun i => U i x) l (𝓝 (∫ z, F (x, z) ∂K.collisionMeasure)) := by
    filter_upwards [hSlice, hI.prod_right_ae] with x h₁ h₂
    exact h₁ h₂
  have ht := tendsto_integral_filter_of_dominated_convergence A (Eventually.of_forall hUi)
    (Eventually.of_forall hB) hA hPoint
  have hEnd := ht.const_mul (1 / 2 : ℝ)
  unfold phaseBackgroundPairing
  simp_rw [backgroundCollisionPairing, integral_const_mul]
  exact hEnd

/-- The relative-speed bound is removed in the phase pairing by domination by the absolute phase
collision integrand. -/
theorem tendsto_phaseBackgroundPairing_relativeSpeedRestriction
    {K : CollisionKernel 3} {m : V → ℝ} {f g h : Phase → ℝ}
    (hI : Integrable (phaseBackgroundIntegrand m f g h) ((ν).prod K.collisionMeasure)) :
    Tendsto (fun R => phaseBackgroundPairing (relativeSpeedRestriction K R) m f g h)
      atTop (𝓝 (phaseBackgroundPairing K m f g h)) := by
  refine tendsto_phaseBackgroundPairing_of_slice (fun R => ?_) hI
    (ae_of_all _ fun x hx => ?_)
  · rw [relativeSpeedRestriction_collisionMeasure]
    exact Measure.restrict_le_self
  · have ht := tendsto_backgroundCollisionPairing_relativeSpeedRestriction
      m (fun v => f (x, v)) (fun v => g (x, v)) (fun v => h (x, v)) hx
    have hs := ht.const_mul (2 : ℝ)
    simpa only [backgroundCollisionPairing, ← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
      one_mul, phaseBackgroundIntegrand] using hs

/-- The angular limit `ε → 0⁺` of the symmetric phase pairing. It uses the exact vanishing of the
integrand on the collision diagonal. -/
theorem tendsto_phaseBackgroundPairing_angularTruncation
    {K : CollisionKernel 3} (hk : Measurable K.kin) (hb : Measurable K.ang)
    {m : V → ℝ} {f g h : Phase → ℝ}
    (hI : Integrable (phaseBackgroundIntegrand m f g h) ((ν).prod K.collisionMeasure)) :
    Tendsto (fun ε => phaseBackgroundPairing (K.angularTruncation ε) m f g h)
      (𝓝[>] (0 : ℝ)) (𝓝 (phaseBackgroundPairing K m f g h)) := by
  refine tendsto_phaseBackgroundPairing_of_slice (collisionMeasure_angularTruncation_le K) hI
    (ae_of_all _ fun x hx => ?_)
  let F (p : (V × V) × (V × V)) :=
    perturbationInputDifference (fun v => f (x, v)) (fun v => g (x, v)) p *
      backgroundTestDifference m (fun v => h (x, v)) p
  exact tendsto_integral_collisionPair_angularTruncation K hk hb (D := F)
    (fun p => by simp [F, perturbationInputDifference]) hx

/-- In the iterated filter, the relative-speed cutoff is removed first and the angular cutoff then
tends to zero. It combines `tendsto_phaseBackgroundPairing_relativeSpeedRestriction`, for each
`ε > 0` with the kernel `K.angularTruncation ε`, with
`tendsto_phaseBackgroundPairing_angularTruncation`. -/
theorem tendsto_phaseBackgroundPairing_cutoffs
    {K : CollisionKernel 3} (hk : Measurable K.kin) (hb : Measurable K.ang)
    {m : V → ℝ} {f g h : Phase → ℝ}
    (hI : Integrable (phaseBackgroundIntegrand m f g h) ((ν).prod K.collisionMeasure)) :
    Tendsto (fun z : ℝ × ℝ => phaseBackgroundPairing
      (relativeSpeedRestriction (K.angularTruncation z.1) z.2) m f g h)
      ((𝓝[>] (0 : ℝ)).curry atTop) (𝓝 (phaseBackgroundPairing K m f g h)) := by
  rw [Metric.tendsto_nhds]
  intro r hr
  rw [eventually_curry_iff]
  have hOuter := Metric.tendsto_nhds.mp (tendsto_phaseBackgroundPairing_angularTruncation hk hb hI)
    (r / 2) (by positivity)
  filter_upwards [hOuter] with ε hε
  let J := K.angularTruncation ε
  have hInner := Metric.tendsto_nhds.mp (tendsto_phaseBackgroundPairing_relativeSpeedRestriction
    (hI.mono_measure (Measure.prod_mono le_rfl (collisionMeasure_angularTruncation_le K ε))))
    (r / 2) (by positivity)
  filter_upwards [hInner] with R hR
  apply (dist_triangle _ (phaseBackgroundPairing J m f g h) _).trans_lt
  exact (add_lt_add hR hε).trans_le (by linarith)

end KineticTheory.Boltzmann.AMUXY.JFA

import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Leibniz.VelocityLeibniz
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.GaussianTestBound
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.WeightTransfer
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.FormApproximation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Velocity.Comparisons
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Dissipation.CollisionGraph
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.CollisionEnergy.SchwartzCutoffPairing

/-! # Testing the velocity Leibniz rule at an angular cutoff

The trilinear operator of (4.4) in [AMUXY12] is `T(f, g, m) = ∫∫ B m_* (f'_* g' - f_* g) dv_* dσ`.
At a positive angular cutoff its tested form `(T(f, g, m), h)` is an absolutely convergent
integral for Schwartz `f, g, m, h`. In the coordinates `(v, u = v - v_*, σ)` all four functions are
evaluated at translates of the same test velocity `v`, since `v'` and `v'_*` are `v` plus
quantities depending only on `(u, σ)`. Integrating by parts in `v` at fixed `(u, σ)`
(`VelocityLeibniz`) then moves a velocity derivative from the test onto `f`, `g` and `m`.

## Main definitions

* `AMUXY.JFA.testedCollisionT K f g m h = ∫ (f'_* g' - f_* g) m_* h dμ_K`.
* `AMUXY.JFA.relativeVelocityCoords`: the shear `(v, u, σ) ↦ ((v, v - u), σ)`.
* `AMUXY.JFA.relativeCollisionIntegrand`: the integrand at fixed relative velocity and angle.

## Main results

* `AMUXY.JFA.integrable_testedCollisionT_cutoff`: absolute integrability at positive cutoff.
* `AMUXY.JFA.testedCollisionT_eq_integral_relative`: Fubini in relative coordinates.
* `IsPowerLawNonCutoff.testedCollisionT_cutoff_lineDeriv_test`: the cutoff Leibniz rule
  `-(T(f, g, m), ∂_e h) = (T(∂_e f, g, m), h) + (T(f, ∂_e g, m), h) + (T(f, g, ∂_e m), h)`.

The angular cutoff is removed in `BackgroundAngularLimit`.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open MeasureTheory Metric PDEResLib
open scoped SchwartzMap LineDeriv ENNReal

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "Ω" => sphere (0 : V) 1
local notation "Z" => (V × V) × Ω
local notation "Y" => V × Ω

/-- The tested trilinear operator (T) of (4.4), as an absolutely integrable
gain-minus-loss pairing when the angular cutoff is positive:
`∫ (f(v'_*) g(v') - f(v_*) g(v)) m(v_*) h(v) dμ_K`. -/
def AMUXY.JFA.testedCollisionT (K : CollisionKernel 3) (f g m h : S) : ℝ :=
  ∫ x : Z, perturbationInputDifference f g (collisionPair x) * (m x.1.2 * h x.1.1)
    ∂K.collisionMeasure

/-- The change from the test velocity and relative velocity to the two incoming velocities:
`(v, u, σ) ↦ ((v, v - u), σ)`, as a measurable equivalence. -/
def AMUXY.JFA.relativeVelocityCoords : V × Y ≃ᵐ Z where
  toFun x := ((x.1, x.1 - x.2.1), x.2.2)
  invFun x := (x.1.1, x.1.1 - x.1.2, x.2)
  left_inv x := by simp
  right_inv x := by simp
  measurable_toFun := by
    change Measurable (fun x : V × Y => ((x.1, x.1 - x.2.1), x.2.2))
    fun_prop
  measurable_invFun := by
    change Measurable (fun x : Z => (x.1.1, x.1.1 - x.1.2, x.2))
    fun_prop

/-- The shear and reassociation have unit Jacobian. -/
theorem AMUXY.JFA.measurePreserving_relativeVelocityCoords :
    MeasurePreserving relativeVelocityCoords
      ((volume : Measure V).prod (volume.prod (sphereMeasure 3)))
      ((volume.prod volume).prod (sphereMeasure 3)) := by
  let ν : Measure V := volume
  let σ := sphereMeasure 3
  have hneg := (MeasurePreserving.id ν).prod (Measure.measurePreserving_neg ν)
  have hsub := (hneg.comp (measurePreserving_prod_sub ν ν)).prod (MeasurePreserving.id σ)
  have h := hsub.comp ((measurePreserving_prodAssoc ν ν σ).symm MeasurableEquiv.prodAssoc)
  refine h.congr relativeVelocityCoords.measurable (ae_of_all _ fun x => ?_)
  change ((x.1, -(x.2.1 - x.1)), x.2.2) = ((x.1, x.1 - x.2.1), x.2.2)
  rw [neg_sub]

/-- The velocity increment is unchanged by simultaneous translation: `v'` and `v'_*` computed from
`(v, v - u, σ)` are `v` plus the post-collisional velocities computed from `(0, -u, σ)`. -/
theorem AMUXY.JFA.postVel_relative (v u : V) (σ : Ω) :
    postVel v (v - u) σ = v + postVel 0 (-u) σ ∧
      postVelStar v (v - u) σ = v + postVelStar 0 (-u) σ := by
  simp only [postVel, postVelStar, sub_sub_cancel, zero_sub, neg_neg, zero_add]
  constructor <;> module

/-- A Schwartz collision integrand is absolutely integrable at a positive
angular cutoff. Reversal supplies the outgoing product from the incoming one. -/
theorem AMUXY.JFA.integrable_testedCollisionT_cutoff {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    {ε : ℝ} (hε : 0 < ε) (f g m h : S) :
    Integrable (fun x : Z => perturbationInputDifference f g (collisionPair x) *
      (m x.1.2 * h x.1.1)) (K.angularTruncation ε).collisionMeasure := by
  let J := K.angularTruncation ε
  let F (p : (V × V) × (V × V)) := f p.1.2 * g p.1.1
  have hF : Continuous F :=
    (f.continuous.comp continuous_fst.snd).mul (g.continuous.comp continuous_fst.fst)
  obtain ⟨A, hA⟩ := hK.exists_angular_tail_bound
  have hIn := hA.integrable_incoming_schwartz_angularTruncation (by decide)
    (by simpa using hK.neg_three_lt_gamma) hk zero_le_one
    (fun r hr => by rw [one_mul, hkin r hr]) hε f g
  have hOut := (integrable_comp_collisionPair_iff J hk
    (K.measurable_angularTruncation_ang hK.measurable_angular ε) hF.stronglyMeasurable).mp hIn
  have hD : Integrable (fun x : Z => perturbationInputDifference f g (collisionPair x))
      J.collisionMeasure := hOut.sub hIn
  have hm : Measurable (fun x : Z => m x.1.2 * h x.1.1) :=
    (m.continuous.measurable.comp measurable_fst.snd).mul
      (h.continuous.measurable.comp measurable_fst.fst)
  exact hD.mul_bdd (c := SchwartzMap.seminorm ℝ 0 0 m * SchwartzMap.seminorm ℝ 0 0 h)
    hm.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [norm_mul]
      exact mul_le_mul (SchwartzMap.norm_le_seminorm ℝ m _) (SchwartzMap.norm_le_seminorm ℝ h _)
        (norm_nonneg _) (apply_nonneg _ _))

/-- The outer factor used when the velocity test is integrated at fixed relative velocity:
the kernel `B(u, σ)` times the inner velocity integral `relativeTestedCollision u σ f g m h`. -/
def AMUXY.JFA.relativeCollisionIntegrand (K : CollisionKernel 3) (f g m h : S) (y : Y) : ℝ :=
  K.B y.1 y.2 * relativeTestedCollision y.1 y.2 f g m h

/-- Fubini and the velocity shear identify the absolutely convergent tested
collision with its relative-coordinate integral. -/
theorem AMUXY.JFA.testedCollisionT_eq_integral_relative {K : CollisionKernel 3}
    (hk : Measurable K.kin) (hb : Measurable K.ang) (f g m h : S)
    (hI : Integrable (fun x : Z => perturbationInputDifference f g (collisionPair x) *
      (m x.1.2 * h x.1.1)) K.collisionMeasure) :
    testedCollisionT K f g m h = ∫ y : Y, relativeCollisionIntegrand K f g m h y
        ∂(volume.prod (sphereMeasure 3)) ∧
      Integrable (relativeCollisionIntegrand K f g m h) (volume.prod (sphereMeasure 3)) := by
  let ν : Measure V := volume
  let μ := ν.prod (sphereMeasure 3)
  let F (x : Z) := perturbationInputDifference f g (collisionPair x) * (m x.1.2 * h x.1.1)
  let B (x : Z) := K.B (x.1.1 - x.1.2) x.2
  let G (x : Z) := B x * F x
  have hB : Measurable B := K.measurable_B_comp hk hb (by fun_prop) (by fun_prop)
  have hG : Integrable G ((ν.prod ν).prod (sphereMeasure 3)) := by
    have he := (integrable_withDensity_iff_integrable_smul' hB.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).1 hI
    simpa only [B, F, G, ENNReal.toReal_ofReal (K.B_nonneg _ _), smul_eq_mul] using he
  have hI' : Integrable (G ∘ relativeVelocityCoords) (ν.prod μ) :=
    measurePreserving_relativeVelocityCoords.integrable_comp_of_integrable hG
  have he (y : Y) : (∫ v : V, G (relativeVelocityCoords (v, y))) =
      relativeCollisionIntegrand K f g m h y := by
    let a := postVelStar 0 (-y.1) y.2
    let b := postVel 0 (-y.1) y.2
    let c := -y.1
    let gain (v : V) := f (v + a) * g (v + b) * m (v + c) * h v
    let loss (v : V) := f (v + c) * g v * m (v + c) * h v
    have hgain : Integrable gain volume := integrable_translatedProduct a b c f g m h
    have hloss : Integrable loss volume := by
      simpa only [loss, add_zero] using integrable_translatedProduct c 0 c f g m h
    have hpoint (v : V) : G (relativeVelocityCoords (v, y)) = K.B y.1 y.2 * (gain v - loss v) := by
      have hv := postVel_relative v y.1 y.2
      simp only [G, B, F, relativeVelocityCoords, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
        sub_sub_cancel, collisionPair, perturbationInputDifference, hv.1, hv.2]
      simp only [gain, loss, a, b, c, sub_eq_add_neg]
      ring
    simp_rw [hpoint]
    rw [integral_const_mul, integral_sub hgain hloss]
    simp only [relativeCollisionIntegrand, relativeTestedCollision, testedTranslatedProduct,
      gain, loss, a, b, c, add_zero]
  refine ⟨?_, hI'.integral_prod_right.congr (ae_of_all _ he)⟩
  unfold testedCollisionT
  rw [integral_collisionMeasure K hk hb]
  change (∫ x, G x ∂((ν.prod ν).prod (sphereMeasure 3))) = _
  exact (measurePreserving_relativeVelocityCoords.integral_comp' G).symm.trans
    ((integral_prod_symm _ hI').trans (integral_congr_ae (ae_of_all _ he)))

/-- The velocity Leibniz rule for the angular cutoff of (4.4). All three
terms are integrable under the paper kernel assumptions. In relative coordinates the identity is
`relativeTestedCollision_lineDeriv_test` at each fixed `(u, σ)`, integrated against `B(u, σ)`. -/
theorem NonCutoff.IsPowerLawNonCutoff.testedCollisionT_cutoff_lineDeriv_test
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {ε : ℝ} (hε : 0 < ε) (e : V) (f g m h : S) :
    -testedCollisionT (K.angularTruncation ε) f g m (∂_{e} h) =
      testedCollisionT (K.angularTruncation ε) (∂_{e} f) g m h +
        testedCollisionT (K.angularTruncation ε) f (∂_{e} g) m h +
        testedCollisionT (K.angularTruncation ε) f g (∂_{e} m) h := by
  obtain ⟨R, hR, hk, hkin, _, hAng⟩ := hK.exists_kinetic_representative_eq_ang
  let J := R.angularTruncation ε
  have he : (K.angularTruncation ε).collisionMeasure = J.collisionMeasure :=
    collisionMeasure_congr_kin_of_pos
      (fun r hr => (hK.kinetic_power r hr).trans (hkin r hr.le).symm)
      (by simp only [J, CollisionKernel.angularTruncation, hAng])
  have htest (F G M H : S) := testedCollisionT_eq_integral_relative (K := J) hk
    (R.measurable_angularTruncation_ang hR.measurable_angular ε) F G M H
    (integrable_testedCollisionT_cutoff hR hk hkin hε F G M H)
  have hf := htest (∂_{e} f) g m h
  have hg := htest f (∂_{e} g) m h
  have hm := htest f g (∂_{e} m) h
  have hh := htest f g m (∂_{e} h)
  have hJ (F G M H : S) : testedCollisionT (K.angularTruncation ε) F G M H =
      testedCollisionT J F G M H := by
    simp only [testedCollisionT, he]
  -- Pass to relative coordinates in all four pairings and compare the integrands pointwise.
  simp only [hJ, hf.1, hg.1, hm.1, hh.1]
  rw [← integral_neg]
  let F := relativeCollisionIntegrand J (∂_{e} f) g m h
  let G := relativeCollisionIntegrand J f (∂_{e} g) m h
  let M := relativeCollisionIntegrand J f g (∂_{e} m) h
  let ν := (volume : Measure V).prod (sphereMeasure 3)
  calc
    _ = ∫ y : Y, (F + G + M) y ∂ν :=
      integral_congr_ae (ae_of_all _ fun y => by
        simp only [F, G, M, Pi.add_apply, relativeCollisionIntegrand, ← mul_add, ← mul_neg,
          relativeTestedCollision_lineDeriv_test])
    _ = (∫ y : Y, (F + G) y ∂ν) + ∫ y : Y, M y ∂ν := integral_add' (hf.2.add hg.2) hm.2
    _ = _ := congrArg (· + ∫ y : Y, M y ∂ν) (integral_add' hf.2 hg.2)

end KineticTheory.Boltzmann

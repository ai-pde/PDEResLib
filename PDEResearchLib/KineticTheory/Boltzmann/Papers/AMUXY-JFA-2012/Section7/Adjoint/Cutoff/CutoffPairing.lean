import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Adjoint.Cutoff.CutoffFubini
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Adjoint.Cutoff.CutoffKernel
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.WeightedForm.SmoothPhaseCollision

/-! # The truncated collision as a weighted pivot element

At angular cutoff `ε > 0` and relative speed `< R`, write the relative velocity `y = v - v_*`. The
gain and loss terms of `T(f, g, M) = ∫ B M_* (f'_* g' - f_* g)` are then integrals over
`y = (v - v_*, σ)` of products of translated phase functions. This file defines that representation
and checks that gain minus loss, tested against a compact phase function, is the symmetric collision
pairing of the restricted kernel.

## Main definitions and results

* `cutoffCollisionShifts`: the velocity shifts `(v_* - v, 0, v_* - v)` for the loss term and
  `(v'_* - v, v' - v, v_* - v)` for the gain term.
* `shiftedPhasePairing`: `∫_{|y| < R} B(y, σ) ∫_z f(z + d₁) g(z + d₂) m(z + d₃) h(z)`.
* `IsPowerLawNonCutoff.shiftedPhasePairing_sub_eq_phaseBackground`: gain minus loss equals
  `phaseBackgroundPairing` for `relativeSpeedRestriction (K.angularTruncation ε) R`.

## Proof outline

For the loss term the substitution `v_* = v - y` is a translation. For the gain term the
post-collision velocities `(v', v'_*)` are functions of `(v, y, σ)`, and the integrand is the gain
term of the collision measure written in relative coordinates. Fubini (`CutoffFubini.lean`) moves
the `y` integral inside the position integral, and the difference is the restricted symmetric
pairing.
-/

open Filter MeasureTheory Metric PDEResLib Set
open scoped ContDiff ENNReal RealInnerProductSpace SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3
local notation "Ω" => sphere (0 : V) 1
local notation "Y" => V × Ω
local notation "S" => smoothCollisionCore
local notation "SV" => 𝓢(V, ℝ)
local notation "w" => ContinuousWeight.bracketRpow V
local notation "μrel" => Measure.prod (volume : Measure V) (sphereMeasure 3)

/-! ### Relative coordinates -/

/-- The phase shifts at fixed relative velocity and direction, applied to the tested point `(x, v)`.
For the loss term the shifts give `(x, v_*)`, `(x, v)`, `(x, v_*)`. For the gain term they give
`(x, v'_*)`, `(x, v')`, `(x, v_*)`. Positions are never shifted. -/
def AMUXY.JFA.cutoffCollisionShifts (gain : Bool) (y : Y) : Phase × Phase × Phase :=
  (((0 : V), if gain then postVelStar 0 (-y.1) y.2 else -y.1),
    ((0 : V), if gain then postVel 0 (-y.1) y.2 else 0), ((0 : V), -y.1))

/-- The shifts depend continuously on the relative coordinate. -/
theorem AMUXY.JFA.continuous_cutoffCollisionShifts
    (gain : Bool) : Continuous (cutoffCollisionShifts gain)
  := by
  cases gain with
  | false =>
    change Continuous (fun y : Y => (((0 : V), -y.1), ((0 : V), (0 : V)), ((0 : V), -y.1)))
    fun_prop
  | true =>
    change Continuous (fun y : Y => (((0 : V), postVelStar 0 (-y.1) y.2),
      ((0 : V), postVel 0 (-y.1) y.2), ((0 : V), -y.1)))
    unfold postVelStar postVel
    fun_prop

/-- Test the cutoff gain or loss after the relative-velocity change of variables, keeping both
spatial variables in the phase functions: `∫_{|y|<R} B(y) ∫_z f(z + d₁) g(z + d₂) m(z + d₃) h(z)`.
-/
def AMUXY.JFA.shiftedPhasePairing (J : CollisionKernel 3) (R : ℝ)
    (gain : Bool) (f g m h : Phase → ℝ) : ℝ :=
  ∫ y : Y in {y | ‖y.1‖ < R}, J.B y.1 y.2 * (∫ z : Phase,
    f (z + (cutoffCollisionShifts gain y).1) *
      g (z + (cutoffCollisionShifts gain y).2.1) *
      m (z + (cutoffCollisionShifts gain y).2.2) * h z) ∂μrel

/-- Fubini form of `shiftedPhasePairing`: integrate first over velocity, then over `y`, then over
position. -/
private theorem AMUXY.JFA.shiftedPhasePairing_eq_iterated {J : CollisionKernel 3} {R : ℝ}
    (hJ : IntegrableOn (fun y : Y => J.B y.1 y.2) {y | ‖y.1‖ < R} μrel)
    (gain : Bool) {f g m : Phase → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hm : Continuous m) (φ : S) :
    shiftedPhasePairing J R gain f g m φ =
      ∫ x : V, ∫ y : Y in {y | ‖y.1‖ < R}, J.B y.1 y.2 * (∫ v : V,
        f ((x, v) + (cutoffCollisionShifts gain y).1) *
          g ((x, v) + (cutoffCollisionShifts gain y).2.1) *
          m ((x, v) + (cutoffCollisionShifts gain y).2.2) * (φ : Phase → ℝ) (x, v)) ∂μrel := by
  let d := cutoffCollisionShifts gain
  have hd := continuous_cutoffCollisionShifts gain
  let U (q : Y × Phase) := f (q.2 + (d q.1).1) * g (q.2 + (d q.1).2.1) *
    m (q.2 + (d q.1).2.2)
  have hU : Continuous U := ((hf.comp (continuous_snd.add (hd.comp continuous_fst).fst)).mul
    (hg.comp (continuous_snd.add (hd.comp continuous_fst).snd.fst))).mul
    (hm.comp (continuous_snd.add (hd.comp continuous_fst).snd.snd))
  have hA : MeasurableSet {y : Y | ‖y.1‖ < R} := measurableSet_lt (by fun_prop) measurable_const
  have hK := (isCompact_closedBall (0 : V) R).prod
    (isCompact_univ : IsCompact (univ : Set Ω))
  have hSub : {y : Y | ‖y.1‖ < R} ⊆ closedBall (0 : V) R ×ˢ (univ : Set Ω) :=
    fun y hy => ⟨mem_closedBall_zero_iff.mpr (show ‖y.1‖ < R from hy).le, trivial⟩
  have h := integral_phase_prod_interchange
    (integrable_shiftedPhaseProduct_mul_test hA hK hSub hU hJ φ)
  simpa only [U, d, integral_const_mul, shiftedPhasePairing] using h

/-! ### Gain minus loss -/

/-- The cutoff gain-minus-loss integral against a compact phase test is the symmetric collision
pairing of the restricted kernel `relativeSpeedRestriction (K.angularTruncation ε) R`. -/
theorem NonCutoff.IsPowerLawNonCutoff.shiftedPhasePairing_sub_eq_phaseBackground
    {K : CollisionKernel 3} {s γ ε R : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hε : 0 < ε) {f g : Phase → ℝ} (hf : Continuous f) (hg : Continuous g)
    (F G : V → SV) (hF : ∀ x v, F x v = f (x, v)) (hG : ∀ x v, G x v = g (x, v))
    (M : SV) (φ : S) :
    let J := K.angularTruncation ε
    shiftedPhasePairing J R true f g (fun z => M z.2) φ -
      shiftedPhasePairing J R false f g (fun z => M z.2) φ =
      phaseBackgroundPairing (relativeSpeedRestriction J R) M f g φ := by
  intro J
  let J' := relativeSpeedRestriction J R
  let T (x : V) := smoothVelocitySlice φ φ.property.1 φ.property.2 x
  let U (b : Bool) (x : V) (y : Y) :=
    J.B y.1 y.2 * (∫ v : V, f ((x, v) + (cutoffCollisionShifts b y).1) *
      g ((x, v) + (cutoffCollisionShifts b y).2.1) *
      M (((x, v) + (cutoffCollisionShifts b y).2.2).2) * (φ : Phase → ℝ) (x, v))
  have hBound : IntegrableOn (fun y : Y => J.B y.1 y.2) {y | ‖y.1‖ < R} μrel :=
    (hK.integrableOn_cutoff_relativeKernel hk hkin hε R).mono_set fun _ hy =>
      mem_ball_zero_iff.mpr hy
  have hInt (x : V) : Integrable (fun z =>
      perturbationInputDifference (F x) (G x) (collisionPair z) *
        (M z.1.2 * T x z.1.1)) J'.collisionMeasure := by
    rw [relativeSpeedRestriction_collisionMeasure]
    exact (integrable_testedCollisionT_cutoff hK hk hkin hε (F x) (G x) M (T x)).integrableOn
  have hAngular := K.measurable_angularTruncation_ang hK.measurable_angular ε
  have hEq (x : V) : backgroundCollisionPairing J' M (fun v => f (x, v))
      (fun v => g (x, v)) (fun v => (φ : Phase → ℝ) (x, v)) =
        ∫ y : Y, relativeCollisionIntegrand J' (F x) (G x) M (T x) y ∂μrel := by
    rw [← show (F x : V → ℝ) = (fun v => f (x, v)) from funext (hF x),
      ← show (G x : V → ℝ) = (fun v => g (x, v)) from funext (hG x)]
    change backgroundCollisionPairing J' M (F x) (G x) (T x) = _
    rw [← testedCollisionT_eq_background_of_integrable J'
      (measurable_relativeSpeedRestriction_kin hk R) hAngular M (F x) (G x) (T x) (hInt x)]
    exact (testedCollisionT_eq_integral_relative (K := J')
      (measurable_relativeSpeedRestriction_kin (K := J) hk R)
      hAngular (F x) (G x) M (T x) (hInt x)).1
  have hOne (b : Bool) := shiftedPhasePairing_eq_iterated hBound b hf hg
    (m := fun z : Phase => M z.2)
    (M.continuous.comp continuous_snd) φ
  rw [hOne true, hOne false]
  change (∫ x, ∫ y in {y : Y | ‖y.1‖ < R}, U true x y ∂μrel) -
    (∫ x, ∫ y in {y : Y | ‖y.1‖ < R}, U false x y ∂μrel) = _
  -- The compact relative and phase supports justify both subtractions.
  have hProd (b : Bool) : Integrable (fun q : Y × Phase =>
      J.B q.1.1 q.1.2 * (f (q.2 + (cutoffCollisionShifts b q.1).1) *
        g (q.2 + (cutoffCollisionShifts b q.1).2.1) *
        M ((q.2 + (cutoffCollisionShifts b q.1).2.2).2) * (φ : Phase → ℝ) q.2))
      (((μrel).restrict {y : Y | ‖y.1‖ < R}).prod volume) := by
    let d := cutoffCollisionShifts b
    have hd := continuous_cutoffCollisionShifts b
    refine integrable_shiftedPhaseProduct_mul_test
      (A := {y : Y | ‖y.1‖ < R}) (measurableSet_lt (by fun_prop) measurable_const)
      ((isCompact_closedBall (0 : V) R).prod (isCompact_univ : IsCompact (univ : Set Ω)))
      (fun y hy => ⟨mem_closedBall_zero_iff.mpr (show ‖y.1‖ < R from hy).le, trivial⟩) ?_ hBound φ
    exact ((hf.comp (continuous_snd.add (hd.comp continuous_fst).fst)).mul
      (hg.comp (continuous_snd.add (hd.comp continuous_fst).snd.fst))).mul
      (M.continuous.comp (continuous_snd.add (hd.comp continuous_fst).snd.snd).snd)
  let μ := (μrel).restrict {y : Y | ‖y.1‖ < R}
  have hi (b : Bool) : Integrable (fun q : V × Y => U b q.1 q.2)
      ((volume : Measure V).prod μ) := by
    simpa only [U, integral_const_mul] using integrable_phase_prod_interchange (hProd b)
  have hm (b : Bool) : Integrable (fun x : V => ∫ y, U b x y ∂μ) volume := by
    exact (hi b).integral_prod_left
  rw [← integral_sub (hm true) (hm false)]
  apply integral_congr_ae
  filter_upwards [(hi true).prod_right_ae, (hi false).prod_right_ae] with x hx₁ hx₂
  rw [← integral_sub hx₁ hx₂, hEq x,
    ← integral_indicator (measurableSet_lt (by fun_prop) measurable_const :
      MeasurableSet {y : Y | ‖y.1‖ < R})]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    by_cases hy : ‖y.1‖ < R
    · simp [U, T, J', relativeCollisionIntegrand, relativeSpeedRestriction_B, hy,
        cutoffCollisionShifts, relativeTestedCollision, testedTranslatedProduct, hF, hG, mul_sub]
    · simp [J', relativeCollisionIntegrand, relativeSpeedRestriction_B, hy]

end KineticTheory.Boltzmann

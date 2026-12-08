import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Adjoint.Cutoff.CutoffPairing

/-! # Differentiation at a fixed relative velocity and angle

At a fixed relative coordinate `y = (v - v_*, σ)` the gain and loss terms are products of translated
phase functions. A phase derivative of the test can then be moved onto the three factors by
integration by parts in `z = (x, v)`. Integrating over `y` gives the first-order Leibniz rule for
the cutoff pairing `shiftedPhasePairing`.

## Main results

* `neg_integral_shiftedProduct_directionalTest`: the product rule at fixed shifts.
* `neg_shiftedPhasePairing_directionalTest`: the same after the `y` integration, for a kernel
  integrable on `{|y| < R}`.
-/

open Filter Function MeasureTheory Metric PDEResLib Set
open scoped ContDiff SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "Y" => V × sphere (0 : V) 1
local notation "S" => smoothCollisionCore
local notation "ν" => Measure.prod (volume : Measure V) (sphereMeasure 3)
local notation "dir" => phaseDirectionalDerivative

/-- A continuous function times a compact smooth test is integrable. -/
private theorem integrable_smooth_mul_core {u : Phase → ℝ} (hu : Continuous u) (h : S) :
    Integrable (fun z => u z * (h : Phase → ℝ) z) volume :=
  (hu.mul h.property.1.continuous).integrable_of_hasCompactSupport h.property.2.mul_left

/-- Integration by parts transfers a derivative `∂_e` of the test to the three factors at fixed
shifts: `-∫ f g m ∂_e h = ∫ (∂_e f) g m h + ∫ f (∂_e g) m h + ∫ f g (∂_e m) h`. Since `h` has
compact support, `∫ ∂_e(f g m) h = -∫ f g m ∂_e h`, and the product rule splits the left side.
Translation commutes with `∂_e`. -/
theorem neg_integral_shiftedProduct_directionalTest
    (e a b c : Phase) {f g m : Phase → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hm : ContDiff ℝ ∞ m) (h : S) :
    -(∫ z : Phase, f (z + a) * g (z + b) * m (z + c) * dir e h z) =
      (∫ z : Phase, dir e f (z + a) * g (z + b) * m (z + c) * (h : Phase → ℝ) z) +
      (∫ z : Phase, f (z + a) * dir e g (z + b) * m (z + c) * (h : Phase → ℝ) z) +
      (∫ z : Phase, f (z + a) * g (z + b) * dir e m (z + c) * (h : Phase → ℝ) z) := by
  let F (z : Phase) := f (z + a)
  let G (z : Phase) := g (z + b)
  let M (z : Phase) := m (z + c)
  let P : Phase → ℝ := (F * G) * M
  let T (z : Phase) := dir e f (z + a) * G z * M z
  let U (z : Phase) := F z * dir e g (z + b) * M z
  let W (z : Phase) := F z * G z * dir e m (z + c)
  have hF : ContDiff ℝ ∞ F := hf.comp (contDiff_id.add contDiff_const)
  have hG : ContDiff ℝ ∞ G := hg.comp (contDiff_id.add contDiff_const)
  have hM : ContDiff ℝ ∞ M := hm.comp (contDiff_id.add contDiff_const)
  have hP : ContDiff ℝ ∞ P := (hF.mul hG).mul hM
  have hT : Continuous T := (((contDiff_phaseDirectionalDerivative hf e).continuous.comp
    (continuous_id.add continuous_const)).mul hG.continuous).mul hM.continuous
  have hU : Continuous U := (hF.continuous.mul ((contDiff_phaseDirectionalDerivative hg
    e).continuous.comp
    (continuous_id.add continuous_const))).mul hM.continuous
  have hW : Continuous W := (hF.continuous.mul hG.continuous).mul
    ((contDiff_phaseDirectionalDerivative hm e).continuous.comp (continuous_id.add
      continuous_const))
  have hEq (z : Phase) : dir e P z = T z + U z + W z := by
    have hF' : fderiv ℝ F z = fderiv ℝ f (z + a) := fderiv_comp_add_right a
    have hG' : fderiv ℝ G z = fderiv ℝ g (z + b) := fderiv_comp_add_right b
    have hM' : fderiv ℝ M z = fderiv ℝ m (z + c) := fderiv_comp_add_right c
    change fderiv ℝ ((F * G) * M) z e = _
    rw [fderiv_mul (c := F * G) ((hF.mul hG).differentiable (by simp) z) (hM.differentiable (by
      simp) z),
      fderiv_mul (hF.differentiable (by simp) z) (hG.differentiable (by simp) z), hF', hG', hM']
    simp only [T, U, W, phaseDirectionalDerivative, add_apply, smul_apply, smul_eq_mul,
      Pi.mul_apply]
    ring
  let h' : S := ⟨dir e h, contDiff_phaseDirectionalDerivative h.property.1 e,
    hasCompactSupport_phaseDirectionalDerivative h.property.2 e⟩
  have h₁ := integrable_smooth_mul_core hT h
  have h₂ := integrable_smooth_mul_core hU h
  have h₃ := integrable_smooth_mul_core hW h
  have hInt : Integrable (fun z => dir e P z * (h : Phase → ℝ) z) volume := by
    simp_rw [hEq, add_mul]
    exact (h₁.add h₂).add h₃
  have hPart : (∫ z, P z * dir e h z) = -(∫ z, dir e P z * (h : Phase → ℝ) z) :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := e)
    hInt (integrable_smooth_mul_core hP.continuous h') (integrable_smooth_mul_core hP.continuous h)
    (fun z _ => hP.differentiable (by simp) z) (fun z _ => h.property.1.differentiable (by simp) z)
  change -(∫ z, P z * dir e h z) = (∫ z, T z * (h : Phase → ℝ) z) +
    (∫ z, U z * (h : Phase → ℝ) z) + (∫ z, W z * (h : Phase → ℝ) z)
  rw [hPart, neg_neg]
  simp_rw [hEq, add_mul]
  exact (integral_add' (h₁.add h₂) h₃).trans
    (congrArg (· + ∫ z, W z * (h : Phase → ℝ) z) (integral_add' h₁ h₂))

/-- The `y`-integrand of `shiftedPhasePairing` is integrable on `{|y| < R}` for continuous inputs
and a compact test, when the kernel is integrable there. -/
private theorem integrable_shiftedPhasePairing_sections {J : CollisionKernel 3} {R : ℝ}
    (hk : IntegrableOn (fun y : Y => J.B y.1 y.2) {y | ‖y.1‖ < R} ν)
    (b : Bool) {f g m : Phase → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hm : Continuous m) (h : S) :
    IntegrableOn (fun y : Y => J.B y.1 y.2 * (∫ z : Phase,
      f (z + (cutoffCollisionShifts b y).1) * g (z + (cutoffCollisionShifts b y).2.1) *
        m (z + (cutoffCollisionShifts b y).2.2) * (h : Phase → ℝ) z)) {y | ‖y.1‖ < R} ν := by
  let d := cutoffCollisionShifts b
  have hd := continuous_cutoffCollisionShifts b
  have hSub : {y : Y | ‖y.1‖ < R} ⊆ closedBall (0 : V) R ×ˢ univ := fun y hy =>
    ⟨mem_closedBall_zero_iff.mpr (show ‖y.1‖ < R from hy).le, trivial⟩
  have hA : MeasurableSet {y : Y | ‖y.1‖ < R} := measurableSet_lt (by fun_prop) measurable_const
  have hP : Continuous (fun q : Y × Phase => f (q.2 + (d q.1).1) *
      g (q.2 + (d q.1).2.1) * m (q.2 + (d q.1).2.2)) :=
    ((hf.comp (continuous_snd.add (hd.comp continuous_fst).fst)).mul
      (hg.comp (continuous_snd.add (hd.comp continuous_fst).snd.fst))).mul
      (hm.comp (continuous_snd.add (hd.comp continuous_fst).snd.snd))
  have hh := integrable_shiftedPhaseProduct_mul_test hA
    ((isCompact_closedBall (0 : V) R).prod (isCompact_univ :
      IsCompact (univ : Set (sphere (0 : V) 1)))) hSub hP hk h
  unfold IntegrableOn
  simpa only [integral_const_mul, d] using hh.integral_prod_left

/-- The relative integral commutes with the three-term phase product rule after both cutoffs. It
integrates `neg_integral_shiftedProduct_directionalTest` over `|y| < R`. The `y`-integrability of
each term comes from `integrable_shiftedPhasePairing_sections`. -/
theorem neg_shiftedPhasePairing_directionalTest {J : CollisionKernel 3} {R : ℝ}
    (hk : IntegrableOn (fun y : Y => J.B y.1 y.2) {y | ‖y.1‖ < R} ν)
    (b : Bool) (e : Phase) {f g m : Phase → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hm : ContDiff ℝ ∞ m) (h : S) :
    -shiftedPhasePairing J R b f g m (dir e h) =
      shiftedPhasePairing J R b (dir e f) g m h +
        shiftedPhasePairing J R b f (dir e g) m h + shiftedPhasePairing J R b f g (dir e m) h := by
  have h₁ := integrable_shiftedPhasePairing_sections hk b
    (contDiff_phaseDirectionalDerivative hf e).continuous hg.continuous hm.continuous h
  have h₂ := integrable_shiftedPhasePairing_sections hk b
    hf.continuous (contDiff_phaseDirectionalDerivative hg e).continuous hm.continuous h
  have h₃ := integrable_shiftedPhasePairing_sections hk b
    hf.continuous hg.continuous (contDiff_phaseDirectionalDerivative hm e).continuous h
  unfold shiftedPhasePairing
  rw [← integral_neg, ← integral_add' h₁ h₂, ← integral_add' (h₁.add h₂) h₃]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    simp only [Pi.add_apply]
    rw [← mul_neg, ← mul_add, ← mul_add,
      neg_integral_shiftedProduct_directionalTest e _ _ _ hf hg hm h]

end KineticTheory.Boltzmann.AMUXY.JFA

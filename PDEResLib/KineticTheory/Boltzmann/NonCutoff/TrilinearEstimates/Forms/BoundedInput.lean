import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.GaussianTestBound
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.GaussianIntegration
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.TrilinearRange
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.WeightedEnergy

/-! # The bounded first input estimate in AMUXY Proposition 3.1 -/

open Filter MeasureTheory Metric PDEResLib
open scoped ENNReal NNReal Topology

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Local notation for `V × V`. -/
local notation "P" => V × V
/-- The unit sphere centered at the origin of `V`. -/
local notation "S" => sphere (0 : V) 1
/-- Local notation for `P × S`. -/
local notation "Z" => P × S
/-- The standard Maxwellian in dimension three. -/
local notation "M" => stdMaxwellian 3
/-- The square root of the standard Maxwellian. -/
local notation "q" => fun v : V => Real.sqrt (M v)

/-- Bound a bounded Lipschitz increment by the smaller of its squared distance and a constant. -/
private theorem AMUXY.JFA.squared_difference_le_min {f : V → ℝ} {L : ℝ≥0} {A : ℝ} (hA : 0 ≤ A)
    (hf : ∀ v, |f v| ≤ A) (hL : LipschitzWith L f) (v w : V) :
    (f v - f w) ^ 2 ≤ ((L : ℝ) + 2 * A) ^ 2 * min (‖v - w‖ ^ 2) 1 := by
  have hLip : |f v - f w| ≤ (L : ℝ) * ‖v - w‖ := by
    simpa only [dist_eq_norm, Real.norm_eq_abs] using hL.dist_le_mul v w
  have hb : |f v - f w| ≤ 2 * A := by
    linarith only [abs_sub (f v) (f w), hf v, hf w]
  rw [mul_min_of_nonneg _ _ (sq_nonneg _), le_min_iff, ← sq_abs (f v - f w)]
  constructor
  · rw [← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hLip.trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))) 2
  · rw [mul_one]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb.trans (le_add_of_nonneg_left L.coe_nonneg)) 2

/-- Integrate the clipped partner displacement against the Gaussian and the collision kernel. -/
private theorem AMUXY.JFA.exists_lintegral_gaussian_min_partner_difference_le
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ {g : V → ℝ}, Measurable g →
      (∫⁻ x : Z, ENNReal.ofReal
        (q x.1.2 * min (‖postVelStar x.1.1 x.1.2 x.2 - x.1.2‖ ^ 2) 1 * g x.1.1 ^ 2)
          ∂K.collisionMeasure) ≤ B * weightedVelocityEnergy (γ + 2 * s) g := by
  obtain ⟨C, hC⟩ := hK.exists_angular_tail_bound
  obtain ⟨D, hD, h⟩ := hC.exists_lintegral_min_mul_gaussian_le (by decide)
    hK.s_lt_one (by push_cast; linarith [hK.neg_three_lt_gamma, hK.s_pos]) hkin
    (ρ := 1 / 4) (by norm_num)
  let c : ℝ := ((2 * Real.pi) ^ (-(3 : ℝ) / 2)) ^ (1 / 2 : ℝ)
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hq (v : V) : q v = c * Real.exp (-(1 / 4 * ‖v‖ ^ 2)) := by
    change Real.sqrt (M v) = _
    rw [Real.sqrt_eq_rpow, stdMaxwellian_def, Real.mul_rpow (by positivity) (Real.exp_nonneg _),
      ← Real.exp_mul]
    dsimp only [c]
    simp only [Nat.cast_ofNat]
    congr 2
    ring
  refine ⟨ENNReal.ofReal c * D, by finiteness, fun {g} hg => ?_⟩
  let F (p : P × P) := ENNReal.ofReal (q p.1.1 * min (‖p.2.1 - p.1.1‖ ^ 2) 1 * g p.1.2 ^ 2)
  have hF : Measurable F := by simp only [F, hq]; fun_prop
  change (∫⁻ x : Z, F ((collisionPair x).1.swap, (collisionPair x).2.swap)
      ∂K.collisionMeasure) ≤ _
  rw [← lintegral_collisionPair_swap_labels K hk hK.measurable_angular hF, mul_assoc]
  let a (x : Z) := min (‖postVel x.1.1 x.1.2 x.2 - x.1.1‖ ^ 2) 1 *
    Real.exp (-(1 / 4 * ‖x.1.1‖ ^ 2))
  have ha : Measurable a := by dsimp only [a]; fun_prop
  have ha₀ (x : Z) : 0 ≤ a x := mul_nonneg (le_min (sq_nonneg _) zero_le_one) (Real.exp_nonneg _)
  have hslice (w : V) :
      (∫⁻ v : V, ∫⁻ σ : S, ENNReal.ofReal (K.B (v - w) σ * a ((v, w), σ))
        ∂sphereMeasure 3) ≤ D * ENNReal.ofReal (bracket w ^ (γ + 2 * s)) := by
    let T (v : V) := ∫⁻ σ : S, ENNReal.ofReal (K.B (v - w) σ * a ((v, w), σ))
      ∂sphereMeasure 3
    change (∫⁻ v, T v) ≤ _
    rw [← lintegral_add_right_eq_self T w]
    simpa only [T, a, add_sub_cancel_right, postVel_sub_self_eq_neg, norm_neg, mul_assoc] using h w
  have hMain := lintegral_mul_partner_sq_le_of_slice_le K hk hK.measurable_angular ha ha₀ hslice hg
  have he (x : Z) : F (collisionPair x) = ENNReal.ofReal c *
      ENNReal.ofReal (a x * g x.1.2 ^ 2) := by
    rw [← ENNReal.ofReal_mul hc]
    simp only [F, collisionPair, a, hq]
    congr 1
    ring
  simp_rw [he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_right hMain _

/-- Split the input difference into the second-input increment and a clipped first-input
increment. -/
private theorem AMUXY.JFA.gaussianWeightedInputEnergy_one_le {K : CollisionKernel 3} {f g : V → ℝ}
    (_hf : Measurable f) (hg : Measurable g) {A : ℝ} (hA : 0 ≤ A)
    (hb : ∀ v, |f v| ≤ A) {L : ℝ≥0} (hL : LipschitzWith L f) :
    gaussianWeightedInputEnergy K 1 f g ≤
      2 * (ENNReal.ofReal (A ^ 2) * collisionDifferenceEnergyWith K q g +
        ENNReal.ofReal (((L : ℝ) + 2 * A) ^ 2) *
          ∫⁻ x : Z, ENNReal.ofReal (q x.1.2 *
            min (‖postVelStar x.1.1 x.1.2 x.2 - x.1.2‖ ^ 2) 1 * g x.1.1 ^ 2)
            ∂K.collisionMeasure) := by
  let X (x : Z) := ENNReal.ofReal (q x.1.2 * (g (postVel x.1.1 x.1.2 x.2) - g x.1.1) ^ 2)
  let Y (x : Z) := ENNReal.ofReal (q x.1.2 *
    min (‖postVelStar x.1.1 x.1.2 x.2 - x.1.2‖ ^ 2) 1 * g x.1.1 ^ 2)
  let a := ENNReal.ofReal (A ^ 2)
  let b := ENNReal.ofReal (((L : ℝ) + 2 * A) ^ 2)
  have hX : Measurable X := by simp only [X, stdMaxwellian_def]; fun_prop
  have hY : Measurable Y := by simp only [Y, stdMaxwellian_def]; fun_prop
  unfold gaussianWeightedInputEnergy collisionDifferenceEnergyWith
  simp only [Pi.one_apply, one_mul]
  refine (lintegral_mono (g := fun x => 2 * (a * X x + b * Y x)) fun x => ?_).trans_eq ?_
  · let v := x.1.1
    let w := x.1.2
    let vp := postVel v w x.2
    let wp := postVelStar v w x.2
    let u := f wp * (g vp - g v)
    let z := (f wp - f w) * g v
    have hq : 0 ≤ q w := Real.sqrt_nonneg _
    have hm : 0 ≤ min (‖wp - w‖ ^ 2) 1 := le_min (sq_nonneg _) zero_le_one
    have hu : u ^ 2 ≤ A ^ 2 * (g vp - g v) ^ 2 := by
      rw [show u ^ 2 = f wp ^ 2 * (g vp - g v) ^ 2 by simp only [u, mul_pow]]
      rw [← sq_abs (f wp)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hb wp) 2) (sq_nonneg _)
    have hz : z ^ 2 ≤ ((L : ℝ) + 2 * A) ^ 2 * (min (‖wp - w‖ ^ 2) 1 * g v ^ 2) := by
      rw [show z ^ 2 = (f wp - f w) ^ 2 * g v ^ 2 by simp only [z, mul_pow], ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (squared_difference_le_min hA hb hL wp w) (sq_nonneg _)
    change ENNReal.ofReal (q w * ((f wp * g vp - f w * g v) ^ 2)) ≤ _
    have he : f wp * g vp - f w * g v = u + z := by dsimp only [u, z]; ring
    change _ ≤ 2 * (ENNReal.ofReal (A ^ 2) * ENNReal.ofReal (q w * (g vp - g v) ^ 2) +
      ENNReal.ofReal (((L : ℝ) + 2 * A) ^ 2) *
        ENNReal.ofReal (q w * min (‖wp - w‖ ^ 2) 1 * g v ^ 2))
    have hReal : q w * (u + z) ^ 2 ≤ 2 *
        (A ^ 2 * (q w * (g vp - g v) ^ 2) +
          ((L : ℝ) + 2 * A) ^ 2 * (q w * min (‖wp - w‖ ^ 2) 1 * g v ^ 2)) := by
      calc
        _ ≤ q w * (2 * (u ^ 2 + z ^ 2)) :=
          mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (u - z)]) hq
        _ ≤ q w * (2 * (A ^ 2 * (g vp - g v) ^ 2 +
            ((L : ℝ) + 2 * A) ^ 2 * (min (‖wp - w‖ ^ 2) 1 * g v ^ 2))) := by
          gcongr
        _ = _ := by ring
    have heReal := ENNReal.ofReal_le_ofReal hReal
    rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (sq_nonneg A), ENNReal.ofReal_mul (sq_nonneg _)] at heReal
    rwa [he]
  · have hm : Measurable (fun x : Z => a * X x + b * Y x) :=
      (measurable_const.mul hX).add (measurable_const.mul hY)
    have h1 : Measurable (fun x : Z => a * X x) := measurable_const.mul hX
    rw [lintegral_const_mul _ hm, lintegral_add_left h1,
      lintegral_const_mul _ hX, lintegral_const_mul _ hY]

/-- The input and test squares in the Gaussian redistribution of Proposition 3.1. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_lipschitz_redistributed_squares_le
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) :
    let β := γ + 2 * s
    ∃ U W : ℝ≥0∞, U ≠ ⊤ ∧ W ≠ ⊤ ∧
      (∀ {f g : V → ℝ} {A : ℝ} {L : ℝ≥0}, 0 ≤ A → (∀ v, |f v| ≤ A) →
        LipschitzWith L f → Measurable g → nonIsotropicEnergy K g ≠ ⊤ →
        gaussianWeightedInputEnergy K 1 f g ≤ 2 * U *
          ((ENNReal.ofReal A) ^ 2 * nonIsotropicEnergy K g +
           (ENNReal.ofReal ((L : ℝ) + 2 * A)) ^ 2 * weightedVelocityEnergy β g)) ∧
      (∀ {h : V → ℝ}, Measurable h → nonIsotropicEnergy K h ≠ ⊤ →
        gaussianWeightedTestEnergy K 1 h ≤ W * nonIsotropicEnergy K h) := by
  intro β
  obtain ⟨B, hB, hmin⟩ := exists_lintegral_gaussian_min_partner_difference_le hK hk hkin
  obtain ⟨D, hD, hwidth⟩ := hK.exists_collisionDifferenceEnergyWith_maxwellianPower_le
    (ρ := 1 / 2) (by norm_num)
  obtain ⟨A₀, hA₀⟩ := hK.exists_angular_tail_bound
  obtain ⟨T, hT, hsecond⟩ := hA₀.exists_lintegral_maxwellianPowerDifferenceEnergy_le
    hK.forward_supported (by decide) hK.s_pos.le hK.s_lt_one
    (by push_cast; linarith [hK.s_pos, hK.neg_three_lt_gamma]) hkin
    (a := 1 / 4) (by norm_num)
  obtain ⟨E, hE, hW⟩ := hK.exists_weightedVelocityEnergy_le
  let U := D + B
  let W := 2 * D + 3 * T * E
  refine ⟨U, W, by unfold U; finiteness, by unfold W; finiteness, ?_, ?_⟩
  · intro f g A L hA hfb hL hg hgE
    have hf := hL.continuous.measurable
    let a := ENNReal.ofReal A
    let b := ENNReal.ofReal ((L : ℝ) + 2 * A)
    let F := nonIsotropicEnergy K g
    let G := weightedVelocityEnergy β g
    have hInput : gaussianWeightedInputEnergy K 1 f g ≤
        2 * U * (a ^ 2 * F + b ^ 2 * G) := by
      refine (gaussianWeightedInputEnergy_one_le hf hg hA hfb hL).trans ?_
      have hz₁ : collisionDifferenceEnergyWith K q g ≤ D * F := by
        simpa only [Real.sqrt_eq_rpow] using hwidth hg hgE
      rw [ENNReal.ofReal_pow hA, ENNReal.ofReal_pow (by positivity : 0 ≤ (L : ℝ) + 2 * A),
        mul_assoc 2, mul_add U]
      apply mul_le_mul_right
      have hDU : D ≤ U := le_self_add
      have hBU : B ≤ U := le_add_self
      exact add_le_add
        (calc
          a ^ 2 * _ ≤ a ^ 2 * (D * F) := mul_le_mul_right hz₁ _
          _ = D * (a ^ 2 * F) := by ac_rfl
          _ ≤ _ := mul_le_mul_left hDU _)
        (calc
          b ^ 2 * _ ≤ b ^ 2 * (B * G) := mul_le_mul_right (hmin hg) _
          _ = B * (b ^ 2 * G) := by ac_rfl
          _ ≤ _ := mul_le_mul_left hBU _)
    exact hInput
  · intro h hh hhE
    let H := nonIsotropicEnergy K h
    have hTest : gaussianWeightedTestEnergy K 1 h ≤ W * H := by
      refine (gaussianWeightedTestEnergy_one_le K hk hK.measurable_angular hh).trans ?_
      have hz₂ : collisionDifferenceEnergyWith K q h ≤ D * H := by
        simpa only [Real.sqrt_eq_rpow] using hwidth hh hhE
      have hPow (v : V) : Real.sqrt (q v) = M v ^ (1 / 4 : ℝ) := by
        simp only [Real.sqrt_eq_rpow, ← Real.rpow_mul (stdMaxwellian_pos v).le]
        congr 1
        norm_num
      simp_rw [hPow]
      unfold W
      rw [add_mul, mul_assoc 2, mul_assoc 3]
      exact add_le_add (mul_le_mul_right hz₂ _)
        (by simpa only [mul_assoc] using
          mul_le_mul_right ((hsecond h hh).trans (mul_le_mul_right (hW hh) T)) 3)
    exact hTest

/-- Proposition 3.1. The symmetric collision integral exists for bounded
Lipschitz first input and measurable finite-energy second input and test.
The Lipschitz constant is bounded by the essential gradient bound on the
Lipschitz representative of a (W^{1,infty}) function. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_symmetricPairing_le_of_lipschitz
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) :
    let β := γ + 2 * s
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f g h : V → ℝ} {A : ℝ} {L : ℝ≥0}, 0 ≤ A →
      (∀ v, |f v| ≤ A) → LipschitzWith L f → Measurable g → Measurable h →
      nonIsotropicEnergy K g ≠ ⊤ → nonIsotropicEnergy K h ≠ ⊤ →
      Tendsto (fun ε => symmetricPerturbationPairing (K.angularTruncation ε) f g h)
        (𝓝[>] (0 : ℝ)) (𝓝 (symmetricPerturbationPairing K f g h)) ∧
      ‖symmetricPerturbationPairing K f g h‖ₑ ≤ C *
        (ENNReal.ofReal A * (nonIsotropicEnergy K g) ^ (1 / 2 : ℝ) +
          ENNReal.ofReal ((L : ℝ) + A) * (weightedVelocityEnergy β g) ^ (1 / 2 : ℝ)) *
        (nonIsotropicEnergy K h) ^ (1 / 2 : ℝ) := by
  intro β
  let J : CollisionKernel 3 :=
    { K with kin := fun r => |r| ^ γ, kin_nonneg := fun r => Real.rpow_nonneg (abs_nonneg r) _ }
  have hk : Measurable J.kin := continuous_abs.measurable.pow_const _
  have hkin (r : ℝ) (hr : 0 ≤ r) : J.kin r = r ^ γ := by simp [J, abs_of_nonneg hr]
  have hJ : IsPowerLawNonCutoff J s γ := {hK with kinetic_power := fun r hr => hkin r hr.le}
  have heq (r : ℝ) (hr : 0 < r) : J.kin r = K.kin r :=
    (hkin r hr.le).trans (hK.kinetic_power r hr).symm
  have he := collisionMeasure_congr_kin_of_pos (K := J) (J := K) heq rfl
  have hcut (ε : ℝ) : (J.angularTruncation ε).collisionMeasure =
      (K.angularTruncation ε).collisionMeasure := collisionMeasure_congr_kin_of_pos heq rfl
  obtain ⟨U, W, hU, hW', hInputBound, hTestBound⟩ :=
    hJ.exists_lipschitz_redistributed_squares_le hk hkin
  obtain ⟨E, hE, hW⟩ := hJ.exists_weightedVelocityEnergy_le
  let R := (1 / 2 : ℝ)
  let C := ENNReal.ofReal (1 / 2) * (4 * U) ^ R * W ^ R * 2
  refine ⟨C, by
    dsimp only [C]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by finiteness)))
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hW')) (by norm_num),
    fun {f g h A L} hA hfb hL hg hh hgE hhE => ?_⟩
  have hf := hL.continuous.measurable
  have hgE' : nonIsotropicEnergy J g ≠ ⊤ := by simpa only [nonIsotropicEnergy, he] using hgE
  have hhE' : nonIsotropicEnergy J h ≠ ⊤ := by simpa only [nonIsotropicEnergy, he] using hhE
  let a := ENNReal.ofReal A
  let b := ENNReal.ofReal ((L : ℝ) + 2 * A)
  let F := nonIsotropicEnergy J g
  let G := weightedVelocityEnergy β g
  let H := nonIsotropicEnergy J h
  have hG : G ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.mul_ne_top hE hgE') (hW hg)
  have hInput := hInputBound hA hfb hL hg hgE'
  have hTest := hTestBound hh hhE'
  have hInt : Integrable (fun x : Z => perturbationInputDifference f g (collisionPair x) *
      (perturbationTest h (collisionPair x).1 - perturbationTest h (collisionPair x).2))
      J.collisionMeasure := by
    have hm' : Measurable (fun p : P × P => perturbationInputDifference f g p *
        (perturbationTest h p.1 - perturbationTest h p.2)) := by
      simp only [perturbationInputDifference, perturbationTest, stdMaxwellian_def]
      fun_prop
    have hm : Measurable (fun x : Z => perturbationInputDifference f g (collisionPair x) *
        (perturbationTest h (collisionPair x).1 - perturbationTest h (collisionPair x).2)) :=
      hm'.comp continuous_collisionPair.measurable
    refine ⟨hm.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
    have ha₂ : a ^ 2 ≠ ⊤ := by
      rw [pow_two]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have hb₂ : b ^ 2 ≠ ⊤ := by
      rw [pow_two]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have hfinite : 2 * U * (a ^ 2 * F + b ^ 2 * G) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hU)
        (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ha₂ hgE', ENNReal.mul_ne_top hb₂ hG⟩)
    have hIn : gaussianWeightedInputEnergy J 1 f g ≠ ⊤ := ne_top_of_le_ne_top hfinite hInput
    have hTe : gaussianWeightedTestEnergy J 1 h ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top hW' hhE') hTest
    have hfin : (2 * gaussianWeightedInputEnergy J 1 f g) ^ (1 / 2 : ℝ) *
        (gaussianWeightedTestEnergy J 1 h) ^ (1 / 2 : ℝ) ≠ ⊤ :=
      ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.mul_ne_top (by norm_num) hIn))
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hTe)
    exact (lintegral_enorm_perturbationDifferences_le_gaussianWeighted J hk
      hJ.measurable_angular (measurable_const : Measurable (fun _ : ℝ => (1 : ℝ)))
      (fun _ _ => zero_lt_one) hf hg hh).trans_lt hfin.lt_top
  have ht := tendsto_symmetricPerturbationPairing_angularTruncation J hk hJ.measurable_angular hInt
  refine ⟨by simpa only [symmetricPerturbationPairing, hcut, he] using ht, ?_⟩
  have hBound : ‖symmetricPerturbationPairing J f g h‖ₑ ≤
      C * (a * F ^ R + ENNReal.ofReal ((L : ℝ) + A) * G ^ R) * H ^ R := by
    refine (enorm_symmetricPerturbationPairing_le_gaussianWeighted J hk hJ.measurable_angular
      (measurable_const : Measurable (fun _ : ℝ => (1 : ℝ))) (fun _ _ => zero_lt_one)
      hf hg hh).trans ?_
    have hIn := ENNReal.rpow_le_rpow (mul_le_mul_right hInput 2) (by norm_num : 0 ≤ R)
    have hTe := ENNReal.rpow_le_rpow hTest (by norm_num : 0 ≤ R)
    have hb' : b ≤ 2 * ENNReal.ofReal ((L : ℝ) + A) := by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ))]
      exact ENNReal.ofReal_le_ofReal (by linarith [L.coe_nonneg])
    have heR (x : ℝ≥0∞) : (x ^ (2 : ℕ)) ^ R = x := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num [R]
    have hSum : (a ^ 2 * F + b ^ 2 * G) ^ R ≤
        2 * (a * F ^ R + ENNReal.ofReal ((L : ℝ) + A) * G ^ R) := by
      refine (ENNReal.rpow_add_le_add_rpow _ _ (by norm_num [R]) (by norm_num [R])).trans ?_
      simp only [ENNReal.mul_rpow_of_nonneg _ _ (show 0 ≤ R by norm_num [R]), heR, mul_add]
      exact add_le_add (le_mul_of_one_le_left' (by norm_num)) (by
        rw [← mul_assoc]
        exact mul_le_mul_left hb' _)
    refine (mul_le_mul_right (mul_le_mul' hIn hTe) _).trans ?_
    rw [show (2 : ℝ≥0∞) * (2 * U * (a ^ 2 * F + b ^ 2 * G)) =
      (4 * U) * (a ^ 2 * F + b ^ 2 * G) by
        rw [← mul_assoc 2, ← mul_assoc 2, show (2 : ℝ≥0∞) * 2 = 4 by norm_num],
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ R),
      ENNReal.mul_rpow_of_nonneg W H (by norm_num : 0 ≤ R)]
    exact (mul_le_mul_right (mul_le_mul_left (mul_le_mul_right hSum _) _) _).trans_eq
      (by dsimp only [C]; ac_rfl)
  simpa only [F, G, H, a, R, nonIsotropicEnergy, symmetricPerturbationPairing, he] using hBound

end KineticTheory.Boltzmann

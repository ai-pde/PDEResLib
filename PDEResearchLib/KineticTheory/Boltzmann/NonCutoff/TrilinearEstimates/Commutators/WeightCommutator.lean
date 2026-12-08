import PDEResearchLib.Toolkit.MeasureTheory.Lp.WeightedLpIntersection
import PDEResearchLib.Toolkit.Calculus.Differentiation.TaylorSegment
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Weighted.Modulation
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.CollisionForm
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.TrilinearRange
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.GaussianTestBound

/-! # The velocity-weight commutator of the perturbative collision form -/

open Filter MeasureTheory Metric PDEResLib Set
open scoped ENNReal RealInnerProductSpace SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Local notation for `V × V`. -/
local notation "P" => V × V
/-- Local notation for `P × sphere (0 : V) 1`. -/
local notation "Z" => P × sphere (0 : V) 1
/-- Real Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℝ)
/-- The square root of the standard Maxwellian. -/
local notation "q" => fun v : V => Real.sqrt (stdMaxwellian 3 v)

/-- The tested commutator `⟨W^ℓ Γ(f,g) - Γ(f,W^ℓ g), h⟩`. -/
def AMUXY.JFA.collisionWeightCommutator (K : CollisionKernel 3) (ℓ : ℝ) (f g h : S) : ℝ :=
  collisionForm K f g (weightedSchwartzCLM ℓ h) -
    collisionForm K f (weightedSchwartzCLM ℓ g) h

/-- A Schwartz test times a square root Maxwellian is bounded on velocity pairs. -/
private theorem AMUXY.JFA.exists_norm_perturbationTest_le (h : S) :
    ∃ A : ℝ, ∀ p : P, ‖perturbationTest h p‖ ≤ A := by
  obtain ⟨B, hB, hb⟩ := exists_bracket_sub_rpow_mul_maxwellian_rpow_le
    3 0 (a := 1 / 2) (by norm_num)
  refine ⟨B * SchwartzMap.seminorm ℝ 0 0 h, fun p => ?_⟩
  have hq : q p.2 ≤ B := by simpa [Real.sqrt_eq_rpow] using hb 0 p.2
  rw [perturbationTest, norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul hq (SchwartzMap.norm_le_seminorm ℝ h _) (norm_nonneg _) hB

/-- Use collision reversal to move the cutoff increment onto the test factor. -/
private theorem AMUXY.JFA.cutoff_pairing_eq_incoming {K : CollisionKernel 3}
    (hk : Measurable K.kin) (hb : Measurable K.ang) (f g h : S)
    (hi : Integrable (fun x : Z => f x.1.2 * g x.1.1) K.collisionMeasure) :
    let W (x : Z) := f x.1.2 * g x.1.1 *
      (perturbationTest h (collisionPair x).2 - perturbationTest h (collisionPair x).1)
    Integrable W K.collisionMeasure ∧
      symmetricPerturbationPairing K f g h = ∫ x, W x ∂K.collisionMeasure := by
  intro W
  have hm : Measurable (perturbationTest h : P → ℝ) := by
    have hq : Measurable q := Real.continuous_sqrt.measurable.comp continuous_maxwellian.measurable
    exact (hq.comp measurable_snd).mul (h.continuous.measurable.comp measurable_fst)
  let L (p : P × P) := f p.1.2 * g p.1.1 * perturbationTest h p.1
  let G (p : P × P) := f p.1.2 * g p.1.1 * perturbationTest h p.2
  have hG : Measurable G := by
    exact ((f.continuous.measurable.comp (by fun_prop)).mul
      (g.continuous.measurable.comp (by fun_prop))).mul (hm.comp measurable_snd)
  obtain ⟨A, hA⟩ := exists_norm_perturbationTest_le h
  have hLi : Integrable (fun x : Z => L (collisionPair x)) K.collisionMeasure :=
    hi.mul_bdd
      (hm.comp (continuous_fst.comp continuous_collisionPair).measurable).aestronglyMeasurable
      (ae_of_all _ fun x => hA _)
  have hGi : Integrable (fun x : Z => G (collisionPair x)) K.collisionMeasure :=
    hi.mul_bdd
      (hm.comp (continuous_snd.comp continuous_collisionPair).measurable).aestronglyMeasurable
      (ae_of_all _ fun x => hA _)
  have hGi' := (integrable_comp_collisionPair_iff K hk hb hG.stronglyMeasurable).mp hGi
  have hW : ∀ x : Z, W x = G (collisionPair x) - L (collisionPair x) := by
    intro x
    simp only [W, L, G, collisionPair, mul_sub]
  refine ⟨(hGi.sub hLi).congr (ae_of_all _ fun x => (hW x).symm), ?_⟩
  have hIq : Integrable (fun x : Z => perturbationInputDifference f g (collisionPair x) *
    perturbationTest h (collisionPair x).1) K.collisionMeasure :=
    (hGi'.sub hLi).congr (ae_of_all _ fun x => by
      simp only [G, L, Pi.sub_apply, Prod.fst_swap, Prod.snd_swap, perturbationInputDifference,
        sub_mul])
  rw [symmetricPerturbationPairing_eq_integral K hk hb f.continuous.measurable
    g.continuous.measurable h.continuous.measurable hIq]
  simp_rw [hW]
  rw [integral_sub hGi hLi, integral_comp_collisionPair_eq K hk hb hG.stronglyMeasurable,
    ← integral_sub hGi' hLi]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    simp only [G, L, Prod.fst_swap, Prod.snd_swap, perturbationInputDifference, sub_mul]

/-- The cutoff gain commutator is integrable on the real Schwartz core. -/
theorem NonCutoff.IsPowerLawNonCutoff.integrable_and_eq_cutoff_weightCommutator
    {K : CollisionKernel 3} {s γ ε : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hε : 0 < ε) (ℓ : ℝ) (f g h : S) :
    let J := K.angularTruncation ε
    let G (x : Z) := f x.1.2 * g x.1.1 * perturbationTest h (collisionPair x).2 *
      (bracket (collisionPair x).2.1 ^ ℓ - bracket x.1.1 ^ ℓ)
    Integrable G J.collisionMeasure ∧ symmetricPerturbationPairing J f g (weightedSchwartzCLM ℓ h) -
      symmetricPerturbationPairing J f (weightedSchwartzCLM ℓ g) h =
        ∫ x, G x ∂J.collisionMeasure := by
  intro J G
  obtain ⟨R, hR, hkm, hkin, he, hAng⟩ := hK.exists_kinetic_representative_eq_ang
  have hC : (R.angularTruncation ε).collisionMeasure = J.collisionMeasure :=
    collisionMeasure_congr_kin_of_pos (fun r hr => (hkin r hr.le).trans
      (hK.kinetic_power r hr).symm) (by
        simp only [J, CollisionKernel.angularTruncation, hAng])
  obtain ⟨A, hA⟩ := hR.exists_angular_tail_bound
  have hk (r : ℝ) (hr : 0 ≤ r) : R.kin r ≤ 1 * r ^ γ := by rw [hkin r hr, one_mul]
  have hi (u : S) := hA.integrable_incoming_schwartz_angularTruncation
    (by decide) (by simpa using hR.neg_three_lt_gamma) hkm zero_le_one hk hε f u
  have hb := R.measurable_angularTruncation_ang hR.measurable_angular ε
  obtain ⟨hi₁, he₁⟩ := cutoff_pairing_eq_incoming (K := R.angularTruncation ε)
    hkm hb f g (weightedSchwartzCLM ℓ h) (hi g)
  obtain ⟨hi₂, he₂⟩ := cutoff_pairing_eq_incoming (K := R.angularTruncation ε)
    hkm hb f (weightedSchwartzCLM ℓ g) h (hi (weightedSchwartzCLM ℓ g))
  have he (x : Z) :
      f x.1.2 * g x.1.1 *
          (perturbationTest (weightedSchwartzCLM ℓ h) (collisionPair x).2 -
            perturbationTest (weightedSchwartzCLM ℓ h) (collisionPair x).1) -
        f x.1.2 * weightedSchwartzCLM ℓ g x.1.1 *
          (perturbationTest h (collisionPair x).2 - perturbationTest h (collisionPair x).1) =
        G x := by
    simp only [G, perturbationTest, weightedSchwartzCLM_apply, collisionPair]
    ring
  refine ⟨hC ▸ (hi₁.sub hi₂).congr (ae_of_all _ he), ?_⟩
  simp only [symmetricPerturbationPairing, ← hC]
  simp only [symmetricPerturbationPairing] at he₁ he₂
  rw [he₁, he₂, ← integral_sub hi₁ hi₂]
  exact integral_congr_ae (ae_of_all _ he)

/-- The gain term is the only contribution to the cutoff polynomial-weight
commutator. The pre/post exchange places both inputs at incoming velocities. -/
theorem NonCutoff.IsPowerLawNonCutoff.cutoff_weightCommutator_eq_integral
    {K : CollisionKernel 3} {s γ ε : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hε : 0 < ε) (ℓ : ℝ) (f g h : S) :
    let J := K.angularTruncation ε
    symmetricPerturbationPairing J f g (weightedSchwartzCLM ℓ h) -
      symmetricPerturbationPairing J f (weightedSchwartzCLM ℓ g) h =
      ∫ x : Z, f x.1.2 * g x.1.1 * perturbationTest h (collisionPair x).2 *
        (bracket (collisionPair x).2.1 ^ ℓ - bracket x.1.1 ^ ℓ) ∂J.collisionMeasure :=
  (hK.integrable_and_eq_cutoff_weightCommutator hε ℓ f g h).2

/-- The angular limit of the gain commutator uses the same collision form in
both terms, throughout the local parameter range. -/
theorem NonCutoff.IsPowerLawNonCutoff.tendsto_cutoff_weightCommutator
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (ℓ : ℝ) (f g h : S) :
    Tendsto (fun ε => ∫ x : Z, f x.1.2 * g x.1.1 * perturbationTest h (collisionPair x).2 *
      (bracket (collisionPair x).2.1 ^ ℓ - bracket x.1.1 ^ ℓ)
      ∂(K.angularTruncation ε).collisionMeasure) (𝓝[>] (0 : ℝ))
      (𝓝 (collisionWeightCommutator K ℓ f g h)) := by
  rw [collisionWeightCommutator, hK.collisionForm_eq_symmetricPairing,
    hK.collisionForm_eq_symmetricPairing]
  refine ((hK.tendsto_symmetricPairing_schwartz f g (weightedSchwartzCLM ℓ h)).sub
    (hK.tendsto_symmetricPairing_schwartz f (weightedSchwartzCLM ℓ g) h)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact hK.cutoff_weightCommutator_eq_integral hε ℓ f g h

/-- The test difference, the change in the collision multiplier and the
scalar angular remainder in the commutator. The multiplier is allowed to
depend on both incoming velocities, as in the quartic part of §3.4. -/
theorem AMUXY.JFA.integral_gain_weightDifference_eq_sum {J : CollisionKernel 3}
    (A : P → ℝ) (ℓ : ℝ) (f g h : V → ℝ) :
    let H (x : Z) := f x.1.2 * g x.1.1 *
      (bracket (collisionPair x).2.1 ^ ℓ - bracket x.1.1 ^ ℓ)
    let X (x : Z) := H x * A (collisionPair x).2 *
      (h (collisionPair x).2.1 - h x.1.1)
    let Y (x : Z) := H x * (A (collisionPair x).2 - A (collisionPair x).1) * h x.1.1
    let W (x : Z) := H x * A (collisionPair x).1 * h x.1.1
    Integrable X J.collisionMeasure → Integrable Y J.collisionMeasure →
      Integrable W J.collisionMeasure →
      (∫ x : Z, H x * A (collisionPair x).2 * h (collisionPair x).2.1 ∂J.collisionMeasure) =
        (∫ x : Z, X x ∂J.collisionMeasure) + (∫ x : Z, Y x ∂J.collisionMeasure) +
          ∫ x : Z, W x ∂J.collisionMeasure := by
  intro H X Y W hX hY hW
  rw [← integral_add hX hY]
  have ht := integral_add (hX.add hY) hW
  simp only [Pi.add_apply] at ht
  rw [← ht]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [X, Y, W]
  ring

/-- The opposite split puts the collision difference on the second input.
This is the algebra used for the full soft range of Corollary 3.15. -/
theorem AMUXY.JFA.integral_gain_weightDifference_eq_post_sub {J : CollisionKernel 3}
    (A : P → ℝ) (ℓ : ℝ) (f g h : V → ℝ) :
    let H (x : Z) := f x.1.2 * A (collisionPair x).2 * h (collisionPair x).2.1 *
      (bracket (collisionPair x).2.1 ^ ℓ - bracket x.1.1 ^ ℓ)
    let X (x : Z) := H x * g (collisionPair x).2.1
    let Y (x : Z) := H x * (g x.1.1 - g (collisionPair x).2.1)
    Integrable X J.collisionMeasure → Integrable Y J.collisionMeasure →
      (∫ x : Z, H x * g x.1.1 ∂J.collisionMeasure) =
        (∫ x : Z, X x ∂J.collisionMeasure) + ∫ x : Z, Y x ∂J.collisionMeasure := by
  intro H X Y hX hY
  rw [← integral_add hX hY]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [X, Y]
  ring

/-- The forward part of the weight difference can use either the derivative
bound or the direct endpoint bound, with loss only in the partner weight. -/
theorem AMUXY.JFA.exists_bracket_postVel_sub_le_min (ℓ : ℝ) (hℓ : 0 ≤ ℓ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v u : V) (σ : sphere (0 : V) 1),
      0 ≤ ⟪v - u, (σ : V)⟫ →
      |bracket (postVel v u σ) ^ ℓ - bracket v ^ ℓ| ≤
        C * bracket u ^ max |ℓ - 1| ℓ * bracket v ^ (ℓ - 1) *
          min ‖postVel v u σ - v‖ (bracket v) := by
  let C := max (|ℓ| * 6 ^ |ℓ - 1|) 2
  have hC : 0 ≤ C := le_trans (by norm_num) (le_max_right _ _)
  refine ⟨C, hC, fun v u σ hfwd => ?_⟩
  have hpre := abs_bracket_rpow_postVel_sub_le (norm_eq_of_mem_sphere σ) hfwd ℓ
  have hw₂ : bracket (postVel v u σ) ^ 2 ≤ (bracket v * bracket u) ^ 2 := by
    rw [mul_pow]
    simp only [bracket, Real.sq_sqrt (by positivity : 0 ≤ 1 + ‖postVel v u σ‖ ^ 2),
      Real.sq_sqrt (by positivity : 0 ≤ 1 + ‖v‖ ^ 2),
      Real.sq_sqrt (by positivity : 0 ≤ 1 + ‖u‖ ^ 2)]
    have h := norm_sq_postVel_add (v := v) (vs := u) (norm_eq_of_mem_sphere σ)
    nlinarith [sq_nonneg ‖postVelStar v u σ‖, mul_nonneg (sq_nonneg ‖v‖) (sq_nonneg ‖u‖)]
  have hw : bracket (postVel v u σ) ≤ bracket v * bracket u :=
    le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (bracket_pos v).le (bracket_pos u).le) hw₂
  have hpow : bracket (postVel v u σ) ^ ℓ ≤ bracket v ^ ℓ * bracket u ^ ℓ := by
    rw [← Real.mul_rpow (bracket_pos v).le (bracket_pos u).le]
    exact Real.rpow_le_rpow (bracket_pos _).le hw hℓ
  have hA : 0 ≤ C * bracket u ^ max |ℓ - 1| ℓ * bracket v ^ (ℓ - 1) :=
    mul_nonneg (mul_nonneg hC (bracket_rpow_nonneg _ _)) (bracket_rpow_nonneg _ _)
  rw [mul_min_of_nonneg _ _ hA]
  refine le_min (hpre.trans ?_) ?_
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul (le_max_left _ _) (bracket_rpow_mono (le_max_left _ _))
        (bracket_rpow_nonneg _ _) hC) (bracket_rpow_nonneg _ _)) (norm_nonneg _)
  · have hW : bracket v ^ ℓ ≤ bracket v ^ ℓ * bracket u ^ ℓ :=
      le_mul_of_one_le_right (bracket_rpow_nonneg _ _)
        (Real.one_le_rpow (one_le_bracket _) hℓ)
    calc
      _ ≤ bracket (postVel v u σ) ^ ℓ + bracket v ^ ℓ := by
        simpa only [sub_zero, zero_sub, abs_neg, abs_of_nonneg (bracket_rpow_nonneg _ _)]
          using abs_sub_le (bracket (postVel v u σ) ^ ℓ) (0 : ℝ) (bracket v ^ ℓ)
      _ ≤ 2 * (bracket v ^ ℓ * bracket u ^ ℓ) := by linarith
      _ ≤ C * (bracket v ^ ℓ * bracket u ^ max |ℓ - 1| ℓ) :=
        mul_le_mul (le_max_right _ _) (mul_le_mul_of_nonneg_left
          (bracket_rpow_mono (le_max_right _ _)) (bracket_rpow_nonneg _ _))
        (mul_nonneg (bracket_rpow_nonneg _ _) (bracket_rpow_nonneg _ _)) hC
      _ = _ := by
        have he : bracket v ^ (ℓ - 1) * bracket v = bracket v ^ ℓ := by
          nth_rw 2 [← Real.rpow_one (bracket v)]
          rw [← Real.rpow_add (bracket_pos v), sub_add_cancel]
        rw [mul_assoc (C * bracket u ^ max |ℓ - 1| ℓ), he]
        ring

/-- In the forward hemisphere the outgoing partner controls the ratio of the
incoming and outgoing brackets of the first particle. -/
private theorem AMUXY.JFA.brackets_comparable_of_outgoing_partner (v u : V)
    (σ : sphere (0 : V) 1) (hσ : 0 ≤ ⟪v - u, (σ : V)⟫) :
    let w := postVel v u σ
    let y := postVelStar v u σ
    bracket w ≤ (6 * bracket y) * bracket v ∧ bracket v ≤ (6 * bracket y) * bracket w := by
  intro w y
  have hrel : ‖w - y‖ = ‖v - u‖ := norm_postVel_sub_postVelStar (norm_eq_of_mem_sphere σ)
  have h₁ : ‖v - y‖ ≤ ‖w - y‖ := by
    dsimp only [y]
    rw [sub_postVelStar, hrel]
    exact norm_postVel_zero_le (norm_eq_of_mem_sphere σ)
  have h₂ : ‖w - y‖ / 2 ≤ ‖v - y‖ := by
    dsimp only [y]
    rw [sub_postVelStar, hrel]
    exact half_norm_le_norm_postVel_zero (norm_eq_of_mem_sphere σ) hσ
  have hp (x z : V) (h : ‖x‖ ≤ 2 * ‖z‖ + 3 * ‖y‖) :
      bracket x ≤ (6 * bracket y) * bracket z := by
    have hz : bracket z ≤ bracket y * bracket z :=
      le_mul_of_one_le_left (bracket_pos z).le (one_le_bracket y)
    have hy : bracket y ≤ bracket y * bracket z :=
      le_mul_of_one_le_right (bracket_pos y).le (one_le_bracket z)
    have h₀ := (one_le_bracket y).trans hy
    linarith [bracket_le_one_add x, norm_le_bracket z, norm_le_bracket y]
  exact ⟨hp w v (by linarith [norm_le_norm_sub_add w y, norm_sub_le v y]),
    hp v w (by linarith [norm_le_norm_sub_add v y, norm_sub_le w y, norm_nonneg w, norm_nonneg y])⟩

/-- AMUXY JFA 2012, Proposition 3.13, pp. 968–969. The clipped weight
increment also allows the polynomial partner factor at the outgoing velocity. -/
theorem AMUXY.JFA.exists_bracket_postVel_sub_le_min_outgoing (ℓ : ℝ) (hℓ : 0 ≤ ℓ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v u : V) (σ : sphere (0 : V) 1),
      0 ≤ ⟪v - u, (σ : V)⟫ →
      |bracket (postVel v u σ) ^ ℓ - bracket v ^ ℓ| ≤
        C * bracket (postVelStar v u σ) ^ max |ℓ - 1| ℓ * bracket v ^ (ℓ - 1) *
          min ‖postVel v u σ - v‖ (bracket v) := by
  let C := max (|ℓ| * 6 ^ |ℓ - 1|) (2 * 6 ^ ℓ)
  have hC : 0 ≤ C := (by positivity : 0 ≤ 2 * (6 : ℝ) ^ ℓ).trans (le_max_right _ _)
  refine ⟨C, hC, fun v u σ hσ => ?_⟩
  let w := postVel v u σ
  let y := postVelStar v u σ
  let R := 6 * bracket y
  let p := max |ℓ - 1| ℓ
  have hR : 1 ≤ R := by dsimp only [R]; linarith [one_le_bracket y]
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  obtain ⟨h₁, h₂⟩ := brackets_comparable_of_outgoing_partner v u σ hσ
  change bracket w ≤ R * bracket v at h₁
  change bracket v ≤ R * bracket w at h₂
  have hrpow (a : ℝ) : bracket w ^ a ≤ R ^ |a| * bracket v ^ a := by
    rcases le_or_gt 0 a with ha | ha
    · simpa only [Real.mul_rpow hR₀.le (bracket_pos v).le, abs_of_nonneg ha] using
        Real.rpow_le_rpow (bracket_pos w).le h₁ ha
    · have hd : bracket v / R ≤ bracket w := by
        apply (div_le_iff₀ hR₀).2
        simpa only [mul_comm] using h₂
      have he := Real.rpow_le_rpow_of_nonpos (div_pos (bracket_pos v) hR₀) hd ha.le
      rw [Real.div_rpow (bracket_pos v).le hR₀.le, div_eq_mul_inv,
        ← Real.rpow_neg hR₀.le, mul_comm] at he
      simpa only [abs_of_neg ha] using he
  have hmax : max (bracket w ^ (ℓ - 1)) (bracket v ^ (ℓ - 1)) ≤
      R ^ |ℓ - 1| * bracket v ^ (ℓ - 1) :=
    max_le (hrpow _) (le_mul_of_one_le_left (bracket_rpow_nonneg _ _)
      (Real.one_le_rpow hR (abs_nonneg _)))
  have habs : |bracket w - bracket v| ≤ ‖w - v‖ := by
    rw [abs_sub_le_iff]
    exact ⟨by linarith [bracket_le_add_norm_sub w v],
      by linarith [bracket_le_add_norm_sub v w, norm_sub_rev v w]⟩
  change |bracket w ^ ℓ - bracket v ^ ℓ| ≤
    C * bracket y ^ p * bracket v ^ (ℓ - 1) * min ‖w - v‖ (bracket v)
  rw [mul_min_of_nonneg _ _ (mul_nonneg (mul_nonneg hC (bracket_rpow_nonneg _ _))
    (bracket_rpow_nonneg _ _)), le_min_iff]
  constructor
  · calc
      _ ≤ |ℓ| * max (bracket w ^ (ℓ - 1)) (bracket v ^ (ℓ - 1)) * |bracket w - bracket v| :=
        abs_rpow_sub_rpow_le (bracket_pos w) (bracket_pos v) ℓ
      _ ≤ |ℓ| * (R ^ |ℓ - 1| * bracket v ^ (ℓ - 1)) * ‖w - v‖ :=
        mul_le_mul (mul_le_mul_of_nonneg_left hmax (abs_nonneg _)) habs (abs_nonneg _)
          (mul_nonneg (abs_nonneg _) (mul_nonneg (Real.rpow_nonneg hR₀.le _)
            (bracket_rpow_nonneg _ _)))
      _ = (|ℓ| * 6 ^ |ℓ - 1|) * bracket y ^ |ℓ - 1| * bracket v ^ (ℓ - 1) * ‖w - v‖ := by
        dsimp only [R]
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 6) (bracket_pos y).le]
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        apply mul_le_mul_of_nonneg_right _ (bracket_rpow_nonneg _ _)
        exact mul_le_mul (le_max_left _ _) (bracket_rpow_mono (le_max_left _ _))
          (bracket_rpow_nonneg _ _) hC
  · have hW := hrpow ℓ
    rw [abs_of_nonneg hℓ] at hW
    have hV := le_mul_of_one_le_left (bracket_rpow_nonneg v ℓ) (Real.one_le_rpow hR hℓ)
    calc
      _ ≤ bracket w ^ ℓ + bracket v ^ ℓ := by
        simpa only [sub_zero, zero_sub, abs_neg, abs_of_nonneg (bracket_rpow_nonneg _ _)]
          using abs_sub_le (bracket w ^ ℓ) (0 : ℝ) (bracket v ^ ℓ)
      _ ≤ 2 * (R ^ ℓ * bracket v ^ ℓ) := by linarith
      _ = 2 * 6 ^ ℓ * bracket y ^ ℓ * bracket v ^ ℓ := by
        dsimp only [R]
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 6) (bracket_pos y).le]
        ring
      _ ≤ C * bracket y ^ p * bracket v ^ ℓ :=
        mul_le_mul_of_nonneg_right (mul_le_mul (le_max_right _ _)
          (bracket_rpow_mono (le_max_right _ _)) (bracket_rpow_nonneg _ _) hC)
          (bracket_rpow_nonneg _ _)
      _ = _ := by
        rw [mul_assoc (C * bracket y ^ p)]
        congr 1
        calc
          _ = bracket v ^ (ℓ - 1 + 1) := by rw [sub_add_cancel]
          _ = _ := by rw [Real.rpow_add (bracket_pos v), Real.rpow_one]

/-- On the far region a relative-speed power is bounded by the same bracket power. -/
theorem AMUXY.JFA.norm_rpow_le_mul_bracket_of_one_le {z : V} (hz : 1 ≤ ‖z‖) (a : ℝ) :
    ‖z‖ ^ a ≤ (2 : ℝ) ^ |a| * bracket z ^ a := by
  rcases le_or_gt 0 a with ha | ha
  · exact (Real.rpow_le_rpow (norm_nonneg _) (norm_le_bracket _) ha).trans
      (le_mul_of_one_le_left (bracket_rpow_nonneg _ _)
        (Real.one_le_rpow (by norm_num) (abs_nonneg _)))
  · have h := Real.rpow_le_rpow_of_nonpos (bracket_pos z) (bracket_le_two_mul_norm hz) ha.le
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg z)] at h
    have htwo : (2 : ℝ) ^ |a| * 2 ^ a = 1 := by
      rw [← Real.rpow_add (by norm_num), abs_of_neg ha, neg_add_cancel, Real.rpow_zero]
    have h' := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) |a|)
    rwa [← mul_assoc, htwo, one_mul] at h'

/-- A first derivative of a bracket power loses one velocity weight. -/
theorem AMUXY.JFA.norm_fderiv_bracketPower_le (ℓ : ℝ) (v : V) :
    ‖fderiv ℝ (fun z : V => bracket z ^ ℓ) v‖ ≤ |ℓ| * bracket v ^ (ℓ - 1) := by
  rw [fderiv_bracket_rpow_eq, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_of_nonneg (bracket_rpow_nonneg _ _), innerSL_apply_norm]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_le_bracket v)
    (bracket_rpow_nonneg _ _)) (abs_nonneg _)).trans_eq ?_
  rw [← Real.rpow_add_one (bracket_pos v).ne', show ℓ - 2 + 1 = ℓ - 1 by ring]

/-- AMUXY JFA 2012, Proposition 3.13, term C. The Hessian bound retains
both lost powers of the velocity bracket. -/
theorem AMUXY.JFA.norm_fderiv_fderiv_bracketPower_le (ℓ : ℝ) (v : V) :
    ‖fderiv ℝ (fderiv ℝ (fun z : V => bracket z ^ ℓ)) v‖ ≤
      (|ℓ| * (|ℓ - 2| + 1)) * bracket v ^ (ℓ - 2) := by
  let F (z : V) := bracket z ^ (ℓ - 2) • innerSL ℝ z
  have hbr := (contDiff_bracket_rpow (E := V) (ℓ - 2)).differentiable (by simp)
  have hF : DifferentiableAt ℝ F v := hbr.differentiableAt.smul (innerSL ℝ).differentiableAt
  rw [fderiv_bracket_rpow_eq]
  change ‖fderiv ℝ (ℓ • F) v‖ ≤ _
  rw [fderiv_const_smul hF]
  have hsmul : ‖ℓ • fderiv ℝ F v‖ ≤ |ℓ| * ‖fderiv ℝ F v‖ := by
    simpa only [Real.norm_eq_abs] using ContinuousLinearMap.opNorm_smul_le ℓ (fderiv ℝ F v)
  refine hsmul.trans ?_
  have h := norm_iteratedFDeriv_smul_le (contDiff_bracket_rpow (E := V) (ℓ - 2))
    ((innerSL ℝ).contDiff (E := V)) v (n := 1) (by exact_mod_cast le_top)
  simp only [norm_iteratedFDeriv_one, norm_iteratedFDeriv_zero, Finset.sum_range_succ,
    Finset.sum_range_zero, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, zero_add,
    one_mul, Nat.sub_zero, Nat.reduceSub, (innerSL ℝ).fderiv,
    Real.norm_eq_abs, abs_of_nonneg (bracket_rpow_nonneg _ _)] at h
  have h₁ : bracket v ^ (ℓ - 2) * ‖innerSL ℝ (E := V)‖ ≤ bracket v ^ (ℓ - 2) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (norm_innerSL_le (𝕜 := ℝ) (E := V))
      (bracket_rpow_nonneg v (ℓ - 2))
  have h₂ : ‖fderiv ℝ (fun z : V => bracket z ^ (ℓ - 2)) v‖ * ‖innerSL ℝ v‖ ≤
      |ℓ - 2| * bracket v ^ (ℓ - 2) := by
    rw [innerSL_apply_norm]
    refine (mul_le_mul (norm_fderiv_bracketPower_le (ℓ - 2) v) (norm_le_bracket _)
      (norm_nonneg _) (mul_nonneg (abs_nonneg _) (bracket_rpow_nonneg _ _))).trans_eq ?_
    rw [mul_assoc, ← Real.rpow_add_one (bracket_pos v).ne', show ℓ - 2 - 1 + 1 = ℓ - 2 by ring]
  have hF' : ‖fderiv ℝ F v‖ ≤ bracket v ^ (ℓ - 2) + |ℓ - 2| * bracket v ^ (ℓ - 2) :=
    h.trans (add_le_add h₁ h₂)
  refine (mul_le_mul_of_nonneg_left hF' (abs_nonneg _)).trans_eq ?_
  ring

/-- Along a forward collision segment, the Taylor remainder loses two
powers of the first velocity bracket. The partner carries the remaining
polynomial factor. -/
theorem AMUXY.JFA.exists_enorm_forward_bracketTaylorRemainder_le (ℓ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (v u : V) (σ : sphere (0 : V) 1),
      0 ≤ ⟪v - u, (σ : V)⟫ →
      let w := postVel v u σ
      ‖bracket w ^ ℓ - bracket v ^ ℓ -
        fderiv ℝ (fun z : V => bracket z ^ ℓ) v (w - v)‖ₑ ≤
        C * ENNReal.ofReal (bracket u ^ |ℓ - 2| * bracket v ^ (ℓ - 2) * ‖w - v‖ ^ 2) := by
  let C := (|ℓ| * (|ℓ - 2| + 1)) * (6 : ℝ) ^ |ℓ - 2|
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, ?_⟩
  intro v u σ hσ w
  let W (z : V) := bracket z ^ ℓ
  let R := 6 * bracket u
  have hR : 0 < R := mul_pos (by norm_num) (bracket_pos _)
  have hf : ContDiff ℝ 2 W := (contDiff_bracket_rpow ℓ).of_le (WithTop.coe_le_coe.mpr le_top)
  have hp (x z : V) (hx : ‖x‖ ≤ 2 * ‖z‖ + 3 * ‖u‖) : bracket x ≤ R * bracket z := by
    have h₁ := le_mul_of_one_le_left (bracket_pos z).le (one_le_bracket u)
    have h₂ := le_mul_of_one_le_right (bracket_pos u).le (one_le_bracket z)
    have h₀ := (one_le_bracket u).trans h₂
    dsimp only [R]
    linarith [bracket_le_one_add x, norm_le_bracket z, norm_le_bracket u]
  have hpow {z : V} (hz : z ∈ segment ℝ v w) (a : ℝ) :
      bracket z ^ a ≤ R ^ |a| * bracket v ^ a := by
    have hr := norm_sub_le_of_mem_segment_postVel (norm_eq_of_mem_sphere σ).le hz
    have hr₂ := norm_sub_sq_le_two_mul_of_mem_segment_postVel (norm_eq_of_mem_sphere σ) hz hσ
    have hr' : ‖v - u‖ ≤ 2 * ‖z - u‖ := by
      apply le_of_sq_le_sq _ (by positivity)
      nlinarith [sq_nonneg ‖z - u‖]
    have h₁ := hp z v (by
      linarith [norm_le_norm_sub_add z u, norm_sub_le v u, norm_nonneg v, norm_nonneg u])
    have h₂ := hp v z (by linarith [norm_le_norm_sub_add v u, norm_sub_le z u])
    rcases le_or_gt 0 a with ha | ha
    · simpa only [Real.mul_rpow hR.le (bracket_pos v).le, abs_of_nonneg ha] using
        Real.rpow_le_rpow (bracket_pos z).le h₁ ha
    · have hd : bracket v / R ≤ bracket z := (div_le_iff₀ hR).2 (by simpa only [mul_comm] using h₂)
      have he := Real.rpow_le_rpow_of_nonpos (div_pos (bracket_pos v) hR) hd ha.le
      rw [Real.div_rpow (bracket_pos v).le hR.le, div_eq_mul_inv,
        ← Real.rpow_neg hR.le, mul_comm] at he
      simpa only [abs_of_neg ha] using he
  have ht := enorm_sub_sub_fderiv_le_lintegral_fderiv_fderiv hf v (w - v)
  rw [add_comm v, sub_add_cancel] at ht
  refine ht.trans ?_
  let E := C * bracket u ^ |ℓ - 2| * bracket v ^ (ℓ - 2)
  have hE : 0 ≤ E := mul_nonneg (mul_nonneg hC (bracket_rpow_nonneg _ _)) (bracket_rpow_nonneg _ _)
  have hb : (∫⁻ t in Icc (0 : ℝ) 1, ‖fderiv ℝ (fderiv ℝ W) (v + t • (w - v))‖ₑ) ≤
      ENNReal.ofReal E := by
    refine (setLIntegral_mono' measurableSet_Icc (g := fun _ => ENNReal.ofReal E)
      fun t ht => ?_).trans_eq ?_
    · have hseg : v + t • (w - v) ∈ segment ℝ v w := by
        rw [segment_eq_image_lineMap]
        exact ⟨t, ht, by rw [AffineMap.lineMap_apply_module', add_comm]⟩
      rw [← ofReal_norm]
      apply ENNReal.ofReal_le_ofReal
      refine (norm_fderiv_fderiv_bracketPower_le ℓ _).trans
        ((mul_le_mul_of_nonneg_left (hpow hseg (ℓ - 2)) (by positivity)).trans_eq ?_)
      dsimp only [R, E, C]
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 6) (bracket_pos u).le]
      ring
    · simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc,
        sub_zero, ENNReal.ofReal_one, mul_one]
  refine (mul_le_mul_right hb _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul hC]
  congr 1
  unfold E
  ring

/-- A second-order Taylor bound for the local weight increment. The
derivative term is kept separate so that azimuthal cancellation applies. -/
theorem AMUXY.JFA.exists_enorm_local_bracketTaylorRemainder_le (ℓ : ℝ) (hℓ : 0 ≤ ℓ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ v w : V, ‖w - v‖ ≤ 1 →
      ‖bracket w ^ ℓ - bracket v ^ ℓ -
        fderiv ℝ (fun v : V => bracket v ^ ℓ) v (w - v)‖ₑ ≤
        C * ENNReal.ofReal (bracket v ^ ℓ * ‖w - v‖ ^ 2) := by
  obtain ⟨D, hD⟩ := exists_norm_iteratedFDeriv_bracket_rpow_le (E := V) 2 ℓ
  have hD₀ : 0 ≤ D := by
    have h := hD 0 (by decide) (0 : V)
    simp only [norm_iteratedFDeriv_zero, bracket_zero, Real.one_rpow, mul_one] at h
    exact (norm_nonneg _).trans h
  let C := D * (2 : ℝ) ^ ℓ
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, fun v w hvw => ?_⟩
  let F (v : V) := bracket v ^ ℓ
  have hf : ContDiff ℝ 2 F := (contDiff_bracket_rpow ℓ).of_le (WithTop.coe_le_coe.mpr le_top)
  have ht := enorm_sub_sub_fderiv_le_lintegral_fderiv_fderiv hf v (w - v)
  rw [add_comm v, sub_add_cancel] at ht
  refine ht.trans ?_
  have hseg (t : ℝ) (ht : t ∈ Icc 0 1) : bracket (v + t • (w - v)) ≤ 2 * bracket v := by
    have h := bracket_le_add_norm_sub (v + t • (w - v)) v
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1] at h
    have ht' := mul_le_mul ht.2 hvw (norm_nonneg _) zero_le_one
    linarith [one_le_bracket v]
  have hb : (∫⁻ t in Icc (0 : ℝ) 1, ‖fderiv ℝ (fderiv ℝ F) (v + t • (w - v))‖ₑ) ≤
      ENNReal.ofReal (C * bracket v ^ ℓ) := by
    refine (setLIntegral_mono' measurableSet_Icc (g := fun _ =>
      ENNReal.ofReal (C * bracket v ^ ℓ)) fun t ht => ?_).trans_eq ?_
    · have he : ‖fderiv ℝ (fderiv ℝ F) (v + t • (w - v))‖ =
          ‖iteratedFDeriv ℝ 2 F (v + t • (w - v))‖ := by
        rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]
      rw [← ofReal_norm, he]
      apply ENNReal.ofReal_le_ofReal
      refine (hD 2 le_rfl _).trans ?_
      dsimp only [C]
      rw [mul_assoc, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (bracket_pos v).le]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (bracket_pos _).le (hseg t ht) hℓ) hD₀
    · simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc,
        sub_zero, ENNReal.ofReal_one, mul_one]
  refine (mul_le_mul_right hb _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul hC]
  congr 1
  ring

end KineticTheory.Boltzmann

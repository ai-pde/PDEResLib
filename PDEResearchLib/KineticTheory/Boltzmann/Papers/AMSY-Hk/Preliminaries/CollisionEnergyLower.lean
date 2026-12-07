import
  PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.CollisionEnergy.KineticRegularization
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.Maxwellian.MaxwellianWidth

/-! # Maxwellian comparison for AMSY Appendix B.3 -/

open MeasureTheory Metric PDEResLib Set
open scoped ENNReal NNReal RealInnerProductSpace SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3

/-- Compare the regularized and unregularized radial profiles on each Carleman
plane. For radii at most one, one of two opposite translations to radii at least
two increases the squared Gaussian distance by at most nine. Both translates
stay within the original cone. -/
private theorem lintegral_plane_bracket_le_power
    (Y : Submodule ℝ V) [Nontrivial Y] (v : V) (r : ℝ) {p γ ρ : ℝ}
    (hp : 0 ≤ p) (hγ : 0 ≤ γ) (hρ : 0 ≤ ρ) :
    (∫⁻ y : Y in {y | r ≤ ‖y‖},
      ENNReal.ofReal (‖y‖ ^ p * bracket y ^ γ * Real.exp (-(ρ * ‖v + (y : V)‖ ^ 2)))) ≤
      ENNReal.ofReal (2 ^ γ * (1 + 2 * Real.exp (9 * ρ))) *
        ∫⁻ y : Y in {y | r ≤ ‖y‖},
          ENNReal.ofReal (‖y‖ ^ (p + γ) * Real.exp (-(ρ * ‖v + (y : V)‖ ^ 2))) := by
  obtain ⟨a, ha⟩ := exists_norm_eq Y (show 0 ≤ (3 : ℝ) by norm_num)
  let H : Set Y := {y | r ≤ ‖y‖}
  have hH : MeasurableSet H := measurableSet_le measurable_const measurable_norm
  let g (y : Y) := Real.exp (-(ρ * ‖v + (y : V)‖ ^ 2))
  let F := H.indicator (fun y : Y => ENNReal.ofReal (‖y‖ ^ (p + γ) * g y))
  let G := H.indicator (fun y : Y => ENNReal.ofReal (‖y‖ ^ p * bracket y ^ γ * g y))
  let C := ENNReal.ofReal ((2 : ℝ) ^ γ)
  let D := ENNReal.ofReal ((2 : ℝ) ^ γ * Real.exp (9 * ρ))
  have hg (y : Y) : 0 ≤ g y := Real.exp_nonneg _
  have ha' : ‖(a : V)‖ ^ 2 = 9 := by change ‖a‖ ^ 2 = 9; rw [ha]; norm_num
  have hF : Measurable F := by unfold F g; fun_prop
  have hFn (y b : Y) (hy : y ∈ H) (hy₁ : ‖y‖ ≤ 1) (hb : ‖b‖ = 3) :
      (y + b) ∈ H ∧ 1 ≤ ‖y + b‖ := by
    have h := norm_sub_le (y + b) y
    have he : y + b - y = b := by abel
    rw [he, hb] at h
    change r ≤ ‖y‖ at hy
    exact ⟨by change r ≤ ‖y + b‖; linarith, by linarith⟩
  have htransfer (y b : Y) (hy : y ∈ H) (hy₁ : ‖y‖ ≤ 1) (hb : ‖b‖ = 3)
      (hdist : ‖v + ((y + b : Y) : V)‖ ^ 2 ≤ ‖v + (y : V)‖ ^ 2 + 9) :
      G y ≤ D * F (y + b) := by
    obtain ⟨hmem, hnorm⟩ := hFn y b hy hy₁ hb
    have hgrowth : g y ≤ Real.exp (9 * ρ) * g (y + b) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by
        linarith [mul_le_mul_of_nonneg_left hdist hρ])
    have hweight : ‖y‖ ^ p * bracket y ^ γ ≤ (2 : ℝ) ^ γ * ‖y + b‖ ^ (p + γ) := by
      have h₁ : ‖y‖ ^ p ≤ 1 := Real.rpow_le_one (norm_nonneg _) hy₁ hp
      have h₂ : bracket y ^ γ ≤ (2 : ℝ) ^ γ := Real.rpow_le_rpow (bracket_pos y).le
        ((bracket_le_one_add y).trans (by linarith)) hγ
      refine (mul_le_mul h₁ h₂ (bracket_rpow_nonneg _ _) zero_le_one).trans ?_
      rw [one_mul]
      exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hnorm (add_nonneg hp hγ))
    simp only [G, F, indicator_of_mem hy, indicator_of_mem hmem, D]
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    refine (mul_le_mul hweight hgrowth (hg _) (by positivity)).trans_eq ?_
    ring
  have hpt (y : Y) : G y ≤ C * F y + (D * F (y + a) + D * F (y + -a)) := by
    by_cases hy : y ∈ H
    · by_cases hy₁ : ‖y‖ ≤ 1
      · by_cases hinner : ⟪v + (y : V), (a : V)⟫ ≤ 0
        · have hdist : ‖v + ((y + a : Y) : V)‖ ^ 2 ≤ ‖v + (y : V)‖ ^ 2 + 9 := by
            change ‖v + ((y : V) + (a : V))‖ ^ 2 ≤ _
            rw [← add_assoc, norm_add_sq_real, ha']
            linarith
          exact (htransfer y a hy hy₁ ha hdist).trans (le_add_left le_self_add)
        · have hdist : ‖v + ((y + -a : Y) : V)‖ ^ 2 ≤ ‖v + (y : V)‖ ^ 2 + 9 := by
            change ‖v + ((y : V) + -(a : V))‖ ^ 2 ≤ _
            rw [← add_assoc, ← sub_eq_add_neg, norm_sub_sq_real, ha']
            linarith
          exact (htransfer y (-a) hy hy₁ (by rwa [norm_neg]) hdist).trans
            (le_add_left le_add_self)
      · have hnorm : 1 ≤ ‖y‖ := (lt_of_not_ge hy₁).le
        have hweight : bracket y ^ γ ≤ (2 : ℝ) ^ γ * ‖y‖ ^ γ := by
          rw [← Real.mul_rpow (by norm_num) (norm_nonneg _)]
          exact Real.rpow_le_rpow (bracket_pos y).le ((bracket_le_one_add y).trans
            (by linarith)) hγ
        refine le_trans ?_ le_self_add
        simp only [G, F, indicator_of_mem hy, C]
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        rw [Real.rpow_add (zero_lt_one.trans_le hnorm)]
        calc
          _ ≤ ‖y‖ ^ p * ((2 : ℝ) ^ γ * ‖y‖ ^ γ) * g y :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hweight (by positivity)) (hg _)
          _ = _ := by ring
    · simp [G, indicator_of_notMem hy]
  change (∫⁻ y in H, _) ≤ _ * ∫⁻ y in H, _
  rw [← lintegral_indicator hH, ← lintegral_indicator hH]
  change (∫⁻ y, G y) ≤ _ * ∫⁻ y, F y
  refine (lintegral_mono hpt).trans_eq ?_
  have hFa : Measurable (fun y : Y => D * F (y + a)) :=
    (hF.comp (measurable_id.add measurable_const)).const_mul _
  rw [lintegral_add_left (hF.const_mul _), lintegral_add_left hFa]
  simp_rw [lintegral_const_mul' C _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' D _ ENNReal.ofReal_ne_top, lintegral_add_right_eq_self, ← add_mul]
  congr 1
  unfold C D
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- Comparison on the original cone, with no weighted error from discarding
the low transverse radii. -/
private theorem conePlaneEnergy_bracket_le_power {p γ s ρ L : ℝ}
    (hp : 0 ≤ p) (hγ : 0 ≤ γ) (hρ : 0 ≤ ρ) (g : V → ℝ) :
    conePlaneEnergy p γ s ρ L g ≤ ENNReal.ofReal (2 ^ γ * (1 + 2 * Real.exp (9 * ρ))) *
      conePlaneEnergy (p + γ) 0 s ρ L g := by
  simp only [conePlaneEnergy, Real.rpow_zero, mul_one]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun v => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun e => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun t => ?_
  have he : (e : V) ≠ 0 := by
    intro h
    simpa only [h, norm_zero, zero_ne_one] using norm_eq_of_mem_sphere e
  let Y := (ℝ ∙ (e : V))ᗮ
  have hdim : Module.finrank ℝ Y = 2 := by
    have hd := (ℝ ∙ (e : V)).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton he, finrank_euclideanSpace_fin] at hd
    change 1 + Module.finrank ℝ Y = 3 at hd
    omega
  letI : Nontrivial Y := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [hdim]; norm_num)
  rw [← mul_assoc]
  exact mul_le_mul_left (lintegral_plane_bracket_le_power Y v (L * t) hp hγ hρ) _

/-- For AMSY hard potentials, the first Maxwellian energy with the bracket
kinetic weight is controlled by the original energy and the exact squared velocity
weight. The contribution at angles above the comparison interval is integrable
and costs only the kinetic exponent. -/
theorem exists_collisionDifferenceEnergy_regularized_le_power_add
    {K : CollisionKernel 3} {s γ ε c C : ℝ} {B : ℝ≥0}
    (h : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hs : 0 < s) (hγ : 0 ≤ γ) (hε : ε ∈ Ioc 0 (Real.pi / 2))
    (hc : 0 < c) (hC : 0 < C) (hk : Measurable K.kin)
    (hkin : ∀ r > 0, K.kin r = r ^ γ)
    (hang : ∀ θ ∈ Ioc 0 ε, c * θ ^ (-2 - 2 * s) ≤ K.ang (Real.cos θ) ∧
      K.ang (Real.cos θ) ≤ C * θ ^ (-2 - 2 * s)) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ g : V → ℝ, Measurable g →
      collisionDifferenceEnergy (K.regularizedPower γ) g ≤
        A * (collisionDifferenceEnergy K g +
          ∫⁻ v, ENNReal.ofReal (bracket v ^ γ * g v ^ 2)) := by
  let R := K.regularizedPower γ
  let G := K.angularRestrictLE ε
  let G' := R.angularRestrictLE ε
  let L := Real.sqrt ((1 + Real.cos ε) / (1 - Real.cos ε))
  let M := ENNReal.ofReal (2 ^ γ * (1 + 2 * Real.exp (9 * (1 / 2))))
  have hb := h.measurable_ang
  have hkR : Measurable R.kin := by
    change Measurable fun r : ℝ => (1 + r ^ 2) ^ (γ / 2)
    fun_prop
  have hkinR (r : ℝ) (_ : 0 < r) : R.kin r = r ^ (0 : ℝ) * bracket r ^ γ := by
    change (1 + r ^ 2) ^ (γ / 2) = _
    rw [Real.rpow_zero, one_mul, bracket_rpow_eq, Real.norm_eq_abs, sq_abs]
  have hkinK (r : ℝ) (hr : 0 < r) : G.kin r = r ^ γ * bracket r ^ (0 : ℝ) := by
    change K.kin r = _
    simpa only [Real.rpow_zero, mul_one] using hkin r hr
  have hGa : Measurable G.ang := K.measurable_angularRestrictLE_ang hb ε
  have hG (θ : ℝ) (hθ : θ ∈ Ioc 0 ε) :
      c * θ ^ (-2 - 2 * s) ≤ G.ang (Real.cos θ) ∧
        G.ang (Real.cos θ) ≤ C * θ ^ (-2 - 2 * s) := by
    have hθπ : θ ≤ Real.pi := by linarith [hθ.2, hε.2, Real.pi_pos]
    simpa only [G, CollisionKernel.angularRestrictLE, Real.arccos_cos hθ.1.le hθπ,
      if_pos hθ.2] using hang θ hθ
  have hG₀ (θ : ℝ) (hθ : θ ∈ Ioc ε Real.pi) : G.ang (Real.cos θ) = 0 := by
    simp only [G, CollisionKernel.angularRestrictLE,
      Real.arccos_cos (hε.1.trans hθ.1).le hθ.2, if_neg (not_le.mpr hθ.1)]
  obtain ⟨A, _, hA, hAt, _, hlo⟩ :=
    exists_collisionDifferenceEnergyWith_gaussian_comparable_cone G
      (ρ := 1 / 2) hs.le hε hc hC hk hGa hkinK hG hG₀
  obtain ⟨_, D, _, _, hD, hhi⟩ :=
    exists_collisionDifferenceEnergyWith_gaussian_comparable_cone G'
      (ρ := 1 / 2) hs.le hε hc hC hkR hGa hkinR hG hG₀
  have hε' : ε ∈ Ioc (0 : ℝ) Real.pi :=
    ⟨hε.1, hε.2.trans (by linarith [Real.pi_pos])⟩
  have htail : (∫⁻ θ in Ioc ε Real.pi,
      ENNReal.ofReal (Real.sin θ ^ (3 - 2) * R.ang (Real.cos θ))) ≠ ⊤ :=
    ((h.lintegral_Ioc_le ε hε').trans_lt (by finiteness)).ne
  obtain ⟨B', htail'⟩ := exists_hasAngularTailBound_zero_angularTruncation R hb htail
  have hzero : (R.angularTruncation ε).ang 1 = 0 := by
    simp [CollisionKernel.angularTruncation, angularTruncation, hε.1.not_gt]
  obtain ⟨N, hN, htailEnergy⟩ := exists_collisionDifferenceEnergy_le_of_finiteAngularMass
    (by norm_num : 2 ≤ 3) htail' (hfwd.angularTruncation ε) hzero hkR
      (by norm_num : -(3 : ℝ) < 0) hkinR
  let E := D * M * A⁻¹
  have hE : E ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top hD ENNReal.ofReal_ne_top)
    (ENNReal.inv_ne_top.mpr hA.ne')
  refine ⟨E + N, ENNReal.add_ne_top.mpr ⟨hE, hN⟩, fun g hg => ?_⟩
  have hpartial : collisionDifferenceEnergy G g ≤ collisionDifferenceEnergy K g := by
    rw [collisionDifferenceEnergy_eq_add_angularRestrictLE_angularTruncation K hk hb ε g]
    exact le_self_add
  have hlow : A * conePlaneEnergy (γ + 1 + 2 * s) 0 s (1 / 2) L g ≤
      collisionDifferenceEnergy K g :=
    ((by simpa only [collisionGaussian_half, collisionDifferenceEnergyWith_stdMaxwellian]
      using (hlo g hg).1 : _ ≤ collisionDifferenceEnergy G g)).trans hpartial
  have hhigh : collisionDifferenceEnergy G' g ≤
      D * conePlaneEnergy (1 + 2 * s) γ s (1 / 2) L g := by
    simpa only [collisionGaussian_half, collisionDifferenceEnergyWith_stdMaxwellian, zero_add]
      using (hhi g hg).2
  have hcone := conePlaneEnergy_bracket_le_power (L := L) (s := s) (ρ := 1 / 2)
    (by linarith : 0 ≤ 1 + 2 * s) hγ (by norm_num) g
  rw [show 1 + 2 * s + γ = γ + 1 + 2 * s by ring] at hcone
  have hsolve : conePlaneEnergy (γ + 1 + 2 * s) 0 s (1 / 2) L g ≤
      A⁻¹ * collisionDifferenceEnergy K g := by
    have hle := mul_le_mul_right hlow A⁻¹
    rwa [← mul_assoc, ENNReal.inv_mul_cancel hA.ne' hAt, one_mul] at hle
  have hG' : collisionDifferenceEnergy G' g ≤ E * collisionDifferenceEnergy K g :=
    (hhigh.trans (mul_le_mul_right (hcone.trans (mul_le_mul_right hsolve M)) D)).trans_eq
      (by unfold E; ac_rfl)
  rw [collisionDifferenceEnergy_eq_add_angularRestrictLE_angularTruncation R hkR hb ε g]
  refine (add_le_add hG' (by simpa only [zero_add] using htailEnergy g hg)).trans ?_
  rw [add_mul]
  exact add_le_add (mul_le_mul_right le_self_add _) (mul_le_mul_right le_add_self _)

/-- AMSY Lemma B.3 at the Maxwellian. The error has the squared bracket
weight gamma, so the comparison gives the lower collision estimate with
the velocity weight used in the local energy inequality. -/
theorem exists_collisionDifferenceEnergy_maxwell_molecules_le_power
    {K : CollisionKernel 3} {s γ ε c C : ℝ} {B : ℝ≥0}
    (h : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 ≤ γ) (hε : ε ∈ Ioc 0 (Real.pi / 2))
    (hc : 0 < c) (hC : 0 < C) (hk : Measurable K.kin)
    (hkin : ∀ r > 0, K.kin r = r ^ γ)
    (hang : ∀ θ ∈ Ioc 0 ε, c * θ ^ (-2 - 2 * s) ≤ K.ang (Real.cos θ) ∧
      K.ang (Real.cos θ) ≤ C * θ ^ (-2 - 2 * s)) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ g : 𝓢(V, ℝ),
      collisionDifferenceEnergy (K.regularizedPower 0)
        (fun v => bracket v ^ (γ / 2) * g v) ≤
          A * (collisionDifferenceEnergy K g +
            ∫⁻ v, ENNReal.ofReal (bracket v ^ γ * g v ^ 2)) := by
  obtain ⟨A, hA, h₁⟩ :=
    exists_collisionDifferenceEnergy_regularized_le_power_add h hfwd hs₀ hγ hε hc hC hk hkin hang
  obtain ⟨D, hD, h₂⟩ := h.exists_collisionDifferenceEnergyWith_bracket_rpow_fixed_le
    (β := 0) (a := γ / 2) (ρ := 1 / 2) hfwd (by norm_num) hs (by norm_num)
  refine ⟨D * (A + 1), by finiteness, fun g => ?_⟩
  have he : (0 : ℝ) + 2 * (γ / 2) = γ := by ring
  have htransfer := h₂ g
  simp only [he, collisionGaussian_half, collisionDifferenceEnergyWith_stdMaxwellian] at htransfer
  refine (htransfer.trans (mul_le_mul_right
    (add_le_add (h₁ g g.continuous.measurable) le_rfl) D)).trans ?_
  rw [mul_assoc, add_mul, one_mul]
  exact mul_le_mul_right (add_le_add le_rfl le_add_self) _

end KineticTheory.Boltzmann.AMSY

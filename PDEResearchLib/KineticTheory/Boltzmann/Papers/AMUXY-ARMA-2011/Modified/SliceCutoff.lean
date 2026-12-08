import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Modified.AngularLimit
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! # Cutoff removal for Gaussian velocity slices against compact tests -/

open Filter MeasureTheory Metric PDEResLib Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.ARMA

open NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)

/-- Relative powers above the local integrability threshold are bounded
between two L² inputs when a Gaussian multiplies each input. -/
private theorem exists_lintegral_gaussianRelativePower_le {a p : ℝ}
    (ha : 0 < a) (hp : -(3 : ℝ) < p) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ {f g : V → ℝ}, Measurable f → Measurable g →
      (∫⁻ z : V × V, ENNReal.ofReal
        (Real.exp (-(a * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2))) * ‖z.1 - z.2‖ ^ p) *
          ‖f z.2‖ₑ * ‖g z.1‖ₑ ∂(volume.prod volume)) ≤
        A * eLpNorm f 2 volume * eLpNorm g 2 volume := by
  let k (r : V) := ENNReal.ofReal (‖r‖ ^ p * Real.exp (-(a / 2 * ‖r‖ ^ 2)))
  obtain ⟨A, hA, hconv⟩ := exists_lintegral_norm_rpow_mul_bracket_mul_gaussian_le
    (E := V) p 0 0 (by simpa [Vel] using hp) (ρ := a / 2) (half_pos ha)
  have hkm : Measurable k := by unfold k; fun_prop
  have hk : (∫⁻ r : V, k r) ≤ A := by
    simpa only [k, add_zero, bracket_zero, Real.one_rpow, Real.rpow_zero, mul_one,
      ENNReal.ofReal_one] using hconv 0
  refine ⟨A, hA, fun {f g} hf hg => ?_⟩
  let μ : Measure (V × V) := volume.prod volume
  let X (z : V × V) := k (z.1 - z.2) ^ (1 / 2 : ℝ) * ‖f z.2‖ₑ
  let Y (z : V × V) := k (z.1 - z.2) ^ (1 / 2 : ℝ) * ‖g z.1‖ₑ
  have hX : Measurable X := by unfold X; fun_prop
  have hY : Measurable Y := by unfold Y; fun_prop
  have hroot (x : ℝ≥0∞) : x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.rpow_one]
  have hE (f : V → ℝ) (hf : Measurable f) (o : Bool) :
      (∫⁻ z : V × V, k (z.1 - z.2) * ‖f (if o then z.1 else z.2)‖ₑ ^ (2 : ℕ) ∂μ) ≤
        A * eLpNorm f 2 volume ^ 2 := by
    let T (z : V × V) := k z.2 * ‖f z.1‖ₑ ^ (2 : ℕ)
    have hT : Measurable T := by unfold T; fun_prop
    have ht : (∫⁻ z, T z ∂μ) ≤ A * eLpNorm f 2 volume ^ 2 := by
      rw [lintegral_prod T hT.aemeasurable]
      have hh (u : V) : (∫⁻ r, T (u, r)) = ‖f u‖ₑ ^ (2 : ℕ) * ∫⁻ r, k r := by
        simp only [T, mul_comm (k _)]
        rw [lintegral_const_mul _ hkm]
      simp_rw [hh]
      have hmf : Measurable (fun u : V => ‖f u‖ₑ ^ (2 : ℕ)) := hf.enorm.pow_const _
      rw [lintegral_mul_const _ hmf, ← eLpNorm_two_sq, mul_comm]
      exact mul_le_mul_left hk _
    have hshift := measurePreserving_prod_sub_swap (volume : Measure V) volume
    cases o
    · change (∫⁻ z, T ((z.2, z.1 - z.2)) ∂μ) ≤ _
      exact (hshift.lintegral_comp hT).trans_le ht
    · have hs := hshift.comp (Measure.measurePreserving_swap (μ := (volume : Measure V))
        (ν := volume))
      have hs' : (∫⁻ z : V × V, T (z.1, z.2 - z.1) ∂μ) = ∫⁻ z, T z ∂μ :=
        hs.lintegral_comp hT
      refine (lintegral_congr (fun z => ?_)).trans_le (hs'.trans_le ht)
      change k (z.1 - z.2) * ‖f z.1‖ₑ ^ (2 : ℕ) = T (z.1, z.2 - z.1)
      simp only [T, k, norm_sub_rev z.2 z.1]
  have hh (r : ℝ≥0∞) : (r ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = r := by
    rw [← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one]
  have hs (U : V × V → ℝ) (z : V × V) :
      (k (z.1 - z.2) ^ (1 / 2 : ℝ) * ‖U z‖ₑ) ^ (2 : ℝ) =
        k (z.1 - z.2) * ‖U z‖ₑ ^ (2 : ℕ) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_two]
  have hCS := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    hX.aemeasurable hY.aemeasurable
  have hX₂ : (∫⁻ z, X z ^ (2 : ℝ) ∂μ) ≤ A * eLpNorm f 2 volume ^ 2 := by
    simp only [X, hs (fun z => f z.2)]
    exact hE f hf false
  have hY₂ : (∫⁻ z, Y z ^ (2 : ℝ) ∂μ) ≤ A * eLpNorm g 2 volume ^ 2 := by
    simp only [Y, hs (fun z => g z.1)]
    exact hE g hg true
  refine (lintegral_mono fun z => ?_).trans (hCS.trans ?_)
  · have hz : ‖z.1 - z.2‖ ^ 2 ≤ 2 * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) := by
      have hn := norm_sub_le z.1 z.2
      have h := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hn
      nlinarith [sq_nonneg (‖z.1‖ - ‖z.2‖)]
    have he := Real.exp_le_exp.mpr
      (show -(a * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) ≤ -(a / 2 * ‖z.1 - z.2‖ ^ 2)
        by nlinarith [mul_le_mul_of_nonneg_left hz ha.le])
    have h₁ := ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right he (Real.rpow_nonneg (norm_nonneg (z.1 - z.2)) p))
    refine (mul_le_mul_left (mul_le_mul_left h₁ _) _).trans_eq ?_
    rw [mul_comm (Real.exp _) (‖z.1 - z.2‖ ^ p)]
    simp only [Pi.mul_apply, X, Y, k]
    rw [show ∀ (r u v : ℝ≥0∞), r ^ (1 / 2 : ℝ) * u * (r ^ (1 / 2 : ℝ) * v) =
        (r ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ)) * u * v from fun _ _ _ => by ac_rfl, hroot]
  · refine (mul_le_mul' (ENNReal.rpow_le_rpow hX₂ (by norm_num : 0 ≤ (1 / 2 : ℝ)))
      (ENNReal.rpow_le_rpow hY₂ (by norm_num : 0 ≤ (1 / 2 : ℝ)))).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    simp only [← ENNReal.rpow_two, hh]
    calc
      _ = (A ^ (1 / 2 : ℝ) * A ^ (1 / 2 : ℝ)) * eLpNorm f 2 volume * eLpNorm g 2 volume :=
        by ac_rfl
      _ = _ := by rw [hroot]

private theorem integrable_gaussian_mul_mul_relativePower
    {f g : V → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf₂ : MemLp f 2 volume) (hg₂ : MemLp g 2 volume)
    {a p : ℝ} (ha : 0 < a) (hp : -(3 : ℝ) < p) :
    Integrable (fun z : V × V => f z.2 * g z.1 *
      (Real.exp (-(a * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2))) * ‖z.1 - z.2‖ ^ p))
      ((volume : Measure V).prod volume) := by
  obtain ⟨A, hA, hb⟩ := exists_lintegral_gaussianRelativePower_le ha hp
  refine ⟨(by fun_prop), ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  simp only [enorm_mul, Real.enorm_of_nonneg (Real.exp_nonneg _),
    Real.enorm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    ENNReal.ofReal_mul (Real.exp_nonneg _)]
  have h := hb hf hg
  simp only [ENNReal.ofReal_mul (Real.exp_nonneg _)] at h
  exact (lintegral_congr (fun _ => by ac_rfl)).trans_lt
    (h.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top hA.lt_top hf₂.eLpNorm_lt_top)
      hg₂.eLpNorm_lt_top))

/-- The modified cutoff pairing has the physical angular limit for compact
smooth tests and measurable L² velocity slices. -/
theorem exists_modifiedCutoffWeakCollision_compact_density
    {K : CollisionKernel 3} {s γ ρ κ t : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (ht : 0 < ρ - κ * t) (h : S) (hC : HasCompactSupport (h : V → ℝ)) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∃ U : V × V → ℝ, Measurable U ∧
      ∀ {f g : V → ℝ}, Measurable f → Measurable g →
      MemLp f 2 volume → MemLp g 2 volume →
      let W (z : V × V) := f z.2 * g z.1 * U z
      let μ := (volume : Measure V).prod volume
      Integrable W μ ∧ Tendsto (fun ε => modifiedCutoffWeakCollision (K.angularTruncation ε)
        ρ κ t f g h) (𝓝[>] 0) (𝓝 (∫ z, W z ∂μ)) ∧
        (∫⁻ z, ‖W z‖ₑ ∂μ) ≤ A * eLpNorm f 2 volume * eLpNorm g 2 volume := by
  obtain ⟨R, hR, hk, hkin, _, ha⟩ := hK.exists_kinetic_representative_eq_ang
  let m := muKappa ρ κ t
  let ψ (v : V) := (m v)⁻¹ * h v
  have hψ : ContDiff ℝ ∞ ψ := by
    have he (v : V) : (m v)⁻¹ = Real.exp ((ρ - κ * t) * (1 + ⟪v, v⟫)) := by
      unfold m
      rw [muKappa, Real.exp_neg, inv_inv, real_inner_self_eq_norm_sq]
    have hi : ContDiff ℝ ∞ (fun v : V => ⟪v, v⟫) := contDiff_id.inner ℝ contDiff_id
    simp only [ψ, he]
    exact (contDiff_const.mul (contDiff_const.add hi)).exp.mul h.smooth'
  let H := (hC.mul_left (f := fun v => (m v)⁻¹)).toSchwartzMap hψ
  let a := ρ - κ * t
  let D := SchwartzMap.fderivCLM ℝ V ℝ H
  let E := SchwartzMap.fderivCLM ℝ V (V →L[ℝ] ℝ) D
  let L : ℝ≥0 := ⟨SchwartzMap.seminorm ℝ 0 0 E, apply_nonneg _ _⟩
  have hLip : LipschitzWith L (fderiv ℝ H) := by
    refine lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ) D.differentiable fun v => ?_
    change ‖E v‖₊ ≤ L
    exact_mod_cast SchwartzMap.norm_le_seminorm ℝ E v
  obtain ⟨C, hTail⟩ := hR.exists_angular_tail_bound
  let S₀ := SchwartzMap.seminorm ℝ 0 0 H
  let S₁ := SchwartzMap.seminorm ℝ 0 0 D
  let B := max (max (L : ℝ) (2 * S₀)) S₁ * C * angularMomentConst 3 s
  have hB : 0 ≤ B := by
    dsimp only [B]
    have h : 0 ≤ max (max (L : ℝ) (2 * S₀)) S₁ :=
      NNReal.coe_nonneg L |>.trans ((le_max_left _ _).trans (le_max_left _ _))
    exact mul_nonneg (mul_nonneg h (NNReal.coe_nonneg C)) (angularMomentConst_nonneg hR.s_lt_one)
  obtain ⟨A₁, hA₁, h₁⟩ := exists_lintegral_gaussianRelativePower_le ht
    (show -(3 : ℝ) < γ + 1 by linarith [hK.neg_three_lt_gamma])
  obtain ⟨A₂, hA₂, h₂⟩ := exists_lintegral_gaussianRelativePower_le ht
    (show -(3 : ℝ) < γ + 2 by linarith [hK.neg_three_lt_gamma])
  let W (v u : V) := (∫ σ, angularRemainder R H v u σ ∂sphereMeasure 3) +
    fderiv ℝ H v (momentumTransfer R (v - u))
  let U (z : V × V) := m z.2 * m z.1 * W z.1 z.2
  have hwm : Measurable (fun z : V × V => W z.1 z.2) := by
    apply Measurable.add
    · exact (stronglyMeasurable_angularRemainder R hk hR.measurable_angular H.continuous
        hLip.continuous).integral_prod_right'.measurable
    · exact continuous_fst.clm_apply continuous_snd |>.measurable.comp
        ((hLip.continuous.measurable.comp measurable_fst).prodMk
        ((measurable_momentumTransfer R hk hR.measurable_angular).comp
          (measurable_fst.sub measurable_snd)))
  have hum : Measurable U := by unfold U m muKappa; fun_prop
  refine ⟨ENNReal.ofReal B * (A₁ + A₂), by finiteness, U, hum, ?_⟩
  intro f g hf hg hf₂ hg₂ Z μ
  let F (v : V) := m v * f v
  let G (v : V) := m v * g v
  have hF : Measurable F := by unfold F m muKappa; fun_prop
  have hG : Measurable G := by unfold G m muKappa; fun_prop
  have hi {p : ℝ} (hp : -(3 : ℝ) < p) :
      Integrable (fun z : V × V => F z.2 * G z.1 * ‖z.1 - z.2‖ ^ p) := by
    refine (integrable_gaussian_mul_mul_relativePower hf hg hf₂ hg₂ ht hp).const_mul
      (Real.exp (-(2 * a))) |>.congr (ae_of_all _ fun z => ?_)
    have hm (v : V) : m v = Real.exp (-a) * Real.exp (-(a * ‖v‖ ^ 2)) := by
      rw [← Real.exp_add]
      change Real.exp (-(a * (1 + ‖v‖ ^ 2))) = _
      congr 1
      ring
    dsimp only [F, G]
    rw [hm, hm, show -(2 * a) = -a + -a by ring, Real.exp_add,
      show -(a * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) = -(a * ‖z.2‖ ^ 2) + -(a * ‖z.1‖ ^ 2)
        by ring,
      Real.exp_add]
    ring
  have hI : Integrable (fun z : V × V => F z.2 * G z.1 *
      (R.kin ‖z.1 - z.2‖ * (‖z.1 - z.2‖ + ‖z.1 - z.2‖ ^ (2 * s)))) := by
    refine ((hi (p := γ + 1) (by linarith [hK.neg_three_lt_gamma])).add
      (hi (p := γ + 2 * s) (by linarith [hK.neg_three_lt_gamma, hK.s_pos]))).congr ?_
    have hne : ∀ᵐ z : V × V ∂(volume.prod volume), z.1 ≠ z.2 :=
      (Measure.ae_prod_iff_ae_ae ((measurableSet_eq_fun measurable_fst measurable_snd).compl)).2
        (ae_of_all _ fun v => (Measure.ae_ne volume v).mono fun u hu => hu.symm)
    filter_upwards [hne] with z hz
    have hr : 0 < ‖z.1 - z.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
    simp only [Pi.add_apply, hkin _ hr.le, Real.rpow_add hr, Real.rpow_one]
    ring
  have hZ : (∫⁻ z, ‖Z z‖ₑ ∂μ) ≤
      ENNReal.ofReal B * (A₁ + A₂) * eLpNorm f 2 volume * eLpNorm g 2 volume := by
    let P (b : ℝ) (z : V × V) := ENNReal.ofReal
        (Real.exp (-(a * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2))) * ‖z.1 - z.2‖ ^ b) *
          ‖f z.2‖ₑ * ‖g z.1‖ₑ
    have hP (b : ℝ) : Measurable (P b) := by unfold P; fun_prop
    have hW (v u : V) : ‖W v u‖ ≤ B * R.kin ‖v - u‖ *
        (‖v - u‖ + ‖v - u‖ ^ 2) := by
      have hR' := hTail.hasFiniteMomentumTransfer (by decide) hR.s_lt_one
      have hA := norm_integral_angularRemainder_le hR' (fun _ _ => le_rfl) H.differentiable
        (SchwartzMap.norm_le_seminorm ℝ H) hLip v u
      have hM := norm_momentumTransfer_le hR' hR' (fun _ _ => le_rfl) (v - u)
      have hw := remainderWeight_nonneg R (v - u)
      have hm' : ‖fderiv ℝ H v (momentumTransfer R (v - u))‖ ≤
          S₁ * (‖v - u‖⁻¹ * remainderWeight R (v - u)) :=
        ((fderiv ℝ H v).le_opNorm _).trans
          (mul_le_mul (SchwartzMap.norm_le_seminorm ℝ D v) hM (norm_nonneg _) (by positivity))
      have h' : (1 + ‖v - u‖⁻¹) * remainderWeight R (v - u) ≤
          (C : ℝ) * angularMomentConst 3 s * R.kin ‖v - u‖ *
            (‖v - u‖ + ‖v - u‖ ^ 2) := by
        let r := ‖v - u‖
        have hr : 0 ≤ r := norm_nonneg _
        have hconst : 0 ≤ (C : ℝ) * angularMomentConst 3 s * R.kin r :=
          mul_nonneg (mul_nonneg C.coe_nonneg (angularMomentConst_nonneg hR.s_lt_one))
            (R.kin_nonneg _)
        have hrem := hTail.remainderWeight_le (by decide) hR.s_lt_one (v - u)
        refine (mul_le_mul_of_nonneg_left hrem (by positivity)).trans ?_
        change (1 + r⁻¹) * ((C : ℝ) * angularMomentConst 3 s *
          (R.kin r * min (r ^ 2) (r ^ (2 * s)))) ≤ _
        have he : (1 + r⁻¹) * r ^ 2 = r + r ^ 2 := by
          rcases hr.eq_or_lt with h | h
          · simp [← h]
          · field_simp [h.ne']
            ring
        calc
          _ ≤ (1 + r⁻¹) * ((C : ℝ) * angularMomentConst 3 s * (R.kin r * r ^ 2)) := by
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (min_le_left _ _) (R.kin_nonneg _))
              (mul_nonneg C.coe_nonneg (angularMomentConst_nonneg hR.s_lt_one))) (by positivity)
          _ = _ := by rw [← he]; ring
      have hc : 0 ≤ max (max (L : ℝ) (2 * S₀)) S₁ :=
        NNReal.coe_nonneg L |>.trans ((le_max_left _ _).trans (le_max_left _ _))
      refine (norm_add_le _ _).trans ((add_le_add hA hm').trans ?_)
      calc
        _ ≤ max (max (L : ℝ) (2 * S₀)) S₁ * ((1 + ‖v - u‖⁻¹) * remainderWeight R
          (v - u)) := by
          rw [add_mul, one_mul, mul_add]
          exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hw)
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
        _ ≤ _ := (mul_le_mul_of_nonneg_left h' hc).trans_eq (by dsimp only [B]; ring)
    have hae (v : V) : ∀ᵐ u : V ∂volume,
        ‖(F u * G v) • W v u‖ₑ ≤ ENNReal.ofReal B * (P (γ + 1) (v, u) + P (γ + 2) (v,
          u)) := by
      filter_upwards [Measure.ae_ne volume v] with u hu
      have hr : 0 < ‖v - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hu.symm)
      have hM : m u * m v ≤ Real.exp (-(a * (‖v‖ ^ 2 + ‖u‖ ^ 2))) := by
        unfold m muKappa
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by dsimp only [a]; linarith)
      have hMv : 0 ≤ m v := (muKappa_pos _ _ _ _).le
      have hMu : 0 ≤ m u := (muKappa_pos _ _ _ _).le
      have hsum := add_nonneg hr.le (Real.rpow_nonneg hr.le (2 * s))
      have hW' := hW v u
      have hW'' : ‖W v u‖ ≤ B * ‖v - u‖ ^ (γ + 1) + B * ‖v - u‖ ^ (γ + 2) := by
        refine hW'.trans_eq ?_
        rw [hkin _ hr.le, Real.rpow_add hr, Real.rpow_add hr, Real.rpow_one, Real.rpow_two]
        ring
      rw [← ofReal_norm, norm_smul]
      refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hW'' (norm_nonneg _))).trans ?_
      let M₀ := Real.exp (-(a * (‖v‖ ^ 2 + ‖u‖ ^ 2)))
      have hfk : ‖F u * G v‖ ≤ M₀ * (‖f u‖ * ‖g v‖) := by
        simp only [F, G, norm_mul, Real.norm_of_nonneg hMu, Real.norm_of_nonneg hMv]
        exact (show m u * ‖f u‖ * (m v * ‖g v‖) =
          (m u * m v) * (‖f u‖ * ‖g v‖) by ring).le.trans
          (mul_le_mul_of_nonneg_right hM (by positivity))
      refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hfk ?_)).trans_eq ?_
      · exact add_nonneg (mul_nonneg hB (Real.rpow_nonneg hr.le _))
          (mul_nonneg hB (Real.rpow_nonneg hr.le _))
      · have hprod (b : ℝ) :
            ENNReal.ofReal ((M₀ * (‖f u‖ * ‖g v‖)) * (B * ‖v - u‖ ^ b)) =
              ENNReal.ofReal B * P b (v, u) := by
          rw [show (M₀ * (‖f u‖ * ‖g v‖)) * (B * ‖v - u‖ ^ b) =
            B * ((M₀ * ‖v - u‖ ^ b) * ‖f u‖ * ‖g v‖) by ring,
            ENNReal.ofReal_mul hB,
            ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (Real.exp_nonneg _)
              (Real.rpow_nonneg hr.le _)) (norm_nonneg _)),
            ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg hr.le _)),
            ofReal_norm, ofReal_norm]
        rw [mul_add, ENNReal.ofReal_add (by positivity) (by positivity), hprod, hprod, mul_add]
    have hZeq (z : V × V) : Z z = (F z.2 * G z.1) • W z.1 z.2 := by
      dsimp only [Z, F, G, U, smul_eq_mul]
      ring
    simp_rw [hZeq]
    have hset : MeasurableSet {z : V × V | ‖(F z.2 * G z.1) • W z.1 z.2‖ₑ ≤
      ENNReal.ofReal B * (P (γ + 1) z + P (γ + 2) z)} :=
      measurableSet_le
        (((hF.comp measurable_snd).mul (hG.comp measurable_fst)).mul hwm).enorm
        (((hP _).add (hP _)).const_mul _)
    refine (lintegral_mono_ae ((Measure.ae_prod_iff_ae_ae hset).2
      (ae_of_all _ hae))).trans ?_
    have hPsum : Measurable (fun z => P (γ + 1) z + P (γ + 2) z) :=
      (hP _).add (hP _)
    rw [lintegral_const_mul _ hPsum,
      lintegral_add_left (hP (γ + 1))]
    have h₁' : (∫⁻ z, P (γ + 1) z) ≤ A₁ * eLpNorm f 2 volume * eLpNorm g 2 volume :=
      h₁ hf hg
    have h₂' : (∫⁻ z, P (γ + 2) z) ≤ A₂ * eLpNorm f 2 volume * eLpNorm g 2 volume :=
      h₂ hf hg
    exact (mul_le_mul_right (add_le_add h₁' h₂') _).trans_eq (by
      simp only [add_mul, mul_add, mul_assoc])

  have hZi : Integrable Z μ := by
    refine ⟨(by unfold Z; fun_prop), ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    exact hZ.trans_lt (by finiteness)
  refine ⟨hZi, ?_, hZ⟩
  have he : weakCollision R F G H = ∫ z, Z z ∂μ := by
    rw [integral_prod _ hZi]
    refine integral_congr_ae (ae_of_all _ fun v => integral_congr_ae (ae_of_all _ fun u => ?_))
    dsimp only [Z, U, F, G, W, smul_eq_mul]
    ring
  rw [← he]
  apply (hTail.tendsto_weakCollision_angularTruncation (by decide) hR.s_lt_one hk
    hF.aemeasurable hG.aemeasurable H.differentiable
    (SchwartzMap.norm_le_seminorm ℝ H) (SchwartzMap.norm_le_seminorm ℝ D) hLip hI).congr
  intro ε
  unfold modifiedCutoffWeakCollision
  apply cutoffWeakCollision_congr_kin_of_pos (J := R.angularTruncation ε)
    (K := K.angularTruncation ε) (fun r hr => (hkin r hr.le).trans (hK.kinetic_power r hr).symm)
  change angularTruncation (fun _ θ => R.ang θ) ε 0 =
    angularTruncation (fun _ θ => K.ang θ) ε 0
  rw [ha]

/-- The angular limit on measurable L² slices obeys a bilinear L² bound
for each fixed compact smooth test. -/
theorem exists_tendsto_modifiedCutoffWeakCollision_of_memLp_compact_bound
    {K : CollisionKernel 3} {s γ ρ κ t : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (ht : 0 < ρ - κ * t) (h : S) (hC : HasCompactSupport (h : V → ℝ)) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ {f g : V → ℝ}, Measurable f → Measurable g →
      MemLp f 2 volume → MemLp g 2 volume →
      ∃ q : ℝ, Tendsto (fun ε => modifiedCutoffWeakCollision (K.angularTruncation ε)
        ρ κ t f g h) (𝓝[>] 0) (𝓝 q) ∧
        ‖q‖ₑ ≤ A * eLpNorm f 2 volume * eLpNorm g 2 volume := by
  obtain ⟨A, hA, U, _, hb⟩ := exists_modifiedCutoffWeakCollision_compact_density hK ht h hC
  refine ⟨A, hA, fun hf hg hf₂ hg₂ => ?_⟩
  obtain ⟨_, hlim, hbound⟩ := hb hf hg hf₂ hg₂
  exact ⟨_, hlim, (enorm_integral_le_lintegral_enorm _).trans hbound⟩

/-- The angular limit exists on measurable L² velocity slices for each
compact smooth velocity test. -/
theorem exists_tendsto_modifiedCutoffWeakCollision_of_memLp_compact
    {K : CollisionKernel 3} {s γ ρ κ t : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (ht : 0 < ρ - κ * t) {f g : V → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf₂ : MemLp f 2 volume) (hg₂ : MemLp g 2 volume) (h : S)
    (hC : HasCompactSupport (h : V → ℝ)) :
    ∃ q : ℝ, Tendsto (fun ε => modifiedCutoffWeakCollision (K.angularTruncation ε)
      ρ κ t f g h) (𝓝[>] 0) (𝓝 q) := by
  obtain ⟨A, hA, hb⟩ := exists_tendsto_modifiedCutoffWeakCollision_of_memLp_compact_bound hK
    ht h hC
  obtain ⟨q, hq, _⟩ := hb hf hg hf₂ hg₂
  exact ⟨q, hq⟩

/-- The angular cutoff bound is uniform once the test, its first derivative and
the Lipschitz bound of that derivative are fixed. The minimum Gaussian margin
is uniform in time. -/
theorem exists_norm_modifiedCutoffWeakCollision_le_of_testBounds
    {K : CollisionKernel 3} {s γ ρ κ T : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hκ : 0 ≤ κ) (hT : 0 < ρ - κ * T) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ≤ T, ∀ ε > 0, ∀ {f g h : V → ℝ}
      (_ : Measurable f) (_ : Measurable g) (_ : MemLp f 2 volume) (_ : MemLp g 2 volume)
      {B : ℝ≥0}, let ψ (v : V) := (muKappa ρ κ t v)⁻¹ * h v
      Differentiable ℝ ψ → (∀ v, ‖ψ v‖ ≤ B) → (∀ v, ‖fderiv ℝ ψ v‖ ≤ B) →
      LipschitzWith B (fderiv ℝ ψ) →
      ‖modifiedCutoffWeakCollision (K.angularTruncation ε) ρ κ t f g h‖ ≤
        A * B * (eLpNorm f 2 volume).toReal * (eLpNorm g 2 volume).toReal := by
  obtain ⟨R, hR, hk, hkin, _, hang⟩ := hK.exists_kinetic_representative_eq_ang
  obtain ⟨C, ht⟩ := hR.exists_angular_tail_bound
  have hβ₁ : -(3 : ℝ) < γ + 1 := by linarith [hK.neg_three_lt_gamma]
  have hβ₂ : -(3 : ℝ) < γ + 2 := by linarith [hK.neg_three_lt_gamma, hK.s_pos]
  obtain ⟨A₁, hA₁, hb₁⟩ := exists_lintegral_gaussianRelativePower_le hT hβ₁
  obtain ⟨A₂, hA₂, hb₂⟩ := exists_lintegral_gaussianRelativePower_le hT hβ₂
  let D := 2 * (C : ℝ) * angularMomentConst 3 s
  have hD : 0 ≤ D := mul_nonneg (by positivity) (angularMomentConst_nonneg hK.s_lt_one)
  refine ⟨D * (A₁ + A₂).toReal, mul_nonneg hD ENNReal.toReal_nonneg, ?_⟩
  intro t ht' ε hε f g h hf hg hf₂ hg₂ B ψ hψ hψ₀ hψ₁ hψ₂
  let J := R.angularTruncation ε
  let m := muKappa ρ κ t
  let F (v : V) := m v * f v
  let G (v : V) := m v * g v
  have hc : modifiedCutoffWeakCollision (K.angularTruncation ε) ρ κ t f g h =
      Cutoff.weakCollision J F G ψ := by
    unfold modifiedCutoffWeakCollision
    apply cutoffWeakCollision_congr_kin_of_pos
    · intro r hr
      exact (hK.kinetic_power r hr).trans (hkin r hr.le).symm
    · change angularTruncation (fun _ θ => K.ang θ) ε 0 =
        angularTruncation (fun _ θ => R.ang θ) ε 0
      rw [hang]
  rw [hc, ← weakCollision_eq_cutoff_weakCollision
    (R.isGradCutoff_angularTruncation
      (ht.hasFiniteMomentumTransfer (by decide) hR.s_lt_one) hε) hψ.continuous]
  let U (v u : V) := (∫ σ, angularRemainder J ψ v u σ ∂sphereMeasure 3) +
    fderiv ℝ ψ v (momentumTransfer J (v - u))
  have hU (v u : V) : ‖U v u‖ ≤ D * B * R.kin ‖v - u‖ *
      (‖v - u‖ + ‖v - u‖ ^ 2) := by
    have hR' := ht.hasFiniteMomentumTransfer (by decide) hR.s_lt_one
    have hA := norm_integral_angularRemainder_le hR' (R.angularTruncation_B_le ε)
      hψ hψ₀ hψ₂ v u
    have hM := norm_momentumTransfer_le hR' (hR'.angularTruncation ε)
      (R.angularTruncation_B_le ε) (v - u)
    have hB' := ((fderiv ℝ ψ v).le_opNorm (momentumTransfer J (v - u))).trans
      (mul_le_mul (hψ₁ v) hM (norm_nonneg _) B.coe_nonneg)
    have hw := remainderWeight_nonneg R (v - u)
    have hsum := add_le_add hA hB'
    have hmax : max (B : ℝ) (2 * B) = 2 * B := max_eq_right (by linarith [B.coe_nonneg])
    rw [hmax] at hsum
    refine (norm_add_le _ _).trans (hsum.trans ?_)
    calc
      _ ≤ (2 * (B : ℝ)) * ((1 + ‖v - u‖⁻¹) * remainderWeight R (v - u)) := by
        nlinarith only [B.coe_nonneg, mul_nonneg B.coe_nonneg
          (mul_nonneg (inv_nonneg.mpr (norm_nonneg (v - u))) hw)]
      _ ≤ _ := by
        let r := ‖v - u‖
        let c := (C : ℝ) * angularMomentConst 3 s * R.kin r
        have hc₀ : 0 ≤ c := mul_nonneg
          (mul_nonneg C.coe_nonneg (angularMomentConst_nonneg hR.s_lt_one)) (R.kin_nonneg _)
        have hrem : remainderWeight R (v - u) ≤ c * r ^ 2 := by
          refine (ht.remainderWeight_le (by decide) hR.s_lt_one (v - u)).trans ?_
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left (min_le_left _ _) hc₀
        have he : (1 + r⁻¹) * r ^ 2 = r + r ^ 2 := by
          rcases (norm_nonneg (v - u)).eq_or_lt with he | he
          · simp [r, ← he]
          · field_simp [show r ≠ 0 from he.ne']
            ring
        calc
          _ ≤ (2 * (B : ℝ)) * ((1 + r⁻¹) * (c * r ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrem (by positivity))
              (by positivity)
          _ = _ := by rw [← mul_left_comm c, he]; dsimp only [D, c, r]; ring
  let Z (v u : V) := (F u * G v) * U v u
  let P (p : ℝ) (v u : V) := ENNReal.ofReal
    (Real.exp (-((ρ - κ * T) * (‖v‖ ^ 2 + ‖u‖ ^ 2))) * ‖v - u‖ ^ p) *
    ‖f u‖ₑ * ‖g v‖ₑ
  have hZ (v : V) : ∀ᵐ u : V, ‖Z v u‖ₑ ≤ ENNReal.ofReal (D * B) *
      (P (γ + 1) v u + P (γ + 2) v u) := by
    filter_upwards [volume.ae_ne v] with u hu
    have hr : 0 < ‖v - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hu.symm)
    have ha : ρ - κ * T ≤ ρ - κ * t := sub_le_sub_left
      (mul_le_mul_of_nonneg_left ht' hκ) _
    have hm : m u * m v ≤ Real.exp (-((ρ - κ * T) * (‖v‖ ^ 2 + ‖u‖ ^ 2))) := by
      unfold m muKappa
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith only [hT, ha, mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg ‖u‖),
        mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg ‖v‖)]
    have hF : ‖F u * G v‖ ≤ Real.exp (-((ρ - κ * T) * (‖v‖ ^ 2 + ‖u‖ ^ 2))) *
        (‖f u‖ * ‖g v‖) := by
      simp only [F, G, norm_mul, Real.norm_of_nonneg (muKappa_pos _ _ _ _).le, m]
      exact (show muKappa ρ κ t u * ‖f u‖ * (muKappa ρ κ t v * ‖g v‖) =
        (m u * m v) * (‖f u‖ * ‖g v‖) by dsimp only [m]; ring).le.trans
          (mul_le_mul_of_nonneg_right hm (by positivity))
    have hUV : ‖U v u‖ ≤ D * B * ‖v - u‖ ^ (γ + 1) + D * B * ‖v - u‖ ^ (γ + 2) := by
      refine (hU v u).trans_eq ?_
      rw [hkin _ hr.le, Real.rpow_add hr, Real.rpow_add hr, Real.rpow_one, Real.rpow_two]
      ring
    have hp (q : ℝ) : ENNReal.ofReal ((D * B) *
        (Real.exp (-((ρ - κ * T) * (‖v‖ ^ 2 + ‖u‖ ^ 2))) * ‖v - u‖ ^ q) *
        (‖f u‖ * ‖g v‖)) = ENNReal.ofReal (D * B) * P q v u := by
      let w := Real.exp (-((ρ - κ * T) * (‖v‖ ^ 2 + ‖u‖ ^ 2))) * ‖v - u‖ ^ q
      change ENNReal.ofReal (D * B * w * (‖f u‖ * ‖g v‖)) =
        ENNReal.ofReal (D * B) * (ENNReal.ofReal w * ‖f u‖ₑ * ‖g v‖ₑ)
      rw [show D * B * w * (‖f u‖ * ‖g v‖) = D * B * (w * (‖f u‖ * ‖g v‖)) by ring,
        ENNReal.ofReal_mul (mul_nonneg hD B.coe_nonneg),
        ENNReal.ofReal_mul (by unfold w; positivity : 0 ≤ w),
        ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
      ac_rfl
    dsimp only [Z]
    rw [← ofReal_norm, norm_mul]
    refine (ENNReal.ofReal_le_ofReal
      (mul_le_mul hF hUV (norm_nonneg _) (by positivity))).trans_eq ?_
    rw [show _ * (D * B * ‖v - u‖ ^ (γ + 1) + D * B * ‖v - u‖ ^ (γ + 2)) =
      (D * B) * (Real.exp (-((ρ - κ * T) * (‖v‖ ^ 2 + ‖u‖ ^ 2))) * ‖v - u‖ ^ (γ + 1)) *
        (‖f u‖ * ‖g v‖) +
      (D * B) * (Real.exp (-((ρ - κ * T) * (‖v‖ ^ 2 + ‖u‖ ^ 2))) * ‖v - u‖ ^ (γ + 2)) *
        (‖f u‖ * ‖g v‖) by ring,
      ENNReal.ofReal_add (by positivity) (by positivity), hp, hp, mul_add]
  have hPm (p : ℝ) : Measurable (fun z : V × V => P p z.1 z.2) := by unfold P; fun_prop
  have hZb : ‖weakCollision J F G ψ‖ₑ ≤ ENNReal.ofReal (D * B) *
      ((A₁ + A₂) * eLpNorm f 2 volume * eLpNorm g 2 volume) := by
    change ‖∫ v, ∫ u, Z v u‖ₑ ≤ _
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    refine (lintegral_mono fun v => (enorm_integral_le_lintegral_enorm _).trans
      (lintegral_mono_ae (hZ v))).trans ?_
    have hPsum : Measurable (fun z : V × V => P (γ + 1) z.1 z.2 + P (γ + 2) z.1 z.2) :=
      (hPm (γ + 1)).add (hPm (γ + 2))
    have hPinner (v : V) : Measurable (fun u => P (γ + 1) v u + P (γ + 2) v u) :=
      by unfold P; fun_prop
    have hi (v : V) := lintegral_const_mul (μ := (volume : Measure V))
      (ENNReal.ofReal (D * B)) (hPinner v)
    simp_rw [hi]
    rw [lintegral_const_mul _ hPsum.lintegral_prod_right',
      ← lintegral_prod _ hPsum.aemeasurable, lintegral_add_left (hPm _)]
    exact mul_le_mul_right ((add_le_add (hb₁ hf hg) (hb₂ hf hg)).trans_eq
      (by simp only [add_mul])) _
  have hfin : ENNReal.ofReal (D * (B : ℝ)) *
      ((A₁ + A₂) * eLpNorm f 2 volume * eLpNorm g 2 volume) ≠ ⊤ := by finiteness
  have he := ENNReal.toReal_mono hfin hZb
  simp only [toReal_enorm, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (mul_nonneg hD B.coe_nonneg)] at he
  exact he.trans_eq (by ring)

end KineticTheory.Boltzmann.AMUXY.ARMA
